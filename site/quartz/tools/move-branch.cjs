#!/usr/bin/env node
// move-branch.cjs — выносит направление библиотеки на собственную ветку сайта: /math/, /logic/ и другие.
//
//   node tools/move-branch.cjs --ru "Библиотека/Направления/Математика" --en "Library/Branches/Mathematics" --to math
//        пробный прогон: печатает, что будет сделано, и ничего не меняет (--list — ещё и по файлам)
//   node tools/move-branch.cjs ... --apply
//        выполняет перенос
//
// Что переносится (с 2026-12-09):
//  - папка направления: content/<ru>/ → content/<to>/ (так перенесены /math/ и /logic/);
//  - одна страница направления: content/<ru>.md → content/<to>/index.md (Метафизика, Этика…);
//  - страница в уже вынесенную ветку, с прежним именем файла: --into <ветка> вместо --to —
//    content/<ru>.md → content/<ветка>/<имя>.md (так «Чего нет, и быть не может» уходит в /epistemology/).
//  --ru и --en — пути без .md; что это, папка или страница, скрипт видит сам.
//
// Шаги:
//  1. content/<ru> → content/<to>, content-en/<en> → content-en/<to> (переименование папок или страниц).
//     Если content/<to> или content-en/<to> уже есть, в них должны быть только сгенерированные страницы
//     (generatedBy во фронтматтере) и файлы в папках assets — их скрипт удаляет: генератор соберёт их заново.
//     Любой другой файл — отказ. При --into папка ветки должна быть, а файла с тем же именем в ней — нет.
//  2. Ссылки во всех .md в content/ и content-en/:
//     [[<ru>/…  → [[<to>/…          [[<en>/…  → [[<to>/…
//     [[<ru>]], [[<ru>|…]], [[<ru>#…]] (и так же <en>) → [[<to>/index…]] (при --into — [[<ветка>/<имя>…]])
//     короткие ссылки на страницу направления — [[<имя>]], [[<имя>|…]], [[<имя>#…]], где <имя> — последняя
//       часть пути (Математика, Mathematics; иначе — --hub-ru, --hub-en) → [[<to>/index…|<прежний текст>]];
//       при --into имя файла не меняется — короткие ссылки остаются как есть
//     translationOf: "<ru>/…  → translationOf: "<to>/…  (страница: "<ru>.md" → "<to>/index.md" или "<ветка>/<имя>.md")
//     href="./<адрес ru>/…", href="./<адрес en>/…" (карточки главной) → href="./<to>/…"
//  3. sourceBlob: английская страница, актуальная для русской, которую шаг 2 изменил, получает новый хэш русской
//     страницы — замена путей в ссылках перевода не меняет. Устаревшие остаются устаревшими.
//     Хэш — как в tools/en-status.cjs.
//  4. Печатает упоминания старых путей, которые остались, — в содержании и в инструментах сайта: их скрипт
//     не трогает, их правят руками.

'use strict';
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');

const ROOT = path.join(__dirname, '..');
const RU = path.join(ROOT, 'content');
const EN = path.join(ROOT, 'content-en');
// где не искать оставшиеся упоминания: сборка, кэш, зависимости и рабочие записи прошлых переводов
const SKIP_DIRS = new Set(['node_modules', 'public', '.quartz-cache', '.git', '.obsidian', 'batches', 'reports']);
const TEXT_EXT = new Set(['.md', '.cjs', '.js', '.mjs', '.ts', '.tsx', '.ps1', '.yaml', '.yml', '.json', '.tsv', '.scss', '.css', '.html']);

function fail(msg) { console.error(`move-branch: ${msg}`); process.exit(1); }

function parseArgs(argv) {
  const out = { apply: false, list: false };
  const keys = { '--ru': 'ru', '--en': 'en', '--to': 'to', '--into': 'into', '--hub-ru': 'hubRu', '--hub-en': 'hubEn' };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === '--apply') out.apply = true;
    else if (a === '--list') out.list = true;
    else if (keys[a]) {
      const v = argv[++i];
      if (v == null || v.startsWith('--')) fail(`${a}: нужно значение`);
      out[keys[a]] = v.replace(/\\/g, '/').replace(/^\/+|\/+$/g, '').replace(/\.md$/i, '');
    } else fail(`неизвестный аргумент: ${a}`);
  }
  for (const k of ['ru', 'en']) if (!out[k]) fail(`нужен --${k}`);
  if (!out.to === !out.into) fail('нужен ровно один из --to (новая ветка) и --into (страница в уже вынесенную ветку)');
  const slug = out.to || out.into;
  if (!/^[a-z0-9][a-z0-9-]*$/.test(slug)) fail(`${out.to ? '--to' : '--into'}: одна часть адреса латиницей, слитно (math, logic): «${slug}»`);
  out.hubRu = out.hubRu || out.ru.split('/').pop();
  out.hubEn = out.hubEn || out.en.split('/').pop();
  return out;
}

const posix = (p) => p.split(path.sep).join('/');
const lower = (s) => s.toLowerCase();
const slugOf = (p) => lower(p).replace(/\s+/g, '-');

// в содержании пропускается только служебная папка Obsidian; при поиске упоминаний по всему сайту — ещё SKIP_DIRS
function walk(dir, skip = new Set(['.obsidian']), out = []) {
  if (!fs.existsSync(dir)) return out;
  for (const e of fs.readdirSync(dir, { withFileTypes: true })) {
    if (skip.has(e.name)) continue;
    const full = path.join(dir, e.name);
    if (e.isDirectory()) walk(full, skip, out);
    else out.push(full);
  }
  return out;
}

// тот же хэш, что в tools/en-status.cjs: git hash-object при core.autocrlf=true
function blobHash(text) {
  const buf = Buffer.from(text.replace(/\r\n/g, '\n'), 'utf8');
  return crypto.createHash('sha1').update(`blob ${buf.length}\0`).update(buf).digest('hex');
}

function frontmatterField(text, name) {
  if (!text.replace(/^﻿/, '').startsWith('---')) return null;
  const m = text.match(new RegExp(`^${name}:\\s*(.+?)\\s*$`, 'm'));
  return m ? m[1].replace(/^["']|["']$/g, '') : null;
}

// что переносится и куда: папка, страница в новую ветку или страница в уже вынесенную ветку
function layout(opt) {
  const at = (root, rel) => path.join(root, ...rel.split('/'));
  const kind = (root, rel) => {
    const p = at(root, rel);
    if (fs.existsSync(p) && fs.statSync(p).isDirectory()) return 'folder';
    if (fs.existsSync(`${p}.md`)) return 'page';
    return null;
  };
  const kr = kind(RU, opt.ru), ke = kind(EN, opt.en);
  if (!kr) fail(`нет ни папки, ни страницы content/${opt.ru}`);
  if (!ke) fail(`нет ни папки, ни страницы content-en/${opt.en}`);
  if (kr !== ke) fail(`content/${opt.ru} — ${kr === 'folder' ? 'папка' : 'страница'}, а content-en/${opt.en} — ${ke === 'folder' ? 'папка' : 'страница'}`);
  if (kr === 'folder' && opt.into) fail('--into переносит страницу; папку направления выносит --to');
  const nameRu = opt.ru.split('/').pop(), nameEn = opt.en.split('/').pop();
  if (kr === 'folder') {
    return { kind: 'folder', srcRu: at(RU, opt.ru), srcEn: at(EN, opt.en), dstRu: path.join(RU, opt.to), dstEn: path.join(EN, opt.to),
      relRu: opt.to, relEn: opt.to, nameRu, nameEn };
  }
  if (opt.to) {
    return { kind: 'page', srcRu: `${at(RU, opt.ru)}.md`, srcEn: `${at(EN, opt.en)}.md`,
      dstRu: path.join(RU, opt.to, 'index.md'), dstEn: path.join(EN, opt.to, 'index.md'),
      relRu: `${opt.to}/index`, relEn: `${opt.to}/index`, nameRu, nameEn };
  }
  return { kind: 'into', srcRu: `${at(RU, opt.ru)}.md`, srcEn: `${at(EN, opt.en)}.md`,
    dstRu: path.join(RU, opt.into, `${nameRu}.md`), dstEn: path.join(EN, opt.into, `${nameEn}.md`),
    relRu: `${opt.into}/${nameRu}`, relEn: `${opt.into}/${nameEn}`, nameRu, nameEn };
}

// ---------- переписывание одного текста ----------

function makeRewriter(opt, L) {
  const fromRu = lower(opt.ru), fromEn = lower(opt.en);
  const hubs = L.kind === 'into' ? [] : [lower(opt.hubRu), lower(opt.hubEn)];
  // адреса страниц: прежний → новый (для href карточек главной)
  const hrefs = [[slugOf(opt.ru), slugOf(L.kind === 'folder' ? opt.to : L.kind === 'page' ? opt.to : L.relRu)],
    [slugOf(opt.en), slugOf(L.kind === 'folder' ? opt.to : L.kind === 'page' ? opt.to : L.relEn)]];
  const index = `${opt.to || opt.into}/index`;

  // таргет ссылки → новый таргет, или null, если ссылка не наша
  function retarget(target) {
    const t = target.trim().replace(/\.md$/i, '');
    const lt = lower(t);
    const pairs = [[fromRu, L.relRu], [fromEn, L.relEn]];
    for (const [from, dest] of pairs) {
      if (lt === from || lt === `${from}/index`) {
        const to = L.kind === 'folder' ? index : dest;
        return { to, kind: 'path', alias: t.split('/').filter((x) => lower(x) !== 'index').pop() };
      }
      if (L.kind === 'folder' && lt.startsWith(`${from}/`)) return { to: opt.to + t.slice(from.length), kind: 'path' };
    }
    if (hubs.includes(lt)) return { to: index, kind: 'hub', alias: t };
    return null;
  }

  function translation(v) {
    const lv = lower(v);
    if (L.kind === 'folder') return lv === fromRu || lv.startsWith(`${fromRu}/`) ? opt.to + v.slice(fromRu.length) : null;
    return lv === `${fromRu}.md` ? `${L.relRu}.md` : null;
  }

  return function rewrite(text, isEn) {
    const n = { path: 0, hub: 0, tr: 0, href: 0 };
    text = text.replace(/(!?)\[\[([^\]\n]*?)\]\]/g, (all, bang, inner, offset, whole) => {
      const pipe = inner.search(/\\?\|/);
      const head = pipe < 0 ? inner : inner.slice(0, pipe);
      let tail = pipe < 0 ? '' : inner.slice(pipe);
      const hash = head.indexOf('#');
      const target = hash < 0 ? head : head.slice(0, hash);
      const anchor = hash < 0 ? '' : head.slice(hash);
      const r = retarget(target);
      if (!r) return all;
      n[r.kind]++;
      // у ссылки без подписи показывался прежний таргет: подпись сохраняет прежний текст
      if (!tail && !bang && r.alias) {
        const lineStart = whole.lastIndexOf('\n', offset) + 1;
        const inTable = /^\s*\|/.test(whole.slice(lineStart, offset));
        tail = `${inTable ? '\\|' : '|'}${r.alias}`;
      }
      return `${bang}[[${r.to}${anchor}${tail}]]`;
    });
    if (isEn) {
      text = text.replace(/^(translationOf:\s*["']?)([^"'\r\n]*?)(["']?[ \t]*)$/m, (all, a, v, b) => {
        const to = translation(v);
        if (to == null) return all;
        n.tr++;
        return a + to + b;
      });
    }
    text = text.replace(/(href=")(\.{0,2}\/)?([^"]*)"/g, (all, a, rel, p) => {
      const lp = lower(p);
      for (const [s, to] of hrefs) {
        if (lp === s || lp.startsWith(`${s}#`) || (L.kind === 'folder' && lp.startsWith(`${s}/`))) {
          n.href++;
          return `${a}${rel || ''}${to}${p.slice(s.length)}"`;
        }
      }
      return all;
    });
    return { text, n };
  };
}

// ---------- план ----------

function plan(opt) {
  const L = layout(opt);
  const { srcRu, srcEn, dstRu, dstEn } = L;
  if (L.kind !== 'into') {
    for (const f of [path.join(RU, `${opt.to}.md`), path.join(EN, `${opt.to}.md`)]) {
      if (fs.existsSync(f)) fail(`${posix(path.relative(ROOT, f))} займёт тот же адрес, что и папка ветки`);
    }
  }

  // 1. на месте ветки — только сгенерированное (при --into — папка ветки есть, файла с тем же именем нет)
  const clear = [];
  if (L.kind === 'into') {
    for (const f of [dstRu, dstEn]) {
      if (!fs.existsSync(path.dirname(f))) fail(`нет папки ветки ${posix(path.relative(ROOT, path.dirname(f)))} — сначала вынести ветку`);
      if (fs.existsSync(f)) fail(`${posix(path.relative(ROOT, f))} уже есть`);
    }
  } else {
    for (const dst of [path.join(RU, opt.to), path.join(EN, opt.to)]) {
      if (!fs.existsSync(dst)) continue;
      const files = walk(dst);
      const foreign = files.filter((f) => {
        const rel = posix(path.relative(dst, f));
        if (f.endsWith('.md')) return !frontmatterField(fs.readFileSync(f, 'utf8'), 'generatedBy');
        return !rel.split('/').slice(0, -1).includes('assets');
      });
      if (foreign.length) {
        fail(`в ${posix(path.relative(ROOT, dst))} есть файлы, написанные не генератором:\n  ` +
          foreign.slice(0, 20).map((f) => posix(path.relative(ROOT, f))).join('\n  '));
      }
      clear.push({ dir: dst, count: files.length });
    }
  }

  // 2. новые тексты (читаются по прежним местам, пишутся по новым)
  const rewrite = makeRewriter(opt, L);
  const inside = (abs, dir) => abs === dir || abs.startsWith(dir + path.sep);
  const moveRu = (abs) => (L.kind === 'folder' ? (inside(abs, srcRu) ? path.join(dstRu, path.relative(srcRu, abs)) : abs) : (abs === srcRu ? dstRu : abs));
  const moveEn = (abs) => (L.kind === 'folder' ? (inside(abs, srcEn) ? path.join(dstEn, path.relative(srcEn, abs)) : abs) : (abs === srcEn ? dstEn : abs));
  // сгенерированное на месте новой ветки будет удалено — его не переписываем
  const doomed = (abs, root) => L.kind !== 'into' && inside(abs, path.join(root, opt.to));
  const edits = [];          // { from, to, text, n }
  const ruHash = new Map();  // прежний путь русской страницы относительно content → { old, now }
  const total = { path: 0, hub: 0, tr: 0, href: 0, blob: 0, staleKept: 0 };
  const ruFiles = walk(RU).filter((f) => f.endsWith('.md') && !doomed(f, RU));
  for (const f of ruFiles) {
    const old = fs.readFileSync(f, 'utf8');
    const { text, n } = rewrite(old, false);
    if (text !== old) {
      edits.push({ from: f, to: moveRu(f), text, n });
      ruHash.set(lower(posix(path.relative(RU, f))), { old: blobHash(old), now: blobHash(text) });
    }
  }
  const enFiles = walk(EN).filter((f) => f.endsWith('.md') && !doomed(f, EN));
  for (const f of enFiles) {
    const old = fs.readFileSync(f, 'utf8');
    let { text, n } = rewrite(old, true);
    // 3. отметка перевода
    const source = frontmatterField(old, 'translationOf');
    const stored = frontmatterField(old, 'sourceBlob');
    const h = source && ruHash.get(lower(source.replace(/\\/g, '/')));
    if (h && stored) {
      if (stored === h.old) {
        text = text.replace(/^(sourceBlob:\s*)\S+/m, `$1${h.now}`);
        n = { ...n, blob: 1 };
      } else total.staleKept++;
    }
    if (text !== old) edits.push({ from: f, to: moveEn(f), text, n });
  }
  for (const e of edits) for (const k of Object.keys(e.n)) total[k] += e.n[k];

  const count = (p) => (L.kind === 'folder' ? walk(p).length : 1);
  return { L, srcRu, srcEn, dstRu, dstEn, clear, edits, total, files: { ru: count(srcRu), en: count(srcEn) } };
}

// 4. оставшиеся упоминания; texts — новые тексты файлов, которые перенос перепишет (для пробного прогона)
function leftovers(opt, texts = new Map()) {
  const needles = [opt.ru, opt.en, slugOf(opt.ru), slugOf(opt.en)].map(lower);
  const out = [];
  for (const f of walk(ROOT, SKIP_DIRS)) {
    if (!TEXT_EXT.has(path.extname(f).toLowerCase())) continue;
    if (posix(path.relative(ROOT, f)) === 'tools/move-branch.cjs') continue;
    const lines = (texts.has(f) ? texts.get(f) : fs.readFileSync(f, 'utf8')).split('\n');
    lines.forEach((line, i) => {
      const l = lower(line);
      if (needles.some((s) => l.includes(s))) out.push(`${posix(path.relative(ROOT, f))}:${i + 1}: ${line.trim().slice(0, 160)}`);
    });
  }
  return out;
}

// ---------- выполнение ----------

function main() {
  const opt = parseArgs(process.argv.slice(2));
  const p = plan(opt);
  const rel = (a) => posix(path.relative(ROOT, a));
  const what = { folder: 'папка', page: 'страница → index.md новой ветки', into: 'страница в ветку' }[p.L.kind];
  console.log(`Ветка /${opt.to || opt.into}/: «${opt.ru}» · «${opt.en}» (${what})${opt.apply ? '' : '  (пробный прогон — ничего не меняется)'}`);
  for (const c of p.clear) console.log(`  удалить сгенерированное: ${rel(c.dir)} (${c.count} файлов; генератор соберёт заново)`);
  console.log(`  переименовать: ${rel(p.srcRu)} → ${rel(p.dstRu)} (${p.files.ru} файлов)`);
  console.log(`  переименовать: ${rel(p.srcEn)} → ${rel(p.dstEn)} (${p.files.en} файлов)`);
  const t = p.total;
  console.log(`  ссылки: по полному пути ${t.path}, на страницу направления ${t.hub}, translationOf ${t.tr}, href ${t.href} — в ${p.edits.length} файлах`);
  console.log(`  sourceBlob: перенесено ${t.blob} (страницы были актуальны); устаревших до переноса — ${t.staleKept}, остаются устаревшими`);
  if (opt.list) {
    for (const e of p.edits) {
      const parts = Object.entries(e.n).filter(([, v]) => v).map(([k, v]) => `${k} ${v}`).join(', ');
      console.log(`    ${rel(e.to)}  [${parts}]`);
    }
  }

  if (opt.apply) {
    for (const c of p.clear) fs.rmSync(c.dir, { recursive: true, force: true });
    const move = (a, b) => { fs.mkdirSync(path.dirname(b), { recursive: true }); fs.renameSync(a, b); };
    move(p.srcRu, p.dstRu);
    try { move(p.srcEn, p.dstEn); } catch (e) {
      fs.renameSync(p.dstRu, p.srcRu);
      fail(`не удалось переименовать ${rel(p.srcEn)} (${e.code}); русская ${p.L.kind === 'folder' ? 'папка возвращена' : 'страница возвращена'} на место, ссылки не тронуты`);
    }
    for (const e of p.edits) fs.writeFileSync(e.to, e.text, 'utf8');
    // родительские папки, оставшиеся пустыми после переноса
    for (const src of [p.srcRu, p.srcEn]) {
      let dir = path.dirname(src);
      while (dir !== RU && dir !== EN && fs.existsSync(dir) && !fs.readdirSync(dir).length) { fs.rmdirSync(dir); dir = path.dirname(dir); }
    }
    console.log('  выполнено.');
  }

  const left = opt.apply ? leftovers(opt) : leftovers(opt, new Map(p.edits.map((e) => [e.from, e.text])));
  if (left.length) {
    console.log(`\nОстанется упоминаний прежних путей: ${left.length} — их перенос не трогает, правятся руками:`);
    for (const l of left) console.log(`  ${l}`);
  } else console.log('\nУпоминаний прежних путей не останется.');
}

main();
