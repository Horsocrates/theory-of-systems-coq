#!/usr/bin/env node
// move-branch.cjs — выносит направление библиотеки на собственную ветку сайта: /math/, позже /logic/ и другие.
//
//   node tools/move-branch.cjs --ru "Библиотека/Направления/Математика" --en "Library/Branches/Mathematics" --to math
//        пробный прогон: печатает, что будет сделано, и ничего не меняет (--list — ещё и по файлам)
//   node tools/move-branch.cjs ... --apply
//        выполняет перенос
//
// Шаги:
//  1. content/<ru> → content/<to>, content-en/<en> → content-en/<to> (переименование папок).
//     Если content/<to> или content-en/<to> уже есть, в них должны быть только сгенерированные страницы
//     (generatedBy во фронтматтере) и файлы в папках assets — их скрипт удаляет: генератор соберёт их заново.
//     Любой другой файл — отказ.
//  2. Ссылки во всех .md в content/ и content-en/:
//     [[<ru>/…  → [[<to>/…          [[<en>/…  → [[<to>/…
//     [[<ru>]], [[<ru>|…]], [[<ru>#…]] (и так же <en>) → [[<to>/index…]]
//     короткие ссылки на страницу направления — [[<имя>]], [[<имя>|…]], [[<имя>#…]], где <имя> — последняя
//       часть пути (Математика, Mathematics; иначе — --hub-ru, --hub-en) → [[<to>/index…|<прежний текст>]]
//     translationOf: "<ru>/…  → translationOf: "<to>/…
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
  const keys = { '--ru': 'ru', '--en': 'en', '--to': 'to', '--hub-ru': 'hubRu', '--hub-en': 'hubEn' };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === '--apply') out.apply = true;
    else if (a === '--list') out.list = true;
    else if (keys[a]) {
      const v = argv[++i];
      if (v == null || v.startsWith('--')) fail(`${a}: нужно значение`);
      out[keys[a]] = v.replace(/\\/g, '/').replace(/^\/+|\/+$/g, '');
    } else fail(`неизвестный аргумент: ${a}`);
  }
  for (const k of ['ru', 'en', 'to']) if (!out[k]) fail(`нужен --${k}`);
  if (!/^[a-z0-9][a-z0-9-]*$/.test(out.to)) fail(`--to: одна часть адреса латиницей, слитно (math, logic): «${out.to}»`);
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

// ---------- переписывание одного текста ----------

function makeRewriter(opt) {
  const fromRu = lower(opt.ru), fromEn = lower(opt.en);
  const hubs = [lower(opt.hubRu), lower(opt.hubEn)];
  const slugs = [slugOf(opt.ru), slugOf(opt.en)];
  const index = `${opt.to}/index`;

  // таргет ссылки → новый таргет, или null, если ссылка не наша
  function retarget(target) {
    const t = target.trim().replace(/\.md$/i, '');
    const lt = lower(t);
    for (const from of [fromRu, fromEn]) {
      if (lt === from || lt === `${from}/index`) return { to: index, kind: 'path', alias: t.split('/').filter((x) => lower(x) !== 'index').pop() };
      if (lt.startsWith(`${from}/`)) return { to: opt.to + t.slice(from.length), kind: 'path' };
    }
    if (hubs.includes(lt)) return { to: index, kind: 'hub', alias: t };
    return null;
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
        const lv = lower(v);
        if (lv === fromRu || lv.startsWith(`${fromRu}/`)) { n.tr++; return a + opt.to + v.slice(fromRu.length) + b; }
        return all;
      });
    }
    text = text.replace(/(href=")(\.{0,2}\/)?([^"]*)"/g, (all, a, rel, p) => {
      const lp = lower(p);
      for (const s of slugs) {
        if (lp === s || lp.startsWith(`${s}/`)) { n.href++; return `${a}${rel || ''}${opt.to}${p.slice(s.length)}"`; }
      }
      return all;
    });
    return { text, n };
  };
}

// ---------- план ----------

function plan(opt) {
  const srcRu = path.join(RU, ...opt.ru.split('/'));
  const srcEn = path.join(EN, ...opt.en.split('/'));
  const dstRu = path.join(RU, opt.to);
  const dstEn = path.join(EN, opt.to);
  if (!fs.existsSync(srcRu)) fail(`нет папки ${posix(path.relative(ROOT, srcRu))}`);
  if (!fs.existsSync(srcEn)) fail(`нет папки ${posix(path.relative(ROOT, srcEn))}`);
  for (const f of [path.join(RU, `${opt.to}.md`), path.join(EN, `${opt.to}.md`)]) {
    if (fs.existsSync(f)) fail(`${posix(path.relative(ROOT, f))} займёт тот же адрес, что и папка ветки`);
  }

  // 1. на месте ветки — только сгенерированное
  const clear = [];
  for (const dst of [dstRu, dstEn]) {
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

  // 2. новые тексты (читаются по прежним местам, пишутся по новым)
  const rewrite = makeRewriter(opt);
  const moveRu = (abs) => (abs === srcRu || abs.startsWith(srcRu + path.sep) ? path.join(dstRu, path.relative(srcRu, abs)) : abs);
  const moveEn = (abs) => (abs === srcEn || abs.startsWith(srcEn + path.sep) ? path.join(dstEn, path.relative(srcEn, abs)) : abs);
  const edits = [];          // { from, to, text, n }
  const ruHash = new Map();  // прежний путь русской страницы относительно content → { old, now }
  const total = { path: 0, hub: 0, tr: 0, href: 0, blob: 0, staleKept: 0 };
  const ruFiles = walk(RU).filter((f) => f.endsWith('.md') && !(f === dstRu || f.startsWith(dstRu + path.sep)));
  for (const f of ruFiles) {
    const old = fs.readFileSync(f, 'utf8');
    const { text, n } = rewrite(old, false);
    if (text !== old) {
      edits.push({ from: f, to: moveRu(f), text, n });
      ruHash.set(lower(posix(path.relative(RU, f))), { old: blobHash(old), now: blobHash(text) });
    }
  }
  const enFiles = walk(EN).filter((f) => f.endsWith('.md') && !(f === dstEn || f.startsWith(dstEn + path.sep)));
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

  return { srcRu, srcEn, dstRu, dstEn, clear, edits, total, files: { ru: walk(srcRu).length, en: walk(srcEn).length } };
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
  console.log(`Ветка /${opt.to}/: «${opt.ru}» · «${opt.en}»${opt.apply ? '' : '  (пробный прогон — ничего не меняется)'}`);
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
    fs.renameSync(p.srcRu, p.dstRu);
    try { fs.renameSync(p.srcEn, p.dstEn); } catch (e) {
      fs.renameSync(p.dstRu, p.srcRu);
      fail(`не удалось переименовать ${rel(p.srcEn)} (${e.code}); русская папка возвращена на место, ссылки не тронуты`);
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
