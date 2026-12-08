#!/usr/bin/env node
// translation-check.cjs — сверка перевода раздела /math/ (слово автора 08.12.2026: «проверяй по переводу»).
//
//   node tools/math/translation-check.cjs [--repo <репозиторий формализации>]
//
// Пишет site/math/translation-check.md в репозитории формализации (как у math-cards.cjs: --repo, иначе TOS_REPO
// или папка рядом) и печатает итог. Сверяет:
//   - пары страниц ветки: у каждой английской — translationOf на существующую русскую, у каждой русской — пара;
//   - строки интерфейса генератора: ключи S.ru и S.en в render.cjs;
//   - меню раздела content/math/menu.json: у каждого пункта английская подпись, у пункта-ссылки — английский адрес;
//   - имена в обратных кавычках (файлы и объявления; формулы не считаются) по каждой паре страниц — тем же способом,
//     каким чат аудита тома сверял перевод разделов.
// Страницы базы /math/db/ не сверяются: обе их версии генератор пишет из одних данных.
// Код выхода 0 и при найденных расхождениях: это отчёт, не проверка выпуска.

'use strict';
const fs = require('fs');
const path = require('path');
const render = require('./render.cjs');

const QUARTZ = path.resolve(__dirname, '..', '..');
const DEFAULT_REPO = path.resolve(QUARTZ, '..', 'OneDrive', 'Desktop', 'theory-of-systems-coq');
const OUT = 'site/math/translation-check.md';
const VOLUME = 'math/Том Математика/';

function parseArgs(argv) {
  const o = {};
  for (let i = 0; i < argv.length; i++) if (argv[i] === '--repo') o.repo = argv[++i];
  return o;
}
const posix = (p) => p.split(path.sep).join('/');
function walk(dir) {
  if (!fs.existsSync(dir)) return [];
  return fs.readdirSync(dir, { withFileTypes: true }).flatMap((e) => {
    const p = path.join(dir, e.name);
    if (e.isDirectory()) return e.name === 'db' && path.basename(dir) === 'math' ? [] : walk(p);
    return e.name.endsWith('.md') ? [p] : [];
  });
}
function field(text, key) {
  const head = text.match(/^---\r?\n([\s\S]*?)\r?\n---/);
  if (!head) return null;
  const line = head[1].split(/\r?\n/).find((l) => l.startsWith(`${key}:`));
  return line ? line.slice(key.length + 1).trim().replace(/^"|"$/g, '') : null;
}
// Имена в обратных кавычках: файлы и объявления (буквы, цифры, _, точка, штрих), без шапки и блоков кода.
function names(text) {
  const body = text.replace(/^---\r?\n[\s\S]*?\r?\n---\r?\n/, '').replace(/```[\s\S]*?```/g, '');
  const out = new Set();
  for (const m of body.matchAll(/`([^`\n]{1,120})`/g)) {
    const s = m[1].trim();
    if (/^[A-Za-z_][\w.'’]*$/.test(s)) out.add(s);
  }
  return out;
}
const today = () => new Date().toISOString().slice(0, 10);
const code = (xs) => xs.map((x) => `\`${x}\``).join(', ');

function main() {
  const opts = parseArgs(process.argv.slice(2));
  const repo = path.resolve(opts.repo || process.env.TOS_REPO || DEFAULT_REPO);
  if (!fs.existsSync(path.join(repo, '.git'))) { console.error(`Репозиторий формализации не найден: ${repo} (укажите --repo или TOS_REPO).`); return 2; }

  // 1. пары страниц
  const ruRoot = path.join(QUARTZ, 'content'), enRoot = path.join(QUARTZ, 'content-en');
  const ru = new Map(walk(path.join(ruRoot, 'math')).map((p) => [posix(path.relative(ruRoot, p)), p]));
  const en = walk(path.join(enRoot, 'math'));
  const pair = new Map();
  const noOf = [], badOf = [];
  for (const p of en) {
    const rel = posix(path.relative(enRoot, p));
    const of = field(fs.readFileSync(p, 'utf8'), 'translationOf');
    if (!of) noOf.push(rel);
    else if (!ru.has(of)) badOf.push(`${rel} → ${of}`);
    else pair.set(of, { p, rel });
  }
  const noEn = [...ru.keys()].filter((k) => !pair.has(k));

  // 2. строки интерфейса
  const kr = Object.keys(render.S.ru), ke = Object.keys(render.S.en);
  const missEn = kr.filter((k) => !ke.includes(k)), extraEn = ke.filter((k) => !kr.includes(k));

  // 3. меню
  const menuPath = path.join(ruRoot, 'math', 'menu.json');
  let menuItems = 0;
  const menuNoLabel = [], menuNoUrl = [];
  if (fs.existsSync(menuPath)) {
    const visit = (e) => {
      menuItems++;
      if (!e.en) menuNoLabel.push(e.ru);
      if (e.url && !e.url_en) menuNoUrl.push(e.ru);
      (e.items || []).forEach(visit);
    };
    JSON.parse(fs.readFileSync(menuPath, 'utf8')).groups.forEach(visit);
  }

  // 4. имена по парам
  const rows = [];
  for (const [k, ruP] of ru) {
    const e = pair.get(k);
    if (!e) continue;
    const ruText = fs.readFileSync(ruP, 'utf8');
    const a = names(ruText), b = names(fs.readFileSync(e.p, 'utf8'));
    const onlyRu = [...a].filter((x) => !b.has(x)).sort(), onlyEn = [...b].filter((x) => !a.has(x)).sort();
    if (onlyRu.length || onlyEn.length) rows.push({ k, en: e.rel, gen: !!field(ruText, 'generatedBy'), onlyRu, onlyEn });
  }
  const vol = rows.filter((r) => r.k.startsWith(VOLUME)), gen = rows.filter((r) => r.gen), other = rows.filter((r) => !r.gen && !r.k.startsWith(VOLUME));
  const sum = (rs, f) => rs.reduce((s, r) => s + r[f].length, 0);
  const parts = new Map();
  for (const r of vol) {
    const part = r.k.slice(VOLUME.length).split('/')[0];
    const t = parts.get(part) || { pages: 0, ru: 0, en: 0 };
    t.pages++; t.ru += r.onlyRu.length; t.en += r.onlyEn.length;
    parts.set(part, t);
  }

  const head = (() => { try { return require('child_process').execFileSync('git', ['-C', repo, 'rev-parse', '--short', 'HEAD'], { encoding: 'utf8' }).trim(); } catch (e) { return 'HEAD'; } })();
  const L = [
    '# Сверка перевода раздела /math/',
    '',
    `Собирает \`node tools/math/translation-check.cjs\` в копии сайта (последний прогон — ${today()}, хранилище на \`${head}\`); руками`,
    'не править. Слово автора 08.12.2026: «проверяй по переводу». Строй английских страниц — тот же, что у русских',
    '(основа — русский текст); здесь сверено, совпадает ли и содержание по именам.',
    '',
    '## Строй',
    '',
    `- Страниц ветки (без базы /math/db/): русских ${ru.size}, английских ${en.length}, в паре ${pair.size}.`
      + `${noOf.length ? ` Английских без translationOf: ${noOf.length} (${noOf.join(', ')}).` : ''}`
      + `${badOf.length ? ` translationOf на несуществующую страницу: ${badOf.length} (${badOf.join('; ')}).` : ''}`
      + `${noEn.length ? ` Русских без английской пары: ${noEn.length} (${noEn.join(', ')}).` : ' Русских без пары нет.'}`,
    `- Строки интерфейса генератора (render.cjs): русских ${kr.length}, английских ${ke.length}`
      + `${missEn.length ? `; нет по-английски: ${missEn.join(', ')}` : ''}${extraEn.length ? `; лишние в английском: ${extraEn.join(', ')}` : ''}${missEn.length || extraEn.length ? '.' : ' — совпадают.'}`,
    `- Меню раздела (content/math/menu.json): пунктов ${menuItems}`
      + `${menuNoLabel.length ? `; без английской подписи: ${menuNoLabel.join(', ')}` : ''}${menuNoUrl.length ? `; без английского адреса: ${menuNoUrl.join(', ')}` : ''}`
      + `${menuNoLabel.length || menuNoUrl.length ? '.' : ' — у всех английская подпись и адрес.'}`,
    '',
    '## Имена в обратных кавычках',
    '',
    `Различаются ${rows.length} пар из ${pair.size}: глав тома ${vol.length} (только в русском — ${sum(vol, 'onlyRu')} имён, только в`,
    `английском — ${sum(vol, 'onlyEn')}), страниц направлений и тем ${gen.length} (только в русском — ${sum(gen, 'onlyRu')}, только в английском —`,
    `${sum(gen, 'onlyEn')})${other.length ? `, других страниц ${other.length}` : ''}. Страницы направлений и тем собраны из глав тома и повторяют их расхождения:`,
    'править нужно главы, страницы тем подхватят правку при сборке (`topics.cjs build`).',
    '',
    '«Только в русском» — английский текст неполон: глава переведена с более раннего русского текста. «Только в',
    'английском» — имени нет в русском тексте: прежнее имя, которое формализация с тех пор переименовала, или место,',
    'которое русский текст после вычитки называет иначе; такие места проверять первыми.',
    '',
    '### По частям тома',
    '',
    '| Часть | глав с расхождением | только в русском | только в английском |',
    '|---|---:|---:|---:|',
    ...[...parts.entries()].map(([p, t]) => `| ${p} | ${t.pages} | ${t.ru} | ${t.en} |`),
    '',
    '### Главы тома',
    '',
  ];
  for (const r of vol) {
    L.push(`#### ${r.k.slice(VOLUME.length).replace(/\.md$/, '')}`, '', `Английская глава: \`${r.en}\`.`, '');
    if (r.onlyEn.length) L.push(`- только в английском (${r.onlyEn.length}): ${code(r.onlyEn)}`);
    if (r.onlyRu.length) L.push(`- только в русском (${r.onlyRu.length}): ${code(r.onlyRu)}`);
    L.push('');
  }
  if (gen.length || other.length) {
    L.push('### Страницы направлений, тем и другие', '', '| страница | только в русском | только в английском |', '|---|---:|---:|');
    for (const r of [...gen, ...other]) L.push(`| ${r.k} | ${r.onlyRu.length} | ${r.onlyEn.length} |`);
    L.push('');
  }
  const out = path.join(repo, OUT);
  fs.writeFileSync(out, L.join('\n'), 'utf8');
  console.log(`Пары: русских ${ru.size}, английских ${en.length}, в паре ${pair.size}; без пары — русских ${noEn.length}, английских ${noOf.length + badOf.length}.`);
  console.log(`Строки интерфейса: ${kr.length} / ${ke.length}${missEn.length || extraEn.length ? ' — РАСХОЖДЕНИЕ' : ' — совпадают'}. Меню: пунктов ${menuItems}, без английского — ${menuNoLabel.length + menuNoUrl.length}.`);
  console.log(`Имена: различаются ${rows.length} пар из ${pair.size} — глав тома ${vol.length} (только RU ${sum(vol, 'onlyRu')}, только EN ${sum(vol, 'onlyEn')}), страниц направлений и тем ${gen.length}.`);
  console.log(`Записано: ${OUT}`);
  return 0;
}

if (require.main === module) process.exitCode = main();
module.exports = { names, field };
