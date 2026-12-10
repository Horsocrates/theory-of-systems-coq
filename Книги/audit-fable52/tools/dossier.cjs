// audit-fable52: досье одного файла формализации — всё, что аудит уже знает о нём, одним выводом.
// Запуск из корня репозитория:  node "Книги/audit-fable52/tools/dossier.cjs" src/foundation/Distinction.v
// Ничего не пишет; печатает Markdown в стандартный вывод.
const fs = require('fs');
const path = require('path');
const cp = require('child_process');
const NL = String.fromCharCode(10);
const TAB = String.fromCharCode(9);
const REPO = path.resolve(__dirname, '..', '..', '..').split(path.sep).join('/');
const PA = process.env.TOS_PA || 'C:/Users/abary/tos-audit-build/pa-all.tsv';
const file = (process.argv[2] || '').split(path.sep).join('/');
if (!file || !fs.existsSync(REPO + '/' + file)) { console.log('нет файла: ' + file); process.exit(1); }
const read = (p) => fs.readFileSync(p, 'utf8');
const lines = (s) => s.split(/\r?\n/);
const cut = (s, n) => { s = String(s == null ? '' : s).replace(/\s+/g, ' ').trim(); return s.length > n ? s.slice(0, n) + '…' : s; };
const base = file.split('/').pop();
const out = [];
const p = (...a) => out.push(...a);

p('# Досье файла `' + file + '`', '');

// --- строка реестра
try {
  const t = lines(read(REPO + '/Книги/audit-fable52/данные/files.tsv'));
  const h = t[0].split(TAB); const r = t.find((l) => l.split(TAB)[0] === file);
  if (r) { const c = r.split(TAB); p('## Реестр аудита', ''); h.forEach((k, i) => { if (i && c[i]) p('- ' + k + ': ' + c[i]); }); p(''); }
} catch (e) { p('(реестр не найден — запустить registry.cjs --write)', ''); }

// --- цена по компилятору
try {
  const rows = lines(read(PA)).filter((l) => l.split(TAB)[0] === file).map((l) => l.split(TAB));
  const open = rows.filter((c) => !/^Closed under/.test(c[4] || ''));
  p('## Цена по компилятору (`Print Assumptions`)', '', 'Объявлений: ' + rows.length + '; без допущений: ' + (rows.length - open.length) + '.');
  if (open.length) { p('', 'На допущениях:'); for (const c of open) p('- `' + c[3] + '` (' + c[2] + ', строка ' + c[1] + '): ' + cut(c[4], 200)); }
  p('');
} catch (e) { p('## Цена по компилятору', '', '(таблица допущений недоступна: ' + PA + ')', ''); }

// --- цена формулировки (type-price.cjs)
try {
  const rows = lines(read(REPO + '/Книги/audit-fable52/данные/type-price.tsv')).slice(1).filter(Boolean).map((l) => l.split(TAB)).filter((c) => c[0] === file || c[5] === file);
  if (rows.length) { p('## Цена формулировки', '', 'Компилятор считает цену доказательства. У этих утверждений доказательство без допущений, а формулировка называет определение, построенное на аксиоме:', '');
    for (const c of rows) p('- `' + c[3] + '` (' + c[0].split('/').pop() + ') — в формулировке `' + c[4] + '` из ' + c[5].split('/').pop() + ', построено на: ' + c[6]); p(''); }
} catch (e) { /* таблицы нет */ }

// --- аналитическая база
for (const sh of fs.readdirSync(REPO + '/docs/database').filter((x) => x.endsWith('.json') && x !== 'tom-links.json')) {
  let a; try { a = JSON.parse(read(REPO + '/docs/database/' + sh)); } catch (e) { continue; }
  if (!Array.isArray(a)) continue;
  const c = a.find((x) => x.path === file); if (!c) continue;
  p('## Карточка аналитической базы (№ ' + c.num + ', ' + sh + ')', '',
    'Это прежнее описание: часть его могла устареть после правок аудита — сверять с файлом.', '',
    '- заголовок: ' + cut(c.title, 300), '- тема: ' + cut(c.topic, 400), '- роль: ' + cut(c.role, 300), '- классический аналог: ' + cut(c.classical_counterpart, 400),
    '- оценка: ' + (c.uniqueness ? c.uniqueness.score + ' (' + c.uniqueness.level + ')' : '—'),
    '- что ново (claim): ' + cut(c.uniqueness && c.uniqueness.claim, 900), '- оговорка (caveat): ' + cut(c.uniqueness && c.uniqueness.caveat, 1500),
    '- ключевые леммы: ' + cut(JSON.stringify(c.key_lemmas || []), 600), '- заметки аудита (notes): ' + cut(typeof c.notes === 'string' ? c.notes : JSON.stringify(c.notes || ''), 2500), '');
}

// --- том
try {
  const links = JSON.parse(read(REPO + '/docs/database/tom-links.json')).filter((x) => x.file === file);
  p('## Том «Математика»: записи ведомости (' + links.length + ')', '');
  const byCh = new Map(); for (const x of links) (byCh.get(x.chapter) || byCh.set(x.chapter, []).get(x.chapter)).push(x);
  let shown = 0; const CAP = 45;
  for (const [ch, arr] of byCh) {
    p('- **' + ch.replace(/\.md$/, '') + '** — ' + arr.length + ':');
    const names = new Map(); for (const x of arr) { const k = x.theorem || '(без имени)'; if (!names.has(k)) names.set(k, x); }
    for (const [k, x] of names) { if (shown >= CAP) break; shown++; p('  - `' + k + '`' + (x.page_price ? ' — цена на странице: ' + cut(x.page_price, 80) : '') + (x.verdict && x.verdict !== 'ok' ? ' — вердикт ' + x.verdict : '') + (x.note ? ' — ' + cut(x.note, 220) : '')); }
  }
  if (links.length && shown >= CAP) p('', '(показаны первые ' + CAP + ' имён; полные записи — `docs/database/tom-links.json`)');
  p('');
} catch (e) { /* базы нет */ }

// --- находки двух чтений слоя foundation
if (file.startsWith('src/foundation/')) {
  const A = REPO + '/Книги/Аудит-foundation/';
  const rows = [];
  for (const [f, nm] of [[A + 'чтение-блока/находки.tsv', 'чтение блока сайта'], [A + 'чтение-законы-2/находки.tsv', 'второе чтение']]) {
    try { for (const l of lines(read(f)).slice(1)) { const c = l.split(TAB); if (c[0] === base) rows.push({ nm, c }); } } catch (e) { /* нет */ }
  }
  p('## Находки чтения (' + rows.length + ')', '', 'Находки записаны до исправлений; что исправлено — в журнале шагов и в истории ниже. В карточку находки не переносятся: карточка описывает файл, каков он сейчас.', '');
  for (const r of rows) p('- [' + r.nm + ', группа ' + (r.c[7] || '') + '] ' + cut(r.c[2], 80) + ' · строки ' + cut(r.c[3], 60) + ' · ' + cut(r.c[4], 200) + ' · вес: ' + cut(r.c[5], 30));
  p('');
}

// --- история правок аудита
try {
  const log = cp.execFileSync('git', ['-c', 'core.quotepath=false', 'log', '--since=2026-11-11', '--date=short', '--format=%h|%ad|%s', '--follow', '--', file], { cwd: REPO, encoding: 'utf8' });
  const ls = lines(log).filter(Boolean);
  p('## История с начала аудита (' + ls.length + ' коммитов)', '');
  for (const l of ls.slice(0, 14)) { const [h, d, ...s] = l.split('|'); p('- ' + d + ' `' + h + '` ' + cut(s.join('|'), 230)); }
  p('');
} catch (e) { /* истории нет */ }

// --- свод результатов
try {
  const H = lines(read(REPO + '/Книги/HIGHLIGHTS.md')); let cur = ''; const hit = new Map();
  for (const l of H) { const m = l.match(/^## (H\d+)\b(.*)$/); if (m) { cur = m[1] + cut(m[2], 140); continue; } if (cur && l.includes(base.replace(/\.v$/, ''))) hit.set(cur, true); }
  p('## Свод результатов (`Книги/HIGHLIGHTS.md`)', '', hit.size ? 'Имя файла встречается в тексте записей (это ещё не значит, что файл входит в опору записи — смотреть перечень файлов самой записи):' + NL + NL + [...hit.keys()].map((k) => '- ' + k).join(NL) : 'Файл в записях свода не назван.', '');
} catch (e) { /* свода нет */ }

// --- связи
try {
  const s = JSON.parse(read(REPO + '/Книги/audit-fable52/данные/stat.json'));
  const on = (s.restOn || []).find((x) => x.file === file);
  if (on) p('## Связи', '', 'На файл опираются прочитанные аудитом файлы: ' + on.n + '.', '');
} catch (e) { /* нет */ }

console.log(out.join(NL));
