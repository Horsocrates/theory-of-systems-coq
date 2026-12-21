// Этап 2 «из Тома в Направления»: ведомость переноса и строй тем. Только читает страницы копии хранилища.
//   node "Книги/audit-common/tools/stage2-structure.cjs"          — пересчитать и записать два файла в данные/
//   node "Книги/audit-common/tools/stage2-structure.cjs" --check  — только посчитать и напечатать итог
// Читает: site/quartz/content/math/<направление>/<тема>.md (строки «Из тома — глава N.M, этот раздел»),
//         site/quartz/content/math/Том Математика/** (разделы второго уровня глав), site/math/taxonomy.yaml (outside).
// Пишет:  данные/этап2-ведомость-переноса.tsv — строка на раздел тома: где он стоит в направлениях или что он только в томе;
//         данные/этап2-строй-тем.md — темы в логическом порядке изложения и строй крупных тем. Руками эти файлы не правят.
const fs = require('fs'); const path = require('path');
const HERE = path.resolve(__dirname, '..').split(path.sep).join('/'); const REPO = path.resolve(HERE, '..', '..').split(path.sep).join('/');
const M = REPO + '/site/quartz/content/math/'; const TOMDIR = 'Том Математика'; const TOM = M + TOMDIR + '/'; const CHECK = process.argv.includes('--check');
const NL = String.fromCharCode(10), TAB = String.fromCharCode(9); const BIG = 10000;
const rd = (p) => fs.readFileSync(p, 'utf8').replace(/^\uFEFF/, '').replace(/\r/g, '');
const words = (t) => (t.match(/[A-Za-zА-Яа-яЁё0-9]+/g) || []).length;
const front = (t, k) => { const m = new RegExp('^' + k + ':\\s*"?(.*?)"?\\s*$', 'm').exec(t.slice(0, 1500)); return m ? m[1] : ''; };
const clean = (h) => h.replace(/\s+/g, ' ').trim();
const slug = (h) => h.toLowerCase().replace(/[^\p{L}\p{N}\s_-]/gu, '').trim().replace(/\s/g, '-'); // адрес раздела на странице главы
// ---- главы тома: разделы второго уровня
const chapters = new Map(); // rel -> { pos, label, heads: [{ line, title, words, level }] }
const addChapter = (rel, pos, label) => { const t = rd(TOM + rel); const L = t.split(NL); const fnAt = L.findIndex((l) => /^\[\^[^\]]+\]:/.test(l)); const end = fnAt < 0 ? L.length : fnAt; const heads = [];
  L.forEach((l, i) => { const m = /^(#{2,3})\s+(.*)$/.exec(l); if (m && i < end) heads.push({ line: i + 1, title: clean(m[2]), level: m[1].length }); });
  heads.forEach((h, k) => { let j = k + 1; while (j < heads.length && heads[j].level > h.level) j++; const stop = j < heads.length ? heads[j].line - 1 : end; h.stop = stop; h.words = words(L.slice(h.line, stop).join(NL)); });
  chapters.set(rel, { pos, label, heads }); };
for (const d of fs.readdirSync(TOM, { withFileTypes: true })) {
  if (d.isFile() && /^00 .*\.md$/.test(d.name)) addChapter(d.name, 0, 'введение');
  if (d.isDirectory()) { const p = parseInt(d.name, 10); for (const f of fs.readdirSync(TOM + d.name).filter((x) => /^\d\d .*\.md$/.test(x))) addChapter(d.name + '/' + f, p * 100 + parseInt(f, 10), p + '.' + parseInt(f, 10)); } }
// ---- страницы тем: какой раздел куда взят
const topics = []; const taken = new Map(); // rel -> Map(title -> [{ dir, slug, sub }])
for (const d of fs.readdirSync(M, { withFileTypes: true }).filter((e) => e.isDirectory() && e.name !== TOMDIR)) {
  const dirTitle = front(rd(M + d.name + '/index.md'), 'title');
  for (const f of fs.readdirSync(M + d.name).filter((x) => x.endsWith('.md') && x !== 'index.md')) { const t = rd(M + d.name + '/' + f); const L = t.split(NL); const topic = { dir: d.name, dirTitle, slug: f.replace(/\.md$/, ''), title: front(t, 'title'), words: 0, subs: [] }; let sub = null, h3 = '', cur = null;
    const close = (i) => { if (cur) { cur.words = words(L.slice(cur.from, i).join(NL)); sub.words += cur.words; topic.words += cur.words; cur = null; } };
    L.forEach((l, i) => { let m;
      if ((m = /^##\s+(.*)$/.exec(l))) { close(i); sub = { title: clean(m[1]), words: 0, secs: [] }; topic.subs.push(sub); }
      else if ((m = /^###\s+(.*)$/.exec(l))) h3 = clean(m[1]);
      else if ((m = /^\*Из тома — \[[^\]]*\]\(<math\/Том Математика\/([^>#]+)(?:#([^>]*))?>\)/.exec(l))) { close(i - 2); const rel = m[1]; const anchor = m[2] || ''; const ch = chapters.get(rel); if (!ch) throw new Error('нет главы: ' + rel);
        cur = { rel, title: h3, from: i + 1, pos: ch.pos, label: ch.label, words: 0 }; sub.secs.push(cur); if (!taken.has(rel)) taken.set(rel, new Map()); const mp = taken.get(rel); if (!mp.has(anchor)) mp.set(anchor, []); mp.get(anchor).push({ dir: d.name, dirTitle, slug: topic.slug, topic: topic.title, sub: sub.title }); }
      else if (/^\[\^[^\]]+\]:/.test(l)) close(i); });
    close(L.length); topic.total = words(t.replace(/^---[\s\S]*?\n---\n/, '').replace(/<nav[\s\S]*?<\/nav>/g, '').replace(/^\*Из тома — .*$/gm, '')); topics.push(topic); } }
// ---- outside
const tax = rd(REPO + '/site/math/taxonomy.yaml'); const outM = /^outside:\s*\[(.*)\]/m.exec(tax); const ROM = { I: 1, V: 5, X: 10 }; const rom = (s) => { let n = 0; for (let i = 0; i < s.length; i++) { const a = ROM[s[i]], b = ROM[s[i + 1]] || 0; n += a < b ? -a : a; } return n; };
const outside = (outM ? outM[1].split(',') : []).map((x) => { const m = /^\s*(00|[IVX]+\.\d+)\s+§(.*)$/.exec(x); if (!m) return null; const pos = m[1] === '00' ? 0 : rom(m[1].split('.')[0]) * 100 + parseInt(m[1].split('.')[1], 10); return { pos, start: clean(m[2]) }; }).filter(Boolean);
// ---- ведомость
const rows = []; let inTree = 0, frame = 0, about = 0, partly = 0, frameWords = 0, miss = 0;
for (const [rel, ch] of [...chapters].sort((a, b) => a[1].pos - b[1].pos)) { const mp = taken.get(rel) || new Map(); const used = new Set();
  for (const h of ch.heads) { const key = slug(h.title); const hit = mp.get(key); if (hit) { used.add(key); for (const x of hit) { rows.push([ch.label, rel, h.line, h.title, h.words, 'содержание', x.dirTitle, x.dir + '/' + x.slug, x.sub, '', 'в теме', '']); } inTree++; continue; }
    if (h.level !== 2) continue; const inner = ch.heads.filter((g) => g.level === 3 && g.line > h.line && g.line <= h.stop && mp.has(slug(g.title))).length;
    if (inner) { partly++; continue; }
    const isAbout = outside.some((o) => o.pos === ch.pos && h.title.startsWith(o.start));
    if (isAbout) { about++; rows.push([ch.label, rel, h.line, h.title, h.words, 'о самом томе', '', '', '', '', 'решить', '']); } else { frame++; frameWords += h.words; rows.push([ch.label, rel, h.line, h.title, h.words, 'обрамление', '', '', '', '', 'решить', '']); } }
  for (const k of mp.keys()) if (!used.has(k)) { miss++; if (CHECK) console.log('  без раздела в главе: ' + rel.slice(0, 40) + ' #' + k); } }
const head = ['глава', 'файл главы', 'строка', 'раздел', 'слов', 'вид', 'направление', 'страница темы', 'подтема', 'под-часть', 'порядок', 'судьба', 'основание'];
const tsv = [head, ...rows.map((r) => [...r.slice(0, 10), '', ...r.slice(10)])].map((r) => r.join(TAB)).join(NL) + NL;
// ---- логический порядок тем: по месту разделов темы в порядке изложения тома (медиана по словам)
for (const t of topics) { const secs = t.subs.flatMap((s) => s.secs).sort((a, b) => a.pos - b.pos); let acc = 0; t.median = secs.length ? secs[secs.length - 1].pos : 0; for (const s of secs) { acc += s.words; if (acc * 2 >= t.words) { t.median = s.pos; break; } } t.min = secs.length ? secs[0].pos : 0; t.max = secs.length ? secs[secs.length - 1].pos : 0; t.chaps = [...new Set(secs.map((s) => s.label))]; }
topics.sort((a, b) => a.median - b.median || a.min - b.min);
// обрамление главы — к теме, взявшей из главы больше всего слов
const share = new Map(); for (const t of topics) for (const s of t.subs.flatMap((x) => x.secs)) { const k = s.rel; if (!share.has(k)) share.set(k, new Map()); const mp = share.get(k); mp.set(t, (mp.get(t) || 0) + s.words); }
const frameOf = new Map(); for (const r of rows) if (r[5] === 'обрамление') { const mp = share.get(r[1]); if (!mp) continue; const top = [...mp].sort((a, b) => b[1] - a[1])[0][0]; const v = frameOf.get(top) || [0, 0]; v[0]++; v[1] += r[4]; frameOf.set(top, v); }
const lab = (p) => (p === 0 ? 'введение' : Math.floor(p / 100) + '.' + (p % 100)); const k = (n) => (n >= 1000 ? (Math.round(n / 100) / 10).toString().replace('.', ',') + ' тыс.' : String(n));
const md = ['# Этап 2: строй тем', '', 'Собрано скриптом `tools/stage2-structure.cjs`; руками не правится. Источник — страницы тем и главы тома в копии хранилища.', '',
  '**Итог.** Тем ' + topics.length + ', слов на их страницах ' + k(topics.reduce((a, t) => a + t.total, 0)) + '; крупных тем — ' + topics.filter((x) => x.total > BIG).length + '. Разделов тома в темах — ' + inTree + '; только в томе — ' + frame + ' разделов обрамления (' + k(frameWords) + ' слов) и ' + about + ' разделов о самом томе.', '',
  '## 1. Темы в логическом порядке изложения', '', 'Порядок — по месту разделов темы в порядке изложения тома: колонка «середина» — глава, на которую приходится середина текста темы. Это первое приближение; его уточняет карта зависимостей тем.', '',
  '| № | тема | направление | слов на странице | подтем | главы-источники | середина | крупная |', '|---|---|---|---|---|---|---|---|'];
topics.forEach((t, i) => md.push('| ' + [i + 1, '`' + t.dir + '/' + t.slug + '` ' + t.title, t.dirTitle, k(t.total), t.subs.length, t.chaps.length > 6 ? t.chaps.slice(0, 5).join(', ') + ' … ' + t.chaps[t.chaps.length - 1] + ' (' + t.chaps.length + ')' : t.chaps.join(', '), lab(t.median), t.total > BIG ? 'да' : ''].join(' | ') + ' |'));
md.push('', '## 2. Строй крупных тем', '', 'Тема крупнее ' + k(BIG) + ' слов делится на под-части по 3–8 тыс. слов (решение автора 480-А). Ниже — подтемы каждой такой темы с объёмом и главами-источниками: исходный материал для деления.');
for (const t of topics.filter((x) => x.total > BIG)) { const fr = frameOf.get(t) || [0, 0]; md.push('', '### ' + t.title + ' — `' + t.dir + '/' + t.slug + '`', '', 'Слов на странице ' + k(t.total) + ' (из них в сносках ' + k(t.total - t.words) + '); подтем ' + t.subs.length + '; глав-источников ' + t.chaps.length + '. Обрамление этих глав, которое сейчас только в томе: ' + fr[0] + ' разделов, ' + k(fr[1]) + ' слов.', '', '| подтема | слов | разделов тома | главы |', '|---|---|---|---|');
  for (const s of t.subs) md.push('| ' + [s.title.replace(/\|/g, '/'), k(s.words), s.secs.length, [...new Set(s.secs.map((x) => x.label))].join(', ')].join(' | ') + ' |'); }
const mdText = md.join(NL) + NL;
console.log('глав и введение: ' + chapters.size + '; тем: ' + topics.length + '; разделов в темах: ' + inTree + '; только в томе: обрамление ' + frame + ' (' + frameWords + ' слов), о самом томе ' + about + '; разделов, взятых частями: ' + partly + '; строк «Из тома» без раздела в главе: ' + miss + '; строк ведомости: ' + rows.length);
console.log('крупных тем: ' + topics.filter((x) => x.total > BIG).length + '; порядок: ' + topics.slice(0, 6).map((t) => t.slug).join(' → ') + ' → … → ' + topics.slice(-3).map((t) => t.slug).join(' → '));
if (!CHECK) { fs.writeFileSync(HERE + '/данные/этап2-ведомость-переноса.tsv', tsv); fs.writeFileSync(HERE + '/данные/этап2-строй-тем.md', mdText); console.log('записано: данные/этап2-ведомость-переноса.tsv, данные/этап2-строй-тем.md'); }
