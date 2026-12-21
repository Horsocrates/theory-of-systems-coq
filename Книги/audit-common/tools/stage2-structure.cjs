// Этап 2 «из Тома в Направления»: ведомость переноса и строй тем. Только читает страницы копии хранилища.
//   node "Книги/audit-common/tools/stage2-structure.cjs"          — пересчитать и записать два файла в данные/
//   node "Книги/audit-common/tools/stage2-structure.cjs" --check  — только посчитать и напечатать итог
// Читает: site/quartz/content/math/<направление>/<тема>.md (строки «Из тома — глава N.M, этот раздел»),
//         site/quartz/content/math/Том Математика/** (главы), site/math/taxonomy.yaml (outside).
// Пишет:  данные/этап2-ведомость-переноса.tsv — строка на каждый блок текста главы: где он стоит в направлениях или что он
//         только в томе; данные/этап2-строй-тем.md — темы в логическом порядке изложения и строй крупных тем.
//         Руками эти файлы не правят.
// Блок — раздел второго уровня; раздел, взятый в темы частями или не взятый вовсе, даёт строку на своё начало и на каждый
// подраздел третьего уровня; текст главы до первого раздела — строка «вступление главы». Каждая строка текста главы до
// сносок принадлежит ровно одному блоку (проверяется). Раздел узнаётся по адресу на странице главы (с номером повтора),
// а не по заголовку. Сверено с чатом сборщика сайта 21.12.2026.
const fs = require('fs'); const path = require('path');
const HERE = path.resolve(__dirname, '..').split(path.sep).join('/'); const REPO = path.resolve(HERE, '..', '..').split(path.sep).join('/');
const M = REPO + '/site/quartz/content/math/'; const TOMDIR = 'Том Математика'; const TOM = M + TOMDIR + '/'; const CHECK = process.argv.includes('--check');
const NL = String.fromCharCode(10), TAB = String.fromCharCode(9); const BIG = 10000;
const rd = (p) => fs.readFileSync(p, 'utf8').replace(/^\uFEFF/, '').replace(/\r/g, '');
const words = (t) => (t.match(/[A-Za-zА-Яа-яЁё0-9]+/g) || []).length;
const front = (t, k) => { const m = new RegExp('^' + k + ':\\s*"?(.*?)"?\\s*$', 'm').exec(t.slice(0, 1500)); return m ? m[1] : ''; };
const clean = (h) => h.replace(/\s+/g, ' ').trim();
const slug = (h) => h.toLowerCase().replace(/[^\p{L}\p{N}\s_-]/gu, '').trim().replace(/\s/g, '-'); // адрес раздела на странице главы
const refsOf = (t) => new Set((t.replace(/^\[\^[^\]]+\]:/gm, '').match(/\[\^[^\]]+\]/g) || [])); // «[^6]:» посреди строки — ссылка
// ---- главы тома
const chapters = new Map(); // rel -> { pos, label, L, body0, end, heads, fn: Map(метка -> слов) }
const addChapter = (rel, pos, label) => { const t = rd(TOM + rel); const L = t.split(NL); let body0 = 0; if (L[0] === '---') { body0 = L.indexOf('---', 1) + 1; }
  const fnAt = L.findIndex((l) => /^\[\^[^\]]+\]:/.test(l)); const end = fnAt < 0 ? L.length : fnAt; const heads = []; const seen = new Map(); let fence = false;
  L.forEach((l, i) => { if (/^(```|~~~)/.test(l)) fence = !fence; const m = fence ? null : /^(#{1,6})\s+(.*)$/.exec(l); if (!m || i < body0 || i >= end) return; const s = slug(clean(m[2])); const n = seen.get(s) || 0; seen.set(s, n + 1); heads.push({ line: i + 1, title: clean(m[2]), level: m[1].length, anchor: n ? s + '-' + n : s }); });
  const fn = new Map(); let cur = null; for (let i = end; i < L.length; i++) { const m = /^(\[\^[^\]]+\]):/.exec(L[i]); if (m) { cur = m[1]; fn.set(cur, 0); } if (cur) fn.set(cur, fn.get(cur) + words(L[i])); }
  chapters.set(rel, { pos, label, L, body0, end, heads: heads.filter((h) => h.level === 2 || h.level === 3), fn }); };
for (const d of fs.readdirSync(TOM, { withFileTypes: true })) {
  if (d.isFile() && /^00 .*\.md$/.test(d.name)) addChapter(d.name, 0, 'введение');
  if (d.isDirectory()) { const p = parseInt(d.name, 10); for (const f of fs.readdirSync(TOM + d.name).filter((x) => /^\d\d .*\.md$/.test(x))) addChapter(d.name + '/' + f, p * 100 + parseInt(f, 10), p + '.' + parseInt(f, 10)); } }
// ---- страницы тем: какой раздел куда взят
const topics = []; const taken = new Map(); let fromLines = 0; // rel -> Map(адрес -> [{ dir, slug, sub }])
for (const d of fs.readdirSync(M, { withFileTypes: true }).filter((e) => e.isDirectory() && e.name !== TOMDIR)) {
  const dirTitle = front(rd(M + d.name + '/index.md'), 'title');
  for (const f of fs.readdirSync(M + d.name).filter((x) => x.endsWith('.md') && x !== 'index.md')) { const t = rd(M + d.name + '/' + f); const L = t.split(NL); const topic = { dir: d.name, dirTitle, slug: f.replace(/\.md$/, ''), title: front(t, 'title'), words: 0, subs: [] }; let sub = null, cur = null;
    const close = (i) => { if (cur) { cur.words = words(L.slice(cur.from, i).join(NL)); sub.words += cur.words; topic.words += cur.words; cur = null; } };
    L.forEach((l, i) => { let m;
      if ((m = /^##\s+(.*)$/.exec(l))) { close(i); sub = { title: clean(m[1]), words: 0, secs: [] }; topic.subs.push(sub); }
      else if ((m = /^\*Из тома — \[[^\]]*\]\(<math\/Том Математика\/([^>#]+)(?:#([^>]*))?>\)/.exec(l))) { close(i - 2); fromLines++; const rel = m[1]; const anchor = m[2] || ''; const ch = chapters.get(rel); if (!ch) throw new Error('нет главы: ' + rel);
        cur = { rel, from: i + 1, pos: ch.pos, label: ch.label, words: 0 }; sub.secs.push(cur); if (!taken.has(rel)) taken.set(rel, new Map()); const mp = taken.get(rel); if (!mp.has(anchor)) mp.set(anchor, []); mp.get(anchor).push({ dir: d.name, dirTitle, slug: topic.slug, topic: topic.title, sub: sub.title }); }
      else if (/^\[\^[^\]]+\]:/.test(l)) close(i); });
    close(L.length); topic.total = words(t.replace(/^---[\s\S]*?\n---\n/, '').replace(/<nav[\s\S]*?<\/nav>/g, '').replace(/^\*Из тома — .*$/gm, '')); topics.push(topic); } }
// ---- outside
const tax = rd(REPO + '/site/math/taxonomy.yaml'); const outM = /^outside:\s*\[(.*)\]/m.exec(tax); const ROM = { I: 1, V: 5, X: 10 }; const rom = (s) => { let n = 0; for (let i = 0; i < s.length; i++) { const a = ROM[s[i]], b = ROM[s[i + 1]] || 0; n += a < b ? -a : a; } return n; };
const outside = (outM ? outM[1].split(',') : []).map((x) => { const m = /^\s*(00|[IVX]+\.\d+)\s+§(.*)$/.exec(x); if (!m) return null; const pos = m[1] === '00' ? 0 : rom(m[1].split('.')[0]) * 100 + parseInt(m[1].split('.')[1], 10); return { pos, start: clean(m[2]) }; }).filter(Boolean);
// ---- ведомость: блоки главы
const rows = []; const S = { content: 0, places: 0, frame: 0, frameWords: 0, about: 0, lead: 0, leadWords: 0, twice: 0, uncovered: 0, miss: 0 }; const frameRefs = [];
for (const [rel, ch] of [...chapters].sort((a, b) => a[1].pos - b[1].pos)) { const mp = taken.get(rel) || new Map(); const used = new Set(); const cover = new Array(ch.end).fill(0); const contentRefs = new Set(); const frRefs = new Set();
  const text = (a, b) => ch.L.slice(a, b).join(NL); // строки с a+1 по b
  const push = (h, from, to, vid, hits, note, title) => { for (let i = from; i < to; i++) cover[i]++; const tx = text(from, to); const w = words(tx); const rf = refsOf(tx); const base = [ch.label, rel, h ? h.line : ch.body0 + 1, title || (h ? h.title : '(вступление главы)'), w, rf.size, vid];
    if (hits) { for (const r of rf) contentRefs.add(r); hits.forEach((x, k) => { const others = hits.filter((y, j) => j !== k).map((y) => y.dir + '/' + y.slug); rows.push([...base, x.dirTitle, x.dir + '/' + x.slug, x.sub, '', '', 'в теме', '', [others.length ? 'также: ' + others.join(', ') : '', note || ''].filter(Boolean).join('; ')]); S.places++; }); S.content++; if (hits.length > 1) S.twice++; }
    else { for (const r of rf) frRefs.add(r); rows.push([...base, '', '', '', '', '', 'решить', '', note || '']); if (vid === 'обрамление') { S.frame++; S.frameWords += w; } else if (vid === 'о самом томе') S.about++; else { S.lead++; S.leadWords += w; } } };
  const h2 = ch.heads.filter((h) => h.level === 2); const first = h2.length ? h2[0].line - 1 : ch.end;
  if (words(text(ch.body0, first)) > 0) push(null, ch.body0, first, 'вступление главы', null, ''); else for (let i = ch.body0; i < first; i++) cover[i]++;
  h2.forEach((H, k) => { const stop = k + 1 < h2.length ? h2[k + 1].line - 1 : ch.end; const kids = ch.heads.filter((g) => g.level === 3 && g.line > H.line && g.line <= stop); const kidStop = (j) => (j + 1 < kids.length ? kids[j + 1].line - 1 : stop);
    const isAbout = outside.some((o) => o.pos === ch.pos && H.title.startsWith(o.start)); const vidOf = () => (isAbout ? 'о самом томе' : 'обрамление');
    const hit = mp.get(H.anchor);
    if (hit) { used.add(H.anchor); push(H, H.line - 1, stop, 'содержание', hit, '');
      kids.forEach((g, j) => { const gh = mp.get(g.anchor); if (!gh) return; used.add(g.anchor); S.twice++; const tx = text(g.line - 1, kidStop(j)); gh.forEach((x) => { rows.push([ch.label, rel, g.line, g.title, words(tx), refsOf(tx).size, 'содержание', x.dirTitle, x.dir + '/' + x.slug, x.sub, '', '', 'в теме', '', 'повтор: текст стоит и внутри раздела «' + H.title + '», взятого целиком: ' + hit.map((y) => y.dir + '/' + y.slug).join(', ')]); S.places++; }); }); return; }
    if (!kids.length) { push(H, H.line - 1, stop, vidOf(), null, ''); return; }
    const part = kids.some((g) => mp.has(g.anchor)); const lead0 = kids[0].line - 1;
    if (words(text(H.line, lead0)) > 0) push(H, H.line - 1, lead0, vidOf(), null, part ? 'начало раздела, взятого в темы частями' : 'начало раздела', H.title + ' (начало)'); else for (let i = H.line - 1; i < lead0; i++) cover[i]++;
    kids.forEach((g, j) => { const gh = mp.get(g.anchor); if (gh) used.add(g.anchor); push(g, g.line - 1, kidStop(j), gh ? 'содержание' : vidOf(), gh || null, 'подраздел раздела «' + H.title + '»'); }); });
  for (let i = ch.body0; i < ch.end; i++) if (cover[i] !== 1 && ch.L[i].trim()) S.uncovered++;
  for (const key of mp.keys()) if (!used.has(key)) { S.miss++; if (CHECK) console.log('  без раздела в главе: ' + rel.slice(0, 40) + ' #' + key); }
  let n = 0, w = 0; for (const r of frRefs) if (!contentRefs.has(r)) { n++; w += ch.fn.get(r) || 0; } frameRefs.push([n, w]); }
const head = ['глава', 'файл главы', 'строка', 'раздел', 'слов', 'сносок', 'вид', 'направление', 'страница темы', 'подтема', 'под-часть', 'порядок', 'судьба', 'основание', 'примечание'];
const tsv = [head, ...rows].map((r) => r.join(TAB)).join(NL) + NL; const fnOnly = frameRefs.reduce((a, x) => [a[0] + x[0], a[1] + x[1]], [0, 0]);
// ---- логический порядок тем: по месту разделов темы в порядке изложения тома (середина по словам)
for (const t of topics) { const secs = t.subs.flatMap((s) => s.secs).sort((a, b) => a.pos - b.pos); let acc = 0; t.median = secs.length ? secs[secs.length - 1].pos : 0; for (const s of secs) { acc += s.words; if (acc * 2 >= t.words) { t.median = s.pos; break; } } t.min = secs.length ? secs[0].pos : 0; t.chaps = [...new Set(secs.map((s) => s.label))]; }
topics.sort((a, b) => a.median - b.median || a.min - b.min);
// блок только из тома — к теме, взявшей из его главы больше всего слов
const share = new Map(); for (const t of topics) for (const s of t.subs.flatMap((x) => x.secs)) { if (!share.has(s.rel)) share.set(s.rel, new Map()); const mp = share.get(s.rel); mp.set(t, (mp.get(t) || 0) + s.words); }
const frameOf = new Map(); for (const r of rows) if (r[12] === 'решить') { const mp = share.get(r[1]); if (!mp) continue; const top = [...mp].sort((a, b) => b[1] - a[1])[0][0]; const v = frameOf.get(top) || [0, 0]; v[0]++; v[1] += r[4]; frameOf.set(top, v); }
const lab = (p) => (p === 0 ? 'введение' : Math.floor(p / 100) + '.' + (p % 100)); const k = (n) => (n >= 1000 ? (Math.round(n / 100) / 10).toString().replace('.', ',') + ' тыс.' : String(n));
const md = ['# Этап 2: строй тем', '', 'Собрано скриптом `tools/stage2-structure.cjs`; руками не правится. Источник — страницы тем и главы тома в копии хранилища.', '',
  '**Итог.** Тем ' + topics.length + ', слов на их страницах ' + k(topics.reduce((a, t) => a + t.total, 0)) + '; крупных тем — ' + topics.filter((x) => x.total > BIG).length + '. Блоков текста тома в темах — ' + S.content + ' на ' + S.places + ' местах (строк «Из тома» на страницах — ' + fromLines + '); в двух местах сразу стоит ' + S.twice + '. Только в томе: ' + S.frame + ' блоков обрамления (' + k(S.frameWords) + ' слов), ' + S.lead + ' вступлений глав (' + k(S.leadWords) + ' слов), ' + S.about + ' разделов о самом томе; сносок, нужных только этим блокам, — ' + fnOnly[0] + ' (' + k(fnOnly[1]) + ' слов).', '',
  '## 1. Темы в логическом порядке изложения', '', 'Порядок — по месту разделов темы в порядке изложения тома: колонка «середина» — глава, на которую приходится середина текста темы. Это первое приближение; его уточняет карта зависимостей тем.', '',
  '| № | тема | направление | слов на странице | подтем | главы-источники | середина | крупная |', '|---|---|---|---|---|---|---|---|'];
topics.forEach((t, i) => md.push('| ' + [i + 1, '`' + t.dir + '/' + t.slug + '` ' + t.title, t.dirTitle, k(t.total), t.subs.length, t.chaps.length > 6 ? t.chaps.slice(0, 5).join(', ') + ' … ' + t.chaps[t.chaps.length - 1] + ' (' + t.chaps.length + ')' : t.chaps.join(', '), lab(t.median), t.total > BIG ? 'да' : ''].join(' | ') + ' |'));
md.push('', '## 2. Строй крупных тем', '', 'Тема крупнее ' + k(BIG) + ' слов делится на под-части по 3–8 тыс. слов (решение автора 480-А). Ниже — подтемы каждой такой темы с объёмом и главами-источниками: исходный материал для деления.');
for (const t of topics.filter((x) => x.total > BIG)) { const fr = frameOf.get(t) || [0, 0]; md.push('', '### ' + t.title + ' — `' + t.dir + '/' + t.slug + '`', '', 'Слов на странице ' + k(t.total) + ' (из них в сносках ' + k(t.total - t.words) + '); подтем ' + t.subs.length + '; глав-источников ' + t.chaps.length + '. Текст этих глав, который сейчас только в томе: ' + fr[0] + ' блоков, ' + k(fr[1]) + ' слов.', '', '| подтема | слов | разделов тома | главы |', '|---|---|---|---|');
  for (const s of t.subs) md.push('| ' + [s.title.replace(/\|/g, '/'), k(s.words), s.secs.length, [...new Set(s.secs.map((x) => x.label))].join(', ')].join(' | ') + ' |'); }
const mdText = md.join(NL) + NL;
console.log('глав и введение: ' + chapters.size + '; тем: ' + topics.length + '; блоков в темах: ' + S.content + ' на ' + S.places + ' местах (строк «Из тома»: ' + fromLines + '); в двух местах: ' + S.twice + '; только в томе: обрамление ' + S.frame + ' (' + S.frameWords + ' слов), вступления глав ' + S.lead + ' (' + S.leadWords + ' слов), о самом томе ' + S.about + '; сносок только у них: ' + fnOnly[0] + ' (' + fnOnly[1] + ' слов)');
console.log('строк текста глав вне блоков или в двух блоках: ' + S.uncovered + '; строк «Из тома» без раздела в главе: ' + S.miss + '; строк ведомости: ' + rows.length + '; крупных тем: ' + topics.filter((x) => x.total > BIG).length);
if (S.uncovered || S.miss) process.exitCode = 1;
if (!CHECK) { fs.writeFileSync(HERE + '/данные/этап2-ведомость-переноса.tsv', tsv); fs.writeFileSync(HERE + '/данные/этап2-строй-тем.md', mdText); console.log('записано: данные/этап2-ведомость-переноса.tsv, данные/этап2-строй-тем.md'); }
