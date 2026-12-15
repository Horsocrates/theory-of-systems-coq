// audit-common: сводит состояние всех направлений в один файл. Запуск из любого места:
//   node "Книги/audit-common/tools/status.cjs"          — пересчитать и записать
//   node "Книги/audit-common/tools/status.cjs" --check  — только проверить записи направлений, ничего не писать
// Читает: направления.json (правит только принимающий), состояние/<ID>.json (правит только чат направления),
//   сдачи/<папка>/паспорт.json и приёмка.json, почта/*.md, а также _CoqProject, docs/database, site/math/cards, git.
// Пишет: данные/status.json, данные/files-by-direction.tsv, Статус.md, запуск/<ID>.md. Эти файлы руками не правят.
const fs = require('fs'); const path = require('path'); const cp = require('child_process');
const NL = String.fromCharCode(10), TAB = String.fromCharCode(9), BT = String.fromCharCode(96);
const HERE = path.resolve(__dirname, '..').split(path.sep).join('/'); const REPO = path.resolve(HERE, '..', '..').split(path.sep).join('/');
const CHECK = process.argv.includes('--check');
const rd = (p) => fs.readFileSync(p, 'utf8').replace(/^\uFEFF/, ''); const ex = (p) => fs.existsSync(p);
const js = (p) => JSON.parse(rd(p)); const ls = (p) => (ex(p) ? fs.readdirSync(p) : []);
const git = (...a) => { try { return cp.execFileSync('git', ['-c', 'core.quotepath=false', ...a], { cwd: REPO, encoding: 'utf8', maxBuffer: 1 << 28, stdio: ['ignore', 'pipe', 'ignore'] }); } catch (e) { return ''; } };
const lines = (s) => s.split(/\r?\n/).filter((l) => l.trim());
const warn = [];
// запись, устойчивая к занятому файлу (OneDrive, открытый просмотр, другой чат): десять попыток, затем предупреждение вместо падения
const notSaved = [];
// файл, где изменилось только время сборки, не переписывается: кабинет собирает статус раз в минуту
const noTime = (s) => s.replace(/"generated": "[^"]*"/, '').replace(/Собрано скриптом \d{4}-\d\d-\d\d \d\d:\d\d UTC/, '').split('\r\n').join('\n');
const save = (p, text) => { try { if (ex(p) && noTime(fs.readFileSync(p, 'utf8')) === noTime(text)) return; } catch (e) { /* прочитать не дали — пишем */ }
  for (let i = 0; i < 10; i++) { try { fs.writeFileSync(p, text); return; } catch (e) { Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, 300); } }
  notSaved.push(p.split('/').pop()); };

// ---------- направления и файлы
const def = js(HERE + '/направления.json'); const dirs = def.directions;
const STATES = def.states; const proj = lines(rd(REPO + '/_CoqProject')).map((l) => l.trim()).filter((l) => /\.v$/.test(l));
const reg = new Map(); { const T = lines(rd(REPO + '/Книги/audit-fable52/данные/files.tsv')).map((l) => l.split(TAB)); const h = T[0]; const g = h.indexOf('группа чтения слоя'); for (const r of T.slice(1)) reg.set(r[0], { level: +r[1], group: r[g] || '' }); }
const dirOf = new Map(); const code = dirs.filter((d) => d.kind === 'код');
for (const f of proj) { const r = reg.get(f) || { level: 2, group: '' }; let hit = null;
  for (const d of code) { const s = d.scope; if ((s.levels || []).includes(r.level) || (s.files || []).includes(f) || (s.groups || []).includes(r.group) && r.group || (s.paths || []).some((p) => f.startsWith(p)) || (s.rootOnly && /^src\/[^/]+\.v$/.test(f))) { hit = d; break; } }
  if (!hit) hit = code.find((d) => d.scope.rest); dirOf.set(f, hit.id); }

// ---------- база, карточки, Qed
const db = new Map(); for (const s of ls(REPO + '/docs/database').filter((x) => x.endsWith('.json') && x !== 'tom-links.json')) { try { const a = js(REPO + '/docs/database/' + s); if (Array.isArray(a)) for (const c of a) db.set(c.path, c); } catch (e) { warn.push('база: не читается ' + s); } }
const strip = (t) => { let o = '', d = 0, q = false; for (let i = 0; i < t.length; i++) { if (!q && t[i] === '(' && t[i + 1] === '*') { d++; i++; continue; } if (!q && d && t[i] === '*' && t[i + 1] === ')') { d--; i++; continue; } if (!d) { if (t[i] === '"') q = !q; o += t[i]; } } return o; };
const qedOf = (f) => (strip(rd(REPO + '/' + f)).match(/\bQed\s*\./g) || []).length;
const card = (f) => { const p = REPO + '/site/math/cards/' + f + '.md'; if (!ex(p)) return { s: 'нет' }; const t = rd(p); const m = t.match(/models:\s*\[([^\]]*)\]/); if (/^status: audited/m.test(t) && m) return { s: 'принята', by: m[1].replace(/"/g, '').trim() }; return { s: /^title: ""/m.test(t) ? 'заготовка' : 'черновик' }; };

// ---------- сдачи и почта
const packs = ls(HERE + '/сдачи').filter((x) => ex(HERE + '/сдачи/' + x + '/паспорт.json')).map((x) => { const p = js(HERE + '/сдачи/' + x + '/паспорт.json'); const a = ex(HERE + '/сдачи/' + x + '/приёмка.json') ? js(HERE + '/сдачи/' + x + '/приёмка.json') : null; return { folder: x, direction: p.direction, title: p.title, from: p.from, date: p.date, files: p.files || [], status: a ? a.status : p.status, accepted_by: a ? a.by : '', accepted: a ? a.date : '', commit: a ? a.commit || '' : '' }; });
const readDone = new Set([...reg].filter(([, r]) => r.level === 1).map(([f]) => f)); for (const f of def.read_before || []) readDone.add(f); for (const p of packs) if (/^принято|^в main/.test(p.status)) for (const f of p.files) if (/\.v$/.test(f)) readDone.add(f);
const mail = ls(HERE + '/почта').filter((x) => /\.md$/.test(x)).sort().map((x) => { const t = rd(HERE + '/почта/' + x); const g = (k) => ((t.match(new RegExp('^' + k + ':\\s*(.*)$', 'm')) || [])[1] || '').trim(); return { file: x, from: g('от'), to: g('кому'), direction: g('направление'), subject: g('тема'), date: g('дата'), needs_reply: /^да/i.test(g('ждёт ответа')), reply_to: g('ответ на') }; });
for (const m of mail) m.answered = mail.some((y) => y.reply_to === m.file);

// ---------- том
const links = js(REPO + '/docs/database/tom-links.json'); const TOM = REPO + '/site/quartz/content/math/Том Математика';
const partDir = (n) => ls(TOM).find((x) => x.startsWith(String(n).padStart(2, '0') + ' '));
const tomStat = (ps) => { let ch = 0, rec = 0, ok = 0, open = 0; for (const n of ps) { const d = partDir(n); if (d) ch += ls(TOM + '/' + d).filter((x) => /^\d\d .*\.md$/.test(x)).length; for (const x of links) if (parseInt(x.chapter, 10) === n) { rec++; if (x.verdict === 'ok') ok++; else open++; } } return { chapters: ch, records: rec, ok, open }; };

// ---------- состояния
const out = { schema: 1, generated: new Date().toISOString(), directions: [], lines: [], questions: [], packages: packs, mail, totals: {}, git: {}, warnings: warn };
for (const d of dirs) {
  const p = HERE + '/состояние/' + d.id + '.json'; let s = {}; if (ex(p)) { try { s = js(p); } catch (e) { warn.push(d.id + ': состояние не читается — ' + e.message.slice(0, 80)); } } else warn.push(d.id + ': нет файла состояния');
  if (s.state && !STATES.includes(s.state)) warn.push(d.id + ': неизвестное состояние «' + s.state + '»');
  const days = s.updated ? Math.floor((Date.now() - Date.parse(s.updated)) / 864e5) : null; if (s.state === 'идёт' && days !== null && days > 3) warn.push(d.id + ': «идёт», а запись не обновлялась ' + days + ' дн.');
  const m = {}; const files = [...dirOf].filter(([, id]) => id === d.id).map(([f]) => f);
  if (d.kind === 'код') { m.files = files.length; m.partly = files.filter((f) => !readDone.has(f) && [2, 3].includes((reg.get(f) || { level: 2 }).level)).length; m.read = files.filter((f) => readDone.has(f)).length; const c = { принята: 0, черновик: 0, заготовка: 0, нет: 0 }; for (const f of files) c[card(f).s]++; m.cards = c; m.percent = files.length ? Math.round(100 * m.read / files.length) : 0; m.percent_cards = files.length ? Math.round(100 * c.принята / files.length) : 0; }
  if (d.kind === 'том') { Object.assign(m, tomStat(d.scope.parts)); m.percent = s.percent == null ? 0 : s.percent; }
  if (d.id === 'B1') { let bad = 0, none = 0, miss = 0; for (const f of proj) { const c = db.get(f); if (!c) miss++; else if (c.qed == null) none++; else if (+c.qed !== qedOf(f)) bad++; } Object.assign(m, { cards: db.size, qed_mismatch: bad, qed_empty: none, missing: miss }); }
  if (m.percent == null && s.percent != null) m.percent = s.percent;
  for (const q of s.questions || []) { if (!/^[A-Z]+\d*-\d+$|^\d+$/.test(String(q.id))) warn.push(d.id + ': номер вопроса «' + q.id + '» — нужен вид ' + d.id + '-1'); out.questions.push(Object.assign({ direction: d.id }, q)); }
  out.directions.push({ id: d.id, title: d.title, kind: d.kind, about: d.about, primary: d.primary, acceptor: d.acceptor, order: d.order, state: s.state || 'очередь', now: s.now || '', next: s.next || '', waiting: s.waiting || '', updated: s.updated || '', by: s.by || '', metrics: m, decisions: s.decisions || [], claims: s.claims || [], undelivered: s.undelivered || [], packages: packs.filter((x) => x.direction === d.id).map((x) => x.folder), brief: 'Книги/audit-common/запуск/' + d.id + '.md' });
}
{ const all = []; for (const d of out.directions) for (const f of d.claims) all.push([f, d.id]); const seen = new Map(); for (const [f, id] of all) { if (seen.has(f) && seen.get(f) !== id) warn.push('файл взяли два направления: ' + f + ' (' + seen.get(f) + ', ' + id + ')'); seen.set(f, id); } }
for (const l of def.lines) { const p = HERE + '/состояние/линии/' + l.id + '.json'; const s = ex(p) ? js(p) : {}; out.lines.push(Object.assign({}, l, { state: s.state || 'нет данных', now: s.now || '', next: s.next || '', waiting: s.waiting || '', updated: s.updated || '', percent: s.percent == null ? null : s.percent })); for (const q of s.questions || []) out.questions.push(Object.assign({ direction: l.id }, q)); }

// ---------- git
const head = git('rev-parse', '--short', 'HEAD').trim(); const B = 'origin/log2-process-and-catalog';
const dirty = git('status', '--short').split(/\r?\n/).filter(Boolean).map((l) => ({ s: l.slice(0, 2).trim(), p: l.slice(3).replace(/"/g, '') }));
const owner = (p) => { for (const r of def.owners) if (p.startsWith(r.path)) return r.who; return 'не определено'; };
const byOwner = {}; for (const x of dirty) { const w = owner(x.p); (byOwner[w] = byOwner[w] || { modified: 0, untracked: 0 })[x.s === '??' ? 'untracked' : 'modified']++; }
out.git = { branch: git('branch', '--show-current').trim(), head, main: git('rev-parse', '--short', 'origin/main').trim(), ahead_of_main: +git('rev-list', '--count', 'origin/main..HEAD').trim() || 0, not_pushed: +git('rev-list', '--count', B + '..HEAD').trim() || 0, last_commits: lines(git('log', '-12', '--date=short', '--format=%h|%ad|%s')).map((l) => { const [h, d, ...r] = l.split('|'); return { hash: h, date: d, subject: r.join('|') }; }), uncommitted: byOwner };
const F = out.directions.filter((d) => d.kind === 'код');
out.totals = { files: proj.length, read: F.reduce((a, d) => a + d.metrics.read, 0), partly: F.reduce((a, d) => a + d.metrics.partly, 0), cards_accepted: F.reduce((a, d) => a + d.metrics.cards.принята, 0), cards_draft: F.reduce((a, d) => a + d.metrics.cards.черновик, 0), chapters: tomStat(Array.from({ length: 20 }, (_, i) => i + 1)).chapters, questions_open: out.questions.filter((q) => q.status !== 'отвечен').length, packages_waiting: packs.filter((p) => p.status === 'сдано').length, mail_waiting: mail.filter((m) => m.needs_reply && !m.answered).length };

if (CHECK) { console.log(warn.length ? warn.join(NL) : 'замечаний нет'); process.exit(warn.length ? 1 : 0); }
// ---------- запись
for (const d of ['данные', 'запуск']) fs.mkdirSync(HERE + '/' + d, { recursive: true });
save(HERE + '/данные/status.json', JSON.stringify(out, null, 1) + NL);
const qn = new Map(); { const T = lines(rd(REPO + '/Книги/audit-codex/queue.tsv')).map((l) => l.split(TAB)); for (const r of T.slice(1)) qn.set(r[2], +r[0]); }
const ord = (f) => qn.get(f) || 99999; const sorted = [...dirOf].sort((a, b) => a[1].localeCompare(b[1], 'en', { numeric: true }) || ord(a[0]) - ord(b[0]) || a[0].localeCompare(b[0]));
save(HERE + '/данные/files-by-direction.tsv', ['направление', '№ аудита', 'файл', 'уровень', 'прочитан целиком', 'карточка', 'Qed в исходнике'].join(TAB) + NL + sorted.map(([f, id]) => { const c = card(f); return [id, qn.get(f) || '', f, (reg.get(f) || { level: 2 }).level, readDone.has(f) ? 'да' : '', c.s + (c.by ? ': ' + c.by : ''), qedOf(f)].join(TAB); }).join(NL) + NL);
const M = []; const bar = (n) => '█'.repeat(Math.round(n / 10)) + '░'.repeat(10 - Math.round(n / 10));
M.push('# Статус аудита', '', 'Собрано скриптом ' + out.generated.slice(0, 16).replace('T', ' ') + ' UTC. Руками не правится. План — [00 Общий план аудита](<00 Общий план аудита.md>), правила связи — [01 Протокол связи](<01 Протокол связи.md>).', '', '**Итог.** Файлов в сборке ' + out.totals.files + ', прочитано целиком ' + out.totals.read + ', сверено частично ' + out.totals.partly + '; карточек принято ' + out.totals.cards_accepted + '; вопросов к автору открыто ' + out.totals.questions_open + '; сдач ждёт приёмки ' + out.totals.packages_waiting + '; коммитов впереди `main` — ' + out.git.ahead_of_main + '.', '', '## Направления', '', '| | направление | состояние | первичный → приёмка | мера | сейчас | ждёт |', '|---|---|---|---|---|---|---|');
for (const d of out.directions) { const m = d.metrics; const me = d.kind === 'код' ? bar(m.percent) + ' ' + m.read + ' из ' + m.files + ' прочитано целиком' + (m.partly ? ', ещё ' + m.partly + ' сверено частично' : '') + '; карточек ' + m.cards.принята : d.kind === 'том' ? 'глав ' + m.chapters + '; записей ' + m.records + ', не закрыто ' + m.open : d.id === 'B1' ? 'счёт расходится у ' + m.qed_mismatch + ', пуст у ' + m.qed_empty : (m.percent != null ? bar(m.percent) : '—'); M.push('| **' + d.id + '** | [' + d.title + '](запуск/' + d.id + '.md) | ' + d.state + ' | ' + d.primary + ' → ' + d.acceptor + ' | ' + me + ' | ' + (d.now || '—') + ' | ' + (d.waiting || '—') + ' |'); }
M.push('', '## Вопросы к автору', ''); const oq = out.questions.filter((q) => q.status !== 'отвечен'); if (!oq.length) M.push('Открытых нет.'); for (const q of oq) { M.push('- **' + q.id + '.** ' + q.text + (q.advice ? ' Совет: ' + q.advice + '.' : '') + (q.place ? ' Место: ' + q.place + '.' : '')); }
M.push('', '## Сдачи', ''); if (!packs.length) M.push('Пока нет.'); else { M.push('| сдача | направление | от | статус | коммит |', '|---|---|---|---|---|'); for (const p of packs) M.push('| `' + p.folder + '` — ' + p.title + ' | ' + p.direction + ' | ' + p.from + ' | ' + p.status + ' | ' + (p.commit || '—') + ' |'); }
M.push('', '## Другие линии', '', '| линия | состояние | где журнал |', '|---|---|---|'); for (const l of out.lines) M.push('| ' + l.title + ' | ' + l.state + (l.now ? ' — ' + l.now : '') + ' | ' + l.journal + ' |');
M.push('', '## Незакоммиченное в общей папке', '', '| чьё | изменено | новых |', '|---|---:|---:|'); for (const w of Object.keys(byOwner).sort()) M.push('| ' + w + ' | ' + byOwner[w].modified + ' | ' + byOwner[w].untracked + ' |');
if (warn.length) M.push('', '## Замечания скрипта', '', ...warn.map((w) => '- ' + w)); M.push('');
save(HERE + '/Статус.md', M.join(NL));
// ---------- поручения для запуска чатов
for (const d of out.directions) { const D = dirs.find((x) => x.id === d.id); const st = ex(HERE + '/состояние/' + d.id + '.json') ? js(HERE + '/состояние/' + d.id + '.json') : {}; const T = [];
  T.push('# ' + d.id + '. ' + d.title + ' — поручение для чата', '', 'Скопируйте текст ниже в новый чат. Собрано скриптом; руками не правится.', '', '---', '', 'Ты ведёшь направление **' + d.id + ' «' + d.title + '»** общего аудита проекта «Теория Систем». Первичный аудит — ' + d.primary + '; принимает и отправляет в `main` — ' + d.acceptor + '.', '', 'Репозиторий: `C:/Users/abary/OneDrive/Desktop/theory-of-systems-coq`. Сначала прочитай: `Книги/audit-common/00 Общий план аудита.md`, `Книги/audit-common/01 Протокол связи.md`, `Книги/audit-common/состояние/' + d.id + '.json` и письма в `Книги/audit-common/почта/`, где в поле «кому» стоит ' + d.id + ' или «все».', '', '**Предмет.** ' + D.about, '');
  if (d.kind === 'код') { const nx = sorted.filter(([f, id]) => id === d.id && !readDone.has(f)).map(([f]) => f); const nc = sorted.filter(([f, id]) => id === d.id && card(f).s !== 'принята').map(([f]) => f); T.push('**Объём.** Файлов ' + d.metrics.files + '; прочитано целиком ' + d.metrics.read + '; сверено частично (по тому или при приёмке) ' + d.metrics.partly + '; карточек принято ' + d.metrics.cards.принята + '. Полный список по порядку — `Книги/audit-common/данные/files-by-direction.tsv`, строки ' + d.id + '.', '', (nx.length ? '**Следующие на чтение:** ' + nx.slice(0, 10).map((f) => BT + f + BT).join(', ') + (nx.length > 10 ? ' и ещё ' + (nx.length - 10) : '') + '.' : '**Чтение закончено; остались карточки:** ' + nc.slice(0, 10).map((f) => BT + f + BT).join(', ') + (nc.length > 10 ? ' и ещё ' + (nc.length - 10) : '') + '.'), ''); }
  if (d.kind === 'том') T.push('**Объём.** Глав ' + d.metrics.chapters + '; записей ведомости ' + d.metrics.records + ', не закрыто ' + d.metrics.open + '.', '');
  T.push('**Что сдать.** ' + D.deliver, ''); if (st.next) T.push('**Начать с:** ' + st.next, ''); if ((st.notes || []).length) T.push('**Что знать:**', '', ...st.notes.map((x) => '- ' + x), '');
  T.push('**Правила коротко.** Пиши только в `состояние/' + d.id + '.json`, в свою папку `сдачи/' + d.id + '-…/`' + (d.kind === 'код' ? ' и в карточки своих файлов `site/math/cards/…` (статус draft)' : d.id === 'C1' ? ' и в папку программы `cabinet/`' : '') + '. Файлы `.v`, страницы, `docs/database`, `_CoqProject`, свод и журналы не меняй: правки сдавай текстом «было — стало», вносит принимающий. Не коммить. Вопросы автору нумеруй `' + d.id + '-1`, `' + d.id + '-2`… с вариантами, советом и готовым текстом. Слово автора записывай дословно с датой.', '');
  save(HERE + '/запуск/' + d.id + '.md', T.join(NL)); }
console.log('направлений ' + out.directions.length + ', файлов ' + proj.length + ' (' + code.map((d) => d.id + ' ' + [...dirOf.values()].filter((x) => x === d.id).length).join(', ') + '); вопросов ' + out.questions.length + '; замечаний ' + warn.length); for (const w of warn) console.log('  ! ' + w);
if (notSaved.length) { console.log('  ! файл занят, не записано: ' + notSaved.join(', ') + ' — запустите ещё раз'); process.exitCode = 2; }
