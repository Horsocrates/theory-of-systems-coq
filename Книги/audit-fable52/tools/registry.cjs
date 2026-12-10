// audit-fable52: реестр файлов формализации, уже прошедших аудит (чат «Аудит тома „Математика“ / аудит src/foundation», модель Claude Fable 5.2).
// Собирает из ведомостей и журналов, ничего не правит в источниках:
//   _CoqProject, docs/database/*.json, docs/database/tom-links.json,
//   Книги/Аудит-foundation (списки двух чтений, находки), Книги/Код-формализации-законы-Логики.md (группы чтения),
//   история git (коммиты аудита), таблица допущений компилятора (вне репозитория).
// Запуск из корня репозитория:  node "Книги/audit-fable52/tools/registry.cjs" [--write]
const fs = require('fs');
const path = require('path');
const cp = require('child_process');
const NL = String.fromCharCode(10);
const TAB = String.fromCharCode(9);
const REPO = path.resolve(__dirname, '..', '..', '..').split(path.sep).join('/');
const OUT = REPO + '/Книги/audit-fable52';
const PA = process.env.TOS_PA || 'C:/Users/abary/tos-audit-build/pa-all.tsv';
const FORMAL = process.env.TOS_FORMAL || 'C:/Users/abary/quartz-put-mudrosti/tools/formal-files.json';
const MAIN = process.env.TOS_MAIN || 'ab5cae31e293b98e179e0f1885e53dc7a176e416';
const WRITE = process.argv.includes('--write');
const read = (p) => fs.readFileSync(p, 'utf8');
const lines = (s) => s.split(/\r?\n/);
const git = (args) => cp.execFileSync('git', ['-c', 'core.quotepath=false'].concat(args), { cwd: REPO, encoding: 'utf8', maxBuffer: 1 << 28 });
const ROMAN = ['', 'I', 'II', 'III', 'IV', 'V', 'VI', 'VII', 'VIII', 'IX', 'X', 'XI', 'XII', 'XIII', 'XIV', 'XV', 'XVI', 'XVII', 'XVIII', 'XIX', 'XX'];
const CLOSED_PARTS = 14; // Части I–XIV тома закрыты аудитом

// ---------- 1. файлы сборки
const files = lines(read(REPO + '/_CoqProject')).map((l) => l.trim()).filter((l) => /^(src|Architecture_of_Reasoning)\/.+\.v$/.test(l));
const R = new Map();
for (const f of files) R.set(f, { file: f, folder: f.split('/').slice(0, -1).join('/'), tome: { n: 0, checked: 0, bad: 0, parts: new Set(), later: 0 }, commits: [], added: null });
const onDisk = (f) => fs.existsSync(REPO + '/' + f);

// ---------- 2. аналитическая база
for (const sh of fs.readdirSync(REPO + '/docs/database').filter((x) => x.endsWith('.json') && x !== 'tom-links.json')) {
  let a; try { a = JSON.parse(read(REPO + '/docs/database/' + sh)); } catch (e) { continue; }
  if (!Array.isArray(a)) continue;
  for (const c of a) { const r = R.get(c.path); if (!r) continue; r.card = c.num; r.cluster = c.cluster; r.qed = c.qed; r.score = c.uniqueness && c.uniqueness.score; r.level = c.uniqueness && c.uniqueness.level; r.accept = /риёмк/.test(JSON.stringify(c)); }
}

// ---------- 3. ведомости тома
const links = JSON.parse(read(REPO + '/docs/database/tom-links.json'));
let linkChecked = 0;
for (const x of links) {
  const r = R.get(x.file); if (!r) continue;
  const p = parseInt(String(x.chapter || '').slice(0, 2), 10);
  if (!(p >= 1 && p <= 20)) continue;
  if (p > CLOSED_PARTS) { r.tome.later++; continue; }
  r.tome.n++; r.tome.parts.add(p);
  if (x.statement) { r.tome.checked++; linkChecked++; }
  if (x.verdict && x.verdict !== 'ok') r.tome.bad++;
}

// ---------- 4. два чтения слоя src/foundation
const F = 'src/foundation/';
const read1 = new Map(); const read2 = new Map(); const finds = new Map();
const A = REPO + '/Книги/Аудит-foundation/';
const findRows = (p) => { try { return lines(read(p)).slice(1).filter(Boolean).map((l) => l.split(TAB)); } catch (e) { return []; } };
for (const row of findRows(A + 'чтение-блока/находки.tsv')) { const f = F + row[0]; finds.set(f, (finds.get(f) || 0) + 1); if (row[7]) read1.set(f, row[7].trim()); }
for (const row of findRows(A + 'чтение-законы-2/находки.tsv')) { const f = F + row[0]; finds.set(f, (finds.get(f) || 0) + 1); }
try { const g = JSON.parse(read(A + 'tools/rd2-groups.json')); for (const k of Object.keys(g)) for (const n of g[k]) read2.set(F + n + '.v', k); } catch (e) { /* списка нет */ }
try { // 39 файлов блока сайта «Код формализации»
  const t = read(FORMAL); const set = new Set(t.match(/src\/foundation\/[A-Za-z0-9_]+\.v/g) || []);
  for (const f of set) if (!read1.has(f) && !read2.has(f)) read1.set(f, '?');
  for (const gname of ['A1', 'A2', 'B', 'C', 'D']) { let gt = ''; try { gt = read(A + 'чтение-блока/группа-' + gname + '.md'); } catch (e) { continue; }
    for (const f of set) if (read1.get(f) === '?' && gt.includes('`' + f.slice(F.length) + '`')) read1.set(f, gname); }
} catch (e) { /* реестра блока нет — берётся список из находок */ }

// ---------- 5. группы чтения слоя (таблица соседнего чата, только чтение)
const area = new Map();
try {
  let sec = '';
  for (const l of lines(read(REPO + '/Книги/Код-формализации-законы-Логики.md'))) {
    const h = l.match(/^## (.+)$/); if (h) { sec = h[1].trim(); continue; }
    const m = l.match(/^\| `(?:src\/foundation\/)?([A-Za-z0-9_]+\.v)` \| ([^|]+) \|/); if (!m) continue;
    const f = F + m[1];
    if (sec === 'Файлы без закона') { if (!area.has(f)) area.set(f, m[2].trim()); }
    else if (/^(Логика|Тождество|Непротиворечие|Исключённое третье|Достаточное основание|Порядок)$/.test(sec)) { const a = area.get(f); if (!a || !a.startsWith('законы')) area.set(f, 'законы: ' + sec); else if (!a.includes(sec)) area.set(f, a + ', ' + sec); }
  }
} catch (e) { /* таблицы нет */ }
const groupOf = (a) => !a ? '(вне таблицы)' : /^законы/.test(a) ? 'Законы Логики' : /E\/R\/R/.test(a) ? 'E/R/R' : /знание|рассужд/.test(a) ? 'Знание и рассуждение' : /аудит|синтез/.test(a) ? 'Аудит и своды' : /метафиз|время\//.test(a) ? 'Метафизика'
  : /физик|гравитац|космолог|решётк|термодинам|атом|квант|турбулент|пространство-время|иерархия масштабов/.test(a) ? 'Физика'
  : /числа|алгебр|анализ|геометр|тополог|диагональ|вычислим|теория множеств|ординал|P4|бесконечн|финитизац|иерархия уровней|иерархия процессов|парадокс/.test(a) ? 'Математика и P4' : 'Прочее';

// ---------- 6. коммиты аудита
const MINE = /^(audit|file database:|Kruskal line|tome audit|volume page|formalization:|compression:)/;
const CARBON = /Carbon/;
const log = git(['log', '--since=2026-11-11', '--date=short', '--format=@@%h|%ad|%s', '--name-status', '--', 'src', 'Architecture_of_Reasoning']);
let cur = null;
for (const l of lines(log)) {
  if (l.startsWith('@@')) { const [h, d, ...s] = l.slice(2).split('|'); const subj = s.join('|'); cur = MINE.test(subj) ? { h, d, subj } : null; continue; }
  if (!cur || !l.trim()) continue;
  const p = l.split(TAB); const st = p[0]; const f = p[p.length - 1];
  const r = R.get(f); if (!r || !/\.v$/.test(f)) continue;
  r.commits.push(cur.h);
  if (st === 'A') r.added = { h: cur.h, d: cur.d, carbon: CARBON.test(cur.subj) };
}

// ---------- 7. версия против main
const vsMain = new Map();
try { for (const l of lines(git(['diff', '--name-status', MAIN, 'HEAD', '--', 'src', 'Architecture_of_Reasoning']))) { const p = l.split(TAB); if (p.length < 2 || !/\.v$/.test(p[p.length - 1])) continue; vsMain.set(p[p.length - 1], p[0][0] === 'A' ? 'новый' : 'изменён'); } } catch (e) { /* main недоступен */ }

// ---------- 8. таблица допущений компилятора
const pa = new Map();
try { for (const l of lines(read(PA)).slice(1)) { const p = l.split(TAB); if (p.length < 5) continue; const o = pa.get(p[0]) || { n: 0, closed: 0 }; o.n++; if (/^Closed under/.test(p[4])) o.closed++; pa.set(p[0], o); } } catch (e) { console.log('таблица допущений не найдена: ' + PA); }

// ---------- 9. импорты (для проверки последовательности)
const imports = new Map();
for (const f of files) {
  if (!onDisk(f)) continue;
  const t = read(REPO + '/' + f); const set = new Set();
  const re = /(?:From\s+(ToS|ToS_Arch)\s+)?Require\s+(?:Import|Export)\s+([\s\S]*?)\.(?=\s)/g; let m;
  while ((m = re.exec(t))) for (const w of m[2].split(/\s+/).filter(Boolean)) {
    let lib = m[1], mod = w;
    if (!lib) { if (w.startsWith('ToS_Arch.')) { lib = 'ToS_Arch'; mod = w.slice(9); } else if (w.startsWith('ToS.')) { lib = 'ToS'; mod = w.slice(4); } else continue; }
    const p = (lib === 'ToS' ? 'src/' : 'Architecture_of_Reasoning/') + mod.split('.').join('/') + '.v';
    if (R.has(p)) set.add(p);
  }
  imports.set(f, set);
}

// ---------- 10. уровни проверки
for (const r of R.values()) {
  r.read = read1.has(r.file) ? 'блок сайта, группа ' + read1.get(r.file) : read2.has(r.file) ? 'второе чтение, группа ' + read2.get(r.file) : '';
  r.finds = finds.get(r.file) || 0;
  r.group = r.file.startsWith(F) ? groupOf(area.get(r.file)) : '';
  r.pa = pa.get(r.file) || null;
  r.vs = vsMain.get(r.file) || 'как в main';
  r.tier = r.read ? 1 : r.added ? 2 : r.tome.checked > 0 ? 3 : 4;
}
const all = [...R.values()];
const tier = (k) => all.filter((r) => r.tier === k);
const TN = { 1: 'прочитан целиком', 2: 'принят или написан при аудите', 3: 'сверен по тому', 4: 'только механический слой' };

// ---------- 11. проверка последовательности: на что опираются прочитанные файлы
const t1 = tier(1);
const restOn = new Map();
for (const r of t1) for (const p of imports.get(r.file) || []) { const q = R.get(p); if (q.tier === 1) continue; const o = restOn.get(p) || { n: 0 }; o.n++; restOn.set(p, o); }
const fnd = all.filter((r) => r.file.startsWith(F));
const GROUPS = ['Законы Логики', 'E/R/R', 'Знание и рассуждение', 'Математика и P4', 'Физика', 'Аудит и своды', 'Метафизика', 'Прочее', '(вне таблицы)'];
const matrix = {}; for (const g of GROUPS) { matrix[g] = {}; for (const h of [...GROUPS, 'вне слоя']) matrix[g][h] = 0; }
for (const r of fnd) for (const p of imports.get(r.file) || []) { const q = R.get(p); matrix[r.group][q.file.startsWith(F) ? q.group : 'вне слоя']++; }

// на что опирается следующая по порядку группа слоя (E/R/R) за пределами себя и уже прочитанного
const NEXT = 'E/R/R';
const nextOn = new Map();
for (const r of fnd.filter((x) => x.group === NEXT)) for (const p of imports.get(r.file) || []) { const q = R.get(p); if (q.tier === 1 || q.group === NEXT) continue; nextOn.set(p, (nextOn.get(p) || 0) + 1); }

// ---------- 12. вывод
const partsStr = (s) => [...s].sort((a, b) => a - b).map((p) => ROMAN[p]).join(' ');
const head = ['файл', 'уровень', 'папка', 'карточка базы', 'Qed', 'оценка', 'вид', 'объявлений', 'без допущений', 'группа чтения слоя', 'чтение', 'находок', 'записей тома (I–XIV)', 'сверено компилятором', 'не ok', 'части', 'записей тома (XV–XX, только цена)', 'коммитов аудита', 'добавлен', 'версия'];
const row = (r) => [r.file, r.tier, r.folder, r.card || '', r.qed == null ? '' : r.qed, r.score == null ? '' : r.score, r.level || '', r.pa ? r.pa.n : '', r.pa ? r.pa.closed : '', r.group, r.read, r.finds || '', r.tome.n || '', r.tome.checked || '', r.tome.bad || '', partsStr(r.tome.parts), r.tome.later || '', r.commits.length || '', r.added ? r.added.d + (r.added.carbon ? ' (сдача Carbon)' : '') : '', r.vs];
const tsv = [head.join(TAB)].concat(all.sort((a, b) => a.tier - b.tier || a.file.localeCompare(b.file)).map((r) => row(r).join(TAB))).join(NL) + NL;

const cnt = (arr, key) => { const m = new Map(); for (const r of arr) { const k = key(r); m.set(k, (m.get(k) || 0) + 1); } return m; };
const folderTop = (f) => f.startsWith('Architecture_of_Reasoning') ? 'Architecture_of_Reasoning' : f.split('/').slice(0, 2).join('/').replace(/\/[^/]+\.v$/, '');
const sum = { files: all.length, tiers: [1, 2, 3, 4].map((k) => tier(k).length), linkChecked, missing: files.filter((f) => !onDisk(f)).length };
const stat = {
  sum, TN,
  byFolder: [...cnt(all, (r) => folderTop(r.file)).keys()].sort().map((k) => ({ folder: k, t: [1, 2, 3, 4].map((t) => all.filter((r) => folderTop(r.file) === k && r.tier === t).length) })),
  byGroup: GROUPS.map((g) => ({ group: g, n: fnd.filter((r) => r.group === g).length, t: [1, 2, 3, 4].map((t) => fnd.filter((r) => r.group === g && r.tier === t).length) })),
  matrix,
  restOn: [...restOn.entries()].sort((a, b) => b[1].n - a[1].n).map(([p, o]) => ({ file: p, n: o.n, tier: R.get(p).tier, group: R.get(p).group })),
  next: { group: NEXT, files: fnd.filter((x) => x.group === NEXT).map((x) => x.file), on: [...nextOn.entries()].sort((a, b) => b[1] - a[1]).map(([p, n]) => ({ file: p, n, tier: R.get(p).tier, group: R.get(p).group })) },
  tier3: tier(3).map((r) => ({ file: r.file, n: r.tome.n, checked: r.tome.checked, parts: partsStr(r.tome.parts), commits: r.commits.length, vs: r.vs })),
  tier1: t1.map((r) => ({ file: r.file, read: r.read, finds: r.finds, commits: r.commits.length, vs: r.vs, tome: r.tome.n })),
  tier2: tier(2).map((r) => ({ file: r.file, d: r.added.d, carbon: r.added.carbon, card: r.card, qed: r.qed, vs: r.vs })),
  vs: [1, 2, 3].map((k) => ({ tier: k, same: tier(k).filter((r) => r.vs === 'как в main').length, changed: tier(k).filter((r) => r.vs === 'изменён').length, fresh: tier(k).filter((r) => r.vs === 'новый').length })),
  parts: Array.from({ length: CLOSED_PARTS }, (_, i) => ({ part: ROMAN[i + 1], files: all.filter((r) => r.tome.parts.has(i + 1)).length })),
};
console.log('файлов сборки: ' + sum.files + '; по уровням 1–4: ' + sum.tiers.join(' / ') + '; записей тома, сверенных компилятором (части I–XIV): ' + linkChecked + '; нет на диске: ' + sum.missing);
console.log('чтение 1: ' + read1.size + '; чтение 2: ' + read2.size + '; группы слоя: ' + stat.byGroup.map((g) => g.group + '=' + g.n).join(', '));
if (WRITE) {
  fs.mkdirSync(OUT + '/данные', { recursive: true });
  fs.writeFileSync(OUT + '/данные/files.tsv', tsv);
  fs.writeFileSync(OUT + '/данные/stat.json', JSON.stringify(stat, null, 1));
  console.log('записано: Книги/audit-fable52/данные/files.tsv, stat.json');
}
