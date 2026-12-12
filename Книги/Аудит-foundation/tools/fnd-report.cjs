// fnd-report.cjs -- сводит пробу компилятором (fnd-probe.cjs) и разбор текста (fnd-text.cjs) в таблицу находок.
//
//   node fnd-report.cjs [префикс] [--write]   по умолчанию src/foundation/ ; с --write пишет
//       Книги/Аудит-foundation/механический-слой.tsv  (все отмеченные объявления)
//       <папка сборки>/_fnd/report-<префикс>.json     (сводка для отчёта)
//
// Классы (по объявлению):
//   TRUE   — всё утверждение раскрывается в True (определение-заглушка)
//   COMP   — всё утверждение вычисляется в True (отношение, заданное разбором случаев) — смотреть глазами
//   EMPTY  — все листья пусты по форме (t = t, exists x, t = x, цель есть посылка)
//   PART   — пуста часть листьев конъюнкции
//   TAUT   — всё утверждение — пропозициональная тавтология (в файле о законах логики это сам закон)
//   UNUSED — названная посылка-утверждение не входит в доказательство
//   UNUSEDV— доказательство не читает переменную-данные (её нет в утверждении, либо функция от неё не зависит)
//   DUP    — то же утверждение под другим именем в том же файле
//   EQV    — пропозиционально равносильно другому утверждению того же файла
//   ALIAS  — доказательство есть другая константа целиком (переименование)
const fs = require('fs');
const L = require('../../Аудит-тома-Математика/tools/tom-lib.cjs');
const argv = process.argv.slice(2); const write = argv.includes('--write');
const PREFIX = argv.filter((x) => x !== '--write')[0] || 'src/foundation/';
const tag = PREFIX.replace(/[^A-Za-z0-9]+/g, '_').replace(/^_|_$/g, '');
const mech = JSON.parse(fs.readFileSync(L.BUILD + '/_fnd/mech-' + tag + '.json', 'utf8'));
const text = new Map(JSON.parse(fs.readFileSync(L.BUILD + '/_fnd/text-' + tag + '.json', 'utf8')).map((x) => [x.file, x]));

// область файла — по таблице «Код формализации: файлы по законам Логики» (черновая разметка параллельного чата)
const area = new Map();
try {
  const T = fs.readFileSync(L.REPO + '/Книги/Код-формализации-законы-Логики.md', 'utf8'); let sec = '';
  for (const l of T.split(/\r?\n/)) {
    const h = l.match(/^## (.+)$/); if (h) { sec = h[1].trim(); continue; }
    const m = l.match(/^\| `(?:src\/foundation\/)?([A-Za-z0-9_]+\.v)` \| ([^|]+) \|/); if (!m) continue;
    const f = 'src/foundation/' + m[1];
    if (sec === 'Файлы без закона') { if (!area.has(f)) area.set(f, m[2].trim()); }
    else if (/^(Логика|Тождество|Непротиворечие|Исключённое третье|Достаточное основание|Порядок)$/.test(sec)) { const a = area.get(f); const v = 'законы: ' + sec; if (!a || !a.startsWith('законы')) area.set(f, v); else if (!a.includes(sec)) area.set(f, a + ', ' + sec); }
  }
} catch (e) { /* таблицы нет — области не размечаются */ }

const clusterOf = (a) => /^законы/.test(a) ? 'Законы Логики' : /E\/R\/R/.test(a) ? 'E/R/R' : /знание|рассужд/.test(a) ? 'Знание и рассуждение' : /аудит|синтез/.test(a) ? 'Аудит и своды' : /метафиз|время\//.test(a) ? 'Метафизика'
  : /физик|гравитац|космолог|решётк|термодинам|атом|квант|турбулент|пространство-время|иерархия масштабов/.test(a) ? 'Физика'
  : /числа|алгебр|анализ|геометр|тополог|диагональ|вычислим|теория множеств|ординал|P4|бесконечн|финитизац|иерархия уровней|иерархия процессов|парадокс/.test(a) ? 'Математика и P4' : 'Прочее';
const rows = []; const perFile = [];
const VAC = new Set(['true-lit', 'true-def', 'true-comp', 'refl', 'ex', 'asm']);
for (const f of mech.files) {
  const t = text.get(f.file) || {}; const pf = { file: f.file, area: area.get(f.file) || '(не размечен)', decls: f.decls.length, qed: t.qed, headerQed: t.headerQed, err: f.err, n: {} };
  const bump = (k) => { pf.n[k] = (pf.n[k] || 0) + 1; };
  const inPair = new Map();
  // равносильность двух утверждений без переменных ничего не говорит (оба — проверенные факты): такие пары не считаются
  const closedName = new Set(f.decls.filter((r) => (r.prems || []).length === 0 && !/\bforall\b/.test(r.stmt || '')).map((r) => r.name));
  for (const p of f.pairs) { if (p.kind === 'EQV' && (closedName.has(p.a) || closedName.has(p.b))) continue; for (const [x, y] of [[p.a, p.b], [p.b, p.a]]) { if (!inPair.has(x)) inPair.set(x, []); inPair.get(x).push(p.kind + ':' + y); } }
  for (const r of f.decls) {
    if (!r.a) continue;
    if ((r.prems || []).length === 0 && !/\bforall\b/.test(r.stmt || '')) pf.closed = (pf.closed || 0) + 1;
    const lv = r.leaves || []; const cls = [];
    const allTrue = lv.length && lv.every((x) => x === 'true-lit' || x === 'true-def');
    const allComp = lv.length && !allTrue && lv.every((x) => x.startsWith('true-'));
    const allVac = lv.length && !allTrue && !allComp && lv.every((x) => VAC.has(x));
    const someVac = lv.some((x) => VAC.has(x)) && !allTrue && !allComp && !allVac;
    if (allTrue) cls.push('TRUE'); if (allComp) cls.push('COMP'); if (allVac) cls.push('EMPTY'); if (someVac) cls.push('PART');
    if (r.tauto && !allTrue && !allComp && !allVac) cls.push('TAUT');
    const un = (r.unused || []).map((u) => ({ ...u, sort: (r.prems || [])[u.k] || '?' }));
    if (un.some((u) => u.sort === 'prop')) cls.push('UNUSED');
    if (un.some((u) => u.sort === 'data')) cls.push('UNUSEDV');
    const ps = inPair.get(r.name) || [];
    if (ps.some((x) => x.startsWith('DUP'))) cls.push('DUP');
    if (ps.some((x) => x.startsWith('EQV'))) cls.push('EQV');
    if (r.direct && /^[A-Za-z_][A-Za-z0-9_'.]*\s*$/.test(r.direct) && !/^(I|eq_refl|Logic\.I|Logic\.eq_refl)\s*$/.test(r.direct)) cls.push('ALIAS');
    if (!cls.length) continue;
    for (const c of cls) bump(c);
    rows.push({ file: f.file, line: r.line, kind: r.kind, name: r.name, cls, leaves: lv.join(' '), unused: un.map((u) => '#' + u.k + ' ' + u.sort + ': ' + u.type).join(' ;; '), pairs: ps.join(' '), direct: r.direct || '', stmt: (r.stmt || '').slice(0, 400) });
  }
  pf.cluster = clusterOf(pf.area); pf.flagged = new Set(rows.filter((x) => x.file === f.file).map((x) => x.name)).size;
  perFile.push(pf);
}
const count = (c) => rows.filter((r) => r.cls.includes(c)).length; const filesWith = (c) => new Set(rows.filter((r) => r.cls.includes(c)).map((r) => r.file)).size;
const CL = ['TRUE', 'COMP', 'EMPTY', 'PART', 'TAUT', 'UNUSED', 'UNUSEDV', 'DUP', 'EQV', 'ALIAS'];
const totalDecls = mech.files.reduce((s, f) => s + f.decls.length, 0);
console.log('файлов ' + mech.files.length + '; теорем и лемм ' + totalDecls + '; отмечено объявлений ' + rows.length + ' в ' + new Set(rows.map((r) => r.file)).size + ' файлах');
for (const c of CL) console.log('  ' + c.padEnd(8) + String(count(c)).padStart(5) + ' объявл. в ' + String(filesWith(c)).padStart(4) + ' файлах');
const errs = mech.files.filter((f) => f.err.length); console.log('проба отказала (частично) в файлах: ' + errs.length); for (const f of errs.slice(0, 12)) console.log('   ' + f.file + ' :: ' + f.err.join(' | ').slice(0, 160));
const clusters = new Map();
for (const pf of perFile) { const c = clusters.get(pf.cluster) || { files: 0, decls: 0, closed: 0, flagged: 0, n: {} }; c.files++; c.decls += pf.decls; c.closed += pf.closed || 0; c.flagged += pf.flagged; for (const k of Object.keys(pf.n)) c.n[k] = (c.n[k] || 0) + pf.n[k]; clusters.set(pf.cluster, c); }
console.log('по кластерам (файлов / теорем / из них без переменных / отмечено):');
for (const [k, c] of [...clusters.entries()].sort((a, b) => b[1].files - a[1].files)) console.log('  ' + k.padEnd(22) + String(c.files).padStart(4) + String(c.decls).padStart(6) + String(c.closed).padStart(6) + String(c.flagged).padStart(6) + '   ' + CL.filter((x) => c.n[x]).map((x) => x + ' ' + c.n[x]).join(', '));
if (write) {
  const tsv = ['file\tline\tkind\tname\tclasses\tleaves\tunused\tpairs\tproof_is\tstatement'].concat(rows.map((r) => [r.file, r.line, r.kind, r.name, r.cls.join(','), r.leaves, r.unused, r.pairs, r.direct, r.stmt].join('\t').replace(/\r?\n/g, ' '))).join('\n') + '\n';
  fs.writeFileSync(L.REPO + '/Книги/Аудит-foundation/механический-слой.tsv', tsv);
  fs.writeFileSync(L.BUILD + '/_fnd/report-' + tag + '.json', JSON.stringify({ totalDecls, clusters: Object.fromEntries(clusters), classes: Object.fromEntries(CL.map((c) => [c, { decls: count(c), files: filesWith(c) }])), perFile, rows }) + '\n');
  console.log('записано: Книги/Аудит-foundation/механический-слой.tsv (' + rows.length + ' строк)');
}
