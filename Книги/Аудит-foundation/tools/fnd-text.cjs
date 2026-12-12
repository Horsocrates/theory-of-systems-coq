// fnd-text.cjs -- механический слой аудита, часть по тексту файлов: шапка против содержания и явные заглушки.
//
//   node fnd-text.cjs [префикс]     префикс по умолчанию src/foundation/ ; пишет <папка сборки>/_fnd/text-<префикс>.json
//
// По каждому файлу: число Qed в шапке и в теле; слова шапки об аксиомах против общей таблицы допущений (pa-all.tsv);
// явные True в определениях и утверждениях; доказательства `exact I`; определения-константы bool := true;
// счётчики вида «_count := N»; слова-признаки в комментариях (Conceptual, placeholder, TODO, for brevity ...).
const fs = require('fs');
const L = require('../../Аудит-тома-Математика/tools/tom-lib.cjs');
const PREFIX = process.argv[2] || 'src/foundation/';
const axOf = (a) => {
  if (a.startsWith('Closed under')) return [];
  const names = [...a.matchAll(/(?:^Axioms: |\s)([A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)+) :/g)].map((m) => m[1]).filter((n) => !n.startsWith('QArith_base.'));
  return [...new Set(names)];
};
const pa = new Map();
for (const l of fs.readFileSync(L.BUILD + '/pa-all.tsv', 'utf8').split('\n').slice(1)) {
  const r = l.split('\t'); if (r.length < 5 || !r[0].startsWith(PREFIX)) continue;
  if (!pa.has(r[0])) pa.set(r[0], []);
  pa.get(r[0]).push({ line: +r[1], kind: r[2], name: r[3], ax: /^(ОШИБКА|НЕ КОНСТАНТА)/.test(r[4]) ? null : axOf(r[4]) });
}
const lineOf = (s, i) => s.slice(0, i).split('\n').length;
const out = [];
for (const f of L.walk(L.REPO + '/' + PREFIX.replace(/\/[^/]*$/, ''), '.v', []).map((p) => p.replace(/\\/g, '/').replace(L.REPO + '/', '')).filter((p) => p.startsWith(PREFIX)).sort()) {
  const raw = fs.readFileSync(L.REPO + '/' + f, 'utf8').replace(/\r\n/g, '\n');
  const body = L.stripComments(raw);
  // шапка — весь ведущий ряд комментариев файла (до первой строки кода), с учётом вложенных комментариев;
  // до шага 33 брался только первый комментарий, и шапка из однострочных комментариев читалась не вся
  let header = '';
  { let d = 0, i = 0; for (; i < raw.length; i++) { if (raw.startsWith('(*', i)) { d++; i++; } else if (d > 0 && raw.startsWith('*)', i)) { d--; i++; } else if (d === 0 && /\S/.test(raw[i])) break; } header = raw.slice(0, i); }
  const r = { file: f, lines: raw.split('\n').length };
  r.qed = (body.match(/\bQed\./g) || []).length; r.defined = (body.match(/\bDefined\./g) || []).length;
  r.admitted = (body.match(/\bAdmitted\./g) || []).length;
  // число Qed о самом файле стоит в строке STATUS; без неё берётся первое «N Qed» шапки (оно может говорить о ветви)
  const hs = header.match(/STATUS:[^\n]*?(\d+)\s*Qed/); const hq = hs || header.match(/(\d+)\s*Qed/);
  r.headerQed = hq ? +hq[1] : null; r.headerQedFromStatus = !!hs;
  const hax = header.match(/[^\n]*\baxiom[^\n]*/gi) || []; r.headerAxiomLines = hax.map((x) => x.trim().slice(0, 160));
  const rows = pa.get(f) || [];
  const used = new Map(); for (const d of rows) for (const a of (d.ax || [])) { if (!used.has(a)) used.set(a, []); used.get(a).push(d.name); }
  r.axioms = [...used.entries()].map(([a, ns]) => ({ axiom: a, n: ns.length, first: ns.slice(0, 3) }));
  r.headerSaysZeroAxioms = /\b0\s+axioms\b/i.test(header) && !/\b0\s+axioms\s+beyond/i.test(header);
  r.headerSaysZeroNew = /\b0\s+new\s+axioms\b/i.test(header);
  // явные True
  const hits = [];
  const add = (re, kind) => { for (const m of body.matchAll(re)) hits.push({ kind, line: lineOf(body, m.index), text: m[0].replace(/\s+/g, ' ').slice(0, 140) }); };
  add(/\b(?:Definition|Let|Example)\s+[A-Za-z_][A-Za-z0-9_']*[^.]*?:=\s*True\s*\./g, 'определение := True');
  add(/\b(?:Theorem|Lemma|Corollary|Proposition|Fact|Remark)\s+[A-Za-z_][A-Za-z0-9_']*[^.]*?:\s*True\s*\./g, 'утверждение : True');
  add(/\/\\\s*True\b|\bTrue\s*\/\\/g, 'конъюнкт True');
  add(/->\s*True\s*[.)]/g, 'заключение -> True');
  add(/=>\s*True\b/g, 'ветвь => True');
  r.trueHits = hits;
  r.exactI = [...body.matchAll(/\bexact\s+I\s*\./g)].map((m) => lineOf(body, m.index));
  r.boolConst = [...body.matchAll(/\bDefinition\s+([A-Za-z_][A-Za-z0-9_']*)\s*(?::\s*bool\s*)?:=\s*(true|false)\s*\./g)].map((m) => ({ name: m[1], value: m[2], line: lineOf(body, m.index) }));
  r.counters = [...body.matchAll(/\bDefinition\s+([A-Za-z_][A-Za-z0-9_']*(?:count|total|qed)[A-Za-z0-9_']*)\s*(?::\s*nat\s*)?:=\s*(\d+)\s*(?:%nat)?\s*\./gi)].map((m) => ({ name: m[1], value: +m[2], line: lineOf(body, m.index) }));
  r.words = [];
  for (const m of raw.matchAll(/\b(Conceptual|placeholder|TODO|FIXME|for brevity|stub|not formalized|informal|hand-?wav|trivially true|vacuous)\b[^\n]*/gi)) r.words.push({ line: lineOf(raw, m.index), text: m[0].trim().slice(0, 130) });
  out.push(r);
}
const tag = PREFIX.replace(/[^A-Za-z0-9]+/g, '_').replace(/^_|_$/g, '');
fs.mkdirSync(L.BUILD + '/_fnd', { recursive: true });
fs.writeFileSync(L.BUILD + '/_fnd/text-' + tag + '.json', JSON.stringify(out) + '\n');
const n = (p) => out.filter(p).length;
console.log('файлов ' + out.length + '; Qed всего ' + out.reduce((s, x) => s + x.qed, 0) + '; Admitted ' + out.reduce((s, x) => s + x.admitted, 0));
console.log('шапка: число Qed не совпало — ' + n((x) => x.headerQed !== null && x.headerQed !== x.qed) + '; числа Qed в шапке нет — ' + n((x) => x.headerQed === null));
console.log('шапка говорит «0 axioms», а объявления опираются на аксиому — ' + n((x) => x.headerSaysZeroAxioms && x.axioms.length));
console.log('файлов с явным True — ' + n((x) => x.trueHits.length) + ' (мест ' + out.reduce((s, x) => s + x.trueHits.length, 0) + '); с exact I — ' + n((x) => x.exactI.length) + ' (мест ' + out.reduce((s, x) => s + x.exactI.length, 0) + ')');
console.log('файлов с константой bool — ' + n((x) => x.boolConst.length) + '; со счётчиком — ' + n((x) => x.counters.length) + '; со словами-признаками — ' + n((x) => x.words.length));
