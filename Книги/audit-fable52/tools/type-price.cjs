// audit-fable52: цена формулировки. `Print Assumptions` проходит по телу доказательства и не проходит по типу:
// утверждение может числиться «без допущений», а его формулировка — называть определение, построенное на аксиоме.
// Скрипт ищет такие места: определения на допущениях (по таблице компилятора) и замкнутые объявления,
// формулировка которых называет эти определения.
// Запуск из корня репозитория:  node "Книги/audit-fable52/tools/type-price.cjs" [--write]
const fs = require('fs');
const path = require('path');
const NL = String.fromCharCode(10);
const TAB = String.fromCharCode(9);
const REPO = path.resolve(__dirname, '..', '..', '..').split(path.sep).join('/');
const PA = process.env.TOS_PA || 'C:/Users/abary/tos-audit-build/pa-all.tsv';
const WRITE = process.argv.includes('--write');
const rows = fs.readFileSync(PA, 'utf8').split(/\r?\n/).slice(1).filter(Boolean).map((l) => { const c = l.split(TAB); return { file: c[0], line: +c[1], kind: c[2], name: c[3], asm: c[4] || '' }; });
const closed = (r) => /^Closed under/.test(r.asm);
const axOf = (r) => [/classic/.test(r.asm) ? 'classic' : '', /L4_witness/.test(r.asm) ? 'L4_witness' : ''].filter(Boolean).join(' + ') || r.asm.slice(0, 60);
const defs = rows.filter((r) => !closed(r) && /^(Definition|Fixpoint|CoFixpoint|Instance|Let)$/.test(r.kind));
const byName = new Map(); for (const d of defs) (byName.get(d.name) || byName.set(d.name, []).get(d.name)).push(d);

// импорты (транзитивно)
const files = [...new Set(rows.map((r) => r.file))];
const imp = new Map();
for (const f of files) {
  const set = new Set(); let t = ''; try { t = fs.readFileSync(REPO + '/' + f, 'utf8'); } catch (e) { /* нет файла */ }
  const re = /(?:From\s+(ToS|ToS_Arch)\s+)?Require\s+(?:Import|Export)\s+([\s\S]*?)\.(?=\s)/g; let m;
  while ((m = re.exec(t))) for (const w of m[2].split(/\s+/).filter(Boolean)) {
    let lib = m[1], mod = w;
    if (!lib) { if (w.startsWith('ToS_Arch.')) { lib = 'ToS_Arch'; mod = w.slice(9); } else if (w.startsWith('ToS.')) { lib = 'ToS'; mod = w.slice(4); } else continue; }
    set.add((lib === 'ToS' ? 'src/' : 'Architecture_of_Reasoning/') + mod.split('.').join('/') + '.v');
  }
  imp.set(f, set);
}
const reach = new Map();
const closure = (f) => { if (reach.has(f)) return reach.get(f); const s = new Set(); reach.set(f, s); for (const g of imp.get(f) || []) { s.add(g); for (const h of closure(g)) s.add(h); } return s; };

const srcCache = new Map();
const src = (f) => { if (!srcCache.has(f)) { let t = []; try { t = fs.readFileSync(REPO + '/' + f, 'utf8').split(/\r?\n/); } catch (e) { /* нет */ } srcCache.set(f, t); } return srcCache.get(f); };
const statement = (r) => { const L = src(r.file); const out = []; for (let i = r.line - 1; i < Math.min(L.length, r.line + 40); i++) { out.push(L[i]); if (/\.\s*(\(\*.*\*\)\s*)?$/.test(L[i]) || /:=\s*$/.test(L[i])) break; } return out.join(' ').replace(/\(\*[\s\S]*?\*\)/g, ' '); };

const hits = [];
for (const r of rows) {
  if (!closed(r) || /^(Inductive|Record|Class|Axiom)$/.test(r.kind)) continue;
  const st = statement(r); if (!st) continue;
  const words = new Set(st.match(/[A-Za-z_][A-Za-z0-9_']*/g) || []);
  for (const w of words) { const ds = byName.get(w); if (!ds || w === r.name) continue;
    const d = ds.find((x) => x.file === r.file) || ds.find((x) => closure(r.file).has(x.file)); if (!d) continue;
    hits.push({ file: r.file, line: r.line, kind: r.kind, name: r.name, def: d.name, defFile: d.file, ax: axOf(d) }); }
}
console.log('определений на допущениях: ' + defs.length + '; замкнутых объявлений, чья формулировка называет такое определение: ' + hits.length);
const byDef = new Map(); for (const h of hits) { const k = h.defFile + ' :: ' + h.def + ' (' + h.ax + ')'; (byDef.get(k) || byDef.set(k, []).get(k)).push(h); }
for (const [k, a] of [...byDef.entries()].sort((x, y) => y[1].length - x[1].length)) console.log('  ' + String(a.length).padStart(4) + '  ' + k + '  ← файлов: ' + new Set(a.map((x) => x.file)).size);
console.log('определения на допущениях без таких упоминаний: ' + defs.filter((d) => !hits.some((h) => h.def === d.name && h.defFile === d.file)).map((d) => d.file.split('/').pop() + ':' + d.name).join(', '));
if (WRITE) {
  const out = ['файл' + TAB + 'строка' + TAB + 'вид' + TAB + 'имя' + TAB + 'определение в формулировке' + TAB + 'файл определения' + TAB + 'допущения определения'].concat(hits.map((h) => [h.file, h.line, h.kind, h.name, h.def, h.defFile, h.ax].join(TAB)));
  fs.writeFileSync(REPO + '/Книги/audit-fable52/данные/type-price.tsv', out.join(NL) + NL);
  console.log('записано: Книги/audit-fable52/данные/type-price.tsv');
}
