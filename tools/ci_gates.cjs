// Quick gates of the CI, run before the build: node tools/ci_gates.cjs
// Comments and strings are ignored.
//   1. every file registered in _CoqProject exists, and none is registered twice;
//   2. no proof is closed by Admitted;
//   3. the only declared axiom is L4_witness in src/ToS_Axioms.v
//      (classic is imported from the standard library).
const fs = require('fs');

const AXIOMS = new Set(['src/ToS_Axioms.v: L4_witness']);

// Drops nested comments and string literals, keeps line breaks.
function codeOnly(t) {
  let out = '', depth = 0, str = false;
  for (let i = 0; i < t.length; i++) {
    const c = t[i], n = t[i + 1];
    if (str) { if (c === '"') str = false; else if (c === '\n') out += c; continue; }
    if (c === '(' && n === '*') { depth++; i++; continue; }
    if (depth && c === '*' && n === ')') { depth--; i++; continue; }
    if (depth) { if (c === '\n') out += c; continue; }
    if (c === '"') { str = true; continue; }
    out += c;
  }
  return out;
}

const files = fs.readFileSync('_CoqProject', 'utf8').split(/\r?\n/).map((l) => l.trim()).filter((l) => l.endsWith('.v'));
const errors = [], found = new Set(), seen = new Set();
let qed = 0;
for (const f of files) {
  if (seen.has(f)) errors.push('registered twice: ' + f);
  seen.add(f);
  if (!fs.existsSync(f)) { errors.push('registered but missing: ' + f); continue; }
  const code = codeOnly(fs.readFileSync(f, 'utf8'));
  qed += (code.match(/\bQed\s*\./g) || []).length;
  for (const m of code.matchAll(/\bAdmitted\s*\./g)) errors.push(f + ':' + code.slice(0, m.index).split('\n').length + ': Admitted');
  for (const m of code.matchAll(/^\s*(?:#\[[^\]]*\]\s*)?(?:Local\s+|Global\s+)?(?:Axioms?|Parameters?|Conjecture)\s+\(?\s*([\w']+)/gm)) found.add(f + ': ' + m[1]);
}
for (const a of found) if (!AXIOMS.has(a)) errors.push('undeclared axiom: ' + a);
for (const a of AXIOMS) if (!found.has(a)) errors.push('expected axiom not found: ' + a);
console.log('files: ' + files.length + ', Qed: ' + qed + ', axioms: ' + ([...found].join(', ') || 'none'));
for (const e of errors) console.log('::error::' + e);
process.exit(errors.length ? 1 : 0);
