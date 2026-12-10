// audit-fable52: лист сверки карточки — сжатый вид русской части и формулировки ключевых утверждений из файла,
// чтобы проверяющий сравнил слова карточки с формулами. Ничего не пишет.
// Запуск из корня репозитория:  node "Книги/audit-fable52/tools/card-review.cjs" <карточка.md> [ещё…]
//                               node "Книги/audit-fable52/tools/card-review.cjs" --ready [N] [--skip-audited]
//   --ready: карточки-черновики, уже заполненные (есть title), по времени записи; N — не больше стольких.
const fs = require('fs');
const path = require('path');
const NL = String.fromCharCode(10);
const TAB = String.fromCharCode(9);
const BT = String.fromCharCode(96);
const REPO = path.resolve(__dirname, '..', '..', '..').split(path.sep).join('/');
const CARDS = REPO + '/site/math/cards';
const PA = process.env.TOS_PA || 'C:/Users/abary/tos-audit-build/pa-all.tsv';
const read = (p) => fs.readFileSync(p, 'utf8');
const walk = (d) => fs.readdirSync(d, { withFileTypes: true }).flatMap((e) => e.isDirectory() ? walk(d + '/' + e.name) : e.name.endsWith('.md') ? [d + '/' + e.name] : []);
const cut = (s, n) => { s = String(s || '').replace(/\s+/g, ' ').trim(); return s.length > n ? s.slice(0, n) + '…' : s; };
const args = process.argv.slice(2);
const pa = new Map();
try { for (const l of read(PA).split(/\r?\n/).slice(1)) { const c = l.split(TAB); if (c.length < 5) continue; (pa.get(c[0]) || pa.set(c[0], new Map()).get(c[0])).set(c[3], c[4]); } } catch (e) { /* нет */ }
const parse = (cardPath) => {
  const t = read(cardPath).split(String.fromCharCode(13) + NL).join(NL);
  const fm = t.match(/^---\n([\s\S]*?)\n---\n/); if (!fm) return null;
  const fmLines = fm[1].split(NL);
  const field = (k) => { const i = fmLines.findIndex((l) => l.startsWith(k + ':')); if (i < 0) return ''; const out = [fmLines[i].slice(k.length + 1).trim()]; for (let j = i + 1; j < fmLines.length && /^\s+\S/.test(fmLines[j]); j++) out.push(fmLines[j].trim()); return out.join(' ').trim().replace(/^"([\s\S]*)"$/, '$1'); };
  const body = t.slice(fm[0].length); const heads = [...body.matchAll(/^## (.+)$/gm)].map((x) => x[1].trim()); const parts = body.split(/^## .+$/m).slice(1); const sec = {}; heads.forEach((h, i) => { sec[h] = (parts[i] || '').replace(/<!--[\s\S]*?-->/g, '').trim(); });
  return { field, sec, status: field('status'), file: field('file') };
};
let targets;
if (args.includes('--ready')) {
  const n = parseInt(args[args.indexOf('--ready') + 1], 10) || 999;
  targets = walk(CARDS).map((p) => ({ p, c: parse(p), m: fs.statSync(p).mtimeMs })).filter((x) => x.c && x.c.field('title') && (!args.includes('--skip-audited') || x.c.status !== 'audited')).sort((a, b) => a.m - b.m).slice(0, n).map((x) => x.p);
} else targets = args.filter((a) => !a.startsWith('--')).map((a) => path.resolve(a).split(path.sep).join('/'));

for (const cardPath of targets) {
  const c = parse(cardPath); if (!c) { console.log('=== ' + cardPath + ': нет шапки'); continue; }
  const src = read(REPO + '/' + c.file).split(/\r?\n/);
  const stmt = (name) => { const re = new RegExp('^\\s*(?:Theorem|Lemma|Corollary|Proposition|Fact|Remark|Example|Definition|Fixpoint|Inductive|Record|Class|Instance)\\s+' + name.replace(/[.*+?^${}()|[\]\\]/g, '\\$&') + '(?![A-Za-z0-9_\'])'); const i = src.findIndex((l) => re.test(l)); if (i < 0) return '(не найдено)'; const out = []; for (let j = i; j < Math.min(src.length, i + 14); j++) { out.push(src[j]); if (/\.\s*(\(\*.*\*\)\s*)?$/.test(src[j]) || /:=\s*$/.test(src[j])) break; } return cut(out.join(' '), 250); };
  const price = (name) => { const a = (pa.get(c.file) || new Map()).get(name); return !a ? '?' : /^Closed under/.test(a) ? 'замкн.' : [/classic/.test(a) ? 'classic' : '', /L4_witness/.test(a) ? 'L4_witness' : ''].filter(Boolean).join('+'); };
  const key = (c.field('key').match(/[A-Za-z_][A-Za-z0-9_']*/g) || []);
  console.log('=== ' + c.file.split('/').pop() + '  [' + c.status + '; ' + cut(c.field('uniqueness'), 40) + ']');
  console.log('T: ' + cut(c.field('title'), 200));
  console.log('S: ' + cut(c.field('summary'), 320));
  console.log('О чём: ' + cut(c.sec['О чём файл'], 420));
  const bullets = (c.sec['Главное'] || '').split(/\n(?=\s*[-*]\s+)/).filter((x) => x.trim());
  bullets.forEach((b, i) => console.log(' ' + (i + 1) + '. ' + cut(b.replace(/^\s*[-*]\s+/, ''), 330)));
  console.log('ZFC: ' + cut(c.sec['Разница с ZFC'], 260));
  console.log('Уник.: ' + cut(c.sec['Уникальность'], 300));
  for (const k of key) console.log('  ' + BT + k + BT + ' [' + price(k) + ']: ' + stmt(k));
  console.log('');
}
console.log('карточек в листе: ' + targets.length);
