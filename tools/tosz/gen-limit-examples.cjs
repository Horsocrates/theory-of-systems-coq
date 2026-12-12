'use strict';
// gen-limit-examples.cjs — the two series of src/stdlib/compression/CompressionLimitExamples.v
// (step "the limit of compression", task 34 of the audit folder).
//
//   node tools/tosz/gen-limit-examples.cjs [--out <file>]
//
// Writes the Rocq definitions of the two series (default file:
// C:/Users/abary/tos-audit-build/_opus/limit/limit-examples-data.v; the text is pasted into
// CompressionLimitExamples.v as it is):
//   iris_petal_x10 — the third column of tools/quantization-trial/iris/iris.data (petal length,
//                    centimetres) multiplied by 10, in the order of the file: 150 integers;
//   wave_1024      — the first 1024 values of the series wave1k-128k.txt of the trial of step C5,
//                    produced by tools/tosz/gen-series.cjs (run here into a temporary folder).
// Both are deterministic: the file of the Iris data is read as it is; gen-series.cjs uses its own
// generator with a written seed.  The numbers of the examples (limits, lengths) are not computed
// here: the Rocq kernel computes them, and limit.cjs repeats them independently.

const fs = require('fs');
const os = require('os');
const path = require('path');
const cp = require('child_process');

const REPO = path.resolve(__dirname, '..', '..');
const args = process.argv.slice(2);
const outAt = args.indexOf('--out');
const OUT = outAt >= 0 ? args[outAt + 1] : 'C:/Users/abary/tos-audit-build/_opus/limit/limit-examples-data.v';

// the Iris column: "1.4" -> 14 (exactly one digit after the point, checked)
const iris = fs.readFileSync(path.join(REPO, 'tools/quantization-trial/iris/iris.data'), 'utf8')
  .split('\n').map((l) => l.trim()).filter((l) => l).map((l) => l.split(',')[2]);
for (const x of iris) if (!/^\d+\.\d$/.test(x)) throw new Error('iris: one digit after the point expected: ' + x);
const irisX10 = iris.map((x) => Number(x.replace('.', '')));
if (irisX10.length !== 150) throw new Error('iris: 150 rows expected, read ' + irisX10.length);

// the wave: gen-series.cjs into a temporary folder
const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'limit-examples-'));
cp.execFileSync(process.execPath, [path.join(__dirname, 'gen-series.cjs'), '--out', tmp], { stdio: 'ignore' });
const wave = fs.readFileSync(path.join(tmp, 'wave1k-128k.txt'), 'utf8').split('\n').filter((l) => l !== '').slice(0, 1024).map(Number);
fs.rmSync(tmp, { recursive: true, force: true });
if (wave.length !== 1024 || wave.some((x) => !Number.isInteger(x))) throw new Error('wave: 1024 integers expected');

function coqList(xs) {
  const rows = [];
  for (let i = 0; i < xs.length; i += 20) rows.push('   ' + xs.slice(i, i + 20).join('; '));
  return '[\n' + rows.join(';\n') + ' ]%Z.';
}

const text = [
  '(* Written by tools/tosz/gen-limit-examples.cjs. *)',
  '',
  '(** The petal length of the Iris data (third column of tools/quantization-trial/iris/iris.data),',
  '    in tenths of a centimetre, in the order of the file: 150 values. *)',
  'Definition iris_petal_x10 : list Z := ' + coqList(irisX10),
  '',
  '(** The first 1024 values of the series wave1k-128k.txt of the trial of step C5',
  '    (tools/tosz/gen-series.cjs). *)',
  'Definition wave_1024 : list Z := ' + coqList(wave),
  '',
].join('\n');
fs.mkdirSync(path.dirname(OUT), { recursive: true });
fs.writeFileSync(OUT, text);
console.log('written: ' + OUT + ' (iris_petal_x10: ' + irisX10.length + ' values, wave_1024: ' + wave.length + ' values)');
