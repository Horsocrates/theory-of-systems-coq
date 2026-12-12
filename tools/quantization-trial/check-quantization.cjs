'use strict';
// check-quantization.cjs — runs the proved checkers of the quantization trial (plan step K4) on a
// small network of your own.
//
//   node tools/quantization-trial/check-quantization.cjs <task.json> [--keep]
//
// The script only carries numbers.  It writes a temporary Rocq file that imports
// stdlib.compression.QuantizationTrial, puts your network, steps, points and boxes into it as
// exact fractions, and asks the Rocq kernel (vm_compute) to evaluate the very definitions about
// which the theorems are proved: net_bound (the bound B), max_deviation, certified_points,
// agreeing_points, certified_boxes.  Then it reads the answers of the compiler and prints them.
// The verdicts are computed by the kernel, not by this script.  With --keep the temporary folder
// is kept and its path printed, so that the .v file can be read by eye.
//
// Input (JSON).  Rational numbers are strings "p/q" or integers.
//   {
//     "net":     [ [ {"w": ["3/4", "-1/2"], "b": "1/8"}, ... ],   hidden layers: ReLU
//                  [ {"w": [...], "b": "..."}, ... ] ],           last layer: linear
//     "steps":   ["1/64", "1/64"],          one quantization step per layer
//     "R":       "1",                       every input coordinate lies in [-R, R]
//     "classes": 3,                         number of outputs (answers 0 .. classes-1)
//     "points":  [["5/64", "-3/64"], ...],  inputs at which the deviation and the answers are measured
//     "boxes":   [[["-1", "-7/8"], ["-1", "-7/8"]], ...],   optional: boxes of inputs (one interval per coordinate)
//     "labels":  [0, 2, ...]                optional: the right answer of every point
//   }
//
// Environment: ROCQ_BIN — the folder with coqc (default: the Rocq Platform 9.0 of this machine);
// TOS_BUILD — the folder of the built corpus whose src/ holds QuantizationTrial.vo (default:
// C:/Users/abary/tos-audit-build); ROCQLIB — if unset, ROCQ_BIN/../lib/coq.
//
// --emit <file> (step C5):  node check-quantization.cjs <task.json> --emit <task.txt>
// writes the same task in the plain text form read by tools/tosz/qcheck (the same checkers,
// extracted to OCaml and run as a separate program) and stops; coqc is not run.  The task file is
// named first.  Without --emit the script works as before.

const fs = require('fs');
const os = require('os');
const path = require('path');
const cp = require('child_process');

const ROCQ_BIN = process.env.ROCQ_BIN || 'C:/Programs/Rocq-Platform~9.0~2025.08/bin';
const TOS_BUILD = process.env.TOS_BUILD || 'C:/Users/abary/tos-audit-build';

function fail(msg) { console.error('ошибка: ' + msg); process.exit(2); }

const args = process.argv.slice(2);
const keep = args.includes('--keep');
const taskPath = args.find((a) => !a.startsWith('--'));
const emitAt = args.indexOf('--emit');
const emitPath = emitAt >= 0 ? args[emitAt + 1] : undefined;
if (emitAt >= 0 && (emitPath === undefined || emitPath.startsWith('--'))) fail('после --emit укажите файл: node check-quantization.cjs <задача.json> --emit <задача.txt>');
if (emitAt >= 0 && taskPath === emitPath) fail('файл задачи ставится первым: node check-quantization.cjs <задача.json> --emit <задача.txt>');
if (!taskPath) fail('укажите файл задачи: node check-quantization.cjs <задача.json> [--keep]');
let task;
try { task = JSON.parse(fs.readFileSync(taskPath, 'utf8')); } catch (e) { fail('не читается ' + taskPath + ': ' + e.message); }

// ---------------------------------------------------------------------------------------------
// Exact rationals -> Rocq
// ---------------------------------------------------------------------------------------------
function rat(v, where) {
  let s;
  if (typeof v === 'number') {
    if (!Number.isInteger(v)) fail(where + ': дробь пишется строкой "p/q", не числом с точкой: ' + v);
    s = String(v);
  } else if (typeof v === 'string') s = v.trim();
  else fail(where + ': ожидалось рациональное число, получено ' + JSON.stringify(v));
  const m = s.match(/^([+-]?\d+)(?:\s*\/\s*([+-]?\d+))?$/);
  if (!m) fail(where + ': не рациональное число: ' + JSON.stringify(v));
  let p = BigInt(m[1]), q = m[2] === undefined ? 1n : BigInt(m[2]);
  if (q === 0n) fail(where + ': знаменатель 0');
  if (q < 0n) { p = -p; q = -q; }
  return { p, q };
}
const coqQ = (r) => r.p + ' # ' + r.q;
const coqList = (xs) => '[' + xs.join('; ') + ']';

if (!Array.isArray(task.net) || task.net.length === 0) fail('"net": нужен непустой список слоёв');
const net = task.net.map((L, li) => {
  if (!Array.isArray(L) || L.length === 0) fail('слой ' + li + ': нужен непустой список нейронов');
  return L.map((nr, ni) => {
    if (!nr || !Array.isArray(nr.w)) fail('слой ' + li + ', нейрон ' + ni + ': нужны поля "w" (список) и "b"');
    return { w: nr.w.map((w, k) => rat(w, 'слой ' + li + ', нейрон ' + ni + ', вес ' + k)), b: rat(nr.b, 'слой ' + li + ', нейрон ' + ni + ', смещение') };
  });
});
if (!Array.isArray(task.steps)) fail('"steps": нужен список шагов, по одному на слой');
const steps = task.steps.map((s, i) => rat(s, 'шаг ' + i));
const R = rat(task.R, '"R"');
const classes = Number(task.classes);
if (!Number.isInteger(classes) || classes < 1) fail('"classes": нужно целое число не меньше 1');
const points = (task.points || []).map((x, i) => {
  if (!Array.isArray(x)) fail('точка ' + i + ': нужен список координат');
  return x.map((a, k) => rat(a, 'точка ' + i + ', координата ' + k));
});
const boxes = task.boxes === undefined ? null : task.boxes.map((b, i) => {
  if (!Array.isArray(b)) fail('коробка ' + i + ': нужен список отрезков');
  return b.map((iv, k) => {
    if (!Array.isArray(iv) || iv.length !== 2) fail('коробка ' + i + ', координата ' + k + ': нужна пара [нижний, верхний]');
    return [rat(iv[0], 'коробка ' + i + ', координата ' + k), rat(iv[1], 'коробка ' + i + ', координата ' + k)];
  });
});
const labels = task.labels === undefined ? null : task.labels.map((y, i) => {
  if (!Number.isInteger(y) || y < 0) fail('метка ' + i + ': нужно целое число от 0');
  return y;
});
if (labels && labels.length !== points.length) fail('"labels": меток ' + labels.length + ', точек ' + points.length);
const dim = points.length > 0 ? points[0].length : net[0][0].w.length;

// ---------------------------------------------------------------------------------------------
// --emit: the task as plain text for tools/tosz/qcheck (the numbers exactly as above, "p/q")
// ---------------------------------------------------------------------------------------------
if (emitAt >= 0) {
  const t = (r) => (r.q === 1n ? String(r.p) : r.p + '/' + r.q);
  const row = (key, xs) => [key, String(xs.length)].concat(xs).join(' ');
  const E = ['qcheck-task 1', 'task ' + taskPath, 'dim ' + dim, 'classes ' + classes, 'layers ' + net.length];
  for (const L of net) {
    E.push('layer ' + L.length);
    for (const nr of L) E.push(row('neuron', nr.w.map(t)) + ' ' + t(nr.b));
  }
  E.push(row('steps', steps.map(t)));
  E.push('R ' + t(R));
  E.push('points ' + points.length);
  for (const x of points) E.push(row('point', x.map(t)));
  if (boxes) {
    E.push('boxes ' + boxes.length);
    for (const b of boxes) E.push(['box', String(b.length)].concat(b.map((iv) => t(iv[0]) + ' ' + t(iv[1]))).join(' '));
  } else E.push('boxes none');
  E.push(labels ? row('labels', labels.map(String)) : 'labels none');
  E.push('end');
  fs.writeFileSync(emitPath, E.join('\n') + '\n');
  console.log('задача для qcheck записана: ' + emitPath + ' (coqc не запускался)');
  process.exit(0);
}

// ---------------------------------------------------------------------------------------------
// The Rocq file
// ---------------------------------------------------------------------------------------------
const neuron = (nr) => '(' + coqList(nr.w.map(coqQ)) + ', ' + coqQ(nr.b) + ')';
const V = [];
V.push('(* Written by tools/quantization-trial/check-quantization.cjs from ' + path.basename(taskPath) + '. *)');
V.push('From Stdlib Require Import QArith ZArith List Bool.');
V.push('From ToS Require Import stdlib.NeuralNet.');
V.push('From ToS Require Import stdlib.compression.WeightPerturbationBound.');
V.push('From ToS Require Import stdlib.compression.WeightQuantizationBound.');
V.push('From ToS Require Import stdlib.compression.AnswerPreservation.');
V.push('From ToS Require Import stdlib.compression.QuantizationTrial.');
V.push('Import ListNotations.');
V.push('Open Scope Q_scope.');
V.push('');
V.push('Definition task_net : list Layer :=');
V.push('  [ ' + net.map((L) => '[ ' + L.map(neuron).join(';\n      ') + ' ]').join(';\n    ') + ' ].');
V.push('Definition task_steps : list Q := ' + coqList(steps.map(coqQ)) + '.');
V.push('Definition task_R : Q := ' + coqQ(R) + '.');
V.push('Definition task_n : nat := ' + dim + '%nat.');
V.push('Definition task_classes : nat := ' + classes + '%nat.');
V.push('Definition task_points : list (list Q) :=');
V.push('  [ ' + points.map((x) => coqList(x.map(coqQ))).join(';\n    ') + ' ].');
if (boxes) {
  V.push('Definition task_boxes : list IBox :=');
  V.push('  [ ' + boxes.map((b) => coqList(b.map((iv) => '(' + coqQ(iv[0]) + ', ' + coqQ(iv[1]) + ')'))).join(';\n    ') + ' ].');
}
if (labels) {
  V.push('Definition task_labelled : list (list Q * nat) := combine task_points ' + coqList(labels.map((y) => y + '%nat')) + '.');
}
V.push('Definition pq (r : Q) : Z * Z := let r\' := Qred r in (Qnum r\', Zpos (Qden r\')).');
V.push('');
V.push('(* 1. premises of max_deviation_le_bound and of the checkers *)');
V.push('Eval vm_compute in (Nat.eqb (length task_steps) (length task_net), forallb (fun s => ltb_Q 0 s) task_steps, Qle_bool 0 task_R, points_ok task_R task_n task_points).');
V.push('(* 2. the proved bound B *)');
V.push('Eval vm_compute in (pq (net_bound (half_steps task_steps) task_net task_n task_R 0)).');
V.push('(* 3. the measured largest deviation on the points *)');
V.push('Eval vm_compute in (pq (max_deviation task_steps task_net task_points)).');
V.push('(* 4. points with the certificate; points where the answer agrees *)');
V.push('Eval vm_compute in (certified_points task_steps task_net task_R task_points).');
V.push('Eval vm_compute in (agreeing_points task_steps task_net task_points).');
if (boxes) {
  V.push('(* 5. boxes with the certificate *)');
  V.push('Eval vm_compute in (certified_boxes task_steps task_net task_R task_classes task_boxes).');
}
if (labels) {
  V.push('(* 6. correct answers of the original and of the quantized network *)');
  V.push('Eval vm_compute in (correct_points task_net task_labelled).');
  V.push('Eval vm_compute in (correct_points (quantize_net task_steps task_net) task_labelled).');
}
V.push('');

// ---------------------------------------------------------------------------------------------
// Run coqc
// ---------------------------------------------------------------------------------------------
const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'quant-check-'));
const vfile = path.join(tmp, 'CheckTask.v');
fs.writeFileSync(vfile, V.join('\n'));
const coqc = fs.existsSync(path.join(ROCQ_BIN, 'coqc.exe')) ? path.join(ROCQ_BIN, 'coqc.exe') : path.join(ROCQ_BIN, 'coqc');
const env = Object.assign({}, process.env);
if (!env.ROCQLIB) env.ROCQLIB = path.resolve(ROCQ_BIN, '..', 'lib', 'coq');
const t0 = process.hrtime.bigint();
let out;
try {
  out = cp.execFileSync(coqc, ['-Q', path.join(TOS_BUILD, 'src'), 'ToS', 'CheckTask.v'],
                        { cwd: tmp, env, encoding: 'utf8', maxBuffer: 64 * 1024 * 1024, stdio: ['ignore', 'pipe', 'pipe'] });
} catch (e) {
  console.error(String(e.stdout || '') + String(e.stderr || ''));
  console.error('coqc завершился с ошибкой; файл: ' + vfile);
  process.exit(1);
}
const seconds = Number(process.hrtime.bigint() - t0) / 1e9;

// every answer of Eval: "= <value>" then ": <type>"
const vals = [];
const re = /^\s*=\s*([\s\S]*?)\n\s*:\s*([^\n]*)$/gm;
let m;
while ((m = re.exec(out)) !== null) vals.push(m[1].replace(/\s+/g, ' ').trim());
const expected = 5 + (boxes ? 1 : 0) + (labels ? 2 : 0);
if (vals.length !== expected) {
  console.error(out);
  fail('ожидалось ответов ядра: ' + expected + ', прочитано: ' + vals.length);
}
const pair = (s) => { const n = s.replace(/%Z/g, '').match(/-?\d+/g); return { p: BigInt(n[0]), q: BigInt(n[1]) }; };
const nat = (s) => Number(s.replace('%nat', ''));
const decimal = (r) => (Number((r.p * 10n ** 20n) / r.q) / 1e20).toPrecision(6);
const shown = (r) => (r.q === 1n ? String(r.p) : r.p + '/' + r.q);

const prem = vals[0].replace(/[()\s]/g, '').split(',');
const B = pair(vals[1]), dev = pair(vals[2]);
let k = 3;
const cpts = nat(vals[k++]), agree = nat(vals[k++]);
const cbox = boxes ? nat(vals[k++]) : null;
const corrO = labels ? nat(vals[k++]) : null, corrQ = labels ? nat(vals[k++]) : null;

console.log('задача: ' + taskPath);
console.log('сеть: ' + net.map((L) => L.length).join('-') + ' нейронов по слоям, входов ' + dim + '; шаги: ' + steps.map(shown).join(', ') + '; R = ' + shown(R));
console.log('посылки теорем (число шагов = числу слоёв, шаги > 0, R >= 0, точки в коробке и нужной длины): ' + prem.join(', '));
if (prem.some((v) => v !== 'true')) console.log('  ВНИМАНИЕ: не все посылки выполнены — теорема о границе к этим данным не применяется.');
console.log('граница B:                          ' + shown(B) + '  (≈ ' + decimal(B) + ')');
console.log('измеренное наибольшее отклонение:   ' + shown(dev) + '  (≈ ' + decimal(dev) + ') на ' + points.length + ' точках');
console.log('точек с сертификатом:               ' + cpts + ' из ' + points.length);
console.log('точек с совпавшим ответом:          ' + agree + ' из ' + points.length);
if (boxes) console.log('коробок с сертификатом:             ' + cbox + ' из ' + boxes.length);
if (labels) console.log('верных ответов: исходная сеть ' + corrO + ', квантованная ' + corrQ + ' из ' + points.length);
console.log('время счёта (coqc целиком): ' + seconds.toFixed(1) + ' с');
if (keep) console.log('файл .v сохранён: ' + vfile);
else fs.rmSync(tmp, { recursive: true, force: true });
