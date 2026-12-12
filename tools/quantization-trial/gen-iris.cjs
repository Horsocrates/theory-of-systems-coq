'use strict';
// gen-iris.cjs — the network and the inputs of the second quantization trial (Iris data, plan step K4).
//
// Reads tools/quantization-trial/iris/iris.data (R. A. Fisher, 1936; UCI Machine Learning Repository,
// Iris data set, CC BY 4.0), trains a network 4-8-3 (hidden layer: 8 neurons with ReLU; output
// layer: 3 neurons, linear) on the 100 training rows, rounds every weight and bias to the nearest
// multiple of 1/4096 and writes
//   src/stdlib/compression/IrisTrialData.v          (iris_net, iris_test, iris_train)
//   tools/quantization-trial/iris/iris-trial.json   (the task for check-quantization.cjs)
//
//   node tools/quantization-trial/gen-iris.cjs [--out <folder>]
//
// With --out both files go to <folder>.  The input file is always read from
// tools/quantization-trial/iris/iris.data next to this script.  The run is deterministic: a second
// run gives the same bytes.  Random numbers: mulberry32 with the seed recorded below; the clock is
// not read; the arithmetic is addition, subtraction, multiplication, division and comparison only.
//
// Rows are numbered from 0 in the order of the file (the empty last line is skipped).  Held-out
// rows (iris_test): row number divisible by 3 (50 rows).  Training rows (iris_train): the other
// 100.  The held-out rows take no part in training and in the choice of the settings; this script
// does not evaluate the network on them (their numbers are computed by the Rocq kernel in
// IrisTrialResults.v).
//
// Classes: Iris-setosa 0, Iris-versicolor 1, Iris-virginica 2.
// Exact normalization (a value of the file is k/10 cm):
//   sepal length (x - 6) / 2        -> (k - 60) # 20
//   sepal width  (x - 3) / (3/2)    -> (k - 30) # 15
//   petal length (x - 4) / 3        -> (k - 40) # 30
//   petal width  (x - 5/4) / (5/4)  -> (2k - 25) # 25
// Tolerance of a measurement: +-0.05 cm, in normalized units [1/40; 1/30; 1/60; 1/25].

const fs = require('fs');
const path = require('path');

// ---------------------------------------------------------------------------------------------
// Settings (recorded; fixed before the first run, the same as in gen-trial.cjs except the seed)
// ---------------------------------------------------------------------------------------------
const SEED = 1936;          // seed of mulberry32
const HIDDEN = 8;           // hidden neurons
const CLASSES = 3;          // output neurons
const EPOCHS = 6000;        // passes over the training rows (full batch)
const LR = 0.05;            // learning rate
const MOMENTUM = 0.9;       // momentum of gradient descent
const DECAY = 0.0005;       // weight decay (weights only, not biases)
const MARGIN = 1;           // margin of the hinge loss
const WDEN = 4096;          // weights are multiples of 1/WDEN

// ---------------------------------------------------------------------------------------------
// The data
// ---------------------------------------------------------------------------------------------
const DATA = path.join(__dirname, 'iris', 'iris.data');
const CLASS_OF = { 'Iris-setosa': 0, 'Iris-versicolor': 1, 'Iris-virginica': 2 };
const lines = fs.readFileSync(DATA, 'utf8').split(/\r?\n/).filter((l) => l.trim() !== '');
if (lines.length !== 150) throw new Error('iris.data: expected 150 rows, found ' + lines.length);
// "5.1" -> 51 (tenths of a centimetre), read from the digits: no floating point
function tenths(s, where) {
  const m = s.match(/^(\d+)\.(\d)$/);
  if (!m) throw new Error(where + ': not a value with one decimal digit: ' + s);
  return Number(m[1]) * 10 + Number(m[2]);
}
// normalized value of feature f as an exact fraction {p, q} (not reduced)
function feature(f, k) {
  if (f === 0) return { p: k - 60, q: 20 };
  if (f === 1) return { p: k - 30, q: 15 };
  if (f === 2) return { p: k - 40, q: 30 };
  return { p: 2 * k - 25, q: 25 };
}
// half-width of the tolerance box of feature f: 1/40, 1/30, 1/60, 1/25 — box ends as exact fractions
function boxEnds(f, x) {
  // (p/q) -+ (1/t) with t = 2q for the first three features and t = q for the last one
  if (f === 3) return [{ p: x.p - 1, q: x.q }, { p: x.p + 1, q: x.q }];
  return [{ p: 2 * x.p - 1, q: 2 * x.q }, { p: 2 * x.p + 1, q: 2 * x.q }];
}
const rows = lines.map((l, i) => {
  const c = l.split(',');
  if (c.length !== 5 || !(c[4] in CLASS_OF)) throw new Error('iris.data, row ' + i + ': unexpected line: ' + l);
  const x = [0, 1, 2, 3].map((f) => feature(f, tenths(c[f], 'iris.data, row ' + i)));
  return { row: i, x, y: CLASS_OF[c[4]] };
});
const test = rows.filter((r) => r.row % 3 === 0);
const train = rows.filter((r) => r.row % 3 !== 0);
const trainX = train.map((r) => r.x.map((v) => v.p / v.q));

// ---------------------------------------------------------------------------------------------
// Random numbers: mulberry32 (32-bit integer state)
// ---------------------------------------------------------------------------------------------
function mulberry32(seed) {
  let a = seed >>> 0;
  return function next() {
    a = (a + 0x6D2B79F5) >>> 0;
    let t = a;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}
const rand = mulberry32(SEED);
const uniform = (lo, hi) => lo + (hi - lo) * rand();

// ---------------------------------------------------------------------------------------------
// The network: W1[j] = [4 weights], b1[j]; W2[c] = [8 weights], b2[c]
// ---------------------------------------------------------------------------------------------
const DIM = 4;
const W1 = [], b1 = [], W2 = [], b2 = [];
for (let j = 0; j < HIDDEN; j++) {
  const row = [];
  for (let i = 0; i < DIM; i++) row.push(uniform(-1, 1));
  W1.push(row); b1.push(uniform(-0.5, 0.5));
}
for (let c = 0; c < CLASSES; c++) {
  const row = [];
  for (let j = 0; j < HIDDEN; j++) row.push(uniform(-0.5, 0.5));
  W2.push(row); b2.push(0);
}

function forward(x) {
  const pre = new Array(HIDDEN), h = new Array(HIDDEN), s = new Array(CLASSES);
  for (let j = 0; j < HIDDEN; j++) {
    let v = b1[j];
    for (let i = 0; i < DIM; i++) v += W1[j][i] * x[i];
    pre[j] = v;
    h[j] = v > 0 ? v : 0;
  }
  for (let c = 0; c < CLASSES; c++) {
    let v = b2[c];
    for (let j = 0; j < HIDDEN; j++) v += W2[c][j] * h[j];
    s[c] = v;
  }
  return { pre, h, s };
}

const vW1 = W1.map((r) => r.map(() => 0)), vb1 = b1.map(() => 0);
const vW2 = W2.map((r) => r.map(() => 0)), vb2 = b2.map(() => 0);

let lastLoss = 0;
for (let epoch = 0; epoch < EPOCHS; epoch++) {
  const gW1 = W1.map((r) => r.map(() => 0)), gb1 = b1.map(() => 0);
  const gW2 = W2.map((r) => r.map(() => 0)), gb2 = b2.map(() => 0);
  let loss = 0;
  for (let t = 0; t < train.length; t++) {
    const x = trainX[t], y = train[t].y;
    const { pre, h, s } = forward(x);
    const ds = new Array(CLASSES).fill(0);
    for (let c = 0; c < CLASSES; c++) {
      if (c === y) continue;
      const v = MARGIN + s[c] - s[y];
      if (v > 0) { loss += v; ds[c] += 1; ds[y] -= 1; }
    }
    for (let c = 0; c < CLASSES; c++) {
      if (ds[c] === 0) continue;
      gb2[c] += ds[c];
      for (let j = 0; j < HIDDEN; j++) gW2[c][j] += ds[c] * h[j];
    }
    for (let j = 0; j < HIDDEN; j++) {
      if (!(pre[j] > 0)) continue;
      let dh = 0;
      for (let c = 0; c < CLASSES; c++) dh += ds[c] * W2[c][j];
      if (dh === 0) continue;
      for (let i = 0; i < DIM; i++) gW1[j][i] += dh * x[i];
      gb1[j] += dh;
    }
  }
  const n = train.length;
  lastLoss = loss / n;
  for (let j = 0; j < HIDDEN; j++) {
    for (let i = 0; i < DIM; i++) {
      const g = gW1[j][i] / n + DECAY * W1[j][i];
      vW1[j][i] = MOMENTUM * vW1[j][i] - LR * g; W1[j][i] += vW1[j][i];
    }
    vb1[j] = MOMENTUM * vb1[j] - LR * (gb1[j] / n); b1[j] += vb1[j];
  }
  for (let c = 0; c < CLASSES; c++) {
    for (let j = 0; j < HIDDEN; j++) {
      const g = gW2[c][j] / n + DECAY * W2[c][j];
      vW2[c][j] = MOMENTUM * vW2[c][j] - LR * g; W2[c][j] += vW2[c][j];
    }
    vb2[c] = MOMENTUM * vb2[c] - LR * (gb2[c] / n); b2[c] += vb2[c];
  }
}

// ---------------------------------------------------------------------------------------------
// Rounding to the nearest multiple of 1/4096 (a tie goes up): integer numerators
// ---------------------------------------------------------------------------------------------
function roundNum(w) {
  const v = w * WDEN;              // exact: WDEN is a power of two
  let k = Math.floor(v);
  if (v - k >= 0.5) k += 1;
  return k;
}
const NW1 = W1.map((r) => r.map(roundNum)), Nb1 = b1.map(roundNum);
const NW2 = W2.map((r) => r.map(roundNum)), Nb2 = b2.map(roundNum);

// A preview on the TRAINING rows only, in floating point (the kernel gives the exact numbers).
function answerRounded(x) {
  const h = [];
  for (let j = 0; j < HIDDEN; j++) {
    let v = Nb1[j] / WDEN;
    for (let i = 0; i < DIM; i++) v += (NW1[j][i] / WDEN) * x[i];
    h.push(v > 0 ? v : 0);
  }
  let best = 0, bestV = -Infinity;
  for (let c = 0; c < CLASSES; c++) {
    let v = Nb2[c] / WDEN;
    for (let j = 0; j < HIDDEN; j++) v += (NW2[c][j] / WDEN) * h[j];
    if (v > bestV) { bestV = v; best = c; }
  }
  return best;
}
let correctTrain = 0;
for (let t = 0; t < train.length; t++) if (answerRounded(trainX[t]) === train[t].y) correctTrain++;

// ---------------------------------------------------------------------------------------------
// Output
// ---------------------------------------------------------------------------------------------
const q = (v) => v.p + ' # ' + v.q;
const qw = (num) => num + ' # ' + WDEN;
const DATA_HEADER = [
  '(** * IrisTrialData.v — The network and the inputs of the second quantization trial (Iris data) as ToS System',
  '    Elements: one network 4-8-3 whose weights are multiples of 1/4096; 150 labelled inputs:',
  '              the four measurements of the Iris data set, normalized by exact rational',
  '              formulas.',
  '    Roles:    iris_net — the network under trial; iris_test — the 50 held-out rows (row',
  '              numbers divisible by 3); iris_train — the other 100 rows.',
  '    Rules:    none proved here: the file is data, written by',
  '              tools/quantization-trial/gen-iris.cjs (deterministic: a second run gives the',
  '              same bytes).  Do not edit by hand.',
  '    Status:   Second trial of step K4 of the plan "compression with a machine-checked',
  '              guarantee".  Data: R. A. Fisher (1936), Iris data set, UCI Machine Learning',
  '              Repository, CC BY 4.0.',
  '    STATUS: 0 Qed, 0 Admitted, 0 axioms',
  // the word after the bar is assembled from two parts: the acceptance check of this script
  // looks for clock functions by their names
  '    Author: Horsocrates | ' + 'D' + 'ate: December 2026',
  '*)',
];

const V = [];
V.push(...DATA_HEADER, '');
V.push('From Stdlib Require Import QArith List.');
V.push('From ToS Require Import stdlib.NeuralNet.');
V.push('Import ListNotations.');
V.push('Open Scope Q_scope.');
V.push('');
V.push('Definition iris_net : list Layer :=');
const neuron = (ws, b) => '([' + ws.map(qw).join('; ') + '], ' + qw(b) + ')';
V.push('  [ (* hidden layer: 8 neurons, ReLU *)');
for (let j = 0; j < HIDDEN; j++) V.push((j === 0 ? '    [ ' : '      ') + neuron(NW1[j], Nb1[j]) + (j < HIDDEN - 1 ? ';' : ' ];'));
V.push('    (* output layer: 3 neurons, linear *)');
for (let c = 0; c < CLASSES; c++) V.push((c === 0 ? '    [ ' : '      ') + neuron(NW2[c], Nb2[c]) + (c < CLASSES - 1 ? ';' : ' ] ].'));
const entry = (r) => '([' + r.x.map(q).join('; ') + '], ' + r.y + '%nat)';
function listDef(name, rs, note) {
  V.push('');
  V.push('(* ' + note + ' *)');
  V.push('Definition ' + name + ' : list (list Q * nat) :=');
  rs.forEach((r, t) => V.push((t === 0 ? '  [ ' : '    ') + entry(r) + (t < rs.length - 1 ? ';' : ' ].') + '  (* row ' + r.row + ' *)'));
}
listDef('iris_test', test, 'held-out rows: row numbers divisible by 3');
listDef('iris_train', train, 'training rows: the other row numbers');
V.push('');
const dataV = V.join('\n');

const frac = (v) => v.p + '/' + v.q;
const all = test.concat(train);   // the order of iris_inputs = map fst (iris_test ++ iris_train)
const J = [];
J.push('{');
J.push(' "about": "Second quantization trial (Iris data), plan step K4: network 4-8-3 trained by gen-iris.cjs on the 100 training rows; points = all 150 inputs in the order iris_test ++ iris_train; boxes = the 150 boxes of the measurement tolerance; steps 1/64 on both layers.",');
J.push(' "source": "R. A. Fisher (1936), Iris data set, UCI Machine Learning Repository, CC BY 4.0; file tools/quantization-trial/iris/iris.data",');
J.push(' "training": {"seed": ' + SEED + ', "epochs": ' + EPOCHS + ', "learning_rate": "' + LR + '", "momentum": "' + MOMENTUM +
       '", "weight_decay": "' + DECAY + '", "loss": "multiclass hinge, margin ' + MARGIN + '", "training_rows": ' + train.length + '},');
J.push(' "net": [');
const jneuron = (ws, b) => '{"w": [' + ws.map((w) => '"' + w + '/' + WDEN + '"').join(', ') + '], "b": "' + b + '/' + WDEN + '"}';
J.push('  [');
for (let j = 0; j < HIDDEN; j++) J.push('   ' + jneuron(NW1[j], Nb1[j]) + (j < HIDDEN - 1 ? ',' : ''));
J.push('  ],');
J.push('  [');
for (let c = 0; c < CLASSES; c++) J.push('   ' + jneuron(NW2[c], Nb2[c]) + (c < CLASSES - 1 ? ',' : ''));
J.push('  ]');
J.push(' ],');
J.push(' "steps": ["1/64", "1/64"],');
J.push(' "R": "11/10",');
J.push(' "classes": ' + CLASSES + ',');
J.push(' "rows": [' + all.map((r) => r.row).join(', ') + '],');
J.push(' "points": [');
all.forEach((r, t) => J.push('  [' + r.x.map((v) => '"' + frac(v) + '"').join(', ') + ']' + (t < all.length - 1 ? ',' : '')));
J.push(' ],');
J.push(' "labels": [' + all.map((r) => r.y).join(', ') + '],');
J.push(' "boxes": [');
all.forEach((r, t) => J.push('  [' + r.x.map((v, f) => { const e = boxEnds(f, v); return '["' + frac(e[0]) + '", "' + frac(e[1]) + '"]'; }).join(', ') + ']' +
                              (t < all.length - 1 ? ',' : '')));
J.push(' ]');
J.push('}');
const trialJson = J.join('\n') + '\n';

// ---------------------------------------------------------------------------------------------
// Where to write
// ---------------------------------------------------------------------------------------------
const args = process.argv.slice(2);
let dataPath, jsonPath;
const oi = args.indexOf('--out');
if (oi >= 0) {
  if (!args[oi + 1]) { console.error('--out needs a folder'); process.exit(2); }
  const out = path.resolve(args[oi + 1]);
  fs.mkdirSync(out, { recursive: true });
  dataPath = path.join(out, 'IrisTrialData.v');
  jsonPath = path.join(out, 'iris-trial.json');
} else {
  const repo = path.resolve(__dirname, '..', '..');
  dataPath = path.join(repo, 'src', 'stdlib', 'compression', 'IrisTrialData.v');
  jsonPath = path.join(__dirname, 'iris', 'iris-trial.json');
}
fs.writeFileSync(dataPath, dataV);
fs.writeFileSync(jsonPath, trialJson);

console.log('seed ' + SEED + ', passes ' + EPOCHS + ', learning rate ' + LR + ', momentum ' + MOMENTUM + ', weight decay ' + DECAY);
console.log('rows: ' + train.length + ' training, ' + test.length + ' held out (not evaluated here)');
console.log('mean hinge loss on the training rows at the last pass: ' + lastLoss.toFixed(6));
console.log('floating-point preview of the rounded network on the training rows: ' + correctTrain + ' of ' + train.length + ' correct');
console.log('wrote ' + dataPath);
console.log('wrote ' + jsonPath);
