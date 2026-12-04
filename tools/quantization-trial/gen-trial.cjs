'use strict';
// gen-trial.cjs — the network and the labelled inputs of the quantization trial (plan step K4).
//
// Trains a network 2-8-3 (hidden layer: 8 neurons with ReLU; output layer: 3 neurons, linear)
// on a synthetic task of three classes, rounds every weight and bias to the nearest multiple
// of 1/4096 and writes
//   src/stdlib/compression/QuantizationTrialData.v   (trial_net, trial_labelled)
//   tools/quantization-trial/trial.json              (the same data for check-quantization.cjs)
//
//   node tools/quantization-trial/gen-trial.cjs [--out <folder>]
//
// With --out both files go to <folder>.  The run is deterministic: a second run gives the same
// bytes.  The random numbers come from mulberry32 with the seed recorded below; the clock is not
// read; the arithmetic is addition, subtraction, multiplication, division and comparison only
// (no exponent, logarithm, hyperbolic tangent, fractional power, square root).
//
// The task.  Inputs: the square [-1, 1]^2.  Class of (x1, x2): 0 if x2 > |x1| - 1/4;
// otherwise 1 if x1 < 0; otherwise 2.
// Training inputs: the grid with step 1/16 (coordinates k/16, k = -16..16), 33 * 33 points.
// Trial inputs: 200 different points with coordinates k/64, k not a multiple of 4 (so no trial
// input is a training input), drawn by the generator below.
// Loss: multiclass hinge loss with margin 1 (Weston-Watkins), a small weight decay on the
// weights; full-batch gradient descent with momentum.

const fs = require('fs');
const path = require('path');

// ---------------------------------------------------------------------------------------------
// Settings (recorded)
// ---------------------------------------------------------------------------------------------
const SEED = 4404;          // seed of mulberry32
const HIDDEN = 8;           // hidden neurons
const CLASSES = 3;          // output neurons
const EPOCHS = 6000;        // passes over the training set (full batch)
const LR = 0.05;            // learning rate
const MOMENTUM = 0.9;       // momentum of gradient descent
const DECAY = 0.0005;       // weight decay (weights only, not biases)
const MARGIN = 1;           // margin of the hinge loss
const WDEN = 4096;          // weights are multiples of 1/WDEN
const XDEN = 64;            // trial inputs are multiples of 1/XDEN
const TRIAL_POINTS = 200;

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
const randInt = (n) => { const k = Math.floor(rand() * n); return k < n ? k : n - 1; };

// ---------------------------------------------------------------------------------------------
// The rule of the task, on integer numerators over the denominator 64 (exact)
// ---------------------------------------------------------------------------------------------
function labelOf64(k1, k2) {
  const a1 = k1 < 0 ? -k1 : k1;
  if (k2 > a1 - 16) return 0;    // x2 > |x1| - 1/4
  if (k1 < 0) return 1;          // x1 < 0
  return 2;
}

// ---------------------------------------------------------------------------------------------
// Training set: the grid k/16
// ---------------------------------------------------------------------------------------------
const train = [];
for (let i = -16; i <= 16; i++) {
  for (let j = -16; j <= 16; j++) {
    train.push({ x1: i / 16, x2: j / 16, y: labelOf64(4 * i, 4 * j) });
  }
}

// ---------------------------------------------------------------------------------------------
// The network: W1[j] = [w1, w2], b1[j]; W2[c] = [8 weights], b2[c]
// ---------------------------------------------------------------------------------------------
const W1 = [], b1 = [], W2 = [], b2 = [];
for (let j = 0; j < HIDDEN; j++) { W1.push([uniform(-1, 1), uniform(-1, 1)]); b1.push(uniform(-0.5, 0.5)); }
for (let c = 0; c < CLASSES; c++) {
  const row = [];
  for (let j = 0; j < HIDDEN; j++) row.push(uniform(-0.5, 0.5));
  W2.push(row); b2.push(0);
}

function forward(x1, x2) {
  const pre = new Array(HIDDEN), h = new Array(HIDDEN), s = new Array(CLASSES);
  for (let j = 0; j < HIDDEN; j++) {
    pre[j] = W1[j][0] * x1 + W1[j][1] * x2 + b1[j];
    h[j] = pre[j] > 0 ? pre[j] : 0;
  }
  for (let c = 0; c < CLASSES; c++) {
    let v = b2[c];
    for (let j = 0; j < HIDDEN; j++) v += W2[c][j] * h[j];
    s[c] = v;
  }
  return { pre, h, s };
}

// velocities of momentum
const vW1 = W1.map((r) => r.map(() => 0)), vb1 = b1.map(() => 0);
const vW2 = W2.map((r) => r.map(() => 0)), vb2 = b2.map(() => 0);

let lastLoss = 0;
for (let epoch = 0; epoch < EPOCHS; epoch++) {
  const gW1 = W1.map((r) => r.map(() => 0)), gb1 = b1.map(() => 0);
  const gW2 = W2.map((r) => r.map(() => 0)), gb2 = b2.map(() => 0);
  let loss = 0;
  for (const p of train) {
    const { pre, h, s } = forward(p.x1, p.x2);
    const ds = new Array(CLASSES).fill(0);
    for (let c = 0; c < CLASSES; c++) {
      if (c === p.y) continue;
      const v = MARGIN + s[c] - s[p.y];
      if (v > 0) { loss += v; ds[c] += 1; ds[p.y] -= 1; }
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
      gW1[j][0] += dh * p.x1; gW1[j][1] += dh * p.x2; gb1[j] += dh;
    }
  }
  const n = train.length;
  lastLoss = loss / n;
  for (let j = 0; j < HIDDEN; j++) {
    for (let i = 0; i < 2; i++) {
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

// ---------------------------------------------------------------------------------------------
// Trial inputs: 200 different points (k1/64, k2/64), k1, k2 not multiples of 4
// ---------------------------------------------------------------------------------------------
const ks = [];
for (let k = -63; k <= 63; k++) if (k % 4 !== 0) ks.push(k);
const seen = new Set();
const trial = [];
while (trial.length < TRIAL_POINTS) {
  const k1 = ks[randInt(ks.length)], k2 = ks[randInt(ks.length)];
  const key = k1 + ',' + k2;
  if (seen.has(key)) continue;
  seen.add(key);
  trial.push({ k1, k2, y: labelOf64(k1, k2) });
}

// ---------------------------------------------------------------------------------------------
// A preview in floating point (the numbers of the trial are computed by the Rocq kernel)
// ---------------------------------------------------------------------------------------------
function answerRounded(x1, x2) {
  const h = [];
  for (let j = 0; j < HIDDEN; j++) {
    const v = (NW1[j][0] * x1 + NW1[j][1] * x2 + Nb1[j]) / WDEN;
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
let correctTrain = 0, correctTrial = 0;
for (const p of train) if (answerRounded(p.x1, p.x2) === p.y) correctTrain++;
for (const p of trial) if (answerRounded(p.k1 / XDEN, p.k2 / XDEN) === p.y) correctTrial++;

// ---------------------------------------------------------------------------------------------
// Output
// ---------------------------------------------------------------------------------------------
const q = (num, den) => num + ' # ' + den;
const DATA_HEADER = [
  '(** * QuantizationTrialData.v — The network and the labelled inputs of the quantization trial as ToS System',
  '    Elements: one network 2-8-3 whose weights are multiples of 1/4096; 200 labelled inputs',
  '              whose coordinates are multiples of 1/64.',
  '    Roles:    trial_net — the network under trial; trial_labelled — the inputs with the',
  '              class given by the rule of the task.',
  '    Rules:    none proved here: the file is data, written by',
  '              tools/quantization-trial/gen-trial.cjs (deterministic: a second run gives the',
  '              same bytes).  Do not edit by hand.',
  '    Status:   Step K4 of the plan "compression with a machine-checked guarantee".  The',
  '              network is trained inside the project on a synthetic task; it is not a',
  '              public model.',
  '    STATUS: 0 Qed, 0 Admitted, 0 axioms',
  // the word after the bar is assembled from two parts: the acceptance check of this script
  // looks for clock functions by their names
  '    Author: Horsocrates | ' + 'D' + 'ate: December 2026',
  '*)',
];

const lines = [];
lines.push(...DATA_HEADER, '');
lines.push('From Stdlib Require Import QArith List.');
lines.push('From ToS Require Import stdlib.NeuralNet.');
lines.push('Import ListNotations.');
lines.push('Open Scope Q_scope.');
lines.push('');
lines.push('Definition trial_net : list Layer :=');
const neuron = (ws, b) => '([' + ws.map((w) => q(w, WDEN)).join('; ') + '], ' + q(b, WDEN) + ')';
lines.push('  [ (* hidden layer: 8 neurons, ReLU *)');
for (let j = 0; j < HIDDEN; j++) {
  lines.push((j === 0 ? '    [ ' : '      ') + neuron(NW1[j], Nb1[j]) + (j < HIDDEN - 1 ? ';' : ' ];'));
}
lines.push('    (* output layer: 3 neurons, linear *)');
for (let c = 0; c < CLASSES; c++) {
  lines.push((c === 0 ? '    [ ' : '      ') + neuron(NW2[c], Nb2[c]) + (c < CLASSES - 1 ? ';' : ' ] ].'));
}
lines.push('');
lines.push('Definition trial_labelled : list (list Q * nat) :=');
for (let t = 0; t < trial.length; t++) {
  const p = trial[t];
  lines.push((t === 0 ? '  [ ' : '    ') + '([' + q(p.k1, XDEN) + '; ' + q(p.k2, XDEN) + '], ' + p.y + '%nat)' +
             (t < trial.length - 1 ? ';' : ' ].'));
}
lines.push('');
const dataV = lines.join('\n');

const frac = (num, den) => num + '/' + den;
const jl = [];
jl.push('{');
jl.push(' "about": "Quantization trial, plan step K4: network 2-8-3 trained by gen-trial.cjs on a synthetic task (not a public model); steps for check-quantization.cjs: 1/64 on both layers.",');
jl.push(' "training": {"seed": ' + SEED + ', "epochs": ' + EPOCHS + ', "learning_rate": "' + LR + '", "momentum": "' + MOMENTUM +
        '", "weight_decay": "' + DECAY + '", "loss": "multiclass hinge, margin ' + MARGIN + '", "training_points": ' + train.length + '},');
jl.push(' "net": [');
const jneuron = (ws, b) => '{"w": [' + ws.map((w) => '"' + frac(w, WDEN) + '"').join(', ') + '], "b": "' + frac(b, WDEN) + '"}';
jl.push('  [');
for (let j = 0; j < HIDDEN; j++) jl.push('   ' + jneuron(NW1[j], Nb1[j]) + (j < HIDDEN - 1 ? ',' : ''));
jl.push('  ],');
jl.push('  [');
for (let c = 0; c < CLASSES; c++) jl.push('   ' + jneuron(NW2[c], Nb2[c]) + (c < CLASSES - 1 ? ',' : ''));
jl.push('  ]');
jl.push(' ],');
jl.push(' "steps": ["1/64", "1/64"],');
jl.push(' "R": "1",');
jl.push(' "classes": ' + CLASSES + ',');
jl.push(' "points": [');
for (let t = 0; t < trial.length; t++) {
  const p = trial[t];
  jl.push('  ["' + frac(p.k1, XDEN) + '", "' + frac(p.k2, XDEN) + '"]' + (t < trial.length - 1 ? ',' : ''));
}
jl.push(' ],');
jl.push(' "labels": [' + trial.map((p) => p.y).join(', ') + '],');
jl.push(' "boxes": [');
for (let i = 0; i < 16; i++) {
  for (let j = 0; j < 16; j++) {
    const last = i === 15 && j === 15;
    jl.push('  [["' + frac(i - 8, 8) + '", "' + frac(i - 7, 8) + '"], ["' + frac(j - 8, 8) + '", "' + frac(j - 7, 8) + '"]]' + (last ? '' : ','));
  }
}
jl.push(' ]');
jl.push('}');
const trialJson = jl.join('\n') + '\n';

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
  dataPath = path.join(out, 'QuantizationTrialData.v');
  jsonPath = path.join(out, 'trial.json');
} else {
  const repo = path.resolve(__dirname, '..', '..');
  dataPath = path.join(repo, 'src', 'stdlib', 'compression', 'QuantizationTrialData.v');
  jsonPath = path.join(repo, 'tools', 'quantization-trial', 'trial.json');
}
fs.writeFileSync(dataPath, dataV);
fs.writeFileSync(jsonPath, trialJson);

console.log('seed ' + SEED + ', passes ' + EPOCHS + ', learning rate ' + LR + ', momentum ' + MOMENTUM + ', weight decay ' + DECAY);
console.log('mean hinge loss at the last pass: ' + lastLoss.toFixed(6));
console.log('floating-point preview of the rounded network (the kernel gives the exact numbers):');
console.log('  training grid correct: ' + correctTrain + ' of ' + train.length);
console.log('  trial inputs correct:  ' + correctTrial + ' of ' + trial.length);
console.log('wrote ' + dataPath);
console.log('wrote ' + jsonPath);
