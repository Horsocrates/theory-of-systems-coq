'use strict';
// gen-series.cjs — the artificial series for the trial of tosz (step C5 of the plan "compression
// with a machine-checked guarantee").
//
//   node tools/tosz/gen-series.cjs [--out <folder>]
//
// Default folder: C:/Users/abary/tos-audit-build/_opus/c5/data (generated data is not kept in the
// repository).
//
// Four series: a slow wave with noise, integers; range about 1000 and about 30000; lengths 16384
// and 131072.  Each series is written in three forms:
//   <name>.txt       the integers, one per line
//   <name>.s16       16-bit samples, two's complement, low byte first
//   <name>.dec.txt   the same integers divided by 1000, with three decimal digits (-0.437)
//
// The wave: two slow oscillations (periods 4096 and 613 samples) computed by the rotation
// recurrence  c <- c - k s,  s <- s + k c  (additions and multiplications only); the noise:
// uniform integers from our own generator (mulberry32) with a written seed.  No clock, no
// Math.random, no transcendental functions: a second run writes the same bytes.

const fs = require('fs');
const path = require('path');

const args = process.argv.slice(2);
const outAt = args.indexOf('--out');
const OUT = outAt >= 0 ? args[outAt + 1] : 'C:/Users/abary/tos-audit-build/_opus/c5/data';
fs.mkdirSync(OUT, { recursive: true });

const PI = 3.141592653589793;
const PERIOD1 = 4096, PERIOD2 = 613;

function mulberry32(seed) {
  let a = seed >>> 0;
  return function () {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = a;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return (t ^ (t >>> 14)) >>> 0;
  };
}

// name, amplitudes of the two oscillations, noise half-width, length, seed
const SERIES = [
  { name: 'wave1k-16k', a1: 400, a2: 80, noise: 6, n: 16384, seed: 5501 },
  { name: 'wave1k-128k', a1: 400, a2: 80, noise: 6, n: 131072, seed: 5502 },
  { name: 'wave30k-16k', a1: 12000, a2: 2400, noise: 150, n: 16384, seed: 5503 },
  { name: 'wave30k-128k', a1: 12000, a2: 2400, noise: 150, n: 131072, seed: 5504 },
];

function series(spec) {
  const rnd = mulberry32(spec.seed);
  const k1 = 2 * PI / PERIOD1, k2 = 2 * PI / PERIOD2;
  let c1 = 1, s1 = 0, c2 = 1, s2 = 0;
  const v = new Array(spec.n);
  for (let i = 0; i < spec.n; i++) {
    const noise = (rnd() % (2 * spec.noise + 1)) - spec.noise;
    v[i] = Math.round(spec.a1 * s1 + spec.a2 * s2) + noise;
    c1 = c1 - k1 * s1; s1 = s1 + k1 * c1;
    c2 = c2 - k2 * s2; s2 = s2 + k2 * c2;
  }
  return v;
}

const fmt3 = (x) => {
  const a = Math.abs(x);
  return (x < 0 ? '-' : '') + Math.floor(a / 1000) + '.' + String(a % 1000).padStart(3, '0');
};

for (const spec of SERIES) {
  const v = series(spec);
  let lo = Infinity, hi = -Infinity;
  for (const x of v) { if (x < lo) lo = x; if (x > hi) hi = x; }
  if (lo < -32768 || hi > 32767) throw new Error(spec.name + ': value outside 16 bits');
  const buf = Buffer.alloc(2 * v.length);
  v.forEach((x, i) => buf.writeInt16LE(x, 2 * i));
  fs.writeFileSync(path.join(OUT, spec.name + '.txt'), v.map((x) => x + '\n').join(''));
  fs.writeFileSync(path.join(OUT, spec.name + '.s16'), buf);
  fs.writeFileSync(path.join(OUT, spec.name + '.dec.txt'), v.map((x) => fmt3(x) + '\n').join(''));
  console.log(spec.name + ': ' + v.length + ' values from ' + lo + ' to ' + hi + ' (range ' + (hi - lo) + ')');
}
