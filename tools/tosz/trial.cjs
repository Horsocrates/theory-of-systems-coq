'use strict';
// trial.cjs — the trial of tosz (step C5 of the plan "compression with a machine-checked
// guarantee"): sizes and times next to gzip -9, bzip2 -9 and xz -9.
//
//   node tools/tosz/trial.cjs [--data <folder>] [--bin <folder>]
//
//   --data  where the data, the records and the decompressed files are written
//           (default C:/Users/abary/tos-audit-build/_opus/c5/data; nothing goes into the repository)
//   --bin   the folder with tosz.exe built by tools/tosz/build.cmd
//           (default C:/Users/abary/tos-audit-build/_opus/c5/bin)
//   GIT_ROOT (environment) — the Git for Windows folder with gzip, bzip2, xz, cmp
//           (default C:/Program Files/Git)
//
// Data: only what is on the machine or produced here deterministically.
//   1. the series of gen-series.cjs (written anew into --data): text (ci), 16-bit (c16), decimal
//      with three digits (cq with tolerances 0.0005 and 0.05);
//   2. the four columns of tools/quantization-trial/iris/iris.data as decimal series (cq with
//      tolerances 0.05 and 0.005) and, multiplied by 10, as integers (ci);
//   3. one .v file of the corpus as a series of bytes (c8).
// For every file: the original size; the size of the tosz record; the sizes of gzip -9, bzip2 -9,
// xz -9 on the same file; the wall-clock times of tosz compression and decompression (and of the
// three others' compression); every decompressed file is compared with the original by cmp; for
// cq the largest error is computed here anew in exact arithmetic (BigInt) and set against the
// tolerance.  The table goes to the console and to <data>/trial-results.md, the numbers to
// <data>/trial-results.json.

const fs = require('fs');
const path = require('path');
const cp = require('child_process');

const REPO = path.resolve(__dirname, '..', '..');
const args = process.argv.slice(2);
const opt = (k, d) => { const i = args.indexOf(k); return i >= 0 ? args[i + 1] : d; };
const DATA = opt('--data', 'C:/Users/abary/tos-audit-build/_opus/c5/data');
const BIN = opt('--bin', 'C:/Users/abary/tos-audit-build/_opus/c5/bin');
const GIT = process.env.GIT_ROOT || 'C:/Program Files/Git';
const TOSZ = path.join(BIN, 'tosz.exe');
const TOOL = {
  gzip: path.join(GIT, 'usr/bin/gzip.exe'),
  bzip2: path.join(GIT, 'mingw64/bin/bzip2.exe'),
  xz: path.join(GIT, 'mingw64/bin/xz.exe'),
  cmp: path.join(GIT, 'usr/bin/cmp.exe'),
};
for (const f of [TOSZ].concat(Object.values(TOOL))) if (!fs.existsSync(f)) { console.error('нет программы: ' + f); process.exit(2); }
fs.mkdirSync(DATA, { recursive: true });

const seconds = (t0) => Number(process.hrtime.bigint() - t0) / 1e9;
function run(exe, argv) {
  const t0 = process.hrtime.bigint();
  const r = cp.spawnSync(exe, argv, { encoding: 'buffer', maxBuffer: 1 << 30 });
  return { code: r.status, out: r.stdout, err: r.stderr, t: seconds(t0) };
}

// ---------------------------------------------------------------------------------------------
// 1. Data
// ---------------------------------------------------------------------------------------------
cp.execFileSync(process.execPath, [path.join(__dirname, 'gen-series.cjs'), '--out', DATA], { stdio: 'inherit' });

const IRIS = path.join(REPO, 'tools/quantization-trial/iris/iris.data');
const irisRows = fs.readFileSync(IRIS, 'utf8').split('\n').map((l) => l.trim()).filter((l) => l).map((l) => l.split(','));
const COLS = ['sepal-length', 'sepal-width', 'petal-length', 'petal-width'];
COLS.forEach((name, j) => {
  const xs = irisRows.map((r) => r[j]);
  for (const x of xs) if (!/^\d+\.\d$/.test(x)) throw new Error('iris: ожидалась одна цифра после точки: ' + x);
  fs.writeFileSync(path.join(DATA, 'iris-' + name + '.dec.txt'), xs.map((x) => x + '\n').join(''));
  fs.writeFileSync(path.join(DATA, 'iris-' + name + '-x10.txt'), xs.map((x) => String(Number(x.replace('.', ''))) + '\n').join(''));
});

const VFILE = 'src/stdlib/compression/LosslessCodec.v';
fs.copyFileSync(path.join(REPO, VFILE), path.join(DATA, path.basename(VFILE)));

const ROWS = [];
for (const s of ['wave1k-16k', 'wave1k-128k', 'wave30k-16k', 'wave30k-128k']) {
  ROWS.push({ file: s + '.txt', mode: 'ci' });
  ROWS.push({ file: s + '.s16', mode: 'c16' });
  ROWS.push({ file: s + '.dec.txt', mode: 'cq', tol: '0.0005' });
  ROWS.push({ file: s + '.dec.txt', mode: 'cq', tol: '0.05' });
}
for (const name of COLS) {
  ROWS.push({ file: 'iris-' + name + '.dec.txt', mode: 'cq', tol: '0.05' });
  ROWS.push({ file: 'iris-' + name + '.dec.txt', mode: 'cq', tol: '0.005' });
  ROWS.push({ file: 'iris-' + name + '-x10.txt', mode: 'ci' });
}
ROWS.push({ file: path.basename(VFILE), mode: 'c8' });

// ---------------------------------------------------------------------------------------------
// 2. Exact decimals for the check of cq
// ---------------------------------------------------------------------------------------------
function dec(s) {
  const m = s.trim().match(/^([+-]?)(\d+)(?:\.(\d+))?$/);
  if (!m) throw new Error('не десятичная запись: ' + JSON.stringify(s));
  const f = m[3] || '';
  const v = BigInt(m[2] + f);
  return { p: m[1] === '-' ? -v : v, k: f.length };
}
const scale = (x, K) => x.p * 10n ** BigInt(K - x.k);
function showScaled(v, K) {
  const neg = v < 0n, s = (neg ? -v : v).toString().padStart(K + 1, '0');
  let out = K === 0 ? s : s.slice(0, s.length - K) + '.' + s.slice(s.length - K);
  if (K > 0) out = out.replace(/0+$/, '').replace(/\.$/, '');
  return (neg ? '-' : '') + out;
}
function maxError(origFile, backFile, tol) {
  const a = fs.readFileSync(origFile, 'utf8').split('\n').filter((l) => l.trim()).map(dec);
  const b = fs.readFileSync(backFile, 'utf8').split('\n').filter((l) => l.trim()).map(dec);
  if (a.length !== b.length) return { ok: false, text: 'чисел ' + b.length + ' вместо ' + a.length };
  const t = dec(tol);
  let K = t.k;
  for (const x of a.concat(b)) if (x.k > K) K = x.k;
  let worst = 0n, changed = 0;
  for (let i = 0; i < a.length; i++) {
    let e = scale(a[i], K) - scale(b[i], K);
    if (e < 0n) e = -e;
    if (e > 0n) changed++;
    if (e > worst) worst = e;
  }
  return { ok: worst <= scale(t, K), worst: showScaled(worst, K), changed, n: a.length };
}

// ---------------------------------------------------------------------------------------------
// 3. The runs
// ---------------------------------------------------------------------------------------------
const results = [];
for (const r of ROWS) {
  const input = path.join(DATA, r.file);
  const tag = r.file + '.' + r.mode + (r.tol ? '-' + r.tol : '');
  const rec = path.join(DATA, tag + '.tosz');
  const back = path.join(DATA, tag + '.back');
  const res = { file: r.file, mode: r.mode, tol: r.tol || null, size: fs.statSync(input).size };
  const c = run(TOSZ, (r.tol ? [r.mode, r.tol] : [r.mode]).concat([input, rec]));
  res.toszLog = c.out.toString('utf8') + c.err.toString('utf8');
  if (c.code !== 0) { res.failed = 'сжатие: код ' + c.code; results.push(res); console.log(tag + ': ' + res.failed + '\n' + res.toszLog); continue; }
  res.tosz = fs.statSync(rec).size;
  res.tCompress = c.t;
  const pm = res.toszLog.match(/p = (\d+)/);
  res.p = pm ? Number(pm[1]) : null;
  const d = run(TOSZ, ['d', rec, back]);
  if (d.code !== 0) { res.failed = 'распаковка: код ' + d.code; results.push(res); console.log(tag + ': ' + res.failed); continue; }
  res.tDecompress = d.t;
  const k = run(TOOL.cmp, [input, back]);
  res.cmp = k.code === 0 ? 'совпал' : 'различие';
  if (r.mode === 'cq') res.err = maxError(input, back, r.tol);
  for (const [name, exe] of [['gzip', TOOL.gzip], ['bzip2', TOOL.bzip2], ['xz', TOOL.xz]]) {
    const z = run(exe, ['-9', '-c', input]);
    if (z.code !== 0) throw new Error(name + ' завершился с кодом ' + z.code);
    res[name] = z.out.length;
    res['t_' + name] = z.t;
  }
  results.push(res);
  console.log(tag + ': ' + res.size + ' -> tosz ' + res.tosz + ' (p = ' + res.p + '), gzip ' + res.gzip + ', bzip2 ' + res.bzip2 + ', xz ' + res.xz
    + '; tosz ' + res.tCompress.toFixed(2) + ' с / ' + res.tDecompress.toFixed(2) + ' с; cmp: ' + res.cmp
    + (res.err ? '; наибольшая ошибка ' + res.err.worst + ' при допуске ' + r.tol + (res.err.ok ? '' : ' — ПРЕВЫШЕН') : ''));
}

// ---------------------------------------------------------------------------------------------
// 4. The table
// ---------------------------------------------------------------------------------------------
const f2 = (t) => (t === undefined ? '—' : t.toFixed(2));
const L = [];
L.push('| Файл | Режим | Исходный, байт | tosz | gzip -9 | bzip2 -9 | xz -9 | Меньше всех | tosz: сжатие, с | tosz: распаковка, с | gzip / bzip2 / xz: сжатие, с | Распаковка tosz |');
L.push('|---|---|---:|---:|---:|---:|---:|---|---:|---:|---|---|');
for (const r of results) {
  if (r.failed) { L.push('| ' + r.file + ' | ' + r.mode + (r.tol ? ' ' + r.tol : '') + ' | ' + r.size + ' | — | — | — | — | — | — | — | — | ОТКАЗ: ' + r.failed + ' |'); continue; }
  const sizes = { tosz: r.tosz, gzip: r.gzip, bzip2: r.bzip2, xz: r.xz };
  const best = Object.keys(sizes).reduce((a, b) => (sizes[b] < sizes[a] ? b : a));
  let check;
  if (r.mode === 'cq') check = 'наибольшая ошибка ' + r.err.worst + ' при допуске ' + r.tol + (r.err.ok ? '' : ' — ПРЕВЫШЕН') + '; изменено чисел ' + r.err.changed + ' из ' + r.err.n + '; cmp: ' + r.cmp;
  else check = 'cmp: ' + r.cmp;
  L.push('| ' + r.file + ' | ' + r.mode + (r.tol ? ' ' + r.tol : '') + ' | ' + r.size + ' | ' + r.tosz + ' | ' + r.gzip + ' | ' + r.bzip2 + ' | ' + r.xz
    + ' | ' + best + ' | ' + f2(r.tCompress) + ' | ' + f2(r.tDecompress) + ' | ' + f2(r.t_gzip) + ' / ' + f2(r.t_bzip2) + ' / ' + f2(r.t_xz) + ' | ' + check + ' |');
}
const table = L.join('\n') + '\n';
fs.writeFileSync(path.join(DATA, 'trial-results.md'), table);
fs.writeFileSync(path.join(DATA, 'trial-results.json'), JSON.stringify(results, null, 1));
console.log('\n' + table);
const bad = results.filter((r) => r.failed || (r.mode !== 'cq' && r.cmp !== 'совпал') || (r.err && !r.err.ok));
console.log('файлов: ' + results.length + '; отказов и несовпадений: ' + bad.length);
process.exit(bad.length ? 1 : 0);
