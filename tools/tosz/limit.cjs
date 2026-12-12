'use strict';
// limit.cjs — the record of tosz against the limit of a symbol code (step "the limit of
// compression", task 34 of the audit folder).
//
//   node tools/tosz/limit.cjs [--data <folder>] [--bin <folder>] [--out <file.md>]
//
//   --data  where the data and the records are written (default
//           C:/Users/abary/tos-audit-build/_opus/limit/data; nothing goes into the repository)
//   --bin   the folder with tosz.exe built by tools/tosz/build.cmd
//           (default C:/Users/abary/tos-audit-build/_opus/c5/bin)
//   --out   the table (default C:/Users/abary/tos-audit-build/_opus/limit/limit-results.md)
//   GIT_ROOT (environment) — the Git for Windows folder with gzip, bzip2, xz
//           (default C:/Program Files/Git)
//
// The files are those of the trial of step C5 (trial.cjs): the series of gen-series.cjs, the four
// columns of the Iris data, one .v file of the corpus; the same modes and tolerances.
// For every file:
//   - tosz k8 | k16 | ki | kq prints the series of integers that the writer gives to compress and
//     its Haar coefficients, both computed by the extracted code (the transform is not rewritten
//     here);
//   - tosz c8 | c16 | ci | cq makes the record: the parameter p it chose, the size of the record;
//   - gzip -9, bzip2 -9, xz -9 on the same file.
// Computed here in exact integers (BigInt), without floating point:
//   - limit_bits as defined in src/stdlib/compression/CompressionLimit.v: the least L >= 0 with
//     n ^ n <= 2 ^ L * (product over the values a of n_a ^ n_a), where n_a is the number of
//     occurrences of a (the kernel-proved limit_bits_spec says that this least L is the value of
//     the definition with log2_up and the rounded-up quotient);
//   - the limit for the series, for the coefficients, and by levels (level j occupies the places
//     2^(j-1) .. 2^j - 1 of the coefficients, place 0 — the top average — is level 0; the sum of
//     limit_bits of the levels taken apart);
//   - the payload of our record: sum of (zig z / 2^p + 1 + p) over the coefficients at the p the
//     program chose (encode_list_enc_z_length, PrefixCodeRoundtrip.v);
//   - the Rice margin by levels: sum over the levels of the least payload of the level with its
//     own p among 0 .. 24 (a calculation: the program has one p for the whole file);
//   - the ratios payload / limit of the coefficients and limit of the coefficients / limit of the
//     series, rounded to three digits after the point.
// At the end: the check against the numbers that the kernel computed in
// src/stdlib/compression/CompressionLimitExamples.v (the two series there are read off the file
// and compared with the data here).

const fs = require('fs');
const path = require('path');
const cp = require('child_process');

const REPO = path.resolve(__dirname, '..', '..');
const args = process.argv.slice(2);
const opt = (k, d) => { const i = args.indexOf(k); return i >= 0 ? args[i + 1] : d; };
const DATA = opt('--data', 'C:/Users/abary/tos-audit-build/_opus/limit/data');
const BIN = opt('--bin', 'C:/Users/abary/tos-audit-build/_opus/c5/bin');
const OUT = opt('--out', 'C:/Users/abary/tos-audit-build/_opus/limit/limit-results.md');
const GIT = process.env.GIT_ROOT || 'C:/Program Files/Git';
const TOSZ = path.join(BIN, 'tosz.exe');
const TOOL = {
  gzip: path.join(GIT, 'usr/bin/gzip.exe'),
  bzip2: path.join(GIT, 'mingw64/bin/bzip2.exe'),
  xz: path.join(GIT, 'mingw64/bin/xz.exe'),
};
for (const f of [TOSZ].concat(Object.values(TOOL))) if (!fs.existsSync(f)) { console.error('нет программы: ' + f); process.exit(2); }
fs.mkdirSync(DATA, { recursive: true });

function run(exe, argv) {
  const r = cp.spawnSync(exe, argv, { encoding: 'buffer', maxBuffer: 1 << 30 });
  return { code: r.status, out: r.stdout, err: r.stderr };
}

// ---------------------------------------------------------------------------------------------
// 1. Data: the files of the trial of step C5, made in the same way as trial.cjs makes them
// ---------------------------------------------------------------------------------------------
cp.execFileSync(process.execPath, [path.join(__dirname, 'gen-series.cjs'), '--out', DATA], { stdio: 'ignore' });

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
// 2. Exact arithmetic
// ---------------------------------------------------------------------------------------------
const HEXBITS = { 0: 0, 1: 1, 2: 2, 3: 2, 4: 3, 5: 3, 6: 3, 7: 3, 8: 4, 9: 4, a: 4, b: 4, c: 4, d: 4, e: 4, f: 4 };
function bitlen(x) { // number of binary digits of x >= 0
  if (x === 0n) return 0;
  const s = x.toString(16);
  return (s.length - 1) * 4 + HEXBITS[s[0]];
}
function product(xs) { // product of a list of BigInt, by halves
  if (xs.length === 0) return 1n;
  let level = xs;
  while (level.length > 1) {
    const next = [];
    for (let i = 0; i < level.length; i += 2) next.push(i + 1 < level.length ? level[i] * level[i + 1] : level[i]);
    level = next;
  }
  return level[0];
}
function counts(xs) {
  const m = new Map();
  for (const x of xs) { const k = x.toString(); m.set(k, (m.get(k) || 0) + 1); }
  return m;
}
// limit_bits: the least L >= 0 with n^n <= 2^L * W, W = product of n_a^(n_a).
// With A = n^n and d = bitlen(A) - bitlen(W): W * 2^(d+1) > A and W * 2^(d-1) < A, so L is d or
// d + 1 (or 0); the two candidates are tried by comparison, which is the definition itself.
function limitBits(xs) {
  const n = BigInt(xs.length);
  const A = n ** n;
  const W = product([...counts(xs).values()].map((c) => BigInt(c) ** BigInt(c)));
  let L = Math.max(0, bitlen(A) - bitlen(W) - 1);
  while (A > (W << BigInt(L))) L++;
  while (L > 0 && A <= (W << BigInt(L - 1))) L--;
  return BigInt(L);
}
const zig = (z) => (z >= 0n ? 2n * z : -2n * z - 1n);
// the payload of the Rice code with parameter p: sum of (zig z / 2^p + 1 + p)
function payload(xs, p) {
  const P = BigInt(p);
  let s = 0n;
  for (const z of xs) s += (zig(z) >> P) + 1n + P;
  return s;
}
function bestPayload(xs) { // the least payload among p = 0 .. 24; ties go to the smaller p
  let best = 0, len = payload(xs, 0);
  for (let p = 1; p <= 24; p++) { const l = payload(xs, p); if (l < len) { best = p; len = l; } }
  return { p: best, len };
}
// the levels of the coefficients: place 0, then places 2^(j-1) .. 2^j - 1
function levelsOf(cs) {
  const out = [cs.slice(0, 1)];
  for (let lo = 1; lo < cs.length; lo *= 2) out.push(cs.slice(lo, 2 * lo));
  return out;
}
function ratio(a, b) { // a / b rounded to three digits after the point
  if (b === 0n) return '—';
  const r = (a * 1000n + b / 2n) / b;
  return (r / 1000n).toString() + ',' + (r % 1000n).toString().padStart(3, '0');
}
const headerLength = (n) => 2n * BigInt(bitlen(BigInt(n)) - 1) + 2n; // 2 * log2 n + 2, n >= 1

// reads the output of tosz k...: n, the series, N, the coefficients
function readSeries(file) {
  const ls = fs.readFileSync(file, 'utf8').split('\n').filter((l) => l !== '');
  const n = Number(ls[0]);
  const series = ls.slice(1, 1 + n).map((x) => BigInt(x));
  const N = Number(ls[1 + n]);
  const coeffs = ls.slice(2 + n, 2 + n + N).map((x) => BigInt(x));
  if (series.length !== n || coeffs.length !== N || ls.length !== 2 + n + N) throw new Error('выход tosz k не по образцу: ' + file);
  return { series, coeffs };
}

// ---------------------------------------------------------------------------------------------
// 3. The rows
// ---------------------------------------------------------------------------------------------
const results = [];
for (const r of ROWS) {
  const input = path.join(DATA, r.file);
  const tag = r.file + '.' + r.mode + (r.tol ? '-' + r.tol : '');
  const ser = path.join(DATA, tag + '.series.txt');
  const rec = path.join(DATA, tag + '.tosz');
  const res = { file: r.file, mode: r.mode, tol: r.tol || null };
  const kmode = 'k' + r.mode.slice(1);
  const k = run(TOSZ, (r.tol ? [kmode, r.tol] : [kmode]).concat([input, ser]));
  if (k.code !== 0) { res.failed = 'tosz ' + kmode + ': код ' + k.code + ' ' + k.err.toString('utf8'); results.push(res); console.log(tag + ': ' + res.failed); continue; }
  const c = run(TOSZ, (r.tol ? [r.mode, r.tol] : [r.mode]).concat([input, rec]));
  if (c.code !== 0) { res.failed = 'tosz ' + r.mode + ': код ' + c.code + ' ' + c.err.toString('utf8'); results.push(res); console.log(tag + ': ' + res.failed); continue; }
  const pm = c.out.toString('utf8').match(/p = (\d+)/);
  res.p = Number(pm[1]);
  res.recordBits = BigInt(fs.statSync(rec).size) * 8n;
  const { series, coeffs } = readSeries(ser);
  res.n = series.length; res.N = coeffs.length;
  res.distinctSeries = counts(series).size; res.distinctCoeffs = counts(coeffs).size;
  res.limitRaw = limitBits(series);
  res.limitCoeffs = limitBits(coeffs);
  const lv = levelsOf(coeffs);
  res.limitLevels = lv.reduce((s, l) => s + limitBits(l), 0n);
  res.payload = payload(coeffs, res.p);
  res.riceLevels = lv.reduce((s, l) => s + bestPayload(l).len, 0n);
  for (const [name, exe] of [['gzip', TOOL.gzip], ['bzip2', TOOL.bzip2], ['xz', TOOL.xz]]) {
    const z = run(exe, ['-9', '-c', input]);
    if (z.code !== 0) throw new Error(name + ' завершился с кодом ' + z.code);
    res[name] = BigInt(z.out.length) * 8n;
  }
  // what the theorems promise, checked on the numbers (rice_payload_limit on the coefficients and
  // on every level; one p for all levels is one of the choices of the margin)
  res.ok = res.limitCoeffs <= res.payload && res.limitLevels <= res.riceLevels && res.riceLevels <= res.payload;
  results.push(res);
  console.log(tag + ': n ' + res.n + ', предел ряда ' + res.limitRaw + ', коэффициентов ' + res.limitCoeffs + ', по уровням ' + res.limitLevels
    + '; запись: полезная часть ' + res.payload + ' (p = ' + res.p + '), вся ' + res.recordBits + '; запас по уровням ' + res.riceLevels
    + '; gzip ' + res.gzip + ', bzip2 ' + res.bzip2 + ', xz ' + res.xz + (res.ok ? '' : ' — НАРУШЕНО НЕРАВЕНСТВО'));
}

// ---------------------------------------------------------------------------------------------
// 4. The table
// ---------------------------------------------------------------------------------------------
const L = [];
L.push('Все размеры — в битах. Предел — `limit_bits` (CompressionLimit.v): наименьшее L с n^n ≤ 2^L · ∏ n_a^(n_a); '
  + 'это предел кода «символ за символом», одно кодовое слово на значение, без цены описания самого кода. '
  + 'Полезная часть — код Райса коэффициентов при p, выбранном программой; вся запись — файл tosz (заголовки, вид содержимого, дополнение до байта). '
  + 'Запас по уровням — сумма наименьших длин кода Райса по уровням, у каждого уровня свой p (расчёт; в программе один p на файл).');
L.push('');
L.push('| Файл | Режим | n | N | разных: ряд / коэфф. | предел: ряд | предел: коэфф. | предел: по уровням | p | полезная часть | вся запись tosz | запас по уровням | gzip -9 | bzip2 -9 | xz -9 | полезная / предел коэфф. | предел коэфф. / предел ряда |');
L.push('|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|');
for (const r of results) {
  if (r.failed) { L.push('| ' + r.file + ' | ' + r.mode + (r.tol ? ' ' + r.tol : '') + ' | ОТКАЗ: ' + r.failed.replace(/\|/g, '/').trim() + ' |' + ' |'.repeat(15)); continue; }
  L.push('| ' + r.file + ' | ' + r.mode + (r.tol ? ' ' + r.tol : '') + ' | ' + r.n + ' | ' + r.N + ' | ' + r.distinctSeries + ' / ' + r.distinctCoeffs
    + ' | ' + r.limitRaw + ' | ' + r.limitCoeffs + ' | ' + r.limitLevels + ' | ' + r.p + ' | ' + r.payload + ' | ' + r.recordBits + ' | ' + r.riceLevels
    + ' | ' + r.gzip + ' | ' + r.bzip2 + ' | ' + r.xz + ' | ' + ratio(r.payload, r.limitCoeffs) + ' | ' + ratio(r.limitCoeffs, r.limitRaw) + ' |');
}

// ---------------------------------------------------------------------------------------------
// 5. The check against the kernel (CompressionLimitExamples.v)
// ---------------------------------------------------------------------------------------------
const EX = path.join(REPO, 'src/stdlib/compression/CompressionLimitExamples.v');
const exSrc = fs.readFileSync(EX, 'utf8').replace(/\(\*[\s\S]*?\*\)/g, ' ');
function exList(name) {
  const m = exSrc.match(new RegExp('Definition\\s+' + name + '\\s*:\\s*list\\s+Z\\s*:=\\s*\\[([^\\]]*)\\]\\s*%Z\\s*\\.'));
  if (!m) throw new Error('в ' + EX + ' нет определения ' + name);
  return m[1].split(';').map((s) => s.trim()).filter((s) => s).map((s) => BigInt(s));
}
function exNum(name) { // the right-hand number of an Example, with the parameter p if there is one
  const m = exSrc.match(new RegExp('Example\\s+' + name + '\\s*:([^.]*?)=\\s*(\\d+)\\s*(%Z)?\\s*\\.'));
  if (!m) throw new Error('в ' + EX + ' нет примера ' + name);
  const pm = m[1].match(/(?:enc_z|compress)\s+(\d+)/);
  return { value: BigInt(m[2]), p: pm ? Number(pm[1]) : null };
}
const checks = [];
const same = (what, kernel, here) => checks.push({ what, kernel: String(kernel), here: String(here), ok: String(kernel) === String(here) });
function checkSeries(prefix, fromFile, dataSeries) {
  same(prefix + ': ряд в файле примеров = ряд данных пробы', 'да', fromFile.length === dataSeries.length && fromFile.every((x, i) => x === dataSeries[i]) ? 'да' : 'нет');
  const tmpIn = path.join(DATA, prefix + '.check.txt'), tmpOut = path.join(DATA, prefix + '.check.series.txt');
  fs.writeFileSync(tmpIn, fromFile.map((x) => x.toString() + '\n').join(''));
  const k = run(TOSZ, ['ki', tmpIn, tmpOut]);
  if (k.code !== 0) throw new Error('tosz ki на ряде ' + prefix + ': код ' + k.code);
  const { series, coeffs } = readSeries(tmpOut);
  const n = series.length, N = coeffs.length;
  const best = bestPayload(coeffs);
  const rp = exNum(prefix + '_rice_payload'), rc = exNum(prefix + '_record');
  same(prefix + '_length', exNum(prefix + '_length').value, n);
  if (prefix === 'iris_petal') same(prefix + '_coeffs_length', exNum(prefix + '_coeffs_length').value, N);
  same(prefix + '_limit_raw', exNum(prefix + '_limit_raw').value, limitBits(series));
  same(prefix + '_limit_coeffs', exNum(prefix + '_limit_coeffs').value, limitBits(coeffs));
  same(prefix + ': p с наименьшей полезной частью среди 0..24', rp.p, best.p);
  same(prefix + '_rice_payload (p = ' + rp.p + ')', rp.value, payload(coeffs, rp.p));
  // length (compress p d) = S p + header_length n + header_length N + payload (compress_length, LosslessCodec.v)
  same(prefix + '_record (p = ' + rc.p + ')', rc.value, BigInt(rc.p + 1) + headerLength(n) + headerLength(N) + payload(coeffs, rc.p));
}
const lines = (f) => fs.readFileSync(path.join(DATA, f), 'utf8').split('\n').filter((l) => l !== '').map((x) => BigInt(x));
checkSeries('iris_petal', exList('iris_petal_x10'), lines('iris-petal-length-x10.txt'));
checkSeries('wave_1024', exList('wave_1024'), lines('wave1k-128k.txt').slice(0, 1024));
const halving = exList('halving_series');
same('halving_limit', exNum('halving_limit').value, limitBits(halving));
same('halving_rice_payload (p = 0)', exNum('halving_rice_payload').value, payload(halving, 0));

const C = [];
C.push('| Число | Ядро (CompressionLimitExamples.v) | Сценарий | |');
C.push('|---|---:|---:|---|');
for (const c of checks) C.push('| ' + c.what + ' | ' + c.kernel + ' | ' + c.here + ' | ' + (c.ok ? 'совпало' : 'РАСХОЖДЕНИЕ') + ' |');

const text = '## Запись против предела\n\n' + L.join('\n') + '\n\n## Сверка с ядром\n\n' + C.join('\n') + '\n';
fs.mkdirSync(path.dirname(OUT), { recursive: true });
fs.writeFileSync(OUT, text);
console.log('\n' + text);
const badRows = results.filter((r) => r.failed || !r.ok).length, badChecks = checks.filter((c) => !c.ok).length;
console.log('файлов: ' + results.length + '; отказов и нарушенных неравенств: ' + badRows + '; сверка с ядром: ' + (checks.length - badChecks) + ' из ' + checks.length + ' совпало');
console.log('таблица: ' + OUT);
process.exit(badRows || badChecks ? 1 : 0);
