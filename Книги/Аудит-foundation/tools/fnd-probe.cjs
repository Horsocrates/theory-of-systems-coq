// fnd-probe.cjs -- механический слой аудита слоя формализации: что говорит компилятор о ФОРМЕ утверждений.
//
//   node fnd-probe.cjs [-j N] [префикс]     префикс по умолчанию src/foundation/ ; пишет <папка сборки>/_fnd/mech.json
//
// Для каждой теоремы и леммы файла (по собранной папке вне хранилища, tom-build.cjs) компилятор отвечает:
//   A) текст утверждения; посылки (Prop / данные); листья верхней конъюнкции — сколько из них пусты по форме
//      (true-lit: дословно True; true-def: определение, раскрывающееся в True; true-comp: вычисляется в True;
//       refl: равенство t = t с одним и тем же термом; refl-rel: R t t для именованного отношения R
//       (рефлексивность в точке — в пустые не засчитывается); ex: exists x, t = x; asm: цель дословно есть посылка;
//       taut: пропозициональная тавтология; n: содержательный лист);
//      доказуемо ли всё утверждение одной пропозициональной тавтологией (intros; tauto);
//   B) какие связанные переменные доказательства НЕ входят в его тело (посылка названа, но не использована) —
//      по выводу Print: неиспользованная переменная печатается как «_»;
//   C) пары утверждений одного файла: совпадают с точностью до имён переменных (constr_eq) или равносильны
//      пропозиционально (подстановка переменных и tauto).
// Ничего в хранилище не пишет. Отказ или превышение времени по файлу записывается в поле err и не скрывается.
const fs = require('fs'); const cp = require('child_process');
const L = require('../../Аудит-тома-Математика/tools/tom-lib.cjs');
const OUTDIR = L.BUILD + '/_fnd';
const args = process.argv.slice(2);
let J = 10; let PREFIX = 'src/foundation/';
for (let i = 0; i < args.length; i++) { if (args[i] === '-j') J = +args[++i]; else PREFIX = args[i]; }

const LTAC = `
(* равенства делаются непрозрачными: иначе tauto закрывает вычислимые равенства по reflexivity,
   и «тавтологией» оказалась бы любая проверка вычислением *)
Ltac fnd_opq :=
  repeat match goal with
  | |- context [@eq ?T ?a ?b] => let P := fresh "fndP" in set (P := @eq T a b) in *; clearbody P
  | H : context [@eq ?T ?a ?b] |- _ => let P := fresh "fndP" in set (P := @eq T a b) in *; clearbody P
  end.
Ltac fnd_leaf :=
  tryif assert_succeeds (solve [exact I]) then
    (lazymatch goal with
     | |- True => idtac "@@LEAF true-lit"
     | |- ?G => let G2 := eval cbv delta beta in G in
                lazymatch G2 with True => idtac "@@LEAF true-def" | _ => idtac "@@LEAF true-comp" end
     end) else
  tryif assert_succeeds (solve [lazymatch goal with |- @eq _ ?a ?b => constr_eq a b; reflexivity end]) then idtac "@@LEAF refl" else
  tryif assert_succeeds (solve [lazymatch goal with |- ?R ?a ?b => is_const R; constr_eq a b; reflexivity end]) then idtac "@@LEAF refl-rel" else
  tryif assert_succeeds (solve [lazymatch goal with | |- exists x, ?t = x => exists t; reflexivity | |- exists x, x = ?t => exists t; reflexivity end]) then idtac "@@LEAF ex" else
  tryif assert_succeeds (solve [match goal with H : ?T |- ?G => constr_eq T G; exact H end]) then idtac "@@LEAF asm" else
  tryif assert_succeeds (timeout 5 (solve [fnd_opq; tauto])) then idtac "@@LEAF taut" else idtac "@@LEAF n".
Ltac fnd_leafs :=
  intros;
  lazymatch goal with
  | |- _ /\\ _ => split; fnd_leafs
  | |- _ => fnd_leaf
  end.
Ltac fnd_walk :=
  lazymatch goal with
  | |- forall x : ?A, _ =>
      let s := type of A in
      let h := fresh in
      intro h;
      (lazymatch s with Prop => idtac "@@P prop" | _ => idtac "@@P data" end);
      fnd_walk
  | |- _ => idtac
  end.
Ltac fnd_probe c :=
  let t := type of c in
  idtac "@@T" t;
  idtac "@@E";
  try (assert t; [ fnd_walk; fail | ]);
  try (assert t; [ fnd_leafs; fail | ]);
  tryif assert_succeeds (timeout 10 (assert t by (intros; fnd_opq; tauto))) then idtac "@@TAUTO" else idtac.
Ltac fnd_equiv :=
  let H := fresh "H" in
  split; intro H; intros;
  repeat match reverse goal with x : _ |- _ => specialize (H x) end;
  fnd_opq; tauto.
`;

function run(base, src, timeoutMs) {
  return new Promise((resolve) => {
    fs.writeFileSync(L.BUILD + '/' + base + '.v', src);
    const p = cp.spawn(L.ROCQ + '/bin/coqc.exe', [...L.QFLAGS, base + '.v'], { cwd: L.BUILD, env: L.ENV });
    let so = '', se = ''; let killed = false;
    const tm = setTimeout(() => { killed = true; p.kill(); }, timeoutMs);
    p.stdout.on('data', (x) => { so += x; }); p.stderr.on('data', (x) => { se += x; });
    p.on('close', (code) => {
      clearTimeout(tm);
      for (const ext of ['.vo', '.vok', '.vos', '.glob', '.aux']) { try { fs.unlinkSync(L.BUILD + '/' + base + ext); } catch (e) { /* нет файла */ } }
      try { fs.unlinkSync(L.BUILD + '/_fnd/.' + base.slice(5) + '.aux'); } catch (e) { /* нет файла */ }
      resolve({ so, se, code, killed });
    });
  });
}

// ведущие связанные переменные терма из вывода Print: [{name, type}]
function leadingBinders(term) {
  const t = term.replace(/^\s+/, '');
  if (!t.startsWith('fun ')) return [];
  let i = 4; let depth = 0; let end = -1;
  for (let k = i; k < t.length - 1; k++) {
    const c = t[k];
    if (c === '(' || c === '{' || c === '[') depth++;
    else if (c === ')' || c === '}' || c === ']') depth--;
    else if (depth === 0 && c === '=' && t[k + 1] === '>') { end = k; break; }
  }
  if (end < 0) return [];
  const head = t.slice(i, end).trim(); const out = [];
  if (!head.startsWith('(')) {
    const m = head.match(/^([^:]+?)\s*:\s*([\s\S]*)$/);
    if (m) for (const n of m[1].trim().split(/\s+/)) out.push({ name: n, type: m[2].trim() });
    else for (const n of head.split(/\s+/)) out.push({ name: n, type: '' });
    return out;
  }
  let k = 0;
  while (k < head.length) {
    if (head[k] !== '(') { k++; continue; }
    let d = 0; let j = k;
    for (; j < head.length; j++) { if (head[j] === '(') d++; else if (head[j] === ')') { d--; if (d === 0) break; } }
    const grp = head.slice(k + 1, j);
    let dd = 0; let colon = -1;
    for (let q = 0; q < grp.length; q++) { const c = grp[q]; if (c === '(') dd++; else if (c === ')') dd--; else if (dd === 0 && c === ':' && grp[q + 1] !== '=') { colon = q; break; } }
    if (colon > 0) for (const n of grp.slice(0, colon).trim().split(/\s+/)) out.push({ name: n, type: grp.slice(colon + 1).trim() });
    k = j + 1;
  }
  return out;
}

async function doFile(file, decls) {
  const M = L.modOf(file); const tag = L.sha1(file).slice(0, 12);
  const q = (d) => '@' + M + '.' + (d.mod ? d.mod + '.' : '') + d.name;
  const res = { file, decls: decls.map((d) => ({ line: d.line, kind: d.kind, name: d.name })), pairs: [], err: [] };
  // --- A
  let src = 'Require ' + M + '.\nSet Printing Depth 60. Set Printing Width 100000.\n' + LTAC;
  decls.forEach((d, i) => { src += 'Goal True. idtac "@@D ' + i + '". fnd_probe ' + q(d) + '. Abort.\n'; });
  const a = await run('_fnd/a_' + tag, src, 420000);
  if (a.code !== 0) res.err.push('A: ' + (a.killed ? 'превышено время' : a.se.replace(/\s+/g, ' ').slice(0, 200)));
  for (const part of a.so.split(/^@@D /m).slice(1)) {
    const nl = part.indexOf('\n'); const i = +part.slice(0, nl).trim(); const body = part.slice(nl + 1); const r = res.decls[i]; if (!r) continue;
    const mt = body.match(/@@T ([\s\S]*?)\n@@E/); r.stmt = mt ? mt[1].replace(/\s+/g, ' ').trim() : '';
    r.prems = [...body.matchAll(/^@@P (prop|data)/gm)].map((m) => m[1]);
    r.leaves = [...body.matchAll(/^@@LEAF (\S+)/gm)].map((m) => m[1]); r.leafN = r.leaves.filter((x) => x === 'n' || x === 'refl-rel').length; r.leafV = r.leaves.length - r.leafN;
    r.tauto = /^@@TAUTO/m.test(body); r.a = true;
  }
  // --- B
  src = 'Require ' + M + '.\nSet Printing Depth 14. Set Printing Width 100000.\n';
  decls.forEach((d, i) => { src += 'Goal True. idtac "@@PR ' + i + '". Abort.\nPrint ' + q(d).slice(1) + '.\n'; });
  const b = await run('_fnd/b_' + tag, src, 420000);
  if (b.code !== 0) res.err.push('B: ' + (b.killed ? 'превышено время' : b.se.replace(/\s+/g, ' ').slice(0, 200)));
  for (const part of b.so.split(/^@@PR /m).slice(1)) {
    const nl = part.indexOf('\n'); const i = +part.slice(0, nl).trim(); const body = part.slice(nl + 1); const r = res.decls[i]; if (!r) continue;
    const eq = body.indexOf(' = '); if (eq < 0) continue;
    const term = body.slice(eq + 3);
    const bs = leadingBinders(term); r.b = true; r.binders = bs.length;
    r.unused = bs.map((x, k) => ({ k, name: x.name, type: x.type.replace(/\s+/g, ' ').slice(0, 300) })).filter((x) => x.name === '_');
    r.direct = !term.replace(/^\s+/, '').startsWith('fun ') ? term.split('\n')[0].replace(/\s+/g, ' ').slice(0, 160) : '';
  }
  // --- C
  const ok = res.decls.map((r, i) => i).filter((i) => res.decls[i].a);
  if (ok.length >= 2 && ok.length <= 260) {
    src = 'Require ' + M + '.\n' + LTAC + 'Goal True.\n';
    const small = ok.filter((i) => res.decls[i].stmt.length <= 420 && !res.decls[i].tauto && res.decls[i].leafN > 0);
    for (let x = 0; x < ok.length; x++) for (let y = 0; y < x; y++) {
      const i = ok[x], j = ok[y];
      src += 'tryif (let a := type of ' + q(decls[i]) + ' in let b := type of ' + q(decls[j]) + ' in constr_eq a b) then idtac "@@DUP ' + i + ' ' + j + '" else idtac.\n';
    }
    let n = 0;
    for (let x = 0; x < small.length && n < 4000; x++) for (let y = 0; y < x && n < 4000; y++) {
      const i = small[x], j = small[y]; n++;
      src += 'tryif assert_succeeds (timeout 5 (let a := type of ' + q(decls[i]) + ' in let b := type of ' + q(decls[j]) + ' in assert (a <-> b) by fnd_equiv)) then idtac "@@EQV ' + i + ' ' + j + '" else idtac.\n';
    }
    src += 'Abort.\n';
    const c = await run('_fnd/c_' + tag, src, 600000);
    if (c.code !== 0) res.err.push('C: ' + (c.killed ? 'превышено время' : c.se.replace(/\s+/g, ' ').slice(0, 200)));
    const dup = new Set();
    for (const m of c.so.matchAll(/^@@DUP (\d+) (\d+)/gm)) { res.pairs.push({ kind: 'DUP', a: res.decls[+m[2]].name, b: res.decls[+m[1]].name }); dup.add(m[1] + ' ' + m[2]); }
    for (const m of c.so.matchAll(/^@@EQV (\d+) (\d+)/gm)) if (!dup.has(m[1] + ' ' + m[2])) res.pairs.push({ kind: 'EQV', a: res.decls[+m[2]].name, b: res.decls[+m[1]].name });
  } else if (ok.length > 260) res.err.push('C: пропущено, объявлений ' + ok.length);
  return res;
}

(async () => {
  fs.mkdirSync(OUTDIR, { recursive: true });
  const idx = L.buildIndex();
  const pa = new Map();
  for (const l of fs.readFileSync(L.BUILD + '/pa-all.tsv', 'utf8').split('\n').slice(1)) {
    const r = l.split('\t'); if (r.length < 5) continue;
    if (!/^(ОШИБКА|НЕ КОНСТАНТА)/.test(r[4])) pa.set(r[0] + '\t' + r[1] + '\t' + r[3], r[4]);
  }
  const files = Object.keys(idx.files).filter((f) => f.startsWith(PREFIX)).sort(); const queue = []; const notBuilt = [];
  for (const f of files) {
    if (!fs.existsSync(L.BUILD + '/' + f + 'o')) { notBuilt.push(f); continue; }
    const seen = new Set();
    const decls = idx.files[f].decls.filter((d) => L.PROOFY.has(d.kind) && pa.has(f + '\t' + d.line + '\t' + d.name) && !seen.has(d.mod + '.' + d.name) && seen.add(d.mod + '.' + d.name));
    queue.push([f, decls]);
  }
  const out = []; let done = 0; const total = queue.length; const t0 = Date.now();
  const worker = async () => {
    while (queue.length) {
      const [f, decls] = queue.shift();
      out.push(decls.length ? await doFile(f, decls) : { file: f, decls: [], pairs: [], err: [] });
      if (++done % 40 === 0) console.log('[' + ((Date.now() - t0) / 1000).toFixed(0) + ' с] ' + done + '/' + total);
    }
  };
  await Promise.all(Array.from({ length: J }, worker));
  out.sort((x, y) => x.file < y.file ? -1 : 1);
  const tag = PREFIX.replace(/[^A-Za-z0-9]+/g, '_').replace(/^_|_$/g, '');
  fs.writeFileSync(OUTDIR + '/mech-' + tag + '.json', JSON.stringify({ prefix: PREFIX, notBuilt, files: out }) + '\n');
  const nd = out.reduce((s, x) => s + x.decls.length, 0); const ne = out.filter((x) => x.err.length).length;
  console.log('готово: файлов ' + out.length + ', теорем и лемм ' + nd + ', файлов с отказом пробы ' + ne + ', не собрано ' + notBuilt.length + '; ' + ((Date.now() - t0) / 60000).toFixed(1) + ' мин -> ' + OUTDIR + '/mech-' + tag + '.json');
})();
