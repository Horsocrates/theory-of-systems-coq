// fnd-pa-file.cjs -- обновляет строки таблицы допущений <папка сборки>/pa-all.tsv для названных файлов.
// Нужен после правки файла .v: проба fnd-probe.cjs смотрит только объявления, у которых в таблице есть строка.
//
//   node fnd-pa-file.cjs src/foundation/X.v [ещё файлы]
//
// Файл должен быть уже скопирован в папку сборки и собран там (есть .vo).
const fs = require('fs'); const cp = require('child_process');
const L = require('../../Аудит-тома-Математика/tools/tom-lib.cjs');
const OUT = L.BUILD + '/pa-all.tsv';
const SKIP = new Set(['Ltac', 'Notation', 'Abbreviation', 'Let', 'Variable', 'Variables', 'Hypothesis', 'Hypotheses', 'Scheme', 'Coercion']);
const files = process.argv.slice(2).map((f) => f.replace(/\\/g, '/'));
if (!files.length) { console.log('нужен путь файла .v от корня хранилища'); process.exit(1); }
const idx = L.buildIndex(); fs.mkdirSync(L.BUILD + '/_pa', { recursive: true });
const fresh = [];
for (const file of files) {
  if (!idx.files[file]) { console.log('нет в указателе: ' + file); process.exit(1); }
  if (!fs.existsSync(L.BUILD + '/' + file + 'o')) { console.log('не собран в папке сборки: ' + file); process.exit(1); }
  const seen = new Set();
  let list = idx.files[file].decls.filter((d) => !SKIP.has(d.kind) && !seen.has(d.mod + '.' + d.name) && seen.add(d.mod + '.' + d.name));
  const base = '_pa/one_' + L.sha1(file).slice(0, 12); const rows = [];
  for (let guard = 0; list.length && guard < 600; guard++) {
    const src = ['Require ' + L.modOf(file) + '.'];
    for (const d of list) { src.push('Goal True. idtac "@@PA ' + d.line + ' ' + d.name + '". Abort.'); src.push('Print Assumptions ' + L.modOf(file) + '.' + (d.mod ? d.mod + '.' : '') + d.name + '.'); }
    fs.writeFileSync(L.BUILD + '/' + base + '.v', src.join('\n') + '\n');
    const p = cp.spawnSync(L.ROCQ + '/bin/coqc.exe', [...L.QFLAGS, base + '.v'], { cwd: L.BUILD, env: L.ENV, encoding: 'utf8', maxBuffer: 1 << 28 });
    const so = p.stdout || ''; const se = p.stderr || ''; const got = new Set();
    for (const part of so.split(/^@@PA /m).slice(1)) {
      const nl = part.indexOf('\n'); const [ln, name] = part.slice(0, nl).trim().split(' '); const out = part.slice(nl + 1).replace(/\s+/g, ' ').trim();
      if (!out) continue; const d = list.find((x) => x.line === +ln && x.name === name); if (!d) continue;
      rows.push([file, d.line, d.kind, d.name, out]); got.add(d);
    }
    if (p.status === 0) break;
    const m = se.match(/line (\d+)/); const bad = m ? list[Math.floor((+m[1] - 2) / 2)] : null;
    if (!bad) { for (const d of list) if (!got.has(d)) rows.push([file, d.line, d.kind, d.name, 'ОШИБКА ПРОВЕРКИ: ' + se.replace(/\s+/g, ' ').slice(0, 120)]); break; }
    rows.push([file, bad.line, bad.kind, bad.name, 'НЕ КОНСТАНТА: ' + se.replace(/\s+/g, ' ').replace(/^.*?Error:/, '').trim().slice(0, 120)]);
    list = list.filter((x) => x !== bad && !got.has(x));
  }
  rows.sort((a, b) => a[1] - b[1]); fresh.push(...rows);
  const open = rows.filter((r) => L.PROOFY.has(r[2]) && !r[4].startsWith('Closed under'));
  console.log(file + ': объявлений ' + rows.length + '; теорем и лемм ' + rows.filter((r) => L.PROOFY.has(r[2])).length + '; из них на допущениях ' + open.length);
  for (const r of open) console.log('   ' + r[3] + ' :: ' + r[4].slice(0, 140));
}
const set = new Set(files);
const old = fs.readFileSync(OUT, 'utf8').split('\n');
const kept = old.filter((l, i) => i === 0 || (l && !set.has(l.split('\t')[0])));
fs.writeFileSync(OUT, kept.join('\n') + '\n' + fresh.map((r) => r.join('\t')).join('\n') + '\n');
console.log('pa-all.tsv: строк было ' + (old.filter(Boolean).length - 1) + ', стало ' + (kept.length - 1 + fresh.length));
