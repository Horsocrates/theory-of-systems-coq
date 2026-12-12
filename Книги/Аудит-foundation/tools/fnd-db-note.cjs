// fnd-db-note.cjs -- карточка базы docs/database/<кластер>.json для названного файла .v:
// ставит число Qed и добавляет датированную заметку (поле notes; к прежней заметке дописывается).
//
//   node fnd-db-note.cjs <файл .v от корня> <число Qed> <файл с текстом заметки> [кластер]
//
// Кластер по умолчанию — foundation. Правка точечная: строки карточки меняются на месте, остальной текст файла
// (со смешанными концами строк) остаётся байт в байт. После правки запустить docs/database/generate.ps1.
const fs = require('fs');
const L = require('../../Аудит-тома-Математика/tools/tom-lib.cjs');
const [file, qedArg, noteFile, cluster] = process.argv.slice(2);
if (!file || !qedArg || !noteFile) { console.log('нужно: <файл .v> <число Qed> <файл с заметкой> [кластер]'); process.exit(1); }
const P = L.REPO + '/docs/database/' + (cluster || 'foundation') + '.json';
const note = fs.readFileSync(noteFile, 'utf8').replace(/\s+/g, ' ').trim();
const lines = fs.readFileSync(P, 'utf8').match(/[^\n]*\n|[^\n]+$/g);
const body = (l) => l.replace(/\r?\n$/, ''); const end = (l) => (l.match(/\r?\n$/) || [''])[0];
const i0 = lines.findIndex((l) => /^\s*"path":\s+"/.test(l) && l.includes('"' + file + '"'));
if (i0 < 0) throw new Error('карточка не найдена: ' + file);
let iq = -1, it = -1, iN = -1, iEnd = -1;
for (let i = i0; i < Math.min(lines.length, i0 + 6000); i++) {
  if (i > i0 && /^\s*"path":\s+"/.test(lines[i])) break;
  if (iq < 0 && /^\s*"qed":\s+\d+,/.test(lines[i])) iq = i;
  if (/^    "tags":\s+\[/.test(lines[i])) it = i;
  if (/^    "notes":\s+"/.test(lines[i])) iN = i;
  if (/^(  )?\},?\s*$/.test(body(lines[i]))) { iEnd = i; break; }
}
if (iq < 0 || iEnd < 0) throw new Error('строка qed или конец карточки не найдены: ' + iq + ' ' + iEnd);
const was = lines[iq].match(/"qed":\s+(\d+),/)[1];
lines[iq] = lines[iq].replace(/("qed":\s+)\d+,/, (m0, a) => a + (+qedArg) + ',');
if (iN >= 0) {
  const m = body(lines[iN]).match(/^(\s*"notes":\s+)(".*")(,?)\s*$/); if (!m) throw new Error('строка notes не разобрана');
  lines[iN] = m[1] + JSON.stringify(JSON.parse(m[2]) + ' ' + note) + m[3] + end(lines[iN]);
} else {
  const last = iEnd - 1; const e = end(lines[last]);
  lines[last] = body(lines[last]).replace(/\s*$/, '') + ',' + e;
  lines.splice(iEnd, 0, '    "notes": ' + JSON.stringify(note) + e);
}
fs.writeFileSync(P, lines.join(''));
JSON.parse(fs.readFileSync(P, 'utf8'));
console.log(file + ': Qed ' + was + ' -> ' + (+qedArg) + '; заметка ' + (iN >= 0 ? 'дописана' : 'добавлена'));
