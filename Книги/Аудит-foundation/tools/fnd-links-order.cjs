// fnd-links-order.cjs -- после `tom-links.cjs merge` возвращает записям базы docs/database/tom-links.json
// прежний порядок (порядок версии HEAD), чтобы разница в хранилище показывала только изменённые поля.
//
//   node fnd-links-order.cjs
//
// merge ставит пересверенную главу в конец базы. Здесь каждая запись сопоставляется с записью HEAD по ключу
// (batch, chapter, line, theorem, file, claim, kind) и получает её место; запись без пары (новая или с изменённой
// цитатой либо строкой) встаёт сразу за предыдущей записью своей главы. Содержимое записей не меняется.
const fs = require('fs'); const cp = require('child_process');
const L = require('../../Аудит-тома-Математика/tools/tom-lib.cjs');
const P = L.REPO + '/docs/database/tom-links.json';
const head = JSON.parse(cp.execFileSync('git', ['-C', L.REPO, 'show', 'HEAD:docs/database/tom-links.json'], { encoding: 'utf8', maxBuffer: 1 << 30 }));
const work = JSON.parse(fs.readFileSync(P, 'utf8'));
const key = (r) => [r.batch, r.chapter, r.line, r.theorem, r.file, r.claim, r.kind].join('\u0001');
const grp = (r) => r.batch + '\u0001' + r.chapter;
const q = new Map(); const first = new Map();
head.forEach((r, i) => { const k = key(r); if (!q.has(k)) q.set(k, []); q.get(k).push(i); if (!first.has(grp(r))) first.set(grp(r), i); });
// второй ключ для записей, у которых съехала только строка страницы
const key2 = (r) => [r.batch, r.chapter, r.theorem, r.file, r.claim, r.kind].join('\u0001');
const q2 = new Map(); head.forEach((r, i) => { const k = key2(r); if (!q2.has(k)) q2.set(k, []); q2.get(k).push(i); });
const used = new Set(); const pos = new Array(work.length).fill(null);
work.forEach((r, i) => { const l = q.get(key(r)); if (l) { while (l.length && used.has(l[0])) l.shift(); if (l.length) { pos[i] = l.shift(); used.add(pos[i]); } } });
work.forEach((r, i) => { if (pos[i] !== null) return; const l = q2.get(key2(r)); if (l) { while (l.length && used.has(l[0])) l.shift(); if (l.length) { pos[i] = l.shift(); used.add(pos[i]); } } });
// записи без пары: место — по порядку строк внутри своей главы, вслед за ближайшей предыдущей записью с парой
let fresh = 0; const byGrp = new Map();
work.forEach((r, i) => { const g = grp(r); if (!byGrp.has(g)) byGrp.set(g, []); byGrp.get(g).push(i); });
const sortKey = new Array(work.length);
for (const [g, idxs] of byGrp) {
  const base = first.has(g) ? first.get(g) - 0.5 : head.length + byGrp.size; // новая глава — в конец
  const ordered = idxs.slice().sort((a, b) => (work[a].line - work[b].line) || (a - b));
  let last = base; let step = 0;
  for (const i of ordered) {
    if (pos[i] !== null) { last = pos[i]; step = 0; sortKey[i] = [pos[i], 0]; }
    else { fresh++; step++; sortKey[i] = [last, step]; }
  }
}
const order = work.map((r, i) => i).sort((a, b) => (sortKey[a][0] - sortKey[b][0]) || (sortKey[a][1] - sortKey[b][1]) || (a - b));
fs.writeFileSync(P, JSON.stringify(order.map((i) => work[i]), null, 1) + '\n');
console.log('записей ' + work.length + ' (в HEAD ' + head.length + '); без пары в HEAD ' + fresh + '; порядок HEAD возвращён');
