// Механические факты по 39 файлам блока: STATUS шапки против файла, цены по pa-all.tsv, число отметок пробы.
const fs = require('fs');
const R = 'C:/Users/abary/OneDrive/Desktop/theory-of-systems-coq/';
const blk = JSON.parse(fs.readFileSync('C:/Users/abary/tos-audit-build/_fnd/block-files.json', 'utf8'))
  .filter(x => x.path.startsWith('src/foundation/'));
const pa = fs.readFileSync('C:/Users/abary/tos-audit-build/pa-all.tsv', 'utf8').split(/\r?\n/).map(l => l.split('\t'));
const mech = fs.readFileSync(R + 'Книги/Аудит-foundation/механический-слой.tsv', 'utf8').split(/\r?\n/).map(l => l.split('\t'));
const out = [];
for (const b of blk.sort((x, y) => x.path < y.path ? -1 : 1)) {
  const t = fs.readFileSync(R + b.path, 'utf8');
  const qed = (t.match(/\bQed\./g) || []).length;
  const defd = (t.match(/\bDefined\./g) || []).length;
  const st = t.match(/STATUS:\s*([^\n\r]*)/);
  const stQ = st ? (st[1].match(/(\d+)\s*Qed/) || [])[1] : null;
  const rows = pa.filter(r => r[0] === b.path);
  const non = rows.filter(r => r[4] && !/^Closed under the global context/.test(r[4]));
  const priceSet = {};
  for (const r of non) { const k = r[4].replace(/\s+/g, ' ').slice(0, 80); priceSet[k] = (priceSet[k] || 0) + 1; }
  const flags = mech.filter(r => r[0] === b.path).length;
  const imports = (t.match(/^\s*(From\s+\S+\s+)?Require\s+(Import|Export)[^\n.]*\./gm) || []).map(s => s.replace(/\s+/g, ' ').trim());
  out.push({
    file: b.path.replace('src/foundation/', ''), lines: t.split('\n').length, qed, defined: defd,
    status: st ? st[1].trim().slice(0, 110) : '(строки STATUS нет)', statusQed: stQ, mismatch: stQ !== null && +stQ !== qed,
    paRows: rows.length, nonClosed: non.length, prices: priceSet, flags,
    axiomWordsInStatus: st ? /0 axioms|0 аксиом/i.test(st[1]) : null,
    pages: b.uses.map(u => u.name).join('; '),
    notes: b.uses.map(u => u.note).filter(Boolean),
    imports
  });
}
let md = '# Механические факты по 39 файлам блока\n\n| Файл | строк | Qed | STATUS говорит | расхождение счёта | на допущениях | отметок пробы |\n|---|---|---|---|---|---|---|\n';
for (const o of out) md += `| ${o.file} | ${o.lines} | ${o.qed} | ${o.status} | ${o.mismatch ? 'ДА: ' + o.statusQed + ' против ' + o.qed : ''} | ${o.nonClosed}${o.nonClosed ? ' (' + Object.entries(o.prices).map(([k, v]) => v + '× ' + k).join('; ') + ')' : ''} | ${o.flags} |\n`;
md += '\n## Расхождение «0 axioms» в STATUS и таблицы допущений\n\n';
for (const o of out) if (o.axiomWordsInStatus && o.nonClosed) md += `- ${o.file}: STATUS «${o.status}», а на допущениях ${o.nonClosed} утверждений: ${JSON.stringify(o.prices)}\n`;
md += '\n## Подписи на сайте\n\n';
for (const o of out) md += `- **${o.file}** (${o.pages}): ${o.notes.map(n => '«' + n + '»').join(' / ') || '(подписи нет)'}\n`;
fs.writeFileSync('C:/Users/abary/tos-audit-build/_fnd/read39/facts.md', md);
fs.writeFileSync('C:/Users/abary/tos-audit-build/_fnd/read39/facts.json', JSON.stringify(out, null, 1));
console.log('файлов', out.length, '; расхождений счёта', out.filter(o => o.mismatch).length, '; «0 axioms» при допущениях', out.filter(o => o.axiomWordsInStatus && o.nonClosed).length, '; без строк в таблице допущений', out.filter(o => !o.paRows).length);
