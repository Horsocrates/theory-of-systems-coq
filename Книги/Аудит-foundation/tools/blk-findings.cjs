// Свод находок из отчётов групп: файл, номер, класс, строка, имя, вес, уверенность. Пишет findings.json и печатает счёт.
const fs = require('fs');
// папка отчётов: первое чтение — read39/ (по умолчанию); второе — RD_DIR=C:/Users/abary/tos-audit-build/_fnd/read2/
const D = process.env.RD_DIR || 'C:/Users/abary/tos-audit-build/_fnd/read39/';
const groups = process.argv.slice(2);
const all = [];
for (const g of groups) {
  const t = fs.readFileSync(D + 'group-' + g + '.md', 'utf8');
  const parts = t.split(/^## /m).slice(1);
  for (const p of parts) {
    const name = p.split(/\r?\n/)[0].trim();
    if (!/\.v$/.test(name)) continue;
    // находки: абзацы, начинающиеся с «N. [КЛАСС…]»
    const re = /^(\d+)\. \[([^\]]+)\](?:\[([^\]]+)\])?(?:\[([^\]]+)\])?([\s\S]*?)(?=^\d+\. \[|^Отметки пробы|^Существенных находок нет|^---|(?![\s\S]))/gm;
    let m;
    while ((m = re.exec(p)) !== null) {
      const body = m[5].replace(/\s+/g, ' ').trim();
      const cls = [m[2], m[3], m[4]].filter(Boolean).join(' / ').replace(/\s+/g, ' ');
      const w = (body.match(/[Вв]ес:\s*(существенно|умеренно|мелко)/) || [])[1] || '?';
      const c = (body.match(/[Уу]веренность:\s*(высокая|средняя|низкая)/) || [])[1] || '?';
      const line = (body.match(/строк[аи]\s+([\d–, и-]+)/) || [])[1] || '';
      const names = [...body.matchAll(/`([A-Za-z_][A-Za-z0-9_']*)`/g)].map(x => x[1]).slice(0, 3);
      all.push({ group: g, file: name, n: +m[1], cls, line: line.trim().replace(/[ ,и]+$/, ''), names, weight: w, conf: c, body });
    }
  }
}
fs.writeFileSync(D + 'findings.json', JSON.stringify(all, null, 1));
const by = {};
for (const f of all) { const k = f.file; by[k] = by[k] || { g: f.group, s: 0, u: 0, m: 0, q: 0 }; by[k][f.weight === 'существенно' ? 's' : f.weight === 'умеренно' ? 'u' : f.weight === 'мелко' ? 'm' : 'q']++; }
for (const [k, v] of Object.entries(by)) console.log(v.g.padEnd(3), k.padEnd(34), 'сущ', v.s, 'умер', v.u, 'мелк', v.m, v.q ? '?? ' + v.q : '');
const tot = { s: 0, u: 0, m: 0 }; for (const v of Object.values(by)) { tot.s += v.s; tot.u += v.u; tot.m += v.m; }
console.log('ИТОГО находок', all.length, tot);
if (process.env.SHOW) for (const f of all.filter(x => x.weight === process.env.SHOW && (!process.env.G || x.group === process.env.G))) console.log('-', f.file, '#' + f.n, '[' + f.cls + ']', f.line, f.names.join(', '), '::', f.body.slice(0, +process.env.LEN || 260));
