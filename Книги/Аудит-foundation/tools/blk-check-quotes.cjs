// Сверка цитат отчётов помощников с текстом файлов .v: каждая строка в обратных кавычках ищется в файле раздела
// (пробелы и переводы строк нормализуются). Печатает ненайденные цитаты длиной от 14 знаков — для ручной сверки.
const fs = require('fs');
const R = 'C:/Users/abary/OneDrive/Desktop/theory-of-systems-coq/src/foundation/';
const D = process.env.RD_DIR || 'C:/Users/abary/tos-audit-build/_fnd/read39/';
const norm = s => s.replace(/\s+/g, ' ').trim();
const groups = process.argv.slice(2);
let total = 0, found = 0, miss = 0;
for (const g of groups) {
  const t = fs.readFileSync(D + 'group-' + g + '.md', 'utf8');
  const parts = t.split(/^## /m).slice(1);
  for (const p of parts) {
    const name = p.split(/\r?\n/)[0].trim();
    if (!/\.v$/.test(name)) continue;
    if (!fs.existsSync(R + name)) { console.log('!! нет файла', name); continue; }
    const src = norm(fs.readFileSync(R + name, 'utf8'));
    const srcNoScope = src.replace(/%nat|%Q|%Z/g, '');
    const quotes = [...p.matchAll(/`([^`]+)`/g)].map(m => norm(m[1]));
    const seen = new Set();
    const missing = [];
    for (const q of quotes) {
      if (seen.has(q)) continue; seen.add(q);
      total++;
      const q2 = q.replace(/%nat|%Q|%Z/g, '');
      // допускаем многоточие «…» и « … » внутри цитаты: сверяем куски
      const pieces = q2.split(/\s*(?:…|\.\.\.)\s*/).filter(x => x.length > 2);
      const ok = pieces.every(pc => srcNoScope.includes(pc));
      if (ok) found++; else { miss++; if (q.length >= 14) missing.push(q); }
    }
    console.log('== ' + name + ' : цитат ' + seen.size + ', не найдено длинных ' + missing.length);
    for (const m of missing) console.log('   - ' + m.slice(0, 230));
  }
}
console.log('ВСЕГО цитат', total, '; найдено дословно', found, '; не найдено', miss);
