// audit-fable52: сверка счётчиков Qed на странице сайта с файлами формализации.
// Запуск из корня репозитория:  node "Книги/audit-fable52/tools/page-counts.cjs" "<страница.md>"
// Для каждой группы «файлы … N Qed» печатает строку, число страницы и сумму отметок Qed в названных файлах
// (отметки считаются вне комментариев, как на странице). Ничего не пишет.
const fs = require('fs'); const path = require('path');
const REPO = path.resolve(__dirname, '..', '..', '..').split(path.sep).join('/');
const files = fs.readFileSync(REPO + '/_CoqProject', 'utf8').split(/\r?\n/).map((l) => l.trim()).filter((l) => /\.v$/.test(l));
const byBase = new Map(); for (const f of files) { const b = f.split('/').pop(); (byBase.get(b) || byBase.set(b, []).get(b)).push(f); }
const strip = (s) => { let o = '', d = 0, q = false; for (let i = 0; i < s.length; i++) { if (!q && s[i] === '(' && s[i + 1] === '*' && s[i + 2] !== ')') { d++; i++; continue; } if (!q && d && s[i] === '*' && s[i + 1] === ')') { d--; i++; continue; } if (!d) { if (s[i] === '"') q = !q; o += s[i]; } } return o; };
const cache = new Map(); const qed = (f) => { if (!cache.has(f)) cache.set(f, (strip(fs.readFileSync(REPO + '/' + f, 'utf8')).match(/\bQed\s*\./g) || []).length); return cache.get(f); };
const page = fs.readFileSync(process.argv[2], 'utf8').split(/\r?\n/);
let n = 0, ok = 0; const bad = [], skip = [];
page.forEach((line, i) => {
  const text = line.replace(/\]\(https?:[^)]*\)/g, ']');
  const re = /(\d+)\s*(?:`)?Qed/g; let m, last = 0;
  while ((m = re.exec(text))) {
    const seg = text.slice(last, m.index); last = m.index + m[0].length; n++;
    // файлы группы: имена .v перед числом после предыдущего числа
    const names = [...new Set((seg.match(/[A-Za-z0-9_\/]+\.v\b/g) || []))];
    const fs2 = []; let amb = false; for (const x of names) { const c = byBase.get(x.split('/').pop()) || []; const p = x.includes('/') ? c.filter((y) => y.endsWith(x)) : c; if (p.length === 1) fs2.push(p[0]); else amb = true; }
    if (!fs2.length || amb) { skip.push((i + 1) + ': ' + m[0] + (names.length ? ' [' + names.join(', ') + ' — неоднозначно или нет в сборке]' : ' [файлы перед числом не названы]')); continue; }
    const all = fs2.reduce((a, f) => a + qed(f), 0); const one = qed(fs2[fs2.length - 1]);
    if (all === +m[1] || one === +m[1]) { ok++; continue; }
    bad.push((i + 1) + ' | ' + m[1] + ' | ' + all + (fs2.length > 1 ? ' (последний файл: ' + one + ')' : '') + ' | ' + fs2.map((f) => f.split('/').pop() + ' ' + qed(f)).join(', '));
  }
});
console.log('счётчиков на странице: ' + n + '; сходятся: ' + ok + '; расходятся: ' + bad.length + '; сверить глазами: ' + skip.length);
console.log('--- строка | на странице | в файлах | состав'); console.log(bad.join('\n')); console.log('--- глазами:'); console.log(skip.join('\n'));
