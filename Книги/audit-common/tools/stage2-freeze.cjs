// Этап 2: заморозка текста тома. Запись — данные/этап2-заморозка.json: коммит и отметка (blob) каждой страницы тома.
//   node "Книги/audit-common/tools/stage2-freeze.cjs" --write <коммит>   — записать заморозку по коммиту (делает принимающий)
//   node "Книги/audit-common/tools/stage2-freeze.cjs"                    — сверить рабочее дерево с записью: что изменилось после заморозки
const fs = require('fs'); const path = require('path'); const cp = require('child_process');
const HERE = path.resolve(__dirname, '..').split(path.sep).join('/'); const REPO = path.resolve(HERE, '..', '..').split(path.sep).join('/');
const FILE = HERE + '/данные/этап2-заморозка.json'; const ROOTS = ['site/quartz/content/math/Том Математика', 'site/quartz/content-en/math/Volume'];
const git = (...a) => cp.execFileSync('git', ['-c', 'core.quotepath=false', ...a], { cwd: REPO, encoding: 'utf8', maxBuffer: 1 << 28 });
const wi = process.argv.indexOf('--write');
if (wi >= 0) { const commit = git('rev-parse', process.argv[wi + 1] || 'HEAD').trim(); const pages = [];
  for (const r of ROOTS) for (const l of git('ls-tree', '-r', commit, '--', r).split('\n').filter(Boolean)) { const m = /^\d+ blob ([0-9a-f]{40})\t(.*)$/.exec(l); if (m && m[2].endsWith('.md')) pages.push({ path: m[2], blob: m[1] }); }
  const out = { about: 'Этап 2 «из Тома в Направления»: текст тома заморожен на этом коммите. Правка главы после заморозки — только по слову автора, через принимающего, с записью в exceptions.', date: new Date().toISOString().slice(0, 10), commit, pages_ru: pages.filter((p) => p.path.startsWith(ROOTS[0])).length, pages_en: pages.filter((p) => p.path.startsWith(ROOTS[1])).length, exceptions: [], pages };
  fs.writeFileSync(FILE, JSON.stringify(out, null, 1) + '\n'); console.log('заморозка записана: коммит ' + commit.slice(0, 8) + '; страниц русских ' + out.pages_ru + ', английских ' + out.pages_en); }
else { const z = JSON.parse(fs.readFileSync(FILE, 'utf8')); const allowed = new Map(); for (const e of z.exceptions || []) for (const p of e.pages || []) allowed.set(p.path, p.blob); let bad = 0;
  for (const p of z.pages) { const f = REPO + '/' + p.path; if (!fs.existsSync(f)) { bad++; console.log('нет страницы: ' + p.path); continue; } const b = git('hash-object', '--', p.path).trim(); if (b !== p.blob && b !== allowed.get(p.path)) { bad++; console.log('изменена после заморозки: ' + p.path); } }
  console.log('заморозка ' + z.date + ', коммит ' + z.commit.slice(0, 8) + ': страниц ' + z.pages.length + '; изменено мимо записи: ' + bad); process.exit(bad ? 1 : 0); }
