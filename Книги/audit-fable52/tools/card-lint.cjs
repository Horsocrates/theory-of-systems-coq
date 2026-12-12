// audit-fable52: механическая проверка карточек site/math/cards/**.md перед отметкой аудита.
// Запуск из корня репозитория:
//   node "Книги/audit-fable52/tools/card-lint.cjs" site/math/cards/src/foundation/Distinction.v.md [ещё…]
//   node "Книги/audit-fable52/tools/card-lint.cjs" --all [--quiet]
// Проверяет форму и то, что можно проверить скриптом: имена из карточки есть в файле, оценка совпадает с базой,
// разделы на месте, русский и английский текст идут пункт в пункт, запретных слов нет, цена названных утверждений
// согласована с таблицей допущений компилятора. Смысл текста сверяет читающий.
// Знак ✗ — замечание, которое нужно снять; знак ? — место, которое нужно посмотреть глазами.
const fs = require('fs');
const path = require('path');
const NL = String.fromCharCode(10);
const TAB = String.fromCharCode(9);
const BT = String.fromCharCode(96);
const REPO = path.resolve(__dirname, '..', '..', '..').split(path.sep).join('/');
const CARDS = REPO + '/site/math/cards';
const PA = process.env.TOS_PA || 'C:/Users/abary/tos-audit-build/pa-all.tsv';
const read = (p) => fs.readFileSync(p, 'utf8');
const walk = (d) => fs.readdirSync(d, { withFileTypes: true }).flatMap((e) => e.isDirectory() ? walk(d + '/' + e.name) : e.name.endsWith('.md') ? [d + '/' + e.name] : []);
const args = process.argv.slice(2);
const QUIET = args.includes('--quiet');
const targets = args.includes('--all') ? walk(CARDS) : args.filter((a) => !a.startsWith('--')).map((a) => path.resolve(a).split(path.sep).join('/'));

const db = new Map();
for (const sh of fs.readdirSync(REPO + '/docs/database').filter((x) => x.endsWith('.json') && x !== 'tom-links.json')) {
  let a; try { a = JSON.parse(read(REPO + '/docs/database/' + sh)); } catch (e) { continue; }
  if (Array.isArray(a)) for (const c of a) db.set(c.path, c);
}
const pa = new Map(); // файл → имя → допущения
try { for (const l of read(PA).split(/\r?\n/).slice(1)) { const c = l.split(TAB); if (c.length < 5) continue; (pa.get(c[0]) || pa.set(c[0], new Map()).get(c[0])).set(c[3], c[4]); } } catch (e) { /* таблицы нет — цена не сверяется */ }
const tp = new Map(); // файл → имя → определение
try { for (const l of read(REPO + '/Книги/audit-fable52/данные/type-price.tsv').split(/\r?\n/).slice(1)) { const c = l.split(TAB); if (c.length < 6) continue; (tp.get(c[0]) || tp.set(c[0], new Map()).get(c[0])).set(c[3], c[4]); } } catch (e) { /* списка нет */ }

const HEADS = ['О чём файл', 'Главное', 'Разница с ZFC', 'Уникальность', 'About the file', 'Highlights', 'Difference from ZFC', 'Uniqueness'];
const BAD_RU = [[/впервые/i, '«впервые»'], [/прорыв/i, '«прорыв»'], [/растворя|растворён|растворил/i, '«растворяется» о парадоксе'], [/(нарушает|ломает|разрушает)\s+тождеств/i, '«нарушает тождество»'], [/друго[ейм]+\s+А(?![A-Za-zА-Яа-я])/, '«другое А»'], [/Тьм[аыуе](?![а-я])/, '«Тьма» вместо «не-Свет»'], [/[AА]\s*=\s*[AА](?![A-Za-zА-Яа-я_])/, 'формула «A = A» вне формулы файла'], [/\bQed\b/, 'счёт или слово Qed'], [/строк[аеиу]\s+\d+|строки\s+\d+/i, 'номер строки'], [/уникальн(ый|ая|ое|о|ые)(?![а-я])/i, '«уникальный»']];
const BAD_EN = [[/for the first time/i, '"for the first time"'], [/breakthrough/i, '"breakthrough"'], [/dissolv/i, '"dissolve" about a paradox'], [/(breaks?|violates?|destroys?)\s+(the\s+)?identity/i, '"breaks identity"'], [/\bQed\b/, 'Qed'], [/\blines?\s+\d+/i, 'line number'], [/\bunique\b/i, '"unique"']];
const DECL = /^\s*(?:(?:Local|Global|Polymorphic|Program|#\[[^\]]*\])\s+)*(?:Theorem|Lemma|Corollary|Proposition|Fact|Remark|Example|Definition|Fixpoint|CoFixpoint|Inductive|CoInductive|Record|Structure|Class|Instance|Axiom|Parameter|Variable|Hypothesis|Notation|Ltac)\s+([A-Za-z_][A-Za-z0-9_']*)/gm;
const KNOWN = new Set(['classic', 'L4_witness', 'Print', 'Assumptions', 'Prop', 'Type', 'Set', 'nat', 'bool', 'list', 'Q', 'Z', 'True', 'False', 'forall', 'exists', 'Fail', 'Hypothesis', 'Variable', 'Context', 'Section']);
const esc = (w) => w.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');

let bad = 0, warnCards = 0;
for (const cardPath of targets) {
  const issues = [], warns = [];
  const t = read(cardPath).split(String.fromCharCode(13) + NL).join(NL);
  const fm = t.match(/^---\n([\s\S]*?)\n---\n/);
  if (!fm) { console.log('✗ ' + cardPath + NL + '   нет шапки полей'); bad++; continue; }
  const body = t.slice(fm[0].length);
  // поле шапки: от «ключ:» до следующего ключа верхнего уровня; строки продолжения склеиваются
  const fmLines = fm[1].split(NL);
  const field = (k) => { const i = fmLines.findIndex((l) => l.startsWith(k + ':')); if (i < 0) return null; const out = [fmLines[i].slice(k.length + 1).trim()]; for (let j = i + 1; j < fmLines.length && /^\s+\S/.test(fmLines[j]); j++) out.push(fmLines[j].trim()); return out.join(' ').trim(); };
  const unq = (s) => (s || '').replace(/^"([\s\S]*)"$/, '$1').replace(/^'([\s\S]*)'$/, '$1').replace(/\\"/g, '"');
  const file = unq(field('file'));
  if (!file || !fs.existsSync(REPO + '/' + file)) { console.log('✗ ' + cardPath + NL + '   поле file не указывает на файл: ' + file); bad++; continue; }
  const src = read(REPO + '/' + file);
  const declared = new Set(); let m; DECL.lastIndex = 0; while ((m = DECL.exec(src))) declared.add(m[1]);
  const inSrc = (w) => new RegExp('(^|[^A-Za-z0-9_\'])' + esc(w) + '($|[^A-Za-z0-9_\'])').test(src);

  // поля
  for (const k of ['title', 'title_en', 'summary', 'summary_en']) if (!unq(field(k))) issues.push('поле ' + k + ' пусто');
  for (const k of ['summary', 'summary_en']) { const v = unq(field(k)); if (v.length > 300) issues.push('поле ' + k + ' длиннее 300 знаков (' + v.length + ')'); if (v.includes(BT) || v.includes('$')) issues.push('в поле ' + k + ' обратные кавычки или формула'); }
  const st = field('status'); if (st !== 'draft' && st !== 'audited') issues.push('status: ' + st);
  if (/^# (uniqueness|Утверждения файла)/m.test(fm[1])) issues.push('в шапке остались строки-подсказки заготовки');
  if (/<!--\s*Черновик раздела/.test(body)) issues.push('остался блок «Черновик раздела „Уникальность“»');
  const key = ((field('key') || '').match(/[A-Za-z_][A-Za-z0-9_']*/g) || []);
  if (key.length < 3 || key.length > 7) issues.push('в поле key имён: ' + key.length + ' (нужно 3–7)');
  for (const k of key) if (!declared.has(k)) issues.push('key: «' + k + '» не объявлено в файле');
  const um = (field('uniqueness') || '').match(/score:\s*(\d)\s*,\s*kind:\s*([A-Za-z+\-]+)/);
  const c = db.get(file);
  if (!um) issues.push('поле uniqueness не заполнено');
  else if (c && c.uniqueness && (String(c.uniqueness.score) !== um[1] || c.uniqueness.level !== um[2])) issues.push('uniqueness ' + um[1] + ' ' + um[2] + ' расходится с базой (' + c.uniqueness.score + ' ' + c.uniqueness.level + ')');
  if ((field('tags') || '[]').replace(/\s/g, '') !== '[]') warns.push('поле tags заполнено: ' + field('tags'));

  // разделы
  const heads = [...body.matchAll(/^## (.+)$/gm)].map((x) => x[1].trim());
  if (heads.join('|') !== HEADS.join('|')) issues.push('заголовки разделов: ' + heads.join(' · '));
  const sec = {}; { const parts = body.split(/^## .+$/m).slice(1); heads.forEach((h, i) => { sec[h] = (parts[i] || '').replace(/<!--[\s\S]*?-->/g, '').trim(); }); }
  for (const h of HEADS) if (heads.includes(h) && !sec[h] && h !== 'Разница с ZFC' && h !== 'Difference from ZFC') issues.push('раздел «' + h + '» пуст');
  const ru = HEADS.slice(0, 4).map((h) => sec[h] || '').join(NL + NL); const en = HEADS.slice(4).map((h) => sec[h] || '').join(NL + NL);

  // имена в обратных кавычках
  const ticks = (s) => [...s.matchAll(new RegExp(BT + '([^' + BT + ']+)' + BT, 'g'))].map((x) => x[1]);
  const idents = (s) => ticks(s).flatMap((x) => /^[A-Za-z_][A-Za-z0-9_']*$/.test(x) ? [x] : []);
  for (const w of new Set(idents(ru + NL + en))) { if (KNOWN.has(w) || declared.has(w)) continue; if (!inSrc(w)) issues.push('имя ' + BT + w + BT + ' не встречается в файле'); }
  for (const w of new Set(ticks(ru + NL + en).filter((x) => /\.v$/.test(x)))) { const b = w.split('/').pop(); if (b !== file.split('/').pop() && !inSrc(b.replace(/\.v$/, ''))) warns.push('файл ' + BT + w + BT + ' в исходном файле не упомянут — проверить ссылку'); }

  // русский и английский — пункт в пункт
  const items = (s) => (s.match(/^\s*[-*]\s+/gm) || []).length;
  if (items(sec['Главное'] || '') !== items(sec['Highlights'] || '')) issues.push('«Главное» — ' + items(sec['Главное'] || '') + ' пунктов, Highlights — ' + items(sec['Highlights'] || ''));
  const hi = items(sec['Главное'] || ''); if (hi < 3 || hi > 6) issues.push('в «Главном» пунктов: ' + hi + ' (нужно 3–6)');
  for (const [a, b] of [['Главное', 'Highlights'], ['О чём файл', 'About the file'], ['Разница с ZFC', 'Difference from ZFC'], ['Уникальность', 'Uniqueness']]) {
    const A = new Set(idents(sec[a] || '')), B = new Set(idents(sec[b] || ''));
    const miss = [...A].filter((x) => !B.has(x)), extra = [...B].filter((x) => !A.has(x));
    if (miss.length) issues.push('в «' + b + '» нет имён из «' + a + '»: ' + miss.join(', '));
    if (extra.length) issues.push('в «' + b + '» лишние имена: ' + extra.join(', '));
  }

  // цена: названное утверждение на допущениях — рядом должны стоять слова о цене
  const blocks = ru.split(/\n\s*\n|\n(?=\s*[-*]\s+)/).filter((x) => x.trim());
  const fpa = pa.get(file) || new Map(); const ftp = tp.get(file) || new Map();
  const open = [...fpa.entries()].filter(([, a]) => !/^Closed under/.test(a));
  for (const [name, a] of open) {
    const bl = blocks.filter((x) => idents(x).includes(name)); if (!bl.length) continue;
    if (/classic/.test(a) && !bl.some((x) => /исключённ/i.test(x))) issues.push('цена: ' + BT + name + BT + ' стоит на classic, а рядом нет слов «исключённое третье»');
    if (/L4_witness/.test(a) && !bl.some((x) => /свидетел/i.test(x))) issues.push('цена: ' + BT + name + BT + ' стоит на L4_witness, а рядом нет слов «извлечение свидетеля»');
  }
  for (const [name, def] of ftp) { const bl = blocks.filter((x) => idents(x).includes(name)); if (bl.length && !bl.some((x) => /построен/i.test(x))) issues.push('цена формулировки: ' + BT + name + BT + ' называет ' + BT + def + BT + ' (на аксиоме) — сказать «определение … построено на исключённом третьем»'); }
  if (!open.length && /без аксиом/i.test(ru) === false && fpa.size) warns.push('в файле всё без допущений, а слов «без аксиом» в карточке нет');
  if (!open.length && !ftp.size && /(цена|опирается|стоит)[^.]{0,40}исключённ/i.test(ru)) warns.push('в файле всё без допущений, а карточка называет ценой исключённое третье — посмотреть (может идти речь о другом файле)');
  if (open.length && /все утверждения[^.]{0,30}без аксиом/i.test(ru)) issues.push('цена: «все утверждения — без аксиом», а в файле на допущениях: ' + open.map(([n]) => n).join(', '));

  // запретные слова
  const strip = (s) => s.replace(new RegExp(BT + '[^' + BT + ']*' + BT, 'g'), ' ').replace(/\$[^$]*\$/g, ' ');
  const ruAll = strip(ru + NL + unq(field('title')) + NL + unq(field('summary'))); const enAll = strip(en + NL + unq(field('title_en')) + NL + unq(field('summary_en')));
  for (const [re, name] of BAD_RU) if (re.test(ruAll)) issues.push('русский текст: ' + name);
  for (const [re, name] of BAD_EN) if (re.test(enAll)) issues.push('английский текст: ' + name);
  if (/(^|\s)#[A-Za-zА-Яа-я]/m.test(strip(body.replace(/^##+ .*$/gm, '').replace(/<!--[\s\S]*?-->/g, '')))) issues.push('знак # перед словом вне кода');
  if (/[А-Яа-яЁё]{4,}/.test(enAll)) issues.push('в английском тексте русские слова');
  if (/\$[^$]*[AА]\s*=\s*[AА][^$]*\$/.test(ru)) warns.push('формула вида «A = A» — убедиться, что это формула файла');

  const rel = cardPath.slice(REPO.length + 1);
  if (issues.length) { bad++; console.log('✗ ' + rel); for (const i of issues) console.log('   - ' + i); for (const w of warns) console.log('   ? ' + w); }
  else { if (warns.length) warnCards++; if (!QUIET || warns.length) { console.log((warns.length ? '✓? ' : '✓ ') + rel + ' — ' + st + ', ключевых ' + key.length + ', пунктов в «Главном»: ' + hi); for (const w of warns) console.log('   ? ' + w); } }
}
console.log(NL + 'карточек: ' + targets.length + '; с замечаниями: ' + bad + '; с местами «посмотреть»: ' + warnCards);
process.exit(bad ? 1 : 0);
