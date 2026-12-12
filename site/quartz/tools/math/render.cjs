// render.cjs — страницы базы формализации (Markdown для Quartz): карточка файла, папка, направление, главная базы.
// База общая для разделов сайта (слово автора 36-А, 09.12.2026): адреса /db/… (BASE). Карточки — /db/src/…, страницы
// папок кода — /db/<папка>/, направления — по разделам: /db/math/<slug> (дерево тем тома «Математика»), /db/logic/<slug>
// (срез по законам Логики — laws.cjs, слово автора 38-А).
// Ссылки между страницами базы — путями от корня контента («db/src/…/X.v»): Quartz превращает их в
// относительные адреса и для русской, и для английской сборки. Метки (#AI) пишутся только внутри HTML-блоков
// или без знака «#» (его рисует стиль .mc-tag): в Markdown-тексте Quartz принял бы их за свои теги.
'use strict';
const { ancestry, subtree } = require('./cards.cjs');
const TOC = require('./toc.cjs');
const U = require('./uniqueness.cjs');
const B = require('./branches.cjs');

const BASE = B.DB;

// ── язык ─────────────────────────────────────────────────────────────────────
function plural(n, forms) {
  const a = Math.abs(n) % 100;
  const b = a % 10;
  if (a > 10 && a < 20) return forms[2];
  if (b > 1 && b < 5) return forms[1];
  if (b === 1) return forms[0];
  return forms[2];
}
const en1 = (n, one, many) => (n === 1 ? one : many);
const MONTHS = ['Jan', 'Feb', 'Mar', 'Apr', 'May', 'Jun', 'Jul', 'Aug', 'Sep', 'Oct', 'Nov', 'Dec'];

const S = {
  ru: {
    num: (n) => n.toLocaleString('ru-RU'),
    date: (iso) => { const [y, m, d] = String(iso).slice(0, 10).split('-'); return `${d}.${m}.${y}`; },
    files: (n) => plural(n, ['файл', 'файла', 'файлов']),
    hAbout: 'О чём файл', hHighlights: 'Главное', hZfc: 'Разница с ZFC', hLinks: 'Связи и зависимости',
    hContents: 'Состав', hStatus: 'Статус и версия', hCode: 'Код',
    // строка навигации по разделам карточки (toc.cjs): короткие имена, подсказки пустых разделов
    navAbout: 'О чём файл', navLinks: 'Связи', navStatus: 'Статус',
    navEmpty: 'Пока пусто', navWait: 'Пока пусто: раздел появится после аудита карточки',
    home: 'База формализации', folder: 'папка', inRepo: 'папка в репозитории',
    badgeCurrent: (d) => `Аудит проведён · ${d}`,
    badgeStale: (k, n) => `Аудит по версии ${k} · после — ${n} ${plural(n, ['изменение', 'изменения', 'изменений'])}`,
    badgeNone: 'Аудита ещё не было', badgeDraft: 'Черновик карточки', badgePending: 'Проверенная версия ещё не в ветке',
    badgeVersion: (v, d) => `Версия ${v} · ${d}`,
    stateTitle: {
      current: 'Аудит проведён', stale: 'Аудит проведён по прежней версии файла',
      pending: 'Аудит по версии, которой ещё нет в ветке (предпросмотр)', draft: 'Черновик карточки (предпросмотр)', none: 'Аудита ещё не было',
    },
    previewDraft: 'Предпросмотр: черновик карточки. На сайт описание выйдет после отметки «status: audited».',
    previewPending: (ref) => `Предпросмотр: карточка проверена по версии файла, которой ещё нет в ветке ${ref}. На сайте описание появится, когда эта версия войдёт в ${ref}.`,
    wait: 'Описание, главное и разница с ZFC появятся после аудита карточки.',
    headline: 'Заголовок в коде',
    onlyRu: '', onlyRuSec: '',
    staleNote: (k, n) => `Описание проверено по версии ${k}; после неё файл менялся ${n} ${plural(n, ['раз', 'раза', 'раз'])} — сверьте с кодом ниже.`,
    key: 'Ключевые утверждения', line: 'строка',
    deps: 'Опирается на', depsStdOnly: 'Из файлов сборки ни на что не опирается — только на стандартную библиотеку Rocq.',
    noImports: 'Импортов нет.', stdlib: 'Стандартная библиотека Rocq',
    users: 'На него опираются', usersNone: 'Другие файлы сборки на него не опираются.',
    showAll: (n) => `Показать все ${n}`, unresolved: 'Импорты, не найденные в сборке',
    qed: 'Доказательств (Qed)', defined: 'Defined', admitted: 'Admitted', lines: 'Строк',
    axioms: 'Объявлено как аксиомы', premises: 'Посылки секций (Variable, Hypothesis, Context)',
    decls: (n) => `Определения и утверждения (${n})`, noDecls: 'Именованных определений и утверждений нет.',
    version: (v, ref, d, short, url) => `**Версия файла — ${v}.** Номер версии — число изменений файла в ветке \`${ref}\`; последнее — ${d}, коммит [\`${short}\`](${url}).`,
    fDate: 'Дата аудита', fModel: (n) => (n === 1 ? 'Модель' : 'Модели'), fVersion: 'Версия файла при аудите',
    verCurrent: (k) => `${k} — текущая`,
    verStale: (k, n) => `${k}; после неё файл менялся ${n} ${plural(n, ['раз', 'раза', 'раз'])}`,
    hist: (n) => `История изменений файла (${n})`,
    cardHist: (n, d) => `История карточки: ${n} ${plural(n, ['правка', 'правки', 'правок'])}, последняя — ${d}.`,
    codeFallback: 'Код подгружается из репозитория, когда раздел открыт.', openGh: 'Открыть файл на GitHub',
    codeShow: 'Показать код', codeHide: 'Свернуть код', codeLines: (n) => `${n.toLocaleString('ru-RU')} ${plural(n, ['строка', 'строки', 'строк'])}`,
    folderStats: (n, a, q) => `Файлов: ${n} · проверено аудитом: ${a} · доказательств (Qed): ${q}`,
    subfolders: 'Вложенные папки', filesHere: 'Файлы', noFiles: 'Файлов с этой меткой пока нет.',
    cols: ['Файл', 'О чём', 'Qed', '★', 'Аудит'],
    legend: { ok: 'аудит проведён', no: 'аудита ещё не было', italic: 'Курсивом', tail: '— строка заголовка самого файла, до аудита.' },
    direction: 'направление базы формализации', directionsOf: 'Направления', all: 'Все', tabsAria: 'Под-направления',
    filesH: 'Файлы направления',
    dirStats: (n, a) => `Файлов: ${n} · проверено аудитом: ${a}`,
    homeStats: (n, ref, short, a, q) => `Файлов в сборке: **${n}** (ветка \`${ref}\`, коммит \`${short}\`) · карточек, проверенных аудитом: **${a}** · доказательств (Qed): **${q}**`,
    directions: 'Направления', foldersH: 'Папки кода', searchH: 'Поиск по файлам',
    searchFallback: 'Поиск по всем файлам работает с JavaScript; без него — по папкам выше.',
    noDirections: 'Направлений пока нет: метки ставит аудит карточек.',
    folderCol: ['Папка', 'Файлов', 'Qed', 'Проверено'],
    descCard: (p) => `Файл формализации ${p}`,
    descFolder: (d, n) => `Файлы формализации в папке ${d}: ${n} ${plural(n, ['файл', 'файла', 'файлов'])}.`,
    descDir: (t) => `Направление базы формализации: ${t}.`,
    // разделы сайта в базе (слово автора 36–38-А от 09.12.2026): /db/math/ — направления, /db/logic/ — срез по законам
    sectionOf: 'направления базы по разделу сайта', sectionPage: 'Страница раздела',
    mathTitle: 'Математика', logicTitle: 'Логика',
    descMath: 'Направления базы формализации по разделу «Математика»: дерево тем тома и файлы каждой темы.',
    mathIntro: 'Направления — дерево тем тома «Математика»; у каждого своя страница с файлами формализации. Файл входит в направление по метке своей карточки или потому, что на него ссылается раздел тома, взятый в тему.',
    lawSlice: 'срез базы по законам Логики',
    descLaw: (t) => `Код формализации по разделу «Логика»: ${t}.`,
    grades: { ядро: 'Ядро', опора: 'Опора', приложение: 'Приложение', '': 'Файлы' },
    gradesLead: 'Связь файла со страницей: **ядро** — то, о чём страница, и есть предмет файла; **опора** — файл доказывает то, на что опирается довод страницы; **приложение** — то, о чём страница, названо или прочитано при доменном результате (физика, числа, знание).',
    lawSource: (snap) => `Какие файлы относятся к странице и с какой связью — по таблице разметки файлов по законам Логики (срез ${snap}); число доказательств, описание и аудит — по текущей сборке.`,
    unmarkedH: 'Без разметки',
    unmarkedLead: (dir, snap) => `Файлы папки ${dir}, которых нет в таблице разметки: они появились после её среза (${snap}), по законам их ещё не размечали.`,
    // уникальность (слово автора 24–27 от 08.12.2026)
    hUq: 'Уникальность',
    navUq: (r) => (r && r.score ? `Уникальность ★${r.score}` : 'Уникальность'),
    uqAria: (n) => `${n} из 5`,
    uqTitle: (n, w) => `Уникальность: ${n} из 5 · ${w}`,
    uqTitle0: (w) => `Уникальность: без звёзд · ${w}`,
    uqPrelim: 'Оценка предварительная: она взята из аналитической базы; аудит карточки подтвердит её или исправит.',
    uqNone: 'Оценки пока нет: её ставит аналитическая база проекта, затем аудит карточки.',
    uqInRes: 'В избранных результатах',
    uqScale: 'Как читать оценку',
    uqScaleRows: [
      [5, 'флагман: корень или опора своеобразной линии проекта'],
      [4, 'известные части сведены в новое целое; несущая опора или мост между разделами'],
      [3, 'известный результат прочитан в строе E/R/R — через элемент и роль-предел'],
      [2, 'непривычная формализация стандартного содержания'],
      [1, 'стандартное содержание в ясном изложении; примеры'],
      [0, 'служебные файлы сборки (инфраструктура)'],
    ],
    uqNoStars: 'без звёзд',
    uqScaleNote: 'Слово рядом со звёздами — вид новизны: изложение, методы, новая рамка, синтез, синтез и наблюдение. Оценку ставит аналитическая база проекта; аудит карточки подтверждает её или исправляет и пишет в этом разделе, что в файле ново и что взято из классики.',
    legendUq: 'Звёзды — уникальность файла по аналитической базе (до аудита карточки оценка предварительная); «инфраструктура» — служебный файл сборки.',
    // реестр результатов (28-А)
    resTitle: 'Реестр результатов',
    resDesc: 'Избранные результаты формализации: что получено, в какой части тома изложено и на каких файлах держится.',
    resIntro: 'Результаты, отобранные из записей HIGHLIGHTS — журнала результатов проекта — и выверенные для сайта. У каждого — часть тома, где он изложен, и карточки файлов формализации, на которых он держится; звёзды у файла — его уникальность по аналитической базе (до аудита карточки оценка предварительная). Номер H — номер записи в журнале.',
    resPart: 'Часть тома', resFiles: 'Файлы формализации', resDirs: 'Папки', resChip: 'Реестр результатов',
    resNotTranslated: '',
  },
  en: {
    num: (n) => n.toLocaleString('en-US'),
    date: (iso) => { const [y, m, d] = String(iso).slice(0, 10).split('-'); return `${Number(d)} ${MONTHS[Number(m) - 1]} ${y}`; },
    files: (n) => en1(n, 'file', 'files'),
    hAbout: 'About the file', hHighlights: 'Highlights', hZfc: 'Difference from ZFC', hLinks: 'Links and dependencies',
    hContents: 'Contents', hStatus: 'Status and version', hCode: 'Code',
    navAbout: 'About', navLinks: 'Links', navStatus: 'Status',
    navEmpty: 'Empty for now', navWait: 'Empty for now: the section comes with the audit of the card',
    home: 'Formalization Database', folder: 'folder', inRepo: 'folder in the repository',
    badgeCurrent: (d) => `Audited · ${d}`,
    badgeStale: (k, n) => `Audited at version ${k} · ${n} ${en1(n, 'change', 'changes')} since`,
    badgeNone: 'Not audited yet', badgeDraft: 'Card draft', badgePending: 'Audited version not on the branch yet',
    badgeVersion: (v, d) => `Version ${v} · ${d}`,
    stateTitle: {
      current: 'Audited', stale: 'Audited at an earlier version of the file',
      pending: 'Audited at a version not on the branch yet (preview)', draft: 'Card draft (preview)', none: 'Not audited yet',
    },
    previewDraft: 'Preview: a card draft. The description reaches the site once the card is marked “status: audited”.',
    previewPending: (ref) => `Preview: the card was audited against a version of the file that is not on ${ref} yet. On the site the description appears when that version reaches ${ref}.`,
    wait: 'The description, highlights and the difference from ZFC will appear after the card is audited.',
    headline: 'Header line in the code',
    onlyRu: 'The description of this card is so far written in Russian; switch the language with the button at the top of the page.',
    onlyRuSec: 'This section of the card is so far written in Russian; switch the language with the button at the top of the page.',
    staleNote: (k, n) => `The description was audited at version ${k}; the file has changed ${n} ${en1(n, 'time', 'times')} since — compare with the code below.`,
    key: 'Key statements', line: 'line',
    deps: 'Relies on', depsStdOnly: 'Relies on no other file of the build — only on the Rocq standard library.',
    noImports: 'No imports.', stdlib: 'Rocq standard library',
    users: 'Relied on by', usersNone: 'No other file of the build relies on it.',
    showAll: (n) => `Show all ${n}`, unresolved: 'Imports not found in the build',
    qed: 'Proofs (Qed)', defined: 'Defined', admitted: 'Admitted', lines: 'Lines',
    axioms: 'Declared as axioms', premises: 'Section premises (Variable, Hypothesis, Context)',
    decls: (n) => `Definitions and statements (${n})`, noDecls: 'No named definitions or statements.',
    version: (v, ref, d, short, url) => `**File version ${v}.** The version number counts the changes of the file on \`${ref}\`; the latest — ${d}, commit [\`${short}\`](${url}).`,
    fDate: 'Audit date', fModel: (n) => (n === 1 ? 'Model' : 'Models'), fVersion: 'File version at the audit',
    verCurrent: (k) => `${k}, the current one`,
    verStale: (k, n) => `${k}; the file has changed ${n} ${en1(n, 'time', 'times')} since`,
    hist: (n) => `Change history of the file (${n})`,
    cardHist: (n, d) => `Card history: ${n} ${en1(n, 'edit', 'edits')}, the latest on ${d}.`,
    codeFallback: 'The code is loaded from the repository when the section is open.', openGh: 'Open the file on GitHub',
    codeShow: 'Show the code', codeHide: 'Hide the code', codeLines: (n) => `${n.toLocaleString('en-US')} ${en1(n, 'line', 'lines')}`,
    folderStats: (n, a, q) => `Files: ${n} · audited: ${a} · proofs (Qed): ${q}`,
    subfolders: 'Subfolders', filesHere: 'Files', noFiles: 'No files carry this tag yet.',
    cols: ['File', 'About', 'Qed', '★', 'Audit'],
    legend: { ok: 'audited', no: 'not audited yet', italic: 'In italics', tail: '— the header line of the file itself, before the audit.' },
    direction: 'a direction of the formalization database', directionsOf: 'Directions', all: 'All', tabsAria: 'Subdirections',
    filesH: 'Files of the direction',
    dirStats: (n, a) => `Files: ${n} · audited: ${a}`,
    homeStats: (n, ref, short, a, q) => `Files in the build: **${n}** (branch \`${ref}\`, commit \`${short}\`) · audited cards: **${a}** · proofs (Qed): **${q}**`,
    directions: 'Directions', foldersH: 'Code folders', searchH: 'Search the files',
    searchFallback: 'Search across all files needs JavaScript; without it, browse the folders above.',
    noDirections: 'No directions yet: tags are set by the card audit.',
    folderCol: ['Folder', 'Files', 'Qed', 'Audited'],
    descCard: (p) => `Formalization file ${p}`,
    descFolder: (d, n) => `Formalization files in the folder ${d}: ${n} ${en1(n, 'file', 'files')}.`,
    descDir: (t) => `A direction of the formalization database: ${t}.`,
    sectionOf: 'database directions of a site section', sectionPage: 'Section page',
    mathTitle: 'Mathematics', logicTitle: 'Logic',
    descMath: 'Directions of the formalization database for the Mathematics section: the tree of the volume’s topics and the files of each topic.',
    mathIntro: 'The directions are the tree of topics of the Mathematics volume; each has its own page with the formalization files. A file enters a direction by a tag of its card or because a section of the volume taken into the topic refers to it.',
    lawSlice: 'database slice by the laws of Logic',
    descLaw: (t) => `Formalization code for the Logic section: ${t}.`,
    grades: { ядро: 'Core', опора: 'Support', приложение: 'Application', '': 'Files' },
    gradesLead: 'How a file relates to the page: **core** — what the page is about is the very subject of the file; **support** — the file proves what the page’s argument rests on; **application** — what the page is about is named or read at a domain result (physics, numbers, knowledge).',
    lawSource: (snap) => `Which files belong to the page, and how, follows the table that marks the files by the laws of Logic (snapshot ${snap}); proof counts, descriptions and audit follow the current build.`,
    unmarkedH: 'Unmarked',
    unmarkedLead: (dir, snap) => `Files of the folder ${dir} that the marking table does not list: they appeared after its snapshot (${snap}) and have not been marked by the laws yet.`,
    hUq: 'Uniqueness',
    navUq: (r) => (r && r.score ? `Uniqueness ★${r.score}` : 'Uniqueness'),
    uqAria: (n) => `${n} of 5`,
    uqTitle: (n, w) => `Uniqueness: ${n} of 5 · ${w}`,
    uqTitle0: (w) => `Uniqueness: no stars · ${w}`,
    uqPrelim: 'Preliminary rating: it comes from the analytic database; the card’s audit will confirm or correct it.',
    uqNone: 'No rating yet: the project’s analytic database sets it, then the card’s audit.',
    uqInRes: 'Among the selected results',
    uqScale: 'How to read the rating',
    uqScaleRows: [
      [5, 'flagship: the root or mainstay of a distinctive line of the project'],
      [4, 'known parts brought into a new whole; a load-bearing foundation or a bridge between areas'],
      [3, 'a known result read in the E/R/R structure, through element and role-limit'],
      [2, 'an unusual formalization of standard content'],
      [1, 'standard content, clearly set out; examples'],
      [0, 'service files of the build (infrastructure)'],
    ],
    uqNoStars: 'no stars',
    uqScaleNote: 'The word next to the stars names the kind of novelty: exposition, methods, new framing, synthesis, synthesis and observation. The rating comes from the project’s analytic database; the card’s audit confirms or corrects it and writes in this section what in the file is new and what is taken from the classics.',
    legendUq: 'Stars — the file’s uniqueness per the analytic database (preliminary until the card’s audit); “infrastructure” — a service file of the build.',
    resTitle: 'Register of Results',
    resDesc: 'Selected results of the formalization: what is obtained, in which part of the volume it is set out, and which files it rests on.',
    resIntro: 'Results selected from the HIGHLIGHTS records — the project’s log of results — and checked for the site. Each carries the part of the volume where it is set out and the cards of the formalization files it rests on; the stars of a file give its uniqueness per the analytic database (preliminary until the card’s audit). The number H is the number of the record in the log.',
    resPart: 'Part of the volume', resFiles: 'Formalization files', resDirs: 'Folders', resChip: 'Register of Results',
    resNotTranslated: 'Not translated yet: the English text of this result will follow; the Russian page has it in full.',
  },
};

// ── экранирование ────────────────────────────────────────────────────────────
const escHtml = (s) => String(s ?? '').replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');
// Текст в Markdown: всё, что Quartz/Obsidian прочли бы как разметку (#тег, [[…]], ==…==, %%…%%, $…$, | в таблице).
const escMd = (s) => String(s ?? '').replace(/[\\`*_[\]<>#|$=%~^{}!]/g, (c) => '\\' + c).replace(/\s+/g, ' ').trim();
const yamlStr = (s) => JSON.stringify(String(s ?? ''));
// Подпись вики-ссылки: разбор Quartz (remark-obsidian) режет её по «/» и «\», а «[ ] | #» ломают саму ссылку —
// такие знаки в подписи заменяются; подписи с путями пишутся обычными ссылками HTML (htmlLink).
const aliasSafe = (s) => String(s ?? '').replace(/[[\]|#\\/]+/g, ' ').replace(/\s+/g, ' ').trim();
const wiki = (target, text) => `[[${target}|${aliasSafe(text)}]]`;
const wikiCell = (target, text) => `[[${target}\\|${aliasSafe(text)}]]`;
// Текст во <span>: иначе Quartz (prettyLinks) сократит похожий на путь текст ссылки до последнего имени.
const htmlLink = (href, text) => `<a href="${escHtml(href)}"><span>${escHtml(text)}</span></a>`;
const cardTarget = (p) => `${BASE}/${p}.md`; // с .md: иначе Quartz считает «X/X.v» индексом папки X
const folderTarget = (d) => `${BASE}/${d}/index`;
const nodeTarget = (n) => `${BASE}/${n.branch || 'math'}/${n.slug || 'index'}`; // вики-ссылка, translationOf
const nodeHref = (n) => (n.slug ? nodeTarget(n) : `${BASE}/${n.branch || 'math'}/`); // ссылка HTML

function frontmatter(fields) {
  const lines = ['---'];
  for (const [k, v] of Object.entries(fields)) {
    if (v === undefined || v === null) continue;
    lines.push(`${k}: ${typeof v === 'string' ? yamlStr(v) : v}`);
  }
  lines.push('---');
  return lines.join('\n');
}

function assetsHead(M) {
  return `<link rel="stylesheet" href="/${BASE}/assets/math-cards.css?v=${M.cssVersion}" data-mc-css>`;
}
function scriptTail(M) {
  return `<script src="/${BASE}/assets/math-cards.js?v=${M.jsVersion}" data-mc-boot></script>`;
}

// ── состояние аудита и датчик ────────────────────────────────────────────────
// Что видно на сайте: без предпросмотра черновик и карточка, проверенная по версии не из ветки, — «аудита не было».
function visibleState(f, M) {
  if (f.state === 'current' || f.state === 'stale') return f.state;
  if (M.preview && (f.state === 'draft' || f.state === 'pending')) return f.state;
  return 'none';
}
const audited = (f) => f.state === 'current' || f.state === 'stale';
// Датчик: зелёный — аудит был, красный — аудита не было.
const DOT = { current: 'ok', stale: 'ok', pending: 'ok', draft: 'no', none: 'no' };
function dotTitle(f, M, lang) {
  const L = S[lang];
  const vs = visibleState(f, M);
  const a = f.card && f.card.fm.audit;
  if (DOT[vs] === 'ok' && a) return `${L.stateTitle[vs]} · ${L.date(a.date)} · ${a.models.join(', ')}`;
  return L.stateTitle[vs];
}
function dot(f, M, lang) {
  const t = escHtml(dotTitle(f, M, lang));
  return `<span class="mc-dot mc-dot-${DOT[visibleState(f, M)]}" role="img" title="${t}" aria-label="${t}"></span>`;
}

// Краткое «о чём» для таблиц: проверенное summary на языке страницы или строка заголовка курсивом.
function aboutCell(f, lang) {
  const s = f.show ? (lang === 'en' ? f.summaryEn : f.summaryRu) : '';
  if (s) return escMd(s);
  return f.parsed.headline ? `*${escMd(f.parsed.headline)}*` : '';
}

// Метки файла цепочками от корня дерева: «AI › DataCompression»; цепочка, которая входит в более длинную, не повторяется.
function tagChips(tags, M) {
  const chains = [];
  for (const name of tags) {
    const node = M.tax.byTag.get(name.toLowerCase());
    if (node) chains.push(ancestry(node));
  }
  const kept = chains.filter((c) => !chains.some((d) => d !== c && d.length > c.length && c.every((n, i) => d[i] === n)));
  const seen = new Set();
  const out = [];
  for (const c of kept) {
    const key = c.map((n) => n.tag).join('/');
    if (seen.has(key)) continue;
    seen.add(key);
    out.push(`<span class="mc-chain">${c.map((n) => `<a class="mc-tag" href="${escHtml(nodeHref(n))}" title="${escHtml(n.title.ru)} · ${escHtml(n.title.en)}">${escHtml(n.tag)}</a>`).join('<span class="mc-sep">›</span>')}</span>`);
  }
  return out.length ? `<div class="mc-tags">${out.join(' ')}</div>` : '';
}

function ghBlob(M, p, line) { return `https://github.com/${M.cfg.repo}/blob/${M.cfg.ref}/${p}${line ? `#L${line}` : ''}`; }
function ghTree(M, d) { return `https://github.com/${M.cfg.repo}/tree/${M.cfg.ref}/${d}`; }
function ghCommit(M, c) { return `https://github.com/${M.cfg.repo}/commit/${c}`; }

function badges(f, M, lang) {
  const L = S[lang];
  const b = [];
  const a = f.card && f.card.fm.audit;
  if (f.state === 'current') b.push(`<span class="mc-badge mc-b-ok">${escHtml(L.badgeCurrent(L.date(a.date)))}</span>`);
  else if (f.state === 'stale') b.push(`<span class="mc-badge mc-b-ok">${escHtml(L.badgeStale(f.auditVersion, f.version - f.auditVersion))}</span>`);
  else if (f.state === 'draft' && M.preview) b.push(`<span class="mc-badge mc-b-no">${escHtml(L.badgeDraft)}</span>`);
  else if (f.state === 'pending' && M.preview) b.push(`<span class="mc-badge mc-b-ok">${escHtml(L.badgePending)} ${escHtml(M.cfg.ref)}</span>`);
  else b.push(`<span class="mc-badge mc-b-no">${escHtml(L.badgeNone)}</span>`);
  if (f.last) b.push(`<span class="mc-badge mc-b-plain">${escHtml(L.badgeVersion(f.version, L.date(f.last.date)))}</span>`);
  return b.join(' ');
}

// ── уникальность (слово автора 24–27 от 08.12.2026) ─────────────────────────
// Звёзды: n закрашенных из пяти. Оценка 0 — без звёзд, плашка вида «инфраструктура» (25-А). Оценка — из аудита
// карточки (поле uniqueness), иначе из аналитической базы — тогда предварительная (U.rating).
function stars(n, lang) {
  return `<span class="mc-stars" role="img" aria-label="${escHtml(S[lang].uqAria(n))}"><span class="mc-s-on">${'★'.repeat(n)}</span>`
    + `${n < 5 ? `<span class="mc-s-off">${'★'.repeat(5 - n)}</span>` : ''}</span>`;
}
const uqAnchor = (lang) => S[lang].hUq.toLowerCase(); // якорь раздела «Уникальность», как его делает Quartz
// Знак в шапке (link — ссылка на раздел) и в самом разделе.
function uqMark(r, lang, link) {
  const L = S[lang];
  if (!r) return '';
  const w = U.kindWord(r.kind, lang);
  const inner = r.score ? `${stars(r.score, lang)} <span class="mc-uq-k">${escHtml(w)}</span>` : `<span class="mc-uq-k">${escHtml(w)}</span>`;
  const title = escHtml(r.score ? L.uqTitle(r.score, w) : L.uqTitle0(w));
  const cls = `mc-uq${r.score ? '' : ' mc-uq-0'}`;
  return link ? `<a class="${cls}" href="#${escHtml(uqAnchor(lang))}" data-router-ignore data-no-popover="true" title="${title}">${inner}</a>`
    : `<span class="${cls}" title="${title}">${inner}</span>`;
}
// Плашка записи реестра результатов «H12 ★» — ссылка на запись (28-А).
function resChip(e, lang) {
  const head = lang === 'en' && e.en ? e.en.head : e.head;
  return `<a class="mc-hl" href="${U.RESULTS}#${escHtml(e.anchor)}" title="${escHtml(`${S[lang].resChip}: H${e.num} — ${head}`)}">H${e.num} ★</a>`;
}
// Ячейка «★» таблиц папок и направлений.
function uqCell(f, lang) {
  const r = U.rating(f);
  if (!r) return '';
  const w = U.kindWord(r.kind, lang);
  return r.score ? `<span class="mc-uq-cell" title="${escHtml(S[lang].uqTitle(r.score, w))}">${stars(r.score, lang)}</span>`
    : `<span class="mc-uq0" title="${escHtml(S[lang].uqTitle0(w))}">${escHtml(w)}</span>`;
}
function uqScale(lang) {
  const L = S[lang];
  const rows = L.uqScaleRows.map(([n, t]) => `<li>${n ? stars(n, lang) : `<span class="mc-uq0">${escHtml(L.uqNoStars)}</span>`} — ${escHtml(t)}</li>`).join('');
  return `<details class="mc-uq-scale"><summary>${escHtml(L.uqScale)}</summary><ul>${rows}</ul><p>${escHtml(L.uqScaleNote)}</p></details>`;
}
// Раздел «Уникальность»: оценка и вид, пометка «предварительная», текст аудита (что ново, что из классики),
// место в избранных результатах, шкала. Строй — по русскому тексту аудита (как у остальных разделов).
function uqBlock(f, r, lang, sec, ru) {
  const L = S[lang];
  const parts = [];
  if (r) {
    parts.push(`<p class="mc-uq-line">${uqMark(r, lang, false)}</p>`);
    if (!r.audited) parts.push(`<p class="mc-wait">${escHtml(L.uqPrelim)}</p>`);
  } else parts.push(`<p class="mc-wait">${escHtml(L.uqNone)}</p>`);
  if (sec && sec.uq) parts.push(sec.uq);
  else if (lang === 'en' && ru && ru.uq) parts.push(`<p class="mc-wait">${escHtml(L.onlyRuSec)}</p>`);
  if (f.results && f.results.length) {
    const items = f.results.map((e) => `${resChip(e, lang)} ${escHtml(lang === 'en' && e.en ? e.en.head : e.head)}`);
    parts.push(`<p class="mc-uq-res">${escHtml(L.uqInRes)}: ${items.join(' · ')}</p>`);
  }
  parts.push(uqScale(lang));
  return parts.join('\n\n');
}

// Разделы карточки, которые пишет аудит, на языке страницы.
function auditedSections(f, lang) {
  if (!f.card) return null;
  const sec = f.card.sections[lang];
  const has = sec && (sec.about || sec.highlights || sec.zfc || sec.uq);
  if (has) return sec;
  return null;
}

function cardPage(f, M, lang) {
  const L = S[lang];
  const desc = (f.show && (lang === 'en' ? f.summaryEn : f.summaryRu)) || f.parsed.headline || L.descCard(f.path);
  const out = [];
  out.push(frontmatter({
    title: f.name,
    description: desc,
    created: f.history.length ? f.history[f.history.length - 1].date.slice(0, 10) : undefined,
    modified: f.last ? f.last.date.slice(0, 10) : undefined,
    unlisted: f.listed ? undefined : true,
    translationOf: lang === 'en' ? cardTarget(f.path) : undefined,
    generatedBy: 'math-cards',
    mathFile: f.path,
    mathPreview: f.preview ? true : undefined,
  }));
  out.push(assetsHead(M));
  // шапка: датчик аудита, версия, уникальность (звёзды и вид, 24-А) и плашки избранных результатов (28-А)
  const title = f.show && f.card && (lang === 'en' ? f.card.fm.title_en : f.card.fm.title);
  const r = U.rating(f);
  const marks = [uqMark(r, lang, true), ...(f.results || []).map((e) => resChip(e, lang))].filter(Boolean).join(' ');
  out.push(`<div class="mc-head">${title ? `<p class="mc-sub">${escHtml(title)}</p>` : ''}`
    + `<div class="mc-meta"><code>${escHtml(f.path)}</code><span>${escHtml(L.folder)} ${htmlLink(`${BASE}/${f.dir}/`, f.dir)}</span>`
    + `<a class="external" href="${escHtml(ghBlob(M, f.path))}">GitHub</a></div>`
    + `<div class="mc-state">${badges(f, M, lang)}${marks ? ` ${marks}` : ''}</div>${tagChips(dirTags(f), M)}</div>`);
  if (f.preview) out.push(`<div class="mc-preview">${escHtml(f.state === 'draft' ? L.previewDraft : L.previewPending(M.cfg.ref))}</div>`);
  out.push(TOC.PLACE); // навигация по разделам — ставится в конце, когда разделы собраны

  // О чём файл / Главное / Разница с ZFC
  out.push(`## ${L.hAbout}`);
  // Строй карточки — по русскому тексту аудита: у английской карточки те же разделы; раздел, который ещё не
  // переведён, стоит на своём месте с пометкой (слово автора 08.12: «структура идентична, основа на русском»)
  const sec = f.show ? auditedSections(f, lang) : null;
  const ru = f.show ? auditedSections(f, 'ru') : null;
  const gap = `<p class="mc-wait">${escHtml(L.onlyRuSec)}</p>`;
  if (f.show && !sec && lang === 'en' && ru) {
    out.push(`<p class="mc-wait">${escHtml(L.onlyRu)}</p>`);
  } else if (sec) {
    if (f.state === 'stale') out.push(`<p class="mc-wait">${escHtml(L.staleNote(f.auditVersion, f.version - f.auditVersion))}</p>`);
    out.push(sec.about || (lang === 'en' && ru && ru.about ? gap : `<p class="mc-wait">${escHtml(L.wait)}</p>`));
  } else {
    out.push(`<p class="mc-wait">${escHtml(L.wait)}</p>`
      + (f.parsed.headline ? `\n<p class="mc-headline">${escHtml(L.headline)}: <q>${escHtml(f.parsed.headline)}</q></p>` : ''));
  }
  const keyHtml = f.show ? keyBlock(f, M, lang) : '';
  const has = (k) => (sec && sec[k]) || (ru && ru[k]);
  if ((sec || ru) && (has('highlights') || keyHtml)) {
    out.push(`## ${L.hHighlights}`);
    if (sec && sec.highlights) out.push(sec.highlights);
    else if (has('highlights')) out.push(gap);
    if (keyHtml) out.push(keyHtml);
  }
  if (has('zfc')) out.push(`## ${L.hZfc}`, sec && sec.zfc ? sec.zfc : gap);
  out.push(`## ${L.hUq}`, uqBlock(f, r, lang, sec, ru));

  out.push(`## ${L.hLinks}`, linksBlock(f, M, lang));
  out.push(`## ${L.hContents}`, contentsBlock(f, M, lang));
  out.push(`## ${L.hStatus}`, statusBlock(f, M, lang));
  out.push(`## ${L.hCode}`, codeBlock(f, M, lang), scriptTail(M));
  // Навигация: все разделы карточки по порядку; «Главное» и «Разница с ZFC» стоят и пустыми — серыми
  const empty = f.show && (sec || auditedSections(f, 'ru')) ? L.navEmpty : L.navWait;
  return TOC.fillSlots(out.join('\n\n') + '\n', lang, [
    { label: L.navAbout, head: L.hAbout },
    { label: L.hHighlights, head: L.hHighlights, empty },
    { label: L.hZfc, head: L.hZfc, empty },
    { label: L.navUq(r), head: L.hUq },
    { label: L.navLinks, head: L.hLinks },
    { label: L.hContents, head: L.hContents },
    { label: L.navStatus, head: L.hStatus },
    { label: L.hCode, head: L.hCode },
  ]);
}

function keyBlock(f, M, lang) {
  const L = S[lang];
  const keys = (f.card && f.card.fm.key) || [];
  if (!keys.length) return '';
  const byName = new Map(f.parsed.decls.map((d) => [d.name, d]));
  const items = keys.map((k) => {
    const d = byName.get(k);
    if (!d) return `<code>${escHtml(k)}</code>`;
    return `<a class="mc-line" data-ln="${d.line}" href="#L${d.line}"><code>${escHtml(k)}</code></a> <span class="mc-ln">(${escHtml(L.line)} ${d.line})</span>`;
  });
  return `<p class="mc-key">${escHtml(L.key)}: ${items.join(' · ')}</p>`;
}

function linksBlock(f, M, lang) {
  const L = S[lang];
  const parts = [];
  if (f.deps.length) {
    const links = f.deps.map((i) => wiki(cardTarget(M.files[i].path), M.files[i].name));
    parts.push(`**${L.deps}** (${f.deps.length}): ${links.join(' · ')}`);
  } else if (f.ext.length) {
    parts.push(L.depsStdOnly);
  } else {
    parts.push(L.noImports);
  }
  if (f.ext.length) parts.push(`**${L.stdlib}:** ${f.ext.map((x) => `\`${x}\``).join(' · ')}`);
  if (f.unresolved.length) parts.push(`**${L.unresolved}:** ${f.unresolved.map((x) => `\`${x}\``).join(' · ')}`);
  // Обратные зависимости — текстом (их делает ссылками скрипт): так граф и «обратные ссылки» Quartz
  // показывают только направление «файл → то, на что он опирается».
  if (f.rdeps.length) {
    const spans = f.rdeps.map((i) => `<span class="mc-ref" data-p="${escHtml(M.files[i].path)}">${escHtml(M.files[i].name)}</span>`).join(' · ');
    const head = `<strong>${escHtml(L.users)}</strong> (${f.rdeps.length})`;
    parts.push(f.rdeps.length > 30
      ? `<div class="mc-list">${head}:<details class="mc-more"><summary>${escHtml(L.showAll(f.rdeps.length))}</summary>${spans}</details></div>`
      : `<div class="mc-list">${head}: ${spans}</div>`);
  } else {
    parts.push(L.usersNone);
  }
  if (f.deps.length || f.rdeps.length) parts.push(`<div class="mc-tree" data-mc-tree data-path="${escHtml(f.path)}"></div>`);
  return parts.join('\n\n');
}

function contentsBlock(f, M, lang) {
  const L = S[lang];
  const c = f.parsed.counts;
  const facts = [[L.qed, c.qed], [L.defined, c.defined], [L.admitted, c.admitted], [L.lines, f.parsed.lines]]
    .map(([k, v]) => `<span>${escHtml(k)}: <b>${L.num(v)}</b></span>`).join('');
  const parts = [`<div class="mc-facts">${facts}</div>`];
  if (f.parsed.axioms.length) {
    parts.push(`<p>${escHtml(L.axioms)}: ${f.parsed.axioms.map((a) => `<a class="mc-line" data-ln="${a.line}" href="#L${a.line}"><code>${escHtml(a.name)}</code></a>`).join(' · ')}</p>`);
  }
  if (f.parsed.premises) parts.push(`<p>${escHtml(L.premises)}: ${f.parsed.premises}</p>`);
  const decls = f.parsed.decls;
  if (decls.length) {
    const keys = new Set((f.show && f.card && f.card.fm.key) || []);
    const items = decls.map((d) => `<li><span class="mc-kind">${escHtml(d.kind)}</span> <a class="mc-line" data-ln="${d.line}" href="#L${d.line}">${escHtml(d.name)}</a><span class="mc-ln">${d.line}</span>${keys.has(d.name) ? ' <span class="mc-star" title="key">★</span>' : ''}</li>`).join('');
    parts.push(`<details class="mc-decls"><summary>${escHtml(L.decls(decls.length))}</summary><ol>${items}</ol></details>`);
  } else {
    parts.push(L.noDecls);
  }
  return parts.join('\n\n');
}

// Аудит карточки: датчик и, если аудит был, его дата, модель (или группа моделей) и версия файла.
function auditBlock(f, M, lang) {
  const L = S[lang];
  const vs = visibleState(f, M);
  const a = f.card && f.card.fm.audit;
  const rows = [];
  if (DOT[vs] === 'ok' && a) {
    rows.push([L.fDate, L.date(a.date)]);
    rows.push([L.fModel(a.models.length), a.models.join(' · ')]);
    if (vs === 'current') rows.push([L.fVersion, L.verCurrent(f.auditVersion)]);
    else if (vs === 'stale') rows.push([L.fVersion, L.verStale(f.auditVersion, f.version - f.auditVersion)]);
  }
  return `<div class="mc-audit"><p class="mc-audit-st">${dot(f, M, lang)}<b>${escHtml(L.stateTitle[vs])}</b></p>`
    + (rows.length ? `<dl>${rows.map(([k, v]) => `<dt>${escHtml(k)}</dt><dd>${escHtml(v)}</dd>`).join('')}</dl>` : '')
    + '</div>';
}

function statusBlock(f, M, lang) {
  const L = S[lang];
  const parts = [auditBlock(f, M, lang)];
  if (f.last) parts.push(L.version(f.version, M.cfg.ref, L.date(f.last.date), f.last.commit.slice(0, 7), ghCommit(M, f.last.commit)));
  if (f.history.length) {
    const items = f.history.slice(0, M.cfg.historyLimit).map((h, idx) => `<li value="${f.history.length - idx}"><time datetime="${escHtml(h.date.slice(0, 10))}">${escHtml(L.date(h.date))}</time> · <a class="external" href="${escHtml(ghCommit(M, h.commit))}"><code>${escHtml(h.commit.slice(0, 7))}</code></a> · ${escHtml(h.subject.length > 160 ? h.subject.slice(0, 160) + '…' : h.subject)}</li>`).join('');
    parts.push(`<details class="mc-hist"><summary>${escHtml(L.hist(f.history.length))}</summary><ol reversed>${items}</ol></details>`);
  }
  if (f.card && f.card.hist && f.card.hist.length) parts.push(L.cardHist(f.card.hist.length, L.date(f.card.hist[0].date)));
  return parts.join('\n\n');
}

function codeBlock(f, M, lang) {
  const L = S[lang];
  const last = f.last || {};
  // у карточки, проверенной по более ранней версии, — коммит той версии (кнопка «Показать проверенную версию»)
  const audit = f.state === 'stale' && f.auditCommit ? ` data-audit-commit="${escHtml(f.auditCommit)}" data-audit-ver="${f.auditVersion}"` : '';
  const viewer = `<div class="mc-code" data-mc-code data-repo="${escHtml(M.cfg.repo)}" data-ref="${escHtml(M.cfg.ref)}" data-path="${escHtml(f.path)}" data-blob="${escHtml(f.blob)}" data-commit="${escHtml(last.commit || '')}" data-ver="${f.version}"${audit}>`
    + `<p class="mc-load">${escHtml(L.codeFallback)} <a class="external" href="${escHtml(ghBlob(M, f.path))}">${escHtml(L.openGh)}</a></p></div>`;
  // Раздел «Код» свёрнут: строка «Показать код · N строк»; код грузится с GitHub, когда раздел открывают
  // (скрипт открывает его и сам — по пункту «Код» в строке навигации, по ссылке на строку файла, по адресу #L…)
  return `<details class="mc-codefold" data-mc-codefold><summary><span class="mc-cf-show">${escHtml(L.codeShow)}</span>`
    + `<span class="mc-cf-hide">${escHtml(L.codeHide)}</span><span class="mc-cf-n">${escHtml(L.codeLines(f.parsed.lines))}</span></summary>`
    + `${viewer}</details>`;
}

// ── таблица файлов (папка, направление) ──────────────────────────────────────
// scope — узел направления: под именем файла — папка и его метки внутри этого узла (кроме самого узла).
function fileTable(list, M, lang, scope) {
  const L = S[lang];
  const inScope = scope ? new Set(subtree(scope).map((n) => n.tag.toLowerCase())) : null;
  const rows = list.map((f) => {
    let extra = '';
    if (scope) {
      const sub = dirTags(f).filter((t) => inScope.has(t.toLowerCase()) && t.toLowerCase() !== scope.tag.toLowerCase());
      extra = `<span class="mc-dir">${escHtml(f.dir)}</span>` + (sub.length ? `<span class="mc-subtags">${sub.map((t) => `<span class="mc-tag">${escHtml(t)}</span>`).join(' ')}</span>` : '');
    }
    return `| ${wikiCell(cardTarget(f.path), f.name)}${extra} | ${aboutCell(f, lang)} | ${f.parsed.counts.qed} | ${uqCell(f, lang)} | ${dot(f, M, lang)} |`;
  });
  return [`| ${L.cols.join(' | ')} |`, '|---|---|---:|:---:|:---:|', ...rows].join('\n');
}
// withUq — у таблиц папок и направлений есть столбец «★» (на главной базы, у поиска, его нет)
function legend(M, lang, withUq = true) {
  const g = S[lang].legend;
  return `<p class="mc-hint mc-legend"><span class="mc-dot mc-dot-ok"></span> ${escHtml(g.ok)} · <span class="mc-dot mc-dot-no"></span> ${escHtml(g.no)}. <em>${escHtml(g.italic)}</em> ${escHtml(g.tail)}`
    + `${withUq ? ` ${escHtml(S[lang].legendUq)}` : ''}</p>`;
}

function folderPage(dir, M, lang) {
  const L = S[lang];
  const files = M.files.filter((f) => f.dir === dir.path);
  const all = M.files.filter((f) => f.dir === dir.path || f.dir.startsWith(dir.path + '/'));
  const qed = all.reduce((s, f) => s + f.parsed.counts.qed, 0);
  const out = [];
  out.push(frontmatter({
    title: dir.path.split('/').pop(),
    description: L.descFolder(dir.path, all.length),
    // Страница папки видна в поиске и проводнике, если в папке есть видимые карточки (или listFolders). Скрытой
    // при видимом содержимом её быть не может: плагин folder-page заменил бы её своим автоматическим списком.
    unlisted: M.cfg.listFolders || all.some((f) => f.listed) ? undefined : true,
    translationOf: lang === 'en' ? `${folderTarget(dir.path)}.md` : undefined,
    generatedBy: 'math-cards',
  }));
  out.push(assetsHead(M));
  out.push(`<div class="mc-head"><div class="mc-meta"><span>${escHtml(L.inRepo)} <code>${escHtml(dir.path)}</code></span>`
    + `${htmlLink(`${BASE}/`, L.home)}<a class="external" href="${escHtml(ghTree(M, dir.path))}">GitHub</a></div>`
    + `<p>${escHtml(L.folderStats(L.num(all.length), L.num(all.filter(audited).length), L.num(qed)))}</p></div>`);
  const subs = M.dirs.filter((d) => d.parent === dir.path);
  if (subs.length) {
    out.push(`## ${L.subfolders}`);
    out.push(subs.map((d) => {
      const n = M.files.filter((f) => f.dir === d.path || f.dir.startsWith(d.path + '/')).length;
      return `- ${wiki(folderTarget(d.path), d.path.split('/').pop())} — ${L.num(n)} ${L.files(n)}`;
    }).join('\n'));
  }
  if (files.length) {
    out.push(`## ${L.filesHere}`);
    out.push(legend(M, lang));
    out.push(fileTable(files, M, lang));
  }
  return out.join('\n\n') + '\n';
}

// ── направления: дерево любой глубины ────────────────────────────────────────
// Метки файла в дереве направлений: метки видимой карточки и метки тем, к которым файл относит том «Математика»
// (f.tomeTags — на файл ссылаются разделы тома, взятые в тему; решение 15-А от 08.12.2026).
function dirTags(f) { return [...new Set([...(f.show ? f.tags : []), ...(f.tomeTags || [])])]; }
// Файлы узла — файлы с меткой самого узла или любого узла его поддерева.
function nodeFiles(node, M) {
  const tags = new Set(subtree(node).map((n) => n.tag.toLowerCase()));
  return M.files.filter((f) => dirTags(f).some((t) => tags.has(t.toLowerCase())));
}
// Ряд вкладок: «Все» (страница owner) и дети owner; active — узел текущей страницы.
function tabRow(owner, active, M, lang) {
  const L = S[lang];
  const count = (n) => `<span class="mc-tab-n">${L.num(nodeFiles(n, M).length)}</span>`;
  const tab = (n, label) => (n === active
    ? `<span class="mc-tab mc-tab-on" aria-current="page">${escHtml(label)} ${count(n)}</span>`
    : `<a class="mc-tab" href="${escHtml(nodeHref(n))}"><span>${escHtml(label)}</span> ${count(n)}</a>`);
  const first = tab(owner, owner === active ? L.all : `${L.all}: ${owner.title[lang] || owner.tag}`);
  return `<nav class="mc-tabs" aria-label="${escHtml(L.tabsAria)}">${first}${owner.sub.map((c) => tab(c, c.title[lang] || c.tag)).join('')}</nav>`;
}

function directionPage(node, M, lang) {
  const L = S[lang];
  const title = node.title[lang] || node.tag;
  const chain = ancestry(node);
  const files = nodeFiles(node, M);
  const out = [];
  out.push(frontmatter({
    title,
    description: L.descDir(chain.map((n) => n.title[lang] || n.tag).join(' › ')),
    translationOf: lang === 'en' ? `${nodeTarget(node)}.md` : undefined,
    generatedBy: 'math-cards',
  }));
  out.push(assetsHead(M));
  const crumbs = `<nav class="mc-crumbs"><span>${escHtml(L.directionsOf)}:</span> ${[htmlLink(`${BASE}/math/`, L.mathTitle),
    ...chain.map((n) => (n === node ? `<span>${escHtml(title)}</span>` : htmlLink(nodeHref(n), n.title[lang] || n.tag)))].join('<span class="mc-sep">›</span>')}</nav>`;
  out.push(`<div class="mc-head">${crumbs}<div class="mc-meta"><span class="mc-tag">${escHtml(node.tag)}</span><span>${escHtml(L.direction)}</span>${htmlLink(`${BASE}/`, L.home)}</div>`
    + `<p>${escHtml(L.dirStats(L.num(files.length), L.num(files.filter(audited).length)))}</p></div>`);
  // вкладки: ряд родителя (узел среди соседей), ниже — ряд детей узла
  const rows = [];
  if (node.parent) rows.push(tabRow(node.parent, node, M, lang));
  if (node.sub.length) rows.push(tabRow(node, node, M, lang));
  if (rows.length) out.push(`<div class="mc-tabbar">${rows.join('')}</div>`);
  if (node.about[lang]) out.push(node.about[lang]);
  out.push(`## ${L.filesH}`);
  if (files.length) out.push(legend(M, lang), fileTable(files, M, lang, node));
  else out.push(`<p class="mc-wait">${escHtml(L.noFiles)}</p>`);
  return out.join('\n\n') + '\n';
}

// ── разделы сайта в базе: /db/math/ (корень направлений) и /db/logic/… (срез по законам, laws.cjs) ─────────
function mathRootPage(M, lang) {
  const L = S[lang];
  const set = new Set();
  for (const n of M.tax.directions) for (const f of nodeFiles(n, M)) set.add(f);
  const all = [...set];
  const out = [];
  out.push(frontmatter({
    title: L.mathTitle,
    description: L.descMath,
    translationOf: lang === 'en' ? `${BASE}/math/index.md` : undefined,
    generatedBy: 'math-cards',
  }));
  out.push(assetsHead(M));
  out.push(`<div class="mc-head"><div class="mc-meta"><span>${escHtml(L.sectionOf)}</span>${htmlLink(`${BASE}/`, L.home)}</div>`
    + `<p>${escHtml(L.dirStats(L.num(all.length), L.num(all.filter(audited).length)))}</p></div>`);
  out.push(`**${L.sectionPage}:** ${wiki('math/index', L.mathTitle)}`);
  out.push(L.mathIntro);
  out.push(M.tax.directions.length ? treeList(M.tax.directions, M, lang, 0) : `<p class="mc-wait">${escHtml(L.noDirections)}</p>`);
  return out.join('\n\n') + '\n';
}

// Страница среза: файлы узла по степени связи (ядро, опора, приложение); у корня — ещё файлы без разметки.
function lawPage(node, slice, M, lang) {
  const L = S[lang];
  const title = node.title[lang] || node.section;
  const root = slice.root || node;
  const out = [];
  out.push(frontmatter({
    title,
    description: L.descLaw(node === root ? title : `${root.title[lang] || root.section} › ${title}`),
    translationOf: lang === 'en' ? `${nodeTarget(node)}.md` : undefined,
    generatedBy: 'math-cards',
  }));
  out.push(assetsHead(M));
  const crumbs = node === root ? ''
    : `<nav class="mc-crumbs"><span>${escHtml(L.directionsOf)}:</span> ${htmlLink(nodeHref(root), root.title[lang] || root.section)}<span class="mc-sep">›</span><span>${escHtml(title)}</span></nav>`;
  out.push(`<div class="mc-head">${crumbs}<div class="mc-meta"><span>${escHtml(L.lawSlice)}</span>${htmlLink(`${BASE}/`, L.home)}</div>`
    + `<p>${escHtml(L.dirStats(L.num(node.all.length), L.num(node.all.filter(audited).length)))}</p></div>`);
  const tab = (n) => {
    const label = n.title[lang] || n.section;
    const count = `<span class="mc-tab-n">${L.num(n.all.length)}</span>`;
    return n === node ? `<span class="mc-tab mc-tab-on" aria-current="page">${escHtml(label)} ${count}</span>`
      : `<a class="mc-tab" href="${escHtml(nodeHref(n))}"><span>${escHtml(label)}</span> ${count}</a>`;
  };
  out.push(`<div class="mc-tabbar"><nav class="mc-tabs" aria-label="${escHtml(L.tabsAria)}">${slice.nodes.map(tab).join('')}</nav></div>`);
  const page = lang === 'en' ? node.page_en : node.page;
  if (page) out.push(`**${L.sectionPage}:** ${wiki(`${slice.branch}/${page.replace(/\.md$/, '')}`, title)}`);
  if (node.groups.some((g) => g.grade)) out.push(L.gradesLead);
  if (node.all.length) out.push(legend(M, lang));
  for (const g of node.groups) out.push(`## ${L.grades[g.grade] || L.grades['']}`, fileTable(g.files, M, lang));
  if (!node.all.length) out.push(`<p class="mc-wait">${escHtml(L.noFiles)}</p>`);
  if (node === root && slice.unmarked.length) {
    out.push(`## ${L.unmarkedH}`, L.unmarkedLead(slice.unmarkedDir, slice.snapshot), fileTable(slice.unmarked, M, lang));
  }
  out.push(`<p class="mc-hint">${escHtml(L.lawSource(slice.snapshot))}</p>`);
  return out.join('\n\n') + '\n';
}

// ── реестр результатов /math/results (слово автора 28-А от 08.12.2026) ──────
// Записи витрины с show="registry", по темам. У записи — заголовок с якорем h<номер> (один и тот же в обоих языках:
// на него ведут плашки «H12 ★» карточек), фраза, часть тома, файлы формализации со звёздами и папки опоры.
// Английский текст — блок «Selected Results» английского хаба (uniqueness.cjs loadResults).
function resultsPage(R, M, lang) {
  const L = S[lang];
  const byPath = new Map(M.files.map((f) => [f.path, f]));
  const out = [];
  out.push(frontmatter({
    title: L.resTitle,
    description: L.resDesc,
    translationOf: lang === 'en' ? `${U.RESULTS}.md` : undefined,
    generatedBy: 'math-cards',
  }));
  out.push(assetsHead(M));
  out.push(L.resIntro);
  out.push(uqScale(lang));
  out.push(TOC.PLACE);
  for (const t of R.themes) {
    out.push(`## ${escMd(lang === 'en' && t.en ? t.en : t.ru)}`);
    for (const e of t.entries) {
      const en = lang === 'en' ? e.en : null;
      out.push(`<h3 class="mc-res-h" id="${escHtml(e.anchor)}"><span class="mc-res-n">H${e.num}</span> ${escHtml(en ? en.head : e.head)}</h3>`);
      if (lang === 'en' && !en) out.push(`<p class="mc-wait">${escHtml(L.resNotTranslated)}</p>`);
      const rest = en ? en.rest : (lang === 'en' ? '' : e.rest);
      if (rest) out.push(rest);
      const part = en ? en.part : (lang === 'en' ? '' : e.part);
      if (part) out.push(`**${L.resPart}:** ${part}`);
      const files = e.files.map((p) => byPath.get(p)).filter(Boolean).map((f) => `${wiki(cardTarget(f.path), f.name)} ${uqCell(f, lang)}`);
      if (files.length) out.push(`**${L.resFiles}:** ${files.join(' · ')}`);
      if (e.dirs.length) out.push(`**${L.resDirs}:** ${e.dirs.map((d) => htmlLink(`${BASE}/${d}/`, d)).join(' · ')}`);
    }
  }
  out.push(scriptTail(M));
  return TOC.fill(out.join('\n\n') + '\n', lang);
}

// ── главная базы ─────────────────────────────────────────────────────────────
function treeList(nodes, M, lang, depth) {
  const L = S[lang];
  return nodes.map((n) => {
    const count = nodeFiles(n, M).length;
    const line = `${'  '.repeat(depth)}- ${wiki(nodeTarget(n), n.title[lang] || n.tag)} (${L.num(count)} ${L.files(count)})`;
    return n.sub.length ? `${line}\n${treeList(n.sub, M, lang, depth + 1)}` : line;
  }).join('\n');
}

function homeBlocks(M, lang) {
  const L = S[lang];
  const qed = M.files.reduce((s, f) => s + f.parsed.counts.qed, 0);
  const stats = L.homeStats(L.num(M.files.length), M.cfg.ref, M.commit.hash.slice(0, 7), L.num(M.files.filter(audited).length), L.num(qed));
  const blocks = [`### ${wiki(`${BASE}/math/index`, L.mathTitle)}`,
    M.tax.directions.length ? treeList(M.tax.directions, M, lang, 0) : `<p class="mc-wait">${escHtml(L.noDirections)}</p>`];
  if (M.slice) {
    const sl = M.slice;
    const line = (n) => `- ${wiki(nodeTarget(n), n.title[lang] || n.section)} (${L.num(n.all.length)} ${L.files(n.all.length)})`;
    blocks.push(`### ${wiki(nodeTarget(sl.root || { branch: sl.branch, slug: '' }), L.logicTitle)}`,
      sl.nodes.map(line).join('\n') + (sl.unmarked.length
        ? `\n- ${wiki(`${nodeTarget(sl.root || { branch: sl.branch, slug: '' })}#${L.unmarkedH}`, L.unmarkedH)} (${L.num(sl.unmarked.length)} ${L.files(sl.unmarked.length)})` : ''));
  }
  const dirs = blocks.join('\n\n');
  const top = M.dirs.filter((d) => d.depth <= 2);
  const folders = [`| ${L.folderCol.join(' | ')} |`, '|---|---:|---:|---:|', ...top.map((d) => {
    const all = M.files.filter((f) => f.dir === d.path || (d.path !== 'src' && f.dir.startsWith(d.path + '/')));
    const label = d.path === 'src' ? `${d.path} (${lang === 'en' ? 'root' : 'корень'})` : d.path;
    return `| ${htmlLink(`${BASE}/${d.path}/`, label)} | ${L.num(all.length)} | ${L.num(all.reduce((s, f) => s + f.parsed.counts.qed, 0))} | ${L.num(all.filter(audited).length)} |`;
  })].join('\n');
  const search = `<div class="mc-index" data-mc-index><p class="mc-hint">${escHtml(L.searchFallback)}</p></div>`;
  return { stats, directions: dirs, folders, search, legend: legend(M, lang, false) };
}

function homePage(M, lang, source) {
  const L = S[lang];
  const blocks = homeBlocks(M, lang);
  const fm = { title: (source && source.fm.title) || L.home, description: (source && source.fm.description) || L.home,
    translationOf: lang === 'en' ? `${BASE}/index.md` : undefined, generatedBy: 'math-cards' };
  let body = source ? source.body : `{{stats}}\n\n## ${L.directions}\n\n{{directions}}\n\n## ${L.foldersH}\n\n{{folders}}\n\n## ${L.searchH}\n\n{{search}}\n\n{{legend}}\n`;
  body = body.replace(/\{\{(stats|directions|folders|search|legend)\}\}/g, (_, k) => blocks[k]);
  return [frontmatter(fm), assetsHead(M), body.trim(), scriptTail(M)].join('\n\n') + '\n';
}

module.exports = { BASE, S, plural, escHtml, escMd, cardPage, folderPage, directionPage, mathRootPage, lawPage, homePage, resultsPage,
  visibleState, dirTags, nodeTarget, assetsHead, scriptTail };
