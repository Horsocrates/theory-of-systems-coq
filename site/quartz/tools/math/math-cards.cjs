#!/usr/bin/env node
// math-cards.cjs — база формализации сайта (/db/, общая для разделов): карточка на каждый файл сборки.
//
// Код, история версий и связи берутся из git репозитория формализации: ветка из site/math/config.json
// (по умолчанию main; локально — origin/main на момент последнего fetch). Карточки, направления и главная —
// из папки site/math/ его рабочей копии, срез «Логики» — из site/logic/taxonomy.yaml (laws.cjs). Страницы пишутся
// в content/db и content-en/db этой копии Quartz (адреса /db/…, слово автора 36-А от 09.12.2026): карточки — /db/src/…,
// папки кода — /db/<папка>/, направления — /db/math/<slug>, срез по законам Логики — /db/logic/<slug>; меню раздела —
// content/db/menu.json; служебные файлы (стили, скрипт, реестр) — в content/db/assets. Прозу разделов команда не трогает.
// Файлы направлений — по меткам карточек и по тому «Математика» этой копии Quartz: на файл ссылаются места подтем
// (site/math/taxonomy.yaml, ведомость docs/database/tom-links.json из HEAD репозитория; подробно — tome.cjs, README).
//
//   node tools/math/math-cards.cjs build    [--preview] [--dry] [--ref <ветка>] [--repo <путь>] [--cards <папка>] [--out <копия Quartz>]
//   node tools/math/math-cards.cjs check    [--ref <ветка>] [--repo <путь>] [--cards <папка>]
//   node tools/math/math-cards.cjs status   [--ref <ветка>] [--repo <путь>] [--cards <папка>]
//   node tools/math/math-cards.cjs new      <файл.v> [--repo <путь>] [--cards <папка>]
//   node tools/math/math-cards.cjs stamp    <файл.v> --model <модель> [--model <ещё модель> …] [--worktree | --at <ветка>] [--date ГГГГ-ММ-ДД] [--repo <путь>] [--cards <папка>]
//   node tools/math/math-cards.cjs release-check [--ref <ветка>] [--repo <путь>] [--out <копия Quartz>]
//   node tools/math/math-cards.cjs uniqueness    [--ref <ветка>] [--repo <путь>]   сверка оценок: база, HIGHLIGHTS, реестр
//
// build без --preview выводит описание только у карточек со status: audited, проверенных по версии файла,
// которая есть в истории ветки. С --preview видны и черновики, и карточки, проверенные по версии, которой
// в ветке ещё нет (с пометкой «Предпросмотр»); такую сборку не выкладывать — release-check её не пропустит.
// release-check: страницы на диске совпадают с тем, что дала бы build без --preview (иначе код выхода 1).
// Уникальность файла — из аналитической базы (docs/database из HEAD), реестр результатов /math/results — из витрины
// tools/highlights-vitrina.md этой копии Quartz (uniqueness.cjs; слово автора 24–28 от 08.12.2026).
// Репозиторий формализации команды только читают; new и stamp пишут одну карточку в site/math/cards,
// uniqueness — список сверки site/math/uniqueness-check.md.
'use strict';
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const YAML = require('yaml');
const coq = require('./coq.cjs');
const repo = require('./repo.cjs');
const cards = require('./cards.cjs');
const render = require('./render.cjs');
const tome = require('./tome.cjs');
const U = require('./uniqueness.cjs');
const B = require('./branches.cjs');
const laws = require('./laws.cjs');

const QUARTZ = path.resolve(__dirname, '..', '..');
const DEFAULT_REPO = path.resolve(QUARTZ, '..', 'OneDrive', 'Desktop', 'theory-of-systems-coq');
const CLIENT = path.join(__dirname, 'client');
const AREAS = { ru: `content/${render.BASE}`, en: `content-en/${render.BASE}` };
const ASSETS = `content/${render.BASE}/assets`;
const ASSET_FILES = ['math-cards.css', 'math-cards.js', 'registry.json', 'names.json'];
const MARK_RE = /^generatedBy:\s*"?math-cards"?\s*$/m;
// состояние в реестре: 0 — аудита не было (красный датчик), 1 — аудит проведён, 2 — проведён по прежней версии файла
const STATE_NUM = { none: 0, draft: 0, pending: 1, current: 1, stale: 2 };

const DEFAULT_CONFIG = {
  repo: 'Horsocrates/theory-of-systems-coq',
  ref: 'main',
  remote: 'origin',
  coqProject: '_CoqProject',
  cards: 'site/math/cards',
  taxonomy: 'site/math/taxonomy.yaml',
  template: 'site/math/template.md',
  home: { ru: 'site/math/home.ru.md', en: 'site/math/home.en.md' },
  historyLimit: 50,
  listUnaudited: false,
  listFolders: false,
};

// ── мелочи ───────────────────────────────────────────────────────────────────
class Fail extends Error {}
function fail(msg) { throw new Fail(msg); }
const posix = (p) => p.split(path.sep).join('/');
const cmpPath = (a, b) => a.localeCompare(b, 'en', { sensitivity: 'base', numeric: true });
const sha = (s) => crypto.createHash('sha1').update(s).digest('hex').slice(0, 10);
function today() {
  const d = new Date();
  return `${d.getFullYear()}-${String(d.getMonth() + 1).padStart(2, '0')}-${String(d.getDate()).padStart(2, '0')}`;
}
function parseArgs(argv) {
  const VALUE = new Set(['repo', 'ref', 'cards', 'out', 'at', 'date', 'model', 'models']);
  const MULTI = new Set(['model', 'models']); // повторяются: --model A --model B (или «A, B»)
  const out = { _: [] };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (!a.startsWith('--')) { out._.push(a); continue; }
    let [k, v] = a.slice(2).split(/=(.*)/s);
    if (v === undefined && VALUE.has(k)) { if (argv[i + 1] === undefined) fail(`--${k}: нужно значение`); v = argv[++i]; }
    if (v === undefined) out[k] = true;
    else if (MULTI.has(k)) (out.model = out.model || []).push(v);
    else out[k] = v;
  }
  return out;
}
function gitQuiet(repoPath, args) {
  try { return repo.git(repoPath, args, { stdio: ['ignore', 'pipe', 'ignore'] }).trim(); } catch (e) { return null; }
}
function repoPathOf(opts) {
  const p = path.resolve(opts.repo || process.env.TOS_REPO || DEFAULT_REPO);
  if (!fs.existsSync(path.join(p, '.git'))) fail(`Репозиторий формализации не найден: ${p} (укажите --repo или TOS_REPO).`);
  return p;
}
function loadConfig(repoPath) {
  const p = path.join(repoPath, 'site', 'math', 'config.json');
  const cfg = fs.existsSync(p) ? { ...DEFAULT_CONFIG, ...JSON.parse(fs.readFileSync(p, 'utf8')) } : { ...DEFAULT_CONFIG };
  cfg.home = { ...DEFAULT_CONFIG.home, ...(cfg.home || {}) };
  return cfg;
}
function resolveRef(repoPath, cfg, ref) {
  for (const cand of [`${cfg.remote}/${ref}`, ref]) {
    const hash = gitQuiet(repoPath, ['rev-parse', '--verify', '-q', `${cand}^{commit}`]);
    if (hash) return { local: cand, hash };
  }
  return fail(`Ветка «${ref}» не найдена в ${repoPath} (ни ${cfg.remote}/${ref}, ни ${ref}).`);
}
function normFile(arg) {
  if (!arg) fail('Укажите файл формализации, например src/foundation/Distinction.v');
  const f = arg.replace(/\\/g, '/').replace(/^\.\//, '').replace(/\.md$/, '');
  if (!f.endsWith('.v')) fail(`${arg}: ожидается файл .v`);
  return f;
}

// ── модель: файлы сборки, связи, версии, карточки ────────────────────────────
function loadModel(opts) {
  const repoPath = repoPathOf(opts);
  const cfg = loadConfig(repoPath);
  if (opts.ref) cfg.ref = opts.ref;
  const { local, hash } = resolveRef(repoPath, cfg, cfg.ref);
  const commit = repo.commitInfo(repoPath, hash);
  const warnings = [];

  const proj = repo.coqProject(repoPath, hash, cfg.coqProject);
  const blobs = repo.blobsAt(repoPath, hash);
  const paths = proj.files.filter((p) => {
    if (blobs.has(p)) return true;
    warnings.push(`${cfg.coqProject}: ${p} — файла нет в ветке, пропущен`);
    return false;
  }).sort(cmpPath);
  const content = repo.catBlobs(repoPath, paths.map((p) => blobs.get(p)));
  const hist = repo.fileHistory(repoPath, hash);
  const files = paths.map((p) => {
    const blob = blobs.get(p);
    const name = path.posix.basename(p);
    const history = hist.get(p) || [];
    if (history.length && history[0].blob !== blob) warnings.push(`${p}: последняя запись истории (${history[0].commit.slice(0, 7)}) не совпадает с версией в ветке`);
    return {
      path: p, name, dir: path.posix.dirname(p), blob,
      parsed: coq.parse(content.get(blob).toString('utf8'), name),
      history, last: history[0] || null, version: history.length,
      deps: [], rdeps: [], ext: [], unresolved: [],
    };
  });
  const index = new Map(files.map((f, i) => [f.path, i]));

  // связи
  const resolve = coq.makeResolver(proj.roots, files.map((f) => ({ path: f.path })));
  files.forEach((f, i) => {
    const deps = new Set();
    const ext = new Set();
    const unres = new Set();
    for (const imp of f.parsed.imports) {
      const r = resolve(imp);
      if (!r.internal) { ext.add(r.name); continue; }
      if (r.index === null) { unres.add(`${r.root}.${r.mod}`); continue; }
      if (r.ambiguous) warnings.push(`${f.path}: импорт ${r.mod} подходит к нескольким файлам, взят ${files[r.index].path}`);
      if (r.index !== i) deps.add(r.index);
    }
    f.deps = [...deps].sort((a, b) => cmpPath(files[a].path, files[b].path));
    f.ext = [...ext].sort(cmpPath);
    f.unresolved = [...unres].sort(cmpPath);
  });
  files.forEach((f, i) => { for (const d of f.deps) files[d].rdeps.push(i); });

  // папки: каждая папка с файлами сборки и все её родители; сначала корни в порядке _CoqProject
  const rootDirs = [...proj.roots.values()];
  const rank = (d) => { const k = rootDirs.findIndex((r) => d === r || d.startsWith(r + '/')); return k < 0 ? rootDirs.length : k; };
  const dirSet = new Set();
  for (const f of files) for (let d = f.dir; d && d !== '.'; d = path.posix.dirname(d)) dirSet.add(d);
  const dirs = [...dirSet].sort((a, b) => rank(a) - rank(b) || cmpPath(a, b))
    .map((p) => ({ path: p, parent: p.includes('/') ? path.posix.dirname(p) : null, depth: p.split('/').length }));

  // направления: slug верхнего уровня не должен совпасть с папкой кода или служебной страницей
  const reserved = ['assets', 'index', ...dirs.filter((d) => d.depth === 1).map((d) => d.path)];
  const taxPath = path.join(repoPath, cfg.taxonomy);
  const tax = fs.existsSync(taxPath) ? cards.parseTaxonomy(fs.readFileSync(taxPath, 'utf8'), reserved) : { directions: [], byTag: new Map(), all: [], errors: [] };
  if (!fs.existsSync(taxPath)) warnings.push(`${cfg.taxonomy} не найден: направлений нет`);

  // карточки
  const cardsDir = opts.cards ? path.resolve(opts.cards) : path.join(repoPath, cfg.cards);
  const cardsRel = posix(path.relative(repoPath, cardsDir));
  const inRepo = cardsRel && !cardsRel.startsWith('..') && !path.isAbsolute(cardsRel);
  const cardHist = inRepo ? repo.pathHistory(repoPath, cardsRel, 'HEAD') : new Map();
  const cardMap = new Map();
  for (const abs of repo.walk(cardsDir)) {
    const rel = posix(path.relative(cardsDir, abs));
    if (!rel.endsWith('.v.md')) continue;
    const card = cards.parseCard(fs.readFileSync(abs, 'utf8'), rel.slice(0, -3));
    card.src = inRepo ? `${cardsRel}/${rel}` : abs;
    card.hist = cardHist.get(`${cardsRel}/${rel}`) || [];
    cardMap.set(card.file, card);
  }

  // состояние карточки
  const preview = !!opts.preview;
  for (const f of files) {
    const card = cardMap.get(f.path) || null;
    f.card = card;
    f.state = 'none';
    f.auditVersion = 0;
    if (card && card.fm.status === 'audited' && card.errors.length === 0) {
      const ab = card.fm.audit.blob;
      const k = f.history.findIndex((h) => h.blob === ab);
      if (ab === f.blob) { f.state = 'current'; f.auditVersion = f.version; }
      else if (k >= 0) { f.state = 'stale'; f.auditVersion = f.history.length - k; f.auditCommit = f.history[k].commit; }
      else f.state = 'pending';
    } else if (card && card.errors.length === 0) f.state = 'draft';
    else if (card) warnings.push(`${card.src}: карточка с ошибками не выводится (math-cards check)`);
    const published = f.state === 'current' || f.state === 'stale';
    f.show = published || (preview && (f.state === 'draft' || f.state === 'pending'));
    f.preview = f.show && !published;
    f.listed = published || !!cfg.listUnaudited;
    f.tags = [];
    if (card) {
      for (const t of card.fm.tags) {
        const node = tax.byTag.get(t.toLowerCase());
        if (node && !f.tags.includes(node.tag)) f.tags.push(node.tag);
      }
    }
    f.summaryRu = card ? card.fm.summary : '';
    f.summaryEn = card ? card.fm.summary_en : '';
  }
  for (const file of cardMap.keys()) if (!index.has(file)) warnings.push(`карточка ${file}: файла нет в сборке ветки ${cfg.ref}`);
  // Решение 15-А (08.12.2026): дерево раздела /math/ — направления базы. Кроме меток карточки файл получает метки
  // тем, к которым его относит том «Математика»: на файл ссылаются разделы тома, взятые в тему (taxonomy.yaml, items).
  const byVolume = tomeTagsOf(repoPath, paths, reserved, tax, warnings);
  for (const f of files) f.tomeTags = byVolume.get(f.path) || [];

  // уникальность (аналитическая база, HEAD) и избранные результаты (витрина) — слово автора 24–28 от 08.12.2026
  const db = U.loadDb(repoPath);
  for (const e of db.errors) warnings.push(`аналитическая база: ${e}`);
  let noUq = 0;
  for (const f of files) { f.uq = db.byPath.get(f.path) || null; if (!f.uq) noUq++; }
  if (noUq) warnings.push(`аналитическая база: у ${noUq} файлов сборки нет записи — оценки уникальности нет`);
  const results = U.loadResults(QUARTZ, files);
  warnings.push(...results.warnings);
  for (const f of files) f.results = results.byFile.get(f.path) || [];

  // срез «Логики» по законам (слово автора 38-А от 09.12.2026): состав — по таблице разметки, строки — по сборке
  const slice = laws.buildSlice(repoPath, files);
  if (slice) warnings.push(...slice.warnings);

  // главная
  const home = {};
  for (const lang of ['ru', 'en']) {
    const p = path.join(repoPath, cfg.home[lang]);
    home[lang] = fs.existsSync(p) ? cards.parseHome(fs.readFileSync(p, 'utf8')) : null;
  }

  const css = fs.readFileSync(path.join(CLIENT, 'math-cards.css'), 'utf8');
  const js = fs.readFileSync(path.join(CLIENT, 'math-cards.js'), 'utf8');
  return {
    repoPath, cfg, localRef: local, commit, files, index, dirs, tax, slice, cards: cardMap, home, preview, warnings,
    db, results, css, js, cssVersion: sha(css), jsVersion: sha(js),
  };
}

// Метки тем по тому (tome.cjs): файл → метки узлов дерева, чьи подтемы ссылаются на файл — точно из своих разделов
// или общим файлом главы, где тема домашняя. Тома нет рядом (content/math/Том Математика) — меток нет.
function tomeTagsOf(repoPath, paths, reserved, tax, warnings) {
  const out = new Map();
  if (!tax.all.length) return out;
  let A;
  try { A = tome.loadAll(repoPath, { files: paths, reserved }); } catch (e) {
    warnings.push(`том «Математика» не прочитан (${String(e.message).split('\n')[0]}): в направлениях — только файлы с метками карточек`);
    return out;
  }
  const bad = A.errors.filter((e) => !tax.errors.includes(e));
  if (bad.length) warnings.push(`места подтем в томе: ${bad.length} ошибок (подробно — node tools/math/topics.cjs check)`);
  if (A.citations.ledgerMissing) warnings.push(`${tome.LEDGER} нет в HEAD: файлы тем — только по упоминаниям в тексте тома`);
  for (const [file, tags] of tome.tomeTagsByFile(A.tree, A.cites)) {
    const list = tags.map((t) => tax.byTag.get(t.toLowerCase())).filter(Boolean).map((n) => n.tag);
    if (list.length) out.set(file, list);
  }
  return out;
}

// ── страницы ─────────────────────────────────────────────────────────────────
function registryJson(M) {
  const tags = {};
  const add = (n) => { tags[n.tag] = { parent: n.parent ? n.parent.tag : undefined, slug: n.slug, ru: n.title.ru, en: n.title.en }; n.sub.forEach(add); };
  M.tax.directions.forEach(add);
  // files[i] = [path, qed, state, version, tags, deps, headline, summaryRu, summaryEn, auditDate, auditModels]
  const files = M.files.map((f) => {
    const state = STATE_NUM[render.visibleState(f, M)];
    const a = state && f.card && f.card.fm.audit;
    const row = [f.path, f.parsed.counts.qed, state, f.version,
      render.dirTags(f), f.deps, f.parsed.headline, f.show ? f.summaryRu : '', f.show ? f.summaryEn : '',
      a ? a.date : '', a ? a.models.join(', ') : ''];
    while (row.length > 4 && (row[row.length - 1] === '' || (Array.isArray(row[row.length - 1]) && !row[row.length - 1].length))) row.pop();
    return row;
  });
  return JSON.stringify({ repo: M.cfg.repo, ref: M.cfg.ref, commit: M.commit.hash, date: M.commit.date, tags, files });
}

// Меню раздела /db/ (section-menu/1, site/math/MENU.md): главная базы, направления «Математики», срез «Логики», папки
// кода (верхние и их подпапки). Адреса базы — латиница: на проде и в DEV одни и те же.
function dbMenuJson(M) {
  const kit = B.menuKit(B.DEFAULT_SLUGS, M.warnings);
  const { ruUrl, enUrl, entry } = kit;
  const at = (rel, ru, en, items) => entry(ru, en, ruUrl(rel), enUrl(rel), items);
  const node = (n) => at(`${render.nodeTarget(n)}.md`, n.title.ru || n.tag, n.title.en || n.tag, n.sub.map(node));
  const groups = [
    { id: 'home', ...at(`${render.BASE}/index.md`, 'Главная базы', 'Database home') },
    { id: 'math', ...at(`${render.BASE}/math/index.md`, 'Математика', 'Mathematics', M.tax.directions.map(node)) },
  ];
  if (M.slice && M.slice.root) {
    const sl = M.slice;
    groups.push({ id: sl.branch, ...at(`${render.nodeTarget(sl.root)}.md`, sl.root.title.ru, sl.root.title.en,
      sl.nodes.filter((n) => n.slug).map((n) => at(`${render.nodeTarget(n)}.md`, n.title.ru, n.title.en))) });
  }
  const folder = (d) => at(`${render.BASE}/${d.path}/index.md`, d.path.split('/').pop(), d.path.split('/').pop(),
    d.depth < 2 ? M.dirs.filter((c) => c.parent === d.path).map(folder) : undefined);
  groups.push({ id: 'folders', ...entry('Папки кода', 'Code folders', null, null, M.dirs.filter((d) => d.depth === 1).map(folder)) });
  kit.finish();
  const data = B.menuData(kit, { section: B.DB, title: { ru: 'База формализации', en: 'Formalization database' }, hubRel: `${render.BASE}/index.md`,
    source: 'site/math (config.json, cards, taxonomy.yaml, home) + site/logic/taxonomy.yaml + _CoqProject (tools/math/math-cards.cjs build)', groups });
  return `${JSON.stringify(data, null, 2)}\n`;
}

function buildPages(M) {
  const pages = new Map();
  for (const lang of ['ru', 'en']) {
    const base = AREAS[lang];
    for (const f of M.files) pages.set(`${base}/${f.path}.md`, render.cardPage(f, M, lang));
    for (const d of M.dirs) pages.set(`${base}/${d.path}/index.md`, render.folderPage(d, M, lang));
    for (const n of M.tax.all) pages.set(`${base}/math/${n.slug}.md`, render.directionPage(n, M, lang));
    pages.set(`${base}/math/index.md`, render.mathRootPage(M, lang));
    if (M.slice) for (const n of M.slice.nodes) pages.set(`${lang === 'en' ? 'content-en' : 'content'}/${render.nodeTarget(n)}.md`, render.lawPage(n, M.slice, M, lang));
    pages.set(`${base}/index.md`, render.homePage(M, lang, M.home[lang]));
    // реестр результатов — страница раздела /math/results (28-А), вне базы
    if (M.results.entries.length) pages.set(`${lang === 'en' ? 'content-en' : 'content'}/${U.RESULTS}.md`, render.resultsPage(M.results, M, lang));
  }
  pages.set(`${AREAS.ru}/menu.json`, dbMenuJson(M));
  pages.set(`${ASSETS}/math-cards.css`, M.css);
  pages.set(`${ASSETS}/math-cards.js`, M.js);
  pages.set(`${ASSETS}/registry.json`, registryJson(M));
  // имена определений и утверждений для поиска на главной: строка через пробел, порядок — как в реестре
  pages.set(`${ASSETS}/names.json`, JSON.stringify(M.files.map((f) => f.parsed.decls.map((d) => d.name).join(' '))));
  return pages;
}

const isGenerated = (text) => {
  const m = text.match(/^---\r?\n([\s\S]*?)\r?\n---/);
  return !!m && MARK_RE.test(m[1]);
};

// Сравнение с диском: что писать, что удалить, что чужое (не трогаем).
function plan(outRoot, pages) {
  const write = [];
  const same = [];
  const foreign = [];
  const remove = [];
  for (const [rel, text] of pages) {
    const abs = path.join(outRoot, rel);
    if (!fs.existsSync(abs)) { write.push(rel); continue; }
    const old = fs.readFileSync(abs, 'utf8');
    if (old === text) { same.push(rel); continue; }
    if (rel.endsWith('.md') && !isGenerated(old)) { foreign.push(rel); continue; }
    write.push(rel);
  }
  // на Windows имена без учёта регистра: сравниваем в нижнем регистре
  const keys = new Set([...pages.keys()].map((k) => k.toLowerCase()));
  for (const area of Object.values(AREAS)) {
    for (const abs of repo.walk(path.join(outRoot, area))) {
      const rel = posix(path.relative(outRoot, abs));
      if (keys.has(rel.toLowerCase())) continue;
      const ours = rel.endsWith('.md') ? isGenerated(fs.readFileSync(abs, 'utf8'))
        : rel.startsWith(ASSETS + '/') && ASSET_FILES.includes(path.posix.basename(rel));
      (ours ? remove : foreign).push(rel);
    }
  }
  // реестр результатов вне папок базы: прежняя страница генератора, которой больше нет в сборке, удаляется
  for (const rel of ['content', 'content-en'].map((a) => `${a}/${U.RESULTS}.md`)) {
    const abs = path.join(outRoot, rel);
    if (!pages.has(rel) && fs.existsSync(abs) && isGenerated(fs.readFileSync(abs, 'utf8'))) remove.push(rel);
  }
  return { write, same, foreign, remove };
}

function removeEmptyDirs(dir) {
  if (!fs.existsSync(dir)) return;
  for (const e of fs.readdirSync(dir, { withFileTypes: true })) if (e.isDirectory()) removeEmptyDirs(path.join(dir, e.name));
  if (!fs.readdirSync(dir).length) fs.rmdirSync(dir);
}

function outRootOf(opts) {
  const out = path.resolve(opts.out || QUARTZ);
  if (!fs.existsSync(path.join(out, 'content'))) fail(`${out}: нет папки content — это не копия Quartz (укажите --out).`);
  return out;
}

function summary(M) {
  const by = { current: 0, stale: 0, pending: 0, draft: 0, none: 0 };
  for (const f of M.files) by[f.state]++;
  return by;
}

function printWarnings(M, limit = 30) {
  if (!M.warnings.length) return;
  console.log(`\nЗамечания (${M.warnings.length}):`);
  for (const w of M.warnings.slice(0, limit)) console.log(`  · ${w}`);
  if (M.warnings.length > limit) console.log(`  … и ещё ${M.warnings.length - limit}`);
}

function header(M) {
  const by = summary(M);
  console.log(`Ветка ${M.cfg.ref} (${M.localRef} = ${M.commit.hash.slice(0, 7)}, ${M.commit.date.slice(0, 10)}): файлов в сборке ${M.files.length}, папок ${M.dirs.length}, направлений ${M.tax.all.length} (корней ${M.tax.directions.length}).`);
  if (M.slice) console.log(`Срез «Логики» (таблица ${M.slice.source}, срез ${M.slice.snapshot || '?'}): страниц ${M.slice.nodes.length}, файлов ${new Set(M.slice.nodes.flatMap((n) => n.all)).size}, без разметки ${M.slice.unmarked.length}.`);
  console.log(`Карточки: проверено ${by.current} · менялся после аудита ${by.stale} · проверено по версии не из ветки ${by.pending} · черновики ${by.draft} · без карточки ${by.none}.`);
}

// ── команды ──────────────────────────────────────────────────────────────────
function cmdBuild(opts) {
  const t0 = Date.now();
  const M = loadModel(opts);
  const outRoot = outRootOf(opts);
  if (M.tax.errors.length) fail(`taxonomy.yaml:\n  ${M.tax.errors.join('\n  ')}`);
  const clash = M.dirs.filter((d) => d.depth === 1 && [...B.BRANCHES.map((b) => b.slug), 'assets', 'menu'].includes(d.path.toLowerCase()));
  if (clash.length) fail(`папка кода ${clash.map((d) => d.path).join(', ')} совпадает с адресом раздела в базе (/${B.DB}/<раздел>/)`);
  const pages = buildPages(M);
  const p = plan(outRoot, pages);
  header(M);
  if (M.preview) console.log('ПРЕДПРОСМОТР: видны черновики и карточки, проверенные по версии не из ветки. Не выкладывать.');
  let bytes = 0;
  for (const text of pages.values()) bytes += Buffer.byteLength(text);
  console.log(`Страниц и файлов: ${pages.size} (${(bytes / 1048576).toFixed(1)} МБ): записать ${p.write.length}, без изменений ${p.same.length}, удалить ${p.remove.length}.`);
  if (p.foreign.length) {
    console.log(`Чужие файлы в папках раздела (не тронуты, ${p.foreign.length}):`);
    for (const r of p.foreign.slice(0, 20)) console.log(`  ! ${r}`);
  }
  if (!opts.dry) {
    for (const rel of p.write) {
      const abs = path.join(outRoot, rel);
      fs.mkdirSync(path.dirname(abs), { recursive: true });
      fs.writeFileSync(abs, pages.get(rel));
    }
    for (const rel of p.remove) fs.unlinkSync(path.join(outRoot, rel));
    for (const area of Object.values(AREAS)) removeEmptyDirs(path.join(outRoot, area));
    console.log(`Готово за ${((Date.now() - t0) / 1000).toFixed(1)} с → ${outRoot}`);
  } else console.log('--dry: ничего не записано.');
  printWarnings(M);
  return p.foreign.length ? 1 : 0;
}

function cmdCheck(opts) {
  const M = loadModel(opts);
  header(M);
  let errors = 0;
  let warns = 0;
  for (const e of M.tax.errors) { console.log(`✗ taxonomy.yaml: ${e}`); errors++; }
  const list = [...M.cards.values()].sort((a, b) => cmpPath(a.file, b.file));
  // ссылки карточек на карточки сверяются со сборкой без учёта регистра — как адреса Quartz
  const known = new Set(M.files.map((f) => f.path.toLowerCase()));
  const roots = new Set(M.files.map((f) => f.path.split('/')[0].toLowerCase()));
  const has = (p) => known.has(p.toLowerCase());
  for (const card of list) {
    const i = M.index.get(card.file);
    const r = cards.validateCard(card, { entry: i === undefined ? undefined : M.files[i], tax: M.tax, ref: M.cfg.ref, has, roots });
    if (!r.errors.length && !r.warnings.length) continue;
    console.log(`\n${card.src}`);
    for (const e of r.errors) console.log(`  ✗ ${e}`);
    for (const w of r.warnings) console.log(`  · ${w}`);
    errors += r.errors.length;
    warns += r.warnings.length;
  }
  console.log(`\nКарточек: ${list.length}; ошибок: ${errors}; замечаний: ${warns}.`);
  return errors ? 1 : 0;
}

function cmdStatus(opts) {
  const M = loadModel(opts);
  header(M);
  const show = (title, list, fmt) => {
    if (!list.length) return;
    console.log(`\n${title} (${list.length}):`);
    for (const f of list.slice(0, 50)) console.log(`  ${fmt(f)}`);
    if (list.length > 50) console.log(`  … и ещё ${list.length - 50}`);
  };
  show('Менялся после аудита', M.files.filter((f) => f.state === 'stale'), (f) => `${f.path}: проверено по версии ${f.auditVersion}, сейчас ${f.version}`);
  show(`Проверено по версии, которой нет в ${M.cfg.ref}`, M.files.filter((f) => f.state === 'pending'), (f) => `${f.path}: ${f.card.fm.audit.blob.slice(0, 7)}`);
  show('Черновики', M.files.filter((f) => f.state === 'draft'), (f) => f.path);
  const top = new Map();
  for (const f of M.files) {
    const d = f.dir.split('/').slice(0, 2).join('/');
    const t = top.get(d) || { n: 0, a: 0 };
    t.n++;
    if (f.state === 'current' || f.state === 'stale') t.a++;
    top.set(d, t);
  }
  console.log('\nПокрытие по папкам (проверено / файлов):');
  for (const [d, t] of [...top].sort((a, b) => cmpPath(a[0], b[0]))) console.log(`  ${d.padEnd(34)} ${String(t.a).padStart(4)} / ${t.n}`);
  printWarnings(M, 10);
  return 0;
}

// Черновик раздела «Уникальность» для заготовки карточки (слово автора 27-А): оценка, утверждение и оговорка
// аналитической базы и записи HIGHLIGHTS, где упомянут файл, — материал аудита в комментарии, на сайт не выходит.
function uniquenessDraft(repoPath, file, parsed) {
  const clean = (s) => String(s || '').replace(/-->/g, '—>').replace(/<!--/g, '<!—').replace(/\s+/g, ' ').trim();
  const u = U.loadDb(repoPath).byPath.get(file);
  const lines = ['Черновик раздела «Уникальность» — материал аудита, не текст для сайта (стандарт: site/math/README.md, раздел 2).'];
  if (u) {
    lines.push(`Оценка аналитической базы (docs/database, HEAD): ${u.score} из 5, вид ${u.kind}.`);
    if (u.claim) lines.push(`Что ново (claim): ${clean(u.claim)}`);
    if (u.caveat) lines.push(`Оговорка (caveat): ${clean(u.caveat)}`);
    if (u.counterpart) lines.push(`Классический аналог: ${clean(u.counterpart)}`);
  } else lines.push('В аналитической базе записи об этом файле нет.');
  const H = U.loadHighlights(repoPath) || [];
  const ix = U.makeIndex([{ path: file, parsed }]);
  for (const e of H) {
    if (!U.resolveMentions(`${e.title}\n${e.text}`, ix, { decls: false, modules: true }).files.length) continue;
    lines.push(`HIGHLIGHTS H${e.num}${e.star ? ' ★' : ''} «${clean(e.title).slice(0, 120)}» — «Уровень»: ${e.levels.length ? clean(e.levels.join('; ')) : '—'}`
      + `${e.newTheorem ? ' (самооценка «новая теорема»; в базе такого вида нет — сверить)' : ''}.`);
  }
  lines.push('Раздел пишется для читателя заново: что в файле ново, что взято из классики. Оценку подтвердить или исправить в поле uniqueness.');
  const field = u ? `{score: ${u.score}, kind: ${u.kind}} — оценка аналитической базы; подтвердите или исправьте в поле uniqueness` : 'в аналитической базе записи нет';
  return { field, draft: lines.join('\n     ') };
}

function cmdNew(opts) {
  const repoPath = repoPathOf(opts);
  const cfg = loadConfig(repoPath);
  const file = normFile(opts._[1]);
  const cardAbs = path.join(opts.cards ? path.resolve(opts.cards) : path.join(repoPath, cfg.cards), file + '.md');
  if (fs.existsSync(cardAbs)) fail(`Карточка уже есть: ${posix(path.relative(repoPath, cardAbs))}`);
  const srcAbs = path.join(repoPath, file);
  if (!fs.existsSync(srcAbs)) fail(`Файла нет в рабочей копии: ${file}`);
  const inProject = fs.readFileSync(path.join(repoPath, cfg.coqProject), 'utf8').split(/\r?\n/).some((l) => l.trim() === file);
  const tplAbs = path.join(repoPath, cfg.template);
  if (!fs.existsSync(tplAbs)) fail(`Нет шаблона карточки: ${cfg.template}`);
  const parsed = coq.parse(fs.readFileSync(srcAbs, 'utf8'), path.posix.basename(file));
  const statements = parsed.decls.filter((d) => d.group === 'statement').map((d) => d.name);
  const uq = uniquenessDraft(repoPath, file, parsed);
  // замена функцией: в тексте бывают «$» (формулы), строковая замена прочла бы их как шаблон
  const text = fs.readFileSync(tplAbs, 'utf8').replace(/\r\n?/g, '\n')
    .replace(/\{\{file\}\}/g, () => file)
    .replace(/\{\{headline\}\}/g, () => parsed.headline.replace(/-->/g, '—>') || '—')
    .replace(/\{\{statements\}\}/g, () => (statements.length ? statements.slice(0, 60).join(', ') + (statements.length > 60 ? `, … (всего ${statements.length})` : '') : '—'))
    .replace(/\{\{uniqueness\}\}/g, () => uq.field)
    .replace(/\{\{uqDraft\}\}/g, () => uq.draft);
  fs.mkdirSync(path.dirname(cardAbs), { recursive: true });
  fs.writeFileSync(cardAbs, text);
  console.log(`Создана карточка ${posix(path.relative(repoPath, cardAbs))} (status: draft).`);
  if (!inProject) console.log(`Внимание: ${file} нет в ${cfg.coqProject} рабочей копии — на сайт карточка попадёт, когда файл войдёт в сборку ветки ${cfg.ref}.`);
  return 0;
}

function cmdStamp(opts) {
  const repoPath = repoPathOf(opts);
  const cfg = loadConfig(repoPath);
  const file = normFile(opts._[1]);
  const models = cards.toNames((opts.model || []).join(', '), '--model', []);
  if (!models.length) fail('Укажите модель или группу моделей, проводивших аудит: --model "<модель>" [--model "<ещё модель>"]');
  const date = opts.date || today();
  if (!cards.DATE_RE.test(date)) fail(`--date: ${date} — нужна дата ГГГГ-ММ-ДД`);
  const cardAbs = path.join(opts.cards ? path.resolve(opts.cards) : path.join(repoPath, cfg.cards), file + '.md');
  if (!fs.existsSync(cardAbs)) fail(`Карточки нет: сначала math-cards new ${file}`);
  let blob;
  let source;
  if (opts.worktree) {
    if (!fs.existsSync(path.join(repoPath, file))) fail(`Файла нет в рабочей копии: ${file}`);
    blob = repo.hashObject(repoPath, file);
    source = 'рабочая копия';
  } else {
    const at = opts.at && opts.at !== true ? opts.at : cfg.ref;
    const { local, hash } = resolveRef(repoPath, cfg, at);
    blob = gitQuiet(repoPath, ['rev-parse', '--verify', '-q', `${hash}:${file}`]);
    if (!blob) fail(`В ветке ${local} файла ${file} нет (для версии из рабочей копии — --worktree).`);
    source = `${local} (${hash.slice(0, 7)})`;
  }
  const text = fs.readFileSync(cardAbs, 'utf8').replace(/^﻿/, '').replace(/\r\n?/g, '\n');
  const { fmText, body } = cards.splitFrontmatter(text);
  if (fmText === null) fail('В карточке нет блока полей (--- … ---).');
  const doc = YAML.parseDocument(fmText);
  if (doc.errors.length) fail(`Поля карточки не разбираются: ${doc.errors[0].message}`);
  doc.set('status', 'audited');
  const audit = doc.createNode({ date, models, blob });
  for (const pair of audit.items) {
    if (pair.value.items) { pair.value.flow = true; pair.value.items.forEach((x) => { x.type = 'QUOTE_DOUBLE'; }); }
    else pair.value.type = 'QUOTE_DOUBLE';
  }
  doc.set('audit', audit);
  const out = `---\n${String(doc).replace(/\n+$/, '')}\n---\n${body}`;
  const check = cards.parseCard(out, file);
  fs.writeFileSync(cardAbs, out);
  console.log(`${posix(path.relative(repoPath, cardAbs))}: status audited, проверено ${date} (${models.join(', ')}) по версии ${blob.slice(0, 7)} — ${source}.`);
  if (check.errors.length) {
    console.log('Карточка пока с ошибками — на сайт не выйдет, пока они не исправлены:');
    for (const e of check.errors) console.log(`  ✗ ${e}`);
    return 1;
  }
  return 0;
}

function cmdReleaseCheck(opts) {
  const M = loadModel({ ...opts, preview: false });
  const outRoot = outRootOf(opts);
  if (M.tax.errors.length) fail(`taxonomy.yaml:\n  ${M.tax.errors.join('\n  ')}`);
  const clash = M.dirs.filter((d) => d.depth === 1 && [...B.BRANCHES.map((b) => b.slug), 'assets', 'menu'].includes(d.path.toLowerCase()));
  if (clash.length) fail(`папка кода ${clash.map((d) => d.path).join(', ')} совпадает с адресом раздела в базе (/${B.DB}/<раздел>/)`);
  const pages = buildPages(M);
  const p = plan(outRoot, pages);
  header(M);
  const missing = p.write.filter((rel) => !fs.existsSync(path.join(outRoot, rel)));
  const differ = p.write.filter((rel) => fs.existsSync(path.join(outRoot, rel)));
  const previewPages = [];
  for (const area of Object.values(AREAS)) {
    for (const abs of repo.walk(path.join(outRoot, area))) {
      if (abs.endsWith('.md') && /^mathPreview:\s*true\s*$/m.test(fs.readFileSync(abs, 'utf8').split('\n---')[0])) previewPages.push(posix(path.relative(outRoot, abs)));
    }
  }
  const report = (title, list) => {
    if (!list.length) return;
    console.log(`${title} (${list.length}):`);
    for (const r of list.slice(0, 15)) console.log(`  ${r}`);
    if (list.length > 15) console.log(`  … и ещё ${list.length - 15}`);
  };
  report('Нет на диске', missing);
  report('Отличаются от источников', differ);
  report('Лишние страницы раздела', p.remove);
  report('Страницы предпросмотра', previewPages);
  report('Чужие файлы в папках раздела', p.foreign);
  const bad = missing.length + differ.length + p.remove.length + previewPages.length + p.foreign.length;
  console.log(bad ? '\nРаздел НЕ готов к выкладке: пересоберите (math-cards build без --preview).' : '\nРаздел совпадает с источниками и готов к выкладке.');
  return bad ? 1 : 0;
}

// Сверка уникальности (слово автора 26-А): распределение оценок, реестр результатов и записи HIGHLIGHTS, чей
// «Уровень» называет результат новой теоремой, — с оценками базы их файлов. Список для аудита карточек —
// site/math/uniqueness-check.md (перезаписывается).
function cmdUniqueness(opts) {
  const M = loadModel(opts);
  header(M);
  const dist = [0, 0, 0, 0, 0, 0];
  let none = 0;
  let audited = 0;
  for (const f of M.files) {
    const r = U.rating(f);
    if (!r) { none++; continue; }
    dist[r.score]++;
    if (r.audited) audited++;
  }
  console.log(`Оценки: ${dist.map((n, i) => `${i} — ${n}`).join(' · ')}${none ? ` · без оценки — ${none}` : ''}; из аудита карточек — ${audited}, остальные предварительные (база).`);
  console.log(`Реестр результатов: ${M.results.entries.length} записей в ${M.results.themes.length} темах.`);
  for (const e of M.results.entries) {
    console.log(`  H${e.num} (#${e.anchor}) ${e.head} — файлов ${e.files.length}${e.dirs.length ? `, папок ${e.dirs.length}` : ''}${e.en ? '' : '; английского текста нет'}`);
  }
  const H = U.loadHighlights(M.repoPath);
  if (!H) fail(`${U.HIGHLIGHTS} нет в HEAD репозитория`);
  const ix = U.makeIndex(M.files);
  const byPath = new Map(M.files.map((f) => [f.path, f]));
  const esc = (s) => String(s).replace(/\|/g, '\\|').replace(/\s+/g, ' ').trim();
  const fileCell = (p) => { const u = byPath.get(p).uq; return `${path.posix.basename(p)} — ${u ? `${u.score}, ${u.kind}` : 'нет записи'}`; };
  const rows = H.filter((e) => e.newTheorem).map((e) => {
    const r = U.resolveMentions(`${e.title}\n${e.text}`, ix, { decls: false, modules: true });
    return `| H${e.num}${e.star ? ' ★' : ''} · ${esc(e.title).slice(0, 110)} (строка ${e.line}) | ${esc(e.levels.join('; '))} | ${r.files.length ? r.files.map(fileCell).join(' · ') : 'файлы не названы'} |`;
  });
  const vit = U.parseVitrina(fs.readFileSync(path.join(QUARTZ, U.VITRINA), 'utf8'));
  const vitRows = vit.filter((e) => /нов\S*\s+теорем/i.test(e.level || '')).map((e) => `| H${e.num} · ${esc(e.head)} | ${esc(e.level)} | ${esc(e.show)} |`);
  const head = gitQuiet(M.repoPath, ['rev-parse', '--short', 'HEAD']) || 'HEAD';
  const text = [
    '# Сверка уникальности: записи HIGHLIGHTS и аналитическая база',
    '',
    `Собирает \`node tools/math/math-cards.cjs uniqueness\` (последний прогон — ${today()}, HEAD \`${head}\`); руками не править.`,
    '',
    'Слово автора 26-А (08.12.2026): звёзды на сайте — только из аналитической базы (`docs/database`); самооценка',
    '«Уровень» записей HIGHLIGHTS на сайт не выходит, запись видна на карточке плашкой реестра результатов. Ниже —',
    'записи HIGHLIGHTS, чей «Уровень» называет результат новой теоремой; в базе вида «новая теорема» нет ни у одного',
    'файла. Сверяет аудит карточки: подтверждает оценку базы в поле `uniqueness` карточки или исправляет её и пишет',
    'основания в разделе «Уникальность» (стандарт — README, раздел 2).',
    '',
    `## Записи HIGHLIGHTS с «новой теоремой» (${rows.length})`,
    '',
    '| Запись | «Уровень» | Файлы — оценка базы, вид |',
    '|---|---|---|',
    ...rows,
    '',
    `## Витрина: записи с уровнем «новая теорема» (${vitRows.length})`,
    '',
    `Атрибут \`level\` витрины (\`${U.VITRINA}\` копии сайта) на страницах раздела /math/ не выводится; таблица`,
    'страницы «Формализация» (маркеры HLF, `highlights2md.ps1 -Formal`) его показывает.',
    '',
    '| Запись | level | show |',
    '|---|---|---|',
    ...vitRows,
    '',
  ].join('\n');
  const out = path.join(M.repoPath, 'site', 'math', 'uniqueness-check.md');
  fs.writeFileSync(out, text, 'utf8');
  console.log(`HIGHLIGHTS: записей ${H.length}, со звездой ${H.filter((e) => e.star).length}; «новая теорема» в «Уровне» — ${rows.length}; в витрине — ${vitRows.length}.`);
  console.log(`Записано: ${posix(path.relative(M.repoPath, out))}`);
  printWarnings(M, 10);
  return 0;
}

function main() {
  const opts = parseArgs(process.argv.slice(2));
  const cmd = opts._[0];
  const table = { build: cmdBuild, check: cmdCheck, status: cmdStatus, new: cmdNew, stamp: cmdStamp, 'release-check': cmdReleaseCheck,
    uniqueness: cmdUniqueness };
  if (!table[cmd]) {
    const head = fs.readFileSync(__filename, 'utf8').split('\n').slice(1);
    console.log(head.slice(0, head.findIndex((l) => !l.startsWith('//'))).map((l) => l.replace(/^\/\/ ?/, '')).join('\n'));
    return cmd ? 2 : 0;
  }
  return table[cmd](opts);
}

if (require.main === module) {
  try {
    process.exitCode = main();
  } catch (e) {
    if (e instanceof Fail) { console.error(e.message); process.exitCode = 2; } else throw e;
  }
}

module.exports = { loadModel, buildPages, plan, registryJson, parseArgs };
