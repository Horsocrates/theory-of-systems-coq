#!/usr/bin/env node
// topics.cjs — раздел /math/: дерево направлений → темы → подтемы, собранное из тем тома «Математика».
//
//   node tools/math/topics.cjs check    сверяет дерево (site/math/taxonomy.yaml) с главами тома, печатает покрытие тома
//   node tools/math/topics.cjs review   то же и пишет для автора site/math/topics-tree.md и site/math/topics-list.md
//   node tools/math/topics.cjs build    страницы направлений /math/<slug>/ (content/math/<slug>/index.md и английские
//                                       в content-en) и данные меню раздела content/math/menu.json
//   [--repo <репозиторий формализации>]  (как у math-cards.cjs: иначе TOS_REPO или папка рядом)
//   [--slugs <slugs_en.tsv>]            таблица адресов прода (regulus_app/scripts/slugs_en.tsv) — для адресов в меню
//
// Решения автора 08.12.2026: 13-А — меню раздела собирает наш генератор, nav.js темы один раз учится читать его файл;
// 14 — том есть сборник тем, темы разложены в дерево; 15-А — то же дерево — направления базы; 16-А; 17-А — у каждого
// направления своя страница; 18-А — том в меню: введение, части I–XX списком.
// Порядок сборки: math-cards.cjs build (файлы базы и их страницы) → topics.cjs build → deploy.ps1 → build-en.ps1.

'use strict';
const fs = require('fs');
const path = require('path');
const T = require('./tome.cjs');
const render = require('./render.cjs');
const TOC = require('./toc.cjs');
// Стиль и скрипт базы (/math/db/assets/) — и на страницах направлений и тем: строка навигации по разделам (toc.cjs)
const assetTags = () => { const v = TOC.clientVersions(); return { head: render.assetsHead(v), tail: render.scriptTail(v) }; };

const QUARTZ = T.QUARTZ;
const DEFAULT_REPO = path.resolve(QUARTZ, '..', 'OneDrive', 'Desktop', 'theory-of-systems-coq');
const DEFAULT_SLUGS = path.resolve(QUARTZ, '..', 'OneDrive', 'Desktop', 'regulus_app', 'scripts', 'slugs_en.tsv');
const MARK = 'math-topics';
const MENU = 'content/math/menu.json';
const REGISTRY = 'content/math/db/assets/registry.json';
const DB = 'math/db';
// адреса направлений не должны совпасть с соседями по /math/
const TAKEN = ['db', 'assets', 'index', 'menu', T.slugSeg('Том Математика'), 'volume'];
const FILES_INLINE = 8;

function fail(msg) { console.error(`topics: ${msg}`); process.exit(1); }

function plural(n, one, few, many) {
  const a = n % 10, b = n % 100;
  return `${n} ${a === 1 && b !== 11 ? one : a >= 2 && a <= 4 && (b < 12 || b > 14) ? few : many}`;
}
const nTopics = (n) => plural(n, 'тема', 'темы', 'тем');
const nSubs = (n) => plural(n, 'подтема', 'подтемы', 'подтем');
const en1 = (n, one, many) => `${n} ${n === 1 ? one : many}`;

// ── общее ────────────────────────────────────────────────────────────────────
function chapterIdsOf(node, tome) {
  const ids = new Set();
  for (const leaf of T.leaves(node)) for (const p of leaf.places || []) ids.add(p.ch.id);
  const order = [...tome.chapters.keys()];
  return [...ids].sort((a, b) => order.indexOf(a) - order.indexOf(b));
}

function compactIds(ids) {
  // I.1, I.2, I.3 → I.1–I.3 (подряд внутри одной части)
  const out = [];
  for (let i = 0; i < ids.length;) {
    const [p, n] = ids[i].split('.');
    let j = i;
    while (j + 1 < ids.length && n && ids[j + 1].split('.')[0] === p && +ids[j + 1].split('.')[1] === +ids[j].split('.')[1] + 1) j++;
    out.push(j - i >= 2 ? `${ids[i]}–${ids[j]}` : ids.slice(i, j + 1).join(', '));
    i = j + 1;
  }
  return out.join(', ');
}

const chapterName = (title) => T.pretty(title).replace(/^(Глава|Chapter) \d+\.\s*/, '');
const partName = (title) => T.pretty(title).replace(/^(Часть|Part) [IVXLC]+\.\s*/, '');

function loadModel(opts) {
  const repo = path.resolve(opts.repo || process.env.TOS_REPO || DEFAULT_REPO);
  const reg = path.join(QUARTZ, REGISTRY);
  let files = null;
  const warnings = [];
  if (fs.existsSync(reg)) {
    try { files = JSON.parse(fs.readFileSync(reg, 'utf8')).files.map((r) => r[0]); } catch (e) { warnings.push(`${REGISTRY} не читается: ${e.message}`); }
  } else warnings.push(`${REGISTRY} нет — файлы берутся из _CoqProject рабочей копии (сначала math-cards.cjs build)`);
  const reserved = [...new Set((files || []).map((f) => f.split('/')[0]).concat(['assets', 'index']))];
  const A = T.loadAll(repo, { files, reserved });
  for (const d of A.tree.roots) if (TAKEN.includes(d.slug)) A.errors.push(`#${d.tag}: адрес /math/${d.slug} занят`);
  return { repo, ...A, files: new Set(files || []), registry: !!files, warnings };
}

// ── файлы для чтения (review) ────────────────────────────────────────────────
function stats(tree) {
  const lv2 = tree.roots.reduce((s, r) => s + r.sub.length, 0);
  return { dirs: tree.roots.length, lv2, leaves: tree.roots.flatMap(T.leaves).length };
}

function headline(M, cov) {
  const st = stats(M.tree);
  const tome = M.tome;
  const chapters = tome.chapters.size - (tome.chapters.has('00') ? 1 : 0);
  const pages = cov.chIn === tome.chapters.size ? `все ${chapters} глав тома и введение`
    : `${plural(cov.chIn, 'страница', 'страницы', 'страниц')} тома из ${tome.chapters.size}`;
  return `${plural(st.dirs, 'направление', 'направления', 'направлений')} · ${nTopics(st.lv2)} · ${nSubs(st.leaves)}.` +
    ` В дереве — ${pages}, ${plural(cov.h2in, 'раздел', 'раздела', 'разделов')} из ${cov.h2all};` +
    ` ещё ${plural(cov.h2out, 'раздел', 'раздела', 'разделов')} — об устройстве самого тома (вне дерева)`;
}

function writeReview(M, cov) {
  const head = headline(M, cov);
  const t = [];
  t.push('# Дерево раздела «Математика»', '');
  t.push('Дерево направлений раздела /math/ (решения автора 13-А, 14, 15–18-А от 08.12.2026). Том прочитан как сборник тем:');
  t.push('каждая подтема взята из глав и разделов тома и поставлена на место в дереве. Полный список тем глава за главой —');
  t.push('[topics-list.md](topics-list.md). Источник дерева — `taxonomy.yaml`; этот файл собирает `node tools/math/topics.cjs review`.', '');
  t.push(`**Итог:** ${head}.`, '');
  t.push('Уровни: **направление** (заголовок с номером) → **тема** (подзаголовок) → подтема (пункт списка; справа — главы тома).', '');
  M.tree.roots.forEach((dir, i) => {
    t.push(`## ${i + 1}. ${dir.name}`, '');
    t.push(`_${nTopics(dir.sub.length)} · ${nSubs(T.leaves(dir).length)} · главы ${compactIds(chapterIdsOf(dir, M.tome))} · адрес /math/${dir.slug}/_`, '');
    dir.sub.forEach((topic, j) => {
      t.push(`### ${i + 1}.${j + 1} ${topic.name}`, '');
      for (const leaf of T.leaves(topic)) {
        const mid = leaf.path.slice(2, -1);
        t.push(`- ${mid.length ? mid.join(' › ') + ' › ' : ''}${leaf.name} — ${compactIds(chapterIdsOf({ items: [leaf], sub: [] }, M.tome))}`);
      }
      t.push('');
    });
  });
  const l = [];
  l.push('# Темы тома «Математика» по главам', '');
  l.push('Все темы тома глава за главой: подтема (жирным), разделы главы, из которых она взята, и её место в дереве');
  l.push('(направление › тема). Дерево целиком — [topics-tree.md](topics-tree.md); источник — `taxonomy.yaml`.', '');
  l.push(`**Итог:** ${head}.`, '');
  for (const part of M.tome.parts) {
    l.push(part.num === 0 ? `## ${T.pretty(part.title)}` : `## Часть ${part.roman}. ${partName(part.title)}`, '');
    for (const ch of part.chapters) {
      if (part.num !== 0) l.push(`### ${ch.id} ${chapterName(ch.title)}`, '');
      const list = M.cites.get(ch.id) || [];
      const byLeaf = new Map();
      for (const c of list) {
        const k = c.leaf || 'outside';
        if (!byLeaf.has(k)) byLeaf.set(k, { leaf: c.leaf, whole: false, idx: new Set(), first: Infinity });
        const e = byLeaf.get(k);
        if (c.whole) { e.whole = true; e.first = Math.min(e.first, -1); }
        for (const i of c.idx) { e.idx.add(i); e.first = Math.min(e.first, i); }
      }
      const entries = [...byLeaf.values()].sort((a, b) => a.first - b.first);
      for (const e of entries) {
        // разделы показываются по заголовкам второго уровня; подраздел — только когда место указало на него одного
        const idx = [...e.idx].sort((a, b) => a - b);
        const shown = idx.filter((i) => ch.heads[i].level === 2 || !idx.includes(ch.heads[i].parent));
        const top = shown.filter((i) => ch.heads[i].level === 2);
        const secs = e.whole ? 'вся глава' : (top.length ? top : shown).map((i) => `«${T.pretty(ch.heads[i].text)}»`).join(', ');
        if (!e.leaf) l.push(`- _об устройстве тома, вне дерева:_ ${secs}`);
        else l.push(`- **${e.leaf.name}** — ${secs} → ${e.leaf.path.slice(0, -1).join(' › ')}`);
      }
      const row = cov.rows.find((r) => r.ch === ch);
      if (row && row.missing.length) l.push(`- _не размещено:_ ${row.missing.map((x) => `«${T.pretty(x.h.text)}»`).join(', ')}`);
      if (!entries.length && !(row && row.missing.length)) l.push('- _тем нет_');
      l.push('');
    }
  }
  const dir = path.join(M.repo, 'site', 'math');
  fs.writeFileSync(path.join(dir, 'topics-tree.md'), t.join('\n'), 'utf8');
  fs.writeFileSync(path.join(dir, 'topics-list.md'), l.join('\n'), 'utf8');
  return ['site/math/topics-tree.md', 'site/math/topics-list.md'];
}

// ── страницы направлений ─────────────────────────────────────────────────────
const S = {
  ru: {
    lead: (hub, nT, nS, chs) => `Направление раздела ${hub}: ${nTopics(nT)}, ${nSubs(nS)}. Подтемы собраны из глав тома ${chs}; у каждой — `
      + 'места в томе и файлы формализации, на которые эти места ссылаются.',
    hub: '[[math/index|«Математика»]]',
    cols: ['Подтема', 'В томе', 'Формализация'],
    whole: 'вся глава',
    more: (n) => `ещё ${n}`,
    dbTopic: (link) => `Все файлы темы, к которым её относит том, — в ${link}.`,
    dbWord: 'базе формализации',
    dbDir: (link, n) => `Файлы формализации направления — ${link}: ${plural(n, 'файл', 'файла', 'файлов')}, на которые ссылаются главы направления.`,
    dbDirWord: 'страница направления в базе',
    desc: (names) => `Направление раздела «Математика»: ${names}.`,
  },
  en: {
    lead: (hub, nT, nS, chs) => `A branch of mathematics in the section ${hub}: ${en1(nT, 'topic', 'topics')}, ${en1(nS, 'subtopic', 'subtopics')}. `
      + `The subtopics are drawn from the chapters ${chs} of the volume; each comes with its places in the volume and the `
      + 'formalization files these places cite.',
    hub: '[[math/index|Mathematics]]',
    cols: ['Subtopic', 'In the volume', 'Formalization'],
    whole: 'whole chapter',
    more: (n) => `${n} more`,
    dbTopic: (link) => `All the files the volume assigns to the topic are in the ${link}.`,
    dbWord: 'formalization database',
    dbDir: (link, n) => `Formalization files of the branch — ${link}: ${en1(n, 'file', 'files')} cited by the chapters of the branch.`,
    dbDirWord: 'the branch page in the database',
    desc: (names) => `A branch of the section Mathematics: ${names}.`,
  },
};

const yamlStr = (s) => JSON.stringify(String(s));
const cellSafe = (s) => String(s).replace(/\|/g, '\\|').replace(/\[\[|\]\]/g, '').replace(/\s+/g, ' ').trim();
const wikiCell = (target, text) => `[[${target}\\|${cellSafe(text).replace(/[[\]#]/g, ' ').replace(/\s+/g, ' ').trim()}]]`;
// Ссылка на раздел тома — обычной markdown-ссылкой: в подписи вики-ссылки нельзя «[», «]» и «#», а в заголовках
// тома они есть (ℚ[√2,√3], [0,1]). Знаки разметки в тексте — с обратной косой чертой («\|» годится и в ячейке
// таблицы); путь — в угловых скобках, Quartz разбирает его так же, как цель вики-ссылки.
const mdText = (s) => String(s).replace(/\s+/g, ' ').trim().replace(/[\\[\]*_`<>~|=%]/g, (c) => `\\${c}`);
const mdLink = (rel, anchor, text) => `[${mdText(text)}](<${rel}${anchor ? `#${anchor}` : ''}>)`;
const wiki = (target, text) => `[[${target}|${String(text).replace(/[[\]|#]/g, ' ').replace(/\s+/g, ' ').trim()}]]`;
const cardTarget = (p) => `${DB}/${p}.md`;

// Места подтемы в томе — по главам: «XI.1 раздел · раздел; XII.3 раздел».
function placesCell(leaf, lang) {
  const L = S[lang];
  const byCh = new Map();
  for (const p of leaf.places) {
    if (!byCh.has(p.ch)) byCh.set(p.ch, { whole: false, idx: new Set() });
    const e = byCh.get(p.ch);
    if (p.whole) e.whole = true;
    for (const i of p.idx) e.idx.add(i);
  }
  const parts = [];
  for (const [ch, e] of byCh) {
    const en = lang === 'en' ? ch.en : null;
    const rel = en ? en.rel : ch.rel;
    if (lang === 'en' && !en) { parts.push(`**${ch.id}**`); continue; }
    if (e.whole) {
      parts.push(`**${ch.id}** ${mdLink(rel, null, chapterName(en ? en.title : ch.title))} (${L.whole})`);
      continue;
    }
    // разделы второго уровня; подраздел — только когда место указало на него без его раздела
    const idx = [...e.idx].sort((a, b) => a - b);
    const shown = idx.filter((i) => ch.heads[i].level === 2 || !idx.includes(ch.heads[i].parent));
    const links = shown.map((i) => {
      const h = en ? (en.map ? en.map[i] : null) : ch.heads[i];
      if (!h) return mdLink(rel, null, chapterName(en.title));
      return mdLink(rel, h.id, T.pretty(h.text));
    });
    parts.push(`**${ch.id}** ${[...new Set(links)].join(' · ')}`);
  }
  return parts.join('; ');
}

function filesCell(leaf, topic, M, lang) {
  const list = T.leafFiles(leaf).filter((f) => !M.registry || M.files.has(f));
  if (!list.length) return '—';
  const shown = list.slice(0, FILES_INLINE).map((f) => wikiCell(cardTarget(f), path.posix.basename(f)));
  if (list.length > FILES_INLINE) shown.push(wikiCell(`${DB}/${topic.slug}`, S[lang].more(list.length - FILES_INLINE)));
  return shown.join(', ');
}

// info — страница темы (разборка тома): имя подтемы ведёт к её тексту там.
function itemTable(node, topic, M, lang, info) {
  const L = S[lang];
  const nameCell = (leaf) => {
    const name = lang === 'en' ? leaf.en : leaf.name;
    return info ? `**${mdLink(info.rel, info.anchors.get(leaf), name)}**` : `**${cellSafe(name)}**`;
  };
  const rows = node.items.map((leaf) => `| ${nameCell(leaf)} | ${placesCell(leaf, lang)} | ${filesCell(leaf, topic, M, lang)} |`);
  return [`| ${L.cols.join(' | ')} |`, '|---|---|---|', ...rows].join('\n');
}

function frontmatter(fields) {
  const lines = ['---'];
  for (const [k, v] of Object.entries(fields)) if (v !== undefined) lines.push(`${k}: ${yamlStr(v)}`);
  lines.push('---');
  return lines.join('\n');
}

function directionPage(dir, M, lang, deep = new Map()) {
  const L = S[lang];
  const name = (n) => (lang === 'en' ? n.title.en : n.title.ru) || n.tag;
  const out = [];
  out.push(frontmatter({
    title: name(dir),
    description: L.desc(dir.sub.map(name).join(', ')),
    translationOf: lang === 'en' ? `math/${dir.slug}/index.md` : undefined,
    generatedBy: MARK,
  }));
  const assets = assetTags();
  out.push(assets.head);
  out.push(L.lead(L.hub, dir.sub.length, T.leaves(dir).length, compactIds(chapterIdsOf(dir, M.tome))));
  if (dir.about[lang]) out.push(dir.about[lang]);
  // навигация по разделам страницы (темы и карта) — на место метки, когда страница собрана
  out.push(TOC.PLACE);
  const emit = (node, topic, level) => {
    out.push(`${'#'.repeat(level)} ${name(node)}`);
    const info = deep.get(topic) ? deep.get(topic)[lang] : null;
    if (level === 2 && info) out.push(`**${mdLink(info.rel, null, D[lang].readTopic)}** ${D[lang].readTail}`);
    if (node.about[lang]) out.push(node.about[lang]);
    if (node.items.length) out.push(itemTable(node, topic, M, lang, info));
    for (const s of node.sub) emit(s, topic, Math.min(level + 1, 6));
    if (level === 2) out.push(L.dbTopic(wiki(`${DB}/${node.slug}`, L.dbWord)));
  };
  for (const t of dir.sub) emit(t, t, 2);
  if (dir.items.length) out.push(itemTable(dir, dir, M, lang));
  if (dir.deep) out.push(...assemblyMap(dir, M, lang, deep));
  const all = T.nodeFiles(dir, M.cites).filter((f) => !M.registry || M.files.has(f));
  out.push('---', L.dbDir(wiki(`${DB}/${dir.slug}`, L.dbDirWord), all.length), assets.tail);
  return TOC.fill(out.join('\n\n') + '\n', lang);
}

// ── разборка тома: страницы тем ──────────────────────────────────────────────
// У направления с deep: true (taxonomy.yaml) каждая тема получает страницу /math/<направление>/<тема>: разделы тома,
// взятые в её подтемы, — целиком, со сносками (они перенумерованы и стоят в конце страницы) и файлами формализации;
// разборы E/R/R глав, для которых тема домашняя; у каждого раздела — откуда он взят. Источник текста — том:
// страница темы пересобирается из него, руками её не правят. На странице направления — карта: куда ушёл каждый
// раздел его глав.
const bookNo = (ch) => `${ch.part}.${ch.num}`;
function chList(chs, lang) {
  const n = chs.map(bookNo);
  const and = lang === 'en' ? 'and' : 'и';
  return n.length < 2 ? n.join('') : `${n.slice(0, -1).join(', ')} ${and} ${n[n.length - 1]}`;
}
const D = {
  ru: {
    chapter: (ch) => (ch.id === '00' ? 'методологическое введение' : `глава ${bookNo(ch)}`),
    from: (link) => `*Из тома — ${link}.*`,
    thisSection: 'этот раздел',
    lead: (dirLink, n, chs) => `Тема направления ${dirLink}: ${nSubs(n)}. Текст собран из разделов ${chs.length === 1 ? 'главы' : 'глав'} `
      + `${chList(chs, 'ru')} тома; у каждого раздела указано, откуда он взят. Сноски идут вместе с разделами — `
      + 'они называют файлы и утверждения формализации.',
    leafFiles: 'Формализация подтемы',
    errH: 'Разбор E/R/R',
    errLead: (chs) => `Разбор E/R/R ${chs.length === 1 ? 'главы' : 'глав'} ${chList(chs, 'ru')}: тема для ${chs.length === 1 ? 'неё' : 'них'} `
      + 'домашняя — её подтемы занимают в главе больше всего места.',
    errTitle: (text, ch) => `${text} (глава ${bookNo(ch)})`,
    filesH: 'Формализация темы',
    filesLead: (n, link) => `${plural(n, 'файл', 'файла', 'файлов')}: на них ссылаются разделы темы, а ещё общие файлы её глав. `
      + `Описания и отметки аудита — в ${link}.`,
    dbWord: 'базе формализации',
    more: (n, link) => `и ещё ${n} — в ${link}`,
    noEn: () => '', // русский том полон: у русской страницы всё на месте
    noEnSub: '',
    notTranslated: '',
    readTopic: 'Текст темы →',
    readTail: 'разделы тома этой темы целиком, со сносками и формализацией.',
    mapH: 'Как собрано направление',
    mapLead: 'Направление собрано из глав тома. Каждый раздел главы уходит в подтему — здесь или в другом направлении; '
      + 'разбор E/R/R главы — в её домашнюю тему; вводный раздел и итог главы остаются в томе.',
    mapCols: ['Раздел главы', 'Куда'],
    outside: 'о самом томе — остаётся в томе',
    errHere: (link) => `разбор E/R/R темы ${link}`,
    errAway: (where) => `остаётся в томе (разбор E/R/R; домашняя тема — ${where})`,
    frame: 'остаётся в томе (вводный раздел или итог главы)',
    none: 'не размещён в дереве',
    chapterH: (ch, title) => `${bookNo(ch)} ${title}`,
  },
  en: {
    chapter: (ch) => (ch.id === '00' ? 'the methodological introduction' : `chapter ${bookNo(ch)}`),
    from: (link) => `*From the volume — ${link}.*`,
    thisSection: 'this section',
    lead: (dirLink, n, chs) => `A topic of the branch ${dirLink}: ${en1(n, 'subtopic', 'subtopics')}. The text is assembled from sections of `
      + `${chs.length === 1 ? 'chapter' : 'chapters'} ${chList(chs, 'en')} of the volume; each section says where it comes from. `
      + 'The footnotes come with the sections: they name the formalization files and statements.',
    leafFiles: 'Formalization of the subtopic',
    errH: 'E/R/R Analysis',
    errLead: (chs) => `The E/R/R analysis of ${chs.length === 1 ? 'chapter' : 'chapters'} ${chList(chs, 'en')}: this is ${chs.length === 1 ? 'its' : 'their'} `
      + 'home topic — its subtopics take up most of the chapter.',
    errTitle: (text, ch) => `${text} (chapter ${bookNo(ch)})`,
    filesH: 'Formalization of the Topic',
    filesLead: (n, link) => `${en1(n, 'file', 'files')}: cited by the sections of the topic, plus the common files of its chapters. `
      + `Descriptions and audit marks are in the ${link}.`,
    dbWord: 'formalization database',
    more: (n, link) => `and ${n} more in the ${link}`,
    // Раздел дописан в русский том после перевода главы: на английской странице — его место (заголовок по-русски и
    // эта пометка), строй страницы тот же, что у русской. Ссылка — на английскую главу: русская страница в английской
    // сборке не разрешается.
    noEn: (chLink) => (chLink
      ? `*Not translated yet: this section was added to the Russian volume after the English translation of the chapter was made. The chapter in English: ${chLink}.*`
      : '*Not translated yet: this section was added to the Russian volume after the English translation of the chapter was made.*'),
    noEnSub: '*Not translated yet: this subsection was added to the Russian volume after the English translation of the chapter was made.*',
    notTranslated: ' — not translated yet',
    readTopic: 'Text of the topic →',
    readTail: 'the sections of the volume for this topic in full, with footnotes and formalization.',
    mapH: 'How the Branch Is Assembled',
    mapLead: 'The branch is assembled from chapters of the volume. Each section of a chapter goes to a subtopic — here or in '
      + 'another branch; the E/R/R analysis of a chapter goes to its home topic; the opening section and the summary of a '
      + 'chapter stay in the volume.',
    mapCols: ['Section of the chapter', 'Goes to'],
    outside: 'about the volume itself — stays in the volume',
    errHere: (link) => `the E/R/R analysis of the topic ${link}`,
    errAway: (where) => `stays in the volume (E/R/R analysis; home topic — ${where})`,
    frame: 'stays in the volume (opening section or summary of the chapter)',
    none: 'not placed in the tree',
    chapterH: (ch, title) => `${bookNo(ch)} ${title}`,
  },
};
const topicRel = (dir, topic) => `math/${dir.slug}/${topic.slug}.md`;
const nameOf = (n, lang) => (lang === 'en' ? n.title.en : n.title.ru) || n.tag;
const leafName = (leaf, lang) => (lang === 'en' ? leaf.en : leaf.name);

// Разделы подтемы: [{ ch, i }] — заголовки второго уровня и подразделы, взятые без своего раздела; глава целиком —
// все её разделы, кроме обрамления и разделов о самом томе.
function leafUnits(leaf, M) {
  const units = [];
  for (const p of leaf.places) {
    const ch = p.ch;
    const outside = new Set((M.cites.get(ch.id) || []).filter((c) => !c.leaf).flatMap((c) => c.idx));
    const idx = p.whole
      ? ch.heads.map((h, i) => i).filter((i) => ch.heads[i].level === 2 && !T.FRAME.test(ch.heads[i].norm) && !outside.has(i))
      : [...p.idx].sort((a, b) => a - b);
    for (const i of idx) if (!units.some((u) => u.ch === ch && u.i === i)) units.push({ ch, i });
  }
  return units.filter((u) => u.ch.heads[u.i].level === 2 || !units.some((v) => v.ch === u.ch && v.i === u.ch.heads[u.i].parent));
}
// Главы, чей разбор E/R/R уходит в тему: тема — домашняя для главы (как для общих файлов главы).
function errUnits(topic, M) {
  const chs = new Set(T.leaves(topic).flatMap((l) => l.places.map((p) => p.ch)));
  const order = [...M.tome.chapters.keys()];
  const units = [];
  for (const ch of [...chs].sort((a, b) => order.indexOf(a.id) - order.indexOf(b.id))) {
    if (![...T.chapterHomes(ch, M.cites)].some((h) => h.tag === topic.tag)) continue;
    ch.heads.forEach((h, i) => { if (h.level === 2 && T.ERR_HEAD.test(h.norm)) units.push({ ch, i }); });
  }
  return units;
}

// Сноски страницы темы: метки глав → номера по порядку первой ссылки; определения — в конце страницы.
function makeNotes() {
  const order = [];
  const num = new Map();
  const defsOf = new Map();
  const ref = (page, label) => {
    const k = `${page.rel}\u0001${label}`;
    if (!num.has(k)) { num.set(k, order.length + 1); order.push({ page, label }); }
    return num.get(k);
  };
  const rename = (page, line) => line.replace(/\[\^([^\]\s]+)\](?!:)/g, (m, label) => {
    if (!defsOf.has(page.rel)) defsOf.set(page.rel, T.footnoteDefs(page.lines));
    return defsOf.get(page.rel).has(label) ? `[^${ref(page, label)}]` : m;
  });
  const defs = () => {
    const out = [];
    for (let k = 0; k < order.length; k++) {
      const { page, label } = order[k];
      const body = defsOf.get(page.rel).get(label).map((l) => rename(page, l));
      out.push(`[^${k + 1}]: ${body[0]}`, ...body.slice(1));
    }
    return out;
  };
  return { rename, defs };
}

// Подразделы русского раздела i без английской пары (дописаны после перевода) — на свои места в английском тексте
// раздела: перед английским подразделом, который переводит следующий русский, или в конец раздела.
function withUntranslated(lines, ch, i, start) {
  const en = ch.en;
  const kids = ch.heads.map((h, k) => k).filter((k) => ch.heads[k].parent === i);
  if (!kids.some((k) => en.idx[k] < 0)) return lines;
  const out = lines.slice();
  const inserts = [];
  kids.forEach((k, pos) => {
    if (en.idx[k] >= 0) return;
    const next = kids.slice(pos + 1).find((x) => en.idx[x] >= 0);
    inserts.push({ at: next === undefined ? out.length : en.heads[en.idx[next]].line - start, k });
  });
  for (const { at, k } of inserts.reverse()) {
    const h = `${'#'.repeat(ch.heads[k].level)} ${ch.heads[k].text}`;
    out.splice(at, 0, ...(at >= out.length ? ['', h, '', D.en.noEnSub] : [h, '', D.en.noEnSub, '']));
  }
  return out;
}

// Текст раздела u на языке lang: заголовок раздела — уровня level, его подразделы — ниже; сноски — через notes.
// title — замена текста заголовка (для разборов E/R/R); drop — без заголовка раздела (он совпал с именем подтемы,
// level тогда — уровень подтемы). null — английского раздела нет (раздел дописан в русский том после перевода).
function pullUnit(u, lang, level, notes, title, drop = false) {
  const ch = u.ch;
  const en = lang === 'en' ? ch.en : null;
  if (lang === 'en' && !(en && en.idx && en.idx[u.i] >= 0)) return null;
  const page = en || ch;
  const j = en ? en.idx[u.i] : u.i;
  const pg = { rel: page.rel, lines: page.lines, heads: page.heads };
  let lines = T.sectionLines(pg, j);
  if (en) lines = withUntranslated(lines, ch, u.i, pg.heads[j].line);
  const shift = level - pg.heads[j].level;
  let inCode = false;
  const out = lines.map((line, k) => {
    if (/^```/.test(line)) { inCode = !inCode; return line; }
    if (inCode) return line;
    const m = line.match(/^(#{1,6})(\s+)(.*)$/);
    if (m) return `${'#'.repeat(Math.min(6, Math.max(1, m[1].length + shift)))}${m[2]}${k === 0 && title ? title : notes.rename(pg, m[3])}`;
    return notes.rename(pg, line);
  });
  const L = D[lang];
  const src = L.from(mdLink(page.rel, pg.heads[j].id, `${L.chapter(ch)}, ${L.thisSection}`));
  return (drop ? [src, ...out.slice(1)] : [out[0], '', src, ...out.slice(1)]).join('\n').replace(/\n{3,}/g, '\n\n');
}
// Место раздела без английского перевода на английской странице: заголовок того же уровня — по-русски — и пометка
// со ссылкой на английскую главу. title — замена текста заголовка (для разборов E/R/R).
function untranslatedUnit(u, level, lang, title) {
  const L = D[lang];
  const en = u.ch.en;
  // заглавие английской главы — без её собственного «Chapter N.» (номер уже в «chapter 6.5»)
  const enTitle = en ? T.pretty(en.title).replace(/^(Chapter|Глава)\s+\d+\.\s*/i, '') : '';
  return [`${'#'.repeat(level)} ${title || u.ch.heads[u.i].text}`, '',
    L.noEn(en ? mdLink(en.rel, null, `${L.chapter(u.ch)} — ${enTitle}`) : '')].join('\n');
}

function fileLinks(list, max, more) {
  const shown = list.slice(0, max).map((f) => wiki(cardTarget(f), path.posix.basename(f)));
  if (list.length > max) shown.push(more(list.length - max));
  return shown.join(' · ');
}

// Страница темы: { text, anchors: Map(подтема → якорь), errAnchor }.
function topicPage(dir, topic, M, lang) {
  const L = D[lang];
  const notes = makeNotes();
  const inReg = (f) => !M.registry || M.files.has(f);
  const body = [];
  const leafAt = new Map();
  const chs = new Set();
  const missing = [];
  for (const leaf of T.leaves(topic)) {
    leafAt.set(leaf, body.length);
    body.push(`## ${leafName(leaf, lang) || leaf.name}`);
    const units = leafUnits(leaf, M);
    for (const u of units) {
      chs.add(u.ch);
      // единственный раздел подтемы с тем же именем — без повтора заголовка; решает русский том (строй английской
      // страницы — тот же, что у русской)
      const same = units.length === 1 && T.norm(T.pretty(u.ch.heads[u.i].text)) === T.norm(leaf.name);
      const text = pullUnit(u, lang, same ? 2 : 3, notes, null, same);
      if (text) body.push(text);
      else {
        // раздела нет в английском томе: его место — заголовок и пометка (заголовок не повторяет имя подтемы)
        missing.push(u);
        const slot = untranslatedUnit(u, 3, lang);
        body.push(same ? slot.split('\n').slice(2).join('\n') : slot);
      }
    }
    const files = T.leafFiles(leaf).filter(inReg);
    if (files.length) body.push(`**${L.leafFiles}:** ${fileLinks(files, 12, (n) => L.more(n, wiki(`${DB}/${topic.slug}`, L.dbWord)))}`);
  }
  const errs = errUnits(topic, M);
  let errAt = -1;
  if (errs.length) {
    errAt = body.length;
    body.push(`## ${L.errH}`, L.errLead([...new Set(errs.map((u) => u.ch))]));
    for (const u of errs) {
      const head = lang === 'en' ? u.ch.en && u.ch.en.map && u.ch.en.map[u.i] : u.ch.heads[u.i];
      const text = head ? pullUnit(u, lang, 3, notes, L.errTitle(head.text, u.ch)) : null;
      if (text) body.push(text);
      else {
        missing.push(u);
        body.push(untranslatedUnit(u, 3, lang, L.errTitle(u.ch.heads[u.i].text, u.ch)));
      }
    }
  }
  const all = T.nodeFiles(topic, M.cites).filter(inReg);
  if (all.length) {
    body.push(`## ${L.filesH}`, L.filesLead(all.length, wiki(`${DB}/${topic.slug}`, L.dbWord)), fileLinks(all, all.length, () => ''));
  }
  // якоря — по заголовкам самой страницы, как их посчитает Quartz (повторы получают -1, -2 …)
  const bodyText = body.join('\n\n');
  const pg = T.readPage(bodyText);
  const startLine = [];
  let ln = 0;
  for (const b of body) { startLine.push(ln); ln += b.split('\n').length + 1; }
  const idAt = (blockIdx) => {
    const h = pg.all.find((x) => x.line === startLine[blockIdx]);
    return h ? h.id : '';
  };
  const anchors = new Map([...leafAt].map(([leaf, at]) => [leaf, idAt(at)]));
  const errAnchor = errAt >= 0 ? idAt(errAt) : '';
  const order = [...M.tome.chapters.keys()];
  const chapters = [...chs].sort((a, b) => order.indexOf(a.id) - order.indexOf(b.id));
  const dirLink = wiki(`math/${dir.slug}/index`, lang === 'en' ? dir.title.en : `«${dir.title.ru}»`);
  const head = [
    frontmatter({
      title: nameOf(topic, lang),
      description: `${nameOf(dir, lang)} › ${nameOf(topic, lang)}: ${T.leaves(topic).map((l) => leafName(l, lang)).join('; ')}.`,
      translationOf: lang === 'en' ? topicRel(dir, topic) : undefined,
      status: lang === 'en' && chapters.some((ch) => ch.en && ch.en.status === 'draft') ? 'draft' : undefined,
      generatedBy: MARK,
    }),
  ];
  const assets = assetTags();
  head.push(assets.head, L.lead(dirLink, T.leaves(topic).length, chapters));
  if (topic.about[lang]) head.push(topic.about[lang]);
  // навигация по подтемам, разбору E/R/R и формализации — строкой на месте метки
  head.push(TOC.PLACE);
  const tail = notes.defs();
  const text = TOC.fill([...head, bodyText, assets.tail, ...(tail.length ? ['---', tail.join('\n')] : [])].join('\n\n') + '\n', lang);
  return { text, anchors, errAnchor, missing };
}

// Куда ушёл раздел главы: строка для карты направления.
function destination(ch, i, dir, M, lang, deep) {
  const L = D[lang];
  const h = ch.heads[i];
  const list = M.cites.get(ch.id) || [];
  const hits = list.filter((c) => (c.whole && h.level === 2 && !T.FRAME.test(h.norm)) || c.idx.includes(i));
  if (hits.some((c) => !c.leaf)) return L.outside;
  const leafHits = hits.filter((c) => c.leaf);
  if (leafHits.length) {
    return leafHits.map((c) => {
      const root = cardsRoot(c.leaf.node);
      const topic = c.leaf.node;
      const label = `${nameOf(root, lang)} › ${topic === root ? '' : `${nameOf(topic, lang)} › `}${leafName(c.leaf, lang)}`;
      const info = deep.get(topic);
      if (info) return mdLink(info[lang].rel, info[lang].anchors.get(c.leaf), label);
      return mdLink(`math/${root.slug}/index.md`, topicAnchor(root, topic, lang), label);
    }).join('; ');
  }
  if (h.level === 2 && T.ERR_HEAD.test(h.norm)) {
    const homes = [...T.chapterHomes(ch, M.cites)];
    const here = homes.find((n) => deep.has(n));
    if (here) return L.errHere(mdLink(deep.get(here)[lang].rel, deep.get(here)[lang].errAnchor, nameOf(here, lang)));
    return L.errAway(homes.map((n) => `${nameOf(cardsRoot(n), lang)} › ${nameOf(n, lang)}`).join(', ') || '—');
  }
  if (T.FRAME.test(h.norm)) return L.frame;
  return L.none;
}
const cardsRoot = (n) => { let x = n; while (x.parent) x = x.parent; return x; };
// Якорь темы на странице её направления: заголовки тем идут первыми, по порядку дерева (как в directionPage).
function topicAnchor(root, topic, lang) {
  if (topic === root) return null;
  const slug = T.makeSlugger();
  let hit = null;
  const walk = (n) => { for (const s of n.sub) { const id = slug(nameOf(s, lang)); if (s === topic) hit = id; walk(s); } };
  walk(root);
  return hit;
}

function assemblyMap(dir, M, lang, deep) {
  const L = D[lang];
  const out = [`## ${L.mapH}`, L.mapLead];
  for (const id of chapterIdsOf(dir, M.tome)) {
    const ch = M.tome.chapters.get(id);
    const en = lang === 'en' && ch.en ? ch.en : null;
    out.push(`### ${mdLink(en ? en.rel : ch.rel, null, L.chapterH(ch, chapterName(en ? en.title : ch.title)))}`);
    const rows = [];
    ch.heads.forEach((h, i) => {
      // подраздел — отдельной строкой, только если он сам взят в дерево
      if (h.level === 3 && !(M.cites.get(ch.id) || []).some((c) => c.idx.includes(i) && !c.idx.includes(h.parent))) return;
      const hh = (en && en.map && en.map[i]) || h;
      const name = `${h.level === 3 ? '↳ ' : ''}${mdText(T.pretty(hh.text))}${en && hh === h ? L.notTranslated : ''}`;
      rows.push(`| ${name} | ${destination(ch, i, dir, M, lang, deep)} |`);
    });
    out.push([`| ${L.mapCols.join(' | ')} |`, '|---|---|', ...rows].join('\n'));
  }
  return out;
}

// ── меню раздела ─────────────────────────────────────────────────────────────
// Адреса прода: русская сборка — транслит и таблица slugs_en.tsv по сегментам пути, якорь — только транслит
// (как web_translit.py в regulus_app); английская — «/en» и слаг английской страницы.
const TRANSLIT = { а: 'a', б: 'b', в: 'v', г: 'g', д: 'd', е: 'e', ё: 'yo', ж: 'zh', з: 'z', и: 'i', й: 'y', к: 'k', л: 'l',
  м: 'm', н: 'n', о: 'o', п: 'p', р: 'r', с: 's', т: 't', у: 'u', ф: 'f', х: 'h', ц: 'ts', ч: 'ch', ш: 'sh', щ: 'sch', ъ: '',
  ы: 'y', ь: '', э: 'e', ю: 'yu', я: 'ya', і: 'i', ї: 'yi', є: 'ye', ґ: 'g' };
function translit(s) {
  return [...String(s)].map((c) => {
    const low = c.toLowerCase();
    if (!(low in TRANSLIT)) return c;
    const t = TRANSLIT[low];
    return c !== low && t ? t[0].toUpperCase() + t.slice(1) : t;
  }).join('');
}
function loadSlugMap(file) {
  const map = new Map();
  if (!file || !fs.existsSync(file)) return null;
  for (const line of fs.readFileSync(file, 'utf8').split(/\r?\n/)) {
    if (!line.trim() || line.startsWith('#')) continue;
    const [k, v] = line.split('\t');
    if (k && v && k.trim() && v.trim()) map.set(k.trim(), v.trim());
  }
  return map;
}
function makeProdUrl(slugMap, unmapped) {
  const seg = (s) => {
    const t = translit(s);
    if (t === s) return s;
    const en = slugMap && slugMap.get(t.toLowerCase());
    if (!en) { unmapped.add(t); return t; }
    return en;
  };
  return (url) => {
    const [p, frag] = url.split('#');
    return p.split('/').map(seg).join('/') + (frag !== undefined ? `#${translit(frag)}` : '');
  };
}

function hubAnchors(quartz) {
  // заголовки хаба /math/: русский и английский списки идут в одном порядке
  const read = (rel) => {
    const p = path.join(quartz, rel);
    return fs.existsSync(p) ? T.readPage(fs.readFileSync(p, 'utf8')).all.filter((h) => h.level === 2) : [];
  };
  const ru = read('content/math/index.md');
  const en = read('content-en/math/index.md');
  const find = (prefix) => {
    const i = ru.findIndex((h) => T.norm(h.text).startsWith(T.norm(prefix)));
    return i < 0 ? null : { ru: ru[i].id, en: en.length === ru.length ? en[i].id : null };
  };
  return { volume: find('Том «Математика»'), highlights: find('Избранные результаты') };
}

function menuJson(M, opts, deep = new Map()) {
  const unmapped = new Set();
  const slugMap = loadSlugMap(opts.slugs);
  if (!slugMap) M.warnings.push(`таблица адресов прода не найдена (${opts.slugs}): русские адреса в меню — транслит без неё`);
  const prod = makeProdUrl(slugMap, unmapped);
  // русский адрес — пара: на проде (транслит и slugs_en.tsv) и в копии DEV (адрес страницы Quartz, кириллица как есть);
  // url_dev пишется, только когда отличается от url: им рисует дерево наш клиентский код в DEV (решение 31-А), тема его не читает
  const ruUrl = (rel, anchor) => {
    const dev = T.pageUrl(rel) + (anchor ? `#${anchor}` : '');
    return { prod: prod(dev), dev };
  };
  const enUrl = (rel, anchor) => `/en${T.pageUrl(rel)}${anchor ? `#${anchor}` : ''}`;
  const entry = (ru, en, url, url_en, items) => {
    const e = { ru, en, url: url ? url.prod : null, url_en };
    if (url && url.dev !== url.prod) e.url_dev = url.dev;
    if (items && items.length) e.items = items;
    return e;
  };
  const name = (n, lang) => (lang === 'en' ? n.title.en : n.title.ru) || n.tag;
  // направления → темы: страница темы (разборка тома) или якорь её заголовка на странице направления
  const branches = M.tree.roots.map((d) => {
    const rel = `math/${d.slug}/index.md`;
    const sRu = T.makeSlugger(), sEn = T.makeSlugger();
    const topics = d.sub.map((t) => {
      const aRu = sRu(name(t, 'ru')), aEn = sEn(name(t, 'en'));
      const info = deep.get(t);
      return info ? entry(name(t, 'ru'), name(t, 'en'), ruUrl(info.ru.rel), enUrl(info.en.rel))
        : entry(name(t, 'ru'), name(t, 'en'), ruUrl(rel, aRu), enUrl(rel, aEn));
    });
    return entry(name(d, 'ru'), name(d, 'en'), ruUrl(rel), enUrl(rel), topics);
  });
  // том: введение, части I–XX, у части — её главы
  const hub = hubAnchors(M.tome.quartz);
  const volume = M.tome.parts.map((part) => {
    if (part.num === 0) {
      const ch = part.chapters[0];
      return entry(T.pretty(ch.title), ch.en ? T.pretty(ch.en.title) : '', ruUrl(ch.rel), ch.en ? enUrl(ch.en.rel) : null);
    }
    const chapters = part.chapters.map((ch) => entry(`${ch.num}. ${chapterName(ch.title)}`, ch.en ? `${ch.num}. ${chapterName(ch.en.title)}` : '',
      ruUrl(ch.rel), ch.en ? enUrl(ch.en.rel) : null));
    return entry(`${part.roman}. ${partName(part.title)}`, part.en ? `${part.roman}. ${partName(part.en.title)}` : '',
      part.rel ? ruUrl(part.rel) : null, part.en ? enUrl(part.en.rel) : null, chapters);
  });
  const hubRel = 'math/index.md';
  // избранные результаты: страница реестра /math/results (слово автора 28-А, пишет math-cards.cjs build);
  // пока её нет — раздел хаба
  const highlightsEntry = () => {
    const has = (rel) => fs.existsSync(path.join(M.tome.quartz, rel));
    const res = 'math/results.md';
    const ru = has(`content/${res}`) ? ruUrl(res) : (hub.highlights ? ruUrl(hubRel, hub.highlights.ru) : ruUrl(hubRel));
    const en = has(`content-en/${res}`) ? enUrl(res) : (hub.highlights && hub.highlights.en ? enUrl(hubRel, hub.highlights.en) : enUrl(hubRel));
    return entry('Избранные результаты', 'Selected results', ru, en);
  };
  const groups = [
    { id: 'overview', ...entry('Обзор раздела', 'Section overview', ruUrl(hubRel), enUrl(hubRel)) },
    { id: 'branches', ...entry('Направления', 'Branches of mathematics', null, null, branches) },
    { id: 'volume', ...entry('Том «Математика»', 'The volume “Mathematics”',
      hub.volume ? ruUrl(hubRel, hub.volume.ru) : ruUrl(hubRel), hub.volume && hub.volume.en ? enUrl(hubRel, hub.volume.en) : enUrl(hubRel), volume) },
    { id: 'db', ...entry('База формализации', 'Formalization database', ruUrl(`${DB}/index.md`), enUrl(`${DB}/index.md`)) },
    { id: 'highlights', ...highlightsEntry() },
  ];
  if (unmapped.size) M.warnings.push(`сегменты без записи в slugs_en.tsv (в проде станут транслитом): ${[...unmapped].join(', ')}`);
  const data = {
    format: 'section-menu/1',
    section: 'math',
    source: 'site/math/taxonomy.yaml + content/math (tools/math/topics.cjs build)',
    note: 'url — адрес русской страницы на проде (транслит и slugs_en.tsv), url_en — английской; url_dev — адрес русской страницы в копии DEV, когда он отличается от url (тема его не читает); items — вложенные пункты.',
    title: { ru: 'Математика', en: 'Mathematics' },
    url: ruUrl(hubRel).prod,
    url_en: enUrl(hubRel),
    groups,
  };
  return `${JSON.stringify(data, null, 2)}\n`;
}

// ── блок «Направления» в хабе /math/ ─────────────────────────────────────────
// Решение автора 19-А (08.12.2026, «в целом А»): абзац блока написан в хабе один раз, строку ссылок на направления
// генератор пишет между метками. Нет меток — хаб не трогается (предупреждение).
const HUB_START = '<!-- math-topics:directions -->';
const HUB_END = '<!-- /math-topics:directions -->';
function hubBlock(M, lang) {
  return M.tree.roots.map((d) => wiki(`math/${d.slug}/index`, nameOf(d, lang))).join(' · ');
}
function spliceHub(M) {
  const out = new Map();
  for (const [area, lang] of [['content', 'ru'], ['content-en', 'en']]) {
    const rel = `${area}/math/index.md`;
    const abs = path.join(QUARTZ, rel);
    if (!fs.existsSync(abs)) continue;
    const text = fs.readFileSync(abs, 'utf8');
    const a = text.indexOf(HUB_START), b = text.indexOf(HUB_END);
    if (a < 0 || b < a) { M.warnings.push(`${rel}: нет меток блока «Направления» (${HUB_START} … ${HUB_END}) — хаб не тронут`); continue; }
    out.set(rel, `${text.slice(0, a + HUB_START.length)}\n${hubBlock(M, lang)}\n${text.slice(b)}`);
  }
  return out;
}

// ── запись ───────────────────────────────────────────────────────────────────
function generatedPages(area) {
  // страницы прежних сборок с меткой генератора: content/math/<направление>/index.md и <направление>/<тема>.md
  const root = path.join(QUARTZ, area, 'math');
  if (!fs.existsSync(root)) return [];
  return fs.readdirSync(root, { withFileTypes: true })
    .filter((e) => e.isDirectory() && /^[a-z0-9-]+$/.test(e.name) && e.name !== 'db')
    .flatMap((e) => fs.readdirSync(path.join(root, e.name)).filter((f) => f.endsWith('.md')).map((f) => path.join(root, e.name, f)))
    .filter((p) => T.frontField(fs.readFileSync(p, 'utf8'), 'generatedBy') === MARK);
}

function build(M, opts) {
  const pages = new Map();
  // сначала страницы тем (разборка тома): их якоря нужны странице направления и меню
  const deep = new Map();
  M.missingEn = 0;
  for (const d of M.tree.roots) {
    if (!d.deep) continue;
    for (const t of d.sub) {
      const rel = topicRel(d, t);
      const ru = topicPage(d, t, M, 'ru');
      const en = topicPage(d, t, M, 'en');
      M.missingEn += en.missing.length;
      deep.set(t, { ru: { rel, anchors: ru.anchors, errAnchor: ru.errAnchor }, en: { rel, anchors: en.anchors, errAnchor: en.errAnchor } });
      pages.set(`content/${rel}`, ru.text);
      pages.set(`content-en/${rel}`, en.text);
    }
  }
  for (const d of M.tree.roots) {
    pages.set(`content/math/${d.slug}/index.md`, directionPage(d, M, 'ru', deep));
    pages.set(`content-en/math/${d.slug}/index.md`, directionPage(d, M, 'en', deep));
  }
  pages.set(MENU, menuJson(M, opts, deep));
  M.deepTopics = deep.size;
  // хаб: только строка между метками; страница не генерируется, поэтому проверка метки её не касается
  const hub = spliceHub(M);
  let written = 0, same = 0, removed = 0;
  for (const [rel, text] of pages) {
    const abs = path.join(QUARTZ, rel);
    if (fs.existsSync(abs) && fs.readFileSync(abs, 'utf8') === text) { same++; continue; }
    if (fs.existsSync(abs) && rel.endsWith('.md') && T.frontField(fs.readFileSync(abs, 'utf8'), 'generatedBy') !== MARK) {
      fail(`${rel}: страница есть и написана не генератором — не перезаписываю`);
    }
    fs.mkdirSync(path.dirname(abs), { recursive: true });
    fs.writeFileSync(abs, text, 'utf8');
    written++;
  }
  let hubWritten = 0;
  for (const [rel, text] of hub) {
    const abs = path.join(QUARTZ, rel);
    if (fs.readFileSync(abs, 'utf8') === text) continue;
    fs.writeFileSync(abs, text, 'utf8');
    hubWritten++;
  }
  const keep = new Set([...pages.keys()].map((r) => path.join(QUARTZ, r)));
  for (const area of ['content', 'content-en']) {
    for (const p of generatedPages(area)) {
      if (keep.has(p)) continue;
      fs.unlinkSync(p);
      removed++;
      const dir = path.dirname(p);
      if (!fs.readdirSync(dir).length) fs.rmdirSync(dir);
    }
  }
  return { written, same, removed, total: pages.size, hub: hub.size, hubWritten };
}

// ── команды ──────────────────────────────────────────────────────────────────
function main() {
  const argv = process.argv.slice(2);
  const cmd = argv[0];
  if (!['check', 'review', 'build'].includes(cmd)) fail('команды: check | review | build  [--repo <путь>] [--slugs <slugs_en.tsv>]');
  const opt = (k) => { const i = argv.indexOf(k); return i >= 0 ? argv[i + 1] : undefined; };
  const opts = { repo: opt('--repo'), slugs: opt('--slugs') || DEFAULT_SLUGS };
  const M = loadModel(opts);
  const cov = T.coverage(M.tome, M.cites);
  const st = stats(M.tree);
  console.log(`дерево: ${plural(st.dirs, 'направление', 'направления', 'направлений')}, ${nTopics(st.lv2)}, ${nSubs(st.leaves)}`);
  console.log(`том: страниц в дереве ${cov.chIn} из ${M.tome.chapters.size} (главы и введение);`
    + ` разделов в дереве ${cov.h2in} из ${cov.h2all}, вне дерева ${cov.h2out}`);
  const c = M.citations;
  console.log(`файлы: ведомость — ${c.ledgerMissing ? 'нет в git' : `${c.ledger} записей, у ${c.located} место в тексте, ${c.chapterOnly} — на главу`}`
    + `${c.notInBuild ? `, ${c.notInBuild} файлов вне сборки` : ''}; упоминаний в тексте — ${c.scan}; отметок из сносок перенесено к ссылкам на них — ${c.viaFootnote}`);
  console.log(`английский том: ${plural(M.en.pages, 'страница', 'страницы', 'страниц')} в паре, строй разделов совпал у ${M.en.matched}`);
  for (const r of cov.rows) {
    if (!r.cited) console.log(`  глава ${r.ch.id} не взята ни в одну подтему`);
    if (r.missing.length) console.log(`  ${r.ch.id}: не размещено — ${r.missing.map((x) => `«${T.pretty(x.h.text)}»`).join('; ')}`);
  }
  for (const w of M.warnings) console.log(`предупреждение: ${w}`);
  for (const e of M.errors) console.log(`ОШИБКА ${e}`);
  if (M.errors.length) process.exit(1);
  if (cmd === 'review') for (const f of writeReview(M, cov)) console.log(`записано: ${f}`);
  if (cmd === 'build') {
    const before = M.warnings.length;
    const r = build(M, opts);
    for (const w of M.warnings.slice(before)) console.log(`предупреждение: ${w}`);
    console.log(`сборка: ${r.total} файлов (страницы направлений и тем RU/EN, ${MENU}); записано ${r.written}, без изменений ${r.same}, удалено прежних ${r.removed}`);
    console.log(`разборка тома: страниц тем ${M.deepTopics} (на язык)${M.missingEn ? `; английских разделов без пары ${M.missingEn}` : ''}; блок «Направления» в хабе: меток ${r.hub} из 2, обновлено ${r.hubWritten}`);
  }
}

main();
