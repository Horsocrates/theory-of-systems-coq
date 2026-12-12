#!/usr/bin/env node
// branch.cjs — меню раздела сайта по его описанию site/<раздел>/taxonomy.yaml в репозитории формализации (образец —
// site/logic/taxonomy.yaml): обзор (страница hub, её разделы второго уровня — пункты якорями), группы страниц раздела,
// срез базы формализации /db/<раздел>/ (страницы среза пишет math-cards.cjs build).
// Пункт группы — страница (page, page_en) и/или вложенные пункты (pages); у группы со страницей и pages
// ссылка ведёт на страницу, вложенные — её подпункты (образец — site/architecture-of-reasoning/taxonomy.yaml).
// Уровней не больше трёх: группа → пункт → подпункт.
// Слово автора 37-А (09.12.2026): дерево меню /logic/ — Обзор · Законы Логики · Философия · Код формализации.
// Раздел «Математика» собирает своё меню сам (topics.cjs build: направления и том).
//
//   node tools/math/branch.cjs check [раздел]   сверяет описание со страницами (русскими и английскими)
//   node tools/math/branch.cjs build [раздел]   пишет content/<раздел>/menu.json (section-menu/1, site/math/MENU.md)
//                                               и список меню разделов content/menus.json (section-menus/1)
//   [--repo <репозиторий формализации>]  (как у math-cards.cjs: иначе TOS_REPO или папка рядом)
//   [--slugs <slugs_en.tsv>]            таблица адресов прода (regulus_app/scripts/slugs_en.tsv)
// Без имени раздела — все разделы из branches.cjs, кроме «Математики».
'use strict';
const fs = require('fs');
const path = require('path');
const YAML = require('yaml');
const T = require('./tome.cjs');
const B = require('./branches.cjs');

const QUARTZ = B.QUARTZ;
const DEFAULT_REPO = path.resolve(QUARTZ, '..', 'OneDrive', 'Desktop', 'theory-of-systems-coq');
const OWN = B.BRANCHES.filter((b) => b.slug !== 'math').map((b) => b.slug);

function fail(msg) { console.error(`branch: ${msg}`); process.exit(1); }

function readPage(root, rel) {
  const abs = path.join(QUARTZ, root, rel);
  if (!fs.existsSync(abs)) return null;
  const text = fs.readFileSync(abs, 'utf8');
  return { title: T.frontField(text, 'title') || '', heads: T.readPage(text).all.filter((h) => h.level === 2) };
}

// Описание раздела и его страницы; errors — чего нет, warnings — что расходится между языками.
function loadBranch(repoPath, slug) {
  const rel = `site/${slug}/taxonomy.yaml`;
  const abs = path.join(repoPath, rel);
  if (!fs.existsSync(abs)) fail(`${rel} не найден в ${repoPath}`);
  const cfg = YAML.parse(fs.readFileSync(abs, 'utf8'));
  const errors = [];
  const warnings = [];
  const page = (p) => {
    const ru = { rel: `${slug}/${p.page}`, ...(readPage('content', `${slug}/${p.page}`) || {}) };
    if (!ru.heads) errors.push(`content/${ru.rel}: страницы нет`);
    let en = null;
    if (p.page_en) {
      en = { rel: `${slug}/${p.page_en}`, ...(readPage('content-en', `${slug}/${p.page_en}`) || {}) };
      if (!en.heads) { errors.push(`content-en/${en.rel}: страницы нет`); en = null; }
    }
    return { ru, en, title: { ru: (p.title && p.title.ru) || ru.title || p.page, en: (p.title && p.title.en) || (en && en.title) || '' } };
  };
  if (!cfg.hub || !cfg.hub.page) errors.push(`${rel}: нет hub.page — страницы обзора`);
  const hub = cfg.hub ? page(cfg.hub) : null;
  if (hub && hub.en && hub.ru.heads && hub.en.heads.length !== hub.ru.heads.length) {
    warnings.push(`обзор: разделов у русской страницы ${hub.ru.heads.length}, у английской ${hub.en.heads.length} — английские пункты меню без якорей`);
  }
  // пункт меню: page — его страница (адрес пункта; без неё пункт — заголовок группы), pages — вложенные пункты;
  // уровней не больше трёх: группа → пункт → подпункт (site/math/MENU.md)
  const node = (p, depth) => {
    if (depth > 3) errors.push(`${rel}: пункт «${p.page || (p.title && p.title.ru) || '?'}» — глубже трёх уровней меню`);
    const pg = p.page ? page(p) : null;
    return { page: pg, title: pg ? pg.title : (p.title || { ru: '', en: '' }), children: (p.pages || []).map((c) => node(c, depth + 1)) };
  };
  const groups = (cfg.groups || []).map((g, i) => ({ id: g.id || `${g.pages ? 'group' : 'page'}-${i + 1}`, ...node(g, 1) }));
  const db = cfg.db ? {
    title: cfg.db.title || { ru: 'Код формализации', en: 'Formalization code' },
    nodes: (cfg.db.nodes || []).map((n) => ({ slug: n.slug || '', title: n.title || { ru: n.section, en: n.section } })),
  } : null;
  return { slug, rel, cfg, hub, groups, db, errors, warnings };
}

function menuJson(Bx, slugs) {
  const kit = B.menuKit(slugs, Bx.warnings);
  const { ruUrl, enUrl, entry } = kit;
  const nodeEntry = (n) => entry(n.title.ru, n.title.en, n.page ? ruUrl(n.page.ru.rel) : null,
    n.page && n.page.en ? enUrl(n.page.en.rel) : null, n.children.map(nodeEntry));
  const groups = [];
  // обзор: страница hub и её разделы второго уровня; английские якоря — по порядку разделов, когда их столько же
  const h = Bx.hub;
  const pairEn = h.en && h.en.heads.length === h.ru.heads.length;
  const anchors = h.ru.heads.map((x, i) => entry(T.pretty(x.text), pairEn ? T.pretty(h.en.heads[i].text) : '',
    ruUrl(h.ru.rel, x.id), h.en ? enUrl(h.en.rel, pairEn ? h.en.heads[i].id : undefined) : null));
  const hubTitle = (Bx.cfg.hub && Bx.cfg.hub.title) || { ru: 'Обзор', en: 'Overview' };
  groups.push({ id: 'overview', ...entry(hubTitle.ru, hubTitle.en, ruUrl(h.ru.rel), h.en ? enUrl(h.en.rel) : null, anchors) });
  for (const g of Bx.groups) groups.push({ id: g.id, ...nodeEntry(g) });
  // срез базы: корень /db/<раздел>/ — сама группа, страницы узлов — её пункты
  if (Bx.db) {
    const base = `${B.DB}/${Bx.slug}`;
    const items = Bx.db.nodes.filter((n) => n.slug).map((n) => entry(n.title.ru, n.title.en, ruUrl(`${base}/${n.slug}.md`), enUrl(`${base}/${n.slug}.md`)));
    groups.push({ id: 'db', ...entry(Bx.db.title.ru, Bx.db.title.en, ruUrl(`${base}/index.md`), enUrl(`${base}/index.md`), items) });
  }
  kit.finish();
  const data = B.menuData(kit, { section: Bx.slug, source: `${Bx.rel} + content/${Bx.slug} (tools/math/branch.cjs build)`,
    title: Bx.cfg.title || { ru: Bx.slug, en: Bx.slug }, hubRel: h.ru.rel, groups });
  // английский адрес обзора — по английской странице (у неё может быть другое имя)
  if (h.en) data.url_en = enUrl(h.en.rel);
  return `${JSON.stringify(data, null, 2)}\n`;
}

function writeIfChanged(rel, text) {
  const abs = path.join(QUARTZ, rel);
  if (fs.existsSync(abs) && fs.readFileSync(abs, 'utf8') === text) return false;
  fs.mkdirSync(path.dirname(abs), { recursive: true });
  fs.writeFileSync(abs, text);
  return true;
}

function main() {
  const a = process.argv.slice(2);
  const opt = (k) => { const i = a.indexOf(k); return i >= 0 ? a[i + 1] : undefined; };
  const cmd = a[0];
  if (!['check', 'build'].includes(cmd)) fail('команда: check | build [раздел] [--repo …] [--slugs …]');
  const named = a.slice(1).filter((x, i, all) => !x.startsWith('--') && !(i > 0 && all[i - 1].startsWith('--')));
  const list = named.length ? named : OWN;
  for (const s of list) if (!OWN.includes(s)) fail(`раздел «${s}»: нет в branches.cjs (или его меню пишет topics.cjs)`);
  const repoPath = path.resolve(opt('--repo') || process.env.TOS_REPO || DEFAULT_REPO);
  const slugs = opt('--slugs') || B.DEFAULT_SLUGS;
  let bad = 0;
  for (const slug of list) {
    const Bx = loadBranch(repoPath, slug);
    for (const e of Bx.errors) console.log(`✗ ${slug}: ${e}`);
    if (Bx.errors.length) { bad++; continue; }
    const text = menuJson(Bx, slugs);
    const count = (es) => es.reduce((s, e) => s + 1 + count(e.items || []), 0);
    const n = count(JSON.parse(text).groups);
    if (cmd === 'build') {
      const w = writeIfChanged(`content/${slug}/menu.json`, text);
      console.log(`${slug}: меню — групп ${JSON.parse(text).groups.length}, пунктов ${n}; content/${slug}/menu.json ${w ? 'записан' : 'без изменений'}`);
    } else console.log(`${slug}: описание сходится со страницами; меню — пунктов ${n}`);
    for (const w of Bx.warnings) console.log(`  · ${w}`);
  }
  if (cmd === 'build' && !bad) {
    const w = writeIfChanged(B.MENUS, B.menusJson());
    console.log(`список меню разделов: ${B.MENUS} ${w ? 'записан' : 'без изменений'}`);
  }
  if (bad) process.exit(1);
}

main();
