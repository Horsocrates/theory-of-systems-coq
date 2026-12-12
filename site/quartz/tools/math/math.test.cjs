// math.test.cjs — проверки разбора .v (coq.cjs) и карточек (cards.cjs). Запуск: node --test tools/math/
'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const coq = require('./coq.cjs');
const cards = require('./cards.cjs');
const render = require('./render.cjs');

test('blank: комментарии (вложенные, со строкой внутри) и строки — пробелы, переводы строк на месте', () => {
  const src = 'A (* x (* y *) "*)" z *) B\n"Qed." (* \n *) C';
  const { code, comments } = coq.blank(src);
  assert.equal(code.length, src.length);
  assert.equal(code.split('\n').length, src.split('\n').length);
  assert.ok(!code.includes('Qed'));
  assert.ok(code.startsWith('A ') && code.includes(' B') && code.endsWith(' C'));
  assert.equal(comments.length, 2);
});

test('headline: рамка из комментариев, имя файла и разделители срезаются', () => {
  const box = '(* ========== *)\n(* Foo.v — Process limits as roles *)\n(* ========== *)\nDefinition x := 1.';
  assert.equal(coq.parse(box, 'Foo.v').headline, 'Process limits as roles');
  const doc = '(** * Foo.v: Something *)\n';
  assert.equal(coq.parse(doc, 'Foo.v').headline, 'Something');
  const word = '(* Foo as a system *)';
  assert.equal(coq.parse(word, 'Foo.v').headline, 'Foo as a system');
  const late = 'Require Import X.\n(* not a header *)';
  assert.equal(coq.parse(late, 'Foo.v').headline, '');
});

test('parse: объявления с модификаторами и атрибутами, аксиомы, посылки, счёт', () => {
  const src = [
    'From ToS Require Import A B.',
    'Require Export Stdlib.QArith.',
    '#[global] Instance inst_x : C := {}.',
    'Local Definition d := 1.',
    'Program Fixpoint f (n : nat) : nat := n.',
    'Axiom ax1 : True.',
    'Parameters (p q : nat) (r : bool).',
    'Section S.',
    'Variables a b : nat.',
    'Hypothesis H : a = b.',
    'Context `{X}.',
    'Lemma l1 : True. Proof. exact I. Qed.',
    'Theorem t1 : True. Proof. exact I. Defined.',
    '(* Lemma hidden : False. Admitted. *)',
    'Lemma l2 : True. Admitted.',
    'End S.',
  ].join('\n');
  const p = coq.parse(src, 'X.v');
  const names = p.decls.map((d) => `${d.kind}:${d.name}`);
  assert.deepEqual(names, ['Instance:inst_x', 'Definition:d', 'Fixpoint:f', 'Axiom:ax1', 'Parameters:p', 'Parameters:q', 'Parameters:r', 'Lemma:l1', 'Theorem:t1', 'Lemma:l2']);
  assert.deepEqual(p.axioms.map((a) => a.name), ['ax1', 'p', 'q', 'r']);
  assert.equal(p.premises, 4);
  assert.deepEqual(p.counts, { qed: 1, defined: 1, admitted: 1, abort: 0 });
  assert.equal(p.decls.find((d) => d.name === 'l1').line, 12);
  assert.equal(p.lines, 16);
  assert.deepEqual(p.imports, [
    { root: 'ToS', mod: 'A', mode: 'Import' }, { root: 'ToS', mod: 'B', mode: 'Import' },
    { root: null, mod: 'Stdlib.QArith', mode: 'Export' },
  ]);
});

test('makeResolver: суффикс внутри корня, префикс корня без From, внешние', () => {
  const roots = new Map([['ToS', 'src'], ['ToS_Arch', 'Architecture_of_Reasoning']]);
  const files = ['src/Core.v', 'src/stdlib/TMap.v', 'src/foundation/TMap.v', 'Architecture_of_Reasoning/Arch.v'].map((path) => ({ path }));
  const r = coq.makeResolver(roots, files);
  assert.equal(r({ root: 'ToS', mod: 'Core' }).index, 0);
  assert.equal(r({ root: 'ToS', mod: 'stdlib.TMap' }).index, 1);
  const amb = r({ root: 'ToS', mod: 'TMap' });
  assert.equal(amb.ambiguous, true);
  assert.equal(r({ root: null, mod: 'ToS.foundation.TMap' }).index, 2);
  assert.equal(r({ root: 'ToS_Arch', mod: 'Arch' }).index, 3);
  assert.deepEqual(r({ root: null, mod: 'Stdlib.QArith' }), { internal: false, name: 'Stdlib.QArith' });
  assert.equal(r({ root: 'ToS', mod: 'Missing' }).index, null);
});

const CARD = `---
file: "src/A.v"
status: audited
title: "Заголовок"
summary: "Кратко"
tags: [AI, "#DataCompression"]
key: [thm]
audit:
  date: "2026-12-08"
  models: ["Claude Opus 5.5", "GPT-5.1"]
  blob: "0123456789abcdef0123456789abcdef01234567"
---

<!-- служебный комментарий -->

## О чём файл

Текст.

\`\`\`
## не заголовок внутри кода
\`\`\`

## Главное

- пункт

## About the file

Text.
`;

test('parseCard: поля, разделы, блок кода не режет разделы', () => {
  const c = cards.parseCard(CARD, 'src/A.v');
  assert.deepEqual(c.errors, []);
  assert.deepEqual(c.warnings, []);
  assert.equal(c.fm.status, 'audited');
  assert.deepEqual(c.fm.tags, ['AI', 'DataCompression']);
  assert.equal(c.fm.audit.blob, '0123456789abcdef0123456789abcdef01234567');
  assert.deepEqual(c.fm.audit.models, ['Claude Opus 5.5', 'GPT-5.1']);
  // модели строкой — через запятую (пробелы внутри имён сохраняются); прежнее поле by — одна модель
  const str = cards.parseCard(CARD.replace('["Claude Opus 5.5", "GPT-5.1"]', '"Claude Opus 5.5, Gemini 3"'), 'src/A.v');
  assert.deepEqual(str.fm.audit.models, ['Claude Opus 5.5', 'Gemini 3']);
  const legacy = cards.parseCard(CARD.replace('models: ["Claude Opus 5.5", "GPT-5.1"]', 'by: "Claude Opus 5.5"'), 'src/A.v');
  assert.deepEqual(legacy.fm.audit.models, ['Claude Opus 5.5']);
  assert.ok(c.sections.ru.about.includes('## не заголовок внутри кода'));
  assert.equal(c.sections.ru.highlights, '- пункт');
  assert.equal(c.sections.en.about, 'Text.');
  assert.equal(c.sections.ru.zfc, undefined);
});

test('parseCard: ошибки стандарта', () => {
  const bad = cards.parseCard('---\nstatus: audited\naudit:\n  blob: 12345\n---\n## Лишний раздел\n', 'src/A.v');
  assert.ok(bad.errors.some((e) => e.includes('числ')));
  assert.ok(bad.errors.some((e) => e.includes('audit.date')));
  assert.ok(bad.errors.some((e) => e.includes('audit.models')));
  assert.ok(bad.errors.some((e) => e.includes('Лишний раздел')));
  const none = cards.parseCard('просто текст', 'src/A.v');
  assert.ok(none.errors.some((e) => e.includes('блока полей')));
});

test('parseTaxonomy и validateCard: метки, slug, зарезервированные адреса', () => {
  const tax = cards.parseTaxonomy(`
- tag: AI
  title: { ru: "ИИ", en: "AI" }
  sub:
    - tag: DataCompression
      title: { ru: "Сжатие", en: "Compression" }
- tag: Src
  title: { ru: "x", en: "x" }
`, ['src', 'assets']);
  assert.equal(tax.byTag.get('datacompression').slug, 'data-compression');
  assert.equal(tax.byTag.get('datacompression').parent.tag, 'AI');
  assert.ok(tax.errors.some((e) => e.includes('занят')));
  const card = cards.parseCard(CARD.replace('[AI, "#DataCompression"]', '[AI, Unknown]'), 'src/A.v');
  const entry = { parsed: { decls: [{ name: 'other' }] } };
  const r = cards.validateCard(card, { entry, tax, ref: 'main' });
  assert.ok(r.errors.some((e) => e.includes('#Unknown')));
  assert.ok(r.warnings.some((w) => w.includes('thm')));
});

test('validateCard: ссылки на карточки — адрес базы db, файл есть в сборке', () => {
  const tax = cards.parseTaxonomy('- tag: AI\n  title: { ru: "ИИ", en: "AI" }\n- tag: DataCompression\n  title: { ru: "С", en: "C" }\n', ['src']);
  const links = 'См. [[math/src/B.v.md|B.v]], [[db/src/c.v.md|C.v]], [[db/src/Nope.v|Nope]], [[math/db/src/c.v.md|old]], [[src/E.v.md|E]], '
    + '[[math/index|Математика]], [[math/Том Математика/01 Часть|I]] и `[[math/src/D.v.md]]`.';
  const card = cards.parseCard(CARD.replace('Текст.', links), 'src/A.v');
  const entry = { parsed: { decls: [{ name: 'thm' }] } };
  const known = new Set(['src/a.v', 'src/c.v']);
  const r = cards.validateCard(card, { entry, tax, ref: 'main', has: (p) => known.has(p.toLowerCase()), roots: new Set(['src']) });
  const linkErr = r.errors.filter((e) => e.includes('[['));
  assert.equal(linkErr.length, 4, linkErr.join('\n'));
  assert.ok(linkErr.some((e) => e.includes('[[math/src/B.v.md]]') && e.includes('[[db/src/B.v.md]]')));
  assert.ok(linkErr.some((e) => e.includes('src/Nope.v') && e.includes('нет в сборке')));
  assert.ok(linkErr.some((e) => e.includes('[[math/db/src/c.v.md]]') && e.includes('[[db/src/c.v.md]]')));
  assert.ok(linkErr.some((e) => e.includes('[[src/E.v.md]]') && e.includes('[[db/src/E.v.md]]')));
});

test('parseTaxonomy: дерево любой глубины, slug занят на любой глубине', () => {
  const tax = cards.parseTaxonomy(`
- tag: Discrete
  title: { ru: "Дискретная математика", en: "Discrete Mathematics" }
  sub:
    - tag: Graph
      title: { ru: "Графы", en: "Graphs" }
      sub:
        - tag: Planar
          title: { ru: "Планарные", en: "Planar" }
        - tag: Assets
          title: { ru: "x", en: "x" }
- tag: FixedPoint
  title: { ru: "Неподвижные точки", en: "Fixed Points" }
`, ['src', 'assets']);
  const planar = tax.byTag.get('planar');
  assert.equal(planar.depth, 3);
  assert.deepEqual(cards.ancestry(planar).map((n) => n.tag), ['Discrete', 'Graph', 'Planar']);
  assert.deepEqual(cards.subtree(tax.byTag.get('discrete')).map((n) => n.tag), ['Discrete', 'Graph', 'Planar', 'Assets']);
  assert.deepEqual(tax.all.map((n) => n.tag), ['Discrete', 'Graph', 'Planar', 'Assets', 'FixedPoint']);
  assert.ok(tax.errors.some((e) => e.includes('#Assets') && e.includes('занят')));
  assert.equal(tax.errors.length, 1);
});

test('parseArgs: --model повторяется и делится по запятой в stamp', () => {
  const { parseArgs } = require('./math-cards.cjs');
  const o = parseArgs(['stamp', 'src/A.v', '--model', 'Claude Opus 5.5', '--model=GPT-5.1', '--worktree']);
  assert.deepEqual(o.model, ['Claude Opus 5.5', 'GPT-5.1']);
  assert.equal(o.worktree, true);
  assert.deepEqual(cards.toNames(o.model.join(', '), 'x', []), ['Claude Opus 5.5', 'GPT-5.1']);
});

test('render: экранирование Markdown и HTML', () => {
  assert.equal(render.escMd('a_b #tag [[x]] $y$ | z'), 'a\\_b \\#tag \\[\\[x\\]\\] \\$y\\$ \\| z');
  assert.equal(render.escHtml('<a href="x">&</a>'), '&lt;a href=&quot;x&quot;&gt;&amp;&lt;/a&gt;');
  assert.equal(render.plural(1, ['файл', 'файла', 'файлов']), 'файл');
  assert.equal(render.plural(3, ['файл', 'файла', 'файлов']), 'файла');
  assert.equal(render.plural(12, ['файл', 'файла', 'файлов']), 'файлов');
});
