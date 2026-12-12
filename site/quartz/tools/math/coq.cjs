// coq.cjs — разбор файла .v без компиляции: комментарии, строка заголовка, объявления, счёт Qed,
// посылки секций, импорты. Комментарии заменяются пробелами (переводы строк сохраняются), поэтому
// номера строк в разобранном тексте совпадают с исходными.
'use strict';

// Объявления, которые идут в список «Определения и утверждения».
const STATEMENT_KINDS = ['Theorem', 'Lemma', 'Corollary', 'Proposition', 'Fact', 'Remark', 'Example', 'Property'];
const DEFINITION_KINDS = ['Definition', 'Fixpoint', 'CoFixpoint', 'Function', 'Inductive', 'CoInductive', 'Variant',
  'Record', 'Structure', 'Class', 'Instance', 'Ltac'];
const AXIOM_KINDS = ['Axiom', 'Axioms', 'Parameter', 'Parameters', 'Conjecture'];
const PREMISE_KINDS = ['Variable', 'Variables', 'Hypothesis', 'Hypotheses', 'Context'];
const PLURAL_KINDS = new Set(['Axioms', 'Parameters', 'Variables', 'Hypotheses']);
const KIND_GROUP = new Map([
  ...STATEMENT_KINDS.map((k) => [k, 'statement']),
  ...DEFINITION_KINDS.map((k) => [k, 'definition']),
  ...AXIOM_KINDS.map((k) => [k, 'axiom']),
  ...PREMISE_KINDS.map((k) => [k, 'premise']),
]);

// Пропуск строки Coq ("..." с удвоенной кавычкой внутри) от позиции открывающей кавычки; возвращает позицию после неё.
function skipString(src, i) {
  let j = i + 1;
  while (j < src.length) {
    if (src[j] === '"') {
      if (src[j + 1] === '"') { j += 2; continue; }
      return j + 1;
    }
    j++;
  }
  return j;
}

// Комментарии и содержимое строк -> пробелы (переводы строк остаются). Возвращает код и список комментариев.
function blank(src) {
  const out = [];
  const comments = [];
  let i = 0;
  let last = 0;
  const n = src.length;
  const spaces = (s) => s.replace(/[^\n]/g, ' ');
  while (i < n) {
    const c = src[i];
    if (c === '(' && src[i + 1] === '*') {
      let j = i + 2;
      let depth = 1;
      while (j < n && depth > 0) {
        if (src[j] === '(' && src[j + 1] === '*') { depth++; j += 2; }
        else if (src[j] === '*' && src[j + 1] === ')') { depth--; j += 2; }
        else if (src[j] === '"') j = skipString(src, j);
        else j++;
      }
      out.push(src.slice(last, i), spaces(src.slice(i, j)));
      comments.push({ start: i, end: j, text: src.slice(i, j) });
      i = last = j;
      continue;
    }
    if (c === '"') {
      const j = skipString(src, i);
      out.push(src.slice(last, i), '"', spaces(src.slice(i + 1, Math.max(i + 1, j - 1))), j > i + 1 ? '"' : '');
      i = last = j;
      continue;
    }
    i++;
  }
  out.push(src.slice(last));
  return { code: out.join(''), comments };
}

function lineStarts(text) {
  const starts = [0];
  for (let i = 0; i < text.length; i++) if (text.charCodeAt(i) === 10) starts.push(i + 1);
  return starts;
}

function lineOf(starts, offset) {
  let lo = 0;
  let hi = starts.length - 1;
  while (lo < hi) {
    const mid = (lo + hi + 1) >> 1;
    if (starts[mid] <= offset) lo = mid; else hi = mid - 1;
  }
  return lo + 1;
}

// Строка заголовка: первая содержательная строка в блоке комментариев в начале файла (один комментарий
// или «рамка» из комментариев по строке), без имени файла.
function headline(src, comments, fileName) {
  const base = fileName.replace(/\.v$/, '');
  const esc = (s) => s.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
  // «Name.v — …», «Name.v: …», «Name — …»; слово-имя без разделителя («Distinction as …») не трогаем
  const nameRe = new RegExp(`^${esc(base)}(?:\\.v\\s*(?:[—–:]+|-{1,2})?|\\s*(?:[—–:]+|-{1,2}))\\s*`, 'i');
  let pos = 0;
  for (const c of comments) {
    if (src.slice(pos, c.start).trim() !== '') break; // перед комментарием уже код
    pos = c.end;
    const lines = c.text.replace(/^\(\*+/, '').replace(/\*+\)$/, '').split('\n');
    for (const raw of lines) {
      let s = raw.replace(/^[\s*]+/, '').replace(/[\s*]+$/, '');
      if (!s || /^[=\-*~_#.]+$/.test(s)) continue;
      s = s.replace(nameRe, '').replace(/^[—–:\-\s]+/, '').trim();
      if (!s || /^[=\-*~_#.]+$/.test(s)) continue;
      if (s.length > 200) s = s.slice(0, 200).replace(/\s+\S*$/, '') + '…';
      return s;
    }
  }
  return '';
}

const DECL_RE = new RegExp(
  '^[ \\t]*(?:#\\[[^\\]\\n]*\\][ \\t]*)?(?:(?:Local|Global|Polymorphic|Monomorphic|Program|Private|Cumulative|NonCumulative)[ \\t]+)*'
  + `(${[...KIND_GROUP.keys()].join('|')})\\b([^\\n]*)`, 'gm');
const NAME_RE = /^[ \t]*([A-Za-z_][\w']*)/;

// Имена после Axioms/Parameters/Variables: «a b c : T» или «(a : T) (b : U)».
function pluralNames(rest) {
  const names = [];
  const paren = rest.match(/\(([^():]+):/g);
  if (paren && /^\s*\(/.test(rest)) {
    for (const p of paren) for (const w of p.slice(1, -1).trim().split(/\s+/)) if (/^[A-Za-z_][\w']*$/.test(w)) names.push(w);
    return names;
  }
  const head = rest.split(':')[0];
  for (const w of head.trim().split(/\s+/)) if (/^[A-Za-z_][\w']*$/.test(w)) names.push(w);
  return names;
}

const REQ_RE = /(?:^|[\s.])(?:From\s+([A-Za-z_][\w.']*)\s+)?Require(?:\s+(Import|Export))?\s+([\s\S]*?)\.(?=\s|$)/g;

// Разбор файла: src — текст (LF), fileName — имя файла для строки заголовка.
function parse(src, fileName) {
  src = src.replace(/^﻿/, '').replace(/\r\n?/g, '\n');
  const { code, comments } = blank(src);
  const starts = lineStarts(code);
  const decls = [];
  const axioms = [];
  let premises = 0;
  DECL_RE.lastIndex = 0;
  for (let m; (m = DECL_RE.exec(code));) {
    const kind = m[1];
    const group = KIND_GROUP.get(kind);
    const line = lineOf(starts, m.index + m[0].indexOf(kind));
    const rest = m[2];
    const plural = PLURAL_KINDS.has(kind);
    if (group === 'premise') { premises += plural ? Math.max(1, pluralNames(rest).length) : 1; continue; }
    if (group === 'axiom') {
      const names = plural ? pluralNames(rest) : [(rest.match(NAME_RE) || [])[1]].filter(Boolean);
      for (const name of names) { axioms.push({ kind, name, line }); decls.push({ kind, group, name, line }); }
      continue;
    }
    const nm = rest.match(NAME_RE);
    if (!nm) continue; // анонимный Instance и т. п.
    decls.push({ kind, group, name: nm[1], line });
  }
  const count = (re) => (code.match(re) || []).length;
  const counts = {
    qed: count(/(?<![\w'.])Qed\s*\./g),
    defined: count(/(?<![\w'.])Defined\s*\./g),
    admitted: count(/(?<![\w'.])Admitted\s*\./g),
    abort: count(/(?<![\w'.])Abort\b/g),
  };
  const imports = [];
  REQ_RE.lastIndex = 0;
  for (let m; (m = REQ_RE.exec(code));) {
    const root = m[1] || null;
    const mode = m[2] || 'Require';
    for (const mod of m[3].split(/\s+/).filter(Boolean)) {
      if (!/^[A-Za-z_][\w.']*$/.test(mod)) continue;
      imports.push({ root, mod, mode });
    }
  }
  const lines = src.length === 0 ? 0 : src.split('\n').length - (src.endsWith('\n') ? 1 : 0);
  return { headline: headline(src, comments, fileName), decls, axioms, premises, counts, imports, lines };
}

// Разрешение импортов в файлы сборки. roots: Map логический корень -> папка; files: [{path}] из _CoqProject.
function makeResolver(roots, files) {
  const byRoot = new Map(); // корень -> Map(последний сегмент -> [{rel, index}])
  files.forEach((f, index) => {
    for (const [root, dir] of roots) {
      const prefix = dir.replace(/\/$/, '') + '/';
      if (!f.path.startsWith(prefix)) continue;
      const rel = f.path.slice(prefix.length).replace(/\.v$/, '').split('/').join('.');
      const last = rel.split('.').pop();
      if (!byRoot.has(root)) byRoot.set(root, new Map());
      const m = byRoot.get(root);
      if (!m.has(last)) m.set(last, []);
      m.get(last).push({ rel, index });
    }
  });
  function within(root, qualid) {
    const m = byRoot.get(root);
    if (!m) return null;
    const cands = (m.get(qualid.split('.').pop()) || []).filter((c) => c.rel === qualid || c.rel.endsWith('.' + qualid));
    if (!cands.length) return { index: null, ambiguous: false };
    const exact = cands.find((c) => c.rel === qualid);
    if (exact) return { index: exact.index, ambiguous: false };
    return { index: cands[0].index, ambiguous: cands.length > 1, candidates: cands.map((c) => c.index) };
  }
  // -> { internal: true, index, ambiguous } | { internal: false, name }
  return function resolve(imp) {
    let root = imp.root;
    let mod = imp.mod;
    if (!root) {
      for (const r of roots.keys()) {
        if (mod.startsWith(r + '.')) { root = r; mod = mod.slice(r.length + 1); break; }
      }
    }
    if (root && roots.has(root)) {
      const r = within(root, mod);
      return { internal: true, root, mod, ...r };
    }
    return { internal: false, name: root ? `${root}.${mod}` : mod };
  };
}

module.exports = { parse, blank, headline, makeResolver, KIND_GROUP, STATEMENT_KINDS, DEFINITION_KINDS, AXIOM_KINDS };
