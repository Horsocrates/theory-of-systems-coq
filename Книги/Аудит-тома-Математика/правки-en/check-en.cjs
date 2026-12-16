#!/usr/bin/env node
// check-en.cjs — сверка английских страниц с русскими после правок порции (чат «Английские страницы: правки аудита»).
//
//   node "Книги/Аудит-тома-Математика/правки-en/check-en.cjs" [--portion 01|02|03|04|05|06|07|08|09|10|11 (по умолчанию 11)] [--page <часть пути EN>] [-v]
//
// Только читает. Ничего не пишет ни в одну копию.
// Хранилище — папка на три уровня выше этого файла (или TOS_REPO); копия сайта — C:/Users/abary/quartz-put-mudrosti
// (или QUARTZ_DIR). Английская страница берётся из обеих копий: site/quartz/content-en/… и <копия сайта>/content-en/…;
// русская — по полю translationOf из site/quartz/content/….
//
// Для страницы в режиме full сверяются:
//   1. имена в обратных кавычках (файлы и объявления — тем же способом, что tools/math/translation-check.cjs);
//   2. числа у Qed (многомножество чисел перед «Qed») и все числа в сносках (по каждой сноске отдельно);
//   3. число сносок, заголовков, выносных формул ($$…$$), строк таблиц;
//   4. обе копии английской страницы одинаковы;
//   5. запрещённых слов нет (в тексте без обратных кавычек, имён файлов .v и адресов ссылок);
//   6. sourceBlob = хеш нынешней русской страницы (как git hash-object, концы строк LF).
// Дополнительно (не ошибка, а сведение): имена, которых нет ни в одном .v файле src/ и Architecture_of_Reasoning/,
// — отдельно для английской и для русской страницы.
// Для страницы в режиме lines (точечные задачи) сверяются только названные пары строк: имена и числа строки.
// Код выхода: 0 — всё сошлось; 1 — есть расхождения (каждое печатается). Намеренные отличия перечислены в ALLOW.

'use strict';
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');

const REPO = path.resolve(process.env.TOS_REPO || path.join(__dirname, '..', '..', '..'));
const QUARTZ = path.resolve(process.env.QUARTZ_DIR || 'C:/Users/abary/quartz-put-mudrosti');
const EN_REPO = path.join(REPO, 'site', 'quartz', 'content-en');
const RU_REPO = path.join(REPO, 'site', 'quartz', 'content');
const EN_WORK = path.join(QUARTZ, 'content-en');
const RU_WORK = path.join(QUARTZ, 'content');

// ---------- страницы порций
const V = 'math/Volume/';
const PORTIONS = {
  '01': [
    { en: 'Library/Formalization.md', mode: 'lines', copiesMayDiffer: true, lines: [
      ['*Count taken on', '*Счёт — по ветке'],
      ['- on the same classes the excluded middle', '- на тех же классах исключённое третье'],
      ['- for nondecreasing bounded streams', '- для неубывающих ограниченных потоков'],
      ['- the undecidable side is fenced off', '- неразрешимую сторону отгораживает'],
      ['| The zeta function is a process', '| Дзета-функция — процесс'],
      ['- **Two theorems of the stability of identity**', '- **Две теоремы устойчивости тождества**'],
      ['- **Dynamics**', '- **Динамика**'],
      ['- **Knowability in principle**', '- **Познаваемость в принципе**'],
      ['- **The root and the synthesis of the branch**', '- **Корень и синтез ветви**'],
      ['- **The rungs of representation and the two paths of untruth**', '- **Ступени представления и два пути не-правды**'],
      ['- **Pointing is not yet access**', '- **Указание — ещё не доступ**'],
      ['- **The ladder of questions, the root', '- **Лестница вопросов, корень'],
      ['- **Comparison in the model**', '- **Сравнение в модели**'],
    ] },
    { en: 'architecture-of-reasoning/Paradox Catalog/Defective Paradoxes/Grandfather Paradox.md', mode: 'full', copiesMayDiffer: true },
    { en: V + '02 Natural Numbers/01 Primacy of One.md', mode: 'lines', lines: [['[^4]:', '[^4]:']] },
    { en: V + '02 Natural Numbers/05 Structural Path Number as Position in a System.md', mode: 'full' },
    { en: V + '19 Nonstandard Analysis over Processes/07 Synthesis Map of Mathematics Beyond the Boundary.md', mode: 'lines', lines: [
      ['registry of set-theoretic assumptions', 'реестре теоретико-множественных допущений'],
      ['[^3]:', '[^3]:'],
      ['This is the same finitization boundary', 'Это та же граница финитизации'],
    ] },
    { en: V + '00 Methodological Introduction.md', mode: 'full' },
    { en: V + '20 Final Synthesis/index.md', mode: 'full' },
    { en: V + '20 Final Synthesis/01 Finitization Boundary.md', mode: 'full' },
    { en: V + '20 Final Synthesis/02 Finitization without Cutoff.md', mode: 'full' },
    { en: V + '20 Final Synthesis/03 Reduction Atlas.md', mode: 'full' },
    { en: V + '20 Final Synthesis/04 Construct or Name.md', mode: 'full' },
    { en: V + '20 Final Synthesis/05 Map of Volume II Everything Is a Process.md', mode: 'full' },
    { en: V + '20 Final Synthesis/06 What Is Proven What Is Observation What Is Horizon.md', mode: 'full' },
  ],
  // Порция 2 — Часть I целиком (с Главой 1.3 из задачи 25 и именем из задачи 7)
  '02': [
    'index.md',
    '01 First Principle A Equals Exists.md',
    '02 Act of Distinction and Its Record.md',
    '03 Deriving the Laws of Logic from Distinction.md',
    '04 ERR Ontology of a System.md',
    '05 Co Definition of A and Not A.md',
    '06 Axiomatic Minimum and Status Mechanism.md',
    '07 Ontological Core Recurring Motifs.md',
  ].map((p) => ({ en: V + '01 First Distinction and Laws of Logic/' + p, mode: 'full' })),
  // Порция 3 — Части II и III целиком (задачи 7 и 15; Глава 2.5 сверена в порции 1)
  '03': [
    ...['index.md', '01 Primacy of One.md', '02 Counting as Length of a List of Distinctions.md',
      '03 Hierarchical Path Number as Level.md', '04 Binary Path Number as Count of Binary Choices.md',
      '05 Structural Path Number as Position in a System.md'].map((p) => ({ en: V + '02 Natural Numbers/' + p, mode: 'full' })),
    ...['index.md', '01 Integers Coordinate Marking.md', '02 Rational Numbers.md', '03 Countability of the Rationals.md',
      '04 From Position to Process.md'].map((p) => ({ en: V + '03 From Naturals to Rationals/' + p, mode: 'full' })),
  ],
  // Порция 4 — Части IV и V целиком
  '04': [
    ...['index.md', '01 P4 Infinity as Process.md', '02 RealProcess as a Type.md', '03 Point as Equivalence Class of Processes.md',
      '04 Uncountability of Processes.md', '05 Process Continuum.md', '06 P4 as a Filter.md'].map((p) => ({ en: V + '04 Process Real Numbers/' + p, mode: 'full' })),
    ...['index.md', '01 Metric on Processes.md', '02 Topology and Compactness.md', '03 Continuity.md', '04 Derivative.md',
      '05 Integral.md', '06 Fundamental Theorem of Calculus.md', '07 Fubini Theorem on Processes.md'].map((p) => ({ en: V + '05 Topology and Analysis of Processes/' + p, mode: 'full' })),
  ],
  // Порция 5 — Части VI и VII целиком
  '05': [
    ...['index.md', '01 Measure as a Process of Assignment.md', '02 Lebesgue Measure on the Process Continuum.md',
      '03 Measurable Functions and the Lebesgue Integral.md', '04 Convergence Theorems Monotone and Dominated.md',
      '05 L1 and L2 Spaces as Processes Completeness as Constructibility.md',
      '06 Operators on L2 Self Adjointness Spectrum and Bridge to Quantum Dynamics.md'].map((p) => ({ en: V + '06 Measure and Integration/' + p, mode: 'full' })),
    ...['index.md', '01 Orthonormal Systems and Fourier Coefficients.md', '02 Walsh Hadamard Transform without Transcendentals.md',
      '03 Trigonometry and Complex Dft Where the Boundary Lies.md', '04 Convergence of Fourier Series in L2.md',
      '05 Compression Fast Transform Convolution.md'].map((p) => ({ en: V + '07 Harmonic Analysis/' + p, mode: 'full' })),
  ],
  // Порция 6 — Части VIII и IX целиком
  '06': [
    ...['index.md', '01 Cauchy Problem and Solution as Process.md', '02 Euler Method Solution on a Grid.md',
      '03 Picard Lindelof Contraction on Function Space.md', '04 Stability Uniqueness Gronwall Inequality.md',
      '05 Exponential Linear Equations Applications.md'].map((p) => ({ en: V + '08 Ordinary Differential Equations/' + p, mode: 'full' })),
    ...['index.md', '01 Solution as Process on a Space Time Grid.md', '02 Heat Equation Diffusion as Smoothing.md',
      '03 Wave Equation Propagation.md', '04 Transport and Nonlinearity.md',
      '05 Navier Stokes and Synthesis.md'].map((p) => ({ en: V + '09 Partial Differential Equations/' + p, mode: 'full' })),
  ],
  // Порция 7 — Части X и XI целиком
  '07': [
    ...['index.md', '01 Set as a System Not an Object.md',
      '02 Countability Is Constructive Uncountability Is a Rule About Processes.md',
      '03 Comparing Cardinalities without Choice Schroeder Bernstein and Cantor.md',
      '04 Axiom of Choice Prohibition and Reinterpretation.md',
      '05 Ordinals as Processes the Tower of Strong Axioms and Its Removal.md',
      '06 Synthesis What Is Provable without Choice and Map of Boundaries.md'].map((p) => ({ en: V + '10 Set Theory without the Axiom of Choice/' + p, mode: 'full' })),
    ...['index.md', '01 Field as Role Extension Degree as Tier.md', '02 Algebraic Number as Role Limit Minimal Polynomial.md',
      '03 Constructibility as Reachability by Degree 2 Greek Impossibilities.md',
      '04 Symmetry Groups over Q Norm Forms Finite Fields.md',
      '05 Galois Group Concrete Correspondence and Unsolvability of the Quintic.md',
      '06 Synthesis and Map of Boundaries.md'].map((p) => ({ en: V + '11 Algebra Fields Galois/' + p, mode: 'full' })),
  ],
  // Порция 8 — Части XII и XIII целиком
  '08': [
    ...['index.md', '01 Geometry as Rational and Lattice Structure.md', '02 Curvature as Angular Defect Manifold as Process.md',
      '03 Rotation Groups over Q So2 Quaternions Su2.md', '04 Lie Algebra and Infinitesimal Structure.md',
      '05 Geodesics and Gravity Discretely.md', '06 Synthesis and Map of Boundaries.md'].map((p) => ({ en: V + '12 Geometry Manifolds Lie Groups/' + p, mode: 'full' })),
    ...['index.md', '01 Primes in Operational Ontology.md', '02 Zeta Function as Process.md', '03 Euler Product and the Link to Primes.md',
      '04 Functional Equation.md', '05 Zeta Zeros and the Zero Free Region.md', '06 Von Mangoldt Explicit Formula.md',
      '07 Riemann Hypothesis Three Forms and Map of Boundaries.md'].map((p) => ({ en: V + '13 Zeta Function and Number Theory/' + p, mode: 'full' })),
  ],
  // Порция 9 — Часть XIV целиком
  '09': [
    ...['index.md', '01 Categories as Metasystems.md', '02 Functors Natural Transformations Yoneda Lemma.md',
      '03 Category of Systems Sys L.md', '04 Functors Between Levels and Adjunction.md',
      '05 Adjunctions as a Universal Language of Dualities.md', '06 Processes as Universal Constructions Setoid as Topos.md',
      '07 Synthesis All of Tos as a Category Bridge to Type Theory Map of Boundaries.md'].map((p) => ({ en: V + '14 Category of Systems/' + p, mode: 'full' })),
  ],
  // Порция 10 — Части XV, XVI и XVII целиком
  '10': [
    ...['index.md', '01 Computation as Finitization.md', '02 Finite Memory and the Chomsky Hierarchy.md',
      '03 One Diagonal Halting Rice Cantor Kolmogorov.md', '04 One Discriminant Reduction Atlas and the Decidable Side.md',
      '05 Type Safety as Fuel Finitization.md', '06 Complexity as the Price of Finitization.md',
      '07 Synthesis One Diagonal One Discriminant.md'].map((p) => ({ en: V + '15 Computation and the Finitization Boundary/' + p, mode: 'full' })),
    ...['index.md', '01 Finitization Boundary at the Level of Functions.md', '02 Calculus of Process Functions.md',
      '03 Composition Chain Rule and the Formal Heart E L.md', '04 Process Exponential Exp R.md',
      '05 Analytic Bridge Eval and Tannery Theorem Closing the Logarithm Equation.md',
      '06 Reification Ladder Number Function Functional.md'].map((p) => ({ en: V + '16 Function as Process/' + p, mode: 'full' })),
    ...['index.md', '01 Combinatorics Process Counting.md', '02 Graph Theory Connectivity Cycles Curvature.md',
      '03 Probability as an Operational Theory.md', '04 Random Processes and Markov Chains.md', '05 Shannon Entropy.md',
      '06 Kolmogorov Complexity and Algorithmic Information.md', '07 Uncertainty Principle in Information.md'].map((p) => ({ en: V + '17 Discrete Mathematics Probability Information/' + p, mode: 'full' })),
  ],
  // Порция 11 — Части XVIII и XIX целиком (последняя порция)
  '11': [
    ...['index.md', '01 Ascending Tower of Role Types.md', '02 Depth Equals Rung of Omniscience.md',
      '03 Determinacy Up the Hierarchy.md', '04 Well Ordering as Process over the Decidable.md',
      '05 Synthesis the Hierarchy Is a Process.md'].map((p) => ({ en: V + '18 Process Hierarchy/' + p, mode: 'full' })),
    ...['index.md', '01 Infinitesimal as Process.md', '02 Shadow Derivative Integral Calculus as One Operation St.md',
      '03 A Ring Not a Field One Gap Three Forms.md', '04 Ultrafilter as Role Limit Engine.md',
      '05 The Boundary Is Invertibility One Seed Negb.md', '06 Illusory Constructions of Zfc.md',
      '07 Synthesis Map of Mathematics Beyond the Boundary.md'].map((p) => ({ en: V + '19 Nonstandard Analysis over Processes/' + p, mode: 'full' })),
  ],
};

// Намеренные отличия: ключ — путь EN-страницы, значение — список строк-меток проверок, которые не считать ошибкой,
// с причиной (она же записана в журнале порции).
const ALLOW = {
  'Library/Formalization.md': {
    'copies': 'в копиях чужие незакоммиченные строки; свои строки задач одинаковы (сверяет режим lines)',
    'line-names:| The zeta function is a process': 'копия хранилища: строка о дзете отстаёт от рабочей копии чужой незаконченной правкой (RH_iff_reflect_equiv); в рабочей копии сходится',
    'sourceBlob': 'страница сверена только по строкам задач; sourceBlob не обновлялся',
  },
  'architecture-of-reasoning/Paradox Catalog/Defective Paradoxes/Grandfather Paradox.md': {
    'copies': 'в рабочей копии ссылка [[Library/Formalization|Formalization]] — чужая общая правка ссылок, в хранилище ещё [[Formalization]]',
  },
  [V + '19 Nonstandard Analysis over Processes/07 Synthesis Map of Mathematics Beyond the Boundary.md']: {
    'sourceBlob': 'точечная задача 10; глава целиком — в порции 11',
  },
  // Порция 2. Сноски с цитатами: русские издания переводов заменены стандартными английскими
  // (руководство переводчика, § 6 п. 3), поэтому годы и тома изданий в сносках расходятся намеренно.
  [V + '01 First Distinction and Laws of Logic/01 First Principle A Equals Exists.md']: Object.fromEntries(
    [3, 4, 6, 9, 10, 11, 12, 13].map((k) => [`fn-numbers:${k}`, 'английское издание вместо русского (руководство, § 6 п. 3)'])),
  [V + '01 First Distinction and Laws of Logic/02 Act of Distinction and Its Record.md']: Object.fromEntries(
    [1, 2, 3, 4, 5].map((k) => [`fn-numbers:${k}`, 'английское издание вместо русского (руководство, § 6 п. 3)'])),
};

// ---------- разбор текста
function blobHash(buf) {
  buf = Buffer.from(buf.toString('utf8').replace(/\r\n/g, '\n'), 'utf8');
  const h = crypto.createHash('sha1');
  h.update(`blob ${buf.length}\0`); h.update(buf);
  return h.digest('hex');
}
const read = (p) => (fs.existsSync(p) ? fs.readFileSync(p, 'utf8').replace(/\r\n/g, '\n') : null);
function field(text, key) {
  const head = text.match(/^---\n([\s\S]*?)\n---/);
  if (!head) return null;
  const line = head[1].split('\n').find((l) => l.startsWith(`${key}:`));
  return line ? line.slice(key.length + 1).trim().replace(/^"|"$/g, '') : null;
}
const body = (text) => text.replace(/^---\n[\s\S]*?\n---\n/, '');
const noCode = (t) => t.replace(/```[\s\S]*?```/g, '');
function names(text) {
  const out = new Set();
  for (const m of noCode(text).matchAll(/`([^`\n]{1,120})`/g)) {
    const s = m[1].trim();
    if (/^[A-Za-z_][\w.'’/]*$/.test(s)) out.add(s);
  }
  return out;
}
// текст для чисел и запрещённых слов: без обратных кавычек, без адресов ссылок, без имён файлов
function plain(t) {
  return t
    .replace(/`[^`\n]*`/g, ' ')
    .replace(/\[\[([^\]|]*)\|([^\]]*)\]\]/g, '$2')
    .replace(/\[\[([^\]]*)\]\]/g, ' ')
    .replace(/\]\([^)]*\)/g, ']')
    .replace(/https?:\/\/\S+/g, ' ')
    .replace(/[\w./-]+\.v\b/g, ' ');
}
function numbers(t) {
  let s = plain(t)
    // десятичная запятая LaTeX: 1{,}202 в RU = 1.202 в EN
    .replace(/(\d)\{,\}(?=\d)/g, '$1.')
    .replace(/(\d)[\u00a0\u202f\u2009 ](?=\d{3}(?!\d))/g, '$1')
    .replace(/(\d),(?=\d{3}(?!\d))/g, '$1')
    .replace(/(\d),(?=\d)/g, '$1.')
    // даты: 13.11.2026 и 2026-11-13 дают одни и те же числа 2026 11 13
    .replace(/\b(\d{1,2})\.(\d{1,2})\.(\d{4})\b/g, (m, d, mo, y) => ' ' + y + ' ' + mo + ' ' + d + ' ')
    .replace(/\b(\d{4})-(\d{2})-(\d{2})\b/g, (m, y, mo, d) => ' ' + y + ' ' + mo + ' ' + d + ' ');
  return (s.match(/\d+(?:\.\d+)*/g) || []).map((x) => (/^\d+$/.test(x) ? String(Number(x)) : x));
}
function qedNumbers(t) {
  const s = t.replace(/(\d)[\u00a0\u202f\u2009 ,](?=\d{3}(?!\d))/g, '$1');
  return [...s.matchAll(/(\d+)\s*`?Qed\b/g)].map((m) => m[1]);
}
function footnotes(t) {
  const m = new Map();
  for (const line of noCode(body(t)).split('\n')) {
    const f = line.match(/^\[\^([^\]]+)\]:\s?(.*)$/);
    if (f) m.set(f[1], f[2]);
  }
  return m;
}
function structure(t) {
  const b = noCode(body(t));
  const lines = b.split('\n');
  return {
    footnotes: footnotes(t).size,
    headings: lines.filter((l) => /^#{1,6}\s/.test(l)).length,
    formulas: Math.floor((b.match(/\$\$/g) || []).length / 2),
    tableRows: lines.filter((l) => /^\s*\|/.test(l)).length,
  };
}
const multiDiff = (a, b) => {
  const c = new Map();
  a.forEach((x) => c.set(x, (c.get(x) || 0) + 1));
  b.forEach((x) => c.set(x, (c.get(x) || 0) - 1));
  const onlyA = [], onlyB = [];
  for (const [k, v] of c) { for (let i = 0; i < v; i++) onlyA.push(k); for (let i = 0; i < -v; i++) onlyB.push(k); }
  return { onlyA, onlyB };
};
const setDiff = (a, b) => ({ onlyA: [...a].filter((x) => !b.has(x)).sort(), onlyB: [...b].filter((x) => !a.has(x)).sort() });

const FORBIDDEN = [
  [/\bdissol\w*/i, 'dissolve/dissolution'],
  [/\bresolved away\b/i, 'resolved away'],
  [/\b(break|breaks|broke|broken|breaking|violat\w*|destroy\w*)\s+(the\s+)?(law\s+of\s+)?identity\b/i, 'break/violate/destroy identity'],
  [/\b(another|a different)\s+\*?A\*?(?![\w-])/, 'another A / a different A'],
  [/\bfirst ever\b/i, 'first ever'],
  [/\bfor the first time\b/i, 'for the first time'],
  [/analytic continuation is constructed/i, 'analytic continuation is constructed'],
  [/\bDirichlet ring\b/i, 'Dirichlet ring'],
  [/\bSiegel\b/, 'Siegel'],
  // граница финитизации и граница конструктивности — две линии; сливать их нельзя
  [/finitization boundary\s*(\$\s*=\s*\$|=|is)\s*the boundary of constructivity/i, 'finitization boundary = boundary of constructivity'],
];

// ---------- имена формализации
let VTOKENS = null, VFILES = null;
function walk(dir, out = []) {
  if (!fs.existsSync(dir)) return out;
  for (const e of fs.readdirSync(dir, { withFileTypes: true })) {
    const p = path.join(dir, e.name);
    if (e.isDirectory()) walk(p, out); else if (e.name.endsWith('.v')) out.push(p);
  }
  return out;
}
function loadFormalization() {
  if (VTOKENS) return;
  VTOKENS = new Set(); VFILES = new Set();
  for (const root of ['src', 'Architecture_of_Reasoning']) {
    for (const p of walk(path.join(REPO, root))) {
      const rel = path.relative(REPO, p).split(path.sep).join('/');
      VFILES.add(path.basename(p)); VFILES.add(rel); VFILES.add(rel.replace(/^src\//, ''));
      const t = fs.readFileSync(p, 'utf8');
      for (const m of t.matchAll(/[A-Za-z_][\w']*/g)) VTOKENS.add(m[0]);
    }
  }
}
function unknownNames(set) {
  loadFormalization();
  const out = [];
  for (const n of set) {
    if (/\.v$/.test(n)) { if (!VFILES.has(n) && !VFILES.has(n.replace(/^src\//, ''))) out.push(n); continue; }
    if (n.includes('/')) {
      // путь без расширения (zeta/RH_Forms) — файл src/zeta/RH_Forms.v; путь с косой чертой в конце — папка
      const tries = [n, 'src/' + n, n + '.v', 'src/' + n + '.v'];
      if (!tries.some((p) => fs.existsSync(path.join(REPO, p)))) out.push(n);
      continue;
    }
    const id = n.replace(/\.$/, '');
    if (!id.split('.').every((part) => VTOKENS.has(part))) out.push(n);
  }
  return out.sort();
}

// ---------- проверка страницы
// Ключ-начало ([^n]:, *, - , |) выбирает строку целиком. Ключ-фрагмент выбирает ПРЕДЛОЖЕНИЕ, в котором он стоит:
// русские страницы тома свёрстаны с переносами строк внутри абзаца, английские — абзац в строку,
// поэтому абзац сначала склеивается, затем делится на предложения.
function lineBy(text, key) {
  if (key.startsWith('[^') || key.startsWith('*') || key.startsWith('- ') || key.startsWith('|')) {
    return body(text).split('\n').filter((l) => l.startsWith(key));
  }
  const paras = body(text).split(/\n\s*\n/).map((p) => p.split('\n').join(' '));
  const out = [];
  for (const p of paras) {
    if (!p.includes(key)) continue;
    for (const s of p.split(/(?<=[.!?])\s+(?=[*A-ZА-ЯЁ])/)) if (s.includes(key)) out.push(s);
  }
  return out;
}
function checkPage(entry, verbose) {
  const errs = [], info = [];
  const allow = ALLOW[entry.en] || {};
  const err = (tag, msg) => (allow[tag] ? info.push(`(намеренно: ${allow[tag]}) ${msg}`) : errs.push(msg));
  const enR = read(path.join(EN_REPO, entry.en)), enW = read(path.join(EN_WORK, entry.en));
  if (!enR) return { errs: [`нет английской страницы в хранилище: ${entry.en}`], info };
  if (!enW) errs.push('нет английской страницы в рабочей копии');
  const of = field(enR, 'translationOf');
  const ruR = read(path.join(RU_REPO, of)), ruW = read(path.join(RU_WORK, of));
  if (!ruR) return { errs: [`нет русской страницы: ${of}`], info };
  if (ruW !== null && ruW !== ruR) info.push('русские копии различаются (сверка — по копии хранилища)');
  if (enW !== null && enW !== enR) {
    const a = enR.split('\n'), b = enW.split('\n');
    const diffLines = [];
    for (let i = 0; i < Math.max(a.length, b.length); i++) if (a[i] !== b[i]) diffLines.push(i + 1);
    err('copies', `копии английской страницы различаются (строк ${a.length}/${b.length}; первые различия: ${diffLines.slice(0, 8).join(', ')})`);
  }
  const sb = field(enR, 'sourceBlob'), cur = blobHash(Buffer.from(ruR, 'utf8'));
  if (sb !== cur) err('sourceBlob', `sourceBlob ${sb} ≠ хеш русской ${cur}`);

  if (entry.mode === 'lines') {
    for (const [ek, rk] of entry.lines) {
      const le = lineBy(enR, ek), lr = lineBy(ruR, rk);
      if (le.length !== 1 || lr.length !== 1) { errs.push(`строка «${ek}»: найдено EN ${le.length}, RU ${lr.length} (нужно по одной)`); continue; }
      const d = setDiff(names(lr[0]), names(le[0]));
      if (d.onlyA.length || d.onlyB.length) err(`line-names:${ek}`, `строка «${ek}»: имена — только RU [${d.onlyA.join(', ')}], только EN [${d.onlyB.join(', ')}]`);
      const n = multiDiff(numbers(lr[0]), numbers(le[0]));
      if (n.onlyA.length || n.onlyB.length) err(`line-numbers:${ek}`, `строка «${ek}»: числа — только RU [${n.onlyA.join(', ')}], только EN [${n.onlyB.join(', ')}]`);
      const q = multiDiff(qedNumbers(lr[0]), qedNumbers(le[0]));
      if (q.onlyA.length || q.onlyB.length) err(`line-qed:${ek}`, `строка «${ek}»: Qed — только RU [${q.onlyA.join(', ')}], только EN [${q.onlyB.join(', ')}]`);
      const u = unknownNames(names(le[0]));
      if (u.length) info.push(`строка «${ek}»: имён нет в .v: ${u.join(', ')}`);
      for (const [re, label] of FORBIDDEN) if (re.test(plain(le[0]))) errs.push(`строка «${ek}»: запрещённое слово (${label})`);
    }
    return { errs, info, of };
  }

  // full
  const nR = names(body(ruR)), nE = names(body(enR));
  const d = setDiff(nR, nE);
  if (d.onlyA.length || d.onlyB.length) err('names', `имена: только RU (${d.onlyA.length}) [${d.onlyA.join(', ')}]; только EN (${d.onlyB.length}) [${d.onlyB.join(', ')}]`);
  const q = multiDiff(qedNumbers(body(ruR)), qedNumbers(body(enR)));
  if (q.onlyA.length || q.onlyB.length) err('qed', `числа у Qed: только RU [${q.onlyA.join(', ')}], только EN [${q.onlyB.join(', ')}]`);
  const fR = footnotes(ruR), fE = footnotes(enR);
  for (const k of new Set([...fR.keys(), ...fE.keys()])) {
    if (!fR.has(k) || !fE.has(k)) { errs.push(`сноска [^${k}] есть только в ${fR.has(k) ? 'RU' : 'EN'}`); continue; }
    const n = multiDiff(numbers(fR.get(k)), numbers(fE.get(k)));
    if (n.onlyA.length || n.onlyB.length) err(`fn-numbers:${k}`, `сноска [^${k}]: числа — только RU [${n.onlyA.join(', ')}], только EN [${n.onlyB.join(', ')}]`);
    const fn = setDiff(names(fR.get(k)), names(fE.get(k)));
    if (fn.onlyA.length || fn.onlyB.length) err(`fn-names:${k}`, `сноска [^${k}]: имена — только RU [${fn.onlyA.join(', ')}], только EN [${fn.onlyB.join(', ')}]`);
  }
  const sR = structure(ruR), sE = structure(enR);
  for (const k of Object.keys(sR)) if (sR[k] !== sE[k]) err(`struct:${k}`, `строй: ${k} RU ${sR[k]} ≠ EN ${sE[k]}`);
  const pe = plain(body(enR));
  for (const [re, label] of FORBIDDEN) { const m = pe.match(re); if (m) errs.push(`запрещённое слово (${label}): «…${pe.slice(Math.max(0, m.index - 40), m.index + 40)}…»`); }
  const uE = unknownNames(nE), uR = unknownNames(nR);
  if (uE.length) info.push(`имён EN нет ни в одном .v: ${uE.join(', ')}`);
  if (uR.length) info.push(`имён RU нет ни в одном .v: ${uR.join(', ')}`);
  if (/[А-Яа-яЁё]/.test(pe)) {
    const m = pe.match(/.{0,30}[А-Яа-яЁё]+.{0,30}/);
    info.push(`кириллица в английском тексте: «${m[0]}»`);
  }
  if (verbose) {
    const all = multiDiff(numbers(body(ruR)), numbers(body(enR)));
    info.push(`все числа текста (сведение): только RU [${all.onlyA.join(', ')}], только EN [${all.onlyB.join(', ')}]`);
    info.push(`строй: ${JSON.stringify(sE)}; имён ${nE.size}`);
  }
  return { errs, info, of };
}

function main() {
  const argv = process.argv.slice(2);
  const portion = argv.includes('--portion') ? argv[argv.indexOf('--portion') + 1] : '11';
  const only = argv.includes('--page') ? argv[argv.indexOf('--page') + 1] : null;
  const verbose = argv.includes('-v');
  const list = (PORTIONS[portion] || []).filter((e) => !only || e.en.includes(only));
  if (!list.length) { console.log('нет страниц для сверки'); return 2; }
  let bad = 0;
  for (const e of list) {
    const r = checkPage(e, verbose);
    console.log(`${r.errs.length ? 'РАСХОЖДЕНИЕ' : 'сходится   '}  [${e.mode}] ${e.en}`);
    r.errs.forEach((x) => console.log(`    ✗ ${x}`));
    r.info.forEach((x) => console.log(`    · ${x}`));
    if (r.errs.length) bad++;
  }
  console.log(`\nСтраниц: ${list.length}; с расхождениями: ${bad}.`);
  return bad ? 1 : 0;
}
if (require.main === module) process.exitCode = main();
module.exports = { names, numbers, qedNumbers, footnotes, structure, blobHash };
