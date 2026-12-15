---
file: "src/foundation/DynamicBoundaryLPO.v"
status: audited
title: "Стабилизация ограниченных неубывающих потоков натуральных чисел и
  принцип ограниченного всеведения (LPO): доказанная равносильность"
title_en: "Stabilisation of bounded nondecreasing flows of natural numbers and
  the limited principle of omniscience (LPO): a proved equivalence"
summary: "Поток — правило, дающее на каждом шаге натуральное число. Принцип
  «всякий неубывающий ограниченный поток с некоторого шага постоянен» и принцип
  ограниченного всеведения LPO записаны как высказывания; ни один не принят.
  Доказано без аксиом, что каждый следует из другого."
summary_en: "A flow is a rule giving a natural number at every step. The
  principle that every nondecreasing bounded flow is constant from some step on
  and the limited principle of omniscience LPO are written as propositions;
  neither is assumed. It is proved without axioms that each follows from the
  other."
tags: []
key:
  [
    boundary_frontier_is_lpo,
    mct_implies_lpo,
    lpo_implies_mct,
    f_lpo_nondecreasing,
    f_lpo_bounded
  ]
uniqueness: { score: 3, kind: new-framing }
audit:
  date: "2026-12-15"
  models: [ "Claude Fable 5.2" ]
  blob: "19af8299fd38038114a927c44f47de365df18f1e"
---

<!-- Строка заголовка в коде: НАПРАВЛЕНИЕ N1++ (deepening N1+, по запросу автора 2026-06-07): the край of
     Разделы — ровно эти заголовки; пустой раздел на сайт не выводится. Стандарт карточки: site/math/README.md -->

## О чём файл

Файл отвечает на вопрос, какому логическому принципу равносильно утверждение «всякий ограниченный неубывающий поток натуральных чисел с некоторого шага постоянен». Поток здесь — правило, которое каждому номеру шага ставит в соответствие натуральное число (`NatFlow`); о потоке говорят три свойства: неубывающий (`nf_nondecreasing`), ограниченный (`nf_bounded`), постоянный с некоторого шага (`nf_eventually_const`). Чтение, которому служит файл, задано соседним файлом `DynamicBoundaryFrontier.v`: ограниченный неубывающий поток читается как элемент, неограниченный — как роль-предел; переход от ограниченности к шагу стабилизации назван там «краем» динамической границы финитизации и оставлен ссылкой. Формулы файла говорят о потоках натуральных чисел и о двух высказываниях; слова «элемент», «роль-предел» и «граница» принадлежат чтению.

Ход — два высказывания и их взаимная выводимость. Высказывание `LPO` (принцип ограниченного всеведения): для всякой булевой последовательности $g$ — правила, дающего на каждом номере значение true или false, — либо есть номер $n$ с $g(n) = \mathrm{true}$, либо $g(n) = \mathrm{false}$ при всех $n$. Высказывание `MCT_nat`: всякий неубывающий ограниченный поток постоянен с некоторого шага. Оба записаны как высказывания и нигде не приняты; доказано, что каждое следует из другого. От `MCT_nat` к `LPO` ведёт поток-индикатор `f_lpo`: на шаге $n$ он равен 1, если среди $g(0), \dots, g(n)$ есть значение true, и 0 в ином случае. От `LPO` к `MCT_nat` ведёт индукция по границе потока. Все утверждения файла — без аксиом. Недоказуемость `LPO` без аксиом формулой не выражена: это горизонт файла. Связь с остановкой машины файл называет ссылкой на `cs/ScaleFlowUndecidable.v`; формул о ней здесь нет.

## Главное

- Принцип «всякий неубывающий ограниченный поток натуральных чисел постоянен с некоторого шага» и принцип ограниченного всеведения равносильны: `MCT_nat` верно тогда и только тогда, когда верно `LPO`. Оба записаны как высказывания, ни одно не принято; без аксиом: `boundary_frontier_is_lpo`.
- При посылке `MCT_nat` верно `LPO`. Посылка применяется к потоку-индикатору `f_lpo` булевой последовательности $g$ и даёт шаг $N$, с которого индикатор постоянен. Значение индикатора на шаге $N$ отвечает на вопрос: если оно равно 1, есть номер $k$ с $g(k) = \mathrm{true}$; если оно равно 0, то $g(n) = \mathrm{false}$ при всех $n$. Без аксиом: `mct_implies_lpo`.
- При посылке `LPO` верно `MCT_nat`. Индукция по границе $B$ потока $f$: при границе 0 поток постоянен с шага 0; при границе $B + 1$ посылка отвечает, есть ли шаг $n$ с $f(n) \ge B + 1$. Если такой шаг есть, поток постоянен с этого шага; в ином случае поток ограничен числом $B$. Без аксиом: `lpo_implies_mct`.
- Поток-индикатор всякой булевой последовательности — неубывающий и ограничен единицей, поэтому `MCT_nat` к нему применим: `f_lpo_nondecreasing`, `f_lpo_bounded`.
- Функция `any_true` — дизъюнкция значений $g(0), \dots, g(n)$. Значение true сохраняется на всех следующих шагах — `any_true_mono`; значение true на каком-либо шаге даёт номер $k$ с $g(k) = \mathrm{true}$ — `any_true_spec`; значение false на шаге $n$ даёт $g(n) = \mathrm{false}$ — `any_true_last`.
- Неубывающий поток монотонен: при $a \le b$ верно $f(a) \le f(b)$ — `nf_mono`.

## Разница с ZFC

В привычном построении, где действует исключённое третье, оба утверждения — теоремы: ограниченная неубывающая последовательность натуральных чисел стабилизируется, а LPO следует из исключённого третьего. Равносильность двух теорем там верна сама собой: обе стороны доказаны; поток берётся как завершённая бесконечная последовательность. Здесь поток задан правилом «шаг → натуральное число», оба утверждения записаны как высказывания, ни одно не принято, и доказана их взаимная выводимость — без аксиом. Равносильность даёт меру перехода «ограничен → постоянен с некоторого шага»: принцип этого перехода и LPO выводятся друг из друга, а LPO требует ответа о всей булевой последовательности сразу. Содержание самой равносильности для конструктивной математики стандартное: LPO — принцип Бишопа, связь монотонной сходимости с LPO известна конструктивной обратной математике.

## Уникальность

Оценка 3 из 5, вид — новая рамка: известный результат прочитан в строе E/R/R.

Новое в корпусе: переход от ограниченности потока к шагу его стабилизации, который соседний файл `DynamicBoundaryFrontier.v` оставлял ссылкой, получил формулу и доказательство — равносильность `MCT_nat` и `LPO`, проверенную компилятором, без аксиом. Известная равносильность прочитана как точное место «края» динамической границы финитизации: утверждение о шаге стабилизации у всякого ограниченного неубывающего потока равносильно принципу ограниченного всеведения. Отождествление с «краем» границы принадлежит чтению; формула файла — равносильность двух высказываний о потоках.

Из классики: принцип ограниченного всеведения LPO (Бишоп) и равносильность монотонной сходимости и LPO — известные положения конструктивной обратной математики; новой теоремы конструктивной математики файл не заявляет. Поток-индикатор и индукция по границе — стандартные приёмы таких доказательств.

Место в своде результатов: запись H69 называет файл в перечне своих файлов; он даёт записи доказанную равносильность `MCT_nat` и `LPO`.

## About the file

The file answers the question of which logical principle is equivalent to the statement "every bounded nondecreasing flow of natural numbers is constant from some step on". A flow here is a rule that assigns a natural number to every step number (`NatFlow`); three properties of a flow are in play: nondecreasing (`nf_nondecreasing`), bounded (`nf_bounded`), constant from some step on (`nf_eventually_const`). The reading the file serves is set by the neighbouring file `DynamicBoundaryFrontier.v`: a bounded nondecreasing flow is read as an element, an unbounded one as a role-limit; the passage from boundedness to the step of stabilisation is called there the "edge" of the dynamic finitization boundary and is left as a reference. The formulas of the file speak of flows of natural numbers and of two propositions; the words "element", "role-limit" and "boundary" belong to the reading.

The course is two propositions and their mutual derivability. The proposition `LPO` (the limited principle of omniscience): for every boolean sequence $g$ — a rule giving the value true or false at every number — either there is a number $n$ with $g(n) = \mathrm{true}$, or $g(n) = \mathrm{false}$ for all $n$. The proposition `MCT_nat`: every nondecreasing bounded flow is constant from some step on. Both are written as propositions and assumed nowhere; it is proved that each follows from the other. From `MCT_nat` to `LPO` the way goes through the indicator flow `f_lpo`: at step $n$ it equals 1 if there is a value true among $g(0), \dots, g(n)$, and 0 otherwise. From `LPO` to `MCT_nat` the way goes by induction on the bound of the flow. All statements of the file are without axioms. The unprovability of `LPO` without axioms is not expressed by a formula: it is the horizon of the file. The link to the halting of a machine is named by the file as a reference to `cs/ScaleFlowUndecidable.v`; there are no formulas about it here.

## Highlights

- The principle "every nondecreasing bounded flow of natural numbers is constant from some step on" and the limited principle of omniscience are equivalent: `MCT_nat` holds if and only if `LPO` holds. Both are written as propositions, neither is assumed; without axioms: `boundary_frontier_is_lpo`.
- With the premise `MCT_nat`, `LPO` holds. The premise is applied to the indicator flow `f_lpo` of a boolean sequence $g$ and gives a step $N$ from which the indicator is constant. The value of the indicator at step $N$ answers the question: if it equals 1, there is a number $k$ with $g(k) = \mathrm{true}$; if it equals 0, then $g(n) = \mathrm{false}$ for all $n$. Without axioms: `mct_implies_lpo`.
- With the premise `LPO`, `MCT_nat` holds. Induction on the bound $B$ of the flow $f$: with bound 0 the flow is constant from step 0; with bound $B + 1$ the premise answers whether there is a step $n$ with $f(n) \ge B + 1$. If there is such a step, the flow is constant from that step; otherwise the flow is bounded by the number $B$. Without axioms: `lpo_implies_mct`.
- The indicator flow of every boolean sequence is nondecreasing and bounded by one, so `MCT_nat` applies to it: `f_lpo_nondecreasing`, `f_lpo_bounded`.
- The function `any_true` is the disjunction of the values $g(0), \dots, g(n)$. The value true is kept at all later steps — `any_true_mono`; the value true at some step gives a number $k$ with $g(k) = \mathrm{true}$ — `any_true_spec`; the value false at step $n$ gives $g(n) = \mathrm{false}$ — `any_true_last`.
- A nondecreasing flow is monotone: for $a \le b$ we have $f(a) \le f(b)$ — `nf_mono`.

## Difference from ZFC

In the usual construction, where excluded middle is in force, both statements are theorems: a bounded nondecreasing sequence of natural numbers stabilises, and LPO follows from excluded middle. The equivalence of two theorems holds there by itself: both sides are proved; a flow is taken as a completed infinite sequence. Here a flow is given by the rule "step → natural number", both statements are written as propositions, neither is assumed, and their mutual derivability is proved — without axioms. The equivalence gives the measure of the passage "bounded → constant from some step on": the principle of this passage and LPO are derived from each other, and LPO requires an answer about the whole boolean sequence at once. The content of the equivalence itself is standard for constructive mathematics: LPO is Bishop's principle, and the link between monotone convergence and LPO is known to constructive reverse mathematics.

## Uniqueness

Score 3 of 5, kind — new framing: a known result read in the E/R/R order.

New in the corpus: the passage from the boundedness of a flow to the step of its stabilisation, which the neighbouring file `DynamicBoundaryFrontier.v` left as a reference, has received a formula and a proof — the equivalence of `MCT_nat` and `LPO`, checked by the compiler, without axioms. The known equivalence is read as the exact place of the "edge" of the dynamic finitization boundary: the statement about a step of stabilisation for every bounded nondecreasing flow is equivalent to the limited principle of omniscience. The identification with the "edge" of the boundary belongs to the reading; the formula of the file is the equivalence of two propositions about flows.

From the classics: the limited principle of omniscience LPO (Bishop) and the equivalence of monotone convergence and LPO are known positions of constructive reverse mathematics; the file claims no new theorem of constructive mathematics. The indicator flow and the induction on the bound are standard devices of such proofs.

Place in the register of results: entry H69 names the file in the list of its files; it gives the entry the proved equivalence of `MCT_nat` and `LPO`.
