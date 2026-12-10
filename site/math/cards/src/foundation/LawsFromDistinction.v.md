---
file: "src/foundation/LawsFromDistinction.v"
status: audited
title: "Пять законов логики над записью различения: что дано и что доказано"
title_en: "The five laws of logic over the Distinction record: what is given and
  what is proved"
summary: "Пять законов L1–L5 записаны формулами над записью различения и над
  типом уровней. L2 и L3 для сторон — два правила записи; L4 по собственному
  содержанию и L5 — теоремы о порядке уровней; L3 для произвольного высказывания
  — исключённое третье."
summary_en: "The five laws L1–L5 written as formulas over the Distinction record
  and the type of levels. L2 and L3 for the sides are the two rules of the
  record; L4 by its own content and L5 are theorems about the order of levels;
  L3 for any proposition is excluded middle."
tags: []
key:
  [
    laws_by_own_content,
    five_laws_from_distinction,
    L4_for_sides_is_exclusivity,
    L4_grounds_are_founded,
    L3_independence,
    laws_consistent,
    Law_of_ExcludedMiddle
  ]
uniqueness: { score: 1, kind: exposition }
audit:
  date: "2026-12-10"
  models: [ "Claude Fable 5.2" ]
  blob: "e4adbc96e7f95431764182cbfe90fabdbfb40fe8"
---

<!-- Строка заголовка в коде: The five laws over Distinction: what is given and what is proved
     Разделы — ровно эти заголовки; пустой раздел на сайт не выводится. Стандарт карточки: site/math/README.md -->

## О чём файл

Файл записывает пять законов логики проекта, L1–L5, формулами и по каждому показывает, чем он держится: дан ли закон вместе с определением или доказан. Формулы стоят над двумя структурами. Первая — запись различения `Distinction`: две стороны (ниже $D_+$ и $D_-$) и два правила — исключительность $\neg(D_+ \wedge D_-)$ и исчерпание $D_+ \vee D_-$. Вторая — тип уровней `Level` с порядком $\ll$, где $l_1 \ll l_2$ читается «$l_1$ фундаментальнее $l_2$». Формулы файла рассматривают эти две структуры порознь.

Ход такой. L2 и L3 для сторон различения — два правила записи: они даны с каждым её экземпляром. L1 записан формулой $A = A$ для всякого высказывания $A$ — это рефлексивность равенства исчисления (`Law_of_Identity`). Закон L4 прочитан двояко: для сторон одного различения его форма «одна сторона даёт основание отрицать другую» равносильна формуле L2, а собственное содержание — фундированность оснований — доказано на иерархии уровней. L5 — строгий порядок уровней. Итог собран в двух утверждениях: каждый закон по собственному содержанию и связка пяти формул для произвольного различения. Два утверждения файла опираются на исключённое третье, остальные — без аксиом.

## Главное

- Каждый закон по собственному содержанию, одним утверждением из четырёх частей: для всякого различения $D$ верны $\neg(D_+ \wedge D_-)$ и $D_+ \vee D_-$ (L2 и L3 — два поля записи); ни одно правило $f$ из натуральных чисел в уровни не даёт $f(n+1) \ll f(n)$ при всех $n$ (L4 — бесконечного спуска по основаниям нет); порядок уровней иррефлексивен и транзитивен (L5 — строгий порядок); существует строгий порядок с бесконечным спуском, так что фундированность добавляет к строгому порядку своё содержание, — `laws_by_own_content`. L1 в это утверждение не входит.
- Для сторон одного различения форма L4 равносильна формуле L2: $(D_+ \to \neg D_-) \leftrightarrow \neg(D_+ \wedge D_-)$ — `L4_for_sides_is_exclusivity`. Собственное содержание L4 на иерархии уровней — теорема без посылок: бесконечной цепочки $f(n+1) \ll f(n)$ нет — `L4_grounds_are_founded`.
- L2 и L3 в двух видах. Для сторон различения $\neg(D_+ \wedge D_-)$ и $D_+ \vee D_-$ — поля записи, без аксиом, — `L2_from_distinction`, `L3_from_distinction`. Для произвольного высказывания $A$: $\neg(A \wedge \neg A)$ доказано без аксиом — `Law_of_NonContradiction`; $A \vee \neg A$ опирается на исключённое третье — `Law_of_ExcludedMiddle`; на нём же стоит снятие двойного отрицания $\neg\neg P \to P$ — `L4_double_negation`.
- Порядок уровней: ни один уровень не фундаментальнее самого себя — `L5_hierarchy`; порядок транзитивен — `L5_transitivity`; мера глубины строго растёт вдоль порядка: из $l_1 \ll l_2$ следует $\mathrm{depth}(l_1) < \mathrm{depth}(l_2)$ — `L5_no_infinite_descent`.
- Связка пяти формул для произвольного различения $D$: равенства сторон самим себе, $\neg(D_+ \wedge D_-)$, $D_+ \vee D_-$, $D_+ \to \neg D_-$ и иррефлексивность порядка уровней — `five_laws_from_distinction`. О самой записи $D$ связка держит два её правила; последняя формула говорит о типе уровней и $D$ не читает.
- Два правила записи выполнимы вместе: существует различение, у которого $D_+$ выполнено, а $D_-$ — нет, — `laws_consistent`. Исключительность исчерпания не даёт: существует пара высказываний $p$, $n$, для которой выполнены $\neg(p \wedge n)$ и $p \to \neg n$ (вместе с равенствами $p = p$, $n = n$ и иррефлексивностью порядка уровней), а $p \vee n$ — нет, — `L3_independence`. Оба утверждения без аксиом.

## Разница с ZFC

В привычном построении законы тождества, непротиворечия и исключённого третьего принадлежат классическому логическому исчислению, поверх которого стоит ZFC, а фундированность принадлежности вводится отдельной аксиомой регулярности; закона достаточного основания среди аксиом нет. Здесь по каждому закону показано, чем он держится: исключительность и исчерпание для сторон даны вместе с записью различения как два её правила; исключённое третье для произвольного высказывания принято аксиомой; закон достаточного основания получает формулу — фундированность оснований, и на индуктивно построенной иерархии уровней она доказана, без аксиом. Сами законы по содержанию классические.

## Уникальность

Оценка — 1 из 5, вид — изложение: стандартное содержание в ясном изложении.

Новое в корпусе: законы L1–L5 получают здесь формулы, проверяемые компилятором, и по каждому сказано, дан он или доказан. Закон L4 разведён с соседними: для сторон одного различения его форма равносильна формуле L2, а собственное содержание — фундированность оснований — отделено от порядка L5 утверждением о существовании строгого порядка с бесконечным спуском.

Из классики: законы тождества, непротиворечия, исключённого третьего и достаточного основания, строгий и фундированный порядок — классическая логика и стандартная теория порядков. Формулы L1 — рефлексивность равенства; исключённое третье для произвольного высказывания принято аксиомой.

Место в своде результатов: запись H75 называет файл опорой (закон L4 как достаточное основание); запись H78 ссылается на него как на место закона L4 проекта.

## About the file

The file writes the five laws of logic of the project, L1–L5, as formulas and shows for each what it rests on: whether the law is given together with a definition or proved. The formulas stand over two structures. The first is the record of a distinction, `Distinction`: two sides ($D_+$ and $D_-$ below) and two rules — exclusivity $\neg(D_+ \wedge D_-)$ and exhaustion $D_+ \vee D_-$. The second is the type of levels, `Level`, with the order $\ll$, where $l_1 \ll l_2$ reads "$l_1$ is more fundamental than $l_2$". The formulas of the file treat these two structures separately.

The course is as follows. L2 and L3 for the sides of a distinction are the two rules of the record: they are given with each of its instances. L1 is written as the formula $A = A$ for every proposition $A$ — this is the reflexivity of the equality of the calculus (`Law_of_Identity`). The law L4 is read in two ways: for the sides of one distinction its shape "one side gives a ground to deny the other" is equivalent to the L2 formula, while its own content — the foundedness of grounds — is proved on the hierarchy of levels. L5 is the strict order of levels. The result is gathered in two statements: each law by its own content, and the bundle of five formulas for an arbitrary distinction. Two statements of the file rest on excluded middle; the others use no axioms.

## Highlights

- Each law by its own content, in one statement of four parts: for every distinction $D$ both $\neg(D_+ \wedge D_-)$ and $D_+ \vee D_-$ hold (L2 and L3 — the two fields of the record); no rule $f$ from the natural numbers to the levels gives $f(n+1) \ll f(n)$ for all $n$ (L4 — there is no infinite descent along grounds); the order of levels is irreflexive and transitive (L5 — a strict order); there exists a strict order with an infinite descent, so foundedness adds its own content to a strict order — `laws_by_own_content`. L1 is not a part of this statement.
- For the sides of one distinction the L4 shape is equivalent to the L2 formula: $(D_+ \to \neg D_-) \leftrightarrow \neg(D_+ \wedge D_-)$ — `L4_for_sides_is_exclusivity`. The own content of L4 on the hierarchy of levels is a theorem with no premises: there is no infinite chain $f(n+1) \ll f(n)$ — `L4_grounds_are_founded`.
- L2 and L3 in two forms. For the sides of a distinction $\neg(D_+ \wedge D_-)$ and $D_+ \vee D_-$ are fields of the record, no axioms — `L2_from_distinction`, `L3_from_distinction`. For an arbitrary proposition $A$: $\neg(A \wedge \neg A)$ is proved with no axioms — `Law_of_NonContradiction`; $A \vee \neg A$ rests on excluded middle — `Law_of_ExcludedMiddle`; the removal of double negation $\neg\neg P \to P$ rests on it as well — `L4_double_negation`.
- The order of levels: no level is more fundamental than itself — `L5_hierarchy`; the order is transitive — `L5_transitivity`; the depth measure strictly grows along the order: $l_1 \ll l_2$ implies $\mathrm{depth}(l_1) < \mathrm{depth}(l_2)$ — `L5_no_infinite_descent`.
- The bundle of five formulas for an arbitrary distinction $D$: the equalities of the sides to themselves, $\neg(D_+ \wedge D_-)$, $D_+ \vee D_-$, $D_+ \to \neg D_-$, and the irreflexivity of the order of levels — `five_laws_from_distinction`. About the record $D$ itself the bundle holds its two rules; the last formula speaks about the type of levels and does not read $D$.
- The two rules of the record are jointly satisfiable: there exists a distinction for which $D_+$ holds and $D_-$ does not — `laws_consistent`. Exclusivity does not give exhaustion: there exists a pair of propositions $p$, $n$ for which $\neg(p \wedge n)$ and $p \to \neg n$ hold (together with the equalities $p = p$, $n = n$ and the irreflexivity of the order of levels), while $p \vee n$ does not — `L3_independence`. Both statements use no axioms.

## Difference from ZFC

In the customary construction the laws of identity, non-contradiction and excluded middle belong to the classical logical calculus on which ZFC stands, and the foundedness of membership is introduced by a separate axiom of regularity; the law of sufficient reason is not among the axioms. Here it is shown for each law what it rests on: exclusivity and exhaustion for the sides are given together with the record of a distinction as its two rules; excluded middle for an arbitrary proposition is taken as an axiom; the law of sufficient reason receives a formula — the foundedness of grounds — and on the inductively built hierarchy of levels it is proved, with no axioms. The laws themselves are classical in content.

## Uniqueness

Score — 1 out of 5, kind — exposition: standard content in a clear presentation.

New in the corpus: the laws L1–L5 receive here formulas checked by the compiler, and for each it is said whether it is given or proved. The law L4 is separated from its neighbours: for the sides of one distinction its shape is equivalent to the L2 formula, while its own content — the foundedness of grounds — is separated from the order L5 by the statement that a strict order with an infinite descent exists.

From the classics: the laws of identity, non-contradiction, excluded middle and sufficient reason, strict and founded order — classical logic and the standard theory of orders. The L1 formulas are the reflexivity of equality; excluded middle for an arbitrary proposition is taken as an axiom.

Place in the register of results: entry H75 names the file as a support (the law L4 as sufficient reason); entry H78 refers to it as the place of the project's law L4.
