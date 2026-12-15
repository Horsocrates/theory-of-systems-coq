---
file: "src/foundation/DistinctionCoDefinition.v"
status: audited
title: "Со-определение сторон различения: что в записи дано, что выведено и где
  входит исключённое третье"
title_en: "Co-definition of the sides of a distinction: what the record gives,
  what is derived, and where excluded middle enters"
summary: "У всякого различения каждая сторона равносильна отрицанию другой; два
  правила записи независимы. Из одного со-определения сторон выводятся
  непересечение и бинарность, без аксиом. Назначение стороны для всякой
  со-определённой пары равносильно исключённому третьему."
summary_en: "In every distinction each side is equivalent to the negation of the
  other; the two rules of the record are independent. Co-definition of the sides
  alone yields non-overlap and binarity, without axioms. Assigning a side for
  every co-defined pair is equivalent to excluded middle."
tags: []
key:
  [
    sides_codetermined,
    fields_iff_codefinition_and_assignment,
    binarity_from_codefinition,
    totality_from_codefinition_iff_EM,
    every_prop_distinguishes_iff_EM,
    no_partial_distinction,
    is_or_is_not_everywhere_iff_EM
  ]
uniqueness: { score: 3, kind: new-framing }
audit:
  date: "2026-12-15"
  models: [ "Claude Fable 5.2" ]
  blob: "021cf8262c9800709946bc54acf09ac0e64285d7"
---

<!-- Строка заголовка в коде: What the Distinction record yields BY DERIVATION
     Разделы — ровно эти заголовки; пустой раздел на сайт не выводится. Стандарт карточки: site/math/README.md -->

## О чём файл

Файл отвечает на вопрос, что запись различения `Distinction` даёт выводом и что в ней дано. Запись объявлена в `foundation/Distinction.v`: две стороны, `positive` и `negative`, и два правила-поля — `exclusive` (стороны не пересекаются; в чтении файла это закон L2 для сторон) и `exhaustive` (одна из сторон имеет место; закон L3 для сторон). Рядом с записью файл рассматривает пару высказываний $p$, $n$, связанную одним правилом со-определения $n \leftrightarrow \neg p$, и незавершённый акт `PendingDistinction` из `foundation/BinarityVsTotality.v`: стороны со-определены, назначения стороны среди его полей нет.

Ход — четыре ступени. Первая: у всякого различения каждая сторона равносильна отрицанию другой, и стороны различны; два правила записи независимы, и при одном из них со-определение может не выполняться. Вторая: из одного со-определения выводятся непересечение сторон и бинарность — дизъюнкцию $p \vee n$ нельзя опровергнуть; запись L4 «одна сторона даёт основание отрицать другую» и запись L2 «стороны не пересекаются» оказываются одним утверждением. Третья: назначение стороны, $p \vee n$, для всякой со-определённой пары равносильно исключённому третьему, в обе стороны. Четвёртая служит чтению «различение есть, его нет, есть потенциал»: в формулах потенциал — существование незавершённого акта с данными сторонами; он равносилен со-определению сторон и потому есть везде, где есть различение; потенциал вместе с отсутствием различения противоречив. Цена по компилятору: на исключённом третьем стоят четыре утверждения и одно определение раздела о том, что различение определено своими двумя сторонами; остальное — без аксиом.

## Главное

- У всякого различения $D$ отрицательная сторона равносильна отрицанию положительной, а положительная — отрицанию отрицательной: `sides_codetermined`. Стороны неравносильны (`sides_not_equivalent`) и различны как высказывания (`sides_distinct`). Равносильные положительные стороны двух различений дают равносильные отрицательные: `negative_determined_by_positive`. Без аксиом.
- Два правила записи независимы: покрытие $p \vee n$ не даёт непересечения для всех пар высказываний, и непересечение $\neg(p \wedge n)$ не даёт покрытия — `exclusive_not_from_exhaustive`, `exhaustive_not_from_exclusive`. Есть пара с покрытием и без со-определения и пара с непересечением и без со-определения: `codefinition_needs_exclusive`, `codefinition_needs_exhaustive`. Без аксиом.
- При посылке со-определения $n \leftrightarrow \neg p$ стороны не пересекаются, $\neg(p \wedge n)$, — `L2_from_codefinition`, и дизъюнкцию $p \vee n$ нельзя опровергнуть, $\neg\neg(p \vee n)$, — `binarity_from_codefinition`. Со-определение равносильно паре «непересечение и $\neg p \to n$» — `codefinition_is_nonoverlap_and_return`; бинарность получается из одной второй части этой пары — `binarity_from_backward_half`. Запись $p \to \neg n$ и запись $\neg(p \wedge n)$ — одно утверждение: `L4_form_iff_L2_form`. Без аксиом.
- Два поля записи равносильны паре «со-определение и назначение стороны»: $\neg(p \wedge n) \wedge (p \vee n) \leftrightarrow (n \leftrightarrow \neg p) \wedge (p \vee n)$ — `fields_iff_codefinition_and_assignment`. Назначение стороны для всякой со-определённой пары равносильно утверждению «для всякого высказывания $P$ верно $P \vee \neg P$», в обе стороны, — `totality_from_codefinition_iff_EM`; тому же равносильно «всякое высказывание есть положительная сторона некоторого различения» — `every_prop_distinguishes_iff_EM`. Различение с положительной стороной $P$ существует ровно тогда, когда $P \vee \neg P$, — `distinction_on_P_iff_decided`; различение, у которого положительная сторона имеет место, а отрицательная нет, существует — `distinction_exists_without_axiom`. Всё это доказано без аксиом.
- При исключённом третьем различение определено своими двумя сторонами: из равенства положительных сторон и равенства отрицательных следует равенство различений — `distinction_determined_by_sides`; цена — исключённое третье. Стороны всякого различения равносильны сторонам канонического различения `distinction_of` на его положительной стороне — `every_distinction_canonical_up_to_iff`; цена — исключённое третье: на нём построено определение `distinction_of`, названное в формулировке. То же без аксиом: для всякого различения есть решение о его положительной стороне, и построенное по этому решению различение `distinction_of_decided` имеет ту же положительную сторону и равносильную отрицательную — `every_distinction_canonical_closed`.
- Три случая для пары сторон. `potential_on` (существует незавершённый акт с данными сторонами) равносилен со-определению сторон — `potential_iff_codefinition`; `actual_on` (существует различение с данными сторонами) равносилен паре «потенциал и назначенная сторона» — `actual_iff_potential_and_assignment`. Потенциал вместе с отсутствием различения противоречив — `no_partial_distinction`; различения нет ровно тогда, когда стороны не со-определены, — `absent_iff_not_codefined`. Утверждение «различение есть или потенциала нет» нельзя опровергнуть — `is_or_is_not_irrefutable`; выдать этот выбор для всякой пары сторон равносильно исключённому третьему для всякого высказывания — `is_or_is_not_everywhere_iff_EM`; тому же равносильно «всякий потенциал завершается различением» — `every_potential_completes_iff_EM`. Без аксиом.

## Разница с ZFC

В привычном построении логика классическая: исключённое третье принято до всяких определений, высказывание и его отрицание берутся готовой парой, и утверждения «дизъюнкцию сторон нельзя опровергнуть» и «сторона назначена» там совпадают. Здесь различение — запись с двумя сторонами и двумя правилами, и цена каждого шага названа по компилятору: со-определение сторон, непересечение и бинарность — без аксиом; назначение стороны для всякой со-определённой пары — в точности исключённое третье; потенциал различения отделён от завершённого различения одним назначением стороны. Сами формулы — стандартная интуиционистская логика высказываний; отличие в том, что назначение стороны оценено отдельно от со-определения.

## Уникальность

Оценка 3 из 5, вид — новая рамка: известное содержание прочитано в строе E/R/R.

Новое в корпусе: роспись записи различения на данное и выведенное. Два правила записи независимы, и оба нужны для со-определения сторон; из одного со-определения выводятся непересечение и бинарность; назначение стороны отделено от них и равносильно исключённому третьему — в четырёх записях: для со-определённых пар, для утверждения «всякое высказывание есть положительная сторона некоторого различения», для завершения потенциала и для выбора между «различение есть» и «потенциала нет». Потенциал различения получил формулу — со-определение сторон — и отделён от различения одним назначением стороны. Цена каждого утверждения названа по компилятору.

Из классики: интуиционистская логика высказываний. Двойное отрицание дизъюнкции «высказывание или его отрицание» выводится в ней без аксиом, а сама эта дизъюнкция для всякого высказывания есть исключённое третье; независимость непересечения и покрытия — элементарный факт той же логики. Неразличимость доказательств при исключённом третьем взята из стандартной библиотеки (`proof_irrelevance_cci`).

## About the file

The file answers the question of what the distinction record `Distinction` yields by derivation and what is given in it. The record is declared in `foundation/Distinction.v`: two sides, `positive` and `negative`, and two rule fields — `exclusive` (the sides do not overlap; in the reading of the file this is the law L2 for the sides) and `exhaustive` (one of the sides holds; the law L3 for the sides). Beside the record the file considers a pair of propositions $p$, $n$ bound by the single rule of co-definition $n \leftrightarrow \neg p$, and the pending act `PendingDistinction` from `foundation/BinarityVsTotality.v`: the sides are co-defined, and the assignment of a side is not among its fields.

The course is four stages. First: in every distinction each side is equivalent to the negation of the other, and the sides are distinct; the two rules of the record are independent, and with one of them alone co-definition can fail. Second: co-definition alone yields non-overlap of the sides and binarity — the disjunction $p \vee n$ cannot be refuted; the form of L4 "one side grounds the denial of the other" and the form of L2 "the sides do not overlap" turn out to be one statement. Third: the assignment of a side, $p \vee n$, for every co-defined pair is equivalent to excluded middle, in both directions. The fourth serves the reading "the distinction is, it is not, there is a potential": in the formulas the potential is the existence of a pending act with the given sides; it is equivalent to co-definition of the sides and therefore holds wherever the distinction is; a potential together with the absence of the distinction is contradictory. The price by the compiler: four statements and one definition of the section on a distinction being determined by its two sides rest on excluded middle; the rest is without axioms.

## Highlights

- In every distinction $D$ the negative side is equivalent to the negation of the positive one, and the positive side to the negation of the negative one: `sides_codetermined`. The sides are not equivalent (`sides_not_equivalent`) and are distinct as propositions (`sides_distinct`). Equivalent positive sides of two distinctions give equivalent negative sides: `negative_determined_by_positive`. Without axioms.
- The two rules of the record are independent: coverage $p \vee n$ does not give non-overlap for all pairs of propositions, and non-overlap $\neg(p \wedge n)$ does not give coverage — `exclusive_not_from_exhaustive`, `exhaustive_not_from_exclusive`. There is a pair with coverage and without co-definition, and a pair with non-overlap and without co-definition: `codefinition_needs_exclusive`, `codefinition_needs_exhaustive`. Without axioms.
- With the premise of co-definition $n \leftrightarrow \neg p$ the sides do not overlap, $\neg(p \wedge n)$, — `L2_from_codefinition`, and the disjunction $p \vee n$ cannot be refuted, $\neg\neg(p \vee n)$, — `binarity_from_codefinition`. Co-definition is equivalent to the pair "non-overlap and $\neg p \to n$" — `codefinition_is_nonoverlap_and_return`; binarity is obtained from the second part of this pair alone — `binarity_from_backward_half`. The form $p \to \neg n$ and the form $\neg(p \wedge n)$ are one statement: `L4_form_iff_L2_form`. Without axioms.
- The two fields of the record are equivalent to the pair "co-definition and assignment of a side": $\neg(p \wedge n) \wedge (p \vee n) \leftrightarrow (n \leftrightarrow \neg p) \wedge (p \vee n)$ — `fields_iff_codefinition_and_assignment`. The assignment of a side for every co-defined pair is equivalent to the statement "for every proposition $P$, $P \vee \neg P$ holds", in both directions, — `totality_from_codefinition_iff_EM`; equivalent to the same is "every proposition is the positive side of some distinction" — `every_prop_distinguishes_iff_EM`. A distinction with positive side $P$ exists exactly when $P \vee \neg P$, — `distinction_on_P_iff_decided`; a distinction whose positive side holds and whose negative side does not hold exists — `distinction_exists_without_axiom`. All of this is proved without axioms.
- With excluded middle a distinction is determined by its two sides: equality of the positive sides and equality of the negative sides give equality of the distinctions — `distinction_determined_by_sides`; the price is excluded middle. The sides of every distinction are equivalent to the sides of the canonical distinction `distinction_of` on its positive side — `every_distinction_canonical_up_to_iff`; the price is excluded middle: the definition `distinction_of`, named in the statement, is built on it. The same without axioms: for every distinction there is a decision of its positive side, and the distinction `distinction_of_decided` built from this decision has the same positive side and an equivalent negative side — `every_distinction_canonical_closed`.
- Three cases for a pair of sides. `potential_on` (a pending act with the given sides exists) is equivalent to co-definition of the sides — `potential_iff_codefinition`; `actual_on` (a distinction with the given sides exists) is equivalent to the pair "potential and an assigned side" — `actual_iff_potential_and_assignment`. A potential together with the absence of the distinction is contradictory — `no_partial_distinction`; the distinction is absent exactly when the sides are not co-defined, — `absent_iff_not_codefined`. The statement "the distinction is, or there is no potential" cannot be refuted — `is_or_is_not_irrefutable`; handing this choice over for every pair of sides is equivalent to excluded middle for every proposition — `is_or_is_not_everywhere_iff_EM`; equivalent to the same is "every potential is completed by a distinction" — `every_potential_completes_iff_EM`. Without axioms.

## Difference from ZFC

In the usual construction the logic is classical: excluded middle is accepted before any definitions, a proposition and its negation are taken as a ready pair, and the statements "the disjunction of the sides cannot be refuted" and "a side is assigned" coincide there. Here a distinction is a record with two sides and two rules, and the price of every step is named by the compiler: co-definition of the sides, non-overlap and binarity — without axioms; the assignment of a side for every co-defined pair — exactly excluded middle; the potential of a distinction is separated from the completed distinction by one assignment of a side. The formulas themselves are standard intuitionistic propositional logic; the difference is that the assignment of a side is priced separately from co-definition.

## Uniqueness

Score 3 of 5, kind — new framing: known content read in the E/R/R order.

New in the corpus: the ledger of the distinction record into the given and the derived. The two rules of the record are independent, and both are needed for co-definition of the sides; co-definition alone yields non-overlap and binarity; the assignment of a side is separated from them and is equivalent to excluded middle — in four forms: for co-defined pairs, for the statement "every proposition is the positive side of some distinction", for the completion of a potential, and for the choice between "the distinction is" and "there is no potential". The potential of a distinction has received a formula — co-definition of the sides — and is separated from the distinction by one assignment of a side. The price of every statement is named by the compiler.

From the classics: intuitionistic propositional logic. The double negation of the disjunction "a proposition or its negation" is derived in it without axioms, while this disjunction itself for every proposition is excluded middle; the independence of non-overlap and coverage is an elementary fact of the same logic. Proof irrelevance under excluded middle is taken from the standard library (`proof_irrelevance_cci`).
