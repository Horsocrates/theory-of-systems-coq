---
file: "src/foundation/PrinciplesFromLaws.v"
status: audited
title: "Принципы P1–P4 как свойства типов ядра: что держат формулы"
title_en: "The principles P1–P4 as properties of the kernel types: what the
  formulas hold"
summary: "Четыре принципа Теории Систем записаны как свойства типов ядра:
  порядок уровней иррефлексивен, метка уровня критерия лежит ниже уровня,
  интенсиональное равенство систем — эквивалентность, значение процесса на
  каждом шаге — дробь. Законы L1–L5 посылками не стоят; всё без аксиом."
summary_en: "The four principles of the Theory of Systems as properties of
  kernel types: the order of levels is irreflexive, a criterion's level label
  lies below its level, intensional equality of systems is an equivalence, a
  process value at each step is a fraction. The laws L1–L5 are not premises; no
  axioms."
tags: []
key:
  [
    four_principles_from_five_laws,
    P1_from_L1_L5,
    P1_asymmetry,
    P2_structural,
    P2_no_circularity,
    P3_from_L1_L4,
    P4_from_L5
  ]
uniqueness: { score: 2, kind: methods }
audit:
  date: "2026-12-15"
  models: [ "Claude Fable 5.2" ]
  blob: "afc12101429b651bf71d26cb814e175cf23624db"
---

<!-- Строка заголовка в коде: P1-P4 as properties of the kernel types (their derivation from L1-L5: the text)
     Разделы — ровно эти заголовки; пустой раздел на сайт не выводится. Стандарт карточки: site/math/README.md -->

## О чём файл

Файл записывает четыре принципа Теории Систем — P1 (иерархия), P2 (предшествование критерия), P3 (интенсиональное тождество), P4 (конечная актуальность) — формулами и показывает, чем каждый держится в формализации. Каждая формула есть свойство одного из типов ядра: типа уровней `Level` с порядком $\ll$ (запись $l_1 \ll l_2$ читается «уровень $l_1$ лежит ниже уровня $l_2$», ближе к основанию), записи критерия `Criterion`, записи системы `System` и типа процесса — правила, которое каждому номеру шага ставит в соответствие рациональное число. В чтении статьи автора принципы выводятся из законов логики: P1 из L1 и L5, P2 из L5, P3 из L1 и L4, P4 из L5; имена утверждений хранят это чтение. Формулы файла говорят о типах ядра; законы посылками в них не стоят. Вывод P1 с законами в посылках стоит в соседнем файле `PrinciplesFromLawsDerived.v`; вывод P2, P3 и P4 из законов — горизонт.

Ход такой. P1 — иррефлексивность порядка уровней и то, что из неё следует: асимметрия порядка, положение всякого уровня ниже следующего, пример двух первых уровней. P2 — поле записи критерия: критерий уровня $L$ несёт метку уровня, лежащую ниже $L$. P3 — интенсиональное равенство систем, определённое как совпадение трёх полей записи; оно есть отношение эквивалентности. P4 — свойства выбранных типов по их конструкторам: значение процесса на каждом шаге — дробь, номер шага — нуль или следующий за некоторым номером. Итог — одно утверждение, конъюнкция четырёх свойств. Все утверждения файла — без аксиом.

## Главное

- P1, иерархия. Ни один уровень не лежит ниже самого себя: $\neg(l \ll l)$ для всякого уровня $l$ — `P1_from_L1_L5`. Та же формула стоит ещё под двумя именами: `P1_no_self_membership` (чтение: система не содержит саму себя) и `P1_blocks_russell`. Формула говорит о порядке уровней; систем, принадлежности и построения Рассела в ней нет.
- Порядок уровней асимметричен: при посылке $l_1 \ll l_2$ верно $\neg(l_2 \ll l_1)$ — `P1_asymmetry`. Всякий уровень лежит ниже следующего за ним — `P1_level_step`; первый уровень лежит ниже второго, а второй ниже первого не лежит — `P1_concrete_L1_L2`.
- P2, предшествование критерия. У всякого критерия $C$ уровня $L$ метка уровня лежит ниже $L$ — `P2_structural`; то же через определение `P2_valid` — `P2_from_L5`. Это поле `crit_level_valid` записи `Criterion`: предшествование записано в определение, и критерий строится только вместе с ним. Критерия уровня $L$, чья метка равна самому $L$, не существует — `P2_no_circularity`.
- P3, интенсиональное тождество. Интенсиональное равенство систем `systems_intensionally_equal` — совпадение трёх полей записи `System`: критерия, границы позиций и ограничения единственности. Оно рефлексивно, симметрично и транзитивно — `P3_reflexivity`, `P3_symmetry`, `P3_transitivity`. При трёх посылках — равенстве каждого из трёх полей — системы интенсионально равны: `P3_from_L1_L4`; заключение есть конъюнкция посылок, то есть само определение.
- P4, конечная актуальность. Для всякого процесса $R$ и всякого шага $n$ значение $R(n)$ есть дробь с целым числителем и положительным целым знаменателем, а номер $n$ — нуль или следующий за некоторым $m$ — `P4_from_L5`. Обе части — свойства типов по их конструкторам: всякое рациональное число есть такая дробь — `P4_no_completed_infinity`, то же для значения шага — `P4_finite_at_each_stage`; всякое натуральное число — нуль или следующее — `P4_nat_finite`. Равенство значений двух шагов разрешимо: $R(n) \equiv R(m)$ или $\neg(R(n) \equiv R(m))$, где $\equiv$ — равенство дробей как рациональных чисел, — `P4_determinate_stages`. P4 держится выбором типа процесса «шаг → рациональное число»: это решение построения.
- Четыре свойства одним утверждением — конъюнкция: порядок уровней иррефлексивен; метка уровня всякого критерия лежит ниже его уровня; интенсиональное равенство рефлексивно; значение всякого процесса на всяком шаге — дробь: `four_principles_from_five_laws`. Та же формула стоит под вторым именем `derivation_chain`. Посылок в конъюнкции нет; от P3 в неё входит рефлексивность, от P4 — запись значения дробью. Без аксиом.

## Разница с ZFC

В привычном построении самопринадлежность множества исключает аксиома регулярности, тождество множеств задаёт аксиома объёмности — равны множества с одними и теми же элементами, — а бесконечное множество вводится аксиомой бесконечности как завершённый объект. Здесь те же места заняты свойствами типов ядра. Уровни образуют индуктивный тип со строгим порядком, и его иррефлексивность доказана. Предшествование критерия записано полем записи: критерий строится вместе с доказательством того, что его метка лежит ниже уровня. Равенство систем определено по полям записи системы — критерию, границе позиций и ограничению единственности; состав элементов в определение не входит. Процесс есть правило «шаг → рациональное число», и значение каждого шага — дробь. Принадлежность в формулах файла не встречается; о ней говорит соседний файл `PrinciplesFromLawsDerived.v`. Все утверждения — без аксиом.

## Уникальность

Оценка 2 из 5, вид — методы: непривычная формализация стандартного содержания.

Новое в корпусе: четыре принципа Теории Систем получают формулы над типами ядра, и по каждому названо, чем он держится: P1 — доказанной иррефлексивностью порядка уровней, P2 — полем записи критерия, P3 — определением равенства систем по трём полям, P4 — выбором типа процесса. Формулы отделены от чтения статьи: вывод принципов из законов L1–L5 остаётся рассуждением текста, а вывод P1 с законами в посылках стоит в `PrinciplesFromLawsDerived.v`.

Из классики: иррефлексивность и асимметрия строгого порядка; иерархия уровней, исключающая самопринадлежность, — ход теории типов Рассела и аксиомы регулярности; рефлексивность, симметричность и транзитивность равенства; запись рационального числа дробью и разбор натурального числа на нуль и следующее. Типы уровней, критерия и системы, о которых говорят формулы, определены в файле ядра `TheoryOfSystems_Core_ERR.v`.

## About the file

The file writes the four principles of the Theory of Systems — P1 (hierarchy), P2 (criterion precedence), P3 (intensional identity), P4 (finite actuality) — as formulas and shows what each rests on in the formalization. Every formula is a property of one of the kernel types: the type of levels `Level` with the order $\ll$ (the notation $l_1 \ll l_2$ reads "level $l_1$ lies below level $l_2$", closer to the foundation), the record of a criterion `Criterion`, the record of a system `System`, and the type of a process — a rule that assigns a rational number to every step number. In the reading of the author's article the principles are derived from the laws of logic: P1 from L1 and L5, P2 from L5, P3 from L1 and L4, P4 from L5; the names of the statements keep this reading. The formulas of the file speak of the kernel types; the laws do not stand in them as premises. The derivation of P1 with the laws as premises stands in the neighbouring file `PrinciplesFromLawsDerived.v`; the derivation of P2, P3 and P4 from the laws is a horizon.

The course is as follows. P1 is the irreflexivity of the order of levels and what follows from it: the asymmetry of the order, the position of every level below the next one, the example of the first two levels. P2 is a field of the record of a criterion: a criterion of level $L$ carries a level label that lies below $L$. P3 is the intensional equality of systems, defined as the coincidence of three fields of the record; it is an equivalence relation. P4 is the properties of the chosen types by their constructors: the value of a process at every step is a fraction, a step number is zero or the successor of some number. The result is one statement, the conjunction of four properties. All statements of the file are proved without axioms.

## Highlights

- P1, hierarchy. No level lies below itself: $\neg(l \ll l)$ for every level $l$ — `P1_from_L1_L5`. The same formula stands under two more names: `P1_no_self_membership` (reading: a system does not contain itself) and `P1_blocks_russell`. The formula speaks of the order of levels; systems, membership and Russell's construction are not in it.
- The order of levels is asymmetric: with the premise $l_1 \ll l_2$, $\neg(l_2 \ll l_1)$ holds — `P1_asymmetry`. Every level lies below the next one — `P1_level_step`; the first level lies below the second, and the second does not lie below the first — `P1_concrete_L1_L2`.
- P2, criterion precedence. For every criterion $C$ of level $L$ the level label lies below $L$ — `P2_structural`; the same through the definition `P2_valid` — `P2_from_L5`. This is the field `crit_level_valid` of the record `Criterion`: the precedence is written into the definition, and a criterion is built only together with it. A criterion of level $L$ whose label equals $L$ itself does not exist — `P2_no_circularity`.
- P3, intensional identity. The intensional equality of systems `systems_intensionally_equal` is the coincidence of three fields of the record `System`: the criterion, the position bound and the uniqueness constraint. It is reflexive, symmetric and transitive — `P3_reflexivity`, `P3_symmetry`, `P3_transitivity`. With three premises — the equality of each of the three fields — the systems are intensionally equal: `P3_from_L1_L4`; the conclusion is the conjunction of the premises, that is, the definition itself.
- P4, finite actuality. For every process $R$ and every step $n$ the value $R(n)$ is a fraction with an integer numerator and a positive integer denominator, and the number $n$ is zero or the successor of some $m$ — `P4_from_L5`. Both parts are properties of the types by their constructors: every rational number is such a fraction — `P4_no_completed_infinity`, the same for the value of a step — `P4_finite_at_each_stage`; every natural number is zero or a successor — `P4_nat_finite`. The equality of the values of two steps is decidable: $R(n) \equiv R(m)$ or $\neg(R(n) \equiv R(m))$, where $\equiv$ is the equality of fractions as rational numbers, — `P4_determinate_stages`. P4 is held by the choice of the type of a process, "step → rational number": this is a decision of the construction.
- The four properties in one statement — a conjunction: the order of levels is irreflexive; the level label of every criterion lies below its level; intensional equality is reflexive; the value of every process at every step is a fraction: `four_principles_from_five_laws`. The same formula stands under a second name, `derivation_chain`. The conjunction has no premises; from P3 it takes reflexivity, from P4 the writing of a value as a fraction. Without axioms.

## Difference from ZFC

In the usual construction the self-membership of a set is excluded by the axiom of regularity, the identity of sets is given by the axiom of extensionality — sets with the same elements are equal — and an infinite set is introduced by the axiom of infinity as a completed object. Here the same places are taken by properties of the kernel types. The levels form an inductive type with a strict order, and its irreflexivity is proved. The precedence of a criterion is written as a field of the record: a criterion is built together with the proof that its label lies below the level. The equality of systems is defined by the fields of the record of a system — the criterion, the position bound and the uniqueness constraint; the composition of elements does not enter the definition. A process is the rule "step → rational number", and the value of every step is a fraction. Membership does not occur in the formulas of the file; the neighbouring file `PrinciplesFromLawsDerived.v` speaks of it. All statements are proved without axioms.

## Uniqueness

Score 2 of 5, kind — methods: an unusual formalization of standard content.

New in the corpus: the four principles of the Theory of Systems receive formulas over the kernel types, and for each it is named what it rests on: P1 — the proved irreflexivity of the order of levels, P2 — a field of the record of a criterion, P3 — the definition of the equality of systems by three fields, P4 — the choice of the type of a process. The formulas are separated from the reading of the article: the derivation of the principles from the laws L1–L5 remains the argument of the text, and the derivation of P1 with the laws as premises stands in `PrinciplesFromLawsDerived.v`.

From the classics: the irreflexivity and asymmetry of a strict order; a hierarchy of levels that excludes self-membership — the move of Russell's type theory and of the axiom of regularity; the reflexivity, symmetry and transitivity of equality; the writing of a rational number as a fraction and the case analysis of a natural number into zero and a successor. The types of levels, of a criterion and of a system, of which the formulas speak, are defined in the kernel file `TheoryOfSystems_Core_ERR.v`.
