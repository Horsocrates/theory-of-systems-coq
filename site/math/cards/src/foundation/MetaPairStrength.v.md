---
file: "src/foundation/MetaPairStrength.v"
status: audited
title: "Порядок и Достаточное Основание по силе: что даёт строгий порядок, что
  даёт фундированность и чего недостаёт каждому"
title_en: "Order and Sufficient Ground by strength: what a strict order gives,
  what well-foundedness gives, and what each lacks"
summary: "Два свойства одного отношения сравнены по силе. Строгий порядок даёт
  асимметрию и отсутствие циклов и допускает бесконечный спуск: целые числа.
  Фундированность исключает бесконечный спуск и бывает без транзитивности: шаг
  на натуральных числах. Порядок уровней фундирован. Без аксиом."
summary_en: "Two properties of one relation are compared by strength. A strict
  order gives asymmetry and no cycles and admits infinite descent: the integers.
  Well-foundedness excludes infinite descent and can come without transitivity:
  the step on the naturals. The order of levels is well-founded. No axioms."
tags: []
key:
  [
    meta_pair_strength_capstone,
    order_no_mediated_cycle,
    order_does_not_give_anti_regress,
    wf_no_infinite_descent,
    wf_does_not_give_strict_order,
    wf_closure_is_founded_strict_order,
    level_lt_wf
  ]
uniqueness: { score: 3, kind: new-framing }
audit:
  date: "2026-12-15"
  models: [ "Claude Fable 5.2" ]
  blob: "33703402a306d62b63c191fbe810f6d2f8f3514d"
---

<!-- Строка заголовка в коде: Disentangling the two meta-roles: L5/order yields N, L4/grounding yields anti-regress
     Разделы — ровно эти заголовки; пустой раздел на сайт не выводится. Стандарт карточки: site/math/README.md -->

## О чём файл

Файл продолжает `GroundedOrderedStructure.v`, где мета-пара законов — Достаточное Основание (L4) и Порядок (L5) — записана одним отношением с одной посылкой фундированности. Здесь у одного отношения $R$ разведены два свойства: строгий порядок (иррефлексивность и транзитивность), который файл читает как сторону Порядка, и фундированность, которую он читает как сторону Достаточного Основания. Вопрос файла: какое следствие держится на каком свойстве и чего каждому свойству недостаёт. Формулы файла говорят о свойствах отношений; соотнесение их с законами L4 и L5 — чтение файла. Бесконечный спуск записан как правило $f$, которое каждому номеру $n$ ставит элемент носителя так, что $R(f(n+1), f(n))$ при каждом $n$.

Ход — четыре шага и приложение. При посылке строгого порядка отношение асимметрично и свободно от циклов любой длины. Бесконечный спуск строгий порядок допускает: свидетель — целые числа с порядком «меньше», и этот порядок тотальный. При посылке фундированности бесконечного спуска нет; доказана одна стрелка, обратная — от отсутствия бесконечного спуска к фундированности — горизонт файла. Другая сторона раздельности: фундированное отношение бывает нетранзитивным — таков шаг «следующий» на натуральных числах; транзитивное замыкание фундированного отношения есть строгий порядок и остаётся фундированным. Приложение — иерархия уровней ядра: её порядок фундирован, и для него выписаны пять свойств фундированного отношения. Иррефлексивность, асимметрию и отсутствие циклов даёт и одна фундированность (`meta_pair_demands` из `GroundedOrderedStructure.v`); строгий порядок добавляет к ним транзитивность. Все утверждения — без аксиом.

## Главное

- При посылке строгого порядка (отношение $R$ иррефлексивно и транзитивно) отношение асимметрично: из $R(x, y)$ следует $\neg R(y, x)$ — `order_asym`. Транзитивное замыкание $R^{+}$ такого отношения содержится в нём самом — `clos_trans_collapses`, поэтому циклов нет и через любое число посредников: $\neg R^{+}(x, x)$ для каждого $x$ — `order_no_mediated_cycle`. Посылки фундированности у этих утверждений нет.
- Строгий порядок допускает бесконечный спуск: существуют носитель и отношение на нём, которое есть строгий порядок и имеет бесконечный спуск, — `order_does_not_give_anti_regress`. Свидетель — целые числа с порядком «меньше» (`Zlt_strict_order`) и правило спуска $n \mapsto -n$ (`Zlt_has_infinite_descent`). Тот же свидетель — тотальный порядок: для любых двух чисел верно $R(x, y)$, или $x = y$, или $R(y, x)$ — `total_order_does_not_give_anti_regress`.
- При посылке фундированности отношения бесконечного спуска у него нет — `wf_no_infinite_descent`; это утверждение `no_infinite_descent` из `GroundedOrderedStructure.v`, записанное через определение спуска. Доказана одна стрелка: от фундированности к отсутствию спуска. У порядка «меньше» на натуральных числах бесконечного спуска нет — `nat_lt_terminates`. Два факта рядом — у порядка натуральных чисел бесконечного спуска нет, у порядка целых он есть — `finitization_boundary_on_order`. Шапка и комментарий файла читают эту пару как границу финитизации: завершение спуска — сторона элемента, спуск без завершения — сторона роли-предела; формула говорит о двух отношениях под одним знаком «меньше».
- Фундированное отношение может не быть строгим порядком: существуют носитель и отношение на нём, фундированное и лишённое свойства строгого порядка, — `wf_does_not_give_strict_order`. Свидетель — отношение шага на натуральных числах, $y = x + 1$: оно фундировано (`step_rel_wf`) и транзитивным не является (`step_rel_not_transitive`). Транзитивное замыкание всякого фундированного отношения есть строгий порядок и остаётся фундированным — `wf_closure_is_founded_strict_order`.
- Порядок уровней ядра `level_lt` фундирован — `level_lt_wf`; доказательство идёт через числовую меру, глубину уровня. Отсюда для него пять свойств: ни один уровень не лежит ниже себя; из «$L$ ниже $M$» следует, что $M$ не ниже $L$; из «$L$ ниже $M$» следует $L \neq M$; циклов через посредников нет; бесконечного спуска уровней нет — `tos_hierarchy_models_meta_pair`. Все пять получены из одной фундированности. Первое и пятое выписаны отдельно: `P1_from_meta_pair` — то же высказывание, что `P1_no_self_membership` ядра, — и `no_infinite_level_regress`.
- Сводная теорема из четырёх членов — `meta_pair_strength_capstone`: для любого отношения строгий порядок даёт асимметрию и отсутствие циклов; существует строгий порядок с бесконечным спуском; для любого отношения фундированность исключает бесконечный спуск; порядок уровней фундирован. Что порядок уровней есть ещё и строгий порядок, записано в `LawsFromDistinction.v`. Вторая сторона раздельности стоит отдельным утверждением — `wf_does_not_give_strict_order`.

## Разница с ZFC

Содержание стандартное: асимметрия и отсутствие циклов у строгого порядка, бесконечный убывающий ряд целых чисел, отсутствие бесконечного спуска у фундированного отношения — элементарная теория порядка, и шапка файла говорит это сама. В привычном построении фундированность определяют через минимальный элемент в каждом непустом подмножестве, а равносильность с отсутствием бесконечных убывающих последовательностей получают с зависимым выбором; последовательность при этом — завершённый объект. Здесь фундированность взята в индуктивной форме стандартной библиотеки (каждый элемент достижим), спуск записан как правило «номер → элемент носителя», и доказана одна стрелка — от фундированности к отсутствию спуска, без аксиом; обратная стрелка — горизонт. В теории множеств ZFC фундированность принадлежности — аксиома регулярности обо всём универсуме; здесь фундированность порядка уровней — теорема `level_lt_wf`.

## Уникальность

Оценка 3 из 5, вид — новая рамка: известный результат прочитан в строе E/R/R.

Новое в корпусе: два закона мета-пары разведены как два свойства одного отношения — Порядок (L5) как строгий порядок, Достаточное Основание (L4) как фундированность, — и для каждого названо, что оно даёт и чего ему недостаёт. Раздельность закреплена с обеих сторон двумя свидетелями: целые числа с порядком «меньше» (строгий тотальный порядок с бесконечным спуском) и шаг «следующий» на натуральных числах (фундированное отношение без транзитивности). Результат приложен к иерархии уровней ядра: её порядок фундирован (`level_lt_wf`), и высказывание P1 «ни один уровень не лежит ниже себя» получено из этой фундированности (`P1_from_meta_pair`).

Из классики: все факты о порядке элементарны, и шапка файла это оговаривает. Строгий порядок асимметричен и свободен от циклов; порядок целых чисел имеет бесконечный спуск; фундированное отношение бесконечного спуска не имеет. Фундированность по числовой мере и фундированность транзитивного замыкания взяты из стандартной библиотеки.

## About the file

The file continues `GroundedOrderedStructure.v`, where the meta-pair of laws — Sufficient Ground (L4) and Order (L5) — is written as one relation with one premise of well-foundedness. Here two properties of one relation $R$ are told apart: a strict order (irreflexivity and transitivity), which the file reads as the side of Order, and well-foundedness, which it reads as the side of Sufficient Ground. The question of the file: which consequence rests on which property, and what each property lacks. The formulas of the file speak of properties of relations; relating them to the laws L4 and L5 is the reading of the file. An infinite descent is written as a rule $f$ that assigns to every number $n$ an element of the carrier so that $R(f(n+1), f(n))$ for every $n$.

The course is four steps and an application. With the premise of a strict order the relation is asymmetric and free of cycles of any length. A strict order admits infinite descent: the witness is the integers with the order "less than", and this order is total. With the premise of well-foundedness there is no infinite descent; one arrow is proved, and the converse — from the absence of infinite descent to well-foundedness — is the horizon of the file. The other side of the separation: a well-founded relation can be non-transitive — such is the successor step on the natural numbers; the transitive closure of a well-founded relation is a strict order and stays well-founded. The application is the hierarchy of levels of the core: its order is well-founded, and five properties of a well-founded relation are written out for it. Irreflexivity, asymmetry and the absence of cycles are given by well-foundedness alone as well (`meta_pair_demands` from `GroundedOrderedStructure.v`); a strict order adds transitivity to them. All statements are without axioms.

## Highlights

- With the premise of a strict order (the relation $R$ is irreflexive and transitive) the relation is asymmetric: $R(x, y)$ implies $\neg R(y, x)$ — `order_asym`. The transitive closure $R^{+}$ of such a relation is contained in the relation itself — `clos_trans_collapses`, so there are no cycles through any number of links either: $\neg R^{+}(x, x)$ for every $x$ — `order_no_mediated_cycle`. These statements carry no premise of well-foundedness.
- A strict order admits infinite descent: there exist a carrier and a relation on it that is a strict order and has an infinite descent — `order_does_not_give_anti_regress`. The witness is the integers with the order "less than" (`Zlt_strict_order`) and the descent rule $n \mapsto -n$ (`Zlt_has_infinite_descent`). The same witness is a total order: for any two numbers $R(x, y)$, or $x = y$, or $R(y, x)$ holds — `total_order_does_not_give_anti_regress`.
- With the premise of well-foundedness a relation has no infinite descent — `wf_no_infinite_descent`; this is the statement `no_infinite_descent` from `GroundedOrderedStructure.v`, written through the definition of descent. One arrow is proved: from well-foundedness to the absence of descent. The order "less than" on the natural numbers has no infinite descent — `nat_lt_terminates`. Two facts side by side — the order of the natural numbers has no infinite descent, the order of the integers has one — `finitization_boundary_on_order`. The header and the comment of the file read this pair as the finitization boundary: termination of descent is the side of the element, descent without termination is the side of the role-limit; the formula speaks of two relations under one sign "less than".
- A well-founded relation need not be a strict order: there exist a carrier and a relation on it that is well-founded and lacks the property of a strict order — `wf_does_not_give_strict_order`. The witness is the step relation on the natural numbers, $y = x + 1$: it is well-founded (`step_rel_wf`) and is not transitive (`step_rel_not_transitive`). The transitive closure of every well-founded relation is a strict order and stays well-founded — `wf_closure_is_founded_strict_order`.
- The order of levels of the core `level_lt` is well-founded — `level_lt_wf`; the proof goes through a numerical measure, the depth of a level. Hence five properties for it: no level lies below itself; "$L$ is below $M$" implies that $M$ is not below $L$; "$L$ is below $M$" implies $L \neq M$; there are no cycles through links; there is no infinite descent of levels — `tos_hierarchy_models_meta_pair`. All five are obtained from well-foundedness alone. The first and the fifth are written out separately: `P1_from_meta_pair` — the same statement as `P1_no_self_membership` of the core — and `no_infinite_level_regress`.
- The summary theorem of four conjuncts — `meta_pair_strength_capstone`: for any relation a strict order gives asymmetry and the absence of cycles; there exists a strict order with infinite descent; for any relation well-foundedness excludes infinite descent; the order of levels is well-founded. That the order of levels is a strict order as well is stated in `LawsFromDistinction.v`. The second side of the separation stands as a separate statement — `wf_does_not_give_strict_order`.

## Difference from ZFC

The content is standard: asymmetry and the absence of cycles for a strict order, the infinite decreasing run of the integers, the absence of infinite descent for a well-founded relation — elementary order theory, and the header of the file says so itself. In the usual construction well-foundedness is defined through a minimal element in every non-empty subset, and its equivalence with the absence of infinite decreasing sequences is obtained with dependent choice; a sequence there is a completed object. Here well-foundedness is taken in the inductive form of the standard library (every element is accessible), a descent is written as a rule "number → element of the carrier", and one arrow is proved — from well-foundedness to the absence of descent, without axioms; the converse arrow is a horizon. In ZFC set theory the well-foundedness of membership is the axiom of regularity about the whole universe; here the well-foundedness of the order of levels is the theorem `level_lt_wf`.

## Uniqueness

Score 3 of 5, kind — new framing: a known result read in the E/R/R order.

New in the corpus: the two laws of the meta-pair are told apart as two properties of one relation — Order (L5) as a strict order, Sufficient Ground (L4) as well-foundedness — and for each it is named what it gives and what it lacks. The separation is fixed from both sides by two witnesses: the integers with the order "less than" (a strict total order with infinite descent) and the successor step on the natural numbers (a well-founded relation without transitivity). The result is applied to the hierarchy of levels of the core: its order is well-founded (`level_lt_wf`), and the statement P1 "no level lies below itself" is obtained from this well-foundedness (`P1_from_meta_pair`).

From the classics: all the facts about order are elementary, and the header of the file says so. A strict order is asymmetric and free of cycles; the order of the integers has an infinite descent; a well-founded relation has no infinite descent. Well-foundedness by a numerical measure and well-foundedness of the transitive closure are taken from the standard library.
