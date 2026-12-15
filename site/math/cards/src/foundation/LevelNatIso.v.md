---
file: "src/foundation/LevelNatIso.v"
status: audited
title: "Нумерация уровней и сохранение строгого порядка"
title_en: "Numbering the levels and preserving strict order"
summary: "Позиция уровня равна числу шагов от основания, глубина — числу шагов
  плюс один. Доказано, что нумерация с нуля взаимно однозначна и сохраняет
  порядок в обе стороны. По тем же позициям сопоставлены две записи иерархии в
  проекте."
summary_en: "A level’s position counts the steps from the base. Its depth is one
  greater. Numbering from zero gives a bijection that preserves and reflects
  order. The same positions match the two representations of the hierarchy used
  in the project."
tags: []
key:
  [
    core_level_is_peano,
    level_lt_iff_nat_lt,
    level_depth_eq,
    level_count_is_unique,
    level_of_count_is_unique,
    core_to_hier_is_unique,
    core_to_hier_order
  ]
uniqueness: { score: 2, kind: methods }
audit:
  date: "2026-12-15"
  models: [ "GPT-6 (Codex)", "Claude Fable 5.2" ]
  blob: "a666ea09b129f4edc398c9065d83dd9f0e30dea6"
---

<!-- Строка заголовка в коде: F-12: the Core Level hierarchy IS Peano/nat (on the L1/LS type the repo uses)
     Разделы — ровно эти заголовки; пустой раздел на сайт не выводится. Стандарт карточки: site/math/README.md -->

## О чём файл

Сколько шагов нужно сделать от основания иерархии, чтобы дойти до третьего уровня? Два. Поэтому у третьего уровня позиция 2 и глубина 3. Файл устанавливает связь этих двух способов счёта для каждого уровня.

В ядре проекта тип `Level` задан основанием `L1` и операцией перехода к следующему уровню `LS`. Правило `level_to_nat` считает шаги от основания, а `nat_to_level` строит уровень по числу шагов. Через этот счёт файл сопоставляет иерархию ядра с отдельно заданной иерархией из `L5_NatFromHierarchy.v`. Все утверждения доказаны без аксиом.

## Главное

- Каждому уровню соответствует ровно одно натуральное число, включая ноль, и каждому такому числу — ровно один уровень. Оба перехода возвращают исходное значение при обратном ходе. Шаг к следующему уровню прибавляет единицу к позиции. Это входит в сводную теорему `core_level_is_peano`.
- Один уровень предшествует другому тогда и только тогда, когда его позиция меньше. Так строгий порядок `level_lt` можно проверять по числам в обе стороны (`level_lt_iff_nat_lt`).
- Глубина `level_depth` всегда на единицу больше позиции. У основания глубина 1 и позиция 0 (`level_depth_eq`).
- Если нумерация присваивает основанию ноль и при каждом шаге прибавляет единицу, то она совпадает с `level_to_nat` на каждом уровне. Если обратное правило ставит нулю в соответствие основание и каждому следующему числу — следующий уровень, то оно совпадает с `nat_to_level` на каждом числе (`level_count_is_unique`, `level_of_count_is_unique`).
- Переходы между двумя записями иерархии взаимно обратны (`core_hier_core`, `hier_core_hier`). Всякое отображение из ядра во вторую запись, которое сохраняет основание и шаг, совпадает с `core_to_hier` на каждом уровне. Этот переход сохраняет строгий порядок в обе стороны (`core_to_hier_is_unique`, `core_to_hier_order`).

## Разница с ZFC

Математическое содержание стандартно. В ZFC натуральные числа можно представить конечными ординалами. Здесь уровни и натуральные числа заданы как два индуктивных типа, у каждого есть основание и операция перехода к следующему. Их соответствие доказывается индукцией по этим построениям.

## Уникальность

Оценка — 2 из 5, вид — методы.

Вклад в проект состоит в том, что нумерация и сравнение доказаны непосредственно для уровней ядра. С отдельной записью иерархии из `L5_NatFromHierarchy.v` установлено явное соответствие, при котором можно переносить сравнения уровней в обе стороны.

Из классической математики взяты рекурсивное задание счёта и доказательство его единственности по индукции. Форму иерархии задаёт само определение уровня. Горизонт этой работы — вывод такой иерархии из закона порядка L5.

## About the file

How many steps does it take to reach the third level from the base of the hierarchy? Two. The third level therefore has position 2 and depth 3. The file establishes the relation between these two ways of counting for every level.

The core of the project defines the type `Level` by a base `L1` and a successor operation `LS`. The rule `level_to_nat` counts steps from the base, and `nat_to_level` constructs a level from the number of steps. The file uses this count to match the core hierarchy with the hierarchy defined separately in `L5_NatFromHierarchy.v`. All statements are proved without axioms.

## Highlights

- Each level corresponds to exactly one natural number, with zero included, and each such number to exactly one level. Both round trips recover the starting value. Moving to the next level adds one to the position. These results are part of `core_level_is_peano`.
- One level precedes another if and only if its position is smaller. The numbering thus preserves and reflects the strict order `level_lt` (`level_lt_iff_nat_lt`).
- The depth `level_depth` is always one greater than the position. The base has depth 1 and position 0 (`level_depth_eq`).
- Any numbering that assigns zero to the base and adds one at each step agrees with `level_to_nat` at every level. Any rule in the other direction that maps zero to the base and each successive number to the next level agrees with `nat_to_level` at every number (`level_count_is_unique`, `level_of_count_is_unique`).
- The maps between the two representations of the hierarchy are mutual inverses (`core_hier_core`, `hier_core_hier`). Every map from the core to the second representation that preserves the base and the successor agrees with `core_to_hier` at every level. This map preserves and reflects strict order (`core_to_hier_is_unique`, `core_to_hier_order`).

## Difference from ZFC

The mathematical content is standard. In ZFC, natural numbers can be represented by finite ordinals. Here levels and natural numbers are defined as two inductive types, each with a base and a successor operation. Their correspondence is proved by induction on those constructions.

## Uniqueness

Score 2 out of 5, category — methods.

The contribution to the project is a proof of the numbering and order properties directly for the core levels. An explicit correspondence with the separate representation in `L5_NatFromHierarchy.v` allows comparisons of levels to be transferred in both directions.

Recursive counting and the proof of its uniqueness by induction are standard mathematics. The definition of a level specifies the shape of the hierarchy. Deriving this structure from the law of order L5 remains on the research horizon.
