---
file: "src/foundation/LevelAscent.v"
status: audited
title: "Глубина уровня, следующий уровень и нумерация иерархий"
title_en: "Level depth, immediate successors and the numbering of hierarchies"
summary: "Глубина основания равна единице. Каждый уровень достигается за
  конечное число шагов и имеет следующий уровень. Наибольшего уровня нет. Такая
  же нумерация работает для любой структуры с инъективным шагом, основанием вне
  образа шага и принципом индукции."
summary_en: "The base has depth one. Every level is reached in finitely many
  steps and has an immediate successor. There is no highest level. The same
  numbering works for any structure with an injective step, a base outside its
  image and a principle of induction."
tags: []
key:
  [
    level_depth_counts_from_one,
    hierarchy_is_finite_from_below,
    LS_is_next_level,
    ascent_has_no_top,
    every_hierarchy_is_the_level_series,
    level_induction_from_nat_ind,
    nat_induction_from_Level_ind
  ]
uniqueness: { score: 2, kind: methods }
audit:
  date: "2026-12-15"
  models: [ "GPT-6 (Codex)", "Claude Fable 5.2" ]
  blob: "224f84af7966cb1dc9831206d5a08c72f2cdd358"
---

<!-- Строка заголовка в коде: The hierarchical path: the depth of a level counts from
     Разделы — ровно эти заголовки; пустой раздел на сайт не выводится. Стандарт карточки: site/math/README.md -->

## О чём файл

Сколько шагов отделяет уровень от основания и каков его номер в ряду? Уровень `L1` сам служит основанием. Его индекс равен нулю, а глубина — единице. На следующем уровне `LS L1` пройден один шаг, глубина равна двум. Разница сохраняется на любом уровне. Функция `level_to_nat` из `LevelNatIso.v` считает шаги, а `level_depth` учитывает и само основание.

Тип уровней `Level` задан индуктивно в `TheoryOfSystems_Core_ERR.v`. Файл исследует порядок этих уровней и устанавливает, при каких условиях тем же способом можно пронумеровать элементы другой структуры. Вывод самой иерархии из закона порядка L5 — горизонт этой работы. Все утверждения доказаны без аксиом.

## Главное

- Каждому положительному целому числу соответствует ровно один уровень такой глубины (`positive_number_is_depth_of_one_level`). Уровень ближе к основанию тогда и только тогда, когда его глубина меньше. Порядок и взаимную обратимость переходов между уровнями и положительными числами устанавливает `level_depth_counts_from_one`.
- Чтобы получить уровень глубины $n$, достаточно применить операцию `LS` к основанию ровно $n-1$ раз. Бесконечный строгий спуск по уровням невозможен. Оба утверждения входят в `hierarchy_is_finite_from_below`.
- У каждого уровня есть ровно один ближайший следующий уровень. Любой более высокий уровень либо совпадает с ним, либо лежит ещё выше (`LS_is_next_level`, `every_level_has_next`). Поэтому наибольшего уровня нет (`ascent_has_no_top`).
- Пусть операция шага инъективна, основание нельзя получить шагом и действует индукция от основания по этому шагу. Тогда отображение `of_level` задаёт взаимно однозначное соответствие уровней и элементов структуры. Оно переводит `L1` в основание, а `LS` в шаг структуры (`every_hierarchy_is_the_level_series`).
- Индукцию по натуральным числам можно перенести на уровни (`level_induction_from_nat_ind`), а индукцию по уровням — на числа (`nat_induction_from_Level_ind`). В первом направлении равенство, возвращающее исходный уровень после перехода к числу и обратно, уже опирается на индукцию по уровням. Во втором направлении аналогичное равенство опирается на индукцию по числам.

## Разница с ZFC

Здесь используются стандартные свойства натурального ряда. В ZFC натуральные числа можно представить конечными ординалами. Здесь счёт ведётся на индуктивном типе уровней. Начало отсчёта задаётся определением функции, поэтому один и тот же порядок допускает нумерацию и с нуля, и с единицы.

## Уникальность

Оценка — 2 из 5, вид — методы.

Вклад файла в корпус — связь между глубиной, отсчитываемой от единицы, порядком уровней и общей схемой нумерации через основание и шаг. В доказательстве видно, какую работу выполняет каждая посылка. Первые два условия обеспечивают различимость образов разных уровней (`of_level_injective`). Индукция даёт охват всех элементов структуры (`of_level_surjective`).

Классическое содержание — теорема о том, что структуры, удовлетворяющие условиям Дедекинда — Пеано с индукцией по всем свойствам, изоморфны натуральному ряду.

## About the file

How many steps separate a level from the base, and what is its position in the series? The level `L1` is itself the base. Its index is zero and its depth is one. At the next level `LS L1`, one step has been taken and the depth is two. The difference persists at every level. The function `level_to_nat` from `LevelNatIso.v` counts the steps, while `level_depth` also counts the base itself.

The level type `Level` is defined inductively in `TheoryOfSystems_Core_ERR.v`. The file studies the order of these levels and establishes when the same numbering applies to the elements of another structure. Deriving the hierarchy itself from the law of order L5 remains on the research horizon. All results are proved without axioms.

## Highlights

- For each positive integer there is exactly one level of that depth (`positive_number_is_depth_of_one_level`). A level is closer to the base if and only if its depth is smaller. The theorem `level_depth_counts_from_one` establishes the order correspondence and the two inverse maps between levels and positive integers.
- A level of depth $n$ is obtained by applying `LS` to the base exactly $n-1$ times. An infinite strictly descending sequence of levels is impossible. Both results are part of `hierarchy_is_finite_from_below`.
- Every level has exactly one immediate successor. Any higher level either coincides with that successor or lies above it (`LS_is_next_level`, `every_level_has_next`). Hence there is no highest level (`ascent_has_no_top`).
- Suppose the step is injective, the base is outside its image, and induction holds from the base along the step. Then the map `of_level` gives a bijection between levels and elements of the structure. It sends `L1` to the base and `LS` to the step of the structure (`every_hierarchy_is_the_level_series`).
- Induction on natural numbers transfers to levels (`level_induction_from_nat_ind`), and induction on levels transfers to numbers (`nat_induction_from_Level_ind`). In the first direction, the proof that converting a level to a number and back recovers the original level already uses induction on levels. In the other direction, the corresponding proof uses induction on numbers.

## Difference from ZFC

The proof uses standard properties of the natural numbers. In ZFC, natural numbers can be represented by finite ordinals. Here the count is defined on an inductive type of levels. The counting function determines the starting point, so the same order admits both zero-based and one-based numbering.

## Uniqueness

Rating — 2 out of 5, kind — methods.

The file contributes an explicit link between one-based depth, the order of levels and the general numbering by a base and a step. The proof shows what each premise contributes. The first two conditions ensure that distinct levels have distinct images (`of_level_injective`). Induction ensures that every element of the structure occurs in the image (`of_level_surjective`).

The classical result is that structures satisfying the Dedekind–Peano conditions with induction over all properties are isomorphic to the natural numbers with zero and successor.
