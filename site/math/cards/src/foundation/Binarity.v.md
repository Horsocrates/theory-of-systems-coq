---
file: "src/foundation/Binarity.v"
status: audited
title: "Две стороны различения как тип из двух значений; арифметика степеней двойки"
title_en: "The two sides of a distinction as a type of two values; the
  arithmetic of powers of two"
summary: "Тип сторон различения объявлен с двумя значениями, отмеченной и
  неотмеченной: они различны, и третьей нет. Функция два в степени K задана
  рекурсией: значения положительны, строго растут, значение определяет
  показатель. Состояния в файле не перечисляются. Все утверждения — без аксиом."
summary_en: "The type of sides of a distinction is declared with two values,
  marked and unmarked: they are distinct, and there is no third. Two to the
  power K is given by recursion: the values are positive, grow strictly, and
  determine the exponent. No states are enumerated. All statements are without
  axioms."
tags: []
key:
  [
    L2_exclusive,
    L3_exhaustive,
    new_dist_doubles,
    pow_strict_mono,
    pow_injective
  ]
uniqueness: { score: 2, kind: new-framing }
audit:
  date: "2026-12-15"
  models: [ "Claude Fable 5.2" ]
  blob: "bc1557b06965cc2f62587d03329c2e7766983453"
---

<!-- Строка заголовка в коде: E: Side (Marked/Unmarked), two_pow, microstates
     Разделы — ровно эти заголовки; пустой раздел на сайт не выводится. Стандарт карточки: site/math/README.md -->

## О чём файл

Файл задаёт две опоры двоичной линии корпуса: тип сторон `Side` и функцию `two_pow`. Тип `Side` объявлен с двумя значениями — `Marked` (отмеченная сторона) и `Unmarked` (неотмеченная сторона). Два утверждения читают это объявление: значения различны, и всякая сторона есть одно из двух. Двоичность в этом файле вложена объявлением типа: формулы говорят о типе из двух значений. То, что в каждом различении держится ровно одна из двух сторон, доказано в `DistinctionSideRole.v` (`exactly_one_side_holds`).

Вторая часть — функция `two_pow`, то есть $2^K$, заданная рекурсией: $2^0 = 1$, $2^{K+1} = 2 \cdot 2^K$. Имя `microstates` (микросостояния) дано ей определением: `microstates n` есть `two_pow n`. Файл доказывает арифметику этой функции: значения положительны, соседние значения различаются строго, меньший показатель даёт меньшее значение, значение определяет показатель; восемь значений вычислены. Состояния в файле не перечисляются: то, что двоичных записей длины $K$ ровно $2^K$ при любом полном перечислении без повторов и что записей длины $K+1$ вдвое больше, чем записей длины $K$, доказано в `BitStringCount.v`. Чтения, названные в комментариях файла, — принцип Ландауэра, энтропия как счёт различений, закон L5 — формул в этом файле не имеют: это его горизонт. Все утверждения файла — без аксиом.

## Главное

- Две стороны различны: `Marked` и `Unmarked` — разные значения типа `Side`. Утверждение читает объявление типа с двумя конструкторами; без аксиом: `L2_exclusive`.
- Третьей стороны нет: всякое значение типа `Side` есть `Marked` или `Unmarked` — `L3_exhaustive`. Формула говорит о значениях типа `Side`. Ту же формулу под вторым именем держит `exactly_two_sides`; «ровно две» дают два утверждения вместе — различие сторон и отсутствие третьей.
- Удвоение — определяющее равенство функции: $2^{K+1} = 2 \cdot 2^K$ — `pow_double`; то же равенство для `microstates`, которая по определению есть `two_pow`, — `new_dist_doubles`. Формула говорит об арифметике функции; состояния в файле не перечисляются.
- Значения положительны: $0 < 2^K$ — `pow_positive`. При шаге показателя значение не убывает: $2^K \le 2^{K+1}$ — `pow_monotone`; то же для `microstates` — `more_dist_more_states`.
- Строгий рост: соседние значения различаются строго, $2^K < 2^{K+1}$, — `pow_strict_step`; при посылке $K < M$ выполняется $2^K < 2^M$ — `pow_strict_mono`; значение определяет показатель: из равенства $2^K = 2^M$ следует $K = M$ — `pow_injective`. Утверждение `pow_strict_monotone` сравнивает показатели $K$ и $K+2$: $2^K < 2^{K+2}$.
- Значения вычислены: $2^0, 2^1, \dots, 2^6$ равны 1, 2, 4, 8, 16, 32, 64 — от `pow_0` до `pow_6`; $2^{10} = 1024$ — `pow_10`.

## Разница с ZFC

Содержание стандартное: тип из двух значений и арифметика степеней двойки. В привычном построении две возможности — элементы множества $\{0, 1\}$, а $2^K$ — число функций из множества с $K$ элементами в $\{0, 1\}$, то есть число его подмножеств. Здесь две стороны заданы объявлением индуктивного типа с двумя конструкторами, и оба утверждения о сторонах — различие и отсутствие третьей — читаются из объявления разбором случаев; $2^K$ задано правилом рекурсии по натуральному числу, а счёт двоичных записей вынесен в `BitStringCount.v`. Все утверждения — без аксиом.

## Уникальность

Оценка 2 из 5, вид — новая рамка: непривычная формализация стандартного содержания.

Новое в корпусе: стороны различения записаны типом `Side` из двух значений — отмеченной и неотмеченной; два чтения его объявления названы по законам L2 и L3 — `L2_exclusive` (стороны различны) и `L3_exhaustive` (третьей нет); число $2^K$ получило имя `microstates`, и это имя задано определением. Тип `Side` и функция `two_pow` служат опорой файлам о стороне как роли (`DistinctionSideRole.v`) и о счёте двоичных записей (`BitStringCount.v`).

Из классики: тип из двух значений и разбор двух случаев; степень двойки, её положительность, строгая монотонность и взаимная однозначность показателя и значения — элементарная арифметика натуральных чисел; $2^K$ как число двоичных записей длины $K$ — элементарная комбинаторика.

## About the file

The file sets two supports of the binary line of the corpus: the type of sides `Side` and the function `two_pow`. The type `Side` is declared with two values — `Marked` (the marked side) and `Unmarked` (the unmarked side). Two statements read this declaration: the values are distinct, and every side is one of the two. In this file binarity is put in by the declaration of the type: the formulas speak of a type of two values. That in every distinction exactly one of the two sides holds is proved in `DistinctionSideRole.v` (`exactly_one_side_holds`).

The second part is the function `two_pow`, that is $2^K$, given by recursion: $2^0 = 1$, $2^{K+1} = 2 \cdot 2^K$. The name `microstates` is given to it by definition: `microstates n` is `two_pow n`. The file proves the arithmetic of this function: the values are positive, neighbouring values differ strictly, a smaller exponent gives a smaller value, the value determines the exponent; eight values are computed. States are not enumerated in the file: that the binary records of length $K$ number exactly $2^K$ under any complete enumeration without repeats, and that the records of length $K+1$ are twice as many as the records of length $K$, is proved in `BitStringCount.v`. The readings named in the comments of the file — Landauer's principle, entropy as a count of distinctions, the law L5 — have no formulas in this file: they are its horizon. All statements of the file are without axioms.

## Highlights

- The two sides are distinct: `Marked` and `Unmarked` are different values of the type `Side`. The statement reads the declaration of the type with two constructors; without axioms: `L2_exclusive`.
- There is no third side: every value of the type `Side` is `Marked` or `Unmarked` — `L3_exhaustive`. The formula speaks of the values of the type `Side`. The same formula under a second name is held by `exactly_two_sides`; "exactly two" is given by the two statements together — the distinctness of the sides and the absence of a third.
- Doubling is the defining equation of the function: $2^{K+1} = 2 \cdot 2^K$ — `pow_double`; the same equation for `microstates`, which by definition is `two_pow`, — `new_dist_doubles`. The formula speaks of the arithmetic of the function; states are not enumerated in the file.
- The values are positive: $0 < 2^K$ — `pow_positive`. At a step of the exponent the value does not decrease: $2^K \le 2^{K+1}$ — `pow_monotone`; the same for `microstates` — `more_dist_more_states`.
- Strict growth: neighbouring values differ strictly, $2^K < 2^{K+1}$, — `pow_strict_step`; with the premise $K < M$ we have $2^K < 2^M$ — `pow_strict_mono`; the value determines the exponent: the equality $2^K = 2^M$ gives $K = M$ — `pow_injective`. The statement `pow_strict_monotone` compares the exponents $K$ and $K+2$: $2^K < 2^{K+2}$.
- Values are computed: $2^0, 2^1, \dots, 2^6$ equal 1, 2, 4, 8, 16, 32, 64 — from `pow_0` to `pow_6`; $2^{10} = 1024$ — `pow_10`.

## Difference from ZFC

The content is standard: a type of two values and the arithmetic of powers of two. In the usual construction the two possibilities are the elements of the set $\{0, 1\}$, and $2^K$ is the number of functions from a set of $K$ elements into $\{0, 1\}$, that is, the number of its subsets. Here the two sides are given by the declaration of an inductive type with two constructors, and both statements about the sides — distinctness and the absence of a third — are read from the declaration by case analysis; $2^K$ is given by a rule of recursion on the natural number, and the count of binary records is placed in `BitStringCount.v`. All statements are without axioms.

## Uniqueness

Score 2 of 5, kind — new framing: an unusual formalization of standard content.

New in the corpus: the sides of a distinction are written as the type `Side` of two values — marked and unmarked; two readings of its declaration are named after the laws L2 and L3 — `L2_exclusive` (the sides are distinct) and `L3_exhaustive` (there is no third); the number $2^K$ received the name `microstates`, and this name is given by definition. The type `Side` and the function `two_pow` serve as a support for the files on the side as a role (`DistinctionSideRole.v`) and on the count of binary records (`BitStringCount.v`).

From the classics: a type of two values and the analysis of two cases; the power of two, its positivity, strict monotonicity and the one-to-one correspondence of exponent and value — elementary arithmetic of the natural numbers; $2^K$ as the number of binary records of length $K$ — elementary combinatorics.
