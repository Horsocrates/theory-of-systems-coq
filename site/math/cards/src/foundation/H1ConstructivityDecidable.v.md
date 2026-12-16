---
file: "src/foundation/H1ConstructivityDecidable.v"
status: audited
title: "Элемент или роль-предел на целых числах: вопрос о рациональном
  квадратном корне решён без аксиом"
title_en: "Element or role-limit on the integers: the question of a rational
  square root is decided without axioms"
summary: "Для всякого целого числа решено, есть ли у него рациональный
  квадратный корень. Сторона с корнем названа элементом, её отрицание —
  ролью-пределом. Альтернатива «элемент или роль-предел» на целых числах —
  теорема без аксиом; 36 — элемент, у 5, 32 и −3 рационального корня нет."
summary_en: "For every integer it is decided whether it has a rational square
  root. The side with a root is called element, its negation role-limit. The
  alternative element or role-limit on the integers is a theorem without axioms;
  36 is an element, while 5, 32 and −3 have no rational root."
tags: []
key:
  [
    decide_elementZ,
    element_or_rolelimit,
    ElementZ_iff_integer_square,
    rolelimit_5,
    rolelimit_neg3,
    H1_constructive_half_is_theorem
  ]
uniqueness: { score: 3, kind: new-framing }
audit:
  date: "2026-12-16"
  models: [ "Claude Fable 5.2" ]
  blob: "3568f9da559a6e6a6c9d409b270586d53d4b8ace"
---

<!-- Строка заголовка в коде: turning the H1 flagship from OBSERVATION into a THEOREM on a class.
     Разделы — ровно эти заголовки; пустой раздел на сайт не выводится. Стандарт карточки: site/math/README.md -->

## О чём файл

Файл решает вопрос: для целого числа $D$ есть ли рациональное число, квадрат которого равен $D$. В строе E/R/R это вопрос о роли «число, квадрат которого равен $D$»: если под роль подобран рациональный элемент, $D$ стоит на стороне «элемент» — предикат `ElementZ`. Сторона «роль-предел» — предикат `role_limit` — определена в файле как отрицание первой: рационального корня у $D$ нет. Правила приближения к корню формулы файла не содержат, и среди примеров этой стороны есть отрицательное число $-3$. Комментарии читают $D$ как дискриминант целочисленной матрицы $2 \times 2$; в формулы файла матрицы не входят, дискриминант матрицы появляется в формулах соседнего файла `H1ConstructivityComputable.v`, где тот же вопрос решает вычислимая булева функция.

Ход — сведение к натуральным числам. Для $D \ge 0$ вопрос передан проверке «натуральное число — полный квадрат» (`decide_sqrt` из `foundation/SortDecidable.v`); мост между рациональными и целыми числами — лемма `rational_square_is_perfect` из `stdlib/GeneralSqrt.v`: если квадрат рационального числа равен целому $n$, то $n$ — квадрат целого числа. Для $D < 0$ тот же мост показывает, что корня нет. Итог: для всякого целого $D$ сторона названа вместе с доказательством, без аксиом, и альтернатива «элемент или роль-предел» на целых числах есть теорема. Чтение, которому служит файл, — запись свода H1, и линий в ней две. Одна делит «равен конечному данному» и «никакому не равен»; здесь это «есть рациональный корень» и «рационального корня нет», и обе стороны доказаны без аксиом. Другая — решается ли вопрос сразу для всякого данного: на целых числах решается, и это держит `decide_elementZ`. Цена появляется там, где тот же вопрос задан о произвольном процессе (Глава 20.1 тома); формулы файла этого места не называют: это его горизонт.

## Главное

- Для всякого целого $D$ решено, есть ли рациональное $r$ с $r^2 = D$: названа одна из двух сторон вместе с её доказательством. Без аксиом; опора — проверка полного квадрата на натуральных числах и лемма о рациональном квадрате, равном целому: `decide_elementZ`.
- Всякое целое $D$ — элемент или роль-предел: этот случай исключённого третьего доказан, без аксиом. Это пропозициональная форма предыдущего утверждения: `element_or_rolelimit`.
- «$D$ — элемент» равносильно «$D$ — квадрат целого числа»: существует целое $m$ с $m^2 = D$; без аксиом. Решённый сорт тем самым есть сорт «полный квадрат или нет» на целых числах: `ElementZ_iff_integer_square`.
- Стороны исключают друг друга по определению: роль-предел определён как отрицание элемента, и утверждение имеет форму $\neg (P \land \neg P)$, где $P$ — «$D$ — элемент»: `not_both`.
- Примеры, все без аксиом: 36 — элемент, свидетель — число 6, `element_36`; у 5 и у 32 рационального корня нет — `rolelimit_5`, `rolelimit_32`; у $-3$ рационального корня нет — `rolelimit_neg3`.
- Итоговая теорема — конъюнкция шести утверждений: альтернатива для всякого $D$, взаимное исключение сторон и четыре примера: `H1_constructive_half_is_theorem`.

## Разница с ZFC

В привычном построении (теория множеств ZFC с классической логикой) альтернатива «у $D$ есть рациональный квадратный корень или его нет» верна по закону исключённого третьего для любого высказывания, и отдельного доказательства для неё не пишут. Здесь эта альтернатива получена решением: для каждого целого $D$ сторона названа вместе с доказательством, и аксиома в доказательство не входит — все утверждения файла без аксиом. Арифметическое содержание стандартное: проверка «целое число — полный квадрат» и утверждение, что целое число с рациональным квадратным корнем есть квадрат целого.

## Уникальность

Оценка 3 из 5, вид — новая рамка: известный результат прочитан в строе E/R/R.

Новое в корпусе: вопрос «есть ли у целого числа рациональный квадратный корень» прочитан как сорт «элемент или роль-предел» и решён для всякого целого без аксиом. Разрешитель полного квадрата на натуральных числах (`decide_sqrt`) перенесён на целые числа и рациональные корни через лемму `rational_square_is_perfect`; альтернатива сторон записана как доказанный случай исключённого третьего.

Из классики: разрешимость вопроса «целое число — полный квадрат» и утверждение, что целое число с рациональным квадратным корнем есть квадрат целого, — стандартная арифметика; обе опоры приходят в файл из `foundation/SortDecidable.v` и `stdlib/GeneralSqrt.v`.

Место в своде результатов: запись H37 называет файл в перечне своих четырёх файлов — разрешимость на степени два; файлы записей H38, H62 и H64 построены на его утверждениях `decide_elementZ` и `rolelimit_5`.

## About the file

The file settles a question: for an integer $D$, is there a rational number whose square equals $D$. In the E/R/R order this is a question about the role "a number whose square equals $D$": if a rational element has been selected for the role, $D$ stands on the "element" side — the predicate `ElementZ`. The "role-limit" side — the predicate `role_limit` — is defined in the file as the negation of the first: $D$ has no rational root. The formulas of the file contain no rule of approximation to the root, and the examples of this side include the negative number $-3$. The comments read $D$ as the discriminant of an integer $2 \times 2$ matrix; matrices do not enter the formulas of the file, and the discriminant of a matrix appears in the formulas of the neighbouring file `H1ConstructivityComputable.v`, where the same question is decided by a computable boolean function.

The course is a reduction to the natural numbers. For $D \ge 0$ the question is handed to the test "a natural number is a perfect square" (`decide_sqrt` from `foundation/SortDecidable.v`); the bridge between the rational and the integer numbers is the lemma `rational_square_is_perfect` from `stdlib/GeneralSqrt.v`: if the square of a rational number equals an integer $n$, then $n$ is the square of an integer. For $D < 0$ the same bridge shows that there is no root. The result: for every integer $D$ the side is named together with a proof, without axioms, and the alternative "element or role-limit" on the integers is a theorem. The reading the file serves is entry H1 of the summary of results, and there are two lines in it. One separates "equal to a finite datum" from "equal to none"; here these are "there is a rational root" and "there is no rational root", and both sides are proved without axioms. The other asks whether the question is decided at once for every datum: on the integers it is, and this is held by `decide_elementZ`. A price appears where the same question is asked about an arbitrary process (Chapter 20.1 of the tome); the formulas of the file do not name that place: it is its horizon.

## Highlights

- For every integer $D$ it is decided whether there is a rational $r$ with $r^2 = D$: one of the two sides is named together with its proof. Without axioms; the support is the perfect-square test on the natural numbers and the lemma on a rational square equal to an integer: `decide_elementZ`.
- Every integer $D$ is an element or a role-limit: this case of excluded middle is proved, without axioms. It is the propositional form of the previous statement: `element_or_rolelimit`.
- "$D$ is an element" is equivalent to "$D$ is the square of an integer": there exists an integer $m$ with $m^2 = D$; without axioms. The decided sort is thereby the sort "perfect square or not" on the integers: `ElementZ_iff_integer_square`.
- The sides exclude each other by definition: role-limit is defined as the negation of element, and the statement has the form $\neg (P \land \neg P)$, where $P$ is "$D$ is an element": `not_both`.
- Examples, all without axioms: 36 is an element, the witness is the number 6, `element_36`; 5 and 32 have no rational root — `rolelimit_5`, `rolelimit_32`; $-3$ has no rational root — `rolelimit_neg3`.
- The final theorem is a conjunction of six statements: the alternative for every $D$, the mutual exclusion of the sides and the four examples: `H1_constructive_half_is_theorem`.

## Difference from ZFC

In the usual construction (ZFC set theory with classical logic) the alternative "$D$ has a rational square root or it has none" holds by the law of excluded middle for any proposition, and no separate proof is written for it. Here this alternative is obtained by a decision: for every integer $D$ the side is named together with a proof, and no axiom enters the proof — all statements of the file are without axioms. The arithmetical content is standard: the test "an integer is a perfect square" and the statement that an integer with a rational square root is the square of an integer.

## Uniqueness

Score 3 of 5, kind — new framing: a known result read in the E/R/R order.

New in the corpus: the question "does an integer have a rational square root" is read as the sort "element or role-limit" and decided for every integer without axioms. The perfect-square decider on the natural numbers (`decide_sqrt`) is carried over to the integers and rational roots through the lemma `rational_square_is_perfect`; the alternative of the sides is written down as a proved case of excluded middle.

From the classics: the decidability of the question "an integer is a perfect square" and the statement that an integer with a rational square root is the square of an integer are standard arithmetic; both supports come into the file from `foundation/SortDecidable.v` and `stdlib/GeneralSqrt.v`.

Place in the digest of results: record H37 names the file in the list of its four files — decidability at degree two; the files of records H38, H62 and H64 are built on its statements `decide_elementZ` and `rolelimit_5`.
