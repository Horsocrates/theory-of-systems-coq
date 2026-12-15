---
file: "src/foundation/AsymmetricDistinction.v"
status: audited
title: "Перестановка сторон различения и цена обратного пути в канонической паре"
title_en: "Swapping the sides of a distinction and the price of the way back in
  the canonical pair"
summary: "Различение — запись из двух сторон и двух правил. Перестановка сторон
  даёт зеркало, и оно отличается от самого различения. В канонической паре
  отрицательная сторона есть отрицание положительной по определению; обратный
  путь сразу для всех высказываний равносилен исключённому третьему."
summary_en: "A distinction is a record of two sides and two rules. Swapping the
  sides gives the mirror, and it differs from the distinction itself. In the
  canonical pair the negative side is the negation of the positive by
  definition; the way back for all propositions at once is equivalent to
  excluded middle."
tags: []
key:
  [
    way_back_is_excluded_middle,
    asymmetry_inherent,
    swap_changes_positive_of_any,
    distinction_asymmetric,
    negation_presupposes_affirmation,
    marked_greater_than_unmarked
  ]
uniqueness: { score: 3, kind: new-framing }
audit:
  date: "2026-12-15"
  models: [ "Claude Fable 5.2" ]
  blob: "32f9315e689c6249b0cbc208e37ee8118bbcdbd8"
---

<!-- Строка заголовка в коде: Distinction is structurally asymmetric
     Разделы — ровно эти заголовки; пустой раздел на сайт не выводится. Стандарт карточки: site/math/README.md -->

## О чём файл

Файл отвечает на вопрос, что формулы держат о неравноправии двух сторон различения. Различение взято из `Distinction.v`: это запись из двух сторон — положительной и отрицательной, обе суть высказывания, — и двух правил: стороны не выполняются вместе (`exclusive`), одна из них выполняется (`exhaustive`). Каноническое различение `distinction_of` строится по высказыванию $P$ и имеет стороны $P$ и $\neg P$; это определение построено на исключённом третьем. Чтение, которому служит файл: положительная сторона дана, отрицательная определена через неё; отмеченной стороне отвечает 1, неотмеченной — 0. Файл разводит чтение и формулы и в заключительной заметке называет, что держит каждая формула.

Ход такой. Вводится перестановка сторон `swap_distinction`: она определена для всякого различения, так что зеркало различения — снова различение. Без аксиом доказано: зеркало отличается от самого различения (из двух правил записи), двойная перестановка возвращает те же стороны (по определению). Затем назван обратный путь. В канонической паре отрицательная сторона есть отрицание положительной по определению; переход от отрицания отрицательной стороны к положительной сразу для всех высказываний равносилен исключённому третьему — `way_back_is_excluded_middle`, без аксиом. Метки `mark` и `unmark` — константы 1 и 0, пара `distinction_order` записана определением, `before`, `after` и `distinction_direction` — другие имена сторон. Отношения порядка и стрелы среди формул файла нет: это его горизонт; за стрелой файл отсылает к `ArrowFromDistinction.v` и `L5_Arrow.v`.

## Главное

- Для всякого различения $D$ зеркало отличается от него: $\mathrm{swap}(D) \ne D$; положительная сторона $D$ не равна положительной стороне зеркала, отрицательная — отрицательной. Иначе: две стороны различения — разные высказывания. Доказательство стоит на двух правилах записи, без аксиом: `asymmetry_inherent`; ядро — `swap_changes_positive_of_any`.
- Для канонического различения то же утверждение есть $P \ne \neg P$: `distinction_asymmetric`. По определению положительная сторона этого различения есть $P$, отрицательная — $\neg P$ (`positive_is_given`, `negative_depends_on_positive`), положительная сторона зеркала — $\neg P$ (`swap_changes_positive`). Доказательства без аксиом; определение `distinction_of`, о котором идёт речь, построено на исключённом третьем.
- Двойная перестановка возвращает те же стороны: `swap_involution_positive`, `swap_involution_negative`. Направление `distinction_direction` — другое имя положительной стороны: двойная перестановка его сохраняет, одиночная меняет — `direction_stable`. Без аксиом.
- Путь туда и обратно. Для всякого высказывания $A$ из $A$ следует $\neg\neg A$; при посылке $A \lor \neg A$ из $\neg\neg A$ следует $A$ — `negation_presupposes_affirmation`. Сразу для всех высказываний: $(\forall P,\ P \leftrightarrow \neg\neg P) \leftrightarrow (\forall P,\ P \lor \neg P)$ — `way_back_is_excluded_middle`. Обе теоремы без аксиом: вторая называет цену обратного пути и её не платит. Формулы записаны о высказываниях, пара $(P, \neg P)$ в них развёрнута.
- `mark` и `unmark` — константы 1 и 0, своих аргументов они не читают. `marked_greater_than_unmarked` есть $0 < 1$ при двух посылках — доказательстве положительной и доказательстве отрицательной стороны одного различения; вместе эти посылки не выполняются: при положительной стороне отрицательная ведёт к противоречию — `negative_vacuous_when_positive`, правило `exclusive`. Пара `distinction_order` равна $(1, 0)$ по определению, `one_precedes_zero_in_distinction` читает её компоненты: порядок «1 прежде 0» в файле записан, выводом он не получен.
- `before` и `after` — другие имена двух сторон; `before_after_exclusive` и `before_after_exhaustive` — два правила записи под этими именами. Итоговая теорема `asymmetric_distinction_summary` собирает пять пунктов: стороны канонического различения, $P \ne \neg P$, двойная перестановка на положительной стороне, два правила записи, $0 < 1$. Её цена — исключённое третье (в формулировке стоит `distinction_of`); остальные утверждения файла — без аксиом.

## Разница с ZFC

Содержание формул стандартное: равносильность снятия двойного отрицания и исключённого третьего — известный факт интуиционистской логики. Разница в том, что считается. В привычном построении логика классическая: $\neg\neg P$ отождествляется с $P$, исключённое третье входит в логику без счёта, и у пары $(P, \neg P)$ нет признака, по которому одна сторона дана, а другая определена через неё. Здесь различение — запись с двумя сторонами и двумя правилами, исключённое третье — названная цена. Запись принимает перестановку сторон, и стороны в ней различны; неравноправие сторон канонической пары измерено этой ценой: путь от $P$ к $\neg\neg P$ свободен, обратный путь сразу для всех высказываний равносилен исключённому третьему.

## Уникальность

Оценка 3 из 5, вид — новая рамка: известный результат прочитан в строе E/R/R.

Новое в корпусе: неравноправие сторон различения получило формулу и цену. Запись различения принимает перестановку сторон — зеркало различения есть различение, — и стороны в ней разные высказывания. Неравноправие отнесено к канонической паре: отрицательная сторона есть отрицание положительной по определению, обратный путь сразу для всех высказываний равносилен исключённому третьему. Чтения автора — метки 1 и 0, «1 прежде 0», направление, «до» и «после» — отделены от формул: константы и пара записаны определениями, имена сторон названы именами.

Из классики: различение с отмеченной и неотмеченной стороной — Дж. Спенсер-Браун, «Законы формы»; равносильность снятия двойного отрицания и исключённого третьего, вывод $\neg\neg A$ из $A$ без исключённого третьего и неравенство $P \ne \neg P$ — стандартные факты интуиционистской логики.

## About the file

The file answers the question of what the formulas hold about the inequality of the two sides of a distinction. A distinction is taken from `Distinction.v`: it is a record of two sides — the positive and the negative, both of them propositions — and two rules: the sides do not hold together (`exclusive`), one of them holds (`exhaustive`). The canonical distinction `distinction_of` is built from a proposition $P$ and has the sides $P$ and $\neg P$; this definition is built on excluded middle. The reading the file serves: the positive side is given, the negative is defined through it; the marked side answers to 1, the unmarked to 0. The file separates the reading from the formulas and, in its closing note, names what each formula holds.

The course is as follows. The swap of sides `swap_distinction` is introduced: it is defined for every distinction, so the mirror of a distinction is again a distinction. Proved without axioms: the mirror differs from the distinction itself (from the two rules of the record), and a double swap returns the same sides (by definition). Then the way back is named. In the canonical pair the negative side is the negation of the positive by definition; the passage from the negation of the negative side to the positive, for all propositions at once, is equivalent to excluded middle — `way_back_is_excluded_middle`, without axioms. The marks `mark` and `unmark` are the constants 1 and 0, the pair `distinction_order` is written by a definition, and `before`, `after` and `distinction_direction` are other names of the sides. No order relation and no arrow is among the formulas of the file: this is its horizon; for the arrow the file refers to `ArrowFromDistinction.v` and `L5_Arrow.v`.

## Highlights

- For every distinction $D$ the mirror differs from it: $\mathrm{swap}(D) \ne D$; the positive side of $D$ is not equal to the positive side of the mirror, and the negative to the negative. In other words: the two sides of a distinction are different propositions. The proof stands on the two rules of the record, without axioms: `asymmetry_inherent`; its core is `swap_changes_positive_of_any`.
- For the canonical distinction the same statement is $P \ne \neg P$: `distinction_asymmetric`. By definition the positive side of this distinction is $P$, the negative is $\neg P$ (`positive_is_given`, `negative_depends_on_positive`), and the positive side of the mirror is $\neg P$ (`swap_changes_positive`). The proofs are without axioms; the definition `distinction_of`, which the statements speak of, is built on excluded middle.
- A double swap returns the same sides: `swap_involution_positive`, `swap_involution_negative`. The direction `distinction_direction` is another name of the positive side: a double swap keeps it, a single swap changes it — `direction_stable`. Without axioms.
- The way there and back. For every proposition $A$, from $A$ follows $\neg\neg A$; with the premise $A \lor \neg A$, from $\neg\neg A$ follows $A$ — `negation_presupposes_affirmation`. For all propositions at once: $(\forall P,\ P \leftrightarrow \neg\neg P) \leftrightarrow (\forall P,\ P \lor \neg P)$ — `way_back_is_excluded_middle`. Both theorems are without axioms: the second names the price of the way back and does not pay it. The formulas are written about propositions, with the pair $(P, \neg P)$ unfolded in them.
- `mark` and `unmark` are the constants 1 and 0; they do not read their arguments. `marked_greater_than_unmarked` is $0 < 1$ with two premises — a proof of the positive and a proof of the negative side of one distinction; together these premises do not hold: with the positive side the negative leads to a contradiction — `negative_vacuous_when_positive`, the rule `exclusive`. The pair `distinction_order` equals $(1, 0)$ by definition, and `one_precedes_zero_in_distinction` reads its components: the order "1 before 0" is recorded in the file, it is not obtained by derivation.
- `before` and `after` are other names of the two sides; `before_after_exclusive` and `before_after_exhaustive` are the two rules of the record under these names. The closing theorem `asymmetric_distinction_summary` collects five points: the sides of the canonical distinction, $P \ne \neg P$, the double swap on the positive side, the two rules of the record, $0 < 1$. Its price is excluded middle (the statement contains `distinction_of`); the other statements of the file are without axioms.

## Difference from ZFC

The content of the formulas is standard: the equivalence of double-negation elimination and excluded middle is a known fact of intuitionistic logic. The difference lies in what is counted. In the usual construction the logic is classical: $\neg\neg P$ is identified with $P$, excluded middle enters the logic uncounted, and the pair $(P, \neg P)$ carries no mark by which one side is given and the other is defined through it. Here a distinction is a record with two sides and two rules, and excluded middle is a named price. The record admits the swap of sides, and the sides in it are different; the inequality of the sides of the canonical pair is measured by this price: the way from $P$ to $\neg\neg P$ is free, the way back for all propositions at once is equivalent to excluded middle.

## Uniqueness

Score 3 of 5, kind — new framing: a known result read in the E/R/R order.

New in the corpus: the inequality of the sides of a distinction has received a formula and a price. The record of a distinction admits the swap of sides — the mirror of a distinction is a distinction — and the sides in it are different propositions. The inequality is referred to the canonical pair: the negative side is the negation of the positive by definition, and the way back for all propositions at once is equivalent to excluded middle. The author's readings — the marks 1 and 0, "1 before 0", direction, "before" and "after" — are separated from the formulas: the constants and the pair are written by definitions, the names of the sides are called names.

From the classics: a distinction with a marked and an unmarked side — G. Spencer-Brown, "Laws of Form"; the equivalence of double-negation elimination and excluded middle, the derivation of $\neg\neg A$ from $A$ without excluded middle and the inequality $P \ne \neg P$ are standard facts of intuitionistic logic.
