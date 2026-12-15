---
file: "src/foundation/BinarityVsTotality.v"
status: audited
title: "Расщепление закона L3: бинарность — теорема без аксиом, тотальность —
  исключённое третье"
title_en: "The split of the law L3: binarity is a theorem without axioms,
  totality is excluded middle"
summary: "Закон исключённого третьего L3 разделён на два тезиса. Бинарность —
  третий статус опровержим — доказана без аксиом, и уже для акта различения до
  назначения стороны. Тотальность — сторона у всякого высказывания уже назначена
  — есть аксиома; в запись различения она входит одним аргументом."
summary_en: "The law of excluded middle L3 is split into two theses. Binarity —
  a third status is refutable — is proved without axioms, even for an act of
  distinction before a side is assigned. Totality — every proposition already
  has its side — is the axiom; it enters the Distinction record by one
  argument."
tags: []
key:
  [
    L3_binarity,
    pending_binarity,
    totality_completes,
    distinction_of_is_actualization,
    completed_occupies_exactly_one_cell,
    pending_never_two_cells,
    every_pending_has_cell_iff_excluded_middle
  ]
uniqueness: { score: 3, kind: new-framing }
audit:
  date: "2026-12-15"
  models: [ "Claude Fable 5.2" ]
  blob: "d9fbbbb8937fcb40403d9e3cc4277d1d49b32462"
---

<!-- Строка заголовка в коде: L3 split: binarity is a theorem, totality is the axiom
     Разделы — ровно эти заголовки; пустой раздел на сайт не выводится. Стандарт карточки: site/math/README.md -->

## О чём файл

Файл отвечает на вопрос о статусе закона исключённого третьего L3: что в нём доказано и что принято. Закон разделён на два тезиса. Бинарность — у различения две стороны, третий статус опровержим: для всякого высказывания $P$ доказано $\neg\neg(P \lor \neg P)$, без аксиом. Тотальность — у всякого высказывания одна из двух сторон уже назначена: $P \lor \neg P$; это аксиома исключённого третьего, новых аксиом файл не объявляет. Разделяет тезисы акт назначения.

Ход — дать акту назначения собственное место. Запись `PendingDistinction` — незавершённый акт различения: две стороны, вторая равносильна отрицанию первой (со-определение), вместе они невозможны; назначение стороны в поля записи не входит, и такая запись строится по всякому высказыванию без аксиом (`pending_of`). Функция `actualize` берёт незавершённый акт и свидетеля «одна из сторон выполнена» и выдаёт каноническую запись различения `Distinction`. Каноническое построение `distinction_of` оказывается этой функцией, применённой к исключённому третьему: аксиома входит одним аргументом. Последний раздел связывает тип двух клеток `Side` с обоими актами и измеряет тотальность: «у каждого незавершённого акта клетка уже есть» равносильно исключённому третьему. Недоказуемость исключённого третьего в исчислении и чтение тотальности как режима счёта формул в файле не имеют: первое — внешний факт, на который файл ссылается, второе — тезис прозы; для файла это горизонт.

## Главное

- Для всякого высказывания $P$ доказано $\neg\neg(P \lor \neg P)$: статус «ни $P$, ни $\neg P$» опровержим. Посылок нет, без аксиом: `L3_binarity`. Для сравнения рядом стоит закон непротиворечия $\neg(P \land \neg P)$, тоже без аксиом: `L2_constructive`.
- Бинарность держится уже для незавершённого акта: для всякой записи `PendingDistinction` доказано двойное отрицание утверждения «выполнена положительная или отрицательная сторона» — `pending_binarity`, без аксиом. Доказательство читает одну половину со-определения; для такого акта «выполнена одна из сторон» равносильно «$P$ или $\neg P$» о его положительной стороне — `pending_sides_are_P_or_not_P`. Несовместность сторон следует из со-определения: `codef_gives_exclusive`.
- Назначение записано функцией: `actualize` по незавершённому акту и свидетелю «одна из сторон выполнена» строит запись `Distinction`, и стороны остаются прежними — `actualize_sides`. У всякой записи `Distinction` одна из сторон выполнена; это проекция поля записи: `L3_completed`. Оба утверждения без аксиом.
- Тотальность: всякое высказывание решено, то есть $P \lor \neg P$, — это аксиома исключённого третьего под именем `classic_decides`. С ней у всякого незавершённого акта есть завершённый с теми же сторонами: `totality_completes`; цена — исключённое третье.
- Мост к каноническому построению: `distinction_of` от высказывания $P$ равно `actualize`, применённой к `pending_of` от $P$ и к исключённому третьему для $P$; равенство держится по вычислению. `pending_of` и `actualize` определены без аксиом, так что исключённое третье входит в каноническую запись одним аргументом — назначением: `distinction_of_is_actualization`. Цена самого утверждения — исключённое третье.
- Две клетки и акты. Тип `Side` состоит из двух значений (`side_binarity` читает его объявление). Запись `Distinction` занимает ровно одну клетку — `completed_occupies_exactly_one_cell`; незавершённый акт никогда не занимает две — `pending_never_two_cells`; «ни одной клетки» для него опровержимо — `pending_no_cell_is_refutable`; клетка находится ровно тогда, когда его положительная сторона решена, — `pending_cell_iff_decided`. Итог: «у каждого незавершённого акта клетка уже есть» равносильно исключённому третьему для всех высказываний, и обе стороны равносильности доказаны без аксиом — `every_pending_has_cell_iff_excluded_middle`.

## Разница с ZFC

В привычном построении — классическая логика, на которой стоит теория множеств ZFC, — исключённое третье есть правило самой логики: $P \lor \neg P$ доступно для всякого высказывания, и его употребление в доказательстве отдельно не отмечается; двузначность и назначение значения составляют там один закон. Здесь закон разделён. Бинарность — $\neg\neg(P \lor \neg P)$, интуиционистская теорема, известная от Брауэра, — доказана без аксиом. Тотальность принята аксиомой, и цена каждого утверждения названа по компилятору: утверждения о тотальности и мост к канонической записи — исключённое третье, остальные — без аксиом. Место входа аксиомы в запись различения указано точно: один аргумент, назначение стороны.

## Уникальность

Оценка — 3 из 5, вид — новая рамка: известный результат прочитан в строе E/R/R.

Новое в корпусе: закон L3 разделён на бинарность (теоремы без аксиом) и тотальность (аксиома исключённого третьего), а между ними поставлен акт назначения — запись незавершённого акта `PendingDistinction` и переход `actualize` к канонической записи. Равенство `distinction_of_is_actualization` указывает место входа исключённого третьего в каноническое построение — один аргумент. Тотальность измерена: «у каждого незавершённого акта клетка уже есть» равносильно исключённому третьему.

Из классики: двойное отрицание исключённого третьего — теорема интуиционистской логики (Брауэр); закон непротиворечия, доказуемый без аксиом; исключённое третье как аксиома классической логики. Доказательства файла коротки: тавтологии интуиционистской логики и проекции полей записей.

Место в своде результатов: запись H92 «Расщепление L3: бинарность — теорема, тотальность — аксиома; разделяет их акт назначения» называет файл своей опорой.

## About the file

The file answers the question of the status of the law of excluded middle L3: what in it is proved and what is accepted. The law is split into two theses. Binarity — a distinction has two sides, a third status is refutable: for every proposition $P$ it is proved that $\neg\neg(P \lor \neg P)$, without axioms. Totality — every proposition already has one of the two sides assigned: $P \lor \neg P$; this is the axiom of excluded middle, and the file declares no new axioms. What separates the theses is the act of assignment.

The course is to give the act of assignment a place of its own. The record `PendingDistinction` is a pending act of distinction: two sides, the second equivalent to the negation of the first (co-definition), the two impossible together; the assignment of a side is not among the fields of the record, and such a record is built from every proposition without axioms (`pending_of`). The function `actualize` takes a pending act and a witness of "one of the sides holds" and returns the canonical record of distinction, `Distinction`. The canonical construction `distinction_of` turns out to be this function applied to excluded middle: the axiom enters through one argument. The last section ties the type of two cells, `Side`, to both acts and measures totality: "every pending act already has its cell" is equivalent to excluded middle. The unprovability of excluded middle in the calculus and the reading of totality as a regime of reckoning have no formulas in the file: the first is an external fact the file cites, the second is a thesis of the prose; for the file this is the horizon.

## Highlights

- For every proposition $P$ it is proved that $\neg\neg(P \lor \neg P)$: the status "neither $P$ nor $\neg P$" is refutable. There are no premises, without axioms: `L3_binarity`. For comparison the law of non-contradiction $\neg(P \land \neg P)$ stands next to it, also without axioms: `L2_constructive`.
- Binarity holds already for a pending act: for every record `PendingDistinction` the double negation of the statement "the positive or the negative side holds" is proved — `pending_binarity`, without axioms. The proof reads one half of the co-definition; for such an act "one of the sides holds" is equivalent to "$P$ or $\neg P$" about its positive side — `pending_sides_are_P_or_not_P`. The incompatibility of the sides follows from the co-definition: `codef_gives_exclusive`.
- The assignment is written as a function: from a pending act and a witness of "one of the sides holds", `actualize` builds a record `Distinction`, and the sides stay the same — `actualize_sides`. In every record `Distinction` one of the sides holds; this is a projection of a field of the record: `L3_completed`. Both statements are without axioms.
- Totality: every proposition is decided, that is, $P \lor \neg P$ — this is the axiom of excluded middle under the name `classic_decides`. With it every pending act has a completed one with the same sides: `totality_completes`; the price is excluded middle.
- The bridge to the canonical construction: `distinction_of` of a proposition $P$ equals `actualize` applied to `pending_of` of $P$ and to excluded middle for $P$; the equality holds by computation. `pending_of` and `actualize` are defined without axioms, so excluded middle enters the canonical record through one argument — the assignment: `distinction_of_is_actualization`. The price of the statement itself is excluded middle.
- Two cells and the acts. The type `Side` consists of two values (`side_binarity` reads its declaration). A record `Distinction` occupies exactly one cell — `completed_occupies_exactly_one_cell`; a pending act never occupies two — `pending_never_two_cells`; "no cell at all" is refutable for it — `pending_no_cell_is_refutable`; a cell is found exactly when its positive side is decided — `pending_cell_iff_decided`. The result: "every pending act already has its cell" is equivalent to excluded middle for all propositions, and both directions of the equivalence are proved without axioms — `every_pending_has_cell_iff_excluded_middle`.

## Difference from ZFC

In the usual construction — the classical logic on which the set theory ZFC stands — excluded middle is a rule of the logic itself: $P \lor \neg P$ is available for every proposition, and its use in a proof is not marked separately; two-valuedness and the assignment of a value make one law there. Here the law is split. Binarity — $\neg\neg(P \lor \neg P)$, an intuitionistic theorem known since Brouwer — is proved without axioms. Totality is accepted as an axiom, and the price of every statement is named by the compiler: the statements about totality and the bridge to the canonical record — excluded middle, the rest — without axioms. The place where the axiom enters the record of distinction is shown exactly: one argument, the assignment of a side.

## Uniqueness

Score 3 of 5, kind — new framing: a known result read in the E/R/R order.

New in the corpus: the law L3 is split into binarity (theorems without axioms) and totality (the axiom of excluded middle), and the act of assignment is placed between them — the record of a pending act `PendingDistinction` and the transition `actualize` to the canonical record. The equality `distinction_of_is_actualization` shows the place where excluded middle enters the canonical construction — one argument. Totality is measured: "every pending act already has its cell" is equivalent to excluded middle.

From the classics: the double negation of excluded middle is a theorem of intuitionistic logic (Brouwer); the law of non-contradiction, provable without axioms; excluded middle as an axiom of classical logic. The proofs of the file are short: tautologies of intuitionistic logic and projections of record fields.

Place in the register of results: the entry H92 "The split of L3: binarity is a theorem, totality is the axiom; what separates them is the act of assignment" names the file as its base.
