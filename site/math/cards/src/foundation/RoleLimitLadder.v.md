---
file: "src/foundation/RoleLimitLadder.v"
status: audited
title: "Цепочка принципов всеведения: следования от каскадного принципа к LPO,
  WLPO и LLPO и выполнение всех принципов при посылке исключённого третьего"
title_en: "A chain of omniscience principles: implications from the cascade
  principle to LPO, WLPO and LLPO, and all principles holding under the premise
  of excluded middle"
summary: "Пять принципов всеведения о булевых последовательностях записаны как
  высказывания; ни один не принят. Без аксиом доказано: каскадный принцип даёт
  LPO, LPO даёт WLPO и принцип Маркова, WLPO даёт LLPO. При посылке исключённого
  третьего верны все пять. Строгость ступеней — горизонт."
summary_en: "Five omniscience principles about boolean sequences are written as
  propositions; none is assumed. Proved without axioms: the cascade principle
  gives LPO, LPO gives WLPO and Markov's principle, WLPO gives LLPO. With
  excluded middle as a premise all five hold. Strictness of the rungs is a
  horizon."
tags: []
key:
  [
    role_limit_ladder,
    lpo_omega_lpo,
    wlpo_llpo,
    lpo_iff_wlpo_and_mp,
    lem_gives_every_rung,
    single_flow_rung_is_LPO
  ]
uniqueness: { score: 3, kind: new-framing }
audit:
  date: "2026-12-15"
  models: [ "Claude Fable 5.2" ]
  blob: "89efc951a9c7226efd554d44f28ecc082cc060d3"
---

<!-- Строка заголовка в коде: НАПРАВЛЕНИЕ N2 (role-limit depth, по запросу автора 2026-06-07): the role-limit
     Разделы — ровно эти заголовки; пустой раздел на сайт не выводится. Стандарт карточки: site/math/README.md -->

## О чём файл

Файл отвечает на вопрос, как соотносятся между собой принципы всеведения — высказывания, которые требуют ответа о всей булевой последовательности сразу. Булева последовательность здесь — правило, дающее на каждом номере значение true или false. Записаны пять принципов, все как высказывания; ни один не принят. `LPO` (принцип ограниченного всеведения): для всякой последовательности $g$ либо есть номер $n$ с $g(n) = \mathrm{true}$, либо $g(n) = \mathrm{false}$ при всех $n$. `WLPO`: либо $g(n) = \mathrm{false}$ при всех $n$, либо это высказывание ложно; номер-свидетель здесь не выдаётся. `LLPO`: при посылке, что события «$a$ принимает значение true на некотором номере» и «$b$ принимает значение true на некотором номере» вместе невозможны, одна из двух последовательностей равна false на всех номерах. `MP` (принцип Маркова): если высказывание «$g(n) = \mathrm{false}$ при всех $n$» ложно, то есть номер $n$ с $g(n) = \mathrm{true}$. `LPO_omega` (каскадный принцип) говорит о семействе последовательностей $a(k, \cdot)$ — потоков: поток с номером $k$ срабатывает (`fires`), если есть $m$ с $a(k, m) = \mathrm{true}$; принцип требует выбора — либо с некоторого номера $N$ ни один поток не срабатывает, либо за всяким номером $N$ есть сработавший поток. Это выбор того же вида, что в `LPO`, на один уровень кванторов выше.

Ход — цепочка следований и её чтение. Доказано: `LPO_omega` даёт `LPO`, `LPO` даёт `WLPO` и `MP`, `WLPO` даёт `LLPO`; `LPO` равносильно паре `WLPO` и `MP`; при посылке `LEM` — исключённого третьего для всякого высказывания — верны все пять принципов. Все утверждения файла — без аксиом; `LEM` входит в них посылкой и нигде не принято. Чтение, которому служит файл: у стороны роли-предела границы финитизации есть ступени, и ступень читается как мера того, сколько завершённой бесконечности требует вопрос; слова «роль-предел», «граница», «ступень» принадлежат чтению, формулы говорят о следованиях между высказываниями. Формулы дают следования в одну сторону. Строгость ступеней — недоказуемость обратных следований без исключённого третьего — требует моделей (реализуемость, модели Крипке) и остаётся горизонтом файла; файл называет её ссылкой. Нулевая ступень чтения — статическая разрешимая граница — названа ссылкой на `H1ConstructivityDecidable.v` (`decide_elementZ`); формул о ней здесь нет.

## Главное

- Шесть следований собраны в одной теореме: `LPO_omega` даёт `LPO`, `LPO` даёт `WLPO`, `WLPO` даёт `LLPO`, `LPO` даёт `MP`, `LEM` даёт `LPO`, `LEM` даёт `LPO_omega`. Принципы и `LEM` записаны как высказывания и нигде не приняты; без аксиом: `role_limit_ladder`.
- Каскадный принцип даёт принцип ограниченного всеведения: при посылке `LPO_omega` верно `LPO`. Последовательность $g$ кодируется семейством потоков, где поток с номером $k$ постоянен и равен $g(k)$. Ответ «с номера $N$ ни один поток не срабатывает» оставляет конечный перебор номеров до $N$, а он решается без посылок — `finite_search`; ответ «за всяким номером есть сработавший поток» выдаёт номер со значением true. Без аксиом: `lpo_omega_lpo`.
- Нижние звенья цепочки: при посылке `LPO` верно `WLPO` — `lpo_wlpo`; при посылке `WLPO` верно `LLPO` — `wlpo_llpo`; отсюда при посылке `LPO` верно `LLPO` — `lpo_llpo`. Боковое звено: при посылке `LPO` верен принцип Маркова `MP` — `lpo_mp`.
- Место бокового звена названо точно: `LPO` верно тогда и только тогда, когда верны `WLPO` и `MP` вместе — `lpo_iff_wlpo_and_mp`.
- При посылке `LEM` верны все пять принципов сразу: `LPO_omega`, `LPO`, `WLPO`, `LLPO`, `MP` — `lem_gives_every_rung`; два исходных следования — `lem_lpo` и `lem_lpo_omega`. Исключённое третье здесь посылка. Чтение файла: там, где исключённое третье действует, все ступени — теоремы; вопрос о различии ступеней осмыслен только там, где оно не принято, и само различие — горизонт.
- Связка с файлом `DynamicBoundaryLPO.v`: его определение `LPO` и определение этого файла совпадают — `LPO_is_the_LPO_of_the_dynamic_boundary` (записано как равносильность). Теорема `boundary_frontier_is_lpo` того файла перенесена сюда: высказывание `MCT_nat` — «всякий неубывающий ограниченный поток натуральных чисел постоянен с некоторого шага» — равносильно `LPO`: `single_flow_rung_is_LPO`. При посылке `LPO_omega` верно `MCT_nat`: `cascade_rung_gives_single_flow`. Без аксиом.

## Разница с ZFC

В привычном построении (теория множеств ZFC, стандартный анализ) исключённое третье действует, и все пять принципов — теоремы; файл показывает это сам, при посылке `LEM`. Следования между принципами там верны уже потому, что верны их заключения, а булева последовательность берётся как завершённый бесконечный объект. Здесь последовательность задана правилом «номер → true или false», исключённое третье и принципы всеведения записаны как высказывания и нигде не приняты, а следования между ними доказаны без аксиом. Так становится видимой мера каждого принципа: какой ответ о всей последовательности сразу он требует и какой из принципов его даёт. Содержание следований для конструктивной математики стандартное: это конструктивная обратная математика (Бишоп, Исихара).

## Уникальность

Оценка 3 из 5, вид — новая рамка: известный результат прочитан в строе E/R/R.

Новое в корпусе: принципы всеведения поставлены в одну цепочку и прочитаны как ступени стороны роли-предела у границы финитизации; к цепочке добавлен каскадный принцип `LPO_omega` — выбор между «с некоторого номера потоки не срабатывают» и «за всяким номером есть сработавший поток» — со следованием к `LPO`; место одиночного потока на цепочке записано формулой через теорему соседнего файла — `single_flow_rung_is_LPO`. Соотнесение объектов границы со ступенями принадлежит чтению: формулой записано место одиночного потока, нулевая ступень названа ссылкой.

Из классики: следования от `LPO` к `WLPO`, от `WLPO` к `LLPO` и от `LPO` к `MP`, равносильность `LPO` паре `WLPO` и `MP` — стандартные положения конструктивной обратной математики (Бишоп, Исихара); выполнение всех принципов при исключённом третьем — известный факт. Новой теоремы конструктивной математики файл не заявляет. Строгость ступеней — горизонт: она требует моделей, которые в файле не формализованы.

Место в своде результатов: запись H69 называет файл в перечне своих файлов; он даёт записи цепочку следований между принципами всеведения и выполнение всех принципов при посылке исключённого третьего.

## About the file

The file answers the question of how the omniscience principles relate to one another — propositions that demand an answer about a whole boolean sequence at once. A boolean sequence here is a rule giving the value true or false at every index. Five principles are written down, all as propositions; none is assumed. `LPO` (the limited principle of omniscience): for every sequence $g$ either there is an index $n$ with $g(n) = \mathrm{true}$, or $g(n) = \mathrm{false}$ for all $n$. `WLPO`: either $g(n) = \mathrm{false}$ for all $n$, or this proposition is false; no witness index is handed over here. `LLPO`: with the premise that the events "$a$ takes the value true at some index" and "$b$ takes the value true at some index" are impossible together, one of the two sequences equals false at all indices. `MP` (Markov's principle): if the proposition "$g(n) = \mathrm{false}$ for all $n$" is false, then there is an index $n$ with $g(n) = \mathrm{true}$. `LPO_omega` (the cascade principle) speaks of a family of sequences $a(k, \cdot)$ — flows: the flow with number $k$ fires (`fires`) if there is an $m$ with $a(k, m) = \mathrm{true}$; the principle demands a choice — either from some number $N$ on no flow fires, or beyond every number $N$ there is a flow that fires. This is a choice of the same kind as in `LPO`, one quantifier level higher.

The course is a chain of implications and its reading. Proved: `LPO_omega` gives `LPO`, `LPO` gives `WLPO` and `MP`, `WLPO` gives `LLPO`; `LPO` is equivalent to the pair `WLPO` and `MP`; with the premise `LEM` — excluded middle for every proposition — all five principles hold. All statements of the file are without axioms; `LEM` enters them as a premise and is nowhere assumed. The reading the file serves: the role-limit side of the finitization boundary has rungs, and a rung is read as a measure of how much completed infinity the question demands; the words "role-limit", "boundary", "rung" belong to the reading, the formulas speak of implications between propositions. The formulas give implications in one direction. Strictness of the rungs — unprovability of the converse implications without excluded middle — needs models (realizability, Kripke models) and stays the horizon of the file; the file names it by reference. The zeroth rung of the reading — the static decidable boundary — is named by reference to `H1ConstructivityDecidable.v` (`decide_elementZ`); there are no formulas about it here.

## Highlights

- Six implications are collected in one theorem: `LPO_omega` gives `LPO`, `LPO` gives `WLPO`, `WLPO` gives `LLPO`, `LPO` gives `MP`, `LEM` gives `LPO`, `LEM` gives `LPO_omega`. The principles and `LEM` are written as propositions and are nowhere assumed; without axioms: `role_limit_ladder`.
- The cascade principle gives the limited principle of omniscience: with the premise `LPO_omega`, `LPO` holds. A sequence $g$ is encoded by a family of flows in which the flow with number $k$ is constant and equal to $g(k)$. The answer "from number $N$ on no flow fires" leaves a finite search through the numbers below $N$, and that search is decided with no premises — `finite_search`; the answer "beyond every number there is a flow that fires" hands over an index with the value true. Without axioms: `lpo_omega_lpo`.
- The lower links of the chain: with the premise `LPO`, `WLPO` holds — `lpo_wlpo`; with the premise `WLPO`, `LLPO` holds — `wlpo_llpo`; hence with the premise `LPO`, `LLPO` holds — `lpo_llpo`. The side link: with the premise `LPO`, Markov's principle `MP` holds — `lpo_mp`.
- The place of the side link is named exactly: `LPO` holds if and only if `WLPO` and `MP` hold together — `lpo_iff_wlpo_and_mp`.
- With the premise `LEM` all five principles hold at once: `LPO_omega`, `LPO`, `WLPO`, `LLPO`, `MP` — `lem_gives_every_rung`; the two initial implications are `lem_lpo` and `lem_lpo_omega`. Excluded middle is a premise here. The reading of the file: where excluded middle is in force, all rungs are theorems; the question of a difference between the rungs has meaning only where it is not assumed, and the difference itself is a horizon.
- The link to the file `DynamicBoundaryLPO.v`: its definition of `LPO` and the definition of this file coincide — `LPO_is_the_LPO_of_the_dynamic_boundary` (written as an equivalence). The theorem `boundary_frontier_is_lpo` of that file is carried over here: the proposition `MCT_nat` — "every nondecreasing bounded flow of natural numbers is constant from some step on" — is equivalent to `LPO`: `single_flow_rung_is_LPO`. With the premise `LPO_omega`, `MCT_nat` holds: `cascade_rung_gives_single_flow`. Without axioms.

## Difference from ZFC

In the usual construction (ZFC set theory, standard analysis) excluded middle is in force, and all five principles are theorems; the file shows this itself, with the premise `LEM`. The implications between the principles hold there already because their conclusions hold, and a boolean sequence is taken as a completed infinite object. Here a sequence is given by the rule "index → true or false", excluded middle and the omniscience principles are written as propositions and are nowhere assumed, and the implications between them are proved without axioms. This makes the measure of every principle visible: what answer about a whole sequence at once it demands, and which of the principles gives it. The content of the implications is standard for constructive mathematics: it is constructive reverse mathematics (Bishop, Ishihara).

## Uniqueness

Score 3 of 5, kind — new framing: a known result read in the E/R/R order.

New in the corpus: the omniscience principles are placed in one chain and read as rungs of the role-limit side of the finitization boundary; the chain is extended by the cascade principle `LPO_omega` — a choice between "from some number on the flows do not fire" and "beyond every number there is a flow that fires" — with an implication to `LPO`; the place of a single flow on the chain is written as a formula through the theorem of the neighbouring file — `single_flow_rung_is_LPO`. The assignment of boundary objects to rungs belongs to the reading: the place of a single flow is written as a formula, the zeroth rung is named by reference.

From the classics: the implications from `LPO` to `WLPO`, from `WLPO` to `LLPO` and from `LPO` to `MP`, and the equivalence of `LPO` to the pair `WLPO` and `MP`, are standard results of constructive reverse mathematics (Bishop, Ishihara); that all the principles hold under excluded middle is a known fact. The file claims no new theorem of constructive mathematics. Strictness of the rungs is a horizon: it needs models, which are not formalized in the file.

Place in the digest of results: entry H69 names the file in the list of its files; the file gives the entry the chain of implications between the omniscience principles and the holding of all the principles under the premise of excluded middle.
