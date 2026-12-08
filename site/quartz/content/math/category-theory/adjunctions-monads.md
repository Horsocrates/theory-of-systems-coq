---
title: "Сопряжения и монады"
description: "Теория категорий › Сопряжения и монады: Сопряжение и сохранение пределов; Монада; Каталог двойственностей."
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=ff19423258" data-mc-css>

Тема направления [[math/category-theory/index|«Теория категорий»]]: 3 подтемы. Текст собран из разделов главы 14.5 тома; у каждого раздела указано, откуда он взят. Сноски идут вместе с разделами — они называют файлы и утверждения формализации.

<nav class="mc-toc" data-mc-toc aria-label="Разделы страницы"><div class="mc-toc-in"><a href="#сопряжение-и-сохранение-пределов" data-router-ignore data-no-popover="true">Сопряжение и сохранение пределов</a><a href="#монада" data-router-ignore data-no-popover="true">Монада</a><a href="#каталог-двойственностей" data-router-ignore data-no-popover="true">Каталог двойственностей</a><a href="#формализация-темы" data-router-ignore data-no-popover="true">Формализация темы</a></div></nav>

## Сопряжение и сохранение пределов

### Общее сопряжение $F\dashv G$

*Из тома — [глава 14.5, этот раздел](<math/Том Математика/14 Категория систем/05 Сопряжения как универсальный язык двойственностей.md#общее-сопряжение-fdashv-g>).*

Сопряжение между категориями $C$ и $D$ — это пара функторов $F:C\to D$ (*левый*) и $G:D\to C$
(*правый*) вместе с *единицей* $\eta$ и *коединицей* $\varepsilon$:

$$
\eta_c : c \to G(F c), \quad \varepsilon_d : F(G d) \to d,
$$

подчинёнными двум *треугольным тождествам*. Машинно это запись `Record Adjunction`
(`adj_left` $F$, `adj_right` $G$, `adj_unit`, `adj_counit`); тождества
формализованы как `triangle_left`/`triangle_right`, их конъюнкция —
`is_adjunction`. Тождественное сопряжение $C\dashv C$ (оба функтора — тождество) служит
конкретным свидетелем (`id_adjunction`, `id_is_adjunction`).
[^1] Это *алгебраический скелет* двойственности: единица и коединица суть
«почти-обратные» естественные переходы $1\Rightarrow G F$ и $F G\Rightarrow 1$, а треугольники следят за
их когерентностью.

**Честная граница записи.**  `Record Adjunction` несёт *данные* (единицу, коединицу)
и треугольные тождества, но *не* несёт поля *естественности* единицы. Для большинства
конкретных сопряжений естественность выполнена; но как поле записи её нет. Это станет важным уже в
следующем разделе: глубокая теорема о пределах естественность *требует* — и мы предъявим её
*явной гипотезой*, а не тихим допущением.

### Что сохраняет правый сопряжённый: RAPL

*Из тома — [глава 14.5, этот раздел](<math/Том Математика/14 Категория систем/05 Сопряжения как универсальный язык двойственностей.md#что-сохраняет-правый-сопряжённый-rapl>).*

Главное *классическое* структурное свойство сопряжений — *слоган RAPL*: «**правые
сопряжённые сохраняют пределы**» (Right Adjoints Preserve Limits); двойственно, левые сохраняют копределы.
В полном виде это теорема о *произвольных* пределах; мы доказываем её машинно для *терминального*
объекта (предел пустой диаграммы):

$$
\text{если } t \text{ терминален в } D,\quad\text{то } G t \text{ терминален в } C
$$

(`right_adjoint_preserves_terminal`). В основе — лемма о *биекции транспонирования*:

$$
G(\varepsilon_d \circ F h)\circ \eta_c \;=\; h
$$

(`right_adjoint_transpose_roundtrip`) — восьмишаговый диаграммный обход
(функториальность $G$, ассоциативность, естественность $\eta$, треугольник, единицы).
[^2]

**Честно обнажённая гипотеза.**  Транспонирование становится *биекцией* лишь при
естественности единицы — а её, как сказано, запись `Adjunction` не несёт. Поэтому мы вводим
*явный* предикат `unit_natural` и добавляем его в посылки теоремы. Это не скрытая аксиома:
гипотеза *выполнима* — для тождественного сопряжения она доказана
(`id_adjunction_unit_natural`) и верна для любого сопряжения, чья единица есть настоящее
естественное преобразование. **Модель честной формализации:** недостающее условие *обнажается*
как посылка, а не протаскивается молча. (Полный RAPL для произвольных пределов — инкрементальная
работа; терминальный случай схватывает суть.)

**Формализация подтемы:** [[math/db/src/category/RightAdjointPreservesLimits.v.md|RightAdjointPreservesLimits.v]] · [[math/db/src/stdlib/Adjunction.v.md|Adjunction.v]]

## Монада

### Монада — след сопряжения

*Из тома — [глава 14.5, этот раздел](<math/Том Математика/14 Категория систем/05 Сопряжения как универсальный язык двойственностей.md#монада--след-сопряжения>).*

У каждого сопряжения есть «тень» на одной стороне — *монада* $T=G\circ F$ (и двойственно
*комонада* $F\circ G$). Монада — это паттерн вычисления: тип-конструктор с `return` и
`bind`, подчинённый трём законам (левая/правая единица, ассоциативность). Машинно это
`Record Monad` с инстансами `Option`/`List`/`Result`, композицией Клейсли
(`kleisli_assoc`) и `m_map`.
[^3]

**Честная граница.**  *Общая* теорема «всякое сопряжение порождает монаду» как *единый*
машинный результат у нас *не* оформлена (она требует естественности и треугольников, собранных в
$\mu,\eta$). Зато машинно проверены *обе* опоры по отдельности: (1) абстрактные законы монады
(`Monad.v`, 0 аксиом); (2) *конкретная* монада сопряжения уровней — в *процессном*
слое, тоже 0 аксиом по компилятору, — $T=\texttt{forget}\circ\texttt{embed}$, и она, в силу тугости 14.4, *есть тождество*
(`monad_is_identity`), а двойственная комонада $\texttt{embed}\circ\texttt{forget}$ изоморфна
тождеству на забываемых.
[^4] Тривиальность этой монады — не бедность, а
*признак*: единица-изоморфизм означает, что «круговой путь» уровня ничего не добавляет.

**Формализация подтемы:** [[math/db/src/foundation/ERRLink.v.md|ERRLink.v]] · [[math/db/src/process/ProcessAdjunction.v.md|ProcessAdjunction.v]] · [[math/db/src/stdlib/Monad.v.md|Monad.v]]

## Каталог двойственностей

### Каталог двойственностей тома

*Из тома — [глава 14.5, этот раздел](<math/Том Математика/14 Категория систем/05 Сопряжения как универсальный язык двойственностей.md#каталог-двойственностей-тома>).*

Один и тот же паттерн «$\dashv$» встречается в томе трижды — в трёх разных кодировках. Сводим их в
*прозе* (единый Coq-объект потребовал бы глубокой переунификации — кодировки гетерогенны).

**(1) Уровни (Глава 14.4).**  $\texttt{embed}\dashv\texttt{forget}$ — настоящее категорное
сопряжение между $\Sys(L)$ и $\Sys(LS L)$, машинная форма дополнительности; единица-изоморфизм;
`forget` частичен (P1), и эта обструкция стоит на уровне тождества свидетеля: с точностью до
изоморфизма соседние уровни выше дна эквивалентны (`level_equiv_above_bottom`, 14.4). Ярус: **0 аксиом**.

**(2) Галуа полей (Часть XI).**  Соответствие Галуа для $ℚ[\sqrt2,\sqrt3]$ — *антитонная
связь Галуа*: решётка подгрупп $\Gal$ и решётка промежуточных полей соответствуют друг другу
*обращая включение*. В формальном слое XI это теоремы о всей решётке: у $V_4$ ровно $5$
подгрупп (`v4_subgroups_exactly_five`); включение обращается для всякой пары подгрупп и в
обе стороны (`galois_inclusion_reversing`); подгруппа возвращается по своему неподвижному
полю (`Stab_Fix`); $[E:ℚ]=|\Gal|=4$ (`degree_equals_galois_order`).
[^5]
Антитонная связь Галуа *читается* как сопряжение между порядком и *обратным* порядком — тот
же скелет «$\dashv$», обращающий направление. Экземпляром записи `Adjunction` между двумя
порядками это соответствие не оформлено — это горизонт.

**(3) Геометрия${}\leftrightarrow{}$калибровка (Часть XII, фаза 14A).**  Между упорядоченными
геометриями («грубее${}\leq{}$тоньше») и калибровочными конфигурациями («тривиальнее${}\leq{}$возбуждённее»)
есть *связь Галуа на порядках*: $F\circ G\le\mathrm{id}$ доказано буквально
(`galois_lower_trivial`: $F(G(gc))$ тривиальнее $gc$), а $\mathrm{id}\le G\circ F$
прочитывается через униформизацию геометрии (`galois_upper`); теорема
`geom_gauge_galois` пакует *компоненты* (сохранение вершин, тривиализация связей,
униформизация). Физический смысл: грубее геометрия${}\to{}$тривиальнее калибровка; и обратно
(`galois_physical_meaning`).
[^6] *Важно:* здесь *строгое*
категорное сопряжение *не* проходит — его сознательно *ослабили* до связи Галуа на частичных
порядках (это и есть честная конечно-процессная форма двойственности).

**Что объединяет каталог.**  Кодировки *гетерогенны*: `LevelAdjunction` — точечное
сопряжение с гипотезами; Галуа полей — решётки на `nat`; геом-калибровка — порядок $\le$
над ℚ. Они *не* сведены в один Rocq-объект `Adjunction`, и каталог честно остаётся
*прозаическим* обобщением *паттерна*, а не единой машинной теоремой. Но паттерн один:
*левый${}\dashv{}$правый, единица, коединица, треугольники* — язык, на котором том говорит о
двойственностях.

### Не всякий мост — сопряжение

*Из тома — [глава 14.5, этот раздел](<math/Том Математика/14 Категория систем/05 Сопряжения как универсальный язык двойственностей.md#не-всякий-мост--сопряжение>).*

Дисциплина языка требует обратного: уметь сказать, где сопряжения *нет*. Мост
E/R/R${}\to{}$калибровка — из таких. Там калибровочная группа есть *группа автоморфизмов*
категории E/R/R; число образующих $N^2-1$ задано определением (единица для $U(1)$ — отдельным),
и по ним счёт складывается в $SU(3)\times SU(2)\times U(1)$: $8+3+1=12$. Это *сопоставление
объектов* плюс *группа автоморфизмов*, а *не* сопряжение.
[^7] Вдобавок отождествление
$\Aut(\mathrm{ERR}_N)\cong SU(N)$ — *континуальный* мост (требует топологию, которую P4
отдаёт процессным пределам), а не дискретная машинная теорема: доказана *конечная* структура —
E/R/R есть категория, автоморфизмы каждого объекта образуют группу, — а вывод числа образующих
из группы и группа Ли — горизонт (14.7).

Урок методологический: категорный язык *различает* паттерны — сопряжение (уровни), связь Галуа
(поля, геом-калибровка), функтор-автоморфизм (калибровка). Сваливать всё в «сопряжение» было бы
overclaim; честная карта называет каждый паттерн своим именем. (Подробный разбор моста и его
континуальной цены — в 14.7.)

**Формализация подтемы:** [[math/db/src/algebra/GaloisCorrespondenceQ23.v.md|GaloisCorrespondenceQ23.v]] · [[math/db/src/algebra/GaloisDegreeQ23.v.md|GaloisDegreeQ23.v]] · [[math/db/src/algebra/GaloisQ23.v.md|GaloisQ23.v]] · [[math/db/src/foundation/ERRGaugeFunctorSynthesis.v.md|ERRGaugeFunctorSynthesis.v]] · [[math/db/src/LevelAdjunction.v.md|LevelAdjunction.v]] · [[math/db/src/process/ProcessGGGalois.v.md|ProcessGGGalois.v]] · [[math/db/src/stdlib/Adjunction.v.md|Adjunction.v]]

## Формализация темы

12 файлов: на них ссылаются разделы темы, а ещё общие файлы её глав. Описания и отметки аудита — в [[math/db/adjunctions-monads|базе формализации]].

[[math/db/src/algebra/GaloisCorrespondenceQ23.v.md|GaloisCorrespondenceQ23.v]] · [[math/db/src/algebra/GaloisDegreeQ23.v.md|GaloisDegreeQ23.v]] · [[math/db/src/algebra/GaloisQ23.v.md|GaloisQ23.v]] · [[math/db/src/category/RightAdjointPreservesLimits.v.md|RightAdjointPreservesLimits.v]] · [[math/db/src/category/SetoidCategory.v.md|SetoidCategory.v]] · [[math/db/src/foundation/ERRGaugeFunctorSynthesis.v.md|ERRGaugeFunctorSynthesis.v]] · [[math/db/src/foundation/ERRLink.v.md|ERRLink.v]] · [[math/db/src/LevelAdjunction.v.md|LevelAdjunction.v]] · [[math/db/src/process/ProcessAdjunction.v.md|ProcessAdjunction.v]] · [[math/db/src/process/ProcessGGGalois.v.md|ProcessGGGalois.v]] · [[math/db/src/stdlib/Adjunction.v.md|Adjunction.v]] · [[math/db/src/stdlib/Monad.v.md|Monad.v]]

<script src="/math/db/assets/math-cards.js?v=e361d79dfb" data-mc-boot></script>

---

[^1]: `src/stdlib/Adjunction.v` (5 Qed, 0 Admitted, 0 аксиом): `Record Adjunction` (`mkAdj`), `triangle_left`/`_right`, `is_adjunction`, `id_adjunction`, `id_adjunction_triangle_left`/`_right`, `id_is_adjunction`, `id_defect_zero`. (Лемма `id_adjunction_is_adjunction` повторяет `id_is_adjunction` — тождественный случай; общая теорема единственности правого сопряжённого — горизонт.)
[^2]: `src/category/RightAdjointPreservesLimits.v` (3 Qed, 0 Admitted, 0 аксиом): `unit_natural`, `id_adjunction_unit_natural`, `right_adjoint_transpose_roundtrip`, `right_adjoint_preserves_terminal`.
[^3]: `src/stdlib/Monad.v` (20 Qed, 0 Admitted, 0 аксиом): `Record Monad`, `m_left_id`/`m_right_id`/`m_assoc`; `OptionMonad`, `ListMonad`, `ResultMonad`; `kleisli_assoc`, `kleisli_id_left`/`_right`, `m_map_id`.
[^4]: `src/process/ProcessAdjunction.v` (процессный слой; все 37 объявлений замкнуты по `Print Assumptions`): `level_monad`, `monad_is_identity`, `monad_unit_is_iso`; `level_comonad`, `comonad_counit_is_iso`.
[^5]: `src/algebra/GaloisCorrespondenceQ23.v` (Часть XI; 51 Qed; все объявления замкнуты по `Print Assumptions`): `galois_group_is_V4`, `v4_subgroups_exactly_five`, `Fix_is_subfield`, `Stab_Fix`, `galois_inclusion_reversing`, `intermediate_closed`; свод — `galois_correspondence_Q23`. Основа — `src/algebra/GaloisQ23.v` (`fixed_by`, `base_fixed_by_all`; `correspondence_inclusion_reversing` — одно включение в координатах) и `GaloisDegreeQ23.v` (`degree_equals_galois_order`).
[^6]: `src/process/ProcessGGGalois.v` (15 Qed, 0 Admitted; процессный слой, импортирует `Classical`; утверждения его не используют — все 17 объявлений замкнуты по `Print Assumptions`): `geom_coarser`, `gauge_more_trivial`, `galois_lower_trivial`, `galois_upper`, `geom_gauge_galois`, `galois_physical_meaning`.
[^7]: `src/foundation/ERRGaugeFunctorSynthesis.v` (9 Qed; 0 Admitted): `distinction_is_category`, `gauge_is_automorphism`, `generators_match_sm`, `err_gauge_synthesis`.
