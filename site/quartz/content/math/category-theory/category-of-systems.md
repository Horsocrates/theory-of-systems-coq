---
title: "Категория систем"
description: "Теория категорий › Категория систем: Категория Sys(L) — системы и морфизмы; Инициальный и терминальный объекты; Функтор Элементов; Изоморфизм и равенство (P3); Функторы между уровнями — embed и forget; Сопряжение embed ⊣ forget и эквивалентность категорий."
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=ff19423258" data-mc-css>

Тема направления [[math/category-theory/index|«Теория категорий»]]: 6 подтем. Текст собран из разделов глав 14.3 и 14.4 тома; у каждого раздела указано, откуда он взят. Сноски идут вместе с разделами — они называют файлы и утверждения формализации.

<nav class="mc-toc" data-mc-toc aria-label="Разделы страницы"><div class="mc-toc-in"><a href="#категория-sysl--системы-и-морфизмы" data-router-ignore data-no-popover="true">Категория Sys(L) — системы и морфизмы</a><a href="#инициальный-и-терминальный-объекты" data-router-ignore data-no-popover="true">Инициальный и терминальный объекты</a><a href="#функтор-элементов" data-router-ignore data-no-popover="true">Функтор Элементов</a><a href="#изоморфизм-и-равенство-p3" data-router-ignore data-no-popover="true">Изоморфизм и равенство (P3)</a><a href="#функторы-между-уровнями--embed-и-forget" data-router-ignore data-no-popover="true">Функторы между уровнями — embed и forget</a><a href="#сопряжение-embed--forget-и-эквивалентность-категорий" data-router-ignore data-no-popover="true">Сопряжение embed ⊣ forget и эквивалентность категорий</a><a href="#формализация-темы" data-router-ignore data-no-popover="true">Формализация темы</a></div></nav>

## Категория Sys(L) — системы и морфизмы

### Система — объект, морфизм — сохранение критерия

*Из тома — [глава 14.3, этот раздел](<math/Том Математика/14 Категория систем/03 Категория систем Sys(L).md#система--объект-морфизм--сохранение-критерия>).*

Возврат к Главе I.4. *Система* на уровне $L$ несёт свои элементы (`ElemOf` $S$) и критерий
(роль-правило, конституирующее, что принадлежит системе). *Морфизм* $f:S_1\to S_2$ — отображение
элементов $\texttt{ElemOf} S_1\to\texttt{ElemOf} S_2$, *сохраняющее критерий*: оно переносит
«быть элементом $S_1$» в «быть элементом $S_2$».

Машинно это запись с композицией и сетоидным равенством морфизмов.[^1] Композиция ассоциативна, тождество нейтрально — ровно условия,
чтобы системы и их морфизмы образовали категорию (следующий раздел). Вводятся и роли морфизмов:
*вложение* (`is_embedding`, инъективно на элементах), *сюръекция*
(`is_surjection`) и *изоморфизм* (`is_isomorphism` — двусторонне обратимая пара).

### Категория $\Sys(L)$

*Из тома — [глава 14.3, этот раздел](<math/Том Математика/14 Категория систем/03 Категория систем Sys(L).md#категория-sysl>).*

Собранная категория — `SystemCat` $L$: объекты — системы уровня $L$, морфизмы —
`SystemMorphism`, композиция — `compose_morphism`, равенство морфизмов —
сетоидное.[^2]

Машинно проверено, что категорные понятия совпадают с системными: изоморфизм в `SystemCat`
равносилен системному изоморфизму (`SystemCat_iso_iff_isomorphism`); вложение влечёт
мономорфность, сюръекция — эпиморфность
(`embedding_implies_SystemCat_mono`,
`surjection_implies_SystemCat_epi`). То есть категорный язык 14.1
действительно *описывает* системы: «моно/эпи/изо» сети стрелок суть «вложение/сюръекция/изоморфизм»
систем.

**Формализация подтемы:** [[math/db/src/stdlib/Category.v.md|Category.v]] · [[math/db/src/SystemCategory.v.md|SystemCategory.v]] · [[math/db/src/SystemMorphism.v.md|SystemMorphism.v]]

## Инициальный и терминальный объекты

### Инициальный и терминальный объекты: иерархия снизу

*Из тома — [глава 14.3, этот раздел](<math/Том Математика/14 Категория систем/03 Категория систем Sys(L).md#инициальный-и-терминальный-объекты-иерархия-снизу>).*

В $\Sys(L)$ есть инициальный и терминальный объекты: *пустая система* `empty_system`
(единственная стрелка из неё в любую) и *единичная система* `unit_system` (единственная
стрелка в неё).[^3]

**Тонкость P4: их нельзя поставить на дно.**  Построение `empty_system` и
`unit_system` требует *свидетеля* $w\ll L$ — уровня *ниже* $L$. На уровне $L1$ такого
нет (`no_system_at_L1_with_witness`), и `SystemCat` $L1$ вырождена
(`SystemCat_L1_vacuous`); инициальный и терминальный объекты появляются лишь на уровнях вида
$LS L$ (`SystemCat_LS_has_initial_and_terminal`).
Это честный P4-урок: «пустое» и «единичное» суть *роли в иерархии*, а не первичные объекты на
дне — они сами опираются на уровень-под-собой. (Параллель с Частью X: пустое множество — не
беспредпосылочный объект.)

**Формализация подтемы:** [[math/db/src/SystemCategory.v.md|SystemCategory.v]]

## Функтор Элементов

### Функтор Элементов: забывание до носителя

*Из тома — [глава 14.3, этот раздел](<math/Том Математика/14 Категория систем/03 Категория систем Sys(L).md#функтор-элементов-забывание-до-носителя>).*

Категорное прочтение E/R/R даёт *забывающий функтор* «система${}\mapsto{}$её элементы»:

$$
\texttt{ElementsFunctor}\ L\ :\ \Sys(L)\ \longrightarrow\ \mathbf{TypeCat},
$$

который объекту сопоставляет тип его элементов, а морфизму — действие на элементах. Он
*верен* (`ElementsFunctor_faithful`: морфизм определяется своим действием на элементах) и
*сохраняет изоморфизмы* (`ElementsFunctor_preserves_iso`).
[^4]

С точки зрения E/R/R: «элементы» — это *образ забывающего функтора*; «роли» — структура
морфизмов; «правила» — законы категории и (ниже) разделение P3. Изоморфизм систем даёт биекцию их
элементов (`iso_gives_element_bijection`) — но, как мы сейчас увидим, *не* лейбницево
равенство систем.

**Формализация подтемы:** [[math/db/src/ERR_Categorical.v.md|ERR_Categorical.v]]

## Изоморфизм и равенство (P3)

### Ядро P3: изоморфизм $\neq$ лейбницево равенство

*Из тома — [глава 14.3, этот раздел](<math/Том Математика/14 Категория систем/03 Категория систем Sys(L).md#ядро-p3-изоморфизм-neq-лейбницево-равенство>).*

Это центр главы и одна из вершин Части XIV. Соотношение «равенство / изоморфизм» машинно разложено на
две несимметричные половины:

- **Лейбницево равенство влечёт изоморфизм:** равные системы изоморфны (`P3_eq_implies_iso`) — тривиальная сторона.
- **Изоморфизм *не* влечёт лейбницева равенства:** существуют системы, изоморфные в `SystemCat`, но не равные как объекты Rocq (`P3_strictly_stronger_than_iso`, `iso_not_implies_P3`).

Вместе это и есть `P3_separation_categorical`: *изоморфизм строго слабее лейбницева
равенства*. Изоморфизм сохраняет всё, что видно «снаружи» — предикат-критерий
(`iso_implies_predicate_equiv`), биекцию элементов, корректность, — но *не* всякую
внутреннюю разметку: например, граница позиции *не* инвариантна относительно изоморфизма
(`position_bound_not_iso_invariant`).
[^5]

**Почему это P3.**  P3 (интенсиональное тождество) утверждал, что *интенсиональная* идентичность
тоньше экстенсиональной совпадаемости. Здесь это становится точной категорной теоремой: «вести себя
одинаково по отношению ко всем стрелкам» (изоморфизм) *строго слабее*, чем «быть тем же объектом»
(лейбницево равенство). Связь с 14.2 прямая: вложение Йонеды (14.2) говорит, что объект
определяется ролями *с точностью до изоморфизма* — а P3 добавляет, что эта точность
*не* есть тождество. Категорная структура инвариантно работает с изоморфизмом; лейбницево равенство
остаётся *мета-уровневым* отношением объектов Rocq и не является категорным инвариантом — это
*честная* граница, а не дефект.

**Формализация подтемы:** [[math/db/src/ERR_Categorical.v.md|ERR_Categorical.v]]

## Функторы между уровнями — embed и forget

### Иерархия уровней: отношение $\ll$

*Из тома — [глава 14.4, этот раздел](<math/Том Математика/14 Категория систем/04 Функторы между уровнями и сопряжение.md#иерархия-уровней-отношение-ll>).*

Стрелки `embed`/`forget` движутся вдоль *хребта* ToS — строгого порядка на
уровнях. Тип `Level` порождён двумя конструкторами (дно `L1` и переход к следующему
`LS`), а отношение $w\ll L$ («уровень $w$ *ниже* $L$») есть фундированный строгий порядок.
[^6] Нам понадобятся ровно
четыре его свойства: транзитивность ($w\ll L\ll LS L\Rightarrow w\ll LS L$), факт $L\ll LS L$
(каждый уровень ниже следующего), *иррефлексивность* $\neg (L\ll L)$ — это и есть P1
(запрет самопринадлежности в форме «уровень не ниже самого себя»), — и *разрешимость*
сравнения. Иррефлексивность окажется тем самым местом, где `forget` наталкивается на
обструкцию.

### `embed`: уровень вкладывается в следующий

*Из тома — [глава 14.4, этот раздел](<math/Том Математика/14 Категория систем/04 Функторы между уровнями и сопряжение.md#embed-уровень-вкладывается-в-следующий>).*

Вложение системы $S$ с уровня $L$ на $LS L$ оставляет *те же* элементы, *тот же*
критерий и *того же* свидетеля $w$; меняется лишь доказательство его законности: было $w\ll L$,
стало $w\ll LS L$ — через транзитивность и $L\ll LS L$. На элементах ничего не происходит:

$$
\texttt{ElemOf} (LS L) (\texttt{embed}\ S)\ =\ \texttt{ElemOf} L S
$$

*дефиниционно* (`embed_obj_elem_eq`, `level_bridge`); морфизм вкладывается той
же функцией на элементах (`embed_preserves_structure`).

Это *полноценный функтор* — `EmbedFunctor` $L:\Sys(L)\to\Sys(LS L)$: он сохраняет
тождество и композицию, *верен* (`embed_faithful`), сохраняет вложения, сюръекции и
изоморфизмы (`embed_preserves_embedding`,
`embed_preserves_surjection`,
`embed_preserves_iso`), а пустую систему переводит в инициальную
(`embed_empty_is_initial`).
[^7] Содержательное прочтение
прямое: **нижний уровень сидит в верхнем без искажения** — элементы, критерий и сеть
морфизмов переносятся один в один. Уровень-структура «невидима снизу»: с точки зрения элементов
$S$ и $\texttt{embed}\ S$ неотличимы.

### `forget`: частичное забывание уровня

*Из тома — [глава 14.4, этот раздел](<math/Том Математика/14 Категория систем/04 Функторы между уровнями и сопряжение.md#forget-частичное-забывание-уровня>).*

Обратный ход опускает систему с $LS L$ на $L$, и здесь возникает асимметрия. Система с $LS L$
*забываема* (`is_forgettable`), если её свидетель строго ниже $L$:

$$
\texttt{is\_forgettable} L T\ :=\ (\text{свидетель } T)\ \ll\ L.
$$

Только при этой гипотезе можно построить `forget_obj` $L T H_f:\Sys(L)$ — законность
свидетеля на новом уровне даёт сама гипотеза $H_f$.

**Обструкция P1.**  Не всякая система с $LS L$ забываема. Возьмём систему, чей
свидетель *равен* $L$ (`witness_L_system`): забыть её значило бы получить $L\ll L$, что
запрещено иррефлексивностью — P1. Поэтому (`witness_L_not_forgettable`)

$$
\texttt{P1\_obstructs\_total\_forget}\ :\ \exists T,\ \neg \texttt{is\_forgettable} L T.
$$

Сама забываемость *разрешима* (`is_forgettable_dec`): для каждой системы можно
*вычислить*, опускается она или нет.

**Почему `forget` не упаковывается в `Functor`.**  Раз `forget` определён
лишь на части объектов (нужна гипотеза $H_f$), он *не* образует instance Rocq-структуры
`Functor` (та требует тотального `fobj` на всех объектах). Это не лень формализации, а
честная конституция: **сопряжение записано как набор standalone-лемм с явными гипотезами
forgettability**, а не как пара функторов.
[^8] Тем не менее *все* свойства сопряжения — хом-биекция, естественность, единица,
коединица, треугольники — доказаны поточечно (следующий раздел). `forget_mor` верен на своей
области определения и сохраняет вложения (`forget_faithful`,
`forget_preserves_embedding`).

**Формализация подтемы:** [[math/db/src/foundation/LevelStructure.v.md|LevelStructure.v]] · [[math/db/src/foundation/Ordinal.v.md|Ordinal.v]] · [[math/db/src/LevelAdjunction.v.md|LevelAdjunction.v]] · [[math/db/src/LevelFunctors.v.md|LevelFunctors.v]] · [[math/db/src/process/ProcessAdjunction.v.md|ProcessAdjunction.v]] · [[math/db/src/process/ProcessFiniteDim.v.md|ProcessFiniteDim.v]] · [[math/db/src/stdlib/Functor.v.md|Functor.v]] · [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]] · [[math/db/src/UniversePolymorphism.v.md|UniversePolymorphism.v]]

## Сопряжение embed ⊣ forget и эквивалентность категорий

### Сопряжение $\texttt{embed}\dashv\texttt{forget}$ — это дополнительность

*Из тома — [глава 14.4, этот раздел](<math/Том Математика/14 Категория систем/04 Функторы между уровнями и сопряжение.md#сопряжение-textttembeddashvtextttforget--это-дополнительность>).*

Сердце главы. Между уровнями есть естественная биекция хом-множеств:

$$
\Hom_{\Sys(LS L)}\!\big(\texttt{embed}\ S,\ T\big)\ \;\cong\;\
  \Hom_{\Sys(L)}\!\big(S,\ \texttt{forget}\ T\big),
$$

слева направо — `adj_forward`, справа налево — `adj_backward`; обе стороны
взаимно обратны (`level_adjunction`) и естественны по $S$ и по $T$ (`adj_natural_S`,
`adj_natural_T`, `adj_naturality_square`). По определению сопряжения это значит:
**`embed` — *левый* сопряжённый, `forget` — *правый*.**
[^9]

**Единица и коединица.**  Единица $\eta_S:S\to\texttt{forget}(\texttt{embed} S)$ — это
*изоморфизм* (`adjunction_unit_is_iso`); более того, $\texttt{forget}(\texttt{embed} S)=S$
*лейбницево* (`forget_embed_roundtrip`). Коединица
$\varepsilon_T:\texttt{embed}(\texttt{forget} T)\to T$ — изоморфизм для забываемых $T$
(`adjunction_counit_is_iso_for_forgettable`).
Оба треугольных тождества выполнены (`triangle_identity_1`, `triangle_identity_2`).
Поскольку единица — изоморфизм (`forget_embed_adjunction_tight`), сопряжение «тугое»; категорно
это означает, что `embed` *вполне верен* (fully faithful). Обе половины доказаны машинно:
*верность* (`embed_faithful`) и *полнота* (`embed_full`) — всякий морфизм между вложенными
системами приходит снизу.
[^10]

**Почему это дополнительность.**  Принцип дополнительности утверждает, что у системы есть
*дополнительные* аспекты, не специфицируемые одновременно. Категорно это и есть пара
сопряжённых: `embed` *добавляет* уровень-структуру, `forget` её *снимает* —
два дополнительных взгляда на одну структуру, ни один из которых сам по себе не есть полная картина.
Этот тезис собран машинно: `P2_categorical`/`P2_holds` (сопряжение на каждом уровне),
`P2_unit_is_iso`, `P2_counit_is_iso_forgettable`, и обобщающая
`P2_grand_summary`.
[^11]

**Что видит тождество и что видит изоморфизм.**  Из обструкции P1 следует, что `forget`
частичен: среди систем уровня $LS L$ есть незабываемые (`complementarity_forget_partial`), и
ни одна из них не равна вложенной системе (`embed_never_equals_unforgettable`,
`embed_misses_witness_system`) — `embed` сохраняет свидетеля, а у незабываемой системы
свидетель лежит не ниже $L$. В этом и состоит *асимметрия* дополнительности
(`complementarity_asymmetry`): вверх-и-вниз возвращает исходное ($\texttt{forget}\circ\texttt{embed}=\mathrm{id}$),
вниз-и-вверх определён на забываемой части и возвращает там исходную систему
(`embed_forget_obj_eq`). Образ `embed` с точностью до тождества — ровно забываемая часть
(`embed_image_is_forgettable_part`).

Морфизм систем задан на носителе и предикате; свидетель в него не входит. Поэтому изоморфизм
обструкцию P1 не различает: выше дна иерархии каждая система верхнего уровня изоморфна вложенной
(`embed_ess_surjective_above_bottom`); незабываемая система изоморфна вложенной и не равна ни
одной (`P1_obstruction_is_identity_level`); сама забываемость меняется при изоморфизме
(`forgettable_not_iso_invariant`). Спуск со сменой свидетеля определён на всех системах
(`RewitnessFunctor`) и вместе с `embed` даёт эквивалентность категорий соседних уровней выше дна
(`level_equiv_above_bottom`). На дне систем нет (`no_system_at_bottom`), и эквивалентности там
нет (`no_equivalence_at_bottom`). Асимметрия, таким образом, стоит на уровне тождества свидетеля:
это P3 из 14.3 — изоморфизм строго слабее лейбницева равенства, — теперь между уровнями.[^12]

### Эквивалентность категорий: одинаковость с точностью до роли

*Из тома — [глава 14.4, этот раздел](<math/Том Математика/14 Категория систем/04 Функторы между уровнями и сопряжение.md#эквивалентность-категорий-одинаковость-с-точностью-до-роли>).*

Сопряжение уровней — частный (и «тугой») случай. Общее понятие «две категории суть одно и то же
с точностью до роли» есть *эквивалентность*. Мы строим её как ToS-структуру:
`CatEquiv` $C D$ несёт два функтора $F:C\to D$, $G:D\to C$ и *естественные изоморфизмы*
$\mathrm{id}_C\cong G\circ F$, $F\circ G\cong\mathrm{id}_D$. Обратные к единице и коединице несутся
как *данные* (а не как существование внутри Prop), поэтому симметрия
$D\simeq C$ — чистая перестановка полей (`equiv_sym`).
[^13] Единица и коединица оказываются
естественными изоморфизмами (`ce_unit_is_nat_iso`, `ce_counit_is_nat_iso`), а оба
функтора — *существенно сюръективны* (`equiv_F_ess_surjective`,
`equiv_G_ess_surjective`): каждый объект цели изоморфен образу некоторого объекта источника.
Рефлексивность даёт тождественная эквивалентность $C\simeq C$ (`id_equiv`), где все четыре
естественных преобразования суть тождества.
[^14]

**Эхо P3.**  Эквивалентность *слабее* изоморфизма категорий: не требуется
$G\circ F=\mathrm{id}$ «в точности», а лишь $G\circ F\cong\mathrm{id}$. Это прямой категорный отголосок
P3 из 14.3: «одинаковость» естественно мерить *с точностью до изоморфизма*, а не до
лейбницева равенства.

**Уровни в этой рамке.**  У сопряжения $\texttt{embed}\dashv\texttt{forget}$ единица —
изоморфизм *всегда*, коединица — изоморфизм *на забываемой части*; `forget` сохраняет свидетеля и
потому частичен. Мерой `CatEquiv` соседние уровни выше дна *эквивалентны*: `embed` полон, верен
и существенно сюръективен, обратным ходом служит спуск со сменой свидетеля
(`level_equiv_above_bottom`). Значит $\Sys(L)$ сидит в $\Sys(LS L)$ как полная роль-подчасть:
с точностью до изоморфизма она исчерпывает верхний уровень, с точностью до тождества — его
забываемую часть. На дне иерархии нижний уровень пуст, и эквивалентности там нет
(`no_equivalence_at_bottom`).
Эквивалентность — верный масштаб «одинаковости с точностью до роли» для *целых* категорий, и
им мы будем мерить двойственности тома в 14.5.

**Формализация подтемы:** [[math/db/src/category/EquivalenceOfCategories.v.md|EquivalenceOfCategories.v]] · [[math/db/src/category/IdentityEquivalence.v.md|IdentityEquivalence.v]] · [[math/db/src/LevelAdjunction.v.md|LevelAdjunction.v]] · [[math/db/src/LevelFunctors.v.md|LevelFunctors.v]] · [[math/db/src/process/ProcessAdjunction.v.md|ProcessAdjunction.v]]

## Формализация темы

16 файлов: на них ссылаются разделы темы, а ещё общие файлы её глав. Описания и отметки аудита — в [[math/db/category-of-systems|базе формализации]].

[[math/db/src/category/EquivalenceOfCategories.v.md|EquivalenceOfCategories.v]] · [[math/db/src/category/IdentityEquivalence.v.md|IdentityEquivalence.v]] · [[math/db/src/ERR_Categorical.v.md|ERR_Categorical.v]] · [[math/db/src/foundation/LevelStructure.v.md|LevelStructure.v]] · [[math/db/src/foundation/Ordinal.v.md|Ordinal.v]] · [[math/db/src/LevelAdjunction.v.md|LevelAdjunction.v]] · [[math/db/src/LevelFunctors.v.md|LevelFunctors.v]] · [[math/db/src/process/ProcessAdjunction.v.md|ProcessAdjunction.v]] · [[math/db/src/process/ProcessFiniteDim.v.md|ProcessFiniteDim.v]] · [[math/db/src/Roles.v.md|Roles.v]] · [[math/db/src/stdlib/Category.v.md|Category.v]] · [[math/db/src/stdlib/Functor.v.md|Functor.v]] · [[math/db/src/SystemCategory.v.md|SystemCategory.v]] · [[math/db/src/SystemMorphism.v.md|SystemMorphism.v]] · [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]] · [[math/db/src/UniversePolymorphism.v.md|UniversePolymorphism.v]]

<script src="/math/db/assets/math-cards.js?v=e361d79dfb" data-mc-boot></script>

---

[^1]: `src/SystemMorphism.v` (17 Qed, 0 Admitted; изоморфизм определён конструктивно, без аксиомы выбора; все объявления замкнуты по `Print Assumptions`): `ElemOf`, `Record SystemMorphism` (`mkSystemMorphism`), `id_morphism`, `compose_morphism`, `morphism_eq` (+ рефл./сим./транз.), `compose_assoc`, `compose_id_left`/`_right`; `is_embedding`, `is_surjection`, `is_isomorphism` (+ `iso_symmetric`, `iso_pair_predicate_equiv`).
[^2]: `src/SystemCategory.v` (29 Qed, 0 аксиом): `SystemCat` $L$ как `Category`; `SystemCat_valid`, `SystemCat_comp_is_compose`, `SystemCat_id_is_id`; `SystemCat_iso_iff_isomorphism`, `embedding_implies_SystemCat_mono`, `surjection_implies_SystemCat_epi`, `SystemCat_iso_compose`.
[^3]: `SystemCategory.v`: `empty_system`, `empty_is_initial`; `unit_system`, `unit_is_terminal`; `SystemCat_initial_unique`, `SystemCat_terminal_unique`; `SystemCat_LS_has_initial_and_terminal`.
[^4]: `src/ERR_Categorical.v` (24 Qed, 0 аксиом): `ElementsFunctor`, `ElementsFunctor_obj`/`_mor`, `ElementsFunctor_faithful`, `ElementsFunctor_preserves_iso`; `iso_gives_element_bijection`.
[^5]: `ERR_Categorical.v`: `P3_eq_implies_iso`, `iso_implies_predicate_equiv`, `P3_strictly_stronger_than_iso`, `iso_not_implies_P3`, `P3_separation_categorical`, `position_bound_not_iso_invariant`, `well_formed_iso_invariant`, `err_decomposition`.
[^6]: `src/TheoryOfSystems_Core_ERR.v`: `Level` (`L1`, `LS`), `level_lt` (обозначение $\ll$), `level_lt_trans` (транзитивность), `level_lt_LS` ($L\ll LS L$), `level_lt_irrefl` ($\neg L\ll L$ — это P1), `level_lt_dec` (разрешимость). *Замечание:* речь о *системной* иерархии `Level`, а не об ординалах (`foundation/Ordinal.v`) или геометрических уровнях DOF (`foundation/LevelStructure.v`) — это разные понятия «уровня».
[^7]: `src/LevelFunctors.v` (30 доказанных лемм, 0 Admitted, 0 аксиом; из них 3 закрыты `Defined.` — `embed_is_forgettable`, `embed_2_forgettable_to_LS`/`_to_L`, — остальные `Qed.`): `embed_obj`, `embed_mor`, `EmbedFunctor`, `embed_obj_elem_eq`, `embed_faithful`, `embed_preserves_iso`, `embed_empty_is_initial` и др.
[^8]: Ключевая ремарка `src/LevelAdjunction.v` (строки 11–14): «Since `forget` is partial (requires `is_forgettable`), we cannot form a proper `Functor` instance for it. Instead, we prove all adjunction properties as standalone lemmas with explicit forgettability hypotheses.»
[^9]: Направление фиксируется самой биекцией. Сопряжение $F\dashv G$ (где $F$ левый, $G$ правый) есть $\Hom_{D}(F c,d)\cong\Hom_{C}(c,G d)$; сопоставляя, $F=\texttt{embed}$, $G=\texttt{forget}$. Это форма «*свободный* $\dashv$ *забывающий*»: `embed` свободно вкладывает, `forget` забывает уровень. То же подтверждают единица $\eta_S:S\to\texttt{forget}(\texttt{embed} S)$ (вид $1\to GF$) и коединица $\varepsilon_T:\texttt{embed}(\texttt{forget} T)\to T$ (вид $FG\to 1$). Каноническое машинное утверждение `P2_categorical` (`ProcessAdjunction.v`) формулирует ровно «`Embed` $\dashv$ `Forget`». Направление фиксируется самой хом-биекцией: $\Hom(\texttt{embed} S,T)\cong\Hom(S,\texttt{forget} T)$, значит $\texttt{embed}\dashv\texttt{forget}$.
[^10]: `src/LevelAdjunction.v` (25 Qed, 0 Admitted, 0 аксиом): `adj_forward`/`adj_backward`, `level_adjunction`, `adj_natural_S`/`_T`, `adjunction_unit_component`/`_is_iso`, `adjunction_counit_component`, `triangle_identity_1`/`_2`, `embed_reflects_iso`, `forget_embed_adjunction_tight`, `adj_preserves_iso`/`adj_reflects_iso`.
[^11]: `src/process/ProcessAdjunction.v` — синтетический слой дополнительности (0 Admitted). Файл лежит в *процессном* слое и импортирует `Classical`; его утверждения этот закон не используют — все 37 объявлений замкнуты по `Print Assumptions`. Переэкспортируемое ядро сопряжения суть те же 0-аксиомные леммы из `LevelAdjunction.v`. Здесь же — монада $\texttt{forget}\circ\texttt{embed}$ (которая *есть тождество*, `monad_is_identity`) и комонада $\texttt{embed}\circ\texttt{forget}$ (`comonad_counit_is_iso`).
[^12]: `src/category/LevelEmbeddingEquivalence.v` (20 Qed, 0 аксиом): `embed_full`, `embed_faithful_functor`; спуск со сменой свидетеля — `rewitness_obj`, `RewitnessFunctor`, `embed_rewitness_iso`, `rewitness_embed_iso`; `embed_ess_surjective_above_bottom`, `level_equiv_above_bottom`; дно — `no_system_at_bottom`, `embed_not_ess_surjective_at_bottom`, `no_equivalence_at_bottom`; тождество свидетеля — `embed_never_equals_unforgettable`, `embed_misses_witness_system`, `level_lt_proof_unique`, `embed_forget_obj_eq`, `embed_image_is_forgettable_part`, `forgettable_not_iso_invariant`, `P1_obstruction_is_identity_level`; свод — `level_embedding_synthesis`.
[^13]: `src/category/EquivalenceOfCategories.v` (7 Qed, 0 Admitted, 0 аксиом): `Record CatEquiv`, `ce_unit_is_nat_iso`, `ce_counit_is_nat_iso`, `equiv_F_ess_surjective`, `equiv_G_ess_surjective`, `equiv_sym`, `equiv_F_preserves_iso`; определения `is_ess_surjective`/`is_faithful`/`is_full`.
[^14]: `src/category/IdentityEquivalence.v` (2 Qed, 0 аксиом): `id_equiv`, `id_equiv_unit_components`, `id_equiv_ess_surjective`. Вместе с `equiv_sym` это рефлексивность и симметрия $\simeq$; транзитивность (склейка эквивалентностей) оставлена на потом.
