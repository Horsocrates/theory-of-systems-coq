---
title: "Пределы, процессы, топосы"
description: "Теория категорий › Пределы, процессы, топосы: Пределы и копределы как процессы; Процессная категория; Сетоиды как топос."
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=a5c6f6c1b6" data-mc-css>

Тема направления [[math/category-theory/index|«Теория категорий»]]: 3 подтемы. Текст собран из разделов главы 14.6 тома; у каждого раздела указано, откуда он взят. Сноски идут вместе с разделами — они называют файлы и утверждения формализации.

<nav class="mc-toc" data-mc-toc aria-label="Разделы страницы"><div class="mc-toc-in"><a href="#пределы-и-копределы-как-процессы" data-router-ignore data-no-popover="true">Пределы и копределы как процессы</a><a href="#процессная-категория" data-router-ignore data-no-popover="true">Процессная категория</a><a href="#сетоиды-как-топос" data-router-ignore data-no-popover="true">Сетоиды как топос</a><a href="#формализация-темы" data-router-ignore data-no-popover="true">Формализация темы</a></div></nav>

## Пределы и копределы как процессы

### Процессное прочтение: пределы суть процессы

*Из тома — [глава 14.6, этот раздел](<math/Том Математика/14 Категория систем/06 Процессы как универсальные конструкции; Setoid как топос.md#процессное-прочтение-пределы-суть-процессы>).*

Под P4 универсальная конструкция не «собирается» из завершённого конуса, а *вычисляется
поэтапно* — т. е. *есть процесс*.
[^1]

**Произведение — процесс пар.**  $A\times B$ есть поточечное спаривание
`process_product`: $n\mapsto(R_1 n, R_2 n)$; проекции возвращают компоненты
(`product_fst`/`_snd`; одной леммой — `product_projections`), спаривание единственно
(`pairing_unique`: процесс пар с данными проекциями постадийно совпадает с `process_product`;
вместе с существованием это универсальное свойство произведения — `product_universal_property`),
и если обе компоненты Коши, то и произведение (`product_cauchy`).[^2]

**Уравнитель — процесс разностей.**  $\mathrm{eq}(f,g)$ есть `equalizer_process` $f g
= \lambda n. f n - g n$. Он сходится к нулю ровно тогда, когда $f$ и $g$ эквивалентны как процессы
(`equalizer_converges` и обратно `equalizer_zero_means_equiv`).
То есть «совпадать» для процессов — это *уравнитель стремится к нулю*, а не «равны как
завершённые объекты».

**Копроизведение — переплетение.**  $A+B$ есть чередование (`process_coproduct`): чётные
позиции несут $R_1$, нечётные — $R_2$; инъекции попадают точно в свои места
($R_1(k)$ в позицию $2k$, $R_2(k)$ в $2k+1$ — `coproduct_inj1`/`_inj2`).

### Флагман P4: копредел есть процесс

*Из тома — [глава 14.6, этот раздел](<math/Том Математика/14 Категория систем/06 Процессы как универсальные конструкции; Setoid как топос.md#флагман-p4-копредел-есть-процесс>).*

Высшая точка процессного прочтения — *направленный копредел*. Цепь процессов $a_0,a_1,a_2,…$
не нуждается в «завершённом» копределе-объекте: им служит **диагональ** — сам процесс

$$
\texttt{chain\_diagonal}\ \mathrm{chain}\ =\ \lambda n. \mathrm{chain} n n
$$

(определение `chain_diagonal`; `chain_diagonal_unfold` — его развёртка). Пределом цепи диагональ
делает правило *согласованности* (`coherent_chain`): дальние члены цепи согласуются на дальних
стадиях. Для согласованной цепи диагональ — процесс Коши (`coherent_diagonal_cauchy`), цепь к ней
стремится (`coherent_chain_tends_to_diagonal`), и пределы цепи — ровно процессы, эквивалентные
диагонали (`diagonal_is_the_limit`); предел любой цепи единствен с точностью до эквивалентности
процессов (`chain_limit_unique`). Частный случай — цепь стадий одного процесса $a$ (`stage_chain`):
её согласованность есть условие Коши (`stage_chain_coherent_iff_cauchy`), и процесс есть предел
своих стадий ровно тогда, когда он Коши (`stages_tend_to_process_iff_cauchy`). Это и есть P4 во
плоти: «копредел цепи $a_0,a_1,…$ есть сам процесс $a$» — никакого завершённого предельного объекта
не требуется и не вводится.

Правило здесь несущее: игольчатая цепь (член $k$ равен 1 на стадии $k$ и 0 на остальных) стремится
к нулевому процессу, а её диагональ постоянно равна 1 — предел у цепи есть, и это другой процесс
(`diagonal_not_limit_without_coherence`). Согласованность — достаточное условие: ступенчатая цепь
стремится к своей диагонали и без неё (`coherence_sufficient_not_necessary`). Доказанное — предел
цепи по близости процессов: дальние члены сколь угодно близки к диагонали на дальних стадиях.
Универсальное свойство копредела в категорном смысле, со стрелками между членами цепи, — горизонт.[^2]

Тот же урок проходит через весь том: $ℝ$ — процесс (Часть IV), $\overline{ℚ}$ — башня без
максимальной ступени (Часть XI), многообразие — процесс (Часть XII). Категорно он называется одним
словом: **копредел — сам процесс, а не завершённый объект сверх него**. Потенциальная бесконечность (процесс) заменяет
актуальную (завершённый копредел) — ровно это P4 и требует.

**Формализация подтемы:** [[math/db/src/process/ProcessArithmetic.v.md|ProcessArithmetic.v]] · [[math/db/src/process/ProcessLimitColimit.v.md|ProcessLimitColimit.v]]

## Процессная категория

*Из тома — [глава 14.6, этот раздел](<math/Том Математика/14 Категория систем/06 Процессы как универсальные конструкции; Setoid как топос.md#процессная-категория>).*

Процессы упаковываются в *категорию* (объекты — процессы, морфизмы — согласованные
отображения). Формализация процессной категории *импортирует* `Classical`, а её
утверждения этот закон не используют.
[^3] Так решает компилятор: по `Print Assumptions` замкнуты все объявления процессной категории
и процессных пределов, в том числе уравнитель-Коши (`equalizer_cauchy`). Закон исключённого
третьего стоит ниже — в двух леммах `ProcessArithmetic.v` о монотонных ограниченных процессах
(`monotone_bounded_Cauchy`, `decreasing_bounded_Cauchy`), и эти утверждения на них не
опираются. Процессная сторона — ярус **0 аксиом** (карта границ — 14.7).

**Формализация подтемы:** [[math/db/src/process/ProcessArithmetic.v.md|ProcessArithmetic.v]] · [[math/db/src/process/ProcessCategory.v.md|ProcessCategory.v]] · [[math/db/src/process/ProcessLimitColimit.v.md|ProcessLimitColimit.v]] · [[math/db/src/process/ProcessUniversalAdjunction.v.md|ProcessUniversalAdjunction.v]]

## Сетоиды как топос

### Сетоидно-топосное прочтение: $\SetoidCat$ как топосный набор

*Из тома — [глава 14.6, этот раздел](<math/Том Математика/14 Категория систем/06 Процессы как универсальные конструкции; Setoid как топос.md#сетоидно-топосное-прочтение-setoidcat-как-топосный-набор>).*

Абстрактная сторона предъявляет универсальные конструкции в *категории сетоидов* $\SetoidCat$
(объекты — типы с эквивалентностью, морфизмы — уважающие её отображения; см. 14.1). Здесь собран
**топосный набор** структур — и весь он **0-аксиомен**.

**Конечные пределы.**  Терминальный объект — единичный сетоид (`setoid_terminal`);
бинарные произведения с универсальным свойством (`setoid_prod_beta1`/`_beta2`,
`setoid_prod_unique`); уравнители (`eq_equalizes`,
`eq_univ`, `eq_unique`). Математически терминал${}+{}$бинарные произведения${}+{}$уравнители
образуют стандартный базис *всех* конечных пределов; машинно проверены эти базовые компоненты и их
универсальные свойства.
[^4]

**Конечные копределы.**  Инициальный объект — пустой сетоид (`setoid_initial`);
копроизведения с универсальным свойством (`coprod_beta1`/`_beta2`,
`coprod_unique`). Инициал${}+{}$бинарные копроизведения образуют стандартный базис
конечных копределов (машинно — эти компоненты и их универсальные свойства).
[^5]

**Декартова замкнутость.**  Экспонента $B^A$ — сетоид отображений $A\to B$ с поточечным
равенством, с применением (`setoid_eval`) и каррированием (`setoid_curry`); универсальное
свойство — биекция

$$
\Hom(C\times A,\ B)\ \cong\ \Hom(C,\ B^A)
$$

(`exp_beta`, `exp_unique`). Значит $\SetoidCat$ *декартово замкнута*.
[^6]

**Классификатор подобъектов.**  Объект истинностных значений $\Omega=(Prop,\leftrightarrow)$ (на уровне текущего сетоидного слоя) с
истиной `true` и характеристической стрелкой `char`: уважающий предикат соответствует
стрелке $A\to\Omega$, а подобъект $\{a\mid P a\}$ — праобраз истины
(`subobject_commute`, `subobject_univ`, `subobject_unique`).
[^7]

**Итог.**  $\SetoidCat$ несёт конечные (ко)пределы${}+{}$декартову замкнутость${}+{}$предикатный
классификатор — **конструктивный предикатный (элементарный) топос-слой**, целиком 0-аксиомный
(по `Print Assumptions` каждое объявление замкнуто). Это конкретная
«структура структур», обещанная в 14.1.

### Честная граница: предикатный, не полный топос

*Из тома — [глава 14.6, этот раздел](<math/Том Математика/14 Категория систем/06 Процессы как универсальные конструкции; Setoid как топос.md#честная-граница-предикатный-не-полный-топос>).*

Классификатор классифицирует *уважающие предикаты* (конструктивные подсетоиды), а *не*
произвольные мономорфизмы: для последних нужна факторизация образа, которой мы не строим. Поэтому честно
говорить о **предикатном** топос-слое, а не о полном элементарном топосе. Это не дефект конструкции,
а её точная область: предикатный классификатор — ровно то, что даёт конструктивная сетоидная установка.

**P4 в обоих прочтениях.**  Топосные конструкции — P4 в той же мере, что и
процессные. Произведение *финитно актуально* (пара — конечный носитель); экспонента $B^A$ —
*роль-уровневый* внутренний hom (сетоид с поточечным равенством), *не* мощностная операция над
завершёнными множествами (ср. Часть X); $\Omega=(Prop,\leftrightarrow)$ (на уровне сетоидного слоя) —
объект значений с логической эквивалентностью, *не* «множество всех подмножеств». Универсальное свойство всюду — *правило* единственной факторизации, а не
завершённый объект над всеми конусами. Оба прочтения суть одно P4-движение: *потенциальное
вместо актуального*.

**Формализация подтемы:** [[math/db/src/category/SetoidClassifier.v.md|SetoidClassifier.v]] · [[math/db/src/category/SetoidCoproducts.v.md|SetoidCoproducts.v]] · [[math/db/src/category/SetoidEqualizers.v.md|SetoidEqualizers.v]] · [[math/db/src/category/SetoidExponential.v.md|SetoidExponential.v]] · [[math/db/src/category/SetoidProducts.v.md|SetoidProducts.v]]

## Формализация темы

9 файлов: на них ссылаются разделы темы, а ещё общие файлы её глав. Описания и отметки аудита — в [[math/db/limits-topoi|базе формализации]].

[[math/db/src/category/SetoidClassifier.v.md|SetoidClassifier.v]] · [[math/db/src/category/SetoidCoproducts.v.md|SetoidCoproducts.v]] · [[math/db/src/category/SetoidEqualizers.v.md|SetoidEqualizers.v]] · [[math/db/src/category/SetoidExponential.v.md|SetoidExponential.v]] · [[math/db/src/category/SetoidProducts.v.md|SetoidProducts.v]] · [[math/db/src/process/ProcessArithmetic.v.md|ProcessArithmetic.v]] · [[math/db/src/process/ProcessCategory.v.md|ProcessCategory.v]] · [[math/db/src/process/ProcessLimitColimit.v.md|ProcessLimitColimit.v]] · [[math/db/src/process/ProcessUniversalAdjunction.v.md|ProcessUniversalAdjunction.v]]

<script src="/math/db/assets/math-cards.js?v=4c7eb58b5b" data-mc-boot></script>

---

[^1]: `src/process/ProcessLimitColimit.v` (20 Qed, 0 Admitted). Модуль зависит от процессного стека, где закон исключённого третьего стоит в двух леммах `ProcessArithmetic.v`; утверждения файла на них не опираются — по `Print Assumptions` все 28 объявлений замкнуты. Ключевые имена: `process_product`, `product_projections`, `equalizer_process`, `equalizer_converges`, `equalizer_zero_means_equiv`, `process_coproduct`, `coproduct_inj1`/`_inj2`, `chain_diagonal` и др.
[^2]: `src/process/ProcessChainLimit.v` (34 Qed, 0 аксиом): спаривание — `pair_process_eq`, `pairing_unique`, `pairing_unique_leibniz`, `two_pairings_agree`, `product_universal_property`, `pairing_respects_equiv`; цепи — `coherent_chain`, `chain_tends_to`, `coherent_diagonal_cauchy`, `coherent_members_near_diagonal`, `coherent_chain_tends_to_diagonal`, `chain_limit_unique`, `chain_limit_respects_equiv`, `diagonal_is_the_limit`, `coherent_limit_is_cauchy`; стадии — `stage_chain`, `stage_chain_coherent_iff_cauchy`, `stages_tend_to_process_iff_cauchy`; граница — `spike_chain`, `spike_chain_tends_to_zero`, `spike_diagonal_not_zero`, `diagonal_not_limit_without_coherence`, `step_chain`, `coherence_sufficient_not_necessary`; свод — `process_chain_limit_synthesis`.
[^3]: `src/process/ProcessCategory.v` (20 Qed, 0 Admitted; импортирует `Classical`; все 30 объявлений замкнуты по `Print Assumptions`). Рядом — `src/process/ProcessUniversalAdjunction.v` (24 Qed; процессный слой; все 19 объявлений замкнуты): универсальное сопряжение на процессной стороне.
[^4]: `src/category/SetoidProducts.v` (4 Qed) и `SetoidEqualizers.v` (3 Qed); 0 Admitted, 0 аксиом: `unit_setoid`/`setoid_terminal`, `prod_setoid`/`setoid_fst`/`_snd`/`_pair`, `setoid_prod_beta1`/`_beta2`/`_unique`; `eq_setoid`/`eq_incl`/`eq_mediator`, `eq_equalizes`/`eq_univ`/`eq_unique`.
[^5]: `src/category/SetoidCoproducts.v` (4 Qed, 0 Admitted, 0 аксиом): `empty_setoid`/`setoid_initial`, `sum_setoid`/`inl_mor`/`inr_mor`/`sum_copair`, `coprod_beta1`/`_beta2`/`_unique`.
[^6]: `src/category/SetoidExponential.v` (2 Qed, 0 Admitted, 0 аксиом): `exp_setoid`, `setoid_eval`, `curry_app`, `setoid_curry`, `exp_beta`, `exp_unique`.
[^7]: `src/category/SetoidClassifier.v` (4 Qed, 0 Admitted, 0 аксиом): `omega_setoid` $=(Prop,\leftrightarrow)$, `setoid_true`, `char`, `char_self`, `sub_setoid`, `subobject_commute`/`_univ`/`_unique`.
