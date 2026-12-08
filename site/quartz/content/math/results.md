---
title: "Реестр результатов"
description: "Избранные результаты формализации: что получено, в какой части тома изложено и на каких файлах держится."
generatedBy: "math-cards"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=a5c6f6c1b6" data-mc-css>

Результаты, отобранные из записей HIGHLIGHTS — журнала результатов проекта — и выверенные для сайта. У каждого — часть тома, где он изложен, и карточки файлов формализации, на которых он держится; звёзды у файла — его уникальность по аналитической базе (до аудита карточки оценка предварительная). Номер H — номер записи в журнале.

<details class="mc-uq-scale"><summary>Как читать оценку</summary><ul><li><span class="mc-stars" role="img" aria-label="5 из 5"><span class="mc-s-on">★★★★★</span></span> — флагман: корень или опора своеобразной линии проекта</li><li><span class="mc-stars" role="img" aria-label="4 из 5"><span class="mc-s-on">★★★★</span><span class="mc-s-off">★</span></span> — известные части сведены в новое целое; несущая опора или мост между разделами</li><li><span class="mc-stars" role="img" aria-label="3 из 5"><span class="mc-s-on">★★★</span><span class="mc-s-off">★★</span></span> — известный результат прочитан в строе E/R/R — через элемент и роль-предел</li><li><span class="mc-stars" role="img" aria-label="2 из 5"><span class="mc-s-on">★★</span><span class="mc-s-off">★★★</span></span> — непривычная формализация стандартного содержания</li><li><span class="mc-stars" role="img" aria-label="1 из 5"><span class="mc-s-on">★</span><span class="mc-s-off">★★★★</span></span> — стандартное содержание в ясном изложении; примеры</li><li><span class="mc-uq0">без звёзд</span> — служебные файлы сборки (инфраструктура)</li></ul><p>Слово рядом со звёздами — вид новизны: изложение, методы, новая рамка, синтез, синтез и наблюдение. Оценку ставит аналитическая база проекта; аудит карточки подтверждает её или исправляет и пишет в этом разделе, что в файле ново и что взято из классики.</p></details>

<nav class="mc-toc" data-mc-toc aria-label="Разделы страницы"><div class="mc-toc-in"><a href="#основания-без-zfc" data-router-ignore data-no-popover="true">Основания без ZFC</a><a href="#разрешимые-границы" data-router-ignore data-no-popover="true">Разрешимые границы</a><a href="#алгебра-поля-галуа" data-router-ignore data-no-popover="true">Алгебра, поля, Галуа</a><a href="#анализ-и-теория-чисел" data-router-ignore data-no-popover="true">Анализ и теория чисел</a><a href="#дискретное-и-комбинаторика" data-router-ignore data-no-popover="true">Дискретное и комбинаторика</a></div></nav>

## Основания без ZFC

<h3 class="mc-res-h" id="h68"><span class="mc-res-n">H68</span> Конечная актуальность и Порядок — математика без аксиом ZFC</h3>

Наименьший выбор по Порядку в модели задан как μ-оператор теории вычислимости; над разрешимыми структурами он, по тезису тома, вместе с Конечной актуальностью несёт классический корпус этих структур — без аксиомы выбора и без завершённой бесконечности.

**Часть тома:** [[10 Теория множеств без аксиомы выбора|Часть X]]

**Файлы формализации:** [[math/db/src/cs/MuRecursion.v.md|MuRecursion.v]] <span class="mc-uq-cell" title="Уникальность: 2 из 5 · методы"><span class="mc-stars" role="img" aria-label="2 из 5"><span class="mc-s-on">★★</span><span class="mc-s-off">★★★</span></span></span>

<h3 class="mc-res-h" id="h49"><span class="mc-res-n">H49</span> Выбор по Порядку без аксиомы выбора</h3>

Роли «первый», «наименьший», «точка максимума» даёт Порядок; для разрешимых семейств над ℕ без аксиомы выбора проходит вся лестница — конечный выбор, счётный, зависимый и путь по лемме Кёнига, когда признак бесконечной ветви разрешим.

**Часть тома:** [[10 Теория множеств без аксиомы выбора|Часть X]]

**Файлы формализации:** [[math/db/src/cs/DecidableSelection.v.md|DecidableSelection.v]] <span class="mc-uq-cell" title="Уникальность: 4 из 5 · синтез и наблюдение"><span class="mc-stars" role="img" aria-label="4 из 5"><span class="mc-s-on">★★★★</span><span class="mc-s-off">★</span></span></span> · [[math/db/src/cs/CountableSelectionFree.v.md|CountableSelectionFree.v]] <span class="mc-uq-cell" title="Уникальность: 4 из 5 · синтез и наблюдение"><span class="mc-stars" role="img" aria-label="4 из 5"><span class="mc-s-on">★★★★</span><span class="mc-s-off">★</span></span></span> · [[math/db/src/cs/CountableDependentChoiceFree.v.md|CountableDependentChoiceFree.v]] <span class="mc-uq-cell" title="Уникальность: 4 из 5 · синтез и наблюдение"><span class="mc-stars" role="img" aria-label="4 из 5"><span class="mc-s-on">★★★★</span><span class="mc-s-off">★</span></span></span> · [[math/db/src/cs/DecidableKonig.v.md|DecidableKonig.v]] <span class="mc-uq-cell" title="Уникальность: 4 из 5 · синтез и наблюдение"><span class="mc-stars" role="img" aria-label="4 из 5"><span class="mc-s-on">★★★★</span><span class="mc-s-off">★</span></span></span> · [[math/db/src/cs/SelectionWithoutChoiceSynthesis.v.md|SelectionWithoutChoiceSynthesis.v]] <span class="mc-uq-cell" title="Уникальность: 5 из 5 · синтез и наблюдение"><span class="mc-stars" role="img" aria-label="5 из 5"><span class="mc-s-on">★★★★★</span></span></span>

## Разрешимые границы

<h3 class="mc-res-h" id="h41"><span class="mc-res-n">H41</span> Для квадратного корня из рационального числа граница вычислима над ℚ</h3>

Полная процедура (корректность и полнота) решает, точный ли это квадрат; иррациональность *выводится* из её ответа (например, √(1/2) ∉ ℚ).

**Часть тома:** [[15 Вычисления и граница финитизации|Часть XV]]

**Файлы формализации:** [[math/db/src/foundation/DecidableBoundary.v.md|DecidableBoundary.v]] <span class="mc-uq-cell" title="Уникальность: 3 из 5 · новая рамка"><span class="mc-stars" role="img" aria-label="3 из 5"><span class="mc-s-on">★★★</span><span class="mc-s-off">★★</span></span></span> · [[math/db/src/foundation/DecidableBoundaryQ.v.md|DecidableBoundaryQ.v]] <span class="mc-uq-cell" title="Уникальность: 3 из 5 · новая рамка"><span class="mc-stars" role="img" aria-label="3 из 5"><span class="mc-s-on">★★★</span><span class="mc-s-off">★★</span></span></span>

<h3 class="mc-res-h" id="h1"><span class="mc-res-n">H1</span> Одна диагональ</h3>

Проблема остановки, теорема Райса и несчётность Кантора — одна и та же диагональная конструкция на границе уровней; невычислимость колмогоровской сложности — родственное рассуждение по образцу парадокса Берри.

**Часть тома:** [[15 Вычисления и граница финитизации|Часть XV]]

**Файлы формализации:** [[math/db/src/cs/ComputationModel.v.md|ComputationModel.v]] <span class="mc-uq-cell" title="Уникальность: 4 из 5 · синтез и наблюдение"><span class="mc-stars" role="img" aria-label="4 из 5"><span class="mc-s-on">★★★★</span><span class="mc-s-off">★</span></span></span> · [[math/db/src/cs/KolmogorovRoleLimit.v.md|KolmogorovRoleLimit.v]] <span class="mc-uq-cell" title="Уникальность: 4 из 5 · синтез и наблюдение"><span class="mc-stars" role="img" aria-label="4 из 5"><span class="mc-s-on">★★★★</span><span class="mc-s-off">★</span></span></span> · [[math/db/src/cs/RiceRoleLimit.v.md|RiceRoleLimit.v]] <span class="mc-uq-cell" title="Уникальность: 3 из 5 · новая рамка"><span class="mc-stars" role="img" aria-label="3 из 5"><span class="mc-s-on">★★★</span><span class="mc-s-off">★★</span></span></span>

<h3 class="mc-res-h" id="h1-2"><span class="mc-res-n">H1</span> Несчётность [0,1], экстремум и промежуточное значение — без аксиом бесконечности и выбора</h3>

Несчётность, промежуточное значение и экстремум доказаны без допущений; никакое перечисление не исчерпывает континуум, а анализ держится на процессах над ℚ.

**Часть тома:** [[05 Топология и анализ процессов|Часть V]]

**Файлы формализации:** [[math/db/src/ShrinkingIntervals_ERR.v.md|ShrinkingIntervals_ERR.v]] <span class="mc-uq-cell" title="Уникальность: 4 из 5 · синтез и наблюдение"><span class="mc-stars" role="img" aria-label="4 из 5"><span class="mc-s-on">★★★★</span><span class="mc-s-off">★</span></span></span> · [[math/db/src/IVT_ERR.v.md|IVT_ERR.v]] <span class="mc-uq-cell" title="Уникальность: 2 из 5 · методы"><span class="mc-stars" role="img" aria-label="2 из 5"><span class="mc-s-on">★★</span><span class="mc-s-off">★★★</span></span></span> · [[math/db/src/EVT_idx.v.md|EVT_idx.v]] <span class="mc-uq-cell" title="Уникальность: 4 из 5 · синтез и наблюдение"><span class="mc-stars" role="img" aria-label="4 из 5"><span class="mc-s-on">★★★★</span><span class="mc-s-off">★</span></span></span>

## Алгебра, поля, Галуа

<h3 class="mc-res-h" id="h12"><span class="mc-res-n">H12</span> Соответствие Галуа для ℚ[√2, √3]</h3>

Четыре явных автоморфизма образуют группу V₄, √3 ∉ ℚ[√2] (отсюда степень расширения — 4); алгебраическое замыкание ℚ — восходящий процесс без максимальной ступени.

**Часть тома:** [[11 Алгебра, поля, Галуа|Часть XI]]

**Файлы формализации:** [[math/db/src/algebra/GaloisQ23.v.md|GaloisQ23.v]] <span class="mc-uq-cell" title="Уникальность: 5 из 5 · синтез и наблюдение"><span class="mc-stars" role="img" aria-label="5 из 5"><span class="mc-s-on">★★★★★</span></span></span> · [[math/db/src/algebra/GaloisDegreeQ23.v.md|GaloisDegreeQ23.v]] <span class="mc-uq-cell" title="Уникальность: 4 из 5 · синтез и наблюдение"><span class="mc-stars" role="img" aria-label="4 из 5"><span class="mc-s-on">★★★★</span><span class="mc-s-off">★</span></span></span> · [[math/db/src/algebra/IndependenceQ23.v.md|IndependenceQ23.v]] <span class="mc-uq-cell" title="Уникальность: 4 из 5 · синтез и наблюдение"><span class="mc-stars" role="img" aria-label="4 из 5"><span class="mc-s-on">★★★★</span><span class="mc-s-off">★</span></span></span> · [[math/db/src/algebra/SplittingFieldQ23.v.md|SplittingFieldQ23.v]] <span class="mc-uq-cell" title="Уникальность: 3 из 5 · синтез и наблюдение"><span class="mc-stars" role="img" aria-label="3 из 5"><span class="mc-s-on">★★★</span><span class="mc-s-off">★★</span></span></span> · [[math/db/src/algebra/FiniteFieldFp.v.md|FiniteFieldFp.v]] <span class="mc-uq-cell" title="Уникальность: 2 из 5 · методы"><span class="mc-stars" role="img" aria-label="2 из 5"><span class="mc-s-on">★★</span><span class="mc-s-off">★★★</span></span></span> · [[math/db/src/algebra/RationalRootTest.v.md|RationalRootTest.v]] <span class="mc-uq-cell" title="Уникальность: 3 из 5 · синтез и наблюдение"><span class="mc-stars" role="img" aria-label="3 из 5"><span class="mc-s-on">★★★</span><span class="mc-s-off">★★</span></span></span> · [[math/db/src/algebra/SolvableGroup.v.md|SolvableGroup.v]] <span class="mc-uq-cell" title="Уникальность: 4 из 5 · синтез и наблюдение"><span class="mc-stars" role="img" aria-label="4 из 5"><span class="mc-s-on">★★★★</span><span class="mc-s-off">★</span></span></span> · [[math/db/src/algebra/AlgebraicClosureProcess.v.md|AlgebraicClosureProcess.v]] <span class="mc-uq-cell" title="Уникальность: 4 из 5 · синтез и наблюдение"><span class="mc-stars" role="img" aria-label="4 из 5"><span class="mc-s-on">★★★★</span><span class="mc-s-off">★</span></span></span>

**Папки:** <a href="math/db/src/algebra/"><span>src/algebra</span></a>

## Анализ и теория чисел

<h3 class="mc-res-h" id="h73"><span class="mc-res-n">H73</span> Дзета-функция — процесс</h3>

Частичные суммы — процесс Коши, аналитическое продолжение — новый процесс; эйлерово произведение — аналитическая запись однозначности разложения на простые множители; гипотеза Римана — утверждение, что каждый нетривиальный нуль есть неподвижная точка отражения s ↦ 1 − s̄: исследовательская линия тома, не решение.

**Часть тома:** [[13 Дзета-функция и теория чисел|Часть XIII]]

**Файлы формализации:** [[math/db/src/zeta/ZetaProcess.v.md|ZetaProcess.v]] <span class="mc-uq-cell" title="Уникальность: 2 из 5 · новая рамка"><span class="mc-stars" role="img" aria-label="2 из 5"><span class="mc-s-on">★★</span><span class="mc-s-off">★★★</span></span></span> · [[math/db/src/zeta/EulerProduct.v.md|EulerProduct.v]] <span class="mc-uq-cell" title="Уникальность: 1 из 5 · изложение"><span class="mc-stars" role="img" aria-label="1 из 5"><span class="mc-s-on">★</span><span class="mc-s-off">★★★★</span></span></span>

**Папки:** <a href="math/db/src/zeta/"><span>src/zeta</span></a>

<h3 class="mc-res-h" id="h74"><span class="mc-res-n">H74</span> Нестандартный анализ над процессами</h3>

Парадокс Беркли не формируется: δ — процесс, «o = 0» — тень; а делитель нуля в кольце ростков последовательностей (по модулю фильтра Фреше) — след отсутствующего ультрафильтра.

**Часть тома:** [[19 Нестандартный анализ над процессами|Часть XIX]]

**Файлы формализации:** [[math/db/src/nonstandard/GermInfinitesimal.v.md|GermInfinitesimal.v]] <span class="mc-uq-cell" title="Уникальность: 3 из 5 · новая рамка"><span class="mc-stars" role="img" aria-label="3 из 5"><span class="mc-s-on">★★★</span><span class="mc-s-off">★★</span></span></span> · [[math/db/src/nonstandard/StandardPart.v.md|StandardPart.v]] <span class="mc-uq-cell" title="Уникальность: 3 из 5 · новая рамка"><span class="mc-stars" role="img" aria-label="3 из 5"><span class="mc-s-on">★★★</span><span class="mc-s-off">★★</span></span></span> · [[math/db/src/nonstandard/UltrafilterRoleLimit.v.md|UltrafilterRoleLimit.v]] <span class="mc-uq-cell" title="Уникальность: 4 из 5 · синтез и наблюдение"><span class="mc-stars" role="img" aria-label="4 из 5"><span class="mc-s-on">★★★★</span><span class="mc-s-off">★</span></span></span> · [[math/db/src/nonstandard/DerivativeViaInfinitesimal.v.md|DerivativeViaInfinitesimal.v]] <span class="mc-uq-cell" title="Уникальность: 3 из 5 · новая рамка"><span class="mc-stars" role="img" aria-label="3 из 5"><span class="mc-s-on">★★★</span><span class="mc-s-off">★★</span></span></span>

**Папки:** <a href="math/db/src/nonstandard/"><span>src/nonstandard</span></a>

## Дискретное и комбинаторика

<h3 class="mc-res-h" id="h61"><span class="mc-res-n">H61</span> Числа Каталана — три независимых вывода</h3>

Формула и рекуррентность получены конструктивно тремя путями — лемма о циклах (Дворецкий и Моцкин, 1947), принцип отражения (Эбли и Мириманов, 1923; по традиции его приписывают Андре) и разложение по первому возвращению, — и сверены друг с другом машинно.

**Часть тома:** [[17 Дискретная математика, вероятность, информация|Часть XVII]]

**Файлы формализации:** [[math/db/src/Catalan.v.md|Catalan.v]] <span class="mc-uq-cell" title="Уникальность: 2 из 5 · методы"><span class="mc-stars" role="img" aria-label="2 из 5"><span class="mc-s-on">★★</span><span class="mc-s-off">★★★</span></span></span> · [[math/db/src/Catalan_recurrence.v.md|Catalan_recurrence.v]] <span class="mc-uq-cell" title="Уникальность: 2 из 5 · методы"><span class="mc-stars" role="img" aria-label="2 из 5"><span class="mc-s-on">★★</span><span class="mc-s-off">★★★</span></span></span> · [[math/db/src/Andre_reflection.v.md|Andre_reflection.v]] <span class="mc-uq-cell" title="Уникальность: 2 из 5 · методы"><span class="mc-stars" role="img" aria-label="2 из 5"><span class="mc-s-on">★★</span><span class="mc-s-off">★★★</span></span></span>

<script src="/math/db/assets/math-cards.js?v=4c7eb58b5b" data-mc-boot></script>
