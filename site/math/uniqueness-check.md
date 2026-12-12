# Сверка уникальности: записи HIGHLIGHTS и аналитическая база

Собирает `node tools/math/math-cards.cjs uniqueness` (последний прогон — 2026-12-08, HEAD `e49df00`); руками не править.

Слово автора 26-А (08.12.2026): звёзды на сайте — только из аналитической базы (`docs/database`); самооценка
«Уровень» записей HIGHLIGHTS на сайт не выходит, запись видна на карточке плашкой реестра результатов. Ниже —
записи HIGHLIGHTS, чей «Уровень» называет результат новой теоремой; в базе вида «новая теорема» нет ни у одного
файла. Сверяет аудит карточки: подтверждает оценку базы в поле `uniqueness` карточки или исправляет её и пишет
основания в разделе «Уникальность» (стандарт — README, раздел 2).

## Записи HIGHLIGHTS с «новой теоремой» (13)

| Запись | «Уровень» | Файлы — оценка базы, вид |
|---|---|---|
| H41 · Граница H1 расширена до ВСЕХ алгебраических чисел: общий (немонический) RRT Гаусса собран (строка 1908) | новая теорема | H1GeneralDegreeConstructivity.v — 3, new-framing · DeterminantModB.v — 2, methods · RationalRootTest.v — 3, synthesis+observation · MonicRationalRoot.v — 3, new-framing · H1AlgebraicDecider.v — 3, new-framing · H1AlgebraicElement.v — 3, new-framing |
| H42 · За алгебраической границей: e-процесс как ДОКАЗАННЫЙ role-limit (P4-консистентно) (строка 1954) | новая теорема | ProcessExpProcess.v — 3, new-framing · EulerProcessRoleLimit.v — 3, new-framing · IrrationalsClassification.v — 3, new-framing |
| H43 · Конструктивное число ЗА алгебраической границей: число Лиувилля Σ1/2^(k!) (подпись трансцендентности) (строка 1989) | новая теорема | LiouvilleBeyondAlgebraic.v — 3, new-framing |
| H44 · π-несоизмеримость угла как role-limit, ОБОБЩЕНО: критерий 2a≡1 (mod p) + семейство (строка 2019) | новая теорема | NivenRationalCosine.v — 3, new-framing · PiAngleRoleLimit.v — 4, synthesis+observation |
| H45 · π-несоизмеримость для ВСЕХ (coprime) пифагоровых троек: собственный вектор вместо неподвижной точки (строка 2051) | новая теорема | PiAngleAllTriples.v — 4, synthesis+observation · PiAngleRoleLimit.v — 4, synthesis+observation · RationalRootTest.v — 3, synthesis+observation |
| H46 · π-соизмеримость МАСШТАБ-ИНВАРИАНТНА: покрыты ВСЕ тройки (включая непримитивные) (строка 2074) | новая теорема | PiAngleScaleInvariant.v — 4, synthesis+observation · PiAngleRoleLimit.v — 4, synthesis+observation · RationalRootTest.v — 3, synthesis+observation |
| H47 · Число-теория примитивных пифагоровых троек: role-limit из ОДНОЙ примитивности; характеризация замкнута (строка 2128) | новая теорема | PrimitiveTripleNT.v — 3, new-framing · PiAngleAllTriples.v — 4, synthesis+observation |
| H51 · Лемма Кёнига без выбора (разрешимая сторона): путь строится детерминированно (строка 2249) | новая теорема | BolzanoWeierstrass.v — 4, synthesis+observation · DecidableKonig.v — 4, synthesis+observation |
| H53 · Теорема Рамсея через финитизационную границу: R(3,3)=6 = Element, бесконечный Рамсей = role-limit (строка 2314) | новая теорема | DecidableKonig.v — 4, synthesis+observation · RamseyBoundary.v — 4, synthesis+observation · PumpingPigeonhole.v — 2, methods |
| H54 · Транспозиция + 5-цикл ПОРОЖДАЮТ S₅ (машинно): группо-теоретическое сердце Abel–Ruffini для x⁵−6x+3 (строка 2344) | новая теорема | SolvableGroup.v — 4, synthesis+observation · QuinticUnsolvable.v — 4, synthesis+observation |
| H55 · Марков и Чебышёв на конечном вероятностном пространстве (Element); ЗБЧ через границу finite/infinite (строка 2378) | новая теорема | Statistics.v — 1, exposition · ChebyshevConnection.v — 2, methods · ConcentrationBound.v — 1, exposition · ChoicePriceMap.v — 4, synthesis+observation · ChebyshevLLN.v — 2, methods |
| H56 · ℚ genuinely НЕ компактно (теорема со свидетелем Пелля) + Пелля-приближения √2 как процесс (F-20) (строка 2408) | новая теорема | Sqrt2Approx.v — 2, methods · QIntervalNotCompact.v — 3, new-framing · HeineBorel_ERR.v — 3, new-framing |
| H57 · Кантор–Гейне ЛОЖЕН над ℚ: 1/(x²−2) непрерывна но НЕ равномерно (свидетель Пелля) (F-21) (строка 2433) | новая теорема | Continuity.v — 1, exposition · CantorHeineQ.v — 3, new-framing |

## Витрина: записи с уровнем «новая теорема» (1)

Атрибут `level` витрины (`tools/highlights-vitrina.md` копии сайта) на страницах раздела /math/ не выводится; таблица
страницы «Формализация» (маркеры HLF, `highlights2md.ps1 -Formal`) его показывает.

| Запись | level | show |
|---|---|---|
| H41 · Для квадратного корня из рационального числа граница вычислима над ℚ | новая теорема | index+registry |
