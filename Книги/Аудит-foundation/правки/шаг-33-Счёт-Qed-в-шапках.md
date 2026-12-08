# Шаг 33. Пункт 8 очереди, шестая порция: счёт `Qed` в шапках

**Внесено 08.12.2026.** Слово автора: «Все А - делай» — 185-а (92 файла), 186-а (16 счётчиков), 187-а (15 файлов), 188-а (154 карточки слоя; `INDEX` 32051), 189-а (свод — отдельным шагом 34). Строка ниже («Ничего не внесено») описывает состояние на момент вопроса.

Записано 08.12.2026. **Ничего не внесено**: файлы `.v`, база и свод лежат как были; ниже — готовые «было — стало». Они построены скриптом и им же проверены: код вне комментариев остаётся тем же знак в знак (у 16 файлов меняется одно число в последней строке, они собраны компилятором вне хранилища).

## Что это за шаг

Шаг 32 (знание) внесён и отправлен: коммит `4ebd944`. По Вашему слову 164-а это шестая, последняя тема пункта 8 — счёт `Qed` в шапках. В шаге 111 файлов и правка одного вида, поэтому вопрос здесь один на вид правки, а не на файл, как в шагах 28–32; полная таблица по каждому файлу стоит под каждым вопросом.

Что такое «счёт». В шапке файла стоит строка `STATUS: N Qed, 0 Admitted, 0 axioms`. `Qed` закрывает доказательство, принятое компилятором; N — сколько таких доказательств в файле. Проба считает слово `Qed.` в коде, вне комментариев.

Что показала сверка 08.12.2026 (после шага 32). Шапкой считается весь ведущий ряд комментариев файла, до первой строки кода.

- Из 422 файлов слоя строка `STATUS` верна у 315.
- Число в строке `STATUS` расходится с файлом у 92 файлов: у 66 шапка называет больше, чем есть, у 26 — меньше. В списке механического слоя стояло 90; один файл с тех пор исправлен шагом 31, и к 89 добавились три (`EnergyFromContent.v`, `EnergySynthesis.v`, `L5_Conservation.v`): их шапка сложена из однострочных комментариев, проба читала только первый.
- Строки `STATUS` нет у 15 файлов. В списке стояло 26: у восьми из них строка есть и верна (та же причина — проба читала первый комментарий), у трёх есть и неверна (они названы выше).
- У 16 файлов последняя строка — счётчик теорем вида `Definition …_count := N%nat.`, и N расходится с файлом. Ни один из шестнадцати счётчиков нигде не используется (поиск по `src/` и `Architecture_of_Reasoning/`); том на них не ссылается.
- В базе (`docs/database/foundation.json`) у 154 карточек слоя из 421 поле `qed` расходится с файлом: в карточках в сумме 4319, в файлах 5323. Общий счёт `INDEX.md` (31047) складывается из карточек и потому занижен.
- В своде `Книги/HIGHLIGHTS.md` у имён файлов слоя 33 мест, где число `Qed` расходится с файлом (карточки H27, H31, H32, H33, H34, H35, H37, H38, H39, H41, H42, H43, H44, H46, H69, H72, H87); они переписаны из тех же шапок.

Все пятнадцать файлов без строки `STATUS` проверены по таблице `Print Assumptions`: каждое их утверждение закрыто без допущений, `Admitted` нет — слова «0 Admitted, 0 axioms» для них верны.

Ни одна формула не меняется; подписи сайта, страницы и том шаг не затрагивает.

## Вопрос 185. Число в строке `STATUS` — 92 файла

В каждом файле меняется одно число в одной строке шапки; ширина рамок и столбцы сохранены. У `ERREmergenceMeasure.v` то же число повторено в итоговой рамке (строка 164) — оно меняется вместе с шапкой.

**Вариант А (мой совет).** Поставить действительное число — по таблице ниже.

**Вариант Б.** Оставить как есть.

| Файл | Строка | Было | Стало |
|---|---|---|---|
| `AcousticChainThreeFormulas.v` | 3 | 25 | 17 |
| `AnharmonicSHO.v` | 3 | 18 | 12 |
| `AntigravityCondition.v` | 31 | 11 | 12 |
| `AperyConstantERR.v` | 3 | 18 | 19 |
| `ArrowFromDistinction.v` | 6 | 20 | 16 |
| `AsymptoticFreedomBound.v` | 6 | 20 | 17 |
| `BackgroundIndependence.v` | 22 | 9 | 6 |
| `BaryonFromFoundation.v` | 6 | 25 | 14 |
| `BianchiFromBoundary.v` | 31 | 5 | 4 |
| `CarbonStructure.v` | 3 | 27 | 31 |
| `CascadeBoundary.v` | 37 | 8 | 9 |
| `CausalSignature.v` | 5 | 12 | 10 |
| `CausalStructureSynthesis.v` | 5 | 11 | 8 |
| `CharPolyEigenvalue3.v` | 25 | 4 | 5 |
| `ChiralAnomalyUniqueness.v` | 6 | 25 | 16 |
| `ChiralityFromL2.v` | 6 | 20 | 17 |
| `CountingSideSynthesis.v` | 44 | 7 | 6 |
| `DecidableBoundary.v` | 58 | 6 | 5 |
| `DecidableBoundaryQ.v` | 50 | 8 | 9 |
| `DepthFixpoint.v` | 5 | 15 | 16 |
| `DerivedVsNumerological.v` | 41 | 8 | 7 |
| `DiffeoIsRelabeling.v` | 23 | 12 | 7 |
| `DiracFromSpin.v` | 5 | 12 | 10 |
| `DiracOnLattice.v` | 5 | 10 | 9 |
| `DiscriminantCompleteEigenvalue.v` | 33 | 9 | 8 |
| `DistinctionProcess.v` | 6 | 25 | 17 |
| `DynamicBoundaryDecidable.v` | 53 | 9 | 11 |
| `DynamicBoundaryFrontier.v` | 57 | 9 | 11 |
| `ERRBijections.v` | 5 | 15 | 14 |
| `ERREmergenceMeasure.v` | 41 | 9 | 8 |
| `ERREmergenceMeasure.v` | 164 | 9 | 8 |
| `ERRProcess.v` | 5 | 15 | 12 |
| `EinsteinRuleElementCoupling.v` | 25 | 7 | 4 |
| `EnergyAsActualizationRate.v` | 45 | 6 | 5 |
| `EnergyFromContent.v` | 4 | 25 | 20 |
| `EnergySynthesis.v` | 4 | 15 | 11 |
| `EulerProcessRoleLimit.v` | 37 | 9 | 10 |
| `FeigenbaumERR.v` | 3 | 25 | 24 |
| `GammaUnification.v` | 5 | 12 | 10 |
| `GeneralEigenvalueIntegral.v` | 31 | 5 | 6 |
| `GenerationsFromL4.v` | 6 | 20 | 12 |
| `GenerationsSynthesis.v` | 6 | 10 | 7 |
| `GravityRuleUniversality.v` | 33 | 11 | 9 |
| `GravitySymSquareGauge.v` | 31 | 12 | 11 |
| `H1ConstructivityComputable.v` | 24 | 12 | 10 |
| `H1CubicConstructivity.v` | 28 | 14 | 13 |
| `H1GeneralDegreeConstructivity.v` | 26 | 13 | 15 |
| `H1RationalDegreeUniform.v` | 33 | 12 | 14 |
| `HeliumStructure.v` | 3 | 22 | 23 |
| `HydrogenStructure.v` | 3 | 22 | 24 |
| `HydrogenThreeFormulas.v` | 3 | 18 | 15 |
| `L2DiracSynthesis.v` | 5 | 11 | 9 |
| `L5CausalOrder.v` | 5 | 12 | 10 |
| `L5_Conservation.v` | 4 | 25 | 24 |
| `LambdaLevelInversionError.v` | 50 | 9 | 10 |
| `LambdaPrediction.v` | 6 | 20 | 11 |
| `LambdaRunningVacuumBound.v` | 52 | 9 | 8 |
| `LambdaStageBridge.v` | 45 | 9 | 8 |
| `LatticeDecimationRG.v` | 48 | 9 | 8 |
| `LithiumStructure.v` | 3 | 25 | 27 |
| `LogicalAtom.v` | 6 | 15 | 13 |
| `MandelbrotERR.v` | 3 | 28 | 35 |
| `MatterAsymmetry.v` | 6 | 15 | 10 |
| `MeasurementSynthesis.v` | 6 | 15 | 8 |
| `NSBoundDescent.v` | 50 | 6 | 7 |
| `NestedHierarchyConservation.v` | 41 | 11 | 10 |
| `NumericalPredictions.v` | 3 | 21 | 25 |
| `ObserverCompressor.v` | 5 | 15 | 13 |
| `ObserverFoundation.v` | 6 | 20 | 14 |
| `ObserverSynthesis.v` | 6 | 10 | 8 |
| `PhotonThreeFormulas.v` | 3 | 22 | 15 |
| `PhysicalProcess.v` | 5 | 18 | 14 |
| `PhysicsERR.v` | 5 | 15 | 9 |
| `PiAngleRoleLimit.v` | 34 | 10 | 12 |
| `PiAngleScaleInvariant.v` | 32 | 9 | 8 |
| `PlanckBridge.v` | 3 | 12 | 10 |
| `ProcessP4Synthesis.v` | 5 | 10 | 9 |
| `QuantumGravityCategoryError.v` | 28 | 13 | 12 |
| `QubitThreeFormulas.v` | 3 | 28 | 32 |
| `RationalRootEigenvalue.v` | 30 | 6 | 5 |
| `RecordingIsBedrock.v` | 51 | 5 | 4 |
| `RicciContraction.v` | 26 | 8 | 9 |
| `SinThetaWDerivationStatus.v` | 46 | 9 | 8 |
| `StatusFromERR.v` | 5 | 12 | 11 |
| `TeleportationCarrierSwap.v` | 36 | 12 | 8 |
| `ThetaFromL2L3.v` | 8 | 15 | 13 |
| `ThreeFormulasBridge.v` | 3 | 15 | 33 |
| `TimeFromObservation.v` | 6 | 15 | 12 |
| `UniversalDiagonal.v` | 55 | 8 | 9 |
| `UniversalInterLevelCalculus.v` | 58 | 9 | 8 |
| `VacuumIsAntigravity.v` | 28 | 12 | 10 |
| `VacuumNecessity.v` | 6 | 20 | 15 |
| `VolumeDimension.v` | 49 | 9 | 10 |

Те же правки строка в строку («−» — было, «+» — стало):

```text
AcousticChainThreeFormulas.v:3
-     STATUS: 25 Qed, 0 Admitted, 0 new axioms
+     STATUS: 17 Qed, 0 Admitted, 0 new axioms
AnharmonicSHO.v:3
-     STATUS: 18 Qed, 0 Admitted, 0 new axioms
+     STATUS: 12 Qed, 0 Admitted, 0 new axioms
AntigravityCondition.v:31
-     STATUS: 11 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only)
+     STATUS: 12 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only)
AperyConstantERR.v:3
-     STATUS: 18 Qed, 0 Admitted, 0 new axioms
+     STATUS: 19 Qed, 0 Admitted, 0 new axioms
ArrowFromDistinction.v:6
-     STATUS: 20 Qed, 0 Admitted, 0 new axioms
+     STATUS: 16 Qed, 0 Admitted, 0 new axioms
AsymptoticFreedomBound.v:6
-     STATUS: 20 Qed, 0 Admitted, 0 new axioms
+     STATUS: 17 Qed, 0 Admitted, 0 new axioms
BackgroundIndependence.v:22
-     STATUS: 9 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only)
+     STATUS: 6 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only)
BaryonFromFoundation.v:6
-     STATUS: 25 Qed, 0 Admitted, 0 new axioms
+     STATUS: 14 Qed, 0 Admitted, 0 new axioms
BianchiFromBoundary.v:31
-     STATUS: 5 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only)
+     STATUS: 4 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only)
CarbonStructure.v:3
-     STATUS: 27 Qed, 0 Admitted, 0 new axioms
+     STATUS: 31 Qed, 0 Admitted, 0 new axioms
CascadeBoundary.v:37
-    STATUS: 8 Qed, 0 Admitted, 0 axioms
+    STATUS: 9 Qed, 0 Admitted, 0 axioms
CausalSignature.v:5
-     STATUS:   12 Qed, 0 Admitted, 0 new axioms
+     STATUS:   10 Qed, 0 Admitted, 0 new axioms
CausalStructureSynthesis.v:5
-     STATUS:   11 Qed, 0 Admitted, 0 new axioms
+     STATUS:    8 Qed, 0 Admitted, 0 new axioms
CharPolyEigenvalue3.v:25
-     STATUS: 4 Qed, 0 Admitted, 0 axioms  (builds on foundation.MonicRationalRoot)
+     STATUS: 5 Qed, 0 Admitted, 0 axioms  (builds on foundation.MonicRationalRoot)
ChiralAnomalyUniqueness.v:6
-     STATUS: 25 Qed, 0 Admitted, 0 new axioms
+     STATUS: 16 Qed, 0 Admitted, 0 new axioms
ChiralityFromL2.v:6
-     STATUS: 20 Qed, 0 Admitted, 0 new axioms
+     STATUS: 17 Qed, 0 Admitted, 0 new axioms
CountingSideSynthesis.v:44
-     STATUS: 7 Qed, 0 Admitted, 0 axioms
+     STATUS: 6 Qed, 0 Admitted, 0 axioms
DecidableBoundary.v:58
-    STATUS: 6 Qed, 0 Admitted, 0 axioms
+    STATUS: 5 Qed, 0 Admitted, 0 axioms
DecidableBoundaryQ.v:50
-    STATUS: 8 Qed, 0 Admitted, 0 axioms
+    STATUS: 9 Qed, 0 Admitted, 0 axioms
DepthFixpoint.v:5
-     STATUS:   15 Qed, 0 Admitted, 0 new axioms
+     STATUS:   16 Qed, 0 Admitted, 0 new axioms
DerivedVsNumerological.v:41
-     STATUS: 8 Qed, 0 Admitted, 0 axioms  (self-contained: QArith / Lqa / Lia / List)
+     STATUS: 7 Qed, 0 Admitted, 0 axioms  (self-contained: QArith / Lqa / Lia / List)
DiffeoIsRelabeling.v:23
-     STATUS: 12 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only)
+     STATUS: 7 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only)
DiracFromSpin.v:5
-     STATUS:   12 Qed, 0 Admitted, 0 new axioms
+     STATUS:   10 Qed, 0 Admitted, 0 new axioms
DiracOnLattice.v:5
-     STATUS:   10 Qed, 0 Admitted, 0 new axioms
+     STATUS:    9 Qed, 0 Admitted, 0 new axioms
DiscriminantCompleteEigenvalue.v:33
-     STATUS: 9 Qed, 0 Admitted, 0 axioms  (builds on foundation.H1ConstructivityDecidable)
+     STATUS: 8 Qed, 0 Admitted, 0 axioms  (builds on foundation.H1ConstructivityDecidable)
DistinctionProcess.v:6
-     STATUS: 25 Qed, 0 Admitted, 0 new axioms
+     STATUS: 17 Qed, 0 Admitted, 0 new axioms
DynamicBoundaryDecidable.v:53
-    STATUS: 9 Qed, 0 Admitted, 0 axioms
+    STATUS: 11 Qed, 0 Admitted, 0 axioms
DynamicBoundaryFrontier.v:57
-    STATUS: 9 Qed, 0 Admitted, 0 axioms
+    STATUS: 11 Qed, 0 Admitted, 0 axioms
ERRBijections.v:5
-     STATUS:   15 Qed, 0 Admitted, 0 new axioms
+     STATUS:   14 Qed, 0 Admitted, 0 new axioms
ERREmergenceMeasure.v:41
-     STATUS: 9 Qed, 0 Admitted, 0 axioms
+     STATUS: 8 Qed, 0 Admitted, 0 axioms
ERREmergenceMeasure.v:164
- (*  9 Qed, 0 Admitted, 0 axioms.                                             *)
+ (*  8 Qed, 0 Admitted, 0 axioms.                                             *)
ERRProcess.v:5
-     STATUS:   15 Qed, 0 Admitted, 0 new axioms
+     STATUS:   12 Qed, 0 Admitted, 0 new axioms
EinsteinRuleElementCoupling.v:25
-     STATUS: 7 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only)
+     STATUS: 4 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only)
EnergyAsActualizationRate.v:45
-     STATUS: 6 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only)
+     STATUS: 5 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only)
EnergyFromContent.v:4
- (* STATUS: 25 Qed, 0 Admitted, 0 axioms *)
+ (* STATUS: 20 Qed, 0 Admitted, 0 axioms *)
EnergySynthesis.v:4
- (* STATUS: 15 Qed, 0 Admitted, 0 axioms *)
+ (* STATUS: 11 Qed, 0 Admitted, 0 axioms *)
EulerProcessRoleLimit.v:37
-     STATUS: 9 Qed, 0 Admitted, 0 axioms  (self-contained: QArith / Lqa / Lia / ZArith / Factorial)
+     STATUS: 10 Qed, 0 Admitted, 0 axioms  (self-contained: QArith / Lqa / Lia / ZArith / Factorial)
FeigenbaumERR.v:3
-     STATUS: 25 Qed, 0 Admitted, 0 new axioms
+     STATUS: 24 Qed, 0 Admitted, 0 new axioms
GammaUnification.v:5
-     STATUS:   12 Qed, 0 Admitted, 0 new axioms
+     STATUS:   10 Qed, 0 Admitted, 0 new axioms
GeneralEigenvalueIntegral.v:31
-     STATUS: 5 Qed, 0 Admitted, 0 axioms  (builds on algebra.RationalRootTest + foundation.MonicRationalRoot)
+     STATUS: 6 Qed, 0 Admitted, 0 axioms  (builds on algebra.RationalRootTest + foundation.MonicRationalRoot)
GenerationsFromL4.v:6
-     STATUS: 20 Qed, 0 Admitted, 0 new axioms
+     STATUS: 12 Qed, 0 Admitted, 0 new axioms
GenerationsSynthesis.v:6
-     STATUS: 10 Qed, 0 Admitted, 0 new axioms
+     STATUS: 7 Qed, 0 Admitted, 0 new axioms
GravityRuleUniversality.v:33
-     STATUS: 11 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only)
+     STATUS: 9 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only)
GravitySymSquareGauge.v:31
-     STATUS: 12 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only)
+     STATUS: 11 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only)
H1ConstructivityComputable.v:24
-     STATUS: 12 Qed, 0 Admitted, 0 axioms
+     STATUS: 10 Qed, 0 Admitted, 0 axioms
H1CubicConstructivity.v:28
-     STATUS: 14 Qed, 0 Admitted, 0 axioms  (builds on stdlib.GeneralCbrt)
+     STATUS: 13 Qed, 0 Admitted, 0 axioms  (builds on stdlib.GeneralCbrt)
H1GeneralDegreeConstructivity.v:26
-     STATUS: 13 Qed, 0 Admitted, 0 axioms  (builds on stdlib.GeneralRoot)
+     STATUS: 15 Qed, 0 Admitted, 0 axioms  (builds on stdlib.GeneralRoot)
H1RationalDegreeUniform.v:33
-     STATUS: 12 Qed, 0 Admitted, 0 axioms  (builds on stdlib.GeneralRoot + foundation.H1GeneralDegreeConstructivity)
+     STATUS: 14 Qed, 0 Admitted, 0 axioms  (builds on stdlib.GeneralRoot + foundation.H1GeneralDegreeConstructivity)
HeliumStructure.v:3
-     STATUS: 22 Qed, 0 Admitted, 0 new axioms
+     STATUS: 23 Qed, 0 Admitted, 0 new axioms
HydrogenStructure.v:3
-     STATUS: 22 Qed, 0 Admitted, 0 new axioms
+     STATUS: 24 Qed, 0 Admitted, 0 new axioms
HydrogenThreeFormulas.v:3
-     STATUS: 18 Qed, 0 Admitted, 0 new axioms
+     STATUS: 15 Qed, 0 Admitted, 0 new axioms
L2DiracSynthesis.v:5
-     STATUS:   11 Qed, 0 Admitted, 0 new axioms
+     STATUS:    9 Qed, 0 Admitted, 0 new axioms
L5CausalOrder.v:5
-     STATUS:   12 Qed, 0 Admitted, 0 new axioms
+     STATUS:   10 Qed, 0 Admitted, 0 new axioms
L5_Conservation.v:4
- (* STATUS: 25 Qed, 0 Admitted, 0 axioms *)
+ (* STATUS: 24 Qed, 0 Admitted, 0 axioms *)
LambdaLevelInversionError.v:50
-     STATUS: 9 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only)
+     STATUS: 10 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only)
LambdaPrediction.v:6
-     STATUS: 20 Qed, 0 Admitted, 0 new axioms
+     STATUS: 11 Qed, 0 Admitted, 0 new axioms
LambdaRunningVacuumBound.v:52
-     STATUS: 9 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only)
+     STATUS: 8 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only)
LambdaStageBridge.v:45
-     STATUS: 9 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only)
+     STATUS: 8 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only)
LatticeDecimationRG.v:48
-    STATUS: 9 Qed, 0 Admitted, 0 axioms
+    STATUS: 8 Qed, 0 Admitted, 0 axioms
LithiumStructure.v:3
-     STATUS: 25 Qed, 0 Admitted, 0 new axioms
+     STATUS: 27 Qed, 0 Admitted, 0 new axioms
LogicalAtom.v:6
-     STATUS: 15 Qed, 0 Admitted, 0 new axioms
+     STATUS: 13 Qed, 0 Admitted, 0 new axioms
MandelbrotERR.v:3
-     STATUS: 28 Qed, 0 Admitted, 0 new axioms
+     STATUS: 35 Qed, 0 Admitted, 0 new axioms
MatterAsymmetry.v:6
-     STATUS: 15 Qed, 0 Admitted, 0 new axioms
+     STATUS: 10 Qed, 0 Admitted, 0 new axioms
MeasurementSynthesis.v:6
-     STATUS: 15 Qed, 0 Admitted, 0 new axioms
+     STATUS: 8 Qed, 0 Admitted, 0 new axioms
NSBoundDescent.v:50
-     STATUS: 6 Qed, 0 Admitted, 0 axioms
+     STATUS: 7 Qed, 0 Admitted, 0 axioms
NestedHierarchyConservation.v:41
-    STATUS: 11 Qed, 0 Admitted, 0 axioms
+    STATUS: 10 Qed, 0 Admitted, 0 axioms
NumericalPredictions.v:3
-     STATUS: 21 Qed, 0 Admitted, 0 new axioms
+     STATUS: 25 Qed, 0 Admitted, 0 new axioms
ObserverCompressor.v:5
-     STATUS:   15 Qed, 0 Admitted, 0 new axioms
+     STATUS:   13 Qed, 0 Admitted, 0 new axioms
ObserverFoundation.v:6
-     STATUS: 20 Qed, 0 Admitted, 0 new axioms
+     STATUS: 14 Qed, 0 Admitted, 0 new axioms
ObserverSynthesis.v:6
-     STATUS: 10 Qed, 0 Admitted, 0 new axioms
+     STATUS: 8 Qed, 0 Admitted, 0 new axioms
PhotonThreeFormulas.v:3
-     STATUS: 22 Qed, 0 Admitted, 0 new axioms
+     STATUS: 15 Qed, 0 Admitted, 0 new axioms
PhysicalProcess.v:5
-     STATUS:   18 Qed, 0 Admitted, 0 new axioms
+     STATUS:   14 Qed, 0 Admitted, 0 new axioms
PhysicsERR.v:5
-     STATUS:   15 Qed, 0 Admitted, 0 new axioms
+     STATUS:    9 Qed, 0 Admitted, 0 new axioms
PiAngleRoleLimit.v:34
-     STATUS: 10 Qed, 0 Admitted, 0 axioms  (self-contained: ZArith / Znumtheory / Lia; 3-4-5 machinery generalised)
+     STATUS: 12 Qed, 0 Admitted, 0 axioms  (self-contained: ZArith / Znumtheory / Lia; 3-4-5 machinery generalised)
PiAngleScaleInvariant.v:32
-     STATUS: 9 Qed, 0 Admitted, 0 axioms  (builds on foundation.PiAngleRoleLimit + algebra.RationalRootTest)
+     STATUS: 8 Qed, 0 Admitted, 0 axioms  (builds on foundation.PiAngleRoleLimit + algebra.RationalRootTest)
PlanckBridge.v:3
-     STATUS: 12 Qed, 0 Admitted, 0 new axioms
+     STATUS: 10 Qed, 0 Admitted, 0 new axioms
ProcessP4Synthesis.v:5
-     STATUS:   10 Qed, 0 Admitted, 0 new axioms
+     STATUS:    9 Qed, 0 Admitted, 0 new axioms
QuantumGravityCategoryError.v:28
-     STATUS: 13 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only)
+     STATUS: 12 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only)
QubitThreeFormulas.v:3
-     STATUS: 28 Qed, 0 Admitted, 0 new axioms
+     STATUS: 32 Qed, 0 Admitted, 0 new axioms
RationalRootEigenvalue.v:30
-     STATUS: 6 Qed, 0 Admitted, 0 axioms  (builds on algebra.RationalRootTest)
+     STATUS: 5 Qed, 0 Admitted, 0 axioms  (builds on algebra.RationalRootTest)
RecordingIsBedrock.v:51
-     STATUS: 5 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only)
+     STATUS: 4 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only)
RicciContraction.v:26
-     STATUS: 8 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only)
+     STATUS: 9 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only)
SinThetaWDerivationStatus.v:46
-     STATUS: 9 Qed, 0 Admitted, 0 axioms  (builds on foundation.ThetaFromL2L3 + foundation.WeinbergAngleDerivation)
+     STATUS: 8 Qed, 0 Admitted, 0 axioms  (builds on foundation.ThetaFromL2L3 + foundation.WeinbergAngleDerivation)
StatusFromERR.v:5
-     STATUS:   12 Qed, 0 Admitted, 0 new axioms
+     STATUS:   11 Qed, 0 Admitted, 0 new axioms
TeleportationCarrierSwap.v:36
-     STATUS: 12 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only)
+     STATUS: 8 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only)
ThetaFromL2L3.v:8
-     STATUS:   15 Qed, 0 Admitted, 0 new axioms
+     STATUS:   13 Qed, 0 Admitted, 0 new axioms
ThreeFormulasBridge.v:3
-     STATUS: 15 Qed, 0 Admitted, 0 new axioms
+     STATUS: 33 Qed, 0 Admitted, 0 new axioms
TimeFromObservation.v:6
-     STATUS: 15 Qed, 0 Admitted, 0 new axioms
+     STATUS: 12 Qed, 0 Admitted, 0 new axioms
UniversalDiagonal.v:55
-    STATUS: 8 Qed, 0 Admitted, 0 axioms
+    STATUS: 9 Qed, 0 Admitted, 0 axioms
UniversalInterLevelCalculus.v:58
-    STATUS: 9 Qed, 0 Admitted, 0 axioms
+    STATUS: 8 Qed, 0 Admitted, 0 axioms
VacuumIsAntigravity.v:28
-     STATUS: 12 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only; cc_process replicated)
+     STATUS: 10 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only; cc_process replicated)
VacuumNecessity.v:6
-     STATUS: 20 Qed, 0 Admitted, 0 new axioms
+     STATUS: 15 Qed, 0 Admitted, 0 new axioms
VolumeDimension.v:49
-     STATUS: 9 Qed, 0 Admitted, 0 axioms
+     STATUS: 10 Qed, 0 Admitted, 0 axioms
```

## Вопрос 186. Счётчик теорем в последней строке — 16 файлов

Счётчик — определение-число, которое называет, сколько в файле теорем. Он ничего не доказывает и нигде не используется. В прежних шагах аудита такие счётчики приводились к файлу (`distinction_theorem_count` 22 → 20, `asymmetric_distinction_theorem_count` 25 → 18, `err_distinction_theorem_count` 22 → 21 и другие).

**Вариант А (мой совет).** Поставить действительное число — как в прежних шагах.

**Вариант Б.** Оставить как есть.

| Файл | Строка | Счётчик | Было | Стало |
|---|---|---|---|---|
| `ArrowFromDistinction.v` | 202 | `arrow_theorem_count` | 20 | 16 |
| `AsymptoticFreedomBound.v` | 171 | `af_theorem_count` | 20 | 17 |
| `BaryonFromFoundation.v` | 190 | `baryon_theorem_count` | 25 | 14 |
| `ChiralAnomalyUniqueness.v` | 274 | `chiral_anomaly_theorem_count` | 25 | 16 |
| `ChiralityFromL2.v` | 285 | `chirality_theorem_count` | 20 | 17 |
| `DepthThreeNecessity.v` | 217 | `depth_three_necessity_count` | 20 | 16 |
| `DistinctionProcess.v` | 214 | `distinction_process_theorem_count` | 25 | 17 |
| `DistinctionRepetition.v` | 312 | `distinction_repetition_count` | 30 | 21 |
| `GenerationsFromL4.v` | 187 | `generations_theorem_count` | 20 | 12 |
| `GenerationsSynthesis.v` | 124 | `generations_synthesis_theorem_count` | 10 | 7 |
| `LambdaPrediction.v` | 182 | `lambda_prediction_theorem_count` | 20 | 11 |
| `MatterAsymmetry.v` | 165 | `matter_asymmetry_theorem_count` | 15 | 10 |
| `MeasurementSynthesis.v` | 148 | `measurement_synthesis_theorem_count` | 15 | 8 |
| `PrimalityOfOne.v` | 223 | `primality_theorem_count` | 20 | 19 |
| `SMConsistency.v` | 295 | `sm_uniqueness_theorem_count` | 18 | 10 |
| `VacuumNecessity.v` | 203 | `vacuum_necessity_theorem_count` | 20 | 15 |

Пример (остальные пятнадцать — тем же образом):

Было (`ArrowFromDistinction.v`, строка 202):

```coq
Definition arrow_theorem_count := 20%nat.
```

Стало:

```coq
Definition arrow_theorem_count := 16%nat.
```

## Вопрос 187. Строки `STATUS` нет — 15 файлов

У шести файлов строка ставится на месте прежней (номера строк не меняются); у девяти — одной новой строкой в конце шапки (строки ниже сдвигаются на одну; записи ведомости тома по этим файлам я пересверю).

**Вариант А (мой совет).** Поставить строку `STATUS` — как ниже.

**Вариант Б.** Оставить шапки без строки `STATUS`.

**На месте — шесть файлов.**

Было (`CombinatorialGrowth.v`, строка 4):

```coq
(* All Qed, no Admitted. Standalone. *)
```

Стало:

```coq
(* STATUS: 13 Qed, 0 Admitted, 0 axioms. Standalone. *)
```

Было (`ConnectionClosesGap.v`, строка 10):

```coq
*)
```

Стало:

```coq
    STATUS:   27 Qed, 0 Admitted, 0 axioms *)
```

Было (`CreationSynthesis.v`, строка 4):

```coq
(* All Qed, no Admitted. Standalone. *)
```

Стало:

```coq
(* STATUS: 9 Qed, 0 Admitted, 0 axioms. Standalone. *)
```

Было (`DiagonalUnification.v`, строка 58):

```coq
(*  CONTENT: 0 Admitted, 0 axioms.                                          *)
```

Стало:

```coq
(*  STATUS: 6 Qed, 0 Admitted, 0 axioms.                                    *)
```

Было (`TwoMechanisms.v`, строка 4):

```coq
(* All Qed, no Admitted. Standalone. *)
```

Стало:

```coq
(* STATUS: 18 Qed, 0 Admitted, 0 axioms. Standalone. *)
```

Было (`VoidInexhaustible.v`, строка 4):

```coq
(* All Qed, no Admitted. Standalone. *)
```

Стало:

```coq
(* STATUS: 13 Qed, 0 Admitted, 0 axioms. Standalone. *)
```

**Новой строкой — девять файлов.** Показаны строка перед новой, новая строка (со знаком «+») и строка после неё.

`Binarity.v`, после строки 4:

```text
  (* R: Thesis: binary = derived from distinction. Here: Side is declared with two constructors. *)
+ (* STATUS: 20 Qed, 0 Admitted, 0 axioms *)
  
```

`BinarityRelativitySynthesis.v`, после строки 4:

```text
  (* R: Shannon bit = 1 distinction. Landauer = cost of L5 violation. *)
+ (* STATUS: 9 Qed, 0 Admitted, 0 axioms *)
  
```

`CausalCone.v`, после строки 4:

```text
  (* R: Boundary = lightlike. Inside = timelike. Outside = spacelike. *)
+ (* STATUS: 9 Qed, 0 Admitted, 0 axioms *)
  
```

`EntropyExact.v`, после строки 4:

```text
  (* R: S = k |D| ln(2) — exact, model-independent *)
+ (* STATUS: 14 Qed, 0 Admitted, 0 axioms *)
  
```

`L1_DoublyStochastic.v`, после строки 7:

```text
  (*         Rules = stationary condition pi*T = pi.                           *)
+ (*  STATUS: 22 Qed, 0 Admitted, 0 axioms                                     *)
  (* ========================================================================= *)
```

`L5_Arrow.v`, после строки 3:

```text
  (* Standalone — only Stdlib imports *)
+ (* STATUS: 14 Qed, 0 Admitted, 0 axioms *)
  
```

`L5_CoreSynthesis.v`, после строки 3:

```text
  (* Standalone — only Stdlib imports *)
+ (* STATUS: 15 Qed, 0 Admitted, 0 axioms *)
  
```

`L5_Preservation.v`, после строки 3:

```text
  (* Standalone — only Stdlib imports *)
+ (* STATUS: 29 Qed, 0 Admitted, 0 axioms *)
  (* NOTE: L5-PRESERVATION (D(K)⊆D(K+1)) is a premise of the theorems of this file.
```

`RelativityFoundation.v`, после строки 4:

```text
  (* R: Minkowski metric derived from L5 + observer structure *)
+ (* STATUS: 14 Qed, 0 Admitted, 0 axioms *)
  
```

## Вопрос 188. Счёт `Qed` в карточках базы — 154 карточки слоя

Меняется одно поле `qed` карточки; слова карточек, оценки и заметки не трогаются. После правки общий счёт `INDEX.md` станет 32051 (сейчас 31047).

**Вариант А (мой совет).** Привести поле `qed` у 154 карточек слоя `foundation` — по таблице ниже.

**Вариант Б.** Привести поле во всей базе: ещё 71 карточка в других кластерах (в шести из них поля нет вовсе); общий счёт `INDEX.md` станет 32302. Это выходит за слой аудита, поэтому стоит отдельным вариантом.

**Вариант В.** Базу не трогать.

| Файл | Было | Стало | Файл | Было | Стало |
|---|---|---|---|---|---|
| `AcousticChainThreeFormulas.v` | 8 | 17 | `AnomalyChargeQuantization.v` | 3 | 12 |
| `AntigravityCondition.v` | 1 | 12 | `AperyConstantERR.v` | 2 | 19 |
| `ApplicationsAudit.v` | 1 | 8 | `ArrowFromDistinction.v` | 6 | 16 |
| `ArrowGroundingDescent.v` | 1 | 7 | `AsymptoticFreedomBound.v` | 6 | 17 |
| `BackgroundIndependence.v` | 2 | 6 | `BaryogenesisBoundary.v` | 1 | 8 |
| `BaryogenesisBoundaryConvergence.v` | 1 | 8 | `BaryogenesisTransport.v` | 3 | 11 |
| `BaryonFromFoundation.v` | 8 | 14 | `BianchiFromBoundary.v` | 1 | 4 |
| `BinarityRelativitySynthesis.v` | 1 | 9 | `BitString.v` | 2 | 7 |
| `BlockCayleyUnistochastic.v` | 20 | 22 | `BMinusLNeutrino.v` | 2 | 10 |
| `BornRuleDescent.v` | 1 | 7 | `BornRuleFromProcess.v` | 6 | 12 |
| `CarbonStructure.v` | 10 | 31 | `CascadeBoundary.v` | 6 | 9 |
| `CasimirBernoulli.v` | 1 | 6 | `CausalCone.v` | 2 | 9 |
| `CausalOrderGeometry.v` | 3 | 10 | `CausalSignature.v` | 4 | 10 |
| `CausalStructureSynthesis.v` | 4 | 8 | `ChargeLatticeTheory.v` | 3 | 15 |
| `CharPolyEigenvalue3.v` | 3 | 5 | `ChiralAnomalyUniqueness.v` | 10 | 16 |
| `ChiralityFromL2.v` | 10 | 17 | `CombinatorialGrowth.v` | 0 | 13 |
| `ConnectionClosesGap.v` | 8 | 27 | `ContinuumLimitIsReal.v` | 7 | 9 |
| `ContinuumLimitProcess.v` | 6 | 9 | `ContinuumLimitRoleLimit.v` | 7 | 17 |
| `CountingSideSynthesis.v` | 1 | 6 | `CouplingElementForcing.v` | 2 | 8 |
| `CouplingFromERR.v` | 6 | 12 | `CPMagnitudeDescent.v` | 1 | 6 |
| `CreationSynthesis.v` | 1 | 9 | `CubicCouplingSpectrum.v` | 2 | 9 |
| `DecidableBoundary.v` | 2 | 5 | `DecidableBoundaryQ.v` | 7 | 9 |
| `DegreeTwoSpecial.v` | 1 | 7 | `DemarcationClosure.v` | 1 | 11 |
| `DepartureDescent.v` | 3 | 6 | `DepartureWallDescent.v` | 1 | 7 |
| `DepthFixpoint.v` | 3 | 16 | `DepthThreeNecessity.v` | 9 | 16 |
| `DerivedVsNumerological.v` | 4 | 7 | `DeterminantModB.v` | 9 | 10 |
| `DiffeoIsRelabeling.v` | 2 | 7 | `DimensionPositReduction.v` | 4 | 10 |
| `DimensionRoleLimit.v` | 2 | 6 | `DimensionThreeAxes.v` | 6 | 10 |
| `DimensionTwoAxes.v` | 2 | 14 | `DiracFromSpin.v` | 2 | 10 |
| `DiracOnLattice.v` | 4 | 9 | `DiscreteGeometrySynthesis.v` | 1 | 7 |
| `DiscriminantCompleteEigenvalue.v` | 6 | 8 | `DistinctionProcess.v` | 8 | 17 |
| `DistinctionRepetition.v` | 17 | 21 | `DOFCounting.v` | 1 | 12 |
| `DynamicBoundaryDecidable.v` | 7 | 11 | `DynamicBoundaryFrontier.v` | 4 | 11 |
| `DynamicBoundaryLPO.v` | 8 | 9 | `DynamizedGaugeHierarchy.v` | 1 | 9 |
| `EinsteinRuleElementCoupling.v` | 2 | 4 | `EnergyFromContent.v` | 2 | 20 |
| `EnergySynthesis.v` | 1 | 11 | `EntropyExact.v` | 0 | 14 |
| `EquipartitionBedrock.v` | 1 | 10 | `EquipartitionRule.v` | 2 | 9 |
| `ERRAutomorphism.v` | 2 | 12 | `ERRBijections.v` | 2 | 14 |
| `ERRCategory.v` | 1 | 13 | `ERRComputationBridge.v` | 2 | 9 |
| `ERRGaugeFunctorSynthesis.v` | 6 | 9 | `ERRProcess.v` | 2 | 12 |
| `ERRWilsonBridge.v` | 7 | 18 | `EtaFromLattice.v` | 3 | 13 |
| `EulerCharacteristic.v` | 1 | 7 | `EulerProcessRoleLimit.v` | 6 | 10 |
| `FeigenbaumERR.v` | 3 | 24 | `FoundationNamedFloor.v` | 3 | 7 |
| `FrameFreeFinitization.v` | 2 | 9 | `FrameworkConvergence.v` | 3 | 8 |
| `GammaUnification.v` | 2 | 10 | `GaugeFromDistinctionSynthesis.v` | 3 | 12 |
| `GaugeGroupMinimality.v` | 1 | 15 | `GaugeLevelSeparation.v` | 3 | 10 |
| `GaugePositReduction.v` | 4 | 10 | `GeneralEigenvalueIntegral.v` | 4 | 6 |
| `GeneralHermitianCayley.v` | 12 | 20 | `GenerationsFromL4.v` | 6 | 12 |
| `GenerationsPositReduction.v` | 4 | 10 | `GenerationsSynthesis.v` | 3 | 7 |
| `GraphUnitary.v` | 9 | 26 | `GravityFinitization.v` | 2 | 8 |
| `GravityH1Decision.v` | 7 | 12 | `GravityRuleUniversality.v` | 3 | 9 |
| `GravitySymSquareGauge.v` | 2 | 11 | `GRQFTDiscriminantBridge.v` | 6 | 27 |
| `GRQFTSynthesis.v` | 1 | 12 | `H1AlgebraicDecider.v` | 6 | 11 |
| `H1AlgebraicElement.v` | 9 | 10 | `H1ConstructivityComputable.v` | 3 | 10 |
| `H1CubicConstructivity.v` | 6 | 13 | `H1GeneralDegreeConstructivity.v` | 7 | 15 |
| `H1RationalDegreeUniform.v` | 8 | 14 | `HeliumBoundary.v` | 6 | 7 |
| `HeliumStructure.v` | 10 | 23 | `HierarchyLaplacian.v` | 2 | 6 |
| `HydrogenStructure.v` | 7 | 24 | `HydrogenThreeFormulas.v` | 1 | 15 |
| `InterLevelCalculus.v` | 3 | 5 | `JFactorDescent.v` | 1 | 6 |
| `KappaFrameworkChain.v` | 3 | 7 | `KappaPositReduction.v` | 1 | 8 |
| `L2DiracSynthesis.v` | 3 | 9 | `L5_Conservation.v` | 14 | 24 |
| `L5_CoreSynthesis.v` | 6 | 15 | `L5_NatFromHierarchy.v` | 2 | 15 |
| `L5_PhasesSynthesis.v` | 3 | 8 | `L5_RGConnection.v` | 6 | 15 |
| `L5_StructurePreservation.v` | 8 | 15 | `LambdaAntigravityComputation.v` | 1 | 12 |
| `LambdaPrediction.v` | 2 | 11 | `ThreeFifthsUnification.v` | 6 | 5 |
| `NormFormTowerBridge.v` | 6 | 5 | `LevelStructure.v` | 6 | 5 |
| `MetricDOFJustification.v` | 16 | 20 | `MinimalLengthNoPosit.v` | 6 | 5 |
| `NestedDistinction.v` | 17 | 18 | `Ordinal.v` | 20 | 24 |
| `P4_Eliminates_ATR.v` | 17 | 22 | `P4_Eliminates_Infinity.v` | 10 | 13 |
| `P4_Eliminates_Pi11.v` | 15 | 17 | `P4CompletedInfinity.v` | 9 | 10 |
| `P4ProhibitsAC.v` | 8 | 15 | `P4ProhibitsImpredicative.v` | 7 | 11 |
| `PrimalityOfOne.v` | 15 | 19 | `RationalRootEigenvalue.v` | 6 | 5 |
| `RiemannFromConnection.v` | 6 | 5 | `ScaleHierarchySynthesis.v` | 6 | 5 |
| `TransfiniteInduction.v` | 12 | 8 | `UniversalDiagonal.v` | 8 | 9 |
| `UniversalInterLevelCalculus.v` | 9 | 8 | `VacuumIsAntigravity.v` | 12 | 10 |
| `VolumeDimension.v` | 9 | 10 | `WeinbergAngleDerivation.v` | 21 | 23 |
| `FiniteGameDeterminacy.v` | 2 | 9 | `WqoProcessDecidable.v` | 4 | 5 |

Попутно: у файла `ReasoningConstitution.v` (71 `Qed`, линия И) карточки в базе нет — передам чату линии, сам не завожу.

## Вопрос 189. Счёт `Qed` в своде `HIGHLIGHTS.md`

В своде у имён файлов слоя 33 мест, где число расходится с файлом (список ниже). Кроме них там есть короткие формы — «`Файл.v` (8)» — и суммы вида «4 файла, 40 Qed», которые сложены из тех же чисел. Чтобы привести всё разом и ничего не пропустить, нужна своя полная таблица «было — стало» по своду.

**Вариант А (мой совет).** Отдельный шаг 34: готовлю полную таблицу по своду (числа у имён файлов, короткие формы, суммы) и приношу её вопросом. Слова карточек и оценки не трогаются.

**Вариант Б.** Свод не трогать.

| Карточка | Строка свода | Файл | В своде | В файле |
|---|---|---|---|---|
| H27 | 1373 | `VolumeDimension.v` | 9 | 10 |
| H31 | 1474 | `HeavyWallAudit.v` | 7 | 9 |
| H32 | 1532 | `GravitySymSquareGauge.v` | 12 | 11 |
| H33 | 1550 | `GravityRuleUniversality.v` | 11 | 9 |
| H33 | 1554 | `QuantumGravityCategoryError.v` | 13 | 12 |
| H33 | 1557 | `DiffeoIsRelabeling.v` | 12 | 7 |
| H33 | 1559 | `BackgroundIndependence.v` | 9 | 6 |
| H34 | 1580 | `EinsteinRuleElementCoupling.v` | 7 | 4 |
| H34 | 1585 | `BianchiFromBoundary.v` | 5 | 4 |
| H34 | 1587 | `RicciContraction.v` | 8 | 9 |
| H35 | 1615 | `TeleportationCarrierSwap.v` | 12 | 8 |
| H37 | 1688 | `H1ConstructivityComputable.v` | 12 | 10 |
| H37 | 1690 | `H1CubicConstructivity.v` | 14 | 13 |
| H37 | 1693 | `H1GeneralDegreeConstructivity.v` | 13 | 15 |
| H38 | 1733 | `DiscriminantCompleteEigenvalue.v` | 9 | 8 |
| H38 | 1737 | `RationalRootEigenvalue.v` | 6 | 5 |
| H38 | 1740 | `CharPolyEigenvalue3.v` | 4 | 5 |
| H38 | 1740 | `GeneralEigenvalueIntegral.v` | 5 | 6 |
| H39 | 1793 | `DerivedVsNumerological.v` | 8 | 7 |
| H39 | 1804 | `SinThetaWDerivationStatus.v` | 9 | 8 |
| H41 | 1939 | `H1AlgebraicElement.v` | 11 | 10 |
| H41 | 1939 | `H1AlgebraicDecider.v` | 9 | 11 |
| H42 | 1974 | `EulerProcessRoleLimit.v` | 9 | 10 |
| H43 | 2006 | `LiouvilleBeyondAlgebraic.v` | 10 | 11 |
| H44 | 2039 | `PiAngleRoleLimit.v` | 10 | 12 |
| H46 | 2091 | `PiAngleScaleInvariant.v` | 9 | 8 |
| H69 | 2947 | `DynamicBoundaryDecidable.v` | 9 | 11 |
| H69 | 2948 | `DynamicBoundaryFrontier.v` | 9 | 11 |
| H72 | 3050 | `LambdaStageBridge.v` | 9 | 8 |
| H72 | 3052 | `LambdaRunningVacuumBound.v` | 9 | 8 |
| H72 | 3054 | `LambdaLevelInversionError.v` | 9 | 10 |
| H87 | 3544 | `KnowledgeEgoZone.v` | 21 | 24 |
| H87 | 3546 | `KnowledgeEgoZone.v` | 21 | 24 |

## Что будет сделано при внесении

- файлы переносятся из собранных черновиков (`_fnd/scratch/s33/a`) дословно, после сверки каждого файла хранилища с «было»;
- проба `fnd-text.cjs` получает поправку: шапкой считается весь ведущий ряд комментариев (тогда списки «не совпадает» и «числа нет» становятся пустыми);
- сборка вне дерева, таблица `Print Assumptions` по затронутым файлам, проба слоя, страж тома; записи ведомости тома по двенадцати затронутым файлам (11 глав) пересверяются;
- проверка счёта в шапках входит в порядок каждого следующего шага аудита;
- страница «Формализация» и её счётчики, английские страницы, LaTeX, `CLAUDE.md` — не затрагиваются.

