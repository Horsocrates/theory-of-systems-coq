# Группа E — «Порядок I: L5, уровни, стрела» (второе чтение)

13 файлов папки `src/foundation`, каждый прочитан целиком (шапка, определения, каждое утверждение и доказательство).
Все утверждения группы закрыты без аксиом (по файлу фактов). Где довод лежит в импортированном файле
(CausalSignature.v, VacuumNecessity.v, AsymmetricDistinction.v, LevelNatIso.v, UniversePolymorphism.v,
MetaPairStrength.v, TransfiniteInductionLevel.v, ядро), нужное место открыто и сверено.
Цитаты из чужих файлов даны в «ёлочках», цитаты из файла раздела — в обратных кавычках.

## L5_Conservation.v
Что файл доказывает на деле: если семейство списков монотонно по включению (посылка `L5_pres D`), то число,
вошедшее в список на ступени K0, есть во всех следующих списках (`L5_conservation`, `L5_pres_multi`). Для двух
вписанных цепочек (`D_charge`, `D_momentum`) монотонность проверена и теорема применена; для `D_energy` проверены
три шага включения и четыре точечных вхождения. Без аксиом.
Находки:
1. [ИМЯ] строка 49, `D_energy` (также строки 105 и 127 — `D_charge`, `D_momentum`): обещано — «`Roles = conservation laws`»; формула — `Definition CDistSet := list nat.` и цепочки вида `[10%nat; 20%nat; 30%nat; 40%nat]`; «сохранение» в файле есть сохранение вхождения числа в растущий список при посылке монотонности, а «энергия», «заряд», «импульс» — подписи к произвольным спискам чисел. Для заряда и импульса разделы честно названы аналогией (`Conservation as analogy: charge`); для `D_energy` такого слова нет, утверждения `conserved` о ней нет, монотонность всей цепочки не доказана (три шага и точечные проверки). вес: умеренно; уверенность: высокая.
2. [ИМЯ] строка 97, `info_never_lost`: обещано — «`Unitarity: information never lost`»; формула — `forall K, (length (D_energy 0) <= length (D_energy K))%nat`; сравниваются длины вписанных в определение списков (единица не больше длины списка). Ни унитарности, ни сохранения элементов формула не содержит: рост длины не даёт включения. вес: умеренно; уверенность: высокая.
3. [ОПОРА] строка 149, `conservation_monotone`: посылка `L5_pres D` в доказательстве не читается — заключение следует из одной посылки `conserved D q K0`; заголовок раздела `Conservation is transitive` говорит о транзитивности, формула — о сдвиге начальной ступени. вес: мелко; уверенность: высокая.
4. [ФОРМУЛА] строка 206, `conserved_weaken`: обещано — «`Conservation is preserved by subset`»; формула — `conserved D q K0 -> (K0 <= K1)%nat -> chas (D K1) q = true`; это второй конъюнкт определения `conserved`, выписанный отдельной леммой; о подмножествах в формуле ничего нет. вес: мелко; уверенность: высокая.
5. [ДУБЛЬ] строки 32 и 189, `L5_conservation` и `L5_pres_multi`: один факт (монотонная цепочка хранит вхождение на любое число шагов) в двух записях; тот же факт на своих копиях определений стоит в L5_CoreSynthesis.v (perm') и в L5_Indivisible.v (history_in_current). вес: мелко; уверенность: высокая.
Отметки пробы: `conservation_monotone` (UNUSED) — безобидно: посылка лишняя, утверждение верно и без неё (находка 3).

## L5_CoreSynthesis.v
Что файл доказывает на деле: для пяти вписанных списков от `Ds 0` до `Ds 4` (`[]`, `[1]`, `[1; 3]`, `[1; 3; 5]`,
`[1; 3; 5; 7]`) — четыре шага включения, длины от 0 до 4 и четыре вхождения (`L5_grand_synthesis`); отдельно общая
лемма `perm'`: при посылке монотонности `L5_pres' D` вхождение держится на всех следующих ступенях. Без аксиом.
Находки:
1. [ШАПКА] строка 125, `L5_grand_synthesis`: обещано — «`Elements = all L5 constructs, Roles = grand theorem, Rules = synthesis`» и комментарий перед теоремой (строки 117–123): «`This is the formal content of the "arrow of time"`», «`The second law of thermodynamics is a consequence, not a postulate.`»; формула — 17 конъюнктов о пяти вписанных списках, от `ds_subset (Ds 0) (Ds 1)` до `length (Ds 4) = 4%nat`. Файл самостоятельный: других файлов о L5 он не импортирует и не сводит; общая лемма `perm'` в «синтезе» не участвует; утверждения, что цепочка `Ds` монотонна на всех ступенях, нет; о необратимости, стреле времени и втором начале формул нет. вес: существенно; уверенность: высокая.
2. [ДУБЛЬ] строка 38, `perm'`: тот же факт, что L5_conservation в L5_Conservation.v и history_in_current в L5_Indivisible.v, на своей копии определений (`Definition DS := list nat.`). вес: мелко; уверенность: высокая.
Отметки пробы: нет.

## L5_Indivisible.v
Что файл доказывает на деле: две вписанные истории `H1`, `H2` монотонны, совпадают на ступенях 0 и 2 и различны
на ступени 1 (`[1%nat; 2%nat]` против `[1%nat; 3%nat]`); общая лемма `history_in_current` — монотонная история
хранит элементы; «неделимость» `indivisible T H1 H2` получена из посылки `distinction_sensitive` и различия на
ступени 1. Без аксиом. Примечание шапки честно называет монотонность посылкой, а не выводом.
Находки:
1. [ОПОРА] строка 144, `L5_implies_indivisible`: обещано — «`L5 Monotonicity Implies Process Indivisibility`», «`Main theorem: L5 monotonicity + distinction sensitivity implies indivisibility`»; формула — `L5_monotone H1 -> L5_monotone H2 -> distinction_sensitive T (H1 1%nat) (H2 1%nat) 1%nat 2%nat -> indivisible T H1 H2`; обе посылки монотонности в доказательстве не читаются (`intros T Hm1 Hm2 Hsens _ _.`): вывод идёт из одной чувствительности и из `diff_intermediate`, он прошёл бы и для немонотонных историй. Теорема — о двух вписанных историях, не о всякой. Итоговая лемма `L5_indivisible_synthesis` (строка 221) подаёт это словами «`Combining all results: L5 monotonicity creates path-dependent processes`» и «`Therefore: any distinction-sensitive transition reveals path-dependence`», но последний конъюнкт от первых двух не зависит. вес: существенно; уверенность: высокая.
2. [ФОРМУЛА] строка 115, `distinction_sensitive`: посылка главной теоремы — `D1 <> D2 -> T D1 t1 t2 <> T D2 t1 t2`, заключение — `(exists K, (0 < K)%nat /\ path_value T Ha K <> path_value T Hb K)` при K = 1; заключение есть сама посылка, применённая к `H1 1%nat <> H2 1%nat`. Содержательная часть результата — неравенство двух вписанных списков. вес: умеренно; уверенность: высокая.
3. [ФОРМУЛА] строка 138, `indivisible`: обещано — «`is insufficient to determine intermediate transitions`»; в определении ступень K не связана с N (не требуется, чтобы K лежало между началом и N), а в доказательстве обе посылки определения (совпадение начал и концов) отброшены; «промежуточность» в формуле не записана. вес: мелко; уверенность: высокая.
4. [ДУБЛЬ] строки 169, 180, 207: `monotone_compose` — тот же факт, что `history_in_current` (с лишней промежуточной ступенью K2); `states_at_intermediate` — повтор `diff_intermediate` с конъюнктом `fst s1 = fst s2`, который здесь есть 1 = 1; `empty_history_monotone` — частный случай `const_history_monotone`. вес: мелко; уверенность: высокая.
Отметки пробы: `L5_implies_indivisible` (UNUSED) — существенно: не читаются именно посылки о L5, вынесенном в имя теоремы и в заголовок файла (находка 1).

## L5_NatFromHierarchy.v
Что файл доказывает на деле: тип `Level` с конструкторами `LBase`, `LSucc` взаимно однозначно переводится в nat
(`level_nat_level`, `nat_level_nat`); порядок `level_lt` иррефлексивен (через `level_size`) и транзитивен; равенство
уровней разрешимо. Без аксиом.
Находки:
1. [ИМЯ] строка 13, `Level` (имя файла — «натуральные числа из иерархии», с пометой L5): формула — `Inductive Level : Set := LBase : Level | LSucc : Level -> Level.` — объявление того же вида, что nat (начало и следующий), и взаимная обратность двух переводов (`nat_to_level (level_to_nat l) = l`). Изоморфизм верен по построению для типа, объявленного копией nat; закон L5 в формулах не участвует. Шапка при этом говорит скромнее и точно: «`Rules = nat isomorphism + irreflexivity`». вес: умеренно; уверенность: высокая.
2. [ДУБЛЬ] строки 41 и 52, `level_0_nat` и `peano_zero`: `level_to_nat level_0 = 0%nat` и `level_to_nat LBase = O` — одна формула после раскрытия `level_0`, обе по `reflexivity`; `level_size` (строка 69) повторяет `level_to_nat` (строка 17) под другим именем. Раздел `Peano-like properties` — свойства конструкторов любого индуктивного типа. вес: мелко; уверенность: высокая.
Отметки пробы: нет.

## L5_PhasesSynthesis.v
Что файл доказывает на деле: два конструктора типа `SynthAspect` различны; постоянная функция `fun _ => true`
истинна на всех ступенях; сложение в Q перестановочно; голова непустого списка есть его первый элемент.
`L5_phases_grand_synthesis` — конъюнкция этих четырёх фактов. Без аксиом.
Находки:
1. [ШАПКА] строка 66, `L5_phases_grand_synthesis`: обещано — «`Roles = grand unification, Rules = phases 3-6 closure`», «`Grand theorem: all phases cohere`»; формула — `SContent <> SForm /\ synth_conserved (fun _ => true) 0 /\ (forall a b : Q, a + b == b + a) /\ (forall x xs, synth_resolve (x :: xs) = Some x)`. Четыре не связанных между собой факта, каждый верен без всякой теории; файлы «фаз» не импортируются, их результаты в теорему не входят; о L5 формул нет. вес: существенно; уверенность: высокая.
2. [ФОРМУЛА] строка 60, `synth_ph6_resolution_deterministic`: имя обещает детерминированность разрешения; формула — `synth_resolve l = synth_resolve l` (x = x, доказательство `reflexivity`); содержания нет. вес: существенно; уверенность: высокая.
3. [ФОРМУЛА] строка 80, `phases_consistent`: обещано — «`Phase coherence: no phase contradicts another`»; формула — `SContent <> SForm -> (forall x xs, synth_resolve (x :: xs) = Some x) -> synth_resolve [0%nat] = Some 0%nat`; заключение — частный случай второй посылки (и верно вычислением без посылок), первая посылка не читается; согласованность фаз формулой не выражена. вес: существенно; уверенность: высокая.
4. [ИМЯ] строки 40 и 44, `synth_ph5_energy_commutative`, `synth_ph5_energy_distinct`: обещано — «`Phase 5: Energy from Content`»; формулы — `a + b == b + a` и `~ (a == b) -> ~ (a + 0 == b + 0)`: перестановочность сложения рациональных чисел и прибавление нуля; энергии и содержания в формулах нет. вес: умеренно; уверенность: высокая.
5. [ФОРМУЛА] строки 22 и 30, `synth_ph3_duality`, `synth_ph4_conservation_concrete`: «`Phase 3: Void-Logic Duality`» — формула `SContent <> SForm` (различие двух конструкторов только что объявленного типа); «`Phase 4: Conservation`» — формула `synth_conserved (fun _ => true) 0` («сохраняется» постоянная истина). Слова шире формул. вес: умеренно; уверенность: высокая.
6. [ИМЯ] строка 56, `synth_ph6_resolution_total`: `synth_resolve (x :: xs) = Some x` верно по определению (`reflexivity`); «total» — только для непустых списков: для `[]` определение даёт `None`. вес: мелко; уверенность: высокая.
Отметки пробы: `synth_ph6_resolution_total` (UNUSEDV) — безобидно: хвост списка и не должен влиять на голову (само утверждение — раскрытие определения, находка 6); `synth_ph6_resolution_deterministic` (EMPTY) — существенно: x = x под содержательным именем; `phases_consistent` (UNUSED) — существенно: «согласованность фаз» есть частный случай собственной посылки.

## L5_StructurePreservation.v
Что файл доказывает на деле: на парах `(nat * nat)` отношение `sd_finer` — сравнение первых компонент
(`(sd_level sd2 < sd_level sd1)%nat`); оно транзитивно, иррефлексивно, асимметрично; свойство `struct_preserved`
(строгая монотонность по первой компоненте) держат тождество, сдвиг, композиция, удвоение; постоянное отображение
его не держит. Без аксиом. Слова и формулы согласованы: это свойства порядка на nat, и большего файл не заявляет.
Находки:
1. [ШАПКА] строка 2, `struct_preserved`: обещано — «`Rules = finer + functor`»; функтор в файле не определён (нет категорий и законов функтора) — есть замкнутость `struct_preserved` относительно тождества и композиции; раздел сам называет это аналогией (`Functor analogy: objects = distinctions, morphisms = finer`). Закон L5 из имени файла в формулах не участвует. вес: мелко; уверенность: высокая.
Отметки пробы: нет.

## L5CausalOrder.v
Что файл доказывает на деле: отношение `causally_precedes` на парах (узел, ступень) — «ступень не убывает и
расстояние по узлам не больше разности ступеней» — рефлексивно, антисимметрично (покомпонентно), транзитивно
(`causal_is_partial_order`); есть пара несравнимых событий (`spacelike_incomparable`). Без аксиом.
Находки:
1. [ШАПКА] строки 1–11, `causally_precedes`: обещано — «`KEY CLAIM: L5 order IS the causal structure.`», «`Roles: L5 ORDER → partial order → causal structure`»; формула — отношение задано определением (строка 29) сразу в виде светового конуса с единичной скоростью; L5 и P4 стоят подписями к двум конъюнктам определения (`(time flows forward, L5 arrow)`, `(finite propagation, P4)`). Доказано, что заданное так отношение — частичный порядок; перехода «L5 → частичный порядок» формулой нет, и граница распространения из P4 не выведена, а вписана. вес: умеренно; уверенность: высокая.
2. [ФОРМУЛА] строка 94, `no_backward`: `(ce_stage e2 < ce_stage e1)%nat -> ~ causally_precedes e1 e2` — отрицание первого конъюнкта определения (`(ce_stage e1 <= ce_stage e2)%nat`); «нет обратной причинности» вписано в определение. вес: мелко; уверенность: высокая.
3. [ИМЯ] строка 121, `spacelike_incomparable`: заголовок раздела — `SPACELIKE SEPARATION = INCOMPARABILITY`; определения «пространственноподобности» в файле нет, доказана несравнимость одной пары (`origin`, `far_event`). Для вывода «порядок не тотален» этого достаточно; равенства двух понятий формула не содержит. вес: мелко; уверенность: высокая.
Отметки пробы: нет.

## LevelAscent.v
Что файл доказывает на деле: глубина `level_depth` — взаимно однозначное соответствие уровней и положительных
чисел, переносящее порядок уровней в порядок чисел (`level_depth_counts_from_one`,
`positive_number_is_depth_of_one_level`); всякий уровень — база с `LS`, применённым «глубина минус один» раз; нет
бесконечного спуска; `LS l` — ближайший уровень над уровнем, между ними ничего нет, верха нет; всякая структура
«база и шаг» с инъективным шагом и индукцией нумеруется уровнями взаимно однозначно
(`every_hierarchy_is_the_level_series`); две индукции переносятся друг в друга. Без аксиом.
Находок нет. Шапка сама называет границы: иерархия не выводится из L5 (тип объявлен индуктивно), счёт с единицы не
вынужден против счёта с нуля, перенос индукции опирается на лемму, доказанную индукцией. Равенства, верные по
определению (`level_depth (LS l) = S (level_depth l)`, `level_depth L1 = 1`), поданы как запись шага главы, не как
вывод. Ссылки на чужие теоремы сверены по импортированным файлам: формулы совпадают с названными.
Отметки пробы: нет.

## LevelStructure.v
Что файл доказывает на деле: три вписанные формулы числа степеней свободы дают при D = 4 значения 10 и 20
(`level0_D4`, `level2_D4`); `n_ambient` по определению равно значению первой формулы при D = 4. Все пять
утверждений доказаны одним `reflexivity`. Без аксиом.
Находки:
1. [ШАПКА] строки 1–4 и 35, `n_ambient_is_10`: обещано — «`L5 → levels → why metric (Level 0), not Riemann`», «`n_metric = 10 is DERIVED.`»; формула — `n_ambient = 10%nat` при `Definition n_ambient : nat := DOF_at_level 4 U1_level.` и вписанной строке `Level0_Pointwise => (D * (D + 1) / 2)%nat`. Число 10 — значение вписанной формулы при вписанном D = 4; имени n_metric в файле нет; закон L5 в формулах не участвует; утверждения, исключающего уровень 2 («не Риман»), нет — есть только `DOF_at_level 4 Level2_SecondDeriv = 20%nat`. вес: существенно; уверенность: высокая.
2. [ФОРМУЛА] строка 32, `U1_is_level0`: обещано — «`U(1)_Y = pointwise = Level 0.`», «`Local symmetry acts at Level 0.`»; формула — `U1_level = Level0_Pointwise` при `Definition U1_level : GeometricLevel := Level0_Pointwise.`; равенство верно по определению. Ответ на вопрос заголовка «почему метрика» — само это определение. вес: существенно; уверенность: высокая.
3. [ДУБЛЬ] строки 26, 35, 38: `level0_D4` и `n_ambient_is_10` — одна формула после раскрытия `n_ambient`; `level_structure_synthesis` повторяет три леммы; уровень `Level1_FirstDeriv` ни в одном утверждении не участвует. вес: мелко; уверенность: высокая.
Отметки пробы: нет.

## NestedDimensionsOpenTower.v
Что файл доказывает на деле: на копии типа уровней порядок строго растёт с глубиной (`level_lt_depth`); над каждым
уровнем есть следующий; ниже `L1` ничего нет; наибольшего уровня нет (`no_maximal_level`); каждый уровень
получается из базы за число шагов, равное глубине (`reached_from_base`). «Измерение» — второе имя глубины
(`Definition dimension (l : Level) : nat := depth l.`). Без аксиом. Шапка называет границу: это строение башни и её
прочтение, не физический механизм перехода между измерениями.
Находки:
1. [ИМЯ] строка 84, `descend_ascend`: обещано — «`★ The embed ⊣ forget unit: descend ∘ ascend = id`», в шапке «`адъюнкция descend∘ascend=id (embed⊣forget)`»; формула — `descend (ascend l) = l`, верна по `reflexivity` (снять только что надетый `LS`). Это односторонняя обратность; сопряжённость (категории, функторы, единица и коединица или условие связи Галуа на порядке) в файле не формулируется. Замечание: для самих этих двух функций на порядке уровней условие «ascend l не выше m тогда и только тогда, когда l не выше descend m» в дне не выполняется (l = m = L1), потому что `descend` оставляет `L1` на месте. вес: умеренно; уверенность: высокая.
2. [ДУБЛЬ] строки 84 и 88, `descend_ascend` и `descend_LS`: `descend (ascend l) = l` и `descend (LS l) = l` — одна формула после раскрытия `ascend`. вес: мелко; уверенность: высокая.
3. [ШАПКА] строка 14, `no_maximal_level`: обещано — «`GAP: none formalises the NESTING TOWER ITSELF`» и далее «`This fills exactly that.`»; сейчас те же факты стоят на основном типе уровней: формула `~ exists Lmax, forall l, l << Lmax \/ l = Lmax` совпадает с no_universal_level в TransfiniteInductionLevel.v, а `reached_from_base` — с level_is_iterated_LS в LevelAscent.v (со сдвигом счёта на единицу). Здесь они доказаны на копии типа. вес: мелко; уверенность: средняя.
Отметки пробы: `floor_L1` (TAUT) — безобидно: `~ (l << L1)` верно по определению порядка, и имя говорит ровно это.

## ArrowFromDistinction.v
Что файл доказывает на деле: арифметику nat под именами времени и энтропии (`time_step := nat`, `entropy` —
тождественная функция): t меньше S t, нет t с S t = 0, монотонность; и два факта об импортированном `cc_process`:
его значения на ступенях 0 и 1 различны, и второе меньше первого. Без аксиом.
Находки:
1. [ФОРМУЛА] строка 88, `second_law`: обещано — «`★ Second law of thermodynamics: entropy never decreases.`», «`This is structural, not statistical.`»; формула — `(t1 <= t2)%nat -> (entropy t1 <= entropy t2)%nat` при `Definition entropy (t : time_step) : nat := t.`; после раскрытия определения это «t1 не больше t2 влечёт t1 не больше t2». Энтропия вписана как номер ступени; то же с `entropy_monotone` (строка 93). вес: существенно; уверенность: высокая.
2. [ОПОРА] строка 127, `distinction_creates_arrow`: обещано — «`★ Distinction creates the arrow.`», «`Without distinction, everything is constant (no arrow).`»; формула — `(exists D : Distinction, True) -> has_arrow cc_process`; посылка не читается (`intros _. exact vacuum_has_arrow.`), её содержание — «тип различений населён»; утверждения «без различения всё постоянно» в файле нет. вес: существенно; уверенность: высокая.
3. [ШАПКА] строки 1–4 и 26, `cc_process`: обещано — «`Time's arrow from distinction asymmetry`», «`It follows directly from the asymmetry of distinction:`»; файл AsymmetricDistinction.v импортирован, но ни одно его определение и ни одна его теорема в утверждениях и доказательствах не используются; различение входит только непрочитанной посылкой находки 2. Все утверждения — о nat и о `cc_process`. Названные в шапке правила (`Rules: time_from_distinction, second_law_structural`) в файле отсутствуют (в src/ таких имён нет вовсе). вес: существенно; уверенность: высокая.
4. [ДУБЛЬ] строки 61, 82, 160: `time_goes_forward`, `entropy_increases`, `thermodynamic_arrow` — одна формула `(t < S t)%nat` (вторая и третья записаны как `(entropy t < entropy (S t))%nat`), поданная как три результата: необратимость времени, рост энтропии, термодинамическая стрела. вес: умеренно; уверенность: высокая.
5. [ИМЯ] строка 108, `has_arrow`: обещано — «`A process respects the arrow if it has a preferred direction`»; формула — `exists t : nat, ~ (P t == P (S t))`: процесс хотя бы на одном шаге меняет значение; направления формула не содержит (процесс, идущий вверх и затем вниз, тоже «имеет стрелу»). вес: умеренно; уверенность: высокая.
6. [ИМЯ] строки 139 и 145, `pred_cannot_undo_succ_at_zero`, `no_negative_time` (раздел `WHY TIME CANNOT REVERSE`): формулы — `Nat.pred 0 = 0%nat` (определение из стандартной библиотеки) и `forall t : nat, (0 <= t)%nat`; о невозможности обращения формул нет — на всех ступенях, кроме нулевой, предшественник отменяет шаг. вес: умеренно; уверенность: высокая.
7. [ИМЯ] строки 165 и 169, `cosmological_arrow`, `arrows_agree`: обещано — «`The cosmological arrow: vacuum energy decreases`», «`Both arrows agree: they come from the same source`»; формулы — `cc_process 1%nat < cc_process 0%nat` (один шаг функции, вписанной в VacuumNecessity.v как «1 / (1 + inject_Z (Z.of_nat K))»: половина меньше единицы) и конъюнкция с `(entropy 0%nat < entropy 1%nat)%nat`, то есть ноль меньше единицы. «Общего источника» формула не содержит: это два независимых числовых неравенства. вес: умеренно; уверенность: высокая.
8. [СЛОВА] строка 34: «`The "problem of time's arrow" dissolves:`»; строки 41–42: «`cannot be reversed without destroying both sides`» (сказано о сторонах различения, не о законе). вес: мелко; уверенность: высокая.
Отметки пробы: `time_goes_forward` (EQV) — безобидно: честный факт о nat при времени, объявленном как nat; `entropy_increases` (DUP,EQV) — существенно: та же формула под именем роста энтропии; `second_law` (TAUT) — существенно: «второе начало» после раскрытия `entropy` есть A -> A; `entropy_monotone` (TAUT) — существенно: то же; `distinction_creates_arrow` (UNUSED) — существенно: посылка о различении не читается; `thermodynamic_arrow` (DUP,EQV,ALIAS) — существенно: третье имя той же формулы; `cosmological_arrow` (ALIAS) — безобидно: законная ссылка на лемму импортированного файла (имя шире формулы — находка 7).

## CausalStructureSynthesis.v
Что файл доказывает на деле: собирает в конъюнкции доказанное в двух импортированных файлах: `causally_precedes` —
частичный порядок с несравнимой парой (L5CausalOrder.v); знаки рёбер, знак «интервала», один отрицательный элемент
в списке сигнатуры (CausalSignature.v). Своих доводов в файле нет: пять из восьми доказательств — одна ссылка,
одно — `reflexivity` на x = x. Без аксиом.
Находки:
1. [ШАПКА] строки 1–16, 61, 97, 152, `step3_causal_to_signature`: обещано — «`Minkowski signature is FORCED by L5 + P4, not assumed.`», «`Rules: each step is a theorem, not assumption`», в итоговой заметке «`Lorentzian signature (-,+,+,+) forced by irreversibility`»; формула — знаки заданы определениями импортированного CausalSignature.v: знак временного ребра вписан там под словами «Sign convention: space=+1, time=-1», список сигнатуры задан как «(-(1)) :: repeat 1 d». В шаге 3 (`CAUSAL STRUCTURE → SIGNATURE`) четыре независимых конъюнкта: `(forall s1 s2, time_forward s1 s2 -> ~ time_forward s2 s1)` (факт о nat), `(forall s, space_same_stage s s)` (s = s), `cedge_sign CTimeEdge == -(1)` и `cedge_sign CSpaceEdge == 1` (по определению). Ни одна формула не связывает необратимость со знаком и не связывает `causally_precedes` (шаги 1–2) со знаками (шаги 3–4): «цепочка» `L5_to_causal_to_lorentzian` — конъюнкция, не вывод. вес: существенно; уверенность: высокая.
2. [ФОРМУЛА] строка 89, `step4_signature_3plus1`: обещано — «`3+1 signature`»; формула — `lorentzian_signature_d 3 = lorentzian_signature_d 3` (x = x, `reflexivity`). Содержательная запись (список из −1, 1, 1, 1) есть в CausalSignature.v, сюда она не перенесена. вес: существенно; уверенность: высокая.
3. [ОПОРА] строка 84, `step4_one_time_dimension`: обещано — «`nat has exactly one successor constructor S.`» … «`Therefore exactly one time dimension.`»; формула — `count_negative (lorentzian_signature_d 3) = 1%nat`, доказательство — `exact one_time_dimension.`, то есть подсчёт единственной −1, вписанной в определение списка. Довод о конструкторе nat в доказательстве не участвует; число 3 — входное. вес: существенно; уверенность: высокая.
4. [ИМЯ] строка 139, `not_euclidean`: обещано — «`But P4 forces at least one irreversible direction (stages).`», «`Therefore signature cannot be Euclidean.`»; формула — `forall l, 0 < l -> interval_sq (cedge_sign CTimeEdge) l < 0`: произведение вписанного знака −1 на квадрат длины отрицательно. P4 и необратимость в доказательстве не участвуют; о невозможности евклидовой сигнатуры формула не говорит. вес: умеренно; уверенность: высокая.
5. [ИМЯ] строка 32, `step1_L5_to_partial_order`: имя обещает переход от L5; формула и доказательство (`exact causal_is_partial_order.`) — частичный порядок отношения, заданного определением; L5 в формуле нет (см. находку 1 раздела L5CausalOrder.v). вес: умеренно; уверенность: высокая.
6. [ДУБЛЬ] строки 32, 84, 126, 139: `step1_L5_to_partial_order`, `step4_one_time_dimension`, `no_backward_causation`, `not_euclidean` — дословные повторы лемм импортированных файлов под новыми именами (`causal_is_partial_order`, `one_time_dimension`, `no_backward`, `time_interval_negative`). вес: мелко; уверенность: высокая.
Отметки пробы: `step1_L5_to_partial_order` (ALIAS) — безобидно: повтор для сборки цепочки (имя шире формулы — находка 5); `step4_one_time_dimension` (ALIAS) — существенно: довода из комментария в ссылке нет (находка 3); `step4_signature_3plus1` (EMPTY) — существенно: x = x; `no_backward_causation` (ALIAS) — безобидно: повтор леммы под близким именем; `not_euclidean` (ALIAS) — существенно: имя обещает исключение евклидовой сигнатуры, ссылка даёт знак вписанной −1 (находка 4).

## GaugeLevelSeparation.v
Что файл доказывает на деле: для типа из трёх значений `Level0 | Level1 | Level2` и вписанной таблицы
`is_endpoint` (истина, ложь, истина) — чтение таблицы: два значения из трёх истинны, ложно ровно `Level1`. Все
утверждения, кроме одного, доказаны одним `reflexivity`. Без аксиом.
Находки:
1. [ФОРМУЛА] строка 79, `separation_not_confinement`: обещано — «`Formally: for any "energy scale" parameter, SU(3) remains separated.`»; формула — `forall (energy : Q), energy > 0 -> participates_in_mixing Level1 = false.`; переменная `energy` в заключение не входит, посылка не читается (`intros energy _. reflexivity.`). Независимость от энергии показана добавлением переменной, от которой ничего не зависит. вес: существенно; уверенность: высокая.
2. [ШАПКА] строки 1–4, 26, 33, 57, `SU3_separated`: обещано — «`Level separation replaces confinement`», «`Rules: L5 hierarchy determines which gauge groups mix`», «`Roles: Show SU(3) separation is structural, not energy-dependent`»; формула — `match l with Level0 => true | Level1 => false | Level2 => true end.` и `Definition participates_in_mixing (l : DistinctionLevel) : bool := is_endpoint l.`; правило «смешиваются концы» и ответ «средний уровень отделён» вписаны в определения, а `SU3_separated` и `separation_is_structural` (`participates_in_mixing l = false <-> l = Level1`) читают таблицу. Группы SU(2), SU(3), U(1) есть только в комментариях и в именах лемм; о конфайнменте, о L5 и о смешивании формул нет. вес: существенно; уверенность: высокая.
3. [ДУБЛЬ] строки 41–61: `SU2_endpoint` и `SU2_mixes`, `SU3_not_endpoint` и `SU3_separated`, `U1_endpoint` и `U1_mixes` — попарно одна формула после раскрытия `participates_in_mixing`; поданы двумя разделами (свойства концов и участие в смешивании). вес: мелко; уверенность: высокая.
4. [ШАПКА] строка 22, `DistinctionLevel`: «`Level2 (U(1)): reflexive distinction, geometric, endpoint`» — в LevelStructure.v той же группы U(1) отнесена к уровню 0 («U(1)_Y = pointwise = Level 0»). Это два разных перечисления уровней, оба — подписи в комментариях; формулы двух файлов друг с другом не связаны. вес: мелко; уверенность: средняя.
Отметки пробы: `separation_not_confinement` (UNUSED) — существенно: не читается именно та посылка (и переменная), которая должна нести «независимость от энергии».

## Итог группы
Находок 47: существенно — 15, умеренно — 14, мелко — 18. Без находок — LevelAscent.v; только мелкие — L5_StructurePreservation.v.
Самые весомые:
1. CausalStructureSynthesis.v — «Minkowski signature is FORCED by L5 + P4, not assumed»: знаки (−,+,+,+) вписаны в определения импортированного файла; step4_signature_3plus1 есть x = x; довода «у nat один конструктор S» в доказательстве нет; «цепочка» — конъюнкция независимых фактов.
2. ArrowFromDistinction.v — second_law после раскрытия entropy (номер ступени) есть A -> A; distinction_creates_arrow не читает посылку о различении; асимметрия различения (импортированный файл) в доказательствах не используется; правила шапки time_from_distinction, second_law_structural не существуют.
3. LevelStructure.v — «n_metric = 10 is DERIVED»: 10 есть значение вписанной формулы при вписанном D = 4; U1_is_level0 верно по определению; L5 и довода «не Риман» в формулах нет.
4. GaugeLevelSeparation.v — separation_not_confinement: «независимость от энергии» через переменную, от которой ничего не зависит; «концы смешиваются, SU(3) отделена» — вписанная таблица из трёх значений.
5. L5_PhasesSynthesis.v — «grand unification» из четырёх не связанных тривиальных фактов; synth_ph6_resolution_deterministic есть x = x; phases_consistent — частный случай собственной посылки.
6. L5_Indivisible.v — L5_implies_indivisible: посылки о монотонности L5 не читаются; заключение есть посылка distinction_sensitive, применённая к неравенству двух вписанных списков.
7. L5_CoreSynthesis.v — L5_grand_synthesis: 17 конъюнктов о пяти вписанных списках под комментарием о стреле времени и втором начале термодинамики.
Общий рисунок группы: закон L5 записан формулой только как посылка монотонности (L5_pres, L5_pres', L5_monotone) в трёх файлах; в остальных он стоит в именах и шапках, а формулы говорят о nat, о вписанных списках и таблицах. Честно свою границу называют LevelAscent.v, примечание шапки L5_Indivisible.v и шапка NestedDimensionsOpenTower.v.
