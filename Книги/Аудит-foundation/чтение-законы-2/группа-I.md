# Группа I — «Исключённое третье и Непротиворечие»: что обещано и что доказано (второе чтение)

12 файлов `src/foundation`, каждый прочитан целиком. Где довод лежит в импорте, открыто нужное место:
RoleLimitLadder.v, FiniteGameDeterminacy.v, Ordinal.v, ProcessHierarchyCore.v, Distinction.v,
KnowledgeInteractionResolution.v, Binarity.v, CountingPresence.v, DistinctionSideRole.v, SpinFromChirality.v,
DiracFromSpin.v, DiracOnLattice.v, process/ProcessAnomaly.v, process/ProcessAnomalyCancel.v,
stdlib/GeneralCbrt.v, stdlib/GeneralRoot.v, CauchyReal.v, FixedPoint.v.
Цитаты в обратных кавычках взяты дословно из файла раздела; имена из других файлов даны без кавычек.

## DeterminacyAscent.v
Что файл доказывает на деле: без аксиом (LEM и LPO — посылки-гипотезы). (а) `finite_depth_decidable`: значение
`mover_wins g` есть `true` или `false`; (б) `eventual_decided_is_LPO`: дихотомия «в булевой последовательности
`fun K => mover_wins (gp K)` встретится `true` либо она вся `false`» для всех последовательностей деревьев
равносильна LPO; (в) `eventual_decided_classical`: `LEM -> forall gp, eventual_decided gp`; (г) два факта о
числах и обозначениях (см. находку 1).
Находки:
1. [ФОРМУЛА] строки 89 и 93, `determinacy_ascent_height_is_omega`, `determinacy_ranks_unbounded` (и 4-й, 5-й
   конъюнкты капстоуна `determinacy_is_ordinal_process_ascent`, строки 110–111): обещано — в шапке под
   «★ GENUINE зубы»: «determinacy_ascent_height_is_omega: индекс рунга = ω = OLim (ординал-процесс, не число)»,
   «determinacy_ranks_unbounded: рунги неограниченны (порождающий подъём, замыкание role-limit)»; при капстоуне —
   «Детерминированность есть ОРДИНАЛ-ИНДЕКСИРОВАННЫЙ ПОДЪЁМ, а не бинарная стена»; формулы —
   `omega = OLim determinacy_rank_index` при `Definition determinacy_rank_index (n : nat) : Ord := nat_to_ord n.`
   (в Ordinal.v omega определена как OLim nat_to_ord; доказательство — `reflexivity`) и
   `forall B : nat, exists n : nat, (n > B)%nat`. Первая формула после раскрытия определений есть omega = omega,
   вторая — свойство натуральных чисел (то же в 5-м конъюнкте: `(forall n : nat, exists m : nat, (n < m)%nat)`).
   Ни игра, ни утверждение о детерминированности этим индексом не занумерованы: в файле два рунга (конечный и
   Σ⁰₁), и ни один не привязан к ординалу. Ординальная индексация подъёма, вынесенная в название и капстоун,
   формулами не держится; вес: существенно; уверенность: высокая.
2. [ОПОРА] строка 52, `finite_depth_decidable`: обещано — «победитель конечной игры РЕШАЕМ ({}+{}), 0 ax
   (обратная индукция)»; формула — `{mover_wins g = true} + {mover_wins g = false}`, доказательство —
   `destruct (mover_wins g); [ left | right ]; reflexivity.` Это верно для любой функции со значением в bool;
   обратную индукцию доказательство не читает. То же в 1-м конъюнкте капстоуна (взята `finite_game_determined`;
   в FiniteGameDeterminacy.v о ней сказано: «says only that a boolean is true or false»). Связь значения
   mover_wins с выигрышем (Win / Lose, теорема finite_game_strategically_determined того же импорта) здесь не
   привлечена; вес: умеренно; уверенность: высокая.
3. [ИМЯ] строки 60–76, `eventual_decided_is_LPO`: обещано — «value-процесс открытой игры: на этапе K —
   победитель конечной K-усечённой игры», «сшивание 0-ax-конечных этапов в бесконечную (открытую) игру — это
   РОВНО один рунг всеведения, LPO»; формула — `(forall gp, eventual_decided gp) <-> LPO` при
   `Definition open_value (gp : nat -> GameTree) (K : nat) : bool := mover_wins (gp K).` Здесь
   `gp : nat -> GameTree` — произвольная последовательность конечных деревьев: условия, что её член с номером K
   есть K-усечение одной игры, в формуле нет, и открытая игра как объект не определена. Равносильность — LPO в
   другой записи: вправо берутся листья (`specialize (H (fun K => GLeaf (g K)))`), влево LPO применяется к
   булевой последовательности (`exact (lpo (fun K => mover_wins (gp K)))`). Шапка это отчасти оговаривает
   («каждый булев процесс — это игра из листьев GLeaf», «ПЕРЕИСПОЛЬЗОВАНО»); вес: умеренно; уверенность: высокая.
Отметки пробы: отметок нет (находки 1–3 пробой не отмечены).

## H1CubicConstructivity.v
Что файл доказывает на деле: без аксиом. `decide_cubeelement` — `forall D : Z, {CubeElement D} + {~ CubeElement D}`:
для каждого целого D решается, есть ли рациональный r с r³ = D (через `cubeelement_iff_intcube` — мост
`rational_cube_is_perfect_cube` из GeneralCbrt, `intcube_iff_abs` и ограниченный поиск `is_cube_nat_correct`);
отсюда `cube_element_or_rolelimit`; примеры: 8 — куб, 2, 3, 5, 9 — не кубы рациональных. Шапка и формулы
согласны в главном.
Находки:
1. [ФОРМУЛА] строка 123, `cube_not_both`: обещано — в капстоуне «(exclusive)  nothing is both»; формула —
   `forall D : Z, ~ (CubeElement D /\ cube_role_limit D)` при
   `Definition cube_role_limit (D : Z) : Prop := ~ CubeElement D.` Это «не (A и не-A)» — верно для любого
   предиката по определению второй стороны как отрицания; о кубах конъюнкт содержания не несёт; вес: мелко;
   уверенность: высокая.
2. [ШАПКА] строки 5–6 и 157–159: обещано — «realizing H8 ("the finitization boundary is stratified by algebraic
   degree") AS A DECISION THEOREM», «as a THEOREM, not an observation»; формула капстоуна
   `H1_cubic_constructive_half` говорит о разрешимости на степени 3 и о пяти примерах. Утверждения,
   сопоставляющего степени (например, что 9 — элемент на степени 2 и роль-предел на степени 3, как в комментарии
   строки 144 «≠ √-tier»), в файле нет: там только `cube_role_limit 9`. «Стратификация» здесь значит «решающая
   теорема есть на степени 3 (и в другом файле — на степени 2)»; вес: мелко; уверенность: средняя.
Отметки пробы: `cube_rolelimit_2`, `cube_rolelimit_3`, `cube_rolelimit_5`, `cube_rolelimit_9` (ALIAS) —
безобидно: формулировки GeneralCbrt (`cbrt2_role_limit` и следующие) совпадают с раскрытием `cube_role_limit`;
шапка прямо говорит «(all reused here)».

## H1GeneralDegreeConstructivity.v
Что файл доказывает на деле: без аксиом. `decide_perfect_power` —
`{exists m : Z, zpow m (S k) = D} + {~ exists m : Z, zpow m (S k) = D}` для всех k и D: корень ограничен
(`root_abs_bound`), поэтому конечный симметричный поиск (`In_root_cands`, `is_kth_power_correct`) решает вопрос;
`perfect_power_or_not`; семь вычисленных примеров. Шапка честно называет границу: целочисленный уровень,
рациональный мост — в другом файле.
Находки:
1. [ШАПКА] строки 162–163 и 168–174, `H1_degree_uniform_decidable`: комментарий капстоуна перечисляет
   «deg 3 (8, −8 Element; 2 role-limit)», «deg 4 (16 Element, 5 role-limit)», а формула капстоуна кончается на
   `is_kth_power 4 16 = true.`: конъюнктов `is_kth_power 3 (-8) = true` и `is_kth_power 4 5 = false` в ней нет
   (оба доказаны отдельными примерами `pp_cube_neg8`, `pp_quart_5`); вес: мелко; уверенность: высокая.
Отметки пробы: отметок нет.

## H1RationalDegreeUniform.v
Что файл доказывает на деле: без аксиом. `rational_kth_power_is_perfect` —
`(qpow r (S k) == inject_Z n)%Q -> exists m : Z, n = zpow m (S k)` (через Qred и `perfect_kth_power_criterion`);
`QkthElement_iff_intpower`; `decide_QkthElement` —
`forall (k : nat) (D : Z), {QkthElement k D} + {~ QkthElement k D}` (через `decide_perfect_power`);
`Qkth_element_or_not`; пять примеров. Обещанное шапкой (мост от рациональных к целым для всякой степени и
разрешимость на рациональном уровне) формулами держится.
Находки:
1. [ШАПКА] строки 158 и 162–169, `H1_rational_degree_uniform`: комментарий капстоуна перечисляет
   «√36, ∛8 Element ; ∛2 (Delian), √5, ⁴√5 role-limit», формула кончается на `~ QkthElement 1%nat 5.`;
   конъюнкта про ⁴√5 в ней нет (доказан отдельным примером `qkth_quart5_no`: `~ QkthElement 3%nat 5`);
   вес: мелко; уверенность: высокая.
Отметки пробы: отметок нет.

## HierarchyDepthLadder.v
Что файл доказывает на деле: без аксиом (LEM, LPO, LPO_omega — посылки-гипотезы). `level0_decidable` — равенство
натуральных чисел разрешимо (`Nat.eq_dec`); `level1_decision_is_LPO` — тождество по определению;
`lem_decides_level1` — из LEM следует LPO; 4-й конъюнкт капстоуна — импортированная `lpo_omega_lpo`.
Собственного содержания, которое связывало бы башню Level с лестницей всеведения, в формулах нет.
Находки:
1. [ФОРМУЛА] строка 46, `level1_decision_is_LPO` (и 2-й конъюнкт капстоуна
   `hierarchy_depth_is_omniscience_grading`): обещано — «★ Соответствие этаж -> рунг (genuine)», «вопрос
   «срабатывает или никогда» есть РОВНО LPO»; формула — `decide_level1 <-> LPO`, где `decide_level1` определено
   строкой 43 как `forall g : Level 1, (exists n, g n = true) \/ (forall n, g n = false).` — это формула LPO из
   RoleLimitLadder.v, в которой тип nat -> bool записан как `Level 1` (и вычисляется в него). Доказательство —
   `unfold decide_level1, LPO. split; intro H; exact H.`, то есть A <-> A. Соответствие «этаж 1 = рунг LPO»
   внесено определением вопроса этажа; теоремой оно не является; вес: существенно; уверенность: высокая.
2. [ОПОРА] строка 64, 4-й конъюнкт капстоуна: обещано — «выше: каскад над этажом 1 — рунг LPO_omega … более
   высокий этаж требует строго больше всеведения», комментарий при конъюнкте — «выше: каскадный рунг строго
   сильнее»; формула — `(LPO_omega -> LPO)`. В ней нет Level: LPO_omega (RoleLimitLadder.v) говорит о типе
   nat -> nat -> bool, а этаж 2 башни раскрывается в (nat -> bool) -> bool, так что с «более высоким этажом»
   конъюнкт формулой не связан. Импликация нестрогая; «строго» не доказано (шапка в HONEST SCOPE это
   оговаривает, комментарий при конъюнкте — нет); вес: умеренно; уверенность: высокая.
3. [ДУБЛЬ] строка 50, `lem_decides_level1`: формула `LEM -> decide_level1` после раскрытия `decide_level1`
   совпадает с леммой lem_lpo из RoleLimitLadder.v (LEM -> LPO), доказательство повторено; подано отдельным
   пунктом «Градация КОНСТРУКТИВНА». Слова «под P4 — нет» (строка 49) формулой не покрыты: недоказуемость без LEM
   в файле не утверждается (в шапке — «модель, не здесь»); вес: мелко; уверенность: высокая.
Отметки пробы: `level0_decidable` (ALIAS) — безобидно: это `Nat.eq_dec` под именем этажа, формула
`forall x y : Level 0, {x = y} + {x <> y}` говорит то, что названо; `level1_decision_is_LPO` (TAUT) —
существенно: находка 1.

## RoleLimitSpecies.v
Что файл доказывает на деле: `regular_not_singular` (ограниченная последовательность не является неограниченной)
— без аксиом; `species_dichotomy` — `forall N, RegularLimit N \/ SingularLimit N` — на `classic` (как и
`not_regular_singular`, `ns_is_classified`, `role_limit_species_capstone`); достаточные признаки без аксиом:
`decay_regular`, `growth_singular`, `cauchy_regular`, `contraction_regular` (через iterate_is_cauchy из
FixedPoint.v); свидетели: halfpow, cap, basel ограничены, lin, pow2, harmonic неограничены
(`canonical_witnesses`: `RegularLimit basel /\ SingularLimit harmonic`). Математическое ядро содержательно и
доказано; расхождения — в словах о Навье–Стоксе, о «границе r=1» и о роли L3.
Находки:
1. [ИМЯ] строка 440, `ns_is_classified`: обещано — «NS placement (honest — classified by L3, which-side open)»,
   в шапке — «NS enstrophy is the r=1 critical member: classified by L3»; формула —
   `forall Omega, ns_regular Omega \/ SingularLimit Omega` при
   `Definition ns_regular (Omega : nat -> Q) : Prop := RegularLimit Omega.` Omega — любая последовательность
   рациональных чисел: это `species_dichotomy` с переименованным предикатом. Энстрофии, усечений Галёркина,
   уравнения в файле нет; что энстрофия Навье–Стокса есть «r=1 critical member» (шапка, строки 16–17; итог,
   строки 472–473), ни одной формулой не сказано. Комментарий честно говорит, что сторона открыта; имя теоремы и
   слова о месте NS шире формулы; вес: умеренно; уверенность: высокая.
2. [ШАПКА] строки 13–14 и 453: обещано — «r=1 (critical/marginal) — neither certificate fires, finer structure
   decides (cap is bounded, lin is unbounded, BOTH at the margin)», при конъюнкте капстоуна — «r=1: BOTH
   species»; формула — `RegularLimit cap /\ SingularLimit lin.` Что cap и lin стоят «на границе r=1» и что к
   ним не применим ни один признак, в файле не определено и не доказано (нет ни понятия «отношение равно 1», ни
   лемм о том, что cap не подпадает под `decays_geometrically`, а lin — под `grows_geometrically`). К тому же
   `decay_regular` читает условие `c < 1` только как «c не больше 1»: граница `exists (N O)` получается из
   невозрастания (`decay_monotone`: `N (S n) <= N n`), так что признак ограниченности срабатывает и при шаге с
   множителем 1; строгое «c<1» доказательству не нужно; вес: умеренно; уверенность: высокая.
3. [ШАПКА] строки 9–10 и 67: обещано — «the partition is EXHAUSTIVE only via L3 (excluded middle on
   boundedness)», «The partition {Species I, Species II} is exhaustive — and this IS L3.»; формула —
   `forall N, RegularLimit N \/ SingularLimit N`, выведена ИЗ аксиомы (`classic (RegularLimit N)` и
   `classic (exists n, M < N n)`). Доказана достаточность исключённого третьего; обратное — что без него
   дихотомии нет («only via») или что дихотомия равна L3 («IS L3») — в файле не утверждается и не доказывается;
   вес: умеренно; уверенность: высокая.
4. [СЛОВА] строка 471: «H1 stratified: Species I (bounded, dissolved-by-process) vs Species II» — слово
   «dissolved» отнесено к виду I роль-предела (не к парадоксу); вес: мелко; уверенность: высокая.
Отметки пробы: `not_regular_singular` (EQV) — безобидно: классическая половина дихотомии, комментарий прямо
говорит «needs L3»; `species_dichotomy` (EQV) — безобидно: главное утверждение, получено из предыдущей леммы;
`ns_is_classified` (EQV) — существенно: та же дихотомия под именем NS, находка 1.

## KnowledgeDistinctionGrounding.v
Что файл доказывает на деле: без аксиом. Определение `claims` читает значение option bool как утверждение о
сторонах различения D. `settled_no_both` и `claim_grounds_exclusion` — поле `exclusive` записи Distinction в
двух записях; `knowable_in_principle` — поле исчерпания (`exact (exhaustive D)`); `settled_knowledge_persists` —
дословно determinate_stays из KnowledgeInteractionResolution.v; `bit_distinction` — запись Distinction для
«b = true / b = false», построенная без аксиомы. Шапка сама говорит «NOT a new hard theorem»; находки ниже — о
том, что названо в ней подлинным содержанием.
Находки:
1. [ФОРМУЛА] строки 80, 90 и 125, `unknown_claims_nothing`, `knowable_not_yet_known`: обещано — «KNOWABILITY !=
   BEING-KNOWN: the fact is knowable to one side in principle (L3, possibility), yet the actual knowing-state
   may stay UNDRAWN (None, actuality).  Possibility != actuality.»; формула —
   `forall D, (positive D \/ negative D) /\ claims None D`, где второй конъюнкт по определению есть True
   (строка 80: `| None => True`); доказательство — `split; [ exact (exhaustive D) | exact I ]`. Теорема равна
   полю исчерпания плюс True: неравенства «познаваемо ≠ познано» в формуле нет (нет ни состояния, ни различения,
   у которого сторона имеет место, а знание отсутствует). То же у `unknown_claims_nothing` —
   `forall D, claims None D`, доказательство `intro D. exact I.`, и это 1-й конъюнкт капстоуна
   `knowledge_is_distinction`; вес: существенно; уверенность: высокая.
2. [ДУБЛЬ] строка 113, `claim_grounds_exclusion`: обещано — «L4 GROUNDING (ЗДО): a settlement IS the sufficient
   ground to deny the other side», в шапке — отдельный пункт «L4  (self-ground)»; формула —
   `forall D, claims (Some true) D -> ~ claims (Some false) D`. Это `settled_no_both`
   (`forall D, ~ (claims (Some true) D /\ claims (Some false) D)`) в каррированной записи; оба доказательства —
   одна и та же строка `exact (exclusive D (conj Ht Hf))`. Закон достаточного основания здесь совпадает по
   содержанию с непротиворечием: одно поле записи подано в капстоуне двумя конъюнктами — «(L2)» и «(L4, ЗДО)».
   Distinction.v в комментарии к `L4_self_grounding` теперь сам говорит, что это поле exclusive в каррированной
   форме, «the same statement as L2_exclusivity»; в этом файле такой оговорки нет; вес: существенно;
   уверенность: высокая.
3. [ОПОРА] строки 19–22 и 105–107: обещано — «This GROUNDS C3's bare-carrier "no both" … in the REAL L2 of the
   Distinction», в «Honesty wall» мост C3 <-> Distinction назван подлинным вкладом; в файле ни одна формула не
   упоминает `no_both` или порядок на носителе C3: `settled_no_both` раскрывается в поле `exclusive`, а
   единственное утверждение C3 — `settled_knowledge_persists` с формулой
   `forall s, resolution s -> forall n b, s n = Some b -> forall m, (n <= m)%nat -> s m = Some b.`
   (доказательство `exact determinate_stays.`), где различения D нет совсем. Две стороны «моста» соединены
   определением `claims`; теоремы, которая бы их связывала, нет; вес: умеренно; уверенность: высокая.
4. [ФОРМУЛА] строка 157, `decidable_fact_distinguished_constructively` (5-й конъюнкт капстоуна): обещано —
   «Element-side knowing is CONSTRUCTIVE: a decidable fact's distinction is drawn with 0 axioms»; формула —
   `positive (bit_distinction true) = (true = true)`, доказательство `reflexivity`: проекция записи, верная по
   определению. Конструктивность несёт само определение `bit_distinction` (поле исчерпания через
   `destruct b; [ left; reflexivity | right; reflexivity ].`), а «0 axioms» показано командой Print Assumptions,
   формула этого не говорит; вес: мелко; уверенность: высокая.
5. [ШАПКА] строки 54–55: «The branch's atoms (unknown/known, no-both, irrevocable, bit, nesting) ARE the
   Distinction's structure (L2/L3/L4/L5)» — о вложенности (nesting) и о L5 в файле нет ни одного утверждения;
   вес: мелко; уверенность: высокая.
Отметки пробы: `unknown_claims_nothing` (COMP, UNUSEDV) — существенно: находка 1; `positive_side_claimed`,
`negative_side_claimed` (TAUT) — безобидно: раскрытие определения `claims`, поданы как чтение, выводов на них
нет; `settled_no_both` (EQV) — безобидно само по себе: поле `exclusive` через `claims`;
`claim_grounds_exclusion` (EQV) — существенно: находка 2; `knowable_not_yet_known` (PART) — существенно:
находка 1; `settled_knowledge_persists` (ALIAS) — безобидно: шапка прямо пишет, что это determinate_stays (о
том, что в формуле нет D, — находка 3); `knowledge_is_distinction` (PART) — существенно: 1-й конъюнкт равен
True (находка 1), 2-й и 3-й — одно утверждение (находка 2).

## ChiralityFromL2.v
Что файл доказывает на деле: без аксиом. `sm_is_chiral_strong` — в списке из пяти зарядов (он выписан в
process/ProcessAnomalyCancel.v) у вида с зарядом 1/6 и кратностью 6 нет вида с противоположным зарядом и той же
кратностью; `vectorlike_not_chiral` — у пары (q, n), (−q, n) такого вида нет; `empty_not_chiral`,
`nonzero_single_chiral`, `different_mult_chiral` и три леммы о конкретных зарядах. Закон L2 ни в одном
доказательстве не участвует.
Находки:
1. [ОПОРА] строка 101, `L2_implies_chirality`: обещано — заголовок «Chirality required by L2», «Roles:    L2
   (non-contradiction) → left ≠ right → chirality», комментарий «L2 requires genuine distinction → chirality.»;
   формула — `(forall A : Prop, ~ (A /\ ~ A)) ->` `has_unpaired_charge sm_generation_chiral.`, доказательство —
   `intros _. exact sm_is_chiral_strong.` Посылка отброшена (и сама доказуема без аксиом), заключение — уже
   доказанный факт о выписанном списке. Вывода от непротиворечия к хиральности в файле нет; импортированные
   `foundation.Distinction` и `foundation.LawsFromDistinction` ни одним утверждением не читаются; слово
   «rejected» из шапки с L2 формулой тоже не связано; вес: существенно; уверенность: высокая.
2. [ФОРМУЛА] строки 109–116, `chirality_is_L2`, `chirality_respects_L2` (4-й конъюнкт `chirality_summary`):
   обещано — «Chirality is a physical manifestation of L2»; определение `chirality_is_L2` имеет вид «для всякого
   mc: `has_unpaired_charge mc ->` …», где заключение (строки 112–113, с тем же
   `fs_charge g == - fs_charge f -> fs_multiplicity g <> fs_multiplicity f.`) дословно повторяет тело
   определения has_unpaired_charge (строки 37–38). Это A -> A; доказательство — `intros mc H. exact H.` Закона
   L2 в формуле нет; вес: существенно; уверенность: высокая.
3. [ФОРМУЛА] строка 222, `sm_all_unpaired`: обещано — «All SM species have no exact anti-partner at same
   multiplicity»; формула — для каждого f из списка `exists g, In g sm_generation_chiral /\`
   `~ (fs_charge g == - fs_charge f /\ fs_multiplicity g = fs_multiplicity f).` Стоит «существует g», а слова
   требуют «для всякого g»: формула говорит, что какой-то вид не является анти-партнёром f. В доказательстве
   свидетелем в каждом случае взят сам f (первый случай — `exists (mkFermSpec (1#6) 6)`), то есть доказано
   «ненулевой заряд не равен своему противоположному». Такая формула верна и для вектороподобной пары с
   ненулевым зарядом, так что хиральность она не выражает. Сильное утверждение (для всякого g) доказано отдельно
   только для трёх зарядов: `charge_1_6_unpaired`, `charge_1_unpaired`, `charge_neg23_unpaired`; вес: умеренно;
   уверенность: высокая.
4. [ДУБЛЬ] строки 119 и 124, `vectorlike_rejected`, `sm_passes_chirality`: те же формулы, что у
   `vectorlike_not_chiral` и `sm_is_chiral_strong` (доказательства `exact vectorlike_not_chiral.` и
   `exact sm_is_chiral_strong.`), поданы под новыми именами как итог проверки; вес: мелко; уверенность: высокая.
5. [СЛОВА] строки 4, 31, 94: «Rules:    Vector-like violates distinction asymmetry → rejected»; «= treats A and
   ¬A as interchangeable = VIOLATES distinction asymmetry.»; «This BLURS the distinction → violates the spirit
   of L2»; вес: мелко; уверенность: высокая.
Отметки пробы: `sm_is_chiral_strong` (DUP) и `vectorlike_not_chiral` (DUP) — безобидно: исходные факты, их
повторы — в находке 4; `L2_implies_chirality` (UNUSED) — существенно: находка 1; `vectorlike_rejected`,
`sm_passes_chirality` (DUP, ALIAS) — безобидно по содержанию (повтор формулы), об именах — находка 4.

## L2DiracSynthesis.v
Что файл доказывает на деле: без аксиом. Пять замкнутых вычислений над определёнными константами, взятых из
SpinFromChirality.v, DiracFromSpin.v, DiracOnLattice.v: 1 < 2; (2 − 1)/2 = 1/2; 2·2^(3/2) = 4 (деление целое);
определитель одной матрицы 2×2 равен 0; σ₁σ₃ + σ₃σ₁ = 0, — и их конъюнкции. Импликаций между шагами и закона
L2 в формулах нет.
Находки:
1. [ИМЯ] строка 43, `chain_step1_L2_to_chirality`: обещано — «L2 forces chirality (from ChiralityFromL2.v).», в
   шапке «Step 1: L2 (non-contradiction) → chirality (unpaired charges)»; формула — `(1 < min_chiral_dim)%nat.`,
   доказательство `exact chiral_needs_two.`; в SpinFromChirality.v min_chiral_dim определено как число 2, так
   что это «1 < 2» со вписанным числом. Ни L2, ни хиральности (предиката о зарядах) в формуле нет; файл
   ChiralityFromL2.v здесь даже не импортирован; вес: существенно; уверенность: высокая.
2. [ШАПКА] строки 3, 99–109 и 135–136, `L2_to_dirac_chain`: обещано — «Roles:    each step is a theorem from the
   previous», «WHAT THIS PROVES:», «L2 → chirality → spin-1/2 → 4-comp Dirac → lattice zero mode.», «Each step
   verified in Coq.»; формула — конъюнкция пяти независимых фактов: `(1 < min_chiral_dim)%nat /\`,
   `spin_quantum min_chiral_dim == 1 # 2 /\`, `dirac_dim 3 = 4%nat /\`,
   `DiracOnLattice.mat2_det (wd_2 0) == 0 /\`, `(forall i j, (i < 2)%nat -> (j < 2)%nat -> anticomm i j == 0).`
   Ни один конъюнкт не выведен из предыдущего, стрелок в формуле нет. Имена шагов обещают переходы, которых
   формулы не содержат: у `chain_step3_spin_to_dirac` формула `dirac_dim 3 = 4%nat.` спина не содержит; так же
   `chain_step2_chirality_to_spin`, `chain_step4_lattice_zero_mode`; вес: существенно; уверенность: высокая.
3. [ФОРМУЛА] строки 78, 83 и 119, `chain_each_step_necessary`, `no_chirality_no_dirac`, `wrong_dimension`:
   обещано — «EACH STEP IS NECESSARY:», «Rules:    chain is necessary (each step required)», «Chain is necessary
   (alternatives blocked).»; формула — `spin_quantum min_vectorlike_dim == 0 /\`, `clifford_min_dim 1 = 1%nat /\`,
   `is_integer 0 /\ is_half_integer (1 # 2).`: (1 − 1)/2 = 0 при min_vectorlike_dim, определённом как 1;
   2 в степени 1/2 (деление целое) равно 1; 0 — целое; 1/2 — полуцелое. Необходимость («без шага нет вывода»)
   этими равенствами не выражена. «Integer and half-integer are distinct types» — формула называет по одному
   примеру каждого вида и о несовместимости молчит. «Without d=3: wrong spinor dimension» — проверено только
   d = 1; по определению из DiracFromSpin.v (2 в степени d/2) значение при d = 2 то же, что при d = 3 (там же
   лемма clifford_d2), так что d = 3 формулой не выделено; вес: существенно; уверенность: высокая.
Отметки пробы: `chain_step1_L2_to_chirality`, `chain_step2_chirality_to_spin`, `chain_step3_spin_to_dirac`,
`chain_step4_lattice_zero_mode`, `no_chirality_no_dirac` (все ALIAS) — существенно: каждая — ссылка на замкнутое
вычисление из другого файла под именем со стрелкой перехода (находки 1–3).

## BitString.v
Что файл доказывает на деле: без аксиом. `side_is_binary` — две стороны различны и других нет;
`all_sides_complete`, `all_sides_length`; длина записи и её рост на единицу (`add_bit_increments_length`);
`nonempty_positive_count`; индукция по непустым записям `nonempty_bitstring_ind`. Слой записи поверх Binarity.v;
формулы говорят то, что названо.
Находки:
1. [ШАПКА] строки 8 и 27–34, `side_is_binary`: обещано — «L2 (раздельность, Marked<>Unmarked) + L3
   (исчерпанность) = бит как двоичность (side_binarity)», заголовок раздела «Binarity as a single proposition
   (from L2 + L3)»; формула — `Marked <> Unmarked /\ (forall s : Side, s = Marked \/ s = Unmarked).`,
   доказательство `split; [ exact L2_exclusive | exact L3_exhaustive ].` Обе леммы в Binarity.v читают
   объявление типа Side с двумя конструкторами (Binarity.v теперь сам это говорит: «binarity is put in by the
   declaration of the type»); законы L2 и L3 как утверждения о высказываниях в доказательстве не участвуют. В
   шапке BitString.v этой оговорки нет; вес: мелко; уверенность: высокая.
Отметки пробы: `add_bit_increments_length` (UNUSEDV: `b`) — безобидно: формула
`bit_length (add_bit b bs) = S (bit_length bs).` как раз и говорит, что длина от значения бита не зависит.

## BitStringCount.v
Что файл доказывает на деле: без аксиом, пять пунктов шапки по порядку. (1) `side_count_exactly_two` — всякое
перечисление сторон без повторов имеет длину 2 (с контрпримером `complete_length_two_is_not_exactly_two` о том,
чего для «ровно» мало); (2) `bit_count_iff_positive` — длины непустых записей суть числа от единицы; (3)
`bitstrings_of_length_count`, `bitstrings_count_is_forced`, `one_more_bit_doubles_records` — записей длины K
ровно 2^K при любом перечислении; (4) `nonempty_bitstring_ind_via_nat`, `nat_ind_from_one_via_bitstrings`,
`induction_from_one_bit_misses_empty`; (5) `every_list_has_exactly_one_record` и леммы о записи списка
различений. Шапка называет и то, что не утверждается («NOT claimed»). Слова и формулы согласны.
Находок нет.
Отметки пробы: `one_bit_is_least_positive_count` (TAUT) — безобидно: формула
`forall bs : BitString, positive_bit_count bs -> bit_length one_bit <= bit_length bs.` после вычисления длины
однобитной записи совпадает с определением положительного счёта (счёт не меньше 1); имя и комментарий говорят
ровно это, большего не обещано.

## ThetaFromL2L3.v
Что файл доказывает на деле: без аксиом и без импортов проекта (`From Stdlib Require Import QArith Qabs Lia ZArith.`).
Квадрат одной матрицы 2×2 равен −I (`i_squared_is_neg_identity`); диагональ квадрата θ-кратной матрицы равна
−θ² (`scaled_sq_00`, `scaled_sq_11`); алгебра: из θ > 0 и θ² = 1 следует θ = 1 (`theta_is_one`,
`L2_L3_force_theta_one`); два неравенства о θ² при θ < 1 и θ > 1; арифметика 0,3/1,3 = 3/13. Законы L2 и L3 в
файле объектами формул не являются.
Находки:
1. [ОПОРА] строки 110–175, `L2_L3_force_theta_one` (с `theta_squared_is_one`, `theta_is_one`): обещано —
   заголовок «θ=1 is a THEOREM from L2+L3», «Previously: θ=1 was treated as a postulate», «NOW: θ=1 is a
   THEOREM.»; формула — `theta > 0 ->` `-(theta * theta) == -(1) ->` `theta == 1.` Законов L2 и L3 нет ни в
   формуле, ни в доказательстве. «Требование L2+L3» (комментарий «L2+L3: round trip is exact negation») стоит
   посылкой: θ² = 1 принято как условие; вторая посылка — «positive orientation». Доказан алгебраический факт;
   прежний постулат перешёл в посылку. Леммы `scaled_sq_00`, `scaled_sq_11`, которые связали бы посылку с
   матрицей, ни в одном доказательстве не использованы. Тот же довод «from L2+L3» стоит в заголовке раздела
   (строка 51) над `i_squared_is_neg_identity` — это арифметика одной выписанной матрицы; вес: существенно;
   уверенность: высокая.
2. [ФОРМУЛА] строка 220, `sin2_is_deductive`: обещано — «CONSEQUENCE: sin²θ_W = 3/13 is NOT a postulate.»,
   «L2+L3 → θ=1 → κ=1/10 → r=3/10 → sin²θ_W = 3/13.», «The ENTIRE chain is deductive.»; формула — четыре
   независимых конъюнкта: `(forall theta, theta > 0 -> -(theta*theta) == -(1) -> theta == 1) /\`,
   `1 / 10 == 1 # 10 /\` (комментарий «κ = 1/10 from D=4»), `3 / 10 == 3 # 10 /\` (комментарий «r = 3/10»),
   `(3#10) / (1 + (3#10)) == 3 # 13.` Три последних — числовые тождества со вписанными числами, доказательство
   `vm_compute. reflexivity.`: θ в них не входит; D = 4, размерность SU(2), κ, r и sin²θ_W в файле не определены;
   ни один конъюнкт не выведен из другого. «Дедуктивная цепь» сводится к алгебраическому факту о θ и к равенству
   0,3/1,3 = 3/13; вес: существенно; уверенность: высокая.
3. [ИМЯ] строки 182 и 196, `theta_less_than_one_gap`, `theta_greater_than_one_overlap`: обещано — «θ < 1: round
   trip INCOMPLETE → gap between A and ¬A», «θ > 1: round trip OVERSHOOTS → A and ¬A overlap»; формулы —
   `0 < theta -> theta < 1 ->` `-(theta * theta) > -(1).` и `theta > 1 ->` `-(theta * theta) < -(1).` Это
   неравенства о квадрате числа; «gap», «overlap», стороны A и ¬A объектами формул не являются; вес: умеренно;
   уверенность: высокая.
4. [СЛОВА] строки 36–37: «θ < 1: "didn't fully cross" → gap between A and ¬A → violates L3.»; «θ > 1:
   "overshot" → A and ¬A overlap → violates L2.»; вес: мелко; уверенность: высокая.
Отметки пробы: отметок нет (находки 1–3 пробой не отмечены).

## Итог группы

Файлов 12; находок 32: существенно 11, умеренно 9, мелко 12. Без находок — BitStringCount.v; только мелкие —
H1CubicConstructivity.v, H1GeneralDegreeConstructivity.v, H1RationalDegreeUniform.v, BitString.v (их главные
утверждения — решающие процедуры и счёт записей — доказаны так, как названы). У RoleLimitSpecies.v
математическое ядро доказано, слова шире в трёх местах.

Самые весомые находки:
1. ThetaFromL2L3.v, `L2_L3_force_theta_one`: «θ=1 — теорема из L2+L3» — законов в формуле нет; θ² = 1 стоит
   посылкой, доказано «θ > 0 и θ² = 1 дают θ = 1».
2. ThetaFromL2L3.v, `sin2_is_deductive`: «вся цепь до sin²θ_W = 3/13 дедуктивна» — три конъюнкта из четырёх суть
   тождества со вписанными числами (`1 / 10 == 1 # 10`, `3 / 10 == 3 # 10`, 0,3/1,3 = 3/13).
3. ChiralityFromL2.v, `L2_implies_chirality` и `chirality_is_L2`: посылка-L2 отброшена (`intros _`),
   «chirality is L2» есть A -> A; вывода хиральности из непротиворечия в файле нет.
4. L2DiracSynthesis.v, `L2_to_dirac_chain` и `chain_each_step_necessary`: «цепь L2 → хиральность → спин → Дирак,
   каждый шаг необходим» — конъюнкция независимых вычислений (первый шаг — «1 < 2» со вписанной двойкой);
   необходимость и переходы формулами не выражены.
5. KnowledgeDistinctionGrounding.v, `claim_grounds_exclusion` и `knowable_not_yet_known`: «L4» — то же поле
   exclusive, что «L2», в каррированной записи; «познаваемо ≠ познано» — поле исчерпания плюс True.
6. DeterminacyAscent.v, `determinacy_ascent_height_is_omega` и `determinacy_ranks_unbounded`: «ординал-
   индексированный подъём» — omega = omega по определению и неограниченность натуральных чисел; рунги ординалом
   не занумерованы.
7. HierarchyDepthLadder.v, `level1_decision_is_LPO`: «этаж 1 = рунг LPO (genuine)» — A <-> A: вопрос этажа
   определён формулой LPO.
