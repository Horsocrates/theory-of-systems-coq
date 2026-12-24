# Database - cluster `smalldirs`

_Generated from `smalldirs.json` by `generate.ps1` - do not edit by hand; edit the JSON._

**50 files / 708 Qed.** Score distribution: s5=0 / s4=0 / s3=4 / s2=28 / s1=18 / s0=0

---

## #67 - `src/arrow/ArrowFromModes.v` - score 2 (new-framing)

**Arrow from modes over Q: arrow of time = compression**

- **Topic.** Counting modes above a cutoff, total modes, information loss, tracked entropy, a full state, all modes tracked = reversible, partial tracking = irreversible, minimal tracking loss, the arrow as compression, and entropy monotone.
- **Role.** Leaf of the arrow-of-time branch (parallels physics/ThermodynamicArrow). Self-contained.
- **Counts.** Qed 8 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, PeanoNat, Lqa
- **E/R/R.** _Elements:_ моды выше отсечки; отслеживаемая энтропия; потеря информации. _Roles:_ стрела времени = роль из потери информации (сжатия); полное отслеживание обратимо. _Rules:_ all_tracked_reversible; partial_tracked_irreversible; arrow_is_compression; entropy_monotone. _P4:_ конечное число мод над Q (Element); стрела времени = необратимость огрубления (сжатия).
- **Classical counterpart.** The thermodynamic arrow of time as monotone entropy from information loss / coarse-graining (tracking fewer modes) is standard; NEW only as the framing 'arrow = compression' over Q.
- **Tags.** arrow-of-time, compression, entropy, new-framing

**Lemmas (3):**

| name | kind | role |
|---|---|---|
| `count_above/total_modes/info_loss/tracked_entropy/full_state` | Fixpoint/Definition | счёт мод, потеря информации, энтропия |
| `all_modes_tracked/total_modes_full/all_tracked_reversible/partial_tracked_irreversible/minimal_tracking_loss` | Lemma | ★ полное=обратимо, частичное=необратимо |
| `arrow_is_compression/entropy_monotone/arrow_from_modes_synthesis` | Lemma/Theorem | ★ стрела = сжатие; энтропия монотонна |

**Key lemmas (deep):**

- **`arrow_is_compression`** - Стрела времени отождествлена со сжатием/огрублением: полное отслеживание мод обратимо, частичное (потеря информации) необратимо → монотонная энтропия. Содержательное переобрамление «стрела=сжатие» над Q (связь с crown/CompressionIsPhysics), не вывод. _(arrow-of-time, compression, irreversible, entropy)_

**Uniqueness - score 2 (new-framing).** Стрела времени из мод над Q: полное отслеживание обратимо, частичное (потеря информации) необратимо, стрела = сжатие, энтропия монотонна.
> _Caveat:_ Термодинамическая стрела из огрубления/потери информации стандартна; вклад — переобрамление «стрела=сжатие», не новый результат.

---

## #68 - `src/casimir_branch/CasimirConvergence.v` - score 1 (exposition)

**Casimir convergence over Q: energy density converges with mode count**

- **Topic.** Energy density, densities at C2/C4/C8, the density converging, the process at N=2/4/8, linear growth, and the Casimir coefficient.
- **Role.** Leaf of the casimir_branch (parallels experimental/CasimirProcess). Self-contained.
- **Counts.** Qed 10 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, Lqa; ToS: casimir_branch.CasimirFromGraph
- **E/R/R.** _Elements:_ плотность энергии; число мод. _Roles:_ плотность Казимира = роль-предел процесса по числу мод. _Rules:_ density_converges; linear_growth; casimir_coefficient. _P4:_ конечные плотности над Q (Element); плотность как сходящийся процесс.
- **Classical counterpart.** The Casimir energy density converging as the mode count grows is standard; here a small Q instance (densities at C2/C4/C8 converging).
- **Tags.** casimir, convergence, exposition

**Lemmas (2):**

| name | kind | role |
|---|---|---|
| `energy_density/density_C2/_C4/_C8/process_N2/_N4/_N8/casimir_coefficient` | Definition/Lemma | плотности, процесс, коэффициент |
| `density_converges/linear_growth/casimir_convergence_synthesis` | Lemma/Theorem | ★ плотность сходится |

**Key lemmas (deep):**

- **`density_converges`** - Плотность энергии Казимира сходится с ростом числа мод (C2→C4→C8) над Q — корректный сходящийся процесс. Стандартное содержание (ср. experimental/CasimirProcess). _(casimir, convergence, density)_

**Uniqueness - score 1 (exposition).** Сходимость Казимира над Q: плотность энергии сходится с числом мод.
> _Caveat:_ Сходимость плотности Казимира стандартна; Q-инстанс без нового содержания (см. experimental/CasimirProcess).

---

## #69 - `src/casimir_branch/CasimirFromGraph.v` - score 2 (new-framing)

**Casimir from a graph over Q: vacuum always finite, force from energy**

- **Topic.** Vacuum energy squared, squared frequencies at C2/C4/C8, vacuum energies, positivity, vacuum grows, the Casimir energy and force approximation, the C4-C2 and C8-C4 differences, and vacuum always finite.
- **Role.** Leaf of the casimir_branch (vacuum-finiteness framing). Self-contained. June 2026 wave-4 sweep: vacuous finiteness-shams (exists q, _ = q) replaced by the by-type finite-ratio form (num#den); see UNIQUENESS.md.
- **Counts.** Qed 11 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, Lqa
- **E/R/R.** _Elements:_ вакуумная энергия (квадраты частот); моды графа. _Roles:_ Казимир = роль-разность энергий; вакуум всегда конечен. _Rules:_ vacuum_always_finite; casimir_force_approx; vacuum_grows. _P4:_ конечные вакуумные энергии над Q (Element); «вакуум всегда конечен» — нет расходимости на графе.
- **Classical counterpart.** Casimir energy from vacuum modes (finite after regularization, force from energy difference) is standard; NEW only as the P4 framing 'vacuum always finite' over a graph.
- **Tags.** casimir, vacuum-finite, new-framing

**Lemmas (3):**

| name | kind | role |
|---|---|---|
| `vacuum_energy_sq/omega_sq_C4/_C2/_C8_approx/E_vac_C2/_C4/_C8` | Fixpoint/Definition/Lemma | вакуумная энергия, частоты June 2026 wave-4 sweep: vacuous finiteness-shams (exists q, _ = q) replaced by the by-type finite-ratio form (num#den); see UNIQUENESS.md. |
| `vacuum_positive_C4/vacuum_grows/vacuum_grows_more/casimir_energy/casimir_force_approx` | Lemma/Definition | вакуум растёт, сила Казимира June 2026 wave-4 sweep: vacuous finiteness-shams (exists q, _ = q) replaced by the by-type finite-ratio form (num#den); see UNIQUENESS.md. |
| `casimir_C4_C2/_C8_C4/vacuum_always_finite/_C8/casimir_from_graph_synthesis` | Lemma/Theorem | ★ вакуум всегда конечен June 2026 wave-4 sweep: vacuous finiteness-shams (exists q, _ = q) replaced by the by-type finite-ratio form (num#den); see UNIQUENESS.md. |

**Key lemmas (deep):**

- **`vacuum_always_finite`** - Вакуумная энергия на графе ВСЕГДА конечна (vacuum_always_finite_C8) — нет расходимости, сила Казимира из разности энергий. Перекликается с experimental/VacuumEnergy (там расходимость снимается регуляризацией; здесь граф конечен по построению). Вена-C-смежно. _(casimir, vacuum-finite, force)_

**Uniqueness - score 2 (new-framing).** Казимир из графа над Q: вакуумная энергия всегда конечна, сила Казимира из разности энергий мод.
> _Caveat:_ Энергия Казимира из вакуумных мод стандартна; вклад — графовая формулировка «вакуум всегда конечен», не новая физика.

---

## #90 - `src/cosmological/LambdaFromGraph.v` - score 2 (new-framing)

**Lambda from a graph over Q: no vacuum catastrophe (P4 resolves)**

- **Topic.** A vacuum density, densities at N=2/4/8 (all bounded), the density converging, no vacuum catastrophe, and 'P4 resolves'.
- **Role.** Leaf of the cosmological branch (vacuum-catastrophe dissolution, vein-C-adjacent). Self-contained.
- **Counts.** Qed 11 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, Lqa
- **E/R/R.** _Elements:_ плотность вакуума; число мод графа. _Roles:_ Lambda = роль-плотность вакуума; P4 как роль-разрешитель катастрофы. _Rules:_ density_bounded; density_converges; no_vacuum_catastrophe; P4_resolves. _P4:_ плотность вакуума ОГРАНИЧЕНА и сходится над Q (Element); катастрофа вакуума РАСТВОРЕНА — расходимости нет (вена C).
- **Classical counterpart.** The cosmological-constant (vacuum-catastrophe) problem is the huge mismatch between predicted and observed vacuum energy; NEW only as the P4 framing 'no vacuum catastrophe' over a graph — the vacuum density is bounded and converges (a process), so P4 dissolves the divergence.
- **Tags.** cosmological, vacuum-catastrophe, P4, new-framing

**Lemmas (3):**

| name | kind | role |
|---|---|---|
| `vacuum_density/density_2/_4/_8` | Definition/Lemma | плотность вакуума по N |
| `density_positive_concrete/density_bounded_2/_4/_8/density_converges` | Lemma | ★ плотность ограничена и сходится |
| `no_vacuum_catastrophe/P4_resolves/lambda_from_graph_synthesis` | Lemma/Theorem | ★ нет катастрофы вакуума; P4 разрешает |

**Key lemmas (deep):**

- **`no_vacuum_catastrophe`** - «Нет катастрофы вакуума»: плотность вакуума на графе ограничена и сходится (density_bounded, density_converges) → P4_resolves растворяет расходимость космологической постоянной. Вена-C-смежно: вакуум как конечный сходящийся процесс, не расходящийся объект. Модельное, но честно сформулированное растворение. _(vacuum-catastrophe, lambda, P4-resolves, vein-C)_

**Uniqueness - score 2 (new-framing).** Lambda из графа над Q: плотность вакуума ограничена/сходится, «нет катастрофы вакуума» (P4 разрешает) — вена-C-смежное растворение расходимости.
> _Caveat:_ Проблема космологической постоянной реальна; здесь графовая модель с конечной сходящейся плотностью — P4-переобрамление, не разрешение физической проблемы Lambda.

---

## #91 - `src/cosmology_ext/BigBangProcess.v` - score 2 (new-framing)

**Big Bang as a process over Q: no singularity, first distinction**

- **Topic.** Initial graph size/energy/density (all finite), density over time, an entropy proxy, no singularity, the big bang as the first distinction, density decreasing, entropy increasing, and the arrow from growth.
- **Role.** Leaf of the cosmology extension (vein-C-adjacent: no singular initial object). Self-contained.
- **Counts.** Qed 8 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, PeanoNat, Lqa
- **E/R/R.** _Elements:_ начальный граф (конечный размер/энергия/плотность). _Roles:_ Большой взрыв = первое различение (роль); рост графа как стрела времени. _Rules:_ no_singularity; initial_energy_finite; entropy_increases; arrow_from_growth. _P4:_ начальное состояние КОНЕЧНО (Element), не сингулярная точка; космология как процесс роста (role-limit).
- **Classical counterpart.** Big-Bang cosmology with finite initial conditions and increasing entropy is standard; NEW only as the P4 framing 'no singularity' — the big bang is the first distinction, the initial energy/density finite (a process, not a singular point).
- **Tags.** cosmology, big-bang, no-singularity, process, new-framing

**Lemmas (3):**

| name | kind | role |
|---|---|---|
| `initial_graph_size/initial_energy/initial_density/density_at/entropy_proxy` | Definition | начальные величины, плотность, энтропия |
| `no_singularity/big_bang_is_first_distinction/initial_density_positive/initial_energy_finite` | Theorem | ★ нет сингулярности; взрыв = первое различение |
| `density_decreases/entropy_increases/arrow_from_growth/big_bang_process_synthesis` | Theorem | плотность падает, энтропия растёт |

**Key lemmas (deep):**

- **`no_singularity`** - «Нет сингулярности»: начальная энергия/плотность КОНЕЧНЫ (initial_energy_finite), Большой взрыв = первое различение, а не сингулярная точка. Вена-C-смежно: космология как процесс роста графа, без расходящегося начального объекта. _(no-singularity, big-bang, process, vein-C)_

**Uniqueness - score 2 (new-framing).** Большой взрыв как процесс над Q: нет сингулярности (конечные начальные величины), взрыв = первое различение, стрела времени из роста графа.
> _Caveat:_ Конечные начальные условия и рост энтропии — стандартная космология; вклад — P4-формулировка «нет сингулярности», не новая космологическая модель.

---

## #92 - `src/cosmology_ext/DarkEnergy.v` - score 1 (exposition)

**Dark energy over Q: cosmological constant from vacuum, no fine tuning**

- **Topic.** Vacuum density, lambda from vacuum, matter density, total energy, expansion rate, lambda positive, inflation from a small graph, no fine tuning, vacuum dominates at large N.
- **Role.** Leaf of the cosmology extension. Self-contained.
- **Counts.** Qed 10 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, PeanoNat, Lqa
- **E/R/R.** _Elements:_ плотности вакуума/материи; Lambda. _Roles:_ Lambda = роль (тёмная энергия); вакуум доминирует при большом N. _Rules:_ lambda_positive; no_fine_tuning; vacuum_dominates_large_N. _P4:_ конечные плотности над Q (Element); расширение как роль-следствие.
- **Classical counterpart.** A cosmological constant from vacuum energy driving expansion is standard cosmology; here only a small Q instance ('no fine tuning', lambda positive, vacuum dominates at large N).
- **Tags.** cosmology, dark-energy, lambda, exposition

**Lemmas (3):**

| name | kind | role |
|---|---|---|
| `vacuum_density/lambda_from_vacuum/matter_density/total_energy/expansion_rate` | Definition | плотности, Lambda, расширение |
| `lambda_positive/lambda_value/inflation_from_small_graph/no_fine_tuning` | Theorem | ★ Lambda>0, без тонкой настройки |
| `lambda_monotone/expansion_rate_positive/vacuum_dominates_large_N/total_geq_vacuum/lambda_linear/dark_energy_synthesis` | Theorem | вакуум доминирует, расширение |

**Key lemmas (deep):**

- **`no_fine_tuning`** - Lambda положительна без тонкой настройки в этой графовой модели — модельное утверждение над Q, не разрешение реальной проблемы космологической постоянной (ср. cosmological/LambdaFromGraph). Иллюстративно. _(dark-energy, lambda, no-fine-tuning)_

**Uniqueness - score 1 (exposition).** Тёмная энергия над Q: положительная Lambda из вакуума, без тонкой настройки, вакуум доминирует при большом N.
> _Caveat:_ Космологическая постоянная из вакуума стандартна; графовый Q-инстанс иллюстративен, не разрешение проблемы Lambda.

---

## #93 - `src/cosmology_ext/ExpandingGraph.v` - score 1 (exposition)

**Expanding graph over Q: Hubble proxy, matter dilutes, vacuum dominates late**

- **Topic.** A Hubble proxy, cosmological matter/vacuum/total densities, positive expansion, matter dilutes, vacuum constant, dark energy dominates late while matter dominates early, and vacuum fraction grows.
- **Role.** Leaf of the cosmology extension. Self-contained.
- **Counts.** Qed 10 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, PeanoNat, Lqa
- **E/R/R.** _Elements:_ плотности материи/вакуума; параметр Хаббла. _Roles:_ расширение = роль; материя разбавляется, вакуум постоянен. _Rules:_ matter_dilutes; vacuum_constant; dark_energy_dominates_late. _P4:_ конечные плотности над Q (Element); расширение как процесс.
- **Classical counterpart.** An expanding universe with matter diluting and vacuum/dark energy dominating late is standard FRW cosmology; here only a small Q instance with a Hubble proxy.
- **Tags.** cosmology, expansion, hubble, exposition

**Lemmas (3):**

| name | kind | role |
|---|---|---|
| `hubble/matter_density_cosm/vacuum_density_cosm/total_density_cosm` | Definition | Хаббл, плотности |
| `expansion_positive/matter_dilutes/vacuum_constant/dark_energy_dominates_late/matter_dominates_early` | Theorem | ★ материя разбавляется, вакуум доминирует поздно |
| `hubble_concrete/total_density_100/_2/vacuum_fraction_grows/expanding_graph_synthesis` | Theorem | доля вакуума растёт |

**Key lemmas (deep):**

- **`dark_energy_dominates_late`** - Материя разбавляется, вакуум постоянен → тёмная энергия доминирует на поздних временах — корректная FRW-картина над Q. Стандартная космология, без нового результата. _(expansion, dark-energy, dilution)_

**Uniqueness - score 1 (exposition).** Расширяющийся граф над Q: Хаббл, материя разбавляется, вакуум доминирует поздно, доля вакуума растёт.
> _Caveat:_ Разбавление материи и позднее доминирование тёмной энергии — стандартная FRW-космология; Q-инстанс без нового содержания.

---

## #95 - `src/crown/BornIsParseval.v` - score 2 (new-framing)

**Born is Parseval over Q: probability = spectral fraction = normalization**

- **Topic.** Sum of squares, a normalized state, Born probability at a mode, the Born total, a spectral fraction, energy above a cutoff, compression error, measurement miss, a normalized example, Born = spectral fraction, Born sums to one, Parseval is normalization, and compression-error = measurement-miss.
- **Role.** Leaf of the crown branch (the Born<->Parseval identity). Self-contained.
- **Counts.** Qed 13 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, PeanoNat, Bool, Lqa
- **E/R/R.** _Elements:_ нормированное состояние; вероятности Борна; спектральная доля. _Roles:_ правило Борна = роль = равенство Парсеваля = нормировка. _Rules:_ born_equals_spectral; parseval_is_normalization; error_equals_miss. _P4:_ конечные суммы квадратов над Q (Element); Борн ≡ Парсеваль ≡ нормировка — точное тождество.
- **Classical counterpart.** That the Born rule equals Parseval's identity (probabilities = squared amplitudes summing to the norm) is a known observation in QM/signal processing; here an exact Q instance making 'Born = Parseval = normalization' explicit, with measurement-miss = compression-error.
- **Tags.** crown, born-rule, parseval, new-framing

**Lemmas (3):**

| name | kind | role |
|---|---|---|
| `sum_sq/normalized_state/born_prob_at/born_total/spectral_fraction/energy_above/compression_error/measurement_miss` | Fixpoint/Definition | квадраты, Борн, спектральная доля |
| `psi_35_45/psi_normalized/psi_is_normalized/born_mode0/born_mode1/spectral_mode0/spectral_mode1` | Definition/Lemma | пример, значения Борна/спектра |
| `born_equals_spectral/born_sums_to_one/parseval_is_normalization/comp_error_M1/meas_miss_M1/error_equals_miss/born_is_parseval_synthesis` | Theorem/Lemma | ★ Борн=Парсеваль=нормировка; ошибка=промах |

**Key lemmas (deep):**

- **`parseval_is_normalization`** - Правило Борна ≡ тождество Парсеваля ≡ нормировка состояния — одно равенство квадратов амплитуд, точно над Q. Плюс compression_error = measurement_miss: спектральная доля выше отсечки = вероятность «промаха» измерения. Аккуратное тождество-наблюдение (вена-C-смежно: измерение=сжатие), не новый результат. _(born-parseval, normalization, identity)_

**Uniqueness - score 2 (new-framing).** Борн = Парсеваль = нормировка над Q (одно тождество квадратов амплитуд); ошибка сжатия = промах измерения.
> _Caveat:_ Связь Борна и Парсеваля известна в КМ/обработке сигналов; вклад — явное Q-тождество и отождествление ошибка-сжатия=промах, не новый результат.

---

## #96 - `src/crown/CompressionIsPhysics.v` - score 1 (exposition)

**Compression as a physical process over Q: the dictionary as a reading (framing)**

- **Topic.** Compression as a process, compression = physical process, physics energy = compression energy, physics spectrum = compression spectrum, sound and light same type, all four same N, and resolution levels.
- **Role.** Leaf of the crown branch (the compression<->physics framing). Self-contained.
- **Counts.** Qed 7 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, PeanoNat, Bool, Lqa; ToS: foundation.PhysicalProcess
- **E/R/R.** _Elements:_ процесс сжатия как PhysicalProcess; энергия/спектр. _Roles:_ сжатие = роль-процесс = физический процесс (отождествление). _Rules:_ compression_is_pp; energy_is_energy; physics_spectrum=compression_spectrum. _P4:_ конечные соответствия над Q (Element); отождествление-переобрамление.
- **Classical counterpart.** The analogy between data compression and physical mode truncation (same energy/spectrum) is a framing; here compression is taken as a PhysicalProcess over Q; the dictionary is a table of readings in the header.
- **Tags.** crown, compression, framing, exposition

**Lemmas (3):**

| name | kind | role |
|---|---|---|
| `compression_process/compression_is_pp` | Definition/Lemma | ★ сжатие как физический процесс |
| `physics_energy/compression_energy/energy_is_energy/physics_spectrum/compression_spectrum/sound_and_light_same_type` | Definition/Lemma | энергия=энергия, спектр=спектр |
| `all_four_same_N/resolution/half_resolution/full_resolution/compression_is_physics_synthesis` | Lemma/Definition/Theorem | уровни разрешения |

**Key lemmas (deep):**

- **`compression_is_pp`** - Сжатие отождествлено с физическим процессом через словарь (энергия=энергия, спектр=спектр) — переобрамление-аналогия над Q, не вывод. Иллюстративно (связь с crown/BornIsParseval). _(compression, physics, framing)_

**Uniqueness - score 1 (exposition).** Словарь «сжатие = физика» над Q: энергия/спектр совпадают, звук и свет одного типа.
> _Caveat:_ Аналогия сжатие↔усечение мод — переобрамление, не вывод; словарь — таблица чтения в шапке файла. Запись CPDictionary из шести полей True, определение the_dictionary и лемма dictionary_complete сняты 19.12.2026.

---

## #120 - `src/decoherence/DecoherenceFromModes.v` - score 1 (exposition)

**Decoherence from modes over Q: off-diagonal decay, diagonal preserved**

- **Topic.** A power helper, a decohere step, coherence after steps, no decoherence without coupling, full coupling instant, partial decoherence monotone, the diagonal element preserved, and n-step decay.
- **Role.** Leaf of the decoherence branch (parallels physics/Decoherence). Self-contained.
- **Counts.** Qed 13 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, Lqa
- **E/R/R.** _Elements:_ когерентность; вне-диагональные элементы; связь. _Roles:_ декогеренция = роль-затухание вне-диагонали; диагональ сохраняется. _Rules:_ no_coupling_no_decoherence; full_coupling_instant; diagonal_preserved. _P4:_ конечные шаги затухания над Q (Element); декогеренция как процесс затухания вне-диагонали.
- **Classical counterpart.** Decoherence as exponential decay of off-diagonal density-matrix elements (diagonal preserved, rate from coupling) is standard open-quantum-systems theory; here a small Q instance.
- **Tags.** decoherence, open-system, exposition

**Lemmas (3):**

| name | kind | role |
|---|---|---|
| `qpow/_0/_1/decohere_step/coherence_after` | Fixpoint/Lemma/Definition | шаг декогеренции, когерентность |
| `no_coupling_no_decoherence/no_coupling_after_3/_preserves/full_coupling_instant/_after_1/partial_step1/_step2/partial_monotone` | Lemma | ★ нет связи — нет декогеренции; полная — мгновенно |
| `diagonal_element/diagonal_preserved/n_step_decay/decoherence_from_modes_synthesis` | Definition/Lemma/Theorem | ★ диагональ сохраняется, n-шаговое затухание |

**Key lemmas (deep):**

- **`diagonal_preserved`** - Декогеренция гасит вне-диагональные элементы (n_step_decay), сохраняя диагональ — корректная картина открытой квантовой системы над Q. Стандартное содержание. _(decoherence, off-diagonal, diagonal-preserved)_

**Uniqueness - score 1 (exposition).** Декогеренция из мод над Q: затухание вне-диагонали, диагональ сохраняется, скорость из связи.
> _Caveat:_ Декогеренция как затухание вне-диагонали — стандартная теория открытых систем; Q-инстанс без нового содержания.

---

## #121 - `src/decoherence/DecoherenceSynthesis.v` - score 1 (exposition)

**Decoherence synthesis over Q: decoherence is damping (summary)**

- **Topic.** Decoherence rate from coupling, stronger coupling = faster decay, trace preserved, irreversible, decoherence connects to damping, and decoherence is damping.
- **Role.** Summary node of the decoherence branch. Self-contained.
- **Counts.** Qed 7 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, Lqa; ToS: decoherence.DecoherenceFromModes
- **E/R/R.** _Elements:_ скорость декогеренции; связь; затухание. _Roles:_ узел-синтез: декогеренция = затухание. _Rules:_ decoherence_irreversible; decoherence_preserves_trace; decoherence_is_damping. _P4:_ агрегатор (Element); декогеренция отождествлена с затуханием.
- **Classical counterpart.** That decoherence is irreversible, trace-preserving and identifiable with damping (rate from coupling) is standard; here a 7-lemma summary.
- **Tags.** decoherence, summary, exposition

**Lemmas (2):**

| name | kind | role |
|---|---|---|
| `decoherence_rate_from_coupling/stronger_coupling_faster_decay/decoherence_preserves_trace` | Lemma | скорость из связи, след сохраняется |
| `decoherence_irreversible/decoherence_connects_to_damping/decoherence_grand_synthesis/decoherence_is_damping` | Lemma/Theorem | ★ декогеренция = затухание, необратима |

**Key lemmas (deep):**

- **`decoherence_is_damping`** - Узел-синтез: декогеренция отождествлена с затуханием (необратима, сохраняет след). Собственной уникальности нет — агрегатор. _(summary, decoherence, damping)_

**Uniqueness - score 1 (exposition).** Сводка декогеренции над Q: декогеренция = затухание, необратима, сохраняет след.
> _Caveat:_ Узел-агрегатор; стандартные свойства декогеренции без нового результата.

---

## #128 - `src/entanglement/EntanglementFromModes.v` - score 2 (methods)

**Entanglement from modes over Q: Bell is rank-2, determinant witness**

- **Topic.** Product states, a matrix element, the 2x2 determinant, rank-1 vs entangled, a Bell state, product states have zero determinant (separable), the Bell determinant nonzero (entangled), Schmidt rank 2x2, and product = rank 1, Bell = rank 2.
- **Role.** Leaf of the entanglement branch (parallels physics/Entanglement). Self-contained.
- **Counts.** Qed 10 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, Lqa
- **E/R/R.** _Elements:_ состояния (произведение/Белл); 2x2 определитель. _Roles:_ запутанность = роль-нефакторизуемость; det как роль-свидетель сепарабельности. _Rules:_ product_separable; bell_entangled; schmidt_rank_bell=2. _P4:_ конечные 2x2 состояния над Q (Element); запутанность = ненулевой определитель.
- **Classical counterpart.** Entanglement as non-factorizability (a Bell state is rank-2 / not a product, Schmidt rank), with the 2x2 determinant as a separability witness, is standard QM; here an exact Q instance.
- **Tags.** entanglement, bell, schmidt-rank, methods

**Lemmas (3):**

| name | kind | role |
|---|---|---|
| `ProductState/mat_elem/det2/is_rank1/is_entangled/bell_state/product_00/product_plus` | Definition | состояния, определитель, ранг |
| `bell_det/bell_not_rank1/bell_entangled/product_00_det/product_separable/product_plus_det/product_plus_separable` | Lemma | ★ Белл запутан (det≠0), произведение сепарабельно |
| `schmidt_rank_2x2/schmidt_rank_product/schmidt_rank_bell/entanglement_from_modes_synthesis` | Definition/Lemma/Theorem | ★ ранг Шмидта: произведение=1, Белл=2 |

**Key lemmas (deep):**

- **`bell_entangled`** - Состояние Белла имеет ненулевой 2x2 определитель (ранг Шмидта 2) → запутано, тогда как произведение сепарабельно (det=0) — точный определительный критерий запутанности над Q. Стандартная картина. _(entanglement, bell, schmidt-rank, determinant)_

**Uniqueness - score 2 (methods).** Запутанность из мод над Q: Белл = ранг 2 (det≠0), произведение сепарабельно (det=0), определитель как свидетель.
> _Caveat:_ Запутанность как нефакторизуемость/ранг Шмидта классична; вклад — точный 2x2 Q-критерий, не новый результат.

---

## #129 - `src/entanglement/EntanglementSynthesis.v` - score 1 (exposition)

**Entanglement synthesis over Q: determinant is a witness (summary)**

- **Topic.** Partial entanglement (determinant, entangled), nearly-separable states (small determinant, separable), observation collapses, and the determinant as a witness.
- **Role.** Summary node of the entanglement branch. Self-contained.
- **Counts.** Qed 7 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, Lqa; ToS: entanglement.EntanglementFromModes
- **E/R/R.** _Elements:_ частично запутанные/почти сепарабельные состояния; определитель. _Roles:_ узел-синтез: det = свидетель запутанности. _Rules:_ partial_ent_entangled; nearly_sep_separable; det_is_witness. _P4:_ агрегатор (Element); определитель как непрерывный свидетель.
- **Classical counterpart.** That the determinant witnesses entanglement (partial entanglement, nearly-separable states, observation collapses) is standard; here a 7-lemma summary.
- **Tags.** entanglement, summary, exposition

**Lemmas (2):**

| name | kind | role |
|---|---|---|
| `partial_ent/_det/_entangled/nearly_sep/_det/_separable` | Definition/Lemma | частичная запутанность, почти сепарабельность |
| `observation_collapses/det_is_witness/entanglement_grand_synthesis` | Lemma/Theorem | ★ det = свидетель; наблюдение коллапсирует |

**Key lemmas (deep):**

- **`det_is_witness`** - Узел-синтез: определитель — непрерывный свидетель запутанности (от почти-сепарабельных до сильно запутанных). Собственной уникальности нет — агрегатор EntanglementFromModes. _(summary, entanglement, witness)_

**Uniqueness - score 1 (exposition).** Сводка запутанности над Q: определитель как свидетель, наблюдение коллапсирует.
> _Caveat:_ Узел-агрегатор; определитель-свидетель уже доказан в EntanglementFromModes.

---

## #132 - `src/error_correction/CodeFromGraph.v` - score 1 (exposition)

**Codes from a graph over Q: repetition/Hamming, rate, distance, Singleton**

- **Topic.** Repetition and Hamming code sizes/data/rate, Hamming distance, a general code distance, repetition detects 1 error, Hamming has a better rate, bounded rates, positive distance, a compression-error-correction duality, redundancy, and the Singleton bound.
- **Role.** Leaf of the error-correction branch. Self-contained.
- **Counts.** Qed 10 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, PeanoNat, Lqa
- **E/R/R.** _Elements:_ коды (повторения/Хэмминга); скорость/расстояние. _Roles:_ код = роль-защита; расстояние/скорость как роли-параметры. _Rules:_ hamming_better_rate; singleton_bound_hamming; compression_ec_duality. _P4:_ конечные коды над Q (Element); скорость/расстояние вычислимы.
- **Classical counterpart.** Repetition/Hamming codes, code rate/distance, the Singleton bound and a compression-duality are standard coding theory; here a small Q instance ('codes from a graph').
- **Tags.** error-correction, coding, singleton, methods

**Lemmas (3):**

| name | kind | role |
|---|---|---|
| `repetition_code_size/_data/_rate/hamming_code_size/_data/_rate/hamming_distance/code_distance_gen` | Definition | коды, скорость, расстояние |
| `repetition_detects_1/hamming_better_rate/rate_bounded/distance_positive` | Theorem | ★ Хэмминг лучше по скорости |
| `compression_ec_duality/rates_positive/hamming_redundancy/singleton_bound_hamming/rate_ordering/code_from_graph_synthesis` | Theorem | ★ дуальность сжатие/ECC, граница Синглтона |

**Key lemmas (deep):**

- **`compression_ec_duality`** - Дуальность сжатия и коррекции ошибок (rate vs distance) над Q + граница Синглтона — корректная картина теории кодирования. Связь с crown/CompressionIsPhysics. Стандартное содержание. _(coding, singleton, compression-duality)_

**Uniqueness - score 1 (exposition).** Сравнения вписанных чисел двух кодов (повторение и Хэмминг): скорости 1/3 и 4/7, расстояние 3, граница Синглтона на этих числах. Сами коды и графы в файле не заданы.
> _Caveat:_ Коды Хэмминга и граница Синглтона — учебная теория кодирования; вклад — Q-инстанс, не новый результат.

---

## #133 - `src/error_correction/ModeProtection.v` - score 1 (exposition)

**Mode protection over Q: rate-distance tradeoff**

- **Topic.** Boundary overlap, code distance/rate, distance as a rational, low modes protected, more redundancy = more protection, the rate-distance tradeoff, protection monotone, bounded overlap, and positive distance.
- **Role.** Leaf of the error-correction branch. Self-contained.
- **Counts.** Qed 10 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, PeanoNat, Lqa
- **E/R/R.** _Elements:_ перекрытие границы; расстояние/скорость кода. _Roles:_ защита мод = роль; компромисс скорость-расстояние. _Rules:_ more_redundancy_more_protection; rate_distance_tradeoff; protection_monotone. _P4:_ конечные параметры кода над Q (Element); защита растёт с избыточностью.
- **Classical counterpart.** The code rate-distance tradeoff (more redundancy = more protection) is standard coding theory; here a small Q instance about protecting low modes.
- **Tags.** error-correction, rate-distance, exposition

**Lemmas (3):**

| name | kind | role |
|---|---|---|
| `boundary_overlap/code_distance/code_rate/distance_as_Q` | Definition | перекрытие, расстояние, скорость |
| `low_modes_protected/more_redundancy_more_protection/rate_distance_tradeoff/protection_monotone` | Theorem | ★ компромисс скорость-расстояние |
| `overlap_bounded/zero_overlap/full_overlap/rate_bounded/distance_positive_3_8/mode_protection_synthesis` | Theorem | ограниченность перекрытия |

**Key lemmas (deep):**

- **`rate_distance_tradeoff`** - Компромисс между скоростью кода и расстоянием (больше избыточности → больше защиты) над Q — стандартная картина ECC. Уникальности нет. _(rate-distance, protection)_

**Uniqueness - score 1 (exposition).** Защита мод над Q: компромисс скорость-расстояние, больше избыточности — больше защиты.
> _Caveat:_ Компромисс скорость-расстояние — учебная теория кодирования; Q-инстанс без нового содержания.

---

## #151 - `src/extraction/GapCertificate.v` - score 2 (methods)

**Gap certificate over Q: certified-positive mass gap with decreasing error**

- **Topic.** A certificate guaranteeing the gap is positive and improves, a strictly decreasing error bound (3-step example), universality over beta, the gap always above epsilon, multi-beta positivity, convergence, and an interval bracket.
- **Role.** Certified-numerics leaf bridging the gauge mass-gap to OCaml extraction (with GapCompute/GapExtraction). Self-contained.
- **Counts.** Qed 13 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa; ToS: SeriesConvergence; ToS: gauge.CharacterTransfer; ToS: gauge.TransferMatrixProof; ToS: gauge.SpectralGapCorrect; ToS: gauge.ProcessMassGap; ToS: extraction.GapCompute
- **E/R/R.** _Elements:_ сертификат зазора; убывающая граница ошибки. _Roles:_ сертификат = роль-гарантия положительности зазора. _Rules:_ cert_guarantees_positive; error_bound_strict_decrease; gap_always_above_eps. _P4:_ конечный вычислимый сертификат над Q (Element); зазор как role-limit с гарантированной нижней границей.
- **Classical counterpart.** A computable certificate with a strictly-decreasing error bound guaranteeing a positive limit is a standard interval-arithmetic / certified-numerics device; here applied over Q to the Yang-Mills mass gap.
- **Tags.** extraction, mass-gap, certificate, methods

**Lemmas (3):**

| name | kind | role |
|---|---|---|
| `cert_guarantees_positive/cert_improves/error_bound_strict_decrease/error_bound_3steps` | Theorem/Lemma | ★ сертификат гарантирует положительность |
| `cert_pmg_universal/gap_always_above_eps/multi_beta_gap_pos/gap_converges` | Lemma | универсальность по beta, зазор > eps |
| `gap_upper_bound/gap_in_interval/error_at_0/_5/_10` | Lemma | интервальная скобка зазора |

**Key lemmas (deep):**

- **`gap_always_above_eps`** - Сертификат гарантирует, что масс-зазор всегда выше epsilon с убывающей границей ошибки — сертифицированная нижняя оценка зазора (role-limit) над Q, готовая к извлечению. Привязка к gauge/ массовому зазору. _(mass-gap, certificate, positive)_

**Uniqueness - score 2 (methods).** Сертификат масс-зазора над Q: гарантированная положительность с убывающей границей ошибки, универсальность по beta, интервальная скобка.
> _Caveat:_ Сертифицированные интервальные оценки — стандартная техника; вклад — применение к YM масс-зазору с извлечением, не новый численный метод.

---

## #152 - `src/extraction/GapCompute.v` - score 2 (methods)

**Gap compute over Q: the mass gap as a certified Cauchy computation**

- **Topic.** A compute_gap function (nonneg, equals the process, positive at beta=1), a quarter-power error bound (nonneg, telescoping, strong/valid/abs), Cauchy step, lower bound, monotonicity, and a gap certificate from the process.
- **Role.** Computational core of the extraction branch (mass gap). Self-contained.
- **Counts.** Qed 25 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa; ToS: SeriesConvergence; ToS: gauge.CharacterTransfer; ToS: gauge.TransferMatrixProof; ToS: gauge.SpectralGapCorrect; ToS: gauge.ProcessMassGap
- **E/R/R.** _Elements:_ compute_gap; граница ошибки (степени 1/4). _Roles:_ вычисление зазора = роль-процесс; граница ошибки как роль-контроль. _Rules:_ compute_gap_eq_process; error_bound_quarter; compute_gap_cauchy_step. _P4:_ каждый шаг вычисления конечен над Q (Element); зазор = Cauchy-процесс с телескопической границей.
- **Classical counterpart.** Computing a Cauchy-convergent quantity with a telescoping/geometric (quarter-power) error bound is standard certified numerics; here applied over Q to the mass gap.
- **Tags.** extraction, mass-gap, compute, methods

**Lemmas (3):**

| name | kind | role |
|---|---|---|
| `compute_gap/_beta1_M0/_nonneg/_eq_process/_pos/_beta1_M1/_beta1_M2` | Definition/Lemma | ★ compute_gap = процесс, положителен |
| `error_bound/_nonneg/_quarter/_0/_1/_2/step_le_error_bound/compute_gap_cauchy_step/_lower_bound/_monotone/qpow_quarter_le/_telescoping/_diff_nonneg/step_eq_error_diff/error_bound_strong/_valid/_abs` | Definition/Lemma/Theorem | ★ граница ошибки (1/4), Cauchy-шаг |
| `GapCertificate/cert_value_positive/try_certify/cert_from_pmg/cert_pmg_valid/gap_minus_small_error/cert_beta1_pmg` | Record/Lemma/Definition | сертификат из процесса |

**Key lemmas (deep):**

- **`compute_gap_eq_process`** - Вычислимая функция compute_gap СОВПАДАЕТ с процессом масс-зазора и Cauchy-сходится с телескопической границей ошибки (степени 1/4) — делает зазор исполнимо вычислимым над Q с гарантией. Питает извлечение в OCaml. _(mass-gap, compute, cauchy, error-bound)_

**Uniqueness - score 2 (methods).** Вычисление масс-зазора над Q: compute_gap = процесс, Cauchy-сходимость с телескопической границей ошибки (1/4), сертификат из процесса.
> _Caveat:_ Cauchy-вычисление с геометрической границей ошибки стандартно; вклад — применение к YM масс-зазору с извлечением, не новый метод.

---

## #153 - `src/extraction/GapExtraction.v` - score 2 (methods)

**Gap extraction over Q: an OCaml-ready certified gap calculator**

- **Topic.** A gap calculator and certified gap, calculator values/error/nonneg/positive/consistency at beta=1, and extraction-ready compute/error/calc with exact arithmetic.
- **Role.** Extraction wrapper of the mass-gap branch (OCaml-ready). Self-contained. Dec 2026: the aborted attempt gap_calculator_consistent is removed from the file (decision 540-A of 2026-12-23); earlier mentions of Abort in this record describe the state before that.
- **Counts.** Qed 9 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa, Extraction; ToS: SeriesConvergence; ToS: gauge.CharacterTransfer; ToS: gauge.TransferMatrixProof; ToS: gauge.SpectralGapCorrect; ToS: gauge.ProcessMassGap; ToS: extraction.GapCompute; ToS: extraction.GapCertificate
- **E/R/R.** _Elements:_ калькулятор зазора; сертифицированный зазор. _Roles:_ извлекаемая обёртка = роль (OCaml); точная Q-арифметика. _Rules:_ extraction_ready_compute; exact_arithmetic. _P4:_ конечный извлекаемый калькулятор над Q (Element); точная арифметика без вещественных чисел.
- **Classical counterpart.** Wrapping a certified computation as an extractable calculator with exact rational arithmetic is standard program extraction; here for the mass gap.
- **Tags.** extraction, mass-gap, ocaml, methods

**Lemmas (3):**

| name | kind | role |
|---|---|---|
| `gap_calculator/certified_gap/gap_calculator_beta1_M0/_error/_nonneg/_pos/_consistent/_beta1_error` | Definition/Theorem | ★ калькулятор зазора, согласованность |
| `gap_calculator_error` | Lemma |  |
| `extraction_ready_compute/_error/_calc/exact_arithmetic` | Lemma | ★ готово к извлечению, точная арифметика |

**Key lemmas (deep):**

- **`extraction_ready_calc`** - Калькулятор масс-зазора готов к извлечению в OCaml с точной рациональной арифметикой — делает сертифицированный зазор исполнимой программой. Чисто инфраструктурная обёртка над GapCompute. _(extraction, mass-gap, ocaml, exact)_

**Uniqueness - score 2 (methods).** Извлекаемый калькулятор масс-зазора над Q: готов к экспорту в OCaml с точной рациональной арифметикой.
> _Caveat:_ Извлечение сертифицированных вычислений стандартно; вклад — обёртка для YM масс-зазора, не новый метод.

---

## #548 - `src/gravity/CurvatureFromGraph.v` - score 2 (methods)

**Curvature from a graph over Q: Forman curvature, handshaking, mass creates curvature**

- **Topic.** Average degree, curvature at a vertex, scalar curvature, cycle-4 vs dense degrees, regular = flat, mass creates curvature, total curvature zero on a 4-cycle, denser = more curved, deficit = negative curvature, curvature detects inhomogeneity, and the handshaking lemma.
- **Role.** Leaf of the gravity branch (discrete curvature). Self-contained.
- **Counts.** Qed 15 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, PeanoNat, Lqa
- **E/R/R.** _Elements:_ степени вершин; кривизна; скалярная кривизна. _Roles:_ кривизна = роль из степеней; масса как роль-источник кривизны. _Rules:_ regular_flat; mass_creates_curvature; handshaking_cycle4. _P4:_ конечный граф над Q (Element); кривизна = дискретная функция степеней.
- **Classical counterpart.** Discrete (Forman/combinatorial) curvature from degrees, the handshaking lemma and curvature detecting inhomogeneity are standard discrete differential geometry; here a small Q instance ('mass creates curvature').
- **Tags.** gravity, curvature, forman, methods

**Lemmas (3):**

| name | kind | role |
|---|---|---|
| `sum_Q/avg_degree/curvature_at/curvatures/scalar_curvature/cycle4_degrees/dense_degrees/fold_left_Qplus_shift/_acc/sum_Q_cons` | Definition/Lemma | степени, кривизна, скаляр |
| `regular_flat/mass_creates_curvature/total_curvature_zero_cycle4/_dense/denser_more_curved` | Theorem | ★ регулярный=плоский; масса создаёт кривизну |
| `avg_degree_regular/_dense_gt_2/deficit_negative_curvature/curvature_detects_inhomogeneity/handshaking_cycle4/_dense/curvature_from_graph_synthesis` | Theorem | ★ дефицит=отрицательная кривизна; handshaking |

**Key lemmas (deep):**

- **`mass_creates_curvature`** - Регулярный граф плоский, неоднородность степеней (масса) создаёт кривизну (Forman/комбинаторную) над Q; total_curvature_zero на 4-цикле = дискретный Гаусс-Бонне-отголосок, handshaking как сумма степеней. Корректная дискретная геометрия, переобрамляющая «массу→кривизну». _(curvature, forman, handshaking, gravity)_

**Uniqueness - score 2 (methods).** Кривизна из графа над Q: Forman-кривизна из степеней, регулярный=плоский, масса создаёт кривизну, handshaking, дефицит=отрицательная кривизна.
> _Caveat:_ Дискретная кривизна (Forman) и handshaking — стандартная дискретная геометрия; вклад — Q-инстанс «масса→кривизна», не новый результат.

---

## #549 - `src/gravity/GeodesicDeviation.v` - score 1 (exposition)

**Geodesic deviation over Q: curvature shortens, gravitational redshift (analogy)**

- **Topic.** Geodesic length along a path vs a cycle, metric deviation, a frequency ratio, flat geodesic, the cycle shorter, zero deviation when flat, curvature shortens, the local equivalence principle, gravitational redshift, and no shift at equal curvature.
- **Role.** Leaf of the gravity branch (geodesics/redshift analogy). Self-contained.
- **Counts.** Qed 14 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, PeanoNat, Lqa
- **E/R/R.** _Elements:_ длины геодезических; метрическое отклонение; частотное отношение. _Roles:_ кривизна = роль-укорачиватель; красное смещение как роль. _Rules:_ curvature_shortens; gravitational_redshift; equivalence_principle_local. _P4:_ конечные длины путей над Q (Element); геодезическая аналогия, не вывод ОТО.
- **Classical counterpart.** Geodesic deviation, gravitational redshift and the local equivalence principle are GR; here only a small graph analogy (curvature shortens, redshift, no shift at equal curvature).
- **Tags.** gravity, geodesic, redshift, exposition
- **Notes.** 24.12.2026 (ответ автора на вопрос 602-А): сюда перенесены из `src/geometry/DiscreteGeodesicsGravity.v` шесть лемм о определениях этого файла (`zero_deviation_any_number`, `deviation_opposite_sign`, `self_distance_zero_any`, `path_length_truncated`, `freq_ratio_is_linear`, `freq_ratio_reverse`), без изменений; доказательств 14.

**Lemmas (9):**

| name | kind | role |
|---|---|---|
| `geodesic_length_path/_cycle/metric_deviation/freq_ratio` | Definition | длины, отклонение, частота |
| `flat_geodesic/cycle_shorter/zero_deviation_flat/curvature_shortens` | Theorem | ★ кривизна укорачивает геодезическую |
| `equivalence_principle_local/gravitational_redshift/no_shift_equal_curvature/geodesic_deviation_synthesis` | Theorem | красное смещение, эквивалентность |
| `zero_deviation_any_number` | Lemma | Аудит: metric_deviation a a равно нулю для любого числа по определению разности |
| `deviation_opposite_sign` | Lemma | Аудит: metric_deviation 3 4 строго положительно (противоположный знак утверждению о сокращении длины) |
| `self_distance_zero_any` | Lemma | Аудит: нулевое расстояние от вершины до самой себя в путевом и циклическом графах GeodesicDeviation |
| `path_length_truncated` | Lemma | Аудит: geodesic_length_path на nat является усечённым вычитанием и даёт 0 от 4 до 0 |
| `freq_ratio_is_linear` | Lemma | Аудит: отношение частот freq_ratio в GeodesicDeviation есть линейная функция 1 + (a - b)/10 |
| `freq_ratio_reverse` | Lemma | Аудит: перестановка аргументов в freq_ratio меняет красное смещение на синее (< 1) |

**Key lemmas (deep):**

- **`curvature_shortens`** - Кривизна укорачивает геодезическую, даёт красное смещение; нет смещения при равной кривизне — графовая аналогия ОТО над Q, не вывод. Иллюстративно. _(geodesic, redshift, curvature, analogy)_

**Uniqueness - score 1 (exposition).** Геодезическое отклонение над Q: кривизна укорачивает геодезическую, красное смещение, локальный принцип эквивалентности.
> _Caveat:_ Геодезическое отклонение и красное смещение — ОТО; графовая Q-аналогия иллюстративна, не вывод.

---

## #553 - `src/information/InformationFromModes.v` - score 2 (methods)

**Information from modes over Q: purity, linear entropy, entropy ordering**

- **Topic.** Sum of squared probabilities, sum of probabilities, purity, linear entropy, a pure state (purity 1, zero entropy), a uniform state (max entropy), a partial state, mixed = higher entropy, uniform = max entropy, the entropy ordering, and purity one for pure.
- **Role.** Leaf of the information branch. Self-contained.
- **Counts.** Qed 11 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, Lqa
- **E/R/R.** _Elements:_ вероятности; чистота; линейная энтропия. _Roles:_ энтропия = роль-мера смешанности; чистота как роль. _Rules:_ pure_zero_entropy; uniform_max_entropy; entropy_ordering. _P4:_ конечные распределения над Q (Element); энтропия/чистота вычислимы точно.
- **Classical counterpart.** Purity, linear entropy and the entropy ordering (pure < partial < uniform/maximal) are standard quantum information; here an exact Q instance.
- **Tags.** information, entropy, purity, methods

**Lemmas (3):**

| name | kind | role |
|---|---|---|
| `sum_sq_probs/sum_probs/purity/linear_entropy` | Fixpoint/Definition | чистота, линейная энтропия |
| `pure_state_4/pure_purity/pure_zero_entropy/uniform_state_4/uniform_purity/uniform_entropy/partial_state_4/partial_purity/partial_entropy` | Definition/Lemma | чистое/равномерное/частичное состояния |
| `mixed_higher_entropy/uniform_max_entropy/entropy_ordering/purity_one_for_pure/information_from_modes_synthesis` | Lemma/Theorem | ★ упорядочение энтропии, чистота=1 для чистого |

**Key lemmas (deep):**

- **`entropy_ordering`** - Упорядочение энтропии (чистое < частичное < равномерное/максимальное) и purity=1 для чистого состояния над Q — корректная квантово-информационная картина. Стандартное содержание. _(entropy, purity, ordering)_

**Uniqueness - score 2 (methods).** Информация из мод над Q: чистота, линейная энтропия, упорядочение чистое<частичное<равномерное, purity=1 для чистого.
> _Caveat:_ Чистота и линейная энтропия — стандартная квантовая информация; вклад — точный Q-инстанс, не новый результат.

---

## #554 - `src/information/LandauerConnection.v` - score 2 (methods)

**Landauer connection over Q: erasure cost proportional to temperature**

- **Topic.** A Landauer cost, erasure energy (positive), erasure scales, cost proportional to temperature, zero cost at zero temperature, erasure uniform->pure and partial->pure.
- **Role.** Leaf of the information branch bridging to thermodynamics. Self-contained.
- **Counts.** Qed 8 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, Lqa; ToS: information.InformationFromModes
- **E/R/R.** _Elements:_ стоимость Ландауэра; энергия стирания; температура. _Roles:_ стирание = роль-затрата (∝ T); связь информации и термодинамики. _Rules:_ cost_proportional_to_T; zero_temp_zero_cost; erasure_uniform_to_pure. _P4:_ конечная стоимость над Q (Element); стирание = термодинамическая затрата.
- **Classical counterpart.** Landauer's principle (erasure has a thermodynamic cost proportional to temperature, zero at zero temperature) is standard; here a small Q instance tying erasure to the thermal branch.
- **Tags.** information, landauer, thermodynamics, methods

**Lemmas (2):**

| name | kind | role |
|---|---|---|
| `landauer_cost/erasure_energy/erasure_positive/_concrete/erasure_scales` | Definition/Lemma | стоимость, энергия стирания |
| `cost_proportional_to_T/zero_temp_zero_cost/erasure_uniform_to_pure/erasure_partial_to_pure/landauer_connection_synthesis` | Lemma/Theorem | ★ стоимость ∝ T, ноль при T=0 |

**Key lemmas (deep):**

- **`cost_proportional_to_T`** - Стоимость стирания пропорциональна температуре (ноль при T=0) — принцип Ландауэра над Q, связывающий информацию с термодинамикой. Стандартное содержание. _(landauer, erasure, thermodynamics)_

**Uniqueness - score 2 (methods).** Связь Ландауэра над Q: стоимость стирания ∝ температуре, ноль при T=0, стирание переводит распределение в чистое.
> _Caveat:_ Принцип Ландауэра стандартен; вклад — Q-инстанс, связывающий стирание с термальной ветвью, не новый результат.

---

## #557 - `src/ionization/CoulombOnGraph.v` - score 1 (exposition)

**Coulomb on a graph over Q: bound vs free levels, ionization**

- **Topic.** Four effective energies, the nth energy, counting negatives, a bound count, ionization energy, the ground state negative, excited positive, a Coulomb potential whose magnitude decreases, ordered energies, and positive ionization.
- **Role.** Leaf of the ionization branch (parallels linalg/IonizationThreshold). Self-contained.
- **Counts.** Qed 10 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, PeanoNat, Lqa
- **E/R/R.** _Elements:_ эффективные энергии; кулоновский потенциал. _Roles:_ связанное (E<0) / свободное (E>0) = роли; ионизация как роль-порог. _Rules:_ ground_state_negative; excited_positive; ionization_positive. _P4:_ конечные уровни над Q (Element); связанность = отрицательная энергия.
- **Classical counterpart.** Bound (negative) vs free (positive) energy levels for a Coulomb potential and counting bound states is standard; here a small graph instance.
- **Tags.** ionization, coulomb, bound-free, exposition

**Lemmas (3):**

| name | kind | role |
|---|---|---|
| `effective_energies_4/nth_energy/count_negatives/n_bound/ionization_energy/coulomb_potential` | Definition/Fixpoint | энергии, счёт связанных, потенциал |
| `ground_state_negative/excited_positive/potential_magnitude_decreases/potential_at_origin/n_bound_is_1/ionization_energy_half` | Theorem | ★ основное E<0, возбуждённое E>0 |
| `energies_ordered/second_excited_positive/ionization_positive/coulomb_on_graph_synthesis` | Theorem | упорядочение, ионизация>0 |

**Key lemmas (deep):**

- **`ground_state_negative`** - Основное состояние связано (E<0), возбуждённые свободны (E>0); счёт связанных состояний над Q — корректная кулоновская картина. Стандартное содержание. _(coulomb, bound-free, ionization)_

**Uniqueness - score 1 (exposition).** Кулон на графе над Q: связанное (E<0) vs свободное (E>0), счёт связанных, положительная ионизация.
> _Caveat:_ Дихотомия связанное/свободное стандартна; графовый Q-инстанс без нового содержания.

---

## #558 - `src/ionization/IonizationThreshold.v` - score 2 (methods)

**Ionization threshold over Q: a decidable bound/free test**

- **Topic.** A threshold, is_bound/is_free, a decidable bound test, ionization cost, the threshold separating bound from free, bound needs energy, a concrete ionization, free already ionized, bound/free complementary and exclusive, and deeper = more energy.
- **Role.** Leaf of the ionization branch with a decidable boundary. Self-contained.
- **Counts.** Qed 8 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, PeanoNat, Lqa
- **E/R/R.** _Elements:_ порог; связанное/свободное; стоимость ионизации. _Roles:_ порог = роль-граница; РАЗРЕШИМЫЙ тест связанности. _Rules:_ is_bound_dec; threshold_separates; bound_free_exclusive. _P4:_ конечный разрешимый тест над Q (Element); граница bound/free вычислима (вена A-смежно).
- **Classical counterpart.** The bound/free threshold with a decidable test and ionization cost is standard; NEW only as a small Q instance with a DECIDABLE bound-state test (vein-A-flavoured: a decidable boundary).
- **Tags.** ionization, decidable, bound-free, methods

**Lemmas (3):**

| name | kind | role |
|---|---|---|
| `threshold/is_bound/is_free/is_bound_dec/ionization_cost` | Definition | ★ разрешимый тест связанности |
| `threshold_separates/bound_needs_energy/concrete_ionization/free_already_ionized` | Theorem | ★ порог разделяет bound/free |
| `bound_free_complement/bound_free_exclusive/deeper_more_energy/ionization_threshold_synthesis` | Theorem | комплементарность, глубже=больше энергии |

**Key lemmas (deep):**

- **`is_bound_dec`** - РАЗРЕШИМЫЙ тест связанности состояния (is_bound_dec) над Q: граница bound/free вычислима, состояния комплементарны и взаимоисключающи. Слабый отголосок вены A (разрешимая граница финитизации), но на стандартном содержании. _(decidable, bound-free, vein-A-adjacent)_

**Uniqueness - score 2 (methods).** Порог ионизации над Q с РАЗРЕШИМЫМ тестом связанности: граница bound/free вычислима, состояния комплементарны/взаимоисключающи.
> _Caveat:_ Порог связанное/свободное стандартен; вклад — разрешимый Q-тест (вена-A-смежно), не новый результат.

---

## #1321 - `src/information/InformationUncertainty.v` - score 1 (exposition)

**Per-bit information cost of position measurement on a K=16 chain (4 hand-set scales)**

- **Topic.** Defines three lookup tables over block size B for a K=16 chain — position_bits_16 (4/3/2/1 bits at B=1/2/4/8), block_uncertainty_16 (98/100 at B=1, else 50/100), and cost_per_bit_16 = uncertainty/bits — then computes the four cost values and proves a handful of cross-multiplied orderings (coarser blocks cost more per bit, full resolution has highest total).
- **Role.** Leaf file of the heisenberg/ block-measurement thread. Imports stdlib.heisenberg.BlockMeasurement and stdlib.heisenberg.CommutatorBits but uses neither (self-contained K=16 tables); no downstream consumer in this cluster batch. Sibling of ResolutionUncertainty/RGUncertaintyFlow which do the analogous thing for K=8.
- **Counts.** Qed 9 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith_base, Lia, Lqa
- **E/R/R.** _Elements:_ конкретные рациональные константы по размеру блока B: число бит позиции (4,3,2,1), неопределённость блока (98/100, 50/100), стоимость-на-бит — все вшиты вручную для K=16. _Roles:_ B (размер блока) = роль-шкала огрубления; cost_per_bit = роль «цена различения одного бита»; первый бит = самый дорогой по роли. _Rules:_ cost_per_bit B = block_uncertainty_16 B / position_bits_16 B; порядки переформулированы без деления как перекрёстные произведения (uncertainty(8)·bits(2) > uncertainty(2)·bits(8)), чтобы угодить lra. _P4:_ огрубление = конечная лестница из ЧЕТЫРЁХ Element-ступеней (B∈{1,2,4,8}); вне этих четырёх таблицы дают 0 (match _ => 0). Не процесс к пределу, а конечный перечень предвычисленных значений — чистая P4-Element-сторона.
- **Classical counterpart.** Mirrors the qualitative information-theoretic intuition of the Heisenberg/entropic position-momentum tradeoff (finer position resolution costs more) and the diminishing-returns 'first bit is dearest' picture. NEW here is NOTHING mathematical — there is no general theorem; the file fixes four hand-chosen rational constants for a K=16 chain and verifies their ratios by field/lra. The classical uncertainty principle, entropic uncertainty relations, and rate-distortion theory are neither stated nor derived.
- **Tags.** heisenberg, information, coarse-graining, block-measurement, rational-arithmetic, exposition, K16, Element
- **Notes.** 15.12.2026 (аудит тома, Часть XVII, 347-а; только шапка): неопределённости блоков — таблица чисел; на полном разрешении цена бита 49/200; общая теорема — `BitsUncertainty.v`. 24.12.2026 (ответ автора на вопрос 603-А): файл перенесён из `src/stdlib/heisenberg/` в `src/information/` — по содержанию это математика; имена и формулировки прежние. При переносе сняты два подключения (`stdlib.heisenberg.BlockMeasurement`, `stdlib.heisenberg.CommutatorBits`): файл ими не пользовался, таблицы значений записаны в нём самом; номера строк прежние.

**Lemmas (12):**

| name | kind | role |
|---|---|---|
| `position_bits_16` | Definition | таблица бит позиции для K=16: B=1↦4, B=2↦3, B=4↦2, B=8↦1, иначе 0 |
| `block_uncertainty_16` | Definition | таблица неопределённости блока: B=1↦98/100, B∈{2,4,8}↦50/100, иначе 0 |
| `cost_per_bit_16` | Definition | стоимость на бит = block_uncertainty_16 B / position_bits_16 B |
| `cost_at_full` | Lemma | cost_per_bit_16 1 == 49/200 (field) |
| `cost_at_B2` | Lemma | cost_per_bit_16 2 == 1/6 (field) |
| `cost_at_B4` | Lemma | cost_per_bit_16 4 == 1/4 (field) |
| `cost_at_B8` | Lemma | cost_per_bit_16 8 == 1/2 (field) |
| `first_bit_most_expensive` | Lemma | ★ перекрёстно: uncertainty(8)·bits(2) > uncertainty(2)·bits(8) (B=8 дороже на бит, чем B=2) |
| `cost_monotone_B8_B4` | Lemma | перекрёстно: cost(B=8) > cost(B=4) |
| `cost_monotone_B4_B2` | Lemma | перекрёстно: cost(B=4) > cost(B=2) |
| `full_resolution_highest_total` | Lemma | uncertainty(1)·bits(2) > uncertainty(2)·bits(1): полное разрешение даёт наибольшую суммарную неопределённость |
| `all_costs_positive` | Lemma | 0 < block_uncertainty_16 при B∈{1,2,4,8} (lra) |

**Key lemmas (deep):**

- **`first_bit_most_expensive`** - Несущая «качественная» лемма файла: цена-на-бит растёт к крупным блокам, выражена как перекрёстное произведение uncertainty(8)·bits(2) > uncertainty(2)·bits(8) = 150/100 > 50/100, чтобы избежать Qle/деления (явный обход ограничения lra на Q-дроби — см. CLAUDE.md). Поскольку block_uncertainty_16 одинакова (50/100) на B∈{2,4,8}, всё неравенство держится ТОЛЬКО на убывании числа бит (3>2>1); содержательно это арифметика над вручную выбранными константами, а не вывод из квантовой механики. _(ordering, cross-multiply, information-cost, Element)_
- **`cost_per_bit_16`** - Определяющая «модель»: стоимость различения = неопределённость / число бит. Все четыре значения (49/200, 1/6, 1/4, 1/2) доказываются одним field. Это не вывод соотношения неопределённостей, а назначение значений по таблице с последующей рациональной арифметикой; 98/100 для B=1 — выбранная (не выведенная) близко-к-максимуму неопределённость. _(definition, lookup-table, rational-arithmetic)_

**Uniqueness - score 1 (exposition).** Конечная иллюстрация «цена различения растёт к крупным блокам» на четырёх вручную заданных рациональных шкалах K=16-цепи, с порядками, выраженными без деления.
> _Caveat:_ Над-брендинг: имя «InformationUncertainty» обещает информационное соотношение неопределённостей, но НИЧЕГО общего не доказано — это таблица из 4 предвычисленных рациональных констант (98/100 и 50/100 ВЫБРАНЫ, не выведены) плюс их перекрёстные сравнения. Классические энтропийные/Heisenberg-неравенства и теория rate-distortion не сформулированы. Чисто экспозиционно; ценность — наглядность, не результат.

---

## #1782 - `src/synthesis/DeeperPhysicsSynthesis.v` - score 1 (exposition)

**Deeper physics synthesis: four directions, one tree (summary node)**

- **Topic.** An 8-lemma synthesis tying error-correction, ionization, general-relativity and cosmology branches into one full-physics tree.
- **Role.** Summary node connecting physics sub-branches. Self-contained.
- **Counts.** Qed 8 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, PeanoNat, Lqa; ToS: error_correction.ModeProtection; ToS: ionization.CoulombOnGraph; ToS: gravity.CurvatureFromGraph; ToS: cosmology_ext.ExpandingGraph
- **E/R/R.** _Elements:_ ветви физики (4 направления). _Roles:_ узел-синтез: четыре направления — одно дерево. _Rules:_ four_directions_connected; full_physics_tree. _P4:_ агрегатор (Element); собственного содержания нет.
- **Classical counterpart.** A summary node connecting four physics directions (error correction, ionization, GR, cosmology) to one tree; no new content.
- **Tags.** synthesis, summary, exposition

**Lemmas (2):**

| name | kind | role |
|---|---|---|
| `branch1_error_correction/branch2_ionization/branch3_general_relativity/branch4_cosmology` | Theorem | четыре направления |
| `four_directions_connected/full_physics_tree/project_total/deeper_physics_grand_synthesis` | Theorem | ★ единое дерево физики |

**Key lemmas (deep):**

- **`full_physics_tree`** - Узел-агрегатор четырёх физических направлений в одно дерево. Собственной уникальности нет. _(summary, physics)_

**Uniqueness - score 1 (exposition).** Сводка: коррекция ошибок, ионизация, ОТО и космология — одно дерево физики.
> _Caveat:_ Чистый узел-агрегатор; собственного результата нет.

---

## #1783 - `src/synthesis/PhysicsInformationSynthesis.v` - score 1 (exposition)

**Physics-information synthesis: five extensions, one root (summary node)**

- **Topic.** A 7-lemma synthesis tying decoherence, cosmological, arrow-of-time, entanglement and information branches to one physics-information root.
- **Role.** Summary node connecting physics/information sub-branches. Self-contained.
- **Counts.** Qed 7 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, Lqa; ToS: decoherence.DecoherenceFromModes; ToS: cosmological.LambdaFromGraph; ToS: arrow.ArrowFromModes; ToS: entanglement.EntanglementFromModes; ToS: information.InformationFromModes
- **E/R/R.** _Elements:_ пять расширений (декогеренция, космология, стрела, запутанность, информация). _Roles:_ узел-синтез: пять расширений — один корень. _Rules:_ five_extensions_from_one_root. _P4:_ агрегатор (Element); собственного содержания нет.
- **Classical counterpart.** A summary node tying five extensions (decoherence, cosmological, arrow, entanglement, information) to one root; no new content.
- **Tags.** synthesis, summary, exposition

**Lemmas (2):**

| name | kind | role |
|---|---|---|
| `ext1_decoherence/ext2_cosmological/ext3_arrow/ext4_entanglement/ext5_information` | Theorem | пять расширений |
| `physics_information_grand_synthesis/five_extensions_from_one_root` | Theorem | ★ один корень пяти расширений |

**Key lemmas (deep):**

- **`five_extensions_from_one_root`** - Узел-агрегатор пяти физико-информационных расширений. Собственной уникальности нет. _(summary, information)_

**Uniqueness - score 1 (exposition).** Сводка: декогеренция/космология/стрела/запутанность/информация из одного корня.
> _Caveat:_ Чистый узел-агрегатор; собственного результата нет.

---

## #1790 - `src/thermal/SecondLaw.v` - score 2 (methods)

**Second law over Q: entropy increases under coupling, equilibrium has zero flow**

- **Topic.** A coupled step vs no flow when uncoupled, energy flow under coupling, the gap decreasing, entropy before/after coupling, entropy increasing, and equilibrium with zero variance and no flow.
- **Role.** Leaf of the thermal branch (parallels physics/ThermodynamicArrow). Self-contained.
- **Counts.** Qed 9 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, Lqa; ToS: thermal.ThermalFromModes
- **E/R/R.** _Elements:_ связанные моды; энергетический поток; энтропия. _Roles:_ второй закон = роль-монотонность энтропии; равновесие как роль-фикс. _Rules:_ coupled_flow; entropy_increases; equilibrium_no_flow. _P4:_ конечные шаги над Q (Element); энтропия монотонна; равновесие — нулевой поток.
- **Classical counterpart.** The second law (entropy increases under coupling toward equilibrium, zero flow at equilibrium) is classical thermodynamics; here only a small coupled-mode Q instance.
- **Tags.** thermal, second-law, entropy, methods

**Lemmas (3):**

| name | kind | role |
|---|---|---|
| `coupled_step/uncoupled_no_flow/coupled_flow/gap_decreases` | Definition/Lemma | связанный шаг, поток, зазор падает |
| `before_coupling_entropy/after_coupling_entropy/entropy_increases` | Lemma | ★ энтропия растёт при связывании |
| `equilibrium_zero_variance/equilibrium_no_flow/second_law_synthesis` | Lemma/Theorem | равновесие: нулевой поток |

**Key lemmas (deep):**

- **`entropy_increases`** - Энтропия растёт при связывании мод, равновесие = нулевой поток/дисперсия — корректная Q-формализация второго начала на малой модели. Стандартная термодинамика. _(second-law, entropy, equilibrium)_

**Uniqueness - score 2 (methods).** Второе начало над Q: энтропия растёт при связывании мод, равновесие = нулевой поток и нулевая дисперсия.
> _Caveat:_ Второе начало термодинамики классично; вклад — Q-формализация на связанных модах, не новый результат.

---

## #1791 - `src/thermal/ThermalFromModes.v` - score 1 (exposition)

**Thermal from modes over Q: temperature, entropy, variance**

- **Topic.** Total mode energy, temperature, a pure tone vs a thermal spread, active-mode counting, more active modes = more entropy, energy variance, low (thermal) vs high (pure tone) variance, temperature from energy, and same energy / different distribution.
- **Role.** Leaf of the thermal branch. Self-contained.
- **Counts.** Qed 12 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, PeanoNat, Lqa
- **E/R/R.** _Elements:_ энергии мод; температура; занятость мод. _Roles:_ температура = роль (средняя энергия); энтропия из числа активных мод. _Rules:_ more_active_more_entropy; thermal_low_variance; pure_tone_high_variance. _P4:_ конечные распределения мод над Q (Element); температура/энтропия как роли.
- **Classical counterpart.** Temperature as average mode energy, entropy from mode occupation and energy variance is standard statistical mechanics; here only a small Q instance (pure tone vs thermal).
- **Tags.** thermal, temperature, entropy, exposition

**Lemmas (3):**

| name | kind | role |
|---|---|---|
| `total_energy_modes/temperature/pure_tone_4/thermal_4/omega_4/active_modes_aux/active_modes/sum_sq/sum_list/energy_variance_simple` | Fixpoint/Definition | энергия, температура, занятость, дисперсия |
| `pure_tone_one_active/thermal_all_active/more_active_more_entropy` | Lemma | ★ больше активных мод — больше энтропии |
| `thermal_low_variance/pure_tone_high_variance/variance_ordering/temperature_from_energy/temperature_zero/pure_tone_energy/thermal_energy/same_energy_different_distribution/thermal_from_modes_synthesis` | Lemma/Theorem | дисперсия, температура, одна энергия — разные распределения |

**Key lemmas (deep):**

- **`same_energy_different_distribution`** - Одна и та же энергия может иметь разное распределение по модам (чистый тон vs термальное) → разная энтропия — корректная стат-мех картина над Q. Иллюстративно. _(temperature, entropy, distribution)_

**Uniqueness - score 1 (exposition).** Термальность из мод над Q: температура=средняя энергия, энтропия из числа активных мод, чистый тон vs термальное при равной энергии.
> _Caveat:_ Температура и энтропия из мод — стандартная стат-механика; Q-инстанс без нового содержания.

---

## #1792 - `src/thermal/ThermalSynthesis.v` - score 1 (exposition)

**Thermal synthesis: heat is equilibrium sound (summary node)**

- **Topic.** A tiny grand synthesis: heat is equilibrium sound, zero-point energy is positive.
- **Role.** Summary node of the thermal branch. Self-contained.
- **Counts.** Qed 3 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, Lqa; ToS: thermal.ThermalFromModes; ToS: thermal.SecondLaw
- **E/R/R.** _Elements:_ результаты термальной ветви. _Roles:_ узел-синтез: тепло = равновесный звук. _Rules:_ heat_is_equilibrium_sound; zero_point_positive. _P4:_ агрегатор (Element); собственного содержания нет.
- **Classical counterpart.** A 3-lemma summary node: heat is equilibrium sound, zero-point energy positive; no new content.
- **Tags.** thermal, summary, exposition

**Lemmas (1):**

| name | kind | role |
|---|---|---|
| `thermal_grand_synthesis/zero_point_4/zero_point_positive/heat_is_equilibrium_sound` | Theorem/Definition/Lemma | ★ тепло = равновесный звук |

**Key lemmas (deep):**

- **`heat_is_equilibrium_sound`** - Узел-агрегатор: тепло отождествлено с равновесным звуком (модами). Собственной уникальности нет. _(summary, thermal)_

**Uniqueness - score 1 (exposition).** Сводка термальной ветви: тепло = равновесный звук, нулевая энергия положительна.
> _Caveat:_ Чистый узел-агрегатор; собственного результата нет.

---

## #1894 - `src/information/ChannelCapacity.v` - score 3 (new-framing)

**BSC capacity over ℚ: max-entropy-at-uniform as a perfect-square deficit (Padé-log proxy, 0 axioms)**

- **Topic.** Closes two named gaps of Book Part XVI: §3.2 the maximum of binary entropy at the uniform distribution (as an equality-with-witness, strict off-uniform), and §3.3 the binary symmetric channel capacity C(p)=H_max−H(p), both via the closed form S2(p)=6p(1−p)/[(p+1)(2−p)] whose deficit from 2/3 is a perfect square in (2p−1)².
- **Role.** Discrete-math/information file closing planned Part-XVI gaps; replicates S2/ln_pade from stdlib/ShannonSynthesis (self-contained quote), cites InformationTheory (I(X;Y)), MajorizationSchur, QuadraticDiscriminant. Leaf application file, not a hub.
- **Counts.** Qed 13 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith Lqa Lia
- **E/R/R.** _Elements:_ вероятность ошибки p∈ℚ; Паде-log; квадрат (2p−1)²; крайние режимы p=0, p=1/2. _Roles:_ энтропия = роль-мера; равномерное = max-роль энтропии / min-роль ёмкости; (2p−1)² = Element-структура. _Rules:_ дефицит от равномерного 2/3−S2(p) = 4(2p−1)²/[3(p+1)(2−p)] (квадрат, знаменатель>0 на [0,1]) ⟹ S2(p)≤2/3 с равенством ⟺ p=1/2; ёмкость C(p)=H_max−H(p) = тот же квадрат-дефицит. _P4:_ ★ ёмкость = квадрат-дефицит энтропии от равномерного — равномерное максимизирует энтропию ИМЕННО потому, что дефицит есть КВАДРАТ (тот же Element-квадрат, что disc-критерий). Element-сторона (Паде-прокси) точна, 0-аксиом. ЧЕСТНО: log=Паде-прокси (истинный log2=role-limit); общий n-арный max + единственность M1 + n-арный канал = ГОРИЗОНТ.
- **Classical counterpart.** Shannon's binary symmetric channel capacity C(p) = 1 − H(p) and the maximum-entropy-at-uniform principle are foundational information theory; the concavity of binary entropy is standard. NEW here is only: (a) using a rational Padé proxy for log so everything is exact 0-axiom over ℚ, and (b) the observation that the entropy DEFICIT from uniform is a PERFECT SQUARE 4(2p−1)²/[3(p+1)(2−p)] — tying the max-entropy fact to the same Element-square (2p−1)² that drives the discriminant rationality criterion (H38/H57).
- **Tags.** information, shannon, channel-capacity, max-entropy, perfect-square, pade-proxy, part-XVI, P4
- **Notes.** STATUS header says '9 Qed' but actual Qed. count is 6 (drift). cluster derived from path src/information/ → 'information'. log is a rational Padé PROXY, explicitly flagged honest; only entropy DIFFERENCES are load-bearing. 0 own axioms.

**Lemmas (16):**

| name | kind | role |
|---|---|---|
| `Qmul_nonneg` | Lemma | 0≤a, 0≤b ⟹ 0≤a*b (Lqa-помощник) |
| `Qsq_nonneg` | Lemma | 0≤y*y для любого y (nra не берёт) |
| `Qsq_pos` | Lemma | y≠0 ⟹ 0<y*y |
| `ln_pade` | Definition | рациональный Паде-ПРОКСИ логарифма: 2(x−1)/(x+1) |
| `S2` | Definition | бинарная энтропия через Паде-log (реплика ShannonSynthesis) |
| `binary_entropy_uniform` | Lemma | S2(1/2)=2/3 (нормировка Паде: H_max=2/3=«1 бит») |
| `S2_closed` | Lemma | ★ замкнутая форма S2(p)=6p(1−p)/[(p+1)(2−p)] |
| `entropy_deficit_is_square` | Lemma | ★★ ЯДРО: 2/3−S2(p)=4(2p−1)²/[3(p+1)(2−p)] — дефицит = перфектный квадрат |
| `binary_entropy_max` | Lemma | ★ равномерное максимизирует энтропию: S2(p)≤2/3 на [0,1] (gap §3.2) |
| `binary_entropy_strict_below` | Lemma | ★ вне равномерного энтропия СТРОГО ниже (положительный квадрат) |
| `bsc_capacity` | Definition | ёмкость BSC: C(p)=H_max−S2(p)=2/3−S2(p) |
| `bsc_capacity_is_square` | Lemma | ★ ёмкость = квадрат-дефицит от равномерного |
| `bsc_capacity_perfect` | Lemma | ★ идеальный канал p=0 ⟹ полная ёмкость 2/3 |
| `bsc_capacity_useless` | Lemma | ★ максимум шума p=1/2 ⟹ нулевая ёмкость |
| `bsc_capacity_nonneg` | Lemma | ёмкость ≥0 на [0,1] (= max-энтропии на равномерном) |
| `bsc_channel_summary` | Theorem | ★ капстоун: max-энтропии ∧ ёмкость≥0 ∧ C(0)=2/3 ∧ C(1/2)=0 |

**Key lemmas (deep):**

- **`entropy_deficit_is_square`** - Алгебраическое ядро файла: тождество 2/3−S2(p)=4(2p−1)²/[3(p+1)(2−p)] (доказано field). Числитель 4(2p−1)²≥0, знаменатель >0 на [0,1] ⟹ S2(p)≤2/3 ВСЕГДА, равенство ⟺ p=1/2. Содержательно: равномерное максимизирует энтропию ИМЕННО потому, что «расстояние от равномерного» есть КВАДРАТ (2p−1)² — тот же Element-квадрат, что disc-критерий рациональности (QuadraticDiscriminant H38/H57). Это лейтмотив-связка, а не новая теорема — но связка машинно-точна над ℚ. _(perfect-square, max-entropy, deficit, element-square)_
- **`bsc_capacity_is_square`** - Ёмкость BSC C(p):=H_max−H(p) тождественно равна тому же квадрат-дефициту, откуда сразу режимы: C(0)=2/3 (нет шума, полная ёмкость), C(1/2)=0 (максимум шума, бесполезный канал). Это закрывает gap §3.3 плана Части XVI как РАВЕНСТВО-со-свидетелем. Честно: вся точность держится на рациональном Паде-ПРОКСИ для log — важны РАЗНОСТИ энтропии, истинный log2 = role-limit, не завершённый объект. _(bsc-capacity, shannon, pade-proxy, channel)_

**Uniqueness - score 3 (new-framing).** Ёмкость двоичного симметричного канала и максимум энтропии на равномерном закрыты над ℚ как РАВЕНСТВА-со-свидетелем, причём дефицит энтропии от равномерного выведен как перфектный квадрат (2p−1)² — связывая max-entropy с тем же Element-квадратом, что критерий рациональности дискриминанта.
> _Caveat:_ Шенноновская ёмкость BSC и принцип max-энтропии классичны; вогнутость бинарной энтропии стандартна. Ново лишь (а) 0-ax точность через рациональный Паде-ПРОКСИ log (истинный log2 = role-limit, НЕ завершён) и (б) наблюдение «дефицит = квадрат». ГОРИЗОНТ (не берётся): общий n-арный max-энтропии (Schur-вогнутость/мажоризация), аксиоматич. единственность меры (M1), n-арный канал. Header заявляет 9 Qed — фактически 6.

---

## #2099 - `src/ethics/EthicsAI.v` - score 1 (exposition)

**Conditional AI Alignment and Responsibility Bridge over Tech-Will Orthogonality**

- **Topic.** Models an AI operator via a boolean freedom flag and evaluates acts on two independent axes from EthicsPathWisdom (technical threshold vs. truth-oriented will), proving that technical safety alone does not imply alignment and that punishability requires both operator freedom and untruthful will.
- **Role.** Leaf conceptual bridge applying EthicsPathWisdom's Fill/wise definitions to an abstract AI alignment and responsibility taxonomy.
- **Counts.** Qed 7 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Arith, Lia; ToS: ethics.EthicsPathWisdom
- **E/R/R.** _Elements:_ Substrate-agnostic Operator record (op_free : bool) and imported Fill acts pairing technical score (nat) with will orientation (bool). _Roles:_ Technical threshold gate (tech_safe), truth-orientation predicate, composite alignment vs. deceptive-yet-correct classification, and conditional AI punishability. _Rules:_ Alignment conjoins tech_safe and truth_oriented; AI punishability holds iff op_free = true and will = false; non-free or honest operators are unpunishable. _P4:_ Finite decidable boolean/nat predicates modeling conditional responsibility structure while leaving open in prose whether any concrete AI possesses free will.
- **Classical counterpart.** AI alignment and machine ethics responsibility frameworks; here reduced to a finite two-axis record (nat threshold x bool truth-will) and a boolean operator-freedom flag without internal agent semantics
- **Tags.** smalldirs, ethics, ai-alignment, exposition, 0-axioms
- **Notes.** Фактический счёт: 7 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 13 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 08, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (13):**

| name | kind | role |
|---|---|---|
| `Operator` | Record | Субстрат-агностичная запись оператора с булевым флагом свободы выбора |
| `tech_safe` | Definition | Предикат технической безопасности акта как достижения числового порога качества |
| `truth_oriented` | Definition | Предикат ориентации воли акта на правду |
| `aligned` | Definition | Предикат выровненности (alignment) как конъюнкции технической безопасности и ориентации на правду |
| `deceptive_yet_correct` | Definition | Предикат технически безупречного, но неправдивого по воле акта («софист-ИИ») |
| `aligned_requires_tech` | Theorem | Необходимость технической безопасности для выровненности акта |
| `tech_safe_not_imply_aligned` | Theorem | Недостаточность одной технической безопасности для выровненности на контрпримере (0, mkFill 100 false) |
| `deceptive_yet_correct_exists` | Theorem | Существование технически безопасного, но обманного и невыровненного акта |
| `aligned_not_deceptive` | Theorem | Несовместимость выровненности акта с обманной ориентацией воли |
| `ai_punishable` | Definition | Условие наказуемости ИИ-оператора как конъюнкция его свободы и неправдивой воли |
| `not_free_ai_not_punishable` | Theorem | Ненаказуемость несвободного ИИ-оператора при любом заполнении акта |
| `honest_ai_not_punishable` | Theorem | Ненаказуемость правдиво ориентированного ИИ-оператора независимо от флага свободы |
| `ai_wisdom_needs_both` | Theorem | Равносильное разложение предикатов мудрости на техническую безопасность и ориентацию на правду |

**Key lemmas (deep):**

- **`tech_safe_not_imply_aligned`** - Доказывает существование порога thr = 0 и заполнения mkFill 100 false, удовлетворяющих tech_safe (0 <= 100), но нарушающих aligned из-за will = false (без дополнительных посылок). _(ethics, ai-alignment, counterexample, 0-axioms)_
- **`not_free_ai_not_punishable`** - При посылке op_free ai = false доказывает отрицание ai_punishable ai f для любого акта f : Fill прямой подстановкой в конъюнкцию op_free ai = true /\ will f = false. _(ethics, responsibility, 0-axioms)_
- **`ai_wisdom_needs_both`** - При посылке wise thr f (определённой в EthicsPathWisdom как thr <= tech f /\ will f = true) выводит конъюнкцию tech_safe thr f /\ truth_oriented f, синтаксически совпадающую с определением aligned. _(ethics, wisdom, 0-axioms)_

**Uniqueness - score 1 (exposition).** Компактная иллюстративная проекция двухфакторной схемы «техника × воля» из EthicsPathWisdom на терминологию AI alignment и условной наказуемости оператора.
> _Caveat:_ Все конструкции сведены к однобитным флагам и одному неравенству nat: связь с AIInterface и AI_FallacyDetector остаётся чисто комментарием, создатели формально не представлены в типах, а теорема ai_wisdom_needs_both лишь переупаковывает конъюнкцию из определения wise.

---

## #2100 - `src/ethics/EthicsCapstone.v` - score 1 (exposition)

**Capstone Re-Export of Six Structural Axes of the ToS Ethics Branch**

- **Topic.** Re-exports seven theorems from EthicsStatus, EthicsModality, EthicsEvil, EthicsResponsibility, and EthicsPathWisdom as six named structural axes (omitting prose Axis 5) plus a two-conjunct spine theorem.
- **Role.** Top-level summary aggregator for the first-wave ethics modules, confirming closed global context across the imported branch.
- **Counts.** Qed 8 / Admitted 0 / axioms 0
- **Imports.** ToS: ethics.EthicsStatus, ethics.EthicsModality, ethics.EthicsEvil, ethics.EthicsResponsibility, ethics.EthicsPathWisdom
- **E/R/R.** _Elements:_ Imported types Status, Wrong, EvilAct, Fill, and PState from the five foundational ethics modules. _Roles:_ Six formalized capstone axes (decidable fit, bivalence without neutral third, intent hinge & recovery, relational punishability, tech-will orthogonality, wisdom unity). _Rules:_ Every axis theorem delegates directly via exact to its upstream proof; Axis 5 (demonstration vs. coercion) is explicitly left unformalized in prose. _P4:_ Strictly constructive, decidable finite-record summary with zero axioms and explicit demarcation of non-formalized normative claims.
- **Classical counterpart.** Meta-ethical axiomatic summaries (bivalence of rightness, mens rea vs. strict liability, techne vs. phronesis); here assembled as zero-axiom Coq re-exports over finite nat/bool records
- **Tags.** smalldirs, ethics, capstone, exposition, 0-axioms
- **Notes.** Фактический счёт: 8 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 8 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 08, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (8):**

| name | kind | role |
|---|---|---|
| `axis1_foundation` | Theorem | Переэкспорт решаемости соответствия порогу роли (ось 1 основания) |
| `axis2_one_axis_no_third` | Theorem | Переэкспорт пустоты любого предиката вне Correct и Incorrect (ось 2 без третьего) |
| `axis3_intent_hinge` | Theorem | Переэкспорт дизъюнкции зла и честной ошибки по виду намерения (ось 3 шарнира умысла) |
| `axis3_freedom_inalienable` | Theorem | Переэкспорт достижимости состояния с правдивой волей из любого PState (ось 3 неотчуждаемости выхода) |
| `axis4_relational` | Theorem | Переэкспорт ненаказуемости внутреннего акта без второго затронутого (ось 4 реляционности) |
| `axis6_discipline_orthogonality` | Theorem | Переэкспорт независимости воли от уровня техники на двух заполнениях (ось 6 дисциплины) |
| `axis7_wisdom_unity` | Theorem | Переэкспорт необходимости порога техники и правдивой воли для мудрости (ось 7 единства пути) |
| `capstone_spine` | Theorem | Конъюнкция не-злокачественности честной ошибки любой глубины и ненаказуемости внутреннего акта |

**Key lemmas (deep):**

- **`axis1_foundation`** - Переэкспортирует correct_dec: для любых thr, fit : nat конструктивно возвращает {correct thr fit} + {~ correct thr fit} без дополнительных посылок. _(ethics, decidability, capstone, 0-axioms)_
- **`capstone_spine`** - Объединяет в одну конъюнкцию два импортированных факта без внешних посылок: для всякого m : nat запись mkWrong true m классифицируется как is_error, а всякий внутренний акт internal a не наказуем (~ punishable a). _(ethics, capstone, 0-axioms)_

**Uniqueness - score 1 (exposition).** Сводный индексный файл первой волны этической ветки ToS, собирающий шесть формализованных структурных осей в единую точку проверки замкнутости без аксиом.
> _Caveat:_ Файл не содержит новых доказательств: первые семь теорем состоят из одного шага exact, восьмая — из split двух импортированных теорем, а громкое имя axis3_freedom_inalienable сводится к подстановке константы true в булево поле записи PState.

---

## #2101 - `src/ethics/EthicsEgoism.v` - score 2 (methods)

**Egoism as Standing Ego-Zone Attunement, Care Boundary, and Frozen Self-Record**

- **Topic.** Defines Stance as a discrete chronicle (nat -> Center) over three centers of attention, distinguishing a single self-serving act from standing egoism, separating self-care from egoism by center rather than beneficiary, refuting the egoism/altruism binary via CTruth, and showing a constant self-record misses an alternating truth sequence unboundedly often.
- **Role.** Standalone formalization of the ego-thread canon (R-119..R-121) within the ethics cluster, mirroring concepts from KnowledgeEgoZone and EthicsIntentDeep without direct ToS imports.
- **Counts.** Qed 19 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List, Bool, Arith, Lia
- **E/R/R.** _Elements:_ Three-constructor Center enum, Stance sequences (nat -> Center), Act (center x benefits_self), Entity (Witness \| RecordOfSelf), Candidate (fits x favors_zone), and bool chronicles. _Roles:_ Standing attunement (egoism, altruism, truth_stance), interest-axis orientation in evil_cell, care vs. egoism act classifier, fair vs. zone-favoring pick, and frozen vs. tracking record. _Rules:_ Egoism holds iff s n = COwnZone for all n; evil_cell requires both against_will and own_interest; displacement holds iff some step is not CTruth; frozen_record disagrees with alt infinitely often. _P4:_ Process-indexed attunement over nat steps with constructive witness generation (n or S n) for unbounded epistemic disagreement, using zero axioms.
- **Classical counterpart.** Psychological/ethical egoism vs. altruism dichotomy; here reframed via a three-valued Center chronicle (CTruth \| COwnZone \| COtherZone) where both egoism and altruism displace truth
- **Tags.** smalldirs, ethics, egoism, stance-chronicle, 0-axioms
- **Notes.** Фактический счёт: 19 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 41 объявлений Closed under the global context. В строке 275 исходного файла оставлена диагностическая команда Print Assumptions egoism_canon. Карточка Carbon (этап 1, порция 08, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (41):**

| name | kind | role |
|---|---|---|
| `Center` | Inductive | Трёхзначный тип центра внимания: истина, собственная эго-зона или чужая зона |
| `Stance` | Definition | Хроника установки как последовательность центров внимания по шагам nat -> Center |
| `self_serving_act` | Definition | Предикат корыстного акта на шаге n как нахождения собственной зоны в центре |
| `egoism` | Definition | Предикат эгоизма как постоянной установки на собственную зону на каждом шаге |
| `altruism` | Definition | Предикат альтруизма как постоянной установки на чужую зону на каждом шаге |
| `truth_stance` | Definition | Предикат установки на истину как удержания CTruth на каждом шаге |
| `egoism_births_acts` | Theorem | Вывод корыстности каждого отдельного шага из постоянной эгоистической установки |
| `one_act` | Definition | Конкретная хроника с единственным корыстным нулевым шагом и истиной на всех последующих |
| `act_is_not_stance` | Theorem | Несводимость установки к одному шагу: корысть на нуле не делает хронику one_act эгоизмом |
| `evil_cell` | Definition | Булева функция злой клетки матрицы намерения как конъюнкции попрания воли и своего интереса |
| `orientation_alone_not_evil` | Theorem | Отсутствие зла при преследовании своего интереса с согласия воли Другого (законный обмен) |
| `evil_needs_both` | Theorem | Критерий равенства evil_cell единице тогда и только тогда, когда оба булевых фактора истинны |
| `egoism_plus_trampling_is_evil` | Theorem | Переход ориентации на свой интерес в полюс зла при соединении с попранием чужой воли |
| `Act` | Record | Структура единичного поступка с центром внимания и булевым признаком пользы для себя |
| `care_act` | Definition | Предикат заботы о себе: истина остаётся в центре при наличии пользы для себя |
| `egoism_act` | Definition | Предикат эгоистического акта: в центре внимания стоит собственная зона |
| `care_is_not_egoism` | Theorem | Несовместимость акта заботы о себе и эгоистического акта по различию их центра |
| `boundary_is_center_not_beneficiary` | Theorem | Существование пары актов с одинаковой пользой для себя, различающихся как забота и эгоизм |
| `Entity` | Inductive | Двухэлементный тип сущности: живой свидетель (Witness) или запись о себе (RecordOfSelf) |
| `can_will` | Definition | Булев признак способности волить, истинный для свидетеля и ложный для записи |
| `serves_record` | Definition | Предикат служения записи, когда на каждом шаге в центре стоит своя или чужая зона |
| `egoism_serves_record` | Theorem | Включение эгоистической установки в класс установок, служащих записи вместо свидетеля |
| `record_returns_no_will` | Theorem | Фиксация неспособности записи о себе к ответному волению (can_will RecordOfSelf = false) |
| `displaced` | Definition | Предикат вытеснения истины из центра хотя бы на одном шаге хроники |
| `egoism_displaces` | Theorem | Вытеснение истины всякой эгоистической установкой уже на нулевом шаге |
| `altruism_displaces` | Theorem | Вытеснение истины всякой альтруистической установкой тем же замещением на нулевом шаге |
| `third_center_exists` | Theorem | Попарная различимость трёх конструкторов центра внимания CTruth, COwnZone и COtherZone |
| `antipode_is_truth_not_altruism` | Theorem | Сопоставление невытесняющей установки на истину и существующей вытесняющей альтруистической установки |
| `Candidate` | Record | Структура кандидата с булевыми признаками соответствия роли и благоприятствования эго-зоне |
| `fair_pick` | Definition | Справедливый отбор оператора, читающий только признак соответствия кандидата роли |
| `egoist_pick` | Definition | Пристрастный отбор эгоистического оператора, читающий благоприятствование собственной зоне |
| `egoist_assignment_unjust` | Theorem | Существование неподходящего кандидата, отвергаемого честным отбором и принимаемого эгоистическим |
| `injustice_witnessed` | Theorem | Существование кандидата, на котором эгоистический и справедливый отборы дают разные ответы |
| `alt` | Fixpoint | Рекурсивная чередующаяся булева последовательность как модель изменяющейся живой правды |
| `frozen_record` | Definition | Постоянная ложная последовательность как модель замороженного образа себя |
| `updated_record` | Definition | Следящая запись, тождественно совпадающая с чередующейся последовательностью alt |
| `frozen_misses_unboundedly` | Theorem | Неограниченная расходимость замороженной записи с чередующейся правдой после любого шага n |
| `updated_never_misses` | Theorem | Точное совпадение обновляемой записи с текущей правдой alt на каждом шаге |
| `illusion_of_self_knowledge` | Definition | Предикат иллюзии самопознания как расхождения записи r с правдой alt на шаге n |
| `egoism_breeds_illusion` | Theorem | Существование шага, на котором замороженная запись порождает иллюзию самопознания |
| `egoism_canon` | Theorem | Итоговая семичленная конъюнкция всех структурных тезисов канона об эгоизме |

**Key lemmas (deep):**

- **`boundary_is_center_not_beneficiary`** - Доказывает без внешних посылок существование двух актов mkAct CTruth true и mkAct COwnZone true с равным полем benefits_self = true, первый из которых удовлетворяет care_act, а второй — egoism_act. _(ethics, egoism, taxonomy, 0-axioms)_
- **`antipode_is_truth_not_altruism`** - Доказывает конъюнкцию двух утверждений о хрониках Stance: любая хроника с truth_stance никогда не удовлетворяет displaced, тогда как константная хроника COtherZone удовлетворяет одновременно altruism и displaced. _(ethics, egoism, trichotomy, 0-axioms)_
- **`frozen_misses_unboundedly`** - Для любого порога n : nat конструктивно предъявляет шаг m >= n (равный n или S n по разбору значения alt n), на котором константа frozen_record m = false не равна чередующейся функции alt m. _(ethics, epistemic-blindness, process, 0-axioms)_
- **`egoism_canon`** - Собирает в единую замкнутую семичленную конъюнкцию результаты о порождении актов установкой, булевой клетке зла, границе с заботой, безвольности записи, истинном антиподе, несправедливом отборе и неограниченных промахах замороженной записи. _(ethics, capstone, 0-axioms)_

**Uniqueness - score 2 (methods).** Самодостаточная дискретная формализация этико-эпистемической схемы эгоизма как хронической установки nat -> Center с трёхзначным расщеплением дихотомии эгоизм/альтруизм через центр истины.
> _Caveat:_ Все сущностные тезисы («запись не волит», «живая правда движется») закодированы минимальными игрушечными определениями (can_will RecordOfSelf := false и чередующимся битом alt), а связь с KnowledgeEgoZone и EthicsIntentDeep воспроизведена дублированием локальных типов без импорта.

---

## #2102 - `src/ethics/EthicsEvil.v` - score 2 (methods)

**Taxonomy of Evil: Untruthful Intent, Relational Punishability, and Instrumental Motive**

- **Topic.** Classifies Wrong values from EthicsModality into evil (intent = false) vs. honest error (intent = true) independently of magnitude, defines relational punishability requiring a distinct affected party, models illusion as filled yet non-corresponding Content, and defines Motive as a two-constructor instrumental type.
- **Role.** Core first-wave ethics module building on EthicsStatus and EthicsModality, imported downstream by EthicsCapstone.
- **Counts.** Qed 11 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Arith; ToS: ethics.EthicsStatus, ethics.EthicsModality
- **E/R/R.** _Elements:_ Imported Wrong (intent x magn), EvilAct (actor, affected : nat; w : Wrong), Content (filled, corresponds : bool), and two-constructor Motive. _Roles:_ Intent-based evil/error split, internal vs. external relational scope for punishability, illusion vs. empty_content ontological status, and instrumental motivation. _Rules:_ Evil holds iff intent = false regardless of magnitude; punishable requires is_evil and affected <> actor; illusion has filled = true and corresponds = false. _P4:_ Decidable finite boolean/nat classification with zero axioms; absence of radical evil is explicitly flagged in header comments as a constructor-level modeling choice.
- **Classical counterpart.** Augustinian privatio boni and Kantian radical evil debates; here modeled via finite records opposing filled-but-non-corresponding content to emptiness and restricting Motive to instrumental constructors
- **Tags.** smalldirs, ethics, evil-taxonomy, relational-ethics, 0-axioms
- **Notes.** Фактический счёт: 11 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 22 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 08, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (22):**

| name | kind | role |
|---|---|---|
| `is_evil` | Definition | Предикат зла на записи Wrong как ложности булева поля намерения (intent = false) |
| `is_error` | Definition | Предикат честной ошибки на записи Wrong как истинности поля намерения (intent = true) |
| `evil_xor_error` | Theorem | Исчерпывающая дизъюнкция зла и честной ошибки для любого значения Wrong |
| `evil_not_error` | Theorem | Взаимоисключаемость предикатов зла и честной ошибки на одном значении Wrong |
| `deep_error_not_evil` | Theorem | Классификация записи mkWrong true m как честной ошибки при любой глубине m |
| `shallow_lie_is_evil` | Theorem | Классификация мелкой лжи mkWrong false 1 как зла |
| `evil_independent_of_magn` | Theorem | Сохранение статуса зла у mkWrong false m при любых двух магнитудах m1 и m2 |
| `EvilAct` | Record | Структура реляционного акта с номерами деятеля, затронутого лица и характеристикой Wrong |
| `internal` | Definition | Предикат внутреннего акта, в котором затронутое лицо совпадает с деятелем |
| `external` | Definition | Предикат внешнего акта, затрагивающего отличного от деятеля субъекта |
| `punishable` | Definition | Предикат наказуемости акта как конъюнкции злого умысла и внешнего затронутого |
| `internal_not_punishable` | Theorem | Ненаказуемость внутреннего акта (зла к самому себе) ввиду отсутствия второго пострадавшего |
| `external_error_not_punishable` | Theorem | Ненаказуемость внешнего акта при честной ошибке намерения |
| `Content` | Record | Двухбулева запись содержания с флагами заполненности и соответствия порядку |
| `truth_content` | Definition | Предикат истинного содержания: заполнено и соответствует |
| `illusion` | Definition | Предикат иллюзии (содержания зла): заполнено, но не соответствует |
| `empty_content` | Definition | Предикат пустого содержания (незаполненности) |
| `illusion_not_empty` | Theorem | Непустота иллюзии как отличие положительно заполненного зла от чистого ничто |
| `illusion_not_corresponds` | Theorem | Ложность признака соответствия у всякого иллюзорного содержания |
| `illusion_vs_truth_same_filled` | Theorem | Совпадение признака заполненности у иллюзии и истинного содержания при различии лишь в соответствии |
| `Motive` | Inductive | Двухконструкторный индуктивный тип инструментальных мотивов: собственная выгода или избегание боли |
| `no_radical_motive` | Theorem | Исчерпание типа Motive двумя инструментальными конструкторами OwnBenefit и AvoidPain |

**Key lemmas (deep):**

- **`internal_not_punishable`** - При посылке internal a (то есть affected a = actor a) доказывает ~ punishable a для любого a : EvilAct, поскольку punishable требует неравенства external a (affected a <> actor a). _(ethics, punishability, relational, 0-axioms)_
- **`external_error_not_punishable`** - При посылках external a и is_error (w a) (то есть intent (w a) = true) доказывает ~ punishable a через несовместимость evil_not_error с требованием is_evil (w a). _(ethics, mens-rea, 0-axioms)_
- **`illusion_not_empty`** - Для любой записи c : Content с посылкой illusion c (filled c = true /\ corresponds c = false) опровергает empty_content c (filled c = false), формализуя отличие иллюзии от пустой привации. _(ethics, ontology-of-evil, 0-axioms)_

**Uniqueness - score 2 (methods).** Четырёхчастная булево-реляционная таксономия зла в Coq, разводящая вид умысла и магнитуду вреда, внутренние и внешние акты, а также заполненную иллюзию и пустую привацию.
> _Caveat:_ Все доказательства элементарны (разбор булевых полей и конструкторов), а теорема no_radical_motive истинна исключительно по определению двухконструкторного типа Motive := OwnBenefit | AvoidPain, что честно оговорено в шапке файла.

---

## #2103 - `src/ethics/EthicsIntentDeep.v` - score 2 (methods)

**Deep Intent Polarity: Will-by-Beneficiary Matrix, Attraction Split, and Address Test**

- **Topic.** Classifies six-field Act records across the 2x2 matrix of (Other's will x beneficiary), placing evil and good on opposite diagonal poles while excluding off-diagonal paternalism and exchange, splitting good from merely_correct via absence of self-attraction, restricting pleasure_motive under well-formedness to non-good acts, and exposing paternalistic rationalization when claimed target (trouble) differs from actual address (choice).
- **Role.** Self-contained second-wave ethics module refining the subjective intent polarity of EthicsEvil; echoed in Boolean shadow form by EthicsEgoism.
- **Counts.** Qed 16 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Bool, List, Arith, Lia
- **E/R/R.** _Elements:_ Two-valued enums WillRel, Beneficiary, Target, six-field Act record, and three-field Defense record (claimed, address, early). _Roles:_ Diagonal poles (evil, good), off-diagonal cells (paternalism, exchange), attraction-split cell (merely_correct), receiver endorsement, and honest defense vs. rationalization. _Rules:_ Well-formedness wf stipulates pleasure_motive -> attraction; good requires AccordingWill, OtherGoals, attraction = false, repulsion = true; honest_defense requires claimed = address. _P4:_ Boolean reflection lemmas (evil_b_reflect, good_b_reflect) ensure computable polarity classification over finite records with zero axioms.
- **Classical counterpart.** Kantian duty vs. inclination (Pflicht vs. Neigung) and Volenti non fit injuria; here formalized as a six-field boolean/enum Act classification with decidable reflection and a target-address test
- **Tags.** smalldirs, ethics, intent-matrix, boolean-reflection, 0-axioms
- **Notes.** Фактический счёт: 16 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 32 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 08, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (32):**

| name | kind | role |
|---|---|---|
| `WillRel` | Inductive | Двухзначный тип отношения поступка к воле Другого: против воли или согласно воле |
| `Beneficiary` | Inductive | Двухзначный тип движущего интереса: собственные цели или цели Другого |
| `Act` | Record | Шестипольная запись субъективной структуры акта (умысел, отношение к воле, бенефициар, притяжение, отталкивание, мотив удовольствия) |
| `wf` | Definition | Условие корректности модели акта: мотив удовольствия влечёт наличие собственного притяжения |
| `evil` | Definition | Предикат полюса зла: наличие умысла, действие против воли Другого и ради собственных целей |
| `good` | Definition | Предикат полюса добра: согласие с волей Другого, ради его целей, без притяжения и из отталкивания от неделания |
| `paternalism` | Definition | Предикат внеполярной клетки патернализма: против воли Другого, но ради его целей |
| `exchange` | Definition | Предикат внеполярной клетки обмена: согласно воле Другого и ради собственных целей |
| `merely_correct` | Definition | Предикат просто правильного поступка в клетке согласия при наличии собственного притяжения |
| `no_intent_no_evil` | Theorem | Отсутствие зла при отсутствии умысла (has_intent = false) |
| `evil_good_exclusive` | Theorem | Взаимоисключаемость полюсов зла и добра на любом акте |
| `paternalism_not_evil` | Theorem | Непринадлежность патернализма к полюсу зла ввиду ориентации на цели Другого |
| `paternalism_not_good` | Theorem | Непринадлежность патернализма к полюсу добра ввиду действия против воли Другого |
| `exchange_not_evil` | Theorem | Непринадлежность добровольного обмена к полюсу зла |
| `exchange_not_good` | Theorem | Непринадлежность обмена ради своих целей к полюсу добра |
| `attraction_blocks_good` | Theorem | Блокировка статуса добра при наличии собственного притяжения к акту |
| `merely_correct_not_good` | Theorem | Отличие просто правильного поступка по склонности от полюса добра |
| `good_no_pleasure_motive` | Theorem | Невозможность мотива собственного удовольствия у доброго акта при условии дисциплины wf |
| `sadistic_evil_exists` | Theorem | Существование корректного (wf) злого акта с активным мотивом удовольствия |
| `good_act_exists` | Theorem | Существование корректного (wf) доброго акта (непротиворечивость определения good) |
| `endorsed_by_receiver` | Definition | Предикат одобрения акта получателем (действие согласно его воле) |
| `evil_fails_receiver_test` | Theorem | Непрохождение злым актом теста одобрения со стороны получателя |
| `evil_b` | Definition | Вычислимая булева функция распознавания полюса зла |
| `good_b` | Definition | Вычислимая булева функция распознавания полюса добра |
| `evil_b_reflect` | Lemma | Эквивалентность булева распознавателя evil_b и пропозиционального предиката evil |
| `good_b_reflect` | Lemma | Эквивалентность булева распознавателя good_b и пропозиционального предиката good |
| `Target` | Inductive | Двухзначный тип мишени вмешательства: сама беда (TheTrouble) или чужой выбор (TheChoice) |
| `Defense` | Record | Структура защитного заявления с заявленной целью, фактическим адресатом и признаком упреждения |
| `honest_defense` | Definition | Предикат честной защиты как совпадения заявленной цели с фактическим адресатом действия |
| `rationalization` | Definition | Предикат патерналистской рационализации: заявлена борьба с бедой, но атакован чужой выбор |
| `rationalization_dishonest` | Theorem | Нечестность всякой защиты, подменяющей борьбу с бедой подавлением чужого выбора |
| `genuine_anti_trouble_exists` | Theorem | Существование честного упреждающего действия, направленного непосредственно на беду |

**Key lemmas (deep):**

- **`good_no_pleasure_motive`** - При посылках wf a (pleasure_motive a = true -> attraction a = true) и good a (включающей attraction a = false) доказывает pleasure_motive a = false разбором булева значения мотива удовольствия. _(ethics, intent-polarity, asymmetry, 0-axioms)_
- **`evil_b_reflect`** - Для произвольной записи a : Act устанавливает двустороннюю эквивалентность evil_b a = true <-> evil a полным конечным перебором полей has_intent, will_rel и benef. _(ethics, reflection, decidability, 0-axioms)_
- **`rationalization_dishonest`** - При посылке rationalization d (claimed d = TheTrouble /\ address d = TheChoice) доказывает ~ honest_defense d (claimed d <> address d) прямой дискриминацией конструкторов типа Target. _(ethics, paternalism, rationalization, 0-axioms)_

**Uniqueness - score 2 (methods).** Конечная булево-рефлексивная формализация матрицы «воля Другого × бенефициар» с асимметричным расщеплением клетки согласия по притяжению/отталкиванию и проверкой патерналистской рационализации по адресату.
> _Caveat:_ Модель целиком сводится к конечным таблицам истинности над 6-польной записью Act и 3-польной Defense; поле early в Defense используется только в экзистенциальном примере genuine_anti_trouble_exists и не входит в определение honest_defense.

---

## #2104 - `src/ethics/EthicsModality.v` - score 2 (methods)

**Constructive Ethical Bivalence, Option Demarcation, and Intent-Magnitude Orthogonality**

- **Topic.** Defines the two-valued Status core induced by threshold comparison from EthicsStatus, models ethical demarcation via Choice -> option Status so non-engagement yields None rather than a third truth value, and introduces the product record Wrong = Intent x Magnitude with constructive independence witnesses.
- **Role.** Foundational modality layer above EthicsStatus, supplying Status and Wrong to EthicsEvil, EthicsResponsibility, and EthicsCapstone.
- **Counts.** Qed 14 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Arith; ToS: ethics.EthicsStatus
- **E/R/R.** _Elements:_ Two-constructor Status (Correct \| Incorrect), Choice (at_stake : bool; cthr, cfit : nat), and Wrong (intent : bool; magn : nat). _Roles:_ Sharp bivalent evaluation core (status_of), domain demarcation gate (engaged / eth_status : option Status), and two-axis wrongness parameterization. _Rules:_ status_of returns Correct iff thr <=? fit; eth_status returns Some iff at_stake = true; Intent and Magnitude vary independently in Wrong. _P4:_ Constructive excluded middle on the decidable threshold fragment without invoking classical logic, separating domain applicability (option) from polarity values.
- **Classical counterpart.** Three-valued / supervaluationist deontic logic vs. bivalence; here non-engagement is typed via option Status (None = no ethical question) keeping Status strictly bivalent without classic
- **Tags.** smalldirs, ethics, modality, bivalence, 0-axioms
- **Notes.** Фактический счёт: 14 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 22 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 08, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (22):**

| name | kind | role |
|---|---|---|
| `Status` | Inductive | Двухзначный индуктивный тип этического статуса: Correct или Incorrect |
| `status_of` | Definition | Вычисление статуса Correct/Incorrect сравнением соответствия fit с порогом thr |
| `status_bivalent` | Theorem | Исчерпывающая двузначность любого элемента типа Status |
| `status_exclusive` | Theorem | Несовпадение конструкторов Correct и Incorrect (закон исключающего L2) |
| `status_correct_iff` | Theorem | Эквивалентность значения status_of = Correct и пропозиционального порога correct thr fit |
| `status_incorrect_iff` | Theorem | Эквивалентность значения status_of = Incorrect и отрицания correct thr fit |
| `no_neutral_third` | Theorem | Пустота любого предиката на Status, одновременно исключающего Correct и Incorrect |
| `Choice` | Record | Структура выбора с булевым флагом задействования порядка (at_stake), порогом и соответствием |
| `engaged` | Definition | Предикат вовлечённости выбора в этическую зону (at_stake = true) |
| `eth_status` | Definition | Частичная функция этического статуса в option Status, возвращающая None вне зоны порядка |
| `engaged_iff_status` | Theorem | Эквивалентность задействования выбора и существования определённого статуса Some s |
| `not_engaged_no_status` | Theorem | Отсутствие этического статуса (eth_status = None) при незадействованном порядке |
| `non_engagement_not_third_value` | Theorem | Несовместимость отсутствия статуса None с существованием какого-либо значения s : Status |
| `sharp_core` | Theorem | Резкая дизъюнкция Some Correct или Some Incorrect для всякого задействованного выбора |
| `Intent` | Definition | Булев тип вида намерения (true — ориентация на правду, false — на не-правду) |
| `Magnitude` | Definition | Числовой тип глубины (магнитуды) отклонения как nat |
| `Wrong` | Record | Двухпольная запись неправого исхода, спаривающая вид намерения и магнитуду |
| `intent_magn_independent` | Theorem | Реализуемость любой пары вида намерения и магнитуды в записи Wrong |
| `deep_honest_error` | Example | Конкретный свидетель глубокой честной ошибки с правдивым намерением и магнитудой 100 |
| `shallow_lie` | Example | Конкретный свидетель мелкой лжи с неправдивым намерением и магнитудой 1 |
| `magn_does_not_fix_intent` | Theorem | Существование двух записей Wrong с равной магнитудой 5 и противоположным намерением |
| `intent_does_not_fix_magn` | Theorem | Существование двух записей Wrong с одинаковым неправдивым намерением и разной магнитудой |

**Key lemmas (deep):**

- **`no_neutral_third`** - Для любого предиката P : Status -> Prop при посылках (forall s, P s -> s <> Correct) и (forall s, P s -> s <> Incorrect) доказывает forall s, ~ P s разбором двух конструкторов типа Status. _(ethics, bivalence, constructive-l3, 0-axioms)_
- **`engaged_iff_status`** - Для любой записи c : Choice устанавливает эквивалентность engaged c (at_stake c = true) <-> exists s, eth_status c = Some s разбором булева флага at_stake c. _(ethics, demarcation, option-type, 0-axioms)_
- **`status_correct_iff`** - Для любых thr, fit : nat доказывает status_of thr fit = Correct <-> correct thr fit через стандартную эквивалентность Nat.leb_le без использования аксиом. _(ethics, reflection, 0-axioms)_

**Uniqueness - score 2 (methods).** Чистое типовое разделение двузначного этического ядра Status и области применимости этической оценки через option Status, дополненное декартовым разложением неправого исхода на вид и магнитуду.
> _Caveat:_ Теоремы об отсутствии третьего значения и ортогональности Wrong являются прямыми следствиями двухконструкторности индуктивного типа Status и свободной записи из двух полей (bool * nat).

---

## #2105 - `src/ethics/EthicsPathWisdom.v` - score 2 (methods)

**Tech-Will Orthogonality, Wisdom as Conjunction, and Non-Erasing Acknowledgment Spiral**

- **Topic.** Models act-filling via Fill (tech : nat, will : bool) to separate technical skill from truth-will, defines wise as meeting both the technical threshold and truth-will (excluding both skilled sophists and low-tech truthful actors), and models path dynamics on PState (st_will x depth) where untruthful steps increment depth while acknowledgment restores st_will = true while preserving historical depth.
- **Role.** First-wave ethics module formalizing path dynamics and wisdom, imported directly by EthicsAI and EthicsCapstone.
- **Counts.** Qed 12 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Arith, Lia
- **E/R/R.** _Elements:_ Fill record (tech : nat; will : bool) and path state record PState (st_will : bool; depth : nat). _Roles:_ Sophist vs. truthful simpleton corners, composite wisdom predicate (wise / finds_truth), diverging untruth spiral (step), and exit operator (acknowledgment). _Rules:_ wise thr f holds iff thr <= tech f and will = true; step increments depth iff st_will = false; acknowledgment sets st_will := true while keeping depth unchanged. _P4:_ Discrete step-indexed state transition where untruthful persistence diverges unboundedly in depth while historical depth remains irreversible (L5) upon exit.
- **Classical counterpart.** Aristotelian techne vs. phronesis (cleverness/deinotes vs. practical wisdom); here modeled as a product record Fill (nat x bool) and a discrete spiral step function on PState
- **Tags.** smalldirs, ethics, wisdom, state-machine, 0-axioms
- **Notes.** Фактический счёт: 12 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 20 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 08, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (20):**

| name | kind | role |
|---|---|---|
| `Fill` | Record | Двухпольная запись заполнения акта: числовой уровень техники и булева ориентация воли |
| `tech_will_independent` | Theorem | Реализуемость любой пары уровня техники и ориентации воли в типе Fill |
| `sophist` | Definition | Предикат софиста как заполнения с неправдивой ориентацией воли (will = false) |
| `simpleton_truthful` | Definition | Предикат правдиво ориентированного заполнения (will = true) при произвольной технике |
| `sophist_example` | Theorem | Конкретный свидетель технически умелого софиста с уровнем техники 100 и неправдивой волей |
| `tech_does_not_fix_will` | Theorem | Существование двух заполнений с одинаковой техникой 5 и противоположной волей |
| `wise` | Definition | Предикат мудрости как конъюнкции достижения порога техники и правдивой воли |
| `sophist_not_wise` | Theorem | Несовместимость статуса софиста с мудростью при любом пороге техники |
| `low_tech_not_wise` | Theorem | Отсутствие полной мудрости при технике ниже порога (tech f < thr) даже у правдивого деятеля |
| `wise_needs_both` | Theorem | Разложение условия мудрости на оба необходимых компонента: порог техники и правдивую волю |
| `finds_truth` | Definition | Синонимичный предикат надёжного нахождения правды (thr <= tech f /\ will f = true) |
| `wise_iff_finds_truth` | Theorem | Двусторонняя эквивалентность мудрости wise и нахождения правды finds_truth |
| `PState` | Record | Структура состояния пути с булевой ориентацией воли и накопленной глубиной искажения |
| `step` | Definition | Функция шага пути без признания: стабилизирует правду и увеличивает глубину при не-правде |
| `acknowledgment` | Definition | Оператор признания: разворачивает волю к правде, сохраняя накопленную глубину |
| `acknowledgment_exits` | Theorem | Истинность ориентации на правду сразу после применения оператора признания |
| `spiral_deepens` | Theorem | Строгий рост глубины искажения на единицу за шаг при неправдивой воле (st_will = false) |
| `truth_stable` | Theorem | Неподвижность состояния пути под действием step при правдивой ориентации воли |
| `recovery_always_possible` | Theorem | Достижимость состояния с правдивой волей из любого исходного состояния PState через признание |
| `acknowledgment_keeps_depth` | Theorem | Сохранение числовой глубины истории искажения при развороте воли оператором признания |

**Key lemmas (deep):**

- **`sophist_not_wise`** - Для любых thr : nat и f : Fill при посылке sophist f (will f = false) опровергает wise thr f (thr <= tech f /\ will f = true) прямой подстановкой булева поля will. _(ethics, wisdom, sophistry, 0-axioms)_
- **`low_tech_not_wise`** - Для любых thr : nat и f : Fill при посылке tech f < thr доказывает ~ wise thr f арифметическим противоречием lia с условием thr <= tech f. _(ethics, wisdom, threshold, 0-axioms)_
- **`spiral_deepens`** - При посылке st_will s = false для состояния s : PState доказывает depth (step s) = S (depth s), моделируя монотонное углубление искажения на каждом шаге без признания. _(ethics, spiral-process, 0-axioms)_
- **`acknowledgment_keeps_depth`** - Для любого состояния s : PState без дополнительных посылок доказывает depth (acknowledgment s) = depth s: выход из спирали через признание меняет st_will на true, но сохраняет историю depth. _(ethics, irreversibility, l5, 0-axioms)_

**Uniqueness - score 2 (methods).** Лаконичная автоматная модель этического пути на паре (st_will, depth), совмещающая обратимость ориентации воли (выход из спирали через acknowledgment) с необратимостью накопленной глубины искажения.
> _Caveat:_ Предикаты wise и finds_truth определены буквально одной и той же формулой thr <= tech f /\ will f = true (поэтому wise_iff_finds_truth тавтологична), а recovery_always_possible сводится к конструированию пары mkPState true (depth s).

---

## #2106 - `src/ethics/EthicsResponsibility.v` - score 2 (methods)

**Freedom-Conditioned Responsibility, Restitution vs. Punishment, and Honest Ignorance**

- **Topic.** Defines responsibility on RAct as the conjunction of freedom and order-at-stake, separates restitution (triggered by factual harm) from punishment (triggered by untruthful intent), shows acknowledgment cancels punishment while preserving restitution, exempts unknown-unknowns with intent-to-know from inquiry duty, and scales punishment degree to zero when unfree.
- **Role.** First-wave ethics module formalizing responsibility conditions above EthicsModality, imported by EthicsCapstone.
- **Counts.** Qed 11 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Arith; ToS: ethics.EthicsModality
- **E/R/R.** _Elements:_ Four-field boolean record RAct (free, order_at_stake, harm, ra_intent : Intent) and three-constructor Epist enum (Known \| KnownUnknown \| UnknownUnknown). _Roles:_ Responsibility gate (responsible), bifurcated consequences (owes_restitution vs. deserves_punishment), post-acknowledgment state transformer, epistemic duty scope, and gated punish_degree. _Rules:_ responsible requires free = true and order_at_stake = true; restitution tracks harm = true while punishment tracks ra_intent = false; duty_applies holds only on KnownUnknown. _P4:_ Constructive boolean classification separating irreversible factual harm (restitution persists after acknowledgment) from reversible intent orientation.
- **Classical counterpart.** Legal/moral distinction between civil restitution (tort harm) and criminal punishment (mens rea), plus Rumsfeld-style epistemic ignorance tiers; here encoded on a four-boolean record and three-valued enum
- **Tags.** smalldirs, ethics, responsibility, restitution, 0-axioms
- **Notes.** Фактический счёт: 11 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 20 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 08, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (20):**

| name | kind | role |
|---|---|---|
| `RAct` | Record | Четырёхбулева запись подлежащего оценке акта: свобода, порядок на кону, факт вреда и вид намерения |
| `responsible` | Definition | Предикат ответственности как конъюнкции свободы деятеля и задействованности порядка |
| `forced_not_responsible` | Theorem | Полное отсутствие ответственности при несвободном (принуждённом) действии (free = false) |
| `not_at_stake_not_responsible` | Theorem | Отсутствие этической ответственности вне зоны порядка (order_at_stake = false) |
| `owes_restitution` | Definition | Предикат обязанности возмещения как конъюнкции ответственности и факта причинённого вреда |
| `deserves_punishment` | Definition | Предикат заслуженности наказания как конъюнкции ответственности и неправдивого намерения |
| `no_harm_no_restitution` | Theorem | Отсутствие обязанности возмещения при отсутствии фактического вреда (harm = false) |
| `honest_harm_restitution_no_punishment` | Theorem | Наличие возмещения без наказания при ответственном причинении вреда с честным намерением |
| `evil_harm_both` | Theorem | Одновременное наступление возмещения и наказания при ответственном причинении вреда со злым умыслом |
| `honest_never_punished` | Theorem | Неприменимость наказания к любому акту с правдивым намерением (ra_intent = true) |
| `after_acknowledgment` | Definition | Трансформация акта после признания: разворот намерения к true при неизменных остальных полях |
| `acknowledgment_cancels_punishment` | Theorem | Снятие заслуженности наказания после признания для любого исходного акта |
| `acknowledgment_keeps_restitution` | Theorem | Сохранение обязанности возмещения вреда после признания вины |
| `Epist` | Inductive | Трёхзначный тип эпистемического статуса: известное, известное-неизвестное и неизвестное-неизвестное |
| `duty_applies` | Definition | Предикат действия долга выяснения, срабатывающий на зоне KnownUnknown |
| `honest_ignorance` | Definition | Предикат честного незнания как конъюнкции намерения знать и зоны UnknownUnknown |
| `honest_ignorance_no_duty` | Theorem | Несрабатывание долга выяснения в ситуации честного незнания (UnknownUnknown) |
| `punish_degree` | Definition | Функция степени наказания, возвращающая меру вины при свободе и ноль при принуждении |
| `forced_zero_punish_degree` | Theorem | Обнуление числовой степени наказания при отсутствии свободы (free = false) |
| `free_full_punish_degree` | Theorem | Сохранение полной числовой меры вины в степени наказания при свободном выборе (free = true) |

**Key lemmas (deep):**

- **`honest_harm_restitution_no_punishment`** - При посылках responsible a, harm a = true и ra_intent a = true доказывает конъюнкцию owes_restitution a /\ ~ deserves_punishment a, разводя гражданско-фактическое возмещение и карательную вину. _(ethics, restitution, punishment, 0-axioms)_
- **`acknowledgment_keeps_restitution`** - При посылке owes_restitution a для акта a : RAct доказывает owes_restitution (after_acknowledgment a), так как оператор признания меняет только ra_intent на true, сохраняя free, order_at_stake и harm. _(ethics, acknowledgment, irreversibility, 0-axioms)_
- **`honest_ignorance_no_duty`** - Для любых i : bool и e : Epist при посылке honest_ignorance i e (i = true /\ e = UnknownUnknown) опровергает duty_applies e (e = KnownUnknown) различением конструкторов Epist. _(ethics, epistemic-duty, 0-axioms)_

**Uniqueness - score 2 (methods).** Чёткая булева декомпозиция условий ответственности на ось фактического вреда (возмещение, инвариантное относительно признания) и ось умысла (наказание, снимаемое признанием и обнуляемое принуждением).
> _Caveat:_ Все двадцать деклараций оперируют четырьмя булевыми полями и трёхэлементным перечислением Epist; градуальность свободы сведена к бинарному переключателю if free a then guilt else 0.

---

## #2107 - `src/ethics/EthicsStatus.v` - score 2 (methods)

**Decidable Role-Fit Gate, Pool Filtering, Argmax Selection, and Anti-Overqualification**

- **Topic.** Formalizes 'correct = fit >= threshold' over natural numbers with decidability and boolean reflection, filters candidate lists into valid pools, proves upper-bound and attainment properties for fold_right maximum selection (Mode A), models ties via distinct list indices, and proves Manhattan distance monotonicity above a target (anti-overqualification, Mode B).
- **Role.** Root module of the ToS ethics branch, providing correct and correct_dec to EthicsModality, EthicsEvil, and EthicsCapstone.
- **Counts.** Qed 15 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Arith, Lia, List
- **E/R/R.** _Elements:_ Natural-number fit scores (fit : nat), role thresholds (thr : nat), target levels (tgt : nat), and finite candidate lists (list nat). _Roles:_ Primary sufficiency gate (correct / passes), filtered candidate pool, Mode A maximizer (maxfit), tie witness (tie_at), and Mode B target-deviation metric (dist). _Rules:_ A candidate enters pool iff thr <= fit; maxfit attains an element of any non-empty list and bounds all members; for tgt <= f1 <= f2, dist f1 tgt <= dist f2 tgt. _P4:_ Fully constructive decidable screening and finite-list selection over nat without axioms or infinite choice.
- **Classical counterpart.** Teleological role-fit (Aristotelian ergon) vs. intuitionist moral non-naturalism; here formalized over nat fit scores with decidable threshold filtering and argmax / target-distance selection
- **Tags.** smalldirs, ethics, role-fit, candidate-selection, 0-axioms
- **Notes.** Фактический счёт: 15 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 21 объявлений Closed under the global context. Теорема tie_both_correct отбрасывает посылку tie_at l best и просто дублирует гипотезу correct thr best в конъюнкцию. Карточка Carbon (этап 1, порция 08, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (21):**

| name | kind | role |
|---|---|---|
| `correct` | Definition | Предикат соответствия элемента роли как достижения порога ЗДО (thr <= fit) |
| `correct_dec` | Theorem | Конструктивная разрешимость статуса соответствия в типе суммы {correct} + {~ correct} |
| `correct_or_not` | Theorem | Локальный закон исключённого третьего для предиката соответствия порогу |
| `passes` | Definition | Булева функция прохождения порога через сравнение thr <=? fit |
| `passes_reflect` | Theorem | Эквивалентность булева теста passes и пропозиционального предиката correct |
| `pool` | Definition | Фильтрация списка кандидатов по прохождению порога соответствия |
| `in_pool_iff` | Theorem | Характеризация членства в пуле как принадлежности исходному списку и прохождения порога |
| `pool_correct` | Theorem | Гарантия прохождения порога для всякого элемента отфильтрованного пула |
| `pool_nil_iff` | Theorem | Эквивалентность пустоты пула и отсутствия подходящих кандидатов в исходном списке |
| `maxfit` | Definition | Максимальное значение соответствия в списке кандидатов через правую свёртку Nat.max |
| `maxfit_upper` | Theorem | Доминирование maxfit над всеми элементами списка кандидатов |
| `maxfit_attained` | Theorem | Достижимость максимума maxfit на некотором элементе любого непустого списка |
| `tie_at` | Definition | Предикат ничьей как наличия двух различных индексов списка с одинаковым значением best |
| `mult_correct_example` | Example | Конкретный пример ничьей двух лучших кандидатов со значением 5 в списке [5; 5; 3] |
| `tie_both_correct` | Theorem | Дублирование свойства correct thr best в конъюнкцию при наличии ничьей на уровне best |
| `dist` | Definition | Симметричное расстояние между натуральными числах (a - b) + (b - a) |
| `dist_sym` | Theorem | Симметричность функции расстояния dist на натуральных числах |
| `dist_refl` | Theorem | Равенство нулю расстояния dist от любого натурального числа до самого себя |
| `anti_overqualified` | Theorem | Монотонность отклонения от цели tgt для кандидатов над целью (tgt <= f1 <= f2 -> dist f1 tgt <= dist f2 tgt) |
| `exact_fit_zero` | Theorem | Нулевое отклонение кандидата, точно совпадающего с целевой меркой tgt |
| `threshold_then_height` | Theorem | Одновременное выполнение порога и ограниченности сверху максимумом пула для всякого члена пула |

**Key lemmas (deep):**

- **`pool_nil_iff`** - Для любого порога thr : nat и списка кандидатов l : list nat доказывает индукцией по l эквивалентность pool thr l = [] <-> (forall v, In v l -> ~ correct thr v). _(ethics, filtering, list-induction, 0-axioms)_
- **`maxfit_attained`** - При посылке непустоты списка l <> [] доказывает индукцией по l принадлежность In (maxfit l) l, гарантируя непустоту argmax-отбора в режиме A. _(ethics, argmax, finite-choice, 0-axioms)_
- **`anti_overqualified`** - Для любых tgt, f1, f2 : nat при посылках tgt <= f1 и f1 <= f2 доказывает арифметикой lia неравенство dist f1 tgt <= dist f2 tgt (режим B отбора «впору» без избыточной квалификации). _(ethics, allocation, metric, 0-axioms)_

**Uniqueness - score 2 (methods).** Конструктивная двухступенчатая модель ролевого отбора на конечных списках nat, объединяющая пороговый фильтр ЗДО с двумя режимами ранжирования (максимизацией и минимизацией перебора над целью).
> _Caveat:_ Теорема tie_both_correct содержит неиспользуемую посылку tie_at l best и доказывает тавтологическое удвоение гипотезы correct thr best -> correct thr best /\ correct thr best без обращения к индексам списка.

---

## #2108 - `src/ethics/EthicsTrueOrder.v` - score 2 (methods)

**True Order as Finite Upward-Consistent Hierarchy vs. Locally Optimal Mafia Counterexample**

- **Topic.** Models a system embedded in a finite hierarchy Tower (0..height) with level-wise boolean correctness, contrasting locally_optimal (level 0) with true_order (all levels k <= height), refuting the converse via a two-level mafia witness, proving boolean decidability via forallb over seq, and showing non-uniqueness of true_order across towers.
- **Role.** Standalone second-wave ethics module formalizing multi-level systemic alignment (R-110, R-113) using only Stdlib.
- **Counts.** Qed 9 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Bool, List, Arith, Lia
- **E/R/R.** _Elements:_ Tower record pairing a finite apex index (height : nat) with a level-wise correctness predicate (correct_at : nat -> bool). _Roles:_ Internal task optimality (locally_optimal at level 0), full vertical alignment (true_order across 0..height), and finite boolean checker (true_order_b). _Rules:_ true_order holds iff correct_at t k = true for all k <= height t; failure at any enclosing level j <= height refutes true_order; finite height terminates regress. _P4:_ Finite upward verification over seq 0 (S height) avoids infinite regress and yields constructive reflection without axioms.
- **Classical counterpart.** Internal/instrumental institutional efficiency (e.g. effective syndicate/mafia) vs. multi-level systemic harmony; here modeled as a bounded boolean tower 0..height
- **Tags.** smalldirs, ethics, hierarchy, boolean-reflection, 0-axioms
- **Notes.** Фактический счёт: 9 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 15 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 08, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (15):**

| name | kind | role |
|---|---|---|
| `Tower` | Record | Структура конечной иерархии объемлющих систем с высотой вершины height и булевой функцией правильности по уровням |
| `locally_optimal` | Definition | Предикат локальной оптимальности системы внутри собственной задачи на нулевом уровне |
| `true_order` | Definition | Предикат истинного порядка как правильности задачи на каждом уровне иерархии от 0 до height |
| `true_implies_local` | Theorem | Выводимость локальной оптимальности на уровне 0 из истинного порядка всей башни |
| `mafia` | Definition | Двухуровневый контрпример («мафия»): правильна на уровне 0, но нарушает объемлющий уровень 1 |
| `mafia_locally_optimal` | Theorem | Выполнение локальной оптимальности для башни mafia на нулевом уровне |
| `mafia_not_true_order` | Theorem | Опровержение истинного порядка для башни mafia из-за провала на первом уровне |
| `local_does_not_imply_true` | Theorem | Существование локально оптимальной башни, не являющейся истинным порядком |
| `breaks_above_not_true` | Theorem | Опровержение истинного порядка при ложности correct_at на любом уровне j <= height |
| `true_order_b` | Definition | Вычислимая булева проверка истинного порядка через forallb по отрезку seq 0 (S height) |
| `true_order_b_reflect` | Lemma | Эквивалентность булевой функции true_order_b и универсального предиката true_order |
| `apex_checked` | Theorem | Включение предельной инстанции (уровня height) в условие истинного порядка |
| `all_true` | Definition | Семейство башен произвольной высоты h с тождественно истинной функцией правильности |
| `all_true_is_true_order` | Theorem | Выполнение предиката истинного порядка для башни all_true любой высоты h |
| `true_order_not_unique` | Theorem | Существование двух различных башен (высот 0 и 1), обе из которых образуют истинный порядок |

**Key lemmas (deep):**

- **`local_does_not_imply_true`** - Без внешних посылок предъявляет башню mafia высоты 1 (correct_at 0 = true, correct_at 1 = false), доказывая конъюнкцию locally_optimal mafia /\ ~ true_order mafia. _(ethics, true-order, counterexample, 0-axioms)_
- **`true_order_b_reflect`** - Для любой башни t : Tower доказывает эквивалентность forallb (correct_at t) (seq 0 (S (height t))) = true <-> (forall k, k <= height t -> correct_at t k = true) через forallb_forall и in_seq. _(ethics, reflection, decidability, 0-axioms)_
- **`true_order_not_unique`** - Доказывает неединственность структуры с истинным порядком (exists t1 t2, t1 <> t2 /\ true_order t1 /\ true_order t2), предъявляя башни all_true 0 и all_true 1 различной высоты. _(ethics, non-uniqueness, 0-axioms)_

**Uniqueness - score 2 (methods).** Компактная конечная модель вертикального согласования систем по уровням 0..height с вычислимым булевым рефлектором и наглядным контрпримером локально эффективной, но системно разрушительной подсистемы.
> _Caveat:_ Содержательная связь между уровнями башни не моделируется (Tower хранит просто произвольную функцию nat -> bool), а неединственность в true_order_not_unique доказана тривиальным различением высот 0 <> 1 у двух тождественно истинных башен.

---

## #2123 - `src/information/ShannonUniqueness.v` - score 2 (methods)

**Dyadic uniqueness of additive information measures and rational trapping of f(3)**

- **Topic.** Defines additive, normalized (f(2)=1), and strictly monotone Q-valued information measures on equiprobable outcome counts nat -> Q, proving f(1)=0, f(b^k)=k*f(b), and exact uniqueness f(2^k)=k on the dyadic lattice. Under strict monotonicity, proves the first two rational interval bounds 1 < f(3) < 2 and 3/2 < f(3) < 2 toward log_2(3).
- **Role.** Standalone foundational leaf in src/information isolating the arithmetic Hartley/Khinchin skeleton over Q and its irrationality horizon.
- **Counts.** Qed 9 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Lqa, Lia, ZArith
- **E/R/R.** _Elements:_ Equiprobable outcome counts m, n : nat, dyadic powers 2^k, and rational information values f : nat -> Q. _Roles:_ Function f acts as equiprobable information measure, the dyadic lattice 2^k provides the exact bit skeleton, and rational bounds approximate non-dyadic values. _Rules:_ Logarithmic additivity f(m*n) = f(m) + f(n) for m,n > 0, bit normalization f(2) = 1, and strict monotonicity m < n -> f(m) < f(n). _P4:_ Uniqueness holds as a finite Element theorem on 2^k, while non-dyadic values like f(3) -> log_2(3) appear only via narrowing rational intervals.
- **Classical counterpart.** Hartley's equiprobable logarithmic measure f(mn) = f(m) + f(n) and the Shannon-Khinchin-Faddeev uniqueness theorem for entropy; here restricted to Q-valued functions on positive naturals where dyadic values f(2^k) = k are exact and monotonicity traps f(3) inside rational intervals (1, 2) and (3/2, 2).
- **Tags.** information-theory, hartley-measure, shannon-entropy, dyadic-lattice, methods, 0-axioms
- **Notes.** Фактический счёт: 9 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 12 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 08, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно. 15.12.2026 (аудит тома, Часть XVII, 347-а; только шапка): посылки аддитивности, нормировки и роста вместе не выполняет ни одна рациональная функция (`LogarithmProcess.no_rational_measure`); `mono_traps_three` и `mono_narrows_three` читаются о процессе.

**Lemmas (12):**

| name | kind | role |
|---|---|---|
| `additive` | Definition | предикат логарифмической аддитивности f(m*n) == f(m) + f(n) меры информации на натуральных числах m, n > 0 |
| `normalized` | Definition | условие нормировки информационной меры в один бит: f(2) == 1 |
| `monotone` | Definition | строгая монотонность меры информации по числу равновероятных исходов |
| `nat_pow_pos` | Lemma | строгая положительность натуральной степени b^k при положительном основании b |
| `injZ_succ` | Lemma | перевод следования натурального числа S k в прибавление рациональной единицы через inject_Z |
| `add_f1` | Lemma | вынужденное равенство нулю информации одного исхода f(1) == 0 из аддитивности |
| `f_pow_self` | Lemma | степенной закон f(b^k) == k * f(b) для любой аддитивной меры при b > 0 |
| `f_two_pow` | Lemma | точное совпадение аддитивной нормированной меры с k на диадической решётке 2^k |
| `uniqueness_dyadic` | Theorem | совпадение любых двух аддитивных нормированных мер информации на всех степенях двойки 2^k |
| `mono_traps_three` | Lemma | первичный интервальный зажим 1 < f(3) < 2 для аддитивной нормированной монотонной меры |
| `mono_narrows_three` | Lemma | уточнённый рациональный зажим 3 < 2 * f(3) < 4 через сравнение f(9) с f(8) и f(16) |
| `shannon_measure_M1` | Theorem | итоговая теорема M1: точные значения и единственность на 2^k плюс зажим 3/2 < f(3) < 2 при монотонности |

**Key lemmas (deep):**

- **`f_pow_self`** - При посылках additive f и (0 < b)%nat для любого показателя k : nat выполняется степенной закон f (b ^ k)%nat == inject_Z (Z.of_nat k) * f b, доказываемый индукцией по k с опорой на лемму add_f1 (f 1 == 0). _(hartley-measure, power-law, additive, 0-axioms)_
- **`uniqueness_dyadic`** - Для любых двух функций f, g : nat -> Q, удовлетворяющих additive и normalized (f 2 == 1, g 2 == 1), гарантируется точное совпадение f (2 ^ k)%nat == g (2 ^ k)%nat при всех k : nat; вне степеней двойки единственность без монотонности не утверждается. _(dyadic-lattice, uniqueness, information-measure, 0-axioms)_
- **`shannon_measure_M1`** - При условиях additive f и normalized f объединяет равенство f(2^k) == k, диадическую единственность с любой такой же мерой g и импликацию monotone f -> (3 # 2) < f 3 /\ f 3 < 2, полученную из сравнения f(8)=3 < f(9)=2*f(3) и f(3) < f(4)=2. _(shannon-khinchin, rational-bounds, monotone, 0-axioms)_

**Uniqueness - score 2 (methods).** Арифметическая декомпозиция мотива единственности информационной меры Хартли–Хинчина над Q: безусловная единственность f(2^k) = k на диадической решётке и явный показ двух шагов интервального зажима f(3) монотонностью.
> _Caveat:_ Формализована только мера Хартли f : nat -> Q на равновероятных исходах, а не энтропия Шеннона −Σ p_i log p_i на произвольных распределениях с аксиомой группировки; для f(3) доказаны лишь две конкретные оценки (1,2) и (3/2,2), а не бесконечный сходящийся процесс для всех простых.

---

## #2221 - `src/information/LogarithmProcess.v` - score 3 (new-framing)

**The measure of information on numbers of outcomes is a process; no rational measure exists**

- **Topic.** No rational function is additive, normalized and growing: f(3)=a/b would give 2^a=3^b. The process lg n k = log2(n^(2^k))/2^k has an error of at most 1/2^k, is such a measure, and is the only one; comparing it with a fraction is one comparison of whole numbers.
- **Role.** Base of EntropyUniqueness.v; explains the growth premise of ShannonUniqueness.v.
- **Counts.** Qed 25 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat, ZArith, QArith, Qabs, Qround, Lqa, Lia, List, Bool, Setoid, Morphisms; ToS: information.ShannonUniqueness; ToS: stdlib.DyadicBits; ToS: numbertheory.PrimeFactorization; ToS: numbertheory.ChebyshevPsiBounds
- **E/R/R.** _Elements:_ числа исходов; двоичные длины степеней _Roles:_ мера информации; её ступени _Rules:_ сложение при умножении чисел; единица на двух исходах; рост _P4:_ рациональной меры нет, процесс есть; погрешность каждой ступени известна
- **Classical counterpart.** Characterization of the logarithm by additivity and monotony — classical (Erdos 1946; Shannon 1948).
- **Tags.** logarithm, information, role-limit, uniqueness
- **Notes.** Создан 15.12.2026 (аудит тома «Математика», Часть XVII, 346-а). Все объявления Closed under the global context.

**Lemmas (28):**

| name | kind | role |
|---|---|---|
| `qn` | Definition |  |
| `qn_le` | Lemma |  |
| `qn_lt` | Lemma |  |
| `qn_plus` | Lemma |  |
| `qn_mult` | Lemma |  |
| `no_rational_measure` | Theorem | ★ рациональной меры с тремя правилами нет |
| `additivity_leaves_three_free` | Theorem | ★ двух правил мало: f(3) свободно |
| `width` | Definition |  |
| `width_pos` | Lemma |  |
| `lg/lg_settles` | Definition/Theorem | ★ процесс и его погрешность |
| `qn_width_pos` | Lemma |  |
| `digits_between` | Lemma |  |
| `digits_of_power` | Lemma |  |
| `lg_power_of_two` | Theorem |  |
| `lg_le` | Lemma |  |
| `lg_additive` | Theorem |  |
| `below` | Definition |  |
| `lg_compared_with_a_fraction` | Theorem | ★ сравнение с дробью за один шаг |
| `bernoulli_nat` | Lemma |  |
| `lg_gap` | Theorem |  |
| `same_limit` | Definition |  |
| `Measure/lg_is_a_measure/measure_is_unique` | Record/Theorem | ★ мера есть, и она одна |
| `width_grows` | Lemma |  |
| `one_over_width` | Lemma |  |
| `measure_of_power` | Lemma |  |
| `measure_is_trapped` | Lemma |  |
| `every_measure_is_lg` | Corollary |  |
| `no_rational_fills_log_three` | Theorem | ★ log₂3: роль есть, элемента нет |

**Key lemmas (deep):**

- **`no_rational_measure`** - Отсюда видно, что теоремы о рациональной f с посылкой роста (mono_traps_three) читаются только о процессе. _(vacuous premise, irrationality)_
- **`measure_is_unique`** - Число двоичных цифр у n^b зажимает b·F(n) между двумя целыми соседями. _(uniqueness)_

**Uniqueness - score 3 (new-framing).** Мера информации построена как процесс ℕ→ℚ с известной погрешностью, и доказано, что рациональной меры нет.
> _Caveat:_ Характеризация логарифма классическая; запись в Lean над вещественными числами есть в отдельном проекте.

---

## #2222 - `src/information/EntropyUniqueness.v` - score 3 (new-framing)

**Shannon's entropy is the only measure with four rules, on all rational distributions**

- **Topic.** Distributions are given by counts. Additivity, the unit, growth on even outcomes and the rule of grouping force -sum p log2 p; the measure exists as a process with a known error and depends on the probabilities alone. No continuity is asked.
- **Role.** Flagship theorem of Chapter 17.5.
- **Counts.** Qed 19 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat, ZArith, QArith, Qabs, Lqa, Lia, List, Setoid, Morphisms; ToS: information.ShannonUniqueness; ToS: information.LogarithmProcess; ToS: stdlib.FiniteSums
- **E/R/R.** _Elements:_ счёты исходов n₁…n_k _Roles:_ мера неопределённости распределения _Rules:_ сложение, единица, рост, группировка _P4:_ значения — процессы; равна ли энтропия дроби, решает EntropyExactness
- **Classical counterpart.** Shannon's uniqueness theorem (1948), Faddeev, Khinchin.
- **Tags.** entropy, Shannon, uniqueness, P4
- **Notes.** Создан 15.12.2026 (аудит тома «Математика», Часть XVII, 346-а). Все объявления Closed under the global context.

**Lemmas (23):**

| name | kind | role |
|---|---|---|
| `same_limit_refl` | Lemma |  |
| `same_limit_sym` | Lemma |  |
| `same_limit_trans` | Lemma |  |
| `same_limit_ext` | Lemma |  |
| `same_limit_plus` | Lemma |  |
| `same_limit_scale` | Lemma |  |
| `same_limit_lsum` | Lemma |  |
| `lg_one` | Lemma |  |
| `counts` | Definition |  |
| `whole` | Definition |  |
| `even` | Definition |  |
| `whole_pos` | Lemma |  |
| `whole_even` | Lemma |  |
| `share` | Definition |  |
| `shares_sum_to_one` | Lemma |  |
| `Entropy` | Record | четыре правила |
| `entropy_is_forced` | Lemma |  |
| `entropy_is_unique` | Theorem | ★ мера одна |
| `shannon/shannon_is_an_entropy` | Definition/Theorem | ★ она существует |
| `shannon_even` | Lemma |  |
| `measure_transfer` | Lemma |  |
| `shannon_is_the_only_one` | Theorem | ★ H = −Σ p·log₂p вынуждена |
| `shannon_settles/shannon_by_frequencies` | Theorem | погрешность; зависимость только от вероятностей |

**Key lemmas (deep):**

- **`shannon_is_the_only_one`** - Группировка выражает энтропию счётов через меру равновероятных исходов, а та единственна по LogarithmProcess. _(uniqueness, grouping)_

**Uniqueness - score 3 (new-framing).** Единственность энтропии — над процессами ℕ→ℚ, без вещественных чисел, непрерывности и аксиом.
> _Caveat:_ Теорема Шеннона классическая; запись в Lean над вещественными числами есть.

---

## #2223 - `src/information/EntropyInequalities.v` - score 2 (methods)

**The inequalities of information theory as comparisons of whole numbers**

- **Topic.** N times the entropy is the logarithm of N^N / prod n_i^n_i, so Gibbs' inequality with its equality case, the greatest entropy of the even distribution and the sign of the mutual information are comparisons of whole numbers; the entropy process inherits them.
- **Role.** Second half of Chapter 17.5: the inequalities that the page had left beyond its layer.
- **Counts.** Qed 33 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat, List, Lia, Bool, ZArith, QArith, Qabs, Lqa, Setoid; ToS: stdlib.compression.CompressionLimit; ToS: information.ShannonUniqueness; ToS: information.LogarithmProcess; ToS: information.EntropyUniqueness; ToS: stdlib.FiniteSums
- **E/R/R.** _Elements:_ целые счёты и их степени _Roles:_ расхождение; наибольшая неопределённость; общее двух систем _Rules:_ сравнение произведения степеней со степенью суммы _P4:_ логарифм не нужен: сравниваются два целых числа
- **Classical counterpart.** Gibbs' inequality, maximum entropy, non-negativity of mutual information — classical.
- **Tags.** entropy, Gibbs, mutual information
- **Notes.** Создан 15.12.2026 (аудит тома «Математика», Часть XVII, 346-а). Все объявления Closed under the global context.

**Lemmas (36):**

| name | kind | role |
|---|---|---|
| `nsum` | Definition |  |
| `nprod` | Definition |  |
| `nsum_cons` | Lemma |  |
| `nprod_cons` | Lemma |  |
| `nsum_scale` | Lemma |  |
| `nsum_plus` | Lemma |  |
| `nsum_ext` | Lemma |  |
| `nprod_ext` | Lemma |  |
| `nprod_mult` | Lemma |  |
| `nprod_pow_const` | Lemma |  |
| `nprod_pos` | Lemma |  |
| `nprod_pos_inv` | Lemma |  |
| `nprod_rigid` | Lemma |  |
| `nsum_zero` | Lemma |  |
| `gibbs/gibbs_equality` | Theorem | ★ неравенство Гиббса и случай равенства |
| `uniform_is_greatest/uniform_is_the_only_greatest` | Theorem | ★ наибольшая — у равномерного, и только у него |
| `uniform_attains` | Theorem |  |
| `nsum_prod` | Lemma |  |
| `nprod_prod` | Lemma |  |
| `nsum_swap` | Lemma |  |
| `nprod_swap` | Lemma |  |
| `row` | Definition |  |
| `col` | Definition |  |
| `total` | Definition |  |
| `cells` | Definition |  |
| `total_by_columns` | Lemma |  |
| `sum_cc` | Lemma |  |
| `sum_ww` | Lemma |  |
| `prod_cc` | Lemma |  |
| `mutual_information_nonneg/mutual_information_zero_iff` | Theorem | ★ взаимная информация и независимость |
| `joint_at_most_the_sum` | Theorem | пара не больше суммы |
| `self_powers` | Definition |  |
| `self_powers_pos` | Lemma |  |
| `lg_self_powers` | Lemma |  |
| `entropy_is_one_comparison/entropy_at_most_even` | Theorem | ★ перенос на процесс энтропии |
| `entropy_nonneg` | Theorem |  |

**Key lemmas (deep):**

- **`gibbs_equality`** - Равенство только при пропорциональных счётах; доказано индукцией без выпуклости логарифма. _(Gibbs, equality case)_

**Uniqueness - score 2 (methods).** Неравенства энтропии доказаны в целых числах, без логарифма и без аксиом.
> _Caveat:_ Классические факты; опора — CompressionLimit.gibbs_integer.

---

## #2224 - `src/information/EntropyExactness.v` - score 3 (new-framing)

**When the entropy of a rational distribution is an Element: one terminating criterion**

- **Topic.** The entropy of counts n_i with the sum N equals a rational number exactly when N^N is a power of two times prod n_i^n_i; one computation decides it. Dyadic counts pass, and so do 9, 8, 6, 1 of 24 with the entropy 7/4; three even outcomes do not.
- **Role.** Corrects and sharpens the cut of Chapter 17.5: 'not dyadic' does not mean 'role-limit'.
- **Counts.** Qed 12 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat, List, Lia, Bool, ZArith, QArith, Qabs, Lqa, Setoid; ToS: information.ShannonUniqueness; ToS: information.LogarithmProcess; ToS: information.EntropyUniqueness; ToS: information.EntropyInequalities; ToS: stdlib.FiniteSums
- **E/R/R.** _Elements:_ счёты; степени двойки _Roles:_ значение энтропии — Element или предел-роль _Rules:_ сравнение N^N с произведением степеней с точностью до степени двойки _P4:_ процесс дан всегда; равен ли он дроби, решается за конечное число шагов
- **Classical counterpart.** Rationality of log2 of a rational number — elementary number theory.
- **Tags.** entropy, Element, role-limit, decidability
- **Notes.** Создан 15.12.2026 (аудит тома «Математика», Часть XVII, 346-а). Все объявления Closed under the global context. Добавлен при перечитывании страницы 17.5: прежние слова «на всяком другом распределении — предел-роль» неверны.

**Lemmas (12):**

| name | kind | role |
|---|---|---|
| `odd_part` | Lemma |  |
| `odd_part_unique` | Lemma |  |
| `ratio_is_a_power_of_two` | Lemma |  |
| `self_powers_at_most` | Lemma |  |
| `is_exact/exactness_is_decided` | Definition/Theorem | ★ критерий вычисляется |
| `lg_tells_apart` | Lemma |  |
| `entropy_value` | Theorem | значение H = t/N |
| `entropy_is_an_element_iff` | Theorem | ★ равна дроби ровно тогда, когда отношение — степень двойки |
| `dyadic_is_exact` | Theorem | степени двойки проходят |
| `entropy_of_9_8_6_1` | Theorem | ★ 9, 8, 6, 1 из 24 — ровно 7/4 |
| `entropy_of_three_is_no_element` | Theorem | ★ три равных исхода — предел-роль |
| `entropy_exactness_capstone` | Theorem | ★ КАПСТОУН |

**Key lemmas (deep):**

- **`entropy_is_an_element_iff`** - Если b·log₂ отношения — целое, то целым числом двоек является и само отношение: нечётные части обязаны совпасть. _(criterion, odd part)_

**Uniqueness - score 3 (new-framing).** Граница Element / role-limit на энтропии рациональных распределений проведена одним терминирующим критерием.
> _Caveat:_ Арифметика элементарна; новое в корпусе — сам критерий и пример вне степеней двойки.

---

## #2225 - `src/information/CodeTreeLimit.v` - score 2 (methods)

**Every code tree: Kraft's equality and the entropy as the lower bound**

- **Topic.** For every binary code tree the sum of 2^(-l_i) is one; with any counts of the symbols the record is not shorter than the entropy, and it reaches it when the frequencies are the powers of two given by the depths.
- **Role.** General form of the one tree of VerifiedHuffman.v for Chapter 17.6.
- **Counts.** Qed 8 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat, ZArith, QArith, Lqa, Lia, List; ToS: stdlib.compression.VerifiedHuffman; ToS: stdlib.compression.CompressionLimit; ToS: stdlib.FiniteSums
- **E/R/R.** _Elements:_ кодовое дерево; глубины листьев; счёты символов _Roles:_ длина записи; её наименьшая граница _Rules:_ листья делят единицу пополам на каждом узле _P4:_ дерево конечно, обе стороны вычисляются
- **Classical counterpart.** Kraft's equality for complete trees and Shannon's lower bound — classical.
- **Tags.** Kraft, prefix code, entropy
- **Notes.** Создан 15.12.2026 (аудит тома «Математика», Часть XVII, 346-а). Все объявления Closed under the global context.

**Lemmas (11):**

| name | kind | role |
|---|---|---|
| `fold_is_lsum` | Lemma |  |
| `kraft_from_depth` | Lemma |  |
| `kraft_equality_every_tree` | Theorem | ★ равенство Крафта для всякого дерева |
| `height` | Fixpoint |  |
| `depth_bound` | Lemma |  |
| `kraft_whole` | Lemma |  |
| `leaves` | Definition |  |
| `record_length` | Definition |  |
| `leaves_counts` | Lemma |  |
| `tree_is_not_shorter_than_entropy` | Theorem | ★ запись не короче энтропии |
| `tree_reaches_entropy` | Theorem | ★ когда граница достигается |

**Key lemmas (deep):**

- **`tree_is_not_shorter_than_entropy`** - Глубины листьев дают веса 2^(−l); дальше — неравенство Гиббса в целых числах. _(Kraft, lower bound)_

**Uniqueness - score 2 (methods).** Граница Шеннона для всякого дерева — в целых числах, без аксиом.
> _Caveat:_ Классические факты; верхняя граница «энтропия плюс один бит» и наилучшее дерево Хаффмана не доказаны.

---

## #2226 - `src/information/BitsUncertainty.v` - score 2 (methods)

**Uncertainty of place and frequency in questions and bits**

- **Topic.** For a nonzero rational signal on 2^k points with s nonzero places and t nonzero Walsh frequencies, naming a place and naming a frequency take together at least k questions, and the bound is reached by a point and by a constant signal.
- **Role.** Puts a general theorem under the information principle of Chapter 17.7.
- **Counts.** Qed 5 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat, ZArith, QArith, Lqa, Lia; ToS: information.ShannonUniqueness; ToS: information.LogarithmProcess; ToS: process.ProcessCore; ToS: process.ProcessArithmetic; ToS: process.ProcessFubiniGeneral; ToS: process.ProcessL2CauchySchwarz; ToS: process.ProcessCompactSpectral; ToS: process.ProcessSelfAdjointSpectral; ToS: process.ProcessL2BesselGeneral; ToS: process.ProcessPositionMomentum; ToS: process.ProcessWalshHadamard; ToS: process.ProcessWalshUncertainty
- **E/R/R.** _Elements:_ сигнал на 2^k точках; его частоты Уолша _Roles:_ цена места; цена частоты _Rules:_ 2^k ≤ s·t _P4:_ носители конечны, числа вопросов вычисляются
- **Classical counterpart.** Donoho-Stark uncertainty principle (1989) — classical.
- **Tags.** uncertainty, Walsh, information
- **Notes.** Создан 15.12.2026 (аудит тома «Математика», Часть XVII, 346-а). Все объявления Closed under the global context.

**Lemmas (6):**

| name | kind | role |
|---|---|---|
| `pow2_is` | Lemma |  |
| `places/frequencies` | Definition | сколько мест и частот не нуль |
| `both_are_there` | Lemma |  |
| `questions_for_place_and_frequency` | Theorem | ★ вместе не меньше k вопросов |
| `uncertainty_of_the_measure` | Theorem | ★ то же для меры-процесса lg |
| `the_bound_is_reached` | Theorem | ★ граница достигается с двух сторон |

**Key lemmas (deep):**

- **`questions_for_place_and_frequency`** - Перевод произведения 2^k ≤ s·t в сумму двоичных длин; опора — ProcessWalshUncertainty.walsh_donoho_stark_uncertainty. _(uncertainty, bits)_

**Uniqueness - score 2 (methods).** Принцип Донохо — Старка записан ценой в вопросах и мерой-процессом, без аксиом.
> _Caveat:_ Теорема известна; в корпусе общая форма уже была (Часть VII).

---

## #2258 - `src/information/ShannonSecondLawAndProcessDistributions.v` - score 2 (methods)

**Second law for Shannon entropy itself under N-state mixing by integer matrices with equal row and column sums, the data-processing inequality in whole numbers, and entropy / Kullback-Leibler divergence for distributions whose probabilities are Cauchy processes bounded below**

- **Topic.** Exact whole-number Schur-concavity inequality shannon_mixing_whole_numbers, Markov data-processing inequality data_processing_inequality_whole, process-level monotonicity shannon_entropy_does_not_fall and shannon_entropy_along_the_run with no condition on the start, constructive real inequality exp_R_ge_one_plus, surprisal process surprisal_R on (0, 1] with mul_exp_R_surprisal and prob_gibbs_term_le, ProcessDist record of CauchySeq probabilities, real_shannon_ln / real_shannon_bits / real_kl_ln / real_kl_bits, real_gibbs_kl_nonneg, and real_shannon_mixing_nondecreasing.
- **Role.** For Chapters 17.4-17.5: brings the second law to Shannon entropy itself for mixing by integer matrices with equal row and column sums, proves the data-processing inequality in whole-number product form, and carries entropy, the Gibbs inequality and mixing monotonicity to distributions whose probabilities are Cauchy processes bounded below by a positive rational.
- **Counts.** Qed 52 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat, ZArith, QArith, Qabs, Lqa, Lia, List, Bool, Setoid, Morphisms; ToS: CauchyReal; ToS: RealField; ToS: Completeness; ToS: SeriesConvergence; ToS: PowerSeries; ToS: ExpFunctionalEquation; ToS: ProcessExp; ToS: zeta.LogZeta; ToS: Log2Process; ToS: FormalPowerSeries; ToS: FPSEval; ToS: LnMulReduction; ToS: LnMulClosed; ToS: stdlib.FiniteSums; ToS: stdlib.compression.CompressionLimit; ToS: information.ShannonUniqueness; ToS: information.LogarithmProcess; ToS: information.EntropyUniqueness; ToS: information.EntropyInequalities
- **E/R/R.** _Elements:_ целочисленные матрицы дважды-стохастического перемешивания и векторы частот длины N; вероятности состояний как процессы Коши с положительной рациональной нижней границей в записи ProcessDist. _Roles:_ произведение самостепеней частот как целочисленный носитель энтропии; собственная информация surprisal_R (-ln P); вещественная энтропия Шеннона real_shannon_ln и расхождение real_kl_ln. _Rules:_ столбцовая оценка Гиббса при перемешивании; неравенство обработки данных на цепи X -> Y -> Z; фундаментальная оценка exp_R(U) >= 1 + U и почленное неравенство Гиббса для процессов Коши. _P4:_ неубывание энтропии Шеннона доказано на каждом конечном шаге траектории без условия на начальное распределение; вероятности-числа взяты как процессы Коши с рациональной нижней границей; 0 аксиом (69 из 69 объявлений закрыты).
- **Classical counterpart.** Non-decrease of true Shannon entropy H(p) = -sum p_i log_2 p_i under doubly-stochastic mixing (Schur concavity of Shannon entropy via Birkhoff-von Neumann / Karamata / log-sum inequality), the Markov data-processing inequality I(X; Z) <= I(X; Y), and Kullback-Leibler divergence D_KL(P \|\| Q) >= 0 for real-valued probability distributions (Cover & Thomas, Elements of Information Theory, Ch. 2 & 4) are classical information theory. NEW in the corpus: 0-axiom formalization — the mixing second law for Shannon entropy itself (MixingGeneral.v had it for convex sums and for the rational measure S_2, where the logarithm is replaced by a Pade fraction) in whole numbers, for integer matrices with equal row and column sums, and over the EntropyUniqueness.shannon process; finite distributions, Shannon entropy, the Gibbs inequality and mixing monotonicity for probabilities given as Cauchy processes bounded below by a positive rational (record ProcessDist).
- **Tags.** Shannon entropy, second law, doubly stochastic, data processing inequality, Kullback-Leibler, Cauchy process, Part XVII, methods
- **Notes.** Создан Carbon (передача «часть-17-второй-проход», заморожена 18.12.2026); принят аудитом 19.12.2026: прочитаны формулировки всех теорем и определения, на которых они стоят, файл пересобран в принятой сборке, все 69 объявлений Closed under the global context, coqchk пройден. При приёмке в шапку дописана область действия теорем (комментарий, код не менялся): целочисленные матрицы, форма неравенства обработки данных, нижняя граница вероятностей в записи ProcessDist. Тексты карточки — в редакции аудита.

**Lemmas (69):**

| name | kind | role |
|---|---|---|
| `nsum_scale_r` | Lemma | вынесение правого натурального множителя из конечной суммы nsum |
| `nprod_pow_base_sum` | Lemma | свёртка произведения степеней с общим основанием в степень суммы показателей |
| `nprod_le_mono` | Lemma | почленная монотонность конечного произведения натуральных чисел nprod |
| `pow_mul_right_pos` | Lemma | строгая положительность степени с положительным основанием |
| `int_rows_eq` | Definition | условие равных строчных сумм целочисленного дважды-стохастического ядра |
| `int_cols_eq` | Definition | условие равных столбцовых сумм целочисленного дважды-стохастического ядра |
| `int_mix` | Definition | один шаг целочисленного перемешивания вектора частот матрицей переходов |
| `int_run` | Fixpoint | итерированная траектория целочисленного перемешивания за n шагов |
| `int_mix_total` | Lemma | умножение суммарного веса частот на строчный вес M при одном шаге int_mix |
| `column_gibbs_bound` | Lemma | столбцовая оценка Гиббса для одной компоненты перемешанного распределения |
| `shannon_mixing_whole_numbers` | Theorem | целочисленный второй закон для энтропии Шеннона: произведение самостепеней перемешанных частот не превосходит исходного |
| `pos_filter` | Definition | удаление нулевых частот из списка для передачи в EntropyUniqueness.shannon |
| `whole_pos_filter` | Lemma | инвариантность суммы частот whole при фильтрации нулей pos_filter |
| `self_powers_pos_filter` | Lemma | инвариантность произведения самостепеней self_powers при фильтрации нулей |
| `pos_filter_counts` | Lemma | строгая положительность всех оставленных частот после pos_filter |
| `pos_filter_scale` | Lemma | однородность фильтрации положительных частот при умножении на положительное M |
| `vec_list` | Definition | сборка списка первых N координат вектора частот |
| `nsum_eq_whole_vec` | Lemma | согласование суммы nsum и функции EntropyInequalities.whole на vec_list |
| `nprod_self_eq_self_powers_vec` | Lemma | согласование произведения самостепеней nprod и EntropyInequalities.self_powers на vec_list |
| `shannon_vec` | Definition | процесс энтропии Шеннона на векторе неотрицательных целых частот длины N |
| `data_processing_inequality_whole` | Theorem | неравенство обработки данных в целочисленной форме произведений для таблицы счётов cXY и канала t с равными суммами строк M; чтение «I(X; Z) <= I(X; Y)» — комментарий |
| `shannon_entropy_does_not_fall` | Theorem | неубывание процесса энтропии Шеннона при шаге целочисленной матрицей с равными суммами строк и столбцов M на N состояниях (с точностью eps на поздних стадиях) |
| `int_run_total_pos` | Lemma | сохранение положительной полной массы вдоль всей траектории int_run |
| `shannon_entropy_along_the_run` | Theorem | неубывание энтропии Шеннона вдоль всей траектории перемешивания от любых начальных счётов с положительной суммой (с точностью eps на поздних стадиях) |
| `cauchy_le_trans_0ax` | Lemma | безаксиомная транзитивность порядка cauchy_le на процессах Коши |
| `cauchy_le_compat_0ax` | Lemma | устойчивость порядка cauchy_le относительно эквивалентности процессов Коши |
| `cauchy_le_add_0ax` | Lemma | монотонность сложения процессов Коши относительно порядка cauchy_le |
| `cauchy_le_mul_nonneg_l` | Lemma | сохранение порядка cauchy_le при умножении слева на неотрицательный процесс Коши |
| `Qfact_ge_1_local` | Lemma | нижняя оценка факториала Qfact k >= 1 над Q |
| `Qmult_le_compat_l` | Lemma | сохранение нестрогого неравенства над Q при умножении слева на неотрицательное число |
| `exp_term_le_Qpow_nonneg` | Lemma | мажорация членов ряда экспоненты геометрической прогрессией на неотрицательных рациональных |
| `geom_partial_identity` | Lemma | замкнутое тождество конечной геометрической суммы над Q |
| `exp_limit_nonneg_stage_pos` | Lemma | положительность рационального предела экспоненты exp_limit при неотрицательном аргументе |
| `exp_limit_ge_one_plus` | Theorem | фундаментальное рациональное неравенство Гиббса exp(q) >= 1 + q для всех q из Q |
| `exp_R_ge_one_plus` | Theorem | процессное вещественное неравенство exp_R(U) >= 1 + U для всякого процесса Коши U |
| `clamp_prob` | Definition | срезка рациональных приближений вероятности на отрезок [0, 1] |
| `clamp_prob_bounds` | Lemma | гарантия принадлежности срезанного приближения clamp_prob отрезку [0, 1] |
| `clamp_prob_id` | Lemma | тождественность срезки clamp_prob для точек внутри [0, 1] |
| `clamp_prob_lipschitz` | Lemma | нерастягивающее свойство Липшица срезки clamp_prob |
| `comp_in_unit_for_prob` | Lemma | принадлежность дополнения 1 - clamp_prob отрезку [0, 1] |
| `log_partial_lipschitz_unit` | Lemma | оценка Липшица частичной суммы ряда -ln(1 - x) на компактном подотрезке [0, 1 - c] |
| `partial_sum_geom_bound` | Lemma | оценка хвоста геометрической суммы для ряда логарифма |
| `log_partial_tail_unit` | Lemma | равномерная оценка остатка ряда собственной информации на [c, 1] |
| `surprisal_meta_cauchy` | Lemma | двойное условие Коши диагональной последовательности собственной информации -ln(P) |
| `surprisal_R` | Definition | конструктивный процесс Коши собственной информации -ln(P) для вероятности-процесса P из (0, 1] |
| `surprisal_R_nonneg` | Lemma | неотрицательность собственной информации -ln(P) >= 0 на вероятностях из (0, 1] |
| `mul_exp_R_surprisal` | Theorem | тождество P * exp_R(-ln(P)) ~~ 1 для процесса P, стадии которого с некоторого номера лежат в [q, 1] при рациональном q > 0 |
| `exp_R_neg_surprisal` | Corollary | восстановление вероятности-процесса P из собственной информации: exp_R(-(-ln(P))) ~~ P |
| `prob_mul_exp_surprisal_diff` | Lemma | представление отношения Q/P в виде exp_R(surprisal(P) - surprisal(Q)) |
| `prob_gibbs_term_le` | Lemma | почленное вещественное неравенство Гиббса P - Q <= P * (surprisal(Q) - surprisal(P)) |
| `csum` | Fixpoint | конечная сумма семейства процессов Коши по N состояниям |
| `csum_ext` | Lemma | экстенсиональность конечной суммы процессов Коши csum относительно эквивалентности ~~ |
| `csum_add` | Lemma | аддитивность конечной суммы процессов Коши csum |
| `csum_neg` | Lemma | коммутирование конечной суммы процессов Коши csum со сменой знака |
| `csum_scale_l` | Lemma | вынесение общего левого множителя-процесса из суммы csum |
| `csum_scale_r` | Lemma | вынесение общего правого множителя-процесса из суммы csum |
| `csum_le` | Lemma | почленная монотонность суммы процессов Коши csum относительно cauchy_le |
| `csum_swap` | Lemma | перестановка порядка двух конечных сумм процессов Коши (конечная теорема Фубини) |
| `ProcessDist` | Record | запись конечного распределения: вероятности состояний — процессы Коши, с некоторой стадии лежащие в [pd_floor, 1] при рациональном pd_floor > 0, с суммой ~~ 1 |
| `pd_surprisal` | Definition | собственная информация i-го состояния распределения ProcessDist |
| `real_shannon_ln` | Definition | вещественная энтропия Шеннона H_ln(P) в натах для распределения с вероятностями-процессами Коши |
| `real_shannon_bits` | Definition | вещественная энтропия Шеннона H_2(P) в битах для распределения ProcessDist |
| `real_kl_ln` | Definition | вещественное расхождение Кульбака — Лейблера D_KL(P \|\| Q) в натах над процессами Коши |
| `real_kl_bits` | Definition | вещественное расхождение Кульбака — Лейблера D_KL(P \|\| Q) в битах над процессами Коши |
| `real_shannon_ln_nonneg` | Theorem | неотрицательность вещественной энтропии Шеннона H_ln(P) >= 0 |
| `real_gibbs_kl_nonneg` | Theorem | неравенство Гиббса D_KL(P \|\| Q) >= 0 для двух распределений записи ProcessDist |
| `real_gibbs_bits_nonneg` | Theorem | неотрицательность вещественного расхождения Кульбака — Лейблера в битах |
| `ProcessDoublyStochastic` | Record | запись дважды-стохастической матрицы переходов с элементами — процессами Коши |
| `real_shannon_mixing_nondecreasing` | Theorem | второй закон для вероятностей-процессов: H(P) <= H(Q_mixed) в натуральных единицах и в битах, когда перемешанное распределение само дано записью ProcessDist |

**Key lemmas (deep):**

- **`shannon_mixing_whole_numbers`** - Для целочисленной матрицы t с суммами строк и столбцов M и целых счётов a: произведение самостепеней перемешанных счётов не больше произведения самостепеней чисел M·a_i. Это второй закон для энтропии Шеннона в целых числах, логарифм не нужен. _(second law, whole numbers)_
- **`data_processing_inequality_whole`** - Для таблицы счётов cXY и канала t с суммой каждой строки M доказано неравенство произведений самостепеней; после логарифма оно читается как I(X;Z) ≤ I(X;Y) для цепи X → Y → Z. _(data processing, whole numbers)_
- **`shannon_entropy_along_the_run`** - Вдоль траектории перемешивания int_run для стадий m ≤ n: процесс энтропии на стадии m не больше процесса энтропии на стадии n плюс eps, начиная с некоторого номера k. На начальные счёты условие одно — положительная сумма. _(second law, process)_
- **`real_gibbs_kl_nonneg`** - Для двух распределений записи ProcessDist расхождение Кульбака — Лейблера неотрицательно (cauchy_le 0 …). Опора — неравенство exp_R(U) ≥ 1 + U (exp_R_ge_one_plus). _(Gibbs inequality, Kullback-Leibler)_
- **`real_shannon_mixing_nondecreasing`** - Если Q_mixed — запись ProcessDist и её вероятности эквивалентны суммам P_i·T_ij для матрицы записи ProcessDoublyStochastic, то энтропия P не больше энтропии Q_mixed — в натуральных единицах и в битах. _(second law, Cauchy process)_

**Uniqueness - score 2 (methods).** Новое в корпусе: без аксиом второй закон доказан для самой энтропии Шеннона при любом числе состояний N — в целых числах для целочисленных матриц с равными суммами строк и столбцов и для процесса энтропии с точностью eps на поздних стадиях; доказано неравенство обработки данных в целочисленной форме; энтропия, неравенство Гиббса и неубывание при перемешивании перенесены на распределения, вероятности которых — процессы Коши с положительной рациональной нижней границей (запись ProcessDist).
> _Caveat:_ Всё содержание классическое (Шеннон 1948; Ковер — Томас, главы 2 и 4). В целочисленной части матрица перемешивания — целочисленная с равными суммами строк и столбцов M, то есть рациональная дважды-стохастическая; матрицы с элементами-процессами — только в последней теореме, через запись ProcessDoublyStochastic. Неравенство обработки данных доказано как неравенство произведений целых чисел; чтение «I(X;Z) ≤ I(X;Y)» — комментарий, взаимная информация как величина в файле не определена. В записи ProcessDist каждая вероятность с некоторой стадии лежит в [pd_floor, 1] при рациональном pd_floor > 0: нулевые вероятности и вероятности, стремящиеся к нулю, в запись не входят; перемешанное распределение должно быть само дано такой записью.

---

## #2259 - `src/information/HuffmanOptimalityAndShannonKolmogorov.v` - score 2 (methods)

**Source coding within one bit of Shannon entropy (Shannon-Fano tree), optimality of the Huffman tree among all code trees with the same leaves, whole-number lower bounds for description lists and the O(1/m) rate of block codes, and Walsh-Parseval compression with the best K modes**

- **Topic.** Exact Kraft tree builder build_kraft_tree_exact and slack eliminator tighten_kraft_exact, constructive Shannon-Fano full tree shannon_fano_tree with H(p) <= L < H(p) + 1 (shannon_fano_tree_within_one_bit_whole and shannon_fano_tree_within_one_bit_process), constructive Huffman builder huffman_tree and global optimality huffman_optimal_every_tree / huffman_within_one_bit_of_entropy, prefix-free Kraft lower bound prefix_free_kraft_whole and Elias self-delimiting injection self_delimit_prefix_free, i.i.d. block entropy additivity iid_self_powers_closed and O(1/m) sandwich shannon_kolmogorov_block_rate_sandwich, and Walsh-Parseval M-mode optimality walsh_mask_parseval_identity / best_k_walsh_optimal / walsh_verified_cp_bridge.
- **Role.** For Chapter 17.6: builds a code tree whose average length is within one bit of Shannon entropy, builds the Huffman tree and proves it optimal among all code trees with the same leaves, gives whole-number lower bounds on the weighted length of any description list and the two-sided O(1/m) rate of block Huffman codes with a header parameter, and gives a record of proved Walsh-Parseval statements beside CompressionIsPhysics.CPDictionary.
- **Counts.** Qed 104 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat, Arith, ZArith, QArith, Qabs, Lqa, Lia, List, Bool, Sorting.Permutation, Setoid, Morphisms; ToS: stdlib.FiniteSums; ToS: stdlib.compression.VerifiedHuffman; ToS: stdlib.compression.CompressionLimit; ToS: information.ShannonUniqueness; ToS: information.LogarithmProcess; ToS: information.EntropyUniqueness; ToS: information.EntropyInequalities; ToS: information.CodeTreeLimit; ToS: cs.DescriptionLength; ToS: process.ProcessCore; ToS: process.ProcessArithmetic; ToS: process.ProcessMCT; ToS: process.ProcessFubiniGeneral; ToS: process.ProcessCompactSpectral; ToS: process.ProcessSelfAdjointSpectral; ToS: process.ProcessL2CauchySchwarz; ToS: process.ProcessL2BesselGeneral; ToS: process.ProcessWalshHadamard; ToS: process.ProcessOrthogonalWalsh; ToS: process.ProcessFourierON; ToS: process.ProcessFourierCompression; ToS: process.ProcessWalshReconstruction
- **E/R/R.** _Elements:_ полные бинарные кодовые деревья CodeTree, списки целочисленных частот и их кронекеровы степени p^{otimes m}, беспрефиксные и саморазграничивающиеся битовые коды, булевы маски спектральных мод Уолша на 2^k точках. _Roles:_ полное дерево Шеннона — Фано shannon_fano_tree; оптимальное дерево Хаффмана huffman_tree; удельная длина описания блока block_expected_rate; оптимальная M-модовая маска top_k_mask и мост VerifiedCPBridge. _Rules:_ сжатие избытка Крафта tighten_kraft_exact; обмен двух наименьших весов в глубочайшую вилку листьев-братьев и индукция по стягиванию вилки; аддитивность энтропии на кронекеровых степенях и неравенство Крафта — Гиббса; равенство Парсеваля между ошибкой реконструкции и отброшенной энергией мод. _P4:_ коды Шеннона — Фано и Хаффмана строятся конечными алгоритмами над целыми счётами без логарифма; нижние границы длины описаний и оценка скорости блочного кода — неравенства над nat и Q на каждом конечном размере блока m; запись VerifiedCPBridge состоит из доказанных утверждений; 0 аксиом (163 из 163 объявлений закрыты).
- **Classical counterpart.** Kraft inequality tightening and constructive tree realization, Shannon-Fano noiseless source coding theorem H(p) <= L < H(p) + 1 (Shannon 1948), Huffman algorithm and global optimality over all prefix trees via sibling exchange + merge induction (Huffman 1952), convergence of the expected Kolmogorov complexity rate (1/m) E[K(X^m)] to Shannon entropy H(p) (Cover & Thomas, Ch. 5 & 14), and Parseval best M-term orthogonal Walsh compression error identity are classical coding and algorithmic information theory. NEW in the corpus: 0-axiom formalization over VerifiedHuffman.CodeTree, CodeTreeLimit, EntropyUniqueness.shannon and ProcessWalshReconstruction — a code tree within one bit of entropy, optimality of the Huffman tree among all code trees with the same leaves, whole-number lower bounds for any list of descriptions, the block-rate sandwich with a header parameter, and a record VerifiedCPBridge whose fields are proved statements.
- **Tags.** source coding, Huffman, Kraft inequality, description length, Walsh, best K-term, Part XVII, methods
- **Notes.** Создан Carbon (передача «часть-17-второй-проход», заморожена 18.12.2026); принят аудитом 19.12.2026: прочитаны формулировки всех теорем и определения, на которых они стоят, файл пересобран в принятой сборке, все 163 объявлений Closed under the global context, coqchk пройден. При приёмке в шапку дописана область действия теорем (комментарий, код не менялся): нижние границы — для любых списков описаний, верхняя — длина блочного кода Хаффмана с параметром c_hdr; функция K_D в формулировки не входит. Тексты карточки — в редакции аудита.

**Lemmas (163):**

| name | kind | role |
|---|---|---|
| `leaf_sym_depths` | Fixpoint | извлечение списка пар (символ, глубина листа) из бинарного кодового дерева CodeTree |
| `leaf_syms` | Definition | проекция списка символов листьев кодового дерева CodeTree |
| `leaf_sym_depths_snd` | Lemma | совпадение проекции глубин leaf_sym_depths со списком leaf_depths из VerifiedHuffman.v |
| `leaf_sym_depths_shift` | Lemma | сдвиг всех глубин листьев на константу при погружении поддерева |
| `leaf_syms_nonempty` | Lemma | непустота списка листьев любого кодового дерева CodeTree |
| `insert_sd` | Fixpoint | упорядоченная по неубыванию глубины вставка пары (символ, глубина) |
| `sort_sd` | Fixpoint | сортировка вставками списка пар (символ, глубина) по глубине |
| `SortedSD` | Inductive | индуктивный предикат отсортированности списка пар (символ, глубина) по неубыванию глубины |
| `insert_sd_perm` | Lemma | сохранение мультимножества элементов при вставке insert_sd |
| `sort_sd_perm` | Lemma | перестановочная эквивалентность отсортированного списка sort_sd исходному |
| `insert_sd_sorted` | Lemma | сохранение инварианта SortedSD при вставке insert_sd |
| `sort_sd_sorted` | Lemma | отсортированность результата sort_sd по глубинам |
| `sorted_sd_head_le` | Lemma | минимальность глубины головного элемента в отсортированном списке SortedSD |
| `sorted_sd_tail` | Lemma | наследование отсортированности SortedSD хвостом списка |
| `kraft_weight_sd` | Definition | целочисленный вес Крафта списка листьев на масштабе 2^D |
| `kraft_weight_sd_nil` | Lemma | обращение целочисленного веса Крафта пустого списка в нуль |
| `kraft_weight_sd_cons` | Lemma | шаг разложения целочисленного веса Крафта на головной лист и хвост |
| `pow2_pos_nat` | Lemma | строгая положительность степени двойки 2^n в nat |
| `pow2_dvd_diff` | Lemma | делимость старшей степени двойки 2^b на младшую 2^a при a <= b |
| `perm_nsum` | Lemma | инвариантность конечной суммы натуральных чисел nsum относительно перестановки списка |
| `perm_nprod` | Lemma | инвариантность конечного произведения nprod относительно перестановки списка |
| `split_half_kraft` | Fixpoint | разбиение отсортированного набора глубин Крафта с суммой 2^D на две половины веса 2^(D-1) |
| `split_half_kraft_spec` | Lemma | корректность двоичного разбиения Крафта по делимости хвоста на степени двойки |
| `sorted_sd_app_l` | Lemma | сохранение отсортированности левой части при разбиении отсортированного списка |
| `sorted_sd_app_r` | Lemma | сохранение отсортированности правой части при разбиении отсортированного списка |
| `dec_depths` | Definition | уменьшение всех глубин в списке пар (символ, глубина) на единицу |
| `dec_depths_sorted` | Lemma | сохранение порядка SortedSD при уменьшении положительных глубин на единицу |
| `dec_depths_kraft` | Lemma | удвоение масштабированного веса Крафта при переходе на уровень ниже |
| `build_kraft_tree` | Fixpoint | конструктивное построение полного дерева CodeTree по набору глубин с точным равенством Крафта |
| `build_kraft_tree_exact` | Theorem | теорема существования и полноты дерева Крафта с сохранением назначенных глубин всех символов |
| `max_depth_sd` | Fixpoint | максимальная глубина листа в списке пар (символ, глубина) |
| `max_depth_sd_ge` | Lemma | мажорация всех глубин списка величиной max_depth_sd |
| `max_depth_sd_in` | Lemma | достижимость максимальной глубины max_depth_sd на непустом списке |
| `dec_first_at_depth` | Fixpoint | уменьшение глубины на 1 у первого листа заданного уровня для устранения зазора Крафта |
| `dec_first_at_depth_props` | Lemma | точная прибавка веса Крафта и невозрастание длин при шаге сжатия dec_first_at_depth |
| `kraft_gap_at_max_depth` | Lemma | оценка минимального положительного зазора неравенства Крафта снизу единицей масштаба 2^D |
| `tighten_kraft_loop` | Fixpoint | итеративное укорочение кодовых глубин от неравенства Крафта <= 1 к точному равенству == 1 |
| `tighten_kraft` | Definition | преобразование любого допустимого набора глубин Крафта в полный набор без увеличения ни одной длины |
| `tighten_kraft_exact` | Theorem | теорема сжатия Крафта: всякое решение неравенства Крафта мажорирует решение с точным равенством |
| `ceil_dyadic_len_aux` | Fixpoint | поиск наименьшей степени двойки, перекрывающей отношение N / c_i |
| `ceil_dyadic_len` | Definition | вычисление длины кода Шеннона — Фано ceil(log_2(N / c_i)) без вещественных чисел |
| `pow2_gt_n` | Lemma | элементарная оценка n < 2^n для завершения двоичного поиска длины |
| `ceil_dyadic_len_spec` | Lemma | двусторонняя целочисленная спецификация длины Шеннона — Фано: N <= c * 2^l < 2 * N |
| `indexed_counts` | Definition | нумерация положительных частот источника парами (индекс символа, частота) |
| `initial_sf_items` | Definition | исходный набор пар (символ, длина Шеннона — Фано) для списка частот |
| `shannon_fano_items` | Definition | сжатый до точного равенства Крафта набор длин Шеннона — Фано |
| `shannon_fano_tree` | Definition | конструктивное полное префиксное дерево Шеннона — Фано для произвольного рационального распределения |
| `list_sum_map_le_in` | Lemma | оценка каждого слагаемого конечной суммы суммой всего списка |
| `map_snd_combine_seq` | Lemma | восстановление списка частот при проекции пронумерованного списка combine |
| `map_fst_combine_seq` | Lemma | восстановление списка индексов 0..k-1 при первой проекции combine |
| `initial_sf_kraft_le` | Lemma | выполнение неравенства Крафта для длин Шеннона — Фано ceil(log_2(N / c_i)) |
| `nth_indexed_counts_weight` | Lemma | извлечение исходной частоты по индексу символа из indexed_counts |
| `nprod_strict_lt` | Lemma | строгое неравенство конечных произведений натуральных чисел при строгом неравенстве на каждом множителе |
| `tree_counts` | Definition | переупорядоченный по обходу листьев дерева список частот символов источника |
| `perm_nth_seq` | Lemma | перестановочное совпадение частот вдоль любой биекции индексов 0..k-1 |
| `shannon_fano_tree_within_one_bit_whole` | Theorem | теорема Шеннона о кодировании источника в целых числах: N^N <= 2^L * prod c_i^{c_i} < 2^N * N^N |
| `nat_pow_le_base` | Lemma | монотонность возведения в натуральную степень по основанию |
| `strict_lt_pow_gap` | Lemma | экспоненциальное расхождение степеней a^m и b^m при строгом неравенстве a < b |
| `lg_pow2_limit` | Lemma | точное значение логарифмического процесса lg(2^m) = m на всех стадиях |
| `lg_strict_gap_at_stage` | Lemma | отделение строгого неравенства логарифмических процессов на конечной стадии приближения |
| `whole_sandwich_to_shannon_process` | Theorem | перевод целочисленной вилки кодирования в двустороннюю оценку для процесса EntropyUniqueness.shannon |
| `shannon_fano_tree_within_one_bit_process` | Corollary | конструктивная теорема Шеннона для процесса энтропии: H(p) <= L_bar(shannon_fano_tree) < H(p) + 1 |
| `weighted_leaf_cost` | Definition | взвешенная суммарная длина путей от корня до листьев кодового дерева |
| `subtree_weight` | Fixpoint | суммарный вес листьев поддерева CodeTree |
| `internal_weight_sum` | Fixpoint | сумма весов всех внутренних узлов кодового дерева |
| `weighted_leaf_cost_shifted` | Lemma | формула сдвига глубины для взвешенной стоимости листьев поддерева |
| `weighted_leaf_cost_eq_internal` | Lemma | классическое тождество стоимости дерева: взвешенная длина листьев равна сумме весов внутренних узлов |
| `weighted_leaf_cost_is_record_length` | Lemma | совпадение weighted_leaf_cost с функцией record_length из CodeTreeLimit.v |
| `insert_sym` | Fixpoint | вставка взвешенного символа в список по неубыванию частоты |
| `sort_syms` | Fixpoint | сортировка списка символов источника по неубыванию частот для алгоритма Хаффмана |
| `insert_sym_perm` | Lemma | перестановочная инвариантность вставки insert_sym |
| `sort_syms_perm` | Lemma | перестановочная инвариантность сортировки частот sort_syms |
| `SortedSyms` | Inductive | индуктивный предикат отсортированности списка взвешенных символов по неубыванию веса |
| `insert_sym_sorted` | Lemma | сохранение отсортированности весов при вставке insert_sym |
| `sort_syms_sorted` | Lemma | отсортированность результата sort_syms по неубыванию частот |
| `sorted_syms_head_le` | Lemma | минимальность веса первого символа в отсортированном списке SortedSyms |
| `list_max_nat` | Fixpoint | максимум конечного списка натуральных чисел (для генерации свежего идентификатора объединённого узла) |
| `list_max_nat_ge` | Lemma | мажорация всех элементов списка величиной list_max_nat |
| `expand_leaf` | Fixpoint | развёртка объединённого листа в бинарную вилку двух исходных символов на обратном ходе Хаффмана |
| `huffman_build_rec` | Fixpoint | рекурсивное слияние двух наименьших весов и обратная развёртка дерева Хаффмана |
| `huffman_tree` | Definition | конструктивный построитель оптимального префиксного дерева Хаффмана для любого списка символов с весами >= 2 |
| `expand_leaf_not_in` | Lemma | неизменность дерева при развёртке отсутствующего идентификатора листа |
| `leaf_syms_node` | Lemma | разложение списка символов листьев бинарного узла в конкатенацию поддеревьев |
| `nodup_app_disjoint` | Lemma | непересекаемость списков листьев левого и правого поддеревьев при условии NoDup |
| `expand_leaf_perm_and_cost` | Lemma | ключевое тождество шага Хаффмана: развёртка объединённого листа увеличивает стоимость дерева ровно на w_1 + w_2 |
| `huffman_tree_valid` | Theorem | корректность построенного дерева Хаффмана: биекция листьев исходному алфавиту и отсутствие дубликатов |
| `swap_syms` | Fixpoint | транспозиция двух символов в листьях фиксированного кодового дерева CodeTree |
| `swap_id` | Definition | элементарная транспозиция двух идентификаторов символов |
| `swap_id_invol` | Lemma | инволютивность транспозиции swap_id |
| `leaf_sym_depths_swap` | Lemma | действие транспозиции символов swap_syms на список пар (символ, глубина) |
| `swap_syms_perm` | Lemma | сохранение множества листьев и отсутствие дубликатов при обмене двух символов в дереве |
| `swap_syms_cost_le` | Lemma | лемма об обмене Хаффмана: перемещение меньшего веса на большую глубину не увеличивает стоимость дерева |
| `is_leaf_sym` | Definition | проверка того, является ли поддерево одиночным листом и возвращает его символ |
| `has_sibling_at_depth` | Fixpoint | поиск пары листьев-братьев на заданной глубине d в кодовом дереве |
| `has_sibling_pair` | Fixpoint | поиск пары листьев-братьев на максимальной глубине height(t) кодового дерева |
| `max_depth_sibling_exists` | Lemma | существование пары листьев-братьев на максимальной глубине во всяком бинарном дереве высоты >= 1 |
| `sibling_at_depth_in_leaves` | Lemma | принадлежность найденных листьев-братьев списку листьев на глубине d |
| `leaf_sym_depths_le_height` | Lemma | ограниченность глубины любого листа высотой кодового дерева height(t) |
| `has_sibling_pair_swap` | Lemma | сохранение структуры пары листьев-братьев на максимальной глубине при перестановке меток символов |
| `in_leaf_syms_depth` | Lemma | извлечение глубины произвольного символа из списка листьев дерева |
| `sibling_pair_distinct` | Lemma | различность символов у пары листьев-братьев в дереве без повторяющихся меток |
| `exchange_min_pair_to_siblings` | Lemma | перестройка произвольного дерева в дерево не большей стоимости, где два наименьших веса стоят листьями-братьями на максимальной глубине |
| `contract_pair` | Fixpoint | стягивание выбранной вилки листьев-братьев в один объединённый лист суммарного веса |
| `contract_pair_not_has` | Lemma | тождественность операции стягивания на поддереве, не содержащем обоих листьев пары |
| `has_sibling_in_leaves` | Lemma | принадлежность обоих символов вилки списку листьев содержащего их поддерева |
| `contract_pair_spec` | Lemma | обратимость стягивания вилки листьев-братьев операцией expand_leaf с точным балансом стоимостей |
| `huffman_build_rec_irrel` | Lemma | независимость алгоритма Хаффмана от избыточного запаса шагов топлива |
| `huffman_optimal_every_tree` | Theorem | оптимальность Хаффмана: стоимость huffman_tree не превосходит стоимости любого кодового дерева CodeTree, листья которого — перестановка алфавита |
| `huffman_tree_for_counts` | Definition | специализация дерева Хаффмана на список положительных целочисленных частот источника |
| `huffman_within_one_bit_of_entropy` | Theorem | двусторонняя оценка кода Хаффмана относительно энтропии Шеннона: N^N <= 2^L * prod c_i^{c_i} < 2^N * N^N и H(p) <= L_bar(Huffman) < H(p) + 1 для процесса энтропии |
| `is_prefix_bits` | Fixpoint | булев предикат префиксности одной битовой строки относительно другой |
| `is_prefix_bits_spec` | Lemma | эквивалентность is_prefix_bits существованию суффикса конкатенации |
| `prefix_free_list` | Definition | индуктивный предикат беспрефиксности конечного списка битовых кодовых слов |
| `prefix_free_kraft_whole` | Theorem | обобщённое неравенство Крафта для любого беспрефиксного списка битовых строк |
| `pos_to_bits` | Fixpoint | биективное двоичное представление положительных чисел positive |
| `nat_to_bits` | Definition | каноническое инъективное битовое кодирование натуральных чисел |
| `bitlen` | Definition | длина канонического битового кода натурального числа |
| `pos_to_bits_inj` | Lemma | инъективность битового представления положительных чисел pos_to_bits |
| `nat_to_bits_inj` | Lemma | инъективность битового кодирования натуральных чисел nat_to_bits |
| `bitlen_mono` | Lemma | монотонность битовой длины bitlen по величине натурального числа |
| `bit_double` | Fixpoint | побитовое удвоение символов строки (0 -> 00, 1 -> 11) для саморазграничивающегося префикса |
| `self_delimit` | Definition | саморазграничивающийся код для произвольной битовой строки: удвоенные биты длины, разделитель 01, затем сама строка |
| `self_delimit_length` | Lemma | точная формула длины саморазграничивающегося кода: \|x\| + 2 * bitlen(\|x\|) + 2 |
| `bit_double_delim_inj` | Lemma | однозначность выделения удвоенного заголовка до разделителя 01 |
| `self_delimit_prefix_free` | Theorem | беспрефиксность образов self_delimit на любом семействе различных битовых строк |
| `kron_counts` | Definition | кронекерово произведение двух списков частот для совместного распределения независимых символов |
| `iid_counts` | Fixpoint | m-кратная кронекерова степень списка частот p^{otimes m} для блоков длины m |
| `kron_counts_whole` | Lemma | мультипликативность полной суммы весов при кронекеровом произведении частот |
| `iid_counts_whole` | Lemma | равенство полной суммы весов блочного распределения iid_counts величине N^m |
| `iid_counts_valid` | Lemma | сохранение непустоты и строгой положительности всех частот при переходе к блокам длины m |
| `kron_self_powers` | Lemma | точное тождество произведения самостепеней кронекерова произведения частот |
| `iid_self_powers_closed` | Lemma | аддитивность энтропии на блоках в целых числах: self_powers(p^{otimes m}) = (prod c_i^{c_i})^{m * N^{m-1}} |
| `prefix_kolmogorov_expected_lower_whole` | Theorem | целочисленная нижняя граница для любого беспрефиксного списка описаний без повторов и любых весов: (sum w)^(sum w) <= 2^(sum w*\|p\|) * prod w^w |
| `plain_kolmogorov_expected_lower_whole` | Theorem | та же нижняя граница для любых описаний при функциональном чтении D, с добавкой 2 * bitlen(B) + 2 на описание (саморазграничение) |
| `block_expected_rate` | Definition | удельная ожидаемая длина описания на символ при блочном кодировании длины m |
| `shannon_kolmogorov_block_rate_sandwich` | Theorem | двусторонняя оценка удельной длины блочного кода Хаффмана с добавкой c_hdr на блок: H + c_hdr/m <= rate < H + (1 + c_hdr)/m (с точностью eps на поздних стадиях) |
| `spec_mask` | Definition | спектральное усечение коэффициентов Уолша произвольной булевой маской сохраняемых мод |
| `walsh_rec_mask` | Definition | реконструкция сигнала на 2^k точках по подмножеству мод Уолша, заданному маской |
| `mask_captured` | Definition | захваченная спектральная энергия сигнала на выбранном подмножестве мод Уолша |
| `mask_dropped` | Definition | отброшенная хвостовая спектральная энергия сигнала вне маски мод Уолша |
| `mask_count` | Fixpoint | число сохранённых мод (разрешение сжатия / измерения) для булевой маски |
| `mask_energy_split` | Lemma | аддитивное разбиение полной спектральной энергии сигнала на захваченную и отброшенную части |
| `walsh_mask_parseval_identity` | Theorem | тождество Парсеваля для маски мод: энергия ошибки восстановления, умноженная на 2^k, равна отброшенной спектральной энергии |
| `insert_idx_desc` | Fixpoint | вставка индекса моды по невозрастанию квадрата её спектрального коэффициента |
| `sort_idx_desc` | Fixpoint | сортировка всех 2^k мод Уолша по убыванию спектральной энергии |
| `SortedDescQ` | Inductive | индуктивный предикат отсортированности списка индексов по невозрастанию рационального веса |
| `insert_idx_desc_perm` | Lemma | сохранение перестановки индексов мод при вставке insert_idx_desc |
| `sort_idx_desc_perm` | Lemma | перестановочность отсортированного спектра мод sort_idx_desc полному списку 0..2^k-1 |
| `insert_idx_desc_sorted` | Lemma | сохранение убывающего порядка энергий мод при вставке insert_idx_desc |
| `sort_idx_desc_sorted` | Lemma | упорядоченность результата sort_idx_desc по невозрастанию энергий мод |
| `sorted_desc_head_ge` | Lemma | максимальность энергии первой моды в списке SortedDescQ |
| `sorted_desc_firstn_dominates` | Lemma | мажорация любого k-элементного подмножества суммой первых k элементов отсортированного по убыванию списка |
| `top_k_indices` | Definition | список индексов M наиболее энергетических мод Уолша сигнала |
| `top_k_mask` | Definition | оптимальная булева маска нелинейной M-членной аппроксимации сигнала в базисе Уолша |
| `q_sum_mask_eq_lsum_filter` | Lemma | перевод взвешенной суммы по булевой маске в конечную сумму lsum по отфильтрованному списку индексов |
| `in_firstn_in` | Lemma | включение префикса firstn в исходный список |
| `nodup_firstn` | Lemma | сохранение отсутствия повторений NoDup при взятии префикса firstn |
| `filter_existsb_perm` | Lemma | совпадение размера отфильтрованного по списку подмножества с длиной списка без повторений |
| `lsum_perm` | Lemma | инвариантность рациональной суммы lsum относительно перестановки списка |
| `best_k_walsh_optimal` | Theorem | оптимальность K старших мод Уолша: наименьшая ошибка восстановления среди всех масок из не более чем K мод |
| `VerifiedCPBridge` | Record | запись из пяти доказанных утверждений: сохранение энергии преобразованием Уолша, ошибка восстановления как отброшенная энергия, оптимальность K старших мод, точное восстановление при всех модах, код Хаффмана в пределах бита от энтропии |
| `walsh_full_resolution_lossless` | Lemma | нулевая ошибка восстановления при сохранении всех 2^k мод |
| `walsh_verified_cp_bridge` | Definition | экземпляр записи VerifiedCPBridge для преобразования Уолша — Адамара порядка 2^k |

**Key lemmas (deep):**

- **`shannon_fano_tree_within_one_bit_process`** - Для всякого непустого списка положительных счётов дерево shannon_fano_tree даёт среднюю длину avg_len с H ≤ avg_len + eps и avg_len < H + 1 на поздних стадиях процесса энтропии. Целочисленная форма — shannon_fano_tree_within_one_bit_whole: N^N ≤ 2^L·∏c_i^{c_i} < 2^N·N^N. _(source coding, one bit)_
- **`huffman_optimal_every_tree`** - Для непустого алфавита без повторов и любых весов взвешенная стоимость дерева huffman_tree не больше стоимости любого дерева CodeTree, листья которого — перестановка алфавита. Доказательство — обмен двух наименьших весов в глубочайшую пару листьев-братьев и индукция по стягиванию пары. _(Huffman, optimality)_
- **`huffman_within_one_bit_of_entropy`** - Длина записи деревом Хаффмана L_h удовлетворяет N^N ≤ 2^{L_h}·∏c_i^{c_i} < 2^N·N^N, и для процесса энтропии: H ≤ L_h/N + eps и L_h/N < H + 1 на поздних стадиях. _(Huffman, entropy)_
- **`plain_kolmogorov_expected_lower_whole`** - Для любого функционального чтения D (одно описание — один объект), различных объектов, их описаний длины не больше B и любых весов w: (Σw)^{Σw} ≤ 2^{Σ w·\|p\| + Σw·(2·bitlen B + 2)}·∏w^w. Описания делаются беспрефиксными через self_delimit, затем применяется неравенство Крафта. _(description length, lower bound)_
- **`shannon_kolmogorov_block_rate_sandwich`** - Для блоков длины m ≥ 1 и постоянной c_hdr: H + c_hdr/m ≤ rate + eps и rate < H + (1 + c_hdr)/m + eps на поздних стадиях, где rate — длина блочного кода Хаффмана плюс c_hdr на блок, делённая на m. _(block coding, rate)_
- **`best_k_walsh_optimal`** - Маска top_k_mask оставляет ровно K мод, захватывает не меньше энергии, чем любая маска из не более чем K мод, и даёт не большую ошибку восстановления. Опора — walsh_mask_parseval_identity: ошибка восстановления, умноженная на 2^k, равна отброшенной энергии мод. _(Walsh, best K-term)_

**Uniqueness - score 2 (methods).** Новое в корпусе: без аксиом построено кодовое дерево со средней длиной в пределах одного бита от энтропии Шеннона; построено дерево Хаффмана и доказано, что его стоимость не больше стоимости любого кодового дерева с теми же листьями; доказаны целочисленные нижние границы взвешенной длины для любого списка описаний (беспрефиксного — без добавки, произвольного — с добавкой 2·bitlen(B) + 2 на описание) и двусторонняя оценка удельной длины блочного кода Хаффмана со скоростью 1/m; доказано, что K старших мод Уолша дают наименьшую ошибку восстановления среди масок из не более чем K мод.
> _Caveat:_ Всё содержание классическое (Шеннон 1948; Хаффман 1952; Ковер — Томас, главы 5 и 14). Оптимальность Хаффмана доказана среди деревьев CodeTree — двоичных деревьев, где у каждого внутреннего узла два потомка, — листья которых суть перестановка алфавита. Нижние границы — неравенства для любого списка описаний и любых весов; функция «длина кратчайшего описания» K_D в формулировки не входит, блоки длины m появляются только в верхней оценке. Верхняя оценка — длина блочного кода Хаффмана плюс постоянная c_hdr на блок; c_hdr — параметр, программа-декодер такого размера на языке DescriptionLength.v здесь не построена: связь с колмогоровской сложностью в этой части — чтение. Запись VerifiedCPBridge — пять доказанных утверждений; прежняя запись CompressionIsPhysics.CPDictionary этим файлом не изменена.

