# Database - cluster `settheory`

_Generated from `settheory.json` by `generate.ps1` - do not edit by hand; edit the JSON._

**23 files / 480 Qed.** Score distribution: s5=0 / s4=4 / s3=7 / s2=8 / s1=4 / s0=0

---

## #1058 - `src/settheory/BorelDeterminacy.v` - score 3 (new-framing)

**Finite-horizon game determinacy (axiom-free); full Borel determinacy a role-limit**

- **Topic.** Length-K games with strategies for I/II: weak_determinacy for any payoff at finite horizon, zero-length games trivially determined, decidable play outcomes, plus a transfer-matrix path-count layer. The unbounded (genuine Borel) determinacy is the role-limit.
- **Role.** Set-theory determinacy at the finite/Element side. Self-contained (lists, Q). Re-declares the classic axiom (one of 4 textual copies in the repo). By the code on 2027-01-01: TransferMatrix.v, named in this record, was removed from the repository on 2027-01-01 with the physics branch.
- **Counts.** Qed 19 / Admitted 0 / axioms 1
- **Imports.** Stdlib: QArith, Lia, ZArith, List, Bool, Lqa, Classical_Prop
- **E/R/R.** _Elements:_ состояния игры GameState=list nat; стратегии I/II; конечные партии play K. _Roles:_ детерминированность как роль-исход; полная борелевская детерминированность = role-limit. _Rules:_ play играет K ходов; wins_I; determined = у кого-то выигрышная стратегия. _P4:_ конечный горизонт K разрешим (Element, weak_determinacy/decidable_play_outcome); безграничная борелевская детерминированность = role-limit (Мартин, сильные аксиомы) — не подделана.
- **Classical counterpart.** Borel determinacy (Martin) is classical and consumes large cardinals / strong axioms; HERE only FINITE-HORIZON determinacy (length-K games) is proven, axiom-free, plus a decidable-outcome layer. NEW: only the finite/role-limit split — full Borel determinacy stays a cited role-limit. (Re-declares classic locally.)
- **Tags.** determinacy, games, finite-horizon, role-limit, P4
- **Notes.** 19.12.2026 (слово автора «Все А»: 439-А): в итоговом комментарии счёт исправлен с 15 на 19 Qed; определение trivial_win и доказательства прежние.

**Lemmas (18):**

| name | kind | role |
|---|---|---|
| `GameState/Strategy_I/Strategy_II` | Definition | состояния и стратегии игры |
| `play` | Fixpoint | разыгрывание K ходов двумя стратегиями |
| `wins_I/determined` | Definition | выигрыш I; детерминированность горизонта K |
| `play_0/play_length/play_1/play_2` | Lemma | базовые свойства партии (длина=K и т.п.) |
| `trivial_win/impossible_win` | Definition | тривиальные payoff'ы True/False |
| `trivial_game_determined/impossible_game_determined` | Lemma | тривиальные игры детерминированы |
| `first_move_game/first_move_determined` | Definition/Lemma | игра, решаемая первым ходом |
| `play_cons_head` | Lemma |  |
| `determined_weak` | Definition | слабая детерминированность |
| `weak_determinacy` | Theorem | ★ конечный горизонт: всякий payoff слабо детерминирован |
| `zero_game_determined` | Theorem | игры длины 0 детерминированы |
| `decidable_W/decidable_play_outcome` | Definition/Lemma | разрешимый payoff ⟹ разрешимый исход |
| `TransferMatrix/path_count` | Definition/Fixpoint | матрица переходов и счёт путей (Q) |
| `path_count_0/0_diag/0_off` | Lemma | базовые значения счёта путей |
| `const_strategy/mirror_strategy` | Definition | константная и зеркальная стратегии |
| `const_play_1/mirror_play_1` | Lemma | их поведение на 1 ходу |
| `player_I_can_win/can_win_or_not` | Definition/Lemma | разрешимость «может ли I выиграть» |
| `trivial_can_win/impossible_cannot_win` | Lemma | конкретные случаи |

**Key lemmas (deep):**

- **`weak_determinacy`** - Element-сторона детерминированности: на КОНЕЧНОМ горизонте K любой payoff слабо детерминирован — никаких сильных аксиом. Контраст с полной борелевской детерминированностью (Мартин, требует больших кардиналов), которая честно оставлена role-limit. Тот же P4-разрез ограниченное/безграничное. _(determinacy, finite-horizon, element)_
- **`decidable_play_outcome`** - При разрешимом payoff исход конечной партии разрешим — конечная игра полностью вычислима (P4). Делает определённость не аксиомой, а вычислением для ограниченного горизонта. _(decidable, finite)_

**Uniqueness - score 3 (new-framing).** Детерминированность игр расщеплена P4-разрезом: конечный горизонт аксиомо-свободно детерминирован (Element), полная борелевская — честный role-limit (Мартин, большие кардиналы), не подделана.
> _Caveat:_ Конечные игры тривиально детерминированы; вклад — только обрамление Element/role-limit + честная граница. Опирается на `Classical_Prop.classic` стандартной библиотеки: с 13.11.2026 своего объявления аксиомы в файле нет.

---

## #1059 - `src/settheory/CantorBendixsonFull.v` - score 3 (new-framing)

**Cantor-Bendixson derivative as an iterable rule; perfect vs scattered over Q**

- **Topic.** Isolated/accumulation points, the CB derivative CB_deriv, its finite and omega iterations, perfect and scattered predicates, the empty set perfect, a concrete finite scattered set (its derivative empties), and an ordinal CB step.
- **Role.** Descriptive set theory over Q-point-sets. Standard library: QArith/Qabs. By the code on 2026-12-26: imports foundation.Ordinal.
- **Counts.** Qed 35 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, Bool, Lqa; ToS: foundation.Ordinal
- **E/R/R.** _Elements:_ точечные множества PointSet=Q→Prop; изолированные/предельные точки. _Roles:_ производная Кантора-Бендиксона как правило-сгущение; perfect/scattered как роли множества. _Rules:_ CB_deriv = предельные точки; CB_iter итерирует; CB_omega = пересечение всех итераций. _P4:_ ранг КБ = процесс итерирования производной (role-limit для трансфинитного), каждая конечная итерация актуальна (Element); конкретное scattered множество опустошается за конечный шаг.
- **Classical counterpart.** The Cantor-Bendixson derivative, perfect/scattered sets, and CB rank are classical descriptive set theory; NEW is only formalizing the derivative as an iterable RULE over Q-point-sets (CB_iter, CB_omega) with a concrete scattered finite set worked out, axiom-free.
- **Tags.** cantor-bendixson, derivative, scattered, descriptive-set-theory, process

**Lemmas (32):**

| name | kind | role |
|---|---|---|
| `PointSet` | Definition | Q→Prop |
| `is_isolated/is_accumulation` | Definition | изолированная/предельная точка |
| `CB_deriv` | Definition | производная = множество предельных точек |
| `CB_iter/CB_omega` | Fixpoint/Definition | конечные итерации и ω-пересечение |
| `is_perfect/is_countable/is_scattered/subset/empty_set` | Definition | роли множеств и носители |
| `CB_deriv_subset/CB_iter_subset/CB_iter_monotone` | Lemma | производная/итерации убывают, монотонны |
| `CB_omega_subset/in_all/stable` | Lemma | свойства ω-ядра |
| `isolated_not_accumulation/accumulation_not_isolated` | Lemma | изолированность ⟂ предельность |
| `empty_is_perfect/CB_deriv_empty/CB_omega_empty` | Lemma | пустое множество совершенно |
| `S_finite` | Definition | конкретное конечное множество {0,1,2} |
| `S_finite_near_0/1/2 + _isolated` | Lemma | каждая точка изолирована |
| `S_finite_0_isolated` | Lemma |  |
| `S_finite_1_isolated` | Lemma |  |
| `S_finite_2_isolated` | Lemma |  |
| `CB_deriv_finite_empty/CB_iter_finite_empty/CB_omega_finite_empty` | Lemma | производная конечного пуста |
| `S_finite_scattered` | Lemma | ★ {0,1,2} рассеяно (scattered) |
| `CB_ord_step` | Definition | трансфинитный шаг КБ (ординал) |
| `CB_ord_omega_eq/CB_omega_accumulation_in_parent` | Lemma | связь ω-шага и ординального |
| `CB_ord` | Fixpoint |  |
| `CB_ord_subset` | Lemma |  |
| `CB_ord_nat` | Lemma |  |
| `CB_ord_omega` | Theorem |  |
| `perfect_subset_in_iter` | Lemma |  |
| `perfect_kernel_in_omega` | Theorem |  |
| `omega_empty_scattered` | Theorem |  |
| `in_list` | Definition |  |
| `Qabs_pos_of_neq` | Lemma |  |
| `finite_gap` | Lemma |  |
| `finite_set_scattered` | Theorem |  |
| `finite_set_deriv_empty` | Theorem |  |
| `stable_from` | Lemma |  |
| `stable_stage_is_perfect_kernel` | Theorem |  |

**Key lemmas (deep):**

- **`S_finite_scattered`** - Конкретное scattered множество {0,1,2}⊂Q: каждая точка изолирована (S_finite_*_isolated), производная пуста уже на шаге 1 — рассеянность вычислена, а не постулирована. Демонстрирует ранг КБ как ТЕРМИНИРУЮЩИЙ процесс на конечных множествах (Element-сторона). _(scattered, concrete, CB-rank)_
- **`CB_iter_monotone`** - Итерации производной монотонно убывают — это и есть «правило-сгущение» как процесс. Трансфинитная стабилизация (CB_omega) = role-limit-завершение; конечные шаги актуальны (P4). _(monotone, process, derivative)_

**Uniqueness - score 3 (new-framing).** Производная Кантора-Бендиксона как итерируемое ПРАВИЛО над Q-точечными множествами (CB_iter/CB_omega) + конкретное рассеянное множество, опустошаемое за конечный шаг — ранг КБ как процесс.
> _Caveat:_ Дескриптивная теория множеств (производная КБ, perfect/scattered, ранг) классична; вклад — формализация над Q + процессное обрамление, не новый результат.

---

## #1060 - `src/settheory/CantorTheoremGeneral.v` - score 4 (synthesis+observation)

**General Cantor: no surjection X -> (X -> bool), axiom-free (vein E)**

- **Topic.** For an arbitrary type X, the diagonal predicate defeats any candidate surjection f : X -> (X -> bool): the diagonal differs from every f x at the point x, so no surjection exists; hence no maximal bool-power.
- **Role.** Vein E (one diagonal) on the set side, axiom-free. The settheory mirror of cs/HaltingRoleLimit.cantor_no_surjection. Self-contained.
- **Counts.** Qed 6 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Bool
- **E/R/R.** _Elements:_ произвольный тип X; кандидат-сюръекция f: X→(X→bool); диагональный предикат. _Roles:_ несчётность как ПРАВИЛО (нет сюръекции); диагональ = роль-самоотрицание. _Rules:_ cantor_diagonal x = negb (f x x); отличается от каждого f x в точке x. _P4:_ та же negb-диагональ, что halting/Russell; несчётность — правило, не объект; реификация сюръекции запрещена диагональю (вена E).
- **Classical counterpart.** Cantor's theorem (no surjection X -> P(X)) is classical; NEW is only its axiom-free general form over an arbitrary X via the same negb-no-fixpoint diagonal that drives halting/Russell in the cs branch — vein E, one diagonal.
- **Tags.** cantor, diagonal, vein-E, uncountability, 0-axiom

**Lemmas (8):**

| name | kind | role |
|---|---|---|
| `surjective` | Definition | f: X→(X→bool) накрывает все предикаты |
| `cantor_diagonal` | Definition | диагональ: x ↦ negb (f x x) |
| `no_bool_fixpoint` | Lemma | b = negb b ⟹ False (семя) |
| `diagonal_differs_at_point` | Lemma | диагональ ≠ f x в точке x |
| `diagonal_not_in_image` | Theorem | диагональ не в образе f |
| `cantor_no_surjection` | Theorem | ★ нет сюръекции X→(X→bool) (общий Кантор) |
| `exists_predicate_unhit` | Theorem | всегда есть непокрытый предикат |
| `no_maximal_bool_power` | Theorem | ★ нет максимальной bool-степени |

**Key lemmas (deep):**

- **`cantor_no_surjection`** - Общий Кантор для произвольного X, аксиомо-свободно: диагональ negb(f x x) не в образе никакой f. Это set-сторона ОДНОЙ диагонали — то же negb-семя, что в cs (halting, Russell). Несчётность подана как ПРАВИЛО (вена E), а не как кардинальный объект. _(cantor, diagonal, vein-E, 0-axiom)_
- **`no_maximal_bool_power`** - Нет максимальной bool-степени: для всякого X степень (X→bool) строго больше — role-limit-восхождение без верха, тот же узор, что no_maximal_rung (алгебраическое замыкание) и no_maximal_cardinality. _(no-maximum, role-limit)_

**Uniqueness - score 4 (synthesis+observation).** Общий Кантор (нет сюръекции X→(X→bool)) аксиомо-свободно через ту же negb-диагональ, что halting/Russell — set-грань ОДНОЙ диагонали (вена E), несчётность как правило.
> _Caveat:_ Теорема Кантора классична; уникальность — в аксиомо-свободности и явной унификации с вычислительными/парадоксальными гранями (вена E), не в самой теореме.

---

## #1061 - `src/settheory/CardinalityWithoutChoice.v` - score 4 (synthesis+observation)

**Cardinality without choice: Schroeder-Bernstein yes, surjection->injection (=AC) refused**

- **Topic.** injects/surjects/bijects as a preorder; cardinal_antisym (mutual injection => bijection, i.e. Schroeder-Bernstein) WITHOUT AC; no_maximal_cardinality. The converse surjection->injection (exactly AC) is deliberately omitted.
- **Role.** Vein B flagship (no-AC cardinality). Pairs with ChoicePriceMap (which audits its axiom price = PL3_L4). By the code on 2026-12-26: imports SchroederBernstein_ERR, ToS_Axioms and CantorTheoremGeneral.
- **Counts.** Qed 21 / Admitted 0 / axioms 2
- **Imports.** ToS: SchroederBernstein_ERR; ToS: settheory.CantorTheoremGeneral; ToS: ToS_Axioms
- **E/R/R.** _Elements:_ типы A,B; инъекции/сюръекции/биекции между ними. _Roles:_ кардинальное сравнение как предпорядок; антисимметрия = Шрёдер-Бернштейн. _Rules:_ injects both ways ⟹ bijects (без AC); surjection→injection (=AC) НЕ доказывается. _P4:_ Шрёдер-Бернштейн аксиомо-свободен (Element-сторона, цена PL3_L4 в ChoicePriceMap); surjection→injection = AC = role-limit, сознательно не пересечён.
- **Classical counterpart.** Cardinal comparability and Schroeder-Bernstein are classical; NEW is proving cardinal antisymmetry (injects both ways => bijects) WITHOUT the Axiom of Choice, and deliberately NOT proving surjection->injection (which IS exactly AC) — vein B, the AC-localization made explicit.
- **Tags.** cardinality, schroeder-bernstein, no-AC, vein-B, axiom-price

**Lemmas (22):**

| name | kind | role |
|---|---|---|
| `injects/surjects/bijects` | Definition | инъекция/сюръекция/биекция между типами |
| `injects_refl/trans` | Lemma | инъекции — предпорядок |
| `surjects_refl/trans` | Lemma | сюръекции — предпорядок |
| `bijects_refl/trans` | Lemma | биекции — эквивалентность |
| `bijects_injects/bijects_both` | Lemma | биекция ⟹ инъекция (и сюръекция) |
| `cardinal_antisym` | Theorem | ★ взаимная инъекция ⟹ биекция (Шрёдер-Бернштейн без AC) |
| `no_maximal_cardinality` | Theorem | ★ нет максимальной мощности (Кантор-восхождение) |
| `ExcludedMiddle` | Definition |  |
| `UniqueWitness` | Definition |  |
| `cardinal_antisym_definite` | Theorem |  |
| `bijects_sym_definite` | Theorem |  |
| `injects_into_bool_power_definite` | Theorem |  |
| `no_maximal_in_injection_order_definite` | Theorem |  |
| `bijects_sym` | Theorem |  |
| `no_maximal_in_injection_order` | Theorem |  |
| `surjection_has_section` | Theorem |  |
| `surjects_injects_back` | Theorem |  |
| `functional_choice` | Definition |  |
| `surjections_split` | Definition |  |
| `choice_gives_split` | Theorem |  |
| `split_gives_choice` | Theorem |  |
| `split_iff_choice` | Theorem |  |

**Key lemmas (deep):**

- **`cardinal_antisym`** - Шрёдер-Бернштейн БЕЗ AC: взаимная инъекция даёт биекцию. Ключевая честность вены B — обратное (surjection→injection) ЕСТЬ ровно Аксиома Выбора и сознательно НЕ доказывается. ChoicePriceMap аудирует цену этого результата как PL3_L4 (classic+L4_witness, не AC). _(schroeder-bernstein, no-AC, vein-B)_
- **`no_maximal_cardinality`** - Нет максимальной мощности — тот же role-limit-узор no-maximum, что no_maximal_bool_power / no_maximal_rung. Кантор-восхождение как правило. _(no-maximum, cantor, role-limit)_

**Uniqueness - score 4 (synthesis+observation).** Шрёдер-Бернштейн (антисимметрия мощностей) БЕЗ Аксиомы Выбора, с сознательным отказом доказывать surjection→injection (=ровно AC) — вена B, явная локализация цены выбора.
> _Caveat:_ Шрёдер-Бернштейн классичен и обычно конструктивен; уникальность — в систематическом разделении «что свободно vs что есть AC» (с аудитом цены в ChoicePriceMap), не в теореме.

---

## #1062 - `src/settheory/ChoicePriceMap.v` - score 4 (synthesis+observation)

**The audited axiom-price map: which set-theory result costs what (0 / L3 / L3+L4 / AC)**

- **Topic.** An enumerated price function over the repo's set-theoretic results: general Cantor / countability of Q / transfinite-level = 0 axioms; Higman (pairs and every finite alphabet) = 0 axioms; Kruskal for finite trees = L3 (classic); Schroeder-Bernstein / cardinal antisymmetry = L3+L4; full AC = the boundary. Proven results sit below the boundary.
- **Role.** Vein B meta-artifact: the honest AC-price ledger for the whole set-theory cluster. Machine-checked. Self-contained.
- **Counts.** Qed 22 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List
- **E/R/R.** _Elements:_ имена результатов ResultName; цены AxiomPrice (PZero/PL3/PL3_L4/PBoundary). _Roles:_ цена аксиомы как роль-стоимость результата; граница AC как role-limit-порог. _Rules:_ price r = аксиоматическая стоимость; below_boundary отделяет доказанное от AC. _P4:_ результаты ниже границы AC = Element (доказуемы при L3/L4); полная AC = role-limit-порог; карта — машинно-проверенный честный реестр цены.
- **Classical counterpart.** Reverse mathematics / the axiom-of-choice hierarchy is classical; NEW is a small AUDITED in-repo price table assigning each set-theoretic result its exact axiom cost (0 / L3 / L3+L4 / AC-boundary) and proving the proven results sit BELOW the AC boundary — vein B, the honesty ledger made machine-checked.
- **Tags.** axiom-price, choice, no-AC, vein-B, audit, reverse-mathematics
- **Notes.** 06.12.2026 (author's decision 106-a, after settheory/KruskalTheorem.v): the row RFullKruskal moved PHorizon -> PL3 (KruskalTheorem.kruskal_full rests on classic alone); new lemma full_kruskal_costs_classic; horizon_rows_exactly now says price r = PHorizon <-> r = RBorelDeterminacy (one row); proven_results_below_boundary lists three rows (RBorelDeterminacy, RPowerSetObject, RCompletedChoiceGraph). Qed 22, all closed under the global context. The file is imported by settheory/HigmanGeneralAlphabet.v only; it is rebuilt.

**Lemmas (29):**

| name | kind | role |
|---|---|---|
| `AxiomPrice` | Inductive | цены: PZero \| PL3 \| PL3_L4 \| PBoundary |
| `price_le` | Definition |  |
| `pl3_pl4_incomparable` | Lemma |  |
| `pl3_pl4_below_pl3_l4` | Lemma |  |
| `ResultName` | Inductive | имена результатов репо |
| `price` | Definition | функция стоимости результата |
| `cantor_general_zero/countability_q_zero/transfinite_level_zero` | Lemma | ★ эти результаты = 0 аксиом |
| `shrinking_intervals_zero` | Lemma |  |
| `kruskal_families_zero` | Lemma |  |
| `higman_costs_nothing` | Lemma | Хигман = 0 аксиом |
| `higman_general_alphabet_costs_nothing` | Lemma |  |
| `full_kruskal_costs_classic` | Lemma |  |
| `sb_definite_costs_nothing` | Lemma |  |
| `sb_uses_L3_L4` | Lemma |  |
| `sb_uses_L3_L4_not_AC/cardinal_antisym_uses_L3_L4` | Lemma | Шрёдер-Бернштейн = L3+L4, не AC |
| `surjection_bridge_costs_L4` | Lemma |  |
| `ac_on_nat_costs_nothing` | Lemma |  |
| `L4_statement` | Definition |  |
| `L3_statement` | Definition |  |
| `l4_statement_gives_functional_choice` | Lemma |  |
| `l3_l4_statements_give_epsilon` | Lemma |  |
| `AC_on_nat` | Definition |  |
| `ac_on_nat_free` | Lemma |  |
| `below_boundary` | Definition | цена строго ниже порога AC |
| `boundary_rows_exactly` | Lemma |  |
| `horizon_rows_exactly` | Lemma |  |
| `power_set_object_is_boundary` | Lemma |  |
| `full_AC_is_boundary` | Lemma | полная AC = граница |
| `proven_results_below_boundary` | Lemma | ★ все доказанные результаты ниже границы AC |

**Key lemmas (deep):**

- **`proven_results_below_boundary`** - Машинно-проверенный честный реестр: КАЖДЫЙ доказанный set-результат репо имеет явную аксиоматическую цену (0 / L3 / L3+L4), и ВСЕ они строго ниже порога полной AC. Это редкий мета-артефакт — формализованная бухгалтерия цены выбора, ядро честности вены B. _(axiom-price, audit, vein-B, below-AC)_
- **`cantor_general_zero`** - Общий Кантор / счётность Q / трансфинитные уровни стоят 0 аксиом — Element-сторона. Локализует, что именно бесплатно, отделяя от L3/L4/AC-порога. _(0-axiom, price)_

**Uniqueness - score 4 (synthesis+observation).** Машинно-проверенная аудированная КАРТА цены выбора: каждому set-результату назначена точная стоимость (0/L3/L3+L4/AC), доказано, что всё доказанное лежит ниже порога AC — реестр честности вены B.
> _Caveat:_ Иерархия силы аксиом (обратная математика) известна; уникальность — в формализованном внутрирепозиторном реестре цены, не в новой метаматематике. [04.12.2026, третья очередь: строка RHigmanGeneralAlphabet переведена из PHorizon в PZero (higman_general_alphabet_costs_nothing); непостроенных строк две (horizon_rows_exactly), не лежащих ниже границы — четыре (proven_results_below_boundary). Карточка составлена по виду файла на июнь 2026: ярусы и строки с тех пор менялись (см. шапку файла); счёт Qed приведён к файлу.]

---

## #1063 - `src/settheory/FiniteTreeEmbedding.v` - score 1 (exposition)

**Finite trees and the tree-embedding order (machinery for Kruskal)**

- **Topic.** Finite trees FTree, the embedding relation tree_embed (reflexive, leaf embeds anything), concrete embeddings/non-embeddings, size and depth, and the chain/fork families with their successor embeddings.
- **Role.** Combinatorial foundation beneath KruskalTree/KruskalFull/Higman. Self-contained.
- **Counts.** Qed 18 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List, Lia
- **E/R/R.** _Elements:_ конечные деревья FTree (FLeaf/FNode); конкретные деревья t_1/t_2/chain/fork. _Roles:_ tree_embed = роль-вложение (порядок на деревьях); size/depth как роли-меры. _Rules:_ FLeaf вкладывается во всё; рефлексивность; list_embed для детей. _P4:_ конечные деревья — полностью актуальные данные (Element); порядок вложения вычислим.
- **Classical counterpart.** Homeomorphic/tree embedding and the embedding order on finite trees are standard combinatorics; NEW: nothing — concrete finite-tree machinery (embedding, size, depth, chains, forks) supporting the Kruskal/Higman files.
- **Tags.** finite-trees, embedding, wqo, infrastructure
- **Notes.** 19.12.2026 (слово автора «Все А»: 438-А): в шапку добавлена строка STATUS (18 Qed, 0 Admitted, 0 axioms); код прежний.

**Lemmas (11):**

| name | kind | role |
|---|---|---|
| `FTree` | Inductive | конечное дерево (лист/узел со списком детей) |
| `tree_embed` | Inductive | отношение вложения деревьев |
| `list_embed` | Inductive |  |
| `t_leaf/t_1/t_2/t_chain2/t_chain3/t_fork` | Definition | конкретные деревья |
| `embed_leaf_anything/tree_embed_refl/list_embed_refl` | Lemma | лист вкладывается во всё; рефлексивность |
| `embed_1_in_2/embed_chain2_in_chain3` | Lemma | конкретные вложения |
| `no_node_in_leaf/list_embed_nil_inv/list_embed_2_1_false/not_embed_2_in_1` | Lemma | конкретные НЕ-вложения |
| `tree_size/tree_size_leaf/1/2` | Fixpoint/Lemma | размер дерева |
| `tree_depth/tree_depth_leaf/1/chain3` | Fixpoint/Lemma | глубина дерева |
| `chain/chain_0/chain_embed_succ` | Fixpoint/Lemma | цепи и их вложения-наследники |
| `fork/fork_embed_succ` | Definition/Lemma | развилки и их вложения |

**Key lemmas (deep):**

- **`chain_embed_succ`** - Цепь длины n вкладывается в цепь n+1 — растущее семейство для wqo-аргументов Kruskal. Конкретный строительный блок: бесконечная антицепь невозможна среди цепей. _(embedding, chain, wqo-building-block)_
- **`not_embed_2_in_1`** - Конкретное НЕ-вложение (узел с 2 детьми не вкладывается в узел с 1) — показывает, что порядок вложения нетривиален (есть несравнимые), что и делает теорему Краскала содержательной. _(non-embedding, order)_

**Uniqueness - score 1 (exposition).** Конкретная машина конечных деревьев (вложение, размер, глубина, цепи/развилки) — комбинаторный фундамент под Kruskal/Higman.
> _Caveat:_ Полностью стандартная комбинаторика деревьев; ценность инфраструктурная.

---

## #1064 - `src/settheory/HigmanLemma.v` - score 2 (methods)

**Higman's lemma: concrete wqo cases (unit, bool) + Dickson**

- **Topic.** Well-quasi-order definition, the list embedding order list_le, Dickson's lemma for pairs of nat-sequences, wqo on nat/unit/bool, and Higman's lemma for lists over unit (by length).
- **Role.** wqo theory at the concrete/finite side. Self-contained.
- **Counts.** Qed 16 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List, Lia, Bool, PeanoNat
- **E/R/R.** _Elements:_ wqo-структуры на nat/unit/bool; список-вложение list_le. _Roles:_ is_wqo как роль «нет бесконечной антицепи»; Хигман как подъём wqo на списки. _Rules:_ list_le; Диксон для пар; wqo по длине для unit. _P4:_ конкретные wqo (nat/unit/bool) разрешимы (Element); лемма Хигмана над всяким конечным алфавитом доказана без аксиом в HigmanGeneralAlphabet.v.
- **Classical counterpart.** Higman's lemma (the embedding order on words over a wqo is a wqo) and Dickson's lemma are classical; NEW: only the concrete special cases (over unit, bool) proven directly, axiom-free.
- **Tags.** higman, dickson, wqo, methods

**Lemmas (18):**

| name | kind | role |
|---|---|---|
| `is_wqo` | Definition | well-quasi-order: всякая последовательность имеет вкладывающуюся пару |
| `list_le` | Inductive | порядок вложения списков |
| `list_le_nil_always` | Lemma | пустой вкладывается во всё |
| `wqo_nat_le_bounded` | Lemma |  |
| `wqo_nat_le` | Lemma | Nat.le — wqo |
| `FChain` | Fixpoint |  |
| `fchain_shift` | Lemma |  |
| `fchain_exists_bounded` | Lemma |  |
| `fchain_exists` | Lemma |  |
| `fchain_dep_bounded` | Lemma |  |
| `fchain_good_pair` | Lemma |  |
| `dickson_pair_constructive` | Theorem |  |
| `wqo_nat_pair` | Theorem |  |
| `dickson_pair` | Lemma | Диксон: пары nat-последовательностей имеют вкл. пару |
| `wqo_unit/wqo_bool` | Lemma | unit и bool — wqo |
| `unit_list_embed_by_length` | Lemma | вложение списков unit по длине |
| `higman_unit` | Lemma | ★ Хигман для списков над unit |
| `higman_synthesis` | Theorem | сводка конкретных wqo-результатов |

**Key lemmas (deep):**

- **`higman_unit`** - Хигман для списков над unit (через длину): порядок вложения — wqo, доказано конкретно. Element-сторона теоремы Хигмана; случай всякого конечного алфавита — higman_general_alphabet (HigmanGeneralAlphabet.v), тоже без аксиом. _(higman, wqo, concrete)_
- **`dickson_pair`** - Лемма Диксона для пар nat-последовательностей: всегда есть индекс-пара с покомпонентным ≤. Базовый wqo-факт, на котором стоят Хигман/Краскал. _(dickson, wqo)_

**Uniqueness - score 2 (methods).** Лемма Хигмана и Диксон в конкретных wqo-случаях (nat/unit/bool), без аксиом — Element-сторона wqo-теории.
> _Caveat:_ Хигман и Диксон классичны; вклад — конкретные случаи + честная граница с общим случаем.

---

## #1065 - `src/settheory/KruskalFull.v` - score 3 (new-framing)

**Kruskal tree theorem: structured wqo cases + L5 link**

- **Topic.** Well-quasi-order of finite trees on structured subfamilies: depth-0, chains, monotone-growing, forks, depth-1 (grows with children count); the full Kruskal statement as a Prop, and L5_from_kruskal tying it to the L5 constitutive order.
- **Role.** Kruskal at the structured/Element side. Builds on FiniteTreeEmbedding. Ties wqo to L5. By the code on 2026-12-26: imports FiniteTreeEmbedding and KruskalTree.
- **Counts.** Qed 12 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List, Lia, Bool, PeanoNat; ToS: settheory.FiniteTreeEmbedding; ToS: settheory.KruskalTree
- **E/R/R.** _Elements:_ последовательности конечных деревьев f: nat→FTree; структурные подсемейства. _Roles:_ wqo как роль «нет бесконечной антицепи»; Kruskal как подъём на деревья. _Rules:_ depth0/chain/growing/fork/depth1 — структурные wqo; L5_from_kruskal связывает с L5. _P4:_ структурированные случаи разрешимы (Element); полный Kruskal — сильная теорема (role-limit), заявлена как Prop.
- **Classical counterpart.** Kruskal's tree theorem (finite trees are well-quasi-ordered by embedding) is classical and proof-theoretically strong; NEW: only restricted/structured cases (depth-0, chains, growing, forks, depth-1) proven directly, with the full statement stated and tied to L5. 
- **Tags.** kruskal, wqo, trees, L5, new-framing
- **Notes.** 06.12.2026 (author's decision 107-a): comments only — the header and the comment before kruskal_full_statement now say that the full theorem is proved in settheory/KruskalTheorem.v (kruskal_full; price: classic). Statements and proofs unchanged. 19.12.2026 (слово автора «Все А»: 438-А): правлен только комментарий в шапке — пункт о деревьях ограниченной глубины указывает на settheory/ConstructiveHigmanAndBoundedKruskal.v (при каждой границе глубины, 0 аксиом). Формулировки и доказательства прежние. 21.12.2026 (аудит тома, вопрос 471): только комментарии — заголовок: особые последовательности и деревья глубины не больше 1; полная теорема здесь сформулирована (`kruskal_full_statement`), доказана в `KruskalTheorem.v`.

**Lemmas (11):**

| name | kind | role |
|---|---|---|
| `is_leaf/leaf_embeds_leaf` | Definition/Lemma | лист вкладывается в лист |
| `depth0_wqo` | Lemma | глубина-0 последовательности — wqo |
| `chain_wqo/chain_all_pairs` | Lemma | цепи — wqo |
| `growing_wqo/growing_full_monotone` | Lemma | растущие последовательности — wqo |
| `fork_wqo` | Lemma | развилки — wqo |
| `num_children/repeat_leaf_list_embed` | Fixpoint/Lemma | счёт детей; вложение списков листьев |
| `depth1_grows_with_children/depth1_wqo` | Lemma | ★ глубина-1 — wqo (растёт с числом детей) |
| `kruskal_full_statement` | Definition | полное утверждение Kruskal как Prop |
| `L5_from_kruskal` | Theorem | ★ Kruskal ⟹ L5-конститутивный порядок |
| `depth_le1` | Definition |  |
| `depth_le1_wqo` | Theorem |  |

**Key lemmas (deep):**

- **`depth1_wqo`** - Деревья глубины 1 образуют wqo (число детей растёт ⟹ вкладывается) — содержательный структурный случай Kruskal, доказанный прямо. Element-сторона; полная теорема (произвольная глубина) — сильный role-limit. _(kruskal, wqo, depth-1)_
- **`L5_from_kruskal`** - Связывает Kruskal с L5-конститутивным порядком ToS: wqo-структура даёт детерминированный порядок-резолюцию. Мост между set-теорией и ядром E/R/R (L5). _(L5, bridge, wqo)_

**Uniqueness - score 3 (new-framing).** Теорема Краскала в структурных случаях (depth-0/chain/growing/fork/depth-1) + мост к L5-конститутивному порядку ToS — wqo как Element-сторона + связь с ядром.
> _Caveat:_ Kruskal классична и проофтеоретически сильна; доказаны лишь ограниченные случаи, полное утверждение лишь сформулировано. Ценность — структурные случаи + L5-мост.

---

## #1066 - `src/settheory/KruskalTree.v` - score 2 (methods)

**Kruskal building blocks: monotone subsequences, no infinite descent on nat**

- **Topic.** wqo and monotone-subsequence definitions; chain and fork embedding families with monotone witnesses; composition of strictly-increasing maps; seq_min and the no-infinite-descent lemma for nat; wqo of Nat.le; Kruskal for chains and forks.
- **Role.** Kruskal infrastructure (subsequence/descent machinery). By the code on 2026-12-26: imports FiniteTreeEmbedding.
- **Counts.** Qed 19 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List, Lia, Bool, PeanoNat, Arith, Wf_nat; ToS: settheory.FiniteTreeEmbedding
- **E/R/R.** _Elements:_ последовательности; цепи/развилки; строго возрастающие отображения. _Roles:_ монотонная подпоследовательность как роль-свидетель wqo; seq_min как селектор минимума. _Rules:_ композиция строго возрастающих; нет бесконечного спуска на nat; wqo Nat.le. _P4:_ отсутствие бесконечного спуска на nat = Element (фундированность); монотонные подпоследовательности строятся детерминированно (seq_min).
- **Classical counterpart.** Kruskal's tree theorem and the no-infinite-descent / monotone-subsequence machinery are classical; NEW: nothing beyond a direct constructive treatment of the building blocks (chains, forks, monotone subsequences, min-selection, no infinite descent on nat).
- **Tags.** kruskal, wqo, well-founded, monotone-subsequence, methods
- **Notes.** 19.12.2026 (слово автора «Все А»: 438-А): правлен только комментарий о полной теореме — она доказана в KruskalTheorem.v (kruskal_full, цена classic), а при каждой границе глубины — в ConstructiveHigmanAndBoundedKruskal.v без аксиом. Формулировки и доказательства прежние. 21.12.2026 (аудит тома, вопрос 471): только комментарий — замечание в конце названо чтением: что всякий процесс различения даёт последовательно вложимые деревья, в файле не доказано.

**Lemmas (9):**

| name | kind | role |
|---|---|---|
| `is_wqo/has_monotone_subseq` | Definition | wqo и наличие монотонной подпоследовательности |
| `chain_embed_all/chain_identity_monotone/chain_nondec_wqo_pair` | Lemma | цепи: вложение и монотонность |
| `repeat_leaf_list_embed/fork_embed_all/fork_identity_monotone/fork_nondec_wqo_pair` | Lemma | развилки: вложение и монотонность |
| `consec_embed_monotone/shift_subseq_strict/const_seq_monotone` | Lemma | построение монотонных подпоследовательностей |
| `strict_incr_mono/compose_strict_increasing/monotone_subseq_compose` | Lemma | композиция строго возрастающих сохраняет монотонность |
| `seq_min/seq_min_le/seq_min_achieved` | Fixpoint/Lemma | минимум первых n значений (детерминированный селектор) |
| `nat_no_infinite_descent_aux` | Lemma | ★ нет бесконечного строго убывания на nat |
| `wqo_nat_le` | Lemma | Nat.le — wqo |
| `kruskal_chains/kruskal_forks` | Lemma | Kruskal для цепей и развилок |

**Key lemmas (deep):**

- **`nat_no_infinite_descent_aux`** - Нет бесконечного строго убывания на nat (фундированность) — арифметическое ядро всех wqo-аргументов. Element-сторона: фундированность ℕ вычислима, и из неё детерминированно (seq_min) извлекаются монотонные подпоследовательности без выбора. _(well-founded, no-descent, nat)_
- **`seq_min_achieved`** - seq_min(f,n) достигается на некотором k≤n — детерминированный селектор минимума (как first_witness/nat_least вены B): монотонные подпоследовательности строятся правилом, не выбором. _(min-selector, deterministic, no-AC-flavour)_

**Uniqueness - score 2 (methods).** Строительные блоки Краскала (монотонные подпоследовательности через детерминированный seq_min, отсутствие бесконечного спуска на nat) — Element-сторона wqo, перекликается с детерминированным выбором вены B.
> _Caveat:_ Стандартная wqo-машина; ценность — конструктивное/детерминированное исполнение, не новый результат.

---

## #1067 - `src/settheory/StructuralWellOrdersWithoutChoice.v` - score 4 (synthesis+observation)

**Structural well-orders without choice: nat and the Level hierarchy**

- **Topic.** level_depth is injective and order-reflecting, the Level order is total; well_orders/well_orderable defined; nat and Level are well-orderable from their intrinsic structure (no choice). The general well-ordering theorem (= AC) is not claimed.
- **Role.** Vein B (no-AC well-ordering where structure permits). Ties to the ToS Level hierarchy. By the code on 2026-12-26: imports TheoryOfSystems_Core_ERR and foundation.TransfiniteInductionLevel.
- **Counts.** Qed 6 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Wf_nat, PeanoNat, Lia; ToS: TheoryOfSystems_Core_ERR; ToS: foundation.TransfiniteInductionLevel
- **E/R/R.** _Elements:_ носители nat, Level; их структурная глубина level_depth. _Roles:_ вполне-упорядоченность как роль, ДАННАЯ структурой (не выбором). _Rules:_ level_depth инъективна и отражает порядок ⟹ Level вполне-упорядочиваем; nat — тоже. _P4:_ структурированные носители вполне-упорядочиваемы аксиомо-свободно (Element); общая теорема о вполне-упорядочении = AC = role-limit, не заявлена.
- **Classical counterpart.** The well-ordering theorem is equivalent to AC; NEW is showing that SPECIFIC structured carriers (nat, the ToS Level hierarchy) are well-orderable WITHOUT choice, via their intrinsic depth/structure — vein B, well-ordering for free where the structure provides it.
- **Tags.** well-order, no-AC, vein-B, level, structure

**Lemmas (6):**

| name | kind | role |
|---|---|---|
| `level_depth_pos/level_depth_inj` | Lemma | глубина уровня ≥1 и инъективна |
| `depth_lt_imp_level_lt` | Lemma | глубина отражает порядок уровней |
| `level_lt_total` | Lemma | порядок на Level тотален |
| `well_orders/well_orderable` | Definition | вполне-упорядоченность и упорядочиваемость |
| `nat_well_orderable` | Lemma | ★ nat вполне-упорядочиваем (без AC) |
| `level_well_orderable` | Lemma | ★ Level вполне-упорядочиваем из структуры (без AC) |

**Key lemmas (deep):**

- **`level_well_orderable`** - Иерархия уровней ToS вполне-упорядочиваема БЕЗ выбора — через инъективную структурную глубину level_depth, отражающую порядок. Вена B: вполне-упорядочение бесплатно там, где структура его даёт; общая теорема (= AC) не заявлена. _(well-order, no-AC, vein-B, level)_
- **`nat_well_orderable`** - nat вполне-упорядочиваем из собственного порядка — каноничный случай, где структура заменяет выбор. Контраст с general well-ordering theorem, эквивалентной AC. _(well-order, nat, no-AC)_

**Uniqueness - score 4 (synthesis+observation).** Структурные носители (nat, иерархия Level) вполне-упорядочиваемы БЕЗ выбора через внутреннюю глубину — вена B: вполне-упорядочение бесплатно, где структура его даёт; общая теорема (=AC) не заявлена.
> _Caveat:_ Что nat вполне-упорядочен — тривиально; уникальность — в систематическом «структура вместо выбора» и явном отказе от general well-ordering (=AC), не в новой теореме.

---

## #1921 - `src/settheory/DicksonGeneral.v` - score 3 (new-framing)

**Constructive general d-dimensional Dickson lemma, including its monomial form (0 axioms)**

- **Topic.** Inductive Good histories and constructive Bar accessibility trees, finite height-bucket induction (bar_capped_prod), ascending-ceiling spine induction closing Bar(Good) under product with Nat.le, general d-dimensional Dickson lemma for all d : nat, list formulation, and Dickson lemma in monomial form.
- **Role.** Upgrades HigmanLemma.dickson_pair from dimension 2 to ALL dimensions d : nat in Part X.6 (0 axioms), and provides the monomial WQO foundation for multivariate algebra in Part XI.
- **Counts.** Qed 17 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List Lia PeanoNat; ToS: settheory.HigmanLemma
- **E/R/R.** _Elements:_ обратные конечные префиксы истории xs : list A, кортежи ntuple d и списки показателей мономов. _Roles:_ Bar (Good R) [] как конечный конструктивный сертификат неизбежности хорошей пары; SpineOrdered как растущий потолок высот. _Rules:_ разбиение высот < S M на верхнюю корзину = M и < M; сброс ограниченного бара при каждом новом рекорде высоты n >= M. _P4:_ бесконечное «минимально-плохое» рассуждение от противного полностью заменено конечным индуктивным деревом останова Bar.
- **Classical counterpart.** Dickson lemma (1913), including its monomial form (no infinite antichain of monomials under divisibility). Classical proofs use non-constructive infinite Ramsey theorem or Nash-Williams minimal bad sequences (Dependent Choice + Excluded Middle); HERE proved 100% constructively via inductive Bar trees for 0 axioms.
- **Tags.** wqo, dickson, gordan, bar-induction, no-AC, P4, 0-axioms
- **Notes.** Карточка Carbon (сдача 04.12.2026), принята при сверке 04.12.2026: файл собран вне дерева, все объявления Closed under the global context (Print Assumptions).

**Lemmas (30):**

| name | kind | role |
|---|---|---|
| `Good` | Inductive | Inductive Good |
| `Bar` | Inductive | Inductive Bar |
| `subseq` | Inductive | Inductive subseq |
| `subseq_in` | Lemma | Lemma subseq_in |
| `good_subseq` | Lemma | Lemma good_subseq |
| `good_mono` | Lemma | Lemma good_mono |
| `good_map_lift` | Lemma | Lemma good_map_lift |
| `rev_prefix` | Fixpoint | Fixpoint rev_prefix |
| `in_rev_prefix` | Lemma | Lemma in_rev_prefix |
| `good_rev_prefix_to_pair` | Lemma | Lemma good_rev_prefix_to_pair |
| `bar_good_implies_wqo` | Theorem | конструктивный переход от индуктивного бара Bar (Good R) [] к секвенциальному is_wqo R |
| `bar_good_unit` | Lemma | Lemma bar_good_unit |
| `prod_nat_le` | Definition | Definition prod_nat_le |
| `eq_snd_R` | Definition | Definition eq_snd_R |
| `eq_snd_R_implies_prod` | Lemma | Lemma eq_snd_R_implies_prod |
| `capped_good` | Definition | Definition capped_good |
| `bar_capped_prod` | Lemma | индукция по конечным корзинам высот < M для пар (A * nat) |
| `SpineOrdered` | Inductive | Inductive SpineOrdered |
| `good_fst_spine_to_prod` | Lemma | Lemma good_fst_spine_to_prod |
| `bar_good_prod_nat` | Theorem | ★ замкнутость конструктивного бара Bar (Good R) [] относительно произведения с Nat.le (0 аксиом) |
| `ntuple` | Fixpoint | Fixpoint ntuple |
| `ntuple_le` | Fixpoint | Fixpoint ntuple_le |
| `bar_good_ntuple` | Lemma | Lemma bar_good_ntuple |
| `dickson_general_d` | Theorem | ★ общая d-мерная лемма Диксона для ВСЕХ размерностей d : nat (0 аксиом) |
| `vec_coord_le` | Fixpoint | Fixpoint vec_coord_le |
| `list_to_ntuple` | Fixpoint | Fixpoint list_to_ntuple |
| `list_to_ntuple_le_iff` | Lemma | Lemma list_to_ntuple_le_iff |
| `dickson_list_d` | Theorem | координатная формулировка леммы Диксона для последовательностей списков длины d |
| `monomial_divides` | Definition | Definition monomial_divides |
| `dickson_no_infinite_monomial_antichain` | Corollary | ★ лемма Диксона в мономиальной форме: нет бесконечной последовательности попарно неделимых одночленов от d переменных |

**Key lemmas (deep):**

- **`bar_good_prod_nat`** - Сердце конструктивного доказательства без теоремы Рамсея: внешняя структурная индукция по Bar (Good R) копит монотонно неубывающий по второй координате хребет SpineOrdered, а внутренняя индукция по ограниченному бару перехватывает все падения ниже потолка M. _(bar-induction, wqo-product, constructive, 0-axioms)_
- **`dickson_general_d`** - Итерацией bar_good_prod_nat от базы unit даёт is_wqo (ntuple_le d) сразу для всех d : nat за 0 аксиом, закрывая разрыв между парами в HigmanLemma.v и многомерным случаем. _(dickson, wqo, all-dimensions, flagship)_

**Uniqueness - score 3 (new-framing).** Полная d-мерная лемма Диксона, в том числе в мономиальной форме, за 0 аксиом через компактную двухуровневую индукцию по ограниченным барам и растущему потолку без леммы Рамсея и без аксиомы выбора.
> _Caveat:_ Конструктивные bar-доказательства леммы Диксона известны в литературе по теории типов (Fridlender, Coquand); вклад — короткая самодостаточная формализация в связке с HigmanLemma.v корпуса ToS. [Сверка с литературой 04.12.2026, список 27: Л3 — исход А (то же утверждение уже записано машинно в других системах; первенство — только в корпусе).] [04.12.2026, пятая очередь: по слову автора оценка снижена с 4 до 3 — по сверке (Л3, исход А) то же утверждение в той же bar-форме уже записано в Coq (coq-community/buchberger, Dickson.v); следствие gordan_no_infinite_monomial_antichain переименовано в dickson_no_infinite_monomial_antichain: это лемма Диксона в мономиальной форме, леммой Гордана называют иное утверждение.] [04.12.2026, шестая очередь: по слову автора в заголовке, теме, роли и утверждении карточки слова о Гордане заменены словами «лемма Диксона в мономиальной форме».]

---

## #1932 - `src/settheory/HigmanGeneralAlphabet.v` - score 3 (new-framing)

**Constructive Higman's Lemma for arbitrary finite alphabets, Haines's theorem, multi-channel words, and hybrid Higman-Dickson WQO (closes ChoicePriceMap.RHigmanGeneralAlphabet)**

- **Topic.** Algebra of inductive Bar (Good R) WQOs, MultiBar Cartesian slot accessibility, Coquand-Fridlender head-stripping relation T_strip, three-level nested structural induction proving Higman WQO for all finite alphabets (bool, Fin k, enumerated A, bounded nat words), Haines subword antichain theorem, two-channel word products, and Ramsey-free hybrid Higman-Dickson WQO on Sigma^* x N^d.
- **Role.** Closes former PHorizon row RHigmanGeneralAlphabet ('Higman's lemma for an alphabet of two or more letters') of ChoicePriceMap.v and Chapter X.6 on the PZero (0 axioms) tier.
- **Counts.** Qed 58 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List Lia Bool PeanoNat; ToS: settheory.HigmanLemma settheory.DicksonGeneral settheory.ChoicePriceMap
- **E/R/R.** _Elements:_ Finite alphabets (A, A_eq_dec, alphabet), canonical finite types Fin k, words list A, stripped tail slots list (list A), and hybrid configurations list A * ntuple d. _Roles:_ Good R xs as finite increasing-pair witness; Bar (Good R) [] and MultiBar as constructive termination certificates; T_strip a zs ws as head-stripping correspondence. _Rules:_ Three-level nested structural induction (missing-letter bound m -> MultiBar over active slots -> word induction on w) plus Ramsey-free pullback/product composition with DicksonGeneral.bar_good_prod_nat. _P4:_ 
- **Classical counterpart.** Higman's Lemma (1952) for arbitrary finite alphabets, Haines's finite-basis theorem for subword-closed languages (1969), and Cartesian products of word WQOs with Dickson's N^d (Abdulla-Jonsson lossy channel x Petri counter configuration WQO). Classical ZFC proofs rely on Nash-Williams's minimal bad sequence argument (Dependent Choice + Excluded Middle) and infinite Ramsey's theorem; HERE proved for 0 axioms (Closed under the global context) via Coquand-Fridlender's stripping relation T_strip, multi-slot Bar accessibility MultiBar, unique-delimiter channel encoding, and DicksonGeneral's ascending-ceiling product.
- **Tags.** set-theory-without-choice, higman-lemma, wqo, haines-theorem, lossy-channel-systems, dickson-lemma, 0-axioms
- **Notes.** Карточка Carbon (сдача 04.12.2026), принята при сверке 04.12.2026: файл собран вне дерева, все объявления Closed under the global context (Print Assumptions). Оценка в карточке Carbon: 5 structural-theorem+synthesis. Поправка 06.12.2026 (аудит foundation, шаг 5, слово автора 110-а): в шапке раздел NOT claimed приведён к карте цен — полная теорема Крускала не заявлена БЕЗ АКСИОМ; на одной classic она доказана в settheory/KruskalTheorem.v (kruskal_full), строка RFullKruskal — PL3. Только комментарий; 58 Qed.

**Lemmas (73):**

| name | kind | role |
|---|---|---|
| `bar_good_empty` | Lemma | конструктивный бар пустого типа Empty_set |
| `wqo_empty` | Theorem | wqo пустого типа Empty_set |
| `bar_good_mono_rel` | Lemma | монотонность Bar (Good R) относительно расширения отношения R -> S |
| `bar_good_pullback` | Lemma | перенос Bar (Good RA) вдоль отражающего порядок отображения f : B -> A |
| `wqo_retraction` | Theorem | замкнутость is_wqo относительно отражающих порядок отображений |
| `sum_le` | Definition | Definition sum_le |
| `bar_good_sum` | Theorem | ★ замкнутость Bar (Good R) [] относительно дизъюнктной суммы A + B без леммы Рамсея |
| `wqo_sum` | Corollary | замкнутость wqo относительно дизъюнктной суммы A + B |
| `option_le` | Definition | Definition option_le |
| `bar_good_option` | Theorem | замкнутость Bar (Good R) [] относительно option A |
| `list_remove` | Fixpoint | Fixpoint list_remove |
| `list_remove_length_le` | Lemma | Lemma list_remove_length_le |
| `remove_in_length_lt` | Lemma | Lemma remove_in_length_lt |
| `in_list_remove` | Lemma | Lemma in_list_remove |
| `bar_good_finite_eq` | Theorem | конструктивный принцип Дирихле Bar (Good (@eq A)) [] на любом конечном перечислимом типе |
| `wqo_finite_eq` | Corollary | wqo дискретного равенства на любом конечном перечислимом типе |
| `bar_good_cons` | Lemma | ★ трёхстрочная нерекурсивная монотонность Bar (Good R) zs -> Bar (Good R) (x :: zs) |
| `step_one_slot` | Inductive | Inductive step_one_slot |
| `MultiBar` | Inductive | индуктивная декартова доступность по списку активных буквенных корзин |
| `mb_nil` | Lemma | Lemma mb_nil |
| `mb_cons` | Lemma | ★ двойная структурная индукция, замыкающая MultiBar под добавлением новой корзины |
| `forall_bar_to_multibar` | Theorem | переход Forall (Bar P) slots -> MultiBar P slots |
| `step_one_slot_preserves_forall_bar` | Lemma | Lemma step_one_slot_preserves_forall_bar |
| `list_le_refl` | Lemma | Lemma list_le_refl |
| `list_le_mono` | Lemma | Lemma list_le_mono |
| `list_le_trans` | Lemma | Lemma list_le_trans |
| `list_le_eq_iff_subseq` | Theorem | точное совпадение list_le (@eq A) и разреженного вложения подслов subseq |
| `T_strip` | Inductive | трёхконструкторное отношение отщепления головной буквы Кокана–Фридлендера |
| `T_strip_in_lift` | Lemma | Lemma T_strip_in_lift |
| `T_strip_good_lift` | Lemma | конструктивный подъём хорошей пары из отщеплённых хвостов zs в полную историю слов ws |
| `forall2_TS_skip` | Lemma | Lemma forall2_TS_skip |
| `step_active_slot` | Lemma | Lemma step_active_slot |
| `bar_good_nil_word` | Lemma | Lemma bar_good_nil_word |
| `exists_good_slots_to_ws` | Lemma | Lemma exists_good_slots_to_ws |
| `all_active_bar` | Lemma | Lemma all_active_bar |
| `partial_active_bar` | Lemma | ★★ трёхслойная вложенная структурная индукция (число неактивированных букв -> MultiBar -> слово w) |
| `bar_good_higman_finite` | Theorem | ★★★ индуктивный бар Хигмана Bar (Good (list_le (@eq A))) [] для любого конечного алфавита |
| `higman_general_alphabet` | Theorem | ★★★ общая конструктивная лемма Хигмана для любого конечного алфавита произвольного размера (0 аксиом) |
| `bar_good_higman_finite_refl` | Theorem | индуктивный бар Хигмана для любого рефлексивного отношения R на конечном алфавите |
| `higman_finite_refl_wqo` | Corollary | лемма Хигмана для любого рефлексивного отношения R на конечном алфавите |
| `higman_bool_eq` | Theorem | лемма Хигмана для двухбуквенного алфавита bool |
| `higman_bool_implb` | Corollary | лемма Хигмана для bool с порядком импликации false <= true |
| `Fin` | Fixpoint | канонический k-элементный тип Fin k для всех k : nat (через Empty_set и option, 0 Defined) |
| `fin_eq_dec` | Lemma | Lemma fin_eq_dec |
| `all_fin` | Fixpoint | Fixpoint all_fin |
| `all_fin_length` | Lemma | Lemma all_fin_length |
| `in_all_fin` | Lemma | Lemma in_all_fin |
| `bar_good_higman_fin_k` | Theorem | индуктивный бар Хигмана для канонического k-буквенного алфавита Fin k |
| `higman_fin_k` | Theorem | ★★ лемма Хигмана для канонического k-буквенного алфавита Fin k при всех k : nat |
| `nat_to_fin_S` | Fixpoint | Fixpoint nat_to_fin_S |
| `nat_to_fin_S_inj_bounded` | Lemma | Lemma nat_to_fin_S_inj_bounded |
| `list_le_map_inj_on` | Lemma | Lemma list_le_map_inj_on |
| `higman_bounded_nat_words` | Theorem | лемма Хигмана для последовательностей слов в list nat с буквами < K |
| `is_subword_antichain` | Definition | Definition is_subword_antichain |
| `haines_no_infinite_antichain` | Theorem | ★ теорема Хейнса (1969): отсутствие бесконечной антицепи подслов над конечным алфавитом |
| `in_subword_upward_closure` | Definition | Definition in_subword_upward_closure |
| `upward_closure_redundant_step` | Theorem | конечная избыточность любой последовательности образующих вверх-замкнутого языка |
| `prod_le` | Definition | Definition prod_le |
| `subseq_sep_split` | Lemma | лемма расщепления подслов по уникальному разделителю sep |
| `subseq_map_inj_reflect` | Lemma | Lemma subseq_map_inj_reflect |
| `bar_good_higman_pair` | Theorem | ★ индуктивный бар декартова произведения двух словесных каналов list A * list B без Рамсея |
| `higman_two_channel_wqo` | Corollary | двухканальный словесный wqo над конечными алфавитами A и B |
| `iter_prod_nat` | Fixpoint | Fixpoint iter_prod_nat |
| `iter_prod_nat_le` | Fixpoint | Fixpoint iter_prod_nat_le |
| `bar_good_iter_prod_nat` | Lemma | Lemma bar_good_iter_prod_nat |
| `pair_ntuple_to_iter` | Fixpoint | Fixpoint pair_ntuple_to_iter |
| `pair_ntuple_to_iter_reflect` | Lemma | Lemma pair_ntuple_to_iter_reflect |
| `bar_good_prod_ntuple` | Theorem | замыкание любого конструктивного Bar-WQO под умножением на (ntuple d, ntuple_le d) |
| `bar_good_higman_dickson` | Theorem | ★★★ гибридный индуктивный бар Хигмана–Диксона на Sigma^* x N^d без Рамсея |
| `higman_dickson_hybrid_wqo` | Theorem | ★★★ гибридная теорема Хигмана–Диксона is_wqo (prod_le (list_le eq) (ntuple_le d)) (0 аксиом) |
| `higman_dickson_words_and_vectors` | Theorem | явная списково-векторная форма гибридного wqo слов и d-мерных счётчиков |
| `higman_two_channel_dickson_wqo` | Corollary | гибридный wqo двухканальной ненадёжной системы с d-мерными счётчиками Петри |
| `higman_horizon_resolved` | Theorem | ★ сводный сертификат закрытия позиции горизонта ChoicePriceMap.RHigmanGeneralAlphabet (0 аксиом) |

**Key lemmas (deep):**

- **`higman_general_alphabet`** - Закрывает открытую позицию PHorizon (RHigmanGeneralAlphabet) в ChoicePriceMap.v: доказывает is_wqo (list_le (@eq A)) для любого конечного перечислимого алфавита произвольного размера k >= 0 (и для всех канонических Fin k в higman_fin_k) за 0 аксиом через тройную структурную индукцию partial_active_bar без минимально-плохих последовательностей Нэша-Уильямса. _(higman-lemma, wqo, constructive-bar, choice-free, 0-axioms)_
- **`T_strip_good_lift`** - Ключевой индуктивный инвариант отщепления головной буквы Кокана–Фридлендера: любая хорошая пара в истории хвостов zs слов, начинавшихся на букву a, конструктивно поднимается до хорошей пары подслов в исходной истории ws. _(coquand-fridlender, head-stripping, subword-embedding, 0-axioms)_
- **`bar_good_higman_pair`** - Безрамсеевское декартово произведение двух словесных пространств list A * list B: кодировка u # v с единственным разделителем # = inr tt и лемма расщепления subseq_sep_split переносят индуктивный бар с одного расширенного конечного алфавита (A + B) + unit сразу на пару каналов. _(lossy-channel-systems, product-wqo, ramsey-free, 0-axioms)_
- **`higman_dickson_hybrid_wqo`** - Поскольку для слов доказан именно индуктивный сертификат Bar (Good (list_le eq)) [] (bar_good_higman_finite), d-кратная подача его в DicksonGeneral.bar_good_prod_nat даёт за 0 аксиом и без теоремы Рамсея WQO на пространстве конфигураций Sigma^* x N^d ненадёжных каналов с d-мерными счётчиками Петри. _(higman-dickson, petri-nets, lossy-channels, wqo, 0-axioms)_

**Uniqueness - score 3 (new-framing).** Полное 0-аксиомное закрытие бывшей позиции горизонта RHigmanGeneralAlphabet Части X: конструктивная лемма Хигмана для любого конечного алфавита и всех Fin k (0 Defined), теорема Хейнса, двухканальное произведение слов и безрамсеевский гибрид Хигмана–Диксона Sigma^* x N^d.
> _Caveat:_ Конструктивное доказательство леммы Хигмана через индуктивные бары восходит к Мурти и Кокану–Фридлендеру (1994); вклад — самодостаточная безаксиомная формализация без конвойного зависимого паттерн-матчинга с прямым сцеплением с d-мерным баром Диксона и реестром ChoicePriceMap.v. [Сверка 04.12.2026: оценка Carbon 5 снижена до 4: лемма Хигмана для конечного алфавита — классика, её конструктивные доказательства и машинные записи известны (Кокан — Фридлендер и др.; сведения о литературе — по памяти, стоят в списке проверки); вклад — самодостаточная запись без аксиом внутри корпуса и сцепление с баром Диксона. Строка реестра ChoicePriceMap.RHigmanGeneralAlphabet = PHorizon после этого модуля устарела; правка существующего файла — за словом автора.] [04.12.2026, третья очередь: по слову автора реестр ChoicePriceMap.v обновлён — price RHigmanGeneralAlphabet = PZero; higman_horizon_resolved утверждает новую строку; пакет P2.3d применён к страницам X.5 и X.6.] [Сверка с литературой 04.12.2026, список 27: Л2 — исход А (то же утверждение уже записано машинно в других системах; первенство — только в корпусе).] [04.12.2026, пятая очередь: по слову автора оценка снижена с 4 до 3 — по сверке (Л2, исход А) лемма Хигмана уже записана машинно в других системах; вклад — самодостаточная запись внутри корпуса и сцепление с баром Диксона.]

---

## #2145 - `src/settheory/ListModes.v` - score 1 (exposition)

**Finite Lists Viewed in Multiset and Set Modes: What Each Step Forgets**

- **Topic.** Defines multiset multiplicity (count_occ) and set support (In) on finite lists with decidable equality, proving same_multiset <-> Permutation, support <-> mult > 0, same_multiset -> same_set, and existence of NoDup representatives via nodup. Shows on nat examples that multiset functions ignore order and set functions ignore multiplicity.
- **Role.** Standalone pedagogical file in settheory illustrating the list -> multiset -> set forgetful chain via Stdlib.
- **Counts.** Qed 10 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Lists.List, Sorting.Permutation, Arith.PeanoNat, micromega.Lia
- **E/R/R.** _Elements:_ Finite lists l : list A over A with decidable equality eq_dec. _Roles:_ List position (order) and occurrence count mult l x selectively kept or ignored. _Rules:_ Multiset mode equates lists up to Permutation; set mode keeps only positive-count membership In. _P4:_ Uses only finite lists and decidable equality without infinite sets or quotient types.
- **Classical counterpart.** Quotient chain FinSeq(A) -> Bag(A) -> FinSet(A); here expressed on finite lists with decidable equality via count_occ, Permutation, and In.
- **Tags.** set-theory, finite-lists, multisets, exposition, 0-axioms
- **Notes.** Фактический счёт: 10 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 14 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 09, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (14):**

| name | kind | role |
|---|---|---|
| `mult` | Definition | кратность элемента в списке через count_occ |
| `support` | Definition | носитель списка как предикат принадлежности In |
| `same_multiset` | Definition | совпадение кратностей всех элементов двух списков |
| `same_set` | Definition | совпадение носителей двух списков |
| `first_step_forgets_exactly_order` | Theorem | равносильность same_multiset и перестановочности Permutation |
| `support_from_mult` | Theorem | принадлежность носителю тогда и только тогда, когда кратность положительна |
| `second_step_well_defined` | Theorem | следование равенства множеств same_set из равенства мультимножеств |
| `set_ignores_order` | Corollary | сохранение носителя same_set при перестановке списка |
| `set_ignores_multiplicity` | Lemma | сохранение носителя same_set при дублировании головы списка |
| `set_has_duplicate_free_list` | Theorem | существование списка без повторов NoDup с тем же носителем |
| `order_is_forgotten` | Theorem | неравенство [1;2;3] и [3;2;1] при совпадении их мультимножеств |
| `multiplicity_is_forgotten` | Theorem | равенство носителей [1;1;2;3] и [1;2;3] при различии мультимножеств |
| `set_mode_cannot_see_multiplicity` | Theorem | равенство g [1;1] = g [1] для любой функции, уважающей same_set |
| `multiset_mode_cannot_see_order` | Theorem | равенство g [1;2] = g [2;1] для любой функции, уважающей same_multiset |

**Key lemmas (deep):**

- **`first_step_forgets_exactly_order`** - При наличии разрешимого равенства eq_dec на A доказывает same_multiset l1 l2 <-> Permutation l1 l2 прямой ссылкой на Permutation_count_occ. _(multiset, permutation, 0-axioms)_
- **`set_has_duplicate_free_list`** - При разрешимом равенстве eq_dec для каждого списка l предъявляет nodup eq_dec l со свойствами NoDup и same_set l l'. _(finite-sets, nodup, 0-axioms)_
- **`set_mode_cannot_see_multiplicity`** - Для любой функции g : list nat -> B, инвариантной относительно same_set nat, выводит g [1; 1] = g [1]. _(information-loss, 0-axioms)_

**Uniqueness - score 1 (exposition).** Наглядная 10-леммовая упаковка цепочки забывания «список -> мультимножество -> множество» поверх готовых лемм Stdlib.
> _Caveat:_ Все содержательные шаги прямо делегированы Permutation_count_occ, count_occ_In и nodup_In; остальные файлы settheory от этого модуля не зависят.

---

## #2146 - `src/settheory/ZermeloDeterminacy.v` - score 2 (methods)

**Zermelo Determinacy for Finite-Horizon Games over Nat via Classic and L4_witness**

- **Topic.** Defines backward-induction forcing WinI W r h for K-round games with nat moves and arbitrary payoff W : GameState -> Prop from BorelDeterminacy.v. Using Classical_Prop.classic and ToS_Axioms.L4_witness to build strategy functions sI_win and sII_spoil, proves invariant preservation and full determinacy zermelo_determinacy : forall W K, determined W K.
- **Role.** Upgrades BorelDeterminacy.weak_determinacy from excluded middle on Player I winning to actual strategy construction for finite-horizon games with infinite move branching.
- **Counts.** Qed 10 / Admitted 0 / axioms 2
- **Imports.** Stdlib: Lists.List, micromega.Lia, Bool, Arith.PeanoNat; ToS: ToS_Axioms, settheory.BorelDeterminacy
- **E/R/R.** _Elements:_ Histories h : GameState (lists of nat), horizon K : nat, and payoff W : GameState -> Prop. _Roles:_ Forcing predicate WinI W r h and strategy functions sI_win / sII_spoil. _Rules:_ Excluded middle splits on WinI W K []; L4_witness picks at each history a move keeping WinI or ~ WinI. _P4:_ Exhibits the constructivity boundary: finite horizon K with infinite branching nat and undecidable W requires classic + L4_witness.
- **Classical counterpart.** Zermelo's determinacy theorem for finite-horizon games of perfect information over countably infinite branching nat, proved via backward induction and choice.
- **Tags.** set-theory, game-theory, zermelo-determinacy, classic, L4_witness
- **Notes.** Фактический счёт: 6 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv из 10 объявлений 2 Closed under the global context; опираются на аксиомы (8): choose_ex, pick, pick_spec, sI_win, sII_spoil, winI_invariant, notwinI_invariant, zermelo_determinacy. Формулировка «no axioms of its own» в STATUS означает лишь отсутствие локальных объявлений Axiom; строки 17–18 шапки прямо указывают зависимость от Classical_Prop.classic и ToS_Axioms.L4_witness. Карточка Carbon (этап 1, порция 09, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (17):**

| name | kind | role |
|---|---|---|
| `WinI` | Fixpoint | рекурсивный предикат способности первого игрока форсировать W за r раундов из позиции h |
| `choose_ex` | Lemma | существование условного свидетеля для предиката на nat по закону исключённого третьего |
| `pick` | Definition | выбор натурального хода по предикату через L4_witness и choose_ex |
| `pick_spec` | Lemma | выполнение предиката Q на выбранном ходе pick Q при непустоте Q |
| `sI_win` | Definition | выигрывающая стратегия первого игрока, сохраняющая инвариант WinI |
| `sII_spoil` | Definition | блокирующая стратегия второго игрока, сохраняющая отрицание WinI |
| `play_step` | Lemma | одношаговое продолжение партии play очередным ходом активного игрока |
| `winI_invariant` | Lemma | сохранение WinI вдоль первых k раундов при игре по стратегии sI_win |
| `notwinI_invariant` | Lemma | сохранение ~ WinI вдоль первых k раундов при игре по стратегии sII_spoil |
| `zermelo_determinacy` | Theorem | детерминированность всякой игры конечной длины K с произвольным предикатом W |
| `UniqueWitness` | Definition |  |
| `least_or_zero` | Definition |  |
| `nat_least_element` | Lemma |  |
| `least_or_zero_unique` | Lemma |  |
| `pick_least` | Definition |  |
| `pick_least_spec` | Lemma |  |
| `zermelo_from_unique_witness` | Theorem |  |

**Key lemmas (deep):**

- **`pick_spec`** - Для Q : nat -> Prop при посылке (exists m, Q m) доказывает Q (pick Q), опираясь на Classical_Prop.classic и ToS_Axioms.L4_witness. _(choice-operator, classic, L4_witness)_
- **`notwinI_invariant`** - Для любых W, K, sI и k <= K из посылки ~ WinI W K [] выводит ~ WinI W (K - k) (play sI (sII_spoil W K) k) через классическое отрицание всеобщности. _(backward-induction, classic, L4_witness)_
- **`zermelo_determinacy`** - Для произвольных W : GameState -> Prop и длины K : nat без дополнительных посылок доказывает determined W K с использованием classic и L4_witness. _(zermelo-determinacy, classic, L4_witness)_

**Uniqueness - score 2 (methods).** Лаконичное доказательство теоремы Цермело для игр конечной длины со счётным ветвлением ходов nat и произвольным W, фиксирующее точную аксиоматическую разницу с конечными деревьями из FiniteGameDeterminacy.v.
> _Caveat:_ 8 из 10 деклараций зависят от аксиом: choose_ex использует Classical_Prop.classic, а pick, pick_spec, sI_win, sII_spoil, winI_invariant, notwinI_invariant и zermelo_determinacy используют одновременно Classical_Prop.classic и ToS_Axioms.L4_witness (свободны от аксиом только WinI и play_step).

---

## #2179 - `src/settheory/MinimalBadRule.v` - score 2 (methods)

**A history kept as a rule; the minimal bad history without choice**

- **Topic.** Histories given by total single-valued relations (rseq, is_rseq); a single-valued step rule unfolds into one process (Start, run); the minimal bad history over a type with one fixed order (an injective code into nat); the minimal-bad-history lemma: the proper parts of its elements are well-quasi-ordered (parts_rwqo).
- **Role.** First brick of the line "Kruskal's theorem with L5 in place of choice" (target: kruskal_full_statement, settheory/KruskalFull.v). A generic engine; not yet used by other files.
- **Counts.** Qed 24 / Admitted 0 / axioms 1
- **Imports.** Stdlib: Arith, Lia, List; ToS_Axioms
- **E/R/R.** _Elements:_ конечные начала истории (списки); элементы типа с одним закреплённым порядком (вложение в nat). _Roles:_ история как роль-предел: правило «стадия — элемент», всюду определённое и однозначное; функция nat -> A не образуется; «плохая» история и «наименьшая плохая» история. _Rules:_ однозначное правило шага разворачивается в один процесс: начала существуют, единственны, вложены; L5 (закреплённый порядок) делает шаг наименьшей плохой истории однозначным без аксиом; существование шага — L3 (classic). _P4:_ наименьшая плохая история нигде не берётся готовой функцией — только конечные начала; цена — classic на вопросе о всём развёртывании («продолжается ли начало историей без пары»); L4_witness и принципы выбора не участвуют.
- **Classical counterpart.** Nash-Williams' minimal bad sequence argument, the core of the classical proofs of Higman's lemma and of Kruskal's tree theorem; classically the sequence is formed by dependent choice.
- **Tags.** set-theory, wqo, minimal-bad-sequence, kruskal, L5, classic
- **Notes.** Создан 06.12.2026 (аудит слоя foundation, решение автора 100-а: общая теорема Крускала отдельной линией). По Print Assumptions из 24 утверждений 17 Closed under the global context; на Classical_Prop.classic стоят 7: least_nat, mstep_tot, min_step_tot, min_bad_is_rseq, min_bad_is_bad, min_bad_stage, parts_rwqo. ToS_Axioms.L4_witness не используется.

**Lemmas (7):**

| name | kind | role |
|---|---|---|
| `least_nat` | Lemma | принцип наименьшего числа (classic) |
| `rseq/is_rseq/of_fun/of_fun_is_rseq/rgood/rwqo/rwqo_functions` | Definition/Lemma | история как правило; пара; хороший порядок для таких историй; переход к функциям |
| `splice/splice_is_rseq/splice_starts_snoc` | Definition/Lemma | конечное начало, продолженное хвостом другой истории |
| `Start/start_snoc_inv/start_unique/start_exists/run/run_is_rseq/start_nth_run/run_in_start` | Inductive/Lemma/Definition | однозначное правило шага разворачивается в один процесс |
| `in_dom/starts/extendable/extendable_nil/mstep/mstep_fun/extendable_next/mstep_tot/start_extendable/min_step_fun/min_step_tot` | Definition/Lemma | шаг наименьшей плохой истории: однозначность (L5) и существование (L3) |
| `min_bad/min_bad_is_rseq/min_bad_in_dom/min_bad_is_bad/min_bad_minimal/min_bad_stage` | Definition/Theorem | наименьшая плохая история: история, плохая, каждая стадия наименьшая |
| `part/parts_rwqo` | Definition/Theorem | лемма о наименьшей плохой истории: части её элементов хорошо упорядочены |

**Key lemmas (deep):**

- **`mstep_fun`** - Шаг наименьшей плохой истории однозначен: два наименьших по закреплённому порядку элемента совпадают (вложение code). Без аксиом. Это место, где в классическом доводе стоит выбор. _(L5, no-choice)_
- **`min_bad_is_rseq`** - При наличии плохой истории наименьшая плохая история — всюду определённое однозначное правило. На одной classic: существование шага — ответ на вопрос о всём развёртывании. Функция nat -> A не образуется, L4_witness не участвует. _(classic, role-limit)_
- **`parts_rwqo`** - Лемма о наименьшей плохой истории в общем виде: если «часть» идёт раньше в закреплённом порядке и отношение к части даёт отношение к целому, то всякая история из частей элементов наименьшей плохой истории имеет пару. Довод: начало до наименьшей стадии, продолженное историей частей, было бы плохой историей с меньшим элементом. На одной classic. _(minimal-bad-sequence, wqo, classic)_

**Uniqueness - score 2 (methods).** Довод наименьшей плохой последовательности записан без выбора: порядок на типе закреплён, шаг однозначен без аксиом, история держится отношением над конечными началами; цена по компилятору — одна classic (17 утверждений из 24 замкнуты, 7 на classic).
> _Caveat:_ Сам довод (Нэш-Уильямс) известен; известно и то, что лемма Хигмана и теорема Крускала доказуемы в системах без выбора. Здесь — запись довода в строе ToS и его цена по Print Assumptions. Теорема Крускала этим файлом ещё не доказана.

---

## #2180 - `src/settheory/WordFixedOrder.v` - score 1 (infrastructure)

**One fixed order on words: an injective code into nat**

- **Topic.** The pairing 2^a * (2b+1) is injective and exceeds both components; the code of a word (lcode) is injective when the code of letters is; the tail and every letter of a word come earlier than the word.
- **Role.** Second brick of the line "Kruskal's theorem with L5 in place of choice": supplies, for words, the fixed order that settheory/MinimalBadRule.v asks for. Used by TreeEmbedOrder.v, HigmanRule.v, KruskalTheorem.v.
- **Counts.** Qed 10 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Arith, Lia, List
- **E/R/R.** _Elements:_ числа вида 2^a (2b+1); слова (списки) над алфавитом с кодом. _Roles:_ код слова — его место в одном закреплённом порядке (L5); хвост и буква слова — его собственные части. _Rules:_ спаривание взаимно однозначно и больше обеих компонент; отсюда код слова взаимно однозначен, хвост и всякая буква идут раньше слова. _P4:_ порядок задан вычислимым правилом на конечных объектах; ничего не выбирается.
- **Classical counterpart.** Goedel-style coding of finite sequences by the pairing (a, b) -> 2^a (2b+1).
- **Tags.** set-theory, coding, L5, kruskal
- **Notes.** Создан 06.12.2026 (аудит слоя foundation, решение автора 100-а). По Print Assumptions все 10 утверждений Closed under the global context.

**Lemmas (2):**

| name | kind | role |
|---|---|---|
| `pow2_pair_inj/pow2_pos/pow2_pair_gt_left/pow2_pair_gt_right` | Lemma | спаривание: взаимная однозначность и оценки снизу |
| `lcode/lcode_cons/lcode_cons_pos/lcode_tail_lt/lcode_elem_lt/lcode_inj_on/lcode_inj` | Fixpoint/Lemma | код слова: взаимная однозначность; хвост и буква раньше слова |

**Key lemmas (deep):**

- **`lcode_inj_on`** - Код слова взаимно однозначен, насколько взаимно однозначен код его букв (посылка — только о буквах самого слова). В этой форме лемма годится для вложенного кода деревьев. _(L5, coding)_

**Uniqueness - score 1 (infrastructure).** Закреплённый порядок на словах — вложение в nat; все 10 утверждений замкнуты.
> _Caveat:_ Стандартное кодирование конечных последовательностей.

---

## #2181 - `src/settheory/TreeEmbedOrder.v` - score 1 (infrastructure)

**One fixed order on finite trees; the embedding is transitive**

- **Topic.** Induction over a tree through the list of its children; the code of a tree (tree_code) is injective and a child comes earlier than its node; inversion of tree_embed and list_embed; transitivity of both by mutual induction; embedding into a child gives embedding into the node.
- **Role.** Second brick of the line "Kruskal's theorem with L5 in place of choice": supplies, for trees, the fixed order, the proper part and the transitivity. Used by KruskalTheorem.v.
- **Counts.** Qed 13 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Arith, Lia, List; settheory.FiniteTreeEmbedding; settheory.WordFixedOrder
- **E/R/R.** _Elements:_ конечные деревья FTree; их коды в nat. _Roles:_ код дерева — его место в одном закреплённом порядке (L5); ребёнок узла — собственная часть; вложение — «прежняя структура сохранена в позднейшей». _Rules:_ код взаимно однозначен, ребёнок идёт раньше узла; вложение транзитивно; вложение в ребёнка есть вложение в узел. _P4:_ коды и вложения — правила на конечных объектах; завершённая бесконечность не используется.
- **Classical counterpart.** Homeomorphic embedding of finite trees is a quasi-order (transitivity); coding of finite trees by natural numbers.
- **Tags.** set-theory, trees, embedding, L5, kruskal
- **Notes.** Создан 06.12.2026 (аудит слоя foundation, решение автора 100-а). По Print Assumptions все 13 утверждений Closed under the global context.

**Lemmas (4):**

| name | kind | role |
|---|---|---|
| `FTree_ind_children` | Lemma | индукция по дереву через список детей |
| `tree_code/tree_code_leaf/tree_code_node/tree_code_inj/tree_code_child_lt` | Fixpoint/Lemma/Theorem | закреплённый порядок на деревьях |
| `tree_embed_leaf_inv/tree_embed_node_inv/list_embed_nil_r_inv/list_embed_cons_r_inv` | Lemma | чтение вложения назад |
| `embed_trans_both/tree_embed_trans/list_embed_trans/tree_embed_into_child` | Lemma/Theorem | транзитивность вложения деревьев и списков; вложение в ребёнка |

**Key lemmas (deep):**

- **`tree_code_inj`** - Разные деревья стоят на разных местах одного порядка: код дерева взаимно однозначен. Индукция по дереву через список детей и lcode_inj_on. _(L5, coding)_
- **`embed_trans_both`** - Транзитивность вложения деревьев и вложения списков взаимной индукцией по второму вложению; у списочной части второй пункт: вложенное в член меньшего списка вложено в член большего. _(transitivity, mutual-induction)_

**Uniqueness - score 1 (infrastructure).** Закреплённый порядок на конечных деревьях и транзитивность вложения; все 13 утверждений замкнуты.
> _Caveat:_ Стандартные факты о гомеоморфном вложении; до этого файла транзитивности tree_embed в корпусе не было.

---

## #2182 - `src/settheory/RuleSubsequence.v` - score 2 (methods)

**An ascending sub-history kept as a rule**

- **Topic.** A history read along a sub-history (compose); the chain of least admissible next stages (chain_rule); a transitive link between neighbouring positions holds between all (rseq_chain_trans); in a well-quasi-ordered history the terminal stages are bounded and an ascending sub-history exists as a rule (rwqo_ascending).
- **Role.** Third brick of the line "Kruskal's theorem with L5 in place of choice": the step that classically takes an infinite ascending subsequence. Used by HigmanRule.v and KruskalTheorem.v.
- **Counts.** Qed 13 / Admitted 0 / axioms 1
- **Imports.** Stdlib: Arith, Lia, List; ToS_Axioms; settheory.MinimalBadRule
- **E/R/R.** _Elements:_ стадии истории (натуральные числа) и элементы, стоящие на них. _Roles:_ под-история — правило «позиция — стадия», всюду определённое и однозначное; «конечная» стадия — та, над которой позже ничего не стоит. _Rules:_ однозначный шаг «наименьшая допустимая следующая стадия» разворачивается в одну под-историю (L5: наименьшее число); в хорошо упорядоченной истории конечные стадии ограничены, дальше у каждой стадии есть более поздняя над ней. _P4:_ под-история — правило над конечными началами (роль-предел); функция nat -> nat не образуется; цена — classic на вопросах о всём развёртывании; L4_witness не участвует.
- **Classical counterpart.** Every sequence in a well-quasi-order has an infinite ascending subsequence (a Ramsey-type argument through terminal elements); classically the subsequence is taken as a function.
- **Tags.** set-theory, wqo, subsequence, L5, classic, kruskal
- **Notes.** Создан 06.12.2026 (аудит слоя foundation, решение автора 100-а). По Print Assumptions из 13 утверждений 7 Closed under the global context; на Classical_Prop.classic стоят 6: cstep_tot, chain_idx_is_rseq, chain_idx_step, chain_rule, terminals_bounded, rwqo_ascending. ToS_Axioms.L4_witness не используется.

**Lemmas (4):**

| name | kind | role |
|---|---|---|
| `compose/compose_is_rseq` | Definition/Lemma | история, читаемая вдоль под-истории |
| `cstep/cstep_fun/cstart_D/cstep_tot/chain_idx/chain_idx_is_rseq/chain_idx_zero/chain_idx_D/chain_idx_step/chain_rule` | Definition/Lemma/Theorem | цепь наименьших допустимых следующих стадий |
| `rseq_chain_trans` | Lemma | транзитивная связь соседних позиций держится между всеми |
| `terminal/asc_link/asc_link_trans/terminals_bounded/rwqo_ascending` | Definition/Lemma/Theorem | возрастающая под-история хорошо упорядоченной истории |

**Key lemmas (deep):**

- **`cstep_fun`** - Шаг цепи однозначен без аксиом: следующая стадия — наименьшая из допустимых. Место, где классический довод выбирает следующий член подпоследовательности. _(L5, no-choice)_
- **`rwqo_ascending`** - В истории из области с хорошим порядком (отношение транзитивно) есть возрастающая под-история, заданная правилом. Довод: неограниченный запас конечных стадий, прочитанный вдоль цепи наименьших, был бы историей без пары; значит, они ограничены, и дальше цепь наименьших «следующих над» возрастает. На одной classic. _(wqo, classic, role-limit)_

**Uniqueness - score 2 (methods).** Возрастающая подпоследовательность получена правилом над конечными началами, без функции выбора: шаг однозначен без аксиом, цена по компилятору — одна classic (7 из 13 утверждений замкнуты, 6 на classic).
> _Caveat:_ Сам факт и довод известны. Здесь — запись в строе ToS и цена по Print Assumptions.

---

## #2183 - `src/settheory/HigmanRule.v` - score 2 (methods)

**Higman's lemma for histories kept as rules, over an arbitrary well-quasi-ordered alphabet**

- **Topic.** The embedding of words over a relation on letters (lemb); the tail of a word as its proper part; if the letters of a domain are well-quasi-ordered by a transitive relation, the words over this domain are well-quasi-ordered by the embedding (higman_rule), also in the usual form for functions (higman_functions).
- **Role.** Fourth brick of the line "Kruskal's theorem with L5 in place of choice". Complements settheory/HigmanGeneralAlphabet.v (finite alphabets, no axioms): here the alphabet is arbitrary, the price is classic. Used by KruskalTheorem.v.
- **Counts.** Qed 5 / Admitted 0 / axioms 1
- **Imports.** Stdlib: Arith, Lia, List; ToS_Axioms; settheory.MinimalBadRule; settheory.WordFixedOrder; settheory.RuleSubsequence
- **E/R/R.** _Elements:_ буквы алфавита с одним закреплённым порядком; слова — конечные списки букв. _Roles:_ вложение слов: прежнее слово сохранено внутри позднейшего, буква под буквой; хвост слова — его собственная часть; голова — буква, ведущая слово. _Rules:_ если буквы области хорошо упорядочены транзитивным отношением, слова над этой областью хорошо упорядочены вложением. _P4:_ наименьшая плохая история слов и возрастающая под-история голов — правила с однозначным шагом (L5); выбор и L4_witness не участвуют; цена — classic.
- **Classical counterpart.** Higman's lemma (1952) for an arbitrary well-quasi-ordered alphabet; the minimal-bad-sequence proof is due to Nash-Williams (1963).
- **Tags.** set-theory, wqo, higman, L5, classic, kruskal
- **Notes.** Создан 06.12.2026 (аудит слоя foundation, решение автора 100-а). По Print Assumptions из 5 утверждений 3 Closed under the global context (wsub_code, wsub_emb, wsub_dom); на Classical_Prop.classic стоят higman_rule и higman_functions. ToS_Axioms.L4_witness не используется.

**Lemmas (3):**

| name | kind | role |
|---|---|---|
| `lemb` | Inductive | вложение слов над отношением на буквах |
| `wsub/wsub_code/wsub_emb/wsub_dom` | Definition/Lemma | хвост слова как собственная часть |
| `higman_rule/higman_functions` | Theorem/Corollary | лемма Хигмана: для историй-правил и для функций |

**Key lemmas (deep):**

- **`higman_rule`** - Лемма Хигмана над произвольным хорошо упорядоченным алфавитом. Наименьшая плохая история слов: все слова непусты; у истории голов есть возрастающая под-история; хвосты вдоль неё — собственные части, у них есть пара; голова под головой и хвост под хвостом дают пару целых слов. На одной classic. _(higman, wqo, classic, minimal-bad-sequence)_

**Uniqueness - score 2 (methods).** Лемма Хигмана для произвольного хорошо упорядоченного алфавита без выбора: цена по компилятору — одна classic; L4_witness нет.
> _Caveat:_ Лемма и её доказательство через наименьшую плохую последовательность известны; известна и доказуемость без выбора. Для конечных алфавитов лемма в корпусе доказана без аксиом (HigmanGeneralAlphabet.v).

---

## #2184 - `src/settheory/KruskalTheorem.v` - score 3 (methods)

**Kruskal's tree theorem with L5 in place of choice**

- **Topic.** Every history of finite trees has a pair "earlier embeds into later": for histories kept as rules (kruskal_rule) and in the form of settheory/KruskalFull.v (kruskal_full : kruskal_full_statement); every history has an ascending sub-history as a rule (kruskal_ascending_rule, kruskal_ascending_functions); the sub-history as a function (kruskal_monotone_subseq).
- **Role.** Fifth, closing brick of the line "Kruskal's theorem with L5 in place of choice": proves kruskal_full_statement for arbitrary sequences of arbitrary finite trees. Imported by foundation/L5_as_Theorem.v.
- **Counts.** Qed 9 / Admitted 0 / axioms 2
- **Imports.** Stdlib: Arith, Lia, List; ToS_Axioms; settheory.FiniteTreeEmbedding; settheory.KruskalTree; settheory.KruskalFull; settheory.MinimalBadRule; settheory.WordFixedOrder; settheory.TreeEmbedOrder; settheory.RuleSubsequence; settheory.HigmanRule
- **E/R/R.** _Elements:_ конечные деревья FTree; истории деревьев. _Roles:_ вложение — «прежняя структура сохранена в позднейшей»; ребёнок узла — собственная часть; история — правило над конечными началами (роль-предел). _Rules:_ во всякой истории конечных деревьев есть пара «прежнее вложено в позднейшее»; есть и возрастающая под-история. _P4:_ порядок на деревьях закреплён один раз (L5), поэтому шаг наименьшей плохой истории однозначен без аксиом; история держится правилом, функция nat -> FTree не образуется. Цена: classic (L3 — вопрос о всём развёртывании). Под-история, выданная функцией nat -> nat, стоит ещё L4_witness: граница между правилом и функцией-элементом.
- **Classical counterpart.** Kruskal's tree theorem (1960) for finite trees under homeomorphic embedding; the proof by a minimal bad sequence is due to Nash-Williams (1963) and classically uses dependent choice.
- **Tags.** set-theory, wqo, kruskal, L5, classic, L4_witness, role-limit
- **Notes.** Создан 06.12.2026 (аудит слоя foundation, решение автора 100-а). По Print Assumptions из 9 утверждений 4 Closed under the global context (child_code, child_embed, lemb_list_embed, list_embed_lemb); на Classical_Prop.classic стоят kruskal_rule, kruskal_full, kruskal_ascending_rule, kruskal_ascending_functions; kruskal_monotone_subseq — на Classical_Prop.classic и ToS_Axioms.L4_witness. По слову автора (06.12.2026, вопросы 102–107) существующие файлы приведены к доказанному: строка RFullKruskal карты цен (ChoicePriceMap.v) стоит в ярусе classic, L5_as_Theorem.v получил общий случай, шапки KruskalFull.v и WqoProcessDecidable.v уточнены.

**Lemmas (4):**

| name | kind | role |
|---|---|---|
| `child/child_code/child_embed` | Definition/Lemma | ребёнок как собственная часть дерева |
| `lemb_list_embed/list_embed_lemb` | Lemma | вложение списков деревьев есть вложение слов |
| `kruskal_rule/kruskal_full` | Theorem | теорема Крускала: для историй-правил и в записи KruskalFull.v |
| `kruskal_ascending_rule/kruskal_ascending_functions/kruskal_monotone_subseq` | Theorem | возрастающая под-история: правилом (classic) и функцией (classic + L4_witness) |

**Key lemmas (deep):**

- **`kruskal_full`** - kruskal_full_statement (is_wqo tree_embed): во всякой последовательности конечных деревьев есть i < j с вложением f i в f j. По Print Assumptions — одна Classical_Prop.classic. _(kruskal, wqo, classic)_
- **`kruskal_rule`** - То же для историй, заданных правилом. Наименьшая плохая история деревьев: ни один элемент не лист; дети её элементов хорошо упорядочены (parts_rwqo); по лемме Хигмана хорошо упорядочены и списки детей; пара списков даёт пару узлов. На одной classic. _(kruskal, minimal-bad-sequence, classic, L5)_
- **`kruskal_monotone_subseq`** - has_monotone_subseq tree_embed f для всякой f. Под-история существует правилом на одной classic; выдать её функцией nat -> nat значит в каждой позиции превратить «существует» в свидетеля — это L4_witness. Цена: classic + L4_witness. _(L4_witness, rule-vs-function)_

**Uniqueness - score 3 (methods).** Теорема Крускала для произвольных конечных деревьев доказана в корпусе; на месте выбора — один закреплённый порядок (L5), история держится правилом; цена по компилятору: classic для теоремы, classic + L4_witness для под-истории в виде функции.
> _Caveat:_ Теорема и довод известны; известна и доказуемость без выбора; есть внешние механизации. Здесь — доказательство в строе ToS и его цена по Print Assumptions. О новизне не говорится.

---

## #2231 - `src/settheory/WqoOverDecidable.v` - score 3 (new-framing)

**What is free and what has a price over a decidable order**

- **Topic.** Over the numbers a good pair stands no farther than the step f(0)+1. A measure reflecting the order makes any two elements comparable, so the order of pairs has none. Over decidable quasi-orders 'a good pair exists or the sequence is bad' is LPO. The minimal bad sequence of Nash-Williams is built and is unique when a rule answers whether a beginning goes on as a bad sequence; that answer gives WLPO.
- **Role.** Core of Chapter 18.4: separates the rule of the minimal bad sequence from the question it asks at each step.
- **Counts.** Qed 24 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Arith, Lia, Bool, List, Cantor; ToS: foundation.RoleLimitLadder foundation.DeterminacyAscent foundation.WqoProcessDecidable; ToS: combinatorics.ErdosSzekeres cs.CountableSelectionFree
- **E/R/R.** _Elements:_ разрешимый квазипорядок на числах; последовательность; пары мест _Roles:_ хорошая пара — свидетель; «начало продолжается до плохой» — условие на шаге _Rules:_ хорошая пара над числами найдена к известной ступени; наименьшее допустимое продолжение — одно _P4:_ разрешимость порядка решает конечные участки; вопросы обо всей последовательности остаются вопросами обо всех ступенях
- **Classical counterpart.** Well-quasi-orders and the minimal bad sequence — Nash-Williams (1963); constructive pricing by LPO and WLPO.
- **Tags.** wqo, minimal bad sequence, LPO, WLPO, dependent choice
- **Notes.** Создан 15.12.2026 (аудит тома «Математика», Часть XVIII, 351-а). Все объявления Closed under the global context.

**Lemmas (34):**

| name | kind | role |
|---|---|---|
| `descent_ends_by_a_known_step` | Theorem | ★ над ℕ хорошая пара стоит не дальше известной ступени |
| `measured_good_pair_by_a_known_step` | Corollary |  |
| `a_reflecting_measure_makes_all_comparable` | Theorem |  |
| `both_coordinates` | Definition |  |
| `no_measure_reflects_the_order_of_pairs` | Theorem | ★ порядок пар не измерить одной мерой |
| `quasi_order` | Definition |  |
| `grows` | Definition |  |
| `fired_by_mono` | Lemma |  |
| `grows_quasi_order` | Lemma |  |
| `grows_silent` | Lemma |  |
| `good` | Definition |  |
| `bad` | Definition |  |
| `grows_fired` | Lemma |  |
| `every_finite_stretch_is_settled` | Theorem | конечный участок решён |
| `good_or_bad_is_LPO` | Theorem | ★ вопрос о всей последовательности — LPO |
| `wqo_or_a_bad_sequence_gives_LPO` | Theorem | вопрос о порядке стоит не меньше |
| `beginning` | Definition |  |
| `goes_on_bad` | Definition |  |
| `beginning_S` | Lemma |  |
| `length_beginning` | Lemma |  |
| `beginning_value` | Lemma |  |
| `a_next_element_exists` | Lemma |  |
| `least_next` | Definition |  |
| `least_next_ok` | Lemma |  |
| `least_next_least` | Lemma |  |
| `stretch` | Fixpoint |  |
| `minimal_bad` | Definition |  |
| `stretch_is_a_beginning` | Lemma |  |
| `minimal_bad_is_bad` | Lemma |  |
| `minimal_bad_is_least` | Lemma |  |
| `minimal_bad_sequence_from_a_rule` | Theorem | ★ минимально-плохая последовательность по правилу |
| `the_minimal_bad_sequence_is_unique` | Theorem | ★ она одна |
| `the_condition_on_a_step_gives_WLPO` | Theorem | ★ условие на шаге даёт WLPO |
| `what_a_decidable_order_gives_and_what_it_costs` | Theorem | ★ КАПСТОУН |

**Key lemmas (deep):**

- **`good_or_bad_is_LPO`** - По нити g строится разрешимый квазипорядок, у которого хорошая пара есть тогда и только тогда, когда нить срабатывает. _(LPO, wqo)_
- **`minimal_bad_sequence_from_a_rule`** - Правило отвечает на вопрос о начале; дальше — наименьшее число, с которым начало продолжается. Зависимый Выбор не используется. _(Nash-Williams, least choice)_

**Uniqueness - score 3 (new-framing).** В методе Нэша — Уильямса правило отделено от вопроса, который оно задаёт, и цена вопроса измерена снизу.
> _Caveat:_ Сам метод и приём наименьшего элемента известны; верхняя цена вопроса на шаге здесь не установлена.

---

## #2263 - `src/settheory/NashWilliamsStepPriceAndKleeneBrouwer.v` - score 2 (methods)

**Price of the Nash-Williams step condition: equivalent to WLPO on finitely-branching candidate trees (under YesNoChoice), lower bounds LPO, LPO_omega and rung 3 for the unrestricted condition without choice, and two implications linking trees in the Kleene-Brouwer order with bad sequences**

- **Topic.** goes_on_bad_cands and finite-horizon reachability bad_reach; deterministic_step_condition_iff_WLPO and finitely_branching_step_iff_WLPO; decidable quasi-orders col_lex_qo, thresh_fire_qo, col_no_hit_qo with empty_step_gives_LPO, empty_step_gives_LPO_omega, empty_step_gives_rung_3; the Kleene-Brouwer order kb_le, infinite_path_gives_kb_bad and barred_tree_has_no_kb_bad; yes_no_choice_and_LPO_give_every_rung.
- **Role.** For Chapter 18.4: raises the lower bound on the price of the Nash-Williams step condition from WLPO (footnote [^11], H117) to LPO, LPO_omega and rung 3 without choice, and to every rung under YesNoChoice; shows that the restriction to finitely-branching candidate trees costs exactly WLPO under YesNoChoice. The exact price of the unrestricted condition stays open: no upper bound is proved.
- **Counts.** Qed 61 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Arith, Lia, Bool, List, Cantor, Wf_nat; ToS: foundation.RoleLimitLadder; ToS: foundation.QuantifierDepthLadder; ToS: foundation.TowerOfFloors; ToS: combinatorics.ErdosSzekeres; ToS: combinatorics.InfinitePigeonholePrice; ToS: cs.DecidableSelection; ToS: cs.CountableSelectionFree; ToS: cs.CountableDependentChoiceFree; ToS: settheory.WqoOverDecidable
- **E/R/R.** _Elements:_ конечные начала последовательностей чисел; деревья кандидатов cands с конечным списком на шаге; разрешимые квазипорядки на числах (col_lex_qo, thresh_fire_qo, col_no_hit_qo); узлы префиксно-замкнутых деревьев в порядке Клини — Брауэра kb_le. _Roles:_ условие шага метода Нэша — Уильямса: «это начало продолжается плохой последовательностью» (goes_on_bad, goes_on_bad_cands); обход столбцов hit_walk — нить, по которой читается вопрос глубины 3; индуктивный бар Bar_tree — свидетель того, что у дерева нет ветви. _Rules:_ на конечно-ветвящемся дереве кандидатов «продолжается» равносильно «достижимо на каждой глубине» — общая граница Кёнига; три квазипорядка кодируют вопросы глубины 1, 2 и 3 в плохость пустого начала; ветвь дерева даёт плохую последовательность, бар её исключает. _P4:_ плохость конечного начала разрешима; вопрос «продолжается ли оно без конца» — вопрос о всех стадиях. Его цена на конечно-ветвящихся деревьях — WLPO; без ограничения доказаны оценки снизу, точная цена — горизонт.
- **Classical counterpart.** Compactness of finitely branching trees (Konig 1927), the minimal bad sequence method (Nash-Williams 1963) and its reverse-mathematical analysis (Marcone 1996; Simpson, Subsystems of Second Order Arithmetic), and the Kleene-Brouwer ordering of sequence trees are classical. NEW in the corpus: 0-axiom formalization — the step condition restricted to finitely-branching candidate trees is equivalent to WLPO (under YesNoChoice; with no premise for the single-branch tree); for the unrestricted condition the lower bound WLPO of WqoOverDecidable.v is raised to LPO, LPO_omega and rung 3 with no choice premise; a path through a decidable tree gives a bad sequence for the Kleene-Brouwer quasi-order of the tree, and a barred prefix-closed tree has none.
- **Tags.** well-quasi-order, Nash-Williams, bad sequence, Konig, WLPO, LPO, Kleene-Brouwer order, bar induction, Part XVIII, methods
- **Notes.** Создан Carbon (передача «часть-18-второй-проход», заморожена 19.12.2026); принят аудитом 19.12.2026: прочитаны формулировки всех теорем и определения, на которых они стоят, файл пересобран в принятой сборке, все 84 объявлений Closed under the global context, coqchk пройден. При приёмке в шапку дописана область действия теорем (комментарий, код не менялся): равносильность WLPO — для конечно-ветвящихся деревьев кандидатов и при YesNoChoice; для условия шага без ограничения доказаны оценки снизу, точная цена не установлена; о порядке Клини — Брауэра доказаны две импликации. Тексты карточки — в редакции аудита.

**Lemmas (84):**

| name | kind | role |
|---|---|---|
| `prefix_is_bad_b` | Definition | булев предикат отсутствия хорошей пары r (nth i u 0) (nth j u 0) = true внутри конечного префикса u |
| `prefix_is_bad_b_spec` | Lemma | эквивалентность булевой проверки prefix_is_bad_b и попарного условия плохого конечного начала |
| `beginning_nth` | Lemma | извлечение k-го члена бесконечной последовательности из её конечного начала длины n > k |
| `bad_iff_all_beginnings_bad` | Lemma | характеризация плохой бесконечной последовательности через булеву плохость всех её конечных начал |
| `goes_on_bad_cands` | Definition | условие продолжимости префикса u до плохой последовательности с выбором каждого шага n из конечного списка cands n |
| `bad_reach` | Fixpoint | конечная булева проверка продолжимости префикса u на k шагов вперёд вдоль конечных списков кандидатов cands |
| `bad_reach_mono` | Lemma | монотонное убывание булевой достижимости bad_reach с ростом горизонта проверки k |
| `goes_on_bad_cands_reaches_all` | Lemma | выполнение конечной достижимости bad_reach на всех горизонтах k для всякого действительно продолжимого префикса |
| `deterministic_step_condition_iff_WLPO` | Theorem | для дерева с одним кандидатом на шаге cands u = [length u] (единственная ветвь 0, 1, 2, …): разрешимость вопроса «пустое начало продолжается плохой последовательностью» для всех разрешимых квазипорядков равносильна WLPO, без посылок |
| `bad_cands_list_common_bound` | Lemma | лемма общего горизонта Кёнига для конечного списка кандидатов, ни один из которых не продолжается бесконечно |
| `konig_bad_step` | Lemma | шаг компактности Кёнига: если bad_reach держится на всех горизонтах, то хотя бы один кандидат сохраняет это свойство |
| `pick_bad_cand` | Definition | выбор первого кандидата из конечного списка cands, отмеченного оракулом бесконечной продолжимости ok |
| `pick_bad_cand_spec` | Lemma | корректность выбора pick_bad_cand при наличии хотя бы одного допустимого продолжения в списке кандидатов |
| `extend_prefix` | Fixpoint | итеративное достраивание конечного начала u на k шагов с помощью функции выбора pick_bad_cand |
| `extend_prefix_ok` | Lemma | сохранение инварианта бесконечной продолжимости ok на всех шагах extend_prefix |
| `built_bad_seq` | Definition | бесконечная последовательность, склеенная из префикса u и детерминированных шагов extend_prefix |
| `beginning_built_bad_le` | Lemma | совпадение первых n координат построенной последовательности built_bad_seq с префиксом extend_prefix |
| `extend_prefix_is_beginning` | Lemma | представление каждого конечного шага extend_prefix как начала бесконечной последовательности built_bad_seq |
| `ok_iff_goes_on_bad_cands` | Lemma | эквивалентность отсутствия конечного зазора bad_reach и существования бесконечного плохого продолжения в конечно-ветвящемся режиме |
| `code_list_body` | Fixpoint | взаимно-однозначное натуральное кодирование тела списка натуральных чисел степенями двойки |
| `code_nat_list` | Definition | полный натуральный код конечного списка натуральных чисел, обратимый функцией TowerOfFloors.nats_of |
| `read_list_code_body` | Lemma | обратимость кодирования code_list_body функцией декодирования TowerOfFloors.read_list |
| `nats_of_code_nat_list` | Lemma | левая обратимость натурального кода списка: TowerOfFloors.nats_of (code_nat_list u) = u |
| `code_nat_list_inj` | Lemma | инъективность натурального кодирования конечных списков code_nat_list |
| `finitely_branching_step_iff_WLPO` | Theorem | при YesNoChoice: разрешимость условия шага для всех разрешимых квазипорядков, всех деревьев кандидатов с конечным списком на шаге и всех начал равносильна WLPO |
| `StepDecided` | Definition | разрешимость вопроса шага Нэша — Уильямса goes_on_bad r u для всех разрешимых квазипорядков r и всех префиксов u |
| `EmptyStepDecided` | Definition | разрешимость вопроса шага Нэша — Уильямса goes_on_bad r [] для пустого начала по всем разрешимым квазипорядкам r |
| `step_decided_implies_empty` | Lemma | сведение общего условия шага StepDecided к вопросу о пустом начале EmptyStepDecided |
| `col_lex_qo` | Definition | разрешимый квазипорядок на парах Кантора (номер свидетеля c, шаг t), кодирующий существование срабатывания булевой нити g |
| `col_lex_is_quasi_order` | Lemma | рефлексивность и транзитивность разрешимого отношения col_lex_qo |
| `col_lex_no_bad_when_silent` | Lemma | невозможность плохой последовательности в col_lex_qo при тождественном молчании булевой нити g |
| `cantor_to_nat_inj` | Lemma | инъективность канторова спаривания cantor_to_nat на парах натуральных чисел |
| `col_lex_goes_on_bad_iff_fires` | Lemma | для порядка col_lex_qo g пустое начало продолжается плохой последовательностью тогда и только тогда, когда g где-то срабатывает |
| `empty_step_gives_LPO` | Theorem | из разрешимости вопроса о пустом начале (EmptyStepDecided) следует LPO, без YesNoChoice |
| `step_condition_gives_LPO` | Corollary | из разрешимости условия шага (StepDecided) следует LPO |
| `fired_window` | Definition | булева проверка срабатывания нити g хотя бы в одной точке конечного окна [a, a + len] |
| `fired_window_spec` | Lemma | спецификация булевой проверки окна fired_window через существование свидетеля k в отрезке [a, a + len] |
| `fired_window_mono` | Lemma | монотонность срабатывания окна fired_window при сужении начала и расширении правого края |
| `thresh_fire_qo` | Definition | разрешимый квазипорядок пороговых окон, связывающий плохие последовательности с полным молчанием хвоста нити начиная с некоторого T |
| `thresh_fire_is_quasi_order` | Lemma | рефлексивность и транзитивность разрешимого порогового отношения thresh_fire_qo |
| `thresh_fire_bad_gives_silence` | Lemma | извлечение порога полного хвостового молчания булевой нити из любой плохой последовательности для thresh_fire_qo |
| `thresh_fire_silence_gives_bad` | Lemma | построение канонической плохой последовательности для thresh_fire_qo по порогу хвостового молчания T |
| `empty_step_decides_stream_tail` | Theorem | разрешение Sigma^0_2-альтернативы «хвост молчит с некоторого T или срабатывает сколь угодно поздно» из EmptyStepDecided без выбора |
| `empty_step_gives_rung_2` | Theorem | из EmptyStepDecided следует рунг глубины 2 (rung 2), без YesNoChoice |
| `empty_step_gives_LPO_omega` | Theorem | вывод каскадного принципа всеведения LPO_omega из EmptyStepDecided без YesNoChoice |
| `step_condition_gives_LPO_omega` | Corollary | вывод каскадного принципа LPO_omega из разрешимости вопроса шага Нэша — Уильямса StepDecided |
| `hit_walk` | Fixpoint | детерминированный обход пар (столбец y, кандидат z), продвигающий столбец y при каждом подтверждённом попадании hit y z = true |
| `hit_fires` | Definition | булева нить моментов продвижения столбца y в детерминированном обходе hit_walk |
| `hit_step_yes` | Lemma | шаг перехода hit_walk к следующему столбцу (S y, 0) при попадании hit y z = true |
| `hit_step_no` | Lemma | шаг увеличения кандидата (y, S z) в том же столбце при промахе hit y z = false |
| `hit_failed_below` | Lemma | инвариант обхода hit_walk: все кандидаты z0 < z в текущем столбце y дали промах false |
| `hit_advances_on_firing` | Lemma | монотонная оценка достигнутого столбца fst (hit_walk t) снизу числом срабатываний вдоль возрастающего списка моментов |
| `infinitely_many_hits_give_all_y` | Lemma | извлечение свидетеля z в каждом столбце y из бесконечного числа срабатываний нити hit_fires |
| `hit_wait_reaches_least` | Lemma | достижение обходом hit_walk наименьшего свидетеля в текущем столбце за конечное число шагов |
| `all_y_give_infinitely_many_hits` | Lemma | обратная лемма: если в каждом столбце y есть попадание, то нить hit_fires срабатывает сколь угодно поздно |
| `no_hit_between` | Definition | булева проверка отсутствия срабатывания нити hit_fires_y на полуинтервале [a, b) |
| `no_hit_between_spec` | Lemma | спецификация булевой проверки отсутствия попаданий no_hit_between на полуинтервале [a, b) |
| `no_hit_between_trans` | Lemma | аддитивная склейка отсутствия срабатываний no_hit_between на смежных полуинтервалах [a, b) и [b, c) |
| `col_no_hit_qo` | Definition | разрешимый квазипорядок для Sigma^0_3-формулы (exists x, forall y, exists z), кодирующий бесконечность попаданий во всех столбцах одного x |
| `col_no_hit_is_quasi_order` | Lemma | рефлексивность и транзитивность разрешимого квазипорядка col_no_hit_qo |
| `finite_columns_inf_or_uniform_stop` | Lemma | из EmptyStepDecided: среди первых K столбцов либо один срабатывает сколь угодно поздно, либо все молчат начиная с общего порога |
| `empty_step_gives_rung_3` | Theorem | вывод рунга глубины 3 (rung 3) из разрешимости пустого шага EmptyStepDecided без YesNoChoice |
| `step_condition_gives_rung_3` | Corollary | вывод рунга глубины 3 из разрешимости вопроса шага Нэша — Уильямса StepDecided без дополнительных посылок |
| `kb_le` | Fixpoint | разрешимый линейный порядок Клини — Брауэра на конечных последовательностях натуральных чисел (продолжение строго меньше префикса) |
| `kb_le_refl` | Lemma | рефлексивность булева порядка Клини — Брауэра kb_le |
| `kb_le_antisym` | Lemma | антисимметричность булева порядка Клини — Брауэра kb_le на списках натуральных чисел |
| `kb_le_total` | Lemma | линейность (тотальность) булева порядка Клини — Брауэра kb_le |
| `kb_le_trans` | Lemma | транзитивность булева порядка Клини — Брауэра kb_le |
| `kb_le_app_same_prefix` | Lemma | инвариантность сравнения Клини — Брауэра kb_le относительно дописывания общего левого префикса |
| `kb_strict_descend_on_proper_ext` | Lemma | строгое убывание в порядке Клини — Брауэра при непустом продолжении конечного узла дерева |
| `kb_valid_node` | Definition | принадлежность непустого узла префиксно-замкнутому булеву дереву T |
| `kb_tree_qo` | Definition | разрешимый квазипорядок Клини — Брауэра на дереве T, отождествляющий узлы вне T в один поглощающий класс |
| `kb_tree_is_quasi_order` | Lemma | рефлексивность и транзитивность разрешимого квазипорядка дерева Клини — Брауэра kb_tree_qo |
| `beginning_proper_extension` | Lemma | представление более длинного начала бесконечной ветви через непустое продолжение более короткого начала |
| `infinite_path_gives_kb_bad` | Theorem | бесконечная ветвь дерева T даёт плохую последовательность для kb_tree_qo T |
| `is_prefix_closed_tree` | Definition | условие префиксной замкнутости булева дерева конечных последовательностей натуральных чисел |
| `prefix_closed_app` | Lemma | сохранение принадлежности дереву при отбрасывании правого суффикса в префиксно-замкнутом дереве |
| `Bar_tree` | Inductive | индуктивный бар на дереве: узел лежит вне T, либо бар стоит на всех его одношаговых продолжениях |
| `cone_kb_lt` | Definition | строгий порядок Клини — Брауэра внутри конуса продолжений заданного узла дерева T |
| `bar_tree_cone_acc` | Lemma | индуктивное доказательство фундированности Acc конуса продолжений Клини — Брауэра вдоль бара Bar_tree |
| `barred_tree_has_no_kb_bad` | Theorem | у префиксно-замкнутого дерева с индуктивным баром Bar_tree T [] нет плохой последовательности для kb_tree_qo T |
| `yes_no_choice_and_LPO_give_every_rung` | Theorem | из YesNoChoice и LPO следует rung d при каждом d |
| `step_decided_with_choice_gives_every_rung` | Corollary | из YesNoChoice и EmptyStepDecided следует rung d при каждом d |
| `nash_williams_step_calibration_capstone` | Theorem | свод: дерево с одним кандидатом ↔ WLPO; конечно-ветвящиеся деревья ↔ WLPO при YesNoChoice; вопрос о пустом начале без ограничения → LPO, LPO_omega, rung 3; две импликации о порядке Клини — Брауэра; YesNoChoice и LPO → все рунги |

**Key lemmas (deep):**

- **`finitely_branching_step_iff_WLPO`** - При YesNoChoice: «для всякого разрешимого квазипорядка r, всякого дерева кандидатов cands с конечным списком на шаге и всякого начала u решено, продолжается ли u плохой последовательностью по кандидатам» равносильно WLPO. Вверх: продолжимость равна достижимости bad_reach на каждой глубине; вниз: частный случай одной ветви. _(WLPO, Konig)_
- **`deterministic_step_condition_iff_WLPO`** - Без посылок: для дерева cands u = [length u], у которого одна ветвь 0, 1, 2, …, разрешимость вопроса о пустом начале для всех разрешимых квазипорядков равносильна WLPO. _(WLPO)_
- **`empty_step_gives_LPO`** - Из разрешимости вопроса «пустое начало продолжается плохой последовательностью» для всех разрешимых квазипорядков следует LPO. Порядок col_lex_qo g: плохая последовательность есть тогда и только тогда, когда g срабатывает. _(LPO, lower bound)_
- **`empty_step_gives_LPO_omega`** - Из того же следует LPO_omega (и rung 2) — без YesNoChoice. Порядок thresh_fire_qo c: плохая последовательность есть тогда и только тогда, когда нить c молчит начиная с некоторого места. _(LPO_omega, lower bound)_
- **`empty_step_gives_rung_3`** - Из того же следует rung 3 — без YesNoChoice. Вопрос глубины 3 читается по обходу столбцов hit_walk и порядку col_no_hit_qo. _(rung 3, lower bound)_
- **`barred_tree_has_no_kb_bad`** - Для префиксно-замкнутого разрешимого дерева T с индуктивным баром в корне нет плохой последовательности для квазипорядка kb_tree_qo T. В другую сторону (infinite_path_gives_kb_bad) ветвь дерева даёт плохую последовательность. _(Kleene-Brouwer, bar)_

**Uniqueness - score 2 (methods).** Новое в корпусе: без аксиом оценка снизу цены условия шага метода Нэша — Уильямса поднята с WLPO до LPO, LPO_omega и рунга 3 — без посылки выбора, а при YesNoChoice до каждого рунга; на конечно-ветвящихся деревьях кандидатов цена условия шага — в точности WLPO (при YesNoChoice; для дерева с одной ветвью без посылок); ветвь разрешимого дерева даёт плохую последовательность для его порядка Клини — Брауэра, а дерево с баром её не имеет.
> _Caveat:_ Содержание классическое: компактность Кёнига, метод минимальной плохой последовательности (Нэш — Уильямс, 1963), порядок Клини — Брауэра. Точная цена условия шага без ограничения на ветвление не установлена: доказаны только оценки снизу, оценки сверху в файле нет. Равносильность WLPO — для ограничения на деревья кандидатов с конечным списком на шаге, и для всех таких деревьев она требует посылки YesNoChoice; теорема без посылок говорит об одном дереве, единственная ветвь которого — 0, 1, 2, …. «Выше WLPO» значит «влечёт LPO»: что LPO не следует из WLPO, известно из моделей и здесь не доказывается. О порядке Клини — Брауэра доказаны две импликации; обратные (нет плохой последовательности → бар) не доказаны.

---

## #2264 - `src/settheory/ConstructiveHigmanAndBoundedKruskal.v` - score 2 (methods)

**Higman's lemma over any decidable alphabet with a bar for good pairs (finite or infinite), a boolean decision procedure for tree embedding, and Kruskal's tree theorem for every fixed bound on the depth - all with 0 axioms**

- **Topic.** Almost-full predicates AF and AF_b with af_iff_bar_good and afb_iff_bar_good; intersection and product af_inter_bool, bar_good_inter_dec, bar_good_prod_dec, wqo_prod_dec; Higman's lemma afb_higman / bar_good_higman_dec / higman_decidable_wqo with instances higman_nat_le_words_0ax, higman_ntuple_words_0ax, higman_nested_words_0ax; the boolean test tree_embed_b (tree_embed_b_spec, tree_embed_dec); bounded-depth Kruskal bar_good_kruskal_bounded_depth / kruskal_bounded_depth_wqo.
- **Role.** For Chapter 18.4: proves the item "bounded depth by Higman" that the header of KruskalFull.v listed as not proved, for every depth bound D and with 0 axioms; removes the finite-alphabet restriction of HigmanGeneralAlphabet.v for decidable relations with a bar. The theorem with no bound on the depth stays kruskal_full of KruskalTheorem.v, at the price classic.
- **Counts.** Qed 52 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Arith, Lia, Bool, List, PeanoNat; ToS: settheory.FiniteTreeEmbedding; ToS: settheory.KruskalTree; ToS: settheory.HigmanLemma; ToS: settheory.DicksonGeneral; ToS: settheory.HigmanGeneralAlphabet
- **E/R/R.** _Elements:_ носители с разрешимым отношением; конечные слова над алфавитами (nat, ≤), кортежей и слов; конечные упорядоченные деревья FTree и их усечения clamp_depth D. _Roles:_ почти-полнота AF / AF_b — индуктивный свидетель того, что всякая последовательность имеет хорошую пару; split_at_ra — разрез слова на первой букве, большей данной; tree_embed_b — булева проверка вложения деревьев. _Rules:_ AF R равносильно Bar (Good R) []; почти-полнота сохраняется при пересечении с булевым почти-полным отношением, при произведении и при переходе к словам; теорема Крускала при границе глубины D получается индукцией по D из леммы Хигмана на списках потомков. _P4:_ свидетель — индуктивное дерево, по которому хорошая пара находится на конечном шаге; завершённая бесконечная последовательность в доказательстве не участвует. Без границы на глубину тот же ход не проходит: полная теорема стоит на classic.
- **Classical counterpart.** Higman's lemma (Higman 1952) and its constructive proofs (Murthy and Russell 1990; Richman and Stolzenberg 1993; Coquand and Fridlender 1993; Veldman 2004), almost-full relations (Vytiniotis, Coquand and Wahlstedt 2012), and Kruskal's tree theorem (Kruskal 1960) are classical; a constructive mechanized proof of the full Kruskal theorem in Coq by almost-full relations is known (Larchey-Wendling, Coq-Kruskal). NEW in the corpus: 0-axiom formalization — AF R is equivalent to Bar (Good R) [] of HigmanGeneralAlphabet.v; Higman's lemma is carried from finite alphabets to every decidable relation with a bar; tree_embed of FiniteTreeEmbedding.v gets a boolean decision procedure; Kruskal's theorem is proved for trees of depth at most D, for every D.
- **Tags.** Higman lemma, Kruskal tree theorem, almost-full relation, bar induction, well-quasi-order, tree embedding, Part XVIII, methods
- **Notes.** Создан Carbon (передача «часть-18-второй-проход», заморожена 19.12.2026); принят аудитом 19.12.2026: прочитаны формулировки всех теорем и определения, на которых они стоят, файл пересобран в принятой сборке, все 60 объявлений Closed under the global context, coqchk пройден. При приёмке в шапку дописана область действия теорем (комментарий, код не менялся): лемма Хигмана — для отношений с решающей процедурой; деревья упорядоченные; теорема Крускала — при каждой заданной границе глубины, без границы она стоит на classic (KruskalTheorem.v). Тексты карточки — в редакции аудита.

**Lemmas (60):**

| name | kind | role |
|---|---|---|
| `AF` | Inductive | индуктивный предикат почти полного отношения (Витиниотис — Кокан — Вальстедт) со сдвигом R x y \/ R a x |
| `af_mono` | Lemma | ковариантная монотонность индуктивного предиката AF при расширении бинарного отношения |
| `af_pullback` | Lemma | перенос свойства AF вдоль любого отображения f прообразом отношения R (f x) (f y) |
| `bar_good_to_af_aux` | Lemma | перевод бара Bar (Good R) xs в почти-полноту сдвинутого отношения |
| `af_to_bar_good_aux` | Lemma | обратный индуктивный перевод свойства AF в бар хороших префиксов Bar (Good S) u |
| `af_iff_bar_good` | Theorem | эквивалентность индуктивной почти-полноты AF R и бар-индуктивной вполне-квазиупорядоченности Bar (Good R) [] |
| `af_partition_bool` | Lemma | лемма булева разбиения для AF при наличии разрешимого индикатора подмножества |
| `AF_b` | Inductive | конструктивное индуктивное представление почти-полных булевых отношений q : A -> A -> bool |
| `afb_mono` | Lemma | монотонность булева предиката почти-полноты AF_b относительно поточечной импликации булевых отношений |
| `af_to_afb_gen` | Lemma | перевод пропозициональной почти-полноты AF в булеву форму AF_b для всякого булева отношения |
| `afb_to_af` | Lemma | вложение булевой почти-полноты AF_b в пропозициональную форму AF |
| `afb_iff_bar_good` | Theorem | булева почти-полнота AF_b q равносильна Bar (Good (fun x y => q x y = true)) [] |
| `afb_partition_bool` | Lemma | вспомогательная лемма булева разбиения носителя для пересечения булевых отношений AF_b |
| `af_inter_bool` | Theorem | пересечение почти полного отношения P с булевым почти полным q почти полно; транзитивность не нужна |
| `afb_inter` | Corollary | следствие о почти-полноте пересечения двух разрешимых почти-полных отношений |
| `afb_pullback` | Corollary | перенос булевой почти-полноты AF_b вдоль произвольного отображения f : A -> B |
| `bar_good_inter_dec` | Theorem | пересечение отношения P с баром и разрешимого отношения Q с баром имеет бар |
| `prod_rel` | Definition | покоординатное произведение двух бинарных отношений на декартовом произведении A * B |
| `bar_good_prod_dec` | Theorem | произведение отношения RA с баром на разрешимое отношение RB с баром имеет бар, без аксиом |
| `wqo_prod_dec` | Corollary | то же в форме последовательностей: is_wqo (prod_rel RA RB), когда RB разрешимо |
| `list_le_b` | Fixpoint | вычислимая булева процедура проверки подсловного гомеоморфного вложения списков над булевым отношением q |
| `list_le_b_spec` | Lemma | полная эквивалентность булева решателя list_le_b q и индуктивного вложения слов list_le из HigmanGeneralAlphabet.v |
| `list_le_app_compat` | Lemma | монотонность подсловного вложения list_le относительно конкатенации префиксов и суффиксов |
| `list_le_skip_prefix` | Lemma | вложение суффикса xs в конкатенацию pref ++ ys при наличии вложения xs в ys |
| `list_le_full_by_length` | Lemma | тривиальное вложение более короткого слова в более длинное над тотально-истинным отношением |
| `afb_nat_leb` | Lemma | конструктивная булева почти-полнота AF_b стандартного порядка Nat.leb на натуральных числах |
| `split_at_ra` | Fixpoint | конструктивное разрезание слова в первой позиции x, удовлетворяющей q a x = true |
| `split_at_ra_none` | Lemma | спецификация случая split_at_ra = None: ни одна буква слова не мажорирует букву a по отношению q |
| `split_at_ra_some` | Lemma | спецификация случая split_at_ra = Some (pref, x, suff): точное разложение слова в первой мажорирующей позиции x |
| `list_le_ra_without_a` | Lemma | ключевая лемма сдвига Коканда — Фридлунд для слов: разбор вложения или сдвига по результату split_at_ra |
| `afb_higman` | Theorem | лемма Хигмана в форме AF_b: если булево отношение r почти полно, то почти полно и вложение слов list_le_b r |
| `bar_good_higman_dec` | Theorem | конструктивная лемма Хигмана в бар-форме Bar (Good (list_le R)) [] для любого разрешимого отношения R с Bar (Good R) [] |
| `higman_decidable_wqo` | Theorem | лемма Хигмана в форме последовательностей: is_wqo (list_le R) для всякого разрешимого R с Bar (Good R) [], без аксиом |
| `bar_good_nat_le_0ax` | Lemma | бар-индуктивная вполне-квазиупорядоченность Bar (Good le) [] натурального ряда со стандартным порядком за 0 аксиом |
| `bar_good_higman_nat_le` | Corollary | бар-форма леммы Хигмана Bar (Good (list_le le)) [] для слов над бесконечным алфавитом натуральных чисел |
| `higman_nat_le_words_0ax` | Corollary | лемма Хигмана is_wqo (list_le le) для конечных слов над бесконечным алфавитом (nat, <=) за 0 аксиом |
| `ntuple_le_b` | Fixpoint | булева проверка покоординатного порядка Диксона на кортежах ntuple d фиксированной размерности d |
| `ntuple_le_b_spec` | Lemma | эквивалентность булевой проверки ntuple_le_b и покоординатного порядка ntuple_le из DicksonGeneral.v |
| `ntuple_le_dec` | Lemma | разрешимость покоординатного порядка Диксона ntuple_le d для любой размерности d |
| `bar_good_higman_ntuple` | Corollary | бар-форма леммы Хигмана для слов из d-мерных кортежей натуральных чисел |
| `higman_ntuple_words_0ax` | Corollary | вполне-квазиупорядоченность слов над бесконечным алфавитом кортежей (ntuple d, ntuple_le d) за 0 аксиом |
| `list_le_dec` | Lemma | наследование разрешимости подсловного вложения list_le R от разрешимости базового отношения R |
| `bar_good_higman_nested_words` | Corollary | бар-форма леммы Хигмана для списков слов над (nat, ≤) |
| `higman_nested_words_0ax` | Corollary | списки слов над (nat, ≤) вполне квазиупорядочены: is_wqo (list_le (list_le Nat.le)), без аксиом |
| `FTree_ind_strong` | Lemma | принцип сильной структурной индукции по списку поддеревьев для конечных корневых деревьев FTree |
| `tree_embed_b` | Fixpoint | тотальная вычислимая булева функция проверки гомеоморфного вложения конечных корневых деревьев FTree |
| `list_embed_iff_list_le` | Lemma | совпадение гомеоморфного вложения лесов list_embed из FiniteTreeEmbedding.v и подсловного вложения list_le tree_embed |
| `match_list_eq_list_le_b` | Lemma | эквивалентность локальной списочной свёртки внутри tree_embed_b и булева решателя list_le_b tree_embed_b |
| `any_child_existsb` | Lemma | эквивалентность локального обхода поддеревьев внутри tree_embed_b и стандартного булева квантора existsb |
| `tree_embed_b_spec` | Theorem | булева проверка верна: tree_embed_b t s = true равносильно tree_embed t s |
| `tree_embed_dec` | Corollary | конструктивная разрешимость {tree_embed t s} + {~ tree_embed t s} гомеоморфного вложения конечных деревьев за 0 аксиом |
| `clamp_depth` | Fixpoint | усечение корневого дерева FTree до заданной максимальной высоты D с заменой более глубоких узлов на FLeaf |
| `fold_left_max_depth_le` | Lemma | верхняя оценка свёртки максимума глубин списка поддеревьев заданным порогом D |
| `clamp_depth_id` | Lemma | неподвижность всякого дерева t высоты tree_depth t <= D под действием усечения clamp_depth D |
| `list_le_clamped_gives_list_embed` | Lemma | перевод подсловного вложения усечённых поддеревьев в гомеоморфное вложение лесов list_embed |
| `afb_kruskal_clamped` | Lemma | индуктивное по высоте D доказательство булевой почти-полноты AF_b вложения деревьев на образах clamp_depth D через afb_higman |
| `bar_good_kruskal_bounded_depth` | Theorem | бар-форма теоремы Крускала ограниченной глубины D для всех конечных высот D за 0 аксиом |
| `kruskal_clamped_wqo` | Theorem | секвенциальная вполне-квазиупорядоченность гомеоморфного вложения на деревьях, усечённых до высоты D |
| `kruskal_bounded_depth_wqo` | Theorem | теорема Крускала при границе глубины: у всякой последовательности деревьев глубины не больше D есть пара i < j с вложением f i в f j, без аксиом |
| `constructive_higman_and_bounded_kruskal_capstone` | Theorem | свод: AF ↔ Bar (Good R) []; произведение; лемма Хигмана над разрешимым отношением с баром; слова над (nat, ≤); разрешимость вложения деревьев; теорема Крускала при каждой границе глубины D |

**Key lemmas (deep):**

- **`af_iff_bar_good`** - Для всякого отношения R: индуктивная почти-полнота AF R равносильна Bar (Good R) [] — бару для списков с хорошей парой. Связывает запись Витиниотиса — Кокана — Вальстедта с записью HigmanGeneralAlphabet.v. _(almost-full, bar)_
- **`af_inter_bool`** - Если P почти полно, а булево q почти полно, то почти полно их пересечение. Транзитивность не требуется. Отсюда произведение (bar_good_prod_dec). _(intersection)_
- **`higman_decidable_wqo`** - Для всякого типа A и разрешимого R с Bar (Good R) [] слова над A вполне квазиупорядочены вложением list_le R. Алфавит может быть бесконечным: (nat, ≤), кортежи, слова. Доказательство — индукцией по свидетелю почти-полноты, без минимальной плохой последовательности. _(Higman)_
- **`tree_embed_b_spec`** - Булева функция tree_embed_b решает вложение конечных упорядоченных деревьев: tree_embed_b t s = true равносильно tree_embed t s. _(decidability)_
- **`kruskal_bounded_depth_wqo`** - Для всякого D и всякой последовательности деревьев глубины не больше D есть i < j, при которых f i вкладывается в f j. Число потомков вершины не ограничено. Индукция по D: вложение списков потомков — лемма Хигмана над деревьями меньшей глубины. _(Kruskal, bounded depth)_
- **`bar_good_kruskal_bounded_depth`** - Та же теорема в бар-форме: Bar (Good ...) [] для вложения деревьев, усечённых до глубины D функцией clamp_depth D. _(Kruskal, bar)_

**Uniqueness - score 2 (methods).** Новое в корпусе: без аксиом доказана теорема Крускала для деревьев глубины не больше D при каждом D — пункт, который шапка KruskalFull.v называла недоказанным; лемма Хигмана перенесена с конечных алфавитов на всякое разрешимое отношение с баром, в том числе на бесконечные алфавиты; у вложения деревьев есть булева проверка.
> _Caveat:_ Содержание классическое и механизировано раньше: конструктивные доказательства леммы Хигмана (Мёрти — Рассел; Ричман — Стольценберг; Кокан — Фридлендер), почти полные отношения (Витиниотис — Кокан — Вальстедт, 2012), конструктивное доказательство полной теоремы Крускала в Coq (Ларше-Вендлинг). Лемма Хигмана здесь — для отношений с решающей процедурой ({R x y} + {~ R x y}); общая интуиционистская теорема о пересечении двух произвольных почти полных отношений не доказана — одно из них булево. Деревья — конечные упорядоченные (потомки образуют список), вложение — tree_embed из FiniteTreeEmbedding.v. Теорема Крускала доказана при каждой заданной границе глубины D; без границы на глубину теорема в корпусе — kruskal_full (KruskalTheorem.v) ценой classic, и конструктивного доказательства полной теоремы здесь нет.

