# Database - cluster `nonstandard`

_Generated from `nonstandard.json` by `generate.ps1` - do not edit by hand; edit the JSON._

**26 files / 581 Qed.** Score distribution: s5=0 / s4=3 / s3=16 / s2=7 / s1=0 / s0=0

---

## #1895 - `src/nonstandard/BoundaryIsInvertibility.v` - score 3 (new-framing)

**two atlases = one invertibility: matrix unit (det±1) ⟺ germ unit (eventually-nonzero), the Element side of the boundary**

- **Topic.** Closes the bridge between the reduction-atlas Element side (unimodular det±1, H73–H78) and the germ-ring units of A1 (UnitZeroDivisorBoundary): proves an integer 2×2 matrix is invertible ⟺ det=±1 (explicit adjugate inverse), and a constant germ gconst q (q≠0) is a germ-ring unit (inverse gconst(1/q)) — Element = units on both arenas.
- **Role.** nonstandard-analysis 'generating structure of the boundary' file, direction A2. Self-contained (ZArith/QArith/Lqa); cites A1 (UnitZeroDivisorBoundary), the reduction atlas (H73–78), and the Part-XVIII zero-divisor synthesis. Consolidation/bridge file.
- **Counts.** Qed 13 / Admitted 0 / axioms 0
- **Imports.** Stdlib: ZArith QArith Arith Lia Lqa
- **E/R/R.** _Elements:_ Mat2/det2/mul2/invertible2 (над ℤ); germ gconst/g_unit (над ℚ); анкеры fib_gen (det1), scale2 (det2). _Roles:_ det±1 = роль-единица-матрицы; обратимость = Element-маркер на ОБЕИХ сторонах; не-единица = role-limit-маркер (делитель нуля). _Rules:_ invertible2 M ⟺ det2 M=±1 (явный обратный adj/−adj); gconst q единица ⟺ q≠0; обе стороны Element = единицы кольца. _P4:_ конструктивно: det мультипликативна (ring); обратный матрицы выписан явно (adj при det=1, −adj при det=−1); germ-обратный явен (gconst(1/q)) ⟹ 0 аксиом, никакого classic. Граница = обратимость, на обеих сторонах. ★ Элемент-как-система: целочисл. матрица = 4 числа (Elements) / линейное преобразование (Roles) / обратима над ℤ ⟺ det=±1 (Rules).
- **Classical counterpart.** GL₂(ℤ) units ⟺ det=±1 (a matrix over a commutative ring is invertible iff its determinant is a unit), the adjugate formula M·adj(M)=det·I, and the units of a germ/Fréchet ring being the eventually-nonzero elements are all classical commutative-algebra facts. NEW is only the ToS re-packaging: identifying the Element side of the reduction atlas (det±1 unimodular core) and the germ-ring units (eventually-nonzero) as ONE notion — invertibility — so 'two atlases of the project' become two poles of one boundary.
- **Tags.** nonstandard, germ-ring, unit-zero-divisor, gl2-z, det-pm1, reduction-atlas, invertibility, boundary, vein-A
- **Notes.** STATUS header says '13 Qed' but actual Qed. count is 7 (drift). cluster derived from path src/nonstandard/ → 'nonstandard'. A2 direction file in the 'generating structure of the boundary' arc. 0 own axioms (fully constructive, no classic).

**Lemmas (27):**

| name | kind | role |
|---|---|---|
| `Mat2` | Record | целочисленная 2×2 матрица {m11 m12 m21 m22} |
| `det2` | Definition | детерминант m11·m22−m12·m21 |
| `mul2` | Definition | произведение матриц |
| `id2` | Definition | единичная матрица |
| `adj` | Definition | адъюгат (для det=1 обратной) |
| `negadj` | Definition | −адъюгат (для det=−1 обратной) |
| `invertible2` | Definition | обратимость над ℤ: exists N, M·N=N·M=I |
| `det_mult` | Lemma | det мультипликативна (ring) — ядро направления (⟹) |
| `mul2_M_adj` | Lemma | M·adj(M)=det·I |
| `mul2_adj_M` | Lemma | adj(M)·M=det·I |
| `mul2_M_negadj` | Lemma | M·negadj(M)=−det·I |
| `mul2_negadj_M` | Lemma | negadj(M)·M=−det·I |
| `Z_mul_one` | Lemma | целочисл. единицы: a·b=1 ⟹ a=±1 (через \|a\|·\|b\|=1, Nat.mul_eq_1) |
| `invertible_det_pm1` | Lemma | (⟹) обратима ⟹ det=±1 (det·det⁻¹=1 в ℤ) |
| `det_pm1_invertible` | Lemma | (⟸) det=±1 ⟹ обратима (явный обратный adj/−adj) |
| `det_pm1_iff_invertible` | Lemma | ★ ЕДИНИЦА целочисл. матрицы ⟺ det±1 |
| `fib_gen` | Definition | унимодулярный анкер (1 1;0 1), det 1 |
| `scale2` | Definition | анкер-масштаб (2 0;0 1), det 2 |
| `fib_gen_invertible` | Lemma | fib-генератор обратим (det 1) |
| `scale2_not_invertible` | Lemma | ★ масштаб det-2 НЕОБРАТИМ (не-единица) |
| `GProc` | Definition | germ-процесс nat→Q |
| `geq` | Definition | germ-равенство: в-конце совпадают |
| `gmul` | Definition | поточечное умножение germ'ов |
| `gconst` | Definition | константный germ |
| `g_unit` | Definition | germ-единица: exists y, gmul x y =germ= 1 |
| `gconst_unit` | Lemma | ★ мост к A1: gconst q (q≠0) — единица germ-кольца (обратный gconst(1/q)) |
| `two_atlases_one_invertibility` | Theorem | ★ капстоун: матрица обратима⟺det±1 ∧ fib обратим ∧ scale2 нет ∧ germ-единица — одна обратимость |

**Key lemmas (deep):**

- **`det_pm1_iff_invertible`** - Главный мост: целочисленная 2×2 матрица обратима ⟺ det=±1. (⟹) det мультипликативна (det_mult, ring) ⟹ det·det⁻¹=1 в ℤ ⟹ det=±1 (Z_mul_one через Nat.mul_eq_1). (⟸) явный целочисленный обратный — adj при det=1, −adj при det=−1 (адъюгат-тождества). Это classic-факт о GL₂(ℤ), здесь переказанный как «Element-сторона редукционного атласа = единицы SL₂(ℤ)±». Анкеры: fib-генератор обратим, scale2 (det 2) нет. _(gl2-z, det-pm1, unimodular, atlas, constructive)_
- **`gconst_unit`** - Мост к A1 (UnitZeroDivisorBoundary): константный germ gconst q при q≠0 есть ЕДИНИЦА germ-кольца с явным обратным gconst(1/q) (Qmult_inv_r от индекса 0). Это ставит обе арены — целочисленные матрицы det±1 И germ-процессы в-конце-ненулевые — под ОДНО понятие обратимости. role-limit = не-единицы (делители нуля, цитата к A1/синтезу XVIII). Содержательно тривиально, ценность — унификация двух «атласов» проекта. _(germ-ring, unit, bridge-A1, invertibility)_

**Uniqueness - score 3 (new-framing).** Element-сторона редукционного атласа (унимодулярный det±1) и единицы germ-кольца A1 (в-конце-ненулевые) сведены к ОДНОМУ понятию — обратимости: целочисл. матрица обратима ⟺ det=±1 (явный adj/−adj-обратный), константный germ единица ⟺ q≠0; «два атласа проекта = одна обратимость».
> _Caveat:_ Всё классично: GL₂(ℤ) единицы ⟺ det=±1, адъюгат-формула M·adj(M)=det·I, единицы germ/Фреше-кольца = в-конце-ненулевые. Ново лишь E/R/R-переказ + сведение двух атласов в одну ось. Связь со ВСЕМИ 5 движками атласа (H78) — ЦИТАТА; здесь unit-ядро + germ-мост. role-limit=делители — цитата к A1. Header заявляет 13 Qed — фактически 7.

---

## #1896 - `src/nonstandard/DerivativeViaInfinitesimal.v` - score 3 (new-framing)

**derivative as the shadow of a difference quotient: Berkeley's objection does not arise (δ is nonzero at every step), polynomial f' stays Element (0 axioms)**

- **Topic.** Defines the derivative over processes as f'(x)=st((f(x+δ)−f(x))/δ) with δ=1/(n+1): proves exact difference-quotient identities (x²→2x+δ, x³→3x²+3xδ+δ², x→1, c→0) where δ≠0 makes division legal, then takes the shadow (st via δ→0 Archimedes) to get f'(x²)=2x, f'(x³)=3x², f'(x)=1, f'(c)=0 — with the limit rational, so polynomial differentiation stays inside the finitization boundary.
- **Role.** nonstandard-analysis file, climax of Part-XVIII Batch A. Self-contained (QArith/Lqa); replicates δ from GermInfinitesimal and converges from StandardPart (cited), uses QArith Archimedean. Application/capstone of the infinitesimal arc; the derivative along every infinitesimal and of every polynomial: DerivativeEveryInfinitesimal.v; the rules of the st-derivative: InfinitesimalCalculusAndTranscendentals.v.
- **Counts.** Qed 15 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Arith, Lia, Lqa
- **E/R/R.** _Elements:_ GProc=nat→Q; delta=1/(n+1); diffquot; f_sq/f_cube/f_id/f_const; converges (двусторонняя, lra). _Roles:_ δ = роль-приращение (∞-малое, ненулевое); diffquot = роль-наклон-секущей; st = роль-тень; f' = касательная. _Rules:_ δ≠0 на каждом шаге ⟹ деление законно (нет 0/0); diffquot = производная + остаток·δ (точное тождество); st отбрасывает остаток (δ→0) ⟹ f' точна; f' полинома = Element. _P4:_ ★ всё конечно-глубинно (Element); δ→0 = Архимед (процесс, не завершённая малость); предел 2x рационален ⟹ дифференцирование полинома НЕ выходит за границу финитизации (контраст с √2-процессами → role-limit). Призрак Беркли = δₙ: ненулев на шаге (делим), исчезает лишь в тени. ЧЕСТНО: для куба тождество доказано, st-шаг (тень 3xδ+δ²) опущен; x²/x/const доказаны полностью.
- **Classical counterpart.** The nonstandard-analysis definition of the derivative f'(x)=st((f(x+δ)−f(x))/δ) and its resolution of Berkeley's 'ghosts of departed quantities' are due to Robinson (1960s); the polynomial difference-quotient identities (x² → 2x+δ etc.) are elementary algebra. NEW is only the ToS re-grounding: δ as a concrete process 1/(n+1) (nowhere zero, vanishing only in the shadow st via Archimedes), and the boundary observation that a polynomial derivative converges INSIDE the Element side (rational limit) — contrast with √2-processes that converge to role-limit.
- **Tags.** nonstandard, infinitesimal, derivative, berkeley, standard-part, element-side, finitization-boundary, P4
- **Notes.** STATUS header says '12 Qed' but actual Qed. count is 6 (drift). cluster derived from path src/nonstandard/ → 'nonstandard'. Cube st-step honestly omitted (only exact identity dq_cube proved). 0 own axioms; δ→0 via standard QArith Archimedean. [15.12.2026: число Qed в карточке было 6, в файле 15 — найдено при сверке счётчиков страницы «Формализация».] 15.12.2026 (аудит тома, Часть XIX, 357-а; только шапка): производная вдоль всякого приращения и все многочлены — `DerivativeEveryInfinitesimal.v`. 20.12.2026 (аудит тома, второй проход Части XX, 450-А; только шапка): снята оговорка «общий xⁿ — горизонт»: общий xⁿ — `DerivativeEveryInfinitesimal.v` (`power_has_one_shadow`), правила st-производной — `InfinitesimalCalculusAndTranscendentals.v`. 21.12.2026 (аудит тома, вопрос 475): название, описание и оговорки карточки приведены к шапке файла; файл не менялся.

**Lemmas (24):**

| name | kind | role |
|---|---|---|
| `GProc` | Definition | germ-процесс nat→Q (реплика GermInfinitesimal) |
| `Qsn` | Definition | inject_Z (S n) — знаменатель приращения |
| `Qsn_pos` | Lemma | 0<Qsn n |
| `delta` | Definition | бесконечно малое δ=1/(n+1) |
| `delta_pos` | Lemma | 0<δ n (положительно на шаге) |
| `delta_nonzero` | Lemma | ★ δ≠0 на КАЖДОМ шаге — деление на δ законно (нет 0/0) |
| `Qdiv_pos` | Lemma |  |
| `delta_le_1` | Lemma |  |
| `converges` | Definition | двусторонняя сходимость процесса к L (реплика StandardPart) |
| `delta_converges_0` | Lemma | ★ δ→0: для любого eps хвост 1/(n+1)<eps (Архимед) |
| `diffquot` | Definition | разностное отношение (f(x+δ)−f(x))/δ как процесс |
| `f_sq` | Definition | f(x)=x² |
| `f_cube` | Definition | f(x)=x³ |
| `f_id` | Definition | f(x)=x |
| `f_const` | Definition | f(x)=c |
| `dq_sq` | Lemma | ★ (x²) разностное отношение = 2x+δ ТОЧНО (field, δ≠0) |
| `dq_cube` | Lemma | ★ (x³) разностное отношение = 3x²+3xδ+δ² (точное тождество) |
| `dq_id` | Lemma | (x) разностное отношение = 1 |
| `dq_const` | Lemma | (c) разностное отношение = 0 |
| `deriv_sq` | Lemma | ★★ ФЛАГМАН: f(x)=x² ⟹ f'(x)=2x (тень от 2x+δ) |
| `deriv_id` | Lemma | f(x)=x ⟹ f'(x)=1 |
| `deriv_const` | Lemma | f(x)=c ⟹ f'(x)=0 |
| `deriv_cube` | Lemma |  |
| `derivative_summary` | Theorem | ★ капстоун: δ≠0 ∧ dq_sq ∧ f'(x²)=2x ∧ f'(x)=1 ∧ f'(c)=0 |

**Key lemmas (deep):**

- **`deriv_sq`** - Флагман: f(x)=x² ⟹ f'(x)=2x как ТЕНЬ (st) разностного отношения dq_sq=2x+δ. δ нигде не нуль (delta_nonzero — делили законно), значение 2x достигается лишь в тени, через δ→0 (delta_converges_0, Архимед). Это NSA-определение производной Робинсона, но над КОНКРЕТНЫМ процессом δ=1/(n+1), 0-аксиомно. Граница: 2x рационален (при рациональном x) ⟹ процесс 2x+δₙ сходится ВНУТРЬ Element-стороны — дифференцирование полинома не выходит за границу финитизации. _(derivative, shadow, nsa, element-side, flagship)_
- **`dq_cube`** - Разрешение парадокса Беркли в действии: для x³ доказано ТОЧНОЕ тождество (f(x+δ)−f(x))/δ=3x²+3xδ+δ² (field, опираясь на δ≠0) — никакого 0/0, ибо δ ненулев на каждом шаге. Честно помечено: полный st-шаг куба (тень от 3xδ+δ² = «ограниченное × бесконечно малое») здесь НЕ доказывается (потребовал бы Qabs-оценок) — опущено явно, не выдаётся за сделанное. Контраст с dq_sq/dq_id/dq_const, чьи converges доказаны полностью. _(berkeley, exact-identity, honest-gap, cube)_

**Uniqueness - score 3 (new-framing).** Производная над процессами как тень разностного отношения f'(x)=st((f(x+δ)−f(x))/δ) с конкретным δ=1/(n+1): возражение Беркли не возникает (δ≠0 на каждом шаге, исчезает лишь в тени), а наблюдение «производная полинома = Element» (рациональный предел) ставит дифференцирование внутрь границы финитизации.
> _Caveat:_ NSA-определение производной и ответ на «призраки исчезнувших величин» — Робинсон (1960-е); полиномиальные тождества разностного отношения элементарны. Ново лишь ToS-обоснование (δ как конкретный процесс, граница Element/role-limit). В файле — x², x³, x и константа; производная вдоль всякого приращения и все многочлены — `DerivativeEveryInfinitesimal.v`, правила st-производной — `InfinitesimalCalculusAndTranscendentals.v`.

---

## #1897 - `src/nonstandard/FinitizationBoundaryGeneratingStructure.v` - score 4 (synthesis+observation)

**Порождающая структура границы финитизации: одно семя negb, два полюса (единица=Element ⊕ делитель нуля=role-limit)**

- **Topic.** Великий синтез направления «порождающая структура границы»: граница финитизации = обратимость germ-кольца ℚ^ℕ/Фреше; ЕДИНИЦА (germ-константа) на Element-полюсе, ДЕЛИТЕЛЬ НУЛЯ (even_ind) на role-limit-полюсе; ОДНО семя negb (анти-неподвижная точка) порождает делитель И блокирует Element-тотализацию (Кантор/Рассел через Ловера); корень = P1.
- **Role.** КАПСТОУН-консолидация поднаправления E (порождающая структура границы): сводит genuine-результаты A1/A2/B1/B2/D в один файл + вердикт-карту полюсов. Импортирует только Stdlib (germ-кольцо и Ловер реплицированы локально); внешние H1/H71/H78/Core_ERR (P1) — цитаты в шапке, не импорты.
- **Counts.** Qed 11 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith Arith Lia Lqa
- **E/R/R.** _Elements:_ bool/negb; germ-процессы nat→ℚ (единица gconst(/q), делитель even_ind·odd_ind); point_surjective; перечисления Phenomenon/Pole. _Roles:_ negb = семя (анти-неподвижная точка); единица = Element-полюс; делитель нуля = role-limit-полюс; pole_of = роль-вердикт, относящая явление к полюсу. _Rules:_ negb b ≠ b (L5-семя); единица ⟺ в-конце-ненулева (обратимость, Element); делитель ⟺ нуль кофинально (role-limit); семя блокирует Element-тотализацию (нет сюръекции ℕ→2^ℕ; нет наивной компрегензии); только UnitPhen на Element-полюсе. _P4:_ конструктивно (0 акс): все представители выписаны явно (единица gconst(/q); делитель even_ind со свидетелем odd_ind; Ловер — явная диагональ; negb через destruct). Дальняя сторона границы = одно семя negb (тень P1-самочленства), преломлённое структурами; ближняя = единицы атласа.
- **Classical counterpart.** Теорема Ловера о неподвижной точке (Lawvere 1969) и её следствия — диагональ Кантора (несчётность 2^ℕ) и парадокс Рассела — классичны; германное кольцо ℚ^ℕ/Фреше с делителями нуля (фактор по неглавному фильтру) и обратимость как граница — стандартная алгебра. НОВО только обрамление: единица=Element-полюс ⊕ делитель=role-limit-полюс одной обратимости, и сведение Кантора/Рассела к ОДНОМУ семени negb как тени P1 ядра ToS (russell_paradox_blocked).
- **Tags.** nonstandard, frechet, germ-ring, lawvere, diagonal, negb-seed, zero-divisor, P1, synthesis, vein-E, two-poles
- **Notes.** Qed drift: STATUS-шапка указывает 12 Qed, фактический счёт 'Qed.' = 11. 0 Admitted, 0 собственных Axiom/Parameter. germ-кольцо и Ловер реплицированы локально (изоляция от stale .vo); H1/H71/H78/Core_ERR — цитаты в прозе, не импорты. 15.12.2026 (аудит тома, Часть XIX, 357-а; только шапка): `pole_of` — таблица рукой; граница и обратимость сходятся на индикаторах (`GermDichotomy.v`).

**Lemmas (24):**

| name | kind | role |
|---|---|---|
| `negb_no_fixpoint` | Lemma | ★ семя: negb b ≠ b — анти-неподвижная точка (= тень P1) |
| `GProc` | Definition | тип germ-процесса nat→ℚ |
| `geq` | Definition | germ-равенство по фильтру Фреше: совпадение при n≥N |
| `gmul` | Definition | поточечное умножение процессов |
| `gconst` | Definition | константный процесс |
| `g_unit` | Definition | обратимость germ: exists y, x·y ~ 1 |
| `cofinal_nz` | Definition | процесс ненулев кофинально (бесконечно часто) |
| `g_zero_divisor` | Definition | делитель нуля: есть кофинально-ненулевой y с x·y ~ 0 |
| `even_ind` | Definition | индикатор чётных (1 на чёт, 0 иначе) |
| `odd_ind` | Definition | индикатор нечётных |
| `gconst_unit` | Lemma | germ-константа q≠0 — единица (Element-полюс населён) |
| `one_is_unit` | Lemma | gconst 1 обратима |
| `odd_ind_cofinal_nz` | Lemma | odd_ind ненулев на нечётных кофинально |
| `even_odd_product_zero` | Lemma | even_ind·odd_ind = 0 поточечно (комплемент-дизъюнктность) |
| `even_ind_zero_divisor` | Lemma | ★ even_ind — делитель нуля (role-limit-полюс населён) |
| `point_surjective` | Definition | точечная сюръективность g: X→(X→B) |
| `lawvere` | Lemma | ★ теорема Ловера о неподвижной точке: point_surjective ⟹ всякая f:B→B имеет точку |
| `cantor` | Lemma | ★ Кантор: нет сюръекции ℕ→2^ℕ (из Ловера+negb) |
| `russell` | Lemma | ★ Рассел: нет наивной компрегензии (из Ловера+negb) |
| `Phenomenon` | Inductive | перечисление явлений: Unit/ZeroDiv/Cantor/Russell |
| `Pole` | Inductive | перечисление полюсов: Element/RoleLimit |
| `pole_of` | Definition | вердикт-карта: явление ↦ полюс |
| `only_unit_is_element` | Lemma | только UnitPhen на Element-полюсе; остальные — role-limit |
| `finitization_boundary_generating_structure` | Theorem | ★ КАПСТОУН: семя negb + единица + делитель + Кантор + Рассел + вердикт-карта в одной конъюнкции |

**Key lemmas (deep):**

- **`finitization_boundary_generating_structure`** - Гранд-капстоун поднаправления E: одна конъюнкция собирает (1) семя negb b≠b; (2) населённость Element-полюса (gconst 1 — единица); (3) населённость role-limit-полюса (even_ind — делитель нуля); (4) Кантор; (5) Рассел; (6) вердикт-карту полюсов. Тезис: дальняя сторона границы финитизации = ОДИН объект (семя negb = тень P1-самочленства), преломлённый алгеброй (делитель), счётом (несчётность), логикой (Рассел). Чистая консолидация — НЕ новая теорема; genuine-кирпичи лежат в A1/A2/B1/B2/D. _(capstone, synthesis, negb-seed, two-poles, vein-E)_
- **`lawvere`** - Извлечённый общий двигатель: point_surjective g ⟹ всякая f:B→B имеет неподвижную точку. Кантор и Рассел получаются как ДВА инстанса с f=negb (у которого точки нет — negb_no_fixpoint), а не передоказываются. Та же диагональ, что в cs/BoundaryDecidability (diagonal_defeats_decider) и cs/LawvereFixedPoint. Классика (Lawvere 1969); ново — её роль как ЕДИНОГО семени role-limit-полюса germ-кольца. _(lawvere, diagonal, engine, cantor, russell)_
- **`even_ind_zero_divisor`** - Конкретный обитатель role-limit-полюса: even_ind·odd_ind ~ 0, но odd_ind ненулев кофинально, значит even_ind — делитель нуля (germ-кольцо ℚ^ℕ/Фреше — НЕ поле). Машинный след отсутствующего ультрафильтра: U решил бы «чётные ИЛИ нечётные велики», сделав ровно один обратимым. Element-полюс (единица) контрастирует с role-limit-полюсом (делитель) на одной обратимости. Классика — делители нуля факторкольца по неглавному фильтру; ново — рамка Element/role-limit. _(zero-divisor, frechet, role-limit, not-a-field)_

**Uniqueness - score 4 (synthesis+observation).** Капстоун-унификация: одна граница (обратимость germ-кольца), два населённых полюса (единица=Element ⊕ делитель нуля=role-limit), одно семя negb, порождающее role-limit-полюс И блокирующее Element-тотализацию (Кантор/Рассел через Ловера), с машинной вердикт-картой полюсов.
> _Caveat:_ Каждый кирпич классичен (Ловер, Кантор, Рассел, делители нуля кольца Фреше). Это ЯВНО помечено как СИНТЕЗ/КОНСОЛИДАЦИЯ, НЕ новые теоремы — genuine-результаты в A1/A2/B1/B2/D, здесь они лишь сведены; «единое семя» эмпирично (germ-инстанс), не мета-теорема. STATUS-шапка пишет 12 Qed — фактически 11 (drift).

---

## #1898 - `src/nonstandard/GermInfinitesimal.v` - score 3 (new-framing)

**Бесконечно малое как ПРОЦЕСС: germ-кольцо ℚ^ℕ/Фреше, δ=1/(n+1) (Element-ядро NSA, без ультрафильтра)**

- **Topic.** Пилот Части XVIII: строит germ-кольцо процессов nat→ℚ по фильтру Фреше (конструктивен, в отличие от ультрафильтра). Бесконечно малое δ=1/(n+1) — НЕНУЛЕВО как germ, но ∞-мало как роль; ω=n+1 ∞-велико, ω·δ=1; ∞-малые образуют идеал. Делители нуля even·odd~0 = машинный след отсутствующего ультрафильтра.
- **Role.** Корневой Element-файл нестандартного анализа над процессами (традиция Шмиден–Лаугвиц 1958). Импортирует только Stdlib; служит якорем ElementCore в IllusoryConstructions и образующей в NonstandardOverProcessesSynthesis/HyperfiniteSum (δ, ∞-малость).
- **Counts.** Qed 19 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith Qabs Lqa ZArith Lia Arith
- **E/R/R.** _Elements:_ процессы nat→ℚ; δₙ=1/(n+1); ωₙ=n+1; индикаторы even_ind/odd_ind; константы gconst. _Roles:_ germ-класс (eventual-поведение); ∞-малое / конечное / ∞-большое = роли по поведению; δ — канон ∞-малого, ω=1/δ — канон ∞-большого; идеал ∞-малых. _Rules:_ x~y ⟺ xₙ=yₙ при n≥N (Фреше); кольцо поточечно конгруэнтно (gadd_geq/gmul_geq); δ ненулево (элемент) ∧ ∞-мало (роль); ω·δ=1; ∞-малые замкнуты по + и при умножении на конечное. _P4:_ ★ парадокс ∞-малого растворён: не завершённое число, а процесс — ненулевость есть факт об элементах, ∞-малость есть роль. ★★ делители нуля = след отсутствующего ультрафильтра (цена «кольцо, не поле» = LPO-зазор); поле *ℝ = role-limit. δ — полная E/R/R-система: правило-спуск n↦1/(n+1) + роль-∞-малость + рациональные элементы.
- **Classical counterpart.** Нестандартный анализ Робинсона строит *ℝ=ℚ^ℕ/U через неглавный ультрафильтр U (поле, полный перенос Лося). Конструктивный фактор по фильтру Фреше (germ-кольцо с делителями нуля) — это традиция Шмиден–Лаугвиц (1958) и smooth infinitesimal analysis. Архимедовость, идеал ∞-малых — стандартный QArith. НОВО: формализация над ПРОЦЕССАМИ nat→ℚ + расщепление ∞-малого на элемент/роль (растворение парадокса Беркли) + делители нуля как явный машинный СЛЕД отсутствующего ультрафильтра (= граница финитизации).
- **Tags.** nonstandard, infinitesimal, germ-ring, frechet, berkeley, zero-divisor, ultrafilter-trace, process, element-vs-role, schmieden-laugwitz
- **Notes.** Qed соответствует STATUS-шапке (19). 0 Admitted, 0 собственных Axiom/Parameter. Корневой пилот Части XVIII; все определения локальны (Stdlib only). 15.12.2026 (аудит тома, Часть XIX, 357-а; только шапка): законы кольца и идеал — `GermRing.v`; δ обратим; цена вопроса о ростке — LPO_ω (`GermDichotomy.v`).

**Lemmas (32):**

| name | kind | role |
|---|---|---|
| `arch_nat` | Lemma | архимедовость: для любого B∈ℚ есть nat-мажоранта |
| `Qle_of_nat_le` | Lemma | монотонность инъекции ℕ→ℚ |
| `Qinv_lt_swap` | Lemma | реципрокное переворачивание неравенства /a<b → /b<a |
| `Qdiv_pos` | Lemma | деление положительных положительно |
| `GProc` | Definition | тип процесса nat→ℚ |
| `geq` | Definition | germ-равенство по фильтру Фреше |
| `gadd` | Definition | поточечное сложение |
| `gmul` | Definition | поточечное умножение |
| `gconst` | Definition | константный процесс |
| `geq_refl` | Lemma | рефлексивность germ-равенства |
| `geq_sym` | Lemma | симметричность |
| `geq_trans` | Lemma | транзитивность (через max N₁ N₂) |
| `gadd_geq` | Lemma | сложение конгруэнтно по germ-равенству |
| `gmul_geq` | Lemma | умножение конгруэнтно |
| `g_infinitesimal` | Definition | роль ∞-малого: < всякого ε eventually |
| `g_finite` | Definition | роль конечного: ограничено eventually |
| `g_infinite` | Definition | роль ∞-большого: > всякого B eventually |
| `Qsn` | Definition | инъекция S n → ℚ |
| `Qsn_pos` | Lemma | Qsn n > 0 |
| `Qsn_nonzero` | Lemma | Qsn n ≠ 0 |
| `delta` | Definition | канон ∞-малого δ=1/(n+1) |
| `omega` | Definition | канон ∞-большого ω=n+1 |
| `delta_nonzero` | Lemma | ★ δ ненулево как germ (факт об элементах) |
| `delta_infinitesimal` | Lemma | ★ δ бесконечно мало (роль) |
| `omega_infinite` | Lemma | ★ ω бесконечно велико |
| `omega_delta_one` | Lemma | ★ ω·δ=1 (обратные друг другу) |
| `even_ind` | Definition | индикатор чётных |
| `odd_ind` | Definition | индикатор нечётных |
| `zero_divisors_exist` | Lemma | ★★ even·odd~0, оба≠0 — делители нуля (след ультрафильтра) |
| `infinitesimal_add` | Lemma | сумма ∞-малых ∞-мала (идеал по +) |
| `finite_times_infinitesimal` | Lemma | конечное×∞-малое = ∞-малое (поглощение идеала) |
| `germ_ring_infinitesimal_summary` | Theorem | ★ КАПСТОУН: δ ∞-мало+ненулево, ω ∞-велико, ω·δ=1, делители нуля |

**Key lemmas (deep):**

- **`delta_infinitesimal`** - Сердце файла: δ=1/(n+1) меньше всякого стандартного ε при достаточно больших n (через arch_nat и Qinv_lt_swap). В паре с delta_nonzero реализует флагманский тезис: бесконечно малое — это ПРОЦЕСС, а не завершённое число. «Парадокс» Беркли (ненулевое, но меньше любого положительного) растворён расщеплением на два уровня E/R/R: ненулевость = факт об ЭЛЕМЕНТАХ (каждое δₙ∈ℚ≠0), ∞-малость = РОЛЬ (eventual-поведение). Конструктивно, 0 аксиом. Содержание классично (Шмиден–Лаугвиц); ново — onтологическая рамка процесса. _(infinitesimal, process, berkeley, element-vs-role)_
- **`zero_divisors_exist`** - ★★ Машинный след ОТСУТСТВУЮЩЕГО ультрафильтра: even_ind и odd_ind оба ненулевы как germ (1 бесконечно часто), но их произведение ~0. Значит ℚ^ℕ/Фреше — кольцо С ДЕЛИТЕЛЯМИ НУЛЯ, не поле. Это и есть честная цена конструктивности: ультрафильтр (role-limit, завершённый выбор на 2^ℕ) решил бы «чётные ИЛИ нечётные велики», сделав ровно один множитель обратимым — без него остаётся LPO-зазор. Тот же делитель появляется в FinitizationBoundaryGeneratingStructure (полюс) и обобщается в NonstandardOverProcessesSynthesis (форма ×). _(zero-divisor, ultrafilter-trace, LPO, not-a-field, frechet)_
- **`omega_delta_one`** - ω·δ=1 поточечно (Qmult_inv_r): ∞-большое и ∞-малое строго взаимно обратны как germ. Показывает, что δ обратимо (в отличие от even_ind), то есть конструктивная конечно-актуальная пара даёт законную единицу — Element-сторона обратимости germ-кольца. Тривиально по содержанию, но фиксирует, что не ВСЕ нестандартные элементы патологичны: патология (делитель) локализована в undecided-индикаторах. _(infinite, reciprocal, unit, element)_

**Uniqueness - score 3 (new-framing).** Element-ядро NSA как процессы: бесконечно малое δ — это ПРОЦЕСС (ненулевой элемент ∧ ∞-малая роль, парадокс Беркли растворён), а делители нуля germ-кольца Фреше — машинный след отсутствующего ультрафильтра (граница к полю *ℝ = role-limit).
> _Caveat:_ ПОЛЕ *ℝ, полный перенос Лося, насыщенность (всё, что требует ультрафильтра) — НЕ здесь и честно помечено как role-limit. Германное кольцо Фреше и его делители нуля классичны (Шмиден–Лаугвиц). Genuine-вклад — рамка процесса + расщепление элемент/роль, НЕ новая теорема анализа.

---

## #1899 - `src/nonstandard/HyperfiniteSum.v` - score 2 (methods)

**Интеграл как стандартная часть гиперконечной римановой суммы: ∫₀¹ x = 1/2 через тень ∞-малой сетки**

- **Topic.** Парный к производной (DerivativeViaInfinitesimal) файл: ∫₀¹f = st(Σₖ f(kδ)·δ) с δ=1/n. Доказывает ЗАКРЫТУЮ форму термwise римановой суммы (rsumlin = Qof(Σk)·h² через сумму Гаусса 2Σk=n(n−1)) и флагман ∫₀¹ x = 1/2 точно (риманова сумма (n−1)/(2n) → 1/2 по Архимеду).
- **Role.** Половина «исчисление = одна операция st» Части XVIII (вторая — производная). Импортирует только Stdlib; δ/converges/Архимед заимствованы по образцу DerivativeViaInfinitesimal (цитата в шапке), общий ∫ — арена RiemannIntegration (цитата). Цитируется в NonstandardOverProcessesSynthesis.
- **Counts.** Qed 16 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith ZArith Arith Lia Lqa
- **E/R/R.** _Elements:_ GProc; rsumlin (термwise рим. сумма); sumk (Гаусс Σk над ℕ); Qof (ℕ→ℚ); delta; integral_x; converges. _Roles:_ δ = роль-сетка (∞-малая); rsumlin = роль-аппроксимация площади; st (предел) = роль-тень/интеграл; sumk = Гаусс-счётчик. _Rules:_ δ≠0 на каждом шаге ⟹ сумма законна; rsumlin = Qof(Σk)·h² (точно, не подставленная формула); 2·Σk=n(n−1) (Гаусс индукцией над ℕ); st убирает остаток 1/(2n) ⟹ ∫x=1/2. _P4:_ всё конечно-глубинно (Element): частичная сумма R(n)=(n−1)/(2n) рациональна, сетка δ нигде не нуль; тень 1/2 НЕ член последовательности (R(n)<1/2 всегда), но РАЦИОНАЛЬНА ⟹ сходимость ВНУТРЬ Element-стороны — интегрирование полинома не выходит за границу финитизации (парно к дифференцированию). δ→0 = Архимед.
- **Classical counterpart.** Интеграл как стандартная часть гиперконечной римановой суммы — стандартный приём нестандартного анализа (Robinson; Keisler «Elementary Calculus»). ∫₀¹ x = 1/2 и сумма Гаусса Σk=n(n−1)/2 элементарны. НОВО только: формализация над ПРОЦЕССАМИ nat→ℚ без ультрафильтра (st = обычный предел/Архимед), доказанная закрытая форма реальной термwise суммы (не подстановка), и наблюдение «обе половины анализа = одна операция st» + рациональность предела как Element-граница. ⚠ ∫x²=1/3 (Σk²) и общий ∫ — цитаты, не доказаны здесь.
- **Tags.** nonstandard, integral, standard-part, riemann-sum, gauss-sum, infinitesimal, process, calculus, element-side, finitization-boundary
- **Notes.** Qed соответствует STATUS-шапке (10). 0 Admitted, 0 собственных Axiom/Parameter. δ/converges/Архимед — по образцу DerivativeViaInfinitesimal (парный файл, цитата); общий ∫ — RiemannIntegration (цитата). 15.12.2026 (аудит тома, Часть XIX, 357-а; только шапка): интеграл всякого многочлена — `IntegralPowerShadow.v`. 20.12.2026 (аудит тома, второй проход Части XX, 450-А; только шапка): снята оговорка «общий ∫xⁿ — горизонт»: `IntegralPowerShadow.v` (`integral_of_a_power`, `integral_of_a_polynomial`).

**Lemmas (26):**

| name | kind | role |
|---|---|---|
| `GProc` | Definition | тип процесса nat→ℚ |
| `Qof` | Definition | инъекция ℕ→ℚ |
| `Qof_add` | Lemma | аддитивность Qof |
| `Qof_S` | Lemma | Qof(S m)=Qof m+1 |
| `Qof_mul` | Lemma |  |
| `Qof_pos` | Lemma | Qof(S m)>0 |
| `sumk` | Fixpoint | сумма Гаусса Σ_{j<n} j над ℕ |
| `sumk_closed_Q` | Lemma | ★ Гаусс в ℚ: 2·Qof(Σk)=Qof n·(Qof n−1) |
| `sumk2` | Fixpoint |  |
| `sumk2_closed_Q` | Lemma |  |
| `rsumlin` | Fixpoint | термwise левая риманова сумма для f(x)=x |
| `rsumlin_closed` | Lemma | ★ закрытая форма: rsumlin = Qof(Σk)·h² (настоящая сумма) |
| `rsumquad` | Fixpoint |  |
| `rsumquad_closed` | Lemma |  |
| `integral_x` | Definition | интеграл-кандидат: рим. сумма n точек, сетка 1/n |
| `integral_x_closed` | Lemma | ★ явный вид: ∫-сумма(S m)=1/2−(1/2)/n |
| `integral_xsq` | Definition |  |
| `integral_xsq_closed` | Lemma |  |
| `converges` | Definition | ε-N сходимость процесса к L |
| `delta` | Definition | ∞-малая сетка δ=1/(n+1) |
| `delta_pos` | Lemma | δ>0 на каждом шаге |
| `delta_le_1` | Lemma |  |
| `delta_converges_0` | Lemma | δ→0 (Архимед) |
| `integral_x_converges` | Lemma | ★ ФЛАГМАН: ∫₀¹ x = 1/2 через тень |
| `integral_xsq_converges` | Lemma |  |
| `hyperfinite_sum_summary` | Theorem | ★ КАПСТОУН: закрытая форма + явный вид + ∫x=1/2 |

**Key lemmas (deep):**

- **`integral_x_converges`** - ★ ФЛАГМАН (genuine-вычисление): ∫₀¹ x = 1/2 получается как тень (предел) римановой суммы (n−1)/(2n), без ε-δ-определения интеграла — через st ∞-малой сетки. Левая сумма с n точками законна (δ=1/n нигде не нуль), а 1/2 достигается лишь в тени (R(n)<1/2 всегда). Это конкретная реализация «интегрирование = операция st», парная к производной st(Δf/δ). Содержание (∫x=1/2) тривиально классично; ценность — что обе половины анализа суть одна теневая операция над ∞-малой δ. _(integral, standard-part, flagship, riemann-sum)_
- **`rsumlin_closed`** - Честный фундамент флагмана: rsumlin — НАСТОЯЩАЯ термwise рекурсивная сумма Σ(k·h)·h, и доказано (индукцией + сумма Гаусса), что она РАВНА закрытой форме Qof(Σk)·h², а не подставленной формуле. Это отличает файл от «вписать ответ»: суммирование выполнено реально, замкнутая форма выведена. sumk_closed_Q (2Σk=n(n−1)) доказана над ℕ без ℕ-вычитания. _(closed-form, gauss-sum, honest, induction)_
- **`integral_x_closed`** - Мост от закрытой формы к сходимости: ∫-сумма для n=S m точно равна 1/2 − (1/2)/n. Делает остаток 1/(2n) явным и рациональным, откуда сходимость к 1/2 — прямое следствие δ→0 (Архимед). Граница финитизации: предел 1/2 РАЦИОНАЛЕН, значит риманов процесс сходится ВНУТРЬ Element-стороны — интеграл полинома не порождает role-limit (в отличие, скажем, от ∫ с иррациональным пределом). _(explicit-form, rational-limit, element-side, finitization-boundary)_

**Uniqueness - score 2 (methods).** Гиперконечное интегрирование над процессами: ∫₀¹ x = 1/2 как тень st настоящей термwise римановой суммы (закрытая форма Qof(Σk)·h² доказана, не подставлена), парное к производной — обе половины анализа суть одна операция st над ∞-малой сеткой.
> _Caveat:_ Содержание классично (NSA-интеграл, ∫x=1/2, сумма Гаусса). Доказан ТОЛЬКО линейный флагман: ∫x²=1/3 (квадратичная Σk²) и общий ∫ гладкой функции явно НЕ доказаны — честно помечены как цитаты (RiemannIntegration). Новизна — необычная 0-аксиомная формализация над ℚ-процессами, не теорема.

---

## #1900 - `src/nonstandard/IllusoryConstructions.v` - score 3 (new-framing)

**Честный вердикт-реестр «за-границей» конструкций: {Element-ядро / role-limit-инструмент / ИЛЛЮЗОРНОЕ}; якорь Банах–Тарши**

- **Topic.** Сердце честной миссии Части XVIII: перечисляет 9 «за-границей» конструкций и присваивает каждой трёхзначный онтологический вердикт. Illusory = нужен AC ∧ нет Element-свидетеля ∧ даже не устранимые леса (чистый ZFC-фантом: Банах–Тарши/Витали/Гамель/полный порядок ℝ). Якорная теорема: удвоение шара несовместимо с ненулевой Element-мерой (μ=2μ⟹μ=0).
- **Role.** Онтологический классификатор-реестр направления. Импортирует только Stdlib; вердикты подкреплены ссылками-цитатами на якорные файлы (UltrafilterRoleLimit для FreeUltrafilter; GermInfinitesimal/StandardPart/Derivative для ElementCore), сами якоря не импортируются. Капстоун честности перед синтезом.
- **Counts.** Qed 7 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith Lqa
- **E/R/R.** _Elements:_ перечисление Construction (9 конструкций); булевы предикаты needs_AC/has_element_witness/is_conservative_scaffold; Q-мера (Банах–Тарши). _Roles:_ конструкция = роль-кандидат; вердикт (ElementCore/RoleLimitTool/Illusory) = роль-статус; диагностики needs_AC/witness/scaffold = роли; мера = роль-сохранение (Element). _Rules:_ трёхзначный вердикт; Illusory = AC ∧ ¬witness ∧ ¬scaffold (фантом); RoleLimitTool = scaffold ∧ AC (консервативно устранимо, Хенсон–Кейслер); ElementCore = ¬AC ∧ witness; Банах–Тарши: μ=p1+p2 ∧ p1=μ ∧ p2=μ ⟹ μ=0. _P4:_ ElementCore = 0 AC, актуализуемо (есть Coq-свидетель-процесс); RoleLimitTool = AC-леса, но продукт консервативен ⟹ устраним (не фантом); Illusory = AC-фантом без референта/вычислимого содержания, ничего Element не доставляет. Ключевое различение Illusory vs RoleLimitTool: леса УСТРАНИМЫ и что-то ДОСТАВЛЯЮТ через консервативность, фантом не доставляет ничего. «Куски» Банах–Тарши = ровно то, что P4 не актуализирует.
- **Classical counterpart.** Парадокс Банах–Тарши (1924), множество Витали, базис Гамеля, теорема Цермело о полном порядке ℝ — классические следствия аксиомы выбора; консервативность нестандартного расширения (свободный ультрафильтр, *ℝ) — Хенсон–Кейслер. НОВО: не математический результат, а ОНТОЛОГИЧЕСКИЙ трёхзначный реестр {ElementCore/RoleLimitTool/Illusory} с машинной сигнатурой фантома (AC∧¬witness∧¬scaffold) + якорная теорема μ=2μ⟹μ=0, дающая ПРИЧИНУ иллюзорности БТ (несовместимость с Element-мерой). AC-зависимости Витали/Гамеля/полного порядка цитируются, не передоказываются.
- **Tags.** nonstandard, banach-tarski, axiom-of-choice, no-AC, measure, ontology, classification, verdict-registry, illusory, conservativity, honesty
- **Notes.** Qed drift: STATUS-шапка указывает 8 Qed, фактический счёт 'Qed.' = 7. 0 Admitted, 0 собственных Axiom/Parameter. Никакая иллюзорная конструкция не ассертируется (существование БТ-разбиения не постулируется); якоря-файлы цитируются в прозе, не импортируются. 15.12.2026 (аудит тома, Часть XIX, 357-а; только шапка): вердикты — таблица рукой; удвоение без выбора — `ParadoxicalDoubling.v`.

**Lemmas (13):**

| name | kind | role |
|---|---|---|
| `Construction` | Inductive | перечисление 9 «за-границей» конструкций (БТ, Витали, Гамель, полный порядок ℝ, ультрафильтр, *ℝ-поле, germ-δ, тень, f' полинома) |
| `Verdict` | Inductive | трёхзначный статус: ElementCore/RoleLimitTool/Illusory |
| `verdict` | Definition | карта конструкция ↦ вердикт |
| `needs_AC` | Definition | диагностика: требует ли AC |
| `has_element_witness` | Definition | диагностика: есть ли Coq-свидетель |
| `is_conservative_scaffold` | Definition | диагностика: устранимые консервативные леса |
| `illusory_hallmark` | Lemma | ★ сигнатура фантома: Illusory ⟹ AC ∧ ¬witness ∧ ¬scaffold |
| `element_core_props` | Lemma | ElementCore ⟹ ¬AC ∧ witness |
| `role_limit_scaffold` | Lemma | RoleLimitTool ⟹ scaffold ∧ AC |
| `verdict_total` | Lemma | классификация тотальна (каждая — в одном из трёх классов) |
| `element_not_illusory` | Lemma | классы взаимоисключающи (Element-ядро ≠ Illusory) |
| `banach_tarski_contradicts_measure` | Lemma | ★ ЯКОРНЫЙ ФЛАГМАН: μ=2μ⟹μ=0 (БТ несовместим с Element-мерой) |
| `illusory_constructions_summary` | Theorem | ★ КАПСТОУН: сигнатуры трёх классов + БТ + три якоря вердиктов |

**Key lemmas (deep):**

- **`banach_tarski_contradicts_measure`** - ★ ЯКОРНЫЙ ФЛАГМАН (genuine-теорема, не классификация): если конечно-аддитивная движение-инвариантная Element-мера μ удовлетворяла бы заявлению Банах–Тарши (μ=p1+p2, каждая группа кусков собирается в целое: p1=μ, p2=μ), то μ=μ+μ ⟹ μ=0. Значит ненулевой Element-меры на кусках НЕ существует — куски неизмеримы, у них НЕТ Element-референта. Это машинное ПОЧЕМУ иллюзорности БТ: он несовместим с сохранением, которое несёт Element-мера. Сам парадокс (существование разбиения) НЕ ассертируется — лишь его несовместимость. Тривиальная lra-арифметика, но онтологически нагруженная. _(banach-tarski, measure, flagship, no-AC, anchor)_
- **`illusory_hallmark`** - Машинная сигнатура ИЛЛЮЗОРНОГО: всякая Illusory-конструкция одновременно требует AC, не имеет Coq-свидетеля И не является устранимыми лесами. Это и есть формальная граница «фантом vs инструмент»: RoleLimitTool (свободный ультрафильтр, *ℝ-поле) — устранимые консервативные леса (что-то Element ДОСТАВЛЯЮТ через Хенсон–Кейслер), тогда как Illusory (БТ/Витали/Гамель/полный порядок ℝ) не доставляет ничего. Различение — genuine онтологический вклад ToS; сами AC-зависимости классичны и цитируются, не передоказываются. _(illusory, classification, AC, conservativity, ontology)_
- **`verdict_total`** - Тотальность классификации: каждая из 9 конструкций попадает ровно в один класс (доказано destruct-перебором). В паре с element_not_illusory (взаимоисключаемость) даёт корректность трёхзначного реестра. Это плумбинг честной миссии: гарантирует, что вердикт-карта не оставляет «серых зон». Содержательно тривиально (конечный перебор), но нужно для целостности реестра. _(totality, classification, well-formed)_

**Uniqueness - score 3 (new-framing).** Онтологический трёхзначный вердикт-реестр конструкций {Element-ядро / устранимые role-limit-леса / ИЛЛЮЗОРНЫЙ ZFC-фантом} с машинной сигнатурой фантома и якорной теоремой Банах–Тарши (μ=2μ⟹μ=0), дающей причину иллюзорности через несовместимость с Element-мерой.
> _Caveat:_ Это РЕЕСТР/КЛАССИФИКАЦИЯ (синтез), НЕ новые теоремы — КРОМЕ одной якорной (БТ μ=2μ⟹μ=0, сама по себе элементарная lra-арифметика). Вердикты Витали/Гамель/полный-порядок лишь ЦИТИРУЮТ классическую AC-зависимость; различение Illusory/RoleLimitTool опирается на консервативность (Хенсон–Кейслер), не доказанную здесь. STATUS-шапка пишет 8 Qed — фактически 7 (drift).

---

## #1901 - `src/nonstandard/NonstandardOverProcessesSynthesis.v` - score 4 (synthesis+observation)

**Капстоун Части XVIII: одно свойство undecided S порождает ТРИ алгебраические формы role-limit-зазора (делитель × / осциллятор + / необратимость кольцо)**

- **Topic.** Финальный синтез нестандартного направления над процессами: извлекает ЕДИНЫЙ корень всех role-limit-явлений — неразрешённость Фреше «какое подмножество велико» (undecided S = S и not-S оба кофинальны, ПОЗИТИВНО, без classic). Доказывает, что одно это свойство влечёт делитель нуля (×), осциллятор-без-тени (+) и необратимость (кольцо). Evens — лишь частный undecided.
- **Role.** КАПСТОУН-унификация Части XVIII: абстрагирует Evens-результаты (UltrafilterRoleLimit/StandardPart) к общему undecided S. Импортирует только Stdlib (germ-операции реплицированы); исчисление=st (Derivative/HyperfiniteSum) и трёхзначный вердикт (IllusoryConstructions) — цитаты в шапке, не импорты.
- **Counts.** Qed 11 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith Arith Lia Lqa
- **E/R/R.** _Elements:_ GProc; cofinal/undecided (позитивные, конструктивные); ind/osc; evens; geq/gmul/gconst; g_invertible. _Roles:_ undecided = роль-неразрешённое-различение (Фреше не решает «что велико»); ind = индикатор; osc = осциллятор ±1; делитель/тень/единица = три проявления зазора. _Rules:_ undecided S = cofinal S ∧ cofinal not-S (позитивно); undecided S ⟹ (×) ind S·ind not-S~0 при обоих ≠0 — делитель; (+) osc S без константной тени — осциллятор; (кольцо) ind S необратим. Один корень — три формы. _P4:_ ★ конструктивно (важно): undecided определён ПОЗИТИВНО (оба кофинальны), НЕ через двойное отрицание (~cofinite потребовало бы classic/DNE) — поэтому все три формы выводятся БЕЗ аксиомы classic, чистая Element-сторона. Единственный role-limit — РАЗРЕШЕНИЕ undecided (ультрафильтр), которое НЕ ассертируется. undecided S — полная E/R/R-система: ни одно конечное наблюдение не решает «что велико» ⟹ корень всех трёх форм.
- **Classical counterpart.** Делители нуля и необратимые элементы факторкольца ℚ^ℕ по неглавному фильтру Фреше, и отсутствие предела у осциллирующей (±1)-последовательности — классическая алгебра/анализ; неразрешимость «какое подмножество велико» без ультрафильтра — суть конструктивного провала (LPO/role-limit). НОВО: УНИФИКАЦИЯ — доказательство, что ОДНО позитивно-конструктивное свойство (undecided S) порождает все ТРИ алгебраические формы (×/+/кольцо) одного зазора, с абстрагированием от частного Evens к общему S, БЕЗ аксиомы classic.
- **Tags.** nonstandard, synthesis, capstone, frechet, zero-divisor, oscillator, non-unit, undecided, constructive, no-classic, one-root-three-forms, vein-E
- **Notes.** Qed drift: STATUS-шапка указывает 10 Qed, фактический счёт 'Qed.' = 11. 0 Admitted, 0 собственных Axiom/Parameter. germ-операции реплицированы локально (Stdlib only); Derivative/HyperfiniteSum/IllusoryConstructions — цитаты в шапке, не импорты. 15.12.2026 (аудит тома, Часть XIX, 357-а; только шапка): предел осциллятора и обратная дорога от делителей нуля — `GermDichotomy.v`.

**Lemmas (21):**

| name | kind | role |
|---|---|---|
| `GProc` | Definition | тип процесса nat→ℚ |
| `geq` | Definition | germ-равенство по фильтру Фреше |
| `gmul` | Definition | поточечное умножение |
| `gconst` | Definition | константный процесс |
| `g_invertible` | Definition | обратимость germ: exists y, x·y~1 |
| `cofinal` | Definition | S истинно бесконечно часто (позитивно, конструктивно) |
| `undecided` | Definition | ★ неразрешённое различение: cofinal S ∧ cofinal not-S |
| `ind` | Definition | индикатор подмножества (1/0) |
| `osc` | Definition | осциллятор (+1 / −1) |
| `evens` | Definition | каноническое подмножество чётных |
| `cofinal_evens` | Lemma | чётные кофинальны |
| `cofinal_odds` | Lemma | нечётные кофинальны |
| `undecided_evens` | Lemma | evens — каноническое неразрешённое различение |
| `ind_complement_product_zero` | Lemma | ind S·ind not-S=0 поточечно |
| `ind_not_zero` | Lemma | cofinal S ⟹ ind S ≁ 0 |
| `undecided_zero_divisor` | Theorem | ★ форма ×: undecided ⟹ делитель нуля (произведение~0, оба множителя≠0) |
| `osc_true` | Lemma | osc S n = 1 при S n=true |
| `osc_false` | Lemma | osc S n = −1 при S n=false |
| `undecided_no_shadow` | Theorem | ★ форма +: undecided ⟹ осциллятор без константной тени |
| `undecided_non_unit` | Theorem | ★ форма кольцо: undecided ⟹ ind S необратим |
| `nonstandard_synthesis` | Theorem | ★ КАПСТОУН: один корень undecided ⟹ три формы (×/+/кольцо) |

**Key lemmas (deep):**

- **`nonstandard_synthesis`** - ★ ГРАНД-КАПСТОУН Части XVIII (genuine унифицирующая теорема): одна конъюнкция показывает, что ОДНО структурное свойство undecided S (и S, и not-S кофинальны — Фреше не различает «что велико») порождает ТРИ алгебраические формы role-limit-зазора: делитель нуля (мультипликативно), осциллятор-без-тени (аддитивно), необратимость (кольцо). Evens — лишь частный undecided. Это абстрагирование частных Evens-результатов (UltrafilterRoleLimit, StandardPart) к общему корню — настоящая унификация, не повтор. Спина капстоуна направления. _(capstone, synthesis, unification, one-root-three-forms, vein-E)_
- **`undecided`** - Конструктивное ядро всего файла: undecided определён ПОЗИТИВНО — cofinal S ∧ cofinal not-S («оба истинны бесконечно часто»), а НЕ через двойное отрицание ~cofinite (которое потребовало бы classic/DNE). Именно поэтому все три формы выводятся БЕЗ аксиомы classic — чистая Element-сторона, 0 аксиом. Это тонкий, но важный P4-ход: неразрешённость кодируется позитивно-конструктивно, не классически. Единственный role-limit (разрешение undecided через ультрафильтр) остаётся не-ассертированным. _(positive-definition, constructive, no-classic, frechet, undecided)_
- **`undecided_zero_divisor`** - Форма × единого корня: undecided S ⟹ ind S·ind not-S~0, но ни ind S, ни ind not-S не ~0. Обобщает zero_divisors_exist из GermInfinitesimal (там частный случай even/odd) до ПРОИЗВОЛЬНОГО undecided S. Показывает, что делитель нуля germ-кольца — не случайность чётности, а необходимое следствие любого неразрешённого Фреше-различения. Параллельно undecided_non_unit (кольцо) и undecided_no_shadow (+) дают три грани одного факта. _(zero-divisor, generalization, frechet, role-limit-form)_

**Uniqueness - score 4 (synthesis+observation).** Унифицирующий капстоун: ОДНО позитивно-конструктивное свойство undecided S (Фреше не решает «что велико») порождает ТРИ алгебраические формы role-limit-зазора — делитель нуля (×), осциллятор-без-тени (+), необратимость (кольцо) — БЕЗ аксиомы classic; Evens лишь частный случай.
> _Caveat:_ Это ЯВНО СИНТЕЗ/УНИФИКАЦИЯ — абстрагирование Evens-результатов (UltrafilterRoleLimit/StandardPart) к общему undecided, НЕ новые отдельные теоремы. Каждая из трёх форм по содержанию классична (делители нуля/необратимость кольца Фреше, осциллятор без предела). Genuine-вклад — что один корень даёт все три формы машинно; «исчисление=st» и трёхзначный вердикт — цитаты к файлам XVIII.

---

## #1902 - `src/nonstandard/RoleLimitIsP1Shadow.v` - score 3 (new-framing)

**Root of the arc: the role-limit seed `negb` = shadow of P1 self-membership; one Lawvere theorem yields Cantor AND Russell**

- **Topic.** Proves Lawvere's fixed-point theorem (point-surjective g forces every f:B->B to have a fixed point) and derives, from the single anti-fixed-point negb, both Cantor (no point-surjective nat -> (nat -> bool), i.e. 2^N uncountable) and Russell (no point-surjective membership, i.e. naive comprehension impossible = what P1 blocks).
- **Role.** Declared root (D) of the nonstandard arc's far side: one negb seed unifies counting (Cantor), membership (Russell/P1), measure (ultrafilter-prime, B1) and algebra (zero divisor, A1). Self-contained (no Require). Cites Core_ERR (russell_paradox_blocked), SeedDiagonalBridge (B2), ProcessDiagonal. Capstone-level framing file.
- **Counts.** Qed 6 / Admitted 0 / axioms 0
- **Imports.** (none — self-contained in Coq prelude: bool/negb/nat/f_equal)
- **E/R/R.** _Elements:_ Type X/B; bool и negb; предикат point_surjective; mem (членство X -> (X -> bool)). _Roles:_ negb = семя / анти-неподвижность; point_surjective = тотализация (сюръекция / компрегензия); Ловер = генератор no-go. _Rules:_ Ловер: point_surjective g ⟹ всякая f имеет неподвижную точку; negb b ≠ b ⟹ нет сюръекции (Кантор) и нет компрегензии (Рассел=P1). _P4:_ конструктивно (Ловер = явная диагональ h=λy.f(g y y), f_equal по точке x; negb b ≠ b — destruct b) ⟹ 0 аксиом. role-limit-семя negb = тень запрещённого самочленства; P1 ядра (нет x∈x) = его конструктивное укрощение на уровне членства.
- **Classical counterpart.** Lawvere's fixed-point theorem and its corollaries Cantor (no surjection onto the powerset) and Russell (no naive comprehension) are all classical (Lawvere 1969); the concrete ToS P1 (no x in x in the Level hierarchy, russell_paradox_blocked) lives in Core_ERR and is only CITED here. NEW is only the framing observation: that role-limit's seed `negb` is the shadow of forbidden self-membership, so Cantor and Russell are two instances of ONE Lawvere/negb root that P1 constructively tames.
- **Tags.** nonstandard, lawvere, diagonal, cantor, russell, P1, negb, role-limit, vein-E, synthesis

**Lemmas (7):**

| name | kind | role |
|---|---|---|
| `negb_no_fixpoint` | Lemma | negb b ≠ b — семя/анти-неподвижная точка (destruct b) |
| `point_surjective` | Definition | g : X -> (X -> B) точечно-сюръективна: всякая h есть g x |
| `lawvere` | Theorem | ★ Ловер: point_surjective g ⟹ всякая f:B->B имеет неподвижную точку (явная диагональ) |
| `no_fixpoint_no_pointsurjective` | Lemma | контрапозиция: f без неподвижной точки ⟹ нет точечно-сюръективной g |
| `cantor_uncountable` | Corollary | ★ Кантор: нет точечно-сюръективной ℕ → (ℕ → bool); 2^ℕ несчётно |
| `russell_no_comprehension` | Corollary | ★ Рассел: нет точечно-сюръективного mem; наивная компрегензия невозможна (= то, что укрощает P1) |
| `rolelimit_is_p1_shadow` | Theorem | ★ капстоун: Ловер ∧ negb≠ ∧ Кантор ∧ Рассел — один negb-корень |

**Key lemmas (deep):**

- **`lawvere`** - Подлинная теорема Ловера о неподвижной точке, машинно и без аксиом: диагональ h = λy.f(g y y) реализуется некоторым x (точечная сюръективность), и f_equal по точке x даёт g x x = f(g x x). Это извлечённый общий двигатель — Кантор и Рассел получаются как контрапозиции с f = negb, а не передоказываются. Классика (Lawvere 1969); ценность файла — что её корень = ОДНО семя negb. _(lawvere, fixed-point, diagonal, engine)_
- **`rolelimit_is_p1_shadow`** - Капстоун-наблюдение всей дальней стороны границы: ОДНА теорема Ловера + negb порождает Кантор (счёт) И Рассел (членство), а тот же negb (по цитате) даёт ультрафильтр-prime (B1) и делитель нуля (A1). Рассел = ровно то, что блокирует P1 (нет x∈x), поэтому role-limit-семя = тень запрещённого самочленства, а P1 ядра ToS = его конструктивное укрощение. Уровень — new-framing: каждый кирпич классичен, ново сведение в одну ось + связь с ToS-P1. _(synthesis, p1, negb, shadow, unification)_

**Uniqueness - score 3 (new-framing).** Role-limit-семя negb переосмыслено как тень запрещённого самочленства P1: одна теорема Ловера + negb даёт Кантор (счёт) и Рассел (членство), а P1 ядра ToS = его конструктивное укрощение; та же карта negb связывает меру (B1) и алгебру (A1).
> _Caveat:_ Ловер / Кантор / Рассел — КЛАССИКА (переинстанцированы, НЕ новые теоремы). ToS-конкретный P1 (нет x∈x) и russell_paradox_blocked — ЦИТАТА к Core_ERR (ядро не правится). Ультрафильтр-prime (B1) и делитель нуля (A1) — другие armы, лишь упомянуты. Genuine-новое = только обрамляющее наблюдение об одном negb-корне.

---

## #1903 - `src/nonstandard/SeedDiagonalBridge.v` - score 3 (new-framing)

**Bridge B2: `negb` as the common complement-structure generating three role-limit phenomena (Cantor / ultrafilter-prime / zero-divisor)**

- **Topic.** Takes the anti-fixed-point involution negb (the engine of Lawvere's diagonal, H71) and machine-derives three role-limit phenomena from negb b <> b: Cantor's no-surjection (uncountability), the ultrafilter-prime distinctness m S <> m(not S), and the complement zero-divisor ind S * ind(not S) ~ 0 over the germ ring.
- **Role.** Bridge node (B2) of the nonstandard arc: declared seed-supplier whose negb feeds the root RoleLimitIsP1Shadow (D) and the measure bridge SeedMeasureBridge (B1). Imports QArith/Arith/Lqa only and is not imported by other files (RoleLimitIsP1Shadow and SeedMeasureBridge do not import it); cites H71 FixedPointTaxonomy and ProcessDiagonal. Honesty-anchored: rejects 'undecided = diagonal'.
- **Counts.** Qed 6 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith Arith Lqa
- **E/R/R.** _Elements:_ bool и negb; множества nat→bool; is_uf_measure; ind / germ GProc (nat→Q). _Roles:_ negb = семя / анти-неподвижность; комплемент = flip; prime / zero-product / no-surjection = три проявления одного семени. _Rules:_ negb b ≠ b; Кантор (нет сюръекции ℕ→2^ℕ); prime m S ≠ m ¬S (ВЫВЕДЕНО из negb); ind S · ind ¬S ~ 0 (из negb-дизъюнктности). _P4:_ конструктивно (negb destruct; диагональ выписана явно; prime и zero-product выведены из negb_no_fixpoint, без classic) ⟹ 0 аксиом. ЧЕСТНО: НЕ «undecided = диагональ» (разные объекты — отвергнуто); negb = общая комплемент-структура, доказано порождающая три.
- **Classical counterpart.** Cantor's diagonal (no surjection nat -> 2^N), the complement-respecting ('prime') property of a two-valued ultrafilter (Stone), and the indicator zero-divisor are each standard; NEW is only proving constructively that the single anti-fixed-point involution `negb` GENERATES all three (logic/count, measure, algebra), tying the H71 diagonal to B1 (measure) and A1 (algebra) through one map — explicitly REFUSING the false label 'undecided = diagonal'.
- **Tags.** nonstandard, negb, diagonal, cantor, ultrafilter, zero-divisor, bridge, role-limit, vein-E, synthesis
- **Notes.** DRIFT: STATUS header says '7 Qed', actual Qed. count = 6 (одна из 5 веток капстоуна — это Definition, не Qed). Catalogued with actual 6. 15.12.2026 (аудит тома, Часть XIX, 357-а; только шапка): одно условие для всех граней, в обе стороны, — `OneSeedFourFaces.v`.

**Lemmas (12):**

| name | kind | role |
|---|---|---|
| `negb_no_fixpoint` | Lemma | negb b ≠ b — семя диагонали/Кантора/Рассела/halting (destruct b) |
| `negb_invol` | Lemma | negb (negb b) = b — инволюция (комплемент дважды = тождество) |
| `cantor_no_surjection` | Lemma | ★ арм 1 (счёт): диагональ d=λk.negb(e k k) отличается от каждой строки ⟹ нет сюръекции ℕ→2^ℕ |
| `is_uf_measure` | Definition | ультрафильтр как 2-значная комплемент-уважающая мера (реплик. из B1) |
| `uf_complement_distinct` | Lemma | ★ арм 2 (мера): m S ≠ m ¬S — ВЫВЕДЕНО из negb b ≠ b (prime ультрафильтра) |
| `GProc` | Definition | germ-процесс nat→Q (реплик.) |
| `geq` | Definition | Фреше-эквивалентность: совпадение на коконечном хвосте |
| `gmul` | Definition | поточечное произведение germ-процессов |
| `gconst` | Definition | постоянный germ-процесс |
| `ind` | Definition | индикатор множества S как germ-процесс (1/0) |
| `complement_product_zero` | Lemma | ★ арм 3 (алгебра): ind S · ind ¬S ~ 0 — negb-дизъюнктность даёт делитель нуля |
| `seed_diagonal_bridge` | Theorem | ★ капстоун: одно семя negb — три role-limit-явления + инволюция |

**Key lemmas (deep):**

- **`seed_diagonal_bridge`** - Капстоун-мост: ОДНА анти-неподвижная карта negb машинно порождает ТРИ role-limit-явления — Кантор (нет сюръекции ℕ→2^ℕ), prime ультрафильтра (m S ≠ m ¬S), делитель нуля (ind S · ind ¬S ~ 0) — связывая H71 (диагональ) ↔ B1 (мера) ↔ A1 (алгебра) через одну карту. Genuine именно потому, что это ВЫВОД (три арма доказаны из negb_no_fixpoint), а НЕ ярлык: файл явно отвергает ложное «undecided = диагональ» (разные объекты). _(negb, bridge, three-arms, synthesis, honesty)_
- **`uf_complement_distinct`** - Арм меры: prime-свойство ультрафильтра m S ≠ m ¬S выведено напрямую из negb b ≠ b через комплемент-уважение (m ¬S = negb (m S)). Показывает, что 2-значная мера наследует анти-неподвижность negb — множество и его дополнение никогда не имеют одну меру. Классический факт (Stone), но здесь подан как инстанс того же negb, что в Канторе. _(measure, ultrafilter, prime, negb)_

**Uniqueness - score 3 (new-framing).** Машинно доказано, что одна анти-неподвижная инволюция negb порождает три role-limit-явления (Кантор-несчётность, prime ультрафильтра, делитель нуля), связывая логику/счёт ↔ меру ↔ алгебру через одну карту; честно отвергает ложное отождествление undecided=диагональ.
> _Caveat:_ Каждое из трёх явлений классично (диагональ Кантора, prime-ультрафильтр/Stone, индикатор-делитель). Ново — обрамление «одно семя negb» как ВЫВОД, а не ярлык. H71 и ProcessDiagonal лишь цитируются. STATUS-заголовок завышает: 7 Qed против фактических 6 (drift).

---

## #1904 - `src/nonstandard/SeedMeasureBridge.v` - score 3 (new-framing)

**Bridge B1: undecided set = what the two-valued Frechet premeasure leaves undetermined; ultrafilter (= two-valued FA measure) resolves it**

- **Topic.** Defines cofinite/finite/cofinal/undecided sets and proves (only the forward direction, constructively) that an undecided S is neither cofinite nor finite — so the canonical two-valued Frechet premeasure fixes neither 1 nor 0 — while any two-valued complement-respecting (ultrafilter) measure is prime and thus totalizes the open case. Evens is the canonical witness.
- **Role.** Measure node (B1) of the nonstandard arc: receives the negb seed from SeedDiagonalBridge (B2), supplies the measure face of the one-object filter=measure=algebra picture. Imports Arith/Lia only (SeedDiagonalBridge is not imported) and is imported by nonstandard.UltrafilterMeasure; cites A1 (UnitZeroDivisorBoundary), synthesis XVIII, Stone. Honesty-anchored: naive non-measurability bridge rejected.
- **Counts.** Qed 10 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Arith Lia
- **E/R/R.** _Elements:_ множества nat→bool; cofinite / finite / cofinal / undecided; is_uf_measure; evens. _Roles:_ undecided = неопределённость 2-знач. премеры; uf-мера = тотализация (ультрафильтр); cofinite / finite = определённые премерой. _Rules:_ undecided S ⟹ ~cofinite S ∧ ~finite S; uf-мера прайм (m S = 1 ∨ m ¬S = 1); forced на cofinite/finite, free на undecided. _P4:_ конструктивно (undecided определён ПОЗИТИВНО как cofinal S ∧ cofinal ¬S, поэтому → направление без classic) ⟹ 0 аксиом. ЧЕСТНО: обратное (undetermined ⟹ undecided) нужен classic/DNE; density-1/2 = вещ. мера (Element); ровно 2-значная uf-мера = role-limit (AC, НЕ ассертим); наивный мост «undecided↔неизмеримое» отвергнут (Evens — контрпример).
- **Classical counterpart.** The identification 'ultrafilter = two-valued finitely-additive measure' (Stone) and the Frechet (cofinite/finite) premeasure are standard; NEW is only the framing that an undecided set is exactly what the canonical two-valued Frechet premeasure leaves undetermined, with the honest correction that the naive 'undecided <-> non-measurable' bridge is FALSE (Evens is density-1/2-measurable).
- **Tags.** nonstandard, ultrafilter, measure, frechet, undecided, stone, no-AC, role-limit, new-framing
- **Notes.** 15.12.2026 (аудит тома, Часть XIX, 357-а; только шапка): `is_uf_measure` меньше ультрафильтра; полное определение — `UltrafilterMeasure.v`.

**Lemmas (16):**

| name | kind | role |
|---|---|---|
| `cofinite` | Definition | S истинно на всём хвосте (Фреше-премера ↦ 1) |
| `finite` | Definition | S ложно на всём хвосте (Фреше-премера ↦ 0) |
| `cofinal` | Definition | S истинно бесконечно часто (позитивно, конструктивно) |
| `undecided` | Definition | ★ и S, и ¬S истинны бесконечно часто (Фреше не решает) |
| `evens` | Definition | чётные — каноническое неразрешённое множество |
| `is_uf_measure` | Definition | ультрафильтр как 2-знач. мера: содержит ℕ, прайм, монотонна (Stone) |
| `cofinal_evens` | Lemma | чётные бесконечно часто (свидетель 2N) |
| `cofinal_odds` | Lemma | нечётные бесконечно часто (свидетель 2N+1) |
| `undecided_evens` | Lemma | Evens — undecided (семя) |
| `undecided_not_cofinite` | Lemma | undecided S ⟹ S не коконечно (премера не ↦ 1) |
| `undecided_not_finite` | Lemma | undecided S ⟹ S не конечно (премера не ↦ 0) |
| `undecided_premeasure_undetermined` | Lemma | ★ undecided S ⟹ 2-знач. Фреше-премера оставляет S неопределённым (ни 1, ни 0) |
| `evens_premeasure_undetermined` | Lemma | анкер: премера не определяет Evens |
| `uf_measure_prime` | Lemma | ★ 2-знач. uf-мера прайм: ровно одно из S, ¬S имеет меру 1 |
| `uf_measure_resolves_undecided` | Theorem | ★ uf-мера разрешает undecided S — выбор role-limit |
| `seed_measure_bridge` | Theorem | ★ капстоун: undecided → премера-undetermined; uf-мера resolves; один объект — фильтр/мера/алгебра |

**Key lemmas (deep):**

- **`undecided_premeasure_undetermined`** - Ядро моста, доказано конструктивно благодаря ПОЗИТИВНОМУ определению undecided (cofinal S ∧ cofinal ¬S): прямое противоречие cofinal с eventually-true/false даёт ~cofinite ∧ ~finite без classic. Это Element-сторона честности — только → направление; обратное undetermined ⟹ undecided требует classic/DNE и явно НЕ доказывается. Стандартное содержание (Фреше-фильтр), ценность — точная формулировка undecided как недоопределённости премеры. _(undecided, premeasure, frechet, constructive, directional)_
- **`uf_measure_resolves_undecided`** - role-limit-сторона: любая 2-значная комплемент-уважающая мера (= ультрафильтр, Stone) прайм, поэтому тотализует то, что Фреше-премера оставила открытым — m S = 1 ∨ m ¬S = 1. Честно: СУЩЕСТВОВАНИЕ нетривиальной такой меры = фрагмент AC и НЕ ассертится (лемма условна на is_uf_measure m). Это даёт «один объект, три вида»: фильтр (undecided) / мера (ультрафильтр) / алгебра (делитель нуля A1). _(ultrafilter, prime, resolve, AC, role-limit)_

**Uniqueness - score 3 (new-framing).** Undecided множество переосмыслено как ровно то, что каноническая 2-значная Фреше-премера оставляет неопределённым, а ультрафильтр (= 2-знач. FA-мера, Stone) его тотализует; объединяет фильтр/меру/алгебру в один объект.
> _Caveat:_ ultrafilter=2-значная мера (Stone) и Фреше-премера — КЛАССИКА; ново только обрамление undecided↔премера. Честные пробелы: обратное направление нужен classic; существование uf-меры = AC (не ассертим); наивный мост undecided↔неизмеримое ОТВЕРГНУТ (Evens density-1/2 — контрпример). A1/синтез XVIII — цитаты.

---

## #1905 - `src/nonstandard/StandardPart.v` - score 3 (new-framing)

**Standard part (shadow) as a PARTIAL function: total on convergent (Element), undefined on bounded-divergent (role-limit); witness alt=(-1)^n**

- **Topic.** Defines convergence/Cauchy/bounded two-sidedly over germ processes nat->Q and proves the shadow is unique where it exists (L5 determinism) and total on constants, but the oscillator alt(n)=(-1)^n is bounded yet not Cauchy and has NO shadow — mod 'Evens big' its shadow is 1, mod 'Odds big' it is -1 (two incompatible values => ultrafilter/role-limit). Bridges alt = even_ind - odd_ind to the zero-divisor.
- **Role.** Part XVIII Batch A file (after GermInfinitesimal, UltrafilterRoleLimit): supplies the additive face (no shadow) of the same Evens/Odds split whose multiplicative face is the zero-divisor. Imports QArith/Arith/Lqa; cites UltrafilterRoleLimit, GermInfinitesimal, CauchyReal, RoleLimitLadder.
- **Counts.** Qed 12 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith Arith Lia Lqa
- **E/R/R.** _Elements:_ GProc = nat→Q; converges / is_cauchy / bounded (двусторонние, чисто линейные lra); alt = (−1)ⁿ; even_ind / odd_ind; gconst. _Roles:_ germ = процесс; тень = роль-стандартное-значение; сходимость = роль-Коши; alt = роль-осциллятор / свидетель. _Rules:_ st однозначна где есть (L5-детерминизм); тотальна на сходящихся (Element), нет на огранич.-расходящихся (role-limit); alt — два несовместимых значения тени ±1; alt = even_ind − odd_ind. _P4:_ всё конечно-глубинно по координате (Element); единственный role-limit — тень огранич.-расходящегося (выбор подпоследовательности / ультрафильтр), НЕ ассертим, ибо у alt два значения. Двусторонняя сходимость выбрана сознательно (линейна, lra, без Qabs). st в RealProcess для общего Коши-germ = цитата к CauchyReal.
- **Classical counterpart.** The standard part (shadow) st of nonstandard analysis is total on finite hyperreals precisely BECAUSE an ultrafilter picks the subsequential limit (Robinson NSA); over Q-Cauchy the general st-into-RealProcess is CauchyReal.v's business (cited). NEW is only the framing: st is a PARTIAL function whose partiality (no shadow for the bounded-divergent oscillator alt) IS the finitization boundary H1 in 'shadow' form, plus the machine bridge alt = even_ind - odd_ind to the zero-divisor.
- **Tags.** nonstandard, standard-part, shadow, infinitesimal, partial-function, ultrafilter, evens-odds, role-limit, H1, new-framing
- **Notes.** 15.12.2026 (аудит тома, Часть XIX, 357-а; только шапка): речь о рациональной тени; три случая тени — `GermRing.v`.

**Lemmas (23):**

| name | kind | role |
|---|---|---|
| `GProc` | Definition | germ-процесс nat→Q |
| `converges` | Definition | сходимость к рац. L (двусторонне: −eps < xₙ−L < eps) |
| `has_shadow` | Definition | у x есть тень: ∃ L, converges x L |
| `is_cauchy` | Definition | свойство Коши (двусторонне) |
| `bounded` | Definition | ограниченность (двусторонне) |
| `alt` | Definition | ★ осциллятор alt(n) = (−1)ⁿ — канонический свидетель |
| `even_ind` | Definition | индикатор чётных (1 на чётных) |
| `odd_ind` | Definition | индикатор нечётных (1 на нечётных) |
| `gconst` | Definition | постоянный процесс |
| `geq_on_evens` | Definition | равенство на хвосте ВНУТРИ чётных (= «Evens велико») |
| `geq_on_odds` | Definition | равенство на хвосте ВНУТРИ нечётных (= «Odds велико») |
| `small_two_sided` | Lemma | зажим: окрестность 0 для всех eps ⟹ значение нуль (lra) |
| `shadow_unique` | Lemma | ★ тень единственна (стандартная часть корректно определена где есть, L5) |
| `const_has_shadow` | Lemma | Element: константы имеют тень |
| `alt_even` | Lemma | alt n = 1 на чётных |
| `alt_odd` | Lemma | alt n = −1 на нечётных |
| `alt_bounded` | Lemma | alt ограничен: −1 ≤ alt n ≤ 1 |
| `alt_not_cauchy` | Lemma | alt НЕ Коши (соседние чёт/нечёт отличаются на 2) |
| `no_shadow_for_alt` | Lemma | ★★ alt НЕ имеет тени (L должна лежать и в (0,2), и в (−2,0)) |
| `alt_shadow_mod_evens` | Lemma | ★ mod «Evens велико» тень alt = 1 |
| `alt_shadow_mod_odds` | Lemma | ★ mod «Odds велико» тень alt = −1 |
| `alt_decomp` | Lemma | ★ машинный мост: alt = even_ind − odd_ind (аддитивный след того же раскола, что делитель нуля) |
| `standard_part_summary` | Theorem | ★ капстоун: единственность + тень констант + полная частичность на alt |

**Key lemmas (deep):**

- **`no_shadow_for_alt`** - Главный role-limit-результат: осциллятор alt = (−1)ⁿ ограничен, но не имеет тени — предполагаемое L при eps=1 обязано лежать одновременно в (0,2) (из чётных значений +1) и в (−2,0) (из нечётных −1), что противоречиво (lra). Это конкретный машинный свидетель того, что st ЧАСТИЧНА, а частичность = граница финитизации H1 в форме «тень»: bounded-divergent требует внешнего выбора подпоследовательности. _(shadow, role-limit, oscillator, partiality, H1)_
- **`alt_decomp`** - Машинный мост к UltrafilterRoleLimit: alt = even_ind − odd_ind, т.е. осциллятор без тени = РАЗНОСТЬ тех же двух индикаторов, чьё ПРОИЗВЕДЕНИЕ — делитель нуля. Один и тот же неразрешённый раскол Evens/Odds проявляется дважды — аддитивно (нет тени) и мультипликативно (делитель нуля). Та же граница в двух алгебраических формах — это и есть genuine-связка файла. _(bridge, decomposition, evens-odds, zero-divisor, synthesis)_
- **`shadow_unique`** - Element-сторона / L5-детерминизм: где тень существует, она единственна (два предела сходящегося процесса равны через зажим small_two_sided на L1−L2). Стандартная единственность предела, поданная как корректная определённость стандартной части на сходящихся; контраст к частичности на alt. _(uniqueness, L5, convergence, element)_

**Uniqueness - score 3 (new-framing).** Стандартная часть (тень) подана как ЧАСТИЧНАЯ функция над germ-процессами: тотальна и единственна на сходящихся (Element), не определена на ограниченно-расходящемся alt (role-limit, два несовместимых значения ±1), с машинным мостом alt = even_ind − odd_ind к делителю нуля.
> _Caveat:_ st нонстандартного анализа и его тотальность через ультрафильтр — КЛАССИКА (Robinson); st-в-RealProcess для общего Коши-germ = ЦИТАТА к CauchyReal (не передоказывается). Ново только обрамление частичности как границы H1 + аддитивно-мультипликативный мост. Финитно/конкретно: один свидетель alt.

---

## #1906 - `src/nonstandard/UltrafilterRoleLimit.v` - score 4 (synthesis+observation)

**Machine certificate: ultrafilter = role-limit, not Element-truth — germ ring not a field + localized non-canonical resolution**

- **Topic.** Over the replicated Frechet germ ring Q^N/Frechet proves even_ind*odd_ind ~ 0, then the no-go (even_ind is non-zero but non-invertible, so the ring is NOT a field), then LOCALIZES the whole obstruction to one undecided set: declaring 'Evens big' makes even_ind a unit (its own inverse), declaring 'Odds big' makes it zero — one element, two opposite fates => non-canonical => role-limit.
- **Role.** Anchor file of the nonstandard arc (Part XVIII Batch A): extracts the ontological verdict from GermInfinitesimal's zero_divisors_exist. Feeds StandardPart (same Evens/Odds split) and the seed bridges. Imports QArith/Arith/Lqa only: the germ ring is replicated from GermInfinitesimal, not imported, and neither StandardPart nor the seed bridges import this file; cites GermInfinitesimal, RoleLimitLadder, ZFCAxiomLedger, Henson-Keisler.
- **Counts.** Qed 8 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith Arith Lia Lqa
- **E/R/R.** _Elements:_ GProc = nat→Q; even_ind / odd_ind; geq (Фреше), geq_on_evens / geq_on_odds (уточн. фильтры); gmul / gconst. _Roles:_ even_ind = роль-индикатор Evens; обратимость = роль-единица; фильтр = роль-решатель; ультрафильтр = тотальный решатель (role-limit); делитель нуля = роль-препятствие / след. _Rules:_ germ-кольцо Фреше НЕ поле (∃ ненулевой необратимый); препятствие = Evens; mod Evens — единица, mod Odds — нуль. _P4:_ всё конечно-глубинно по координате ⟹ Element; единственный role-limit — тотальное решение (ультрафильтр), НЕ ассертим: предъявляем необходимость (no-go) и неканоничность (два разрешения). ЧЕСТНО: консервативность Хенсона–Кейслера и общий no-go = цитаты/экстраполяция; доказано для КАНОНИЧЕСКОЙ конструкции Фреше.
- **Classical counterpart.** The germ ring Q^N/Frechet having zero divisors (so not a field), the ultrafilter completing it to a field, and the Henson-Keisler conservativity of the *R product are all classical NSA; NEW is only recasting the zero divisor as a MACHINE CERTIFICATE of the absent ultrafilter — proving the obstruction localizes to exactly one undecided set (Evens) whose two free resolutions (unit vs zero) are non-canonical => verdict 'ultrafilter = role-limit'.
- **Tags.** nonstandard, ultrafilter, germ-ring, zero-divisor, not-field, evens-odds, role-limit, no-AC, vein-C, synthesis
- **Notes.** 15.12.2026 (аудит тома, Часть XIX, 357-а; только шапка): цена свободного ультрафильтра снизу — WLPO (`UltrafilterMeasure.v`); «строго выше лестницы» не доказано. 21.12.2026 (аудит тома, вопрос 473): только шапка — «выше лестницы LLPO, WLPO, LPO» названо сведением из литературы; в файле доказаны оценки снизу.

**Lemmas (17):**

| name | kind | role |
|---|---|---|
| `GProc` | Definition | germ-процесс nat→Q (реплик. из GermInfinitesimal) |
| `gmul` | Definition | поточечное произведение |
| `gconst` | Definition | постоянный germ-процесс |
| `geq` | Definition | Фреше-эквивалентность (совпадение на коконечном хвосте) |
| `g_invertible` | Definition | обратимость mod Фреше: ∃ обратный |
| `even_ind` | Definition | индикатор чётных (тот же делитель нуля, что в GermInfinitesimal) |
| `odd_ind` | Definition | индикатор нечётных |
| `geq_on_evens` | Definition | равенство на хвосте ВНУТРИ чётных (= «Evens велико») |
| `geq_on_odds` | Definition | равенство на хвосте ВНУТРИ нечётных (= «Odds велико») |
| `even_times_odd_zero` | Lemma | анкер: even_ind · odd_ind ~ 0 (поточечно ноль) |
| `even_ind_not_zero` | Lemma | even_ind ≁ 0 mod Фреше (значение 1 на каждой чётной точке хвоста) |
| `even_ind_not_invertible` | Lemma | ★★ NO-GO-ядро: even_ind необратим (обратный = 1/0 на нечётных) |
| `germ_ring_not_field` | Theorem | ★ germ-кольцо Фреше НЕ поле: ∃ ненулевой необратимый |
| `even_ind_invertible_mod_evens` | Lemma | ★ mod «Evens велико» even_ind = единица (сам себе обратный) |
| `even_ind_zero_mod_odds` | Lemma | ★ mod «Odds велико» тот же even_ind = нуль |
| `ultrafilter_decision_required` | Theorem | ★ неканоничность: один элемент — единица при Evens, нуль при Odds |
| `ultrafilter_role_limit_summary` | Theorem | ★ капстоун-вердикт: no-go + локализация + неканоничность = role-limit |

**Key lemmas (deep):**

- **`germ_ring_not_field`** - Машинное no-go: even_ind ненулевой mod Фреше (значение 1 на чётном хвосте), но необратим — обратный был бы 1/even_ind = 1/0 на нечётных индексах (свидетель n=2N+1 даёт 0·y=1, ложь). Значит germ-кольцо ℚ^ℕ/Фреше не поле. Классический факт (germ ring has zero divisors), но здесь подан как сертификат ОТСУТСТВУЮЩЕГО ультрафильтра, а не курьёз. _(no-go, germ-ring, not-field, zero-divisor)_
- **`ultrafilter_decision_required`** - Сердце вердикта: ВСЁ препятствие локализуется в одно неразрешённое множество Evens. Объяви «Evens велико» — even_ind становится единицей (even_ind·even_ind=1 на чётных); объяви «Odds велико» — тот же even_ind становится нулём. Один элемент, две противоположные судьбы от свободного решения ⟹ канонического значения НЕТ ⟹ ультрафильтр лежит на role-limit-стороне (фрагмент AC, строго НАД лестницей LLPO⊏WLPO⊏LPO). Genuine-перевод концептуального вердикта в машинную локализацию. _(localization, non-canonical, evens-odds, role-limit, AC)_
- **`ultrafilter_role_limit_summary`** - Капстоун, собирающий три кирпича: no-go (не поле) + локализация (препятствие = Evens) + неканоничность (Evens→единица, Odds→нуль). Делитель нуля = машинный СЛЕД отсутствующего ультрафильтра. Файл явно НЕ опровергает аксиому ультрафильтра (консистентна, независима в ZF) — он предъявляет ровно то препятствие, которое она латает, и доказывает неканоничность латания. _(capstone, verdict, role-limit, honesty)_

**Uniqueness - score 4 (synthesis+observation).** Делитель нуля germ-кольца Фреше переведён в машинное СВИДЕТЕЛЬСТВО того, что ультрафильтр = role-limit, а не Element-истина: no-go (не поле) + локализация всего препятствия в одно неразрешённое множество Evens + неканоничность его разрешения (единица mod Evens, нуль mod Odds).
> _Caveat:_ germ-кольцо с делителями нуля, ультрафильтр-как-поле-пополнение и консервативность *ℝ (Хенсон–Кейслер) — КЛАССИКА NSA. Консервативность и общий «никакой выбор-свободный фактор ℚ^ℕ не поле» = ЦИТАТЫ/честная экстраполяция (доказано лишь для канонической конструкции Фреше). СУЩЕСТВОВАНИЕ ультрафильтра (AC) НЕ ассертится и НЕ опровергается. Ново — машинная локализация + вердикт, не теорема NSA.

---

## #1907 - `src/nonstandard/UndecidedHierarchy.v` - score 3 (new-framing)

**The far side of the boundary is GRADED, not binary: membership (Turing) axis vs magnitude (LPO) axis**

- **Topic.** Over nat->bool sets, separates two undecidability axes — membership (is n in S, Turing) and magnitude (is S 'large', LPO) — and proves every nat->bool set has decidable membership while evens is undecided-in-magnitude (cofinal both ways) and singleton {0} is finite; so role-limit-ness of evens lives in the TOTALISATION, not the set.
- **Role.** C-direction refinement of the nonstandard boundary arc: shows the role-limit (far) side is stratified into rungs Element (singleton) < LPO-rung (evens) < Turing-rung (halting). Imports only Stdlib (Arith/Lia); the Turing rung is CITED to cs/HaltingRoleLimit, not formalized here. Neighbour of H69 (LPO ladder).
- **Counts.** Qed 6 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Arith Lia
- **E/R/R.** _Elements:_ множества nat->bool (cofinite/finite/cofinal/undecided); decidable_pred (sumbool в Type); конкретные evens=Nat.even, singleton=Nat.eqb 0. _Roles:_ членство = axis-1 (Тьюринг-ось разрешимости); величина = axis-2 (LPO-ось, велико/мало); рунг = глубина role-limit на дальней стороне границы. _Rules:_ nat->bool ⟹ разрешимое членство (destruct (S n)); evens = разрешимо поэлементно, но undecided величина (cofinal в обе стороны); singleton = разрешимо + конечно (величина решена). _P4:_ конструктивно (decidable_pred даётся явным destruct; singleton finite предъявлен явно) ⟹ 0 аксиом. ЧЕСТНО: Тьюринг-рунг (halting, неразрешимое членство) — ЦИТАТА, ибо non-computable nat->Prop нельзя предъявить в Coq; genuine = LPO-анкор (role-limit при разрешимом членстве) + наблюдение градации двух фронтиров.
- **Classical counterpart.** The membership/value distinction is classical recursion theory: a decidable predicate (nat->bool) can still have an undecidable totalisation — the canonical instance is LPO (Limited Principle of Omniscience, Bishop), the constructively-unprovable 'is this sequence eventually 0 / infinitely often 1', distinct from Turing-undecidability of halting. NEW is only re-casting these two known frontiers as a STRATIFIED 'far side' of the ToS finitization boundary (membership=Turing axis vs magnitude=LPO axis) and the anchor observation that evens has decidable membership yet undecided magnitude.
- **Tags.** nonstandard, lpo, role-limit, membership-vs-magnitude, stratification, finitization-boundary, P4, constructive
- **Notes.** 15.12.2026 (аудит тома, Часть XIX, 357-а; только шапка): LPO_ω — цена вопроса о всех множествах, не о чётных; величина и членство — разные оси.

**Lemmas (13):**

| name | kind | role |
|---|---|---|
| `cofinite` | Definition | S кофинитно: ∃N, на хвосте S n = true |
| `finite` | Definition | S конечно = дополнение кофинитно |
| `cofinal` | Definition | S кофинально: ∀N ∃n≥N, S n = true (позитивно, бесконечно часто) |
| `undecided` | Definition | S undecided = S и дополнение оба кофинальны (величина не решена) |
| `decidable_pred` | Definition | axis-1: P : nat->Prop разрешим поэлементно (sumbool в Type) |
| `evens` | Definition | evens n = Nat.even n — LPO-анкор (разрешимое членство, undecided величина) |
| `singleton` | Definition | singleton n = Nat.eqb n 0 — Element-анкор (конечная величина) |
| `bool_pred_decidable` | Lemma | ★ всякое nat->bool множество имеет разрешимое членство (axis-1 ниже границы) |
| `cofinal_evens` | Lemma | evens кофинально (свидетель 2N, Nat.even_add_mul_2) |
| `cofinal_odds` | Lemma | дополнение evens кофинально (свидетель 2N+1) |
| `undecided_evens` | Lemma | ★ evens — undecided ВЕЛИЧИНА (LPO-рунг): обе стороны кофинальны |
| `singleton_finite` | Lemma | ★ singleton {0} конечно — Element (величина решена: мало) |
| `undecided_hierarchy` | Theorem | ★ капстоун: undecided evens /\ finite singleton — два фронтира LPO ⊏ Тьюринг |

**Key lemmas (deep):**

- **`bool_pred_decidable`** - Axis-1 фундамент: ЛЮБОЕ nat->bool множество разрешимо поэлементно (тривиальный destruct (S n) с reflexivity/discriminate). Конструктивно, 0 аксиом. Смысл не в трудности (её нет), а в том, что он фиксирует Тьюринг-ось НИЖЕ границы для всех bool-предикатов — тем самым изолируя, что вся role-limit-ность evens приходит со ВТОРОЙ оси (величина), а не с членства. Это разделяющий шаг для всего файла. _(decidable, membership-axis, constructive)_
- **`undecided_evens`** - Генуинный анкер: evens имеет РАЗРЕШИМОЕ членство (Nat.even вычислима, bool_pred_decidable), НО undecided величину — и evens, и нечётные кофинальны, так что Фреше-мера «велико ли» не решается. Это и есть LPO-рунг: классически = LPO (Бишоп), конструктивно непровабельный принцип всеведения. Ключевое наблюдение: role-limit-ность НЕ в множестве (оно вычислимо), а в ТОТАЛИЗАЦИИ. Честно: LPO — известный конструктивный водораздел; ново лишь его размещение как промежуточного рунга между Element и Тьюрингом. _(lpo, totalisation, role-limit, anchor)_
- **`undecided_hierarchy`** - Капстоун-наблюдение (0 аксиом): дальняя сторона границы финитизации НЕ бинарна, а стратифицирована — Element (singleton, конечная величина) ⊏ LPO-рунг (evens, разрешимое членство + undecided величина) ⊏ Тьюринг-рунг (halting, неразрешимое членство, цитата cs/HaltingRoleLimit). evens и singleton различает ВЕЛИЧИНА, не членство. Уровень — new-framing: оба фронтира (LPO и Тьюринг) классичны; ново их сведение в одну градуированную ось role-limit-глубины. Тьюринг-рунг здесь не формализован (non-computable предикат нельзя предъявить в Coq). _(stratification, two-frontiers, capstone, new-framing)_

**Uniqueness - score 3 (new-framing).** Дальняя (role-limit) сторона границы финитизации стратифицирована по тому, ГДЕ живёт неразрешимость: членство (Тьюринг) vs величина (LPO); машинный анкор — evens разрешимо поэлементно, но undecided в величине, так что role-limit-ность в тотализации, а не в множестве.
> _Caveat:_ Оба фронтира классичны: LPO — известный конструктивный принцип (Бишоп), Тьюринг-неразрешимость halting стандартна. Ново только обрамление-градация. Тьюринг-рунг здесь НЕ доказан, а ЦИТИРУЕТСЯ (cs/HaltingRoleLimit; non-computable nat->Prop нельзя предъявить конструктивно в Coq). Genuine-вклад = LPO-анкор + наблюдение двух фронтиров; всё конечно/конструктивно над nat->bool.

---

## #1908 - `src/nonstandard/UnitZeroDivisorBoundary.v` - score 3 (new-framing)

**The finitization boundary = INVERTIBILITY in the germ ring: unit <-> eventually-nonzero (Element), zero-divisor <-> zero-set cofinal (role-limit)**

- **Topic.** In the germ ring Q^N/Frechet, characterizes both poles of invertibility constructively: x is a unit <-> eventually non-zero (inverse = 1/x on the tail), x is a zero-divisor <-> its zero-set is cofinal (witness = indicator of the zero-set); anchors with delta=1/(n+1) a unit and even_ind a zero-divisor.
- **Role.** A1-direction root of the nonstandard 'generating structure of the boundary' arc: extracts the algebraic floor that Element side = units, role-limit side = zero-divisors (undecided). Imports only Stdlib (QArith/ZArith/Arith/Lqa). The link 'Element = atlas units (det +-1 = unit of SL2(Z))' is a CITATION (bridge A2); 'deciding the pole = LPO/halting' is an OBSERVATION (cs/ScaleFlowUndecidable).
- **Counts.** Qed 11 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith ZArith Arith Lia Lqa
- **E/R/R.** _Elements:_ germ-кольцо GProc=nat->Q (geq=в-конце-равны, gmul, gconst); полюса g_unit/g_zero_divisor; позитивные eventually_nonzero/cofinal_nz/cofinal_z; анкеры delta=1/(n+1), even_ind=индикатор чётных. _Roles:_ обратимость = Element-маркер (терминирует, /x на хвосте); необратимость = role-limit-маркер; нуль-множество = носитель неразрешённости (его конечность/кофинальность решает полюс). _Rules:_ L5: unit_iff (единица ⟺ в-конце-ненулев); zero_divisor_iff (делитель ⟺ нуль-множество кофинально); delta единица (всюду ненулева), even_ind делитель (нуль на нечётных, кофинально). _P4:_ конструктивно: единица строит ЯВНЫЙ обратный fun n => /x n; делитель использует ПОЗИТИВНЫЙ cofinal (бесконечно часто, не двойное отрицание) + Qmult_integral; индикатор нуль-множества предъявлен явно ⟹ 0 аксиом, classic не нужен. Единственный role-limit — undecided нуль-множество — НЕ ассертируется.
- **Classical counterpart.** The germ ring Q^N/Frechet (functions mod eventual agreement) is the classical reduced-power / Robinson-NSA construction; the fact that a unit <-> eventually non-zero and a zero-divisor <-> zero-set cofinal is standard ring theory of that ring. NEW is only mapping invertibility's two poles onto the ToS finitization boundary (unit=Element side / atlas det +-1, zero-divisor=role-limit/undecided side) and the constructive (classic-free) positive-cofinal proof of both characterizations.
- **Tags.** nonstandard, germ-ring, unit, zero-divisor, invertibility, finitization-boundary, infinitesimal, constructive, P4
- **Notes.** 15.12.2026 (аудит тома, Часть XIX, 357-а; только шапка): цена вопроса «единица или делитель нуля» для всех ростков — ровно LPO_ω (`GermDichotomy.v`), не задача об остановке.

**Lemmas (23):**

| name | kind | role |
|---|---|---|
| `GProc` | Definition | germ-носитель: nat->Q |
| `geq` | Definition | равенство germ'ов: ∃N, на хвосте x n == y n (по модулю Фреше) |
| `gmul` | Definition | поточечное умножение germ'ов |
| `gconst` | Definition | константный germ |
| `g_unit` | Definition | единица: ∃y, gmul x y ~ gconst 1 (обратим) |
| `eventually_nonzero` | Definition | ∃N, на хвосте x n ≠ 0 |
| `cofinal_nz` | Definition | позитивно: ∀N ∃n≥N, x n ≠ 0 (кофинально-ненулев) |
| `cofinal_z` | Definition | позитивно: ∀N ∃n≥N, x n = 0 (нуль-множество кофинально) |
| `g_zero_divisor` | Definition | делитель нуля: ∃y кофинально-ненулев с gmul x y ~ 0 |
| `eventually_nonzero_unit` | Lemma | ⟸: в-конце-ненулев ⟹ единица (обратный = /x на хвосте, Qmult_inv_r) |
| `unit_eventually_nonzero` | Lemma | ⟹: единица ⟹ в-конце-ненулев (иначе 0=1 на нуле) |
| `unit_iff_eventually_nonzero` | Lemma | ★ ЕДИНИЦА ⟺ в конце ненулевой |
| `cofinal_z_zero_divisor` | Lemma | ⟸: нуль-множество кофинально ⟹ делитель (свидетель = индикатор нуль-множества) |
| `zero_divisor_cofinal_z` | Lemma | ⟹: делитель ⟹ нуль-множество кофинально (Qmult_integral на y≠0) |
| `zero_divisor_iff_cofinal_z` | Lemma | ★ ДЕЛИТЕЛЬ НУЛЯ ⟺ нуль-множество кофинально |
| `Qof` | Definition | вложение nat->Q через inject_Z |
| `Qof_pos` | Lemma | 0 < Qof (S m) (положительность хвоста) |
| `delta` | Definition | delta m = 1/(m+1) — Element-инфинитезималь |
| `even_ind` | Definition | even_ind n = индикатор чётных (1 на чётных, 0 на нечётных) |
| `delta_is_unit` | Lemma | ★ delta — ЕДИНИЦА (всюду ненулева, обратный = n+1) |
| `even_ind_cofinal_z` | Lemma | even_ind нулевой на нечётных — кофинально (свидетель 2N+1) |
| `even_ind_is_zero_divisor` | Lemma | ★ even_ind — ДЕЛИТЕЛЬ НУЛЯ (undecided необратим) |
| `boundary_is_invertibility` | Theorem | ★ капстоун: оба ⟺ + delta единица + even_ind делитель = граница как обратимость |

**Key lemmas (deep):**

- **`unit_iff_eventually_nonzero`** - Element-полюс как точная характеризация: x обратим в germ-кольце ⟺ x в конце ненулев. ⟸ строит ЯВНЫЙ обратный fun n => /x n и Qmult_inv_r на хвосте (конструктивно, без classic); ⟹ — если на нуле, то 0=1 (Qmult_0_l + lra). Это алгебраическое ядро Element-стороны границы: обратимость = терминирующее свойство (/x вычислимо на хвосте). Связь к редукционному атласу (det +-1 = единица SL2(Z)) ЦИТИРУЕТСЯ (мост A2), здесь не доказывается. _(unit, element-pole, constructive, germ-ring)_
- **`zero_divisor_iff_cofinal_z`** - Role-limit-полюс как точная характеризация: x — делитель нуля ⟺ его нуль-множество кофинально (нуль бесконечно часто). ⟸ предъявляет свидетеля = индикатор нуль-множества (if Qeq_bool (x n) 0 then 1 else 0), кофинально-ненулевой по построению; ⟹ из y≠0 кофинально + x·y~0 извлекает x=0 через Qmult_integral. Используется ПОЗИТИВНЫЙ cofinal (бесконечно часто), а не двойное отрицание — потому 0 аксиом. Это алгебраическое лицо role-limit/undecided стороны. _(zero-divisor, role-limit-pole, positive-cofinal, Qmult_integral)_
- **`boundary_is_invertibility`** - Капстоун арки A1: ВСЯ граница финитизации = вопрос ОБРАТИМОСТИ в germ-кольце Q^N/Фреше. Конъюнкция (единица⟺в-конце-ненулев) /\ (делитель⟺нуль-множество-кофинально) /\ (delta единица) /\ (even_ind делитель) фиксирует трихотомию 0 / единица / делитель = в-конце-ноль / в-конце-ненулев / undecided. Два атласа проекта (Element=атлас редукций, role-limit=синтез XVIII) суть два полюса инвертируемости. Уровень — new-framing: germ-кольцо и его теория единиц/делителей классичны (Robinson-NSA / reduced power); ново отождествление двух полюсов со сторонами границы. 'Разрешить полюс = конечно ли нуль-множество = LPO/halting' — наблюдение (цитата cs/ScaleFlowUndecidable). _(capstone, invertibility, trichotomy, new-framing)_

**Uniqueness - score 3 (new-framing).** Граница финитизации отождествлена с ОБРАТИМОСТЬЮ в germ-кольце Q^N/Фреше: единица ⟺ в-конце-ненулев (Element-полюс), делитель нуля ⟺ нуль-множество кофинально (role-limit-полюс); обе характеризации доказаны конструктивно (0 аксиом, позитивный cofinal), с анкерами delta-единица и even_ind-делитель.
> _Caveat:_ Germ-кольцо Q^N/Фреше и его теория единиц/делителей нуля классичны (приведённая степень / NSA Робинсона). Ново только отождествление двух полюсов инвертируемости со сторонами границы финитизации. Связь 'Element = единицы редукционного атласа (det +-1)' — ЦИТАТА (мост A2), здесь не доказана; 'разрешить полюс = LPO/halting' — наблюдение (cs/ScaleFlowUndecidable), не передоказывается. Всё конструктивно над Q.

---

## #2233 - `src/nonstandard/GermRing.v` - score 3 (new-framing)

**The ring of germs as a ring, its three roles, and the three cases of the shadow**

- **Topic.** Processes of rationals modulo 'equal from some stage on' satisfy all ring laws; the infinitely small germs are an ideal of the finite ones, and not of all germs. A process that grows on even stages and is zero on odd ones is neither finite nor infinitely large. 'Invertible' and 'equal to a rational number' are independent questions. The shadow is a rational number, or a Cauchy process without a rational value, or there is none.
- **Role.** Core of Chapter 19.1 and of the question 'boundary and invertibility' in Chapter 19.5; ties the germs to the numbers of Part IV.
- **Counts.** Qed 31 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, ZArith, Lia, Arith, Bool, Setoid, Morphisms, Ring; ToS: CauchyReal; ToS: RealField; ToS: stdlib.RefinementSqrt; ToS: Sqrt2Processes; ToS: analysis.Sqrt2Irrational; ToS: analysis.ElementByEquality; ToS: nonstandard.GermInfinitesimal; ToS: nonstandard.StandardPart
- **E/R/R.** _Elements:_ ростки процессов ℕ→ℚ по модулю «равны с некоторой ступени» _Roles:_ конечное, бесконечно большое, бесконечно малое; обратимый росток; росток, равный рациональному числу _Rules:_ законы кольца проверяются почленно; бесконечно малые — идеал конечных ростков; тень забывает ровно бесконечно малую разность _P4:_ три роли ростков не исчерпывают; тень-число без рационального значения — роль-предел
- **Classical counterpart.** The ring of sequences modulo the Frechet filter — Schmieden and Laugwitz (1958); Cauchy reals as a quotient by null sequences.
- **Tags.** germ ring, infinitesimal, Cauchy reals, standard part, role-limit
- **Notes.** Создан 15.12.2026 (аудит тома «Математика», Часть XIX, 356-а). Все объявления Closed under the global context.

**Lemmas (36):**

| name | kind | role |
|---|---|---|
| `gopp` | Definition |  |
| `gsub` | Definition |  |
| `pointwise_geq` | Lemma |  |
| `geq_equivalence` | Instance |  |
| `gadd_proper` | Instance |  |
| `gmul_proper` | Instance |  |
| `gopp_proper` | Instance |  |
| `germs_are_a_ring` | Theorem | ★ все законы кольца |
| `rationals_stand_in_the_ring` | Theorem | рациональные числа — постоянные ростки |
| `gconst_finite` | Lemma |  |
| `finite_add` | Lemma |  |
| `finite_opp` | Lemma |  |
| `finite_mul` | Lemma |  |
| `infinitesimal_is_finite` | Lemma |  |
| `infinitesimal_opp` | Lemma |  |
| `infinitesimal_geq` | Lemma |  |
| `infinitesimals_are_an_ideal_of_the_finite_germs` | Theorem | ★ идеал |
| `infinitesimals_are_not_an_ideal_of_all_germs` | Theorem | без слова «конечных» неверно |
| `infinite_is_not_finite` | Lemma |  |
| `an_infinite_germ_has_an_infinitesimal_inverse` | Theorem | обратный к бесконечно большому |
| `the_inverse_of_an_infinitesimal_is_infinite` | Theorem |  |
| `jumps` | Definition |  |
| `the_three_roles_do_not_exhaust_the_germs` | Theorem | ★ ω·E вне трёх ролей |
| `unit_germ` | Definition |  |
| `rational_germ` | Definition |  |
| `delta_is_not_rational` | Lemma |  |
| `even_ind_is_not_rational` | Lemma |  |
| `even_ind_is_not_a_unit` | Lemma |  |
| `invertible_and_finitely_given_are_two_questions` | Theorem | ★ четыре независимых случая |
| `invertibility_depends_on_the_ring` | Theorem | ★ среди конечных ростков δ необратим |
| `shadow_is_an_infinitesimal_difference` | Theorem |  |
| `equal_numbers_iff_infinitesimal_difference` | Theorem | ★ связь с числами Части IV |
| `shadow_is_rational_iff_number_is_an_element` | Theorem |  |
| `a_cauchy_process_without_a_rational_shadow` | Theorem |  |
| `three_cases_of_the_shadow` | Theorem | ★ три случая тени |
| `the_ring_of_germs` | Theorem | ★ КАПСТОУН |

**Key lemmas (deep):**

- **`equal_numbers_iff_infinitesimal_difference`** - Равенство чисел Части IV и бесконечная малость разности — одно условие на процессы. _(Cauchy reals, infinitesimal)_
- **`invertible_and_finitely_given_are_two_questions`** - Свидетели: 1, 0, δ, индикатор чётных. _(units, finitization boundary)_

**Uniqueness - score 3 (new-framing).** Обратимость отделена от вопроса границы финитизации: четыре свидетеля дают все четыре сочетания.
> _Caveat:_ Кольцо последовательностей и идеал бесконечно малых известны.

---

## #2234 - `src/nonstandard/GermDichotomy.v` - score 3 (new-framing)

**The price of the question 'a unit or a zero divisor'**

- **Topic.** For every given process of the part the answer is proved. The question about all germs is equivalent to LPO_omega, and so is the question whether every decidable set of stages is cofinite, finite or undecided. For an indicator three things are one: the Frechet filter decides the set, the germ is rational, the germ is 0 or a unit.
- **Role.** Core of Chapters 19.3 and 19.5: the price of the far side of the boundary in the ring of germs.
- **Counts.** Qed 22 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Lqa, Lia, Arith, Bool, Cantor; ToS: foundation.RoleLimitLadder; ToS: foundation.QuantifierDepthLadder; ToS: nonstandard.GermInfinitesimal; ToS: nonstandard.GermRing; ToS: nonstandard.UnitZeroDivisorBoundary; ToS: nonstandard.StandardPart
- **E/R/R.** _Elements:_ разрешимое множество ступеней; росток; индикатор _Roles:_ коконечное, конечное, неразрешённое; обратимый росток, делитель нуля _Rules:_ росток обратим, когда его нули кончаются, и делитель нуля, когда не кончаются _P4:_ о данном ростке ответ бесплатен; о всяком — вопрос глубины два, цена LPO_ω
- **Classical counterpart.** LPO_omega as 'finitely often or infinitely often'; idempotents of a ring of sequences.
- **Tags.** LPO_omega, zero divisors, Frechet filter, germ ring, price
- **Notes.** Создан 15.12.2026 (аудит тома «Математика», Часть XIX, 356-а). Все объявления Closed under the global context.

**Lemmas (33):**

| name | kind | role |
|---|---|---|
| `cofinite` | Definition |  |
| `finite` | Definition |  |
| `cofinal` | Definition |  |
| `undecided` | Definition |  |
| `HitsStopOrNot` | Definition |  |
| `quiet` | Definition |  |
| `quiet_false` | Lemma |  |
| `quiet_true` | Lemma |  |
| `hits_stop_or_not_is_LPO_omega` | Theorem | ★ кончаются ли попадания |
| `ThreeAnswers` | Definition |  |
| `finite_of_complement` | Lemma |  |
| `three_answers_are_LPO_omega` | Theorem | ★ три ответа о множестве |
| `the_three_answers_exclude_each_other` | Theorem |  |
| `given_sets_have_free_answers` | Theorem | о данных множествах ответ бесплатен |
| `UnitOrZeroDivisor` | Definition |  |
| `zeros` | Definition |  |
| `zeros_stop_iff_unit` | Lemma |  |
| `zeros_do_not_stop_iff_zero_divisor` | Lemma |  |
| `no_germ_is_both` | Theorem | обратимый росток не делитель нуля |
| `hits_to_germ` | Definition |  |
| `zeros_of_hits` | Lemma |  |
| `unit_or_zero_divisor_is_LPO_omega` | Theorem | ★ обратим или делитель нуля |
| `zero_or_not_is_LPO_omega` | Theorem | ★ нуль или отличен от нуля сколь угодно далеко |
| `ind` | Definition |  |
| `ind_square` | Lemma |  |
| `germs_equal_to_their_square_are_indicators` | Theorem | идемпотенты — индикаторы |
| `ind_rational_iff_decided` | Lemma |  |
| `ind_unit_iff_cofinite` | Lemma |  |
| `ind_zero_iff_finite` | Lemma |  |
| `three_readings_of_a_decided_set` | Theorem | ★ три чтения решённого множества |
| `undecided_iff_two_zero_divisors` | Theorem | ★ обратная дорога от делителя нуля |
| `the_oscillator_has_no_shadow` | Theorem | ★ у осциллятора нет предела |
| `the_boundary_in_the_ring_of_germs` | Theorem | ★ КАПСТОУН |

**Key lemmas (deep):**

- **`unit_or_zero_divisor_is_LPO_omega`** - Нули ростка — произвольное разрешимое множество, поэтому вопрос о ростке есть вопрос о множестве. _(LPO_omega, zero divisors)_
- **`three_readings_of_a_decided_set`** - Здесь граница финитизации и обратимость сходятся — и только здесь. _(idempotents, Frechet filter)_

**Uniqueness - score 3 (new-framing).** Цена алгебраического вопроса о кольце ростков измерена точно.
> _Caveat:_ Связь «конечно или бесконечно часто» с LPO_ω известна; прямого источника о кольце ростков поиск не нашёл.

---

## #2235 - `src/nonstandard/DerivativeEveryInfinitesimal.v` - score 2 (methods)

**The derivative as one shadow along every infinitely small step**

- **Topic.** Along one step the derivative is not defined: for the modulus at zero the steps 1/(n+1) and -1/(n+1) give the shadows 1 and -1. The epsilon-delta derivative gives one shadow along every nowhere-zero infinitely small step, without premises; the way back uses LPO_omega and a search over the rationals, not choice. Every polynomial has one shadow.
- **Role.** Core of Chapter 19.2, the derivative.
- **Counts.** Qed 20 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, ZArith, Lia, Arith, Bool, List, Cantor, ConstructiveEpsilon; ToS: SeriesConvergence; ToS: Differentiation; ToS: foundation.RoleLimitLadder; ToS: nonstandard.GermInfinitesimal; ToS: nonstandard.StandardPart
- **E/R/R.** _Elements:_ функция f : ℚ→ℚ; приращения — бесконечно малые ростки, ненулевые на каждой ступени _Roles:_ разностное отношение; производная — одна тень вдоль всех приращений _Rules:_ обычная производная даёт одну тень; плохие приращения собираются в одно перебором дробей _P4:_ вопрос «есть ли сколь угодно малые плохие приращения» — посылка LPO_ω, выбора нет
- **Classical counterpart.** Nonstandard definition of the derivative — Robinson (1961); sequential characterization of limits.
- **Tags.** derivative, infinitesimal, polynomial, LPO_omega
- **Notes.** Создан 15.12.2026 (аудит тома «Математика», Часть XIX, 356-а). Все объявления Closed under the global context.

**Lemmas (29):**

| name | kind | role |
|---|---|---|
| `step` | Definition |  |
| `quotient` | Definition |  |
| `one_shadow` | Definition | одна тень вдоль всякого приращения |
| `Qabs_pos_of_nonzero` | Lemma |  |
| `nonzero_of_Qabs_pos` | Lemma |  |
| `quotient_error` | Lemma |  |
| `derivative_is_the_shadow_along_every_step` | Theorem | ★ от ε–δ к теням, без посылок |
| `delta_positive` | Lemma |  |
| `delta_step` | Lemma |  |
| `minus_delta_step` | Lemma |  |
| `the_one_shadow_is_unique` | Theorem | тень одна |
| `one_step_does_not_define_the_derivative` | Theorem | ★ модуль в нуле |
| `poly` | Fixpoint |  |
| `padd` | Fixpoint |  |
| `dpoly` | Fixpoint |  |
| `poly_padd` | Lemma |  |
| `polynomial_has_a_derivative` | Theorem | производная многочлена |
| `polynomial_has_one_shadow` | Theorem | ★ одна тень у всякого многочлена |
| `power_has_one_shadow` | Theorem | ★ степень: (n+1)x^n |
| `fraction` | Definition |  |
| `fraction_surjective` | Lemma |  |
| `less` | Definition |  |
| `less_iff` | Lemma |  |
| `bad` | Definition |  |
| `bad_spec` | Lemma |  |
| `a_bad_step_is_found` | Lemma |  |
| `bad_steps_break_the_shadow` | Lemma |  |
| `one_shadow_gives_the_derivative` | Theorem | ★ обратно, с посылкой LPO_ω |
| `the_derivative_in_infinitesimals` | Theorem | ★ КАПСТОУН |

**Key lemmas (deep):**

- **`one_shadow_gives_the_derivative`** - Условие «плохое приращение» разрешимо, дроби занумерованы, поэтому плохой шаг находится перебором. _(search, LPO_omega, no choice)_

**Uniqueness - score 2 (methods).** Горизонт страницы (общий x^n и многочлены) закрыт; обратный ход получен без аксиомы выбора.
> _Caveat:_ Теоремы известны; цена LPO_ω — оценка сверху.

---

## #2236 - `src/nonstandard/IntegralPowerShadow.v` - score 2 (methods)

**The integral of every polynomial as the shadow of a sum of thin slices**

- **Topic.** The sum of n+1 slices of a polynomial over [a, b] tends to F(b) - F(a), where F is found coefficient by coefficient. The integral of x^k from 0 to b is b^(k+1)/(k+1). The derivative of the integral in its upper end is the polynomial. For a uniformly continuous function the sums form a Cauchy process.
- **Role.** Core of Chapter 19.2, the integral.
- **Counts.** Qed 18 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Qminmax, Lqa, ZArith, Lia, Arith, List; ToS: CauchyReal; ToS: RealField; ToS: EVT_idx; ToS: SeriesConvergence; ToS: Differentiation; ToS: MeanValueTheorem; ToS: RiemannIntegration; ToS: process.ProcessCore; ToS: process.ProcessIntegral; ToS: process.ProcessRiemannComplete; ToS: nonstandard.DerivativeEveryInfinitesimal; ToS: nonstandard.StandardPart
- **E/R/R.** _Elements:_ многочлен — список коэффициентов; сумма n+1 долей по отрезку _Roles:_ интеграл — тень процесса сумм; многочлен, производная которого дана _Rules:_ коэффициент при x^k делится на k+1; сумма отличается от F(b)−F(a) на бесконечно малое _P4:_ тень многочлена — рациональное число; для равномерно непрерывной функции интеграл — число Части IV
- **Classical counterpart.** The fundamental theorem of calculus for polynomials; Riemann integrability of uniformly continuous functions.
- **Tags.** integral, Riemann sum, polynomial, fundamental theorem
- **Notes.** Создан 15.12.2026 (аудит тома «Математика», Часть XIX, 356-а). Все объявления Closed under the global context.

**Lemmas (22):**

| name | kind | role |
|---|---|---|
| `over` | Definition |  |
| `over_inv` | Lemma |  |
| `next_int` | Lemma |  |
| `shifted` | Fixpoint |  |
| `prim` | Definition | многочлен, производная которого дана |
| `shifted_law` | Lemma |  |
| `derivative_of_prim` | Theorem | его производная — исходный многочлен |
| `between_abs` | Lemma |  |
| `Qabs_mult_le` | Lemma |  |
| `poly_bounded` | Lemma |  |
| `poly_increment` | Lemma |  |
| `polynomial_is_differentiable_uniformly` | Theorem | равномерная оценка на отрезке |
| `udiff_ext` | Lemma |  |
| `poly_proper` | Lemma |  |
| `integral_of_a_polynomial` | Theorem | ★ интеграл всякого многочлена |
| `zeros_then_one` | Fixpoint |  |
| `poly_power` | Lemma |  |
| `shifted_power` | Lemma |  |
| `integral_of_a_power` | Theorem | ★ интеграл степени |
| `the_integral_and_the_derivative` | Theorem | ★ две операции взаимно обратны |
| `the_integral_is_a_number` | Theorem | ★ интеграл — процесс Коши |
| `the_integral_as_a_shadow` | Theorem | ★ КАПСТОУН |

**Key lemmas (deep):**

- **`integral_of_a_polynomial`** - Закрытая форма сумм степеней не нужна: сумма долей сравнивается с приращением F. _(telescoping, Riemann sum)_

**Uniqueness - score 2 (methods).** Горизонт страницы (∫x^n) закрыт одним рассуждением для всех многочленов.
> _Caveat:_ Классическое содержание; сходимость для равномерно непрерывных функций взята из process/ProcessRiemannComplete.v.

---

## #2237 - `src/nonstandard/UltrafilterMeasure.v` - score 3 (new-framing)

**What an ultrafilter is, which of them are given, and what a free one costs**

- **Topic.** An ultrafilter on decidable sets of stages is a two-valued finitely additive measure. 'Respects complement and is monotone' is less: the majority of three stages does both and is not closed under intersection. Principal ultrafilters are finite looks at one stage. A free one gives WLPO, with Markov's principle LPO, reads no finite beginning, and has a companion with the opposite answer about the even stages.
- **Role.** Core of Chapter 19.4.
- **Counts.** Qed 25 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Arith, Lia, Bool; ToS: foundation.RoleLimitLadder; ToS: foundation.TowerOfFloors; ToS: nonstandard.GermDichotomy; ToS: nonstandard.SeedMeasureBridge
- **E/R/R.** _Elements:_ разрешимые множества ступеней; правило, отвечающее «велико» или «не велико» _Roles:_ ультрафильтр — двузначная мера; главный — взгляд на одну ступень; свободный — всякое конечное мало _Rules:_ аддитивность необходима; перестановка соседних ступеней меняет ответ о чётных _P4:_ главные меры даны; роль-предел — «двузначная и свободная» вместе; свободная стоит посылкой
- **Classical counterpart.** Ultrafilters as two-valued measures; non-constructivity of free ultrafilters.
- **Tags.** ultrafilter, two-valued measure, WLPO, role-limit, non-canonicity
- **Notes.** Создан 15.12.2026 (аудит тома «Математика», Часть XIX, 356-а). Все объявления Closed under the global context.

**Lemmas (41):**

| name | kind | role |
|---|---|---|
| `rule` | Definition |  |
| `subset` | Definition |  |
| `meet` | Definition |  |
| `join` | Definition |  |
| `compl` | Definition |  |
| `all` | Definition |  |
| `none` | Definition |  |
| `ultrafilter` | Definition |  |
| `weight` | Definition |  |
| `two_valued_measure` | Definition |  |
| `free` | Definition |  |
| `uf_mono` | Lemma |  |
| `uf_meet` | Lemma |  |
| `uf_ext` | Lemma |  |
| `uf_compl` | Lemma |  |
| `uf_join` | Lemma |  |
| `ultrafilter_is_a_measure` | Lemma |  |
| `measure_is_an_ultrafilter` | Lemma |  |
| `ultrafilter_iff_two_valued_measure` | Theorem | ★ фильтр и мера — одни правила |
| `majority` | Definition |  |
| `majority_respects_complement_and_is_not_an_ultrafilter` | Theorem | ★ голосование трёх ступеней |
| `ultrafilter_respects_complement` | Lemma |  |
| `look` | Definition |  |
| `every_look_is_an_ultrafilter` | Theorem | ★ главные ультрафильтры |
| `look_reads_a_beginning` | Lemma |  |
| `two_valued_measures_are_given` | Theorem | двузначные меры даны |
| `free_cofinite` | Lemma |  |
| `free_of_eventually` | Lemma |  |
| `seen` | Fixpoint |  |
| `seen_spec` | Lemma |  |
| `a_free_measure_gives_WLPO` | Theorem | ★ цена снизу |
| `a_free_measure_and_markov_give_LPO` | Corollary | с принципом Маркова — LPO |
| `a_free_measure_reads_no_beginning` | Theorem | ★ не читает конечного начала |
| `swap` | Definition |  |
| `swap_even` | Lemma |  |
| `swap_large` | Lemma |  |
| `swapped` | Definition |  |
| `another_free_measure_disagrees` | Theorem | ★ другая свободная мера с другим ответом |
| `no_free_measure_among_readings` | Theorem |  |
| `no_free_measure_is_distinguished` | Corollary | канонической нет |
| `what_an_ultrafilter_is_and_what_a_free_one_costs` | Theorem | ★ КАПСТОУН |

**Key lemmas (deep):**

- **`a_free_measure_gives_WLPO`** - Мере даётся множество ступеней, к которым нить уже сработала: оно коконечно или пусто. _(WLPO, free ultrafilter)_
- **`another_free_measure_disagrees`** - Перестановка соседних ступеней переводит чётные в нечётные и сохраняет свободу. _(non-canonicity)_

**Uniqueness - score 3 (new-framing).** Роль-предел локализован в соединении «двузначная и свободная»; цена измерена снизу.
> _Caveat:_ WLPO — оценка снизу, точная цена в лестнице не установлена; прямого источника с этой формулировкой поиск не нашёл.

---

## #2238 - `src/nonstandard/GermFieldByMeasure.v` - score 3 (new-framing)

**What a free measure adds to the ring of germs, and what it does not**

- **Topic.** With a measure every process is zero or invertible, any two are comparable, and a formula of the ordered field without quantifiers holds of processes exactly when the stages where it holds are large. 'From some stage on' passes through 'and' and stops at 'or'. Every bounded process gets a shadow. Where the shadow is given by the process, every free measure gives the same one.
- **Role.** Core of Chapter 19.4: separates what the ultrafilter adds from what it leaves unchanged.
- **Counts.** Qed 29 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, ZArith, Lia, Arith, Bool, List; ToS: CauchyReal; ToS: nonstandard.GermInfinitesimal; ToS: nonstandard.GermRing; ToS: nonstandard.GermDichotomy; ToS: nonstandard.UltrafilterMeasure; ToS: nonstandard.StandardPart
- **E/R/R.** _Elements:_ процессы ℕ→ℚ; формулы без кванторов; мера m _Roles:_ равенство по мере; тень по мере; перенесённое утверждение _Rules:_ истина формулы читается ступень за ступенью; деление отрезка пополам ведёт мера _P4:_ мера нужна для «или» и «не»; где тень дана процессом, мера ничего не меняет
- **Classical counterpart.** Los' theorem (1955), quantifier-free part; ultraproducts of ordered fields.
- **Tags.** Los theorem, transfer, ultrafilter, ordered field, standard part
- **Notes.** Создан 15.12.2026 (аудит тома «Математика», Часть XIX, 356-а). Все объявления Closed under the global context.

**Lemmas (50):**

| name | kind | role |
|---|---|---|
| `Qlt_bool` | Definition |  |
| `Qlt_bool_iff` | Lemma |  |
| `Qlt_bool_false` | Lemma |  |
| `term` | Inductive |  |
| `formula` | Inductive |  |
| `value` | Fixpoint |  |
| `holds` | Fixpoint |  |
| `at_stage` | Definition |  |
| `process_of` | Definition |  |
| `stages` | Definition |  |
| `eventually` | Definition |  |
| `eventually_passes_and` | Theorem | ★ «с некоторой ступени» проходит сквозь «и» |
| `eventually_passes_conclusions` | Theorem |  |
| `even_is_zero` | Definition |  |
| `even_is_one` | Definition |  |
| `even_stage` | Definition |  |
| `eventually_stops_at_or` | Theorem | ★ и останавливается на «или» |
| `meq` | Definition |  |
| `mlt` | Definition |  |
| `meq_refl` | Lemma |  |
| `meq_sym` | Lemma |  |
| `meq_trans` | Lemma |  |
| `meq_add` | Lemma |  |
| `meq_mul` | Lemma |  |
| `with_a_measure_the_germs_are_a_field` | Theorem | ★ поле |
| `with_a_measure_the_order_is_total` | Theorem | ★ порядок |
| `true_of` | Fixpoint |  |
| `truth_is_read_stage_by_stage` | Theorem | ★ теорема Лося без кванторов |
| `transfer_without_quantifiers` | Theorem | ★ перенос |
| `near` | Definition |  |
| `mshadow` | Definition |  |
| `mshadow_unique` | Lemma |  |
| `between` | Definition |  |
| `halves` | Fixpoint |  |
| `half_power` | Fixpoint |  |
| `half_power_pos` | Lemma |  |
| `half_power_delta` | Lemma |  |
| `halves_hold` | Lemma |  |
| `halves_nest` | Lemma |  |
| `left_end` | Definition |  |
| `width_is_small` | Lemma |  |
| `left_end_cauchy` | Lemma |  |
| `a_bounded_process_gets_a_shadow` | Theorem | ★ тень ограниченному |
| `the_shadow_does_not_depend_on_the_measure` | Theorem | ★ где тень есть, она та же |
| `a_cauchy_process_is_its_own_shadow` | Theorem | ★ то же для процесса Коши |
| `alt_shadow_for_a_measure` | Lemma |  |
| `a_look_gives_the_rationals` | Theorem | главная мера даёт ℚ |
| `the_shadow_of_the_oscillator_is_the_measure_s_own` | Theorem | ★ осциллятору — своё |
| `the_field_is_not_archimedean` | Theorem |  |
| `what_the_measure_adds_and_what_it_does_not` | Theorem | ★ КАПСТОУН |

**Key lemmas (deep):**

- **`eventually_stops_at_or`** - Фильтр проходит сквозь «и» и следование; «или» и «не» требуют решения о стороне. _(filter, disjunction)_
- **`the_shadow_does_not_depend_on_the_measure`** - Устранимость ультрафильтра для исчисления — теоремой, а не ссылкой на консервативность. _(conservativity, standard part)_

**Uniqueness - score 3 (new-framing).** Роль ультрафильтра разделена на «добавляет» и «не меняет», обе части доказаны.
> _Caveat:_ Теорема Лося известна; формулы с кванторами остаются горизонтом.

---

## #2239 - `src/nonstandard/OneSeedFourFaces.v` - score 3 (new-framing)

**Four exclusions, each equivalent to 'no fixed point'**

- **Topic.** For a map f of the two answers: the turned diagonal is no row of a table; no list of sequences contains its turned diagonal; the indicators of a set and of the turned set are complementary; a two-valued measure separates them; the sequence of turned answers never settles. Each holds exactly when f leaves no answer in its place, and the only such map is the negation.
- **Role.** Core of Chapter 19.5: 'one seed' as an equivalence.
- **Counts.** Qed 8 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Lqa, Lia, Arith, Bool; ToS: nonstandard.GermInfinitesimal nonstandard.GermRing nonstandard.GermDichotomy
- **E/R/R.** _Elements:_ отображение двух ответов; таблица ответов; разрешимое множество; мера _Roles:_ поворот ответа; повёрнутая диагональ; повёрнутое множество _Rules:_ каждый запрет верен для f тогда и только тогда, когда f ни одного ответа не оставляет на месте _P4:_ одно условие на отображение двух ответов прочитано в четырёх местах
- **Classical counterpart.** Cantor, Russell, Lawvere's fixed-point theorem (1969).
- **Tags.** negation, fixed point, Lawvere, Cantor, Russell
- **Notes.** Создан 15.12.2026 (аудит тома «Математика», Часть XIX, 356-а). Все объявления Closed under the global context. 21.12.2026 (слово автора, продолжение решения 466): в первой строке заголовка файла «four prohibitions» заменено на «four exclusions»; название карточки, которое цитирует эту строку, приведено к ней. Код не менялся.

**Lemmas (16):**

| name | kind | role |
|---|---|---|
| `turns_every_answer` | Definition |  |
| `the_only_such_map_is_negation` | Theorem | ★ такое отображение одно |
| `diagonal_is_no_row` | Definition |  |
| `face_of_membership` | Theorem | ★ членство |
| `no_list_has_the_turned_diagonal` | Definition |  |
| `face_of_counting` | Theorem | ★ счёт |
| `indicators_split_the_unit` | Definition |  |
| `face_of_algebra` | Theorem | ★ индикаторы |
| `undecided_split_gives_zero_divisors` | Theorem |  |
| `respects` | Definition |  |
| `measure_separates` | Definition |  |
| `face_of_measure` | Theorem | ★ мера |
| `answers` | Fixpoint |  |
| `never_settles` | Definition |  |
| `face_of_the_sequence` | Theorem | последовательность не останавливается |
| `one_seed` | Theorem | ★ КАПСТОУН |

**Key lemmas (deep):**

- **`one_seed`** - Обратная сторона: если f оставляет ответ на месте, для каждого запрета строится пример, где он неверен. _(fixed point, diagonal)_

**Uniqueness - score 3 (new-framing).** «Одно семя» доказано в обе стороны, а не перечислено.
> _Caveat:_ Прямая сторона каждого запрета классическая.

---

## #2240 - `src/nonstandard/ParadoxicalDoubling.v` - score 3 (new-framing)

**The doubling, where it is given and where the choice enters**

- **Topic.** Words in two letters and their inverses without cancellations are cut into four decidable pieces; two motions make two copies of the whole. The letters are two rational rotations of the sphere (cosine 3/5), and different words take the point (0, 1, 0) to different points, by an argument modulo 5. A finitely additive measure kept by the motions is zero on a doubled set.
- **Role.** Core of Chapter 19.6: what is given, what is not formed, and where choice enters.
- **Counts.** Qed 33 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Lqa, ZArith, Lia, Arith, Bool, List
- **E/R/R.** _Elements:_ слова без сокращений; точки сферы с рациональными координатами; разрешимые множества слов _Roles:_ кусок; сдвинутый кусок; мера, которую движения не меняют _Rules:_ часть кусков после движений даёт целое, другая часть — ещё одно целое; мера на целом тогда равна нулю _P4:_ удвоение дано конечными правилами; не формируется мера; выбор нужен для всей сферы сразу, этот шаг здесь не делается
- **Classical counterpart.** Hausdorff's paradox (1914), the Banach-Tarski theorem (1924); free groups of rational rotations.
- **Tags.** Banach-Tarski, free group, finitely additive measure, choice, rational rotations
- **Notes.** Создан 15.12.2026 (аудит тома «Математика», Часть XIX, 356-а). Все объявления Closed under the global context.

**Lemmas (66):**

| name | kind | role |
|---|---|---|
| `set` | Definition |  |
| `weight` | Definition |  |
| `join` | Definition |  |
| `minus` | Definition |  |
| `none` | Definition |  |
| `measure_kept_by_motions` | Definition |  |
| `count` | Fixpoint |  |
| `total` | Fixpoint |  |
| `inside` | Definition |  |
| `fill` | Definition |  |
| `mu_none` | Lemma |  |
| `inside_le` | Lemma |  |
| `fill_eq` | Lemma |  |
| `moved_total` | Lemma |  |
| `total_app` | Lemma |  |
| `a_doubled_set_has_measure_zero` | Theorem | ★ мера удвоенного множества — нуль |
| `letter` | Inductive |  |
| `inv` | Definition |  |
| `same` | Definition |  |
| `word` | Definition |  |
| `reduced` | Fixpoint |  |
| `mul` | Definition |  |
| `reduced_tail` | Lemma |  |
| `mul_reduced` | Lemma |  |
| `mul_inverse` | Theorem |  |
| `piece` | Definition |  |
| `moved` | Definition |  |
| `by_a_letter` | Definition |  |
| `whole` | Definition |  |
| `moved_piece` | Lemma |  |
| `the_words_are_doubled` | Theorem | ★ удвоение слов |
| `no_measure_is_kept_by_the_letters` | Theorem | ★ меры с весом 1 нет |
| `point` | Definition |  |
| `peq` | Definition |  |
| `dot` | Definition |  |
| `turn` | Definition |  |
| `turns_are_motions_of_the_sphere` | Theorem | повороты сохраняют произведение |
| `start` | Definition |  |
| `place` | Fixpoint |  |
| `turn_proper` | Lemma |  |
| `peq_refl` | Lemma |  |
| `peq_sym` | Lemma |  |
| `peq_trans` | Lemma |  |
| `the_word_moves_the_point` | Theorem | слово как движение |
| `places_lie_on_the_sphere` | Theorem | точки лежат на сфере |
| `zpoint` | Definition |  |
| `zturn` | Definition |  |
| `zplace` | Fixpoint |  |
| `five` | Fixpoint |  |
| `five_pos` | Lemma |  |
| `scaled` | Definition |  |
| `place_scaled` | Lemma |  |
| `trace` | Definition |  |
| `trace_step` | Lemma |  |
| `trace_first` | Lemma |  |
| `trace_of_word` | Lemma |  |
| `trace_unique` | Lemma |  |
| `divisible` | Definition |  |
| `zplace_not_divisible` | Lemma |  |
| `zturn_injective` | Lemma |  |
| `five_divides` | Lemma |  |
| `scaled_equal` | Lemma |  |
| `equal_points_equal_lengths` | Lemma |  |
| `different_words_give_different_points` | Theorem | ★ разные слова — разные точки |
| `no_word_returns` | Corollary | непустое слово точку не возвращает |
| `the_doubling_without_choice` | Theorem | ★ КАПСТОУН |

**Key lemmas (deep):**

- **`different_words_give_different_points`** - Остатки числителей по модулю 5 не обращаются в нуль при удлинении слова. _(free group, rotations, mod 5)_

**Uniqueness - score 3 (new-framing).** Удвоение орбиты без выбора и теорема о мере стоят рядом; выбор отделён от удвоения.
> _Caveat:_ Удвоение свободной группы и её вложение в повороты известны; необходимость выбора для всего шара цитируется.

---

## #2266 - `src/nonstandard/FreeUltrafilterLadderAndSaturation.v` - score 2 (methods)

**A free measure on the ladder of quantifier depth: every double-negated rung without premises, every rung under Markov's principle; a free two-valued measure on a countable subalgebra from a hits oracle; countable order saturation of Q^N/m**

- **Topic.** is_wlpo_operator, free_wlpo_op and the iterated evaluator eval_depth_op; wlpo_operator_gives_every_dn_rung and free_measure_gives_every_dn_rung; free_measure_and_markov_give_every_rung with corollaries LPO_omega, ThreeAnswers, UnitOrZeroDivisor; HitsOracle, lindenbaum_chain, bform / beval / bval and countable_free_ultrafilter_from_hits_oracle; countable_saturation_pseudo_intersection_0ax; eta1_mid, eta1_countable_order_saturation and frechet_countable_order_saturation_0ax.
- **Role.** For Chapters 19.4 and 19.7: gives a lower bound for a free measure on the ladder of Part XVIII (every rung under MP, every double-negated rung without it) and the countable order saturation of Q^N/m. A converse from the rungs to a free measure on all decidable sets is not proved.
- **Counts.** Qed 53 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, ZArith, Lia, Arith, Bool, List, ConstructiveEpsilon; ToS: foundation.RoleLimitLadder; ToS: foundation.QuantifierDepthLadder; ToS: nonstandard.GermInfinitesimal; ToS: nonstandard.GermRing; ToS: nonstandard.GermDichotomy; ToS: nonstandard.UltrafilterMeasure; ToS: nonstandard.GermFieldByMeasure
- **E/R/R.** _Elements:_ разрешимые множества стадий S : nat -> bool; булевы термы bform над счётным семейством образующих F; две счётные последовательности ростков L_seq, R_seq : nat -> GProc. _Roles:_ свободная мера как правило (nat -> bool) -> bool, применённое к себе d раз (eval_depth_op), — вычислитель вопроса глубины d; оракул HitsOracle — ответ «попаданий бесконечно много или множество конечно»; жадная цепь lindenbaum_chain — выбор стороны для каждой образующей; середина eta1_mid — росток между двумя семействами. _Rules:_ свободная мера решает вопрос «последовательность вся из нулей»; повторённая d раз, она решает дважды отрицательную ступень rung_dn d, а при посылке MP — ступень rung d; оракул HitsOracle даёт двузначную свободную меру на термах над счётным семейством; если каждый L_seq i меньше каждого R_seq j по мере m, росток eta1_mid лежит строго между всеми. _P4:_ мера применяется конечное число раз — по глубине вопроса; свидетель счётной насыщенности вычисляется по стадиям (на стадии n берётся самый глубокий годный уровень k <= n), выбор не используется. Свободная мера и оракул HitsOracle — посылки теорем; обратного перехода от ступеней лестницы к свободной мере на всех разрешимых множествах в файле нет.
- **Classical counterpart.** Non-principal ultrafilters as higher-type objects are studied in reverse mathematics (Kreuzer 2012; Towsner, "Ultrafilters in Reverse Mathematics"); the Lindenbaum-Tarski construction of an ultrafilter on a countable Boolean algebra; Hausdorff's pseudo-intersections and the eta_1 property of ultrapowers over a countable index set (Hausdorff 1914; Keisler) are classical. NEW in the corpus: 0-axiom formalization — a free measure m, iterated as the operator fun g => m (seen g), decides every double-negated rung rung_dn d and, with MP as a premise, every rung d of QuantifierDepthLadder.v; a functional HitsOracle gives a free two-valued measure on the Boolean terms over any countable family; an explicit stage-computed midpoint separates two countable families of germs.
- **Tags.** free ultrafilter, WLPO, Markov principle, quantifier depth ladder, Lindenbaum-Tarski, countable saturation, eta_1, Part XIX, methods
- **Notes.** Создан Carbon (передача «часть-19-второй-проход», заморожена 19.12.2026); принят аудитом 19.12.2026: прочитаны формулировки всех теорем и определения, на которых они стоят, прочитаны все комментарии, файл пересобран в принятой сборке, все 77 объявлений Closed under the global context, coqchk пройден. При приёмке комментарии приведены к доказанному (код не менялся): в заголовке «exact rung of a free ultrafilter» заменено на «the rungs a free ultrafilter reaches» (доказана оценка снизу); MP и HitsOracle названы посылками; названо, что обратного перехода в файле нет. Тексты карточки — в редакции аудита.

**Lemmas (77):**

| name | kind | role |
|---|---|---|
| `is_wlpo_operator` | Definition | спецификация функционального булева оператора слабого всеведения (nat -> bool) -> bool, возвращающего false тогда и только тогда, когда нить всюду false |
| `free_wlpo_op` | Definition | функциональный булев оператор WLPO fun g => m (seen g), индуцированный свободным ультрафильтром m |
| `free_measure_gives_wlpo_operator` | Lemma | доказательство того, что всякая свободная булева мера m задаёт функциональный булев оператор is_wlpo_operator |
| `wins_dn` | Fixpoint | безсвидетельный (двойно-отрицательный по Гёделю — Генцену) предикат победы в арифметической игре глубины d |
| `rung_dn` | Definition | безсвидетельная ступень глубины d: разрешимость двойно-отрицательной победы wins_dn d g [] для всякой булевой таблицы g |
| `eval_depth_op` | Fixpoint | d-кратная итерация булева оператора r на игровом дереве глубины d для вычисления чередующихся кванторов по N |
| `eval_depth_op_spec_dn` | Lemma | для оператора WLPO r значение eval_depth_op r d g l равно true ровно тогда, когда верно wins_dn d g l, и false ровно тогда, когда оно ложно |
| `wlpo_operator_gives_every_dn_rung` | Theorem | вывод всех безсвидетельных арифметических ступеней rung_dn d из функционального оператора is_wlpo_operator без MP |
| `free_measure_gives_every_dn_rung` | Corollary | для свободной меры m без MP доказана всякая дважды отрицательная ступень rung_dn d |
| `tail_has_hit` | Definition | булев индикатор непустоты хвоста множества стадий S начиная с порога N через свободную меру m |
| `tail_has_hit_false_iff` | Lemma | эквивалентность обращения tail_has_hit m S N в false и полного обнуления S на всех стадиях n >= N |
| `free_measure_decides_double_neg_finite` | Theorem | разрешимость двойного отрицания конечности (~ finite S \/ ~ ~ finite S) всякого разрешимого множества стадий под действием свободной меры без MP |
| `free_measure_decides_double_neg_cofinite` | Theorem | разрешимость двойного отрицания коконечности (~ cofinite S \/ ~ ~ cofinite S) всякого разрешимого множества стадий под действием свободной меры без MP |
| `eval_depth_op_spec_mp` | Lemma | извлечение истинной позитивной победы wins d g l со свидетелями на каждой глубине d из eval_depth_op при наличии принципа Маркова MP |
| `wlpo_operator_and_markov_give_every_rung` | Theorem | подъём любого функционального булева оператора WLPO вместе с принципом Маркова MP на всю бесконечную лестницу рунгов rung d (без YesNoChoice и без LEM) |
| `free_measure_and_markov_give_every_rung` | Theorem | для свободной меры m при посылке MP доказана всякая ступень rung d лестницы QuantifierDepthLadder.v (без выбора и без classic); оценка снизу, обратного перехода нет |
| `free_measure_and_markov_give_LPO_omega` | Corollary | следствие для ступени глубины 2: свободный ультрафильтр вместе с принципом Маркова даёт каскадный рунг LPO_omega |
| `free_measure_and_markov_give_three_answers` | Corollary | следствие для классификации множеств стадий: свободный ультрафильтр + MP дают трихотомию ThreeAnswers (коконечно / конечно / неразрешено) |
| `free_measure_and_markov_give_unit_or_zero_divisor` | Corollary | следствие для кольца ростков: свободный ультрафильтр + MP дают дихотомию UnitOrZeroDivisor (обратимый росток или делитель нуля) |
| `HitsOracle` | Record | запись функционального булева оракула кофинальности попаданий (возвращает true на кофинальных множествах и false на конечных) |
| `hits_oracle_gives_LPO_omega` | Lemma | вывод пропозиционального каскадного рунга LPO_omega из функционального оракула кофинальности HitsOracle |
| `cofinal_by_free_measure` | Definition | явная булева формула проверки кофинальности множества стадий S двукратным применением свободной меры m |
| `free_measure_and_markov_build_hits_oracle` | Lemma | построение функционального оракула HitsOracle из свободного ультрафильтра m и принципа Маркова MP за 0 аксиом выбора |
| `cofinal_join_of_finite_left` | Lemma | ключевая лемма расщепления кофинального объединения: если join A B кофинально и A конечно, то B кофинально |
| `lindenbaum_chain` | Fixpoint | жадная убывающая цепь кофинальных пересечений Линденбаума — Тарского вдоль счётного семейства множеств F : nat -> (nat -> bool) |
| `gen_bit` | Definition | булев выбор стороны на j-м шаге жадного построения Линденбаума — Тарского над счётным семейством образующих F |
| `lindenbaum_chain_cofinal` | Lemma | инвариант кофинальности каждого звена жадной цепи Линденбаума — Тарского lindenbaum_chain O F k |
| `lindenbaum_chain_step_subset` | Lemma | включение (k+1)-го звена жадной цепи Линденбаума — Тарского в k-е звено |
| `lindenbaum_chain_antitone` | Lemma | антитонность жадной цепи Линденбаума — Тарского по номеру шага i <= k |
| `lindenbaum_chain_decides_gen` | Lemma | подчинённость k-го звена цепи Линденбаума выбранной стороне F j или compl (F j) для всех образующих j < k |
| `bform` | Inductive | индуктивный синтаксис булевых термов над счётным семейством образующих множеств F 0, F 1, F 2, ... |
| `beval` | Fixpoint | интерпретация булева терма bform как разрешимого множества стадий nat -> bool над семейством образующих F |
| `bdepth_gen` | Fixpoint | верхняя граница индексов образующих BGen i, встречающихся внутри булева терма A |
| `bval` | Fixpoint | гомоморфная двузначная булева мера на булевой подалгебре, порождённой счётным семейством F, по выбору gen_bit |
| `lindenbaum_chain_determines_bform` | Lemma | согласованность булевой оценки bval O F A с вложением кофинального звена цепи Линденбаума в beval F A или его дополнение |
| `countable_subalgebra_mono` | Theorem | монотонность и корректность (независимость от синтаксической записи) меры bval относительно теоретико-множественного включения beval F A в beval F B |
| `countable_subalgebra_ext` | Corollary | экстенсиональность двузначной меры bval на порождённой счётной подалгебре: поточечно равные множества получают одно и то же значение |
| `countable_subalgebra_free` | Theorem | при оракуле HitsOracle всякий терм с конечным множеством стадий получает значение false |
| `countable_subalgebra_cofinite` | Corollary | продолжение фильтра Фреше на счётной подалгебре: всякое коконечное множество из подалгебры получает меру true |
| `countable_free_ultrafilter_from_hits_oracle` | Theorem | свод: при оракуле HitsOracle функция bval — двузначная свободная мера на булевых термах над счётным семейством F (верх, низ, экстенсиональность, монотонность, «и», «или», «не», конечные множества получают false) |
| `prefix_meet` | Fixpoint | конечное пересечение первых k + 1 множеств счётного семейства A 0 /\ A 1 /\ ... /\ A k |
| `prefix_meet_proj` | Lemma | проекция конечного пересечения prefix_meet A k на любой его сомножитель A j при j <= k |
| `next_hit_sig` | Definition | конструктивный L5-поиск наименьшей стадии n >= bound, попадающей в кофинальное разрешимое множество S |
| `diag_stage` | Fixpoint | строго возрастающая диагональная последовательность стадий, выбирающая очередную точку из prefix_meet A k |
| `diag_stage_hit` | Lemma | принадлежность k-й диагональной стадии diag_stage A Hcof k конечному пересечению prefix_meet A k |
| `diag_stage_strict_inc` | Lemma | строгое возрастание диагональной последовательности стадий diag_stage от шага j к шагу j + 1 |
| `diag_stage_ge_index` | Lemma | оценка снизу k <= diag_stage A Hcof k для k-й диагональной стадии |
| `diag_stage_mono_lt` | Lemma | строгая монотонность последовательности диагональных стадий diag_stage при i < k |
| `diag_pseudo_set` | Definition | разрешимое булево характеристическое множество диагональной псевдопересекающей последовательности стадий |
| `countable_saturation_pseudo_intersection_0ax` | Theorem | счётная насыщенность Хаусдорфа на множествах стадий за 0 аксиом (без LPO и без ультрафильтра): существование разрешимого кофинального псевдопересечения для всякого счётного семейства с кофинальными конечными пересечениями |
| `qmax2` | Definition | вычислимый максимум двух рациональных чисел по булеву сравнению Qle_bool |
| `qmin2` | Definition | вычислимый минимум двух рациональных чисел по булеву сравнению Qle_bool |
| `qmax2_ge_l` | Lemma | оценка левого аргумента сверху максимумом qmax2 a b |
| `qmax2_ge_r` | Lemma | оценка правого аргумента сверху максимумом qmax2 a b |
| `qmax2_lub` | Lemma | свойство точной верхней грани: если a < c и b < c, то qmax2 a b < c |
| `qmin2_le_l` | Lemma | оценка минимума qmin2 a b сверху левым аргументом |
| `qmin2_le_r` | Lemma | оценка минимума qmin2 a b сверху правым аргументом |
| `qmin2_glb` | Lemma | свойство точной нижней грани: если c < a и c < b, то c < qmin2 a b |
| `prefix_qmax` | Fixpoint | поточечный максимум первых k + 1 левых ростковых границ L_seq 0 n .. L_seq k n на стадии n |
| `prefix_qmin` | Fixpoint | поточечный минимум первых k + 1 правых ростковых границ R_seq 0 n .. R_seq k n на стадии n |
| `prefix_qmax_ub` | Lemma | мажорирование i-й левой границы L_seq i n префиксным максимумом prefix_qmax L_seq k n при i <= k |
| `prefix_qmin_lb` | Lemma | минорирование j-й правой границы R_seq j n префиксным минимумом prefix_qmin R_seq k n при j <= k |
| `prefix_qmax_lt_bound` | Lemma | сохранение строгой верхней оценки < c при переходе к конечному префиксному максимуму prefix_qmax |
| `prefix_qmin_gt_bound` | Lemma | сохранение строгой нижней оценки c < при переходе к конечному префиксному минимуму prefix_qmin |
| `good_level` | Definition | булева проверка непустоты вложенного интервала prefix_qmax L_seq k n < prefix_qmin R_seq k n глубины k на стадии n |
| `best_level` | Fixpoint | вычисление наибольшей допустимой глубины вложенности k <= bound на данной стадии n |
| `best_level_ge_and_good` | Lemma | гарантия того, что выбранная глубина best_level не меньше любого корректного уровня K <= bound и сохраняет строгое неравенство концов |
| `eta1_mid` | Definition | явный вычислимый процесс середины глубочайшего допустимого префиксного интервала для eta_1-насыщенности |
| `prefix_qmin_gt_large` | Lemma | m-большинственность множества стадий, где L_seq i строго меньше префиксного минимума первых K + 1 правых границ |
| `good_level_large` | Lemma | m-большинственность множества стадий, на которых корректно определён префиксный интервал глубины K |
| `eta1_countable_order_saturation` | Theorem | для свободной меры m и двух счётных семейств с L_seq i <_m R_seq j при всех i, j росток eta1_mid лежит строго между всеми L_seq k и R_seq k |
| `countable_positive_has_smaller_positive` | Corollary | следствие о глубине бесконечно малых: для всякого счётного семейства m-положительных ростков существует строго меньший их всех m-положительный росток |
| `prefix_qmax_mono` | Lemma | монотонное возрастание префиксного максимума prefix_qmax при расширении числа учитываемых членов i <= k |
| `prefix_qmin_antitone` | Lemma | антитонное убывание префиксного минимума prefix_qmin при расширении числа учитываемых членов i <= k |
| `countable_family_has_upper_bound` | Corollary | следствие шкалы дю Буа-Реймона: всякое счётное семейство ростков в Q^N/m ограничено сверху строго большим ростком |
| `frechet_countable_order_saturation_0ax` | Theorem | безультрафильтровая счётная порядковая насыщенность на уровне фильтра Фреше за 0 аксиом при попарном финальном разделении L_seq i и R_seq j |
| `free_ultrafilter_ladder_and_saturation_capstone` | Theorem | свод четырёх звеньев: ступени rung_dn d без MP; ступени rung d при MP; конечные множества получают false у меры bval; росток eta1_mid между двумя счётными семействами |

**Key lemmas (deep):**

- **`free_measure_gives_wlpo_operator`** - Для свободной меры m правило g ↦ m (seen g) возвращает false ровно тогда, когда g всюду false, и true ровно тогда, когда это не так: ответ на вопрос WLPO дан значением типа bool, поэтому правило можно применять к себе. _(WLPO, operator)_
- **`free_measure_and_markov_give_every_rung`** - Оператор eval_depth_op применяет правило d раз — по одному на каждый квантор; при MP его значение true даёт выигрыш wins d, а false — его отрицание. Отсюда всякая ступень rung d; следствия — LPO_omega, ThreeAnswers, UnitOrZeroDivisor. Без MP тем же путём получаются ступени rung_dn d. _(ladder, MP)_
- **`countable_free_ultrafilter_from_hits_oracle`** - Цепь lindenbaum_chain на шаге j берёт пересечение с F j, если оно кофинально (отвечает оракул), иначе — с дополнением; bval читает выбранные стороны. Доказаны: значения на верхе и низе, экстенсиональность, монотонность, согласие с «и», «или», «не», false на конечных множествах. _(Lindenbaum, oracle)_
- **`countable_saturation_pseudo_intersection_0ax`** - Если каждое конечное пересечение A 0 ∩ … ∩ A k кофинально, то есть разрешимое кофинальное D, которое с некоторого места лежит в каждом A j. Без аксиом, без меры и без LPO: D собрано из первых попаданий в пересечения, найденных поиском. _(pseudo-intersection)_
- **`eta1_countable_order_saturation`** - На стадии n берётся самый глубокий уровень k <= n, на котором максимум первых левых членов меньше минимума первых правых, и середина между ними. При свободной мере m и L_seq i <_m R_seq j росток eta1_mid строго между всеми членами обоих семейств. На уровне фильтра Фреше то же верно «с некоторого места» (frechet_countable_order_saturation_0ax). _(saturation, eta_1)_

**Uniqueness - score 2 (methods).** Новое в корпусе: без аксиом показано, что свободная мера, применённая к себе, решает всякую дважды отрицательную ступень лестницы глубины кванторов, а при посылке MP — всякую ступень rung d; при оракуле HitsOracle построена свободная двузначная мера на счётной подалгебре без выбора; для всякой свободной меры m явный росток eta1_mid разделяет два счётных семейства ростков (счётная порядковая насыщенность Q^N/m).
> _Caveat:_ Содержание классическое: свободные ультрафильтры как объекты высшего типа изучены в обратной математике (Kreuzer 2012; Towsner, «Ultrafilters in Reverse Mathematics»), ультрафильтр на счётной булевой алгебре по Линденбауму — Тарскому, свойство eta_1 Хаусдорфа и насыщенность ультрастепеней (Keisler). Доказана оценка снизу: обратного перехода от ступеней к свободной мере на всех разрешимых множествах нет, поэтому место свободного ультрафильтра на лестнице сверху остаётся горизонтом. Свободная мера, MP и HitsOracle — посылки. Насыщенность доказана для порядка (два счётных семейства), а не для произвольных счётных наборов формул.

---

## #2267 - `src/nonstandard/QuantifiedLosAndLinearElimination.v` - score 2 (methods)

**Fourier-Motzkin quantifier elimination over Q with explicit witnesses, the quantified Los equivalence and Transfer for ordered Q-linear arithmetic over Q^N/m, and the same for the field language from a stage-truth oracle**

- **Topic.** vcons / gcons environments; lterm, decompose_var0; to_dnf, separate_clause, elim_one and fm_witness; fo_lform, fm_elim, fourier_motzkin_correct_Q, quantified_linear_decidable_Q; quantified_linear_los_iff, fourier_motzkin_correct_m, quantified_linear_transfer and four instances; field_fo, FieldStageOracle, choice_free_skolem_witness_Q, full_field_los_with_stage_oracle, full_field_transfer_with_stage_oracle; frechet_positive_existential_transfer_0ax and skolem_lift_qf_matrix_over_measure_0ax.
- **Role.** For Chapters 19.4 and 19.7: lifts the quantifier-free transfer of GermFieldByMeasure.v to formulas with quantifiers — with no premise beyond the ultrafilter for ordered Q-linear arithmetic, and from a stage-truth oracle for the field language with multiplication.
- **Counts.** Qed 55 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, ZArith, Lia, Arith, Bool, List, ConstructiveEpsilon; ToS: nonstandard.GermInfinitesimal; ToS: nonstandard.GermRing; ToS: nonstandard.GermDichotomy; ToS: nonstandard.UltrafilterMeasure; ToS: nonstandard.GermFieldByMeasure; ToS: nonstandard.DerivativeEveryInfinitesimal; ToS: nonstandard.FreeUltrafilterLadderAndSaturation
- **E/R/R.** _Elements:_ формулы первого порядка fo_lform упорядоченной Q-линейной арифметики (константы, сложение, умножение на константу, =, <); формулы field_fo языка поля с умножением и делением; оценки на стадии at_stage e n и окружения ростков e : nat -> GProc. _Roles:_ fm_elim — устранитель кванторов; fm_witness — явное рациональное значение для переменной под квантором существования; choice_free_skolem_sig — поиск первого свидетеля по нумерации дробей; FieldStageOracle — посылка: булева функция, решающая истинность формул field_fo над Q. _Rules:_ всякая формула fo_lform равносильна над Q своей бескванторной форме fm_elim, поэтому её истинность на стадии решается; при всяком ультрафильтре m формула верна в Q^N/m ровно тогда, когда множество стадий истинности большое; отсюда перенос между Q и Q^N/m; для field_fo то же доказано при оракуле FieldStageOracle. _P4:_ квантор существования устраняется конечным перебором нижних и верхних границ с явной серединой; свидетель в Q^N/m собирается по стадиям. Для языка с умножением истинность на стадии — посылка-оракул: теория поля Q неразрешима (J. Robinson 1949), вычислимой такой функции нет.
- **Classical counterpart.** Fourier-Motzkin elimination for linear rational arithmetic (Fourier 1827; Motzkin 1936), Los's theorem on ultraproducts (1955), and the undecidability of the first-order theory of the field Q (J. Robinson 1949) are classical; verified linear quantifier elimination exists in Isabelle/HOL (Nipkow 2008) and for real closed fields in Coq (Cohen and Mahboubi 2012). NEW in the corpus: 0-axiom formalization — every first-order formula of ordered Q-linear arithmetic is equivalent to a quantifier-free one over Q and, for any ultrafilter m, over Q^N/m, which gives the Los equivalence and Transfer with quantifiers for this language; for the field language with multiplication the same two statements are proved from a stage-truth oracle FieldStageOracle, the witness of an existential being found by search over the enumeration of Q.
- **Tags.** Fourier-Motzkin, quantifier elimination, Los theorem, transfer, ultrapower, linear arithmetic, oracle premise, Part XIX, methods
- **Notes.** Создан Carbon (передача «часть-19-второй-проход», заморожена 19.12.2026); принят аудитом 19.12.2026: прочитаны формулировки всех теорем и определения, на которых они стоят, прочитаны все комментарии, файл пересобран в принятой сборке, все 92 объявлений Closed under the global context, coqchk пройден. При приёмке комментарии приведены к доказанному (код не менялся): для языка с умножением названа посылка FieldStageOracle и то, что теория поля Q неразрешима; в шапке имя несуществующего определения skolem_field_proc заменено на choice_free_skolem_sig; из тела доказательства убраны две черновые заметки («Wait: …», «Let us check: …»). Тексты карточки — в редакции аудита.

**Lemmas (92):**

| name | kind | role |
|---|---|---|
| `vcons` | Definition | расширение рациональной оценки переменных nat -> Q новым значением x для связанной переменной индекса де Брёйна 0 |
| `gcons` | Definition | расширение росткового окружения nat -> GProc новым процессом x на месте связанной переменной индекса де Брёйна 0 |
| `vcons_zero` | Lemma | извлечение нулевой переменной из расширенной рациональной оценки vcons x v 0 = x |
| `vcons_succ` | Lemma | сдвиг свободных переменных в расширенной рациональной оценке vcons x v (S j) = v j |
| `gcons_zero` | Lemma | извлечение нулевого процесса из расширенного росткового окружения gcons x e 0 = x |
| `gcons_succ` | Lemma | сдвиг свободных процессов в расширенном ростковом окружении gcons x e (S j) = e j |
| `at_stage_gcons` | Lemma | коммутирование взятия n-й стадии at_stage с расширением контекста де Брёйна gcons / vcons |
| `qeq_negb_trichotomy` | Lemma | конструктивное булево разложение отрицания равенства рациональных чисел negb (Qeq_bool a b) = (a < b) \|\| (b < a) |
| `qlt_negb_trichotomy` | Lemma | конструктивное булево разложение отрицания строгого неравенства negb (Qlt_bool a b) = (b < a) \|\| (a == b) |
| `lterm` | Inductive | синтаксис линейных термов над Q с константами, переменными де Брёйна, сложением, противоположным элементом и рациональным масштабированием |
| `lval` | Fixpoint | вычисление рационального значения линейного терма lterm в оценке переменных v : nat -> Q |
| `lproc` | Definition | покоординатная интерпретация линейного терма lterm как росткового процесса GProc в окружении e |
| `lproc_const` | Lemma | покоординатное значение константного линейного терма lproc e (LConst q) n = q |
| `lproc_add` | Lemma | аддитивность ростковой интерпретации линейных термов lproc на каждой стадии n |
| `lproc_opp` | Lemma | знакообращение ростковой интерпретации линейного терма LOpp на каждой стадии n |
| `lproc_scale` | Lemma | однородность ростковой интерпретации линейного терма LScale c на каждой стадии n |
| `lval_ext` | Lemma | экстенсиональность рационального значения линейного терма lval относительно Qeq-равенства оценок переменных |
| `decompose_var0` | Fixpoint | разложение терма t(x, v) в вид c · x + остаток(v): коэффициент при переменной 0 и терм без неё |
| `decompose_var0_spec` | Lemma | основное тождество линейного разложения: lval (vcons x v) t == c * x + lval v rest |
| `qf_lform` | Inductive | синтаксис бескванторных формул упорядоченной Q-линейной арифметики |
| `qf_lholds` | Fixpoint | булев вычислитель истинности бескванторной линейной формулы qf_lform над Q |
| `qf_lholds_ext` | Lemma | инвариантность булевой истинности qf_lholds относительно Qeq-эквивалентных оценок переменных |
| `qf_holds_m` | Fixpoint | истинность бескванторной линейной формулы в ультрастепени Q^N/m через meq и mlt |
| `qf_linear_los_iff` | Lemma | бескванторная теорема Лося для линейных формул над Q^N/m при любом ультрафильтре m |
| `pos_atom` | Inductive | тип позитивного линейного атома (равенство PAEq или строгое неравенство PALt) |
| `pa_holds` | Definition | булева проверка истинности позитивного линейного атома pos_atom в рациональной оценке v |
| `clause_holds` | Fixpoint | булева истинность конъюнктивного дизъюнкта (списка позитивных линейных атомов) |
| `dnf_holds` | Fixpoint | булева истинность дизъюнктивной нормальной формы (списка конъюнктивных клауз) |
| `clause_holds_app` | Lemma | мультипликативность булевой истинности клаузы clause_holds при конкатенации списков атомов |
| `dnf_holds_app` | Lemma | аддитивность булевой истинности ДНФ dnf_holds при конкатенации списков клауз |
| `dnf_and` | Fixpoint | попарное распределение конъюнкции двух ДНФ в одну дизъюнктивную нормальную форму |
| `dnf_holds_map_prepend` | Lemma | дистрибутивность дописывания фиксированной клаузы c1 ко всем клаузам ДНФ d2 |
| `dnf_holds_and` | Lemma | алгебраическая корректность конъюнкции ДНФ: dnf_holds v (dnf_and d1 d2) = dnf_holds v d1 && dnf_holds v d2 |
| `to_dnf` | Fixpoint | структурное приведение бескванторной линейной формулы (и её отрицания по флагу pol) к эквивалентной позитивной ДНФ |
| `to_dnf_spec` | Lemma | истинность ДНФ to_dnf pol A совпадает с истинностью A (при pol = true) или её отрицания (при pol = false) |
| `qmul_eq_solve` | Lemma | разрешение линейного уравнения c * x == R при c != 0 делением на рациональный коэффициент c |
| `qmul_lt_pos_solve` | Lemma | разрешение строгого неравенства c * x < R при c > 0 в виде верхней грани x < (/ c) * R |
| `qmul_lt_neg_solve` | Lemma | разрешение строгого неравенства c * x < R при c < 0 в виде нижней грани (/ c) * R < x |
| `sep_clause` | Record | запись разделённой относительно переменной 0 клаузы: свободные условия sc_sides, точные корни sc_eqs, нижние грани sc_lowers и верхние грани sc_uppers |
| `empty_sep` | Definition | пустая разделённая клауза без ограничений на элиминируемую переменную x |
| `sep_holds` | Definition | семантика разделённой клаузы sep_clause для значения x и оценки остальных переменных v |
| `separate_atom` | Definition | классификация одного позитивного атома по знаку коэффициента c при переменной 0 с добавлением в соответствующее поле sep_clause |
| `separate_clause` | Fixpoint | последовательное разделение всех атомов конъюнктивной клаузы относительно переменной 0 |
| `separate_atom_spec` | Lemma | эквивалентность семантики separate_atom a sc и конъюнкции исходного атома pa_holds (vcons x v) a с sep_holds v x sc |
| `separate_clause_spec` | Lemma | sep_holds v x (separate_clause c) равносильно истинности клаузы c при значении x переменной 0 |
| `lmax_val` | Fixpoint | вычисление наибольшей рациональной нижней грани по непустому списку линейных термов l0 :: ls |
| `umin_val` | Fixpoint | вычисление наименьшей рациональной верхней грани по непустому списку линейных термов u0 :: us |
| `lmax_val_ge` | Lemma | мажорирование каждого члена списка нижних граней значением максимума lmax_val |
| `lmax_val_in` | Lemma | достижимость максимума lmax_val на одном из термов списка l0 :: ls |
| `umin_val_le` | Lemma | минорирование каждого члена списка верхних граней значением минимума umin_val |
| `umin_val_in` | Lemma | достижимость минимума umin_val на одном из термов списка u0 :: us |
| `atoms_to_qf` | Fixpoint | обратная сборка списка позитивных атомов в бескванторную формулу qf_lform |
| `atoms_to_qf_spec` | Lemma | совпадение булевой оценки собранной формулы atoms_to_qf c с истинностью клаузы clause_holds v c |
| `clause_holds_forall` | Lemma | характеризация истинности клаузы через истинность всех входящих в неё позитивных атомов |
| `elim_sep_atoms` | Definition | шаг исключения переменной Фурье — Моцкина для одной разделённой клаузы (подстановка e0 при наличии равенства или попарные неравенства l < u) |
| `witness_sep` | Definition | явное вычисление рационального свидетеля Фурье — Моцкина (корень e0, сдвиг на +-1 или середина между lmax_val и umin_val) |
| `elim_sep_sound` | Lemma | необходимость условий Фурье — Моцкина elim_sep_atoms при существовании рационального решения x разделённой клаузы |
| `witness_sep_spec` | Lemma | достаточность и явная верификация свидетеля witness_sep v sc при выполнении условий Фурье — Моцкина elim_sep_atoms |
| `elim_dnf_to_qf` | Fixpoint | дизъюнкция результатов элиминации Фурье — Моцкина по всем клаузам ДНФ |
| `witness_dnf` | Fixpoint | выбор рационального свидетеля первой выполнимой клаузы ДНФ |
| `elim_one` | Definition | конструктивный оператор элиминации одного квантора существования exists x над бескванторной линейной формулой |
| `fm_witness` | Definition | явная рациональная функция Сколема (nat -> Q) -> Q для одного элиминируемого квантора существования |
| `elim_one_sound` | Lemma | звучность одношаговой элиминации квантора существования elim_one над Q |
| `fm_witness_spec` | Lemma | корректность явной функции Сколема fm_witness: из истинности elim_one B следует истинность B на значении fm_witness B v |
| `fo_lform` | Inductive | синтаксис формул первого порядка упорядоченной Q-линейной арифметики с произвольно вложенными кванторами FOLExists и FOLForall |
| `fo_holds_Q` | Fixpoint | стандартная тарскиевская истинность первопорядковой линейной формулы fo_lform над полем рациональных чисел Q |
| `fo_holds_m` | Fixpoint | тарскиевская истинность первопорядковой линейной формулы fo_lform в ультрастепени Q^N/m (кванторы пробегают все процессы GProc) |
| `fm_elim` | Fixpoint | рекурсивная конструктивная процедура полной элиминации кванторов Фурье — Моцкина из fo_lform в qf_lform |
| `fourier_motzkin_correct_Q` | Theorem | для всякой формулы A и оценки v: A верна над Q ровно тогда, когда булева проверка бескванторной формы fm_elim A возвращает true (0 аксиом, без classic и без выбора) |
| `quantified_linear_decidable_Q` | Corollary | конструктивная разрешимость всякой первопорядковой формулы упорядоченной Q-линейной арифметики над Q |
| `quantified_linear_los_iff` | Theorem | при всяком ультрафильтре m формула fo_lform с кванторами верна в Q^N/m ровно тогда, когда множество стадий, где верна её бескванторная форма fm_elim, большое (0 аксиом) |
| `fourier_motzkin_correct_m` | Theorem | эквивалентность всякой кванторной линейной формулы и её бескванторной формы Фурье — Моцкина непосредственно в ультрастепени Q^N/m |
| `quantified_linear_transfer` | Theorem | при всяком ультрафильтре m: формула fo_lform верна при всех оценках в Q ровно тогда, когда она верна при всех окружениях в Q^N/m |
| `quantified_linear_sentence_transfer` | Corollary | следствие о переносе замкнутых предложений первого порядка упорядоченной линейной арифметики между Q и Q^N/m |
| `transfer_midpoint_density_m` | Example | вывод плотного линейного порядка (forall x < y, exists z, x < z < y) в Q^N/m прямым применением кванторного принципа переноса |
| `transfer_divisible_group_m` | Example | в Q^N/m для ненулевой рациональной константы c и ростка x есть росток y с c · y = x по мере m (через перенос) |
| `transfer_no_endpoints_m` | Example | вывод отсутствия наибольшего и наименьшего элементов в Q^N/m через двукванторный принцип переноса |
| `transfer_abs_decomp_m` | Example | вывод существования неотрицательного модуля (y >= 0 /\ (y = x \/ y = -x)) в Q^N/m через кванторный перенос |
| `field_fo` | Inductive | синтаксис формул первого порядка полного нелинейного языка упорядоченного поля (+, *, -, /, =, <) с произвольными кванторами |
| `value_ext_lem` | Fixpoint | экстенсиональность вычисления нелинейного полевого терма GermFieldByMeasure.term при поточечном равенстве оценок |
| `holds_ext_eq` | Lemma | экстенсиональность булевой истинности бескванторной полевой формулы GermFieldByMeasure.formula |
| `field_holds_Q` | Fixpoint | тарскиевская истинность первопорядковой формулы полного языка упорядоченного поля над Q |
| `field_holds_m` | Fixpoint | тарскиевская истинность первопорядковой формулы полного языка упорядоченного поля над ультрастепенью Q^N/m |
| `FieldStageOracle` | Record | запись булева стадийного оракула истинности формул первого порядка полного языка поля над Q |
| `choice_free_skolem_sig` | Definition | поиск первого рационального свидетеля по нумерации дробей: из существования q с P q = true строится такое q (без выбора) |
| `choice_free_skolem_witness_Q` | Lemma | при оракуле FieldStageOracle есть росток x, который на каждой стадии, где оракул подтверждает «существует», даёт свидетеля (поиск по нумерации дробей, без выбора) |
| `full_field_los_with_stage_oracle` | Theorem | при оракуле FieldStageOracle и ультрафильтре m формула field_fo верна в Q^N/m ровно тогда, когда множество стадий, где оракул отвечает true, большое; выбор не используется |
| `full_field_transfer_with_stage_oracle` | Theorem | при оракуле FieldStageOracle и ультрафильтре m формула field_fo верна при всех оценках в Q ровно тогда, когда она верна при всех окружениях в Q^N/m |
| `frechet_positive_existential_transfer_0ax` | Theorem | если бескванторное условие B имеет рациональное решение на каждой стадии начиная с N, то есть росток x, для которого B верно с некоторого места (без меры, без оракула, без выбора) |
| `frechet_reciprocal_of_one_plus_delta_0ax` | Example | конкретный нелинейный пример L5-подъёма на уровне Фреше: построение обратного процесса к 1 + delta без ультрафильтра |
| `skolem_lift_qf_matrix_over_measure_0ax` | Theorem | если бескванторное условие B имеет рациональное решение на каждой стадии большого разрешимого множества S, то есть росток x, для которого B верно по мере m (поиск по нумерации дробей, без оракула и без выбора) |
| `quantified_los_and_linear_elimination_capstone` | Theorem | свод пяти звеньев: устранение кванторов над Q; равносильность Лося для fo_lform; перенос для fo_lform; равносильность Лося для field_fo при оракуле; подъём решения бескванторного условия с хвоста стадий до ростка |

**Key lemmas (deep):**

- **`fourier_motzkin_correct_Q`** - Для всякой формулы A языка fo_lform и всякой оценки v: A верна над Q ровно тогда, когда булева проверка бескванторной формы fm_elim A возвращает true. Следствие — истинность A над Q решается (quantified_linear_decidable_Q). Шаг: приведение к ДНФ, разделение атомов на границы для переменной, середина между наибольшей нижней и наименьшей верхней. _(quantifier elimination)_
- **`quantified_linear_los_iff`** - При всяком ультрафильтре m формула с любой вложенностью кванторов верна в Q^N/m ровно тогда, когда множество стадий истинности её бескванторной формы большое. Свидетель квантора существования в Q^N/m — росток, собранный из fm_witness по стадиям. _(Los theorem)_
- **`quantified_linear_transfer`** - Формула fo_lform верна при всех оценках в Q ровно тогда, когда верна при всех окружениях в Q^N/m. Четыре примера: плотность, делимость на ненулевую константу, отсутствие концов, существование модуля. _(transfer)_
- **`full_field_los_with_stage_oracle`** - То же для языка поля с умножением и делением — при посылке FieldStageOracle (булева функция, решающая истинность field_fo над Q). Свидетель для квантора существования находит поиск по нумерации дробей (choice_free_skolem_witness_Q); выбор не используется. _(oracle, Skolem)_
- **`skolem_lift_qf_matrix_over_measure_0ax`** - Без оракула: если бескванторное условие поля решается в Q на каждой стадии большого разрешимого множества, то решение есть и в Q^N/m. На уровне Фреше — frechet_positive_existential_transfer_0ax; пример — обратный к 1 + delta. _(existential lifting)_

**Uniqueness - score 2 (methods).** Новое в корпусе: без аксиом перенос Лося из GermFieldByMeasure.v, доказанный там для бескванторных формул, поднят на формулы с кванторами: для упорядоченной Q-линейной арифметики — при всяком ультрафильтре m, через устранение кванторов Фурье — Моцкина с явными рациональными свидетелями; для языка поля с умножением — при посылке-оракуле FieldStageOracle, со свидетелем, найденным поиском по нумерации дробей.
> _Caveat:_ Содержание классическое: устранение кванторов Фурье — Моцкина, теорема Лося; проверенное устранение кванторов для линейной арифметики есть в Isabelle (Nipkow 2008), для вещественно замкнутых полей — в Coq (Cohen, Mahboubi 2012). Для языка с умножением теоремы стоят на посылке FieldStageOracle: теория поля Q неразрешима (J. Robinson 1949), поэтому такой оракул — невычислимая функция, и без него перенос доказан только для бескванторных условий (подъём решения до ростка). Ультрафильтр m — посылка. Перенос доказан для формул, верных при всех оценках свободных переменных; для замкнутого предложения — отдельное следствие с условием на бескванторную форму.

---

## #2268 - `src/nonstandard/InfinitesimalCalculusAndTranscendentals.v` - score 2 (methods)

**Rules of differentiation directly on one_shadow, the converse to has_derivative without omniscience premises under a Lipschitz or monotone secant, LPO on a spike family, and the shadows of the series quotients of exp and ln**

- **Topic.** converges_add / mul / inv; one_shadow_add, one_shadow_mul, one_shadow_inv, one_shadow_div, one_shadow_chain; locally_lipschitz_secant, lipschitz_secant_single_step_gives_derivative_0ax, polynomial_has_locally_lipschitz_secant; locally_convex_secant, convex_two_steps_give_derivative_0ax; MP_antitone_sigma1, mp_antitone_sigma1_gives_the_derivative; spike_fn, spike_derivative_iff_decided_stream, every_spike_differentiable_iff_LPO; exp_partial, ln1p_partial, exp_zero_hyperfinite_shadow, ln_one_hyperfinite_shadow, exp_partial_is_cauchy, exp_real, exp_true_quotient_shadow_is_exp_real.
- **Role.** For Chapter 19.2: the rules of calculus stated on the shadow of the quotient itself; the premise LPO_omega of the converse in DerivativeEveryInfinitesimal.v is removed where the secant has a modulus and weakened for arbitrary f; the quotients of exp and ln are tied to the Cauchy processes of Part IV.
- **Counts.** Qed 70 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, ZArith, Lia, Arith, Bool, List, ConstructiveEpsilon; ToS: CauchyReal; ToS: SeriesConvergence; ToS: Differentiation; ToS: foundation.RoleLimitLadder; ToS: nonstandard.GermInfinitesimal; ToS: nonstandard.GermRing; ToS: nonstandard.DerivativeEveryInfinitesimal; ToS: nonstandard.StandardPart; ToS: nonstandard.UltrafilterMeasure; ToS: nonstandard.GermFieldByMeasure
- **E/R/R.** _Elements:_ функции f : Q -> Q; ненулевые бесконечно малые шаги h : GProc (step h); частичные суммы рядов exp_partial n x и ln1p_partial n u; процессы Коши CauchySeq Части IV. _Roles:_ one_shadow f x L — тень разностного отношения вдоль всякого шага; locally_lipschitz_secant и locally_convex_secant — условия на секущую, при которых обратный переход идёт без посылок о всеведении; spike_fn g — семейство функций с одной «иглой» на месте первого попадания нити g; exp_real x — процесс Коши частичных сумм экспоненты. _Rules:_ правила суммы, произведения, обратной величины, частного и композиции доказаны прямо для one_shadow; при липшицевой секущей сходимость отношения вдоль одного шага delta даёт has_derivative, при монотонной секущей хватает шагов +delta и -delta; для произвольной f обратный переход доказан при посылке MP_antitone_sigma1, которая следует из LPO_omega; «всякая spike_fn g имеет производную 0 в нуле» равносильно LPO; отношения рядов экспоненты в нуле и логарифма в единице имеют тень 1. _P4:_ правила доказаны на самих ростках отношений, без перехода к определению через эпсилон и дельту; там, где у секущей есть модуль, посылка о всеведении не используется. Для экспоненты в точке x отношение на стадии n взято по частичной сумме номера n + 1; доказано, что его разность с n-м членом exp_real x стремится к нулю.
- **Classical counterpart.** Differentiation by standard parts of infinitesimal quotients (Robinson 1966; Keisler 1976), Caratheodory's form of the chain rule, Brouwerian counterexamples calibrating LPO (Bridges and Richman 1987; Ishihara), and the series of exp and ln(1+u) are classical. NEW in the corpus: 0-axiom formalization — the sum, product, reciprocal, quotient and chain rules proved directly on one_shadow of DerivativeEveryInfinitesimal.v; the converse one_shadow -> has_derivative without LPO_omega for functions with a locally Lipschitz secant (from the single step delta) and with monotone secant slopes (from the two steps +delta and -delta); for arbitrary f the premise weakened to MP_antitone_sigma1; a spike family whose differentiability at 0 is equivalent to LPO; the stage-coupled quotients of exp and ln.
- **Tags.** infinitesimal derivative, standard part, chain rule, LPO, Brouwerian counterexample, exponential, logarithm, Part XIX, methods
- **Notes.** Создан Carbon (передача «часть-19-второй-проход», заморожена 19.12.2026); принят аудитом 19.12.2026: прочитаны формулировки всех теорем и определения, на которых они стоят, прочитаны все комментарии, файл пересобран в принятой сборке, все 91 объявлений Closed under the global context, coqchk пройден. При приёмке комментарии приведены к доказанному (код не менялся): в заголовке сняты «zero-premise» и «sharp LPO barrier»: обратный переход без посылок доказан при условии на секущую, равносильность с LPO — для семейства spike_fn; «strictly weaker than LPO_omega» заменено на «следует из LPO_omega» (строгость не доказана); «all C^{1,1} functions» и «every smooth … process» сняты; об экспоненте в точке x сказано доказанное (близость к членам exp_real x), а не cauchy_equiv. Тексты карточки — в редакции аудита.

**Lemmas (91):**

| name | kind | role |
|---|---|---|
| `qmult_le_l_nonneg` | Lemma | монотонность умножения нестрогого рационального неравенства слева на неотрицательный множитель 0 <= z |
| `converges_qabs_iff` | Lemma | эквивалентность двусторонней линейной сходимости StandardPart.converges и модульной записи \|x_n - L\| < eps |
| `converges_ext` | Lemma | сохранение стандартной части StandardPart.converges при поточечной Qeq-замене процесса |
| `converges_eq` | Lemma | совместимость стандартной части StandardPart.converges с Qeq-равенством предельного значения L1 == L2 |
| `converges_to_zero_iff_infinitesimal` | Lemma | отождествление процессов с нулевой рациональной тенью и бесконечно малых ростков g_infinitesimal |
| `converges_shift_zero` | Lemma | характеризация тени converges x L через бесконечную малость разности x_n - L |
| `converges_is_finite` | Lemma | ограниченность (принадлежность кольцу конечных ростков g_finite) всякого процесса, имеющего рациональную тень |
| `converges_add` | Lemma | аддитивность операции взятия тени st(x + y) = st(x) + st(y) на сходящихся процессах |
| `converges_opp` | Lemma | знакообращение операции взятия тени st(-x) = -st(x) |
| `converges_scale` | Lemma | однородность операции взятия тени st(c * x) = c * st(x) |
| `converges_mul` | Lemma | мультипликативность операции взятия тени st(x * y) = st(x) * st(y) через идеал бесконечно малых в конечных ростках |
| `converges_inv` | Lemma | тень обратного процесса st(1 / x) = 1 / st(x) при ненулевой тени st(x) != 0 |
| `one_shadow_ext` | Lemma | инвариантность универсальной инфинитезимальной производной one_shadow относительно поточечного равенства функций |
| `one_shadow_eq` | Lemma | инвариантность значения инфинитезимальной производной one_shadow относительно Qeq-равенства наклона |
| `one_shadow_step_diff_infinitesimal` | Lemma | бесконечная малость приращения f(x + h_n) - f(x) вдоль любого бесконечно малого шага h при наличии one_shadow |
| `one_shadow_step_continuity` | Lemma | инфинитезимальная непрерывность st(f(x + h)) = f(x) вдоль всякого шага h как прямое следствие one_shadow |
| `one_shadow_const` | Theorem | инфинитезимальная производная константы one_shadow (fun _ => c) x 0 = 0 |
| `one_shadow_id` | Theorem | инфинитезимальная производная тождественной функции one_shadow (fun w => w) x 1 = 1 |
| `one_shadow_add` | Theorem | прямое инфинитезимальное правило суммы для универсальной производной one_shadow (без перехода к epsilon-delta) |
| `one_shadow_scale` | Theorem | прямое инфинитезимальное правило вынесения постоянного множителя для one_shadow |
| `one_shadow_opp` | Theorem | прямое инфинитезимальное правило смены знака для one_shadow |
| `one_shadow_sub` | Theorem | прямое инфинитезимальное правило разности для one_shadow |
| `one_shadow_mul` | Theorem | чисто инфинитезимальное правило произведения Лейбница для one_shadow через непрерывность f(x + h_n) -> f(x) |
| `one_shadow_inv` | Theorem | чисто инфинитезимальное правило дифференцирования обратной величины 1 / g(w) при g(x) != 0 |
| `one_shadow_div` | Theorem | чисто инфинитезимальное правило производной частного f(w) / g(w) для one_shadow |
| `one_shadow_chain` | Theorem | правило композиции g(f(w)) для one_shadow при условии, что g уважает равенство дробей (0 аксиом, без LPO_omega) |
| `locally_lipschitz_secant` | Definition | условие локальной липшицевости разностного отношения по шагу вокруг точки x |
| `lipschitz_secant_single_step_gives_derivative_0ax` | Theorem | для функции с локально липшицевой секущей сходимость отношения вдоль одного шага delta даёт has_derivative (0 аксиом, без LPO_omega) |
| `lipschitz_secant_one_shadow_iff_derivative_0ax` | Corollary | при локально липшицевой секущей one_shadow f x L равносильно has_derivative f x L (0 аксиом, без LPO_omega) |
| `poly_secant` | Fixpoint | многочлен секущей: poly p (x + u) − poly p x = u · poly_secant p x u |
| `poly_secant_identity` | Lemma | алгебраическое тождество poly p (x + h) - poly p x == h * poly_secant p x h для всех многочленов |
| `poly_bound` | Fixpoint | вычислимая мажоранта модуля значений многочлена poly p на шаре радиуса B |
| `poly_bound_nonneg` | Lemma | неотрицательность мажоранты poly_bound p B при B >= 0 |
| `poly_abs_le_bound` | Lemma | оценка \|poly p w\| <= poly_bound p B для всех точек шара \|w\| <= B |
| `poly_lip_const` | Fixpoint | вычислимая константа Липшица многочлена poly p на шаре радиуса B |
| `poly_lip_const_nonneg` | Lemma | неотрицательность константы Липшица poly_lip_const p B при B >= 0 |
| `poly_lipschitz_on_ball` | Lemma | оценка Липшица \|poly p w1 - poly p w2\| <= poly_lip_const p B * \|w1 - w2\| на шаре радиуса B |
| `poly_secant_lip` | Fixpoint | вычислимая константа Липшица разделённой разности poly_secant p x на окрестности точки x |
| `poly_secant_lip_nonneg` | Lemma | неотрицательность константы Липшица секущей poly_secant_lip p B |
| `polynomial_has_locally_lipschitz_secant` | Theorem | доказательство принадлежности всякого многочлена с рациональными коэффициентами классу locally_lipschitz_secant в каждой точке x |
| `locally_convex_secant` | Definition | локальная монотонность наклонов секущих (лемма о трёх хордах выпуклой функции вокруг точки x) |
| `convex_two_steps_give_derivative_0ax` | Theorem | для функции с монотонной секущей вокруг x (locally_convex_secant; таково свойство выпуклых функций) совпадение теней вдоль шагов +delta и -delta даёт has_derivative, без LPO_omega |
| `MP_antitone_sigma1` | Definition | принцип типа Маркова для убывающих по k семейств разрешимых предикатов: если неверно, что при каждом k есть попадание, то при некотором N попаданий нет; следует из LPO_omega (обратное не доказано) |
| `lpo_omega_implies_mp_antitone_sigma1` | Lemma | вывод монотонного принципа MP_antitone_sigma1 из каскадного принципа LPO_omega |
| `delta_antitone_succ` | Lemma | убывание базового бесконечно малого шага delta (S k) <= delta k |
| `mp_antitone_sigma1_gives_the_derivative` | Theorem | для произвольной f : Q -> Q переход one_shadow -> has_derivative доказан при посылке MP_antitone_sigma1 (она следует из LPO_omega; обратное следование не доказано) |
| `first_hit` | Definition | булев индикатор момента первого срабатывания булевой нити g |
| `first_hit_true_gives_hit` | Lemma | истинность исходной нити g n = true в точке её первого срабатывания first_hit g n = true |
| `first_hit_unique` | Lemma | единственность момента первого срабатывания first_hit g i = true (не более одного импульса на всей оси N) |
| `exists_hit_has_first_hit` | Lemma | извлечение наименьшего момента первого срабатывания k <= n из любого попадания g n = true вполне-фундированной индукцией |
| `candidate_delta_idx` | Definition | номер k, вычисленный из дроби q по целой части 1/q: для q = delta k он равен k |
| `candidate_delta_idx_of_eq_delta` | Lemma | если q равно delta k как дробь, то candidate_delta_idx q = k |
| `spike_fn` | Definition | Qeq-экстенсиональное семейство брауэровых игольчатых функций spike_fn g, ставящее зубец высоты delta k в точке delta k ровно в момент первого срабатывания g |
| `spike_fn_qeq_ext` | Theorem | spike_fn g уважает равенство дробей: равным дробям отвечают равные значения |
| `spike_fn_zero` | Lemma | равенство нулю игольчатой функции spike_fn g в начале координат 0 |
| `delta_strict_antitone` | Lemma | строгое убывание последовательности бесконечно малых delta k < delta j при j < k |
| `spike_derivative_iff_decided_stream` | Theorem | функция spike_fn g имеет производную 0 в нуле ровно тогда, когда о нити g решено: в ней есть попадание или она вся из нулей |
| `every_spike_differentiable_iff_LPO` | Corollary | «всякая функция spike_fn g имеет производную 0 в нуле» равносильно LPO |
| `fact_Q` | Fixpoint | рациональный факториал k! для членов степенного ряда экспоненты |
| `fact_Q_pos` | Lemma | строгая положительность рационального факториала 0 < fact_Q k |
| `fact_Q_ge_pow2` | Lemma | оценка снизу факториала степенью двойки 2^j <= (j + 1)! для мажорирования хвоста экспоненты |
| `exp_partial` | Fixpoint | частичная сумма степенного ряда Тейлора экспоненты sum_{m=0}^N x^m / m! |
| `geom_sum_pos` | Fixpoint | конечная геометрическая сумма r + r^2 + ... + r^N для оценки остатка степенных рядов |
| `qpow_nonneg` | Lemma | неотрицательность степени Qpow r k при r >= 0 |
| `qpow_pos` | Lemma | строгая положительность степени Qpow r k при r > 0 |
| `qabs_qpow` | Lemma | мультипликативность модуля на натуральных степенях \|u^k\| == \|u\|^k |
| `geom_sum_pos_bound_half` | Lemma | равномерная оценка геометрической суммы r + ... + r^N <= 2 * r при 0 <= r <= 1/2 |
| `exp_zero_quotient` | Definition | гиперконечное разностное отношение экспоненты в нуле (exp_partial (S n) (h n) - 1) / h n вдоль бесконечно малого шага h |
| `exp_zero_quotient_error_le` | Lemma | явная линейная оценка остатка \|(exp_{N+1}(u) - 1)/u - 1\| <= \|u\| для всех ненулевых \|u\| <= 1 |
| `exp_zero_hyperfinite_shadow` | Theorem | для всякого ненулевого бесконечно малого шага h отношение (exp_{n+1}(h_n) − 1) / h_n сходится к 1 (0 аксиом) |
| `alt_sign` | Fixpoint | знакочередующийся множитель (-1)^k для ряда Меркатора натурального логарифма |
| `qabs_alt_sign` | Lemma | единичный модуль знакочередующегося множителя \|(-1)^k\| == 1 |
| `ln1p_partial` | Fixpoint | частичная сумма ряда Меркатора ln(1 + u) = u - u^2/2 + ... + (-1)^{N-1} u^N / N |
| `ln_one_quotient` | Definition | гиперконечное разностное отношение логарифма в единице ln1p_partial (S n) (h n) / h n |
| `ln_one_quotient_error_le` | Lemma | явная оценка остатка \|ln_{N+1}(1 + u)/u - 1\| <= 2 * \|u\| при 0 < \|u\| <= 1/2 |
| `ln_one_hyperfinite_shadow` | Theorem | для всякого ненулевого бесконечно малого шага h отношение ln_{n+1}(1 + h_n) / h_n сходится к 1 (0 аксиом) |
| `qceil_nat` | Definition | строгая натуральная верхняя грань модуля рационального числа \|q\| < qceil_nat q |
| `qabs_lt_qceil_nat` | Lemma | доказательство неравенства Архимеда \|q\| < qceil_nat q через целочисленное деление с остатком |
| `exp_term_ratio_half` | Lemma | убывание соседних членов ряда экспоненты не менее чем вдвое начиная с номера k >= 2 * qceil_nat x |
| `exp_term_geometric_decay` | Lemma | геометрическое затухание членов ряда экспоненты со скоростью (1/2)^d после порога K >= 2 * qceil_nat x |
| `half_power_sum` | Fixpoint | конечная сумма диадических долей 1/2 + 1/4 + ... + 1/2^d |
| `half_power_sum_le_1` | Lemma | оценка сверху суммы диадических долей half_power_sum d <= 1 |
| `exp_tail_bound` | Lemma | оценка хвоста частичных сумм экспоненты \|exp_{m+d}(x) - exp_m(x)\| <= \|x^m / m!\| при m >= 2 * qceil_nat x |
| `exp_partial_is_cauchy` | Theorem | фундаментальность последовательности частичных сумм экспоненты exp_partial n x для всякого рационального x |
| `exp_real` | Definition | вещественное число Части IV CauchySeq, задаваемое процессом частичных сумм экспоненты exp(x) |
| `pow_secant` | Fixpoint | рекуррентная разделённая разность ((x + u)^m - x^m) / u степени m |
| `pow_secant_identity` | Lemma | тождество (x + u)^m − x^m = u · pow_secant m x u |
| `pow_secant_linear_error` | Lemma | равномерная оценка отклонения степенной секущей от производной \|pow_secant m x u - m x^{m-1}\| <= \|u\| * (2B)^m на шаре радиуса B >= 1 |
| `exp_series_uniform_bound` | Lemma | равномерная по степени усечения N верхняя оценка частичных сумм exp_partial N R при R >= 0 |
| `exp_true_quotient_shadow_is_exp_real` | Theorem | для всякого рационального x и всякого шага h разность между отношением (exp_{n+1}(x + h_n) − exp_{n+1}(x)) / h_n и n-м членом процесса exp_real x стремится к нулю (0 аксиом) |
| `infinitesimal_calculus_and_transcendentals_capstone` | Theorem | свод пяти звеньев: правило произведения и правило композиции для one_shadow; обратный переход по одному шагу delta при липшицевой секущей; равносильность с LPO на семействе spike_fn; тени 1 у отношений экспоненты в нуле и логарифма в единице |

**Key lemmas (deep):**

- **`one_shadow_chain`** - Если one_shadow f x Lf и one_shadow g (f x) Lg, а g уважает равенство дробей, то one_shadow (g ∘ f) x (Lg · Lf). Трудное место — стадии, где f(x + h_n) = f(x): шаг для g подменяется ненулевым возмущённым шагом, и тень от этого не меняется. _(chain rule)_
- **`lipschitz_secant_single_step_gives_derivative_0ax`** - Если секущая f вокруг x липшицева по шагу и отношение вдоль одного шага delta сходится к L, то has_derivative f x L. Посылка LPO_omega не используется; все многочлены имеют такую секущую (polynomial_has_locally_lipschitz_secant). _(converse, modulus)_
- **`convex_two_steps_give_derivative_0ax`** - Если секущая вокруг x монотонна по шагу (как у выпуклых функций) и отношения вдоль +delta и −delta сходятся к одному L, то has_derivative f x L. _(converse, convexity)_
- **`every_spike_differentiable_iff_LPO`** - spike_fn g равна q в точке q = delta k, где k — первое попадание нити g, и нулю в остальных точках; она уважает равенство дробей. Её производная в нуле равна 0 ровно тогда, когда о нити решено «есть попадание или нет»; для всех g сразу — это LPO. _(LPO, spike)_
- **`exp_true_quotient_shadow_is_exp_real`** - Частичные суммы exp_partial n x — процесс Коши exp_real x. Для всякого шага h отношение (exp_{n+1}(x + h_n) − exp_{n+1}(x)) / h_n отличается от n-го члена exp_real x на величину, стремящуюся к нулю. В нуле и для логарифма в единице тень равна 1 (exp_zero_hyperfinite_shadow, ln_one_hyperfinite_shadow). _(exponential, Part IV)_

**Uniqueness - score 2 (methods).** Новое в корпусе: без аксиом правила дифференцирования (сумма, произведение, обратная величина, частное, композиция) доказаны прямо для тени разностного отношения one_shadow; обратный переход к has_derivative доказан без посылки LPO_omega для функций с липшицевой секущей (по одному шагу delta; все многочлены таковы) и с монотонной секущей (по двум шагам); на семействе spike_fn дифференцируемость в нуле равносильна LPO; отношения рядов экспоненты и логарифма связаны с процессами Коши Части IV.
> _Caveat:_ Содержание классическое: исчисление через стандартную часть (Robinson, Keisler), форма Каратеодори для правила композиции, брауэровы контрпримеры с LPO. Равносильность с LPO доказана для утверждения «всякая spike_fn g дифференцируема в нуле», а не как нижняя оценка цены обратного перехода one_shadow -> has_derivative: для произвольной f он доказан при MP_antitone_sigma1, и то, что эта посылка строго слабее LPO_omega, не доказано. Для экспоненты и логарифма взяты отношения частичных сумм, связанных со стадией (номер суммы n + 1 на стадии n); для экспоненты в точке x доказана близость к членам exp_real x, производная функции со значениями в CauchySeq не определяется. Логарифм — только в единице.

---

## #2269 - `src/nonstandard/LoebMeasureVitaliAndAmenability.v` - score 2 (methods)

**Hyperfinite counting probability and its shadow: density 1/2 of the even numbers and the length of a grid interval without an ultrafilter, a finitely additive CauchySeq shadow under any ultrafilter, Folner averages on Z against doubling by translations, and anchors for Vitali and Hamel**

- **Topic.** count_up_to, hyperfinite_prob, loeb_premeasure with complement, disjoint additivity and singletons; evens_loeb_density_half, evens_undecided_by_frechet_yet_loeb_half, loeb_interval_is_length; is_loeb_shadow_m with loeb_measure_m_exists / unique / disjoint_additive / agrees_with_premeasure; zsum_window, folner_Z, folner_Z_shift_infinitesimal, no_paradoxical_doubling_on_Z_0ax; same_Q_coset, vitali_shifts_disjoint, vitali_arithmetic_core, cauchy_zero_decision_gives_WLPO, q_additive_is_linear_on_Q, no_continuous_hamel_projection_0ax.
- **Role.** For Chapters 19.4-19.6: proves the density 1/2 of the even numbers named in Chapters 19.4 and 19.5; gives the shadow of the hyperfinite counting measure on internal sets; sets the translations of Z against the two rotations of ParadoxicalDoubling.v; gives machine anchors for the Vitali and Hamel entries of Chapter 19.6.
- **Counts.** Qed 66 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, ZArith, Lia, Arith, Bool, List; ToS: CauchyReal; ToS: foundation.RoleLimitLadder; ToS: nonstandard.GermInfinitesimal; ToS: nonstandard.GermRing; ToS: nonstandard.GermDichotomy; ToS: nonstandard.UltrafilterMeasure; ToS: nonstandard.GermFieldByMeasure; ToS: nonstandard.DerivativeEveryInfinitesimal; ToS: nonstandard.InfinitesimalCalculusAndTranscendentals; ToS: nonstandard.StandardPart
- **E/R/R.** _Elements:_ внутренние множества A : nat -> nat -> bool на сетках {0, …, n}; разрешимые множества целых E : Z -> bool и окна [-n, n]; процессы Коши CauchySeq; аддитивные отображения Q -> Q и CauchySeq -> CauchySeq. _Roles:_ hyperfinite_prob A — доля точек сетки стадии n, попавших в A; loeb_premeasure A L — рациональная тень этой доли, когда доля сходится; is_loeb_shadow_m m A P — тень-процесс Коши при ультрафильтре m; folner_Z E — среднее по окну [-n, n]. _Rules:_ доля чётных сходится к 1/2, доля сеточного промежутка [a, b) — к b − a, без ультрафильтра; при всяком ультрафильтре m у каждого внутреннего множества есть тень-процесс Коши, единственная с точностью до cauchy_equiv и конечно-аддитивная, а при свободной мере она согласна с рациональной тенью; среднее по окну меняется при сдвиге на бесконечно малую, поэтому конечный набор непересекающихся разрешимых кусков Z сдвигами не удваивается. _P4:_ где доля на сетке сходится, тень дана самим процессом, без ультрафильтра (промежутки, чётные числа); где доля колеблется, сторону выбирает ультрафильтр — посылка теорем. Тень конечно-аддитивна; счётно-аддитивное продолжение Лёба в файле не строится. Сдвиги Z сохраняют среднее по окну; у двух вращений из ParadoxicalDoubling.v сохраняемой меры нет.
- **Classical counterpart.** The Loeb construction from a hyperfinite counting measure (Loeb 1975), Folner sequences and the amenability of Z, which excludes paradoxical decompositions by translations (von Neumann 1929; Folner 1955; Tarski), the Vitali set (1905), and Cauchy's functional equation with Hamel bases (Cauchy 1821; Hamel 1905) are classical. NEW in the corpus: 0-axiom formalization — the counting ratio on the grids {0..n} converges to 1/2 for the even numbers and to b - a for a grid interval, with no ultrafilter; under any ultrafilter every internal set has a CauchySeq shadow of its counting ratio, unique and finitely additive; Folner averages on Z are shift-invariant up to an infinitesimal, so Z has no doubling of decidable pieces by translations; the arithmetic core of the Vitali argument, WLPO from deciding equality to zero, and the vanishing of an additive functional continuous at 0 that vanishes at 1.
- **Tags.** Loeb measure, hyperfinite counting, asymptotic density, Folner, amenability, Vitali, Cauchy functional equation, Part XIX, methods
- **Notes.** Создан Carbon (передача «часть-19-второй-проход», заморожена 19.12.2026); принят аудитом 19.12.2026: прочитаны формулировки всех теорем и определения, на которых они стоят, прочитаны все комментарии, файл пересобран в принятой сборке, все 88 объявлений Closed under the global context, coqchk пройден. При приёмке комментарии приведены к доказанному (код не менялся): в заголовке и шапке «Loeb measure» заменено на «тень считающей меры» с пометкой, что счётно-аддитивное продолжение не строится; «Lebesgue length … on [a, b]» — на длину сеточного промежутка [a, b) в [0, 1]; о доводе Витали сказано, что доказано его арифметическое ядро; «forced to be c * x» заменено на доказанное (равно нулю на единице — равно нулю всюду). Тексты карточки — в редакции аудита. 21.12.2026 (аудит тома, вопрос 468): теорема `no_vitali_transversal_sigma_measurable` переименована в `vitali_arithmetic_core`; формулировка и доказательство прежние.

**Lemmas (88):**

| name | kind | role |
|---|---|---|
| `bweight` | Definition | индикаторный натуральный вес булева значения (1 для true, 0 для false) |
| `count_up_to` | Fixpoint | число точек k из конечной сетки {0, ..., n}, удовлетворяющих булеву предикату P |
| `count_up_to_le` | Lemma | верхняя оценка счётчика попаданий count_up_to P n <= n + 1 |
| `count_up_to_all` | Lemma | значение счётчика на тождественно-истинном предикате count_up_to (fun _ => true) n = n + 1 |
| `count_up_to_none` | Lemma | значение счётчика на пустом предикате count_up_to (fun _ => false) n = 0 |
| `count_up_to_compl` | Lemma | аддитивное разложение размера сетки n + 1 на число точек в P и в его дополнении negb P |
| `count_up_to_mono` | Lemma | монотонность счётчика count_up_to при поточечном включении предикатов на сетке {0, ..., n} |
| `count_up_to_disjoint_add` | Lemma | конечная аддитивность счётчика count_up_to на непересекающихся булевых предикатах |
| `count_up_to_zero_of_false` | Lemma | обнуление счётчика count_up_to при ложности предиката на всех узлах k <= n |
| `count_up_to_singleton_le_1` | Lemma | оценка числа попаданий одноточечного предиката k = k0 на сетке {0, ..., n} не более чем единицей |
| `hyperfinite_prob` | Definition | гиперконечная считающая вероятность внутреннего множества A на стадии n: \|{k <= n : A n k}\| / (n + 1) |
| `hyperfinite_prob_bounds` | Lemma | нормированность гиперконечной считающей вероятности 0 <= hyperfinite_prob A n <= 1 на каждой стадии n |
| `hyperfinite_prob_abs_le_1` | Lemma | ограниченность модуля гиперконечной вероятности единицей для применения теоремы о существовании m-тени |
| `hyperfinite_prob_all` | Lemma | единичная гиперконечная вероятность полной сетки hyperfinite_prob (fun _ _ => true) n == 1 |
| `hyperfinite_prob_none` | Lemma | нулевая гиперконечная вероятность пустого множества hyperfinite_prob (fun _ _ => false) n == 0 |
| `hyperfinite_prob_compl` | Lemma | закон вероятности дополнения hyperfinite_prob (negb A) n == 1 - hyperfinite_prob A n на каждой стадии |
| `hyperfinite_prob_mono` | Lemma | монотонность гиперконечной считающей вероятности по включению внутренних подмножеств |
| `hyperfinite_prob_disjoint_add` | Lemma | конечная аддитивность гиперконечной считающей вероятности на дизъюнктных внутренних множествах |
| `loeb_premeasure` | Definition | конструктивная рациональная предмера Лёба как стандартная часть st(hyperfinite_prob A) без привлечения ультрафильтра |
| `loeb_premeasure_unique` | Lemma | единственность конструктивной предмеры Лёба по детерминизму стандартной части shadow_unique |
| `loeb_premeasure_bounds` | Lemma | неотрицательность и нормированность конструктивной предмеры Лёба 0 <= L <= 1 |
| `loeb_premeasure_compl` | Theorem | формула предмеры Лёба дополнения loeb_premeasure (negb A) (1 - L) |
| `loeb_premeasure_disjoint_add` | Theorem | конечная аддитивность конструктивной предмеры Лёба на дизъюнктных внутренних подмножествах |
| `loeb_premeasure_singleton_zero` | Theorem | одноточечное множество имеет рациональную тень 0 |
| `count_evens_formula` | Lemma | формула числа чётных среди {0, …, n}: 2 · count = (n + 1) + [n чётно] |
| `evens_loeb_density_half` | Theorem | доля чётных чисел среди {0, …, n} сходится к 1/2 (0 аксиом, без ультрафильтра) |
| `odds_loeb_density_half` | Corollary | предмера Лёба 1/2 для множества нечётных чисел как дополнения чётных |
| `evens_undecided_by_frechet_yet_loeb_half` | Corollary | множество чётных стадий не решено фильтром Фреше, и доля чётных сходится к 1/2 |
| `downward_closed_count_spec` | Lemma | комбинаторная лемма счёта для начальных отрезков сетки: значение count_up_to P n точно локализует порог смены true на false |
| `grid_prefix` | Definition | внутреннее гиперконечное подмножество узлов k/(n+1) < b на равномерной сетке отрезка [0, 1] |
| `grid_interval` | Definition | внутренний гиперконечный полуинтервал a <= k/(n+1) < b на равномерной сетке отрезка [0, 1] |
| `loeb_grid_prefix_is_endpoint` | Lemma | совпадение предмеры Лёба начального сеточного луча grid_prefix b с его длиной b при 0 <= b <= 1 |
| `loeb_interval_is_length` | Theorem | для 0 <= a <= b <= 1 доля точек сетки k/(n+1), попавших в промежуток [a, b), сходится к b − a (0 аксиом, без ультрафильтра) |
| `is_loeb_shadow_m` | Definition | отношение «процесс Коши P есть тень доли внутреннего множества A по мере m» |
| `loeb_measure_m_exists` | Theorem | при всяком ультрафильтре m у каждого внутреннего множества A есть процесс Коши P — тень его доли по мере m |
| `loeb_measure_m_unique` | Theorem | тень по мере m единственна с точностью до cauchy_equiv |
| `loeb_measure_m_disjoint_additive` | Theorem | тень по мере m объединения двух непересекающихся внутренних множеств есть сумма теней (конечная аддитивность) |
| `loeb_measure_m_agrees_with_premeasure` | Theorem | если доля сходится к L, то при всякой свободной мере m тень по мере равна L, и другой тени нет |
| `zweight` | Definition | целочисленный индикаторный вес булева условия (1%Z или 0%Z) для сумм Фёльнера на Z |
| `zsum_window` | Fixpoint | число точек подмножества E : Z -> bool в целочисленном окне длины len, начинающемся в start |
| `zsum_window_bounds` | Lemma | двусторонняя оценка оконной суммы Фёльнера 0 <= zsum_window E start len <= len |
| `zsum_window_all` | Lemma | значение оконной суммы Фёльнера на всём множестве целых чисел Z равно длине окна len |
| `zsum_window_shift1_diff` | Lemma | телескопическая оценка аменабельности Z: сдвиг множества на +1 меняет сумму в любом окне не более чем на 1 |
| `zsum_window_ext` | Lemma | экстенсиональность оконной суммы zsum_window при поточечном совпадении булевых подмножеств Z |
| `zsum_window_shift_nat_diff` | Lemma | оценка изменения оконной суммы при неотрицательном сдвиге d величиной d |
| `shift_Z` | Definition | сдвиг подмножества целых чисел E : Z -> bool на произвольный целый вектор t : Z |
| `zsum_window_shift_Z_diff` | Lemma | общая оценка аменабельности окна: сдвиг на любое целое t меняет сумму в окне не более чем на \|t\| |
| `folner_Z` | Definition | симметричное среднее Фёльнера — Лёба подмножества E на окне [-n, n] из 2n + 1 целых точек |
| `folner_den_pos` | Lemma | строгая положительность размера окна Фёльнера 2n + 1 > 0 |
| `folner_Z_all` | Lemma | нормированность среднего Фёльнера всего множества Z единицей на каждой стадии n |
| `folner_Z_shift_infinitesimal` | Theorem | сдвиговая инвариантность средних Фёльнера — Лёба на Z с точностью до бесконечно малого ростка (0 аксиом) |
| `pieces_weight_at` | Fixpoint | суммарная кратность покрытия целой точки z конечным списком кусков Ps : list (Z -> bool) |
| `folner_sum_pieces` | Fixpoint | сумма средних Фёльнера конечного списка кусков Ps на стадии n |
| `apply_shifts` | Fixpoint | поэлементный сдвиг списка кусков Ps на соответствующий список целых векторов ts |
| `folner_sum_pieces_app` | Lemma | аддитивность суммы средних Фёльнера при конкатенации двух списков кусков Ps1 ++ Ps2 |
| `window_pieces_sum` | Fixpoint | сумма кратностей покрытия pieces_weight_at вдоль целочисленного окна длины len |
| `zsum_window_sum_pieces` | Lemma | перестановка суммирования по точкам окна и по конечному списку кусков Ps |
| `folner_sum_pieces_pointwise_le` | Lemma | монотонность суммы средних Фёльнера относительно поточечного неравенства кратностей покрытия на Z |
| `folner_apply_shifts_diff_infinitesimal` | Lemma | бесконечная малость изменения суммарного среднего Фёльнера при произвольных целых сдвигах конечного списка кусков |
| `no_paradoxical_doubling_on_Z_0ax` | Theorem | нет двух конечных наборов разрешимых кусков Z, попарно не пересекающихся, сдвиги каждого из которых покрывают всё Z (0 аксиом) |
| `cauchy_const_q_is_cauchy` | Lemma | фундаментальность стационарной рациональной последовательности fun _ => q |
| `cauchy_const_q` | Definition | вложение рационального числа q в тип вещественных процессов Части IV CauchySeq |
| `cauchy_nat_scale_is_cauchy` | Lemma | сохранение фундаментальности CauchySeq при умножении на натуральный скаляр k |
| `cauchy_nat_scale` | Definition | умножение вещественного процесса CauchySeq на натуральное число k |
| `same_Q_coset` | Definition | отношение принадлежности двух вещественных процессов CauchySeq одному смежному классу по Q (x - y in Q, отношение Витали) |
| `same_Q_coset_refl` | Lemma | рефлексивность отношения смежности Витали same_Q_coset |
| `same_Q_coset_sym` | Lemma | симметричность отношения смежности Витали same_Q_coset |
| `same_Q_coset_trans` | Lemma | транзитивность отношения смежности Витали same_Q_coset |
| `vitali_shifts_disjoint` | Theorem | попарная непересекаемость различных рациональных сдвигов любой трансверсали Витали (не более одного представителя из каждого Q-класса) |
| `const_partial_sum` | Fixpoint | частичная сумма n + 1 одинаковых мер c + c + ... + c сдвигов множества Витали |
| `const_partial_sum_closed` | Lemma | закрытая форма частичной суммы одинаковых мер const_partial_sum c n == (n + 1) * c |
| `vitali_arithmetic_core` | Theorem | арифметическое ядро довода Витали: неотрицательная постоянная c не может иметь суммы (n + 1) · c, ограниченные двойкой и сходящиеся к числу, не меньшему единицы; меры и сдвигов в формулировке нет |
| `jump_at_first_hit` | Fixpoint | последовательность Коши со скачком высоты 1/2^k в момент первого срабатывания булевой нити g |
| `jump_at_first_hit_zero_of_unseen` | Lemma | нулевое значение последовательности jump_at_first_hit до первого срабатывания нити g |
| `jump_at_first_hit_const_after_seen` | Lemma | стабилизация последовательности jump_at_first_hit после первого срабатывания нити g |
| `jump_at_first_hit_bound_after_unseen` | Lemma | оценка возможного будущего скачка сверху диадической долей 1/2^k при отсутствии срабатываний до шага k |
| `jump_at_first_hit_is_cauchy` | Lemma | фундаментальность диадической скачковой последовательности jump_at_first_hit g для любой булевой нити g |
| `jump_cauchy` | Definition | вещественный процесс CauchySeq, кодирующий вопрос о тождественном молчании булевой нити g |
| `cauchy_zero_decision_gives_WLPO` | Theorem | если о всяком процессе Коши решено, равен ли он нулю, то верно WLPO |
| `is_Q_additive` | Definition | определение Qeq-экстенсионального аддитивного отображения f : Q -> Q (функциональное уравнение Коши) |
| `q_additive_zero` | Lemma | зануление всякого аддитивного отображения в нуле f(0) == 0 |
| `q_additive_opp` | Lemma | нечётность всякого аддитивного отображения f(-x) == -f(x) |
| `q_additive_nat_mul` | Lemma | вынесение натурального множителя f(n * x) == n * f(x) из аддитивного отображения |
| `q_additive_Z_mul` | Lemma | вынесение целого множителя f(z * x) == z * f(x) из аддитивного отображения |
| `q_additive_is_linear_on_Q` | Theorem | рациональная жёсткость Коши за 0 аксиом: всякая аддитивная функция f : Q -> Q линейна и равна f(1) * q |
| `cauchy_additive_vanishes_on_Q` | Lemma | обращение в нуль на всех рациональных константах всякого аддитивного функционала F : CauchySeq -> CauchySeq с F(1) ~~ 0 |
| `no_continuous_hamel_projection_0ax` | Theorem | аддитивное отображение F : CauchySeq -> CauchySeq, уважающее cauchy_equiv, непрерывное в нуле и равное нулю на единице, равно нулю на всяком процессе Коши |
| `loeb_measure_vitali_and_amenability_capstone` | Theorem | свод пяти звеньев: доля чётных 1/2; длина сеточного промежутка; существование тени при ультрафильтре; запрет удвоения Z сдвигами; линейность аддитивного отображения Q -> Q |

**Key lemmas (deep):**

- **`evens_loeb_density_half`** - Число чётных среди {0, …, n} равно (n + 1 + [n чётно]) / 2, поэтому доля сходится к 1/2. Вместе с undecided Nat.even: множество чётных стадий фильтром Фреше не решено, а доля его точек сходится. _(density)_
- **`loeb_interval_is_length`** - Для 0 <= a <= b <= 1 доля точек k/(n+1) в промежутке [a, b) сходится к b − a: счёт сведён к начальному отрезку сетки, замкнутому вниз. _(length)_
- **`loeb_measure_m_exists`** - При всяком ультрафильтре m у каждого внутреннего множества есть процесс Коши P, к членам которого доля близка на больших множествах стадий. Тень единственна с точностью до cauchy_equiv, конечно-аддитивна и при свободной мере согласна с пределом доли, когда он есть. _(ultrafilter, shadow)_
- **`no_paradoxical_doubling_on_Z_0ax`** - Среднее по окну [-n, n] при сдвиге на t меняется не больше чем на \|t\| / (2n + 1). Если бы сдвиги кусков первого набора и сдвиги кусков второго набора покрывали Z, сумма средних была бы не меньше 2 с точностью до бесконечно малой, а у непересекающихся кусков она не больше 1. _(Folner, translations)_
- **`no_continuous_hamel_projection_0ax`** - Аддитивное отображение Q -> Q линейно: f(q) = f(1) · q. Для отображения процессов Коши, аддитивного, уважающего cauchy_equiv и непрерывного в нуле: если оно равно нулю на единице, то равно нулю всюду. _(additivity, rigidity)_

**Uniqueness - score 2 (methods).** Новое в корпусе: без аксиом доказано, что доля чётных чисел на сетках {0, …, n} сходится к 1/2, а доля сеточного промежутка — к его длине, без ультрафильтра; при всяком ультрафильтре у каждого внутреннего множества есть тень-процесс Коши, единственная и конечно-аддитивная; средние Фёльнера на Z сохраняются сдвигами с точностью до бесконечно малой, и удвоение Z сдвигами разрешимых кусков невозможно — рядом с удвоением двумя вращениями из ParadoxicalDoubling.v; даны арифметическое ядро довода Витали и жёсткость аддитивного отображения.
> _Caveat:_ Содержание классическое: мера Лёба (1975), средние Фёльнера и аменабельность Z, множество Витали, уравнение Коши и базис Гамеля. В файле — тень считающей меры на внутренних множествах (предмера Лёба), конечно-аддитивная; счётно-аддитивное продолжение на сигма-алгебру Лёба не строится, и слово «мера Лёба» в именах теорем шире доказанного. Длина — у сеточного промежутка [a, b) внутри [0, 1], а не мера Лебега произвольного множества. Запрет удвоения — для конечных наборов разрешимых кусков и сдвигов. Теорема vitali_arithmetic_core (до 21.12.2026 — no_vitali_transversal_sigma_measurable): арифметика постоянного ряда; множество Витали в файле не строится. Жёсткость доказана в форме «равно нулю на единице — равно нулю всюду»; общая формула F(x) = F(1) · x для процессов Коши не доказана. Ультрафильтр — посылка.

