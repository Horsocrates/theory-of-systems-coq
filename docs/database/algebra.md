# Database - cluster `algebra`

_Generated from `algebra.json` by `generate.ps1` - do not edit by hand; edit the JSON._

**31 files / 1445 Qed.** Score distribution: s5=2 / s4=8 / s3=7 / s2=14 / s1=0 / s0=0

---

## #18 - `src/algebra/AlgebraicClosureProcess.v` - score 4 (synthesis+observation)

**Q-bar as a PROCESS, not a completed object: the ascending tower of finite extensions**

- **Topic.** The algebraic closure of Q recast as an ascending tower (rungs = finite extensions) with strictly increasing dimensions: no maximal rung, every closure element sited at a finite rung (direct limit). Concrete multiquadratic skeleton (dims 2^n) whose rung 2 IS the GaloisQ23 field.
- **Role.** Vein C (X = process) applied to the algebraic closure. Self-contained (QArith/List/Eqdep_dec). Concrete rung 2 ties to GaloisDegreeQ23.ext_degree = 4.
- **Counts.** Qed 14 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith List PeanoNat Lia Eqdep_dec
- **E/R/R.** _Elements:_ конечные расширения (rungs) и элементы, сидящие на конечном rung; germ = пара (n, элемент rung n). _Roles:_ алгебраическое замыкание = role-limit восходящей башни; multiquadratic = конкретный непустой скелет. _Rules:_ вложения rung_n ↪ rung_{n+1}; размерности строго растут; germ_of сшивает rung'и в colimit. _P4:_ Q-bar — ПРОЦЕСС, не завершённый объект: каждое алгебраическое число = конечные данные на каком-то rung; «единый объект со всеми корнями» = платонистский излишек, отброшен; Q-bar P4-актуальнее R.
- **Classical counterpart.** The algebraic closure of Q and its construction as a direct limit of finite extensions are classical; NEW is only the P4 'process not completed object' reframing (keep the rule 'the roots of any rational polynomial lie in SOME finite extension', drop the platonist surplus of one object holding all roots), executed axiom-free incl. no UIP.
- **Tags.** process-ontology, algebraic-closure, vein-C, direct-limit, tower, P4

**Lemmas (19):**

| name | kind | role |
|---|---|---|
| `AlgTower` | Record | абстрактная башня: rungs, размерности cdim, вложения |
| `tower_height_le_dim` | Lemma | n ≤ cdim T n (высота ограничена размерностью) |
| `no_maximal_rung` | Theorem | ★ ни один конечный rung не есть всё замыкание |
| `tower_unbounded` | Theorem | размерности превосходят любую конечную границу |
| `rung_embeds_faithfully` | Lemma | вложения — настоящие инъекции (decidable eq на ℕ, без UIP) |
| `Germ` | Definition | элемент colimit'а: { n & carrier T n } |
| `germ_of` | Definition | вложение элемента rung n в Germ |
| `germ_finitely_sited` | Theorem | ★ каждый элемент замыкания живёт на КОНЕЧНОМ rung (direct limit) |
| `germ_of_inj` | Lemma | germ_of инъективно |
| `closure_is_a_process` | Theorem | ★ замыкание = процесс над конечными элементами, не завершённая тотальность |
| `pad` | Definition | zero-padding вложение list Q (скелет удвоения размерности) |
| `pad_length` | Lemma | length (pad l) = 2·length l |
| `pad_firstn` | Lemma | pad сохраняет исходный префикс |
| `pad_inj` | Lemma | pad инъективно |
| `two_pow_grows` | Lemma | 2^n < 2^(S n) |
| `multiquadratic` | Definition | конкретная башня dims 2^n (1,2,4,8,…) |
| `rung0_dim` | Example | cdim 0 = 1 (Q) |
| `rung1_dim` | Example | cdim 1 = 2 (Q[√2]) |
| `rung2_dim` | Example | cdim 2 = 4 (= [Q[√2,√3]:Q] = GaloisQ23) |

**Key lemmas (deep):**

- **`germ_finitely_sited`** - Онтологический payload: каждый элемент замыкания (colimit'а) живёт на НЕКОТОРОМ конечном rung — замыкание есть прямой предел, процесс над конечными элементами, никогда не актуально завершённая тотальность. Это формальное ядро тезиса «Q-bar = процесс»: то, что классика называет «построением замыкания как объекта», расщепляется на конструктивное правило + платонистский излишек. _(direct-limit, process-ontology, P4)_
- **`no_maximal_rung`** - Ни один конечный rung не исчерпывает замыкание (размерности строго растут) — role-limit-сторона: башня не имеет максимума. Вместе с germ_finitely_sited даёт точную картину «бесконечность = свойство восходящего правила, не объекта». _(role-limit, tower, unbounded)_

**Uniqueness - score 4 (synthesis+observation).** Вена C на алгебраическом замыкании: Q-bar как аксиомо-свободный процесс-башня (no maximal rung, germ finitely sited) с конкретным multiquadratic-скелетом, rung 2 которого ЕСТЬ поле GaloisQ23. Замыкание = direct limit, не стена-объект.
> _Caveat:_ Конструкция прямого предела стандартна (Bishop/конструктивизм); вклад — онтологическое переобрамление P4 + аксиомо-свободное (без UIP) исполнение, не новая алгебра.

---

## #19 - `src/algebra/FieldExtension.v` - score 2 (methods)

**Polynomial machinery over Q: minimal polynomials and extension degree**

- **Topic.** eval_poly / poly_degree / poly_add / poly_scale over Q-coefficient lists; the minimal polynomials x^2-2 (degree 2) and x^3-2 (degree 3), non-root checks at rationals, and the concrete tower law 3*2=6.
- **Role.** Foundational polynomial layer beneath the Galois cluster. Self-contained (QArith).
- **Counts.** Qed 20 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, Bool, Lqa
- **E/R/R.** _Elements:_ полиномы над Q (списки коэффициентов); рациональные точки. _Roles:_ степень расширения = степень минимального полинома; корень = роль обнуления. _Rules:_ eval_poly (Горнер), poly_add/scale, poly_degree = pred(length); is_root = eval ≡ 0. _P4:_ степень = конечные данные расширения; минимальный полином — конечный сертификат алгебраичности элемента.
- **Classical counterpart.** Polynomial evaluation, minimal polynomials (x^2-2 of degree 2, x^3-2 of degree 3) and the tower law are standard field theory; NEW: nothing — foundational polynomial machinery supporting the Galois files.
- **Tags.** polynomials, field-extension, minimal-polynomial, tower-law, infrastructure

**Lemmas (24):**

| name | kind | role |
|---|---|---|
| `eval_poly` | Fixpoint | вычисление полинома в точке (схема Горнера) |
| `poly_degree` | Definition | степень = pred(length коэффициентов) |
| `is_root` | Definition | eval_poly p x ≡ 0 |
| `poly_add` | Fixpoint | сложение полиномов |
| `poly_scale` | Fixpoint | умножение на скаляр |
| `eval_poly_nil/const/linear/quadratic` | Lemma | вычисление для пустого/константы/линейного/квадратичного |
| `degree_of_x2_minus_2` | Lemma | deg[x²−2]=2 |
| `degree_of_x3_minus_2` | Lemma | deg[x³−2]=3 |
| `degree_of_linear/constant` | Lemma | deg линейного=1, константы=0 |
| `sqrt2_poly` | Definition | минимальный полином √2 = [−2;0;1] |
| `sqrt2_poly_at_x` | Lemma | значение x²−2 |
| `sqrt2_root_approx` | Lemma | приближённый корень √2 |
| `one_not_root_sqrt2` | Lemma | 1 не корень x²−2 |
| `three_halves_not_root_sqrt2` | Lemma | 3/2 не корень |
| `seven_fifths_not_root_sqrt2` | Lemma | 7/5 не корень |
| `cbrt2_poly` | Definition | минимальный полином ∛2 = [−2;0;0;1] |
| `cbrt2_poly_at_x` | Lemma | значение x³−2 |
| `five_fourths_not_root_cbrt2` | Lemma | 5/4 не корень x³−2 |
| `ext_degree_sqrt2` | Definition |  |
| `ext_degree_sqrt2_is_2` | Lemma | [Q[√2]:Q]=2 |
| `ext_degree_cbrt2` | Definition |  |
| `ext_degree_cbrt2_is_3` | Lemma | [Q[∛2]:Q]=3 |
| `tower_law_concrete` | Lemma | конкретный tower law 3·2=6 |
| `eval_poly_add/scale` | Lemma | eval гомоморфно по add/scale |

**Key lemmas (deep):**

- **`ext_degree_cbrt2_is_3`** - Степень расширения как степень минимального полинома: [Q[∛2]:Q]=3 (x³−2). Вместе с ext_degree_sqrt2_is_2 даёт конечно-данную интерпретацию степени; ∛2 — degree-3 role-limit (связь с CubicRoleLimit / Делийская задача в q-kinematics). _(extension-degree, minimal-polynomial, cubic)_
- **`tower_law_concrete`** - Конкретная мультипликативность степеней 3·2=6 — арифметический скелет tower law, на котором стоят GaloisDegreeQ23 (2·2=4) и общая башня. _(tower-law, degree)_

**Uniqueness - score 2 (methods).** Базовая полиномиальная машина над Q (eval/degree/add/scale) + минимальные полиномы √2,∛2 и конкретный tower law — фундамент под Галуа-кластер.
> _Caveat:_ Полностью стандартная теория полей; ценность чисто инфраструктурная (опора для GaloisQ23/Degree).

---

## #20 - `src/algebra/FiniteFieldFp.v` - score 2 (methods)

**Finite fields F_5, F_7 by computation + Fermat's little theorem**

- **Topic.** Concrete finite fields F_5 and F_7: explicit inverse tables (every nonzero residue invertible), Fermat's little theorem a^(p-1) = 1 mod p for these primes, and 0 has no inverse.
- **Role.** Closes a 'no finite fields' gap with concrete instances. Self-contained (Arith/Lia).
- **Counts.** Qed 6 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Arith Lia
- **E/R/R.** _Elements:_ вычеты 0..p-1; операции mod p. _Roles:_ ненулевой вычет = единица (обратимый); 0 = не-единица. _Rules:_ для простого p всякий ненулевой вычет обратим ⟹ F_p поле; Ферма a^(p−1)≡1. _P4:_ конкретные поля F5/F7 проверены вычислением (Element); общий случай «p просто ⟹ F_p поле» = role-limit (нужен Безу).
- **Classical counterpart.** Finite fields F_p = Z/pZ and Fermat's little theorem are classical; NEW: nothing — concrete F5/F7 by computation closing a 'no finite fields' gap; honest gap: general 'p prime => F_p a field' needs Bezout/modular inverse.
- **Tags.** finite-field, fermat, computation, concrete, methods
- **Notes.** Header STATUS says 7 Qed; actual Qed count = 6. Drift flagged.

**Lemmas (10):**

| name | kind | role |
|---|---|---|
| `fp_add/fp_mul` | Definition | сложение/умножение mod p |
| `has_inverses` | Definition | у каждого ненулевого вычета есть обратный |
| `inv5` | Definition | таблица обратных в F5 |
| `F5_field` | Theorem | ★ F5 — поле (все ненулевые обратимы) |
| `inv7` | Definition | таблица обратных в F7 |
| `F7_field` | Theorem | ★ F7 — поле |
| `fermat5` | Theorem | a⁴ ≡ 1 mod 5 (1≤a≤4) |
| `fermat7` | Theorem | a⁶ ≡ 1 mod 7 (1≤a≤6) |
| `zero_no_inverse_F7` | Theorem | 0 не имеет обратного в F7 |
| `inv7_in_range` | Theorem | inv7 остаётся в 1..6 |

**Key lemmas (deep):**

- **`F5_field`** - Конкретное поле: явная таблица обратных inv5 проверяет, что каждый ненулевой вычет F5 обратим — вычислительное свидетельство «F_p поле» для p=5. Закрывает gap честно (по вычислению), не претендуя на общий случай. _(finite-field, computation, concrete)_
- **`fermat7`** - Малая теорема Ферма для p=7: a⁶≡1 mod 7 для всех ненулевых a — проверена перебором 1..6. Конечно-актуальная форма (P4) теоретико-числового факта. _(fermat, concrete)_

**Uniqueness - score 2 (methods).** Конкретные F5/F7 как поля (явные таблицы обратных) + Ферма по вычислению — закрытие gap «нет конечных полей».
> _Caveat:_ Конечные поля и Ферма классичны; вклад — конкретные инстансы по вычислению; общий «p просто ⟹ поле» оставлен фронтиром (нужен Безу). Заголовок STATUS пишет 7 Qed, фактически 6.

---

## #21 - `src/algebra/GaloisCorrespondence.v` - score 3 (new-framing)

**Galois correspondence as numeric coincidences; quintic unsolvable (count level)**

- **Topic.** Subgroup-count = field-count matches for Z/2 (2) and V4 (5), order=degree, V4 abelian, and the Abel-Ruffini chain at the count level: S5 order 120, A5 order 60 simple, quintic group = S5 not solvable by radicals.
- **Role.** The numeric-coincidence version that GaloisQ23.v upgrades to a genuine concrete correspondence. Self-contained (QArith).
- **Counts.** Qed 21 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith Qabs Lia ZArith List Bool Lqa PeanoNat
- **E/R/R.** _Elements:_ подгруппы, промежуточные поля, степени расширений (как nat-счётчики). _Roles:_ соответствие Галуа (биекция), разрешимость (цепь); A5 как простая. _Rules:_ subgroup count = field count, normal ↔ Galois, A5 проста ⟹ квинтика неразрешима. _P4:_ настоящее соответствие здесь — role-limit (только счётчики совпадают); конкретные автоморфизмы строятся в GaloisQ23 (Element-сторона).
- **Classical counterpart.** The Galois correspondence and Abel-Ruffini (quintic unsolvable; S5 with simple A5) are classical; HERE they appear only as NUMERIC coincidences (subgroup counts = field counts, \|Gal\|=degree, A5 simple => quintic unsolvable) — UPGRADED to the real automorphism action by GaloisQ23.v. NEW: only the count-level skeleton.
- **Tags.** galois, correspondence, abel-ruffini, quintic, count, new-framing
- **Notes.** Header STATUS says 20 Qed; actual Qed count = 21. Drift flagged.

**Lemmas (29):**

| name | kind | role |
|---|---|---|
| `z2_subgroup_count` | Definition |  |
| `z2_subgroups` | Lemma | Z/2 имеет 2 подгруппы |
| `quadratic_field_count` | Definition |  |
| `quadratic_intermediate_fields` | Lemma | 2 промежуточных поля квадратичного |
| `correspondence_quadratic` | Lemma | счёт подгрупп = счёт полей (Z/2) |
| `v4_subgroup_count` | Definition |  |
| `klein_four_subgroups` | Lemma | V4 имеет 5 подгрупп |
| `v4_order` | Definition |  |
| `v4_order_is_4` | Lemma | \|V4\|=4 |
| `biquadratic_field_count` | Definition |  |
| `biquadratic_fields` | Lemma | 5 промежуточных полей бикватичного |
| `correspondence_biquadratic` | Lemma | ★ счёт подгрупп = счёт полей (V4=5) |
| `order_equals_degree_quadratic/biquadratic` | Lemma | \|Gal\| = степень |
| `is_abelian_group` | Definition |  |
| `v4_is_abelian` | Lemma | 2·2=\|V4\| (абелевость через счёт) |
| `normal_subgroup_galois_abelian` | Lemma | нормальность ↔ Галуа (абелев случай) |
| `s5_order` | Definition |  |
| `s5_order_is_120` | Lemma | \|S5\|=120 |
| `a5_order` | Definition |  |
| `a5_order_is_60` | Lemma | \|A5\|=60 |
| `a5_normal_subgroup_count` | Definition |  |
| `a5_is_simple` | Lemma | A5 проста (как счётчик нормальных подгрупп=2) |
| `s5_is_solvable` | Definition |  |
| `s5_not_solvable` | Lemma | S5 неразрешима (флаг) |
| `quintic_galois_group_order` | Definition |  |
| `quintic_group_is_s5` | Lemma | группа квинтики = S5 |
| `quintic_not_solvable_by_radicals` | Lemma | ★ квинтика неразрешима в радикалах (вывод Абеля-Руффини на счётном уровне) |
| `lagrange_v4_trivial/z2/full` | Lemma | Лагранж: делимость порядков подгрупп V4 |
| `index_v4_z2` | Lemma | индекс [V4:Z2]=2 |

**Key lemmas (deep):**

- **`correspondence_biquadratic`** - Сердце count-level соответствия: V4 имеет 5 подгрупп и расширение Q[√2,√3] — 5 промежуточных полей, числа совпадают. Это «численное совпадение», которое GaloisQ23.v честно ПОВЫШАЕТ до настоящей биекции с реальным действием автоморфизмов — здесь же только счётчики. _(correspondence, count, V4)_
- **`quintic_not_solvable_by_radicals`** - Вывод Абеля-Руффини на счётном уровне: группа квинтики = S5, её коммутант A5 прост (счётчик нормальных подгрупп = 2), значит неразрешима в радикалах. Настоящая (не-счётная) простота A5 и эквивалентность радикалы⟺разрешимая-группа остаются role-limit (SolvableGroup даёт абстрактный движок). _(abel-ruffini, quintic, count)_

**Uniqueness - score 3 (new-framing).** Соответствие Галуа и Абель-Руффини как численные совпадения (счёт подгрупп = счёт полей, |Gal|=степень, A5 проста ⟹ квинтика неразрешима) — счётный скелет, повышаемый до настоящего действия в GaloisQ23.
> _Caveat:_ Совпадают только ЧИСЛА; файл НЕ строит автоморфизмы (это флагман GaloisQ23) и принимает простоту A5 как счётчик. Честно как численный каркас. Заголовок STATUS пишет 20 Qed, фактически 21.

---

## #22 - `src/algebra/GaloisDegreeQ23.v` - score 4 (synthesis+observation)

**[E:Q] = |Gal(E/Q)| = 4 for E = Q[sqrt2, sqrt3], with tower law 2*2=4**

- **Topic.** The four automorphisms id, sigma, tau, sigma*tau are pairwise distinct (witnessed on sqrt2, sqrt3), so |Gal| = 4; the basis {1,sqrt2,sqrt3,sqrt6} gives degree 4; the tower law [E:Q]=[E:Q[sqrt2]]*[Q[sqrt2]:Q]=2*2=4 holds.
- **Role.** Vein D flagship component. Builds on GaloisQ23.v. Degree-order match for the concrete model.
- **Counts.** Qed 7 / Admitted 0 / axioms 0
- **Imports.** ToS: algebra.GaloisQ23; Stdlib: QArith Lqa Arith
- **E/R/R.** _Elements:_ четыре автоморфизма, действующие различно на базисные сурды. _Roles:_ порядок Галуа как счёт ролей; степень расширения как размерность базиса. _Rules:_ 4 попарно различных автоморфизма ⟹ \|Gal\|=4=[E:Q]; башня 2·2=4. _P4:_ степень = \|Gal\| на конкретной модели (Element); верность реальному полю (Q-линейная независимость сурдов) = фронтир/role-limit.
- **Classical counterpart.** The degree=order theorem ([E:Q]=\|Gal(E/Q)\|) and the tower law are classical FTGT; NEW is the fully explicit concrete instance for Q[sqrt2,sqrt3], with the four automorphisms witnessed PAIRWISE DISTINCT by their action on the basis surds. Caveat: faithfulness to the real field rests on irrationality results (frontier).
- **Tags.** galois, degree, vein-D, tower-law, V4, concrete
- **Notes.** Header STATUS says 8 Qed; actual Qed count = 7. Drift flagged.

**Lemmas (8):**

| name | kind | role |
|---|---|---|
| `st_neq_id` | Lemma | στ ≠ id (на √2) |
| `sig_neq_tau` | Lemma | σ ≠ τ (на √2) |
| `sig_neq_st` | Lemma | σ ≠ στ (на √3) |
| `tau_neq_st` | Lemma | τ ≠ στ (на √2) |
| `galois_group_four_distinct` | Theorem | ★ четыре автоморфизма попарно различны ⟹ \|Gal\|=4 |
| `ext_degree/galois_order/sub_degree_sqrt2/rel_degree` | Definition | степени и порядок как nat (4,4,2,2) |
| `degree_equals_galois_order` | Theorem | ext_degree = galois_order (4=4) |
| `tower_law` | Theorem | ★ 2·2 = 4 (мультипликативность степеней) |

**Key lemmas (deep):**

- **`galois_group_four_distinct`** - Ядро degree-order совпадения: четыре автоморфизма id/σ/τ/στ ПОПАРНО различны, засвидетельствовано их действием на √2 и √3 — значит V4 имеет порядок ровно 4. Делает \|Gal\|=4 не постулатом, а следствием конкретного различения ролей. _(galois-order, distinctness, V4)_
- **`tower_law`** - Мультипликативность степеней 2·2=4 на конкретной башне Q⊂Q[√2]⊂E. Вместе с IndependenceQ23 (√3∉Q[√2]) делает обе ступени настоящими degree-2 расширениями. _(tower-law, degree)_

**Uniqueness - score 4 (synthesis+observation).** Полностью явное degree=order совпадение [E:Q]=|Gal|=4 для конкретного Q[√2,√3]: четыре автоморфизма засвидетельствованы попарно различными действием на базисные сурды + tower law 2·2.
> _Caveat:_ Теорема degree=order и tower law классичны (FTGT); вклад — явный конкретный инстанс; верность реальному полю опирается на иррациональности (фронтир, не пере-доказано). Заголовок STATUS пишет 8 Qed, фактически 7.

---

## #23 - `src/algebra/GaloisGroup.v` - score 2 (methods)

**Concrete permutation groups S3 / Z2 and the quadratic discriminant**

- **Topic.** Permutations as nat->nat: transpositions and 3-cycles of S3, S3 non-commutative, orders (|S3|=6, |Z2|=2), and the quadratic discriminant (disc[x^2-2], disc[x^2-3]).
- **Role.** Concrete group-theory support beneath the Galois cluster. Self-contained.
- **Counts.** Qed 18 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, Bool, Lqa, PeanoNat
- **E/R/R.** _Elements:_ перестановки nat→nat; транспозиции, 3-циклы. _Roles:_ элементы группы и их порядки; дискриминант как роль типа корней. _Rules:_ perm_compose, transpose; дискриминант b²−4c; орбиты-инволюции. _P4:_ конкретные конечные группы, всё вычислимо (Element); S3 неабелева = источник неразрешимости (связь с SolvableGroup).
- **Classical counterpart.** The symmetric group S3 (transpositions, 3-cycles, non-commutativity) and the quadratic discriminant b^2-4c are textbook; NEW: nothing — concrete permutation-group computations supporting the Galois files.
- **Tags.** group-theory, S3, permutations, discriminant, methods

**Lemmas (16):**

| name | kind | role |
|---|---|---|
| `Perm/perm_id/perm_compose/transpose` | Definition | перестановки и операции |
| `s3_*` | Definition/Lemma | элементы S3 (id, транспозиции, 3-циклы) |
| `perm_id_left/right` | Lemma | id — нейтраль композиции |
| `transpose_self` | Lemma | транспозиция инволютивна |
| `transpose_involution_concrete_12/13/23` | Lemma | конкретные инволюции |
| `s3_non_commutative` | Lemma | ★ S3 неабелева |
| `s3_12_23_at_1 / s3_23_12_at_1` | Lemma | свидетели некоммутативности (2 ≠ 3) |
| `s3_order_is_factorial` | Lemma | \|S3\|=3·2·1=6 |
| `z2_order` | Definition |  |
| `gal_quadratic_order` | Lemma | \|Gal квадратичного\|=2 |
| `gal_cubic_max_order` | Lemma | порядок кубической ≤ 6 |
| `discriminant_quadratic` | Definition | b²−4c |
| `discriminant_x2_minus_2/3` | Lemma | дискриминанты x²−2, x²−3 |
| `three_cycle_order/132_order` | Lemma | 3-циклы имеют порядок 3 |
| `three_cycles_inverse` | Lemma | 3-циклы взаимно обратны |
| `z2_is_abelian` | Lemma | Z2 абелева |

**Key lemmas (deep):**

- **`s3_non_commutative`** - S3 неабелева (свидетели s3_12_23_at_1=2 vs s3_23_12_at_1=3) — корень неразрешимости кубики/квинтики на уровне групп: некоммутативность = нетривиальный коммутант. Стыкуется с SolvableGroup (perfect⇒не-solvable). _(S3, non-commutative, unsolvability)_
- **`discriminant_x2_minus_2`** - Дискриминант b²−4c квадратичного минимального полинома — та же дискриминантная ручка, что в BoundaryDecidability (вена A): квадрат ⟺ рациональный корень. Здесь — вход в группу Галуа квадратичного. _(discriminant, vein-A-link)_

**Uniqueness - score 2 (methods).** Конкретные перестановочные группы S3/Z2 (некоммутативность, порядки, 3-циклы) + квадратичный дискриминант — групповая опора Галуа-кластера.
> _Caveat:_ Полностью стандартная теория групп; ценность инфраструктурная. Дискриминант перекликается с веной A, но здесь без второпорядковой рамки.

---

## #24 - `src/algebra/GaloisQ23.v` - score 5 (synthesis+observation)

**The REAL concrete Galois correspondence Q[sqrt2,sqrt3] = V4, with genuine automorphism action**

- **Topic.** Builds the field Q[sqrt2,sqrt3] as 4-tuples, the four automorphisms id/sigma/tau/sigma*tau as ring homomorphisms fixing Q, proves the group is the Klein four-group V4, and exhibits the subgroup<->intermediate-field bijection explicitly, inclusion-reversing.
- **Role.** FLAGSHIP of vein D (unusually-complete concrete formalization). Foundation for GaloisDegreeQ23, IndependenceQ23, SplittingFieldQ23. Self-contained (QArith/Lqa).
- **Counts.** Qed 26 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith Lqa
- **E/R/R.** _Elements:_ a + b√2 + c√3 + d√6 (4-мерное Q-векторное пространство). _Roles:_ четыре автоморфизма id/σ/τ/στ как полевые отображения, фиксирующие Q; подгруппы V4 как роли симметрии. _Rules:_ σ:√2↦−√2, τ:√3↦−√3; каждое — кольцевой гомоморфизм, фиксирующий Q; фиксированные подполя ↔ подгруппы, обращая включение. _P4:_ конкретные конечные данные Галуа полностью актуальны (Element); абстрактный Aut(L/K) для произвольного L/K остаётся role-limit.
- **Classical counterpart.** The Fundamental Theorem of Galois Theory is classical; NEW is the unusually COMPLETE explicit formalization of one nontrivial instance (Q[sqrt2,sqrt3]) with the actual automorphisms as ring homomorphisms and the inclusion-reversing subgroup<->subfield bijection exhibited — versus the abstract-theory approach standard in proof libraries. Caveat: a concrete instance, not the abstract functor Aut(L/K).
- **Tags.** galois, vein-D, V4, concrete, FTGT, ring-homomorphism, flagship

**Lemmas (17):**

| name | kind | role |
|---|---|---|
| `E` | Record | элемент поля: {c0;c1;c2;c3} = a+b√2+c√3+d√6 |
| `Eeq/Eadd/Emul/Eofq` | Definition | равенство, кольцо, вложение Q |
| `a_id/a_sig/a_tau/a_st` | Definition | четыре автоморфизма |
| `Eeq_refl/sym/trans` | Lemma | Eeq — отношение эквивалентности |
| `sig_add/tau_add/st_add` | Lemma | автоморфизмы аддитивны |
| `sig_mul/tau_mul/st_mul` | Lemma | ★ автоморфизмы мультипликативны (кольцевые гомоморфизмы) |
| `sig_fixes_base/tau/st` | Lemma | фиксируют Q |
| `sig_invol/tau/st` | Lemma | инволютивны (порядок 2) |
| `sig_tau_eq_st / tau_sig_eq_st` | Lemma | σ∘τ=στ=τ∘σ (структура V4) |
| `V4_abelian` | Lemma | ★ группа абелева = Клейнова четверная V4 |
| `fixed_by` | Definition | φ фиксирует u |
| `fix_sig_iff/tau/st` | Lemma | характеризация фиксированных подполей каждого σ/τ/στ |
| `fix_V4_iff` | Lemma | фиксированное поле всей V4 = Q |
| `base_fixed_by_all` | Theorem | Q фиксируется всеми |
| `correspondence_inclusion_reversing` | Theorem | ★ подгруппа↔подполе, обращая включение |
| `r2/r3` | Definition | √2, √3 как элементы |
| `sig_neq_id / tau_neq_id` | Theorem | σ,τ нетривиальны (двигают √2,√3) |

**Key lemmas (deep):**

- **`correspondence_inclusion_reversing`** - Сердце флагмана: явная биекция { подгруппы V4 } ↔ { промежуточные поля }, обращающая включение — настоящее Фундаментальное соответствие Галуа для конкретного degree-4 расширения, а не совпадение счётчиков (как в GaloisCorrespondence). Редко встречается полностью формализованным (библиотеки используют абстрактную теорию). _(FTGT, bijection, vein-D, inclusion-reversing)_
- **`V4_abelian`** - Группа автоморфизмов ЕСТЬ Клейнова четверная V4: σ,τ инволютивны и коммутируют, σ∘τ=στ. Не постулат, а вычисленная структура реального действия на 4-кортежах — основа всего соответствия. _(V4, klein-four, automorphism-group)_
- **`sig_mul`** - Каждый автоморфизм — настоящий КОЛЬЦЕВОЙ гомоморфизм (σ(uv)=σu·σv), не просто перестановка координат. Именно это делает соответствие реальным (а не численным): σ,τ уважают полевую структуру. _(ring-homomorphism, automorphism)_

**Uniqueness - score 5 (synthesis+observation).** Полностью явное конкретное соответствие Галуа Q[√2,√3]≅V4: реальное действие автоморфизмов (кольцевые гомоморфизмы σ,τ,στ), биекция фикс-подполе↔подгруппа выписана и обращает включение, |Gal|=[E:Q]=4. Редкость в полностью формализованном виде.
> _Caveat:_ FTGT классична; уникальность — в НЕОБЫЧНОЙ ПОЛНОТЕ явной формализации одного нетривиального инстанса (vs абстрактная теория в библиотеках), не в новой теореме. Абстрактный Aut(L/K) остаётся role-limit.

---

## #25 - `src/algebra/IndependenceQ23.v` - score 4 (synthesis+observation)

**sqrt3 not in Q[sqrt2]: the degree-4 tower is GENUINE**

- **Topic.** Proves sqrt3 not in Q[sqrt2] purely algebraically over Q: if sqrt3 = a + b*sqrt2 then squaring forces 2ab=0 and a^2+2b^2=3, impossible — using only irrationality of sqrt3 and sqrt6. Makes the tower Q < Q[sqrt2] < Q[sqrt2,sqrt3] non-degenerate.
- **Role.** Vein D flagship: the load-bearing independence behind [E:Q]=4. Imports GaloisQ23, Sqrt3Irrational, GeneralSqrt.
- **Counts.** Qed 3 / Admitted 0 / axioms 0
- **Imports.** ToS: algebra.GaloisQ23, analysis.Sqrt3Irrational, stdlib.GeneralSqrt; Stdlib: QArith Lqa
- **E/R/R.** _Elements:_ кандидаты-представления a+b√2 для √3 внутри Q[√2]. _Roles:_ Q[√2] как собственное подрасширение; √3 как подлинно новый генератор. _Rules:_ a+b√2 в квадрате = 3 ⟹ 2ab=0 ∧ a²+2b²=3, невозможно над Q. _P4:_ genuine степень-2 ступени делают башню невырожденной (Element-данные); верность реальному полю — фронтир.
- **Classical counterpart.** That sqrt3 is not in Q[sqrt2] (linear disjointness of Q[sqrt2] and Q[sqrt3]) is standard; NEW is supplying it as the explicit axiom-free LOAD-BEARING step behind the concrete GaloisQ23 degree-4, purely over Q (no real embedding).
- **Tags.** independence, vein-D, load-bearing, surds, tower

**Lemmas (3):**

| name | kind | role |
|---|---|---|
| `no_sq_6` | Lemma | 6 не рациональный квадрат (Q-литеральная форма) |
| `sqrt3_not_in_Qsqrt2` | Theorem | ★ √3 ∉ Q[√2] (подлинная независимость) |
| `tower_nondegenerate` | Corollary | башня Q⊊Q[√2]⊊E невырождена |

**Key lemmas (deep):**

- **`sqrt3_not_in_Qsqrt2`** - Несущая независимость: √3∉Q[√2], чисто алгебраически над Q (без вещественного вложения) — если √3=a+b√2, то 2ab·√2=3−a²−2b²∈Q ⟹ ab=0; b=0⟹a²=3 (√3 ирр.), a=0⟹(2b)²=6 (√6 ирр.). Именно это делает degree-4 НАСТОЯЩИМ, а не размерностью формального модуля. project-uniqueness-map выделяет эту лемму отдельно. _(independence, vein-D, load-bearing)_
- **`tower_nondegenerate`** - Следствие: каждая ступень башни Q⊊Q[√2]⊊E — genuine degree-2 расширение. Закрывает gap верности за degree-4 совпадением GaloisDegreeQ23. _(tower, non-degenerate)_

**Uniqueness - score 4 (synthesis+observation).** Несущая независимость √3∉Q[√2] чисто над Q (без вещественного вложения), делающая [E:Q]=4 ПОДЛИННЫМ, а не формальной размерностью модуля — load-bearing шаг за флагманом.
> _Caveat:_ Линейная дизъюнктность Q[√2],Q[√3] стандартна; ценность — её поставка как явного аксиомо-свободного шага верности за конкретным GaloisQ23.

---

## #26 - `src/algebra/RationalRootTest.v` - score 3 (synthesis+observation)

**General Gauss lemma and the rational root test (any degree)**

- **Topic.** Gauss's lemma generalized to every degree: coprime x and x | y^n => x = +-1 (via Euclid/rel_prime); hence the n-th root of an integer is an integer or irrational. Subsumes sqrt2/sqrt3/sqrt5 (n=2) and cbrt2 (n=3).
- **Role.** Generalizes the cube-specific coprime_div_cube_unit (AngleTrisection, q-kinematics) to all degrees. Self-contained (ZArith/Znumtheory).
- **Counts.** Qed 6 / Admitted 0 / axioms 0
- **Imports.** Stdlib: ZArith Znumtheory Lia
- **E/R/R.** _Elements:_ целые числа, взаимная простота (rel_prime), делимость. _Roles:_ лемма Гаусса как правило «coprime делит степень ⟹ единица». _Rules:_ rel_prime x y, x \| y^n ⟹ x=±1 (любая степень n). _P4:_ разрешимый целочисленный критерий «корень целый или иррационален» = Element/role-limit-ручка для чистых корней.
- **Classical counterpart.** Gauss's lemma and the rational root theorem (pure-power case) are classical; NEW is generalizing the repo's cube-specific coprime_div_cube_unit to EVERY degree via Znumtheory, unifying sqrt2, sqrt3, sqrt5, cbrt2 under one criterion. Caveat: pure-root/power criterion only; full RRT for arbitrary integer polynomials not yet assembled.
- **Tags.** gauss-lemma, rational-root-test, irrationality, number-theory, synthesis

**Lemmas (7):**

| name | kind | role |
|---|---|---|
| `zpow` | Fixpoint | степень над Z (zpow y (S k) = y·zpow y k) |
| `rel_prime_x_1` | Lemma | x взаимно просто с 1 |
| `rel_prime_zpow` | Lemma | взаимная простота сохраняется при степени |
| `coprime_div_pow_unit` | Theorem | ★ Гаусс: coprime x, x\|y^n ⟹ x=±1 (любая степень) |
| `nth_root_integer_or_irrational` | Theorem | ★ n-й корень целого = целый или иррационален |
| `gauss_square` | Corollary | случай n=2 (квадратный корень) |
| `gauss_cube` | Corollary | случай n=3 (кубический корень) |

**Key lemmas (deep):**

- **`coprime_div_pow_unit`** - Лемма Гаусса в общей степени: если x взаимно просто с y и x делит y^n, то x=±1 (через Евклида/rel_prime). Обобщает кубо-специфичный coprime_div_cube_unit на ЛЮБУЮ степень — один критерий вместо россыпи по n. _(gauss-lemma, general-degree, coprime)_
- **`nth_root_integer_or_irrational`** - Тест рационального корня (чистый случай): n-й корень целого либо целый, либо иррационален (q=1 в несократимой записи). Подводит √2,√3,√5 (n=2) и ∛2 (n=3) под ОДИН критерий — связь с Greek-impossibilities нитью q-kinematics. _(rational-root-test, irrationality, unification)_

**Uniqueness - score 3 (synthesis+observation).** Лемма Гаусса и тест рационального корня обобщены на ВСЕ степени, унифицируя √2/√3/√5/∛2 под одним критерием (n-й корень целого = целый или иррационален).
> _Caveat:_ Лемма Гаусса и RRT классичны; вклад — обобщение репозиторного кубо-специфичного результата на любую степень. Только чистый степенной случай; полный RRT для произвольных полиномов не собран.

---

## #27 - `src/algebra/SolvableGroup.v` - score 4 (synthesis+observation)

**The Abel-Ruffini engine: perfect => not solvable (0 axioms, abstract)**

- **Topic.** The group-theoretic half of Abel-Ruffini over an abstract GroupStr with Leibniz equality: derived series, Solvable = series reaches {e}, Perfect = own derived subgroup; the engine 'perfect non-trivial => not solvable', applied to the quintic given Perfect Quintic as a premise.
- **Role.** Abstract Abel-Ruffini engine, 0 axioms. Companion to GaloisCorrespondence (which gives the count-level quintic). Self-contained (Bool).
- **Counts.** Qed 18 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Bool
- **E/R/R.** _Elements:_ абстрактная группа, её подгруппы, коммутаторы. _Roles:_ разрешимость как role-limit «производный ряд достигает {e}»; perfect = сам себе коммутант. _Rules:_ производная подгруппа = минимальная, содержащая все коммутаторы; perfect нетривиальная никогда не достигает {e}. _P4:_ solvable = процесс, ТЕРМИНИРУЮЩИЙ в {e} (Element-сторона); perfect = процесс, который НИКОГДА не закрывается (role-limit); A5-простота локализована в посылке.
- **Classical counterpart.** Abel-Ruffini and the solvable-series theory are classical; NEW is the 0-axiom ABSTRACT formalization of the perfect=>not-solvable engine over an abstract GroupStr (no classic, no funext), honestly localizing the heavy A5-simplicity to an explicit premise rather than a global axiom.
- **Tags.** abel-ruffini, solvable-group, perfect, derived-series, 0-axiom, P4

**Lemmas (24):**

| name | kind | role |
|---|---|---|
| `GroupStr` | Record | абстрактная группа (Leibniz-равенство) |
| `inv_id/inv_unique/inv_op` | Lemma | свойства обратного |
| `comm` | Definition | коммутатор aba⁻¹b⁻¹ |
| `comm_eq_id` | Lemma | коммутирующие ⟹ коммутатор = e |
| `SubGrp` | Record | подгруппа |
| `fullS/trivialS` | Definition | вся группа / {e} |
| `mem_equiv` | Definition |  |
| `contains_comms` | Definition |  |
| `IsDerived` | Definition | D = производная подгруппа H |
| `AbelianS` | Definition | подгруппа абелева |
| `abelian_IsDerived_trivial` | Lemma | абелева ⟹ производная = {e} |
| `SolvableFrom` | Inductive | разрешимость от подгруппы (ряд до {e}) |
| `Solvable` | Definition | SolvableFrom fullS |
| `trivialS_solvable/abelian_solvable` | Lemma | {e} и абелевы разрешимы |
| `derived_unique` | Lemma | производная подгруппа единственна (до mem_equiv) |
| `IsDerived_transport_l/r / SolvableFrom_transport` | Lemma | перенос по эквивалентности подгрупп |
| `perfect_solvable_trivial` | Lemma | perfect + solvable ⟹ тривиальна |
| `perfect_nontrivial_not_solvable` | Theorem | ★ perfect нетривиальная НЕ разрешима (движок) |
| `Perfect/NonAbelianFull` | Definition | perfect; неабелева полная |
| `nonabelian_has_nontrivial` | Lemma | неабелева ⟹ есть нетривиальный элемент |
| `perfect_nonabelian_not_solvable` | Theorem | ★ perfect+неабелева ⟹ не разрешима |
| `quintic_galois_group_not_solvable` | Theorem | ★ группа квинтики не разрешима (дано Perfect Quintic) |
| `boolGroup` | Definition | конкретная Z/2 |
| `boolGroup_abelian/solvable` | Lemma/Theorem | Z/2 абелева ⟹ разрешима |

**Key lemmas (deep):**

- **`perfect_nontrivial_not_solvable`** - Движок Абеля-Руффини: perfect-группа ([G,G]=G) с неединичным элементом НЕ разрешима — её производный ряд застывает на G, не достигая {e}. Доказано абстрактно над GroupStr с 0 аксиомами (без classic/funext). Чисто P4: solvable ⟺ процесс терминирует в {e}. _(abel-ruffini, perfect, not-solvable, engine)_
- **`quintic_galois_group_not_solvable`** - Применение к квинтике: её группа Галуа неразрешима, ПОТОМУ ЧТО содержит perfect A5 — и это подаётся как явная ПОСЫЛКА Perfect Quintic, а не глобальная аксиома (файл остаётся 0-ax). Честная локализация тяжёлой 60-элементной простоты A5. _(quintic, abel-ruffini, honest-premise)_

**Uniqueness - score 4 (synthesis+observation).** Групповая половина Абеля-Руффини абстрактно с 0 аксиомами (без classic/funext) над GroupStr: производный ряд, perfect⇒не-solvable, применено к квинтике; разрешимость как терминирующий процесс (P4).
> _Caveat:_ Абель-Руффини и теория разрешимых рядов классичны; вклад — 0-аксиомное абстрактное исполнение + честная локализация простоты A5 в явную посылку (не аксиому). A5-простота в-движке + радикалы⟺solvable остаются role-limit.

---

## #28 - `src/algebra/SplittingFieldQ23.v` - score 3 (synthesis+observation)

**The concrete splitting field of (x^2-2)(x^2-3): roots, generation, basis dimension 4**

- **Topic.** All roots +-sqrt2, +-sqrt3, sqrt6 as elements of E; sqrt2*sqrt3=sqrt6 closure; root sums/products; the generation theorem (every element = combo of basis {1,sqrt2,sqrt3,sqrt6}); basis dimension 4.
- **Role.** Concrete splitting field, companion to GaloisQ23. Imports note (hand-written, moved from the imports field 2026-12-23): Stdlib: QArith (E from GaloisQ23-style 4-tuples). By the code on 2026-12-26: imports GaloisQ23.
- **Counts.** Qed 11 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Lqa; ToS: algebra.GaloisQ23
- **E/R/R.** _Elements:_ корни ±√2,±√3,√6 в E; комбинации combo a b c d. _Roles:_ E как поле разложения; базис {1,√2,√3,√6}. _Rules:_ корневые уравнения, √2·√3=√6, generation; basis_dimension=4. _P4:_ конкретное конечное поле разложения, полностью актуально (Element).
- **Classical counterpart.** Splitting fields are standard; NEW is the explicit construction for (x^2-2)(x^2-3) over Q with all roots +-sqrt2, +-sqrt3, sqrt6 named, the generation theorem, and basis dimension 4 — the concrete companion to GaloisQ23.
- **Tags.** splitting-field, galois, vein-D, basis, concrete

**Lemmas (11):**

| name | kind | role |
|---|---|---|
| `pos2/neg2/pos3/neg3/sqrt6` | Definition | корни ±√2,±√3 и √6 как элементы |
| `pos2_root/neg2_root/pos3_root/neg3_root` | Lemma | корни x²−2, x²−3 |
| `sqrt2_mul_sqrt3` | Lemma | ★ √2·√3=√6 (замкнутость) |
| `sqrt6_squared` | Lemma | √6²=6 |
| `roots2_distinct` | Lemma | √2≠−√2 |
| `roots2_sum_zero` | Lemma | √2+(−√2)=0 |
| `roots2_product` | Lemma | √2·(−√2)=−2 |
| `combo` | Definition | линейная комбинация базиса |
| `generation` | Theorem | ★ каждый элемент = combo базиса {1,√2,√3,√6} |
| `basis_dimension` | Definition | =4 |
| `degree_equals_galois_order` | Theorem | basis_dimension = 4 |

**Key lemmas (deep):**

- **`generation`** - Поле разложения порождается корнями: всякий элемент E = combo базиса {1,√2,√3,√6}. Это конкретное свидетельство, что E — поле разложения (x²−2)(x²−3), на котором стоит размерность 4 и всё соответствие GaloisQ23. _(splitting-field, generation, basis)_
- **`sqrt2_mul_sqrt3`** - Замкнутость: √2·√3=√6 — почему четвёртый базисный элемент √6 необходим и достаточен (произведение генераторов остаётся в поле). Делает {1,√2,√3,√6} настоящим базисом, а не списком. _(closure, sqrt6, basis)_

**Uniqueness - score 3 (synthesis+observation).** Конкретное поле разложения (x²−2)(x²−3): все корни ±√2,±√3,√6 названы, теорема порождения, размерность базиса 4 — конкретный спутник GaloisQ23.
> _Caveat:_ Поля разложения стандартны; вклад — явная конкретная конструкция для данного бикватичного расширения, опора под флагман.

---

## #503 - `src/algebra/SU2Group.v` - score 2 (methods)

**SU(2) as unit quaternions over Q: associativity, Euler four-square norm, non-commutativity, cyclic trace**

- **Topic.** Builds SU(2)≅unit quaternions as a Q⁴ Record with quaternion product, and proves the group structure: associativity, identity, conjugate-inverse, the Euler four-square identity |pq|²=|p|²|q|², closure of units, genuine non-commutativity (ij=k≠-k=ji), and the cyclic trace tr(pq)=tr(qp).
- **Role.** Group-theory foundation of the entire SU(2) gauge stack. Pure rational arithmetic, no ToS imports. Reused by gauge.SU2Lattice (Quaternion, qmul, qconj, qnorm_sq, is_unit, unit_closed, qmul_noncommutative, trace_cyclic), SU2TransferMatrix, StrongCoupling, SU2Synthesis.
- **Counts.** Qed 29 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith Qabs List Lia ZArith Lqa
- **E/R/R.** _Elements:_ кватернион = запись mkQ4 из четырёх рациональных компонент (q0,q1,q2,q3)∈Q⁴; единица qid; образующие i,j,k. _Roles:_ qmul = роль группового умножения (некоммутативного!); qconj = роль обращения для единичных; qnorm_sq = роль нормы; qtrace=2q0 = роль следа (калибровочно-инвариантный). _Rules:_ формула произведения кватернионов; \|q\|²=Σqᵢ²; ассоциативность (ring); \|pq\|²=\|p\|²\|q\|² (Эйлер 4 квадрата); единичные замкнуты; tr(pq)=tr(qp). _P4:_ Чисто Element-объект: каждый кватернион — конкретная четвёрка рациональных чисел, все групповые тождества — финитные ring-проверки; единичность is_unit q == 1 берётся как равенство-условие (а не точка на сфере), поэтому реальная компактная группа SU(2) (континуум) НЕ строится — формализована лишь её рациональная алгебраическая оболочка.
- **Classical counterpart.** Classical SU(2)≅Sp(1)=unit quaternions (Hamilton 1843): quaternion algebra, multiplicative norm = Euler's four-square identity (Euler 1748), non-commutativity ij=-ji=k, and cyclicity of the matrix trace. What differs here: everything is over Q (components in Q⁴, no completeness), 'is_unit' is the algebraic equation \|q\|²==1 rather than a point of the real 3-sphere, so this formalizes the rational quaternion *-algebra and its unit-group laws, not the compact Lie group SU(2) as a topological/continuum object.
- **Tags.** gauge, su2, quaternion, non-abelian, euler-four-square, trace-cyclic, group-theory, exact-Q, foundation
- **Notes.** Header STATUS says '~30 Qed'; actual Qed count = 30 (matches). 0 Admitted, 0 own axioms. Foundational file for the SU(2) gauge cluster — defines Quaternion and all its operations reused downstream. 24.12.2026 (ответ автора на вопрос 592-А): файл перенесён из `src/gauge/` в `src/algebra/` — по содержанию это алгебра (матрицы 2×2, кватернионы над Q); имена и формулировки прежние.

**Lemmas (45):**

| name | kind | role |
|---|---|---|
| `Quaternion` | Record | тип кватерниона: {q0;q1;q2;q3}∈Q⁴ |
| `qeq` | Definition | покомпонентное равенство кватернионов |
| `qmul` | Definition | умножение кватернионов (формула Гамильтона) |
| `qid` | Definition | единица mkQ4 1 0 0 0 |
| `qconj` | Definition | сопряжение q̄=(q0,-q1,-q2,-q3) |
| `qnorm_sq` | Definition | квадрат нормы \|q\|²=q0²+q1²+q2²+q3² |
| `qadd` | Definition | сложение кватернионов |
| `qscale` | Definition | скалярное умножение |
| `qneg` | Definition | отрицание |
| `qtrace` | Definition | след как 2×2-матрицы: tr(q)=2q0 |
| `is_unit` | Definition | единичный кватернион: \|q\|²==1 |
| `near_id` | Definition | околоединичная параметризация mkQ4 1 (eps·a1) (eps·a2) (eps·a3) |
| `qeq_refl` | Lemma | рефлексивность qeq |
| `qeq_sym` | Lemma | симметричность qeq |
| `qeq_trans` | Lemma | транзитивность qeq |
| `qmul_id_l` | Lemma | левая единица qid·q=q |
| `qmul_id_r` | Lemma | правая единица q·qid=q |
| `qmul_assoc` | Theorem | ★ ассоциативность (главная групповая аксиома, ring) |
| `qmul_conj_r` | Lemma | q·q̄=\|q\|²·1 (обращение справа) |
| `qmul_conj_l` | Lemma | q̄·q=\|q\|²·1 (обращение слева) |
| `qconj_involutive` | Lemma | сопряжение инволютивно |
| `qnorm_sq_nonneg` | Lemma | \|q\|²≥0 (сумма квадратов) |
| `qnorm_mul` | Theorem | ★ тождество Эйлера 4 квадратов \|pq\|²=\|p\|²·\|q\|² (ring) |
| `unit_closed` | Theorem | ★ произведение единичных единично (замкнутость группы) |
| `qid_is_unit` | Lemma | единица единична |
| `qconj_is_unit` | Lemma | сопряжённый единичного единичен |
| `qnorm_sq_conj` | Lemma | \|q̄\|²=\|q\|² |
| `qi` | Definition | образующая i=(0,1,0,0) |
| `qj` | Definition | образующая j=(0,0,1,0) |
| `qk` | Definition | образующая k=(0,0,0,1) |
| `qmul_ij` | Lemma | i·j=k |
| `qmul_ji` | Lemma | j·i=-k |
| `qmul_noncommutative` | Theorem | ★ SU(2) некоммутативна: ∃p,q. pq≠qp (свидетели i,j) |
| `trace_cyclic` | Theorem | ★ цикличность следа tr(pq)=tr(qp) (ключ к калибр. инвариантности) |
| `qtrace_id` | Lemma | tr(qid)=2 |
| `qtrace_conj` | Lemma | tr(q̄)=tr(q) |
| `q0_id` | Lemma | q0(qid)=1 |
| `qadd_comm` | Lemma | сложение коммутативно |
| `qscale_zero` | Lemma | 0·q=ноль-кватернион |
| `qscale_one` | Lemma | 1·q=q |
| `near_id_at_zero` | Lemma | near_id 0 = qid |
| `near_id_norm_sq` | Lemma | \|near_id eps a\|²=1+eps²(a1²+a2²+a3²) |
| `q0_unit_sq_bound` | Lemma | единичный ⟹ q0²≤1 |
| `su2_group_summary` | Theorem | сводка групповых свойств (ассоц., единица, обращение, норма, некоммут., след, замкнутость) |
| `total_count` | (deleted) | June 2026: tail-stamp sham DELETED from src (self-equality/numerology/duplicate-alias); qed updated |

**Key lemmas (deep):**

- **`qnorm_mul`** - Тождество Эйлера четырёх квадратов \|pq\|²=\|p\|²·\|q\|², доказанное одним ring над Q. Это математическое сердце SU(2): оно делает норму мультипликативной, откуда мгновенно следует замкнутость единичных кватернионов (unit_closed) — групповое свойство SU(2). Тождество классическое (Эйлер 1748, основа теоремы Лагранжа о 4 квадратах; ровно та же норм-форма, что в репозитории встречается в HurwitzTower/RationalQuaternions). Здесь оно играет роль E/R/R-правила: норма = роль, согласованная с умножением. _(euler-four-square, norm-multiplicative, group-closure)_
- **`qmul_noncommutative`** - Подлинная (не прокси) некоммутативность: ij=k, ji=-k, и q3-компоненты +1 vs -1 дают противоречие через lra. Это структурный водораздел gauge-программы — именно неабелевость отличает SU(2) от U(1) (повторяется в SU2Lattice как su2_three_generators). Классика теории кватернионов Гамильтона; ценность — что она зафиксирована как конкретный машинный факт, опирающий весь неабелев Wilson-каркас. _(non-abelian, quaternion, su2-vs-u1)_
- **`trace_cyclic`** - Цикличность следа tr(pq)=tr(qp) (через qtrace=2q0, ring). Это правило, обеспечивающее калибровочную инвариантность действия Вильсона: q0 плакетки инвариантен относительно сопряжения Ω·X·Ω⁻¹ (используется в SU2Lattice.q0_conjugation_unit). Классический факт линейной алгебры; здесь — несущий мост между алгеброй кватернионов и калибровочной инвариантностью решёточного действия. _(trace, cyclic, gauge-invariance, bridge)_

**Uniqueness - score 2 (methods).** Чистая рациональная (Q⁴) реализация SU(2) как единичных кватернионов с полным набором групповых тождеств машинной проверки: ассоциативность, мультипликативность нормы (Эйлер 4 квадрата), некоммутативность (i·j=k≠j·i), цикличность следа — несущее основание всего SU(2)-стека.
> _Caveat:_ Содержание классическое (алгебра кватернионов Гамильтона, тождество Эйлера 4 квадратов). Не строит компактную группу SU(2) как континуальный объект: is_unit — алгебраическое уравнение |q|²==1, а не точка 3-сферы; формализована рациональная *-алгебра и её групповые законы, не топология/мера. Та же норм-форма, что и в HurwitzTower/RationalQuaternions цикла finitization. Заголовок и фактический счёт совпадают (30 Qed).

---

## #1545 - `src/algebra/CyclotomicQ.v` - score 2 (methods)

**Корни из единицы как Q-матрицы 2x2: omega_4=[[0,-1],[1,0]], det=1, |omega_N|^2=1**

- **Topic.** Представляет корни из единицы малых порядков точными рациональными 2x2-матрицами: omega_4=i как [[0,-1],[1,0]], проверяет omega_4^2=-I, det(omega_4)=1, omega_2=-1, omega_1=1 и что наблюдаемые |omega_N|^2=1 над Q без выхода в комплексные/иррациональные числа.
- **Role.** Лист-файл qphysics; импортирует только Stdlib QArith. Самостоятелен. Связан по идее с веной C (Element-сторона: корни 1,2,4 порядка представимы рационально) — но без явных кросс-импортов; здесь это просто демонстрация.
- **Counts.** Qed 11 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith QArith_base Lia Lqa
- **E/R/R.** _Elements:_ omega4_matrix (2x2 Q), omega4_sq (=-I), omega2=-1, omega1=1, omega_order. _Roles:_ матрица 2x2 = роль-представление комплексного фазового множителя; det = роль-модуль \|omega\|^2; omega_order = роль-порядок в группе. _Rules:_ omega_4 = [[0,-1],[1,0]]; omega_4^2 = -I (проверено умножением); det omega_4 = 1; omega_2^2 = 1; omega_N^N = 1. _P4:_ корни единицы порядков 1,2,4 представимы ТОЧНЫМИ рациональными матрицами (Element-сторона: i не нужен, [[0,-1],[1,0]] над Q даёт i^2=-1) — финитно и разрешимо; порядки {1,2,4} — это ровно те, что укладываются в SO(2,Q)/Q[i] без sqrt (порядки 3,6 потребовали бы sqrt3 = role-limit, но они здесь не рассматриваются).
- **Classical counterpart.** Регулярное представление Q[i] (и циклических групп корней из единицы) как 2x2-матриц над Q: i <-> [[0,-1],[1,0]], комплексный модуль <-> детерминант. Циклотомические поля Q(zeta_n). Здесь рассмотрены ТОЛЬКО n=1,2,4 (те, что вкладываются в Q[i] без иррациональностей); n=3,5,6,... (требующие sqrt) НЕ затронуты. Полностью классическая линейная алгебра.
- **Tags.** roots-of-unity, cyclotomic, matrix-representation, Q-i, rational-physics, methods
- **Notes.** 24.12.2026 (ответы автора на вопросы 605-А и 608-А): файл перенесён из `src/stdlib/qphysics/` в `src/algebra/` — по формулировкам это математика; имена и формулировки прежние.

**Lemmas (16):**

| name | kind | role |
|---|---|---|
| `omega4_matrix` | Definition | omega_4 = i как 2x2 Q-матрица [[0,-1],[1,0]] |
| `omega4_sq` | Definition | omega_4^2 = -I = [[-1,0],[0,-1]] |
| `omega4_sq_00` | Lemma | элемент (0,0) омега^2 == -1 |
| `omega4_sq_01` | Lemma | элемент (0,1) == 0 |
| `omega4_sq_10` | Lemma | элемент (1,0) == 0 |
| `omega4_sq_11` | Lemma | элемент (1,1) == -1 |
| `omega4_times_omega4_00` | Lemma | матричное умножение: (omega4*omega4)[0,0] == -1 (i^2=-1 над Q) |
| `omega2` | Definition | omega_2 = -1 (скаляр) |
| `omega2_is_neg1` | Lemma | omega2 == -1 |
| `omega1` | Definition | omega_1 = 1 |
| `omega1_is_one` | Lemma | omega1 == 1 |
| `omega4_det_is_one` | Lemma | det omega_4 = 0*0-(-1)*1 == 1 (\|omega\|^2=1) |
| `omega2_sq_is_one` | Lemma | omega_2^2 == 1 |
| `omega1_power_is_one` | Lemma | omega_1^1 == 1 |
| `omega_order` | Definition | функция порядка omega_order N = N |
| `order_values` | Lemma | order(1)=1, order(2)=2, order(4)=4 |

**Key lemmas (deep):**

- **`omega4_times_omega4_00`** - Сердце файла: умножение матрицы [[0,-1],[1,0]] на себя даёт элемент (0,0) = 0*0 + (-1)*1 = -1, то есть i^2=-1 РЕАЛИЗОВАНО над Q без введения комплексного числа. Это стандартное регулярное представление Q[i] как 2x2 Q-матриц. Element-сторона: мнимая единица четвёртого корня финитизируется рационально. Классика теории представлений; новизны нет, но это чистый образец 'sqrt(-1) над Q'. _(matrix-representation, imaginary-unit, Q-i, element)_
- **`omega4_det_is_one`** - det(omega_4) = 1 = \|omega_4\|^2 — модуль корня из единицы равен 1, выраженный через детерминант 2x2-представления. Связывает \|z\|^2 (комплексный модуль) с det матрицы поворота. Тривиальный расчёт; роль — показать, что наблюдаемая \|omega\|^2 рациональна (=1) для представимых порядков 1,2,4. _(determinant, modulus, unitary)_

**Uniqueness - score 2 (methods).** Корни из единицы порядков 1,2,4 как точные рациональные 2x2-матрицы (i=[[0,-1],[1,0]]), с проверкой omega^2=-I, det=1=|omega|^2 — мнимая единица финитизирована над Q.
> _Caveat:_ Стандартное регулярное представление Q[i]/циклотомических групп; новизны нет. Рассмотрены лишь порядки {1,2,4}, укладывающиеся в Q без sqrt; n=3,5,6 (role-limit через sqrt3/sqrt5) не затронуты. omega_order N := N — тождественная заглушка, не вычисляет реальный порядок матрицы. Связь с веной C только идейная, без кросс-импорта.

---

## #1841 - `src/algebra/GapPythagoreanBoundary.v` - score 4 (synthesis+observation)

**Gap-Pythagorean boundary over Q: the traceless-2x2 spectral gap is Element iff (eps,del,gap/2) is Pythagorean (vein A at tr=0)**

- **Topic.** The universal gap Hamiltonian [[eps,del],[del,-eps]] (graphene/BCS/SSH/Ising) is traceless with disc=4(eps^2+del^2); its gap is a rational Element iff eps^2+del^2 is a perfect square iff (eps,del,gap/2) is a Pythagorean triple - vein A's rational_eigenvalue_iff_disc_square specialised to tr=0; decidable for integer (eps,del).
- **Role.** Cross-cluster bridge: vein A (DiscriminantCompleteEigenvalue) -> the physics gap cluster (graphene/BCS/SSH/Ising). Imports foundation.DiscriminantCompleteEigenvalue + H1ConstructivityDecidable.
- **Counts.** Qed 11 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Lqa, ZArith, Lia; ToS: foundation.H1ConstructivityDecidable; ToS: foundation.DiscriminantCompleteEigenvalue
- **E/R/R.** _Elements:_ бесследовая симметричная 2x2 H(eps,del)=[[eps,del],[del,-eps]]; инварианты tr=0, det=-(eps^2+del^2), disc=4(eps^2+del^2); щель G=2sqrt(eps^2+del^2). _Roles:_ off-diagonal del = связь/coupling (хоппинг/спаривание); G = спектральная наблюдаемая/масса; рацио-щель = Element, иррацио = role-limit; полный-квадрат = вентиль вены A. _Rules:_ gap_element_iff_pythagorean (G in Q <=> eps^2+del^2 квадрат); gap_element_iff_disc_square (литеральный мост к вене A); gap_element_decidable_Z (целые => разрешимо). _P4:_ Element-щели = рациональные точки окружности eps^2+del^2=кв (мера 0, плотны, разрешимы); почти все физ-щели = континуум-role-limit; физика наследует вену A.
- **Classical counterpart.** Completing-the-square criterion for rational eigenvalues of a 2x2 is elementary; the rational-circle / Pythagorean-triple parametrization is classical number theory. NEW only as the observation that the universal traceless-2x2 gap Hamiltonian inherits vein A's perfect-square boundary, unifying the physics gap cluster with q-kinematics.
- **Tags.** foundation, vein-A, gap, pythagorean, discriminant, q-kinematics, synthesis+observation, H62
- **Notes.** 24.12.2026 (ответ автора на вопрос 592-А): файл перенесён из `src/foundation/` в `src/algebra/` — по содержанию это алгебра (матрицы 2×2, кватернионы над Q); имена и формулировки прежние.

**Lemmas (10):**

| name | kind | role |
|---|---|---|
| `gap_tr` | Definition |  |
| `gap_det` | Definition |  |
| `gap_normsq` | Definition |  |
| `gap_tr_zero/gap_det_value/gap_disc_value` | Lemma | инварианты бесследовой 2x2: tr=0, det=-(eps^2+del^2), disc=4(eps^2+del^2) |
| `gap_chareq` | Lemma | характеристическое уравнение x^2=eps^2+del^2 |
| `gap_element_iff_pythagorean` | Theorem | ★ щель Element <=> (eps,del,G/2) пифагорова |
| `gap_element_iff_disc_square` | Corollary | ★ литеральный мост к вене A (rational_eigenvalue_iff_disc_square) |
| `gap_disc_Z/gap_element_decidable_Z` | Definition/Corollary | разрешимость для целых (eps,del) |
| `graphene_element/bcs_1_half_role_limit/bcs_345_element` | Example | инстансы: графен Element, BCS(1,1/2) role-limit sqrt5, BCS(4,3) тройка 3-4-5 -> рацио щель 5 |
| `gap_pythagorean_boundary` | Theorem | капстоун |

**Key lemmas (deep):**

- **`gap_element_iff_pythagorean`** - Универсальный гамильтониан щели бесследов, поэтому его статус Element/role-limit = пифагорово число-теоретическое условие. Сужение rational_eigenvalue_iff_disc_square (вена A) на tr=0; унифицирует gap-кластер (графен/BCS/SSH/Ising) с веной A и пифагоровой нитью q-kinematics. Алгебра классическая; новое - наблюдение/унификация. _(vein-A, gap, pythagorean, discriminant, bcs, graphene, synthesis)_

**Uniqueness - score 4 (synthesis+observation).** Бесследовая 2x2 = универсальный гамильтониан щели; щель Element <=> (eps,del,gap/2) пифагорова <=> disc полный квадрат - вентиль вены A при tr=0, унифицирующий весь gap-кластер физики с q-kinematics.
> _Caveat:_ Алгебра (completing the square) и пифагорова параметризация классичны; мета-паттерн рацио=Element уже H5/H6/H7. Ново - наблюдение бесследовости + кросс-кластерная унификация, не новая теорема. YM характерный трансфер - отдельная проверка.

---

## #1870 - `src/algebra/QuinticUnsolvable.v` - score 4 (synthesis+observation)

**Abel-Ruffini for x^5-6x+3: transposition + 5-cycle GENERATE S_5 (120 perms), computed; engine reused**

- **Topic.** Computes (vm_compute) that the right-multiplication closure of {(0 1),(0 1 2 3 4)} is exactly the 120 distinct permutations of {0..4} = S_5, shows it non-abelian, verifies the polynomial's arithmetic (no rational root, sign changes => >=3 real roots), and assembles Abel-Ruffini for x^5-6x+3 feeding the existing solvability engine.
- **Role.** Singleton experiment supplying the COMPUTED group structure missing from algebra/SolvableGroup.v (which proved 'perfect non-abelian => not solvable' abstractly). Imports algebra.SolvableGroup; assembles its quintic_galois_group_not_solvable with the concrete S_5 and polynomial data.
- **Counts.** Qed 6 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List PeanoNat Bool Arith Lia ZArith; algebra.SolvableGroup
- **E/R/R.** _Elements:_ перестановки {0..4} (списки длины 5); многочлен x^5-6x+3; генераторы t (транспозиция (0 1)), c (5-цикл (0 1 2 3 4)) — конечные объекты, P4. _Roles:_ разрешимость в радикалах = role-limit (производный ряд -> {e}); группа Галуа = роль симметрий корней; комплексное сопряжение = транспозиция-роль. _Rules:_ BFS-замыкание под умножением на генераторы (разрешимо: ровно 120 перестановок = S_5); Abel-Ruffini: perfect non-abelian => не разрешима (движок); рацион. корень монического => целый делитель 3. _P4:_ порождение S_5 транспозицией+5-циклом = Element (замкнутое vm_compute-вычисление 120 различных перестановок, 0 аксиом) — НОВОЕ ядро; неразрешимость квинтика = role-limit на классических мостах (Gal=S_5; A_5 простая; критерий Галуа), честно цитируемых, не подделанных.
- **Classical counterpart.** Abel-Ruffini (the general quintic is not solvable by radicals) and the specific example x^5-6x+3 are classical (Eisenstein irreducibility, exactly 2 non-real roots => Galois group S_5, A_5 simple => S_5 not solvable, Galois solvability criterion). NEW here is the MACHINE-CHECKED group-theoretic heart: a transposition + a 5-cycle generate S_5 (120 perms) by closed BFS computation, the piece SolvableGroup.v took as an abstract premise.
- **Tags.** algebra, galois, abel-ruffini, S5, quintic, computation, synthesis, role-limit
- **Notes.** STATUS header says 7 Qed; actual Qed. count = 6 (drift). 0 Admitted, 0 own Axiom/Parameter (the unsolvability engine enters as a forall-hypothesis in the capstone, discharged by imported quintic_galois_group_not_solvable).

**Lemmas (25):**

| name | kind | role |
|---|---|---|
| `perm` | Definition | перестановка = список образов длины 5 |
| `dom` | Definition | носитель {0;1;2;3;4} |
| `app` | Definition | применение перестановки nth i p 0 |
| `comp` | Definition | композиция (p∘q)(i)=p(q i) через map по dom |
| `idp` | Definition | тождественная перестановка |
| `t` | Definition | транспозиция (0 1) = [1;0;2;3;4] |
| `c` | Definition | 5-цикл (0 1 2 3 4) = [1;2;3;4;0] |
| `gens` | Definition | генераторы {t; c} |
| `leqb` | Fixpoint | булево равенство перестановок |
| `inb` | Definition | членство перестановки в списке |
| `addnew` | Definition | добавить перестановку, если новая |
| `next` | Definition | один раунд BFS: правое умножение всех на генераторы |
| `gen_closure` | Definition | подгруппа <t,c> = 50 раундов BFS от [idp] |
| `is_perm5` | Definition | проверка: длина 5 и каждая точка ровно раз |
| `gen_report` | Definition | ★ булев отчёт: \|closure\|=120, все perm5, замкнуто, содержит id, 120 различных |
| `gen_report_true` | Lemma | ★★ gen_report = true (vm_compute) — <t,c> = S_5 |
| `s5_size` | Lemma | ★ \|gen_closure\| = 120 (= \|S_5\|) |
| `s5_nonabelian` | Lemma | ★ t·c != c·t (S_5 неабелева, вход NonAbelianFull) |
| `qf` | Definition | многочлен x^5-6x+3 над Z |
| `root_candidates` | Definition | кандидаты-корни +-1,+-3 (делители 3) |
| `no_rational_root` | Definition | ни один кандидат не корень (булево) |
| `no_rational_root_true` | Lemma | ★ нет рационального корня (rational-root theorem, монический) |
| `sign_changes` | Definition | знаки f на -2,-1,1,2 чередуются (булево) |
| `sign_changes_true` | Lemma | ★ смена знака => >=3 вещественных корня (IVT) |
| `quintic_x5m6x3_unsolvable_assembly` | Theorem | ★★ КАПСТОУН: (A) S_5 порождена + (B) арифметика + (C) движок => неразрешимость собрана |

**Key lemmas (deep):**

- **`gen_report_true`** - ★ Подлинно новый машинный результат файла: BFS-замыкание {транспозиция, 5-цикл} под правым умножением вычисляется (vm_compute) и проверяется как РОВНО 120 различных подлинных перестановок {0..4}, замкнутых под генераторами, с тождеством — то есть <t,c> = S_5. Это группо-теоретическое СЕРДЦЕ Abel-Ruffini, которое algebra/SolvableGroup.v брал абстрактной посылкой; здесь оно ПОСЧИТАНО, 0 аксиом, замкнутое конечное вычисление (Element-сторона). Классически 'транспозиция+p-цикл порождают S_p' известно; новизна — машинная проверка на конкретном S_5 в составе сборки. _(S5, generation, computation, abel-ruffini, element)_
- **`quintic_x5m6x3_unsolvable_assembly`** - Капстоун-сборка: (A) НОВОЕ — S_5 порождена транспозицией+5-циклом (gen_report); (B) НОВОЕ — арифметика многочлена (нет рацион. корня + >=3 вещественных корня по IVT); (C) переиспользованный движок quintic_galois_group_not_solvable (perfect non-abelian => не разрешима). Вместе с ЧЕСТНО цитируемыми классическими мостами (Gal=S_5 из (A)+(B); A_5 проста => перфектная секция; критерий радикальной башни) — x^5-6x+3 не разрешим в радикалах. Мосты — role-limit, та же completed-object стена, что SolvableGroup называет для простоты A_5; файл их НЕ подделывает. _(capstone, assembly, role-limit, honest-bridges)_

**Uniqueness - score 4 (synthesis+observation).** Машинно-проверенное порождение S_5 транспозицией+5-циклом (120 различных перестановок, замкнуто, vm_compute, 0 аксиом) — недостающее группо-теоретическое ядро движка Abel-Ruffini — плюс арифметика конкретного x^5-6x+3 и сборка неразрешимости с честно цитируемыми галуа-мостами.
> _Caveat:_ Сам Abel-Ruffini, пример x^5-6x+3 и факт 'транспозиция+p-цикл порождают S_p' классичны; галуа-мосты (Gal=S_5, A_5 проста, критерий радикалов) НЕ формализованы, а цитируются как role-limit. Ново — машинная проверка порождения S_5 и 0-аксиомная сборка, не сами теоремы. DRIFT: заголовок STATUS заявляет 7 Qed, фактически 6. Движковая посылка (C) — forall-гипотеза, НЕ axiom.

---

## #1925 - `src/algebra/KroneckerTowerQuintic.v` - score 4 (synthesis+observation)

**Kronecker's Quotient Functor F[x]/(p(x)), General Tower Law [M:F]=[M:L][L:F], Eisenstein over Q[x], and Complete 0-Axiom Closure of Quintic x^5 - 6x + 3**

- **Topic.** Constructive Euclidean division and Bezout algorithm over any decidable Field F building Kronecker quotient F[x]/(p(x)) with field <-> irreducibility equivalence and power basis; Steinitz exchange, basis dimension invariance, general Tower Law [M:F]=[M:L][L:F], Gaussian coordinate row-reduction, subextension degree divisibility, and general 2^k obstruction in QuadTower; Gauss primitive reduction and Eisenstein criterion over Q[x] of arbitrary degree; and complete 0-axiom closure for x^5 - 6x + 3 (irreducibility, degree-5 Kronecker field, exact 3 Cauchy-real roots via iff classification, and unsolvability of all 240 (5-cycle, transposition) pairs in S5).
- **Role.** Flagship P1.3 algebraic/analytic/group synthesis closing the major Part XI structural backlogs across Chapters XI.1, XI.2, XI.3, XI.5, and XI.6.
- **Counts.** Qed 217 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith Qabs Lia ZArith Znumtheory List Bool PeanoNat Lqa Setoid Morphisms Ring Ring_theory; ToS: stdlib.GroupTheory stdlib.RingField CauchyReal algebra.FieldExtension algebra.QuadraticExtension algebra.IrreducibilityQ algebra.QuadraticTower algebra.SolvableGroup algebra.PermutationGroups
- **E/R/R.** _Elements:_ конечные списки коэффициентов над разрешимым полем F, базисные наборы и матрицы координат, целочисленные многочлены Z[x], бисекционные последовательности Коши на Q и 120 перестановок пяти точек. _Roles:_ F[x]/(p(x)) как универсальный этаж присоединения корня Кронекера; длина базиса как инвариантный ярус степени; делимость [L:F] \| [M:F] как фильтр башни 2^k; три изолирующие коробки и 240 пар образующих как свидетель препятствия для x^5 - 6x + 3. _Rules:_ деление с остатком и соотношение Безу в F[x]; обмен Штейница и исключение Гаусса; сведение Гаусса к примитивным многочленам и критерий Эйзенштейна; кусочная монотонность с барьером \|f(x)\| >= 1/2 и сопряжение 5-циклов в S5. _P4:_ расширения полей строятся конечными остатками по Кронекеру без леммы Цорна и без готового Qbar; вещественные корни x^5 - 6x + 3 предъявлены и исчерпаны процессами Коши за 0 аксиом без поля R/C и классической логики.
- **Classical counterpart.** Kronecker's 1887 field construction F[x]/(p(x)), Steinitz exchange & Tower Law [M:F]=[M:L][L:F], Gauss-Eisenstein irreducibility over Q[x], and the classical S5 unsolvable quintic x^5 - 6x + 3. Classical ZFC embeds into completed C and invokes Zorn's lemma / nonconstructive root indexing; HERE proved constructively over Q and CauchySeq with 0 axioms and universal quantification over all 240 generator pairs.
- **Tags.** algebra, kronecker-field, tower-law, eisenstein, quintic, abel-ruffini, S5, P4, 0-axioms
- **Notes.** Карточка Carbon (сдача 04.12.2026), принята при сверке 04.12.2026: файл собран вне дерева, все объявления Closed under the global context (Print Assumptions). Оценка в карточке Carbon: 5 structural-theorem+synthesis.

**Lemmas (367):**

| name | kind | role |
|---|---|---|
| `kf_eq_equiv` | Instance |  |
| `kf_add_proper` | Instance |  |
| `kf_mul_proper` | Instance |  |
| `kf_opp_proper` | Instance |  |
| `kf_inv_proper` | Instance |  |
| `fp_coeff` | Fixpoint | Fixpoint fp_coeff |
| `fp_eq` | Definition | Definition fp_eq |
| `fp_eq_refl` | Lemma | Lemma fp_eq_refl |
| `fp_eq_sym` | Lemma | Lemma fp_eq_sym |
| `fp_eq_trans` | Lemma | Lemma fp_eq_trans |
| `fp_sth` | Lemma | Lemma fp_sth |
| `fp_eq_equiv` | Instance |  |
| `fp_coeff_ge_len` | Lemma | Lemma fp_coeff_ge_len |
| `fp_trim` | Fixpoint | Fixpoint fp_trim |
| `fp_coeff_trim` | Lemma | Lemma fp_coeff_trim |
| `fp_trim_eq` | Lemma | Lemma fp_trim_eq |
| `fp_trim_last_nz` | Lemma | Lemma fp_trim_last_nz |
| `fp_len` | Definition | Definition fp_len |
| `fp_coeff_last_nz` | Lemma | Lemma fp_coeff_last_nz |
| `fp_len_le_iff` | Lemma | Lemma fp_len_le_iff |
| `fp_len_compat` | Lemma | Lemma fp_len_compat |
| `fp_len_zero_iff` | Lemma | Lemma fp_len_zero_iff |
| `fp_eq_dec` | Lemma | Lemma fp_eq_dec |
| `fp_add` | Fixpoint | Fixpoint fp_add |
| `fp_opp` | Fixpoint | Fixpoint fp_opp |
| `fp_sub` | Definition | Definition fp_sub |
| `fp_scale` | Fixpoint | Fixpoint fp_scale |
| `fp_mul` | Fixpoint | Fixpoint fp_mul |
| `fp_coeff_nil` | Lemma | Lemma fp_coeff_nil |
| `fp_coeff_add` | Lemma | Lemma fp_coeff_add |
| `fp_coeff_opp` | Lemma | Lemma fp_coeff_opp |
| `fp_coeff_scale` | Lemma | Lemma fp_coeff_scale |
| `fp_coeff_shift` | Lemma | Lemma fp_coeff_shift |
| `fp_add_compat` | Lemma | Lemma fp_add_compat |
| `fp_opp_compat` | Lemma | Lemma fp_opp_compat |
| `fp_scale_compat` | Lemma | Lemma fp_scale_compat |
| `fp_shift_compat` | Lemma | Lemma fp_shift_compat |
| `fp_mul_compat` | Lemma | Lemma fp_mul_compat |
| `fp_ext` | Lemma | Lemma fp_ext |
| `fp_add_proper` | Instance |  |
| `fp_mul_proper` | Instance |  |
| `fp_opp_proper` | Instance |  |
| `fp_sub_proper` | Instance |  |
| `fp_shift_proper` | Instance |  |
| `fp_scale_proper` | Instance |  |
| `fp_add_0_l` | Lemma | Lemma fp_add_0_l |
| `fp_add_comm` | Lemma | Lemma fp_add_comm |
| `fp_add_assoc` | Lemma | Lemma fp_add_assoc |
| `fp_opp_r` | Lemma | Lemma fp_opp_r |
| `fp_mul_1_l` | Lemma | Lemma fp_mul_1_l |
| `fp_mul_nil_r` | Lemma | Lemma fp_mul_nil_r |
| `fp_mul_shift_r` | Lemma | Lemma fp_mul_shift_r |
| `fp_distrib_r` | Lemma | Lemma fp_distrib_r |
| `fp_mul_comm` | Lemma | Lemma fp_mul_comm |
| `fp_scale_mul_l` | Lemma | Lemma fp_scale_mul_l |
| `fp_mul_assoc` | Lemma | Lemma fp_mul_assoc |
| `fp_rth` | Lemma | Lemma fp_rth |
| `fp_monom` | Fixpoint | Fixpoint fp_monom |
| `fp_coeff_monom` | Lemma | Lemma fp_coeff_monom |
| `fp_coeff_mul_monom` | Lemma | Lemma fp_coeff_mul_monom |
| `fp_len_add_le` | Lemma | Lemma fp_len_add_le |
| `fp_len_opp` | Lemma | Lemma fp_len_opp |
| `fp_mul_coeff_top` | Lemma | Lemma fp_mul_coeff_top |
| `fp_len_mul_nonzero` | Lemma | Lemma fp_len_mul_nonzero |
| `fp_div_step` | Definition | Definition fp_div_step |
| `fp_divmod_fuel` | Fixpoint | Fixpoint fp_divmod_fuel |
| `fp_divmod` | Definition | Definition fp_divmod |
| `fp_rem` | Definition | Definition fp_rem |
| `fp_div_step_shrinks` | Lemma | Lemma fp_div_step_shrinks |
| `fp_divmod_fuel_spec` | Lemma | Lemma fp_divmod_fuel_spec |
| `fp_divmod_spec` | Theorem | ★ деление с остатком в F[x] над произвольным разрешимым полем F |
| `fp_egcd_fuel` | Fixpoint | Fixpoint fp_egcd_fuel |
| `fp_egcd` | Definition | Definition fp_egcd |
| `fp_divides` | Definition | Definition fp_divides |
| `fp_egcd_fuel_spec` | Lemma | Lemma fp_egcd_fuel_spec |
| `fp_egcd_spec` | Theorem | ★ расширенный алгоритм Евклида — соотношение Безу в F[x] |
| `fp_irreducible` | Definition | Definition fp_irreducible |
| `kron_eq` | Definition | Definition kron_eq |
| `kron_eq_refl` | Lemma | Lemma kron_eq_refl |
| `kron_eq_sym` | Lemma | Lemma kron_eq_sym |
| `kron_eq_trans` | Lemma | Lemma kron_eq_trans |
| `kron_add_compat` | Lemma | Lemma kron_add_compat |
| `kron_opp_compat` | Lemma | Lemma kron_opp_compat |
| `kron_mul_compat` | Lemma | Lemma kron_mul_compat |
| `fp_eq_implies_kron` | Lemma | Lemma fp_eq_implies_kron |
| `KronGroup` | Definition | Definition KronGroup |
| `KronRing` | Definition | фактор-кольцо F[x]/(p(x)) с каноническим умножением по модулю p(x) |
| `kron_zero_iff_rem_zero` | Lemma | Lemma kron_zero_iff_rem_zero |
| `kron_eq_dec` | Lemma | разрешимость равенства в F[x]/(p(x)) через нормализацию остатков |
| `kron_rem_equiv` | Lemma | Lemma kron_rem_equiv |
| `kron_p_pos` | Lemma | Lemma kron_p_pos |
| `kron_inv` | Definition | Definition kron_inv |
| `fp_len_1_is_const` | Lemma | Lemma fp_len_1_is_const |
| `kron_inv_r_raw` | Lemma | Lemma kron_inv_r_raw |
| `kron_inv_compat` | Lemma | Lemma kron_inv_compat |
| `KronExt` | Definition | ★ универсальное поле Кронекера F[x]/(p(x)) для неприводимого p(x) |
| `kron_nontrivial` | Lemma | Lemma kron_nontrivial |
| `kron_field_iff_irreducible` | Theorem | ★★ F[x]/(p(x)) является полем тогда и только тогда, когда многочлен p неприводим |
| `fp_eval_ext` | Fixpoint | Fixpoint fp_eval_ext |
| `kron_of` | Definition | Definition kron_of |
| `kron_root` | Definition | Definition kron_root |
| `fp_eval_kron_id` | Lemma | Lemma fp_eval_kron_id |
| `kron_adjoins_root` | Theorem | ★★ класс переменной x = [0;1] является точным корнем p(x) = 0 в F[x]/(p(x)) |
| `fp_eq_global` | Instance |  |
| `fp_add_global` | Instance |  |
| `fp_mul_global` | Instance |  |
| `fp_opp_global` | Instance |  |
| `fp_scale_global` | Instance |  |
| `is_field_hom` | Definition | Definition is_field_hom |
| `field_hom_opp` | Lemma | Lemma field_hom_opp |
| `field_hom_comp` | Lemma | Lemma field_hom_comp |
| `lin_comb` | Fixpoint | Fixpoint lin_comb |
| `in_span` | Definition | Definition in_span |
| `spans` | Definition | Definition spans |
| `lin_indep` | Definition | Definition lin_indep |
| `is_basis` | Definition | Definition is_basis |
| `la_f_equiv` | Instance |  |
| `la_f_add` | Instance |  |
| `la_f_mul` | Instance |  |
| `la_f_opp` | Instance |  |
| `la_e_equiv` | Instance |  |
| `la_e_add` | Instance |  |
| `la_e_mul` | Instance |  |
| `la_e_opp` | Instance |  |
| `iota_wd` | Lemma | Lemma iota_wd |
| `lin_comb_zero_cs` | Lemma | Lemma lin_comb_zero_cs |
| `lin_comb_add` | Lemma | Lemma lin_comb_add |
| `lin_comb_scale` | Lemma | Lemma lin_comb_scale |
| `in_span_zero` | Lemma | Lemma in_span_zero |
| `in_span_add` | Lemma | Lemma in_span_add |
| `in_span_scale` | Lemma | Lemma in_span_scale |
| `in_span_wd` | Lemma | Lemma in_span_wd |
| `in_span_elem` | Lemma | Lemma in_span_elem |
| `in_span_trans` | Lemma | Lemma in_span_trans |
| `remove_nth` | Fixpoint | Fixpoint remove_nth |
| `length_remove_nth` | Lemma | Lemma length_remove_nth |
| `pivot_exchange` | Lemma | Lemma pivot_exchange |
| `proj_list` | Fixpoint | Fixpoint proj_list |
| `extract_proj_witness` | Lemma | Lemma extract_proj_witness |
| `proj_list_lin_comb` | Lemma | Lemma proj_list_lin_comb |
| `steinitz_bound` | Theorem | ★ лемма обмена Штейница: мощность линейно независимого набора не превосходит мощности порождающего |
| `dimension_invariant` | Theorem | ★★ инвариантность длины базиса конечномерного расширения над разрешимым полем |
| `prod_basis` | Definition | Definition prod_basis |
| `prod_basis_cons` | Lemma | Lemma prod_basis_cons |
| `length_prod_basis` | Lemma | Lemma length_prod_basis |
| `comp_hom` | Definition | Definition comp_hom |
| `tl_f_eq` | Instance |  |
| `tl_l_eq` | Instance |  |
| `tl_l_add` | Instance |  |
| `tl_l_mul` | Instance |  |
| `tl_l_opp` | Instance |  |
| `tl_m_eq` | Instance |  |
| `tl_m_add` | Instance |  |
| `tl_m_mul` | Instance |  |
| `tl_m_opp` | Instance |  |
| `kappa_wd` | Lemma | Lemma kappa_wd |
| `lin_comb_app` | Lemma | Lemma lin_comb_app |
| `lin_comb_block` | Lemma | Lemma lin_comb_block |
| `tower_product_basis` | Theorem | ★ произведение базисов образует базис составного расширения M/F |
| `general_tower_law` | Theorem | ★★ общий закон башни степеней [M:F] = [M:L] * [L:F] для произвольных полей |
| `kb_f_eq` | Instance |  |
| `kb_f_add` | Instance |  |
| `kb_f_mul` | Instance |  |
| `kb_f_opp` | Instance |  |
| `kron_of_is_field_hom` | Lemma | Lemma kron_of_is_field_hom |
| `kron_pows` | Fixpoint | Fixpoint kron_pows |
| `length_kron_pows` | Lemma | Lemma length_kron_pows |
| `lin_comb_map_shift` | Lemma | Lemma lin_comb_map_shift |
| `lin_comb_kron_pows` | Lemma | Lemma lin_comb_kron_pows |
| `kron_power_basis` | Theorem | ★ степенной базис {1, alpha, ..., alpha^(d-1)} длины deg p для F[x]/(p(x)) |
| `cs_f_eq` | Instance |  |
| `cs_f_add` | Instance |  |
| `cs_f_mul` | Instance |  |
| `cs_f_opp` | Instance |  |
| `vec_add` | Fixpoint | Fixpoint vec_add |
| `vec_scale` | Definition | Definition vec_scale |
| `vec_sub` | Definition | Definition vec_sub |
| `vec_comb` | Fixpoint | Fixpoint vec_comb |
| `vec_in_span` | Definition | Definition vec_in_span |
| `vec_comb_length` | Lemma | Lemma vec_comb_length |
| `vec_comb_cons_coord` | Lemma | Lemma vec_comb_cons_coord |
| `find_nonzero_head` | Lemma | Lemma find_nonzero_head |
| `vec_eq_refl_len` | Lemma | Lemma vec_eq_refl_len |
| `vec_eq_sym` | Lemma | Lemma vec_eq_sym |
| `vec_eq_trans` | Lemma | Lemma vec_eq_trans |
| `vec_comb_zero_cs` | Lemma | Lemma vec_comb_zero_cs |
| `vec_comb_elem` | Lemma | Lemma vec_comb_elem |
| `vec_add_comm_eq` | Lemma | Lemma vec_add_comm_eq |
| `vec_comb_add_cs` | Lemma | Lemma vec_comb_add_cs |
| `vec_comb_scale_cs` | Lemma | Lemma vec_comb_scale_cs |
| `vec_in_span_dec_prop` | Theorem | ★ конструктивный строковый алгоритм Гаусса проверки принадлежности линейной оболочке в F^m |
| `sd_f_eq` | Instance |  |
| `sd_f_add` | Instance |  |
| `sd_f_mul` | Instance |  |
| `sd_f_opp` | Instance |  |
| `sd_l_eq` | Instance |  |
| `sd_l_add` | Instance |  |
| `sd_l_mul` | Instance |  |
| `sd_l_opp` | Instance |  |
| `sd_m_eq` | Instance |  |
| `sd_m_add` | Instance |  |
| `sd_m_mul` | Instance |  |
| `sd_m_opp` | Instance |  |
| `sd_kappa_wd` | Lemma | Lemma sd_kappa_wd |
| `lin_comb_vec_add` | Lemma | Lemma lin_comb_vec_add |
| `lin_comb_vec_eq` | Lemma | Lemma lin_comb_vec_eq |
| `in_span_F_dec_prop` | Lemma | Lemma in_span_F_dec_prop |
| `in_span_L_iff_F` | Lemma | Lemma in_span_L_iff_F |
| `lin_indep_L_extend` | Lemma | Lemma lin_indep_L_extend |
| `subextension_degree_divides` | Theorem | ★★ делимость степени промежуточного подполя [L:F] \| [M:F] |
| `Q_field_nontrivial` | Lemma | Lemma Q_field_nontrivial |
| `qx_is_field_hom` | Lemma | Lemma qx_is_field_hom |
| `qxh_eq` | Instance |  |
| `qxh_add` | Instance |  |
| `qxh_mul` | Instance |  |
| `qxh_opp` | Instance |  |
| `qx_std_basis` | Lemma | Lemma qx_std_basis |
| `quad_tower_has_pow2_basis` | Theorem | ★ базис размера 2^h на каждом h-м этаже квадратичной башни QuadTower |
| `lead_nz_fp_len_Q` | Lemma | Lemma lead_nz_fp_len_Q |
| `irreducible_Q_to_fp` | Lemma | Lemma irreducible_Q_to_fp |
| `eh_eq` | Instance |  |
| `eh_add` | Instance |  |
| `eh_mul` | Instance |  |
| `eh_opp` | Instance |  |
| `eh_iota_wd` | Lemma | Lemma eh_iota_wd |
| `fp_eval_ext_add` | Lemma | Lemma fp_eval_ext_add |
| `fp_eval_ext_opp` | Lemma | Lemma fp_eval_ext_opp |
| `fp_eval_ext_scale` | Lemma | Lemma fp_eval_ext_scale |
| `fp_eval_ext_mul` | Lemma | Lemma fp_eval_ext_mul |
| `fp_eval_ext_wd` | Lemma | Lemma fp_eval_ext_wd |
| `root_induces_kron_hom` | Lemma | Lemma root_induces_kron_hom |
| `quad_tower_nontrivial` | Lemma | Lemma quad_tower_nontrivial |
| `quad_tower_irreducible_root_deg_divides_pow2` | Theorem | ★★ корень неприводимого многочлена f на h-м этаже QuadTower вынуждает deg f \| 2^h |
| `odd_factor_not_div_pow2` | Lemma | Lemma odd_factor_not_div_pow2 |
| `odd_degree_irreducible_no_root_in_quad_tower` | Theorem | ★★ ни один неприводимый многочлен с нечётным простым делителем степени не имеет корня в QuadTower |
| `eoq_q_eq` | Instance |  |
| `eoq_q_add` | Instance |  |
| `eoq_q_mul` | Instance |  |
| `eoq_q_opp` | Instance |  |
| `zp_coeff` | Fixpoint | Fixpoint zp_coeff |
| `zp_add` | Fixpoint | Fixpoint zp_add |
| `zp_scale` | Definition | Definition zp_scale |
| `zp_mul` | Fixpoint | Fixpoint zp_mul |
| `zp_to_Q` | Definition | Definition zp_to_Q |
| `zp_coeff_add` | Lemma | Lemma zp_coeff_add |
| `zp_coeff_scale` | Lemma | Lemma zp_coeff_scale |
| `zp_mul_nil_r` | Lemma | Lemma zp_mul_nil_r |
| `zp_mul_shift_r` | Lemma | Lemma zp_mul_shift_r |
| `zp_mul_comm_coeff` | Lemma | Lemma zp_mul_comm_coeff |
| `gauss_zp_mul_not_div` | Lemma | лемма Гаусса о первом неделимом на p коэффициенте произведения целочисленных многочленов |
| `first_nondiv` | Fixpoint | Fixpoint first_nondiv |
| `Z_rem_0_iff_div` | Lemma | Lemma Z_rem_0_iff_div |
| `first_nondiv_spec` | Lemma | Lemma first_nondiv_spec |
| `clear_den` | Fixpoint | Fixpoint clear_den |
| `zp_coeff_to_Q` | Lemma | Lemma zp_coeff_to_Q |
| `zp_to_Q_mul` | Lemma | Lemma zp_to_Q_mul |
| `clear_den_spec` | Lemma | Lemma clear_den_spec |
| `zp_gcd` | Fixpoint | Fixpoint zp_gcd |
| `zp_gcd_nonneg` | Lemma | Lemma zp_gcd_nonneg |
| `zp_gcd_div_coeff` | Lemma | Lemma zp_gcd_div_coeff |
| `zp_gcd_greatest` | Lemma | Lemma zp_gcd_greatest |
| `zp_prim_part` | Definition | Definition zp_prim_part |
| `zp_prim_part_spec` | Lemma | ★ выделение примитивной части многочлена в Z[x] и неделимость всех коэффициентов на простое p |
| `eisenstein_irreducible_Q` | Theorem | ★★ общий критерий неприводимости Эйзенштейна над Q[x] для произвольной степени d >= 1 |
| `prime_3` | Lemma | Lemma prime_3 |
| `quintic_poly_Z` | Definition | Definition quintic_poly_Z |
| `quintic_poly_Q` | Definition | Definition quintic_poly_Q |
| `quintic_poly_Q_explicit` | Lemma | Lemma quintic_poly_Q_explicit |
| `quintic_poly_Q_degree` | Lemma | Lemma quintic_poly_Q_degree |
| `quintic_x5m6x3_irreducible_Q` | Theorem | ★★ неприводимость квинтики x^5 - 6x + 3 над Q по критерию Эйзенштейна при p = 3 |
| `QuinticField` | Definition | ★ конструктивное поле Кронекера степени 5: Q[x]/(x^5 - 6x + 3) |
| `quintic_adjoined_root` | Definition | Definition quintic_adjoined_root |
| `quintic_field_degree_5_and_root` | Theorem | ★ базис длины 5 и точный присоединённый корень для QuinticField |
| `quintic_x5m6x3_no_root_in_quad_tower` | Theorem | ★ неконструктивность корней x^5 - 6x + 3 в любой квадратичной башне QuadTower |
| `q5_eval` | Definition | Definition q5_eval |
| `q5_eval_proper` | Instance |  |
| `q5_eval_eq_poly` | Lemma | Lemma q5_eval_eq_poly |
| `q5_slope4` | Definition | Definition q5_slope4 |
| `q5_diff_factor` | Lemma | Lemma q5_diff_factor |
| `q5_slope4_sym_opp` | Lemma | Lemma q5_slope4_sym_opp |
| `Qmul_nonneg_le` | Lemma | Lemma Qmul_nonneg_le |
| `q5_slope4_ge_one_pos` | Lemma | Lemma q5_slope4_ge_one_pos |
| `q5_slope4_ge_one_neg` | Lemma | Lemma q5_slope4_ge_one_neg |
| `q5_slope4_le_neg_one_unit` | Lemma | Lemma q5_slope4_le_neg_one_unit |
| `q5_inc_on_right` | Lemma | Lemma q5_inc_on_right |
| `q5_inc_on_left` | Lemma | Lemma q5_inc_on_left |
| `q5_dec_on_unit` | Lemma | Lemma q5_dec_on_unit |
| `q5_expansive_left` | Lemma | Lemma q5_expansive_left |
| `q5_expansive_unit` | Lemma | Lemma q5_expansive_unit |
| `q5_expansive_right` | Lemma | Lemma q5_expansive_right |
| `q5_lipschitz_box` | Lemma | Lemma q5_lipschitz_box |
| `q5_lipschitz_box3` | Lemma | Lemma q5_lipschitz_box3 |
| `q5_at_neg2` | Lemma | Lemma q5_at_neg2 |
| `q5_at_neg3_2` | Lemma | Lemma q5_at_neg3_2 |
| `q5_at_2_5` | Lemma | Lemma q5_at_2_5 |
| `q5_at_3_5` | Lemma | Lemma q5_at_3_5 |
| `q5_at_6_5` | Lemma | Lemma q5_at_6_5 |
| `q5_at_3_2` | Lemma | Lemma q5_at_3_2 |
| `in_box` | Definition | Definition in_box |
| `in_root_boxes` | Definition | Definition in_root_boxes |
| `pow5_le_11_10` | Lemma | Lemma pow5_le_11_10 |
| `q5_outside_boxes_ge_half` | Lemma | равномерный ненулевой барьер \|x^5 - 6x + 3\| >= 1/2 вне трёх изолирующих коробок |
| `in_root_boxes_dec` | Lemma | Lemma in_root_boxes_dec |
| `q_nonpos` | Definition | Definition q_nonpos |
| `q_nonpos_iff` | Lemma | Lemma q_nonpos_iff |
| `bisect_iv` | Fixpoint | Fixpoint bisect_iv |
| `qpow_half` | Fixpoint | Fixpoint qpow_half |
| `qpow_half_pos` | Lemma | Lemma qpow_half_pos |
| `qnat1` | Fixpoint | Fixpoint qnat1 |
| `qpow_half_small` | Lemma | Lemma qpow_half_small |
| `bisect_iv_inv` | Lemma | Lemma bisect_iv_inv |
| `bisect_iv_nested_step` | Lemma | Lemma bisect_iv_nested_step |
| `bisect_iv_nested` | Lemma | Lemma bisect_iv_nested |
| `bisect_seq` | Definition | Definition bisect_seq |
| `qdiv_lt_mul` | Lemma | Lemma qdiv_lt_mul |
| `bisect_seq_is_cauchy` | Lemma | свойство Коши конструктивной бисекции для любой функции со сменой знака |
| `bisect_seq_root_limit` | Lemma | сходимость остатка f(l_n) -> 0 на бисекционном процессе для липшицевых функций |
| `quintic_r1` | Definition | конструктивный вещественный корень Коши r1 в [-2, -3/2] |
| `q5_neg` | Definition | Definition q5_neg |
| `quintic_r2` | Definition | конструктивный вещественный корень Коши r2 в [2/5, 3/5] |
| `quintic_r3` | Definition | конструктивный вещественный корень Коши r3 в [6/5, 3/2] |
| `quintic_r1_in_box` | Lemma | Lemma quintic_r1_in_box |
| `quintic_r2_in_box` | Lemma | Lemma quintic_r2_in_box |
| `quintic_r3_in_box` | Lemma | Lemma quintic_r3_in_box |
| `is_quintic_real_root` | Definition | Definition is_quintic_real_root |
| `quintic_r1_is_root` | Lemma | Lemma quintic_r1_is_root |
| `quintic_r2_is_root` | Lemma | Lemma quintic_r2_is_root |
| `quintic_r3_is_root` | Lemma | Lemma quintic_r3_is_root |
| `quintic_r1_neq_r2` | Lemma | Lemma quintic_r1_neq_r2 |
| `quintic_r1_neq_r3` | Lemma | Lemma quintic_r1_neq_r3 |
| `quintic_r2_neq_r3` | Lemma | Lemma quintic_r2_neq_r3 |
| `is_quintic_real_root_from_bounded_equiv` | Lemma | Lemma is_quintic_real_root_from_bounded_equiv |
| `quintic_exact_three_real_roots` | Theorem | ★★ конструктивная теорема о ровно трёх вещественных корнях Коши для x^5 - 6x + 3 (двусторонний iff) |
| `quintic_no_four_distinct_real_roots` | Corollary | ★ следствие: у x^5 - 6x + 3 не может быть четырёх попарно различных вещественных корней Коши |
| `moved_pts` | Definition | Definition moved_pts |
| `moved_count` | Definition | Definition moved_count |
| `is_transposition` | Definition | Definition is_transposition |
| `is_5cycle` | Definition | Definition is_5cycle |
| `swap_ap` | Definition | Definition swap_ap |
| `swapP` | Definition | Definition swapP |
| `has_swap_witness_b` | Definition | Definition has_swap_witness_b |
| `is_transposition_eq_swap_b` | Lemma | Lemma is_transposition_eq_swap_b |
| `is_transposition_iff_swap` | Theorem | ★ семантическая характеризация всех 10 транспозиций S5 как парных обменов точек |
| `nodup_pt5` | Fixpoint | Fixpoint nodup_pt5 |
| `nodup_pt5_NoDup` | Lemma | Lemma nodup_pt5_NoDup |
| `orbit5_of_f0` | Definition | Definition orbit5_of_f0 |
| `single_5orbit_b` | Definition | Definition single_5orbit_b |
| `is_5cycle_eq_single_5orbit_b` | Lemma | Lemma is_5cycle_eq_single_5orbit_b |
| `is_5cycle_iff_single_orbit` | Theorem | ★ семантическая характеризация всех 24 пятициклов S5 через единую 5-элементную орбиту |
| `all_transpositions_S5` | Definition | Definition all_transpositions_S5 |
| `all_5cycles_S5` | Definition | Definition all_5cycles_S5 |
| `transpositions_count_10` | Theorem | ровно 10 попарно различных транспозиций в S5 |
| `five_cycles_count_24` | Theorem | ровно 24 попарно различных 5-цикла в S5 |
| `c_std` | Definition | Definition c_std |
| `conj_of_5cycle` | Definition | Definition conj_of_5cycle |
| `all_5cycles_conjugate_to_c_std` | Lemma | Lemma all_5cycles_conjugate_to_c_std |
| `conj_inv_preserves_transposition` | Lemma | Lemma conj_inv_preserves_transposition |
| `push_vis` | Definition | Definition push_vis |
| `expand_fr` | Fixpoint | Fixpoint expand_fr |
| `bfs_ct` | Fixpoint | Fixpoint bfs_ct |
| `c_std_generates_with_b` | Definition | Definition c_std_generates_with_b |
| `all_10_transpositions_with_c_std_generate_S5` | Lemma | Lemma all_10_transpositions_with_c_std_generate_S5 |
| `push_vis_forall` | Lemma | Lemma push_vis_forall |
| `c_std_and_transposition_generate_S5` | Lemma | Lemma c_std_and_transposition_generate_S5 |
| `every_5cycle_transposition_generates_S5` | Theorem | ★★ каждая из 24 * 10 = 240 пар (5-цикл, транспозиция) порождает всю группу S5 |
| `every_5cycle_transposition_subgroup_not_solvable` | Theorem | ★★ всякая подгруппа H <= S5, содержащая любой 5-цикл и любую транспозицию, неразрешима (~ SolvableFrom S5 H) |
| `quintic_x5m6x3_complete_closure` | Theorem | ★★ сводный флагман P1.3: полное 0-аксиомное замыкание алгебры, анализа и группы S5 для x^5 - 6x + 3 |

**Key lemmas (deep):**

- **`kron_field_iff_irreducible`** - Конструктивно строит над любым полем F с разрешимым равенством фактор-кольцо F[x]/(p(x)) и доказывает за 0 аксиом двусторонний критерий: оно является полем тогда и только тогда, когда многочлен p неприводим, присоединяя точный корень kron_adjoins_root со степенным базисом kron_power_basis. _(kronecker-functor, field-extension, bezout, irreducibility, 0-axioms)_
- **`general_tower_law`** - Через конструктивную лемму обмена Штейница и строковое исключение Гаусса закрывает пробелы Главы XI.1: доказывает инвариантность длины базиса dimension_invariant, общий закон башни [M:F]=[M:L]*[L:F], делимость subextension_degree_divides и общий не-2^k запрет odd_degree_irreducible_no_root_in_quad_tower. _(tower-law, steinitz-exchange, dimension-invariance, constructibility, 0-axioms)_
- **`eisenstein_irreducible_Q`** - Закрывает пробел Главы XI.2 для степеней d >= 4: через очистку знаменателей и примитивную часть Гаусса доказывает общий критерий неприводимости Эйзенштейна над Q[x] любой степени и выводит неприводимость квинтики x^5 - 6x + 3 при p = 3. _(eisenstein, gauss-lemma, irreducibility-over-Q, quintic, 0-axioms)_
- **`quintic_exact_three_real_roots`** - Над CauchyReal.v без единой аксиомы предъявляет три бисекционных корня Коши для x^5 - 6x + 3 в [-2,-3/2], [2/5,3/5], [6/5,3/2] и доказывает через барьер \|f(x)\| >= 1/2 вне коробок двустороннюю классификацию: всякий вещественный корень Коши эквивалентен одному из этих трёх. _(cauchy-reals, root-isolation, quintic, constructive-analysis, 0-axioms)_
- **`every_5cycle_transposition_subgroup_not_solvable`** - Семантически верифицирует все 10 транспозиций и 24 пятицикла в S5 и через явное сопряжение + фронтальный BFS доказывает, что каждая из 240 пар порождает всю S5, откуда ни одна подгруппа H <= S5, содержащая любой 5-цикл и любую транспозицию, не разрешима. _(galois-theory, S5, abel-ruffini, unsolvable-quintic, 0-axioms)_

**Uniqueness - score 4 (synthesis+observation).** Единое 0-аксиомное замыкание общего функтора Кронекера F[x]/(p(x)), инвариантности размерности и закона башни, критерия Эйзенштейна над Q[x], конструктивной классификации ровно 3 корней Коши и универсальной неразрешимости всех 240 пар (5-цикл, транспозиция) в S5 для x^5 - 6x + 3.
> _Caveat:_ Два абстрактных моста классической теории Галуа (отождествление комплексного сопряжения на поле разложения с транспозицией в Aut(Split(f)/Q) и общий критерий башен произвольных радикалов m-й степени) честно оставлены в статусе классического чтения. [Сверка 04.12.2026: оценка Carbon 5 снижена до 4: теоремы классические (Кронекер, закон башни, Эйзенштейн); мост «группа Галуа многочлена есть S5» и «радикалы равносильны разрешимости» не формализован.] [Сверка с литературой 04.12.2026, список 27: Л7 — исход Б (найдена близкая машинная запись, отличие названо в списке).]

---

## #1930 - `src/algebra/SturmClosureAlgebraic.v` - score 5 (synthesis+observation)

**Limit-free algebraic root processes of arbitrary degree, Heine-Borel-free Euclidean Sturm root isolation, resultant algebraic real subfield, Kronecker factorizer, and Zorn-free process algebraic closure Q-bar**

- **Topic.** Divided differences, squarefree reduction, Sturm chains, bivariate resultants, Kronecker factorization, Kronecker-Trager number-field splitting, and computable algebraic closure tower over Q
- **Role.** flagship-synthesis
- **Counts.** Qed 429 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, QArith.Qreduction, Lia, ZArith, Znumtheory, List, Bool, PeanoNat, Logic.Eqdep_dec, Lqa, Setoid, Morphisms, Ring, Ring_theory; ToS: stdlib.GroupTheory; ToS: stdlib.RingField; ToS: CauchyReal; ToS: algebra.FieldExtension; ToS: algebra.QuadraticExtension; ToS: algebra.IrreducibilityQ; ToS: algebra.QuadraticTower; ToS: algebra.KroneckerTowerQuintic; ToS: algebra.AlgebraicClosureProcess; ToS: Countability_Q; ToS: process.ProcessCore
- **E/R/R.** _Elements:_ многочлены в Q[x] и Q[x, y], знаковые евклидовы цепи Штурма, рациональные изолирующие отрезки [a, b], процессы Коши R : nat -> Q, простые числовые поля Q[x]/(M(x)) и канонические Qred-нормализованные элементы ступеней Qbar_field n. _Roles:_ разделённая разность Delta_P(x, y) как точный свидетель наклона; бесквадратное ядро sf(P) = P/gcd(P, P') как порождающий радикала; разность знакоперемен V(a) - V(b) как счётчик корней; двумерный аннулятор c(G(x, y)) как результант; башня Qbar_tower : ACP.AlgTower как процессное алгебраическое замыкание Q. _Rules:_ P(x) - P(y) = (x - y)*Delta_P(x, y), P \| sf(P)^m и автоматическая фундаментальность \|P(R_n)\| -> 0 => is_Cauchy R на отделённом от нулей P' отрезке; евклидова изоляция Штурма ровно V(a) - V(b) корней с шагом Безу–Липшица delta > 0 без Гейне–Бореля; замкнутость подполя вещественных алгебраических процессов с безмарковским отделителем; полная факторизация Кронекера в Q[x], разложение Кронекера–Трагера над Q[x]/(M(x)) и полное расщепление каждого непостоянного многочлена над Q и над каждой конечной ступенью Qbar_field m. _P4:_ алгебраические числа и алгебраическое замыкание Q-bar не требуют ни дедекиндовых сечений, ни леммы Цорна / аксиомы выбора: каждый вещественный корень есть класс эквивалентности рациональных процессов под конечным полиномиальным правилом, а Q-bar есть открытая вычислимая башня конечномерных полей Qbar_field n с каноническим лейбницевским равенством, где каждый элемент и каждое разложение локализованы на конечной ступени.
- **Classical counterpart.** Sturm's root-counting theorem (1829), univariate Hilbert Nullstellensatz (radical generation by squarefree core), Sylvester resultant arithmetic of algebraic numbers, Kronecker's polynomial factorization over Q[x] (1882), Kronecker-Trager primitive element splitting, and Steinitz's algebraic closure of Q (1910). Classical ZFC treatments prove root convergence via Dedekind completeness, Sturm's theorem via Heine-Borel compactness + LEM, algebraic subfield closure via embedding into C, real algebraic invertibility via Markov's principle or LEM, and the existence of Q-bar via Zorn's Lemma (Axiom of Choice) on maximal ideals; HERE all four layers hold constructively in 0 axioms over Q.
- **Tags.** sturm-theorem, divided-differences, squarefree, resultant, algebraic-numbers, kronecker-factorization, primitive-element, algebraic-closure, zorn-free, 0-axioms
- **Notes.** Карточка Carbon (сдача 04.12.2026), принята при сверке 04.12.2026: файл собран вне дерева, все объявления Closed under the global context (Print Assumptions). Оценка в карточке Carbon: 5 structural-theorem+synthesis.

**Lemmas (844):**

| name | kind | role |
|---|---|---|
| `qp_coeff` | Definition |  |
| `qp_eq` | Definition |  |
| `qp_trim` | Definition |  |
| `qp_deg` | Definition |  |
| `qp_add` | Definition |  |
| `qp_opp` | Definition |  |
| `qp_sub` | Definition |  |
| `qp_scale` | Definition |  |
| `qp_mul` | Definition |  |
| `qp_div` | Definition |  |
| `qp_gcd` | Definition |  |
| `qp_qred` | Definition |  |
| `qeq_equiv_inst` | Instance |  |
| `qplus_proper_inst` | Instance |  |
| `qmult_proper_inst` | Instance |  |
| `qopp_proper_inst` | Instance |  |
| `qminus_proper_inst` | Instance |  |
| `qf_eq_equiv` | Instance |  |
| `qf_add_proper` | Instance |  |
| `qf_mul_proper` | Instance |  |
| `qf_opp_proper` | Instance |  |
| `qp_eq_equiv` | Instance |  |
| `qp_add_proper` | Instance |  |
| `qp_mul_proper` | Instance |  |
| `qp_opp_proper` | Instance |  |
| `qp_sub_proper` | Instance |  |
| `qp_scale_proper` | Instance |  |
| `qp_cons_proper` | Instance |  |
| `qp_coeff_proper` | Instance |  |
| `qfp_eq_equiv` | Instance |  |
| `qfp_add_proper` | Instance |  |
| `qfp_mul_proper` | Instance |  |
| `qfp_opp_proper` | Instance |  |
| `qfp_sub_proper` | Instance |  |
| `qp_sth` | Lemma |  |
| `qp_ext` | Lemma |  |
| `qp_rth` | Lemma |  |
| `sca_qabs_wd` | Lemma |  |
| `qp_qred_eq` | Lemma |  |
| `qp_len_qred` | Lemma |  |
| `qp_eval` | Fixpoint |  |
| `qp_eval_wd_x` | Lemma |  |
| `qp_eval_nil_zero` | Lemma |  |
| `qp_eval_compat` | Lemma |  |
| `qp_eval_proper` | Instance |  |
| `qp_eval_add` | Lemma |  |
| `qp_eval_opp` | Lemma |  |
| `qp_eval_sub` | Lemma |  |
| `qp_eval_scale` | Lemma |  |
| `qp_eval_mul` | Lemma |  |
| `qp_eval_ext_Q` | Lemma |  |
| `qp_deriv` | Fixpoint |  |
| `qp_div_diff` | Fixpoint |  |
| `qp_eval_diff_factor` | Theorem |  |
| `qp_div_diff_diag` | Theorem |  |
| `qp_div_diff_sym` | Lemma |  |
| `qp_div_diff_zero_poly` | Lemma |  |
| `qp_div_diff_compat` | Lemma |  |
| `qp_div_diff_proper` | Instance |  |
| `qp_coeff_deriv` | Lemma |  |
| `qp_deriv_proper` | Instance |  |
| `qp_deriv_add` | Lemma |  |
| `qp_deriv_scale` | Lemma |  |
| `qp_scale_eq_mul_const` | Lemma |  |
| `qp_mul_const_const` | Lemma |  |
| `qp_deriv_mul` | Lemma |  |
| `qp_len_deriv` | Lemma |  |
| `qp_box_bound` | Fixpoint |  |
| `qp_box_bound_nonneg` | Lemma |  |
| `qp_eval_le_box_bound` | Lemma |  |
| `qp_div_diff_bound` | Fixpoint |  |
| `qp_div_diff_bound_nonneg` | Lemma |  |
| `qp_div_diff_le_bound` | Lemma |  |
| `qp_lip_const` | Definition |  |
| `qp_lip_const_pos` | Lemma |  |
| `qp_eval_lipschitz` | Lemma |  |
| `qp_slope_lip` | Fixpoint |  |
| `qp_slope_lip_nonneg` | Lemma |  |
| `qp_div_diff_lipschitz` | Lemma |  |
| `qp_div_diff_near_deriv` | Lemma |  |
| `box_radius` | Definition |  |
| `box_radius_pos` | Lemma |  |
| `in_interval_abs_le_radius` | Lemma |  |
| `gives_alg_root` | Definition |  |
| `sep_slope` | Definition |  |
| `sep_slope_from_deriv_at_left` | Lemma |  |
| `sep_slope_stability` | Lemma |  |
| `alg_root_auto_Cauchy` | Theorem |  |
| `alg_root_unique_class` | Theorem |  |
| `alg_bisect` | Definition |  |
| `alg_bisect_gives_root` | Theorem |  |
| `qp_is_squarefree` | Definition |  |
| `qp_squarefree` | Definition |  |
| `qp_squarefree_bezout` | Lemma |  |
| `irreducible_is_squarefree` | Lemma |  |
| `squarefree_root_deriv_separated` | Theorem |  |
| `qp_mul_cancel_r` | Lemma |  |
| `qp_coprime_bezout` | Lemma |  |
| `qp_bezout_coprime` | Lemma |  |
| `qp_gauss` | Lemma |  |
| `qp_div_exact_of_divides` | Lemma |  |
| `qp_divides_len_le` | Lemma |  |
| `qp_pow` | Fixpoint |  |
| `qp_pow_proper` | Instance |  |
| `qp_deriv_pow` | Lemma |  |
| `exists_squarefree_divisor` | Lemma |  |
| `extract_coprime_power` | Lemma |  |
| `qp_squarefree_is_squarefree` | Theorem |  |
| `qp_pow_divides_compat` | Lemma |  |
| `qp_pow_add` | Lemma |  |
| `qp_sfg_divides_sfp` | Lemma |  |
| `qp_divides_pow_squarefree` | Theorem |  |
| `qpow` | Fixpoint |  |
| `qp_eval_pow` | Lemma |  |
| `qabs_qpow` | Lemma |  |
| `qpow_pos` | Lemma |  |
| `qpow_nonneg` | Lemma |  |
| `qpow_mono_le` | Lemma |  |
| `qpow_reflect_lt` | Lemma |  |
| `gives_alg_root_iff_squarefree` | Theorem |  |
| `q_sgn` | Definition |  |
| `q_sgn_zero_iff` | Lemma |  |
| `q_sgn_neg_iff` | Lemma |  |
| `q_sgn_pos_iff` | Lemma |  |
| `q_sgn_pm1_of_nz` | Lemma |  |
| `q_sgn_wd` | Lemma |  |
| `q_sgn_same_of_near` | Lemma |  |
| `filter_nz_sgn` | Fixpoint |  |
| `count_sign_changes` | Fixpoint |  |
| `sign_variations` | Definition |  |
| `sturm_eval_list` | Definition |  |
| `sturm_var_chain` | Definition |  |
| `filter_nz_sgn_all_pm1` | Lemma |  |
| `count_sign_changes_cons2` | Lemma |  |
| `parity_sign_changes` | Lemma |  |
| `triple_opposite_var` | Lemma |  |
| `is_firm_poly` | Definition |  |
| `well_separated_chain` | Inductive |  |
| `wsc_head_firm` | Lemma |  |
| `firm_head_filter_cons` | Lemma |  |
| `firm_chain_var_eq` | Theorem |  |
| `sturm_tail` | Fixpoint |  |
| `sturm_chain_sf` | Definition |  |
| `sturm_chain` | Definition |  |
| `sturm_var` | Definition |  |
| `sturm_root_count` | Definition |  |
| `adj_coprime` | Inductive |  |
| `sturm_triples` | Inductive |  |
| `sturm_tail_invariants` | Lemma |  |
| `sturm_chain_sf_invariants` | Lemma |  |
| `q_min` | Definition |  |
| `q_max` | Definition |  |
| `q_min_le_l` | Lemma |  |
| `q_min_le_r` | Lemma |  |
| `q_min_pos` | Lemma |  |
| `q_max_ge_l` | Lemma |  |
| `q_max_ge_r` | Lemma |  |
| `qdiv_exact` | Lemma |  |
| `qabs_pos_of_nz` | Lemma |  |
| `pair_bezout_eta` | Definition |  |
| `pair_bezout_eta_spec` | Lemma |  |
| `chain_pair_eta` | Fixpoint |  |
| `chain_eta_min` | Definition |  |
| `chain_quot_max` | Fixpoint |  |
| `chain_lip_max` | Fixpoint |  |
| `adj_in` | Inductive |  |
| `triple_in` | Inductive |  |
| `chain_pair_eta_spec` | Lemma |  |
| `chain_quot_max_spec` | Lemma |  |
| `chain_lip_max_spec` | Lemma |  |
| `sturm_step_delta` | Definition |  |
| `sturm_suffix_well_separated` | Lemma |  |
| `last_nonempty_irrel` | Lemma |  |
| `sturm_params_spec` | Lemma |  |
| `sturm_step_delta_pos` | Lemma |  |
| `sturm_non_double_zero` | Lemma |  |
| `sturm_local_dichotomy` | Theorem |  |
| `q_ceil_nat` | Definition |  |
| `q_ceil_nat_gt` | Lemma |  |
| `sturm_partition_aux` | Fixpoint |  |
| `sturm_partition` | Definition |  |
| `sturm_roots_from_boxes` | Fixpoint |  |
| `sturm_isolate_roots` | Definition |  |
| `proc_strictly_lt` | Definition |  |
| `strictly_ordered_procs` | Inductive |  |
| `valid_sturm_mesh` | Inductive |  |
| `sturm_partition_aux_valid` | Lemma |  |
| `sturm_partition_valid` | Lemma |  |
| `gives_alg_root_widen` | Lemma |  |
| `proc_equiv_sym` | Lemma |  |
| `proc_equiv_trans` | Lemma |  |
| `cauchy_root_split_at_nonroot` | Lemma |  |
| `sturm_mesh_master` | Lemma |  |
| `sturm_theorem_complete` | Theorem |  |
| `sturm_count_sqrt2_all` | Example |  |
| `sturm_count_sqrt2_pos` | Example |  |
| `sturm_count_golden` | Example |  |
| `sturm_count_cbrt2` | Example |  |
| `sturm_count_casus_irreducibilis` | Example |  |
| `sturm_count_quintic_x5m6x3` | Example |  |
| `sturm_count_x2_plus_1` | Example |  |
| `sturm_count_multiple_x2m2_sq` | Example |  |
| `qv_nth` | Definition |  |
| `qv_lin_comb` | Fixpoint |  |
| `qv_dot` | Fixpoint |  |
| `qv_elim_vec` | Definition |  |
| `qv_nth_map_seq` | Lemma |  |
| `qv_elim_vec_nth` | Lemma |  |
| `sca_firstn_len_exact` | Lemma |  |
| `sca_firstn_len_le` | Lemma |  |
| `sca_firstn_app_rem` | Lemma |  |
| `sca_skipn_len` | Lemma |  |
| `qv_lin_comb_app_prefix` | Lemma |  |
| `qv_lin_comb_app_exact` | Lemma |  |
| `qv_lin_comb_all_zero` | Lemma |  |
| `extract_pivot` | Fixpoint |  |
| `extract_pivot_spec` | Lemma |  |
| `min_dep_poly` | Fixpoint |  |
| `last_app_nonempty` | Lemma |  |
| `qv_elim_lin_comb` | Lemma |  |
| `min_dep_poly_spec` | Theorem |  |
| `min_dep_poly_nonconst` | Corollary |  |
| `bp_eval` | Fixpoint |  |
| `bp_add` | Fixpoint |  |
| `bp_opp` | Definition |  |
| `bp_sub` | Definition |  |
| `bp_scale_x` | Definition |  |
| `bp_mul` | Fixpoint |  |
| `bp_pow` | Fixpoint |  |
| `bp_of_y` | Definition |  |
| `bp_eval_add` | Lemma |  |
| `bp_eval_opp` | Lemma |  |
| `bp_eval_sub` | Lemma |  |
| `bp_eval_scale_x` | Lemma |  |
| `bp_eval_mul` | Lemma |  |
| `bp_eval_pow` | Lemma |  |
| `bp_eval_of_y` | Lemma |  |
| `bp_divmod_y` | Fixpoint |  |
| `qp_eval_firstn_len` | Lemma |  |
| `bp_eval_drop_last_zero` | Lemma |  |
| `bp_nth_add` | Lemma |  |
| `bp_nth_opp` | Lemma |  |
| `bp_nth_scale_of_y` | Lemma |  |
| `bp_length_add` | Lemma |  |
| `bp_divmod_y_spec` | Lemma |  |
| `biv_divmod` | Definition |  |
| `biv_red` | Definition |  |
| `biv_flatten` | Definition |  |
| `biv_divmod_spec` | Lemma |  |
| `nth_concat_blocks` | Lemma |  |
| `biv_flatten_nth` | Lemma |  |
| `horner_sum_idx` | Fixpoint |  |
| `horner_sum_zero` | Lemma |  |
| `qp_eval_as_horner` | Lemma |  |
| `bp_eval_as_horner` | Lemma |  |
| `bp_lin_comb_eval` | Fixpoint |  |
| `bp_lin_comb_reduced_zero` | Lemma |  |
| `bp_lin_comb_poly` | Fixpoint |  |
| `bp_eval_lin_comb_poly` | Lemma |  |
| `biv_annihilator_cert` | Definition |  |
| `biv_annihilator` | Definition |  |
| `biv_red_one_entry00` | Lemma |  |
| `qp_eval_lin_comb_pows` | Lemma |  |
| `biv_annihilator_spec` | Theorem |  |
| `bp_x_plus_y` | Definition |  |
| `bp_x_minus_y` | Definition |  |
| `bp_x_mul_y` | Definition |  |
| `bp_eval_x_plus_y` | Lemma |  |
| `bp_eval_x_minus_y` | Lemma |  |
| `bp_eval_x_mul_y` | Lemma |  |
| `biv_annihilator_sqrt2_plus_sqrt3` | Example |  |
| `biv_annihilator_sqrt2_mul_sqrt3` | Example |  |
| `proc_zero` | Definition |  |
| `proc_one` | Definition |  |
| `proc_of_Q` | Definition |  |
| `proc_add` | Definition |  |
| `proc_opp` | Definition |  |
| `proc_sub` | Definition |  |
| `proc_mul` | Definition |  |
| `proc_inv` | Definition |  |
| `proc_apart_zero` | Definition |  |
| `is_alg_real_proc` | Definition |  |
| `bp_box_bound` | Fixpoint |  |
| `bp_box_bound_nonneg` | Lemma |  |
| `bp_eval_le_box_bound` | Lemma |  |
| `biv_annihilator_gives_root` | Lemma |  |
| `proc_of_Q_is_alg` | Lemma |  |
| `proc_zero_is_alg` | Lemma |  |
| `proc_one_is_alg` | Lemma |  |
| `proc_add_is_Cauchy` | Lemma |  |
| `proc_opp_is_Cauchy` | Lemma |  |
| `proc_sub_is_Cauchy` | Lemma |  |
| `proc_mul_bounded_Cauchy` | Lemma |  |
| `gives_alg_root_ext_eq` | Lemma |  |
| `alg_real_proc_add` | Theorem |  |
| `alg_real_proc_sub` | Theorem |  |
| `alg_real_proc_opp` | Theorem |  |
| `alg_real_proc_mul` | Theorem |  |
| `alg_real_proc_zero_or_apart` | Theorem |  |
| `alg_real_proc_apart_iff_not_zero` | Corollary |  |
| `qp_strip_zero_roots` | Fixpoint |  |
| `qp_reciprocal_annihilator` | Definition |  |
| `qp_eval_app` | Lemma |  |
| `qpow_inv_cancel` | Lemma |  |
| `qp_eval_rev_reciprocal` | Lemma |  |
| `qp_strip_zero_roots_spec` | Lemma |  |
| `prefix_max_abs` | Fixpoint |  |
| `prefix_max_abs_ge` | Lemma |  |
| `prefix_max_abs_nonneg` | Lemma |  |
| `alg_real_proc_inv` | Theorem |  |
| `algebraic_real_subfield_closure` | Theorem |  |
| `smallest_div_from` | Fixpoint |  |
| `smallest_div_from_spec` | Lemma |  |
| `exists_prime_divisor_Z` | Lemma |  |
| `zp_eval` | Fixpoint |  |
| `zp_eval_to_Q` | Lemma |  |
| `zp_eval_add` | Lemma |  |
| `zp_eval_scale` | Lemma |  |
| `zp_eval_mul` | Lemma |  |
| `qp_to_prim_Z` | Definition |  |
| `qp_to_prim_Z_spec` | Lemma |  |
| `gauss_primitive_factorization` | Lemma |  |
| `z_divisors` | Definition |  |
| `z_divisors_complete` | Lemma |  |
| `z_tuples` | Fixpoint |  |
| `z_tuples_complete` | Lemma |  |
| `qp_interp_pts_fuel` | Fixpoint |  |
| `qp_interp_pts` | Definition |  |
| `qp_interp_pts_spec` | Lemma |  |
| `qp_len_linear` | Lemma |  |
| `qp_factor_root` | Lemma |  |
| `qp_zero_of_roots` | Lemma |  |
| `qp_eq_of_agree_nat` | Lemma |  |
| `qp_interp_nat` | Definition |  |
| `qp_interp_nat_recover` | Lemma |  |
| `qp_monic` | Definition |  |
| `qp_monic_spec` | Lemma |  |
| `qp_find_nat_root` | Fixpoint |  |
| `qp_find_nat_root_spec` | Lemma |  |
| `qp_search_candidates` | Fixpoint |  |
| `qp_search_candidates_spec` | Lemma |  |
| `qp_find_factor` | Definition |  |
| `qp_find_factor_spec` | Theorem |  |
| `qp_irreducible_dec` | Corollary |  |
| `qp_factor_fuel` | Fixpoint |  |
| `qp_factor` | Definition |  |
| `qp_prod_list` | Fixpoint |  |
| `qp_prod_list_app` | Lemma |  |
| `qp_factor_spec` | Theorem |  |
| `qp_factor_biquad_2_3` | Example |  |
| `qp_factor_sqrt2_plus_sqrt3_irr` | Example |  |
| `qp_factor_quintic_irr` | Example |  |
| `SimpleNF` | Record |  |
| `nf_field` | Definition |  |
| `nf_dim` | Definition |  |
| `nf_dim_pos` | Lemma |  |
| `nf_eq_dec` | Lemma |  |
| `nf_iota_Q` | Definition |  |
| `nf_iota_is_hom` | Lemma |  |
| `nf_nontrivial` | Lemma |  |
| `qp_x_irreducible` | Lemma |  |
| `qp_x_monic` | Lemma |  |
| `nf_Q` | Definition |  |
| `rsub` | Definition |  |
| `cr_sth` | Lemma |  |
| `cr_ext` | Lemma |  |
| `cr_add_comm` | Lemma |  |
| `cr_rth` | Lemma |  |
| `is_q_ring_hom` | Definition |  |
| `q_ring_hom_inj` | Lemma |  |
| `qp_eval_ring` | Fixpoint |  |
| `bp_eval_ring` | Fixpoint |  |
| `bp_eq` | Definition |  |
| `bp_comp_uni` | Fixpoint |  |
| `bp_of_x` | Definition |  |
| `bp_lift_y` | Definition |  |
| `bp_eval_of_x` | Lemma |  |
| `bp_eval_lift_y` | Lemma |  |
| `bp_eval_comp_uni` | Lemma |  |
| `qp_eq_of_eval_all_Q` | Lemma |  |
| `bp_eval_as_poly_y` | Lemma |  |
| `bp_eq_of_eval_all_Q` | Lemma |  |
| `qp_div_diff_biv` | Fixpoint |  |
| `bp_eval_div_diff_biv` | Lemma |  |
| `bp_diag_poly` | Fixpoint |  |
| `qp_eval_bp_diag` | Lemma |  |
| `bp_div_diff_diag_y` | Fixpoint |  |
| `bp_eval_div_diff_diag_y` | Lemma |  |
| `qp_second_div_diff_biv` | Definition |  |
| `qp_eval_second_div_diff` | Lemma |  |
| `rep_eq` | Instance |  |
| `rep_add` | Instance |  |
| `rep_mul` | Instance |  |
| `rep_opp` | Instance |  |
| `qp_eval_ring_wd` | Lemma |  |
| `qp_eval_ring_add` | Lemma |  |
| `qp_eval_ring_scale` | Lemma |  |
| `qp_eval_ring_mul` | Lemma |  |
| `bp_eval_ring_wd` | Lemma |  |
| `bp_eval_ring_add` | Lemma |  |
| `bp_eval_ring_scale_x` | Lemma |  |
| `bp_eval_ring_mul` | Lemma |  |
| `bp_eval_ring_of_x` | Lemma |  |
| `bp_eval_ring_lift_y` | Lemma |  |
| `bp_eval_ring_comp_uni` | Lemma |  |
| `biv_annihilator_ring_zero` | Theorem |  |
| `qp_div_diff_ring_factor` | Lemma |  |
| `qp_deriv_minus_div_diff_ring` | Lemma |  |
| `mcq_eq` | Instance |  |
| `mcq_add` | Instance |  |
| `mcq_mul` | Instance |  |
| `mcq_opp` | Instance |  |
| `rp_coeff` | Fixpoint |  |
| `rp_eq` | Definition |  |
| `rp_add` | Fixpoint |  |
| `rp_opp` | Fixpoint |  |
| `rp_sub` | Definition |  |
| `rp_scale` | Fixpoint |  |
| `rp_mul` | Fixpoint |  |
| `rp_coeff_nil` | Lemma |  |
| `rp_coeff_add` | Lemma |  |
| `rp_coeff_opp` | Lemma |  |
| `rp_coeff_scale` | Lemma |  |
| `rp_sth` | Lemma |  |
| `rp_add_compat` | Lemma |  |
| `rp_opp_compat` | Lemma |  |
| `rp_scale_compat` | Lemma |  |
| `rp_mul_compat` | Lemma |  |
| `rp_cons_compat` | Lemma |  |
| `rp_rth` | Lemma |  |
| `rp_ext` | Lemma |  |
| `rk_eq` | Definition |  |
| `rk_refl` | Lemma |  |
| `rk_sym` | Lemma |  |
| `rk_trans` | Lemma |  |
| `rk_add_compat` | Lemma |  |
| `rk_opp_compat` | Lemma |  |
| `rk_mul_compat` | Lemma |  |
| `rp_implies_rk` | Lemma |  |
| `rp_add_assoc_grp` | Lemma |  |
| `rp_add_0_l_grp` | Lemma |  |
| `rp_add_inv_l_grp` | Lemma |  |
| `rp_mul_assoc_grp` | Lemma |  |
| `rp_mul_comm_grp` | Lemma |  |
| `rp_mul_1_l_grp` | Lemma |  |
| `rp_distrib_l_grp` | Lemma |  |
| `KronGroup_comm` | Definition |  |
| `KronRing_comm` | Definition |  |
| `rp_shift_red` | Definition |  |
| `rp_monic_red` | Fixpoint |  |
| `rp_coeff_map_seq` | Lemma |  |
| `rp_shift_red_coeff` | Lemma |  |
| `rp_shift_red_compat` | Lemma |  |
| `rp_shift_red_proper` | Instance |  |
| `rp_shift_red_nil` | Lemma |  |
| `rp_shift_red_add` | Lemma |  |
| `rp_shift_red_scale` | Lemma |  |
| `rp_monic_red_compat` | Lemma |  |
| `rp_monic_red_proper` | Instance |  |
| `rp_monic_red_add` | Lemma |  |
| `rp_monic_red_scale` | Lemma |  |
| `rp_monic_red_short` | Lemma |  |
| `rp_monom_r` | Fixpoint |  |
| `rp_app_monic_decomp` | Lemma |  |
| `rp_monic_red_poly_zero` | Lemma |  |
| `rp_monic_red_mul_poly_zero` | Lemma |  |
| `monic_kron_nontrivial` | Theorem |  |
| `rk_of` | Definition |  |
| `rk_root` | Definition |  |
| `rp_eval_at` | Fixpoint |  |
| `rk_eval_poly_root` | Lemma |  |
| `rk_q_ring_hom` | Lemma |  |
| `fph_eq` | Instance |  |
| `fph_add` | Instance |  |
| `fph_mul` | Instance |  |
| `fph_opp` | Instance |  |
| `fph_inv` | Instance |  |
| `fph_peq` | Instance |  |
| `fph_padd` | Instance |  |
| `fph_pmul` | Instance |  |
| `fph_popp` | Instance |  |
| `fp_monic_F` | Definition |  |
| `fp_monic_F_spec` | Lemma |  |
| `fp_deriv_F` | Fixpoint |  |
| `nat_in_F` | Fixpoint |  |
| `fp_coeff_deriv_F` | Lemma |  |
| `fp_coprime_gauss` | Lemma |  |
| `fp_divides_same_len` | Lemma |  |
| `fp_factor_root_F` | Lemma |  |
| `chd_eq` | Instance |  |
| `chd_add` | Instance |  |
| `chd_mul` | Instance |  |
| `chd_opp` | Instance |  |
| `chd_peq` | Instance |  |
| `chd_padd` | Instance |  |
| `chd_pmul` | Instance |  |
| `chd_popp` | Instance |  |
| `chd_pcons` | Instance |  |
| `rp_horner_div` | Fixpoint |  |
| `rp_horner_div_spec` | Lemma |  |
| `rp_horner_div_monic` | Lemma |  |
| `rp_cancel_monic_linear` | Lemma |  |
| `NFExtData` | Record |  |
| `qp_rem_q` | Definition |  |
| `alg_vec` | Definition |  |
| `fp_rem_len_lt` | Lemma |  |
| `qp_rem_linear` | Lemma |  |
| `alg_vec_zero_iff` | Lemma |  |
| `av_feq` | Instance |  |
| `av_fadd` | Instance |  |
| `av_fmul` | Instance |  |
| `av_fopp` | Instance |  |
| `av_peq` | Instance |  |
| `av_padd` | Instance |  |
| `av_pmul` | Instance |  |
| `av_popp` | Instance |  |
| `av_pscale` | Instance |  |
| `fp_rem_unique_F` | Lemma |  |
| `alg_vec_entry` | Lemma |  |
| `qp_rem_compat_M` | Lemma |  |
| `alg_vec_compat` | Lemma |  |
| `alg_vec_linear` | Lemma |  |
| `alg_vec_one_entry0` | Lemma |  |
| `is_fld_to_ring_hom` | Definition |  |
| `fp_eval_in_ring` | Fixpoint |  |
| `phe_feq` | Instance |  |
| `phe_peq` | Instance |  |
| `phe_fadd` | Instance |  |
| `phe_fmul` | Instance |  |
| `phe_fopp` | Instance |  |
| `phe_req` | Instance |  |
| `phe_radd` | Instance |  |
| `phe_rmul` | Instance |  |
| `phe_ropp` | Instance |  |
| `phi_opp_hom` | Lemma |  |
| `fld_to_ring_hom_inj` | Lemma |  |
| `fp_eval_in_ring_wd` | Lemma |  |
| `fp_eval_in_ring_add` | Lemma |  |
| `fp_eval_in_ring_opp` | Lemma |  |
| `fp_eval_in_ring_scale` | Lemma |  |
| `fp_eval_in_ring_mul` | Lemma |  |
| `root_in_ring_induces_hom` | Lemma |  |
| `q_ring_hom_iff_fld` | Lemma |  |
| `qp_eval_ring_eq_fp` | Lemma |  |
| `alg_ring` | Definition |  |
| `alg_q_hom` | Definition |  |
| `pows_from_A` | Fixpoint |  |
| `pows_in_A` | Definition |  |
| `length_pows_from_A` | Lemma |  |
| `arp_feq` | Instance |  |
| `arp_fadd` | Instance |  |
| `arp_fmul` | Instance |  |
| `arp_fopp` | Instance |  |
| `arp_peq` | Instance |  |
| `arp_padd` | Instance |  |
| `arp_pmul` | Instance |  |
| `arp_popp` | Instance |  |
| `alg_q_hom_spec` | Lemma |  |
| `alg_ring_nontrivial` | Lemma |  |
| `alg_vec_lin_comb_eval` | Lemma |  |
| `alg_mu` | Definition |  |
| `alg_mu_annihilates` | Lemma |  |
| `FactorScanResult` | Inductive |  |
| `alg_scan_factors` | Fixpoint |  |
| `qp_deg_prod_list_ge` | Lemma |  |
| `ssp_feq` | Instance |  |
| `ssp_fadd` | Instance |  |
| `ssp_fmul` | Instance |  |
| `ssp_fopp` | Instance |  |
| `ssp_peq` | Instance |  |
| `ssp_padd` | Instance |  |
| `ssp_pmul` | Instance |  |
| `ssp_popp` | Instance |  |
| `ssp_pscale` | Instance |  |
| `alg_scan_factors_spec` | Lemma |  |
| `shift_gamma` | Definition |  |
| `Ks_nf` | Definition |  |
| `phi_s` | Definition |  |
| `sa_feq` | Instance |  |
| `sa_fadd` | Instance |  |
| `sa_fmul` | Instance |  |
| `sa_fopp` | Instance |  |
| `sa_peq` | Instance |  |
| `sa_padd` | Instance |  |
| `sa_pmul` | Instance |  |
| `sa_popp` | Instance |  |
| `sa_pscale` | Instance |  |
| `sa_fseq` | Instance |  |
| `sa_fsadd` | Instance |  |
| `sa_fsmul` | Instance |  |
| `sa_fsopp` | Instance |  |
| `sa_aeq` | Instance |  |
| `sa_aadd` | Instance |  |
| `sa_amul` | Instance |  |
| `sa_aopp` | Instance |  |
| `phi_s_is_hom` | Lemma |  |
| `phi_s_inj` | Lemma |  |
| `phi_s_q` | Lemma |  |
| `phi_s_x` | Lemma |  |
| `phi_s_eval_Q` | Lemma |  |
| `qp_eval_theta_A` | Lemma |  |
| `fp_eval_t_A_id` | Lemma |  |
| `gamma_plus_s_theta` | Lemma |  |
| `alg_good_shift_extract` | Theorem |  |
| `bs_feq` | Instance |  |
| `bs_fadd` | Instance |  |
| `bs_fmul` | Instance |  |
| `bs_fopp` | Instance |  |
| `bs_peq` | Instance |  |
| `bs_padd` | Instance |  |
| `bs_pmul` | Instance |  |
| `bs_popp` | Instance |  |
| `bs_pscale` | Instance |  |
| `bs_fseq` | Instance |  |
| `bs_fsadd` | Instance |  |
| `bs_fsmul` | Instance |  |
| `bs_fsopp` | Instance |  |
| `bs_aeq` | Instance |  |
| `bs_aadd` | Instance |  |
| `bs_amul` | Instance |  |
| `bs_aopp` | Instance |  |
| `fs_pow` | Fixpoint |  |
| `q_monom` | Definition |  |
| `kt_monom` | Definition |  |
| `phis_pow_u0` | Lemma |  |
| `phis_kt_monom` | Lemma |  |
| `alg_vec_kt_monom` | Lemma |  |
| `fs_lin_comb` | Fixpoint |  |
| `theta_not_in_im_of_lt_dim` | Theorem |  |
| `nf_sep_cofactors` | Definition |  |
| `nf_sep_bezout` | Lemma |  |
| `R_bad` | Definition |  |
| `R_bad_spec` | Lemma |  |
| `rbl_eq` | Instance |  |
| `rbl_add` | Instance |  |
| `rbl_mul` | Instance |  |
| `rbl_opp` | Instance |  |
| `rbl_peq` | Instance |  |
| `rbl_padd` | Instance |  |
| `rbl_pmul` | Instance |  |
| `rbl_popp` | Instance |  |
| `rbl_pcons` | Instance |  |
| `cr_add_0_l` | Lemma |  |
| `cr_add_0_r` | Lemma |  |
| `cr_mul_0_r` | Lemma |  |
| `cr_opp_0` | Lemma |  |
| `rp_mul_assoc_l` | Lemma |  |
| `rp_mul_swap_l` | Lemma |  |
| `rsub_root_const` | Lemma |  |
| `rp_eq_implies_rk_eq` | Lemma |  |
| `rp_eval_at_lift_rk` | Lemma |  |
| `rp_eval_at_rk_root_id` | Lemma |  |
| `qp_eval_ring_lift_const` | Lemma |  |
| `rk_compose_fld_hom` | Lemma |  |
| `rk_of_compat` | Lemma |  |
| `rk_of_zero` | Lemma |  |
| `rk_of_eval_lift` | Lemma |  |
| `rk_nil_implies_rp_eq` | Lemma |  |
| `rp_cancel_prep` | Lemma |  |
| `rp_sub_zero_to_rk` | Lemma |  |
| `qp_eval_ring_at_phi` | Lemma |  |
| `annihilator_chain_in_R` | Lemma |  |
| `eval_biv_via_poly_ring` | Lemma |  |
| `knl_feq` | Instance |  |
| `knl_fadd` | Instance |  |
| `knl_fmul` | Instance |  |
| `knl_fopp` | Instance |  |
| `knl_peq` | Instance |  |
| `knl_padd` | Instance |  |
| `knl_pmul` | Instance |  |
| `knl_popp` | Instance |  |
| `kron_nil_iff` | Lemma |  |
| `bsv_feq` | Instance |  |
| `bsv_fadd` | Instance |  |
| `bsv_fmul` | Instance |  |
| `bsv_fopp` | Instance |  |
| `bsv_peq` | Instance |  |
| `bsv_padd` | Instance |  |
| `bsv_pmul` | Instance |  |
| `bsv_popp` | Instance |  |
| `bsv_fseq` | Instance |  |
| `bsv_fsadd` | Instance |  |
| `bsv_fsmul` | Instance |  |
| `bsv_fsopp` | Instance |  |
| `bsv_fsinv` | Instance |  |
| `bsv_fpeq` | Instance |  |
| `bsv_fpadd` | Instance |  |
| `bsv_fpmul` | Instance |  |
| `bsv_fpopp` | Instance |  |
| `bsv_fpscale` | Instance |  |
| `bsv_aeq` | Instance |  |
| `bsv_aadd` | Instance |  |
| `bsv_amul` | Instance |  |
| `bsv_aopp` | Instance |  |
| `eval_map_iota_Ks` | Lemma |  |
| `nf_bad_shift_eval_zero` | Theorem |  |
| `fp_linear_prod` | Definition |  |
| `eht_eq1` | Instance |  |
| `eht_add1` | Instance |  |
| `eht_mul1` | Instance |  |
| `eht_opp1` | Instance |  |
| `eht_peq1` | Instance |  |
| `eht_eq2` | Instance |  |
| `eht_add2` | Instance |  |
| `eht_mul2` | Instance |  |
| `eht_opp2` | Instance |  |
| `eht_peq2` | Instance |  |
| `eht_padd2` | Instance |  |
| `eht_pmul2` | Instance |  |
| `eht_pscale2` | Instance |  |
| `eht_kap_proper` | Instance |  |
| `kap_opp` | Lemma |  |
| `fp_coeff_map_hom` | Lemma |  |
| `fp_map_hom_wd` | Lemma |  |
| `fp_map_hom_add` | Lemma |  |
| `fp_map_hom_scale` | Lemma |  |
| `fp_map_hom_mul` | Lemma |  |
| `fp_map_hom_divides` | Lemma |  |
| `fp_map_hom_len` | Lemma |  |
| `fp_map_hom_linear_prod` | Lemma |  |
| `fp_eval_ext_eq_map_id` | Lemma |  |
| `fp_eval_ext_scale_gen` | Lemma |  |
| `fp_eval_ext_add_gen` | Lemma |  |
| `fp_eval_ext_mul_gen` | Lemma |  |
| `fp_eval_ext_wd_gen` | Lemma |  |
| `dlp_eq` | Instance |  |
| `dlp_add` | Instance |  |
| `dlp_mul` | Instance |  |
| `dlp_opp` | Instance |  |
| `dlp_peq` | Instance |  |
| `dlp_padd` | Instance |  |
| `dlp_pmul` | Instance |  |
| `dlp_popp` | Instance |  |
| `fp_len_monic_lin_F` | Lemma |  |
| `fp_len_linear_prod_F` | Lemma |  |
| `fp_divisor_of_linear_prod_splits` | Theorem |  |
| `nf_shift_loop` | Fixpoint |  |
| `nf_adjoin_raw` | Fixpoint |  |
| `frh_eq` | Instance |  |
| `frh_add` | Instance |  |
| `frh_mul` | Instance |  |
| `frh_opp` | Instance |  |
| `fld_mul_0_r_F` | Lemma |  |
| `fld_mul_1_r_F` | Lemma |  |
| `fld_lin_root_0_F` | Lemma |  |
| `nf_eval_at_gen_id` | Lemma |  |
| `nf_adjoin_raw_spec` | Lemma |  |
| `nf_adjoin_one_root` | Theorem |  |
| `nf_split_linear_monic` | Lemma |  |
| `nf_split_linear` | Theorem |  |
| `tri_nat` | Fixpoint |  |
| `tri_nat_ge_arg` | Lemma |  |
| `pair_nat` | Definition |  |
| `unpair_walk` | Fixpoint |  |
| `unpair_nat` | Definition |  |
| `unpair_walk_shift` | Lemma |  |
| `unpair_walk_tri` | Lemma |  |
| `unpair_walk_diag` | Lemma |  |
| `unpair_pair_nat` | Lemma |  |
| `pair_nat_ge_snd` | Lemma |  |
| `encode_nat_list` | Fixpoint |  |
| `decode_nat_list_fuel` | Fixpoint |  |
| `decode_nat_list` | Definition |  |
| `decode_encode_nat_list` | Lemma |  |
| `encode_QPoly` | Definition |  |
| `decode_QPoly` | Definition |  |
| `decode_encode_QPoly` | Lemma |  |
| `prime_2` | Lemma |  |
| `eisenstein_az` | Definition |  |
| `eisenstein_Q` | Definition |  |
| `eisenstein_Q_irr_and_len` | Lemma |  |
| `eisenstein_root_dim_bound` | Lemma |  |
| `nf_adjoin_raw_irr` | Lemma |  |
| `nf_adjoin_raw_monic` | Lemma |  |
| `nf_adjoin_nf` | Definition |  |
| `nf_adjoin_hom` | Definition |  |
| `nf_adjoin_root` | Definition |  |
| `nf_adjoin_step_spec` | Lemma |  |
| `SplitPack` | Record |  |
| `nf_build_split_monic` | Fixpoint |  |
| `Q_leibniz_eq_dec` | Lemma |  |
| `nf_canon` | Definition |  |
| `qp_qred_trim_unique` | Lemma |  |
| `nf_canon_equiv` | Lemma |  |
| `nf_canon_unique` | Lemma |  |
| `nf_canon_idem` | Lemma |  |
| `nf_canon_car` | Definition |  |
| `nf_to_canon` | Definition |  |
| `nf_from_canon` | Definition |  |
| `nf_canon_car_eq_iff` | Lemma |  |
| `nf_canon_car_eq_dec` | Lemma |  |
| `cfb_eq` | Instance |  |
| `cfb_add` | Instance |  |
| `cfb_mul` | Instance |  |
| `cfb_opp` | Instance |  |
| `fc_tc_equiv` | Lemma |  |
| `nf_canon_add` | Definition |  |
| `nf_canon_0` | Definition |  |
| `nf_canon_opp` | Definition |  |
| `nf_canon_mul` | Definition |  |
| `nf_canon_1` | Definition |  |
| `nf_canon_inv` | Definition |  |
| `nf_canon_group` | Definition |  |
| `nf_canon_ring` | Definition |  |
| `nf_canon_field` | Definition |  |
| `nf_canon_nontrivial` | Lemma |  |
| `nf_to_canon_is_hom` | Lemma |  |
| `nf_from_canon_is_hom` | Lemma |  |
| `tc_fc_id` | Lemma |  |
| `nf_canon_lift_hom` | Definition |  |
| `nf_canon_lift_is_hom` | Lemma |  |
| `nf_canon_lift_inj` | Lemma |  |
| `enum_target_QPoly` | Definition |  |
| `enum_target_QPoly_spec` | Lemma |  |
| `RungStep` | Record |  |
| `hom_commutes_iota_Q` | Lemma |  |
| `map_hom_iota_Q` | Lemma |  |
| `eval_ext_hom_iota_Q` | Lemma |  |
| `build_rung_step` | Definition |  |
| `Qbar_rung` | Fixpoint |  |
| `Qbar_step_pack` | Definition |  |
| `Qbar_field` | Definition |  |
| `Qbar_eq_dec` | Definition |  |
| `Qbar_cemb` | Definition |  |
| `Qbar_tower` | Definition |  |
| `Qbar_cemb_is_field_hom` | Theorem |  |
| `Qbar_iota_Q` | Definition |  |
| `Qbar_iota_Q_is_hom` | Lemma |  |
| `Qbar_emb_shift` | Fixpoint |  |
| `Qbar_emb_shift_is_field_hom` | Lemma |  |
| `Qbar_rung_splits_target_from` | Lemma |  |
| `Qbar_splits_every_Q_poly` | Theorem |  |
| `eat_eq` | Instance |  |
| `eat_add` | Instance |  |
| `eat_mul` | Instance |  |
| `eat_opp` | Instance |  |
| `eat_peq` | Instance |  |
| `eat_padd` | Instance |  |
| `eat_pmul` | Instance |  |
| `eat_popp` | Instance |  |
| `fp_sub_nil_r_nf` | Lemma |  |
| `qp_eval_ring_at_t_A_eq_map` | Lemma |  |
| `Qbar_algebraically_closed_tower` | Theorem |  |
| `Qbar_process_closure_summary` | Theorem |  |

**Key lemmas (deep):**

- **`alg_root_auto_Cauchy`** - Обобщает беспредельный феномен Sqrt2Processes.pos_sqrt2_Cauchy с x^2 - 2 на произвольный многочлен любой степени d >= 1: из P(x) - P(y) = (x - y)*Delta_P(x, y), Delta_P(x, x) = P'(x) и отделимости \|P'\| >= m > 0 на [a, b] выводит PC.is_Cauchy R и единственность класса process_equiv (alg_root_unique_class) напрямую из \|P(R_n)\| -> 0 без предположения фундаментальности R и без готового предела. _(divided-differences, limit-free-process, cauchy, 0-axioms)_
- **`sturm_theorem_complete`** - Полная конструктивная теорема Штурма за 0 аксиом без компактности Гейне–Бореля и без classic: явный рациональный шаг Безу–Липшица sturm_step_delta > 0 из соотношений Безу соседних остатков позволяет вычислимо изолировать ровно sturm_var P a - sturm_var P b строго возрастающих процессов Коши, исчерпывающих все вещественные корни P на (a, b) с точностью до process_equiv. _(sturm-theorem, root-isolation, heine-borel-free, 0-axioms)_
- **`algebraic_real_subfield_closure`** - Доказывает, что вещественные алгебраические процессы Коши замкнуты относительно 0, 1, of_Q, +, -, opp, *, inv за 0 аксиом: двумерный аннулятор biv_annihilator_spec строит монический результант степени <= deg P * deg Q0 и кофакторы Безу U, V в Q[x, y], а alg_real_proc_zero_or_apart решает равенство нулю или строгую отделимость от нуля без принципа Маркова через тождество Безу бесквадратного ядра. _(resultant, algebraic-numbers, subfield, markov-free, 0-axioms)_
- **`qp_factor_spec`** - Полный разрешающий алгоритм факторизации любого непостоянного многочлена в Q[x] на монические неприводимые множители (вместе с решателем неприводимости qp_irreducible_dec : {fp_irreducible p} + {...}) через примитивную редукцию Гаусса и интерполяцию Лагранжа по конечным декартовым произведениям целых делителей значений. _(kronecker-factorization, irreducibility-decider, gauss-lemma, 0-axioms)_
- **`nf_split_linear`** - Конструктивный алгоритм Кронекера–Трагера примитивно-элементного разложения любого непостоянного многочлена над простым числовым полем K = Q[x]/(M(x)) полностью на линейные множители в однократном простом расширении K' = Q[x]/(M'(x)) с гомоморфным вложением K -> K', использующий исключение плохих сдвигов результантом в двойном факторкольце. _(primitive-element, kronecker-trager, splitting-field, 0-axioms)_
- **`Qbar_process_closure_summary`** - Сводная вершина Главы XI.6 без леммы Цорна и аксиомы выбора: конкретная башня Qbar_tower : ACP.AlgTower канонических Qred-нормализованных полей Qbar_field n (с лейбницевским равенством = и гомоморфными вложениями Qbar_cemb_is_field_hom), не имеющая максимальной ступени и полностью расщепляющая на линейные множители каждый непостоянный многочлен над Q на ступени S(encode_QPoly p) (Qbar_splits_every_Q_poly) и каждый непостоянный многочлен над любой конечной ступенью m на ступени k + m (Qbar_algebraically_closed_tower). _(algebraic-closure, zorn-free, process-tower, p4-ontology, 0-axioms)_

**Uniqueness - score 5 (synthesis+observation).** Первое в корпусе полное 0-аксиомное конструктивное замыкание теории алгебраических чисел и алгебраического замыкания Q-bar как процесса: беспредельная фундаментальность корневых процессов любой степени, теорема Штурма без компактности Гейне–Бореля, безмарковское результантное подполе алгебраических процессов, полный факторизатор Кронекера над Q[x] и башня канонических полей Qbar_tower без леммы Цорна, расщепляющая все многочлены над Q и над каждой конечной ступенью.
> _Caveat:_ Теорема Штурма, факторизация Кронекера и конструктивность алгебраического замыкания счётного поля с алгоритмом факторизации известны в конструктивной алгебре (Кронекер, Рихман, Мине, Кокан–Ломбарди); вклад — единая исполняемая в Rocq за 0 аксиом архитектура от беспредельных вещественных процессов Коши до лейбницевски-канонизированной башни Qbar_tower : ACP.AlgTower с закрытием открытого бэклога Главы XI.6. [Сверка 04.12.2026: оценка 5 принята с оговоркой: флагман линии «замыкание как процесс»; сама теорема классическая (оговорка карточки это называет); посылки разделов (Hypothesis) — условия теорем.] [Сверка с литературой 04.12.2026, список 27: Л6 — исход Б (найдена близкая машинная запись, отличие названо в списке).]

---

## #1948 - `src/algebra/FieldCbrt2.v` - score 2 (methods)

**Constructive cubic field Q[cbrt(2)] on Q-triples via cubic norm descent, 0 axioms**

- **Topic.** Explicit realization of the cubic extension Q[cbrt(2)] on rational triples Cbrt = (cb0, cb1, cb2) with multiplication rule t^3 = 2, cubic norm Cbnorm, adjugate Cbadj, and inverse Cbinv. Proves norm anisotropy over Q by parity descent, packages Qcbrt2_field : Field, establishes decidable equality, absence of zero divisors, Q-basis {1, t, t^2} of degree 3, and minimality of x^3 - 2.
- **Role.** Concrete degree-3 radical rung for Chapter XI (cubic extensions beyond quadratic towers), contrasting with splitting field Q[sqrt(2), sqrt(3)] by lacking conjugate roots inside the real cubic field.
- **Counts.** Qed 36 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Lia, ZArith, Lqa, List, Setoid, Morphisms; ToS: stdlib.GroupTheory; ToS: stdlib.RingField; ToS: algebra.QuadraticExtension; ToS: algebra.FieldExtension; ToS: algebra.IrreducibilityQ
- **E/R/R.** _Elements:_ Rational triples u = mkCbrt a b c representing a + b*t + c*t^2, generator cbt = (0, 1, 0), rational norm Cbnorm u, and adjugate Cbadj u. _Roles:_ cbt as formal cube root of 2; Cbnorm as anisotropic multiplicative determinant; Cbadj / Cbnorm as constructive reciprocal witness. _Rules:_ Multiplication modulo t^3 = 2; identity u * Cbadj u = Cbofq (Cbnorm u); parity descent norm3_descent => norm3_zero_Q => Cbnorm_zero => Cbinv_r. _P4:_ Irrationality of cbrt(2) requires no completed real limit: arithmetic in Q[cbrt(2)] operates finitely on exact Q-triples under the polynomial rule t^3 = 2.
- **Classical counterpart.** Dedekind-Kronecker simple cubic number field Q(cbrt(2)) ~= Q[x]/(x^3 - 2) of degree 3 with cubic norm N(a + b*t + c*t^2) = a^3 + 2b^3 + 4c^3 - 6abc and adjugate inverse. Classical algebra derives invertibility abstractly from maximal ideals in Q[x]; here non-vanishing of the cubic norm on Q^3 \ {0} is proved directly by 2-adic parity descent on Z^3, yielding an explicit rational inverse formula without quotient types or axioms.
- **Tags.** algebra, cubic-field, cbrt2, norm-descent, minimal-polynomial, P4, 0-axioms
- **Notes.** Счёт Qed совпадает с шапкой файла (36 Qed, 0 Admitted, 0 axioms). По pa-all.tsv все 53 объявления Closed under the global context. Карточка Carbon (этап 1, порция 01, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (53):**

| name | kind | role |
|---|---|---|
| `cube_even` | Lemma | чётность куба целого числа влечёт чётность самого числа |
| `norm3_descent` | Lemma | спуск по чётности: всякое целое решение a^3 + 2b^3 + 4c^3 = 6abc нулевое |
| `frac_scaled` | Lemma | очистка знаменателя рациональной дроби при домножении на произведение знаменателей |
| `norm3_zero_Q` | Theorem | ★ кубическая форма a^3 + 2b^3 + 4c^3 - 6abc над Q обращается в нуль только при a = b = c = 0 |
| `Cbrt` | Record | запись тройки рациональных координат cb0 + cb1·t + cb2·t^2 элемента Q[∛2] |
| `Cbeq` | Definition | покоординатное рациональное равенство троек в Q[∛2] |
| `Cbadd` | Definition | покоординатное сложение в Q[∛2] |
| `Cbneg` | Definition | покоординатное взятие противоположного элемента в Q[∛2] |
| `Cbmul` | Definition | умножение троек в Q[∛2] по правилу t^3 = 2 |
| `Cbofq` | Definition | вложение рационального числа a ↦ (a, 0, 0) в Q[∛2] |
| `Cbzero` | Definition | нулевой элемент (0, 0, 0) поля Q[∛2] |
| `Cbone` | Definition | единичный элемент (1, 0, 0) поля Q[∛2] |
| `cbt` | Definition | присоединённый образующий t = (0, 1, 0), отвечающий ∛2 |
| `Cbnorm` | Definition | кубическая норма a^3 + 2b^3 + 4c^3 - 6abc элемента Q[∛2] |
| `Cbadj` | Definition | присоединённый элемент adj(u), дающий u · adj(u) = N(u) |
| `Cbinv` | Definition | явная формула обратного элемента adj(u) / N(u) в Q[∛2] |
| `Cbeq_refl` | Lemma | рефлексивность равенства Cbeq |
| `Cbeq_sym` | Lemma | симметричность равенства Cbeq |
| `Cbeq_trans` | Lemma | транзитивность равенства Cbeq |
| `Cbeq_Equivalence` | Instance | экземпляр отношения эквивалентности для Cbeq |
| `Cbadd_Proper` | Instance | согласованность сложения Cbadd с равенством Cbeq |
| `Cbmul_Proper` | Instance | согласованность умножения Cbmul с равенством Cbeq |
| `Cbneg_Proper` | Instance | согласованность противоположного элемента Cbneg с равенством Cbeq |
| `Cbadd_assoc` | Lemma | ассоциативность сложения в Q[∛2] |
| `Cbadd_0_l` | Lemma | нейтральность нуля слева при сложении в Q[∛2] |
| `Cbneg_l` | Lemma | сокращение с противоположным элементом слева в Q[∛2] |
| `Cbmul_assoc` | Lemma | ассоциативность умножения в Q[∛2] |
| `Cbmul_comm` | Lemma | коммутативность умножения в Q[∛2] |
| `Cbmul_1_l` | Lemma | нейтральность единицы слева при умножении в Q[∛2] |
| `Cbmul_distr_l` | Lemma | левая дистрибутивность умножения относительно сложения в Q[∛2] |
| `Cb_group` | Definition | аддитивная группа троек Q[∛2] как экземпляр Group |
| `Cb_ring` | Definition | коммутативное кольцо Q[∛2] как экземпляр Ring |
| `Cbnorm_compat` | Lemma | согласованность кубической нормы Cbnorm с равенством Cbeq |
| `Cbmul_adj` | Lemma | тождество произведения элемента на присоединённый: u · adj(u) = N(u) |
| `Cbnorm_mul` | Lemma | мультипликативность кубической нормы N(u·v) = N(u)·N(v) |
| `Cbnorm_zero` | Theorem | ★ норма элемента Q[∛2] равна нулю только на нулевом элементе |
| `Cbinv_compat` | Lemma | согласованность операции обращения Cbinv с равенством Cbeq |
| `Cbinv_r` | Theorem | ★ правый обратный u · u^{-1} = 1 для всякого ненулевого элемента Q[∛2] |
| `Cb_is_field` | Theorem | ★ существование мультипликативного обратного у каждого ненулевого элемента Q[∛2] |
| `Qcbrt2_field` | Definition | поле Q[∛2] как экземпляр записи Field |
| `Cb_nontrivial` | Lemma | нетривиальность поля Q[∛2]: 1 ≠ 0 |
| `Cbeq_dec` | Lemma | разрешимость равенства Cbeq в Q[∛2] |
| `Cb_integral` | Theorem | отсутствие делителей нуля в Q[∛2] |
| `inv_cbrt2` | Example | вычислительный пример: обратный к ∛2 равен (1/2)·(∛2)^2 |
| `cbt_cubed` | Lemma | проверка определяющего соотношения t^3 = 2 в Q[∛2] |
| `cbt_not_rational` | Lemma | образующий t не лежит в образе вложения Q |
| `Cbcomb` | Definition | линейная комбинация a + b·t + c·t^2 с рациональными коэффициентами |
| `Cbcomb_coords` | Lemma | совпадение линейной комбинации Cbcomb a b c с тройкой (a, b, c) |
| `Cb_basis` | Theorem | ★ тройка {1, t, t^2} порождает Q[∛2] над Q и линейно независима (степень 3) |
| `Cb_eval` | Fixpoint | вычисление многочлена из Q[x] в точке поля Q[∛2] по схеме Горнера |
| `cbrt2_poly_is_minimal` | Theorem | ★ многочлен x^3 - 2 аннулирует t, и никакой ненулевой многочлен степени <= 2 не аннулирует t |
| `Cbofq_hom` | Lemma | инъективность и сохранение сложения, умножения и единицы при вложении Q в Q[∛2] |
| `cbrt2_rung_three` | Theorem | ★ сводная теорема о поле Q[∛2]: обратимость, корень t^3 = 2, базис степени 3 и минимальность x^3 - 2 |

**Key lemmas (deep):**

- **`norm3_zero_Q`** - Доказывает анизотропность кубической нормы a^3 + 2b^3 + 4c^3 - 6abc = 0 над Q сведением к целым числам и индуктивным 2-адическим спуском norm3_descent по сумме модулей \|a\| + \|b\| + \|c\|, без обращения к факториальности кольца или неприводимости в абстрактном фактор-кольце. _(cubic-norm, infinite-descent, Q-arithmetic, 0-axioms)_
- **`Cbinv_r`** - Соединяет полиномиальное тождество u · Cbadj u = Cbofq (Cbnorm u) с Cbnorm_zero: при ~ Cbeq u Cbzero знаменатель Cbnorm u ненулевой в Q, поэтому явная формула Cbinv u даёт точный мультипликативный обратный и упаковывает Qcbrt2_field : Field. _(field-inverse, cubic-extension, constructive-algebra, 0-axioms)_
- **`cbrt2_poly_is_minimal`** - Устанавливает одновременно Cb_eval cbrt2_poly cbt = 0 и отсутствие ненулевых аннулирующих многочленов вида a + b·x + c·x^2 над Q, опираясь непосредственно на линейную независимость базиса {1, t, t^2} из Cb_basis. _(minimal-polynomial, degree-3, basis, 0-axioms)_

**Uniqueness - score 2 (methods).** Безаксиомная реализация кубического поля Q[∛2] прямо на рациональных тройках через 2-адический спуск для кубической нормы и явную матрицу присоединённого элемента без фактор-типов.
> _Caveat:_ Конструкция поля Q(∛2), его базиса степени 3 и нормы N(a+bt+ct^2)=a^3+2b^3+4c^3-6abc — классическая алгебраическая теория чисел. Модуль строит одно конкретное поле степени 3; общий функтор Кронекера F[x]/(p(x)) вынесен в KroneckerTowerQuintic.v.

---

## #1949 - `src/algebra/FieldQ23.v` - score 3 (new-framing)

**Biquadratic splitting field Q[sqrt(2), sqrt(3)]: iterated Field structure, tower 2*2=4, and Aut(E/Q)=V4**

- **Topic.** Bridges the 4-coordinate carrier E = Q[sqrt(2), sqrt(3)] from GaloisQ23.v to the general iterated quadratic functor tower2_top Q_field 2 ... 3 ..., transporting the field inverse to obtain E_field : Field. Proves the concrete tower law 2*2=4, full root characterization of (x^2-2)(x^2-3), and that every Q-algebra endomorphism of E equals one of the four Klein maps {id, sigma, tau, sigma*tau}.
- **Role.** Foundation for GaloisCorrespondenceQ23.v and Chapter XI's concrete Galois showcase: upgrades GaloisQ23.v from ring/coordinate calculations to a certified Field and proves exhaustiveness of the four Galois automorphisms.
- **Counts.** Qed 48 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Lqa, Setoid, Morphisms; ToS: stdlib.GroupTheory; ToS: stdlib.RingField; ToS: algebra.QuadraticExtension; ToS: algebra.QuadraticFieldsQ; ToS: algebra.GaloisQ23; ToS: algebra.GaloisDegreeQ23; ToS: algebra.IndependenceQ23; ToS: analysis.Sqrt2Irrational
- **E/R/R.** _Elements:_ 4-coordinate elements u = mkE a b c k in E representing a + b*sqrt(2) + c*sqrt(3) + k*sqrt(6); nested pairs ((a,b),(c,k)) in Qsqrt2_sqrt3_field; endomorphisms f : E -> E. _Roles:_ to_pairs / of_pairs as ring isomorphism with the two-story quadratic tower; inK as the intermediate subfield Q[sqrt(2)] = Fix(tau); Q_alg_endo as Q-fixing ring homomorphisms. _Rules:_ 3 is non-square in Q[sqrt(2)] (three_nonsquare_in_Qsqrt2); in an integral domain E, x^2 = 2 forces x = +-r2 and x^2 = 3 forces x = +-r3, pinning every Q_alg_endo to one of four V4 maps. _P4:_ Splitting field and Galois group are realized as exact 4-coordinate rational arithmetic and four explicit coordinate involutions, with no appeal to embedding into C.
- **Classical counterpart.** Biquadratic splitting field Q(sqrt(2), sqrt(3)) of (x^2 - 2)(x^2 - 3) of degree [E:Q] = [E:Q(sqrt(2))][Q(sqrt(2)):Q] = 2*2 = 4 with Galois group Aut(E/Q) ~= V_4 (Klein four-group). Here the 4-tuple carrier E of GaloisQ23.v is endowed with a genuine Field structure via explicit isomorphism with the iterated quadratic extension tower2_top, and Aut(E/Q) = V_4 is proved for all Q-algebra endomorphisms without assuming bijectivity upfront.
- **Tags.** algebra, biquadratic-field, splitting-field, galois-group, V4, tower-law, 0-axioms
- **Notes.** Счёт Qed совпадает со строкой STATUS в конце файла (48 Qed, 0 Admitted, 0 axioms). По pa-all.tsv все 65 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 01, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (65):**

| name | kind | role |
|---|---|---|
| `Ezero` | Definition | нулевой элемент (0, 0, 0, 0) биквадратичного поля E = Q[√2, √3] |
| `Eone` | Definition | единичный элемент (1, 0, 0, 0) поля E |
| `Eneg` | Definition | покоординатное взятие противоположного элемента в E |
| `Esub` | Definition | вычитание элементов в E |
| `Eeq_Equivalence` | Instance | экземпляр отношения эквивалентности для равенства Eeq |
| `Eadd_Proper` | Instance | согласованность сложения Eadd с равенством Eeq |
| `Emul_Proper` | Instance | согласованность умножения Emul с равенством Eeq |
| `Eneg_Proper` | Instance | согласованность противоположного элемента Eneg с равенством Eeq |
| `Eeq_dec` | Lemma | разрешимость равенства Eeq в поле E |
| `Eadd_assoc` | Lemma | ассоциативность сложения в E |
| `Eadd_comm` | Lemma | коммутативность сложения в E |
| `Eadd_0_l` | Lemma | нейтральность нуля слева при сложении в E |
| `Eneg_l` | Lemma | сокращение с противоположным элементом слева в E |
| `Emul_assoc` | Lemma | ассоциативность умножения в E |
| `Emul_comm` | Lemma | коммутативность умножения в E |
| `Emul_1_l` | Lemma | нейтральность единицы слева при умножении в E |
| `Emul_distr_l` | Lemma | левая дистрибутивность умножения относительно сложения в E |
| `three_in_Qsqrt2` | Definition | число 3 как элемент (3, 0) промежуточного поля Q[√2] |
| `three_nonsquare_in_Qsqrt2` | Theorem | ★ 3 не является квадратом в поле Q[√2] (посылка второго этажа башни) |
| `Qsqrt2_sqrt3_field` | Definition | двухэтажное квадратичное поле Q[√2][√3], построенное функтором tower2_top |
| `to_pairs` | Definition | перевод четвёрки координат E в пару пар ((a, b), (c, k)) этажа Q[√2][√3] |
| `of_pairs` | Definition | обратный перевод пары пар из Q[√2][√3] в четвёрку E |
| `of_to_pairs` | Lemma | тождество of_pairs (to_pairs u) = u на элементах E |
| `to_of_pairs` | Lemma | тождество to_pairs (of_pairs z) = z на парах пар |
| `to_pairs_eq` | Lemma | сохранение и отражение равенства при биекции to_pairs |
| `to_pairs_add` | Lemma | гомоморфность to_pairs относительно сложения |
| `to_pairs_mul` | Lemma | гомоморфность to_pairs относительно умножения |
| `to_pairs_generators` | Lemma | согласованность to_pairs на 0, 1, рациональных числах и корнях √2, √3 |
| `E_is_iterated_quadratic` | Theorem | ★ изоморфизм колец между четырёхкоординатной записью E и башней Q[√2][√3] |
| `Einv` | Definition | обратный элемент в E, перенесённый по изоморфизму из башни Q[√2][√3] |
| `Einv_compat` | Lemma | согласованность обращения Einv с равенством Eeq |
| `Einv_r` | Theorem | ★ тождество u · Einv u = 1 для всякого ненулевого элемента E |
| `E_is_field` | Theorem | ★ всякий ненулевой элемент E обратим |
| `E_nontrivial` | Lemma | нетривиальность поля E: 1 ≠ 0 |
| `E_group` | Definition | аддитивная группа E как экземпляр Group |
| `E_ring` | Definition | коммутативное кольцо E как экземпляр Ring |
| `E_field` | Definition | поле E = Q[√2, √3] как экземпляр записи Field |
| `E_integral` | Theorem | отсутствие делителей нуля в поле E |
| `inv_sqrt2_plus_sqrt3` | Example | вычислительный пример: (√2 + √3)^{-1} = √3 - √2 |
| `r6` | Definition | элемент √6 = r2 · r3 в поле E |
| `r6_coords` | Lemma | координатное представление r6 = (0, 0, 0, 1) |
| `combo4` | Definition | линейная Q-комбинация a + b·√2 + c·√3 + k·√6 в E |
| `combo4_coords` | Lemma | совпадение комбинации combo4 a b c k с четвёркой (a, b, c, k) |
| `E_basis_over_Q` | Theorem | ★ система {1, √2, √3, √6} порождает E над Q и линейно независима (степень 4) |
| `inK` | Definition | предикат принадлежности нижнему этажу Q[√2] внутри E (c2 = 0 и c3 = 0) |
| `inK_fixed_by_tau` | Lemma | совпадение подмножества inK с неподвижным множеством автоморфизма tau |
| `K_is_subfield` | Theorem | замкнутость нижнего этажа Q[√2] относительно всех полевых операций внутри E |
| `K_basis_over_Q` | Theorem | базис {1, √2} нижнего этажа K = Q[√2] над Q |
| `E_basis_over_K` | Theorem | базис {1, √3} поля E над промежуточным подполем K = Q[√2] |
| `prod_combo` | Definition | линейная комбинация четырёх попарных произведений базисов этажей {1, √2} × {1, √3} |
| `prod_combo_coords` | Lemma | совпадение комбинации попарных произведений prod_combo с четвёркой координат |
| `tower_law_Q23` | Theorem | ★ конкретный закон башни [E:Q] = [E:K]·[K:Q] = 2·2 = 4 на попарных произведениях базисов |
| `sqrt_in_E_pm` | Lemma | в целостном поле E уравнение x^2 = r^2 имеет только решения x = r и x = -r |
| `r2_sq` | Lemma | тождество (√2)^2 = 2 в поле E |
| `r3_sq` | Lemma | тождество (√3)^2 = 3 в поле E |
| `Eneg_sq` | Lemma | тождество (-r)^2 = r^2 в поле E |
| `E_is_splitting_field` | Theorem | ★ E есть поле разложения (x^2 - 2)(x^2 - 3): оба сомножителя полностью распадаются в E, и E порождено Q, √2, √3 |
| `Q_alg_endo` | Definition | предикат Q-эндоморфизма алгебры E (сохранение Eeq, сложения, умножения и точек Q) |
| `sig_compat` | Lemma | согласованность автоморфизма a_sig с равенством Eeq |
| `tau_compat` | Lemma | согласованность автоморфизма a_tau с равенством Eeq |
| `st_compat` | Lemma | согласованность автоморфизма a_st с равенством Eeq |
| `four_are_endo` | Lemma | четыре отображения id, sigma, tau, sigma·tau удовлетворяют Q_alg_endo |
| `galois_group_exactly_four` | Theorem | ★★ всякий Q-эндоморфизм поля E поточечно равен одному из четырёх автоморфизмов {id, sigma, tau, sigma·tau} |
| `V4_table` | Theorem | полная таблица умножения Клейновой четвёрки V4 на элементах E |
| `degree_and_galois_order_Q23` | Theorem | ★ сводная теорема: базис степени 4 над Q и совпадение группы Q-эндоморфизмов E с четырёхэлементной группой V4 |

**Key lemmas (deep):**

- **`E_is_iterated_quadratic`** - Строит явный кольцевой изоморфизм to_pairs / of_pairs между четырёхкоординатной записью E и итерированным квадратичным расширением tower2_top Q_field 2 no_rational_sqrt2 three_in_Qsqrt2 three_nonsquare_in_Qsqrt2, перенося оттуда конструктивный обратный элемент без ручного разбора системы 4×4. _(iterated-extension, ring-isomorphism, biquadratic-field, 0-axioms)_
- **`E_is_splitting_field`** - Соединяет обратимость всех ненулевых элементов E, исчерпывающее описание корней x^2 = 2 (только ±r2) и x^2 = 3 (только ±r3) через отсутствие делителей нуля sqrt_in_E_pm и порождение всего E над Q корнями r2 и r3. _(splitting-field, root-characterization, integral-domain, 0-axioms)_
- **`galois_group_exactly_four`** - Доказывает без предварительной посылки биективности, что любой Q-эндоморфизм алгебры f : E -> E обязан переводить r2 в ±r2 и r3 в ±r3 (так как E — область целостности), а по линейности на базисе {1, r2, r3, r6} полностью совпадает с a_id, a_sig, a_tau или a_st. _(galois-group, klein-four-group, automorphism-rigidity, 0-axioms)_

**Uniqueness - score 3 (new-framing).** Конструктивное сведение биквадратичного поля разложения Q[√2, √3] к двухэтажному функтору QuadExt с доказательством жёсткости всех Q-эндоморфизмов (|Aut(E/Q)| = [E:Q] = 4) без вложения в C.
> _Caveat:_ Теория поля разложения Q(√2, √3) и его группы Галуа V_4 — классический учебный пример теории Галуа. Общая теорема о совпадении |Aut(E/F)| = [E:F] для произвольных конечных расширений Галуа в этом файле не формулируется.

---

## #1950 - `src/algebra/GaloisCorrespondenceQ23.v` - score 3 (new-framing)

**Complete bidirectional Galois correspondence for Q[sqrt(2), sqrt(3)] / Q with group V4, 0 axioms**

- **Topic.** Enumerates all 5 boolean subgroups of V4 = {id, sig, tau, st}, defines Fix and Stab, proves Stab(Fix(S)) = S, bidirectional inclusion reversal, strictness of all 6 lattice edges, subfield closure of Fix(S), and classifies every Q-subalgebra K with decided membership of r2, r3, r6 as one of the 5 fixed subfields, yielding Fix(Stab(K)) = K.
- **Role.** Culminating concrete Galois correspondence module for Chapter XI, upgrading GaloisCorrespondence.v (numeric degree/order counts) and GaloisQ23.v (forward Fix table) to a full bidirectional lattice anti-isomorphism.
- **Counts.** Qed 51 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Lqa, Setoid, Morphisms, Bool; ToS: stdlib.GroupTheory; ToS: stdlib.RingField; ToS: algebra.QuadraticExtension; ToS: algebra.QuadraticFieldsQ; ToS: algebra.GaloisQ23; ToS: algebra.GaloisDegreeQ23; ToS: algebra.IndependenceQ23; ToS: algebra.FieldQ23; ToS: analysis.Sqrt2Irrational; ToS: analysis.Sqrt3Irrational
- **E/R/R.** _Elements:_ Symmetry symbols V4 = {v_id, v_sig, v_tau, v_st}, boolean subsets S : V4 -> bool, coordinate predicates P_E, P_Q2, P_Q3, P_Q6, P_Q, and intermediate predicates K : E -> Prop. _Roles:_ Fix as invariant-locus functor from symmetry subgroups to subfields; Stab as symmetry-stabilizer functor from subalgebras to subgroups; r2, r3, r6 as separating witnesses on the 6 lattice edges. _Rules:_ v4_subgroups_exactly_five; Stab_Fix (Stab(Fix S) = S); galois_inclusion_reversing; intermediate_closed (Fix(Stab K) = K under decided membership of r2, r3, r6). _P4:_ Constructive honesty in subfield classification: instead of invoking excluded middle on arbitrary predicates K : E -> Prop, intermediate_classification states the exact 3-bit decision (K r2 \/ ~ K r2), (K r3 \/ ~ K r3), (K r6 \/ ~ K r6) needed to locate K in the lattice.
- **Classical counterpart.** Fundamental Theorem of Galois Theory instantiated on Q(sqrt(2), sqrt(3)) / Q with Galois group V_4: order-reversing bijection H \|-> Fix(H) and K \|-> Stab(K) between the 5 subgroups of V_4 and the 5 intermediate fields {Q, Q(sqrt(2)), Q(sqrt(3)), Q(sqrt(6)), E}. Constructively, classification of an arbitrary Q-subalgebra K requires decidability of membership of the three radical generators r2, r3, r6 in K, stated explicitly as hypotheses.
- **Tags.** algebra, galois-correspondence, V4, biquadratic-field, intermediate-fields, constructive-decidability, 0-axioms
- **Notes.** Счёт Qed совпадает со строкой STATUS в конце файла (51 Qed, 0 Admitted, 0 axioms; локальная Hypothesis HK внутри Section Subalgebra погашена при закрытии раздела). По pa-all.tsv все 70 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 01, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (70):**

| name | kind | role |
|---|---|---|
| `V4` | Inductive | индуктивный тип четырёх элементов группы Клейна {v_id, v_sig, v_tau, v_st} |
| `act` | Definition | действие элементов V4 автоморфизмами a_id, a_sig, a_tau, a_st на поле E |
| `v4_mul` | Definition | таблица умножения группы Клейна V4 |
| `v4_group_laws` | Lemma | ассоциативность, нейтральность v_id, инволютивность каждого элемента и коммутативность V4 |
| `act_mul` | Lemma | согласованность действия act с умножением в группе V4 |
| `act_endo` | Lemma | каждый элемент V4 действует на E как Q-эндоморфизм алгебры |
| `act_faithful` | Lemma | точность действия V4 на E: равные на всём E действия совпадают в V4 |
| `galois_group_is_V4` | Theorem | ★ всякий Q-эндоморфизм поля E единственным образом представляется элементом группы V4 |
| `is_subgroup` | Definition | предикат подгруппы булева подмножества S : V4 -> bool (содержит v_id и замкнута относительно v4_mul) |
| `H_id` | Definition | тривиальная подгруппа {id} в V4 |
| `H_sig` | Definition | двухэлементная подгруппа {id, sigma} в V4 |
| `H_tau` | Definition | двухэлементная подгруппа {id, tau} в V4 |
| `H_st` | Definition | двухэлементная подгруппа {id, sigma·tau} в V4 |
| `H_all` | Definition | полная подгруппа V4 |
| `same` | Definition | поточечное равенство булевых подмножеств V4 |
| `five_are_subgroups` | Lemma | все пять выделенных подмножеств H_id, H_sig, H_tau, H_st, H_all являются подгруппами V4 |
| `subgroup_same` | Lemma | перенос свойства подгруппы вдоль поточечного равенства same |
| `v4_subgroups_exactly_five` | Theorem | ★ исчерпывающая классификация: подгрупп в V4 ровно пять |
| `Fix` | Definition | неподвижное подмножество Fix S в E относительно булева набора симметрий S |
| `FixP` | Definition | неподвижное подмножество FixP S в E относительно пропозиционального набора симметрий S |
| `Stab` | Definition | стабилизатор Stab K в V4 подмножества K поля E |
| `P_E` | Definition | координатный предикат всего поля E |
| `P_Q3` | Definition | координатный предикат подполя Q[√3] (c1 = 0 и c3 = 0) |
| `P_Q2` | Definition | координатный предикат подполя Q[√2] (c2 = 0 и c3 = 0) |
| `P_Q6` | Definition | координатный предикат подполя Q[√6] (c1 = 0 и c2 = 0) |
| `P_Q` | Definition | координатный предикат базового поля Q (c1 = c2 = c3 = 0) |
| `Fix_same` | Lemma | инвариантность неподвижного множества Fix относительно поточечного равенства подгрупп |
| `fixed_id` | Lemma | тождественная симметрия v_id оставляет неподвижным каждый элемент E |
| `Fix_H_id` | Lemma | неподвижное множество тривиальной подгруппы H_id совпадает со всем E |
| `Fix_H_sig` | Lemma | неподвижное множество подгруппы H_sig совпадает с Q[√3] |
| `Fix_H_tau` | Lemma | неподвижное множество подгруппы H_tau совпадает с Q[√2] |
| `Fix_H_st` | Lemma | неподвижное множество подгруппы H_st совпадает с Q[√6] |
| `Fix_H_all` | Lemma | неподвижное множество всей группы V4 совпадает с Q |
| `Fix_antitone` | Lemma | антимонотонность Fix: большей системе симметрий отвечает меньшее неподвижное множество |
| `sig_moves_r2` | Lemma | автоморфизм sigma сдвигает √2 |
| `st_moves_r2` | Lemma | автоморфизм sigma·tau сдвигает √2 |
| `tau_moves_r3` | Lemma | автоморфизм tau сдвигает √3 |
| `st_moves_r3` | Lemma | автоморфизм sigma·tau сдвигает √3 |
| `sig_moves_r6` | Lemma | автоморфизм sigma сдвигает √6 |
| `tau_moves_r6` | Lemma | автоморфизм tau сдвигает √6 |
| `r3_in_Q3` | Lemma | образующий √3 принадлежит координатному подполю P_Q3 |
| `r2_in_Q2` | Lemma | образующий √2 принадлежит координатному подполю P_Q2 |
| `r6_in_Q6` | Lemma | образующий √6 принадлежит координатному подполю P_Q6 |
| `Stab_Fix` | Theorem | ★ первое тождество замыкания Галуа: Stab(Fix S) = S для всякой подгруппы S в V4 |
| `galois_inclusion_reversing` | Theorem | ★ двустороннее обращение включений: S ⊆ S' равносильно Fix S' ⊆ Fix S для подгрупп V4 |
| `galois_map_injective` | Corollary | инъективность отображения Fix на подгруппах V4 |
| `galois_links_strict` | Theorem | строгость всех шести рёбер решётки промежуточных полей со свидетелями √2, √3, √6 |
| `Q_subalgebra` | Definition | предикат Q-подалгебры в E (согласованность с Eeq, содержание Q, замкнутость по + и ·) |
| `fixed_by_endo_subalgebra` | Lemma | множество неподвижных точек любого Q-эндоморфизма образует Q-подалгебру |
| `fixed_by_inv` | Lemma | неподвижность ненулевого элемента при Q-эндоморфизме сохраняется при взятии обратного |
| `Fix_is_subfield` | Theorem | ★ для любого S неподвижное множество Fix S является Q-подполем в E (замкнуто и по обратным) |
| `K_unscale` | Lemma | замкнутость Q-подалгебры K относительно деления на ненулевое рациональное число |
| `K_all` | Lemma | Q-подалгебра K, содержащая √2 и √3, совпадает со всем полем E |
| `K_r6` | Lemma | из принадлежности √2 и √3 подалгебре K следует принадлежность √6 |
| `K_r3_from` | Lemma | из принадлежности √2 и √6 подалгебре K следует принадлежность √3 = (1/2)·√2·√6 |
| `K_r2_from` | Lemma | из принадлежности √3 и √6 подалгебре K следует принадлежность √2 = (1/3)·√3·√6 |
| `K_only2` | Lemma | если в K лежит √2, но не лежит √3, то все элементы K лежат в Q[√2] |
| `K_only3` | Lemma | если в K лежит √3, но не лежит √2, то все элементы K лежат в Q[√3] |
| `K_only6` | Lemma | если в K лежит √6, но не лежит √2, то все элементы K лежат в Q[√6] |
| `K_pair_23` | Lemma | возведение в квадрат элемента b·√2 + c·√3 ∈ K с b, c ≠ 0 доставляет √6 ∈ K |
| `K_pair_26` | Lemma | возведение в квадрат элемента b·√2 + k·√6 ∈ K с b, k ≠ 0 доставляет √3 ∈ K |
| `K_pair_36` | Lemma | возведение в квадрат элемента c·√3 + k·√6 ∈ K с c, k ≠ 0 доставляет √2 ∈ K |
| `K_none` | Lemma | если ни один из √2, √3, √6 не лежит в K, то K содержится в Q |
| `K_has_Q2` | Lemma | если √2 ∈ K, то K содержит всё подполе Q[√2] |
| `K_has_Q3` | Lemma | если √3 ∈ K, то K содержит всё подполе Q[√3] |
| `K_has_Q6` | Lemma | если √6 ∈ K, то K содержит всё подполе Q[√6] |
| `K_has_Q` | Lemma | всякая Q-подалгебра K содержит базовое поле Q |
| `intermediate_classification` | Theorem | ★ всякая Q-подалгебра K с решённой принадлежностью √2, √3, √6 совпадает с одним из пяти Fix H |
| `intermediate_closed` | Theorem | ★ автоматическая замкнутость такой подалгебры по обратным и второе тождество Галуа Fix(Stab K) = K |
| `galois_correspondence_Q23` | Theorem | ★★ полный свод соответствия Галуа для Q[√2, √3]/Q: группа V4, 5 подгрупп, Stab(Fix S) = S, обращение включений и Fix(Stab K) = K |

**Key lemmas (deep):**

- **`Stab_Fix`** - Доказывает для всякой булевой подгруппы S : V4 -> bool точное совпадение Stab(Fix S) g <-> S g = true, используя классификацию v4_subgroups_exactly_five и явные сдвигаемые свидетели r2, r3, r6. _(galois-correspondence, stabilizer, fixed-field, 0-axioms)_
- **`intermediate_classification`** - При явных посылках разрешимости (K r2 \/ ~ K r2), (K r3 \/ ~ K r3), (K r6 \/ ~ K r6) для произвольной Q-подалгебры K : E -> Prop доказывает через возведение в квадрат смешанных элементов (K_pair_23, K_pair_26, K_pair_36), что K обязана совпадать с одним из пяти неподвижных подполей Fix H_id, Fix H_sig, Fix H_tau, Fix H_st или Fix H_all. _(intermediate-subfields, constructive-decidability, biquadratic-lattice, 0-axioms)_
- **`intermediate_closed`** - Выводит из intermediate_classification и Fix_is_subfield, что всякая Q-подалгебра K между Q и E (с решённым вхождением r2, r3, r6) автоматически замкнута относительно обращения ненулевых элементов и удовлетворяет двойственному тождеству FixP(Stab K) <-> K. _(galois-closure, subalgebra-is-field, V4, 0-axioms)_

**Uniqueness - score 3 (new-framing).** Полное двустороннее соответствие Галуа Stab(Fix S) = S и Fix(Stab K) = K для Q[√2, √3]/Q с честной конструктивной посылкой 3-битной разрешимости вхождения образующих √2, √3, √6 в промежуточную подалгебру.
> _Caveat:_ Соответствие Галуа для биквадратичного расширения Q(√2, √3) с группой V_4 — классический модельный пример. В теоремах intermediate_classification и intermediate_closed посылкой стоят дизъюнкции (K r2 \/ ~ K r2), (K r3 \/ ~ K r3), (K r6 \/ ~ K r6), заменяющие закон исключённого третьего для произвольного предиката K : E -> Prop; общая основная теорема теории Галуа для произвольных конечных расширений Галуа не формализована.

---

## #1951 - `src/algebra/IrreducibilityQ.v` - score 2 (methods)

**True polynomial irreducibility over Q[x], degree-2/3 root criterion, nth-root test, and degree-4 boundary**

- **Topic.** Defines polynomial multiplication poly_mul and true irreducibility irreducible_Q (requiring nonzero leading coefficient lead_nz and non-factorizability into degree >= 1 factors), exposing why raw list length poly_degree fails under trailing zeros. Proves the iff between irreducibility and rootlessness in degrees 2 and 3, derives irrationality of sqrt(2), sqrt(3), sqrt(5), cbrt(2) uniformly from Q_nth_root_integer, proves irreducibility of x^2-2, x^3-2, x^2-x-1, and refutes the rootless criterion in degree 4 via x^4 - 4.
- **Role.** Audit and algebraic backbone for Chapter XI.1-XI.2: replaces syntactic list-length proxies in FieldExtension.v with genuine polynomial factorization over Q[x], reused by QuadraticTower.v and SturmClosureAlgebraic.v.
- **Counts.** Qed 33 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Lia, ZArith, Znumtheory, List, Lqa, Setoid, Morphisms, Qcanon; ToS: algebra.FieldExtension; ToS: algebra.RationalRootTest; ToS: analysis.Sqrt2Irrational; ToS: stdlib.CubicRoleLimit; ToS: stdlib.GoldenFibonacci
- **E/R/R.** _Elements:_ Coefficient lists p : list Q (low-to-high degree), rational powers qpow r n, reference polynomials sqrt2_poly, cbrt2_poly, golden_poly, and quartic [-4; 0; 0; 0; 1]. _Roles:_ lead_nz as the canonical degree guard excluding trailing-zero padding; irreducible_Q as genuine multiplicative indivisibility; Q_nth_root_integer as uniform irrationality oracle. _Rules:_ Degree additivity factor_degrees under lead_nz; degree <= 3 split forces a degree-1 factor (hence a rational root); degree 4 splits as 2 + 2 without rational roots. _P4:_ Polynomials and divisibility tests operate on finite Q-lists and integer gcd/root bounds; irrationality is certified as absence of rational roots rather than construction of Dedekind cuts.
- **Classical counterpart.** Irreducibility of degree-2 and degree-3 polynomials over Q[x] via absence of rational roots, the rational nth-root theorem (from Gauss's lemma), and the classic degree-4 counterexample x^4 - 4 = (x^2 - 2)(x^2 + 2) having no rational roots yet being reducible. Also audits the representation pitfall of list-based polynomials where trailing zeros inflate raw list length.
- **Tags.** algebra, irreducibility, rational-root-test, polynomials, counterexample, 0-axioms
- **Notes.** Счёт Qed совпадает со строкой STATUS в конце файла (33 Qed, 0 Admitted, 0 axioms). По pa-all.tsv все 39 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 01, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (39):**

| name | kind | role |
|---|---|---|
| `poly_degree_any_four` | Lemma | демонстрация ловушки представления: всякий список длины 4 имеет poly_degree = 3 независимо от корней |
| `degree3_list_with_rational_root` | Lemma | пример списка длины 4 (моном x^3) с poly_degree = 3 и рациональным корнем 0 |
| `poly_degree_trailing_zero` | Lemma | пример: приписывание старшего нуля к x^2 - 2 меняет poly_degree с 2 на 3 без изменения функции |
| `poly_mul` | Fixpoint | умножение многочленов над Q в списочном представлении коэффициентов |
| `eval_poly_mul` | Lemma | гомоморфность вычисления значения многочлена: (p·q)(x) == p(x)·q(x) |
| `length_poly_add` | Lemma | длина суммы списков коэффициентов равна максимуму длин слагаемых |
| `length_poly_scale` | Lemma | сохранение длины списка коэффициентов при умножении на скаляр |
| `length_poly_mul` | Lemma | формула длины произведения непустых списков коэффициентов: len p + len q - 1 |
| `eval_Forall2` | Lemma | совпадение значений покоэффициентно равных (Forall2 Qeq) многочленов |
| `lead_nz` | Definition | условие ненулевого старшего коэффициента списка ~ (last p 0 == 0) |
| `reducible_Q` | Definition | определение приводимости многочлена над Q: разложение в произведение двух факторов степени >= 1 с lead_nz |
| `irreducible_Q` | Definition | определение неприводимости многочлена над Q: lead_nz, степень >= 1 и отсутствие разложения reducible_Q |
| `factor_degrees` | Lemma | аддитивность степеней deg p = deg f + deg g и мультипликативность значений при разложении p = f·g |
| `linear_has_root` | Lemma | всякий многочлен первой степени b + a·x с a ≠ 0 имеет рациональный корень -b/a |
| `one_nz` | Lemma | лемма невырожденности 1 ≠ 0 в Q |
| `no_root_irreducible_deg23` | Theorem | ★ многочлен степени 2 или 3 с ненулевым старшим коэффициентом и без рациональных корней неприводим над Q |
| `quadratic_irreducible_iff_no_root` | Theorem | ★ для квадратного трёхчлена неприводимость над Q равносильна отсутствию рациональных корней |
| `cubic_irreducible_iff_no_root` | Theorem | ★ для кубического многочлена неприводимость над Q равносильна отсутствию рациональных корней |
| `qpow` | Fixpoint | целая неотрицательная степень рационального числа |
| `qpow_comp` | Lemma | согласованность возведения в степень qpow с равенством Qeq |
| `frac_times_den` | Lemma | сокращение знаменателя дроби (p # d) при умножении на d |
| `qpow_frac` | Lemma | формула n-й степени несократимой записи дроби через zpow |
| `zpow_1` | Lemma | единица в любой натуральной степени zpow равна 1 |
| `Q_nth_root_integer` | Theorem | ★ следствие теста рациональных корней: если r^(k+1) равно целому m, то r — целое число и m = z^(k+1) |
| `no_int_square` | Lemma | целое число в интервалах (1, 4) и (4, 9) не является квадратом целого числа |
| `sqrt2_from_test` | Theorem | вывод отсутствия рационального корня у r^2 = 2 из общего теста Q_nth_root_integer |
| `sqrt3_from_test` | Theorem | вывод отсутствия рационального корня у r^2 = 3 из общего теста Q_nth_root_integer |
| `sqrt5_from_test` | Theorem | вывод отсутствия рационального корня у r^2 = 5 из общего теста Q_nth_root_integer |
| `cbrt2_from_test` | Theorem | вывод отсутствия рационального корня у r^3 = 2 из общего теста Q_nth_root_integer |
| `cube_test_from_general` | Lemma | вывод прежнего кубического взаимно-простого теста из общей леммы Гаусса |
| `sqrt2_poly_no_root` | Theorem | отсутствие рациональных корней у многочлена x^2 - 2 |
| `cbrt2_poly_no_root` | Theorem | отсутствие рациональных корней у многочлена x^3 - 2 |
| `sqrt2_poly_irreducible` | Theorem | ★ неприводимость многочлена x^2 - 2 степени 2 над Q |
| `cbrt2_poly_irreducible` | Theorem | ★ неприводимость многочлена x^3 - 2 степени 3 над Q |
| `golden_poly` | Definition | многочлен золотого сечения x^2 - x - 1 |
| `golden_poly_at_x` | Lemma | тождество вычисления golden_poly в точке x |
| `golden_poly_irreducible` | Theorem | ★ неприводимость многочлена золотого сечения x^2 - x - 1 над Q |
| `quartic_no_root_but_reducible` | Theorem | ★ многочлен x^4 - 4 не имеет рациональных корней, но приводим над Q как (x^2 - 2)(x^2 + 2) |
| `no_root_criterion_fails_at_degree_4` | Theorem | ★ опровержение корневого критерия неприводимости при степени 4 |

**Key lemmas (deep):**

- **`cubic_irreducible_iff_no_root`** - Доказывает для любого кубического многочлена [c0; c1; c2; c3] с ~ c3 == 0 двустороннюю равносильность настоящей неприводимости irreducible_Q и отсутствия рациональных корней: разложение степени 3 = deg f + deg g вынуждает один из множителей иметь степень 1 и корень -b/a. _(irreducibility, cubic-polynomial, Q-polynomials, 0-axioms)_
- **`Q_nth_root_integer`** - Из общей леммы Гаусса RationalRootTest.gauss_coprime_power выводит единый критерий целочисленности корня k-й степени из целого числа m в Q, единообразно закрывая иррациональность √2, √3, √5 и ∛2 без отдельных ад-хок спусков по чётности. _(rational-root-test, gauss-lemma, irrationality, 0-axioms)_
- **`no_root_criterion_fails_at_degree_4`** - Предъявляет явный многочлен четвёртой степени x^4 - 4 с lead_nz и без рациональных корней, распадающийся на квадратичные множители (x^2 - 2)(x^2 + 2), фиксируя точную границу применимости корневого признака неприводимости. _(counterexample, degree-4, boundary, 0-axioms)_

**Uniqueness - score 2 (methods).** Честная формализация приводимости и неприводимости над Q[x] с явной защитой lead_nz от хвостовых нулей списочного представления, единым тестом корней n-й степени и границей на степени 4.
> _Caveat:_ Все доказанные теоремы (корневой критерий неприводимости для степеней 2 и 3, целочисленность рациональных корней из целых чисел, контрпример x^4 - 4) — стандартная классическая алгебра. Общая факторизация Кронекера и критерий Эйзенштейна для степеней >= 4 находятся в KroneckerTowerQuintic.v и SturmClosureAlgebraic.v.

---

## #1952 - `src/algebra/NormTowerUnits.v` - score 4 (synthesis+observation)

**Units of the 1-2-4-8 norm tower over Q, SO(2,Q) eigenvalue ElementZ gate, order-3 vs order-5 quaternion rotations, and octonion Moufang loop**

- **Topic.** Unifies the unit spheres N(x)=1 across all four Hurwitz dimensions over Q: {+-1} in dim 1; abelian group SO(2,Q) ~= unit rung-2 pairs in dim 2, coupled with the 2x2 traceless symmetric matrix [[eps,del],[del,-eps]] whose rational eigenvalue existence is proved equivalent to ElementZ(4(eps^2+del^2)) (decidable on Z) and to rational circle normalization; non-abelian unit quaternion group in dim 4 with explicit order-3 rotation qhalf = (1/2,1/2,1/2,1/2) and impossibility of any order-5 rational quaternion rotation via the golden-ratio polynomial; and non-associative unit octonion Moufang loop in dim 8.
- **Role.** Cross-chapter synthesis bridging Chapters VI/VIII/XI: connects TwoSquares.v, HurwitzTheorem.v, Quaternion.v, MenuMatrix.v, and Irrationality.ElementZ into a single ladder of norm-1 symmetries and rational-vs-role-limit gates.
- **Counts.** Qed 62 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Lia, Lqa, ZArith; ToS: stdlib.HurwitzTower; ToS: stdlib.RationalQuaternions; ToS: geometry.QuaternionRotation; ToS: stdlib.RationalRotationGroup; ToS: foundation.H1ConstructivityDecidable; ToS: foundation.DiscriminantCompleteEigenvalue; ToS: algebra.GapPythagoreanBoundary
- **E/R/R.** _Elements:_ Rationals a in Q, 2x2 rational matrices Mat2 and circle pairs (x,y), rational quaternions H (including qhalf = (1/2,1/2,1/2,1/2)), and 8-coordinate rational octonions O8. _Roles:_ SO2Q / Hunit / Ounit as norm-preserving symmetry carriers at rungs 2, 4, 8; gap_matrix [[eps,del],[del,-eps]] as spectral probe whose rationality is gated by ElementZ; P5(a,\|v\|^2) as the 5-fold rotation obstruction. _Rules:_ Ladder of algebraic loss across 1-2-4-8: finite {+-1} -> infinite abelian group SO(2,Q) -> non-abelian group Hunit (admitting order-3 conjugation action but forbidding order 5 over Q because x^2=x+1 has no Q-root) -> non-associative Moufang loop Ounit. _P4:_ Whether a 2x2 integer interaction matrix [[eps,del],[del,-eps]] possesses an actual rational eigenvalue (Element) or only a role-limit quadratic surd is algorithmically decidable via gap_matrix_eigenvalue_decidable_Z; similarly, 5-fold spatial rotation is blocked over Q by the absence of the golden Element.
- **Classical counterpart.** Hurwitz normed composition algebras in dimensions 1, 2, 4, 8 over Q (units {+-1}, rational circle group SO(2,Q), unit rational quaternions with crystallographic rotation orders vs forbidden order 5, and unit rational octonions forming a non-associative Moufang loop), together with the 2x2 traceless symmetric eigenvalue criterion det/discriminant squareness.
- **Tags.** algebra, hurwitz-tower, SO2Q, quaternions, octonions, moufang-loop, ElementZ, golden-ratio, 0-axioms
- **Notes.** Счёт Qed совпадает со строкой STATUS в конце файла (62 Qed, 0 Admitted, 0 axioms). По pa-all.tsv все 88 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 01, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (88):**

| name | kind | role |
|---|---|---|
| `ntu_sq_nonneg` | Lemma | неотрицательность квадрата любого рационального числа |
| `ntu_sq_pos` | Lemma | строгая положительность квадрата ненулевого рационального числа |
| `unit_one_closed` | Lemma | замкнутость единичной сферы размерности 1 (a^2 = 1) относительно умножения |
| `unit_one_is_pm1` | Lemma | единичные элементы одномерной нормы над Q исчерпываются ±1 |
| `Mat2` | Record | запись рациональной матрицы 2×2 |
| `Mat2_eq` | Definition | покоординатное рациональное равенство матриц 2×2 |
| `Mat2_mul` | Definition | умножение рациональных матриц 2×2 |
| `Mat2_id` | Definition | единичная матрица 2×2 |
| `Mat2_transpose` | Definition | транспонирование матрицы 2×2 |
| `Mat2_tr` | Definition | след рациональной матрицы 2×2 |
| `Mat2_det` | Definition | определитель рациональной матрицы 2×2 |
| `SO2Q` | Definition | предикат принадлежности матрицы группе собственных ортогональных поворотов SO(2, Q) |
| `rot` | Definition | матрица плоского поворота [[x, -y], [y, x]] по паре (x, y) |
| `unit2` | Definition | условие единичной двумерной нормы x^2 + y^2 == 1 |
| `SO2Q_char` | Lemma | покоординатная характеризация матриц из SO(2, Q): a^2 + c^2 = 1, d = a, b = -c |
| `SO2Q_iff_unit_of_rung2` | Theorem | ★ матрица лежит в SO(2, Q) тогда и только тогда, когда она есть rot(x, y) для единичного элемента этажа 2 |
| `SO2Q_rot_iff` | Lemma | матрица rot z лежит в SO(2, Q) тогда и только тогда, когда z единичен |
| `SO2Q_is_rot` | Corollary | всякая матрица из SO(2, Q) представляется матрицей поворота единичной пары |
| `rot_mul` | Theorem | ★ изоморфизм умножения: произведение матриц поворота совпадает с композицией rcompose этажа 2 |
| `Mat2_mul_assoc` | Lemma | ассоциативность умножения матриц 2×2 |
| `Mat2_mul_id_l` | Lemma | нейтральность Mat2_id слева |
| `Mat2_mul_id_r` | Lemma | нейтральность Mat2_id справа |
| `SO2Q_mul_closed` | Theorem | замкнутость SO(2, Q) относительно умножения матриц |
| `SO2Q_id` | Lemma | принадлежность единичной матрицы группе SO(2, Q) |
| `SO2Q_transpose_inverse` | Theorem | обратимость матрицы из SO(2, Q) через транспонирование |
| `SO2Q_commutative` | Theorem | коммутативность группы поворотов SO(2, Q) |
| `SO2Q_group` | Theorem | ★ сводная теорема: SO(2, Q) образует коммутативную группу |
| `rot_345_SO2Q` | Lemma | пифагорова точка (3/5, 4/5) задаёт матрицу из SO(2, Q) |
| `Mat2_eigen` | Definition | определение рационального собственного значения матрицы 2×2 с ненулевым собственным вектором |
| `eig_vec1` | Lemma | построение собственного вектора (b, lam - a) по корню характеристического многочлена при ненулевом слагаемом |
| `eig_vec2` | Lemma | построение собственного вектора (lam - d, c) в вырожденном случае b = 0, lam = a |
| `eigenvalue_iff_charpoly_root` | Theorem | ★ число lam есть собственное значение матрицы 2×2 тогда и только тогда, когда оно зануляет x^2 - tr(A)x + det(A) |
| `gap_matrix` | Definition | бесследовая симметричная матрица зазора [[eps, del], [del, -eps]] |
| `gap_matrix_tr_det` | Lemma | совпадение следа и определителя gap_matrix с функциями gap_tr и gap_det из MenuMatrix.v |
| `gap_matrix_eigenvalue_iff` | Theorem | равносильность существования собственного значения gap_matrix предикату has_rat_eig |
| `gap_disc_Z_bridge` | Lemma | мост между рациональным дискриминантом discQ и целочисленным gap_disc на целых параметрах |
| `gap_eig_iff_elementZ` | Theorem | ★★ для целых (eps, del) рациональное собственное значение существует тогда и только тогда, когда выполнено ElementZ (4(eps^2 + del^2)) |
| `gap_eig_decidable_Z` | Corollary | ★ алгоритмическая разрешимость has_rat_eig для целых параметров (eps, del) |
| `gap_matrix_eigenvalue_decidable_Z` | Corollary | ★ алгоритмическая разрешимость существования рационального собственного значения у целочисленной матрицы [[eps, del], [del, -eps]] |
| `gap_eig_iff_rational_circle_point` | Theorem | для ненулевых (eps, del) рациональное собственное значение равносильно нормируемости направления в рациональную точку окружности |
| `gap_matrix_gate` | Theorem | ★ матричный критерий зазора: спектр [[eps, del], [del, -eps]] лежит в Q тогда и только тогда, когда (eps, del) кратно единичной паре из SO(2, Q) |
| `qnorm4_is_Hnorm2` | Lemma | совпадение четырёхмерной нормы qnorm4 и кватернионной нормы Hnorm2 |
| `Hunit` | Definition | предикат единичного рационального кватерниона Hnorm2 q == 1 |
| `Hconj_mul_left` | Lemma | тождество Hconj a · a = (Hnorm2 a, 0, 0, 0) для кватернионов |
| `unit_quaternions_form_group` | Theorem | ★ единичные рациональные кватернионы образуют некоммутативную группу с обратным Hconj |
| `qhalf_sq` | Lemma | формула квадрата кватерниона Гурвица qhalf = (1/2, 1/2, 1/2, 1/2) |
| `qhalf_pow6` | Lemma | шестая степень кватерниона qhalf равна 1 |
| `qhalf_cube_not_one` | Lemma | куб кватерниона qhalf равен -1, а не 1 (сам кватернион имеет порядок 6, а не 3) |
| `qhalf_action_formula` | Theorem | ★ сопряжение кватернионом qhalf циклически переставляет мнимые координаты (w, x, y, z) ↦ (w, z, x, y) |
| `conjugate_action_Heq` | Lemma | согласованность действия сопряжением conjugate_action с равенством Heq |
| `qhalf_action_not_id` | Lemma | действие сопряжением кватернионом qhalf нетривиально (сдвигает qi) |
| `qhalf_action_order3_all` | Theorem | троекратное сопряжение кватернионом qhalf тождественно на всём H |
| `qhalf_rotation_has_order_3` | Theorem | ★ единичный рациональный кватернион qhalf задаёт пространственный поворот точного порядка 3 |
| `Hpow5` | Definition | пятая степень рационального кватерниона |
| `P5` | Definition | однородный многочлен 5a^4 - 10a^2·n + n^2 векторной части пятой степени кватерниона |
| `pow5_vector_part` | Lemma | разложение мнимой части q^5 в произведение P5(a, \|v\|^2) на векторную часть v |
| `P5_zero_gives_golden` | Lemma | нуль формы P5(a, n) при n > 0 доставляет рациональный корень золотого уравнения g^2 = g + 1 |
| `order5_quaternion_forces_golden` | Theorem | нескалярный кватернион с вещественной пятой степенью вынуждал бы рациональное золотое сечение |
| `no_rational_quaternion_of_order5` | Theorem | ★★ запрет порядка 5: если q^5 скалярен у рационального кватерниона q, то и сам q скалярен (поворот тождествен) |
| `pow5_scalar_part` | Lemma | явная формула скалярной части пятой степени кватерниона |
| `q_pow5_one` | Lemma | единственность рационального корня уравнения a^5 == 1 (только a == 1) |
| `rational_quaternion_pow5_one` | Theorem | ★ среди рациональных кватернионов нет элементов порядка 5: q^5 = 1 влечёт q = 1 |
| `O8` | Record | запись восьмикоординатного рационального октониона |
| `Oeq` | Definition | покоординатное рациональное равенство октонионов |
| `Omul` | Definition | билинейное умножение октонионов по восьми квадратичным формам теоремы Дегена — Грейвса |
| `Onorm` | Definition | евклидова норма суммы восьми квадратов на O8 |
| `Oconj` | Definition | сопряжение октониона (обращение знаков семи мнимых координат) |
| `Oscale` | Definition | умножение октониона на рациональный скаляр |
| `Oone` | Definition | единичный октонион (1, 0, ..., 0) |
| `oe2` | Definition | базисный мнимый октонион e_2 |
| `oe3` | Definition | базисный мнимый октонион e_3 |
| `oe5` | Definition | базисный мнимый октонион e_5 |
| `Ounit` | Definition | предикат единичного рационального октониона Onorm a == 1 |
| `Onorm_mult` | Theorem | мультипликативность восьмимерной нормы Onorm(a·b) = Onorm(a)·Onorm(b) |
| `Omul_one_l` | Lemma | нейтральность единичного октониона слева |
| `Omul_one_r` | Lemma | нейтральность единичного октониона справа |
| `oe_units` | Lemma | единичность базисных мнимых октонионов oe2, oe3, oe5 |
| `octonion_not_associative` | Theorem | ★ неассоциативность единичных октонионов: (oe2 · oe3) · oe5 ≠ oe2 · (oe3 · oe5) |
| `Oconj_cancel_l` | Theorem | левое сокращение с сопряжённым октонионом conj(a)·(a·b) = N(a)·b |
| `Oconj_cancel_r` | Theorem | правое сокращение с сопряжённым октонионом (b·a)·conj(a) = N(a)·b |
| `O_alt_l` | Theorem | левая альтернативность умножения октонионов (a·a)·b = a·(a·b) |
| `O_alt_r` | Theorem | правая альтернативность умножения октонионов (b·a)·a = b·(a·a) |
| `O_moufang` | Theorem | ★ тождество Муфанг z·(x·(z·y)) = ((z·x)·z)·y на рациональных октонионах |
| `Onorm_conj` | Lemma | сохранение нормы октониона при сопряжении |
| `Oscale_unit` | Lemma | умножение на норму единичного октониона не меняет элемент |
| `unit_octonions_moufang_loop` | Theorem | ★ единичные рациональные октонионы образуют неассоциативную петлю Муфанг с двусторонним обратным Oconj |
| `qi_qj_units` | Lemma | единичность кватернионных образующих qi и qj (свидетели некоммутативности на этаже 4) |
| `norm_tower_units_ladder` | Theorem | ★★ сводная лестница единиц башни норм 1-2-4-8: {±1}, абелева SO(2,Q), неабелева группа Hunit и неассоциативная петля Муфанг Ounit |

**Key lemmas (deep):**

- **`gap_eig_iff_elementZ`** - Связывает спектральную задачу бесследовой симметричной матрицы 2×2 с онтологическим предикатом ElementZ из Irrationality.v: для целых (eps, del) рациональное собственное значение существует тогда и только тогда, когда 4(eps^2 + del^2) есть точный квадрат (ElementZ), что немедленно даёт разрешающую процедуру gap_matrix_eigenvalue_decidable_Z. _(eigenvalues, ElementZ, role-limit-gate, decidability, 0-axioms)_
- **`no_rational_quaternion_of_order5`** - Вычисляет векторную часть пятой степени кватерниона q^5 как P5(a, \|v\|^2)·v, где P5(a, n) = 5a^4 - 10a^2·n + n^2, и показывает, что нетривиальный поворот порядка, делящего 5, доставил бы рациональный корень многочлена золотого сечения x^2 - x - 1, противоречащий golden_poly_irreducible. _(quaternions, crystallographic-restriction, golden-ratio, order-5-impossibility, 0-axioms)_
- **`unit_octonions_moufang_loop`** - Доказывает на восьмикоординатных рациональных октонионах замкнутость единичной сферы Onorm = 1, двустороннее сокращение с сопряжённым Oconj, левую и правую альтернативность, тождество Муфанг O_moufang и неассоциативность на тройке (oe2, oe3, oe5). _(octonions, moufang-loop, non-associative, hurwitz-1-2-4-8, 0-axioms)_
- **`norm_tower_units_ladder`** - Сводит все четыре этажа композиционных норм 1, 2, 4, 8 над Q в единую теорему ступенчатой потери свойств единичной сферы: конечная группа {±1} -> бесконечная коммутативная группа SO(2, Q) -> некоммутативная группа единичных кватернионов -> неассоциативная петля Муфанг единичных октонионов. _(hurwitz-ladder, norm-units, SO2Q, synthesis, 0-axioms)_

**Uniqueness - score 4 (synthesis+observation).** Единый безаксиомный синтез лестницы единиц норм 1–2–4–8 над Q (от {±1} и SO(2,Q) до кватернионных поворотов и петли Муфанг октонионов) и точного критерия рациональности спектра матрицы зазора 2×2 через разрешимый предикат ElementZ.
> _Caveat:_ Отдельные математические составляющие классические: башня Кэли — Диксона / Гурвица 1–2–4–8, теорема Муфанг для луп октонионов и кристаллографическое ограничение на конечные порядки рациональных кватернионных вращений (допустимы порядки 1, 2, 3, 4, 6, но не 5, так как cos(2π/5) иррационален). Полная классификация всех конечных подгрупп единичных рациональных кватернионов в файле не ставится целью.

---

## #1953 - `src/algebra/PermutationGroups.v` - score 2 (methods)

**Exhaustive S3, decidability-free non-solvability engine, and constructive A5 / S5 perfection and non-solvability**

- **Topic.** Certifies that GaloisGroup.v's six maps on {1,2,3} exhaust all permutations and are closed under composition; strengthens SolvableGroup.v by proving Perfect G -> NonAbelianFull G -> ~ Solvable G without decidable equality and exhibiting the trivial-group counterexample when NonAbelianFull is dropped; constructs S5 (120 elements) and A5 (60 elements) as genuine GroupStr instances via sig-types on 5-tuples, and proves by reflection + group engine that [A5,A5]=A5, [S5,S5]=A5, ~Solvable A5, and ~Solvable S5.
- **Role.** Concrete group-theoretic engine for Chapter XI (Abel-Ruffini), directly reused by KroneckerTowerQuintic.v (QuinticUnsolvable.v does not import it) to certify non-solvability of transitive subgroups generated by a 5-cycle and a transposition.
- **Counts.** Qed 49 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List, Lia, PeanoNat, Bool, Eqdep_dec; ToS: algebra.SolvableGroup; ToS: algebra.GaloisGroup
- **E/R/R.** _Elements:_ 6 permutations of {1,2,3} in s3_all; 5-point set Pt5 = {f0..f4}, 5-tuples Perm5, sig-types gT S5 (120 perms) and gT A5 (60 even perms), and formal derived subgroup derivedS H. _Roles:_ isperm and evenperm as decidable membership guards; derivedS as universal intersection of commutator-containing subgroups; A5sub as the stalling floor of S5's derived series. _Rules:_ Every element of A5 is a single commutator [a,b] in A5 (A5_all_commutators), hence [A5,A5]=A5; [S5,S5]=A5; derived_perfect_not_solvable blocks any abelian tower from reaching {id}. _P4:_ Group orders 6, 60, 120 and commutator perfection of A5 are decided by finite boolean exhaustion over Pt5^5 (vm_compute), while Eqdep_dec.UIP_dec on bool gives proof-irrelevant sig-type equality with 0 axioms.
- **Classical counterpart.** Symmetric and alternating groups S_3 (\|S_3\|=6) and A_5 < S_5 (\|S_5\|=120, \|A_5\|=60), perfection [A_5, A_5] = A_5, derived subgroup [S_5, S_5] = A_5, and non-solvability of A_5 and S_5 (the group-theoretic half of Abel-Ruffini). Removes the unused decidable-equality assumption from SolvableGroup.v's abstract obstruction theorem.
- **Tags.** algebra, permutation-groups, S3, A5, S5, solvable-groups, abel-ruffini, reflection, 0-axioms
- **Notes.** В файле 49 Qed и 4 прозрачных определения Defined (derivedS, unitGroup, PG, A5sub); строка STATUS в конце файла указывает 49 Qed, 0 Admitted, 0 axioms (локальные Hypothesis внутри Section выгружены в обычные импликации). По pa-all.tsv все 85 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 01, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (85):**

| name | kind | role |
|---|---|---|
| `s3_all` | Definition | список шести именованных перестановок трёх точек из GaloisGroup.v |
| `s3_image` | Definition | тройка образов (p 1, p 2, p 3) перестановки p |
| `s3_images` | Lemma | явный список шести троек образов для элементов s3_all |
| `s3_six_distinct` | Lemma | попарная различность шести расстановок списка s3_all (NoDup) |
| `s3_arrangements_complete` | Lemma | полнота списка s3_all: всякая биекция на {1, 2, 3} даёт одну из шести троек |
| `s3_closed` | Theorem | замкнутость шестиэлементного набора s3_all относительно композиции во всех точках nat |
| `s3_order_is_length` | Lemma | совпадение константы s3_order = 6 с длиной списка s3_all |
| `comm_closed` | Lemma | всякая подгруппа H содержит коммутаторы своих элементов |
| `derivedS` | Definition | производная подгруппа [H, H] как пересечение всех подгрупп, содержащих коммутаторы из H (Defined) |
| `derived_exists` | Theorem | существование производной подгруппы IsDerived G H (derivedS H) у всякой подгруппы |
| `perfect_nonabelian_not_solvable_nodec` | Theorem | ★ совершенная неабелева группа неразрешима — без посылки разрешимости равенства в группе |
| `derived_perfect_not_solvable` | Theorem | ★ если производная подгруппа D = [H, H] совершенна и нетривиальна, то H неразрешима (~ SolvableFrom G H) |
| `unitGroup` | Definition | одноэлементная группа на типе unit (Defined) |
| `unit_perfect` | Lemma | совершенность тривиальной одноэлементной группы |
| `unit_solvable` | Lemma | разрешимость тривиальной одноэлементной группы |
| `perfect_and_solvable_exists` | Theorem | существование совершенной и одновременно разрешимой группы (необходимость условия неабелевости) |
| `Pt5` | Inductive | индуктивный тип пяти точек {f0, f1, f2, f3, f4} |
| `eqF` | Definition | булево равенство точек типа Pt5 |
| `eqF_true` | Lemma | корректность булева равенства eqF: eqF a b = true влечёт a = b |
| `eqF_refl` | Lemma | рефлексивность булева равенства eqF |
| `Perm5` | Record | запись пятёрки образов отображения Pt5 -> Pt5 |
| `eqP` | Definition | булево покоординатное равенство пятёрок Perm5 |
| `eqP_true` | Lemma | корректность булева равенства eqP: eqP p q = true влечёт p = q |
| `eqP_refl` | Lemma | рефлексивность булева равенства eqP |
| `ap` | Definition | применение пятёрки Perm5 к точке из Pt5 |
| `cmp` | Definition | композиция пятёрок Perm5 |
| `idP` | Definition | тождественная пятёрка (f0, f1, f2, f3, f4) |
| `pre` | Definition | поиск прообраза точки j в пятёрке p |
| `invP` | Definition | обратная пятёрка образов для перестановки из Perm5 |
| `commP` | Definition | коммутатор a · b · a^{-1} · b^{-1} двух пятёрок Perm5 |
| `ap_cmp` | Lemma | согласованность применения ap с композицией cmp |
| `ap_id` | Lemma | тождественность применения idP на точках Pt5 |
| `cmp_assoc` | Lemma | ассоциативность композиции cmp на Perm5 |
| `cmp_id_l` | Lemma | нейтральность idP слева при композиции cmp |
| `cmp_id_r` | Lemma | нейтральность idP справа при композиции cmp |
| `isperm` | Definition | булев тест биективности пятёрки Perm5 (попарная различность пяти образов) |
| `nF` | Definition | номер точки Pt5 в диапазоне 0..4 |
| `gtF` | Definition | булево сравнение номеров точек для счёта инверсий |
| `oddp` | Definition | булева чётность числа инверсий пятёрки Perm5 (через сложение по модулю 2) |
| `evenperm` | Definition | булев тест чётной перестановки (isperm и чётное число инверсий) |
| `allF` | Definition | список всех пяти точек типа Pt5 |
| `allP` | Definition | полный список всех 5^5 = 3125 пятёрок типа Perm5 |
| `In_allF` | Lemma | всякая точка Pt5 входит в список allF |
| `In_allP` | Lemma | всякая пятёрка Perm5 входит в список allP |
| `nodup_b` | Fixpoint | булева проверка отсутствия повторов в списке элементов Perm5 |
| `nodup_b_NoDup` | Lemma | корректность булевой проверки nodup_b => NoDup |
| `okl` | Definition | подсписок пятёрок из allP, удовлетворяющих булеву фильтру ok |
| `ok_in` | Lemma | всякая пятёрка с ok p = true входит в отфильтрованный список okl |
| `in_ok` | Lemma | всякий элемент списка okl удовлетворяет ok p = true |
| `ok_cmp` | Lemma | замкнутость фильтра ok относительно композиции по проверенному на okl свойству |
| `inv_facts` | Lemma | замкнутость фильтра ok относительно invP и двустороннее сокращение обратного |
| `PermT` | Definition | сигма-тип элементов {p : Perm5 \| ok p = true} |
| `PermT_ext` | Lemma | экстенсиональность равенства в PermT по первой проекции (через UIP_dec для bool) |
| `Top` | Definition | умножение в подгруппе PermT |
| `Tid` | Definition | единица в подгруппе PermT |
| `Tinv` | Definition | обратный элемент в подгруппе PermT |
| `PG` | Definition | общая конструкция структуры GroupStr на конечном булевом подмножестве PermT (Defined) |
| `S5_cl` | Lemma | булева проверка замкнутости всех 120 перестановок S5 относительно композиции |
| `S5_inv` | Lemma | булева проверка замкнутости и обратимости всех 120 перестановок S5 |
| `S5` | Definition | симметрическая группа S5 как экземпляр GroupStr |
| `A5_cl` | Lemma | булева проверка замкнутости всех 60 чётных перестановок A5 относительно композиции |
| `A5_inv` | Lemma | булева проверка замкнутости и обратимости всех 60 чётных перестановок A5 |
| `A5` | Definition | знакопеременная группа A5 как экземпляр GroupStr |
| `S5_has_120_elements` | Theorem | ★ в группе S5 ровно 120 попарно различных перестановок |
| `A5_has_60_elements` | Theorem | ★ в группе A5 ровно 60 попарно различных чётных перестановок |
| `A5_all_commutators` | Lemma | булева проверка: каждый из 60 элементов A5 равен коммутатору двух элементов A5 |
| `even_is_commutator` | Lemma | всякая чётная перестановка пяти точек представима как коммутатор двух чётных перестановок |
| `A5_perfect` | Theorem | ★ совершенность знакопеременной группы A5: [A5, A5] = A5 |
| `c012` | Definition | тройной цикл (0 1 2) в Perm5 |
| `c013` | Definition | тройной цикл (0 1 3) в Perm5 |
| `t01` | Definition | транспозиция (0 1) в Perm5 |
| `mkA` | Definition | упаковка пятёрки с доказательством чётности в элемент gT A5 |
| `mkS` | Definition | упаковка пятёрки с доказательством перестановочности в элемент gT S5 |
| `A5_nonabelian` | Theorem | неабелевость группы A5 на некоммутирующих тройных циклах (0 1 2) и (0 1 3) |
| `A5_not_solvable` | Theorem | ★ неразрешимость знакопеременной группы A5 (~ Solvable A5) |
| `evenperm_isperm` | Lemma | всякая чётная перестановка является перестановкой |
| `A5sub` | Definition | знакопеременная группа A5 как подгруппа SubGrp внутри S5 (Defined) |
| `S5_comm_even` | Lemma | булева проверка чётности коммутатора любых двух перестановок из S5 |
| `lift_comm` | Lemma | всякая подгруппа S5, содержащая коммутаторы A5, содержит всю подгруппу A5sub |
| `A5sub_perfect` | Theorem | совершенность A5sub как подгруппы внутри S5: [A5sub, A5sub] = A5sub |
| `S5_derived_is_A5` | Theorem | ★ производная подгруппа всей группы S5 в точности равна A5sub |
| `A5sub_nontrivial` | Lemma | нетривиальность подгруппы A5sub в S5 (содержит цикл c012 ≠ id) |
| `S5_not_solvable` | Theorem | ★★ неразрешимость симметрической группы S5 (~ Solvable S5) |
| `S5_not_perfect` | Theorem | группа S5 не совершенна (транспозиция t01 не лежит в её производной подгруппе A5) |
| `quintic_group_engine` | Theorem | ★ сводная теорема группового ядра Абеля — Руффини для A5 и S5 |

**Key lemmas (deep):**

- **`perfect_nonabelian_not_solvable_nodec`** - Усиливает абстрактную теорему SolvableGroup.perfect_nonabelian_not_solvable, полностью снимая лишнюю посылку разрешимости равенства в группе G; необходимость посылки NonAbelianFull отдельно удостоверена контрпримером perfect_and_solvable_exists на одноэлементной группе. _(solvable-groups, perfect-groups, premise-audit, 0-axioms)_
- **`A5_perfect`** - Через конечную булеву проверку A5_all_commutators доказывает, что каждый из 60 элементов знакопеременной группы A5 уже является одиночным коммутатором двух элементов из A5, откуда A5 совпадает со своей производной подгруппой. _(A5, commutator-subgroup, reflection, 0-axioms)_
- **`S5_not_solvable`** - Устанавливает S5_derived_is_A5 ([S5, S5] = A5sub) и применяет шаг derived_perfect_not_solvable к совершенной нетривиальной подгруппе A5sub, получая ~ Solvable S5 за 0 аксиом. _(S5, abel-ruffini, non-solvable, 0-axioms)_

**Uniqueness - score 2 (methods).** Конструктивное построение S5 (120 элементов) и A5 (60 элементов) как настоящих групп с вычислительным доказательством [A5, A5] = A5, [S5, S5] = A5 и снятием посылки разрешимости равенства в абстрактном критерии неразрешимости.
> _Caveat:_ Неразрешимость A_5 и S_5 и совпадение [S_5, S_5] = A_5 — классическая теория групп. Модуль закрывает чисто групповую половину теоремы Абеля — Руффини на конечном типе из 5 точек.

---

## #1954 - `src/algebra/PrimeField.v` - score 2 (methods)

**Parametric prime field F_p for every prime p, Fermat inverse a^(p-2), and multiplicative order dividing p-1**

- **Topic.** Constructs F_p for arbitrary prime p (modular_arithmetic.is_prime p) in two dual presentations: as a setoid RingField.Field on nat with equality cong p and inverse a^(p-2) (Fp_field), and on canonical residues 0..p-1 with fp_add, fp_mul (Fp_residues_field). Proves absence of zero divisors, exact residue class representatives, existence and uniqueness of multiplicative order is_order p a k for p ∤ a, divisibility k | (p-1), and instantiates F5, F7 with cyclic unit groups.
- **Role.** General prime-characteristic field rung for Chapter XI: places F_p into the exact same RingField.Field record as Q and its algebraic extensions, while upgrading FiniteFieldFp.v from p=5,7 tables to all primes.
- **Counts.** Qed 59 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Arith, PeanoNat, Lia; ToS: stdlib.GroupTheory; ToS: stdlib.RingField; ToS: stdlib.Primes; ToS: numbertheory.EulerFermat; ToS: algebra.FiniteFieldFp
- **E/R/R.** _Elements:_ Natural numbers under modular congruence cong p a b (a mod p = b mod p), canonical residues 0..p-1, and exponents k in is_order p a k. _Roles:_ a^(p-2) as uniform constructive multiplicative inverse across all primes; least_pos_witness as L5 minimal-period extractor for multiplicative order. _Rules:_ Fermat congruence a^(p-1) = 1 (mod p) => a * a^(p-2) = 1 (mod p); Euclidean division of p-1 by the minimal period k forces k \| (p-1). _P4:_ Each F_p has finitely many residue classes 0..p-1 (Fp_exactly_p_classes), and multiplicative orders are bounded witnesses in 1..p-1 extracted by decidable search.
- **Classical counterpart.** Finite prime field F_p = Z / pZ for every prime p >= 2, Fermat's little theorem inverse a^(-1) = a^(p-2) mod p, and Lagrange's divisibility ord_p(a) \| (p - 1) in the multiplicative group F_p^*. Unifies FiniteFieldFp.v's hard-coded tables for p=5,7 into a single parametric Field instance over all primes.
- **Tags.** algebra, numbertheory, prime-field, fermat-little-theorem, multiplicative-order, finite-fields, 0-axioms
- **Notes.** Счёт Qed совпадает с шапкой файла (59 Qed, 0 Admitted, 0 axioms). По pa-all.tsv все 67 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 01, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (67):**

| name | kind | role |
|---|---|---|
| `cong` | Definition | сравнимость натуральных чисел по модулю p: a mod p = b mod p |
| `cong_refl` | Lemma | рефлексивность сравнимости cong p |
| `cong_sym` | Lemma | симметричность сравнимости cong p |
| `cong_trans` | Lemma | транзитивность сравнимости cong p |
| `cong_add` | Lemma | совместимость сложения со сравнимостью по модулю p |
| `cong_mul` | Lemma | совместимость умножения со сравнимостью по модулю p |
| `cong_pow` | Lemma | совместимость возведения в степень со сравнимостью по модулю p |
| `fp_opp` | Definition | противоположный представитель p - (a mod p) по модулю p |
| `cong_opp` | Lemma | совместимость операции fp_opp со сравнимостью по модулю p |
| `fp_opp_l` | Lemma | сравнимость суммы fp_opp p a + a с нулём по модулю p >= 1 |
| `fpc_add_assoc` | Lemma | ассоциативность сложения по модулю p |
| `fpc_add_0_l` | Lemma | нейтральность нуля слева по модулю p |
| `fpc_add_comm` | Lemma | коммутативность сложения по модулю p |
| `fpc_mul_assoc` | Lemma | ассоциативность умножения по модулю p |
| `fpc_mul_comm` | Lemma | коммутативность умножения по модулю p |
| `fpc_mul_1_l` | Lemma | нейтральность единицы слева при умножении по модулю p |
| `fpc_distr` | Lemma | дистрибутивность умножения относительно сложения по модулю p |
| `prime_ge_1` | Lemma | всякое простое число p удовлетворяет 1 <= p |
| `not_cong0_not_divides` | Lemma | несравнимость с нулём по модулю p влечёт неделимость на p |
| `Fp_fermat` | Theorem | малая теорема Ферма в записи сравнимости: a^(p-1) ≡ 1 (mod p) при простом p и a ≢ 0 |
| `fp_inv_r` | Theorem | ★ формула обратного класса по модулю простого p: a · a^(p-2) ≡ 1 (mod p) |
| `Fp_group` | Definition | аддитивная группа классов вычетов Z/pZ как экземпляр Group |
| `Fp_ring` | Definition | коммутативное кольцо классов вычетов Z/pZ при p >= 1 как экземпляр Ring |
| `Fp_field` | Definition | ★ простое поле F_p при произвольном простом p как экземпляр записи Field |
| `Fp_field_data` | Lemma | раскрытие компонент записи Fp_field (носитель nat, равенство cong p, обратный a^(p-2)) |
| `Fp_nontrivial` | Theorem | нетривиальность простого поля F_p: 0 ≢ 1 (mod p) |
| `Fp_no_zero_divisors` | Theorem | отсутствие делителей нуля по простому модулю p |
| `Fp_exactly_p_classes` | Theorem | ★ всякое натуральное число сравнимо по модулю p >= 1 ровно с одним каноническим вычетом 0..p-1 |
| `Fp_residues_distinct` | Theorem | попарная несравнимость различных канонических вычетов из 0..p-1 |
| `fp_add_class` | Lemma | согласованность операции на вычетах fp_add с обычным сложением по модулю p |
| `fp_mul_class` | Lemma | согласованность операции на вычетах fp_mul с обычным умножением по модулю p |
| `fp_add_comm` | Lemma | коммутативность сложения вычетов fp_add |
| `fp_mul_comm` | Lemma | коммутативность умножения вычетов fp_mul |
| `fp_add_assoc` | Lemma | ассоциативность сложения вычетов fp_add |
| `fp_mul_assoc` | Lemma | ассоциативность умножения вычетов fp_mul |
| `fp_distr` | Lemma | дистрибутивность умножения вычетов fp_mul относительно fp_add |
| `fp_add_0` | Lemma | нейтральность нуля слева для вычетов a < p |
| `fp_mul_1` | Lemma | нейтральность единицы слева для вычетов a < p |
| `fp_add_opp` | Lemma | противоположный вычет (p - a) mod p аннулирует a < p относительно fp_add |
| `zero_no_inverse_general` | Theorem | отсутствие мультипликативного обратного у нуля при всяком модуле p >= 2 |
| `residue_not_divisible` | Lemma | ненулевой канонический вычет 1 <= a <= p - 1 не делится на p |
| `Fp_has_inverses` | Theorem | формула (a^(p-2)) mod p удовлетворяет предикату обратимости вычетов has_inverses p |
| `Fp_inverse_in_range` | Theorem | обратный вычет (a^(p-2)) mod p сам лежит в диапазоне 1..p-1 |
| `Fp_residues_field` | Theorem | ★ сводная теорема полевых аксиом на канонических вычетах 0..p-1 для любого простого p |
| `is_order` | Definition | определение мультипликативного порядка элемента a по модулю p как наименьшего k >= 1 с a^k mod p = 1 |
| `pow_mul_mod_one` | Lemma | возведение сравнения a^k mod p = 1 в кратную степень k·q |
| `order_divides_exponent` | Theorem | всякий показатель n с a^n mod p = 1 делится на мультипликативный порядок k |
| `order_pow_one_iff` | Theorem | ★ двусторонний критерий: a^n mod p = 1 тогда и только тогда, когда порядок k делит n |
| `order_divides_p_minus_1` | Theorem | ★ мультипликативный порядок не делящегося на простое p числа делит p - 1 |
| `order_unique` | Lemma | единственность мультипликативного порядка элемента по модулю p |
| `least_pos_witness` | Lemma | извлечение наименьшего положительного свидетеля разрешимого свойства на отрезке 1..m |
| `order_exists_and_divides` | Theorem | ★ у всякого числа, не кратного простому p, существует мультипликативный порядок, делящий p - 1 |
| `residue_order_divides` | Corollary | следствие о существовании и делимости порядка на p - 1 для каждого вычета 1 <= a <= p - 1 |
| `prime_5` | Lemma | доказательство простоты числа 5 |
| `prime_7` | Lemma | доказательство простоты числа 7 |
| `F5` | Definition | поле F_5 как частный экземпляр общего конструктора Fp_field |
| `F7` | Definition | поле F_7 как частный экземпляр общего конструктора Fp_field |
| `general_inverse_is_inv5` | Lemma | совпадение общей формулы a^(5-2) mod 5 с таблицей inv5 на 1..4 |
| `general_inverse_is_inv7` | Lemma | совпадение общей формулы a^(7-2) mod 7 с таблицей inv7 на 1..6 |
| `zero_no_inverse_F5` | Theorem | частный случай необратимости нуля в F_5 |
| `F5_orders` | Theorem | таблица точных мультипликативных порядков элементов 1..4 в F_5^* (1, 4, 4, 2) |
| `F7_orders` | Theorem | таблица точных мультипликативных порядков элементов 1..6 в F_7^* (1, 3, 6, 3, 6, 2) |
| `F5_orders_divide` | Corollary | делимость порядков всех ненулевых вычетов F_5 на 4 |
| `F7_orders_divide` | Corollary | делимость порядков всех ненулевых вычетов F_7 на 6 |
| `F5_units_cyclic` | Theorem | цикличность мультипликативной группы F_5^* с первообразным корнем 2 |
| `F7_units_cyclic` | Theorem | цикличность мультипликативной группы F_7^* с первообразным корнем 3 |
| `prime_field_synthesis` | Theorem | ★ сводная теорема о поле F_p: обратимость через a^(p-2), отсутствие делителей нуля, p классов и делимость порядков на p - 1 |

**Key lemmas (deep):**

- **`Fp_field`** - Упаковывает при произвольном простом p (is_prime p) натуральные числа со сравнимостью cong p и явным обратным a^(p-2) из малой теоремы Ферма в ту же запись RingField.Field, в которой живут Q и его алгебраические расширения. _(prime-field, fermat-little-theorem, setoid-field, 0-axioms)_
- **`order_exists_and_divides`** - Соединяет малую теорему Ферма a^(p-1) mod p = 1 с конструктивным извлечением наименьшего положительного периода least_pos_witness и делением с остатком p - 1 на k, доказывая существование, единственность и делимость ord_p(a) \| (p - 1) для всех p и a с ~ divides p a. _(multiplicative-order, lagrange-divisibility, L5-minimal-witness, 0-axioms)_
- **`Fp_residues_field`** - Даёт второе, чисто вычислительное представление простого поля F_p непосредственно на канонических остатках 0..p-1 с лейбницевским равенством nat и операциями fp_add, fp_mul. _(canonical-residues, finite-field, computable-arithmetic, 0-axioms)_

**Uniqueness - score 2 (methods).** Единая параметрическая конструкция простого поля F_p для всех простых p сразу в двух представлениях (сетоидная запись RingField.Field и канонические остатки 0..p-1) с конструктивным выводом существования порядка и его делимости на p - 1.
> _Caveat:_ Поле вычетов Z/pZ, обращение через a^(p-2) по малой теореме Ферма и делимость мультипликативного порядка на p - 1 — базовые классические результаты теории чисел и алгебры. Общая теорема о цикличности F_p^* для произвольного простого p здесь доказана только для конкретных p = 5 и p = 7 (F5_units_cyclic, F7_units_cyclic).

---

## #1955 - `src/algebra/QuadraticExtension.v` - score 2 (methods)

**Decidability-free quadratic extension functor QuadExt F d Hd over any Field and two-story basis**

- **Topic.** Builds the quadratic extension QuadExt F d Hd : Field on pairs K * K over an arbitrary RingField.Field F and non-square d (fld_nonsquare F d), without assuming decidable equality on F. Derives additive commutativity of any Field from ring distributivity, proves norm non-vanishing in constructive negated form (~ qx_eq z 0 -> ~ qx_norm z =f 0), establishes conjugation automorphism, basis {1, qx_root}, and iterates the functor once to obtain tower2_top with 4-element basis {1, sqrt(d), sqrt(e), sqrt(d)sqrt(e)}.
- **Role.** Load-bearing algebraic functor reused across QuadraticFieldsQ.v, FieldQ23.v, QuadraticTower.v, RadicalTower.v, and SturmClosureAlgebraic.v.
- **Counts.** Qed 43 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Setoid, Morphisms, Ring, Ring_theory; ToS: stdlib.GroupTheory; ToS: stdlib.RingField
- **E/R/R.** _Elements:_ Base field F : Field with carrier K, non-square parameter d : K, pairs (a, b) : K * K, norm qx_norm, conjugate qx_conj, and two-story elements ((a,b),(c,k)) in tower2_top. _Roles:_ fld_nonsquare F d as the exact irreducibility guard; qx_conj as base-fixing involution; QuadExt as endofunctor on Field enabling arbitrary iteration. _Rules:_ z * conj(z) = N(z) = a^2 - d*b^2; ~ (a=0 /\ b=0) with fld_nonsquare d implies ~ (N(z) = 0) constructively without case-splitting on b =? 0; iterating QuadExt multiplies basis size 2 * 2 = 4. _P4:_ Adjoining sqrt(d) is a uniform pair-rule functor on Field->Field requiring neither field completion nor excluded middle / equality decidability on the base field.
- **Classical counterpart.** Quadratic field extension F(sqrt(d)) ~= F[x]/(x^2 - d) over an arbitrary field F when d is not a square in F, together with norm N(a + b*sqrt(d)) = a^2 - d*b^2, Galois conjugation, degree-2 basis {1, sqrt(d)}, and iterated biquadratic extension F(sqrt(d))(sqrt(e)) of degree 4. Notably proved over RingField.Field without assuming decidable equality on F.
- **Tags.** algebra, quadratic-extension, field-functor, constructive-algebra, no-decidable-eq, 0-axioms
- **Notes.** Счёт Qed совпадает с шапкой файла (43 Qed, 0 Admitted, 0 axioms; локальные Hypothesis Hd и He внутри Section выгружены в явные аргументы). По pa-all.tsv все 74 объявления Closed under the global context. Карточка Carbon (этап 1, порция 01, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (74):**

| name | kind | role |
|---|---|---|
| `fld_sub` | Definition | вычитание x + (-y) в произвольном поле записи Field |
| `fld_nonsquare` | Definition | условие неквадратности элемента d в поле F: ни для какого r не выполнено r·r =f d |
| `fld_sth` | Lemma | эквивалентность сетоидного равенства fld_eq произвольного поля F |
| `fld_ext` | Lemma | морфизм операций сложения, умножения и противоположного относительно fld_eq (ring_eq_ext) |
| `fld_eq_equiv` | Instance | локальный экземпляр Equivalence для равенства в базовом поле F |
| `fld_add_proper` | Instance | локальный экземпляр Proper для сложения в базовом поле F |
| `fld_mul_proper` | Instance | локальный экземпляр Proper для умножения в базовом поле F |
| `fld_opp_proper` | Instance | локальный экземпляр Proper для противоположного элемента в базовом поле F |
| `fld_inv_proper` | Lemma | согласованность обращения f_inv с равенством fld_eq в поле F |
| `fld_double` | Lemma | тождество (1 + 1)·x =f x + x в любом поле |
| `fld_add_comm` | Lemma | ★ вывод коммутативности сложения в произвольном RingField.Field из дистрибутивности (1 + 1)(x + y) |
| `fld_rth` | Lemma | структура коммутативного кольца ring_theory для тактики ring над произвольным полем F |
| `fld_no_zero_div` | Lemma | отсутствие делителей нуля в поле F в безразрешимой форме: x·y = 0 и x ≠ 0 влекут y = 0 |
| `fld_sq_zero` | Lemma | конструктивная форма x^2 = 0 => ~ ~ (x = 0) над произвольным полем без разрешимого равенства |
| `fld_trivial_all_zero` | Lemma | в вырожденном поле с 1 =f 0 все элементы равны нулю |
| `qx_eq` | Definition | покоординатное равенство пар в квадратичном расширении F[√d] |
| `qx_add` | Definition | покоординатное сложение пар в F[√d] |
| `qx_opp` | Definition | покоординатное взятие противоположного элемента в F[√d] |
| `qx_mul` | Definition | умножение пар (a, b)·(c, e) = (ac + d·be, ae + bc) в F[√d] |
| `qx_0` | Definition | нулевая пара (0, 0) в F[√d] |
| `qx_1` | Definition | единичная пара (1, 0) в F[√d] |
| `qx_norm` | Definition | квадратичная норма N(a, b) = a^2 - d·b^2 со значениями в базовом поле F |
| `qx_conj` | Definition | сопряжение Галуа (a, b) ↦ (a, -b) в F[√d] |
| `qx_inv` | Definition | явная формула обратного элемента (a·N(z)^{-1}, -b·N(z)^{-1}) в F[√d] |
| `qx_of` | Definition | вложение базового поля a ↦ (a, 0) в F[√d] |
| `qx_root` | Definition | присоединённый квадратный корень (0, 1) из d в F[√d] |
| `qx_eq_refl` | Lemma | рефлексивность равенства пар qx_eq |
| `qx_eq_sym` | Lemma | симметричность равенства пар qx_eq |
| `qx_eq_trans` | Lemma | транзитивность равенства пар qx_eq |
| `qx_add_compat` | Lemma | согласованность сложения пар qx_add с qx_eq |
| `qx_opp_compat` | Lemma | согласованность противоположного элемента qx_opp с qx_eq |
| `qx_mul_compat` | Lemma | согласованность умножения пар qx_mul с qx_eq |
| `qx_add_assoc` | Lemma | ассоциативность сложения пар в F[√d] |
| `qx_add_0_l` | Lemma | нейтральность qx_0 слева при сложении в F[√d] |
| `qx_opp_l` | Lemma | левый противоположный элемент qx_opp в F[√d] |
| `qx_mul_assoc` | Lemma | ассоциативность умножения пар в F[√d] |
| `qx_mul_comm` | Lemma | коммутативность умножения пар в F[√d] |
| `qx_mul_1_l` | Lemma | нейтральность qx_1 слева при умножении в F[√d] |
| `qx_distrib_l` | Lemma | левая дистрибутивность умножения относительно сложения в F[√d] |
| `QuadExt_group` | Definition | аддитивная группа пар F[√d] при произвольном d как экземпляр Group |
| `QuadExt_ring` | Definition | коммутативное кольцо пар F[√d] при произвольном d как экземпляр Ring |
| `qx_norm_compat` | Lemma | согласованность квадратичной нормы qx_norm с равенством qx_eq |
| `qx_norm_mul` | Lemma | мультипликативность квадратичной нормы N(z·w) =f N(z)·N(w) |
| `qx_mul_conj` | Lemma | тождество z · conj(z) = qx_of(N(z)) в F[√d] |
| `qx_conj_automorphism` | Theorem | ★ сопряжение qx_conj есть инволютивный F-автоморфизм кольца F[√d], переводящий qx_root в -qx_root |
| `qx_of_hom` | Lemma | сохранение сложения, умножения и единицы при вложении базы qx_of |
| `qx_of_inj` | Lemma | инъективность вложения базового поля qx_of |
| `qx_root_sq` | Lemma | квадрат присоединённого корня qx_root равен вложенному элементу d |
| `qx_lin` | Definition | линейная комбинация a + b·qx_root с коэффициентами из базового поля F |
| `qx_lin_coords` | Lemma | совпадение линейной комбинации qx_lin a b с парой (a, b) |
| `qx_basis` | Theorem | ★ пары {1, qx_root} образуют базис F[√d] над F (порождение и единственность координат) |
| `fld_nonsquare_nontrivial` | Lemma | существование неквадрата в поле F вынуждает нетривиальность поля (~ 1 =f 0) |
| `qx_form_zero` | Lemma | конструктивная анизотропность: x^2 =f d·y^2 влечёт ~ ~ (x =f 0 /\ y =f 0) без разрешимости равенства в F |
| `qx_norm_nonzero` | Lemma | ★ ненулевая пара ~ qx_eq z qx_0 имеет ненулевую норму ~ qx_norm z =f 0 |
| `qx_inv_compat` | Lemma | согласованность обращения qx_inv с равенством qx_eq |
| `qx_inv_r` | Lemma | ★ правый обратный z · qx_inv z = qx_1 для всякой ненулевой пары при неквадратном d |
| `qx_inv_in_base` | Lemma | замкнутость образа базового поля относительно обращения qx_inv |
| `QuadExt` | Definition | ★★ функтор квадратичного расширения QuadExt F d Hd : Field над произвольным полем F |
| `QuadExt_nontrivial` | Lemma | нетривиальность построенного поля QuadExt (~ qx_1 = qx_0) |
| `qx_root_not_in_base` | Lemma | присоединённый корень qx_root не лежит в образе базового поля F |
| `qx_proper` | Theorem | собственность расширения: в F уравнение x^2 = d не имеет корней, а в QuadExt имеет корень qx_root |
| `tower2_low` | Definition | нижний этаж L = F[√d] двухэтажной квадратичной башни |
| `tower2_top` | Definition | верхний этаж M = F[√d][√e] как повторное применение QuadExt |
| `t2_eq_equiv` | Instance | локальный экземпляр Equivalence для секции двухэтажной башни |
| `t2_add_proper` | Instance | локальный экземпляр Proper для сложения в секции двухэтажной башни |
| `t2_mul_proper` | Instance | локальный экземпляр Proper для умножения в секции двухэтажной башни |
| `t2_opp_proper` | Instance | локальный экземпляр Proper для противоположного в секции двухэтажной башни |
| `t2_of` | Definition | сквозное вложение базового поля F в верхний этаж M = F[√d][√e] |
| `t2_rd` | Definition | образ корня √d нижнего этажа внутри верхнего этажа M |
| `t2_re` | Definition | присоединённый корень √e верхнего этажа M |
| `t2_comb` | Definition | четырёхчленная F-линейная комбинация a + b·√d + c·√e + k·√d·√e в M |
| `t2_comb_coords` | Lemma | совпадение линейной комбинации t2_comb a b c k с вложенной парой пар ((a, b), (c, k)) |
| `t2_roots` | Lemma | проверка соотношений (√d)^2 = d и (√e)^2 = e в верхнем этаже M |
| `tower2_basis` | Theorem | ★ базис {1, √d, √e, √d·√e} двухэтажного квадратичного расширения M над базовым полем F |

**Key lemmas (deep):**

- **`QuadExt`** - Принимает произвольное поле F : Field, элемент d : fld_car F и посылку неквадратности Hd : fld_nonsquare F d (без предположения разрешимости равенства в F или характеристики ≠ 2) и возвращает новое поле Field того же типа записи, допуская неограниченную итерацию. _(quadratic-extension, field-functor, decidability-free, 0-axioms)_
- **`qx_norm_nonzero`** - Обходит отсутствие разрешимого равенства {b =f 0} + {~ b =f 0} в абстрактном поле F: так как отрицание равенства нулю уже является негативным утверждением, через двойное отрицание qx_form_zero выводится ~ qx_norm z =f 0 из ~ qx_eq z qx_0 и Hd : fld_nonsquare F d без исключённого третьего. _(constructive-negation, anisotropic-norm, no-LEM, 0-axioms)_
- **`fld_add_comm`** - Показывает, что отсутствие аксиомы коммутативности сложения в записи GroupTheory.Group не ослабляет определение RingField.Field: раскрывая (1 + 1)·(x + y) двумя способами по левой и правой дистрибутивности, выводит x + y =f y + x для всякого поля. _(ring-axioms, commutativity-derivation, audit, 0-axioms)_

**Uniqueness - score 2 (methods).** Конструктивный эндофунктор квадратичного расширения QuadExt : Field -> Field над произвольным сетоидным полем без посылки разрешимости равенства, с выводом коммутативности сложения из дистрибутивности и интуиционистским доказательством невырожденности нормы.
> _Caveat:_ Конструкция квадратичного расширения F(√d) через пары с нормой a^2 - db^2 — стандартная классическая алгебра. В характеристике 2 уравнение x^2 - d = 0 несепарабельно (сопряжение qx_conj при 1 = -1 оказывается тождественным, хотя при неквадратном d конструкция поля остаётся верной).

---

## #1956 - `src/algebra/QuadraticFieldsQ.v` - score 2 (methods)

**Concrete quadratic fields Q[sqrt(d)], Q[i], Q[sqrt(n)] from QuadExt and audit of 1 != 0 in Field**

- **Topic.** Specializes QuadraticExtension.QuadExt to Q_field to construct QD_field d Hd, Qsqrt2_field, Qsqrt3_field, Qsqrt6_field, Qi_field, and parametric QsqrtZ_field n Hn for every non-square integer n. Reconciles QD_field operations with stdlib/CliffordField.v, verifies inverse examples by vm_compute, and exhibits unit_field : Field with 1 = 0 while proving ~ (1 = 0) for every constructed QD_field.
- **Role.** Concrete bridge between the abstract QuadExt functor and rational arithmetic modules (FieldQ23.v, QuadraticTower.v, RadicalTower.v, CliffordField.v), plus a formal record-hygiene audit on RingField.Field.
- **Counts.** Qed 17 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Lqa; ToS: stdlib.GroupTheory; ToS: stdlib.RingField; ToS: algebra.QuadraticExtension; ToS: analysis.Sqrt2Irrational; ToS: analysis.Sqrt3Irrational; ToS: algebra.IndependenceQ23; ToS: stdlib.GeneralSqrt; ToS: stdlib.CliffordField
- **E/R/R.** _Elements:_ Rational non-squares d : Q (2, 3, 6, -1, inject_Z n), pairs (a, b) : Q * Q, and the degenerate carrier unit. _Roles:_ QD_field as uniform factory of quadratic number fields over Q; unit_field as boundary witness showing RingField.Field alone permits 1 = 0. _Rules:_ Z_nonsquare_Q lifts integer non-squareness m^2 <> n to Qnonsquare (inject_Z n) via Q_nth_root_integer; QD_nontrivial certifies 1 != 0 in every QD_field. _P4:_ All field operations and reciprocals in Q[sqrt(d)] and Q[i] reduce directly to exact rational pair arithmetic computable by vm_compute.
- **Classical counterpart.** Quadratic number fields Q(sqrt(d)) for rational non-squares d (specifically Q(sqrt(2)), Q(sqrt(3)), Q(sqrt(6)), Gaussian rationals Q(i), and Q(sqrt(n)) for any non-square integer n in Z), plus the standard algebraic audit observation that omitting 1 != 0 from field axioms admits the trivial one-element ring.
- **Tags.** algebra, quadratic-fields, gaussian-rationals, specification-audit, 0-axioms
- **Notes.** Счёт Qed совпадает с шапкой файла (17 Qed, 0 Admitted, 0 axioms). По pa-all.tsv все 27 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 01, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (27):**

| name | kind | role |
|---|---|---|
| `Qnonsquare` | Definition | предикат рационального числа d, не являющегося квадратом в Q |
| `Qnonsquare_fld` | Lemma | совпадение предиката Qnonsquare d с общим fld_nonsquare Q_field d |
| `QD_field` | Definition | поле Q[√d] как специализация общего функтора QuadExt к Q_field |
| `QD_formulas` | Lemma | явные рациональные формулы сложения, умножения и обращения в поле QD_field |
| `QD_norm_zero` | Lemma | анизотропность нормы a^2 - d·b^2 == 0 => a == 0 /\ b == 0 над Q при Qnonsquare d |
| `QD_invertible` | Theorem | существование рационального обратного к ненулевой паре (a, b) в Q[√d] |
| `QD_integral` | Theorem | отсутствие делителей нуля в Q[√d] (с использованием разрешимости равенства в Q) |
| `QD_basis` | Theorem | базис {1, √d} поля Q[√d] над Q |
| `QD_proper` | Theorem | собственность расширения Q[√d]: отсутствие корня из d в Q и наличие корня (0, 1) в Q[√d] |
| `QD_nontrivial` | Lemma | невырожденность 1 ≠ 0 в каждом поле семейства QD_field |
| `Qsqrt2_field` | Definition | поле Q[√2] как экземпляр Field |
| `Qsqrt3_field` | Definition | поле Q[√3] как экземпляр Field |
| `Qsqrt6_field` | Definition | поле Q[√6] как экземпляр Field |
| `no_sq_neg1` | Lemma | доказательство неквадратности -1 в Q |
| `Qi_field` | Definition | поле гауссовых рациональных чисел Q[i] как экземпляр Field |
| `Z_nonsquare_Q` | Lemma | подъём неквадратности целого числа n в Z до Qnonsquare (inject_Z n) через тест корней |
| `QsqrtZ_field` | Definition | единое семейство квадратичных полей Q[√n] для любого неквадратного целого n |
| `Qsqrt2_field_is_RQ` | Lemma | совпадение операций Qsqrt2_field с моделью пар из stdlib/CliffordField.v |
| `Qi_field_is_GQ` | Lemma | совпадение умножения Qi_field с гауссовым умножением из stdlib/CliffordField.v |
| `inv_sqrt2` | Example | вычислительный пример: обратный к √2 равен (1/2)·√2 |
| `inv_one_plus_sqrt2` | Example | вычислительный пример: (1 + √2)^{-1} = -1 + √2 |
| `inv_i` | Example | вычислительный пример: i^{-1} = -i в Qi_field |
| `unit_group` | Definition | вырожденная одноэлементная группа на типе unit |
| `unit_ring` | Definition | вырожденное одноэлементное кольцо на типе unit |
| `unit_field` | Definition | вырожденный одноэлементный экземпляр записи Field с 1 = 0 |
| `Field_record_allows_one_eq_zero` | Lemma | ★ аудиторская фиксация: определение записи RingField.Field без отдельного поля 1 ≠ 0 допускает одноэлементную модель |
| `quadratic_fields_over_Q` | Theorem | ★ сводная теорема о семействе квадратичных полей Q[√d] и Q[√n] |

**Key lemmas (deep):**

- **`QsqrtZ_field`** - Соединяет общий тест рациональных корней Q_nth_root_integer (через Z_nonsquare_Q) с функтором QuadExt, порождая сертифицированное поле Q[√n] для всякого целого n, не являющегося квадратом целого числа. _(quadratic-fields, gaussian-rationals, number-fields, 0-axioms)_
- **`Field_record_allows_one_eq_zero`** - Явно предъявляет одноэлементную структуру unit_field : Field, в которой fld_1 = fld_0, документируя особенность базовой записи RingField.Field (в ней ~ x = 0 ложно на всех элементах unit, так что аксиома обратного вакуумно истинна) и обосновывая отдельную проверку QD_nontrivial. _(specification-audit, trivial-ring, field-axioms, 0-axioms)_

**Uniqueness - score 2 (methods).** Единообразное порождение всех квадратичных полей Q[√d], Q[i] и Q[√n] из общего функтора QuadExt со сверкой совместимости с CliffordField.v и явной аудиторской фиксацией вырожденной модели 1 = 0 записи RingField.Field.
> _Caveat:_ Квадратичные поля Q(√d) и гауссовы рациональные числа Q(i) — классическая базовая алгебра. Существующий файл stdlib/RingField.v не меняется; невырожденность 1 ≠ 0 доказывается отдельной леммой QD_nontrivial.

---

## #1957 - `src/algebra/QuadraticTower.v` - score 3 (new-framing)

**Arbitrary-height quadratic towers over Q, cubic root descent, and impossibility of the three Greek cubics**

- **Topic.** Defines the inductive family QuadTower F iota of arbitrary-height iterated quadratic extensions over Q (allowing non-squares d chosen from any floor F_k, e.g. Q[sqrt(sqrt(2))]). Proves cubic_root_descends over any Field via Vieta's sum-of-roots formula -(c2 + 2a*c3)/c3, lifts it by induction to cubic_no_root_in_tower, deduces no roots in any quadratic tower for x^3=2 (doubling the cube), y^3=3y+1 (60-degree trisection), and y^3+y^2=2y+1 (regular heptagon), and contrasts with the solvable pentagon equation x^2+x=1 on floor 1 (Q[sqrt(5)]).
- **Role.** Upgrades Chapter XI's constructibility results from floor-0/floor-1 rational/single-quadratic checks (CubicRoleLimit.v, AngleTrisection.v) to arbitrary finite towers of genuine fields.
- **Counts.** Qed 23 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Lqa, Setoid, Morphisms, Ring, Ring_theory; ToS: stdlib.GroupTheory; ToS: stdlib.RingField; ToS: algebra.QuadraticExtension; ToS: algebra.QuadraticFieldsQ; ToS: analysis.Sqrt2Irrational; ToS: algebra.GaloisQ23; ToS: algebra.FieldQ23; ToS: algebra.IrreducibilityQ; ToS: stdlib.AngleTrisection; ToS: stdlib.CubicRoleLimit; ToS: stdlib.CliffordField
- **E/R/R.** _Elements:_ Floors (F, iota) of the inductive predicate QuadTower, cubic polynomial evaluations fld_cubic c0 c1 c2 c3 x, nested extensions Qsqrt2_sqrt3_field, Q4rt2_field, Qsqrt5_field. _Roles:_ QuadTower as algebraic universe of iterated square-root extractions; -(c2 + 2a*c3)/c3 as constructive descent witness from F[sqrt(d)] back to F. _Rules:_ cubic_root_descends: a root a + b*sqrt(d) of a cubic over F gives either a in F (if b=0) or Vieta's rational-in-F third root -(c2 + 2a*c3)/c3 (if b!=0), contradicting rootlessness in F without decidable equality. _P4:_ No finite sequence of quadratic extension steps (however deep, and with radicands chosen freely on intermediate floors) can turn cbrt(2), 2cos(20 deg), or 2cos(2pi/7) into an Element of a quadratic tower.
- **Classical counterpart.** Wantzel's theorem (1837), algebraic half: an irreducible cubic over Q has no root in any finite tower of quadratic field extensions Q = F_0 subset F_1 subset ... subset F_m with [F_{k+1}:F_k] = 2 (proved by Vieta's third-root descent from F[sqrt(d)] to F), blocking the three classical Greek cubic equations (x^3=2, y^3=3y+1, y^3+y^2=2y+1) while admitting the regular pentagon quadratic x^2+x=1 in Q[sqrt(5)].
- **Tags.** algebra, quadratic-tower, wantzel-theorem, doubling-the-cube, angle-trisection, heptagon, pentagon, 0-axioms
- **Notes.** Счёт Qed совпадает со строкой STATUS в конце файла (23 Qed, 0 Admitted, 0 axioms). По pa-all.tsv все 32 объявления Closed under the global context. Карточка Carbon (этап 1, порция 01, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (32):**

| name | kind | role |
|---|---|---|
| `fld_cubic` | Definition | вычисление кубического многочлена c0 + c1·x + c2·x^2 + c3·x^3 в произвольном поле F |
| `cd_eq_equiv` | Instance | локальный экземпляр Equivalence для равенства в поле F |
| `cd_add_proper` | Instance | локальный экземпляр Proper для сложения в поле F |
| `cd_mul_proper` | Instance | локальный экземпляр Proper для умножения в поле F |
| `cd_opp_proper` | Instance | локальный экземпляр Proper для противоположного в поле F |
| `qx_cubic` | Definition | вычисление кубического многочлена с коэффициентами из F на паре z ∈ F[√d] |
| `cubic_root_descends` | Theorem | ★★ спуск Ванцеля — Виета: кубик над F без корней в F не имеет корней и в квадратичном расширении F[√d] по неквадрату d |
| `fld_cubic_rel` | Lemma | перевод кубического уравнения x^3 + k·x^2 = t1·x + t0 к занулению fld_cubic |
| `fld_cubic_rel0` | Lemma | перевод приведённого кубического уравнения x^3 = t1·x + t0 к занулению fld_cubic |
| `fld_cubic_cube` | Lemma | перевод чистого кубического уравнения x^3 = t0 к занулению fld_cubic |
| `fld_cubic_rel1` | Lemma | перевод семиугольного уравнения x^3 + x^2 = t1·x + t0 к занулению fld_cubic |
| `QuadTower` | Inductive | индуктивное семейство произвольных конечных башен квадратичных расширений над Q_field по неквадратам текущего этажа |
| `tower_iota_hom` | Lemma | сохранение 0, 1, сложения, умножения, противоположного и инъективность канонического вложения Q в любой этаж QuadTower |
| `cubic_no_root_in_tower` | Theorem | ★★ кубический многочлен над Q без рациональных корней не имеет корней ни на одном этаже никакой башни QuadTower |
| `Qone_nz` | Lemma | невырожденность 1 ≠ 0 в Q |
| `no_cbrt2_in_quadratic_tower` | Theorem | ★ отсутствие корня уравнения удвоения куба x^3 = 2 во всякой квадратичной башне над Q |
| `no_trisection_root_in_quadratic_tower` | Theorem | ★ отсутствие корня уравнения трисекции 60° (y^3 = 3y + 1) во всякой квадратичной башне над Q |
| `no_heptagon_root_in_quadratic_tower` | Theorem | ★ отсутствие корня уравнения правильного семиугольника (y^3 + y^2 = 2y + 1) во всякой квадратичной башне над Q |
| `greek_cubics_no_root_in_tower` | Theorem | ★ сводный запрет: ни одно из трёх классических кубических уравнений не разрешимо ни в какой башне QuadTower |
| `Qsqrt2_in_tower` | Lemma | принадлежность первого этажа Q[√2] семейству QuadTower |
| `Qsqrt2_sqrt3_in_tower` | Lemma | принадлежность биквадратичного этажа Q[√2][√3] семейству QuadTower |
| `sqrt2_nonsquare_in_Qsqrt2` | Lemma | образующий √2 не является квадратом в поле Q[√2] |
| `Q4rt2_field` | Definition | поле корня четвёртой степени Q[√2][√(√2)] с нерациональным подкоренным элементом |
| `Q4rt2_in_tower` | Lemma | принадлежность поля Q4rt2_field семейству QuadTower |
| `Q4rt2_root_fourth_power` | Lemma | проверка соотношения (∜2)^4 = 2 в поле Q4rt2_field |
| `Qsqrt5_field` | Definition | поле первого этажа Q[√5] для правильного пятиугольника |
| `Qsqrt5_in_tower` | Lemma | принадлежность поля Q[√5] семейству QuadTower |
| `pentagon_root_on_first_floor` | Theorem | ★ положительный полюс: уравнение правильного пятиугольника x^2 + x = 1 имеет корень (-1/2 + (1/2)√5) уже на первом этаже башни |
| `pentagon_no_rational_root` | Lemma | отсутствие рационального корня у уравнения пятиугольника x^2 + x = 1 |
| `cbrt2_first_floor` | Theorem | вывод прежнего одноэтажного запрета для Q[√2] из общей теоремы башни |
| `no_cbrt2_in_E` | Theorem | отсутствие корня уравнения u^3 = 2 в четырёхкоординатном поле E = Q[√2, √3] |
| `no_greek_roots_in_E` | Theorem | отсутствие корней всех трёх греческих кубиков в поле E = Q[√2, √3] |

**Key lemmas (deep):**

- **`cubic_root_descends`** - Доказывает без предположения разрешимости равенства в базовом поле F, что если ~ c3 =f 0 и ни для какого x ∈ F не выполнено fld_cubic F c0 c1 c2 c3 x =f 0, то и ни для какой пары (a, b) ∈ F[√d] при d : fld_nonsquare F не выполнено qx_cubic = 0: при b ≠ 0 мнимая часть даёт d·b^2 = -(c1 + 2a·c2 + 3a^2·c3)/c3, откуда формула Виета -(c2 + 2a·c3)/c3 доставляет корень уже в F. _(wantzel-descent, vieta-formula, cubic-equations, no-decidable-eq, 0-axioms)_
- **`cubic_no_root_in_tower`** - Индукцией по построению QuadTower F iota переносит отсутствие корня кубика с рациональными коэффициентами с базы Q_field на произвольный конечный этаж башни, в том числе при извлечении корней из элементов предыдущих этажей (как в Q4rt2_field). _(quadratic-tower, wantzel-theorem, inductive-tower, 0-axioms)_
- **`greek_cubics_no_root_in_tower`** - Соединяет cubic_no_root_in_tower с доказанным в stdlib отсутствием рациональных корней у x^3 - 2, y^3 - 3y - 1 и y^3 + y^2 - 2y - 1, закрывая алгебраическую половину трёх задач древности для любых квадратичных башен (в паре с положительным решением x^2 + x = 1 в Q[√5]). _(doubling-the-cube, angle-trisection, heptagon, pentagon, 0-axioms)_

**Uniqueness - score 3 (new-framing).** Индуктивное семейство произвольных квадратичных башен QuadTower над Q с безразрешимым спуском Ванцеля — Виета для кубических уравнений без вложения полей в C и без подсчёта векторной размерности 2^k.
> _Caveat:_ Алгебраическая теорема Ванцеля (1837) о неразрешимости неприводимых кубиков в башнях квадратичных расширений классическая. В этом файле формализована именно алгебраическая половина (башни полей QuadTower): аналитико-геометрическая формализация пересечений прямых и окружностей на плоскости здесь не проводится, а общий запрет для любых нечётных степеней через закон башни вынесен в KroneckerTowerQuintic.v.

---

## #1958 - `src/algebra/RadicalTower.v` - score 3 (new-framing)

**Infinite ascending tower of genuine radical fields Q[2^(1/2^n)] as an AlgTower process without maximal rung**

- **Topic.** Proves over any Field F that if both t and -t are non-squares in F, then both w = sqrt(t) and -w remain non-squares in F[w] (root_nonsquare, root_opp_nonsquare). Iterates this invariant from Q with t_0 = 2 to construct the infinite sequence rung : nat -> Rung of genuine Field instances Q[2^(1/2^n)] with coherent injective homomorphisms raise, instantiates AlgebraicClosureProcess.AlgTower, proves no Greek cubic ever acquires a root on any rung, and builds the 3-floor multiquadratic tower Q[sqrt(2), sqrt(3), sqrt(5)].
- **Role.** Upgrades AlgebraicClosureProcess.v from an abstract/toy carrier tower to a concrete infinite tower of certified RingField.Field instances, preparing the ground for full Q-bar splitting in SturmClosureAlgebraic.v.
- **Counts.** Qed 23 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Lqa, ZArith, Lia, Setoid, Morphisms, Ring, Ring_theory; ToS: stdlib.GroupTheory; ToS: stdlib.RingField; ToS: algebra.QuadraticExtension; ToS: algebra.QuadraticFieldsQ; ToS: analysis.Sqrt2Irrational; ToS: algebra.GaloisQ23; ToS: algebra.FieldQ23; ToS: algebra.QuadraticTower; ToS: algebra.IrreducibilityQ; ToS: algebra.AlgebraicClosureProcess; ToS: stdlib.CliffordField
- **E/R/R.** _Elements:_ Records Rung = (rF, rt, r_ns, r_ns') for n : nat representing Q[2^(1/2^n)] with distinguished generator t_n = 2^(1/2^n), lifting maps raise n d, and 3-floor field Qsqrt235_field. _Roles:_ Paired invariant (fld_nonsquare t, fld_nonsquare (-t)) as the self-perpetuating motor of infinite quadratic ascent; radical_tower as concrete AlgTower process. _Rules:_ If (a + b*w)^2 = +-w in F[w] then a^2 + t*b^2 = 0 and 2ab = +-1, forcing -t = (a/b)^2 in F (impossible by r_ns'); hence every step rung_step strictly doubles degree without ever terminating. _P4:_ Exemplifies an open potential-infinity tower of genuine fields: every element lives at a finite stage rung n and embeds unchanged into rung (d + n), there is no completed union field needed, yet even an infinite quadratic tower omits cbrt(2).
- **Classical counterpart.** Infinite ascending dyadic radical tower Q subset Q(sqrt(2)) subset Q(2^(1/4)) subset ... subset Q(2^(1/2^n)) subset ... (each step of degree 2 by Karpilovsky/Capelli criterion since neither 2 nor -2 is a square in Q) and the multiquadratic tower Q subset Q(sqrt(2)) subset Q(sqrt(2),sqrt(3)) subset Q(sqrt(2),sqrt(3),sqrt(5)).
- **Tags.** algebra, radical-tower, AlgTower, potential-infinity, P4, multiquadratic, 0-axioms
- **Notes.** Счёт Qed совпадает со строкой STATUS в конце файла (23 Qed, 0 Admitted, 0 axioms; локальные Hypothesis Ht и Ht' выгружены в явные аргументы). По pa-all.tsv все 36 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 01, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (36):**

| name | kind | role |
|---|---|---|
| `rs_eq_equiv` | Instance | локальный экземпляр Equivalence для равенства в поле F |
| `rs_add_proper` | Instance | локальный экземпляр Proper для сложения в поле F |
| `rs_mul_proper` | Instance | локальный экземпляр Proper для умножения в поле F |
| `rs_opp_proper` | Instance | локальный экземпляр Proper для противоположного элемента в поле F |
| `rs_nontrivial` | Lemma | нетривиальность базового поля F (~ 1 =f 0) при наличии неквадрата t |
| `root_square_impossible` | Lemma | невозможность равенств a^2 + t·b^2 = 0 и 2ab = s ≠ 0 при неквадратности -t в F |
| `root_nonsquare` | Lemma | ★ сохранение инварианта (часть 1): если t и -t не квадраты в F, то w = √t не квадрат в F[w] |
| `root_opp_nonsquare` | Lemma | ★ сохранение инварианта (часть 2): если t и -t не квадраты в F, то -w также не квадрат в F[w] |
| `Rung` | Record | запись ступени башни: поле rF, выделенный элемент rt и доказательства неквадратности rt и -rt |
| `neg2_nonsquare` | Lemma | число -2 не является квадратом в поле Q |
| `rung0` | Definition | нулевая ступень башни: поле Q с выделенным элементом 2 |
| `rung_step` | Definition | шаг подъёма ступени R ↦ R[√rt] с новым выделенным элементом qx_root |
| `rung` | Fixpoint | рекурсивная бесконечная башня полей rung n = Q[2^(1/2^n)] |
| `rung_iota` | Fixpoint | каноническое вложение Q в n-ю ступень башни rung n |
| `rung1_is_Qsqrt2` | Lemma | дефиниционное совпадение первой ступени rung 1 с полем Qsqrt2_field |
| `step_embedding` | Lemma | инъективность и гомоморфность вложения ступени R в следующую ступень rung_step R |
| `radical_tower_no_maximal_rung` | Theorem | ★★ отсутствие максимальной ступени: на каждом шаге n -> n+1 вложение инъективно, t_n не квадрат на ступени n и становится квадратом на ступени n+1 |
| `radical_rung_basis` | Theorem | удвоение на каждом шаге: {1, t_{n+1}} есть базис ступени n+1 над ступенью n |
| `raise` | Fixpoint | подъём элементов со ступени n на произвольную более высокую ступень d + n |
| `raise_embedding` | Theorem | ★ подъём raise n d сохраняет равенство, инъективен и является гомоморфизмом полей |
| `rung_in_tower` | Lemma | каждая ступень rung n бесконечной башни принадлежит индуктивному семейству QuadTower |
| `no_greek_roots_in_radical_tower` | Theorem | ★ ни на одной ступени бесконечной башни Q[2^(1/2^n)] нет корней трёх классических кубических уравнений |
| `radical_cemb_inj` | Lemma | инъективность структурного вложения qx_of по лейбницевскому равенству пар |
| `radical_tower` | Definition | упаковка башни настоящих полей rung n (размерности 2^n) в запись AlgebraicClosureProcess.AlgTower |
| `radical_tower_is_process` | Lemma | проверка процессных свойств AlgTower (неограниченный рост размерности, отсутствие всеобщего этажа, сохранение элементов при подъёме) |
| `Z_not_square_between` | Lemma | целое число, строго зажатое между соседними квадратами s^2 и (s+1)^2, не является квадратом в Z |
| `no_sq_10` | Lemma | отсутствие рационального квадратного корня из 10 |
| `no_sq_15` | Lemma | отсутствие рационального квадратного корня из 15 |
| `no_sq_30` | Lemma | отсутствие рационального квадратного корня из 30 |
| `five_nonsquare_in_E` | Theorem | ★ число 5 не является квадратом в четырёхкоординатном поле E = Q[√2, √3] |
| `five_in_Q23` | Definition | число 5 как элемент двухэтажного поля Qsqrt2_sqrt3_field |
| `five_nonsquare_in_Q23` | Theorem | неквадратность 5 в поле Q[√2][√3] |
| `Qsqrt235_field` | Definition | третий этаж мультиквадратичной башни — поле Q[√2, √3, √5] степени 8 |
| `Qsqrt235_in_tower` | Lemma | принадлежность поля Q[√2, √3, √5] семейству QuadTower |
| `page_tower_three_floors` | Theorem | ★ верификация трёхэтажной башни страницы Q ⊂ Q[√2] ⊂ Q[√2, √3] ⊂ Q[√2, √3, √5] со строгим ростом на каждом этаже |
| `closure_process_tower` | Theorem | ★★ сводная теорема о процессной башне полей Q[2^(1/2^n)]: собственный подъём на каждом шаге и недостижимость кубических корней |

**Key lemmas (deep):**

- **`root_nonsquare`** - В паре с root_opp_nonsquare даёт замкнутый индуктивный инвариант для бесконечного квадратичного подъёма над любым полем F: если ни t, ни -t не квадраты в F, то ни √t, ни -√t не квадраты в F[√t] (так как равенство (a + b√t)^2 = ±√t вынуждает a^2 + t·b^2 = 0 и b ≠ 0, откуда -t = (a/b)^2 в F). _(capelli-invariant, iterated-radicals, quadratic-tower, 0-axioms)_
- **`radical_tower_no_maximal_rung`** - Доказывает для конкретной бесконечной последовательности полей rung n = Q[2^(1/2^n)], что на каждом этаже n есть элемент rt (rung n), не имеющий корня на этаже n, но обретающий точный корень на этаже n + 1 при инъективном гомоморфизме вложения. _(potential-infinity, field-tower, P4, 0-axioms)_
- **`no_greek_roots_in_radical_tower`** - Показывает через rung_in_tower и greek_cubics_no_root_in_tower принципиальное отличие бесконечной диадической башни радикалов от полного алгебраического замыкания Q-bar: даже при неограниченном росте степени 2^n ни одно из трёх кубических уравнений не получает корня ни на какой ступени. _(boundary, cubic-obstruction, AlgTower, 0-axioms)_

**Uniqueness - score 3 (new-framing).** Самовоспроизводящийся парный инвариант неквадратности (±t), превращающий абстрактную схему AlgebraicClosureProcess.AlgTower в бесконечную открытую башню настоящих полей Q[2^(1/2^n)] с доказанной недостижимостью кубических корней.
> _Caveat:_ Неприводимость x^(2^n) - 2 над Q и линейная независимость √2, √3, √5 — классическая теория полей (частный случай леммы Капелли и теории Куммера). Построенная здесь башня radical_tower исчерпывает только диадическую ветвь 2^(1/2^n), а не все алгебраические числа; башня полного расщепления Qbar_tower построена в SturmClosureAlgebraic.v.

---

## #2206 - `src/algebra/FormalSeriesRing.v` - score 2 (methods)

**The ring of formal series: its laws, its only product, and the pair exp / log**

- **Topic.** Formal series over Q form a commutative ring (ring_theory); the convolution is the only product that is linear in each argument, reads only the coefficients up to n, and adds exponents of the powers of X. Composition with a series without a free term is a ring homomorphism, and -ln(1-x) and 1-exp(-x) undo each other in both orders.
- **Role.** Completes FormalPowerSeries: uniqueness of the product and the second composition of the pair exp / log. Used by FormalSeriesLayers.
- **Counts.** Qed 49 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, Lia, ZArith, Setoid, Morphisms, Ring; ToS: CauchyReal; ToS: SeriesConvergence; ToS: PowerSeries; ToS: CauchyProduct; ToS: ExpFunctionalEquation; ToS: FormalPowerSeries
- **E/R/R.** _Elements:_ ряды рациональных коэффициентов; степени X _Roles:_ сумма, произведение, производная, подстановка _Rules:_ равенство покоэффициентно; законы кольца; X^i·X^j = X^(i+j); при подстановке g(0)=0 _P4:_ ряд дан процессом коэффициентов; каждый коэффициент произведения читает конечное начало
- **Classical counterpart.** The ring of formal power series, substitution, exp and log as mutually inverse series — classical.
- **Tags.** formal series, ring, convolution, exp, log
- **Notes.** Создан 15.12.2026 (аудит тома «Математика», Часть XVI, 342-а). Все объявления Closed under the global context.

**Lemmas (50):**

| name | kind | role |
|---|---|---|
| `fps_eq_equivalence` | Instance |  |
| `fps_add_proper` | Instance |  |
| `fps_sub_proper` | Instance |  |
| `fps_neg_proper` | Instance |  |
| `fps_mul_proper` | Instance |  |
| `fps_deriv_proper` | Instance |  |
| `fps_scale_proper` | Instance |  |
| `fps_mul_add_distr_l` | Lemma |  |
| `fps_ring_theory` | Theorem | ★ ряды — коммутативное кольцо |
| `fps_ring_ext` | Lemma |  |
| `fps_const` | Definition |  |
| `fps_scale_const` | Lemma |  |
| `fps_const_0` | Lemma |  |
| `fps_const_1` | Lemma |  |
| `fps_const_add` | Lemma |  |
| `fps_sum` | Fixpoint |  |
| `fps_sum_coeff` | Lemma |  |
| `fps_sum_ext` | Lemma |  |
| `fps_X_mul` | Lemma |  |
| `fps_X_mul_0` | Lemma |  |
| `fps_X_pow_coeff` | Lemma |  |
| `fps_pow_add` | Lemma |  |
| `fps_trunc` | Definition |  |
| `fps_trunc_coeff` | Lemma |  |
| `SeriesProduct/conv_is_series_product/series_product_unique` | Record/Theorem | ★ свёртка — единственное умножение с тремя свойствами |
| `sp_sum_l` | Lemma |  |
| `sp_sum_r` | Lemma |  |
| `sp_value` | Lemma |  |
| `fps_deriv_add` | Lemma |  |
| `fps_deriv_sub` | Lemma |  |
| `fps_deriv_one` | Lemma |  |
| `fps_deriv_X` | Lemma |  |
| `fps_leibniz` | Lemma |  |
| `inject_S_nonzero` | Lemma |  |
| `fps_deriv_zero` | Lemma |  |
| `fps_deriv_determines` | Lemma | ряд определён производной и первым коэффициентом |
| `fps_compose_proper_l` | Lemma |  |
| `fps_compose_add/fps_compose_mul/fps_compose_one` | Lemma/Theorem | ★ подстановка сохраняет сумму, произведение и единицу |
| `fps_compose_sub` | Lemma |  |
| `fps_compose_X` | Lemma |  |
| `fps_chain` | Lemma |  |
| `expneg_fps` | Definition |  |
| `one_minus_expneg` | Definition |  |
| `expneg_deriv` | Lemma |  |
| `expneg_zero` | Lemma |  |
| `exp_expneg` | Theorem |  |
| `one_minus_expneg_zero` | Lemma |  |
| `geom_inverse` | Lemma |  |
| `log_of_exp/exp_of_log` | Theorem | ★ ряды −ln(1−x) и 1−e^(−x) взаимно обратны |
| `formal_series_capstone` | Theorem |  |

**Key lemmas (deep):**

- **`series_product_unique`** - Три условия: линейность по каждому аргументу, локальность (коэффициент n читает только коэффициенты до n), сложение показателей. Локальность необходима: без неё линейность говорит лишь о конечных суммах. _(uniqueness, convolution)_
- **`exp_of_log`** - Обратный порядок подстановки. Оба доказательства — сравнение производных и первого коэффициента. _(exp, log, inverse)_

**Uniqueness - score 2 (methods).** Единственность умножения рядов и обратность пары в обе стороны — без аксиом, в том же представлении, что и вся цепочка логарифма.
> _Caveat:_ Все факты классические; ценность — закрытие слов «единственный закон» и «взаимно обратны» Глав 16.2–16.3.

---

## #2207 - `src/algebra/FormalSeriesLayers.v` - score 2 (methods)

**Layers of formal series: polynomial, rational, algebraic; exp and the logarithm beyond them**

- **Topic.** Defines three layers of series by finite witnesses. 1/(1-x) is rational and its coefficients never end; exp and -ln(1-x) satisfy no algebraic equation with polynomial coefficients.
- **Role.** Gives Chapter 16.1 its words 'rational' and 'transcendental'.
- **Counts.** Qed 42 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, Lia, ZArith, Setoid, Morphisms, Ring; ToS: CauchyReal; ToS: SeriesConvergence; ToS: PowerSeries; ToS: CauchyProduct; ToS: ExpFunctionalEquation; ToS: FormalPowerSeries; ToS: algebra.FormalSeriesRing
- **E/R/R.** _Elements:_ ряды рациональных коэффициентов _Roles:_ многочлен; рациональный ряд; алгебраический ряд; ряд вне слоёв _Rules:_ слой задаёт конечный свидетель: список коэффициентов, знаменатель, уравнение _P4:_ ряд есть Element слоя по конечному свидетелю; у экспоненты и логарифма свидетеля нет ни в одном из трёх слоёв
- **Classical counterpart.** Transcendence of exp(x) and log(1-x) over the rational functions — classical.
- **Tags.** transcendence, formal series, exp, log, Element
- **Notes.** Создан 15.12.2026 (аудит тома «Математика», Часть XVI, 342-а). Все объявления Closed under the global context.

**Lemmas (43):**

| name | kind | role |
|---|---|---|
| `nonzero_series/never_ends/is_rational_series/is_algebraic_series` | Definition | слои и их свидетели |
| `relation_value` | Definition |  |
| `never_ends_not_polynomial` | Lemma |  |
| `geom_never_ends` | Lemma |  |
| `exp_never_ends` | Lemma |  |
| `log1m_never_ends` | Lemma |  |
| `is_polynomial_ext` | Lemma |  |
| `is_polynomial_zero` | Lemma |  |
| `is_polynomial_add` | Lemma |  |
| `is_polynomial_scale` | Lemma |  |
| `is_polynomial_deriv` | Lemma |  |
| `is_polynomial_neg` | Lemma |  |
| `is_polynomial_sum` | Lemma |  |
| `is_polynomial_X_pow` | Lemma |  |
| `polynomial_is_rational/rational_is_algebraic` | Theorem | слои вложены |
| `geom_is_rational` | Theorem | ★ 1/(1−x) рационален, коэффициенты без конца |
| `fps_sum_head` | Lemma |  |
| `fps_sum_mul_l` | Lemma |  |
| `fps_sum_add` | Lemma |  |
| `fps_sum_zero` | Lemma |  |
| `fps_sum_deriv` | Lemma |  |
| `fps_const_mul` | Lemma |  |
| `fps_const_wd` | Lemma |  |
| `qn` | Definition |  |
| `qn_S` | Lemma |  |
| `qn_lt` | Lemma |  |
| `polynomial_eigen_zero` | Lemma |  |
| `E_pow_zero` | Lemma |  |
| `E_pow_deriv` | Lemma |  |
| `step` | Definition |  |
| `step_relation` | Lemma |  |
| `relation_zero_drop` | Lemma |  |
| `exponential_relation_zero/exp_not_algebraic` | Theorem | ★ экспонента не алгебраична |
| `change_of_base` | Lemma |  |
| `qpow_m1_nonzero` | Lemma |  |
| `exp_not_rational` | Corollary |  |
| `fps_compose_pow` | Lemma |  |
| `fps_compose_sum` | Lemma |  |
| `polynomial_compose` | Lemma |  |
| `common_degree` | Lemma |  |
| `one_minus_relation_zero/log1m_not_algebraic` | Theorem | ★ логарифм не алгебраичен |
| `log1m_not_rational` | Corollary |  |
| `layers_capstone` | Theorem | ★ КАПСТОУН: слои и место трёх рядов |

**Key lemmas (deep):**

- **`layers_capstone`** - Собирает: многочлен рационален, рациональный алгебраичен, 1/(1−x) рационален и не многочлен, экспонента и логарифм вне трёх слоёв. _(transcendence, layers)_

**Uniqueness - score 2 (methods).** Трансцендентность двух рядов доказана без аксиом на коэффициентах, без комплексного анализа.
> _Caveat:_ Классический факт; речь о ряде над многочленами, а не о трансцендентности чисел e и ln 2.

---

## #2254 - `src/algebra/FormalSeriesStrictHierarchyAndInversion.v` - score 2 (methods)

**Complete strict four-layer formal power series hierarchy Poly < Rat < Alg < FPS via Catalan series, multiplicative and compositional inversion theorems, and general causal formal Cauchy ODEs**

- **Topic.** Constructive exact polynomial degree extraction nonzero_poly_exact_deg, parity degree separation square_exact_deg and one_minus_4X_mul_exact_deg, catalan_is_algebraic and catalan_not_rational, four_layers_strict_hierarchy, multiplicative unit theorem fps_invertible_iff with quotient derivative rule fps_inv_deriv, composition associativity fps_compose_assoc, formal inverse function theorem fps_comp_invertible_iff with inverse derivative formula fps_comp_inv_deriv and specialization comp_inv_of_log1m_is_one_minus_expneg, and general causal Cauchy problem solver fps_ode_solve_spec / fps_ode_unique (linear_ode_causal, polynomial_ode_causal).
- **Role.** Closes audit gap XVI-P1 in Chapter 16.1 by separating rational from algebraic formal power series via catalan_series and completes the formal calculus of Chapters 16.2-16.3 with multiplicative units, compositional associativity/inversion, and general causal first-order formal ODEs.
- **Counts.** Qed 57 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, Lia, ZArith, List, Setoid, Morphisms, Ring; ToS: SeriesConvergence; ToS: PowerSeries; ToS: CauchyProduct; ToS: ExpFunctionalEquation; ToS: FormalPowerSeries; ToS: algebra.FormalSeriesRing; ToS: algebra.FormalSeriesLayers; ToS: Catalan; ToS: Catalan_recurrence; ToS: combinatorics.CatalanSeries
- **E/R/R.** _Elements:_ рациональные коэффициенты формальных рядов c_n; точные степени ненулевых многочленов d : nat; конечные стадии стабилизирующихся приближений fps_inv_approx, fps_comp_inv_approx и fps_ode_approx. _Roles:_ производящий ряд Каталана catalan_series как свидетель разреза Rat ⊂≠ Alg; оператор мультипликативного обращения fps_inv; оператор композиционного обращения fps_comp_inv; причинный дифференциальный оператор fps_causal. _Rules:_ удвоение степени квадрата против нечётного сдвига при умножении на (1 - 4X); критерий обратимости f(0) <> 0; критерий композиционной обратимости g(0)=0 /\ g'(0) <> 0 и ассоциативность композиции; однозначная пошаговая развёртка задачи Коши h' = Phi(h), h(0) = c_0. _P4:_ все четыре строгих включения Poly ⊂≠ Rat ⊂≠ Alg ⊂≠ FPS, оба вида обращения формальных рядов и решение общих причинных ОДУ первого порядка построены конечными стабилизирующимися рекуррентностями над Q без пределов и без аксиом (68/68 объявлений замкнуты по Print Assumptions).
- **Classical counterpart.** Algebraicity and irrationality of the Catalan generating series C(X) = (1 - sqrt(1 - 4X)) / (2X), the four-tier inclusion chain Poly < Rat < Alg < FPS over Q[[X]], multiplicative unit characterization f invertible <-> f_0 != 0, associativity of formal composition, the formal inverse function theorem g invertible under composition <-> g_1 != 0, and existence-uniqueness of first-order formal Cauchy ODEs h' = Phi(h) (Stanley, Enumerative Combinatorics, Vol. 2; Henrici, Applied and Computational Complex Analysis, Vol. 1) are classical formal power series algebra. NEW: 0-axiom constructive formalization directly over ToS FormalPowerSeries.FPS closing the missing middle strict inclusion Rat < Alg of Chapter 16.1 and unifying formal multiplicative/compositional inversion and causal ODEs of Chapters 16.2-16.3.
- **Tags.** formal power series, Catalan series, algebraic series, compositional inverse, formal ODE, Part XVI, methods
- **Notes.** Создан Carbon (передача «часть-16-второй-проход», заморожена 18.12.2026); принят аудитом 18.12.2026: прочитаны все определения и формулировки, файл пересобран в принятой сборке, все 70 объявлений Closed under the global context, coqchk пройден. При приёмке в комментариях файла сужено: вместо «unit group» и «substitution group» названо доказанное — критерии обратимости по умножению и по подстановке. Код не менялся. Поля caveat, tags и разборы главных теорем написаны при приёмке (Claude Fable 5.2).

**Lemmas (70):**

| name | kind | role |
|---|---|---|
| `partial_sum_single` | Lemma | схлопывание конечной суммы к единственному индексу с возможно ненулевым слагаемым |
| `is_polynomial_const` | Lemma | принадлежность постоянного формального ряда классу многочленов is_polynomial |
| `is_polynomial_sub` | Lemma | замкнутость класса многочленов is_polynomial относительно вычитания рядов |
| `is_polynomial_mul` | Lemma | замкнутость класса многочленов is_polynomial относительно свёртки Коши |
| `is_polynomial_two` | Lemma | полиномиальность постоянного формального ряда fps_const 2 |
| `has_exact_deg` | Definition | предикат точной степени многочлена над Q (старший коэффициент ненулевой, хвост выше занулён) |
| `has_exact_deg_ext` | Lemma | перенос предиката точной степени has_exact_deg вдоль покоэффициентного равенства fps_eq |
| `exact_deg_unique` | Lemma | единственность точной степени ненулевого многочлена |
| `poly_zero_or_exact_deg_below` | Lemma | конструктивная дихотомия на конечном префиксе: нулевой хвост или извлечение точной степени ниже N |
| `nonzero_poly_exact_deg` | Lemma | конструктивное извлечение точной степени всякого ненулевого многочлена над Q без классической логики |
| `square_exact_deg` | Lemma | удвоение точной степени при возведении многочлена в квадрат: deg(p^2) = 2 * deg(p) |
| `one_minus_4X` | Definition | формальный линейный многочлен 1 - 4X дискриминанта производящего ряда Каталана |
| `one_minus_4X_eq` | Lemma | явная покоэффициентная формула ряда one_minus_4X на индексах 0, 1 и n >= 2 |
| `one_minus_4X_mul_exact_deg` | Lemma | сдвиг точной степени на +1 при умножении ненулевого многочлена на (1 - 4X) |
| `catalan_coeff_ge_one` | Lemma | нижняя оценка коэффициентов Каталана C_n >= 1 при всех n |
| `catalan_never_ends` | Lemma | строгая бесконечность носителя производящего ряда чисел Каталана catalan_series |
| `catalan_is_algebraic` | Theorem | алгебраичность производящего ряда Каталана над Q[X] по квадратному уравнению 1 - C + X C^2 = 0 |
| `catalan_not_rational` | Theorem | нерациональность производящего ряда Каталана через чётностный конфликт степеней 2*deg(R) = 2*deg(q)+1 в (q - 2Xp)^2 = (1 - 4X)q^2 |
| `sqrt_1m4X_fps` | Definition | формальный ряд квадратного корня 1 - 2 X C для sqrt(1 - 4X) |
| `sqrt_1m4X_is_algebraic` | Lemma | алгебраичность ряда sqrt_1m4X_fps по квадратному тождеству S^2 = 1 - 4X |
| `sqrt_1m4X_not_rational` | Lemma | нерациональность алгебраического ряда sqrt_1m4X_fps |
| `four_layers_strict_hierarchy` | Theorem | полная четырёхслойная строгая иерархия формальных рядов Poly ⊂≠ Rat ⊂≠ Alg ⊂≠ FPS со свидетелями на каждом разрезе |
| `fps_invertible` | Definition | предикат двусторонней мультипликативной обратимости формального степенного ряда относительно свёртки |
| `fps_mul_X_pow_diag` | Lemma | зануление диагонального произведения сдвинутых рядов при совпадении начальных коэффициентов |
| `fps_inv_approx` | Fixpoint | рекурсивное конечное приближение коэффициентов мультипликативно обратного ряда при f(0) <> 0 |
| `fps_inv` | Definition | конструктивный мультипликативно обратный формальный ряд 1 / f |
| `fps_inv_approx_stable` | Lemma | стабилизация коэффициентов приближения fps_inv_approx на индексах k <= m |
| `fps_inv_approx_agree` | Lemma | совпадение n-го коэффициента fps_inv с приближением fps_inv_approx на любом горизонте m >= n |
| `fps_inv_zero` | Lemma | формула свободного члена обратного ряда: (1/f)_0 = 1 / f_0 |
| `fps_mul_inv_r` | Theorem | правое тождество мультипликативного обращения: f * fps_inv f == 1 при f_0 <> 0 |
| `fps_mul_inv_l` | Theorem | левое тождество мультипликативного обращения: fps_inv f * f == 1 при f_0 <> 0 |
| `fps_invertible_iff` | Theorem | критерий обратимости в кольце формальных рядов: ряд обратим тогда и только тогда, когда f(0) <> 0 |
| `fps_inv_unique` | Lemma | единственность мультипликативно обратного ряда с точностью до fps_eq |
| `fps_inv_proper` | Lemma | морфизм эквивалентности: уважение операции fps_inv к покоэффициентному равенству fps_eq |
| `fps_inv_deriv` | Theorem | правило производной обратного ряда (частного): (1/f)' == - f' / f^2 при f(0) <> 0 |
| `fps_pow_proper` | Instance | согласованность степени ряда fps_pow с равенством рядов fps_eq |
| `fps_compose_proper_r` | Lemma | конгруэнтность формальной композиции fps_compose по правому аргументу относительно fps_eq |
| `fps_compose_proper` | Instance | согласованность подстановки fps_compose с равенством рядов fps_eq по обоим аргументам |
| `fps_compose_zero_l` | Lemma | левый нуль формальной композиции: подстановка в нулевой ряд даёт нулевой ряд |
| `fps_compose_scale` | Lemma | линейность формальной композиции по масштабированию внешнего ряда |
| `fps_compose_X_r` | Lemma | правая единица композиции: подстановка ряда X оставляет любой формальный ряд неизменным |
| `fps_compose_assoc` | Theorem | ассоциативность формальной композиции (f ∘ g) ∘ h == f ∘ (g ∘ h) при g(0) = h(0) = 0 |
| `fps_pow_local` | Lemma | локальность степени формального ряда: совпадение рядов до порядка N сохраняется для всех их степеней до порядка N |
| `fps_compose_local_r` | Lemma | локальность композиции по внутреннему ряду до конечного порядка N |
| `fps_pow_ge2_strict_local` | Lemma | усиленная строгая локальность при u(0)=v(0)=0 и k >= 2: коэффициент (u^k)_{n+1} зависит только от u_1..u_n |
| `fps_comp_inv_step` | Definition | конечный шаг рекуррентного обращения Лагранжа — Бюрмана для следующего коэффициента обратного по композиции ряда |
| `fps_comp_inv_approx` | Fixpoint | пошаговое полиномиальное приближение обратного по композиции формального ряда |
| `fps_comp_inv` | Definition | конструктивный композиционно обратный формальный ряд g^{<-1>} при g(0) = 0 и g'(0) <> 0 |
| `fps_comp_inv_approx_stable` | Lemma | стабилизация коэффициентов композиционного обращения fps_comp_inv_approx при росте горизонта |
| `fps_comp_inv_approx_agree` | Lemma | совпадение коэффициентов fps_comp_inv с конечными приближениями на всех стадиях m >= n |
| `fps_comp_inv_zero` | Lemma | зануление свободного члена композиционно обратного ряда: g^{<-1>}(0) == 0 |
| `fps_comp_inv_one` | Lemma | формула линейного коэффициента композиционно обратного ряда: (g^{<-1>})_1 == 1 / g_1 |
| `fps_comp_inv_approx_zero` | Lemma | сохранение нулевого свободного члена всеми приближениями композиционного обращения |
| `fps_comp_inv_step_cancel` | Lemma | ключевое сокращение старшего члена и высших степеней на шаге композиционного обращения |
| `fps_comp_inv_right` | Theorem | правая композиционная обратность: g ∘ g^{<-1>} == X при g(0) = 0 и g_1 <> 0 |
| `fps_comp_inv_left` | Theorem | левая композиционная обратность: g^{<-1>} ∘ g == X, выведенная алгебраически через ассоциативность композиции |
| `fps_comp_invertible` | Definition | предикат двусторонней композиционной обратимости формального ряда без свободного члена |
| `fps_comp_invertible_iff` | Theorem | полная теорема об обратной формальной функции: ряд с g(0)=0 композиционно обратим тогда и только тогда, когда g_1 <> 0 |
| `fps_comp_inv_unique` | Lemma | единственность композиционно обратного формального ряда |
| `fps_comp_inv_deriv` | Theorem | формула производной обратной формальной функции: (g^{<-1>})' == 1 / (g' ∘ g^{<-1>}) |
| `comp_inv_of_log1m_is_one_minus_expneg` | Corollary | единая специализация: классическая пара взаимно обратных рядов -ln(1-X) и 1 - exp(-X) Главы 16.3 совпадает с общим оператором fps_comp_inv |
| `fps_causal` | Definition | предикат неантиципативности (причинности) оператора Phi на формальных рядах для задачи Коши первого порядка |
| `fps_ode_approx` | Fixpoint | конечная итерация коэффициентов решения формальной задачи Коши h' = Phi(h), h(0) = c_0 |
| `fps_ode_solve` | Definition | конструктивный решатель общей причинной формальной задачи Коши первого порядка |
| `fps_ode_approx_stable` | Lemma | стабилизация коэффициентов приближённого решения задачи Коши fps_ode_approx |
| `fps_ode_approx_agree` | Lemma | согласование коэффициентов решения fps_ode_solve со всеми достаточными горизонтами приближения |
| `fps_ode_solve_spec` | Theorem | теорема существования решения формальной задачи Коши h' == Phi(h), h(0) == c_0 для всякого причинного оператора Phi |
| `fps_ode_unique` | Theorem | теорема единственности решения формальной задачи Коши первого порядка над Q |
| `linear_ode_causal` | Lemma | причинность общего линейного дифференциального оператора Phi(h) = A * h + B (обобщение exp_fps и ode_geom_unique) |
| `polynomial_ode_causal` | Lemma | причинность общего полиномиального оператора Риккати Phi(h) = P_0 + P_1 h + ... + P_K h^K |

**Key lemmas (deep):**

- **`four_layers_strict_hierarchy`** - Шесть утверждений вместе: многочлен есть рациональный ряд; рациональный ряд алгебраичен; X — многочлен; геометрический ряд рационален и не многочлен; ряд Каталана алгебраичен и не рационален; экспонента и логарифмический ряд не алгебраичны. Каждое включение строгое, со свидетелем. _(four layers, strict inclusion)_
- **`catalan_not_rational`** - Ряд Каталана не есть отношение многочленов. Если q·C = p, то R = q − 2Xp — многочлен с R² = (1 − 4X)·q²; степень слева чётная, справа нечётная. _(Catalan series, degree parity)_
- **`fps_invertible_iff`** - У ряда есть обратный по умножению тогда и только тогда, когда его свободный член не ноль. Обратный строится по шагам (fps_inv): коэффициент n берётся с шага n. _(unit, multiplicative inverse)_
- **`fps_compose_assoc`** - Подстановка ассоциативна: (f∘g)∘h = f∘(g∘h) при g(0) = h(0) = 0, для любого f. _(composition, associativity)_
- **`fps_comp_invertible_iff`** - Для ряда с g(0) = 0 двусторонний обратный по подстановке существует тогда и только тогда, когда коэффициент при X не ноль. Левый обратный получен из правого через ассоциативность. _(compositional inverse, formal inverse function theorem)_
- **`fps_ode_unique`** - Для причинного оператора Φ два формальных решения задачи h′ = Φ(h) с одним свободным членом равны. В паре с fps_ode_solve_spec (решение существует) это существование и единственность. _(formal ODE, uniqueness)_

**Uniqueness - score 2 (methods).** Новое в корпусе: без аксиом доказано строгое включение рациональных рядов в алгебраические на ряде Каталана — недостававшее звено четырёх слоёв Главы 16.1; доказаны критерии обратимости ряда по умножению и по подстановке, ассоциативность подстановки, существование и единственность формального решения причинной задачи Коши первого порядка.
> _Caveat:_ Всё содержание классическое (Стенли; Анрици). Слои заданы определениями FormalSeriesLayers.v: рациональный ряд — q·f = p с многочленами p, q и q не ноль; алгебраический — корень уравнения с полиномиальными коэффициентами, не все нули. Формула Лагранжа — Бюрмана для коэффициентов обратного ряда не доказана: доказаны существование, единственность и производная обратного по подстановке. Ассоциативность подстановки — при g(0) = h(0) = 0. Задача Коши формальная: решение есть ряд коэффициентов, о сходимости ничего не утверждается; причинный оператор — такой, у которого коэффициент n значения зависит от коэффициентов 0..n аргумента. Группы единиц и подстановок как структуры не оформлены: доказаны критерии обратимости. Все 70 объявлений (с двумя экземплярами Proper) замкнуты по Print Assumptions.

