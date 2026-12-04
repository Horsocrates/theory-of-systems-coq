# Database - cluster `algebra`

_Generated from `algebra.json` by `generate.ps1` - do not edit by hand; edit the JSON._

**14 files / 802 Qed.** Score distribution: s5=2 / s4=6 / s3=3 / s2=3 / s1=0 / s0=0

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
- **Imports.** Stdlib: QArith
- **E/R/R.** _Elements:_ полиномы над Q (списки коэффициентов); рациональные точки. _Roles:_ степень расширения = степень минимального полинома; корень = роль обнуления. _Rules:_ eval_poly (Горнер), poly_add/scale, poly_degree = pred(length); is_root = eval ≡ 0. _P4:_ степень = конечные данные расширения; минимальный полином — конечный сертификат алгебраичности элемента.
- **Classical counterpart.** Polynomial evaluation, minimal polynomials (x^2-2 of degree 2, x^3-2 of degree 3) and the tower law are standard field theory; NEW: nothing — foundational polynomial machinery supporting the Galois files.
- **Tags.** polynomials, field-extension, minimal-polynomial, tower-law, infrastructure

**Lemmas (22):**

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
| `ext_degree_sqrt2_is_2` | Lemma | [Q[√2]:Q]=2 |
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

**Lemmas (18):**

| name | kind | role |
|---|---|---|
| `z2_subgroups` | Lemma | Z/2 имеет 2 подгруппы |
| `quadratic_intermediate_fields` | Lemma | 2 промежуточных поля квадратичного |
| `correspondence_quadratic` | Lemma | счёт подгрупп = счёт полей (Z/2) |
| `klein_four_subgroups` | Lemma | V4 имеет 5 подгрупп |
| `v4_order_is_4` | Lemma | \|V4\|=4 |
| `biquadratic_fields` | Lemma | 5 промежуточных полей бикватичного |
| `correspondence_biquadratic` | Lemma | ★ счёт подгрупп = счёт полей (V4=5) |
| `order_equals_degree_quadratic/biquadratic` | Lemma | \|Gal\| = степень |
| `v4_is_abelian` | Lemma | 2·2=\|V4\| (абелевость через счёт) |
| `normal_subgroup_galois_abelian` | Lemma | нормальность ↔ Галуа (абелев случай) |
| `s5_order_is_120` | Lemma | \|S5\|=120 |
| `a5_order_is_60` | Lemma | \|A5\|=60 |
| `a5_is_simple` | Lemma | A5 проста (как счётчик нормальных подгрупп=2) |
| `s5_not_solvable` | Lemma | S5 неразрешима (флаг) |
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
- **Imports.** Stdlib
- **E/R/R.** _Elements:_ перестановки nat→nat; транспозиции, 3-циклы. _Roles:_ элементы группы и их порядки; дискриминант как роль типа корней. _Rules:_ perm_compose, transpose; дискриминант b²−4c; орбиты-инволюции. _P4:_ конкретные конечные группы, всё вычислимо (Element); S3 неабелева = источник неразрешимости (связь с SolvableGroup).
- **Classical counterpart.** The symmetric group S3 (transpositions, 3-cycles, non-commutativity) and the quadratic discriminant b^2-4c are textbook; NEW: nothing — concrete permutation-group computations supporting the Galois files.
- **Tags.** group-theory, S3, permutations, discriminant, methods

**Lemmas (15):**

| name | kind | role |
|---|---|---|
| `Perm/perm_id/perm_compose/transpose` | Definition | перестановки и операции |
| `s3_*` | Definition | элементы S3 (id, транспозиции, 3-циклы) |
| `perm_id_left/right` | Lemma | id — нейтраль композиции |
| `transpose_self` | Lemma | транспозиция инволютивна |
| `transpose_involution_concrete_12/13/23` | Lemma | конкретные инволюции |
| `s3_non_commutative` | Lemma | ★ S3 неабелева |
| `s3_12_23_at_1 / s3_23_12_at_1` | Lemma | свидетели некоммутативности (2 ≠ 3) |
| `s3_order_is_factorial` | Lemma | \|S3\|=3·2·1=6 |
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

**Lemmas (22):**

| name | kind | role |
|---|---|---|
| `GroupStr` | Record | абстрактная группа (Leibniz-равенство) |
| `inv_id/inv_unique/inv_op` | Lemma | свойства обратного |
| `comm` | Definition | коммутатор aba⁻¹b⁻¹ |
| `comm_eq_id` | Lemma | коммутирующие ⟹ коммутатор = e |
| `SubGrp` | Record | подгруппа |
| `fullS/trivialS` | Definition | вся группа / {e} |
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
| `boolGroup_abelian/solvable` | Lemma | Z/2 абелева ⟹ разрешима |

**Key lemmas (deep):**

- **`perfect_nontrivial_not_solvable`** - Движок Абеля-Руффини: perfect-группа ([G,G]=G) с неединичным элементом НЕ разрешима — её производный ряд застывает на G, не достигая {e}. Доказано абстрактно над GroupStr с 0 аксиомами (без classic/funext). Чисто P4: solvable ⟺ процесс терминирует в {e}. _(abel-ruffini, perfect, not-solvable, engine)_
- **`quintic_galois_group_not_solvable`** - Применение к квинтике: её группа Галуа неразрешима, ПОТОМУ ЧТО содержит perfect A5 — и это подаётся как явная ПОСЫЛКА Perfect Quintic, а не глобальная аксиома (файл остаётся 0-ax). Честная локализация тяжёлой 60-элементной простоты A5. _(quintic, abel-ruffini, honest-premise)_

**Uniqueness - score 4 (synthesis+observation).** Групповая половина Абеля-Руффини абстрактно с 0 аксиомами (без classic/funext) над GroupStr: производный ряд, perfect⇒не-solvable, применено к квинтике; разрешимость как терминирующий процесс (P4).
> _Caveat:_ Абель-Руффини и теория разрешимых рядов классичны; вклад — 0-аксиомное абстрактное исполнение + честная локализация простоты A5 в явную посылку (не аксиому). A5-простота в-движке + радикалы⟺solvable остаются role-limit.

---

## #28 - `src/algebra/SplittingFieldQ23.v` - score 3 (synthesis+observation)

**The concrete splitting field of (x^2-2)(x^2-3): roots, generation, basis dimension 4**

- **Topic.** All roots +-sqrt2, +-sqrt3, sqrt6 as elements of E; sqrt2*sqrt3=sqrt6 closure; root sums/products; the generation theorem (every element = combo of basis {1,sqrt2,sqrt3,sqrt6}); basis dimension 4.
- **Role.** Concrete splitting field, companion to GaloisQ23. Self-contained.
- **Counts.** Qed 11 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith (E from GaloisQ23-style 4-tuples)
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

**Lemmas (300):**

| name | kind | role |
|---|---|---|
| `fp_coeff` | Fixpoint | Fixpoint fp_coeff |
| `fp_eq` | Definition | Definition fp_eq |
| `fp_eq_refl` | Lemma | Lemma fp_eq_refl |
| `fp_eq_sym` | Lemma | Lemma fp_eq_sym |
| `fp_eq_trans` | Lemma | Lemma fp_eq_trans |
| `fp_sth` | Lemma | Lemma fp_sth |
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
| `is_field_hom` | Definition | Definition is_field_hom |
| `field_hom_opp` | Lemma | Lemma field_hom_opp |
| `field_hom_comp` | Lemma | Lemma field_hom_comp |
| `lin_comb` | Fixpoint | Fixpoint lin_comb |
| `in_span` | Definition | Definition in_span |
| `spans` | Definition | Definition spans |
| `lin_indep` | Definition | Definition lin_indep |
| `is_basis` | Definition | Definition is_basis |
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
| `kappa_wd` | Lemma | Lemma kappa_wd |
| `lin_comb_app` | Lemma | Lemma lin_comb_app |
| `lin_comb_block` | Lemma | Lemma lin_comb_block |
| `tower_product_basis` | Theorem | ★ произведение базисов образует базис составного расширения M/F |
| `general_tower_law` | Theorem | ★★ общий закон башни степеней [M:F] = [M:L] * [L:F] для произвольных полей |
| `kron_of_is_field_hom` | Lemma | Lemma kron_of_is_field_hom |
| `kron_pows` | Fixpoint | Fixpoint kron_pows |
| `length_kron_pows` | Lemma | Lemma length_kron_pows |
| `lin_comb_map_shift` | Lemma | Lemma lin_comb_map_shift |
| `lin_comb_kron_pows` | Lemma | Lemma lin_comb_kron_pows |
| `kron_power_basis` | Theorem | ★ степенной базис {1, alpha, ..., alpha^(d-1)} длины deg p для F[x]/(p(x)) |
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
| `sd_kappa_wd` | Lemma | Lemma sd_kappa_wd |
| `lin_comb_vec_add` | Lemma | Lemma lin_comb_vec_add |
| `lin_comb_vec_eq` | Lemma | Lemma lin_comb_vec_eq |
| `in_span_F_dec_prop` | Lemma | Lemma in_span_F_dec_prop |
| `in_span_L_iff_F` | Lemma | Lemma in_span_L_iff_F |
| `lin_indep_L_extend` | Lemma | Lemma lin_indep_L_extend |
| `subextension_degree_divides` | Theorem | ★★ делимость степени промежуточного подполя [L:F] \| [M:F] |
| `Q_field_nontrivial` | Lemma | Lemma Q_field_nontrivial |
| `qx_is_field_hom` | Lemma | Lemma qx_is_field_hom |
| `qx_std_basis` | Lemma | Lemma qx_std_basis |
| `quad_tower_has_pow2_basis` | Theorem | ★ базис размера 2^h на каждом h-м этаже квадратичной башни QuadTower |
| `lead_nz_fp_len_Q` | Lemma | Lemma lead_nz_fp_len_Q |
| `irreducible_Q_to_fp` | Lemma | Lemma irreducible_Q_to_fp |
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
- **Imports.** stdlib.GroupTheory; stdlib.RingField; CauchyReal; algebra.FieldExtension; algebra.QuadraticExtension; algebra.IrreducibilityQ; algebra.QuadraticTower; algebra.KroneckerTowerQuintic; algebra.AlgebraicClosureProcess; Countability_Q; process.ProcessCore
- **E/R/R.** _Elements:_ многочлены в Q[x] и Q[x, y], знаковые евклидовы цепи Штурма, рациональные изолирующие отрезки [a, b], процессы Коши R : nat -> Q, простые числовые поля Q[x]/(M(x)) и канонические Qred-нормализованные элементы ступеней Qbar_field n. _Roles:_ разделённая разность Delta_P(x, y) как точный свидетель наклона; бесквадратное ядро sf(P) = P/gcd(P, P') как порождающий радикала; разность знакоперемен V(a) - V(b) как счётчик корней; двумерный аннулятор c(G(x, y)) как результант; башня Qbar_tower : ACP.AlgTower как процессное алгебраическое замыкание Q. _Rules:_ P(x) - P(y) = (x - y)*Delta_P(x, y), P \| sf(P)^m и автоматическая фундаментальность \|P(R_n)\| -> 0 => is_Cauchy R на отделённом от нулей P' отрезке; евклидова изоляция Штурма ровно V(a) - V(b) корней с шагом Безу–Липшица delta > 0 без Гейне–Бореля; замкнутость подполя вещественных алгебраических процессов с безмарковским отделителем; полная факторизация Кронекера в Q[x], разложение Кронекера–Трагера над Q[x]/(M(x)) и полное расщепление каждого непостоянного многочлена над Q и над каждой конечной ступенью Qbar_field m. _P4:_ алгебраические числа и алгебраическое замыкание Q-bar не требуют ни дедекиндовых сечений, ни леммы Цорна / аксиомы выбора: каждый вещественный корень есть класс эквивалентности рациональных процессов под конечным полиномиальным правилом, а Q-bar есть открытая вычислимая башня конечномерных полей Qbar_field n с каноническим лейбницевским равенством, где каждый элемент и каждое разложение локализованы на конечной ступени.
- **Classical counterpart.** Sturm's root-counting theorem (1829), univariate Hilbert Nullstellensatz (radical generation by squarefree core), Sylvester resultant arithmetic of algebraic numbers, Kronecker's polynomial factorization over Q[x] (1882), Kronecker-Trager primitive element splitting, and Steinitz's algebraic closure of Q (1910). Classical ZFC treatments prove root convergence via Dedekind completeness, Sturm's theorem via Heine-Borel compactness + LEM, algebraic subfield closure via embedding into C, real algebraic invertibility via Markov's principle or LEM, and the existence of Q-bar via Zorn's Lemma (Axiom of Choice) on maximal ideals; HERE all four layers hold constructively in 0 axioms over Q.
- **Tags.** sturm-theorem, divided-differences, squarefree, resultant, algebraic-numbers, kronecker-factorization, primitive-element, algebraic-closure, zorn-free, 0-axioms
- **Notes.** Карточка Carbon (сдача 04.12.2026), принята при сверке 04.12.2026: файл собран вне дерева, все объявления Closed under the global context (Print Assumptions). Оценка в карточке Carbon: 5 structural-theorem+synthesis.

**Lemmas (427):**

| name | kind | role |
|---|---|---|
| `qp_sth` | Lemma |  |
| `qp_ext` | Lemma |  |
| `qp_rth` | Lemma |  |
| `sca_qabs_wd` | Lemma |  |
| `qp_qred_eq` | Lemma |  |
| `qp_len_qred` | Lemma |  |
| `qp_eval_wd_x` | Lemma |  |
| `qp_eval_nil_zero` | Lemma |  |
| `qp_eval_compat` | Lemma |  |
| `qp_eval_add` | Lemma |  |
| `qp_eval_opp` | Lemma |  |
| `qp_eval_sub` | Lemma |  |
| `qp_eval_scale` | Lemma |  |
| `qp_eval_mul` | Lemma |  |
| `qp_eval_ext_Q` | Lemma |  |
| `qp_eval_diff_factor` | Theorem |  |
| `qp_div_diff_diag` | Theorem |  |
| `qp_div_diff_sym` | Lemma |  |
| `qp_div_diff_zero_poly` | Lemma |  |
| `qp_div_diff_compat` | Lemma |  |
| `qp_coeff_deriv` | Lemma |  |
| `qp_deriv_add` | Lemma |  |
| `qp_deriv_scale` | Lemma |  |
| `qp_scale_eq_mul_const` | Lemma |  |
| `qp_mul_const_const` | Lemma |  |
| `qp_deriv_mul` | Lemma |  |
| `qp_len_deriv` | Lemma |  |
| `qp_box_bound_nonneg` | Lemma |  |
| `qp_eval_le_box_bound` | Lemma |  |
| `qp_div_diff_bound_nonneg` | Lemma |  |
| `qp_div_diff_le_bound` | Lemma |  |
| `qp_lip_const_pos` | Lemma |  |
| `qp_eval_lipschitz` | Lemma |  |
| `qp_slope_lip_nonneg` | Lemma |  |
| `qp_div_diff_lipschitz` | Lemma |  |
| `qp_div_diff_near_deriv` | Lemma |  |
| `box_radius_pos` | Lemma |  |
| `in_interval_abs_le_radius` | Lemma |  |
| `sep_slope_from_deriv_at_left` | Lemma |  |
| `sep_slope_stability` | Lemma |  |
| `alg_root_auto_Cauchy` | Theorem |  |
| `alg_root_unique_class` | Theorem |  |
| `alg_bisect_gives_root` | Theorem |  |
| `qp_squarefree_bezout` | Lemma |  |
| `irreducible_is_squarefree` | Lemma |  |
| `squarefree_root_deriv_separated` | Theorem |  |
| `qp_mul_cancel_r` | Lemma |  |
| `qp_coprime_bezout` | Lemma |  |
| `qp_bezout_coprime` | Lemma |  |
| `qp_gauss` | Lemma |  |
| `qp_div_exact_of_divides` | Lemma |  |
| `qp_divides_len_le` | Lemma |  |
| `qp_deriv_pow` | Lemma |  |
| `exists_squarefree_divisor` | Lemma |  |
| `extract_coprime_power` | Lemma |  |
| `qp_squarefree_is_squarefree` | Theorem |  |
| `qp_pow_divides_compat` | Lemma |  |
| `qp_pow_add` | Lemma |  |
| `qp_sfg_divides_sfp` | Lemma |  |
| `qp_divides_pow_squarefree` | Theorem |  |
| `qp_eval_pow` | Lemma |  |
| `qabs_qpow` | Lemma |  |
| `qpow_pos` | Lemma |  |
| `qpow_nonneg` | Lemma |  |
| `qpow_mono_le` | Lemma |  |
| `qpow_reflect_lt` | Lemma |  |
| `gives_alg_root_iff_squarefree` | Theorem |  |
| `q_sgn_zero_iff` | Lemma |  |
| `q_sgn_neg_iff` | Lemma |  |
| `q_sgn_pos_iff` | Lemma |  |
| `q_sgn_pm1_of_nz` | Lemma |  |
| `q_sgn_wd` | Lemma |  |
| `q_sgn_same_of_near` | Lemma |  |
| `filter_nz_sgn_all_pm1` | Lemma |  |
| `count_sign_changes_cons2` | Lemma |  |
| `parity_sign_changes` | Lemma |  |
| `triple_opposite_var` | Lemma |  |
| `wsc_head_firm` | Lemma |  |
| `firm_head_filter_cons` | Lemma |  |
| `firm_chain_var_eq` | Theorem |  |
| `sturm_tail_invariants` | Lemma |  |
| `sturm_chain_sf_invariants` | Lemma |  |
| `q_min_le_l` | Lemma |  |
| `q_min_le_r` | Lemma |  |
| `q_min_pos` | Lemma |  |
| `q_max_ge_l` | Lemma |  |
| `q_max_ge_r` | Lemma |  |
| `qdiv_exact` | Lemma |  |
| `qabs_pos_of_nz` | Lemma |  |
| `pair_bezout_eta_spec` | Lemma |  |
| `chain_pair_eta_spec` | Lemma |  |
| `chain_quot_max_spec` | Lemma |  |
| `chain_lip_max_spec` | Lemma |  |
| `sturm_suffix_well_separated` | Lemma |  |
| `last_nonempty_irrel` | Lemma |  |
| `sturm_params_spec` | Lemma |  |
| `sturm_step_delta_pos` | Lemma |  |
| `sturm_non_double_zero` | Lemma |  |
| `sturm_local_dichotomy` | Theorem |  |
| `q_ceil_nat_gt` | Lemma |  |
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
| `qv_nth_map_seq` | Lemma |  |
| `qv_elim_vec_nth` | Lemma |  |
| `sca_firstn_len_exact` | Lemma |  |
| `sca_firstn_len_le` | Lemma |  |
| `sca_firstn_app_rem` | Lemma |  |
| `sca_skipn_len` | Lemma |  |
| `qv_lin_comb_app_prefix` | Lemma |  |
| `qv_lin_comb_app_exact` | Lemma |  |
| `qv_lin_comb_all_zero` | Lemma |  |
| `extract_pivot_spec` | Lemma |  |
| `last_app_nonempty` | Lemma |  |
| `qv_elim_lin_comb` | Lemma |  |
| `min_dep_poly_spec` | Theorem |  |
| `min_dep_poly_nonconst` | Corollary |  |
| `bp_eval_add` | Lemma |  |
| `bp_eval_opp` | Lemma |  |
| `bp_eval_sub` | Lemma |  |
| `bp_eval_scale_x` | Lemma |  |
| `bp_eval_mul` | Lemma |  |
| `bp_eval_pow` | Lemma |  |
| `bp_eval_of_y` | Lemma |  |
| `qp_eval_firstn_len` | Lemma |  |
| `bp_eval_drop_last_zero` | Lemma |  |
| `bp_nth_add` | Lemma |  |
| `bp_nth_opp` | Lemma |  |
| `bp_nth_scale_of_y` | Lemma |  |
| `bp_length_add` | Lemma |  |
| `bp_divmod_y_spec` | Lemma |  |
| `biv_divmod_spec` | Lemma |  |
| `nth_concat_blocks` | Lemma |  |
| `biv_flatten_nth` | Lemma |  |
| `horner_sum_zero` | Lemma |  |
| `qp_eval_as_horner` | Lemma |  |
| `bp_eval_as_horner` | Lemma |  |
| `bp_lin_comb_reduced_zero` | Lemma |  |
| `bp_eval_lin_comb_poly` | Lemma |  |
| `biv_red_one_entry00` | Lemma |  |
| `qp_eval_lin_comb_pows` | Lemma |  |
| `biv_annihilator_spec` | Theorem |  |
| `bp_eval_x_plus_y` | Lemma |  |
| `bp_eval_x_minus_y` | Lemma |  |
| `bp_eval_x_mul_y` | Lemma |  |
| `biv_annihilator_sqrt2_plus_sqrt3` | Example |  |
| `biv_annihilator_sqrt2_mul_sqrt3` | Example |  |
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
| `qp_eval_app` | Lemma |  |
| `qpow_inv_cancel` | Lemma |  |
| `qp_eval_rev_reciprocal` | Lemma |  |
| `qp_strip_zero_roots_spec` | Lemma |  |
| `prefix_max_abs_ge` | Lemma |  |
| `prefix_max_abs_nonneg` | Lemma |  |
| `alg_real_proc_inv` | Theorem |  |
| `algebraic_real_subfield_closure` | Theorem |  |
| `smallest_div_from_spec` | Lemma |  |
| `exists_prime_divisor_Z` | Lemma |  |
| `zp_eval_to_Q` | Lemma |  |
| `zp_eval_add` | Lemma |  |
| `zp_eval_scale` | Lemma |  |
| `zp_eval_mul` | Lemma |  |
| `qp_to_prim_Z_spec` | Lemma |  |
| `gauss_primitive_factorization` | Lemma |  |
| `z_divisors_complete` | Lemma |  |
| `z_tuples_complete` | Lemma |  |
| `qp_interp_pts_spec` | Lemma |  |
| `qp_len_linear` | Lemma |  |
| `qp_factor_root` | Lemma |  |
| `qp_zero_of_roots` | Lemma |  |
| `qp_eq_of_agree_nat` | Lemma |  |
| `qp_interp_nat_recover` | Lemma |  |
| `qp_monic_spec` | Lemma |  |
| `qp_find_nat_root_spec` | Lemma |  |
| `qp_search_candidates_spec` | Lemma |  |
| `qp_find_factor_spec` | Theorem |  |
| `qp_irreducible_dec` | Corollary |  |
| `qp_prod_list_app` | Lemma |  |
| `qp_factor_spec` | Theorem |  |
| `qp_factor_biquad_2_3` | Example |  |
| `qp_factor_sqrt2_plus_sqrt3_irr` | Example |  |
| `qp_factor_quintic_irr` | Example |  |
| `nf_dim_pos` | Lemma |  |
| `nf_eq_dec` | Lemma |  |
| `nf_iota_is_hom` | Lemma |  |
| `nf_nontrivial` | Lemma |  |
| `qp_x_irreducible` | Lemma |  |
| `qp_x_monic` | Lemma |  |
| `cr_sth` | Lemma |  |
| `cr_ext` | Lemma |  |
| `cr_add_comm` | Lemma |  |
| `cr_rth` | Lemma |  |
| `q_ring_hom_inj` | Lemma |  |
| `bp_eval_of_x` | Lemma |  |
| `bp_eval_lift_y` | Lemma |  |
| `bp_eval_comp_uni` | Lemma |  |
| `qp_eq_of_eval_all_Q` | Lemma |  |
| `bp_eval_as_poly_y` | Lemma |  |
| `bp_eq_of_eval_all_Q` | Lemma |  |
| `bp_eval_div_diff_biv` | Lemma |  |
| `qp_eval_bp_diag` | Lemma |  |
| `bp_eval_div_diff_diag_y` | Lemma |  |
| `qp_eval_second_div_diff` | Lemma |  |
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
| `rp_coeff_map_seq` | Lemma |  |
| `rp_shift_red_coeff` | Lemma |  |
| `rp_shift_red_compat` | Lemma |  |
| `rp_shift_red_nil` | Lemma |  |
| `rp_shift_red_add` | Lemma |  |
| `rp_shift_red_scale` | Lemma |  |
| `rp_monic_red_compat` | Lemma |  |
| `rp_monic_red_add` | Lemma |  |
| `rp_monic_red_scale` | Lemma |  |
| `rp_monic_red_short` | Lemma |  |
| `rp_app_monic_decomp` | Lemma |  |
| `rp_monic_red_poly_zero` | Lemma |  |
| `rp_monic_red_mul_poly_zero` | Lemma |  |
| `monic_kron_nontrivial` | Theorem |  |
| `rk_eval_poly_root` | Lemma |  |
| `rk_q_ring_hom` | Lemma |  |
| `fp_monic_F_spec` | Lemma |  |
| `fp_coeff_deriv_F` | Lemma |  |
| `fp_coprime_gauss` | Lemma |  |
| `fp_divides_same_len` | Lemma |  |
| `fp_factor_root_F` | Lemma |  |
| `rp_horner_div_spec` | Lemma |  |
| `rp_horner_div_monic` | Lemma |  |
| `rp_cancel_monic_linear` | Lemma |  |
| `fp_rem_len_lt` | Lemma |  |
| `qp_rem_linear` | Lemma |  |
| `alg_vec_zero_iff` | Lemma |  |
| `fp_rem_unique_F` | Lemma |  |
| `alg_vec_entry` | Lemma |  |
| `qp_rem_compat_M` | Lemma |  |
| `alg_vec_compat` | Lemma |  |
| `alg_vec_linear` | Lemma |  |
| `alg_vec_one_entry0` | Lemma |  |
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
| `length_pows_from_A` | Lemma |  |
| `alg_q_hom_spec` | Lemma |  |
| `alg_ring_nontrivial` | Lemma |  |
| `alg_vec_lin_comb_eval` | Lemma |  |
| `alg_mu_annihilates` | Lemma |  |
| `qp_deg_prod_list_ge` | Lemma |  |
| `alg_scan_factors_spec` | Lemma |  |
| `phi_s_is_hom` | Lemma |  |
| `phi_s_inj` | Lemma |  |
| `phi_s_q` | Lemma |  |
| `phi_s_x` | Lemma |  |
| `phi_s_eval_Q` | Lemma |  |
| `qp_eval_theta_A` | Lemma |  |
| `fp_eval_t_A_id` | Lemma |  |
| `gamma_plus_s_theta` | Lemma |  |
| `alg_good_shift_extract` | Theorem |  |
| `phis_pow_u0` | Lemma |  |
| `phis_kt_monom` | Lemma |  |
| `alg_vec_kt_monom` | Lemma |  |
| `theta_not_in_im_of_lt_dim` | Theorem |  |
| `nf_sep_bezout` | Lemma |  |
| `R_bad_spec` | Lemma |  |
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
| `kron_nil_iff` | Lemma |  |
| `eval_map_iota_Ks` | Lemma |  |
| `nf_bad_shift_eval_zero` | Theorem |  |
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
| `fp_len_monic_lin_F` | Lemma |  |
| `fp_len_linear_prod_F` | Lemma |  |
| `fp_divisor_of_linear_prod_splits` | Theorem |  |
| `fld_mul_0_r_F` | Lemma |  |
| `fld_mul_1_r_F` | Lemma |  |
| `fld_lin_root_0_F` | Lemma |  |
| `nf_eval_at_gen_id` | Lemma |  |
| `nf_adjoin_raw_spec` | Lemma |  |
| `nf_adjoin_one_root` | Theorem |  |
| `nf_split_linear_monic` | Lemma |  |
| `nf_split_linear` | Theorem |  |
| `tri_nat_ge_arg` | Lemma |  |
| `unpair_walk_shift` | Lemma |  |
| `unpair_walk_tri` | Lemma |  |
| `unpair_walk_diag` | Lemma |  |
| `unpair_pair_nat` | Lemma |  |
| `pair_nat_ge_snd` | Lemma |  |
| `decode_encode_nat_list` | Lemma |  |
| `decode_encode_QPoly` | Lemma |  |
| `prime_2` | Lemma |  |
| `eisenstein_Q_irr_and_len` | Lemma |  |
| `eisenstein_root_dim_bound` | Lemma |  |
| `nf_adjoin_raw_irr` | Lemma |  |
| `nf_adjoin_raw_monic` | Lemma |  |
| `nf_adjoin_step_spec` | Lemma |  |
| `Q_leibniz_eq_dec` | Lemma |  |
| `qp_qred_trim_unique` | Lemma |  |
| `nf_canon_equiv` | Lemma |  |
| `nf_canon_unique` | Lemma |  |
| `nf_canon_idem` | Lemma |  |
| `nf_canon_car_eq_iff` | Lemma |  |
| `nf_canon_car_eq_dec` | Lemma |  |
| `fc_tc_equiv` | Lemma |  |
| `nf_canon_nontrivial` | Lemma |  |
| `nf_to_canon_is_hom` | Lemma |  |
| `nf_from_canon_is_hom` | Lemma |  |
| `tc_fc_id` | Lemma |  |
| `nf_canon_lift_is_hom` | Lemma |  |
| `nf_canon_lift_inj` | Lemma |  |
| `enum_target_QPoly_spec` | Lemma |  |
| `hom_commutes_iota_Q` | Lemma |  |
| `map_hom_iota_Q` | Lemma |  |
| `eval_ext_hom_iota_Q` | Lemma |  |
| `Qbar_cemb_is_field_hom` | Theorem |  |
| `Qbar_iota_Q_is_hom` | Lemma |  |
| `Qbar_emb_shift_is_field_hom` | Lemma |  |
| `Qbar_rung_splits_target_from` | Lemma |  |
| `Qbar_splits_every_Q_poly` | Theorem |  |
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

