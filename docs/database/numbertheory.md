# Database - cluster `numbertheory`

_Generated from `numbertheory.json` by `generate.ps1` - do not edit by hand; edit the JSON._

**12 files / 234 Qed.** Score distribution: s5=0 / s4=0 / s3=0 / s2=8 / s1=4 / s0=0

---

## #647 - `src/numbertheory/ArithmeticFunctions.v` - score 1 (exposition)

**Arithmetic functions tau, sigma, phi over nat (computational)**

- **Topic.** divisors as a list, tau/sigma/phi defined from it, the divisors spec, concrete values (tau 12=6, sigma 12=28, phi 12=4) and multiplicativity examples on coprime arguments.
- **Role.** Number-theory foundation (divisor functions). Self-contained (nat). Feeds MobiusDirichlet, book Part XIII.
- **Counts.** Qed 23 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Arith List
- **E/R/R.** _Elements:_ натуральные n; список делителей divisors n. _Roles:_ tau/sigma/phi как роли-меры числа (счёт/сумма делителей, тотиент). _Rules:_ divisors через перебор; tau=length, sigma=sum, phi=счёт взаимно простых. _P4:_ арифметические функции вычислимы конечным перебором (Element, vm_compute); мультипликативность проверена на конкретных coprime парах.
- **Classical counterpart.** The arithmetic functions tau (divisor count), sigma (divisor sum), phi (Euler totient) and their multiplicativity are classical; NEW: nothing — a clean computational nat formalization with vm_compute examples, 0 axioms.
- **Tags.** arithmetic-functions, totient, divisors, computational, exposition

**Lemmas (8):**

| name | kind | role |
|---|---|---|
| `prime_coprime_below` | Lemma | простое взаимно просто с меньшими |
| `divisors/tau/sigma/phi` | Definition | делители и три функции |
| `divisors_spec` | Lemma | характеризация списка делителей |
| `divisors_12/tau_12/sigma_12/phi_12` | Example | конкретные значения для 12 |
| `tau_1/sigma_1/phi_1/tau_7/sigma_7/phi_7/phi_8` | Example | значения для 1,7,8 (vm_compute) |
| `tau_mult_12/sigma_mult_12/phi_mult_12/phi_mult_15/tau_mult_15` | Example | мультипликативность на coprime парах |
| `coprime_below_5/coprime_below_5_general` | Example | взаимная простота |
| `one_in_divisors/self_in_divisors/tau_ge_1` | Lemma | 1 и n — делители; tau≥1 |

**Key lemmas (deep):**

- **`divisors_spec`** - Характеризация списка делителей (d в divisors n ⟺ d\|n в диапазоне) — основа корректности tau/sigma/phi. Element-сторона: делители = конечный вычислимый список (P4), функции считаются перебором. _(divisors, computational)_
- **`phi_mult_15`** - phi(15)=phi(3)·phi(5) — мультипликативность тотиента на coprime аргументах, проверена конкретно (полная мультипликативность доказана в ChineseRemainder.phi_mult). Демонстрирует ключевое свойство как вычисление. _(multiplicative, totient)_

**Uniqueness - score 1 (exposition).** Арифметические функции tau/sigma/phi над nat вычислительно (списком делителей) + конкретные значения и мультипликативность на примерах.
> _Caveat:_ Полностью стандартная теория чисел; ценность — чистая 0-аксиомная вычислимая формализация (питает Möbius/книгу), не новый результат.

---

## #648 - `src/numbertheory/ChineseRemainder.v` - score 2 (methods)

**Chinese Remainder Theorem + multiplicativity of phi**

- **Topic.** Modular inverse existence for coprime moduli, CRT existence and uniqueness mod m*n, the CRT pairing bijection, and phi(m*n)=phi(m)*phi(n) for coprime m,n; concrete examples.
- **Role.** Number theory (CRT). Self-contained (nat). Supplies phi multiplicativity to ArithmeticFunctions.
- **Counts.** Qed 17 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Arith List Permutation
- **E/R/R.** _Elements:_ вычеты по m, n, m·n; пары вычетов. _Roles:_ CRT-биекция между Z/mn и Z/m × Z/n; обратимость как роль. _Rules:_ coprime ⟹ существует обратный; CRT существование+единственность; phi мультипликативна. _P4:_ CRT конструктивен (Element, вычислимый обратный); мультипликативность phi — счёт биекции.
- **Classical counterpart.** The Chinese Remainder Theorem (existence + uniqueness) and multiplicativity of Euler's totient are classical; NEW: nothing — a constructive nat formalization (modular inverse, CRT bijection => phi multiplicative), 0 axioms.
- **Tags.** CRT, totient, modular-inverse, constructive, methods

**Lemmas (10):**

| name | kind | role |
|---|---|---|
| `mod_inverse_exists` | Lemma | обратный по модулю для coprime |
| `crt_exists` | Theorem | ★ CRT: решение системы вычетов существует |
| `coprime_divides_mul` | Lemma | coprime делимость произведения |
| `crt_unique` | Theorem | ★ CRT: решение единственно mod m·n |
| `crt_3_5/crt_3_5_exists/crt_unique_11_26/inverse_2_mod_15` | Example | конкретные CRT-примеры |
| `NoDup_map_inj/NoDup_list_prod` | Lemma | вспомогательные о NoDup/произведении списков |
| `coprime_of_mul_l/r/mod_mod_mul_l/r` | Lemma | coprime и mod через произведение |
| `crt_pair` | Definition | пара (k mod m, k mod n) |
| `phi_mult` | Theorem | ★ phi(m·n)=phi(m)·phi(n) (coprime) |
| `phi_mult_3_5/phi_mult_8_9` | Example | конкретная мультипликативность |

**Key lemmas (deep):**

- **`crt_exists`** - CRT существование, конструктивно: для coprime m,n система вычетов имеет решение — через явный модульный обратный. Element-сторона: решение ВЫЧИСЛЯЕТСЯ, не постулируется. _(CRT, constructive)_
- **`phi_mult`** - phi(m·n)=phi(m)·phi(n) для coprime — выведено из CRT-биекции (crt_pair взаимно однозначна на единицах). Мультипликативность тотиента как СЛЕДСТВИЕ структурной биекции, не отдельный факт. _(totient, multiplicative, bijection)_

**Uniqueness - score 2 (methods).** CRT (существование+единственность) конструктивно над nat + мультипликативность phi как следствие CRT-биекции.
> _Caveat:_ CRT и мультипликативность phi классичны; вклад — чистая конструктивная 0-аксиомная формализация, не новый результат.

---

## #649 - `src/numbertheory/EuclidInfinitude.v` - score 1 (exposition)

**Euclid's infinitude of primes**

- **Topic.** A prime divides n! for primes up to n; hence there is a prime above any N (via factorial+1), and no finite list contains all primes; example: a prime above 100.
- **Role.** Number theory (Euclid). Self-contained (nat, uses is_prime/divides/fact).
- **Counts.** Qed 5 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Arith List; stdlib primes (is_prime, fact)
- **E/R/R.** _Elements:_ простые числа; факториал fact n; конечные списки простых. _Roles:_ бесконечность простых как ПРАВИЛО (нет конечного списка-всех). _Rules:_ p\|fact n для p≤n; простое выше N через fact+1; нет конечного списка всех простых. _P4:_ бесконечность простых = role-limit-правило (всегда есть больший), каждый конкретный больший простой актуален (Element).
- **Classical counterpart.** Euclid's theorem (infinitely many primes) is classical (c. 300 BC); NEW: nothing — a clean nat formalization (a prime above N via N!+1, primes not contained in any finite list), 0 axioms.
- **Tags.** euclid, primes, infinitude, no-maximum, exposition

**Lemmas (5):**

| name | kind | role |
|---|---|---|
| `divides_fact` | Lemma | p ≤ n ⟹ p \| n! |
| `exists_larger_prime` | Theorem | ★ для любого N есть простое > N |
| `in_le_fold_max` | Lemma | элемент списка ≤ его максимума |
| `primes_not_finite` | Theorem | ★ нет конечного списка всех простых |
| `prime_above_100` | Example | конкретное простое > 100 |

**Key lemmas (deep):**

- **`exists_larger_prime`** - Евклид: для любого N существует простое > N (через простой делитель N!+1). Role-limit-узор «нет максимума» (как no_maximal_cardinality / no_maximal_rung): бесконечность простых — правило восхождения, не завершённое множество. _(euclid, primes, no-maximum)_
- **`primes_not_finite`** - Никакой конечный список не содержит все простые — прямая формулировка бесконечности как отрицания конечной полноты. P4-форма: бесконечность = свойство правила, не объекта. _(infinitude, role-limit)_

**Uniqueness - score 1 (exposition).** Бесконечность простых (Евклид) над nat: простое выше любого N, нет конечного списка всех простых — role-limit-узор «нет максимума».
> _Caveat:_ Теорема Евклида — древнейшая классика; ценность — чистая формализация + связь с узором no-maximum, не новый результат.

---

## #650 - `src/numbertheory/EulerFermat.v` - score 2 (methods)

**Fermat's little theorem via the permuted-residues product**

- **Topic.** The product of residues a*x over x=1..p-1 is a permutation of 1..p-1 (cancellation by coprimality), giving a^(p-1) = 1 mod p; corollary a^p = a; concrete examples (3^6 mod 7, etc.).
- **Role.** Number theory (Fermat, full proof). Self-contained (nat, Permutation).
- **Counts.** Qed 14 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Arith List Permutation; stdlib primes
- **E/R/R.** _Elements:_ вычеты 1..p-1; произведения a·x mod p. _Roles:_ умножение на a = перестановка вычетов (роль-биекция); Ферма как её следствие. _Rules:_ a·x mod p — перестановка ⟹ произведение инвариантно ⟹ a^(p−1)=1. _P4:_ Ферма доказана конечным перестановочным аргументом (Element, vm_compute примеры).
- **Classical counterpart.** Fermat's little theorem (a^(p-1) = 1 mod p) is classical; NEW: nothing — a full nat proof via the permuted-residues product argument, 0 axioms, plus computational examples.
- **Tags.** fermat, primes, permutation-argument, methods

**Lemmas (8):**

| name | kind | role |
|---|---|---|
| `NoDup_map_local/Nprod/Nprod_perm/Nprod_map_mult/Nprod_map_cong` | Lemma/Definition | произведение списка, инвариантность к перестановке |
| `mod_eq_divides_sub/divides_sub_mod_eq` | Lemma | равенство по модулю ⟺ делимость разности |
| `mod_mul_cancel_l` | Lemma | сокращение на a при coprime |
| `prime_divides_Nprod/not_p_divides_fact` | Lemma | простое не делит произведение единиц |
| `res` | Definition | умножение-вычет (a·x) mod p |
| `fermat_little` | Theorem | ★ a^(p−1) ≡ 1 mod p |
| `fermat_pow_p` | Corollary | a^p ≡ a |
| `fermat_3_7/fermat_2_11/fermat_5_13` | Example | конкретные проверки |

**Key lemmas (deep):**

- **`fermat_little`** - Малая теорема Ферма полным аргументом: умножение на a переставляет вычеты 1..p−1, потому их произведение инвариантно, откуда a^(p−1)≡1. Не вычислительный частный случай (как FiniteFieldFp.fermat5), а ОБЩЕЕ доказательство для произвольного простого p. Element-сторона: конечная перестановка. _(fermat, permutation-argument, general)_
- **`mod_mul_cancel_l`** - Сокращение на a по модулю простого (при ~p\|a) — несущая лемма перестановочного аргумента. Локализует, почему именно простота даёт биекцию вычетов. _(cancellation, prime)_

**Uniqueness - score 2 (methods).** Малая теорема Ферма ОБЩИМ перестановочным аргументом над nat (не частный вычислительный случай) + следствие a^p=a.
> _Caveat:_ Ферма классичен; вклад — полное конструктивное доказательство для произвольного p (контраст с конкретными F5/F7), не новый результат.

---

## #651 - `src/numbertheory/EulerTheorem.v` - score 2 (methods)

**Euler's theorem a^phi(n) = 1 mod n via the units**

- **Topic.** The units mod n (coprime residues) as a list, phi = length of units, units closed under multiplication-cancellation, and Euler's theorem a^phi(n)=1 mod n for coprime a; examples (2^phi(9) mod 9, etc.).
- **Role.** Number theory (Euler, generalizing Fermat). Self-contained (nat).
- **Counts.** Qed 13 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Arith List Permutation
- **E/R/R.** _Elements:_ единицы mod n (взаимно простые вычеты); их список units n. _Roles:_ группа единиц как роль; умножение на a — перестановка единиц. _Rules:_ phi = \|units\|; умножение на coprime a переставляет единицы ⟹ a^phi=1. _P4:_ Эйлер доказан через конечную группу единиц (Element); обобщает Ферма с простого на любое n.
- **Classical counterpart.** Euler's theorem (a^phi(n) = 1 mod n for coprime a,n) generalizing Fermat is classical; NEW: nothing — a nat proof via the group of units, 0 axioms, with examples.
- **Tags.** euler, units, totient, methods

**Lemmas (6):**

| name | kind | role |
|---|---|---|
| `gcd_mod_n/coprime_mult/mod_mul_cancel_coprime` | Lemma | gcd, coprime, сокращение |
| `units` | Definition | список единиц mod n (взаимно простые) |
| `phi_eq_length_units/units_spec/units_lt/units_nodup` | Lemma | phi=\|units\|, характеризация, без дубликатов |
| `gcd_Nprod_units` | Lemma | произведение единиц взаимно просто с n |
| `euler_theorem` | Theorem | ★ a^phi(n) ≡ 1 mod n (coprime a) |
| `euler_2_9/euler_3_10/euler_2_15/phi_7_is_6` | Example | конкретные проверки |

**Key lemmas (deep):**

- **`euler_theorem`** - Теорема Эйлера через группу единиц: умножение на coprime a переставляет единицы mod n, произведение инвариантно ⟹ a^phi(n)≡1. Обобщает Ферма (n простое ⟹ phi=p−1) на ПРОИЗВОЛЬНОЕ n. Element-сторона: конечная группа единиц. _(euler, units, generalizes-fermat)_
- **`phi_eq_length_units`** - phi(n) = длина списка единиц — связывает тотиент с РАЗМЕРОМ группы единиц, ядро доказательства Эйлера (порядок элемента делит порядок группы). _(totient, units)_

**Uniqueness - score 2 (methods).** Теорема Эйлера a^phi(n)=1 через конечную группу единиц над nat, обобщая Ферма на любое n.
> _Caveat:_ Теорема Эйлера классична; вклад — конструктивная формализация через units, не новый результат.

---

## #652 - `src/numbertheory/MobiusDirichlet.v` - score 2 (methods)

**Mobius function and Dirichlet convolution (computational)**

- **Topic.** Dirichlet convolution dconv, its commutativity (via divisor-complement pairing), the Mobius function mu from squarefree factorization, the unit/epsilon/id/phi arithmetic functions, Mobius inversion and Gauss totient sum as examples.
- **Role.** Number theory (Mobius/Dirichlet). Self-contained (nat/Z). Builds on factorization.
- **Counts.** Qed 21 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Arith ZArith List Permutation
- **E/R/R.** _Elements:_ арифметические функции nat→Z; делители и их дополнения. _Roles:_ свёртка Дирихле как роль-произведение функций; mu как знак по squarefree. _Rules:_ dconv f g n = sum по делителям; коммутативна через парность делителей; mu по факторизации. _P4:_ свёртка и mu вычислимы конечным перебором делителей (Element, vm_compute).
- **Classical counterpart.** The Mobius function, Dirichlet convolution, Mobius inversion and the totient/divisor identities are classical; NEW: nothing — a computational nat/Z formalization (Dirichlet convolution commutative, divisor pairing, mu via squarefree factorization), 0 axioms.
- **Tags.** mobius, dirichlet-convolution, totient, computational, methods

**Lemmas (9):**

| name | kind | role |
|---|---|---|
| `Zsum_perm/NoDup_map_local` | Lemma | сумма инвариантна к перестановке |
| `div_div_cancel/divisor_complement/divisors_pairing` | Lemma | ★ парность делителей d ↔ n/d |
| `dconv` | Definition | свёртка Дирихле |
| `dconv_comm` | Theorem | ★ свёртка коммутативна (через парность) |
| `factorize_aux/factorize/no_dup_bool/mu` | Fixpoint/Definition | факторизация и функция Мёбиуса |
| `arith_one/eps/id/phi_Z` | Definition | функции 1, eps, id, phi как nat→Z |
| `factorize_12/30/mu_1/2/6/30/4/12` | Example | конкретные факторизации и значения mu |
| `mobius_sum_identity/gauss_totient_sum/mobius_inversion_phi` | Example | ★ тождества Мёбиуса и Гаусса |
| `mobius_id_comm/gauss_comm/dconv_one_r/dconv_mu_one_12` | Theorem/Lemma/Example | коммутативность сверток, свертка с 1 |

**Key lemmas (deep):**

- **`dconv_comm`** - Свёртка Дирихле коммутативна — доказано через парность делителей (d ↔ n/d, divisors_pairing). Ядро мультипликативной теории: коммутативность свёртки = структурное свойство решётки делителей, не вычисление по случаям. _(dirichlet-convolution, commutative, divisor-pairing)_
- **`mobius_inversion_phi`** - Обращение Мёбиуса на примере тотиента (phi через mu*id) — связывает mu, свёртку и phi в одно тождество. Element-сторона: проверено vm_compute, но опирается на структурную коммутативность свёртки. _(mobius-inversion, totient)_

**Uniqueness - score 2 (methods).** Функция Мёбиуса и свёртка Дирихле вычислительно над nat/Z: коммутативность свёртки через парность делителей, обращение Мёбиуса, тождество Гаусса.
> _Caveat:_ Мёбиус, свёртка Дирихле и обращение классичны; вклад — чистая вычислимая формализация, не новый результат.

---

## #653 - `src/numbertheory/PrimeCounting.v` - score 1 (exposition)

**Prime-counting pi(x) via the sieve (computational)**

- **Topic.** pi(x) = length of the sieve up to x, concrete computed values (pi 10=4, pi 100=25, pi 1000=168), the sieve membership spec, monotonicity, and pi(x)>=1 for x>=2.
- **Role.** Number theory (prime counting, computational). Self-contained (nat, uses sieve).
- **Counts.** Qed 9 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Arith List; stdlib sieve
- **E/R/R.** _Elements:_ решето sieve x; простые ≤ x. _Roles:_ pi(x) как роль-счётчик простых до x. _Rules:_ pi = длина решета; монотонность по x. _P4:_ pi(x) вычислима решетом для конкретных x (Element, vm_compute: pi 1000=168); асимптотика (ТРПЧ) — role-limit, не здесь.
- **Classical counterpart.** The prime-counting function pi(x) and concrete values (pi(1000)=168) are classical; NEW: nothing — a computational sieve-based pi with verified values and monotonicity, 0 axioms.
- **Tags.** prime-counting, sieve, computational, exposition

**Lemmas (6):**

| name | kind | role |
|---|---|---|
| `pi` | Definition | число простых ≤ x = длина решета |
| `pi_10/pi_30/pi_100/pi_1000` | Example | ★ конкретные значения (pi 1000=168) |
| `in_sieve_iff` | Lemma | характеризация членства в решете |
| `pi_monotone` | Lemma | pi монотонна по x |
| `two_in_sieve/pi_ge_1` | Lemma | 2 в решете; pi≥1 при x≥2 |
| `pi_grows` | Example | pi 10 < pi 1000 |

**Key lemmas (deep):**

- **`pi_1000`** - pi(1000)=168 — вычислено решетом и машинно-проверено (vm_compute). Element-сторона теории распределения простых: конкретные значения АКТУАЛЬНЫ (P4), тогда как асимптотический закон ТРПЧ (pi(x)~x/ln x) остаётся role-limit (требует анализа/вещественных). _(prime-counting, computational, concrete)_
- **`pi_monotone`** - pi монотонна по x — базовое структурное свойство (больше диапазон ⟹ не меньше простых). Делает счётчик корректной мерой. _(monotone, counting)_

**Uniqueness - score 1 (exposition).** Функция pi(x) решетом вычислительно: проверенные значения (pi 1000=168), монотонность — Element-сторона распределения простых.
> _Caveat:_ pi(x) и её значения классичны; ценность — машинно-проверенная вычислимость, асимптотика (ТРПЧ) не затронута. Не новый результат.

---

## #654 - `src/numbertheory/PrimeFactorization.v` - score 2 (methods)

**Fundamental theorem of arithmetic: prime factorization exists and is unique**

- **Topic.** prod_list, Euclid's lemma (p|ab => p|a or p|b), existence of a prime factor and of a full factorization, and uniqueness of the prime factorization up to permutation; the FTA and a concrete example.
- **Role.** Number theory (FTA, full proof). Self-contained (nat). Foundational for the cluster.
- **Counts.** Qed 21 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Arith List Permutation
- **E/R/R.** _Elements:_ натуральные n; списки простых множителей. _Roles:_ разложение на простые как роль-представление; единственность = роль-каноничность. _Rules:_ лемма Евклида p\|ab⟹p\|a∨p\|b; существование разложения; единственность до перестановки. _P4:_ разложение существует и единственно (Element, конструктивно); каждое разложение — конечные данные.
- **Classical counterpart.** The Fundamental Theorem of Arithmetic (existence + uniqueness of prime factorization) and Euclid's lemma are classical; NEW: nothing — a full constructive nat proof (factor existence, Euclid's lemma, uniqueness up to permutation), 0 axioms.
- **Tags.** FTA, factorization, euclid-lemma, primes, methods

**Lemmas (10):**

| name | kind | role |
|---|---|---|
| `prod_list/prod_nil/prod_cons/prod_app` | Definition/Lemma | произведение списка |
| `Forall_app_intro/elim/divides_iff_Ndivide` | Lemma | вспомогательные о Forall/делимости |
| `is_prime_bool_true_is_prime/is_prime_2/is_prime_3` | Lemma | простота 2,3 |
| `prime_divisor_1_or_self/prime_coprime_of_not_divides` | Lemma | делители простого; coprime |
| `euclid_lemma` | Lemma | ★ лемма Евклида p\|ab⟹p\|a∨p\|b |
| `factor_exists/exists_prime_divisor` | Lemma | существование (простого) делителя |
| `prime_eq_of_divides/prime_in_of_divides_prod/prod_one_all_primes_nil` | Lemma | простое делит произведение ⟹ в списке |
| `prime_factorization_unique` | Theorem | ★ единственность разложения (до перестановки) |
| `fundamental_theorem_of_arithmetic` | Theorem | ★ ОТА: существование+единственность |
| `factorization_12/factorization_12_unique` | Example | конкретное разложение 12 и его единственность |

**Key lemmas (deep):**

- **`fundamental_theorem_of_arithmetic`** - Основная теорема арифметики полностью: всякое n≥1 раскладывается на простые единственным образом (до перестановки). Конструктивно над nat. Element-сторона: разложение — конечные данные, единственность = каноничность представления. _(FTA, factorization, uniqueness)_
- **`euclid_lemma`** - Лемма Евклида (p\|ab⟹p\|a∨p\|b) — несущая для единственности разложения. Та же роль, что в алгебре (RationalRootTest/Gauss): простота как неделимость-генератор. _(euclid-lemma, prime, load-bearing)_

**Uniqueness - score 2 (methods).** Основная теорема арифметики (существование + единственность разложения) полным конструктивным доказательством над nat, через лемму Евклида.
> _Caveat:_ ОТА — фундаментальная классика; вклад — чистое 0-аксиомное конструктивное доказательство, не новый результат.

---

## #655 - `src/numbertheory/VonMangoldt.v` - score 2 (methods)

**Von Mangoldt Lambda and Chebyshev psi in exponent form (log-free)**

- **Topic.** Prime-power detection, Lambda in exponent form (the prime if n is a prime power), the multiplicative mangoldt_prod = n identity (log-free), psi in exponent form, and verified values.
- **Role.** Number theory (von Mangoldt/Chebyshev, log-free). Self-contained (nat). Bridges toward the zeta/PNT material.
- **Counts.** Qed 15 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Arith List
- **E/R/R.** _Elements:_ натуральные n; степени простых; экспонент-форма Lambda. _Roles:_ Lambda как роль «n=степень простого ⟹ это простое»; psi как сумматорная роль. _Rules:_ is_prime_power_bool; mangoldt_prod = произведение = n (лог-свободно); psi_exp. _P4:_ Lambda/psi в ЭКСПОНЕНТ-форме избегают вещественного log (Element, vm_compute); связь с дзета/ТРПЧ — role-limit.
- **Classical counterpart.** The von Mangoldt function Lambda, the Chebyshev psi function and the identity prod_{d\|n} = n (log form sum_{d\|n} Lambda = log n) are classical; NEW: nothing — an exponent-form nat formalization avoiding logs, with verified values, 0 axioms.
- **Tags.** von-mangoldt, chebyshev-psi, log-free, prime-power, methods

**Lemmas (5):**

| name | kind | role |
|---|---|---|
| `is_pow_aux/is_prime_power_bool` | Fixpoint/Definition | детектор степени простого |
| `Lambda_exp/mangoldt_prod/psi_exp` | Definition | Lambda, мультипликативная форма, psi (экспоненты) |
| `Lambda_1/2/3/4/8/9/6/12` | Example | ★ значения Lambda (степени простых vs составные) |
| `mangoldt_prod_12/8/mangoldt_identity_upto_20` | Example | ★ тождество произведения = n |
| `psi_exp_1/4/10/psi_exp_grows` | Example | значения psi и рост |

**Key lemmas (deep):**

- **`mangoldt_identity_upto_20`** - Тождество фон Мангольдта в ЛОГ-СВОБОДНОЙ мультипликативной форме: произведение по структуре степеней-простых = n, проверено до 20 (vm_compute). Элегантный P4-приём: классическое sum_{d\|n} Lambda(d)=log n переписано как произведение = n, избегая вещественного логарифма (Element). _(von-mangoldt, log-free, identity)_
- **`Lambda_4`** - Lambda(4)=2 (4=2², степень простого ⟹ значение = само простое), Lambda(6)=1 (составное вне степени ⟹ 1). Конкретно показывает экспонент-форму, отличающую степени простых от прочих. _(lambda, prime-power)_

**Uniqueness - score 2 (methods).** Функция фон Мангольдта и psi Чебышёва в ЭКСПОНЕНТ-форме над nat, избегающей вещественного log (мультипликативное тождество = n) — лог-свободный P4-приём.
> _Caveat:_ Lambda, psi и тождество классичны; вклад — лог-свободная вычислимая формулировка (мост к дзета/ТРПЧ), не новый результат.

---

## #2142 - `src/numbertheory/Bezout.v` - score 2 (methods)

**Fuel-Bounded Euclidean GCD on Natural Numbers and Greatest Common Divisor Property**

- **Topic.** Defines fuel-bounded Euclidean gcd_fuel and gcd a b := gcd_fuel (S a) a b on nat, proving fuel invariance, step equation gcd a b = gcd (b mod a) a, common divisibility, universal greatest-divisor property (gcd_largest), and positivity. Bezout coefficients, Euclid's lemma, gcd_comm, and gcd_unique are deferred in comments.
- **Role.** Establishes fuel-bounded Euclidean gcd properties on nat using divides from numbertheory/FTA.v.
- **Counts.** Qed 23 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, Arith.PeanoNat, Arith.Wf_nat, micromega.Lia, setoid_ring.ArithRing; ToS: cs.MuRecursion, numbertheory.FTA
- **E/R/R.** _Elements:_ Natural numbers a, b, d : nat and explicit recursion fuel bounds. _Roles:_ Common divisors d of (a, b) and Euclidean result gcd a b as greatest common divisor. _Rules:_ Step (a, b) \|-> (b mod a, a) preserves common divisors and strictly decreases the first argument. _P4:_ Termination uses explicit finite fuel S a via b mod S a' < S a' without infinite descent.
- **Classical counterpart.** Euclidean GCD and Bezout's identity ax + by = gcd(a,b); here ONLY fuel-bounded Euclidean gcd on nat and greatest-divisor properties are proved, without Bezout coefficients.
- **Tags.** number-theory, gcd, euclidean-algorithm, 0-axioms
- **Notes.** Фактический счёт: 23 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 25 объявлений Closed under the global context. Шапка в строках 20–21 заявляет [gcd_comm] и [gcd_unique], тогда как строки 228–235 откладывают оба утверждения; импорты Wf_nat, ArithRing и MuRecursion не используются. Карточка Carbon (этап 1, порция 09, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (25):**

| name | kind | role |
|---|---|---|
| `gcd_fuel` | Fixpoint | рекурсивное вычисление алгоритма Евклида с запасом топлива |
| `gcd` | Definition | наибольший общий делитель с достаточным запасом топлива S a |
| `gcd_4_6` | Example | проверка равенства НОД 4 и 6 числу 2 |
| `gcd_12_18` | Example | проверка равенства НОД 12 и 18 числу 6 |
| `gcd_7_5` | Example | проверка взаимной простоты 7 и 5 |
| `gcd_0_5` | Example | проверка равенства gcd 0 5 числу 5 |
| `gcd_5_0` | Example | проверка равенства gcd 5 0 числу 5 |
| `gcd_100_75` | Example | проверка равенства НОД 100 и 75 числу 25 |
| `gcd_fuel_invariant` | Lemma | независимость результата gcd_fuel от топлива при fuel >= S a |
| `gcd_fuel_eq_gcd` | Lemma | совпадение gcd_fuel с gcd при fuel >= S a |
| `gcd_0_l` | Lemma | тождество gcd 0 b = b |
| `gcd_a_0` | Lemma | тождество gcd a 0 = a |
| `gcd_step` | Lemma | уравнение евклидова шага gcd a b = gcd (b mod a) a при a > 0 |
| `gcd_fuel_divides_both` | Lemma | делимость a и b на gcd_fuel при достаточном топливе |
| `gcd_divides_a` | Theorem | делимость первого аргумента a на gcd a b |
| `gcd_divides_b` | Theorem | делимость второго аргумента b на gcd a b |
| `gcd_fuel_largest` | Lemma | делимость gcd_fuel на всякий общий делитель a и b |
| `gcd_largest` | Theorem | делимость gcd a b на любой общий делитель d чисел a и b |
| `divides_pos_le` | Lemma | оценка d <= n для делителя положительного числа n > 0 |
| `gcd_pos` | Theorem | положительность gcd a b > 0 при положительности хотя бы одного аргумента |
| `gcd_0_0` | Theorem | вырожденное равенство gcd 0 0 = 0 |
| `gcd_largest_4_6` | Example | вывод делимости на 2 из общей делимости чисел 4 и 6 |
| `gcd_coprime` | Example | проверка равенства gcd 7 11 = 1 |
| `gcd_pow_2` | Example | проверка равенства gcd 8 12 = 4 |
| `gcd_two_primes` | Example | проверка равенства gcd 7 13 = 1 |

**Key lemmas (deep):**

- **`gcd_fuel_invariant`** - При условиях S a <= fuel1 и S a <= fuel2 индукцией по fuel1 с оценкой b mod S a' < S a' доказывает gcd_fuel fuel1 a b = gcd_fuel fuel2 a b. _(euclidean-algorithm, fuel-invariance, 0-axioms)_
- **`gcd_fuel_divides_both`** - При S a <= fuel индукцией по топливу доказывает divides (gcd_fuel fuel a b) a /\ divides (gcd_fuel fuel a b) b через Nat.div_mod. _(gcd, divisibility, 0-axioms)_
- **`gcd_largest`** - Для любых a, b, d из посылок divides d a и divides d b выводит divides d (gcd a b), устанавливая универсальное свойство НОД. _(gcd, universal-property, 0-axioms)_

**Uniqueness - score 2 (methods).** Топливная формализация алгоритма Евклида на nat с доказательством общей делимости и универсального свойства наибольшего делителя без аксиом.
> _Caveat:_ Вопреки имени Bezout.v и шапке (строки 20–21), линейное представление Безу, лемма Евклида, коммутативность gcd_comm, единственность gcd_unique и связь с mu_le_max (cs.MuRecursion импортирован вхолостую) НЕ доказаны.

---

## #2143 - `src/numbertheory/FTA.v` - score 2 (methods)

**Constructive Existence of Prime Factorization via Smallest-Divisor Search**

- **Topic.** Defines divides, divides_b, is_prime, and fuel-bounded recursive factorization factorize n := factorize_fuel n n using smallest_divisor from cs.MuRecursion. Proves smallest_divisor_is_prime and that factorize n yields a list of primes with product n (fta_existence).
- **Role.** Establishes constructive prime-factorization existence and divisibility primitives in numbertheory, supplying divides to Bezout.v.
- **Counts.** Qed 34 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, Arith.PeanoNat, Lists.List, micromega.Lia; ToS: cs.MuRecursion
- **E/R/R.** _Elements:_ Natural numbers n >= 2, divisors d in [2, n], and prime factor lists. _Roles:_ Boolean divisor test divides_b and primality predicate is_prime. _Rules:_ Transitivity of divides makes the smallest divisor d >= 2 prime, and exact division n / d strictly decreases n. _P4:_ Factorization terminates within finite fuel n by repeatedly extracting the canonical smallest prime divisor.
- **Classical counterpart.** Fundamental Theorem of Arithmetic; here ONLY constructive prime-factorization existence is proved via mu_le smallest-divisor search, deferring uniqueness.
- **Tags.** number-theory, fundamental-theorem-of-arithmetic, prime-factorization, 0-axioms
- **Notes.** Фактический счёт: 34 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 41 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 09, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (41):**

| name | kind | role |
|---|---|---|
| `divides` | Definition | пропозициональное отношение делимости n на d |
| `divides_mod_iff` | Lemma | равносильность делимости при d > 0 равенству n mod d = 0 |
| `divides_b` | Definition | булева проверка делимости с разбором d = 0 |
| `divides_b_iff` | Lemma | корректность divides_b при положительном делителе d > 0 |
| `divides_refl` | Lemma | рефлексивность делимости натуральных чисел |
| `divides_1` | Lemma | делимость любого натурального числа на 1 |
| `is_prime` | Definition | простота числа как n >= 2 без делителей в [2, n) |
| `is_prime_b` | Definition | булев тест простоты через mu_le до n - 1 |
| `prime_2` | Example | истинность is_prime_b для числа 2 |
| `prime_3` | Example | истинность is_prime_b для числа 3 |
| `prime_5` | Example | истинность is_prime_b для числа 5 |
| `prime_7` | Example | истинность is_prime_b для числа 7 |
| `prime_11` | Example | истинность is_prime_b для числа 11 |
| `not_prime_4` | Example | ложность is_prime_b для составного числа 4 |
| `not_prime_9` | Example | ложность is_prime_b для составного числа 9 |
| `not_prime_15` | Example | ложность is_prime_b для составного числа 15 |
| `divides_trans` | Lemma | транзитивность отношения делимости |
| `divides_div_chain` | Lemma | перенос делителя числа d >= 2 на кратное ему n |
| `smallest_divisor_is_prime` | Theorem | простота наименьшего нетривиального делителя числа n >= 2 |
| `prime_divisor_exists` | Theorem | существование простого делителя у любого n >= 2 |
| `factorize_fuel` | Fixpoint | топливная рекурсивная факторизация делением на smallest_divisor |
| `factorize` | Definition | разложение числа n на простые множители с запасом топлива n |
| `factorize_2` | Example | разложение [2] для числа 2 |
| `factorize_4` | Example | разложение [2; 2] для числа 4 |
| `factorize_6` | Example | разложение [2; 3] для числа 6 |
| `factorize_12` | Example | разложение [2; 2; 3] для числа 12 |
| `factorize_15` | Example | разложение [3; 5] для числа 15 |
| `factorize_30` | Example | разложение [2; 3; 5] для числа 30 |
| `list_prod` | Definition | произведение списка натуральных чисел через fold_right |
| `list_prod_empty` | Example | равенство единице произведения пустого списка |
| `list_prod_236` | Example | равенство шестёрке произведения списка [2; 3] |
| `div_pos_iff` | Lemma | положительность n / d тогда и только тогда, когда n > 0 (при d \| n) |
| `div_decreases` | Lemma | строгое убывание n / d < n при точном делении n >= 2 на d >= 2 |
| `factorize_fuel_correct` | Lemma | равенство произведения n и простота элементов factorize_fuel при n <= fuel |
| `factorize_correct` | Theorem | равенство произведения списка factorize n числу n при n >= 2 |
| `factorize_all_prime` | Theorem | простота всех элементов списка factorize n при n >= 2 |
| `fta_existence` | Theorem | существование списка простых множителей с произведением n для n >= 2 |
| `fta_60` | Example | существование простого разложения для числа 60 |
| `fta_100` | Example | существование простого разложения для числа 100 |
| `factorize_60` | Example | явное каноническое разложение [2; 2; 3; 5] числа 60 |
| `factorize_100` | Example | явное каноническое разложение [2; 2; 5; 5] числа 100 |

**Key lemmas (deep):**

- **`smallest_divisor_is_prime`** - При 2 <= n и smallest_divisor n = Some d доказывает is_prime d: меньший делитель 2 <= e < d по транзитивности делил бы n вопреки минимальности d в mu_le. _(primality, smallest-divisor, 0-axioms)_
- **`factorize_fuel_correct`** - При 2 <= n и n <= fuel индукцией по fuel через div_decreases (n / d < n) доказывает list_prod (factorize_fuel n fuel) = n и простоту всех множителей. _(prime-factorization, fuel-recursion, 0-axioms)_
- **`fta_existence`** - При условии 2 <= n конструктивно предъявляет список factorize n из простых чисел с произведением n. _(fundamental-theorem-of-arithmetic, existence, 0-axioms)_

**Uniqueness - score 2 (methods).** Вычислимая без-аксиомная реализация существования факторизации через канонический выбор наименьшего делителя mu_le.
> _Caveat:_ Доказана только половина ОТА (существование, о чём честно сказано в шапке); единственность и лемма Евклида отложены, а is_prime_b не связан теоремой эквивалентности с is_prime.

---

## #2169 - `src/numbertheory/PrimesAsAlgorithm.v` - score 1 (exposition)

**Primes as an algorithm: least factor (divides, prime, least), factorize with specification and canonicity, next_prime inside Euclid's bound, pi(nth_prime k) = k; 0 axioms**

- **Topic.** General lemmas about smallest_factor (stdlib/Primes.v had three computed values only): smallest_factor_divides, smallest_factor_prime, smallest_factor_least. factorize n := repeated division by the least factor; factorize_spec: Forall is_prime (factorize n) and prod_list (factorize n) = n; factorize_canonical: any prime factorization is a Permutation of factorize n. next_prime N := first number above N passing is_prime_bool, search bounded by N!; next_prime_spec, next_prime_least, next_prime_le_euclid. nth_prime k := k steps of next_prime from 0; pi_next_prime: pi (next_prime N) = S (pi N); pi_nth_prime: pi (nth_prime k) = k; pi_unbounded.
- **Role.** Audit of the tome «Математика», Part XIII, step 4 (2026-12-05). Page 13.1 called the existence of a factorization and the infinitude of primes an algorithm and said the counter grows without bound; the formalization had existence statements (factor_exists, exists_larger_prime) and no statement of unboundedness of pi. This file writes the elements out as functions and proves the specifications about the functions.
- **Counts.** Qed 39 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List PeanoNat Bool Lia Arith Factorial Permutation; stdlib/Primes.v; numbertheory/PrimeFactorization.v; numbertheory/EuclidInfinitude.v; numbertheory/PrimeCounting.v
- **E/R/R.** _Elements:_ For a concrete n: the number smallest_factor n, the finite list factorize n, the number next_prime n, the number nth_prime k, the value pi x. Each is computed at a finite stage. _Roles:_ Atom of n — the least divisor above 1 (it is prime); decomposition — the list of atoms with product n; next atom — the least prime above a bound; counter — pi. _Rules:_ Trial division with the stop at d*d > n; divide by the least factor and repeat; bounded search above N with Euclid's bound N! + 1; iteration of next_prime from 0. P4: an existence statement names the rule and leaves the element unnamed; here the element is a function and the specification is proved about it. The infinitude of primes is a property of the process k \|-> nth_prime k: the counter equals k at the stage nth_prime k. _P4:_ 
- **Classical counterpart.** Trial division; factorization by repeated division by the least factor; the next prime found inside Euclid's bound N! + 1; pi(p_k) = k and unboundedness of the prime counting function.
- **Tags.** primes, factorization, next-prime, prime-counting, algorithm, witness, audit-part-13, 0-axioms
- **Notes.** Написано аудитором при вычитке Части XIII (шаг 4, 05.12.2026); все объявления без допущений по Print Assumptions.

**Lemmas (44):**

| name | kind | role |
|---|---|---|
| `is_prime_is_prime_bool` | Lemma | обратная рефлексия: пропозициональная простота влечёт булев результат true |
| `is_prime_bool_iff` | Lemma | булева проверка решает простоту: is_prime_bool n = true <-> is_prime n |
| `is_prime_bool_false_not_prime` | Lemma | результат false опровергает простоту |
| `smallest_factor_aux_spec` | Lemma | инвариант пробного деления: если в [2, d) делителей нет и запаса шагов хватает, результат делит n, лежит в [2, n] и меньших делителей нет |
| `smallest_factor_spec` | Lemma | спецификация smallest_factor при n ≥ 2 (четыре свойства вместе) |
| `smallest_factor_divides` | Lemma | ★ значение smallest_factor делит n |
| `smallest_factor_ge_2` | Lemma | значение не меньше 2 |
| `smallest_factor_le` | Lemma | значение не больше n |
| `smallest_factor_least` | Lemma | ★ значение — наименьший делитель, больший единицы |
| `smallest_factor_prime` | Theorem | ★ значение простое |
| `prime_iff_smallest_factor_self` | Theorem | n простое тогда и только тогда, когда smallest_factor n = n |
| `factorize_aux` | Fixpoint | цикл разложения с запасом шагов: взять наименьший делитель, разделить, повторить |
| `factorize` | Definition | функция разложения: factorize n := factorize_aux n n |
| `smallest_factor_quotient` | Lemma | деление на наименьший делитель: частное точное, положительное, строго меньше n |
| `factorize_aux_spec` | Lemma | инвариант цикла разложения |
| `factorize_spec` | Theorem | ★ спецификация: factorize n — список простых с произведением n (n ≥ 1) |
| `factorize_primes` | Corollary | все члены вычисленного списка просты |
| `factorize_prod` | Corollary | произведение вычисленного списка равно n |
| `factorize_head` | Lemma | список начинается с наименьшего делителя |
| `factorize_canonical` | Theorem | ★ всякое разложение n на простые — перестановка вычисленного списка |
| `factor_exists_explicit` | Corollary | factor_exists с выписанным свидетелем |
| `factorize_1` | Example | пример: factorize 1 = [] |
| `factorize_12` | Example | пример: factorize 12 = [2; 2; 3] |
| `factorize_360` | Example | пример: factorize 360 = [2; 2; 2; 3; 3; 5] |
| `next_prime_aux` | Fixpoint | перебор c, c+1, … с запасом шагов: первое число, прошедшее проверку простоты |
| `next_prime` | Definition | следующее простое: перебор от N+1 с запасом N! (граница Евклида) |
| `next_prime_aux_spec` | Lemma | инвариант перебора: если в [c, c + запас] есть простое, возвращается наименьшее простое, не меньшее c |
| `prime_in_euclid_range` | Lemma | Евклид с границей: в (N, N! + 1] есть простое |
| `next_prime_bool_spec` | Lemma | полная спецификация next_prime в булевой форме (простота, N < значение ≤ N! + 1, минимальность) |
| `next_prime_spec` | Theorem | ★ спецификация: next_prime N — простое число, большее N |
| `next_prime_least` | Theorem | ★ между N и next_prime N простых нет |
| `next_prime_le_euclid` | Lemma | значение не превосходит N! + 1 |
| `exists_larger_prime_explicit` | Corollary | exists_larger_prime с выписанным свидетелем |
| `next_prime_values` | Example | примеры: next_prime 0, 2, 3, 5, 7 = 2, 3, 5, 7, 11 |
| `nth_prime` | Fixpoint | процесс простых: k шагов next_prime от нуля (nth_prime 0 = 0, nth_prime 1 = 2, …) |
| `nth_prime_is_prime` | Lemma | всякая стадия после нулевой — простое число |
| `nth_prime_increasing` | Lemma | процесс строго возрастает |
| `pi_succ` | Lemma | один шаг счётчика: pi (S x) = pi x + (1, если S x простое, иначе 0) |
| `pi_const_on_gap` | Lemma | счётчик стоит на отрезке без простых |
| `pi_next_prime` | Theorem | ★ на следующем простом счётчик вырастает ровно на единицу |
| `pi_nth_prime` | Theorem | ★ точное значение: pi (nth_prime k) = k |
| `pi_unbounded` | Theorem | ★ неограниченность счётчика с выписанной стадией: M ≤ pi (nth_prime M) |
| `nth_prime_values` | Example | примеры: nth_prime 1..5 = 2, 3, 5, 7, 11 |
| `primes_as_algorithm` | Theorem | ★ сводная теорема: четыре выписанных элемента со спецификациями |

**Key lemmas (deep):**

- **`smallest_factor_prime`** - Для всякого n ≥ 2 значение smallest_factor n простое: оно делит n (smallest_factor_divides), а меньших делителей, больших единицы, у n нет (smallest_factor_least); делитель значения был бы делителем n. До 05.12.2026 о функции были доказаны три вычисленных значения. _(primes, trial-division, specification)_
- **`factorize_canonical`** - Функция factorize выдаёт список простых с произведением n (factorize_spec), и всякое разложение n на простые есть перестановка этого списка: единственность из PrimeFactorization.v получает выписанного представителя. _(factorization, function, uniqueness)_
- **`next_prime_spec`** - next_prime N — простое число, большее N; перебор от N + 1 находит его не позже N! + 1 (prime_in_euclid_range, next_prime_le_euclid), и между N и значением простых нет (next_prime_least). _(euclid, next-prime, bounded-search)_
- **`pi_nth_prime`** - Счётчик простых на k-м простом равен в точности k: на следующем простом он вырастает ровно на единицу (pi_next_prime), на отрезке без простых стоит (pi_const_on_gap). Отсюда неограниченность счётчика с выписанной стадией (pi_unbounded). _(prime-counting, unbounded, witness)_

**Uniqueness - score 1 (exposition).** Простые как алгоритм: наименьший делитель, разложение, следующее простое и k-е простое записаны функциями со спецификациями; счётчик простых на k-м простом равен k.
> _Caveat:_ Рассуждения классические: пробное деление, разложение делением на наименьший делитель, поиск следующего простого в границе Евклида N! + 1, равенство π(p_k) = k. Проверенные функции разложения и следующего простого есть в других библиотеках доказательств. Своё здесь — что в этой формализации прежние утверждения о существовании (factor_exists, exists_larger_prime) получили выписанный элемент, а неограниченность счётчика — выписанную стадию. Написано аудитором при вычитке Части XIII (шаг 4, 05.12.2026); все объявления без допущений по Print Assumptions.

