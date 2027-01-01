# Database - cluster `numbertheory`

_Generated from `numbertheory.json` by `generate.ps1` - do not edit by hand; edit the JSON._

**18 files / 486 Qed.** Score distribution: s5=0 / s4=0 / s3=1 / s2=10 / s1=7 / s0=0

---

## #647 - `src/numbertheory/ArithmeticFunctions.v` - score 1 (exposition)

**Arithmetic functions tau, sigma, phi over nat (computational)**

- **Topic.** divisors as a list, tau/sigma/phi defined from it, the divisors spec, concrete values (tau 12=6, sigma 12=28, phi 12=4) and multiplicativity examples on coprime arguments.
- **Role.** Number-theory foundation (divisor functions). Works over nat. Feeds MobiusDirichlet, book Part XIII. By the code on 2026-12-26: imports PrimeFactorization, stdlib.GCD and stdlib.Primes.
- **Counts.** Qed 23 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List, PeanoNat, Bool, Lia; ToS: stdlib.Primes; ToS: stdlib.GCD; ToS: numbertheory.PrimeFactorization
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
- **Role.** Number theory (CRT). Imports numbertheory.ArithmeticFunctions, EulerFermat, EulerTheorem, PrimeFactorization and stdlib.GCD, Primes; proves phi multiplicativity (phi_mult). Imported by numbertheory.DirichletMobiusComplete.
- **Counts.** Qed 17 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List, PeanoNat, Bool, Lia, Arith, ArithRing, Permutation; ToS: stdlib.Primes; ToS: stdlib.GCD; ToS: numbertheory.PrimeFactorization; ToS: numbertheory.ArithmeticFunctions; ToS: numbertheory.EulerFermat; ToS: numbertheory.EulerTheorem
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
- **Role.** Number theory (Euclid). Works over nat; uses is_prime/divides/fact. Imports note (hand-written, moved from the imports field 2026-12-23): stdlib primes (is_prime, fact). By the code on 2026-12-26: imports PrimeFactorization and stdlib.Primes.
- **Counts.** Qed 5 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List, PeanoNat, Lia, Arith, ArithRing, Factorial; ToS: stdlib.Primes; ToS: numbertheory.PrimeFactorization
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
- **Role.** Number theory (Fermat, full proof). Works over nat; uses Permutation. By the code on 2026-12-26: imports PrimeFactorization and stdlib.Primes.
- **Counts.** Qed 14 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List, PeanoNat, Bool, Lia, Arith, ArithRing, Permutation; ToS: stdlib.Primes; ToS: numbertheory.PrimeFactorization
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
- **Role.** Number theory (Euler, generalizing Fermat). Works over nat. By the code on 2026-12-26: imports ArithmeticFunctions, EulerFermat, PrimeFactorization, stdlib.GCD and stdlib.Primes.
- **Counts.** Qed 13 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List, PeanoNat, Bool, Lia, Arith, ArithRing, Permutation; ToS: stdlib.Primes; ToS: stdlib.GCD; ToS: numbertheory.PrimeFactorization; ToS: numbertheory.ArithmeticFunctions; ToS: numbertheory.EulerFermat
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
- **Role.** Number theory (Mobius/Dirichlet). Standard library: nat/Z. Builds on factorization. By the code on 2026-12-26: imports ArithmeticFunctions and stdlib.Primes.
- **Counts.** Qed 21 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List, PeanoNat, Bool, Lia, Arith, ArithRing, ZArith, Permutation; ToS: stdlib.Primes; ToS: numbertheory.ArithmeticFunctions
- **E/R/R.** _Elements:_ арифметические функции nat→Z; делители и их дополнения. _Roles:_ свёртка Дирихле как роль-произведение функций; mu как знак по squarefree. _Rules:_ dconv f g n = sum по делителям; коммутативна через парность делителей; mu по факторизации. _P4:_ свёртка и mu вычислимы конечным перебором делителей (Element, vm_compute).
- **Classical counterpart.** The Mobius function, Dirichlet convolution, Mobius inversion and the totient/divisor identities are classical; NEW: nothing — a computational nat/Z formalization (Dirichlet convolution commutative, divisor pairing, mu via squarefree factorization), 0 axioms.
- **Tags.** mobius, dirichlet-convolution, totient, computational, methods

**Lemmas (10):**

| name | kind | role |
|---|---|---|
| `Zsum_perm/NoDup_map_local` | Lemma | сумма инвариантна к перестановке |
| `div_div_cancel/divisor_complement/divisors_pairing` | Lemma | ★ парность делителей d ↔ n/d |
| `dconv` | Definition | свёртка Дирихле |
| `dconv_comm` | Theorem | ★ свёртка коммутативна (через парность) |
| `factorize_aux/factorize/no_dup_bool/mu` | Fixpoint/Definition | факторизация и функция Мёбиуса |
| `arith_one/eps/id/phi_Z` | Definition | функции 1, eps, id, phi как nat→Z |
| `factorize_12/30/mu_1/2/6/30/4/12` | Example | конкретные факторизации и значения mu |
| `mu_2` | Example |  |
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
- **Role.** Number theory (prime counting, computational). Works over nat; uses sieve. By the code on 2026-12-26: imports stdlib.Primes.
- **Counts.** Qed 9 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List, PeanoNat, Bool, Lia; ToS: stdlib.Primes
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
- **Role.** Number theory (FTA, full proof). Works over nat. Foundational for the cluster. By the code on 2026-12-26: imports stdlib.GCD and stdlib.Primes.
- **Counts.** Qed 21 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List, PeanoNat, Bool, Lia, Arith, ArithRing, Permutation, Wf_nat; ToS: stdlib.Primes; ToS: stdlib.GCD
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
- **Role.** Number theory (von Mangoldt/Chebyshev, log-free). Works over nat. Bridges toward the zeta/PNT material. By the code on 2026-12-26: imports ArithmeticFunctions and stdlib.Primes.
- **Counts.** Qed 15 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List, PeanoNat, Bool, Lia; ToS: stdlib.Primes; ToS: numbertheory.ArithmeticFunctions
- **E/R/R.** _Elements:_ натуральные n; степени простых; экспонент-форма Lambda. _Roles:_ Lambda как роль «n=степень простого ⟹ это простое»; psi как сумматорная роль. _Rules:_ is_prime_power_bool; mangoldt_prod = произведение = n (лог-свободно); psi_exp. _P4:_ Lambda/psi в ЭКСПОНЕНТ-форме избегают вещественного log (Element, vm_compute); связь с дзета/ТРПЧ — role-limit.
- **Classical counterpart.** The von Mangoldt function Lambda, the Chebyshev psi function and the identity prod_{d\|n} = n (log form sum_{d\|n} Lambda = log n) are classical; NEW: nothing — an exponent-form nat formalization avoiding logs, with verified values, 0 axioms.
- **Tags.** von-mangoldt, chebyshev-psi, log-free, prime-power, methods

**Lemmas (6):**

| name | kind | role |
|---|---|---|
| `is_pow_aux/is_prime_power_bool` | Fixpoint/Definition | детектор степени простого |
| `Lambda_exp/mangoldt_prod/psi_exp` | Definition | Lambda, мультипликативная форма, psi (экспоненты) |
| `Lambda_1/2/3/4/8/9/6/12` | Example | ★ значения Lambda (степени простых vs составные) |
| `Lambda_2` | Example |  |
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
- **Notes.** Фактический счёт: 23 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 25 объявлений Closed under the global context. Шапка в строках 20–21 заявляет [gcd_comm] и [gcd_unique], тогда как строки 228–235 откладывают оба утверждения; импорты Wf_nat, ArithRing и MuRecursion не используются. Карточка Carbon (этап 1, порция 09, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно. [10.12.2026, приёмка сдачи Carbon по Части XIII, решение автора 294-а: шапка приведена к файлу — коммутативность и единственность НОД, согласие с Nat.gcd и тождество Безу с целыми коэффициентами доказаны в DirichletMobiusComplete.v (bezout_gcd_comm, bezout_gcd_unique, bezout_gcd_eq_nat_gcd, ext_gcd_bezout), лемма Евклида — euclid_lemma в PrimeFactorization.v; в шапке поставлен счёт 23 Qed. Код файла не менялся.]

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

---

## #2171 - `src/numbertheory/MangoldtIdentity.v` - score 1 (exposition)

**The von Mangoldt identity for every n >= 1: prod_{d | n} Lambda_exp(d) = n; specification of the selector Lambda_exp (p on p^j, 1 elsewhere); 0 axioms**

- **Topic.** Lambda_exp_pow: Lambda_exp (p ^ j) = p for a prime p and j >= 1; Lambda_exp_cases / Lambda_exp_not_pow: 1 outside prime powers; new_prime_power_unique: among the divisors of p * n that do not divide n the only prime power is p ^ (a + 1), p ^ a the largest power of p dividing n (uses other_prime_pow_divides — Euclid's lemma for powers); mprod_one_point; mangoldt_prod_prime_step: mangoldt_prod (p * n) = p * mangoldt_prod n; mangoldt_identity by descent on smallest_factor; psi_exp_step, psi_exp_at_prime_power, psi_exp_at_other.
- **Role.** Audit of the tome «Математика», Part XIII, step 6 (2026-12-05). Page 13.6 speaks of the identity prod_{d | n} Lambda_exp(d) = n as of a general one; VonMangoldt.v checked it by computation for n <= 20 and gave Lambda_exp only values. This file proves the identity for every n >= 1 and the specification of Lambda_exp. The classical additive form with log stays a reading: there is no logarithm in the formalization.
- **Counts.** Qed 34 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List PeanoNat Bool Lia Arith; stdlib/Primes.v; numbertheory/ArithmeticFunctions.v; numbertheory/PrimeFactorization.v; numbertheory/PrimesAsAlgorithm.v; numbertheory/VonMangoldt.v
- **E/R/R.** _Elements:_ Natural numbers n >= 1, their divisors d, prime powers p^j. _Roles:_ Lambda_exp — the selector of the prime-power skeleton (p on p^j, 1 elsewhere); mangoldt_prod — the product of the selector over the divisors of n; the new prime power p^(a+1) — the one divisor of p * n that does not divide n and on which the selector is not 1. _Rules:_ mangoldt_prod (p * n) = p * mangoldt_prod n for a prime p; mangoldt_prod 1 = 1; hence mangoldt_prod n = n by descent on the least factor. P4: passing from n to p * n adds exactly one prime-power divisor — forced by Euclid's lemma (a power of another prime dividing p * n divides n). _P4:_ 
- **Classical counterpart.** The von Mangoldt identity sum_{d \| n} Lambda(d) = log n, in exponentiated form prod_{d \| n} e^{Lambda(d)} = n; Lambda(n) = log p on prime powers and 0 elsewhere.
- **Tags.** numbertheory, von-mangoldt, prime-powers, identity, audit-part-13, 0-axioms
- **Notes.** Написано аудитором при вычитке Части XIII (шаг 6, 05.12.2026); все объявления без допущений по Print Assumptions.

**Lemmas (36):**

| name | kind | role |
|---|---|---|
| `pow_ge_1` | Lemma | степень положительного числа не меньше 1 |
| `pow_ge_2` | Lemma | степень числа p ≥ 2 с показателем j ≥ 1 не меньше 2 |
| `divides_pow_le` | Lemma | меньшая степень делит большую |
| `prime_divides_pow` | Lemma | простое, делящее степень простого p, есть p |
| `smallest_factor_pow` | Lemma | наименьший делитель числа p^j есть p |
| `divides_bool_true` | Lemma | булева проверка делимости: из делимости — true |
| `divides_bool_true_inv` | Lemma | булева проверка делимости: из true — делимость |
| `divides_bool_false` | Lemma | булева проверка делимости: из неделимости — false |
| `is_pow_aux_sound` | Lemma | проверка is_pow_aux отвечает true только на степенях p |
| `is_pow_aux_complete` | Lemma | проверка is_pow_aux отвечает true на всякой степени p при запасе шагов больше показателя |
| `Lambda_exp_pow` | Theorem | ★ Λ_exp(p^j) = p при простом p и j ≥ 1 |
| `Lambda_exp_prime` | Corollary | Λ_exp(p) = p при простом p |
| `Lambda_exp_cases` | Theorem | ★ всякое число либо отправляется в 1, либо есть степень простого и отправляется в это простое |
| `Lambda_exp_not_pow` | Corollary | ★ Λ_exp(n) = 1 для всякого n, не равного степени простого |
| `max_pow_below` | Lemma | служебная: если p^b не делит n, то есть наибольшая степень p, делящая n, с показателем меньше b |
| `max_pow_exists` | Lemma | наибольшая степень p, делящая n ≥ 1 |
| `divides_mul_cancel_l` | Lemma | сокращение общего множителя в делимости |
| `divides_mul_mono_l` | Lemma | умножение обеих сторон делимости на общий множитель |
| `other_prime_pow_divides` | Lemma | ★ лемма Евклида для степеней: степень другого простого, делящая p · n, делит n |
| `new_prime_power_unique` | Theorem | ★ среди делителей p · n, не делящих n, степень простого ровно одна — p^(a+1) |
| `mprod` | Definition | произведение значений функции по списку |
| `mangoldt_prod_mprod` | Lemma | mangoldt_prod n есть произведение Λ_exp по делителям n |
| `mprod_filter` | Lemma | произведение по отфильтрованному списку есть произведение по всему списку с единицами на отброшенных |
| `mprod_ones` | Lemma | произведение единиц равно 1 |
| `mprod_app` | Lemma | произведение по склейке списков |
| `mprod_one_point` | Lemma | две функции, совпадающие на списке без повторов всюду, кроме одной точки, где первая в c раз больше: произведения отличаются в c раз |
| `mangoldt_sel` | Definition | селектор, суженный на делители n: Λ_exp(d) при d ∣ n, иначе 1 |
| `mangoldt_prod_range` | Lemma | произведение по делителям n, записанное по любому отрезку 1..B, B ≥ n |
| `mangoldt_prod_prime_step` | Theorem | ★ шаг: mangoldt_prod (p · n) = p · mangoldt_prod n при простом p |
| `mangoldt_identity` | Theorem | ★ тождество фон Мангольдта при всяком n ≥ 1: произведение Λ_exp по делителям n равно n |
| `mangoldt_prod_360` | Example | пример из теоремы: 360 |
| `mangoldt_prod_2310` | Example | пример из теоремы: 2310 |
| `psi_exp_step` | Lemma | шаг суммарного произведения: psi_exp (x + 1) = psi_exp x · Λ_exp(x + 1) |
| `psi_exp_at_prime_power` | Corollary | на степени простого psi_exp умножается на это простое |
| `psi_exp_at_other` | Corollary | вне степеней простых psi_exp не меняется |
| `mangoldt_summary` | Theorem | ★ сводная теорема: спецификация Λ_exp, шаг и тождество |

**Key lemmas (deep):**

- **`mangoldt_identity`** - При всяком n ≥ 1 произведение Λ_exp(d) по делителям d числа n равно n. Спуск по наименьшему делителю: n = p · m, где p = smallest_factor n — простое, m < n; шаг mangoldt_prod_prime_step даёт mangoldt_prod (p · m) = p · mangoldt_prod m, предположение индукции — mangoldt_prod m = m. _(von-mangoldt, identity, descent)_
- **`new_prime_power_unique`** - Пусть p — простое, p^a делит n, p^(a+1) не делит n. Если d делит p · n, не делит n и d есть степень простого q^j (j ≥ 1), то d = p^(a+1). При q ≠ p степень q^j, деля p · n, делила бы n (other_prime_pow_divides); при q = p показатель j не может быть ни меньше a + 1 (тогда p^j делит n), ни больше (тогда p^(a+1) делит n после сокращения на p). _(prime-power, euclid-lemma)_

**Uniqueness - score 1 (exposition).** Тождество фон Мангольдта в экспоненцированной форме над натуральными числами — теоремой при всяком n ≥ 1, со спецификацией селектора Λ_exp; без аксиом.
> _Caveat:_ Тождество классическое: сумма Λ(d) по делителям n равна log n (фон Мангольдт); здесь — его экспоненцированная форма над натуральными числами, доказательство элементарное (лемма Евклида и спуск по наименьшему делителю). Своё — что в этой формализации тождество стало теоремой при всяком n (прежде оно было проверено вычислением до 20) и что селектор Λ_exp получил спецификацию. Написано аудитором при вычитке Части XIII (шаг 6, 05.12.2026); все объявления без допущений по Print Assumptions.

---

## #2172 - `src/numbertheory/PsiExpLcm.v` - score 1 (exposition)

**The exponentiated Chebyshev psi is the least common multiple: psi_exp x = lcm(1, ..., x) for every x; 0 axioms**

- **Topic.** lcm_upto x := lcm(1..x) by Nat.lcm; lcm_upto_divisible, lcm_upto_least; prime_pow_divides_lcm: a prime power dividing lcm(a, b) divides a or b; prime_pow_in_lcm_upto: a prime power dividing lcm(1..x) is at most x; not_pow_divides_lcm_upto: a number that is not a prime power splits into coprime smaller factors and already divides lcm(1..x); lcm_upto_step: lcm_upto (S x) = lcm_upto x * Lambda_exp (S x); psi_exp_is_lcm; psi_exp_divisible, psi_exp_least.
- **Role.** Audit of the tome «Математика», Part XIII, step 6 (2026-12-05). Page 13.6 speaks of the summatory function psi; the formalization had the product psi_exp with three computed values. This file proves what psi_exp is: the least common multiple of 1, ..., x. It is the arithmetic side of the explicit formula; the sum over zeros stays a classical reading.
- **Counts.** Qed 19 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List PeanoNat Bool Lia Arith; stdlib/Primes.v; numbertheory/PrimeFactorization.v; numbertheory/PrimesAsAlgorithm.v; numbertheory/VonMangoldt.v; numbertheory/MangoldtIdentity.v
- **E/R/R.** _Elements:_ Natural numbers; the finite range 1..x; the number psi_exp x. _Roles:_ psi_exp — the counter of the prime-power skeleton up to x (exponentiated Chebyshev function); lcm_upto — the least common multiple of 1, ..., x; a prime power p^k = x + 1 — the one event at which both grow. _Rules:_ lcm_upto (x + 1) = lcm_upto x * Lambda_exp (x + 1): at a prime power the least common multiple gains exactly one factor p, at any other number it does not change. P4: a number that is not a prime power splits into two coprime smaller factors already dividing lcm(1..x); a prime power p^k adds one p because p^(k-1) is there and p^k is not — both forced by Euclid's lemma. _P4:_ 
- **Classical counterpart.** The Chebyshev function: e^psi(x) = lcm(1, ..., x), psi(x) = sum of Lambda(n) over n <= x.
- **Tags.** numbertheory, chebyshev-psi, lcm, von-mangoldt, prime-powers, audit-part-13, 0-axioms
- **Notes.** Написано аудитором при вычитке Части XIII (шаг 6, 05.12.2026); все объявления без допущений по Print Assumptions.

**Lemmas (20):**

| name | kind | role |
|---|---|---|
| `lcm_divides_l` | Lemma | первое число делит наименьшее общее кратное (в делимости проекта) |
| `lcm_divides_r` | Lemma | второе число делит наименьшее общее кратное |
| `lcm_divides_least` | Lemma | наименьшее общее кратное делит всякое общее кратное |
| `divides_antisym` | Lemma | взаимная делимость даёт равенство |
| `lcm_upto` | Fixpoint | наименьшее общее кратное чисел 1, …, x |
| `lcm_upto_pos` | Lemma | оно положительно |
| `lcm_upto_divisible` | Lemma | всякое число от 1 до x делит его |
| `lcm_upto_least` | Lemma | оно делит всякое общее кратное чисел 1, …, x |
| `pow_cofactor` | Lemma | разложение n = p^a · m, где p не делит m |
| `coprime_pow_divides` | Lemma | лемма Евклида для степени: q^j делит m · n, q не делит m — значит, q^j делит n |
| `prime_pow_divides_lcm` | Lemma | ★ степень простого, делящая НОК(a, b), делит a либо b |
| `prime_pow_in_lcm_upto` | Lemma | ★ степень простого, делящая НОК(1..x), не превосходит x |
| `not_pow_divides_lcm_upto` | Lemma | ★ число, не равное степени простого, уже делит НОК меньших чисел |
| `lcm_upto_step` | Theorem | ★ шаг: НОК(1..x+1) = НОК(1..x) · Λ_exp(x + 1) |
| `psi_exp_is_lcm` | Theorem | ★ psi_exp x = НОК(1, …, x) при всяком x |
| `psi_exp_divisible` | Corollary | всякое число от 1 до x делит psi_exp x |
| `psi_exp_least` | Corollary | psi_exp x делит всякое общее кратное чисел 1, …, x |
| `lcm_upto_10` | Example | пример: НОК(1..10) = 2520 |
| `psi_exp_10_value` | Example | пример: psi_exp 10 = 2520 |
| `psi_exp_lcm_summary` | Theorem | ★ сводная теорема: значение и два определяющих свойства |

**Key lemmas (deep):**

- **`psi_exp_is_lcm`** - При всяком x произведение Λ_exp(n) по n ≤ x равно наименьшему общему кратному чисел 1, …, x. Индукция по x: шаг psi_exp (x + 1) = psi_exp x · Λ_exp(x + 1) (psi_exp_step) совпадает с шагом lcm_upto (x + 1) = lcm_upto x · Λ_exp(x + 1) (lcm_upto_step). _(chebyshev-psi, lcm)_
- **`lcm_upto_step`** - Если x + 1 = p^k (k ≥ 1), то p^(k−1) уже делит НОК(1..x), а p^k не делит (prime_pow_in_lcm_upto), и НОК умножается ровно на p. Если x + 1 не степень простого, то x + 1 = p^a · m с m ≥ 2 и p, не делящим m; оба множителя меньше x + 1, оба делят НОК(1..x), и по лемме Евклида для степени (coprime_pow_divides) их произведение тоже его делит — НОК не меняется. _(lcm, prime-power, euclid-lemma)_

**Uniqueness - score 1 (exposition).** Экспоненцированная функция Чебышёва над натуральными числами: psi_exp x = НОК(1, …, x) при всяком x, без логарифма и без аксиом.
> _Caveat:_ Равенство классическое: e^ψ(x) = НОК(1, …, x), где ψ — функция Чебышёва; доказательство элементарное (лемма Евклида). Своё — что в этой формализации суммарное произведение psi_exp получило общую теорему (прежде были три значения) и что оно доказано без логарифма, над натуральными числами. Написано аудитором при вычитке Части XIII (шаг 6, 05.12.2026); все объявления без допущений по Print Assumptions.

---

## #2186 - `src/numbertheory/DirichletMobiusComplete.v` - score 1 (exposition)

**Extended Euclidean Algorithm, Complete Dirichlet Ring, General Möbius Inversion, and Gauss Totient Identity**

- **Topic.** Completes the deferred gcd uniqueness/commutativity items from Bezout.v, constructs computable Bézout coefficients ext_gcd over Z, proves identity and general associativity of Dirichlet convolution dconv, establishes the divisor-product bijection on coprime arguments and equality of multiplicative functions from prime powers, proves mu_multiplicative, general mobius_sum_general, two-sided mobius_inversion_iff, and general gauss_totient_sum_general for all n >= 1.
- **Role.** Completes the elementary and algebraic number-theory foundation of Part XIII (Chapter 13.1 & 13.7), upgrading MobiusDirichlet.v from finite examples (n <= 12) to universal theorems for all n >= 1 with 0 axioms.
- **Counts.** Qed 50 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List, PeanoNat, Bool, Lia, Arith, ZArith, Permutation; ToS: stdlib.Primes; ToS: stdlib.GCD; ToS: numbertheory.PrimeFactorization; ToS: numbertheory.PrimesAsAlgorithm; ToS: numbertheory.ArithmeticFunctions; ToS: numbertheory.EulerFermat; ToS: numbertheory.EulerTheorem; ToS: numbertheory.ChineseRemainder; ToS: numbertheory.MobiusDirichlet; ToS: numbertheory.MangoldtIdentity; ToS: numbertheory.Bezout
- **E/R/R.** _Elements:_ Натуральные числа n >= 1, конечные списки делителей divisors n, пары делителей dconv_pairs_L/R и вычислимые пары коэффициентов Безу (u, v) in Z * Z. _Roles:_ Единица кольца Дирихле arith_eps как нейтральная роль свёртки, функция Мёбиуса mu как мультипликативный инвертор суммирования по делителям и функция Эйлера phi_Z как вес взаимно простых классов. _Rules:_ Соотношение Безу u*a + v*b = gcd(a,b), ассоциативность свёртки Дирихле dconv_assoc, определение мультипликативной функции её значениями на степенях простых и двустороннее обращение Мёбиуса g = f * 1 <-> f = g * mu. _P4:_ Все тождества кольца Дирихле и обращение Мёбиуса работают на конечных перечислимых носителях divisors n без бесконечных рядов Дирихле и без аксиом (56/56 Closed).
- **Classical counterpart.** Extended Euclidean algorithm (Bézout coefficients), commutative Dirichlet convolution ring (identity, associativity, preservation of multiplicativity), general Möbius identity sum_{d\|n} mu(d) = eps(n), Möbius inversion g = f * 1 <-> f = g * mu, and Gauss totient sum sum_{d\|n} phi(d) = n; formalized constructively over nat/Z with 0 axioms.
- **Tags.** dirichlet-convolution, mobius-inversion, bezout, gauss-totient, multiplicative-functions, constructive
- **Notes.** Карточка Carbon (сдача «часть-13-второй-проход», 08.12.2026), принята при сверке 09.12.2026 (слово автора «Все А - делай»: 281-а): перечень объявлений и счёт Qed сверены с файлом, все объявления без допущений по Print Assumptions (сборка вне хранилища). Оценка при приёмке — 1 (сдана 3): по шкале базы новое здесь — способ записи известного; в слое оценки 0–3. 01.01.2027 (ответ автора на вопрос 716, вариант А): пример `mu_agrees_with_spin_table` (согласование с таблицей значений файла `zeta/MobiusSpin.v`) убран вместе с подключением этого файла; `MobiusSpin.v` снят из хранилища вторым шагом после снятия ветки физики. Слова этой записи о согласовании со спин-таблицей относятся к прежнему коду.

**Lemmas (56):**

| name | kind | role |
|---|---|---|
| `divides_antisym` | Lemma | антисимметричность отношения делимости на натуральных числах |
| `fta_divides_iff` | Lemma | эквивалентность предикатов делимости FTA.divides и Primes.divides |
| `bezout_gcd_unique` | Theorem | единственность наибольшего общего делителя по его универсальному свойству |
| `bezout_gcd_comm` | Theorem | коммутативность алгоритмического НОД Bezout.gcd |
| `bezout_gcd_eq_nat_gcd` | Theorem | совпадение алгоритмического Bezout.gcd со стандартным Nat.gcd |
| `ext_gcd_fuel` | Fixpoint | шаговая рекурсия расширенного алгоритма Евклида с запасом топлива |
| `ext_gcd` | Definition | расширенный алгоритм Евклида, возвращающий целые коэффициенты Безу (u, v) |
| `ext_gcd_fuel_correct` | Lemma | инвариант соотношения Безу для ext_gcd_fuel при топливе S a <= fuel |
| `ext_gcd_bezout` | Theorem | ★ линейное соотношение Безу u*a + v*b = Nat.gcd a b с вычислимыми коэффициентами |
| `bezout_coprime` | Corollary | существование целых u, v со свойством u*a + v*b = 1 для взаимно простых a, b |
| `Zsum_app` | Lemma | аддитивность целочисленной суммы списка при конкатенации |
| `Zsum_mul_r` | Lemma | дистрибутивность умножения справа относительно целочисленной суммы по списку |
| `Zsum_mul_l` | Lemma | дистрибутивность умножения слева относительно целочисленной суммы по списку |
| `Zsum_zero` | Lemma | обращение в нуль целочисленной суммы при нулевых слагаемых на элементах списка |
| `dconv_eps_r` | Theorem | ★ правая единица кольца Дирихле: dconv f arith_eps n = f n при n >= 1 |
| `dconv_eps_l` | Corollary | левая единица кольца Дирихле: dconv arith_eps f n = f n при n >= 1 |
| `NoDup_flat_map_disjoint` | Lemma | отсутствие повторов в flat_map при попарно непересекающихся образах |
| `dconv_pairs_L` | Definition | левая переиндексация пар делителей (a, d/a) для повторной свёртки Дирихле |
| `dconv_pairs_R` | Definition | правая переиндексация пар делителей (a, b) при b \| (n/a) для повторной свёртки |
| `dconv_pairs_perm` | Lemma | перестановочная эквивалентность левого и правого списков пар делителей числа n |
| `Zsum_flat_map` | Lemma | свёртка двойной целочисленной суммы по flat_map |
| `dconv_assoc` | Theorem | ★ ассоциативность свёртки Дирихле для произвольных f, g, h : nat -> Z при n >= 1 |
| `is_multiplicative_Z` | Definition | предикат мультипликативности целозначной арифметической функции |
| `coprime_divisors_remain_coprime` | Lemma | сохранение взаимной простоты при переходе к делителям взаимно простых чисел |
| `divisor_of_coprime_mul_splits` | Lemma | единственное разложение делителя d \| m*n в произведение gcd(d,m)*gcd(d,n) при gcd(m,n)=1 |
| `divisors_coprime_bijection` | Theorem | ★ биекция (до перестановки) между divisors (m*n) и произведениями пар из divisors m x divisors n |
| `Zsum_list_prod` | Lemma | факторизация целочисленной суммы по декартову произведению списков в произведение сумм |
| `dconv_one_multiplicative` | Theorem | сохранение мультипликативности при свёртке Дирихле с тождественной единицей arith_one |
| `coprime_pow_of_not_divides` | Lemma | взаимная простота степени простого p^a с числом m, не делящимся на p |
| `multiplicative_eq_from_prime_powers` | Theorem | ★ совпадение двух мультипликативных функций на всех n >= 1 при совпадении на степенях простых |
| `divides_prime_pow_iff` | Lemma | описание всех делителей степени простого p^k как степеней p^j при j <= k |
| `divisors_prime_pow` | Lemma | перестановочное равенство списка divisors (p^k) и [1; p; ...; p^k] |
| `factorize_mobius_eq_algo` | Lemma | поточечное совпадение функций факторизации из MobiusDirichlet и PrimesAsAlgorithm |
| `no_dup_bool_iff` | Lemma | рефлексия булевой проверки бесквадратности списка no_dup_bool в предикат NoDup |
| `repeat_prod` | Lemma | произведение списка из k копий числа p равно p^k |
| `repeat_primes` | Lemma | все элементы списка repeat p k просты при простом p |
| `mu_prime` | Theorem | значение функции Мёбиуса на любом простом числе: mu p = -1 |
| `mu_prime_power_gt1` | Theorem | обращение функции Мёбиуса в нуль на высших степенях простого: mu (p^k) = 0 при k >= 2 |
| `prod_list_in_divides` | Lemma | всякий элемент списка делит произведение элементов этого списка |
| `NoDup_app_iff` | Lemma | критерий отсутствия повторов в конкатенации двух непересекающихся списков |
| `even_sign_add` | Lemma | мультипликативность знака чётности (-1)^(a+b) = (-1)^a * (-1)^b |
| `mu_multiplicative` | Theorem | ★ мультипликативность функции Мёбиуса mu на взаимно простых аргументах |
| `mu_agrees_with_spin_table` | (deleted) | 01.01.2027: пример убран из src вместе с подключением файла zeta/MobiusSpin.v, снятого из хранилища (ответ автора на вопрос 716, вариант А). Прежде: согласование общей функции mu с табличной MobiusSpin.mobius_val на n = 1..30 |
| `arith_eps_multiplicative` | Lemma | мультипликативность единицы кольца Дирихле arith_eps |
| `arith_id_multiplicative` | Lemma | мультипликативность тождественной функции arith_id(n) = n |
| `phi_Z_multiplicative` | Lemma | мультипликативность целочисленной функции Эйлера phi_Z |
| `mobius_sum_general` | Theorem | ★ фундаментальное тождество Мёбиуса sum_{d\|n} mu(d) = eps(n) для всех n >= 1 |
| `dconv_ext_l` | Lemma | экстенсиональность свёртки Дирихле по первому аргументу на d >= 1 |
| `dconv_ext_r` | Lemma | экстенсиональность свёртки Дирихле по второму аргументу на d >= 1 |
| `mobius_inversion_iff` | Theorem | ★ двусторонняя формула обращения Мёбиуса g = f * 1 <-> f = g * mu для всех n >= 1 |
| `filter_negb_length` | Lemma | разбиение длины списка на сумму длин фильтра по P и по отрицанию P |
| `phi_prime_power` | Theorem | формула функции Эйлера на степени простого: phi(p^(m+1)) = p^(m+1) - p^m |
| `sum_phi_prime_powers` | Lemma | телескопическая сумма значений phi_Z(p^j) по j = 0..k равна p^k |
| `gauss_totient_sum_general` | Theorem | ★ классическое тождество Гаусса sum_{d\|n} phi(d) = n для всех n >= 1 |
| `mobius_inversion_phi_general` | Corollary | выражение функции Эйлера через обращение Мёбиуса: phi = id * mu при всех n >= 1 |
| `dirichlet_mobius_complete_summary` | Theorem | итоговая сводная теорема модуля о расширенном Евклиде, кольце Дирихле, обращении Мёбиуса и тождестве Гаусса |

**Key lemmas (deep):**

- **`ext_gcd_bezout`** - Для любых натуральных a, b вычислимая функция ext_gcd a b возвращает целые (u, v) со свойством u*a + v*b = Nat.gcd a b, одновременно закрывая отложенные в Bezout.v теоремы единственности и коммутативности алгоритмического НОД. _(bezout, euclidean-algorithm, constructive)_
- **`dconv_assoc`** - Полная ассоциативность свёртки Дирихле dconv (dconv f g) h n = dconv f (dconv g h) n для произвольных f, g, h : nat -> Z и всех n >= 1 через явную перестановочную биекцию списков пар делителей dconv_pairs_perm. _(dirichlet-convolution, ring-structure, permutation)_
- **`multiplicative_eq_from_prime_powers`** - Структурный принцип для мультипликативных функций: если F и G мультипликативны и совпадают на всех степенях простых p^k (k >= 1), то F n = G n для каждого n >= 1 (индукция по каноническому разложению через наименьший простой делитель). _(multiplicative-functions, prime-powers, FTA)_
- **`mobius_inversion_iff`** - Двусторонняя формула обращения Мёбиуса для всех n >= 1: g = f * 1 равносильно f = g * mu, выведенная чисто алгебраически из ассоциативности dconv_assoc, единицы dconv_eps_r и общего тождества mobius_sum_general. _(mobius-inversion, dirichlet-ring, number-theory)_
- **`gauss_totient_sum_general`** - Классическое тождество Гаусса sum_{d\|n} phi(d) = n для всех n >= 1 (обобщение конкретных проверок до n = 12 из MobiusDirichlet.v) и немедленное следствие mobius_inversion_phi_general (phi = id * mu). _(euler-totient, gauss-identity, mobius-inversion)_

**Uniqueness - score 1 (exposition).** Новое в корпусе: замкнута полная безаксиомная алгебра кольца Дирихле над конечными списками делителей (единица, ассоциативность, мультипликативность mu, общее обращение Мёбиуса и тождество Гаусса для всех n >= 1) вместе с вычислимым расширенным алгоритмом Евклида и согласованием спин-таблицы MobiusSpin с общей функцией Мёбиуса.
> _Caveat:_ Расширенный алгоритм Евклида, кольцо свёрток Дирихле, обращение Мёбиуса и тождество Гаусса классичны и представлены в стандартных библиотеках (Mathlib, Mathematical Components, Isabelle/HOL); ценность модуля — конструктивное закрытие всех отложенных общих теорем слоёв Bezout.v и MobiusDirichlet.v в собственной арифметической базе корпуса с 0 аксиом. Приёмка 09.12.2026: Лемма fta_divides_iff связывает два совпадающих определения (FTA.divides и Primes.divides). Дистрибутивность свёртки относительно сложения в файле не выписана: доказаны единица, ассоциативность и (в MobiusDirichlet.v) коммутативность (приписка 09.12.2026, слово автора 289-а).

---

## #2187 - `src/numbertheory/ChebyshevPsiBounds.v` - score 2 (methods)

**Legendre Formula, Quantitative Two-Sided Chebyshev Bounds on pi(x), and Constructive Bertrand Postulate**

- **Topic.** Constructs computable p-adic valuation vp with full additivity vp_mul and local-to-global divisibility divides_from_vp, proves Legendre factorial formula legendre_vp_fact, derives (2n+1)*C(2n,n) | psi_exp(2n+1) and 4^n <= psi_exp(2n+1), proves Erdős primorial bound primorial x <= 4^x, establishes explicit log2 Chebyshev lower and upper bounds on pi(x), and proves Bertrand postulate for all n >= 1 (combining Erdős prime-power splitting at n >= 900 with Landau 12-prime chain below 900) yielding next_prime n <= 2n.
- **Role.** Bridges elementary prime counting (Chapter 13.1) and exponentiated von Mangoldt function psi_exp (Chapter 13.6) with genuine quantitative non-asymptotic prime distribution theorems and sharpens next_prime from factorial N!+1 to linear 2N.
- **Counts.** Qed 75 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List, PeanoNat, Bool, Lia, Arith, Factorial; ToS: stdlib.Primes; ToS: numbertheory.PrimeFactorization; ToS: numbertheory.EuclidInfinitude; ToS: numbertheory.PrimeCounting; ToS: numbertheory.PrimesAsAlgorithm; ToS: numbertheory.VonMangoldt; ToS: numbertheory.MangoldtIdentity; ToS: numbertheory.PsiExpLcm
- **E/R/R.** _Elements:_ Натуральные числа, вычислимые p-адические показатели vp p n, биномиальные коэффициенты binom (2n) n, праймориалы primorial x, значения psi_exp x и конечная цепочка простых Ландау landau_chain. _Roles:_ vp как локальный детектор кратности атома p; psi_exp x = НОК(1..x) как экспоненцированный чебышёвский вес; primorial x как произведение простых решета; pi(x) как роль-счётчик простых. _Rules:_ Формула Лежандра legendre_vp_fact, локально-глобальная делимость divides_from_vp, оценка праймориала primorial x <= 4^x, двусторонний коридор Чебышёва порядка x / log2 x для pi(x) и правило Бертрана next_prime n <= 2n. _P4:_ Асимптотический закон распределения простых здесь не постулируется через вещественный логарифм: на каждой конечной стадии x действуют явные целочисленные неравенства с Nat.log2 и Nat.sqrt и линейная граница поиска следующего простого <= 2n (81/81 Closed).
- **Classical counterpart.** Legendre formula for v_p(n!), Chebyshev–Nair divisibility (2n+1)C(2n,n) \| lcm(1..2n+1), Erdős primorial bound prod_{p<=x} p <= 4^x, quantitative two-sided Chebyshev bounds c_1 x / log x <= pi(x) <= c_2 x / log x, and Erdős–Chebyshev proof of Bertrand postulate (n < p <= 2n); proved constructively over nat with 0 axioms.
- **Tags.** chebyshev-bounds, bertrand-postulate, legendre-formula, primorial, psi-exp, prime-counting
- **Notes.** Карточка Carbon (сдача «часть-13-второй-проход», 08.12.2026), принята при сверке 09.12.2026 (слово автора «Все А - делай»: 281-а): перечень объявлений и счёт Qed сверены с файлом, все объявления без допущений по Print Assumptions (сборка вне хранилища). Оценка при приёмке — 2 (сдана 4): по шкале базы новое здесь — способ записи известного; в слое оценки 0–3.

**Lemmas (81):**

| name | kind | role |
|---|---|---|
| `sum_list` | Definition | конечная сумма списка натуральных чисел |
| `sum_list_app` | Lemma | аддитивность суммы натурального списка при конкатенации |
| `sum_list_le_map` | Lemma | монотонность суммы списка по поточечному неравенству функций |
| `sum_list_ext_in` | Lemma | совпадение сумм map f l и map g l при равенстве f и g на элементах l |
| `sum_list_map_add` | Lemma | линейность суммы списка относительно поточечного сложения |
| `sum_list_map_mul_l` | Lemma | вынесение общего постоянного множителя из-под суммы списка |
| `sum_list_const_0` | Lemma | обращение в нуль суммы нулевой функции по списку |
| `prod_list_pos` | Lemma | положительность произведения списка положительных натуральных чисел |
| `prod_list_le_map` | Lemma | монотонность произведения списка по поточечному неравенству функций |
| `prod_list_map_mul` | Lemma | мультипликативность произведения списка относительно поточечного умножения |
| `prod_list_map_filter` | Lemma | замена произведения по отфильтрованному списку произведением с индикатором 1 вне фильтра |
| `prod_list_ub_pow` | Lemma | верхняя оценка произведения списка длины L через B^L при элементах <= B |
| `prod_list_lb_pow` | Lemma | нижняя оценка произведения списка длины L через B^L при элементах >= B |
| `filter_length_le` | Lemma | длина отфильтрованного подсписка не превосходит длины исходного списка |
| `pi_le_pred` | Lemma | элементарная верхняя оценка 1 + pi(x) <= x при x >= 1 |
| `vp_aux` | Fixpoint | рекурсивное деление на простое p с запасом топлива для вычисления p-адического показателя |
| `vp` | Definition | вычислимая p-адическая кратность вхождения p в натуральное число n |
| `vp_aux_spec` | Lemma | точная делимость на p^vp_aux и неделимость на следующую степень при n <= fuel |
| `vp_spec` | Theorem | ★ спецификация p-адического показателя: p^(vp p n) \| n и p^(vp p n + 1) не делит n |
| `vp_unique` | Lemma | единственность показателя точной степени простого, делящей n |
| `vp_le_iff_divides` | Lemma | критерий j <= vp p n <-> p^j \| n |
| `vp_upper_n` | Lemma | тривиальная верхняя граница vp p n <= n при p >= 2, n >= 1 |
| `vp_1` | Lemma | равенство нулю p-адического показателя единицы: vp p 1 = 0 |
| `vp_zero_of_not_divides` | Lemma | равенство vp p n = 0 для чисел n, не делящихся на p |
| `vp_cofactor` | Lemma | представление n = p^(vp p n) * m с кофактором m >= 1, не делящимся на p |
| `vp_mul` | Theorem | ★ полная аддитивность p-адического показателя при простом p: vp p (a*b) = vp p a + vp p b |
| `vp_prime_pow_same` | Lemma | значение p-адического показателя на собственной степени: vp p (p^k) = k |
| `vp_prime_pow_other` | Lemma | зануление q-адического показателя на степени другого простого: vp q (p^k) = 0 при q <> p |
| `divides_from_vp` | Theorem | ★ локально-глобальный критерий делимости a \| b по делимости p^(vp p a) \| b для всех простых p |
| `vp_prod_list` | Lemma | p-адический показатель произведения списка равен сумме показателей сомножителей |
| `sieve_NoDup` | Lemma | отсутствие повторов в решете простых чисел sieve N |
| `in_sieve_prime` | Lemma | всякий элемент решета sieve N прост и не превосходит N |
| `sum_list_indicator_nodup` | Lemma | вычисление суммы индикатора совпадения с фиксированным элементом по списку без повторов |
| `prod_prime_powers_sieve` | Theorem | каноническое восстановление числа n как произведения p^(vp p n) по простым решета sieve N |
| `div_succ_step` | Lemma | шаговая формула приращения целого деления (S n)/D - n/D через индикатор делимости D \| S n |
| `sum_prefix_ones` | Lemma | сумма единиц по начальному отрезку j <= a в seq 1 K равна a |
| `legendre_vp_fact` | Theorem | ★ формула Лежандра для показателя простого p в факториале n! как конечной суммы floor(n / p^j) |
| `binom` | Fixpoint | биномиальный коэффициент C(n, k) по рекурсии Паскаля |
| `binom_0_r` | Lemma | граничное тождество C(n, 0) = 1 |
| `binom_gt` | Lemma | обращение биномиального коэффициента C(n, k) в нуль при n < k |
| `binom_diag` | Lemma | диагональное тождество C(n, n) = 1 |
| `binom_1_r` | Lemma | значение биномиального коэффициента C(n, 1) = n |
| `binom_fact` | Lemma | факториальное тождество C(n, k) * (k! * (n-k)!) = n! при k <= n |
| `binom_pos` | Lemma | положительность биномиального коэффициента C(n, k) >= 1 при k <= n |
| `binom_sym` | Lemma | симметрия биномиальных коэффициентов C(n, k) = C(n, n-k) |
| `binom_mul_step` | Lemma | поглощающее тождество (k+1) * C(n+1, k+1) = (n+1) * C(n, k) |
| `central_binom_step` | Lemma | рекуррентный шаг центрального биномиального коэффициента (n+1)*C(2n+2, n+1) = 2*(2n+1)*C(2n, n) |
| `central_binom_lower_even` | Theorem | нижняя оценка 4^n <= 2n * C(2n, n) при n >= 1 |
| `central_binom_scaled_ge_4_pow` | Theorem | нижняя оценка 4^n <= (2n+1) * C(2n, n) для всех n |
| `binom_row_sum` | Lemma | сумма строки треугольника Паскаля равна 2^n |
| `sum_list_two_entries` | Lemma | оценка суммы неотрицательной функции снизу суммой значений в двух различных точках списка |
| `odd_central_binom_le_4_pow` | Theorem | верхняя оценка нечётного центрального биномиального коэффициента C(2m+1, m+1) <= 4^m |
| `double_odd_div_le` | Lemma | неравенство для целых частей (2n+1)/D <= 2*(n/D) + 1 при D >= 1 |
| `double_even_div_le` | Lemma | неравенство для целых частей (2n)/D <= 2*(n/D) + 1 при D >= 1 |
| `max_pow_le_exists` | Lemma | существование наибольшей степени p^L <= x при p >= 2 и x >= 1 |
| `vp_scaled_central_binom_pow_le` | Lemma | оценка степени любого простого делителя в (2n+1)*C(2n,n): p^(vp) <= 2n+1 |
| `central_binom_scaled_divides_psi_exp` | Theorem | ★ делимость Чебышёва–Наира: (2n+1)*C(2n, n) делит экспоненцированную функцию Чебышёва psi_exp(2n+1) |
| `psi_exp_lower_4_pow` | Theorem | ★ экспоненциальная нижняя оценка Чебышёва 4^n <= psi_exp(2n+1) |
| `primorial` | Definition | праймориал primorial x — произведение всех простых чисел p <= x |
| `prime_divides_fact_le` | Lemma | простое p, делящее k!, удовлетворяет p <= k |
| `nodup_primes_prod_divides` | Lemma | произведение попарно различных простых, каждое из которых делит M, само делит M |
| `even_gt2_not_prime_bool` | Lemma | составность чётных чисел 2m при m >= 2 по булеву тесту is_prime_bool |
| `primorial_le_4_pow` | Theorem | ★ верхняя оценка Эрдёша–Чебышёва для праймориала: primorial x <= 4^x при всех x |
| `psi_exp_le_x_pow_pi` | Theorem | верхняя оценка psi_exp(x) <= x^(pi x) через число простых до x |
| `chebyshev_pi_lower_odd` | Theorem | нижняя оценка Чебышёва на нечётных аргументах: 2n <= pi(2n+1) * (log2(2n+1) + 1) |
| `chebyshev_pi_lower_log2` | Theorem | ★ количественная нижняя оценка Чебышёва для счёта простых: x - 2 <= pi(x) * (floor(log2 x) + 1) |
| `sieve_split_at` | Lemma | разбиение решета sieve x в точке m <= x на sieve m и простые из (m, x] |
| `chebyshev_pi_upper_log2` | Theorem | ★ количественная верхняя оценка Чебышёва: (pi(x) - floor(sqrt x)) * floor(log2(floor(sqrt x))) <= 2x при x >= 4 |
| `vp_central_binom_pow_le_2n` | Lemma | оценка Эрдёша p^(vp p C(2n,n)) <= 2n для степени простого в центральном биномиальном коэффициенте |
| `vp_central_binom_large_prime` | Lemma | одночленная формула vp p C(2n,n) = (2n)/p - 2*(n/p) при p^2 > 2n |
| `filter_sieve_le` | Lemma | фильтрация решета sieve N условием p <= M даёт в точности sieve M |
| `quad_le_4_pow` | Lemma | вспомогательное экспоненциальное доминирование 49*(m+1)^2 <= 4^m при m >= 6 |
| `erdos_asymptotic_contradiction` | Lemma | арифметическое противоречие Эрдёша 4^n > (2n)^(sqrt(2n)) * 4^((2n)/3) при всех n >= 900 |
| `bertrand_large` | Lemma | существование простого p в интервале (n, 2n] для всех n >= 900 по методу Эрдёша |
| `landau_chain` | Definition | 12-элементная цепочка простых чисел Ландау [2; 3; 5; 7; 13; 23; 43; 83; 163; 317; 631; 1259] |
| `landau_chain_all_prime` | Lemma | проверка простоты всех 12 элементов цепочки Ландау |
| `bertrand_small` | Lemma | покрытие интервала (n, 2n] цепочкой простых Ландау для всех 1 <= n < 900 |
| `bertrand_postulate` | Theorem | ★ конструктивный постулат Бертрана: для всякого n >= 1 существует простое p с n < p <= 2n |
| `next_prime_le_2n` | Theorem | ★ линейная верхняя граница алгоритма следующего простого: next_prime n <= 2n при n >= 1 |
| `pi_2n_gt_pi_n` | Corollary | строгий рост счётчика простых на удвоенном интервале: pi(n) < pi(2n) при n >= 1 |
| `chebyshev_bertrand_summary` | Theorem | сводная теорема модуля о границах psi_exp, праймориала, двусторонних оценках Чебышёва и постулате Бертрана |

**Key lemmas (deep):**

- **`legendre_vp_fact`** - Точная формула Лежандра vp p (fact n) = sum_{j=1}^K (n / p^j) при простом p и любом верхнем пороге K >= n, доказанная без вещественных чисел через индукцию по n и шаговое тождество div_succ_step. _(legendre-formula, p-adic-valuation, factorial)_
- **`central_binom_scaled_divides_psi_exp`** - Арифметическое ядро оценки Чебышёва–Наира: (2n+1)*C(2n,n) делит psi_exp(2n+1) = НОК(1..2n+1), откуда немедленно следует экспоненциальная нижняя граница 4^n <= psi_exp(2n+1) (psi_exp_lower_4_pow). _(chebyshev, psi-exp, central-binomial)_
- **`primorial_le_4_pow`** - Мультипликативная оценка Эрдёша: произведение всех простых p <= x не превосходит 4^x для всякого натурального x (сильная индукция с отделением простых из (m+1, 2m+1], делящих C(2m+1, m+1) <= 4^m). _(primorial, erdos, prime-product)_
- **`chebyshev_pi_lower_log2`** - В паре с chebyshev_pi_upper_log2 устанавливает двусторонние неасимптотические оценки Чебышёва порядка x / log2 x на счётчик простых pi(x) для всех конечных x >= 2 (и x >= 4 сверху) чисто над nat. _(prime-counting, chebyshev-bounds, explicit-estimates)_
- **`bertrand_postulate`** - Полный конструктивный постулат Бертрана (для каждого n >= 1 существует простое p с n < p <= 2n) и следствие next_prime_le_2n, улучшающее евклидову верхнюю границу алгоритма поиска следующего простого с n! + 1 до 2n. _(bertrand-postulate, next-prime, constructive)_

**Uniqueness - score 2 (methods).** Новое в корпусе: экспоненцированный слой фон Мангольдта (VonMangoldt / MangoldtIdentity / PsiExpLcm) и алгоритмический слой простых (PrimesAsAlgorithm) замкнуты в единую 0-аксиомную цепь над nat без обращения к вещественному логарифму: от формулы Лежандра и делимости (2n+1)C(2n,n) | psi_exp(2n+1) до двусторонних оценок Чебышёва для pi(x) и конструктивного постулата Бертрана с линейной границей next_prime n <= 2n.
> _Caveat:_ Оценки Чебышёва (1852), постулат Бертрана–Чебышёва, элементарное доказательство Эрдёша (1932) и цепочка Ландау классичны и формализованы в ряде систем (Théry в Coq/Mathematical Components, Isabelle/HOL, Lean/Mathlib); асимптотический закон pi(x) ~ x / ln x (константа 1) не доказывается и остаётся классическим горизонтом. Приёмка 09.12.2026: Оценки записаны в целых числах: x - 2 <= pi(x) * (log2 x + 1) при x >= 2 и (pi(x) - sqrt x) * log2 (sqrt x) <= 2x при x >= 4 (целые части); постулат Бертрана доказан полностью: до 900 — цепочкой Ландау, дальше — рассуждением Эрдёша.

---

## #2246 - `src/numbertheory/PellEveryNonSquare.v` - score 3 (new-framing)

**Pell's equation for every non-square D, and the root as a role-limit read from it**

- **Topic.** For every D > 0 that is not a square and every Q there are q > Q and p with p^2 - D q^2 = 1. The proof counts remainders, over Z, without real numbers and without axioms. So the process of approximations beats every floor 1/Q^2, and the root of D is rational exactly when the equation has only the solutions with y = 0. There are right triangles with legs that differ by one beyond every bound.
- **Role.** Core of Chapter 20.2; completes FinitizationVerdict.tos_beats_granular, which speaks of D = 2.
- **Counts.** Qed 27 / Admitted 0 / axioms 0
- **Imports.** Stdlib: ZArith, Lia, QArith, Qabs, Znumtheory, List; ToS: stdlib.GeneralSqrt; ToS: stdlib.GranularFloor
- **E/R/R.** _Elements:_ целые числа p и q на каждой ступени _Roles:_ щель p² − D·q² — то, что удержано; остаток — то, что различает ступени; граница — разрешение _Rules:_ две пары с одной щелью и одними остатками складываются в решение; решение, повторённое, растёт _P4:_ каждая ступень — конечная пара; ни одна не закрывает щель
- **Classical counterpart.** Lagrange (1768); Dirichlet's pigeonhole proof; formalized in Mathlib and in Isabelle (AFP).
- **Tags.** Pell equation, Lagrange, square root, role-limit, granular floor
- **Notes.** Создан 16.12.2026 (аудит тома «Математика», Часть XX, 362-а). Все объявления Closed under the global context.

**Lemmas (33):**

| name | kind | role |
|---|---|---|
| `product_below` | Lemma |  |
| `product_above` | Lemma |  |
| `sum_below` | Lemma |  |
| `sum_above` | Lemma |  |
| `two_places_one_value` | Lemma |  |
| `low` | Definition |  |
| `low_spec` | Lemma |  |
| `low_unique` | Lemma |  |
| `bin` | Definition |  |
| `bin_range` | Lemma |  |
| `mul_pos_one` | Lemma |  |
| `close_pair_arith` | Lemma |  |
| `a_close_pair` | Lemma | пара с малой щелью |
| `good` | Definition |  |
| `good_beyond_every_bound` | Lemma |  |
| `a_growing_table` | Lemma |  |
| `gap` | Definition |  |
| `W` | Definition |  |
| `code` | Definition |  |
| `code_parts` | Lemma |  |
| `code_range` | Lemma |  |
| `base_digits` | Lemma |  |
| `code_tells` | Lemma |  |
| `divides_by_remainders` | Lemma |  |
| `two_pairs_compose` | Lemma | ★ две пары дают решение |
| `a_nontrivial_solution` | Theorem | ★ решение есть |
| `solutions_beyond_every_bound` | Theorem | ★ решения за всякой границей |
| `every_floor_is_beaten` | Theorem | ★ всякий пол побит |
| `gap_over_Q` | Lemma |  |
| `the_process_leaves_every_floor` | Theorem | то же в рациональных числах |
| `the_process_ends_iff_the_equation_is_trivial` | Theorem | ★ корень рационален ⇔ решения только тривиальные |
| `bounded_resolution_and_the_process` | Theorem | ★ КАПСТОУН: ограниченное разрешение и процесс |
| `legs_that_differ_by_one` | Theorem | катеты, отличающиеся на единицу |

**Key lemmas (deep):**

- **`the_process_ends_iff_the_equation_is_trivial`** - Признак предела-роли целиком в целых числах. _(role-limit, Pell equation)_

**Uniqueness - score 3 (new-framing).** Уравнение Пелля прочитано как признак: корень из D — предел-роль ровно тогда, когда решения есть.
> _Caveat:_ Теорема Лагранжа известна и формализована; новое — прочтение и доказательство без аксиом в этом корпусе.

---

## #2272 - `src/numbertheory/ContinuedFractionTerminationAndLagrange.v` - score 2 (methods)

**Every rational is a terminating continued fraction; every infinite positive continued fraction is a Cauchy process that differs from each of its convergents; every eventually periodic one is irrational, and a purely periodic one is a root of the quadratic equation of its period matrix**

- **Topic.** cf_convergents_rel_prime_0ax, eval_finite_cf_eq_convergent_0ax, rational_iff_terminating_cf_0ax; pos_partial_quotients, cf_real, cf_error_sandwich_0ax, cf_beats_square_denominator_0ax, cf_never_equals_its_convergent_0ax; cf_list_mat, periodic_cf_closes_both_matrix_gates_0ax, periodic_cf_satisfies_quadratic_0ax, periodic_cf_is_irrational_0ax, eventually_periodic_cf_is_irrational_0ax; nonsquare_surd_has_pell_matrix_closing_both_gates_0ax; continued_fraction_lagrange_synthesis_0ax.
- **Role.** For Chapters 20.2 and 20.3: the general form of the single examples of ContinuedFractions.v and LagrangeTheorem.v — termination for every rational, no termination for every infinite positive expansion, both matrix gates of TwoGatesOfTheMatrix.v closed for every period matrix.
- **Counts.** Qed 47 / Admitted 0 / axioms 0
- **Imports.** Stdlib: ZArith, Lia, QArith, Qabs, Lqa, Znumtheory, List, Arith, Bool; ToS: CauchyReal; ToS: RealField; ToS: stdlib.ContinuedFractions; ToS: stdlib.GeneralSqrt; ToS: stdlib.CrystallographicOrders; ToS: stdlib.TwoGatesOfTheMatrix; ToS: numbertheory.PellEveryNonSquare
- **E/R/R.** _Elements:_ конечные списки целых неполных частных (a0, [a1; …; ak]); бесконечные последовательности a : nat -> Z с положительным хвостом; целые матрицы 2×2. _Roles:_ конечное разложение — запись рационального числа; бесконечный поток подходящих дробей — процесс Коши; матрица периода — оператор, задающий квадратное уравнение. _Rules:_ всякая дробь разлагается алгоритмом Евклида в конечную цепную дробь с положительным хвостом; всякая бесконечная положительная цепная дробь сходится как процесс Коши и не равна ни одной своей подходящей дроби; у матрицы всякого непустого положительного периода дискриминант не меньше 5 и не квадрат, рационального собственного значения нет, степени не возвращаются к единичной; чисто периодическая дробь — корень квадратного уравнения своей матрицы; всякая периодическая с некоторого места — иррациональна. _P4:_ подходящие дроби — конечные взаимно простые отношения h_n / k_n; знаменатели растут, погрешность меньше 1/k_n^2; предел есть процесс, а не завершённое число.
- **Classical counterpart.** Euclid's algorithm and finite continued fractions; the Euler-Wallis recurrence and the error bound 1/(k_n k_{n+1}); Euler (1737): a periodic continued fraction is a quadratic irrational; Lagrange (1770): the converse; Galois (1828) on purely periodic expansions; Pell's equation.
- **Tags.** continued fractions, Euclid algorithm, convergents, periodic continued fraction, quadratic irrational, Pell equation, matrix gates, Part XX, methods
- **Notes.** Создан Carbon (передача «часть-20-второй-проход», заморожена 19.12.2026); принят аудитом 20.12.2026: прочитаны формулировки всех теорем и определения, на которых они стоят, прочитаны все комментарии, файл пересобран в принятой сборке, все 61 объявлений Closed under the global context, coqchk пройден. Комментарии приведены к доказанному, код не менялся: в заголовке слова об «irrational real root of a quadratic equation» разделены: квадратное уравнение — для чисто периодических дробей, иррациональность — для периодических с некоторого места; добавлен раздел HONEST SCOPE: теорема Лагранжа в сторону «квадратичная иррациональность — периодическое разложение» не доказана; у оценки погрешности снято имя «Dirichlet-Hurwitz»; у теоремы о матрице Пелля сказано, что неподвижность корня из D в формулировку не входит. Подписи объявлений — Carbon; поля карточки и подписи главных теорем — приёмка (Claude Fable 5.2).

**Lemmas (61):**

| name | kind | role |
|---|---|---|
| `cf_mat` | Definition | элементарная целочисленная матрица шага цепной дроби [[b, 1], [1, 0]] в M2Z |
| `cf_list_mat` | Fixpoint | произведение элементарных матриц Эйлера — Валлиса вдоль конечного списка неполных частных |
| `cf_list_mat_app` | Lemma | мультипликативность матричного произведения cf_list_mat при конкатенации списков неполных частных |
| `cf_mat_det` | Lemma | определитель элементарной матрицы шага цепной дроби det [[b, 1], [1, 0]] = -1 |
| `cf_list_mat_det` | Lemma | знакочередующийся определитель произведения матриц цепной дроби det (cf_list_mat l) = (-1)^{length l} |
| `cf_list_mat_convergents` | Lemma | матричное тождество Эйлера — Валлиса: произведение первых n + 1 матриц равно [[h_n, h_{n-1}], [k_n, k_{n-1}]] |
| `cf_convergents_rel_prime_0ax` | Theorem | взаимная простота числителя h_n и знаменателя k_n каждой подходящей дроби по соотношению Безу из cf_det = +-1 |
| `pos_cf_tail` | Definition | условие положительности (b >= 1) всех неполных частных хвоста конечной или периодической цепной дроби |
| `eval_finite_cf` | Fixpoint | прямое рекурсивное вычисление рационального значения конечной цепной дроби [a0; a1, ..., ak] над Q |
| `eval_finite_cf_ge_1` | Lemma | оценка снизу 1 <= eval_finite_cf b tail для всякой конечной цепной дроби с положительными частными (гарантия необращения знаменателей в нуль) |
| `cf_list_mat_pos_col1` | Lemma | положительность элементов первого столбца матричного произведения cf_list_mat при положительных неполных частных |
| `eval_finite_cf_matrix_ratio` | Lemma | представление значения конечной цепной дроби eval_finite_cf в виде отношения элементов первого столбца матрицы cf_list_mat |
| `cf_seq_of_list` | Definition | продолжение конечного списка неполных частных (a0, tail) до последовательности nat -> Z |
| `map_cf_seq_of_list` | Lemma | восстановление списка a0 :: tail на первых length tail + 1 членах последовательности cf_seq_of_list |
| `eval_finite_cf_eq_convergent_0ax` | Theorem | совпадение значения конечной цепной дроби eval_finite_cf a0 tail с подходящей дробью cf_value на шаге length tail |
| `euclid_cf_fuel` | Fixpoint | алгоритм Евклида разложения рационального отношения p / q (q > 0) в конечную цепную дробь с явным запасом шагов |
| `euclid_cf_fuel_correct` | Lemma | корректность алгоритма Евклида euclid_cf_fuel: хвост положителен, значение разложения равно дроби p / q |
| `rational_iff_terminating_cf_0ax` | Theorem | общая двусторонняя теорема об обрыве цепных дробей за 0 аксиом: рациональные числа Q в точности совпадают со значениями конечных цепных дробей с положительным хвостом |
| `pos_partial_quotients` | Definition | условие положительности всех неполных частных бесконечной цепной дроби начиная с индекса 1 (a_{n+1} >= 1) |
| `cfk_pos_from_tail` | Lemma | положительность всех знаменателей подходящих дробей k_n >= 1 при любом целом a_0 и положительном хвосте |
| `cfk_strict_step_from_1` | Lemma | строгое возрастание знаменателей подходящих дробей k_n < k_{n+1} начиная с n >= 1 |
| `cfk_ge_index` | Lemma | неограниченный линейный рост знаменателей подходящих дробей k_n >= n |
| `cf_adjacent_diff` | Lemma | формула разности соседних подходящих дробей r_{n+1} - r_n = (-1)^{n+2} / (k_n * k_{n+1}) |
| `cf_two_step_diff` | Lemma | формула двухшаговой разности подходящих дробей одинаковой чётности r_{n+2} - r_n = a_{n+2} * (-1)^{n+2} / (k_n * k_{n+2}) |
| `ivl_lo` | Definition | левый конец знаменательного отрезка вилки между соседними подходящими дробями r_n и r_{n+1} |
| `ivl_hi` | Definition | правый конец знаменательного отрезка вилки между соседними подходящими дробями r_n и r_{n+1} |
| `ivl_width` | Lemma | ширина отрезка между соседними подходящими дробями: 1 / (k_n * k_{n+1}) > 0 |
| `ivl_step_nested` | Lemma | вложенность соседних отрезков вилки подходящих дробей [ivl_lo_{n+1}, ivl_hi_{n+1}] <= [ivl_lo_n, ivl_hi_n] |
| `ivl_nested_le` | Lemma | транзитивная вложенность отрезков вилки подходящих дробей при всех n <= m |
| `cf_value_in_own_ivl` | Lemma | принадлежность n-й подходящей дроби r_n собственному отрезку вилки [ivl_lo_n, ivl_hi_n] |
| `cf_value_in_earlier_ivl` | Lemma | заключение всех последующих подходящих дробей r_m (m >= n) внутри n-го отрезка вилки |
| `cf_error_sandwich_0ax` | Theorem | оценка погрешности подходящих дробей: \|r_m - r_n\| <= 1 / (k_n * k_{n+1}) при n <= m (0 аксиом) |
| `cf_beats_square_denominator_0ax` | Theorem | 1 / (k_n * k_{n+1}) < 1 / k_n^2 при n >= 1: погрешность меньше обратного квадрата знаменателя |
| `cf_is_cauchy` | Lemma | фундаментальность по Коши последовательности подходящих дробей всякой бесконечной положительной цепной дроби |
| `cf_real` | Definition | вещественный предел-процесс CauchySeq бесконечной положительной цепной дроби без обрезания |
| `cf_tail_away_from_convergent` | Lemma | равномерная положительная отделённость всех подходящих дробей r_m (m >= n + 2) от n-й подходящей дроби r_n на величину >= 1 / (k_n * k_{n+2}) |
| `cf_never_equals_its_convergent_0ax` | Theorem | процесс cf_real бесконечной положительной цепной дроби не равен ни одной своей подходящей дроби |
| `cf_list_mat_len2_entries` | Lemma | оценки элементов и следа tr >= 3 матричного произведения периода длины >= 2 с положительными частными |
| `cf_period_mat_pos_entries` | Lemma | структурные инварианты матрицы любого непустого положительного периода (det = +-1, tr >= 1 при det = -1 и tr >= 3 при det = 1) |
| `periodic_cf_closes_both_matrix_gates_0ax` | Theorem | теорема о двух вентилях для матрицы любого непустого периода цепной дроби: Delta >= 5, неквадратность Delta, отсутствие рациональных собственных значений и невозврат степеней |
| `periodic_cf_seq` | Definition | чисто периодическая последовательность неполных частных, повторяющая непустой положительный список per |
| `periodic_cf_seq_ge_1` | Lemma | положительность всех членов чисто периодической последовательности periodic_cf_seq per |
| `periodic_cf_pos_partial_quotients` | Lemma | выполнение условия pos_partial_quotients для всякой чисто периодической положительной последовательности |
| `map_periodic_one_block` | Lemma | совпадение каждого очередного блока длины length per последовательности periodic_cf_seq с исходным периодом per |
| `cf_list_mat_periodic_blocks` | Lemma | возведение матрицы периода в степень k на префиксе из k полных периодов чисто периодической цепной дроби |
| `cauchy_subseq_is_cauchy` | Lemma | сохранение фундаментальности по Коши при переходе к подпоследовательности с индексом idx k >= k |
| `cauchy_subseq` | Definition | конструкция подпоследовательности CauchySeq вдоль растущего индекса idx k >= k |
| `cauchy_subseq_equiv` | Lemma | эквивалентность Коши cauchy_equiv между процессом x и любой его подпоследовательностью с idx k >= k |
| `cauchy_pointwise_zero_equiv` | Lemma | эквивалентность Коши с нулевой константой для процесса с поточечно нулевыми рациональными членами |
| `cauchy_const_zero_only` | Lemma | обращение рациональной константы q в нуль из эквивалентности cauchy_const q ~~ cauchy_const 0 |
| `period_block_end` | Definition | индекс конца (k+1)-го полного периода (k+1)*L - 1 в разложении периодической цепной дроби |
| `period_block_end_succ` | Lemma | тождество S (period_block_end per k) = (k + 1) * length per для непустого периода |
| `period_block_end_ge` | Lemma | оценка роста k <= period_block_end per k индекса концов периода |
| `periodic_block_mobius_step` | Lemma | дробно-линейная связь между подходящими дробями в концах k-го и (k+1)-го полных периодов |
| `periodic_cf_satisfies_quadratic_0ax` | Theorem | квадратное уравнение C * x^2 + (D - A) * x - B ~~ 0 с целыми коэффициентами (C >= 1) для предела любой чисто периодической цепной дроби за 0 аксиом |
| `periodic_cf_is_irrational_0ax` | Theorem | иррациональность предела всякой чисто периодической положительной цепной дроби произвольной длины периода L >= 1 за 0 аксиом |
| `preperiod_mobius_step` | Lemma | дробно-линейное преобразование с определителем +-1 при добавлении конечного предпериода длины K |
| `eventually_periodic_cf_is_irrational_0ax` | Theorem | иррациональность предела всякой предпериодической (финально периодической) положительной цепной дроби за 0 аксиом |
| `pell_unit_mat` | Definition | унимодулярная целочисленная матрица Пелля [[x, D*y], [y, x]] в SL(2, Z), отвечающая решению x^2 - D*y^2 = 1 |
| `nonsquare_surd_has_pell_matrix_closing_both_gates_0ax` | Theorem | для всякого положительного неквадратного D есть решение уравнения Пелля и матрица pell_unit_mat D x y с определителем 1 и следом >= 4, у которой нет рационального собственного значения и степени не возвращаются к единичной |
| `continued_fraction_lagrange_synthesis_0ax` | Theorem | свод модуля: всякая дробь — конечная цепная дробь; бесконечная положительная цепная дробь не равна ни одной своей подходящей дроби; у матрицы всякого периода нет рационального собственного значения и степени не возвращаются; всякая периодическая с некоторого места дробь иррациональна; для всякого неквадратного D есть матрица Пелля с теми же двумя свойствами. Теорема Лагранжа в сторону «квадратичная иррациональность — периодическое разложение» в свод не входит |

**Key lemmas (deep):**

- **`rational_iff_terminating_cf_0ax`** - Для всякой дроби x есть целое a0 и конечный список положительных неполных частных, значение которых равно x и совпадает с подходящей дробью cf_value; обратно, значение всякой такой конечной цепной дроби — дробь. _()_
- **`cf_error_sandwich_0ax`** - Для положительных неполных частных и n <= m: \|r_m − r_n\| <= 1/(k_n k_{n+1}); при n >= 1 это меньше 1/k_n^2 (cf_beats_square_denominator_0ax). _()_
- **`cf_never_equals_its_convergent_0ax`** - Процесс Коши cf_real a не равен постоянному процессу ни одной своей подходящей дроби. _()_
- **`periodic_cf_closes_both_matrix_gates_0ax`** - Для всякого непустого положительного периода матрица M = cf_list_mat per имеет дискриминант не меньше 5 и не квадрат, не имеет рационального собственного значения, и её степени не возвращаются к единичной. _()_
- **`periodic_cf_satisfies_quadratic_0ax`** - Чисто периодическая дробь x с матрицей периода M удовлетворяет в процессах Коши уравнению m21·x² + (m22 − m11)·x − m12 ≈ 0, причём m21 >= 1. _()_
- **`eventually_periodic_cf_is_irrational_0ax`** - Если с места K последовательность неполных частных периодична с непустым положительным периодом, то cf_real a не равен никакому рациональному числу; для чисто периодической — periodic_cf_is_irrational_0ax. _()_
- **`nonsquare_surd_has_pell_matrix_closing_both_gates_0ax`** - Для всякого положительного неквадратного D есть x >= 2, y >= 1 с x² − D y² = 1; матрица pell_unit_mat D x y имеет определитель 1, след не меньше 4, дискриминант 4 D y², не имеет рационального собственного значения, и её степени не возвращаются к единичной. _()_

**Uniqueness - score 2 (methods).** Новое в корпусе: без аксиом доказаны общие формы прежних примеров — всякое рациональное число есть конечная цепная дробь с положительным хвостом, и обратно; всякая бесконечная положительная цепная дробь есть процесс Коши, не равный ни одной своей подходящей дроби; у матрицы всякого непустого положительного периода нет рационального собственного значения, и её степени не возвращаются к единичной (оба вентиля файла TwoGatesOfTheMatrix.v закрыты); чисто периодическая дробь удовлетворяет квадратному уравнению своей матрицы; всякая дробь, периодическая с некоторого места, не равна никакому рациональному числу; для всякого положительного неквадратного D есть матрица Пелля с определителем 1, у которой закрыты оба вентиля.
> _Caveat:_ Содержание классическое (Евклид, Эйлер, Лагранж, Галуа). Доказано направление «периодическая дробь — квадратичная иррациональность»; теорема Лагранжа — всякая квадратичная иррациональность имеет периодическое с некоторого места разложение — в файле не доказана. Для дробей, периодических с некоторого места, доказана иррациональность; квадратное уравнение доказано для чисто периодических. О матрице Пелля доказаны определитель, след, дискриминант и оба вентиля; что её дробно-линейное действие оставляет на месте корень из D, в формулировку не входит.

