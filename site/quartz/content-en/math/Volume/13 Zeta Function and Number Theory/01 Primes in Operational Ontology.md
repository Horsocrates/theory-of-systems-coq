---
title: "Chapter 1. Prime Numbers in the Operational Ontology"
lang: en
translationOf: "math/Том Математика/13 Дзета-функция и теория чисел/01 Простые числа в операциональной онтологии.md"
sourceBlob: e53b8074590933b8aca2f73ec937c96de2ec9936
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

### The Opening of Part XIII

Part XII reread geometry: a point turned out to be a *role-position*, curvature an *angular defect*, a manifold a *process of refining triangulation*, not a ready continuum thing. Part XIII turns to number theory and to its central analytic object—the Riemann zeta function. For a classical mathematician this is perhaps the most intriguing part of the volume: here lives the Riemann Hypothesis, unsolved since 1859, and here, too, we carefully separate what is *proved* from what is *assumed* or *remains open*.

The through-line of the part is short: *the zeta function is a process of partial sums; the theory of prime numbers is the study of this process; the zeros and the pole of zeta are its structural features; the Riemann Hypothesis is an open statement about the structure of the zeros*. In ToS all of this is carried out *without the Axiom of Choice*, and almost all of it through explicit algorithmic constructions, with no axioms at all. By the compiler, the part has three exceptions: three statements about the dichotomy of a collection of strip processes take the law of excluded middle and the witness `L4_witness` (`ZeroStructure.v`).

Before taking up zeta (Chapter 13.2), we lay the foundation—the prime numbers. And here it is important to state at once that in ToS the primes are not points of a “set of all primes” given in advance but a *role* in the multiplicative arrangement of the natural series. This chapter unfolds them in four positions:

- *Structural inevitability.* The primes arise not as one possible way of classifying but as structurally inevitable generators—atoms.
- *Operational divisibility.* A natural number $n$ is considered on several levels: as an object, as a product of primes, as a process of factorization.
- *Sets as a mode.* “The set of all primes” is a mode of operation; what is real is “prime” as a classification of the naturals by a decidable predicate.
- *Positive ontology.* Prime divisors are structurally nonnegative; multiplicities are nonnegative; Dirichlet series in the region of convergence work with positive terms.

**A remark on confirmation.** As throughout the volume, the leading role belongs to the *description of the system*; the Rocq repository serves as *confirmation* that the construction is machine-checkable. The names of files, the formulations, and the numbers of checked statements are moved to the notes. For this part we have additionally checked all the cited numbers against the current state of the repository and give exactly those.[^1]

## A Prime Number as a Decidable Predicate

In ToS “being prime” is not a property of an element of a preexisting set but a *rule of the constitution*: a number $n\ge 2$ is prime if it is divided only by $1$ and by itself. Divisibility and primality are given directly:

```coq
Definition divides (d n : nat) : Prop := exists k, n = d * k.

Definition is_prime (n : nat) : Prop :=
  2 <= n /\ forall d, 2 <= d -> d < n -> ~ divides d n.
```

The key word here is *decidability*. Alongside the predicate a Boolean check `is_prime_bool` is defined, which runs through the divisors in the finite range $2,…,n-1$; for each concrete $n$ the question “is $n$ prime?” is decided in a finite number of steps. A separate function `smallest_factor` searches for the smallest divisor by trial division and stops as soon as $d^2>n$; for every $n\ge 2$ it is proved that its value divides $n$, is prime, and does not exceed any divisor greater than one.[^2] This corresponds exactly to P4: primality is not “read off” a ready infinite table but *computed* on a concrete finite bearer.

- $2,3,5,7,11,…$ are prime;
- $4,6,8,9,10,…$ are composite;
- $1$ is the *unit*: neither prime nor composite (its only divisor is itself), but the *first act of counting* (Part II);
- $0$ is a special case: it is divisible by everything and carries no multiplicative status.

The position “sets as a mode” is already visible here: we do not introduce “the set $\mathbb P$ of all primes” as a completed object-totality. The predicate `is_prime` itself is, of course, perfectly legitimate—what is ruled out is only the *completed infinite collection* as an Element. The prime is a *classification* of the naturals by a predicate; “all primes” is a mode of traversing this classification, not an object lying before us in its entirety.

## Primes as Atoms: The Fundamental Theorem of Arithmetic

What makes the primes *fundamental*? The answer is the fundamental theorem of arithmetic: every natural number $n\ge 1$ factors uniquely (up to order) into a product of primes. In ToS both halves of this statement—*existence* and *uniqueness*—are machine-proved.[^3]

**Existence as an algorithm.** The factorization is not postulated but *built*: for $n\ge 2$ one takes the smallest divisor (it is prime), divides the number by it, and repeats the procedure. For a concrete $n$ it terminates in a finite number of steps—this is trial division. The factorization is represented as a finite list of primes whose product equals $n$. The procedure is written as the function `factorize`: it is proved that its value is a list of primes with product $n$ and that every factorization of $n$ into primes is a permutation of this list.

**Uniqueness through Euclid’s lemma.**  The heart of uniqueness is *Euclid’s lemma*: if a prime $p$ divides a product $a\cdot b$, then $p$ divides $a$ or $b$.[^4] It follows that two factorizations of one number are permutations of each other. Thus the *multiplicity* of each prime in the factorization turns out to be an invariant of the number—its constitutive characteristic.

This is structural inevitability in pure form. The primes are not a “convenient” classification: they are *uniquely* determined by divisibility and are the *generators* of the multiplicative monoid $ℕ$. From any nontrivial view of the natural numbers the primes emerge as fundamental points. The machine-checked uniqueness of factorization is the *well-formedness* of the role “atom”: atoms not only exist but compose every number *unambiguously*.

A concrete example checked by computation: $12 = 2\cdot 2\cdot 3$, and every prime factorization of the number $12$ is a permutation of the list $[2;2;3]$.[^5]

## The Infinitude of Primes: An Algorithm, Not a Completed Set

The most famous statement about the primes is their infinitude. In ToS it takes a form that answers exactly to P4: not “there exists an infinite set” but *an algorithm of unbounded construction*.

> **Theorem (Euclid, constructively).** For every $N$ there exists a prime number greater than $N$.

The proof is *algorithmic*: consider $N! + 1$. It is $\ge 2$, so it has a prime divisor $p$. If $p\le N$, then $p$ would divide both $N!$ and $N!+1$, and hence their difference $1$—impossible. Therefore $p > N$.[^6] Given a finite collection of primes, we *programmatically build* a new one: the function `next_prime` runs through the numbers after $N$ and returns the first prime; the search ends no later than $N!+1$.

This is infinity in the sense of P4: *infinity is a property of a process, not of a completed object*. “There are infinitely many primes” means “the procedure for building the next prime never runs into a wall,” not “somewhere there lies a ready infinite set $\mathbb P$.” The equivalent formulation—“for every $N$ there is a prime $>N$”—fixes exactly this unboundedness as a rule, not as an object.

## The Distribution of Primes: The Counting Function

Since the primes thin out but are never exhausted, it is natural to *count* them. The counting function $\pi(x)$—the number of primes not exceeding $x$—is in ToS a *role-counter*: for each concrete $x$ it is a concrete number, computed in finite time as the length of a sieve.[^7]

| $x$ | $\pi(x)$ |  | $x$ | $\pi(x)$ |
|---|---|---|---|---|
| $10$ | $4$ |  | $100$ | $25$ |
| $30$ | $10$ |  | $1000$ | $168$ |

The empirical picture of the initial values shows thinning: on larger intervals there are relatively fewer primes, while the counter does not decrease and is unbounded: at the $k$-th prime it equals exactly $k$ (a consequence of Euclid’s infinitude from “The Infinitude of Primes: An Algorithm, Not a Completed Set”). “Thinning” itself, as an exact statement, is already analytic and belongs to the asymptotics below.

**The prime number theorem.**  The main asymptotic result of the classical theory states:

$$
\pi(x) \sim \frac{x}{\ln x}\quad (x\to\infty),
$$

that is, $\lim_{x\to\infty}\pi(x) \ln x / x = 1$ (Hadamard and de la Vallée Poussin, 1896). In ToS this is an *operational* statement about the asymptotics of two processes—$\pi(x)$ and $x/\ln x$. **The PNT is not proved in this chapter.** In Chapters 13.2–13.5 we bring up the operational analytic mechanism through which such asymptotics is proved classically: zeta as a process, the Euler product, the zeros, and the zero-free region. What exactly of this mechanism is machine-checked is honestly outlined in 13.5 and in the map of boundaries of the part (13.7). Here it matters only that the asymptotics of the primes is a statement about the *behavior of the counter*, not about a property of a ready infinite set. Chebyshev’s two-sided bounds, unlike the asymptotics, lie entirely in finite arithmetic over $ℕ$ and are proved without axioms (`ChebyshevPsiBounds.v`; footnotes 6 and 7). The path is this: Legendre’s formula for the exponent of a prime in $n!$ (`legendre_vp_fact`), the divisibility $(2n+1)\binom{2n}{n}\mid\text{lcm}(1,\dots,2n+1)$ (`central_binom_scaled_divides_psi_exp`), and the bound on the product of primes $\prod_{p\le x}p\le 4^x$ (`primorial_le_4_pow`). From them come bounds of order $x/\log_2 x$ for $\pi(x)$ on both sides (`chebyshev_pi_lower_log2`, `chebyshev_pi_upper_log2`) and Bertrand’s postulate: for $n\ge 1$ there is a prime $p$ with $n<p\le 2n$ (`bertrand_postulate`). The search for the next prime `next_prime` receives the linear bound $2N$ instead of Euclid’s $N!+1$ (`next_prime_le_2n`).

## Arithmetic Functions and Dirichlet Convolution

On the same finite base of divisors, the multiplicative apparatus of elementary number theory is built in the layer `src/numbertheory/`; all the statements are without axioms (footnote 1). These are the number of divisors $\tau(n)$, the sum of divisors $\sigma(n)$, and Euler’s function $\varphi(n)$ (`ArithmeticFunctions.v`); Fermat’s little theorem and Euler’s theorem (`EulerFermat.v`, `EulerTheorem.v`); the Euclidean algorithm (`Bezout.v`) and its extended form with computable Bézout coefficients (`ext_gcd_bezout` in `DirichletMobiusComplete.v`); the Chinese remainder theorem and the multiplicativity of $\varphi$ (`phi_mult` in `ChineseRemainder.v`).

*Dirichlet convolution* $(f*g)(n)=\sum_{d\mid n}f(d)\,g(n/d)$ is defined as a finite sum over the list of divisors (`MobiusDirichlet.v`, `DirichletMobiusComplete.v`). Proved are its commutativity (`dconv_comm`), associativity (`dconv_assoc`), and identity $\varepsilon$ (`dconv_eps_r`); the multiplicativity of the Möbius function (`mu_multiplicative`); the identity $\sum_{d\mid n}\mu(d)=\varepsilon(n)$ (`mobius_sum_general`); Möbius inversion $g=f*\mathbf{1}\Leftrightarrow f=g*\mu$ (`mobius_inversion_iff`); Gauss’s identity $\sum_{d\mid n}\varphi(d)=n$ (`gauss_totient_sum_general`). Dirichlet convolution is the finite image of the multiplication of Dirichlet series: the coefficients of the product of two series are obtained by the convolution of their coefficients (a classical fact; it is not written out in the formalization).

## E/R/R Analysis: The Prime as a Functional System

Let us gather what has been said into the standard Elements/Roles/Rules analysis, in the generating order Rules $\to$ Roles $\to$ Elements.

**Rules (L5).**  The constituting rule is *divisibility*: a prime is defined as indecomposable with respect to multiplication (`is_prime`). At the level of the whole series the rule strengthens to *factorization with uniqueness*—the fundamental theorem of arithmetic. It is the rule (and not a list) that says what “being an atom” means.

**Roles (L4).**  A natural number receives a *multiplicative status*: “prime” is the role of an *atom* (a generator of the monoid); “composite” is the role of a *product of atoms*; “$1$” is the role of the *unit* (the empty product). The number $n$ is, moreover, multilayered: an object of counting, a product of primes, a process of factorization.

**Elements (L1${}+{}$P4).**  At each stage, finite data over $ℕ$: concrete primes, finite lists of divisors and factorizations, values of the counter $\pi(x)$ up to a finite $x$. *Not* elements: “the set of all primes,” a completed table of primality, an infinite collection of factorizations.

| **Component** | **What it determines** | **E/R/R category** |
|---|---|---|
| the predicate of divisibility; the fundamental theorem (existence ${}+{}$ uniqueness) | the constitution of the prime and the unambiguity of factorization | Rule (L5) |
| “prime” ${}={}$ atom, “composite” ${}={}$ product, “$1$” ${}={}$ unit | the multiplicative status of a number | Role (L4) |
| concrete naturals; finite lists of divisors/factorizations; $\pi(x)$ | the bearers at each stage | Element (L1${}+{}$P4) |

**Well-formedness check.**  Each component falls into exactly one category. The role “atom” is *well-formed* precisely because the uniqueness of factorization is machine-proved: atoms compose every number unambiguously. The infinitude of the primes is well-formed as a rule (an algorithm of construction), not as an object.

**What the analysis removes (diagnosis).**  The root category mistake is the reification of “the set of all primes” as a completed object and the ascription to it of properties available only to finite data. ToS separates the levels: the prime is a role (an atom); “all primes” is a mode of traversal; infinity is a rule of unbounded construction (P4). This is the same discipline that allowed Part IV not to confuse a process with a completed continuum; here it is applied to the multiplicative structure of $ℕ$.

## Primes and Quantum Chaos: A Bridge to Physics

One of the most striking connections of modern mathematical physics deserves mention already here, although its unfolding is the business of physics. Studying the spacings between the nontrivial zeros of zeta, Hugh Montgomery (1973) noticed a statistical coincidence with the distribution of spacings between the eigenvalues of random Hermitian matrices (the Gaussian Unitary Ensemble, GUE)—a model of the spectra of complex quantum systems. The connection is *not proved*, but it is numerically confirmed for trillions of computed zeros.

Consonant with this is the earlier Hilbert–Pólya conjecture (1910s): the zeros of zeta are the eigenvalues of some self-adjoint operator, a “quantum Hamiltonian of number theory.” No such operator has been found, and the search for it is an active field. In the operational reading this is an *inverse problem*: the distribution of the spectrum (the zeros of zeta) is given, and an operator is required. We record here only the philosophical frame: if the picture is right, the distribution of primes is the classical trace of some quantum system, and the zeros of zeta are its energy levels. We present no formalization of this connection; in the repository it answers only to a comparison table with the Lee–Yang theorem on the zeros of partition functions, written as labels: the place of the zeros, the kind of product, the status of the statement.[^8] A detailed discussion belongs to physics.

## What the Chapter Has Prepared

The primes have been established as the *atoms* of the multiplicative arrangement of $ℕ$—a role whose well-formedness is guaranteed by the machine-checked fundamental theorem of arithmetic; their infinitude has been read as an algorithm (P4), and their distribution as the behavior of the counter $\pi(x)$. This elementary foundation is what classical analytic number theory usually presupposes tacitly; here it is unfolded as a finite operational program and machine-checked from scratch (0 axioms, by `Print Assumptions`).

Next:

- Chapter 13.2—the zeta function as a process of partial sums;
- Chapter 13.3—the Euler product, which links zeta with the primes (and rests precisely on the uniqueness of factorization from “Primes as Atoms: The Fundamental Theorem of Arithmetic”);
- Chapter 13.4—the functional equation and the critical line;
- Chapter 13.5—the zeros and the zero-free region (the analytic mechanism through which the asymptotics of “The Distribution of Primes: The Counting Function” is proved classically);
- Chapter 13.6—von Mangoldt’s explicit formula;
- Chapter 13.7—three equivalent forms of the Riemann Hypothesis and the map of boundaries of the part.

---

[^1]: The elementary number-theoretic foundation of this chapter is collected in the directory `src/numbertheory/` (17 files, 440 `Qed`, 0 `Admitted`, 0 axioms—all 498 declarations pass `Print Assumptions` as “Closed under the global context”). Chapter 13.1 rests on `src/stdlib/Primes.v` (21 `Qed`), `src/numbertheory/PrimeFactorization.v` (21 `Qed`), `src/numbertheory/EuclidInfinitude.v` (5 `Qed`), `src/numbertheory/PrimeCounting.v` (9 `Qed`), `src/numbertheory/PrimesAsAlgorithm.v` (39 `Qed`), and `src/numbertheory/ChebyshevPsiBounds.v` (75 `Qed`). In the same layer are set out the Euclidean algorithm and an alternative derivation of the fundamental theorem of arithmetic (`src/numbertheory/Bezout.v`, 23 `Qed`; `src/numbertheory/FTA.v`, 34 `Qed`), the arithmetic functions $\tau,\sigma,\varphi$, the theorems of Fermat and Euler, and the Chinese remainder theorem (`src/numbertheory/ArithmeticFunctions.v`, 23 `Qed`; `src/numbertheory/EulerFermat.v`, 14 `Qed`; `src/numbertheory/EulerTheorem.v`, 13 `Qed`; `src/numbertheory/ChineseRemainder.v`, 17 `Qed`), Dirichlet convolution with identity (commutativity, associativity), the multiplicativity of $\mu$, general Möbius inversion, and Gauss’s identity $\sum_{d\mid n}\varphi(d)=n$ (`src/numbertheory/MobiusDirichlet.v`, 21 `Qed`; `src/numbertheory/DirichletMobiusComplete.v`, 51 `Qed`: `ext_gcd_bezout`, `dconv_assoc`, `mu_multiplicative`, `mobius_sum_general`, `mobius_inversion_iff`, `gauss_totient_sum_general`), as well as the exponentiated von Mangoldt layer for Chapter 13.6 (`src/numbertheory/VonMangoldt.v`, 15 `Qed`; `src/numbertheory/MangoldtIdentity.v`, 34 `Qed`; `src/numbertheory/PsiExpLcm.v`, 19 `Qed`) and the equation $a^2-Db^2=1$ for every nonsquare $D>0$, belonging to Chapters 20.1 and 20.2 (`src/numbertheory/PellEveryNonSquare.v`, 27 `Qed`).
[^2]: `stdlib/Primes.v`: `divides`, `divides_bool`, `is_prime`, `is_prime_bool` (a search through $2,\dots,n-1$), the sieve `sieve`, `smallest_factor` (stopping at $d^2>n$). It is machine-checked that `is_prime_bool` gives `true` on $2,3,5$ and `false` on $0,1,4$; the sieve `sieve 8` evaluates to $[2;3;5;7]$. `Primes.v` itself has the partial reflection lemmas `prime_ge_2` and `prime_not_composite`; the full *reflection* lemma `is_prime_bool_true_is_prime` (a Boolean result implies propositional primality) is proved in `PrimeFactorization.v` and is used below. General lemmas about `smallest_factor` are in `PrimesAsAlgorithm.v`: `smallest_factor_divides` (the value divides $n$), `smallest_factor_prime` (it is prime), `smallest_factor_least` (it does not exceed any divisor greater than one); in the same file is the converse reflection `is_prime_is_prime_bool` (propositional primality implies a Boolean result).
[^3]: `PrimeFactorization.v`: `factor_exists` (the existence of a factorization—strong induction on $n$), `prime_factorization_unique` (uniqueness up to *permutation*, formalized by the type `Permutation`), and `fundamental_theorem_of_arithmetic`, which combines both. 21 `Qed`, 0 axioms. The factorization as a function is `factorize` in `PrimesAsAlgorithm.v`: `factorize_spec` (the value is a list of primes with product $n$), `factorize_canonical` (every factorization into primes is a permutation of the value); computed are `factorize 12` $=[2;2;3]$ and `factorize 360` $=[2;2;2;3;3;5]$.
[^4]: `euclid_lemma` in `PrimeFactorization.v`. It is proved through the standard number-theoretic fact `Nat.gauss` (if $\gcd(p,a)=1$ and $p\mid a\cdot b$, then $p\mid b$), with a bridge between the repository’s divisibility `divides` and the library’s `Nat.divide`. From it, by induction on the list, it follows that a prime dividing a product of primes coincides with one of them, and hence the uniqueness of factorization as the permutation equivalence of two lists.
[^5]: `factorization_12` and `factorization_12_unique` in `PrimeFactorization.v`.
[^6]: `EuclidInfinitude.v`: `exists_larger_prime` (for every $N$ there exists a prime $>N$, through a prime divisor of $N!+1$; the auxiliary `divides_fact`: every $1\le d\le n$ divides $n!$), and `primes_not_finite` (no finite list contains all the primes). 5 `Qed`, 0 axioms. It rests on `exists_prime_divisor` from `PrimeFactorization.v`. The construction as a function is `next_prime` in `PrimesAsAlgorithm.v`: `next_prime_spec` (the value is prime and greater than $N$), `next_prime_least` (there are no primes between $N$ and the value), `next_prime_le_euclid` (the value does not exceed $N!+1$). In `src/numbertheory/ChebyshevPsiBounds.v` (75 `Qed`, 0 axioms) the constructive Bertrand’s postulate `bertrand_postulate` is proved (for every $n\ge 1$ there is a prime $p$ with $n<p\le 2n$), lowering the upper bound of the search for the next prime from the factorial $N!+1$ to the linear $2N$ (`next_prime_le_2n`).
[^7]: `PrimeCounting.v`: `pi x := length (sieve x)`; machine-checked are $\pi(10)=4$, $\pi(30)=10$, $\pi(100)=25$, $\pi(1000)=168$; proved are the characterization of membership in the sieve (`in_sieve_iff`) and monotonicity (`pi_monotone`). 9 `Qed`, 0 axioms. Unboundedness is in `PrimesAsAlgorithm.v`: the process of primes `nth_prime` ($k$ steps of `next_prime` from zero), `pi_next_prime` (at the next prime the counter grows by exactly one), `pi_nth_prime` (at the $k$-th prime the counter equals $k$), `pi_unbounded`. Chebyshev’s nonasymptotic two-sided bounds of order $x/\log_2 x$ for the counter $\pi(x)$ are proved over $ℕ$ without axioms in `src/numbertheory/ChebyshevPsiBounds.v`: `chebyshev_pi_lower_log2` ($x-2\le \pi(x)(\lfloor\log_2 x\rfloor+1)$ for $x\ge 2$), `chebyshev_pi_upper_log2` ($(\pi(x)-\lfloor\sqrt{x}\rfloor)\lfloor\log_2\lfloor\sqrt{x}\rfloor\rfloor\le 2x$ for $x\ge 4$), and `pi_2n_gt_pi_n` ($\pi(n)<\pi(2n)$ for $n\ge 1$).
[^8]: `src/zeta/LeeYangAnalogy.v` (12 `Qed`, 0 axioms) writes the comparison with the Lee–Yang theorem as three label enumerations: the place of the zeros (a circle, a line, a plane), the kind of product (finite, infinite), the status (proved, conjecture, refuted)—and proves statements about the labels, for example `different_geometry` (the circle and the line are different places). The partition function as a function and its zeros are not defined in the file (there are two positive rational values of the sum for the Ising chain, `ising_Z_1` and `ising_Z_2`); the zeta function does not take part in it. This is a comparison table, not a proof of the Montgomery or Hilbert–Pólya conjecture.

---

Part: [[13 Zeta Function and Number Theory|Part XIII. The Zeta Function and Number Theory]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/12 Geometry Manifolds Lie Groups/06 Synthesis and Map of Boundaries|Chapter 6. Synthesis and the Map of Boundaries—Part XII]] · [[math/Volume/13 Zeta Function and Number Theory/02 Zeta Function as Process|Chapter 2. The Zeta Function as a Process]] →
