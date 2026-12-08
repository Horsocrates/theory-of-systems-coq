---
title: "Prime Numbers"
description: "Number Theory › Prime Numbers: Primality as a decidable predicate; The fundamental theorem of arithmetic; The infinitude of primes; The distribution of primes: the function π(x)."
translationOf: "math/number-theory/primes.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=ff19423258" data-mc-css>

A topic of the branch [[math/number-theory/index|Number Theory]]: 4 subtopics. The text is assembled from sections of chapters 13.1 and 13.3 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#primality-as-a-decidable-predicate" data-router-ignore data-no-popover="true">Primality as a decidable predicate</a><a href="#the-fundamental-theorem-of-arithmetic" data-router-ignore data-no-popover="true">The fundamental theorem of arithmetic</a><a href="#the-infinitude-of-primes" data-router-ignore data-no-popover="true">The infinitude of primes</a><a href="#the-distribution-of-primes-the-function-πx" data-router-ignore data-no-popover="true">The distribution of primes: the function π(x)</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## Primality as a decidable predicate

### A Prime Number as a Decidable Predicate

*From the volume — [chapter 13.1, this section](<math/Volume/13 Zeta Function and Number Theory/01 Primes in Operational Ontology.md#a-prime-number-as-a-decidable-predicate>).*

In ToS “being prime” is not a property of an element of a preexisting set but a *rule of the constitution*: a number $n\ge 2$ is prime if it is divided only by $1$ and by itself. Divisibility and primality are given directly:

```coq
Definition divides (d n : nat) : Prop := exists k, n = d * k.

Definition is_prime (n : nat) : Prop :=
  2 <= n /\ forall d, 2 <= d -> d < n -> ~ divides d n.
```

The key word here is *decidability*. Alongside the predicate a Boolean check `is_prime_bool` is defined, which runs through the divisors in the finite range $2,…,n-1$; for each concrete $n$ the question “is $n$ prime?” is decided in a finite number of steps. A separate function `smallest_factor` searches for the smallest divisor by trial division and stops as soon as $d^2>n$.[^1] This corresponds exactly to P4: primality is not “read off” a ready infinite table but *computed* on a concrete finite bearer.

- $2,3,5,7,11,…$ are prime;
- $4,6,8,9,10,…$ are composite;
- $1$ is the *unit*: neither prime nor composite (its only divisor is itself), but the *first act of counting* (Part II);
- $0$ is a special case: it is divisible by everything and carries no multiplicative status.

The position “sets as a mode” is already visible here: we do not introduce “the set $\mathbb P$ of all primes” as a completed object-totality. The predicate `is_prime` itself is, of course, perfectly legitimate—what is ruled out is only the *completed infinite collection* as an Element. The prime is a *classification* of the naturals by a predicate; “all primes” is a mode of traversing this classification, not an object lying before us in its entirety.

**Formalization of the subtopic:** [[math/db/src/numbertheory/PrimeFactorization.v.md|PrimeFactorization.v]] · [[math/db/src/stdlib/Primes.v.md|Primes.v]]

## The fundamental theorem of arithmetic

### Primes as Atoms: The Fundamental Theorem of Arithmetic

*From the volume — [chapter 13.1, this section](<math/Volume/13 Zeta Function and Number Theory/01 Primes in Operational Ontology.md#primes-as-atoms-the-fundamental-theorem-of-arithmetic>).*

What makes the primes *fundamental*? The answer is the fundamental theorem of arithmetic: every natural number $n\ge 1$ factors uniquely (up to order) into a product of primes. In ToS both halves of this statement—*existence* and *uniqueness*—are machine-proved.[^2]

**Existence as an algorithm.**  The factorization is not postulated but *built*: for $n\ge 2$ one takes the smallest divisor (it is prime), divides the number by it, and repeats the procedure. For a concrete $n$ it terminates in a finite number of steps—this is trial division. The factorization is represented as a finite list of primes whose product equals $n$.

**Uniqueness through Euclid’s lemma.**  The heart of uniqueness is *Euclid’s lemma*: if a prime $p$ divides a product $a\cdot b$, then $p$ divides $a$ or $b$.[^3] It follows that two factorizations of one number are permutations of each other. Thus the *multiplicity* of each prime in the factorization turns out to be an invariant of the number—its constitutive characteristic.

This is structural inevitability in pure form. The primes are not a “convenient” classification: they are *uniquely* determined by divisibility and are the *generators* of the multiplicative monoid $ℕ$. From any nontrivial view of the natural numbers the primes emerge as fundamental points. The machine-checked uniqueness of factorization is the *well-formedness* of the role “atom”: atoms not only exist but compose every number *unambiguously*.

A concrete example checked by computation: $12 = 2\cdot 2\cdot 3$, and every prime factorization of the number $12$ is a permutation of the list $[2;2;3]$.[^4]

**Formalization of the subtopic:** [[math/db/src/numbertheory/PrimeFactorization.v.md|PrimeFactorization.v]]

## The infinitude of primes

### The Infinitude of Primes: An Algorithm, Not a Completed Set

*From the volume — [chapter 13.1, this section](<math/Volume/13 Zeta Function and Number Theory/01 Primes in Operational Ontology.md#the-infinitude-of-primes-an-algorithm-not-a-completed-set>).*

The most famous statement about the primes is their infinitude. In ToS it takes a form that answers exactly to P4: not “there exists an infinite set” but *an algorithm of unbounded construction*.

> **Theorem (Euclid, constructively).** For every $N$ there exists a prime number greater than $N$.

The proof is *algorithmic*: consider $N! + 1$. It is $\ge 2$, so it has a prime divisor $p$. If $p\le N$, then $p$ would divide both $N!$ and $N!+1$, and hence their difference $1$—impossible. Therefore $p > N$.[^5] Given a finite collection of primes, we *programmatically build* a new one.

This is infinity in the sense of P4: *infinity is a property of a process, not of a completed object*. “There are infinitely many primes” means “the procedure for building the next prime never runs into a wall,” not “somewhere there lies a ready infinite set $\mathbb P$.” The equivalent formulation—“for every $N$ there is a prime $>N$”—fixes exactly this unboundedness as a rule, not as an object.

**Formalization of the subtopic:** [[math/db/src/numbertheory/EuclidInfinitude.v.md|EuclidInfinitude.v]] · [[math/db/src/numbertheory/PrimeFactorization.v.md|PrimeFactorization.v]]

## The distribution of primes: the function π(x)

### The Distribution of Primes: The Counting Function

*From the volume — [chapter 13.1, this section](<math/Volume/13 Zeta Function and Number Theory/01 Primes in Operational Ontology.md#the-distribution-of-primes-the-counting-function>).*

Since the primes thin out but are never exhausted, it is natural to *count* them. The counting function $\pi(x)$—the number of primes not exceeding $x$—is in ToS a *role-counter*: for each concrete $x$ it is a concrete number, computed in finite time as the length of a sieve.[^6]

| $x$ | $\pi(x)$ |  | $x$ | $\pi(x)$ |
|---|---|---|---|---|
| $10$ | $4$ |  | $100$ | $25$ |
| $30$ | $10$ |  | $1000$ | $168$ |

The empirical picture of the initial values shows thinning: on larger intervals there are relatively fewer primes, while the counter grows monotonically and without bound (the latter is a direct consequence of Euclid’s infinitude from “The Infinitude of Primes: An Algorithm, Not a Completed Set”). “Thinning” itself, as an exact statement, is already analytic and belongs to the asymptotics below.

**The prime number theorem.**  The main asymptotic result of the classical theory states:

$$
\pi(x) \sim \frac{x}{\ln x}\quad (x\to\infty),
$$

that is, $\lim_{x\to\infty}\pi(x) \ln x / x = 1$ (Hadamard and de la Vallée Poussin, 1896). In ToS this is an *operational* statement about the asymptotics of two processes—$\pi(x)$ and $x/\ln x$. **The PNT is not proved in this chapter.** In Chapters 13.2–13.5 we bring up the operational analytic mechanism through which such asymptotics is proved classically: zeta as a process, the Euler product, the zeros, and the zero-free region. What exactly of this mechanism is machine-checked is honestly outlined in 13.5 and in the map of boundaries of the part (13.7). Here it matters only that the asymptotics of the primes is a statement about the *behavior of the counter*, not about a property of a ready infinite set.

### The Link to the Distribution of Primes

*From the volume — [chapter 13.3, this section](<math/Volume/13 Zeta Function and Number Theory/03 Euler Product and the Link to Primes.md#the-link-to-the-distribution-of-primes>).*

The Euler product is the main link in the classical proof of the prime number theorem (PNT). Taking the logarithm of the product, one obtains the link between zeta and the primes (the logarithmic derivative, Chapter 13.6); the strategy of Hadamard and de la Vallée Poussin is as follows:

1. zeta does not vanish on the line $\Re s=1$ (the main technical statement);
2. the logarithmic derivative of zeta is expressed through the primes;
3. from (1) and (2) the PNT is derived by Tauberian theorems.

**Honestly:** as was stressed in Chapter 13.1, the PNT is *not proved* in this volume. Steps (1) and (2) have operational analogues in `src/zeta/` (the zero-free region, the logarithmic derivative—Chapters 13.5 and 13.6); step (3) and the full asymptotics remain a classical reading. The Euler product here is a *conceptual bridge*: it shows *why* the analysis of zeta speaks about the primes at all.

**Formalization of the subtopic:** [[math/db/src/numbertheory/PrimeCounting.v.md|PrimeCounting.v]]

## Formalization of the Topic

6 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/primes|formalization database]].

[[math/db/src/numbertheory/EuclidInfinitude.v.md|EuclidInfinitude.v]] · [[math/db/src/numbertheory/PrimeCounting.v.md|PrimeCounting.v]] · [[math/db/src/numbertheory/PrimeFactorization.v.md|PrimeFactorization.v]] · [[math/db/src/stdlib/Primes.v.md|Primes.v]] · [[math/db/src/ToS_Axioms.v.md|ToS_Axioms.v]] · [[math/db/src/zeta/ZeroStructure.v.md|ZeroStructure.v]]

<script src="/math/db/assets/math-cards.js?v=e361d79dfb" data-mc-boot></script>

---

[^1]: `stdlib/Primes.v`: `divides`, `divides_bool`, `is_prime`, `is_prime_bool` (a search through $2,\dots,n-1$), the sieve `sieve`, `smallest_factor` (stopping at $d^2>n$). It is machine-checked that `is_prime_bool` gives `true` on $2,3,5$ and `false` on $0,1,4$; the sieve `sieve 8` evaluates to $[2;3;5;7]$. `Primes.v` itself has the partial reflection lemmas `prime_ge_2` and `prime_not_composite`; the full *reflection* lemma `is_prime_bool_true_is_prime` (a Boolean result implies propositional primality) is proved in `PrimeFactorization.v` and is used below.
[^2]: `PrimeFactorization.v`: `factor_exists` (the existence of a factorization—strong induction on $n$), `prime_factorization_unique` (uniqueness up to *permutation*, formalized by the type `Permutation`), and `fundamental_theorem_of_arithmetic`, which combines both. 21 `Qed`, 0 axioms.
[^3]: `euclid_lemma` in `PrimeFactorization.v`. It is proved through the standard number-theoretic fact `Nat.gauss` (if $\gcd(p,a)=1$ and $p\mid a\cdot b$, then $p\mid b$), with a bridge between the repository’s divisibility `divides` and the library’s `Nat.divide`. From it, by induction on the list, it follows that a prime dividing a product of primes coincides with one of them, and hence the uniqueness of factorization as the permutation equivalence of two lists.
[^4]: `factorization_12` and `factorization_12_unique` in `PrimeFactorization.v`.
[^5]: `EuclidInfinitude.v`: `exists_larger_prime` (for every $N$ there exists a prime $>N$, through a prime divisor of $N!+1$; the auxiliary `divides_fact`: every $1\le d\le n$ divides $n!$), and `primes_not_finite` (no finite list contains all the primes). 5 `Qed`, 0 axioms. It rests on `exists_prime_divisor` from `PrimeFactorization.v`.
[^6]: `PrimeCounting.v`: `pi x := length (sieve x)`; machine-checked are $\pi(10)=4$, $\pi(30)=10$, $\pi(100)=25$, $\pi(1000)=168$; proved are the characterization of membership in the sieve (`in_sieve_iff`) and monotonicity (`pi_monotone`). 9 `Qed`, 0 axioms.
