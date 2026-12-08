---
title: "The Zeta Function"
description: "Number Theory › The Zeta Function: Zeta as a process of partial sums; The pole at s = 1; Complex extension and analytic continuation; Special values: Bernoulli numbers, ζ(−1), ζ(3); The Euler product; The dynamical zeta function."
translationOf: "math/number-theory/zeta-function.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=a5c6f6c1b6" data-mc-css>

A topic of the branch [[math/number-theory/index|Number Theory]]: 6 subtopics. The text is assembled from sections of chapters 13.2 and 13.3 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#zeta-as-a-process-of-partial-sums" data-router-ignore data-no-popover="true">Zeta as a process of partial sums</a><a href="#the-pole-at-s--1" data-router-ignore data-no-popover="true">The pole at s = 1</a><a href="#complex-extension-and-analytic-continuation" data-router-ignore data-no-popover="true">Complex extension and analytic continuation</a><a href="#special-values-bernoulli-numbers-ζ1-ζ3" data-router-ignore data-no-popover="true">Special values: Bernoulli numbers, ζ(−1), ζ(3)</a><a href="#the-euler-product" data-router-ignore data-no-popover="true">The Euler product</a><a href="#the-dynamical-zeta-function" data-router-ignore data-no-popover="true">The dynamical zeta function</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## Zeta as a process of partial sums

### Definition through Partial Sums

*From the volume — [chapter 13.2, this section](<math/Volume/13 Zeta Function and Number Theory/02 Zeta Function as Process.md#definition-through-partial-sums>).*

For an integer exponent $k\ge 2$ zeta is given directly—as a process of partial sums over $ℚ$:

```coq
Definition zeta_term (k n : nat) : Q := 1 / nat_power (S n) k.
Definition zeta_partial (k N : nat) : Q := (* sum of zeta_term k n over n < N *).
Definition zeta_process (k : nat) : nat -> Q := fun N => zeta_partial k N.
```

Here $\texttt{nat\_power} (n) k = n^{k}$ is an exact integer power, so that each partial sum $\zeta_N(k)=\sum_{n=1}^{N} 1/n^{k}$ is a *concrete rational number*. The *process* $\texttt{zeta\_process} k$ is the sequence $N\mapsto\zeta_N(k)$.[^1]

**The restriction on the exponent.**  We work with *integer* $k\ge 2$ precisely because for them $n^{k}$ is exactly computable over $ℚ$—by finite data, without recourse to $ℝ$. For a non-integer $s$ (for example, $s=3/2$) already $n^{s}$ itself requires the exponential and the logarithm, that is, a transfer into the mode of Cauchy processes; this step honestly belongs to the continuum boundary of the part (the map is in 13.7).

### Convergence for $k\ge 2$

*From the volume — [chapter 13.2, this section](<math/Volume/13 Zeta Function and Number Theory/02 Zeta Function as Process.md#convergence-for-kge-2>).*

The main result about this process is its convergence for all integer $k\ge 2$:

> **Theorem.** For every integer $k\ge 2$ the process $\texttt{zeta\_process} k$ is a Cauchy
> process.[^2]

The proof is a *telescoping comparison*. Since for $k\ge 2$

$$
\frac{1}{(n+1)^{k}} \;\le\; \frac{1}{(n+1)^{2}} \;\le\; \frac{1}{n(n+1)} \;=\; \frac1n-\frac1{n+1},
$$

the partial sums are dominated by the telescoping sum $\sum_n\bigl(\tfrac1n-\tfrac1{n+1}\bigr)=1$. Hence $\zeta(k)\le 2$ and, more importantly, the telescoping estimate of the tail is *explicit*: for a given $\varepsilon>0$ one writes out $N(\varepsilon)$ for which $|\zeta_N(k)-\zeta_M(k)|<\varepsilon$ for $M,N\ge N(\varepsilon)$. This estimate itself does not use the Axiom of Choice; at the same time, the passage “monotone bounded sequence $\Rightarrow$ Cauchy process” in the current formal layer goes through `MonotoneConvergence` and inherits `classic` (L3, not AC).

This is the meaning of the word “process”: convergence is not postulated by the existence of a limit in a ready $ℝ$ but *presented* as the controlled behavior of a rational sequence.

**Formalization of the subtopic:** [[math/db/src/zeta/ZetaProcess.v.md|ZetaProcess.v]]

## The pole at s = 1

### Divergence at $s=1$: The Pole as a Role-Singularity

*From the volume — [chapter 13.2, this section](<math/Volume/13 Zeta Function and Number Theory/02 Zeta Function as Process.md#divergence-at-s1-the-pole-as-a-role-singularity>).*

At $s=1$ the picture breaks off: the harmonic series diverges.

> **Lemma.** The process $\texttt{zeta\_process} 1$ is *not* a Cauchy
> process.[^3]

Ontologically this is essential: at $s=1$ zeta has a *pole*. In ToS a pole is not an “infinite value” but a *role-singularity*: a point where the process *goes beyond every bound*, that is, ceases to be a Cauchy process. The pole is a property of the *behavior* of the process, not a number in a completed table of values. This single singularity at $s=1$ organizes, as we will see, the whole analytic theory: it is precisely the pole at $s=1$ that serves as the key input to the classical proofs of the zero-free region near the line $\Re s=1$ (Chapter 13.5).

**Formalization of the subtopic:** [[math/db/src/zeta/ZetaProcess.v.md|ZetaProcess.v]]

## Complex extension and analytic continuation

### The Complex Extension

*From the volume — [chapter 13.2, this section](<math/Volume/13 Zeta Function and Number Theory/02 Zeta Function as Process.md#the-complex-extension>).*

For complex $s=\sigma+it$ zeta is defined analogously:

$$
\zeta(\sigma+it) \;=\; \sum_{n\ge 1}\frac{1}{n^{\sigma+it}}
                  \;=\; \sum_{n\ge 1}\frac{1}{n^{\sigma}} e^{-it\ln n}.
$$

What is formalized in Rocq is a *complex-structural* layer: a complex number as a pair of rational coordinates (`TComplex`), partial sums at an *integer* exponent (`zeta_complex_at_integer`—with zero imaginary part), norms, the modulus estimate $|\zeta_N(\sigma+it)|\le\zeta_N(\sigma)$, the pole, and the dichotomy “$k=1$ diverges / $k\ge 2$ converges.”[^4]

Complexity adds no new ontology here—it only doubles the bearer: one coordinate for $\Re$, the other for $\Im$. We do not build the *completed* complex zeta at an arbitrary $s$ as an object; what is formalized is the structural layer and the dichotomy of convergence, and the full continuum zeta is honestly marked as a boundary.

### Analytic Continuation

*From the volume — [chapter 13.2, this section](<math/Volume/13 Zeta Function and Number Theory/02 Zeta Function as Process.md#analytic-continuation>).*

The main nontrivial fact of the classical theory: $\zeta$ continues to the whole complex plane except $s=1$ (where the pole is). Classically this is done through the functional equation (Chapter 13.4), an integral representation, or the Mellin transform.

In ToS analytic continuation is read operationally—as a *new process*, *consistent* with the original one in the region of convergence $\Re s>1$. The key is *analytic rigidity*: an analytic function is uniquely determined by its values in a neighborhood, and therefore the continuation is unique.[^5]

**An honest reservation.** The full analytic continuation to the *whole* plane is already work with the continuum (non-integer/complex $s$ as completed objects), and it belongs to the boundary of the part (13.7). In the repository `ComplexZeta.v` formalizes processes for separate regions and the dichotomy of convergence; we do not build the *completed* function on the whole plane as an object—we describe the rule of its consistent continuation and honestly mark the continuum price.

**Formalization of the subtopic:** [[math/db/src/stdlib/TComplex.v.md|TComplex.v]] · [[math/db/src/zeta/ComplexZeta.v.md|ComplexZeta.v]]

## Special values: Bernoulli numbers, ζ(−1), ζ(3)

### Special Values and the Identity $\zeta(-1)=-\tfrac1{12}$

*From the volume — [chapter 13.2, this section](<math/Volume/13 Zeta Function and Number Theory/02 Zeta Function as Process.md#special-values-and-the-identity-zeta-1-tfrac112>).*

#### Even Values and the Bernoulli Numbers

The concrete values of zeta at even points are classical:

$$
\zeta(2)=\frac{\pi^{2}}{6},\quad \zeta(4)=\frac{\pi^{4}}{90},\quad
  \zeta(2k)=(\text{rational})\cdot\pi^{2k}.
$$

These are deep identities (Euler’s Basel problem, 1735, and Euler’s general formula through the Bernoulli numbers). *Honestly:* the closed form $\zeta(2)=\pi^2/6$ is a classical result about a transcendental quantity, and we do not present it as a completed Rocq equality; what is machine-checked is the *process*—the convergence of the partial sums and partial products to this limit (Chapter 13.3). What is *proved* in the repository is the Bernoulli numbers themselves as exact rationals and the exact rational values of the Bernoulli layer.[^6]

#### $\zeta(-1)=-\tfrac1{12}$: A Diagnosis of Two Processes

One of the best-known identities, and one of the most paradoxical for the general public, is

$$
1+2+3+4+… \;\overset{?}{=}\; -\tfrac1{12}.
$$

The left-hand side is a divergent series of positive integers; the right-hand side is a negative fraction. In ToS the paradox is *laid open* as a category confusion of *two different processes*.

- **The process of convergence** ($\Re s>1$): $\zeta_{\mathrm{conv}}(s)=\sum 1/n^{s}$ is a Cauchy process converging to a concrete number.
- **The process of analytic continuation** ($s<0$): $\zeta_{\mathrm{anal}}(s)$ is another process, given by another formula (through the functional equation / the Bernoulli numbers), also converging to a concrete number.

In the region $\Re s>1$ both processes give *one and the same* number (by the uniqueness of continuation, “Analytic Continuation”). The value $\zeta(-1)$ is the value of the *second* process at $s=-1$, computed by an explicit formula:

$$
\zeta_{\mathrm{anal}}(-1) \;=\; -\frac{B_2}{2} \;=\; -\frac{1/6}{2} \;=\; -\frac1{12}.
$$

The *strict* statement, then, is not “the sum $1+2+3+…$ equals $-1/12$” (as a process of convergence it diverges) but: “the analytic continuation of the function $\sum 1/n^{s}$, defined for $\Re s>1$, to the point $s=-1$ gives $-1/12$.” The everyday notation pulls two processes together into one equals sign—and this is the error being diagnosed.

**The physical meaning.**  The value $\zeta(-1)=-1/12$ has real applications: the Casimir effect (a finite force between plates after the regularization of a divergent sum of vacuum modes) and the critical dimension of the bosonic string ($D=26$). The ToS reading: in physically measurable quantities the divergent formal series is replaced by a *regularized* process, and ToS diagnoses this as a *change of rule*, not as the literal sum of a divergent series; the finite quantity is the result of *another*, algorithmically rigid process—analytic continuation. A detailed discussion belongs to physics; here we only record the mathematical basis.[^7]

#### Odd Values: $\zeta(3)$ as a Process

For the odd values no closed forms through $\pi$ are known. The irrationality of $\zeta(3)$ was proved by Apéry (1979); for $\zeta(5),\zeta(7),…$ even this is unknown for most of them—an open field. In ToS $\zeta(3)$ naturally lives as a *process*: two rational procedures of approximation are formalized—the standard partial sums and the first Apéry-accelerated values—with exact computations and comparisons (brackets).[^8]

**Formalization of the subtopic:** [[math/db/src/experimental/AbelRegularization.v.md|AbelRegularization.v]] · [[math/db/src/experimental/BernoulliNumbers.v.md|BernoulliNumbers.v]] · [[math/db/src/experimental/CasimirProcess.v.md|CasimirProcess.v]] · [[math/db/src/foundation/AperyConstantERR.v.md|AperyConstantERR.v]]

## The Euler product

### Why the Formula Holds: The Uniqueness of Factorization

*From the volume — [chapter 13.3, this section](<math/Volume/13 Zeta Function and Number Theory/03 Euler Product and the Link to Primes.md#why-the-formula-holds-the-uniqueness-of-factorization>).*

For each prime $p$ the geometric series gives

$$
\frac{1}{1-p^{-s}} \;=\; 1 + p^{-s} + p^{-2s} + p^{-3s} + …
$$

Let us multiply these series over all primes and expand the brackets. Each term of the product is a choice of one term $p^{-a_p s}$ from each factor, that is, the number

$$
\bigl(\textstyle\prod_p p^{a_p}\bigr)^{-s} \;=\; n^{-s},
  \quad n=\prod_p p^{a_p}.
$$

For *each* $n^{-s}$ to arise *exactly once* in the expansion, each $n$ must correspond to a *unique* tuple of exponents $(a_p)$. This is precisely the fundamental theorem of arithmetic—the *existence and uniqueness* of factorization, which we proved in Chapter 13.1.[^9]

Thus the Euler product is not an accidental identity but a *recoding* of one and the same object:

$$
\prod_p\bigl(1+p^{-s}+p^{-2s}+…\bigr) \;=\; \sum_{n\ge 1} n^{-s},
$$

where the left side is organized *multiplicatively* (by atoms), the right side *additively* (by all numbers), and the bridge between them is the uniqueness of factorization. In the terminology of the part this is the *rule of recoding* a sum into a product.

### The Constructive Side: Partial Products

*From the volume — [chapter 13.3, this section](<math/Volume/13 Zeta Function and Number Theory/03 Euler Product and the Link to Primes.md#the-constructive-side-partial-products>).*

An infinite product is, like the sum in Chapter 13.2, a *process*: a sequence of *partial* products over the primes up to a bound $N$. For an integer exponent $k\ge 2$ it is given directly over $ℚ$:

```coq
Definition euler_factor (p k : nat) : Q := (* p^k / (p^k - 1) *).
Definition euler_partial (k : nat) (primes_up_to_N : list nat) : Q :=
  Qprod (map (fun p => euler_factor p k) primes_up_to_N).
```

Each factor $\texttt{euler\_factor} p k = p^{k}/(p^{k}-1)$ is a concrete rational number greater than $1$; the partial product $\texttt{euler\_partial}$ is the product of these factors over the primes from the sieve. Machine-checked are the positivity, the bounds $>1$ and $\le 2$ for the factors, and also the positivity and *nonvanishing* of each finite partial product; all over $ℚ$, for integer $k\ge 2$, *without axioms*.[^10]

**The honest boundary.**  What is machine-checked is the *constructive side*: the partial products over $ℚ$ for integer $k\ge 2$ and their properties. The *full* infinite identity $\prod_p 1/(1-p^{-s})=\zeta(s)$ for arbitrary $s$ is a classical analytic result; the repository formalizes the process of partial products and the comparison, not a completed transcendental equality. This is the same cut by status as in Chapter 13.2.

### No Zeros for $\Re s>1$

*From the volume — [chapter 13.3, this section](<math/Volume/13 Zeta Function and Number Theory/03 Euler Product and the Link to Primes.md#no-zeros-for-re-s1>).*

The most important qualitative consequence of the Euler product: in the region of convergence zeta *does not vanish*.

> **Idea.** Each factor $1/(1-p^{-s})\ne 0$ (since $|p^{-s}|<1$). A product of nonzero
> factors with rapidly decreasing deviations from one stays nonzero. Hence $\zeta(s)\ne 0$
> for $\Re s>1$.

The repository formalizes the *finite* side of this fact: each *partial* Euler product (over the primes from the sieve, for integer $k\ge 2$) is positive and not equal to zero.[^11] The limiting $\zeta(k)>0$ and the complex nonvanishing are classical consequences; what matters for us is the qualitative final reading:

> *all the “interesting” zeros of zeta lie in the critical strip $0<\Re s<1$.*

The region $\Re s>1$ is free of zeros (the Euler product), the region $\Re s<0$ holds the trivial zeros (the functional equation, Chapter 13.4). What remains is the strip, where the Riemann Hypothesis lives.

**Formalization of the subtopic:** [[math/db/src/numbertheory/PrimeFactorization.v.md|PrimeFactorization.v]] · [[math/db/src/stdlib/EulerProductQ.v.md|EulerProductQ.v]] · [[math/db/src/zeta/EulerExtension.v.md|EulerExtension.v]] · [[math/db/src/zeta/EulerProduct.v.md|EulerProduct.v]]

## The dynamical zeta function

### A Parallel with the Dynamical Zeta Function

*From the volume — [chapter 13.3, this section](<math/Volume/13 Zeta Function and Number Theory/03 Euler Product and the Link to Primes.md#a-parallel-with-the-dynamical-zeta-function>).*

The structure “a product over prime objects” is not unique to arithmetic. In dynamical systems one introduces the *dynamical zeta function*

$$
\zeta_{\mathrm{dyn}}(z) \;=\; \exp\!\Bigl(\sum_{n\ge 1}\frac{N(n)}{n} z^{n}\Bigr),
$$

where $N(n)$ is the number of points of period $n$; its singularities count periodic orbits just as the Riemann zeta function “counts” the primes through the Euler product.[^12] The structural correspondence:

| **Analytic zeta (number theory)** | **Dynamical zeta (dynamics)** |
|---|---|
| prime numbers $p$ | prime periodic orbits |
| $n=p_1^{a_1}\cdots p_k^{a_k}$ | composite orbits (iterations) |
| the counter $\pi(x)$ | the number of points of period $n$ |
| $\zeta(s)=\prod_p 1/(1-p^{-s})$ | $\zeta_{\mathrm{dyn}}(z)$ |
| the Euler product over primes | the product over prime orbits |
| the zeros and the pole of $\zeta$ | the singularities of $\zeta_{\mathrm{dyn}}$ |

This is a deep structural connection: number theory and the theory of dynamics speak one language of zeta functions. In modern mathematical physics it is actively studied (Montgomery’s conjecture, the spectral interpretation of the zeros)—but as an *analogy and a program*, not as a proved identity; its place is in physics.

**Formalization of the subtopic:** [[math/db/src/stdlib/DynamicalZeta.v.md|DynamicalZeta.v]]

## Formalization of the Topic

12 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/zeta-function|formalization database]].

[[math/db/src/experimental/AbelRegularization.v.md|AbelRegularization.v]] · [[math/db/src/experimental/BernoulliNumbers.v.md|BernoulliNumbers.v]] · [[math/db/src/experimental/CasimirProcess.v.md|CasimirProcess.v]] · [[math/db/src/foundation/AperyConstantERR.v.md|AperyConstantERR.v]] · [[math/db/src/numbertheory/PrimeFactorization.v.md|PrimeFactorization.v]] · [[math/db/src/stdlib/DynamicalZeta.v.md|DynamicalZeta.v]] · [[math/db/src/stdlib/EulerProductQ.v.md|EulerProductQ.v]] · [[math/db/src/stdlib/TComplex.v.md|TComplex.v]] · [[math/db/src/zeta/ComplexZeta.v.md|ComplexZeta.v]] · [[math/db/src/zeta/EulerExtension.v.md|EulerExtension.v]] · [[math/db/src/zeta/EulerProduct.v.md|EulerProduct.v]] · [[math/db/src/zeta/ZetaProcess.v.md|ZetaProcess.v]]

<script src="/math/db/assets/math-cards.js?v=4c7eb58b5b" data-mc-boot></script>

---

[^1]: `ZetaProcess.v`: `zeta_term`, `zeta_partial`, `zeta_process`.
[^2]: `zeta_process_cauchy` in `ZetaProcess.v`: $\forall k,\ 2\le k\Rightarrow \texttt{is\_cauchy}(\texttt{zeta\_process} k)$. The explicit telescoping estimate is given by `zeta_term_2_le_shifted_tele` and `zeta_partial_bounded`; the Cauchy formulation inherits `classic` through `MonotoneConvergence`.
[^3]: `zeta_1_not_cauchy` in `ZetaProcess.v`. The standard grouping $1+\tfrac12+(\tfrac13+\tfrac14)+\dots>1+\tfrac12+\tfrac12+\dots$ gives unbounded growth: for every $M$ there is an $N$ with $\sum_{n\le N}1/n>M$. This is an algorithmic statement of divergence.
[^4]: `ComplexZeta.v`: `TComplex`, `zeta_complex_at_integer`, norm estimates, `pole_unbounded`, `zeta_dichotomy`. *Honestly:* the full formula $n^{-s}=e^{-s\ln n}=n^{-\sigma}\bigl(\cos(t\ln n)-i\sin(t\ln n)\bigr)$ for an arbitrary complex $s$ is *not* built in this file (it stands in the header as an intention); its realization requires the exponential and the logarithm and belongs to the continuum boundary of the part (13.7).
[^5]: This principle (the “algorithmic rigidity” of analytic functions) is discussed in detail in the line on analytic functions in Part VII; here we use only its consequence—the uniqueness of the consistent continuation.
[^6]: `src/experimental/BernoulliNumbers.v`: the Bernoulli numbers $B_0=1$, $B_1=-\tfrac12$, $B_2=\tfrac16$, $B_3=0$, $B_4=-\tfrac1{30}$, … as exact rationals. The same file defines the Bernoulli layer $\texttt{zeta\_neg}(k):=-B_{k+1}/(k+1)$ and machine-computes the first values (`zeta_neg_0..3`, including $\texttt{zeta\_neg\_1}=-\tfrac1{12}$). This formalizes the exact *rational* side of the values of the continuation but does *not* prove the analytic continuation itself.
[^7]: In the repository, regularization and the Casimir effect are touched on separately (`src/experimental/CasimirProcess.v`, `AbelRegularization.v`); full-fledged physics lies beyond this chapter.
[^8]: `src/foundation/AperyConstantERR.v`: the standard and Apéry-accelerated partial sums of $\zeta(3)$, exact rational values and comparisons, $\zeta(3)\approx 1.202\dots$; the E/R/R analysis: $\zeta(3)$ is a process, not an Element. The *equality* of the limit values of both procedures and the *irrationality* of $\zeta(3)$ (Apéry, 1979) are a classical mathematical reading, not reformalized here.
[^9]: `prime_factorization_unique` and `fundamental_theorem_of_arithmetic` in the new layer `src/numbertheory/PrimeFactorization.v` (existence ${}+{}$ uniqueness up to permutation, Euclid’s lemma through `Nat.gauss`; 0 axioms, by `Print Assumptions`). It is uniqueness that guarantees the bijection “tuples of exponents $\leftrightarrow$ natural numbers,” without which expanding the product would give each $n$ with the wrong multiplicity.
[^10]: `src/zeta/EulerProduct.v` (its header says “AXIOMS: none,” 0 axioms): `Qprod` (a finite product over $ℚ$), `euler_factor`, `euler_partial`, the properties of the factors (`euler_factor_pos`, `euler_factor_gt_1`, `euler_factor_le_2`), and the nonvanishing of the partial product (`euler_partial_nonzero`). The Cauchy *convergence* of the Euler process for $k\ge 2$ is set up separately in `src/zeta/EulerExtension.v` (`euler_convergent_k2`), but it *inherits* `classic` through `MonotoneConvergence`. The file `src/stdlib/EulerProductQ.v` gives a concrete $ℚ$ layer of the first factors at $k=2$ and a comparison with the rational approximation $\pi^2/6\approx 1645/1000$ (`pi_sq_from_euler`)—this is a finite comparison, *not* a proof of $\zeta(2)=\pi^2/6$.
[^11]: `zero_free_partial` and `euler_partial_nonzero` in `EulerProduct.v`: each finite partial product is positive/nonzero (from the positivity of `euler_factor`); 0 axioms. The limiting $\zeta(k)>0$ and the full *complex* nonvanishing $\zeta(s)\ne 0$ for $\Re s>1$ are classical consequences (a product of nonzero factors under absolute convergence), not set up in the current file as limit/complex theorems.
[^12]: The dynamical zeta function is formalized separately in `src/stdlib/DynamicalZeta.v`; its detailed analysis is in the line on dynamical systems (Part VIII). Here we draw only a *structural analogy* and do not prove an identity between the two zeta functions.
