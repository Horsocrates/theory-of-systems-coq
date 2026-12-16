---
title: "Chapter 3. The Euler Product and the Link to the Primes"
lang: en
translationOf: "math/Том Математика/13 Дзета-функция и теория чисел/03 Произведение Эйлера и связь с простыми.md"
sourceBlob: 179f6848c99b6302d36b1e3059fe6ac470145781
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

Chapter 13.1 gave the primes as atoms, Chapter 13.2 zeta as a process of partial sums. This chapter links them by one identity—the *Euler product*:

$$
\zeta(s) \;=\; \prod_{p\ \text{prime}} \frac{1}{1-p^{-s}}
           \;=\; \prod_{p}\frac{p^{s}}{p^{s}-1}.
$$

This is the *main* link between zeta and the primes: on the left is a sum over *all* naturals, on the right a product over the *primes*. And the key to the equality is exactly the fact that we machine-proved in Chapter 13.1: *the uniqueness of prime factorization*. Here the elementary base pays off in analysis.

## Why the Formula Holds: The Uniqueness of Factorization

For each prime $p$ the geometric series gives

$$
\frac{1}{1-p^{-s}} \;=\; 1 + p^{-s} + p^{-2s} + p^{-3s} + …
$$

Let us multiply these series over all primes and expand the brackets. Each term of the product is a choice of one term $p^{-a_p s}$ from each factor, that is, the number

$$
\bigl(\textstyle\prod_p p^{a_p}\bigr)^{-s} \;=\; n^{-s},
  \quad n=\prod_p p^{a_p}.
$$

For *each* $n^{-s}$ to arise *exactly once* in the expansion, each $n$ must correspond to a *unique* tuple of exponents $(a_p)$. This is precisely the fundamental theorem of arithmetic—the *existence and uniqueness* of factorization, which we proved in Chapter 13.1.[^1]

Thus the Euler product is not an accidental identity but a *recoding* of one and the same object:

$$
\prod_p\bigl(1+p^{-s}+p^{-2s}+…\bigr) \;=\; \sum_{n\ge 1} n^{-s},
$$

where the left side is organized *multiplicatively* (by atoms), the right side *additively* (by all numbers), and the bridge between them is the uniqueness of factorization. In the terminology of the part this is the *rule of recoding* a sum into a product.

## The Constructive Side: Partial Products

An infinite product is, like the sum in Chapter 13.2, a *process*: a sequence of *partial* products over the primes up to a bound $N$. For an integer exponent $k\ge 2$ it is given directly over $ℚ$:

```coq
Definition euler_factor (p k : nat) : Q :=
  nat_power p k / (nat_power p k - 1).
Definition euler_partial (k bound : nat) : Q :=
  Qprod (map (fun p => euler_factor p k) (sieve bound)).
```

Each factor $\texttt{euler\_factor} p k = p^{k}/(p^{k}-1)$ is a concrete rational number greater than $1$; the partial product $\texttt{euler\_partial}$ is the product of these factors over the primes from the sieve. Machine-checked are the positivity, the bounds $>1$ and $\le 2$ for the factors, and also the positivity and *nonvanishing* of each finite partial product; all over $ℚ$, for integer $k\ge 1$, *without axioms*.[^2]

**The honest boundary.** For integer $k\ge 2$ the bridge between the sum and the product is drawn by machine in both directions, without axioms (footnote 2). The lower side—the partial sum of zeta does not exceed the partial Euler product over the primes up to the same bound—is given by the sieve, already for every integer $k\ge 1$ (`zeta_partial_le_euler_partial`): multiplying the sum by $1-p^{-k}$ strikes out the multiples of $p$, and after all the primes up to the bound a single term remains—the number one; all that is needed here is a prime divisor of every number greater than one. The upper side is given by expanding the product of finite geometric sums into a sum over smooth numbers (`wsum_smooth_eq_prod_geom`); there are no repetitions in the list of smooth numbers (`smooth_numbers_NoDup`), and this rests on Euclid’s lemma, that is, on the uniqueness of factorization. Together with Bernoulli’s inequality for truncated geometric sums, this yields the written-out gap $0\le E_{N+1}(k)-\zeta_N(k)<\tfrac{2}{N+1}$ between the product over the primes up to $N+1$ and the sum $1+\dots+1/(N+1)^k$ (`euler_zeta_gap_explicit`), and from it the equivalence of the Cauchy processes of the sum and the product: the difference of their stages tends to zero (`zeta_euler_cauchy_equiv`). The identity $\prod_p 1/(1-p^{-s})=\zeta(s)$ for non-integer and complex $s$ with $\Re s>1$ is a classical analytic result and a horizon of the formalization. This is the same cut by status as in Chapter 13.2.

## No Zeros for $\Re s>1$

The most important qualitative consequence of the Euler product: in the region of convergence zeta *does not vanish*.

> **Idea.** Each factor $1/(1-p^{-s})\ne 0$ (since $|p^{-s}|<1$). A product of nonzero
> factors with rapidly decreasing deviations from one stays nonzero. Hence $\zeta(s)\ne 0$
> for $\Re s>1$.

The repository formalizes the *finite* side of this fact: each *partial* Euler product (over the primes from the sieve, for integer $k\ge 1$) is positive and not equal to zero.[^3] The limiting $\zeta(k)>0$ and the complex nonvanishing are classical consequences; what matters for us is the qualitative final reading:

> *all the “interesting” zeros of zeta lie in the critical strip $0<\Re s<1$.*

The region $\Re s>1$ is free of zeros (the Euler product), the region $\Re s<0$ holds the trivial zeros (the functional equation, Chapter 13.4). What remains is the strip, where the Riemann Hypothesis lives.

## The Link to the Distribution of Primes

The Euler product is the main link in the classical proof of the prime number theorem (PNT). Taking the logarithm of the product, one obtains the link between zeta and the primes (the logarithmic derivative, Chapter 13.6); the strategy of Hadamard and de la Vallée Poussin is as follows:

1. zeta does not vanish on the line $\Re s=1$ (the main technical statement);
2. the logarithmic derivative of zeta is expressed through the primes;
3. from (1) and (2) the PNT is derived by Tauberian theorems.

**Honestly:** as was stressed in Chapter 13.1, the PNT is *not proved* in this volume. Steps (1) and (2) have operational analogues in `src/zeta/` (the zero-free region, the logarithmic derivative—Chapters 13.5 and 13.6); step (3) and the full asymptotics remain a classical reading. The Euler product here is a *conceptual bridge*: it shows *why* the analysis of zeta speaks about the primes at all.

## A Parallel with the Dynamical Zeta Function

The structure “a product over prime objects” is not unique to arithmetic. In dynamical systems one introduces the *dynamical zeta function*

$$
\zeta_{\mathrm{dyn}}(z) \;=\; \exp\!\Bigl(\sum_{n\ge 1}\frac{N(n)}{n} z^{n}\Bigr),
$$

where $N(n)$ is the number of points of period $n$; its singularities count periodic orbits just as the Riemann zeta function “counts” the primes through the Euler product.[^4] The structural correspondence:

| **Analytic zeta (number theory)** | **Dynamical zeta (dynamics)** |
|---|---|
| prime numbers $p$ | prime periodic orbits |
| $n=p_1^{a_1}\cdots p_k^{a_k}$ | composite orbits (iterations) |
| the counter $\pi(x)$ | the number of points of period $n$ |
| $\zeta(s)=\prod_p 1/(1-p^{-s})$ | $\zeta_{\mathrm{dyn}}(z)$ |
| the Euler product over primes | the product over prime orbits |
| the zeros and the pole of $\zeta$ | the singularities of $\zeta_{\mathrm{dyn}}$ |

This is a deep structural connection: number theory and the theory of dynamics speak one language of zeta functions. In modern mathematical physics it is actively studied (Montgomery’s conjecture, the spectral interpretation of the zeros)—but as an *analogy and a program*, not as a proved identity; its place is in physics.

## E/R/R Analysis: The Product as a Rule of Recoding

**Rules (L5).**  The constituting rule is *recoding*: the passage from the additive organization (a sum over all $n$) to the multiplicative one (a product over the primes). This rule is *well-formed precisely because* another rule is at work—the uniqueness of factorization (Chapter 13.1). Additionally: the rule of the positivity of the factors (whence $\zeta(k)>0$).

**Roles (L4).**  “The Euler product” is a *role-process* (a sequence of partial products over the primes), the double of the sum-process of Chapter 13.2. “The factor $1/(1-p^{-s})$” is the *role-contribution* of a single atom $p$. “Freedom from zeros for $\Re s>1$” is a *role-consequence* of the positivity of the contributions.

**Elements (L1${}+{}$P4).**  At each stage, finite data: concrete $\texttt{euler\_factor} p k\inℚ$, partial products over the primes from a finite sieve. *Not* elements: the completed infinite product as an object, the identity for arbitrary $s$ as a ready equality.

| **Component** | **What it determines** | **E/R/R category** |
|---|---|---|
| the recoding sum ${}\leftrightarrow{}$ product (through the uniqueness of factorization) | the constitution of the link between zeta and the primes | Rule (L5) |
| “the Euler product” ${}={}$ process; factor ${}={}$ the contribution of an atom; freedom from zeros ${}={}$ consequence | the status of objects within the recoding | Role (L4) |
| concrete $\texttt{euler\_factor} p k$; partial products over the sieve | the bearers at each stage | Element (L1${}+{}$P4) |

**What the analysis removes.**  The Euler product is often presented as a “magical” identity. ToS shows its *mechanism*: it is a recoding whose legitimacy rests on the uniqueness of factorization—that is, on the well-formedness of the role “atom” from Chapter 13.1. The link between zeta and the primes ceases to be a mystery and becomes a consequence of the multiplicative arrangement of $ℕ$.

## What the Chapter Has Prepared

The Euler product has been read as a *rule of recoding* a sum into a product, legitimate by virtue of the uniqueness of factorization (Chapter 13.1); for integer $k\ge 2$, machine-checked over $ℚ$ without axioms are the partial products and their positivity, the two-sided estimate of the gap between the product and the sum, and the equivalence of the two Cauchy processes (`zeta_euler_cauchy_equiv`; footnote 2); the limiting $\zeta(k)>0$ is a classical consequence (footnote 3); and the identity for non-integer and complex $s$ is honestly left classical. Hence the region $\Re s>1$ is free of zeros, and all the interesting zeros are in the critical strip.

Next:

- Chapter 13.4—the functional equation $s\leftrightarrow 1-s$, the trivial zeros, and the critical line;
- Chapter 13.5—the nontrivial zeros, the zero-free region, the zero count $N(T)$;
- Chapter 13.6—the logarithmic derivative and von Mangoldt’s explicit formula (where taking the logarithm of the Euler product of this chapter is exactly what gives the link between the zeros and the primes);
- Chapter 13.7—three forms of the Riemann Hypothesis and the map of boundaries of the part.

---

[^1]: `prime_factorization_unique` and `fundamental_theorem_of_arithmetic` in the new layer `src/numbertheory/PrimeFactorization.v` (existence ${}+{}$ uniqueness up to permutation, Euclid’s lemma through `Nat.gauss`; 0 axioms, by `Print Assumptions`). It is uniqueness that guarantees the bijection “tuples of exponents $\leftrightarrow$ natural numbers,” without which expanding the product would give each $n$ with the wrong multiplicity.
[^2]: `src/zeta/EulerProduct.v` (its header says “AXIOMS: none,” 0 axioms): `Qprod` (a finite product over $ℚ$), `euler_factor`, `euler_partial`, the properties of the factors for $k\ge 1$ (`euler_factor_pos`, `euler_factor_gt_1`, `euler_factor_le_2`), and the nonvanishing of the partial product for $k\ge 1$ (`euler_partial_nonzero`). The Cauchy *convergence* of the shifted Euler process `euler_process_at` (stage $N+2$) for $k\ge 2$ is set up in `src/zeta/EulerExtension.v` (`euler_convergent_k2`) and by the compiler stands without axioms: the index of the stage is written out—`euler_modulus` $\varepsilon$ is twice the denominator of $\varepsilon$ (`euler_process_cauchy_explicit`). The file `src/stdlib/EulerProductQ.v` gives a concrete $ℚ$ layer of the first factors at $k=2$ and a comparison with the rational approximation $\pi^2/6\approx 1645/1000$ (`pi_sq_from_euler`)—this is a finite comparison, *not* a proof of $\zeta(2)=\pi^2/6$. The lower estimate “sum—product” is in `src/zeta/EulerSumProduct.v` (34 `Qed`, 0 axioms by `Print Assumptions`): `zeta_partial_le_euler_partial` (for $k\ge 1$ the partial sum with the terms $1,\dots,1/(N+1)^k$ does not exceed `euler_partial` with the bound $N+1$), the sieve step `sieve_step_ineq`, the result of the sieve `sum_times_defect_le_1`, the link of the defects $1-p^{-k}$ with the Euler factors `defect_euler`; a checked example: $1+\tfrac14+\tfrac19=\tfrac{49}{36}\le\tfrac32$ (`euler_bridge_instance`). The reverse estimate and the equality of the Cauchy limits for all integer $k\ge 2$ are proved in `src/zeta/EulerProductConvergence.v` (34 `Qed`, 0 axioms by `Print Assumptions`): the absence of repetitions in the list of smooth numbers `smooth_numbers_NoDup` (through `euclid_lemma`), the expansion of a finite product of geometric sums `wsum_smooth_eq_prod_geom`, the two-sided estimate of the gap $0\le E_{N+1}(k)-\zeta_N(k)<\tfrac{2}{N+1}$ (`euler_zeta_gap_explicit`), the convergence of the unshifted process `euler_unshifted_cauchy`, and the Cauchy equivalence `zeta_euler_cauchy_equiv` (and for the shifted process, `zeta_euler_at_cauchy_equiv`).
[^3]: `zero_free_partial` and `euler_partial_nonzero` in `EulerProduct.v`: each finite partial product is positive/nonzero (from the positivity of `euler_factor`); 0 axioms. The limiting $\zeta(k)>0$ and the full *complex* nonvanishing $\zeta(s)\ne 0$ for $\Re s>1$ are classical consequences (a product of nonzero factors under absolute convergence), not set up in the current file as limit/complex theorems.
[^4]: `src/stdlib/DynamicalZeta.v` (11 `Qed`, 0 axioms) formalizes a finite layer for $2\times 2$ matrices: the determinant $1-\operatorname{tr}(M)\,z+\det(M)\,z^2$ (`zeta_det_2x2`), its reciprocal (`zeta_eval`), and the partial sums of traces $\sum_{n\le K}\operatorname{tr}(M^n)\,z^n$ (`zeta_partial` of this file), with values for two matrices. There are no formulas with the exponential, no link of the sum of traces with the determinant, and no product over prime orbits in the file. Here we draw only a *structural analogy* and do not prove an identity between the two zeta functions.

---

Part: [[13 Zeta Function and Number Theory|Part XIII. The Zeta Function and Number Theory]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/13 Zeta Function and Number Theory/02 Zeta Function as Process|Chapter 2. The Zeta Function as a Process]] · [[math/Volume/13 Zeta Function and Number Theory/04 Functional Equation|Chapter 4. The Functional Equation]] →
