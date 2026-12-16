---
title: "Chapter 6. Von Mangoldt’s Explicit Formula"
lang: en
translationOf: "math/Том Математика/13 Дзета-функция и теория чисел/06 Явная формула фон Мангольдта.md"
sourceBlob: 63a9b1b16848fba373ffff70b92166661d1cc335
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

Chapter 13.5 gave the zeros of zeta; Chapter 13.1, the primes. This chapter joins them by the explicit formula—the mathematical heart of analytic number theory, which says: *the distribution of primes is linear growth minus the oscillations set by the zeros of zeta*. The bridge is the von Mangoldt function.

**The von Mangoldt function.**  Classically

$$
\Lambda(n) = \begin{cases} \log p, & n=p^{k}\ (p\text{ prime},\ k\ge 1),\\ 0, & \text{otherwise.}\end{cases}
$$

For example, $\Lambda(2)=\log 2$, $\Lambda(4)=\log 2$ (since $4=2^2$), $\Lambda(6)=0$, $\Lambda(9)=\log 3$. This function “concentrates” the primes: it is nonzero exactly on prime powers.

**What is machine-checked.**  The logarithm is not directly available over $ℚ$, so our arithmetic base formalizes a *multiplicative* version—$\Lambda_{\exp}(n)$, equal to $p$ for $n=p^{k}$ and to $1$ otherwise (this is $e^{\Lambda(n)}$, but without recourse to the actual exponential). The main thing is the identity

$$
\prod_{d\mid n}\Lambda_{\exp}(d) = n,
$$

which is exactly the multiplicative (exponentiated) form of the classical $\sum_{d\mid n}\Lambda(d)=\log n$.[^1]

## The Summatory Function $\psi(x)$

The summatory von Mangoldt function is

$$
\psi(x) = \sum_{n\le x}\Lambda(n) = \sum_{p^{k}\le x}\log p.
$$

*The link to the PNT.* The prime number theorem is equivalent to $\psi(x)\sim x$ as $x\to\infty$—the “logarithmic count of primes” is asymptotically equal to $x$. This is the form of the PNT convenient for analysis.

In the repository the rational side of counting primes is machine-checked: the prime counter $\texttt{prime\_count} N=| \text{sieve up to }N |$ and a rational replacement of the Chebyshev sum, $\texttt{chebyshev\_theta} N=\sum_{p\le N}H_p$, where the harmonic number $H_p=1+\tfrac12+\dots+\tfrac1p$ stands in place of $\log p$.[^2] $\psi(x)\sim x$ itself (and with it the PNT) is *not proved* in this volume—we have rational counters and a link to the zeros at our disposal, and we leave the full asymptotics classical.

## The Logarithmic Derivative of Zeta

The link between zeta and $\Lambda$ is given by the logarithmic derivative:

$$
-\frac{\zeta'(s)}{\zeta(s)} = \sum_{n\ge 1}\frac{\Lambda(n)}{n^{s}}\quad(\Re s>1).
$$

This is a Dirichlet series with coefficients $\Lambda(n)$—a direct link between zeta and the von Mangoldt function. It is derived by taking the logarithm of the Euler product (Chapter 13.3):

$$
\log\zeta(s) = -\sum_{p}\log(1-p^{-s}) = \sum_{p}\sum_{m\ge 1}\frac{p^{-ms}}{m},
$$

and differentiating.

In ToS the *rational* side of taking the logarithm of the Euler product is machine-checked: the finite partial sums of the series $\sum_{m\ge 1}\frac{x^{m}}{m}$ (which classically represents $\log\frac{1}{1-x}$) and of the finite double sums $\sum_p\sum_m p^{-mk}/m$ at an integer exponent $k$ (over the primes up to the bound $N$ and over $m$ up to the bound $M$), with nonnegativity and monotonicity.[^3]

## Von Mangoldt’s Explicit Formula

The classical analytic formula reads:

$$
\psi(x) = x - \sum_{\rho}\frac{x^{\rho}}{\rho} - \log(2\pi) - \tfrac12\log\bigl(1-x^{-2}\bigr),
$$

where the sum runs over all nontrivial zeros $\rho$ of zeta (with the symmetrization $\rho\to\bar\rho$). The formula is striking: it says directly

$$
\text{“distribution of primes”} = \text{“linear growth } x\text{”} - \text{“oscillations from the zeros of zeta”}.
$$

The main term $x$ gives $\psi(x)\sim x$ (the PNT); each zero $\rho$ contributes an oscillatory term $-x^{\rho}/\rho$.

In ToS the arithmetic side of the formula is machine-checked—its left-hand side in exponentiated form: $\texttt{psi\_exp} x=\prod_{n\le x}\Lambda_{\exp}(n)$ grows exactly at the prime powers and at each one is multiplied by its own prime (`psi_exp_at_prime_power`, `psi_exp_at_other`), and its value is the least common multiple of the numbers from $1$ to $x$ (`psi_exp_is_lcm`)—the classical $e^{\psi(x)}=\text{lcm}(1,\dots,x)$. The right-hand side—the sum over the zeros—remains a classical reading: the zeros of zeta as objects are a horizon of the formalization (Chapter 13.5), and there is no truncated sum of the contributions of the zeros in the repository.[^4] The operational essence stays the same: we read the explicit formula as a *process* of approximation—a finite sum of the contributions of the zeros up to level $K$, not as a completed summation over all $\rho$.

## The Geometric Interpretation: The Zeros Govern the Deviations

The zeros of zeta “govern” the deviations of the distribution of primes from the average. If the Riemann Hypothesis is true (all zeros on $\Re s=1/2$):

- the oscillatory terms have $|x^{\rho}|=x^{1/2}$;
- their sum is of order $x^{1/2}\log x$ (after symmetrization);
- hence $\psi(x)=x+O\bigl(x^{1/2}\log x\bigr)$—the optimal bound for the error term in the PNT.

If, however, RH fails (there is a zero with $\Re\sigma>1/2$), the corresponding term has $|x^{\rho}|=x^{\sigma}>
x^{1/2}$, and the bound for the error term worsens. In other words,

> **The Riemann Hypothesis ${}={}$ the optimal asymptotics of the prime numbers.**

This is a classical reading (we do not prove it): the link between the position of the zeros and the precision of the PNT. Operationally what matters is that the *mechanism* is transparent—the closer the zeros are to the critical line, the smaller the oscillations; the explicit formula makes “zeros ${}\leftrightarrow{}$ primes” an explicit dependence, not a mystery.

## What Is Proved: An Honest Summary by Tiers

Let us gather the status of the formalization of Part XIII by *tiers of strength* (this is a foretaste of the map of boundaries of 13.7):

- **Proved, 0 axioms** (rational/algebraic/counting cores): the definitions of the partial sums of zeta and the rational telescoping estimates; the finite Euler layer; the log expansion (`LogZeta`); the algebraic trig inequality $2(1+x)^2\ge 0$ over $ℚ$; the rational core of the zero-free region; the crude estimate of the zero count; the prime counters and the Chebyshev sum (`PrimeSumBounds`); the exponentiated von Mangoldt function and the identity $\prod_{d\mid n}\Lambda_{\exp}(d)=n$ for every $n\ge 1$ (`mangoldt_identity`).
- **With `classic` (L3) and the witness `L4_witness`:** the dichotomy of a collection of strip processes (`ZeroStructure.v`, three statements). The Cauchy formulation of zeta and of the Euler process, the rational layer `ExplicitFormula`, and the syntheses of the zero-free region and of phases 1/2 by the compiler stand without axioms: the indices of the stages are written out (Chapters 13.2 and 13.3).
- **A lemma:** the symmetry of the formal predicate of a zero under reflection (`functional_equation_structure`); the analytic equation belongs to the classical reading.
- **A classical reading (not formalized as completed):** the full complex zeta and analytic continuation; the full Euler and logarithmic complex layer; the de la Vallée Poussin region; the actual $N(T)$ and the Riemann–von Mangoldt formula; the full explicit formula; the PNT; the Riemann Hypothesis itself.

The `src/zeta/` corpus is an impressive volume of formalization of analytic number theory (exact counts per the current build accounting); but honesty matters more than volume: we strictly separate the proved core and the classical reading.

## E/R/R Analysis: The $\Lambda$-Selector and the Formula-Link

**Rules (L5).**  The constituting rules are the *selection of prime powers* (the function $\Lambda$ is nonzero only on $p^k$; machine-checked is its exponentiated form with the identity $\prod_{d\mid n}\Lambda_{\exp}(d)=n$) and the *link zeros ${}\leftrightarrow{}$ primes* (the explicit formula: $\psi(x)=x-\sum_\rho x^\rho/\rho$). Taking the logarithm of the Euler product is the rule of transition from the primes to the Dirichlet series with $\Lambda$.

**Roles (L4).**  “$\Lambda$” is a *role-selector* (it isolates the prime-power skeleton of a number); “$\psi(x)$” is a *role-counter* (the logarithmic weight of the primes up to $x$); “the contribution of a zero $x^{\rho}/\rho$” is a *role-oscillation*; “the explicit formula” is a *role-link* between the zeros and the primes.

**Elements (L1${}+{}$P4).**  Concrete data: the values $\Lambda_{\exp}(n)$, the products $\prod_{d\mid n}\Lambda_{\exp}(d)$, the values $\texttt{psi\_exp} x$, the rational $\texttt{chebyshev\_theta} N$. *Not* elements: the completed sum over all zeros, the full analytic $\psi(x)$, the series $-\zeta'/\zeta$ as a complex object.

| **Component** | **What it determines** | **E/R/R category** |
|---|---|---|
| the selection of $p^k$ ($\Lambda_{\exp}$, $\prod_{d\mid n}\Lambda_{\exp}(d)=n$); the link of the explicit formula | the constitution of the link zeros ${}\leftrightarrow{}$ primes | Rule (L5) |
| $\Lambda={}$ selector; $\psi={}$ counter; $x^{\rho}/\rho={}$ oscillation; formula ${}={}$ link | the status of objects in the link | Role (L4) |
| $\Lambda_{\exp}(n)$; `psi_exp`; `chebyshev_theta` | the bearers at each stage | Element (L1${}+{}$P4) |

**What the analysis removes.**  The explicit formula often sounds like a mysterious link: “how do the zeros know about the primes?” ToS reads it as a *rule-link* whose arithmetic core (the selection of prime powers, the identity $\prod_{d\mid n}\Lambda_{\exp}(d)=n$, the step of $\texttt{psi\_exp}$) is machine-checked, while the sum over the zeros and the full analytic form honestly remain a classical reading. The function $\Lambda$, moreover, is not a magical coefficient but a selector of the prime-power skeleton, growing directly out of the factorization of Chapter 13.1.

## What the Chapter Has Prepared

The von Mangoldt function has been read as a *selector* of prime powers (machine-checked is its exponentiated form with the identity $\prod_{d\mid n}\Lambda_{\exp}(d)=n$, a direct bridge to the factorization of 13.1); the explicit formula, as a *rule-link* of the zeros and the primes, whose arithmetic side is formalized, while the sum over the zeros and the full analysis are left classical. The status of the whole part has been gathered by tiers.

Next comes Chapter 13.7: three equivalent forms of the Riemann Hypothesis, their machine-checked equivalence, and the map of boundaries of the part, which finally separates the proved core, the classical reading, the continuum price, and the openness of RH.

---

[^1]: `src/numbertheory/VonMangoldt.v`: the definitions `Lambda_exp`, `mangoldt_prod`, `psi_exp` and a check of the identity by computation for all $n\le 20$ (`mangoldt_identity_upto_20`). `src/numbertheory/MangoldtIdentity.v` (34 `Qed`, 0 axioms by `Print Assumptions`): the specification of the selector—$\Lambda_{\exp}(p^k)=p$ for prime $p$ and $k\ge 1$ (`Lambda_exp_pow`), $\Lambda_{\exp}(n)=1$ for every $n$ that is not a prime power (`Lambda_exp_not_pow`)—and the identity $\prod_{d\mid n}\Lambda_{\exp}(d)=n$ for every $n\ge 1$ (`mangoldt_identity`). The course of the proof: among the divisors of $p\cdot n$ that do not divide $n$, there is exactly one prime power—$p^{a+1}$, where $p^{a}$ is the highest power of the prime $p$ dividing $n$ (`new_prime_power_unique`); therefore multiplying $n$ by $p$ multiplies the product by $p$ (`mangoldt_prod_prime_step`), and what remains is descent by the smallest divisor. This connects the arithmetic base of Chapter 13.1 (divisors, factorization) with the analytic formula below. The classical *additive* $\Lambda$ with $\log p$ is the standard mathematical reading; what is machine-checked is its exponentiated form.
[^2]: `src/zeta/PrimeSumBounds.v` (0 axioms by `Print Assumptions`): $\texttt{prime\_count} N=|\texttt{sieve} N|$ (for example, `prime_count 3`${}=2$, `prime_count 6`${}=3$), $\texttt{prime\_recip} N=\sum_{p\le N}1/p$, and $\texttt{chebyshev\_theta} N=\sum_{p\le N}\texttt{log\_approx}(p)$, where `log_approx` $n$ is the harmonic number $H_n=1+\tfrac12+\dots+\tfrac1n$ (`LogZeta.v`). There is no logarithm in the formalization; the closeness of $H_n$ to $\log n$ ($H_n-\log n\to\gamma\approx 0.577$) is a classical reading. The sum runs over the *primes*, as in $\theta(x)=\sum_{p\le x}\log p$, and *not* over prime *powers*, as in the full $\psi(x)=\sum_{p^k\le x}\log p$; the exponentiated $\psi$ is `psi_exp` (footnote 1). These are rational/integer sums; the asymptotics $\psi(x)\sim x$ (that is, the PNT) is a classical result not proved here.
[^3]: `src/zeta/LogZeta.v` (its header says “AXIOMS: none,” 0 axioms): `log_series_term`, `log_series_partial`, `prime_power_sum`, `log_zeta_approx`—rational partial sums of the series that classically represents $\log(1/(1-x))$, with nonnegativity and monotonicity (there is no actual `log` function in the file). The passage to the *complex* formula $-\zeta'(s)/\zeta(s)=\sum_n\Lambda(n)/n^s$ requires differentiation, the complex logarithm, and the additive $\Lambda$—this is the classical analytic layer, not formalized here.
[^4]: `src/zeta/ExplicitFormula.v` (28 `Qed`; by `Print Assumptions` all 36 declarations are free of assumptions) contains rational preparations, not a sum over the zeros: `explicit_formula_level`$(K,x)$ is $x$ minus the partial sum of the harmonic series $1+\tfrac12+\dots+\tfrac1{K+1}$ (it is also `pole_correction`$(K)$; the step between levels is `explicit_formula_step`); `zero_contribution`$(\beta,x)$ is $|x|^{m}$, where $m$ is the numerator of the fraction $\beta$ (for $\beta=\tfrac12$ this is $|x|$, not $\sqrt{x}$); `explicit_formula_computable` says that the value is a rational number. There are no zeros of zeta and no function $\psi$ in these definitions. The exponentiated $\psi$ and its step are in `VonMangoldt.v` and `MangoldtIdentity.v` (footnote 1); the equality $\texttt{psi\_exp} x=\text{lcm}(1,\dots,x)$ is in `src/numbertheory/PsiExpLcm.v` (19 `Qed`, 0 axioms by `Print Assumptions`): `psi_exp_is_lcm`, the step `lcm_upto_step`, the properties `psi_exp_divisible` and `psi_exp_least`. Quantitative bounds for the exponentiated Chebyshev function `psi_exp` are proved without axioms in `src/numbertheory/ChebyshevPsiBounds.v` (75 `Qed`): Legendre’s formula `legendre_vp_fact`, the divisibility $(2n+1)\binom{2n}{n}\mid \texttt{psi\_exp}(2n+1)$ (`central_binom_scaled_divides_psi_exp`), the exponential lower bound $4^n\le \texttt{psi\_exp}(2n+1)$ (`psi_exp_lower_4_pow`), the upper bound of the primorial `primorial_le_4_pow` ($\prod_{p\le x}p\le 4^x$), and the upper bound `psi_exp_le_x_pow_pi` ($\texttt{psi\_exp}(x)\le x^{\pi(x)}$). The full classical explicit formula $\psi(x)=x-\sum_\rho x^\rho/\rho-\dots$ is an analytic reading.

---

Part: [[13 Zeta Function and Number Theory|Part XIII. The Zeta Function and Number Theory]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/13 Zeta Function and Number Theory/05 Zeta Zeros and the Zero Free Region|Chapter 5. The Zeros of Zeta and the Zero-Free Region]] · [[math/Volume/13 Zeta Function and Number Theory/07 Riemann Hypothesis Three Forms and Map of Boundaries|Chapter 7. The Riemann Hypothesis: Three Forms and the Map of Boundaries]] →
