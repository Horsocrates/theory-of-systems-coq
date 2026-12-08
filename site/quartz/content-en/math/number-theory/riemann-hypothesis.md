---
title: "Zeta Zeros and the Riemann Hypothesis"
description: "Number Theory › Zeta Zeros and the Riemann Hypothesis: The functional equation and the critical line; The trivial zeros; The zero-free region; The zero-counting function N(T); The von Mangoldt explicit formula; The Riemann hypothesis: three forms."
translationOf: "math/number-theory/riemann-hypothesis.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=ff19423258" data-mc-css>

A topic of the branch [[math/number-theory/index|Number Theory]]: 6 subtopics. The text is assembled from sections of chapters 13.4, 13.5, 13.6 and 13.7 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#the-functional-equation-and-the-critical-line" data-router-ignore data-no-popover="true">The functional equation and the critical line</a><a href="#the-trivial-zeros" data-router-ignore data-no-popover="true">The trivial zeros</a><a href="#the-zero-free-region" data-router-ignore data-no-popover="true">The zero-free region</a><a href="#the-zero-counting-function-nt" data-router-ignore data-no-popover="true">The zero-counting function N(T)</a><a href="#the-von-mangoldt-explicit-formula" data-router-ignore data-no-popover="true">The von Mangoldt explicit formula</a><a href="#the-riemann-hypothesis-three-forms" data-router-ignore data-no-popover="true">The Riemann hypothesis: three forms</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## The functional equation and the critical line

### The Reflection $s\mapsto 1-s$ and the Critical Line

*From the volume — [chapter 13.4, this section](<math/Volume/13 Zeta Function and Number Theory/04 Functional Equation.md#the-reflection-smapsto-1-s-and-the-critical-line>).*

What is *proved* in the repository is the geometry of the reflection itself. The transformation

$$
\text{reflect}\colon s \longmapsto 1-s
$$

is the reflection of the complex plane in the line $\Re s=1/2$. Its basic properties are machine-checked: it is involutive (applying it twice returns the original point), it acts on the coordinates as $\Re(\text{reflect} s)=1-\Re s$, $\Im(\text{reflect} s)=-\Im s$, and—the key point—*the fixed points of the reflection are exactly the line $\Re s=1/2$*.[^1]

> **The critical line.** $\Re s=1/2$ is the line of fixed points of the reflection $s\mapsto 1-s$.

Here the separation of levels is visible: the *reflection* is checkable geometry (the rational condition $\Re s=1/2$, simple and machine-confirmed); the *functional equation* is a rule linking the values of zeta across this reflection. The first is a role-axis (see 13.4.7); the second is the classical reading.

### The Structure of the Quadruple of Zeros

*From the volume — [chapter 13.4, this section](<math/Volume/13 Zeta Function and Number Theory/04 Functional Equation.md#the-structure-of-the-quadruple-of-zeros>).*

From the functional equation together with complex conjugation one obtains: if $\rho=\sigma+i\gamma$ is a nontrivial zero, then so are

$$
\bar\rho=\sigma-i\gamma,\quad 1-\rho=(1-\sigma)-i\gamma,\quad 1-\bar\rho=(1-\sigma)+i\gamma.
$$

This *quadruple* forms a rectangle in the complex plane, symmetric about the line $\Re s=1/2$ and about the real axis. For $\sigma=1/2$ (the scenario of the Riemann Hypothesis) the rectangle degenerates into a segment on the critical line—$\rho$ and $1-\rho$ merge (up to conjugation).[^2]

In the ToS reading the quadruple is the *orbit* of a zero under the symmetry group “reflection ${}+{}$ conjugation.” The critical line is the set of points where the orbit is minimal (a segment instead of a rectangle). The Riemann Hypothesis says: *all* nontrivial zeros lie where the orbit is degenerate.

### The Geometric Meaning

*From the volume — [chapter 13.4, this section](<math/Volume/13 Zeta Function and Number Theory/04 Functional Equation.md#the-geometric-meaning>).*

The functional equation is a model of a deep mathematical symmetry that replaces a variable by its “complement” ($s\leftrightarrow 1-s$) and thereby links distant regions. Analogies in other fields are numerous: Poincaré duality in topology (the link between $H_k$ and $H_{n-k}$), Serre duality in algebraic geometry, CPT symmetry and mirror symmetry in physics. Everywhere the symmetry replaces a quantity by its complement and thereby extracts deep structural information.

In the case of zeta the symmetry $s\leftrightarrow 1-s$ links the convergent regime ($\Re s>1$, the Euler product) with the regime beyond the region of convergence ($\Re s<0$, the trivial zeros) through the critical strip. These analogies are cultural context, not formal statements; we give them to show *what kind* of object the functional equation is, and why it is taken as the structural axis of the theory.

**Formalization of the subtopic:** [[math/db/src/ProcessContinuumHypothesis.v.md|ProcessContinuumHypothesis.v]] · [[math/db/src/stdlib/TComplex.v.md|TComplex.v]] · [[math/db/src/ToS_Axioms.v.md|ToS_Axioms.v]] · [[math/db/src/zeta/FunctionalEquation.v.md|FunctionalEquation.v]] · [[math/db/src/zeta/ZeroStructure.v.md|ZeroStructure.v]] · [[math/db/src/zeta/ZetaZeros.v.md|ZetaZeros.v]]

## The trivial zeros

*From the volume — [chapter 13.4, this section](<math/Volume/13 Zeta Function and Number Theory/04 Functional Equation.md#the-trivial-zeros>).*

From the functional equation there classically follow the *trivial* zeros of zeta at the negative even integers:

$$
\zeta(-2)=\zeta(-4)=\zeta(-6)=…=0.
$$

The reason is simple: on the right-hand side of the equation the factor $\sin(\pi s/2)$ vanishes at $s=-2,-4,-6,…$ These zeros are called *trivial* because they follow *immediately* from the equation.

*Honestly:* the trivial zeros here are a *classical landmark*, not a separate machine-checked object: they belong to the same *classical reading* as the equation itself (we do not derive them from more primary facts but read them off the equation). What matters is the qualitative distribution of the zeros that takes shape from here:

- $\Re s>1$: no zeros (the Euler product, Chapter 13.3; the finite side is machine-checked);
- $\Re s<0$: only the trivial zeros (the functional equation, the classical reading);
- the strip $0<\Re s<1$: all the *nontrivial* zeros, symmetric about $\Re s=1/2$.

## The zero-free region

### The Zero-Free Region

*From the volume — [chapter 13.5, this section](<math/Volume/13 Zeta Function and Number Theory/05 Zeta Zeros and the Zero Free Region.md#the-zero-free-region>).*

A *zero-free region* is a region guaranteed to contain no zeros. The classical region of de la Vallée Poussin (1899):

$$
\Re s \;>\; 1 - \frac{c}{\log|\Im s|}
$$

for some $c>0$: the zeros recede from the line $\Re s=1$ at the rate $O(1/\log|t|)$.

What is *machine-checked* is the *rational* core of the mechanism “the pole repels the zeros from $\Re s=1$”: the Mertens combination and the lower estimate through the pole, with explicit rational bounds.[^3]

### The Trigonometric Inequality: The Algebraic Core

*From the volume — [chapter 13.5, this section](<math/Volume/13 Zeta Function and Number Theory/05 Zeta Zeros and the Zero Free Region.md#the-trigonometric-inequality-the-algebraic-core>).*

The main tool in the proof of the classical zero-free region is the inequality

$$
3 + 4\cos\theta + \cos 2\theta \;\ge\; 0\quad\text{for all }\theta.
$$

It is proved *algebraically*, without any analysis: substituting $\cos 2\theta=2\cos^2\theta-1$,

$$
3 + 4\cos\theta + 2\cos^2\theta - 1 \;=\; 2 + 4\cos\theta + 2\cos^2\theta \;=\; 2(1+\cos\theta)^2 \;\ge\; 0.
$$

In ToS this is precisely the machine-checked core—and in the most honest form: the inequality is proved as an *algebraic identity over $ℚ$* for *any* rational $x$ playing the role of a “cosine proxy,” not as a statement about the real $\cos\theta$.[^4]

**How this locks out the zeros.**  For $s=\sigma+it$ the inequality (through the Dirichlet series for the logarithm of zeta) implies

$$
3\log|\zeta(\sigma)| + 4\log|\zeta(\sigma+it)| + \log|\zeta(\sigma+2it)| \;\ge\; 0.
$$

Were $\zeta(\sigma+it)=0$, the middle term would go off to $-\infty$; but the first term $3\log|\zeta(\sigma)|$, as $\sigma\to 1$, grows because of the pole more slowly than the middle term falls—and in a suitable region this gives a contradiction. This *assembly* (the combination of the inequality, the pole, and the estimates) is formalized at the rational level in the synthesis.[^5]

### Properties of the Region and Progress toward the Riemann Hypothesis

*From the volume — [chapter 13.5, this section](<math/Volume/13 Zeta Function and Number Theory/05 Zeta Zeros and the Zero Free Region.md#properties-of-the-region-and-progress-toward-the-riemann-hypothesis>).*

The zero-free region is a ladder toward the Riemann Hypothesis:

- the classical region (de la Vallée Poussin): $\Re s>1-c/\log|t|$—proved classically;
- the Korobov–Vinogradov region (1958): wider than the classical one—proved classically;
- the hypothetical region under RH: $\Re s>1/2$—equivalent to the Riemann Hypothesis.

Progress in widening the zero-free region is progress in the direction of RH; this is an active field. In ToS the rational core is machine-checked (the trig inequality, the pole estimate, the counting process), while the regions themselves in their full complex form are a classical reading on top of this core. In addition, a *process framework* is set up for the zeros of the truncated $\zeta_N$: perturbations, a crude counter, the geometry of the reflection, and the fixed critical line; the formulation about *migration* toward $\Re s=1/2$ is a mathematical/process reading, not a theorem about all the zeros of $\zeta_N$.[^6]

**Formalization of the subtopic:** [[math/db/src/zeta/PartialSumZeros.v.md|PartialSumZeros.v]] · [[math/db/src/zeta/RH_Phase1_Synthesis.v.md|RH_Phase1_Synthesis.v]] · [[math/db/src/zeta/TrigInequality.v.md|TrigInequality.v]] · [[math/db/src/zeta/ZeroFreeRegion.v.md|ZeroFreeRegion.v]]

## The zero-counting function N(T)

*From the volume — [chapter 13.5, this section](<math/Volume/13 Zeta Function and Number Theory/05 Zeta Zeros and the Zero Free Region.md#the-zero-counting-function-nt>).*

How many zeros lie in a horizontal strip of height $T$? The classical Riemann–von Mangoldt formula:

$$
N(T) \;=\; \frac{T}{2\pi}\log\frac{T}{2\pi e} + O(\log T),
$$

that is, the number of zeros grows roughly like $(T\log T)/(2\pi)$.

In ToS the counting of zeros is a *role-counter*: for each finite $T$ it is a concrete rational bound, not a property of a completed “set of all zeros.” Machine-checked is a *crude* rational control estimate $K\cdot(T+1)$—nonnegative, positive at a nonzero level, and monotone.[^7] This allows one to work with the zeros *algorithmically*: even if “the set of all zeros” is not a completed object, the control estimate gives a concrete number for each $T$.

**Formalization of the subtopic:** [[math/db/src/zeta/ZeroCountingProcess.v.md|ZeroCountingProcess.v]]

## The von Mangoldt explicit formula

### The Summatory Function $\psi(x)$

*From the volume — [chapter 13.6, this section](<math/Volume/13 Zeta Function and Number Theory/06 Von Mangoldt Explicit Formula.md#the-summatory-function-psix>).*

The summatory von Mangoldt function is

$$
\psi(x) = \sum_{n\le x}\Lambda(n) = \sum_{p^{k}\le x}\log p.
$$

*The link to the PNT.* The prime number theorem is equivalent to $\psi(x)\sim x$ as $x\to\infty$—the “logarithmic count of primes” is asymptotically equal to $x$. This is the form of the PNT convenient for analysis.

In the repository the rational side of counting primes is machine-checked: the prime counter $\texttt{prime\_count} N=| \text{sieve up to }N |$ and the Chebyshev sum $\texttt{chebyshev\_theta} N=
\sum_{p\le N}\log_{\text{approx}}(p)$.[^8]
$\psi(x)\sim x$ itself (and with it the PNT) is *not proved* in this volume—we have rational counters and a link to the zeros at our disposal, and we leave the full asymptotics classical.

### The Logarithmic Derivative of Zeta

*From the volume — [chapter 13.6, this section](<math/Volume/13 Zeta Function and Number Theory/06 Von Mangoldt Explicit Formula.md#the-logarithmic-derivative-of-zeta>).*

The link between zeta and $\Lambda$ is given by the logarithmic derivative:

$$
-\frac{\zeta'(s)}{\zeta(s)} = \sum_{n\ge 1}\frac{\Lambda(n)}{n^{s}}\quad(\Re s>1).
$$

This is a Dirichlet series with coefficients $\Lambda(n)$—a direct link between zeta and the von Mangoldt function. It is derived by taking the logarithm of the Euler product (Chapter 13.3):

$$
\log\zeta(s) = -\sum_{p}\log(1-p^{-s}) = \sum_{p}\sum_{m\ge 1}\frac{p^{-ms}}{m},
$$

and differentiating.

In ToS the *rational* side of taking the logarithm of the Euler product is machine-checked: the finite partial sums of the series $\sum_{m\ge 1}\frac{x^{m}}{m}$ (which classically represents $\log\frac{1}{1-x}$) and of the sums $\sum_p\sum_m p^{-ms}/m$, with positivity and monotonicity.[^9]

### Von Mangoldt’s Explicit Formula

*From the volume — [chapter 13.6, this section](<math/Volume/13 Zeta Function and Number Theory/06 Von Mangoldt Explicit Formula.md#von-mangoldts-explicit-formula>).*

The classical analytic formula reads:

$$
\psi(x) = x - \sum_{\rho}\frac{x^{\rho}}{\rho} - \log(2\pi) - \tfrac12\log\bigl(1-x^{-2}\bigr),
$$

where the sum runs over all nontrivial zeros $\rho$ of zeta (with the symmetrization $\rho\to\bar\rho$). The formula is striking: it says directly

$$
\text{“distribution of primes”} = \text{“linear growth } x\text{”} - \text{“oscillations from the zeros of zeta”}.
$$

The main term $x$ gives $\psi(x)\sim x$ (the PNT); each zero $\rho$ contributes an oscillatory term $-x^{\rho}/\rho$.

In ToS a *truncated, computable* form of the explicit formula is formalized: at each level $K$ the sum of the contributions of the zeros is finite, rational, and computable.[^10] This is the operational essence: we read the explicit formula as a *process* of approximation—a finite sum of the contributions of the zeros up to level $K$, not as a completed summation over all $\rho$.

### The Geometric Interpretation: The Zeros Govern the Deviations

*From the volume — [chapter 13.6, this section](<math/Volume/13 Zeta Function and Number Theory/06 Von Mangoldt Explicit Formula.md#the-geometric-interpretation-the-zeros-govern-the-deviations>).*

The zeros of zeta “govern” the deviations of the distribution of primes from the average. If the Riemann Hypothesis is true (all zeros on $\Re s=1/2$):

- the oscillatory terms have $|x^{\rho}|=x^{1/2}$;
- their sum is of order $x^{1/2}\log x$ (after symmetrization);
- hence $\psi(x)=x+O\bigl(x^{1/2}\log x\bigr)$—the optimal bound for the error term in the PNT.

If, however, RH fails (there is a zero with $\Re\sigma>1/2$), the corresponding term has $|x^{\rho}|=x^{\sigma}>
x^{1/2}$, and the bound for the error term worsens. In other words,

> **The Riemann Hypothesis ${}={}$ the optimal asymptotics of the prime numbers.**

This is a classical reading (we do not prove it): the link between the position of the zeros and the precision of the PNT. Operationally what matters is that the *mechanism* is transparent—the closer the zeros are to the critical line, the smaller the oscillations; the explicit formula makes “zeros ${}\leftrightarrow{}$ primes” an explicit dependence, not a mystery.

**Formalization of the subtopic:** [[math/db/src/numbertheory/VonMangoldt.v.md|VonMangoldt.v]] · [[math/db/src/ToS_Axioms.v.md|ToS_Axioms.v]] · [[math/db/src/zeta/ExplicitFormula.v.md|ExplicitFormula.v]] · [[math/db/src/zeta/FunctionalEquation.v.md|FunctionalEquation.v]] · [[math/db/src/zeta/LogZeta.v.md|LogZeta.v]] · [[math/db/src/zeta/PrimeSumBounds.v.md|PrimeSumBounds.v]] · [[math/db/src/zeta/ZeroStructure.v.md|ZeroStructure.v]]

## The Riemann hypothesis: three forms

### The Riemann Hypothesis: A Preliminary Formulation

*From the volume — [chapter 13.4, this section](<math/Volume/13 Zeta Function and Number Theory/04 Functional Equation.md#the-riemann-hypothesis-a-preliminary-formulation>).*

A natural question arises: where exactly in the strip do the nontrivial zeros lie?

> **The Riemann Hypothesis (1859).** All nontrivial zeros of zeta lie on the critical line
> $\Re s=1/2$.

This is a statement of *symmetry*: if $\rho=\tfrac12+i\gamma$ is a zero, then by the functional equation and complex conjugation $1-\rho$ and $\bar\rho$ are zeros too; on the critical line this quadruple degenerates (see 13.4.5). In our layer the Riemann Hypothesis is formalized in *three equivalent forms*, and the equivalence is machine-checked—this is a self-standing result that makes no claim to prove the hypothesis itself.[^11] The full analysis of the three forms and their role is in Chapter 13.7; here what matters is only the *setting* and its symmetric nature.

### The Three Forms of the Hypothesis and Their Equivalence

*From the volume — [chapter 13.7, this section](<math/Volume/13 Zeta Function and Number Theory/07 Riemann Hypothesis Three Forms and Map of Boundaries.md#the-three-forms-of-the-hypothesis-and-their-equivalence>).*

In our foundation a zero of zeta is not a point of a completed plane but a *process* (a Cauchy process $\rho:ℕ\toℂ$ over $ℚ$, in the spirit of “$ℝ={}$ process” of Part III). Over this representation the Riemann Hypothesis is written in three ways.

- **The zero form.** Every nontrivial zero lies on the critical line: 
$$
\texttt{RH\_zeros}:\quad \forall\rho,\ \text{nontrivial}(\rho)\Rightarrow \text{on\_line}(\rho).
$$

- **The process form.** The real part of every nontrivial zero converges to $1/2$: 
$$
\texttt{RH\_process}:\quad \forall\rho,\ \forall\varepsilon>0,\ \exists N,\ \forall n\ge N:\ |\Re\rho_n - \tfrac12| < \varepsilon.
$$

- **The fixed-point form.** The real part converges to its own reflection $1-\Re\rho$: 
$$
\texttt{RH\_fixed}:\quad \forall\rho,\ \forall\varepsilon>0,\ \exists N,\ \forall n\ge N:\ |\Re\rho_n - (1-\Re\rho_n)| < \varepsilon.
$$

These three forms are *machine-equivalent*. The zero form and the process form coincide by definition; the passage to the fixed-point form is a simple rescaling: $\Re - (1-\Re) = 2(\Re - \tfrac12)$, so that $| \cdot |<\varepsilon$ in one form is equivalent to $| \cdot |<\varepsilon$ in the other up to a factor of $2$.[^12]

$$
\boxed{\ \texttt{RH\_all\_equivalent}:\quad
  \texttt{RH\_zeros}\ \Longleftrightarrow\ \texttt{RH\_process}
  \ \wedge\ (\texttt{RH\_process}\Longleftrightarrow\texttt{RH\_fixed}).\ }
$$

Let us stress: what is machine-proved is the *equivalence of the formulations*, not the hypothesis itself. But this too has content—three different languages (the geometry of zeros, the convergence of a process, the fixed point of a symmetry) turn out to be one statement, and this is *proved without a single axiom*.

### RH as a Fixed Point: The Recurring Primitive of the Volume

*From the volume — [chapter 13.7, this section](<math/Volume/13 Zeta Function and Number Theory/07 Riemann Hypothesis Three Forms and Map of Boundaries.md#rh-as-a-fixed-point-the-recurring-primitive-of-the-volume>).*

The third form is no accident. The critical line $\Re s = 1/2$ is exactly the *fixed point* of the reflection $\sigma\mapsto 1-\sigma$:

$$
\sigma = 1-\sigma \iff \sigma = \tfrac12,
$$

and this is machine-checked (`re_fixed_point_half`). The complex reflection $s\mapsto 1-\bar s$ of the functional equation fixes exactly the line $\Re s = 1/2$ (`reflect_fixed_iff`). Hence RH is the statement “*all zeros lie on the fixed set of the constituting symmetry*,” and the form `RH_fixed` says literally: each zero is a fixed point of the reflection of the real part.

**The fixed-point primitive across the whole volume.**  The fixed point is one of the recurring structural primitives of the whole Theory of Systems. It has already been at work: the *Banach contraction* (`is_contraction`, `iterate_is_cauchy` in `FixedPoint.v`)—the engine of the convergence of reasoning and of iterations; *L5 resolution* (`l5_resolve_gen`)—the constituting “fixed choice” that removes indeterminacy; the *Cauchy completion* (Part III)—a point as a process whose tail is “fixed” up to $\varepsilon$; the *fixed field* of a Galois subgroup (Part XI). RH takes its place in this row: the critical line is the fixed set of the reflection.

**An honest reservation (and why RH is hard).**  But here the primitive behaves differently, and this is *proved*. In the cases of Banach and L5 the fixed point is an *attractor*: iteration converges to it because the map is a *contraction*. The reflection $s\mapsto 1-\bar s$, by contrast, is an *isometry*: it preserves distance (`reflect_isometry`), and therefore is *not* a contraction (`reflect_not_contraction_euclidean`); moreover, *no* metric in which the reflection is an isometry makes it contracting (`reflect_not_contractive_isometric`).[^13] The conclusion is honest and deep: the symmetry *fixes* the critical line as a fixed *set* but gives *no dynamics* that draws the zeros onto it. The very fixed-point device that solves other problems of the volume *provably does not work* here—and this is one of the reasons why RH resists.[^14]

### The Map of Boundaries of Part XIII

*From the volume — [chapter 13.7, this section](<math/Volume/13 Zeta Function and Number Theory/07 Riemann Hypothesis Three Forms and Map of Boundaries.md#the-map-of-boundaries-of-part-xiii>).*

Let us gather the status of the whole part by *tiers of strength*—this is the final honest summary for which §13.6.6 and every chapter have prepared.

- **Proved, 0 axioms** (at the level of separate rational, algebraic, and constructive lemmas). *Elementary number theory* (the layer `src/numbertheory/`, 9 files, 138 `Qed`, built and checked locally—to be synchronized with the main branch upon publication): the uniqueness of factorization, the infinitude of primes ($N!+1$), the functions $\varphi/\tau/\sigma/\mu$, the commutativity of Dirichlet convolution, Fermat’s little theorem, Euler’s theorem, the Chinese remainder theorem, the multiplicativity of $\varphi$. *The formulation of RH:* the equivalence of the three forms (`RH_all_equivalent`; the file `RH_Statement.v`, header “AXIOMS: none”—pure ℚ-algebra). *Rational cores of the analysis:* finite Euler products are nonzero, the trig inequality $2(1+x)^2\ge0$, the prime counters and the Chebyshev sum, the rationality of the Li coefficients, the log series, the crude estimate of the zero count, the exponentiated von Mangoldt function.
- **With `classic` (L3)—inherited through the Cauchy/zeta layer:** zeta as a Cauchy process; the Euler extension; the zeros of partial sums; the truncated explicit formula; the structure of the zeros; the geometry of the fixed point ($1/2$ as the fixed point of the reflection, `re_fixed_point_half`); the metric analysis of the reflection—an isometry, not a contraction (`reflect_isometry`, `reflect_not_contraction_euclidean`; `ContractionZeros.v`, header “classic (inherited)”); the squeeze and the limit of the method—the wall against the breaker (`squeeze`, `wall_vs_breaker`; the syntheses `rh_phase1_complete`, `rh_phase2_complete`, headers “1 axiom (classic)”); conditional RH (`conditional_rh`).
- **A lemma** (an axiom until June 2026): `functional_equation_structure` (`FunctionalEquation.v`): “if $\rho$ is a nontrivial zero, then its reflection $1-\rho$ is a nontrivial zero too,” where “nontrivial zero” is a formal predicate (a Cauchy process in the critical strip; it contains no condition that zeta vanishes). The analytic functional equation is a classical reading.
- **The continuum price (role-limit; not formalized as completed):** the full complex zeta and analytic continuation; the zeros of the completed zeta as objects; the existence of the process-limit; the actual $N(T)$ and the Riemann–von Mangoldt formula; the full explicit formula; the PNT; the spectral side (Hilbert–Pólya).
- **Open:** **the Riemann Hypothesis itself**—formalized exactly as `rh_requires_gap_to_zero` (the gap ${}\to0$); the wall (`the_wall`${}+{}$`wall_vs_breaker`) proves that the current method does not close it.

This ladder is the main result of Part XIII. We have not solved RH; we have built a rigorous framework around it and *precisely outlined* where the proved ends, where the classical reading begins, where the continuum price lies, and where the genuinely open is. The honesty of a boundary matters more than its extent.

*A remark on the precision of the tier.* Separate lemmas within `classic`-tier files (for example, `reflect_isometry`, `re_fixed_point_half`, `wall_vs_breaker`) are algebraically rational and do not use `classic` in the term itself; we assign them to the `classic` tier *conservatively*—by the status of the carrier file, without singling them out by a separate `Print Assumptions`. This is a deliberate *understatement* of strength, not an overstatement.

### What Part XIII Has Prepared

*From the volume — [chapter 13.7, this section](<math/Volume/13 Zeta Function and Number Theory/07 Riemann Hypothesis Three Forms and Map of Boundaries.md#what-part-xiii-has-prepared>).*

Part XIII has gone from the *primes* (finite, constructive, 0-axiom material) through *zeta as a process* to *the Riemann Hypothesis as an open fixed point*. We have machine-built the elementary foundation of number theory; read zeta not as a completed object but as a process; formalized the formulation of RH in three equivalent forms and proved their equivalence without axioms; shown that the critical line is the fixed point of the reflection, and *proved* why the recurring fixed-point device does not draw the zeros in here; formalized the obstacle (the wall) and the precise form of not-knowing; and drawn the map of boundaries of the whole part.

The main result is honest: **we have not solved the Riemann Hypothesis, and we say so directly**—but we have formalized its framework, its equivalent forms, and the provable limit of the current method. The spectral side (Hilbert–Pólya, GUE) leads into *physics*, where the language of self-adjointness and the fixed point receives a physical body. With this, “Mathematics” as a process closes its conversation about numbers and passes to the next topic of the volume—carrying the same discipline: to build the proved core, to name the classical reading and the continuum price honestly, and not to pass off the open as solved.

**Formalization of the subtopic:** [[math/db/src/FixedPoint.v.md|FixedPoint.v]] · [[math/db/src/foundation/FixedPointTaxonomy.v.md|FixedPointTaxonomy.v]] · [[math/db/src/L5Resolution.v.md|L5Resolution.v]] · [[math/db/src/ProcessContinuumHypothesis.v.md|ProcessContinuumHypothesis.v]] · [[math/db/src/ToS_Axioms.v.md|ToS_Axioms.v]] · [[math/db/src/zeta/ContractionZeros.v.md|ContractionZeros.v]] · [[math/db/src/zeta/FunctionalEquation.v.md|FunctionalEquation.v]] · [[math/db/src/zeta/RH_Phase1_Synthesis.v.md|RH_Phase1_Synthesis.v]] · [[math/db/src/zeta/RH_Statement.v.md|RH_Statement.v]] · [[math/db/src/zeta/ZeroStructure.v.md|ZeroStructure.v]] · [[math/db/src/zeta/ZetaProcess.v.md|ZetaProcess.v]] · [[math/db/src/zeta/ZetaZeros.v.md|ZetaZeros.v]]

## Formalization of the Topic

24 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/riemann-hypothesis|formalization database]].

[[math/db/src/FixedPoint.v.md|FixedPoint.v]] · [[math/db/src/foundation/FixedPointTaxonomy.v.md|FixedPointTaxonomy.v]] · [[math/db/src/L5Resolution.v.md|L5Resolution.v]] · [[math/db/src/numbertheory/VonMangoldt.v.md|VonMangoldt.v]] · [[math/db/src/ProcessContinuumHypothesis.v.md|ProcessContinuumHypothesis.v]] · [[math/db/src/stdlib/TComplex.v.md|TComplex.v]] · [[math/db/src/ToS_Axioms.v.md|ToS_Axioms.v]] · [[math/db/src/zeta/ContractionZeros.v.md|ContractionZeros.v]] · [[math/db/src/zeta/ExplicitFormula.v.md|ExplicitFormula.v]] · [[math/db/src/zeta/FunctionalEquation.v.md|FunctionalEquation.v]] · [[math/db/src/zeta/LogZeta.v.md|LogZeta.v]] · [[math/db/src/zeta/PartialSumZeros.v.md|PartialSumZeros.v]] · [[math/db/src/zeta/PrimeSumBounds.v.md|PrimeSumBounds.v]] · [[math/db/src/zeta/RH_FinalAssessment.v.md|RH_FinalAssessment.v]] · [[math/db/src/zeta/RH_Phase1_Synthesis.v.md|RH_Phase1_Synthesis.v]] · [[math/db/src/zeta/RH_Phase2_Synthesis.v.md|RH_Phase2_Synthesis.v]] · [[math/db/src/zeta/RH_Statement.v.md|RH_Statement.v]] · [[math/db/src/zeta/TrigInequality.v.md|TrigInequality.v]] · [[math/db/src/zeta/WeilPositivity.v.md|WeilPositivity.v]] · [[math/db/src/zeta/ZeroCountingProcess.v.md|ZeroCountingProcess.v]] · [[math/db/src/zeta/ZeroFreeRegion.v.md|ZeroFreeRegion.v]] · [[math/db/src/zeta/ZeroStructure.v.md|ZeroStructure.v]] · [[math/db/src/zeta/ZetaProcess.v.md|ZetaProcess.v]] · [[math/db/src/zeta/ZetaZeros.v.md|ZetaZeros.v]]

<script src="/math/db/assets/math-cards.js?v=e361d79dfb" data-mc-boot></script>

---

[^1]: `FunctionalEquation.v`: `reflect` on `TComplex`, `reflect_involutive` ($\text{reflect}\circ\text{reflect}=\mathrm{id}$), `reflect_re`, `reflect_im`, and `reflect_fixed_iff` ($\Re s=\tfrac12 \Leftrightarrow s$ is a fixed point of the reflection). These are simple rational facts (proved by `ring`/`lra`), and they do *not* depend on the functional equation—only on the definition of the reflection.
[^2]: The structure of the quadruple is encoded by `FunctionalEquation.v` (through `reflect` and conjugation: $\rho$, $\bar\rho$, $\text{reflect} \rho$, $\text{reflect} \bar\rho$) and `src/zeta/ZeroStructure.v` (`conj_zero`, `zero_structure`). Note the status: `ZeroStructure.v` inherits `classic` and `L4_witness` (through `ProcessContinuumHypothesis`); the side that depends on the equation itself is the classical reading.
[^3]: `src/zeta/ZeroFreeRegion.v` (its header says “AXIOMS: none,” 0 axioms): `pole_lower_bound`, `pole_lower_bound_nonneg`, `pole_lower_bound_monotone`, and `pole_large`—a lower estimate of the “pole” contribution, expressing the repulsion of the zeros from $\Re s=1$ at the rational/process level; also `mertens_combination`, `gap_unbounded`, `integer_zero_free`, and the *model* width $\texttt{dvp\_width}=c/(1+|t|)$ with $\texttt{dvp\_boundary}=1-\texttt{dvp\_width}\to 1$. *Important:* $c/(1+|t|)$ is a rational surrogate, *not* the classical width $c/\log|t|$. The full *complex* region of de la Vallée Poussin $\Re s>1-c/\log|t|$ is a classical result; the file formalizes its rational, estimating side.
[^4]: `src/zeta/TrigInequality.v` (its header: 0 axioms; and directly: “Over Q: we prove this for ALL rational $x$, not just $\cos\theta$”). Here `mertens_f`$(x)=2(1+x)^2$ (the Mertens combination after the substitution $\cos 2\theta\to{}$`double_angle_form`$(x)=2x^2-1$), and `mertens_f_nonneg`: $\texttt{mertens\_f}(x)\ge 0$ for all rational $x$; and `mertens_f_positive`: $\texttt{mertens\_f}(x)>0$ for $x\ne -1$ (with a zero only at $x=-1$, `mertens_f_zero_iff`); `trig_inequality_algebraic`, `trig_inequality_double_angle`. The trigonometric reading ($x=\cos\theta$) is the classical interpretation of a rational algebraic lemma.
[^5]: `src/zeta/RH_Phase1_Synthesis.v`: the assembly of the zero-free region from the trig inequality, the pole estimate (`pole_large`), and the Mertens “squeeze”—at the rational/process level (it inherits `classic`). The full analytic form with the complex logarithm of zeta is classical.
[^6]: `src/zeta/PartialSumZeros.v`: the gap at $k=2$, interval estimates, a crude count, the decay of the perturbation, the fixed critical line, `zero_squeeze`, the reflection distance; it inherits `classic`. This is a process framework, not a proof of the migration of all the zeros of $\zeta_N$ to the line.
[^7]: `src/zeta/ZeroCountingProcess.v` (its header says “AXIOMS: none,” 0 axioms): $\texttt{zero\_count\_bound} K T := K\cdot(T+1)$ is a *crude linear* estimate (with `zero_count_bound_nonneg`, `_pos`, `_mono_K`), *not* the Riemann–von Mangoldt formula. The full asymptotics $N(T)\sim(T\log T)/(2\pi)$ is a classical result. The file also introduces the process formulation `rh_zero_variance` and proves basic consequences (`rh_implies_no_deviation`)—this is *not* a proof of RH and not a full equivalence for the analytic zeros.
[^8]: `src/zeta/PrimeSumBounds.v` (0 axioms beyond the inherited ones): $\texttt{prime\_count} N=|\texttt{sieve} N|$ (for example, `prime_count 3`${}=2$, `prime_count 6`${}=3$), $\texttt{prime\_recip} N=\sum_{p\le N}1/p$, and $\texttt{chebyshev\_theta} N=\sum_{p\le N}\texttt{log\_approx}(p)$—which corresponds to $\theta(x)=\sum_{p\le x}\log p$ (over the *primes*), *not* to the full $\psi(x)=\sum_{p^k\le x}\log p$ (over prime *powers*). These are rational/integer sums; the asymptotics $\psi(x)\sim x$ (that is, the PNT) is a classical result not proved here.
[^9]: `src/zeta/LogZeta.v` (its header says “AXIOMS: none,” 0 axioms): `log_series_term`, `log_series_partial`, `prime_power_sum`, `log_zeta_approx`—rational partial sums of the series that classically represents $\log(1/(1-x))$, with nonnegativity and monotonicity (there is no actual `log` function in the file). The passage to the *complex* formula $-\zeta'(s)/\zeta(s)=\sum_n\Lambda(n)/n^s$ requires differentiation, the complex logarithm, and the additive $\Lambda$—this is the classical analytic layer, not formalized here.
[^10]: `src/zeta/ExplicitFormula.v` (its header: “AXIOMS: classic, inherited from ZetaProcess”): `zero_contribution`$(\beta,x)$ is the rational contribution $x^{\beta}$, `explicit_formula_level`$(K,x)$ is the truncation of the explicit formula at level $K$ (computable: `explicit_formula_computable`), `pole_correction`, `explicit_formula_step`. This is a *truncated process* variant, inheriting `classic`; the full classical explicit formula $\psi(x)=x-\sum_\rho x^\rho/\rho-\dots$ is an analytic reading on top of it.
[^11]: `src/zeta/RH_Statement.v`: `RH_zeros` (all nontrivial zeros on $\Re s=1/2$), `RH_process` (the process form), `RH_fixed` (the fixed-point form), and `RH_all_equivalent`—their machine-checked equivalence. In detail, Chapter 13.7. That the Riemann Hypothesis is true is not proved.
[^12]: `src/zeta/RH_Statement.v` (8 `Qed`; its header says “AXIOMS: none”—pure ℚ-algebra over the definitions): `RH_zeros`, `RH_process`, `RH_fixed`; `RH_zeros_iff_process` (by definition), `RH_process_implies_fixed` and `RH_fixed_implies_process` (rescaling by $2$, through `Qabs_Qmult`); the result is `RH_all_equivalent`. Consequences: `RH_deviation_bound`, `critical_strip_width` (without RH the zeros are in any case in the strip $|\Re-\tfrac12|<\tfrac12$).
[^13]: `src/zeta/ContractionZeros.v` (its header says “AXIOMS: classic (inherited)”): `reflect_isometry` (the reflection preserves the $L^1$ distance), `reflect_not_contraction_euclidean` (hence not a contraction: on the pair $(0,0),(1,0)$ the distance does not decrease), `reflect_not_contractive_isometric` (an impossibility: no metric in which the reflection is an isometry makes it a contraction), `re_fixed_point_half` ($\sigma=1-\sigma\Leftrightarrow\sigma=\tfrac12$), `critical_line_minimizes_reflect_dist` (on the line the distance to the reflection is zero). It imports `FixedPoint.v`—the very Banach contraction whose inapplicability is proved here.
[^14]: The three regimes of the fixed point are brought together in one *0-axiom* taxonomy: `foundation/FixedPointTaxonomy.v` (8 Qed, 0 axioms, Stdlib-only)—*contraction* $r<1$ (`half_lipschitz`: factor $1/2$, a unique attracting point); *isometry* $r=1$ (`reflect_isometry` ${}+{}$ `reflect_not_contraction`: there is a fixed set, but it is *not* an attractor—the regime of RH); and the *absence* of a point altogether (`negb_no_fixpoint`); the capstone `fixed_point_taxonomy`. Here it is an abstract, self-contained analogue of the classic-tier `ContractionZeros.v` above. An observation/classification, not a new theorem; machine-checked.
