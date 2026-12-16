---
title: "Chapter 4. The Functional Equation"
lang: en
translationOf: "math/Том Математика/13 Дзета-функция и теория чисел/04 Функциональное уравнение.md"
sourceBlob: c33d96a7f68a233910f0d3bb9f0e438125648f2b
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

Chapter 13.3 drove all the “interesting” zeros of zeta into the critical strip $0<\Re s<1$. This chapter explains *why* the strip is symmetric and why its axis is the line $\Re s=1/2$. The source is Riemann’s *functional equation*, which links the values of zeta at $s$ and at $1-s$:

$$
\zeta(s) \;=\; 2^{s} \pi^{s-1} \sin\!\Bigl(\frac{\pi s}{2}\Bigr) \Gamma(1-s) \zeta(1-s),
$$

or, in symmetric form with the *full* zeta function $\xi(s)=\tfrac12 s(s-1) \pi^{-s/2}\Gamma(s/2) \zeta(s)$ (in the literature, the completed zeta function),

$$
\xi(s) \;=\; \xi(1-s).
$$

We use the notation $\xi(s)$ as a *role-designation* of the symmetric continued process, and *not* as a constructed completed analytic object (its full construction is the continuum boundary of the part, 13.7). And this symmetry itself is a property of the already *continued* zeta: in the region of convergence ($\Re s>1$, Chapter 13.2) and on the Euler layer (Chapter 13.3) it is not yet visible—it appears only after analytic continuation.

**Status (important, so we state it at once).** In our formal layer the analytic functional equation is *not formalized*: the lemma `functional_equation_structure` (an axiom until June 2026) proves only that the central symmetry $\rho\mapsto 1-\rho$ preserves the formal predicate of a nontrivial zero (a Cauchy process in the critical strip; it contains no condition that zeta vanishes). The equation itself is the classical reading of Part XIII (its place in the map of boundaries is 13.7). In other words, this chapter does *not prove* the analytic functional equation $\xi(s)=\xi(1-s)$ (for that one needs the $\Gamma$ factor, complex analysis, and continuation)—it formalizes its *reflection structure*. What is machine-checked is what *follows structurally* from this symmetry: the *central symmetry* $s\mapsto 1-s$ with the single fixed point $1/2$, the *reflection in the line* $s\mapsto 1-\bar s$ with the fixed line $\Re s=1/2$, and the structure of the quadruple of zeros; and separately, the equivalence of the three forms of the Riemann Hypothesis (Chapter 13.7). The *truth-value* of the Riemann Hypothesis itself remains open.[^1]

## The Symmetry $s\mapsto 1-s$, the Reflection $s\mapsto 1-\bar s$, and the Critical Line

What is *proved* in the repository is the geometry of the two symmetries of the plane itself. The transformation

$$
\text{reflect}\colon s \longmapsto 1-s
$$

is the *central symmetry* of the complex plane about the point $1/2$—the symmetry of the functional equation. Its basic properties are machine-checked: it is involutive (applying it twice returns the original point), it acts on the coordinates as $\Re(\text{reflect} s)=1-\Re s$, $\Im(\text{reflect} s)=-\Im s$, and it has only one fixed point—$s=1/2$. It takes the critical line to itself, swapping the points $\tfrac12+i\gamma$ and $\tfrac12-i\gamma$: on the line it acts as conjugation.

Together with the conjugation $s\mapsto\bar s$, the central symmetry gives a second transformation—the *reflection in the line* $\Re s=1/2$:

$$
\text{reflect\_line}\colon s \longmapsto 1-\bar s,\qquad \Re(\text{reflect\_line} s)=1-\Re s,\quad \Im(\text{reflect\_line} s)=\Im s.
$$

It too is involutive, and—the key point—*the fixed points of the reflection $s\mapsto 1-\bar s$ are exactly the line $\Re s=1/2$*.[^2]

> **The critical line.** $\Re s=1/2$ is the line of fixed points of the reflection $s\mapsto 1-\bar s$. The central symmetry $s\mapsto 1-s$ leaves one of its points in place—$1/2$.

Here the separation of levels is visible: the *symmetries of the plane* are checkable geometry (the rational condition $\Re s=1/2$, simple and machine-confirmed); the *functional equation* is a rule linking the values of zeta at the points $s$ and $1-s$. The first is a role-axis (see 13.4.7); the second is the classical reading.

## The Trivial Zeros

From the functional equation there classically follow the *trivial* zeros of zeta at the negative even integers:

$$
\zeta(-2)=\zeta(-4)=\zeta(-6)=…=0.
$$

The reason is simple: on the right-hand side of the equation the factor $\sin(\pi s/2)$ vanishes at $s=-2,-4,-6,…$ These zeros are called *trivial* because they follow *immediately* from the equation.

*Honestly:* the trivial zeros here are a *classical landmark*, not a separate machine-checked object: they belong to the same *classical reading* as the equation itself (we do not derive them from more primary facts but read them off the equation). What matters is the qualitative distribution of the zeros that takes shape from here:

- $\Re s>1$: no zeros (the Euler product, Chapter 13.3; the finite side is machine-checked);
- $\Re s<0$: only the trivial zeros (the functional equation, the classical reading);
- the strip $0<\Re s<1$: all the *nontrivial* zeros, symmetric about $\Re s=1/2$.

## The Riemann Hypothesis: A Preliminary Formulation

A natural question arises: where exactly in the strip do the nontrivial zeros lie?

> **The Riemann Hypothesis (1859).** All nontrivial zeros of zeta lie on the critical line
> $\Re s=1/2$.

This is a statement of *symmetry*: if $\rho=\tfrac12+i\gamma$ is a zero, then by the functional equation and complex conjugation $1-\rho$ and $\bar\rho$ are zeros too; on the critical line this quadruple degenerates (see 13.4.5). In our layer *three equivalent forms* of the hypothesis are written down—for every predicate “to be a zero”—and their equivalence is machine-checked; the content of the hypothesis is carried by the zero predicate itself, and for zeta in the strip that predicate is a horizon of the formalization.[^3] The full analysis of the three forms and their role is in Chapter 13.7; here what matters is only the *setting* and its symmetric nature.

## The Structure of the Quadruple of Zeros

From the functional equation together with complex conjugation one obtains: if $\rho=\sigma+i\gamma$ is a nontrivial zero, then so are

$$
\bar\rho=\sigma-i\gamma,\quad 1-\rho=(1-\sigma)-i\gamma,\quad 1-\bar\rho=(1-\sigma)+i\gamma.
$$

This *quadruple* forms a rectangle in the complex plane, symmetric about the line $\Re s=1/2$ and about the real axis. For $\sigma=1/2$ (the scenario of the Riemann Hypothesis) the rectangle degenerates into a segment on the critical line—$\rho$ and $1-\rho$ merge (up to conjugation).[^4]

In the ToS reading the quadruple is the *orbit* of a zero under the symmetry group “reflection ${}+{}$ conjugation.” The critical line is the set of points where the orbit is minimal (a segment instead of a rectangle). The Riemann Hypothesis says: *all* nontrivial zeros lie where the orbit is degenerate.

## The Geometric Meaning

The functional equation is a model of a deep mathematical symmetry that replaces a variable by its “complement” ($s\leftrightarrow 1-s$) and thereby links distant regions. Analogies in other fields are numerous: Poincaré duality in topology (the link between $H_k$ and $H_{n-k}$), Serre duality in algebraic geometry, CPT symmetry and mirror symmetry in physics. Everywhere the symmetry replaces a quantity by its complement and thereby extracts deep structural information.

In the case of zeta the symmetry $s\leftrightarrow 1-s$ links the convergent regime ($\Re s>1$, the Euler product) with the regime beyond the region of convergence ($\Re s<0$, the trivial zeros) through the critical strip. These analogies are cultural context, not formal statements; we give them to show *what kind* of object the functional equation is, and why it is taken as the structural axis of the theory.

## E/R/R Analysis: Symmetry as a Rule

**Rules (L5).**  Here there are two rules of different status. The first is the *symmetries of the plane*: the central symmetry $s\mapsto 1-s$ and the reflection $s\mapsto 1-\bar s$—machine-checked involutions; the fixed axis $\Re s=1/2$ belongs to the reflection. The second is the *functional equation*: the rule of the symmetry of the *values* of zeta at the points $s$ and $1-s$; it is not formalized and remains a classical reading (the lemma `functional_equation_structure` concerns only the formal predicate of a zero). Part XIII honestly keeps these levels apart.

**Roles (L4).**  “The critical line $\Re s=1/2$” is a *role-axis* (the set of fixed points of the reflection $s\mapsto 1-\bar s$). “The trivial zeros” are a *role-consequence* of the functional equation. “A nontrivial zero” is a *role in the strip*; “an RH zero” is a *role-fixed-point* (on the axis; more fully, 13.7). “The quadruple of zeros” is a *role-orbit* under the group “reflection ${}+{}$ conjugation.”

**Elements (L1${}+{}$P4).**  Concrete data: the maps `reflect` and `reflect_line` on `TComplex`, the rational condition $\Re s=1/2$, the four reflected/conjugated points of the orbit. *Not* elements: the completed zeta on the whole plane, the equation itself as a derived fact (it is a classical reading), the completed set of all zeros.

| **Component** | **What it determines** | **E/R/R category** |
|---|---|---|
| the central symmetry $s\mapsto 1-s$ and the reflection $s\mapsto 1-\bar s$ (machine-checked); the functional equation (the classical reading) | the symmetries of the plane and the symmetry of the values of zeta | Rule (L5) |
| critical line ${}={}$ axis; trivial zeros ${}={}$ consequence; quadruple ${}={}$ orbit | the status of special points with respect to the symmetry | Role (L4) |
| `reflect` and `reflect_line` on `TComplex`; the condition $\Re s=\tfrac12$; the four points of the orbit | the bearers at each stage | Element (L1${}+{}$P4) |

**What the analysis removes.**  The critical line ceases to be a “mysterious place”: it is the *axis of fixed points* of an explicit symmetry, and the condition $\Re s=1/2$ is rational and machine-checkable. At the same time the analysis honestly records the *price*: the functional equation itself we do not derive—it remains a classical reading—and this, along with the continuum price and the openness of RH, will go into the map of boundaries of the part (13.7).

## What the Chapter Has Prepared

The functional equation has been read as a rule of the symmetry $s\leftrightarrow 1-s$; together with conjugation it gives the reflection $s\mapsto 1-\bar s$, and the critical line $\Re s=1/2$ emerges as its *axis of fixed points*—and it is precisely this geometry (the involutivity of both symmetries, the fixed point $1/2$ of the first, the fixed axis of the second) that is machine-checked, whereas the equation itself remains a classical reading. The trivial zeros, the quadruple of zeros, and the preliminary formulation of the Riemann Hypothesis are organized around this symmetry.

Next:

- Chapter 13.5—the nontrivial zeros, the zero-free region, and the zero count $N(T)$;
- Chapter 13.6—the logarithmic derivative and von Mangoldt’s explicit formula (the link between the zeros and the distribution of primes);
- Chapter 13.7—three equivalent forms of the Riemann Hypothesis (where the “fixed point” form directly uses the reflection of this chapter) and the map of boundaries of the part, which brings together the continuum price, the classical reading (this equation), and the openness of RH.

---

[^1]: `src/zeta/FunctionalEquation.v` (14 `Qed`; by `Print Assumptions` all 17 declarations are free of assumptions; since June 2026 `functional_equation_structure` is a two-line lemma, while the analytic equation about zeta vanishing remains unformalized). Machine-checked are `reflect`, `reflect_involutive`, `reflect_re/im`, `reflect_fixed_iff`, the lemma `functional_equation_structure`, and `strip_on_line_iff_reflect_equiv` (until December 2026, `RH_iff_reflect_equiv`); the analytic equation itself is a classical reading, not a theorem.
[^2]: `FunctionalEquation.v`: `reflect` on `TComplex`, `reflect_involutive` ($\text{reflect}\circ\text{reflect}=\mathrm{id}$), `reflect_re`, `reflect_im`, and `reflect_fixed_iff` (the real part of the image coincides with the real part of the point exactly when $\Re s=\tfrac12$). `src/zeta/LineReflection.v` (45 `Qed`, 0 axioms by `Print Assumptions`): `reflect_line` ($s\mapsto 1-\bar s$), `reflect_line_is_conj_reflect` (the reflection is conjugation after the central symmetry), `reflect_line_fixed_iff` (the fixed points of the reflection are exactly the line $\Re s=\tfrac12$), `reflect_fixed_point_unique` (the central symmetry has one fixed point, $1/2$), `reflect_on_line_is_conj` (on the line the central symmetry acts as conjugation). These are simple rational facts (proved by `ring`/`lra`), and they do *not* depend on the functional equation—only on the definitions of the two maps.
[^3]: `src/zeta/RH_Forms.v`: `RH_zeros_of` (all zeros on $\Re s=1/2$), `RH_process_of` (the process form), `RH_fixed_of` (the fixed-point form)—for an arbitrary zero predicate, and `RH_forms_equivalent`—their machine-checked equivalence (0 axioms). With the formal strip predicate the form is false (`formal_predicate_is_not_RH`). In detail, Chapter 13.7. That the Riemann Hypothesis is true is not proved.
[^4]: The quadruple is encoded by `FunctionalEquation.v`: `zero_quadruple` is the quadruple of processes $\rho$, $\bar\rho$, $\text{reflect} \rho$, $\overline{\text{reflect} \rho}$ (the reflection `reflect_zero` and the conjugation `conj_zero` from `ZetaZeros.v`); `quadruple_all_nontrivial`: all four satisfy the strip predicate `in_strip_cauchy`; `reflect_conj_commute`: reflection and conjugation commute; `strip_on_line_quadruple_collapses`: under the premise “all strip processes lie on the line,” all four lie on the line (the premise speaks of strip processes; it is refutable and is not the Riemann Hypothesis—Chapter 13.7). By `Print Assumptions` all four are free of assumptions. The theorem `zero_structure` (`src/zeta/ZeroStructure.v`) speaks of the collection of strip processes as a whole: a closed collection of their codes is enumerable or contains a perfect subset; it inherits `classic` and `L4_witness` (through `ProcessContinuumHypothesis`). The side that depends on the equation itself is the classical reading.

---

Part: [[13 Zeta Function and Number Theory|Part XIII. The Zeta Function and Number Theory]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/13 Zeta Function and Number Theory/03 Euler Product and the Link to Primes|Chapter 3. The Euler Product and the Link to the Primes]] · [[math/Volume/13 Zeta Function and Number Theory/05 Zeta Zeros and the Zero Free Region|Chapter 5. The Zeros of Zeta and the Zero-Free Region]] →
