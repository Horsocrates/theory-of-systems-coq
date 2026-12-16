---
title: "Chapter 6. Synthesis and the Map of Boundaries"
lang: en
translationOf: "math/Том Математика/11 Алгебра, поля, Галуа/06 Синтез и карта границ.md"
sourceBlob: a60acc8ee5730a916173a0e07a138a2f533d4279
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

This is the finale of Part XI. Five chapters have traveled the path: the field as a role-extension (11.1); the algebraic number as a role-limit tamed by a minimal polynomial (11.2); constructibility as reachability by tier $2$ and the Greek impossibilities as theorems about the tier (11.3); finite multiplicatively stable structures (11.4); and, at the center, the concrete Galois correspondence with the engine of the unsolvability of the quintic (11.5).

This chapter does three things. First, it assembles a *unified picture* of Galois-in-ToS. Second, it presents a rethinking to which the work itself led: *the algebraic closure of $ℚ$ is not a wall but a process*. Third, it gives an *honest map of boundaries*—and its main result is unexpected: Part XI contains *not a single new P4 exclusion*. The boundary here is arranged differently than in Part X.

*The finale of Part XI: a unified picture (the tier governs everything), a rethinking (the closure of $ℚ$ is a process), and a map of boundaries without new P4 exclusions.*

## Galois-in-ToS: A Unified Picture

The recurring protagonist of the whole part is the *algebraic tier* (the degree). It governs everything encountered:

- the *field* is a role-extension given by the tier of surds (11.1);
- the *number* is a role-limit of a process tamed by a minimal polynomial whose degree is the tier (11.2);
- *constructibility* is reachability by tier $2$; the Greek impossibilities are the demand for tier $3$, structurally outside the quadratic tower (11.3);
- *finite structures* are finite multiplicative order: roots of unity, norm forms $1,2,4,8$, the fields $\FF_p$ (11.4);
- the *Galois group* is the role-symmetry of the roots (the concrete $V_4$ table for $ℚ[\sqrt2,\sqrt3]$: automorphisms, fixed subfields, reversal of inclusion); unsolvability is a perfect core (11.5).

One and the same tier determines what is *reachable* (the quadratic tower), what is *ruled out* (the cubic tier for the compass, the fivefold axis for a lattice), what is *symmetric* (the Galois group of the roots), and what is *stable* (finite norms). Hence the unified formula of the part. *Within the P4 ontology of ToS*, Galois theory is realized not as a general abstract functorial framework $L/K\mapsto\Aut(L/K)$ but as a *concrete degree-tier, norm-form, and correspondence shadow over $ℚ$*—with a genuine correspondence (for $ℚ[\sqrt2,\sqrt3]$) and a genuine engine of unsolvability. And all of this on finite coordinates; by `Print Assumptions`, all the supporting files of Part XI are closed with **0 axioms** (`Closed under the global context`—neither `classic` nor `L4_witness` is invoked; some statements of the previous chapters are a mathematical reading on top of this formal core).

*The algebraic tier is the recurring protagonist of Part XI: it governs the reachable, the ruled-out, the symmetric, and the stable. Galois-in-ToS is a concrete tier-norm-correspondence shadow over $ℚ$, finitely actual and requiring no axioms.*

## The Algebraic Closure of $ℚ$ as a Process

The most unexpected rethinking of the part concerns the *algebraic closure* $\overline{ℚ}$. The classical theory takes it as a completed object—a single field containing the roots of all polynomials (for an arbitrary field, via Zorn’s lemma). It is tempting to enter it into the “wall”: here, one might say, is a completed infinite totality that P4 does not let in. But this is a *mistake*: $\overline{ℚ}$ is *not a wall but a process*.

Let us analyze it by the layers of ToS. *Every* individual algebraic element, *when given by a minimal polynomial and a root selector* (an isolating interval or an index), has a finite description—it *terminates* in finite data, and is therefore in this sense *more P4-actual* than a general real, which needs a nonterminating Cauchy process. The *totality*, by contrast, is not a completed Element but an *$ℕ$-indexed ascending tower* of finite extensions: for example, the multiquadratic subprocess

$$
ℚ \subset ℚ[\sqrt2] \subset ℚ[\sqrt2,\sqrt3] \subset ℚ[\sqrt2,\sqrt3,\sqrt5] \subset \cdots
$$

(and for the full $\overline{ℚ}$, a tower that successively adjoins the roots of irreducible polynomials of *all* degrees: $ℚ\subsetℚ[\sqrt2]\subsetℚ[\sqrt2,i,\sqrt[3]2,\dots]$, since the multiquadratic branch by itself does not contain even $\sqrt[3]2$, Chapter 11.3), which has *no maximal rung* and in which *every* element is localized at some finite rung.[^1] This is precisely the type of object the whole volume has dealt with: a process over finite stages, like `RealProcess`.

The moral repeats the device of Part X. The classical demand “build the closure as a ready thing” mixes two statements: the *Rule*—“the roots of any rational polynomial lie in *some* finite extension” (true, constructive, and precisely what mathematics actually uses)—and the completed *Element*—“there exists a *single* object with all the roots of all polynomials *at once*” (a Platonist surplus). ToS keeps the rule (the process) and discards the surplus. The formalization proves precisely the *tower ontology* of the process—on an infinite tower of genuine fields $ℚ\subsetℚ[2^{1/2}]\subsetℚ[2^{1/4}]\subset\cdots$: every rung is a field, the embedding into the next one is an injective homomorphism, and there is no maximal rung: on every rung there is an element without a square root, and on the next one the root exists. The first three floors of the tower written out above are also built as fields. Moreover, in the module `algebra/SturmClosureAlgebraic.v` (429 Qed + 9 Defined, 0 axioms), on top of this tower scheme, **the constructive process algebraic closure $\overline{ℚ}_{\mathrm{proc}}$ itself is built, without Zorn’s lemma and without the Axiom of Choice**: implemented are the full Kronecker factorization over $ℚ[x]$ (`qp_factor_spec`), the primitive-element adjunction of roots and the full splitting into linear factors over simple number fields $ℚ[x]/(M(x))$ by the Kronecker–Trager method (`nf_adjoin_one_root`, `nf_split_linear`), and the Cantor enumeration `encode_QPoly` of all polynomials over $ℚ$ with a guaranteed growth of dimension through the doubled Eisenstein degree $t^{2D}-2$; together they generate a concrete tower of genuine fields `Qbar_tower : ACP.AlgTower` (`Qbar_field n`, the homomorphic embeddings `Qbar_cemb_is_field_hom`) in which *every* nonconstant polynomial over $ℚ$ splits completely into linear factors already at the computable rung $N = S(\mathrm{encode\_QPoly}(p))$ (`Qbar_splits_every_Q_poly`), and *every* nonconstant polynomial with coefficients at any finite rung $m$ splits at some further rung $k+m$ (`Qbar_algebraically_closed_tower`, the summary `Qbar_process_closure_summary`).

*The algebraic closure of $ℚ$ is not a completed object but a process: an ascending tower of finite extensions without a maximal rung, every element finitely localized. The classical “closure-as-a-thing” is a surplus over a constructive rule; ToS holds the rule, as in Part X.*

## The Map of Boundaries of Part XI

Let us gather everything into an honest map. It has three layers.

| **Layer** | **Content** | **Price** |
|---|---|---|
| *Built (0 axioms)* | the whole cluster: extensions of $ℚ$, **the universal Kronecker functor $F[x]/(p(x))$ over any decidable field $F$, the invariance of basis length, and the general tower law $[M:F]=[M:L][L:F]$ with the general $2^k$ barrier of the quadratic tower** (`KroneckerTowerQuintic`), the Greek impossibilities, the crystallographic restriction, norm forms, $\FF_p$, $S_3$, the groups $S_5$ and $A_5$ (the perfectness of $A_5$, the unsolvability of $S_5$, the universal unsolvability over all $240$ pairs of a $5$-cycle and a transposition, **the general Eisenstein criterion over $ℚ[x]$ and the theorem on exactly three real Cauchy roots for $x^5-6x+3$** in `KroneckerTowerQuintic` and `QuinticUnsolvable`); the concrete $V_4$ Galois table for $ℚ[\sqrt2,\sqrt3]$ (automorphisms, fixed subfields), the general Gauss’s lemma and the decision algorithm for rational roots (`H1AlgebraicDecider`), the constructive Diophantine Liouville barrier and the full transcendence of the Liouville process $\sum 2^{-k!}$ (`LiouvilleTranscendence`), the solvability engine (perfect nonabelian$ \Rightarrow$ not solvable); a concrete splitting field; **an infinite tower of fields without a maximal rung** (the model of the closure of $ℚ$ as a process); **the process algebraic closure of $ℚ$**—the tower `Qbar_tower`, on whose rungs every nonconstant polynomial over $ℚ$ splits into linear factors (`SturmClosureAlgebraic`) | none |
| *Labor backlog (not an exclusion)* | the abstract correspondence $L/K\mapsto\Aut(L/K)$ for an *arbitrary* $L/K$; the simplicity of $A_5$ (an enumeration of normal subgroups; the proved perfectness suffices for the engine); the two abstract bridges of Abel–Ruffini (splitting field / complex conjugation $\to$ generators of $\Gal(f/ℚ)$, and the general equivalence of towers of radicals of arbitrary degrees with the solvability of the group); the Fundamental Theorem of Galois theory in general; the geometric half of the constructions (that what is constructible by compass and straightedge lies in the quadratic tower) | role-limit / labor |
| *The prices of Part X* | the Axiom of Choice—for the closure of an *arbitrary* field (but not of $ℚ$!); the continuum—for embedding into the analytic $ℝ$/$ℂ$ | AC / continuum |

The main result of the map—and of the whole part. *In the formalized algebraic layer of Part XI there is not a single new P4 exclusion.* (The completed $\overline{ℚ}$ as a single object would still receive the P4 diagnosis of a completed totality—but this is exactly why the chapter reads it as a *process*, not as an Element.) In Part X the boundary contained *exclusions*: the Axiom of Choice in completed-object form is P4-incompatible. Here, by contrast, everything not done is of the kind “*labor* or *role-limit*”: large but in principle finitely constructive tasks (the simplicity of $A_5$ is a finite check; the two abstract bridges of the general Abel–Ruffini are finite for each polynomial; and the process algebraic closure of $ℚ$ itself has already been brought to the full 0-axiom tower `Qbar_tower` in `SturmClosureAlgebraic.v`). And the only genuine ineliminable *prices* nearby—the Axiom of Choice (for arbitrary fields) and the continuum (for embedding into $ℝ$/$ℂ$)—*have already been named and assessed in Part X*, and $ℚ$ itself does not pay them. Algebra over $ℚ$ turns out to be ontologically *almost free*.

*The map of boundaries has three layers: built (0 axioms, including the process algebraic closure `Qbar_tower` without Zorn’s lemma); labor backlog (the abstract functor, the simplicity of $A_5$, the abstract bridges of Abel–Ruffini); the prices of Part X (choice, the continuum, which $ℚ$ does not pay). There is no new P4 exclusion—unlike in Part X.*

## E/R/R Analysis of Part XI

Let us gather the whole part in the generating order.

| **Layer** | **Content** |
|---|---|
| *Rules* (L5) | the minimal polynomial (the rule of algebraicity); the general Gauss’s lemma / rational root test (whether the process will close in $ℚ$); the criterion of constructibility (tier $2^k$) and the integrality of the trace; the multiplicativity of the norm ($1,2,4,8$); the Galois correspondence (subgroup ${}\leftrightarrow{}$ subfield); solvability (the derived series reaches $\{e\}$) |
| *Roles* (L4) | field ${}={}$ role-extension; degree ${}={}$ tier; number ${}={}$ role-limit; constructibility ${}={}$ the role of reachability by tier $2$; finite structures ${}={}$ roles of finite order; Galois group ${}={}$ the role-symmetry of the roots; closure ${}={}$ role-process (a tower) |
| *Elements* (L1${}+{}$P4) | everywhere finite data over $ℚ$: coordinates of extensions, lists of coefficients, approximations, permutations, elements of $\FF_p$, automorphisms as formulas, rungs of the tower; completed totalities (the functor $\Aut$, $\overline{ℚ}$-as-an-object) are *not* Elements |

**Well-formedness.** Each role is constituted by its rule, and at each stage only finite Elements are actual; completed objects are not instantiated but replaced by processes or concrete encodings. No component requires completed infinity as an Element.

**What it yields.** A coherent algebra over $ℚ$ on finite coordinates (all the supporting files: 0 axioms by `Print Assumptions`): tiers, impossibilities, norms, finite fields, the concrete $V_4$ Galois table, the engine of unsolvability (perfect nonabelian$ \Rightarrow$ not solvable), the Euclidean Sturm isolation of roots and the subfield of algebraic processes, and the full process algebraic closure `Qbar_tower` over $ℚ$ without Zorn’s lemma (`SturmClosureAlgebraic.v`).

**Diagnosis.** The root error of the whole classical frame is the reification of *completed algebraic totalities* (the abstract Galois functor, the splitting field, the closure-object) and the solving of problems through their properties. ToS returns the categories: rule, role, process—instead of a completed object.

**Honest boundaries.** Listed in the map (§11.6.4): the abstract functor for an arbitrary $L/K$, the simplicity of $A_5$, the full Abel–Ruffini—labor/role-limits; choice and the continuum—the prices of Part X. There are no new P4 exclusions.

*The whole of Part XI: rules (tier, norms, correspondence, solvability) $\to$ roles (field, degree, number, symmetry, closure-process) $\to$ finite Elements over $ℚ$. Completed totalities are replaced by processes and encodings; 0 axioms.*

## Summary of Part XI

Part XI has read algebra, fields, and Galois theory in the same optics in which Part X read set theory: by changing the category and holding to the finitely actual. The field has become a role-extension, the degree a tier, the number a role-limit with the minimal polynomial as its rule. Constructibility has turned out to be reachability by tier $2$, and the Greek impossibilities theorems about the tier. Finite multiplicative structures (roots of unity, the norms $1,2,4,8$, $\FF_p$) have given a positive algebra of finite order. At the center are the concrete $V_4$ Galois table for $ℚ[\sqrt2,\sqrt3]$ (automorphisms, fixed subfields, reversal of inclusion) and the engine of group unsolvability (perfect nonabelian$ \Rightarrow$ not solvable; $A_5$ is perfect, $S_5$ is not solvable; this is applied to the general quintic by the classical reading), which have raised the former numerical counts and the flag to real results.

Two conclusions are worth taking away. The first: *the algebraic closure of $ℚ$ is a process, not a wall*—one more completed object resolved into a rule plus finite Elements. The second, more general: *the boundary of the formalized layer of Part XI contains no P4 exclusions* (the completed $\overline{ℚ}$ as an object is not used—it is read as a process). Everything not done is labor or role-limit; the only genuine prices (choice, the continuum) have already been named in Part X, and $ℚ$ itself does not pay them. This agrees with the recurring thesis of the volume: *the price enters where the question is asked about every object at once*—and over $ℚ$, where equality is decided by computation, this line is especially far off.

*Galois-in-ToS is tiers of degree ${}+{}$ norm forms ${}+{}$ a concrete correspondence ${}+{}$ an engine of unsolvability, finitely actual and with 0 axioms in all the supporting files. The closure of $ℚ$ is a process. The boundary is labor and role-limits, without new P4 exclusions in the formalized layer; algebra over $ℚ$ is ontologically almost free. With this, Part XI comes to a close.*

---

[^1]: `algebra/RadicalTower.v` (0 axioms): the tower of fields `rung`—$ℚ$, and at each step the square root of a distinguished element is adjoined ($2$, $\sqrt2$, $\sqrt[4]2$, …). `radical_tower_no_maximal_rung`: the embedding of a rung into the next one is an injective homomorphism; the distinguished element has no square root on its own rung, has one on the next, and that root does not fall into the image of the former rung. `raise_embedding` is the same for the embedding into any later rung; `no_greek_roots_in_radical_tower`—no rung contains a root of the three Greek cubic equations; `page_tower_three_floors`—the three floors written out, $ℚ[\sqrt2]$, $ℚ[\sqrt2,\sqrt3]$, $ℚ[\sqrt2,\sqrt3,\sqrt5]$, are fields with proper steps (`five_nonsquare_in_E`: $5$ is not a square in $ℚ[\sqrt2,\sqrt3]$). The earlier `algebra/AlgebraicClosureProcess.v` (0 axioms) is the scheme of the tower: the record `AlgTower` (rungs, embeddings, a growing numerical label), `no_maximal_rung` (the growth of the label), `tower_unbounded`, `germ_finitely_sited` (every element of the union of the rungs is a pair “rung number, element”), the capstone `closure_is_a_process`; the example `multiquadratic` is lists of rationals with labels $2^n$, without multiplication. The tower of fields is an instance of this record (`radical_tower`). The full constructive closure of $ℚ$ as a process without Zorn’s lemma is built in `algebra/SturmClosureAlgebraic.v` (429 Qed + 9 Defined, 0 axioms): the full Kronecker factorization over $ℚ[x]$ (`qp_find_factor_spec`, `qp_irreducible_dec`, `qp_factor_spec`), the adjunction of roots and the Kronecker–Trager linear splitting over simple number fields $ℚ[x]/(M(x))$ through a double quotient and the exclusion of bad shifts by the resultant (`nf_adjoin_one_root`, `nf_split_linear`), the canonical `Qred`-normalized field structure `Qbar_field n` with Leibniz equality and homomorphic embeddings (`Qbar_cemb_is_field_hom`), and the instance `Qbar_tower : ACP.AlgTower`, which splits into linear factors every nonconstant polynomial in $ℚ[x]$ at the rung $S(\mathrm{encode\_QPoly}(p))$ (`Qbar_splits_every_Q_poly`) and every nonconstant polynomial over any finite rung $m$ at the rung $k+m$ (`Qbar_algebraically_closed_tower`, the summary `Qbar_process_closure_summary`). Separately, the fourth and further floors of the purely multiquadratic tower (the linear independence of radicals of all primes without reduction to a primitive element) have not been written out.

---

Part: [[11 Algebra Fields Galois|Part XI. Algebra, Fields, Galois]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/11 Algebra Fields Galois/05 Galois Group Concrete Correspondence and Unsolvability of the Quintic|Chapter 5. Galois Group: Concrete Correspondence and Unsolvability of the Quintic]] · [[math/Volume/12 Geometry Manifolds Lie Groups/01 Geometry as Rational and Lattice Structure|Chapter 1. Geometry as a Rational and Lattice Structure—Part XII]] →
