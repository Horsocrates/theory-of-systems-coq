---
title: "Galois Theory"
description: "Algebra › Galois Theory: The Galois correspondence for ℚ(√2, √3); The symmetry group of the roots: from S₃ to S₅; The unsolvability of the quintic; Galois in the Theory of Systems: the unified picture and the map of boundaries."
translationOf: "math/algebra/galois-theory.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=ff19423258" data-mc-css>

A topic of the branch [[math/algebra/index|Algebra]]: 4 subtopics. The text is assembled from sections of chapters 11.5 and 11.6 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#the-galois-correspondence-for-ℚ2-3" data-router-ignore data-no-popover="true">The Galois correspondence for ℚ(√2, √3)</a><a href="#the-symmetry-group-of-the-roots-from-s-to-s" data-router-ignore data-no-popover="true">The symmetry group of the roots: from S₃ to S₅</a><a href="#the-unsolvability-of-the-quintic" data-router-ignore data-no-popover="true">The unsolvability of the quintic</a><a href="#galois-in-the-theory-of-systems-the-unified-picture-and-the-map-of-boundaries" data-router-ignore data-no-popover="true">Galois in the Theory of Systems: the unified picture and the map of boundaries</a><a href="#err-analysis" data-router-ignore data-no-popover="true">E/R/R Analysis</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## The Galois correspondence for ℚ(√2, √3)

### A Genuine Galois Correspondence for $ℚ[\sqrt2,\sqrt3]$

*From the volume — [chapter 11.5, this section](<math/Volume/11 Algebra Fields Galois/05 Galois Group Concrete Correspondence and Unsolvability of the Quintic.md#a-genuine-galois-correspondence-for-ℚsqrt2sqrt3>).*

Take the field $E=ℚ[\sqrt2,\sqrt3]$ from 11.1—quadruples of coordinates $a+b\sqrt2+c\sqrt3+d\sqrt6$. Its automorphisms are maps that preserve $+,\cdot$ and are fixed on $ℚ$. Four standard automorphisms are presented, each given by an *explicit* formula on the coordinates (in the mathematical reading they exhaust $\Gal(E/ℚ)$):[^1]

$$
\begin{gathered}
\mathrm{id}; \quad
  \sigma:\ \sqrt2\mapsto-\sqrt2\ (\sqrt3\ \text{fixed}); \\
  \tau:\ \sqrt3\mapsto-\sqrt3\ (\sqrt2\ \text{fixed}); \quad
  \sigma\tau:\ \text{both signs}.
\end{gathered}
$$

Each is an involution ($\sigma^2=\mathrm{id}$), and $\sigma\tau=\tau\sigma$; hence the four automorphisms form the *Klein group* $V_4$.[^2]

The main thing is that the *fixed subfields* here are not postulated but *computed*. An element is fixed by $\sigma$ exactly when its coordinates at $\sqrt2$ and $\sqrt6$ are zero, that is, when it lies in $ℚ[\sqrt3]$; and so for each automorphism:[^3]

$$
\mathrm{Fix}(\sigma)=ℚ[\sqrt3],\quad
  \mathrm{Fix}(\tau)=ℚ[\sqrt2],\quad
  \mathrm{Fix}(\sigma\tau)=ℚ[\sqrt6],\quad
  \mathrm{Fix}(V_4)=ℚ.
$$

Hence an *explicit table* of the Galois correspondence—an order-reversing matching of five subgroups with five intermediate fields:

$$
\{\mathrm{id}\}\!\leftrightarrow\! E,\quad
  \langle\sigma\rangle\!\leftrightarrow\!ℚ[\sqrt3],\quad
  \langle\tau\rangle\!\leftrightarrow\!ℚ[\sqrt2],\quad
  \langle\sigma\tau\rangle\!\leftrightarrow\!ℚ[\sqrt6],\quad
  V_4\!\leftrightarrow\!ℚ.
$$

The larger the subgroup, the smaller the fixed field; the reversal of inclusion is checked on a concrete link ($\mathrm{Fix}(V_4)=ℚ\subseteq\mathrm{Fix}(\sigma)=ℚ[\sqrt3]$).[^4] This is not “equal counts ($5=5$)” but the maps themselves and the subfields themselves; $|{\Gal}|=4=[E:ℚ]$ (11.1).

*For $ℚ[\sqrt2,\sqrt3]$ an explicit table of the Galois correspondence has been built: four explicit automorphisms (the group $V_4$), the computed fixed subfields ($ℚ[\sqrt3],ℚ[\sqrt2],ℚ[\sqrt6],ℚ$), and the order-reversing matching subgroup$ \leftrightarrow$ subfield—the maps and subfields themselves, not a numerical shadow.*

**Formalization of the subtopic:** [[math/db/src/algebra/FieldQ23.v.md|FieldQ23.v]] · [[math/db/src/algebra/GaloisCorrespondenceQ23.v.md|GaloisCorrespondenceQ23.v]] · [[math/db/src/algebra/GaloisQ23.v.md|GaloisQ23.v]]

## The symmetry group of the roots: from S₃ to S₅

### The Symmetry Group of the Roots: From $S_3$ to $S_5$

*From the volume — [chapter 11.5, this section](<math/Volume/11 Algebra Fields Galois/05 Galois Group Concrete Correspondence and Unsolvability of the Quintic.md#the-symmetry-group-of-the-roots-from-s_3-to-s_5>).*

In the general case the Galois group is the symmetries of the *roots* of a polynomial: the permutations of the roots that preserve all the algebraic relations among them. For a polynomial of degree $n$ (in the classical separable case) it is a subgroup of the symmetric group $S_n$.

The group $S_3$ is presented concretely: permutations as functions, transpositions, and a proved *noncommutativity* ($\sigma_{12}\sigma_{23}\neq\sigma_{23}\sigma_{12}$—they act differently already on the element 1).[^5] Noncommutativity is the first sign of rich symmetry: the group of the roots is no longer abelian.

For the *general quintic* (an equation of degree 5) the Galois group is $S_5$ of order $120$, containing the alternating group $A_5$ of order $60$; and $A_5$ is a *simple* nonabelian group.[^6] It is precisely the simplicity of the nonabelian $A_5$ that sets an insurmountable barrier: the passage $S_4\to S_5$ is the Abel–Ruffini threshold—$S_4$ is still solvable, $S_5$ no longer is.

*The Galois group is the role-symmetry of the roots; for degree $n$, a subgroup of $S_n$. $S_3$ is noncommutative (concretely), and for the quintic the group is $S_5$ ($120$), with the simple nonabelian $A_5$ ($60$). The jump $S_4\to S_5$ is the Abel–Ruffini threshold.*

**Formalization of the subtopic:** [[math/db/src/algebra/GaloisCorrespondence.v.md|GaloisCorrespondence.v]] · [[math/db/src/algebra/GaloisGroup.v.md|GaloisGroup.v]] · [[math/db/src/algebra/PermutationGroups.v.md|PermutationGroups.v]] · [[math/db/src/algebra/SolvableGroup.v.md|SolvableGroup.v]]

## The unsolvability of the quintic

### Unsolvability through the Derived Series

*From the volume — [chapter 11.5, this section](<math/Volume/11 Algebra Fields Galois/05 Galois Group Concrete Correspondence and Unsolvability of the Quintic.md#unsolvability-through-the-derived-series>).*

Why does the simplicity of $A_5$ rule out a solution by radicals? A solution by radicals is a tower of extensions, at each storey of which a root ($\sqrt[k]{\cdot}$) is added; in the language of groups this means that the group is *solvable*. ToS formalizes solvability *in earnest*—through the *derived series*:[^7]

$$
G \;\trianglerighteq\; [G,G] \;\trianglerighteq\; [[G,G],[G,G]] \;\trianglerighteq\; \cdots
$$

A group is *solvable* if this series reaches the trivial $\{e\}$. A *perfect* group is one that equals its derived subgroup, $G=[G,G]$: on it the series freezes and never reaches $\{e\}$.

Hence the engine—a proved theorem: *a perfect nontrivial group is not solvable*.[^8] This is the group core of Abel–Ruffini. On the positive side the engine is just as real: *an abelian group is solvable* (the series breaks off at once)—these are exactly the cyclic steps of radicals; for illustration, a concrete example $ℤ/2$ is built.[^9]

Now the quintic—in the *classical reading* on top of the engine. For $A_5$ the classical fact is this: its commutator subgroup is nontrivial and normal, and by simplicity it equals all of $A_5$—hence $A_5$ is perfect. Then the engine gives: $A_5$ (and $S_5$, which contains it) is not solvable, whence the general quintic is not solvable by radicals.[^10]

**An honest premise.** Where is the boundary here? The *engine* itself (perfect nontrivial$ \Rightarrow$ not solvable) is proved in full. But the *simplicity of $A_5$*—heavy finite combinatorics on 60 elements (an enumeration of normal subgroups)—is fed into the engine as an *explicit premise* “$A_5$ is perfect,” not derived inside it. This is a *premise, not an axiom*: the file remains at *0 axioms*; a heavy finite fact is simply taken as input. Given this premise, unsolvability follows *strictly*—a substantive theorem, not the flag `s5_is_solvable := false`.

*Solvability ${}={}$ the derived series reaches $\{e\}$; a perfect (self-derived) group does not. The theorem (0 axioms): a perfect nonabelian/nontrivial group is not solvable. The application to the quintic ($A_5$ perfect $\Rightarrow S_5$ not solvable) goes on top of the engine as a classical reading with explicit premises (the simplicity/perfectness of $A_5$, $A_5$ as the commutator subgroup of $S_5$); the engine itself is complete.*

**Formalization of the subtopic:** [[math/db/src/algebra/GaloisCorrespondence.v.md|GaloisCorrespondence.v]] · [[math/db/src/algebra/PermutationGroups.v.md|PermutationGroups.v]] · [[math/db/src/algebra/QuinticUnsolvable.v.md|QuinticUnsolvable.v]] · [[math/db/src/algebra/SolvableGroup.v.md|SolvableGroup.v]]

## Galois in the Theory of Systems: the unified picture and the map of boundaries

### Galois-in-ToS: A Unified Picture

*From the volume — [chapter 11.6, this section](<math/Volume/11 Algebra Fields Galois/06 Synthesis and Map of Boundaries.md#galois-in-tos-a-unified-picture>).*

The recurring protagonist of the whole part is the *algebraic tier* (the degree). It governs everything encountered:

- the *field* is a role-extension given by the tier of surds (11.1);
- the *number* is a role-limit of a process tamed by a minimal polynomial whose degree is the tier (11.2);
- *constructibility* is reachability by tier $2$; the Greek impossibilities are the demand for tier $3$, structurally outside the quadratic tower (11.3);
- *finite structures* are finite multiplicative order: roots of unity, norm forms $1,2,4,8$, the fields $\FF_p$ (11.4);
- the *Galois group* is the role-symmetry of the roots (the concrete $V_4$ table for $ℚ[\sqrt2,\sqrt3]$: automorphisms, fixed subfields, reversal of inclusion); unsolvability is a perfect core (11.5).

One and the same tier determines what is *reachable* (the quadratic tower), what is *ruled out* (the cubic tier for the compass, the fivefold axis for a lattice), what is *symmetric* (the Galois group of the roots), and what is *stable* (finite norms). Hence the unified formula of the part. *Within the P4 ontology of ToS*, Galois theory is realized not as a general abstract functorial framework $L/K\mapsto\Aut(L/K)$ but as a *concrete degree-tier, norm-form, and correspondence shadow over $ℚ$*—with a genuine correspondence (for $ℚ[\sqrt2,\sqrt3]$) and a genuine engine of unsolvability. And all of this on finite coordinates; by
`Print Assumptions`, the key files introduce no new logical axioms (some statements of the previous chapters are a mathematical reading on top of this formal core).

*The algebraic tier is the recurring protagonist of Part XI: it governs the reachable, the ruled-out, the symmetric, and the stable. Galois-in-ToS is a concrete tier-norm-correspondence shadow over $ℚ$, finitely actual and requiring no axioms.*

### The Map of Boundaries of Part XI

*From the volume — [chapter 11.6, this section](<math/Volume/11 Algebra Fields Galois/06 Synthesis and Map of Boundaries.md#the-map-of-boundaries-of-part-xi>).*

Let us gather everything into an honest map. It has three layers.

| **Layer** | **Content** | **Price** |
|---|---|---|
| *Built (0 axioms)* | the whole cluster: extensions of $ℚ$ and degree-tier, the Greek impossibilities, the crystallographic restriction, norm forms, $\FF_p$, $S_3$ and the numerical layer of $S_5$; the concrete $V_4$ Galois table for $ℚ[\sqrt2,\sqrt3]$ (automorphisms, fixed subfields), the general Gauss’s lemma, the solvability engine (perfect nonabelian$ \Rightarrow$ not solvable); a concrete splitting field; **the closure of $ℚ$ as a process** | none |
| *Labor backlog (not an exclusion)* | the abstract correspondence $L/K\mapsto\Aut(L/K)$ for an *arbitrary* $L/K$; the simplicity of $A_5$ *inside* the engine (finite combinatorics on 60 elements); the full Abel–Ruffini theorem; the Fundamental Theorem of Galois theory in general; the general tower law | role-limit / labor |
| *The prices of Part X* | the Axiom of Choice—for the closure of an *arbitrary* field (but not of $ℚ$!); the continuum—for embedding into the analytic $ℝ$/$ℂ$ | AC / continuum |

The main result of the map—and of the whole part. *In the formalized algebraic layer of Part XI there is not a single new P4 exclusion.* (The completed $\overline{ℚ}$ as a single object would still receive the P4 diagnosis of a completed totality—but this is exactly why the chapter reads it as a *process*, not as an Element.) In Part X the boundary contained *exclusions*: the Axiom of Choice in completed-object form is P4-incompatible. Here, by contrast, everything not done is of the kind “*labor* or *role-limit*”: large but in principle finitely constructive tasks (the simplicity of $A_5$ is a finite check; the closure of $ℚ$ is a constructive tower; the general Abel–Ruffini is finite for each polynomial). And the only genuine ineliminable *prices* nearby—the Axiom of Choice (for arbitrary fields) and the continuum (for embedding into $ℝ$/$ℂ$)—*have already been named and assessed in Part X*, and $ℚ$ itself does not pay them. Algebra over $ℚ$ turns out to be ontologically *almost free*.

*The map of boundaries has three layers: built (0 axioms, including the closure-as-process); labor backlog (the abstract functor, the simplicity of $A_5$, the full Abel–Ruffini); the prices of Part X (choice, the continuum, which $ℚ$ does not pay). There is no new P4 exclusion—unlike in Part X.*

**Formalization of the subtopic:** [[math/db/src/algebra/QuinticUnsolvable.v.md|QuinticUnsolvable.v]] · [[math/db/src/foundation/H1AlgebraicDecider.v.md|H1AlgebraicDecider.v]] · [[math/db/src/ToS_Axioms.v.md|ToS_Axioms.v]]

## E/R/R Analysis

The E/R/R analysis of chapters 11.5 and 11.6: this is their home topic — its subtopics take up most of the chapter.

### E/R/R Analysis and Honest Boundaries (chapter 11.5)

*From the volume — [chapter 11.5, this section](<math/Volume/11 Algebra Fields Galois/05 Galois Group Concrete Correspondence and Unsolvability of the Quintic.md#err-analysis-and-honest-boundaries>).*

Let us gather the structure of the chapter in the generating order.

| **Layer** | **Content** |
|---|---|
| *Rules* (L5) | the Galois correspondence as a rule (subgroup ${}\leftrightarrow{}$ fixed subfield, reversal of order); solvability as a rule (the derived series reaches $\{e\}$); composition of automorphisms / permutations |
| *Roles* (L4) | Galois group ${}={}$ the role-symmetry of the roots ($V_4$ for $ℚ[\sqrt2,\sqrt3]$; $S_n$ in general); solvability ${}={}$ a role-limit (the series collapses to $\{e\}$); unsolvability ${}={}$ a perfect core (a self-derived group) |
| *Elements* (L1${}+{}$P4) | finite data: four automorphisms as coordinate formulas, fixed subfields, the permutations $S_3/S_5$, steps of the derived series; the abstract correspondence $L/K\mapsto\Aut(L/K)$ for an arbitrary $L/K$ is *not* an Element |

**Well-formedness.** The correspondence is well-formed: each automorphism is a homomorphism fixed on $ℚ$; the fixed subfields are computed; inclusion is reversed (on a concrete link). The engine is well-formed: solvability is defined via the derived series, and perfectness gives strict unsolvability.

**What it yields.** An explicit table of the correspondence $V_4\leftrightarrow$ subfields for $ℚ[\sqrt2,\sqrt3]$. A concrete noncommutative $S_3$ and a numerical layer of $S_5$ ($120$, $A_5$ as a marker of simplicity). A genuine engine: perfect nonabelian$ \Rightarrow$ not solvable; abelian$ \Rightarrow$ solvable. The unsolvability of the quintic under explicit premises (the classical reading).

**Diagnosis.** The root error is the reification of *the Galois group as a completed object-functor* and the “solution” of an equation through the properties of this object. ToS: symmetry is encoded *concretely* (automorphisms, permutations), and unsolvability is a structural property (a perfect core), not the magic of abstraction.

**Honest boundaries (the key point).** *(a)* The correspondence is built for the
*concrete* $ℚ[\sqrt2,\sqrt3]$ (an explicit table, without a separate bijection object and without a classification of all automorphisms); the abstract correspondence $L/K\mapsto\Aut(L/K)$ for an arbitrary $L/K$ and the Fundamental Theorem in full generality are not built. *(b)* The engine of unsolvability is complete (perfect$ \Rightarrow$ not solvable, 0 axioms), but the simplicity of $A_5$ is taken as a *premise* (heavy finite combinatorics—backlog labor, not an axiom). *(c)* There is no full Abel–Ruffini theorem (quintic$ \to S_5$ via irreducibility ${}+{}$ the equivalence “radical tower ${}\Leftrightarrow{}$ solvable group”). Important: *there is not a single new P4 exclusion here*—everything not done is of the kind “labor / role-limit” (in detail, 11.6).

*The Galois group is the role-symmetry of the roots, encoded concretely (the explicit $V_4$ correspondence); unsolvability is a perfect core (the engine, 0 axioms, under the premise of the simplicity of $A_5$). The boundary is labor and role-limits (the abstract functor, the full Abel–Ruffini), not a P4 exclusion.*

### E/R/R Analysis of Part XI (chapter 11.6)

*From the volume — [chapter 11.6, this section](<math/Volume/11 Algebra Fields Galois/06 Synthesis and Map of Boundaries.md#err-analysis-of-part-xi>).*

Let us gather the whole part in the generating order.

| **Layer** | **Content** |
|---|---|
| *Rules* (L5) | the minimal polynomial (the rule of algebraicity); the general Gauss’s lemma / rational root test (whether the process will close in $ℚ$); the criterion of constructibility (tier $2^k$) and the integrality of the trace; the multiplicativity of the norm ($1,2,4,8$); the Galois correspondence (subgroup ${}\leftrightarrow{}$ subfield); solvability (the derived series reaches $\{e\}$) |
| *Roles* (L4) | field ${}={}$ role-extension; degree ${}={}$ tier; number ${}={}$ role-limit; constructibility ${}={}$ the role of reachability by tier $2$; finite structures ${}={}$ roles of finite order; Galois group ${}={}$ the role-symmetry of the roots; closure ${}={}$ role-process (a tower) |
| *Elements* (L1${}+{}$P4) | everywhere finite data over $ℚ$: coordinates of extensions, lists of coefficients, approximations, permutations, elements of $\FF_p$, automorphisms as formulas, rungs of the tower; completed totalities (the functor $\Aut$, $\overline{ℚ}$-as-an-object) are *not* Elements |

**Well-formedness.** Each role is constituted by its rule, and at each stage only finite Elements are actual; completed objects are not instantiated but replaced by processes or concrete encodings. No component requires completed infinity as an Element.

**What it yields.** A coherent algebra over $ℚ$ on finite coordinates (the key files: 0 new axioms by `Print Assumptions`): tiers, impossibilities, norms, finite fields, the concrete $V_4$ Galois table, the engine of unsolvability (perfect nonabelian$ \Rightarrow$ not solvable), and the closure as a process.

**Diagnosis.** The root error of the whole classical frame is the reification of *completed algebraic totalities* (the abstract Galois functor, the splitting field, the closure-object) and the solving of problems through their properties. ToS returns the categories: rule, role, process—instead of a completed object.

**Honest boundaries.** Listed in the map (§11.6.4): the abstract functor for an arbitrary $L/K$, the simplicity of $A_5$ in the engine, the full Abel–Ruffini—labor/role-limits; choice and the continuum—the prices of Part X. There are no new P4 exclusions.

*The whole of Part XI: rules (tier, norms, correspondence, solvability) $\to$ roles (field, degree, number, symmetry, closure-process) $\to$ finite Elements over $ℚ$. Completed totalities are replaced by processes and encodings; 0 axioms.*

## Formalization of the Topic

18 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/galois-theory|formalization database]].

[[math/db/src/algebra/FieldExtension.v.md|FieldExtension.v]] · [[math/db/src/algebra/FieldQ23.v.md|FieldQ23.v]] · [[math/db/src/algebra/GaloisCorrespondence.v.md|GaloisCorrespondence.v]] · [[math/db/src/algebra/GaloisCorrespondenceQ23.v.md|GaloisCorrespondenceQ23.v]] · [[math/db/src/algebra/GaloisDegreeQ23.v.md|GaloisDegreeQ23.v]] · [[math/db/src/algebra/GaloisGroup.v.md|GaloisGroup.v]] · [[math/db/src/algebra/GaloisQ23.v.md|GaloisQ23.v]] · [[math/db/src/algebra/PermutationGroups.v.md|PermutationGroups.v]] · [[math/db/src/algebra/PrimeField.v.md|PrimeField.v]] · [[math/db/src/algebra/QuadraticTower.v.md|QuadraticTower.v]] · [[math/db/src/algebra/QuinticUnsolvable.v.md|QuinticUnsolvable.v]] · [[math/db/src/algebra/RationalRootTest.v.md|RationalRootTest.v]] · [[math/db/src/algebra/SolvableGroup.v.md|SolvableGroup.v]] · [[math/db/src/foundation/H1AlgebraicDecider.v.md|H1AlgebraicDecider.v]] · [[math/db/src/stdlib/CrystallographicOrders.v.md|CrystallographicOrders.v]] · [[math/db/src/stdlib/CrystallographicRestriction.v.md|CrystallographicRestriction.v]] · [[math/db/src/stdlib/HurwitzTower.v.md|HurwitzTower.v]] · [[math/db/src/ToS_Axioms.v.md|ToS_Axioms.v]]

<script src="/math/db/assets/math-cards.js?v=e361d79dfb" data-mc-boot></script>

---

[^1]: `GaloisQ23.v`: `a_id`, `a_sig`, `a_tau`, `a_st`. The file checks their action, their being homomorphisms (`sig_add`/`sig_mul`, etc.), their fixing $ℚ$ (`base_fixed_by_all`), the compositions, and the fixed subfields; the *classification* “every automorphism is one of these four” is not proved in the file (mathematical reading).
[^2]: `sig_invol`, `sig_tau_eq_st` ($\sigma\circ\tau=\sigma\tau$), `V4_abelian` ($\sigma\tau=\tau\sigma$).
[^3]: `fix_sig_iff`: $\mathrm{fixed\_by}\ \sigma\ u \Leftrightarrow (c_1=0\wedge c_3=0)$, that is, $u\inℚ[\sqrt3]$; similarly `fix_tau_iff` ($ℚ[\sqrt2]$), `fix_st_iff` ($ℚ[\sqrt6]$), `fix_V4_iff` ($ℚ$).
[^4]: `correspondence_inclusion_reversing` (`GaloisQ23.v`)—one concrete inclusion; the full bijection of all five objects is the mathematical reading of this explicit table, not a separate formal object.
[^5]: `GaloisGroup.v`: `perm_compose`, `transpose`, `s3_non_commutative` (with the witnesses `s3_12_23_at_1`${}=2$ versus `s3_23_12_at_1`${}=3$); `s3_order`${}=6$.
[^6]: `GaloisCorrespondence.v`: `s5_order`${}=120$, `a5_order`${}=60$, `a5_is_simple`—this is a *numerical marker* (`a5_normal_subgroup_count`${}=2$), not a machine enumeration of all normal subgroups of $A_5$. This is a numerical/constant layer; the genuine engine of unsolvability is in §11.5.4.
[^7]: `algebra/SolvableGroup.v` (0 axioms): the abstract group `GroupStr`—a record in which the group axioms (associativity, the neutral element, the inverse) enter as *fields of the structure*, not as global axioms of the theory; further, the commutator, `IsDerived` (the derived subgroup as the smallest one containing all commutators), and the inductive predicate `SolvableFrom`.
[^8]: `perfect_nontrivial_not_solvable` (`SolvableGroup.v`): if $G$ coincides with its derived subgroup and contains a non-identity element, then $G$ is not solvable. Proved constructively, 0 axioms.
[^9]: `abelian_solvable` and `boolGroup_solvable` (`SolvableGroup.v`).
[^10]: The formal `quintic_galois_group_not_solvable` (`SolvableGroup.v`) proves precisely the engine: *a perfect nonabelian group is not solvable*. The links “$A_5$ is perfect,” “$A_5$ is the commutator subgroup of $S_5$,” and “the general quintic has the group $S_5$” are not derived in the file—they are supplied as explicit premises / the classical reading.
