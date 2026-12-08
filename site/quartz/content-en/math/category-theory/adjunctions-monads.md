---
title: "Adjunctions and Monads"
description: "Category Theory › Adjunctions and Monads: Adjunction and the preservation of limits; The monad; A catalogue of dualities."
translationOf: "math/category-theory/adjunctions-monads.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=ff19423258" data-mc-css>

A topic of the branch [[math/category-theory/index|Category Theory]]: 3 subtopics. The text is assembled from sections of chapter 14.5 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#adjunction-and-the-preservation-of-limits" data-router-ignore data-no-popover="true">Adjunction and the preservation of limits</a><a href="#the-monad" data-router-ignore data-no-popover="true">The monad</a><a href="#a-catalogue-of-dualities" data-router-ignore data-no-popover="true">A catalogue of dualities</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## Adjunction and the preservation of limits

### The General Adjunction $F\dashv G$

*From the volume — [chapter 14.5, this section](<math/Volume/14 Category of Systems/05 Adjunctions as a Universal Language of Dualities.md#the-general-adjunction-fdashv-g>).*

An adjunction between categories $C$ and $D$ is a pair of functors $F:C\to D$ (the *left* one) and $G:D\to C$ (the *right* one) together with a *unit* $\eta$ and a *counit* $\varepsilon$:

$$
\eta_c : c \to G(F c), \quad \varepsilon_d : F(G d) \to d,
$$

subject to two *triangle identities*. In the machine layer this is the record `Record Adjunction` (`adj_left` $F$, `adj_right` $G$, `adj_unit`, `adj_counit`); the identities are formalized as `triangle_left`/`triangle_right`, and their conjunction is `is_adjunction`. The identity adjunction $C\dashv C$ (both functors are the identity) serves as a concrete witness (`id_adjunction`, `id_is_adjunction`).
[^1] This is the *algebraic skeleton* of duality: the unit and the counit are “almost inverse” natural passages $1\Rightarrow G F$ and $F G\Rightarrow 1$, and the triangles keep track of their coherence.

**The honest boundary of the record.**  `Record Adjunction` carries the *data* (the unit, the counit) and the triangle identities, but does *not* carry a field for the *naturality* of the unit. For most concrete adjunctions naturality holds; as a field of the record, however, it is absent. This will become important already in the next section: the deep theorem about limits *requires* naturality—and we will present it as an *explicit hypothesis*, not as a tacit assumption.

### What a Right Adjoint Preserves: RAPL

*From the volume — [chapter 14.5, this section](<math/Volume/14 Category of Systems/05 Adjunctions as a Universal Language of Dualities.md#what-a-right-adjoint-preserves-rapl>).*

The main *classical* structural property of adjunctions is the *RAPL slogan*: “**right adjoints
preserve limits**” (Right Adjoints Preserve Limits); dually, left adjoints preserve colimits. In full form this is a theorem about *arbitrary* limits; we prove it by machine for the *terminal* object (the limit of the empty diagram):

$$
\text{if } t \text{ is terminal in } D,\quad\text{then } G t \text{ is terminal in } C
$$

(`right_adjoint_preserves_terminal`). At its basis is the lemma on the *transposition bijection*:

$$
G(\varepsilon_d \circ F h)\circ \eta_c \;=\; h
$$

(`right_adjoint_transpose_roundtrip`), an eight-step diagram chase (the functoriality of $G$, associativity, the naturality of $\eta$, a triangle, units).
[^2]

**An honestly exposed hypothesis.**  Transposition becomes a *bijection* only under the naturality of the unit—and that, as was said, the record `Adjunction` does not carry. Therefore we introduce an *explicit* predicate `unit_natural` and add it to the premises of the theorem. This is not a hidden axiom: the hypothesis is *satisfiable*—for the identity adjunction it is proved (`id_adjunction_unit_natural`), and it holds for any adjunction whose unit is a genuine natural transformation. **A model of honest formalization:** the missing condition is *exposed* as a premise rather than smuggled in silently. (The full RAPL for arbitrary limits is incremental work; the terminal case captures the essence.)

**Formalization of the subtopic:** [[math/db/src/category/RightAdjointPreservesLimits.v.md|RightAdjointPreservesLimits.v]] · [[math/db/src/stdlib/Adjunction.v.md|Adjunction.v]]

## The monad

### The Monad: The Trace of an Adjunction

*From the volume — [chapter 14.5, this section](<math/Volume/14 Category of Systems/05 Adjunctions as a Universal Language of Dualities.md#the-monad-the-trace-of-an-adjunction>).*

Every adjunction has a “shadow” on one side—the *monad* $T=G\circ F$ (and, dually, the *comonad* $F\circ G$). A monad is a pattern of computation: a type constructor with `return` and `bind`, subject to three laws (left/right unit, associativity). In the machine layer this is `Record Monad` with the instances `Option`/`List`/`Result`, Kleisli composition (`kleisli_assoc`), and `m_map`.
[^3]

**An honest boundary.**  The *general* theorem “every adjunction induces a monad” has *not* been formalized by us as a *single* machine result (it requires naturality and the triangles assembled into $\mu,\eta$). Both supports, however, are machine-checked separately: (1) the abstract monad laws (`Monad.v`, 0 axioms); (2) the *concrete* monad of the adjunction of levels—in the *process* layer, which inherits `classic`—$T=\texttt{forget}\circ\texttt{embed}$, and by the tightness of 14.4 it *is the identity* (`monad_is_identity`), while the dual comonad $\texttt{embed}\circ\texttt{forget}$ is isomorphic to the identity on the forgettable systems.
[^4] The triviality of this monad is a *sign*, not poverty: a unit that is an isomorphism means that the “round trip” of a level adds nothing.

**Formalization of the subtopic:** [[math/db/src/foundation/ERRLink.v.md|ERRLink.v]] · [[math/db/src/process/ProcessAdjunction.v.md|ProcessAdjunction.v]] · [[math/db/src/stdlib/Monad.v.md|Monad.v]]

## A catalogue of dualities

### The Catalog of the Volume’s Dualities

*From the volume — [chapter 14.5, this section](<math/Volume/14 Category of Systems/05 Adjunctions as a Universal Language of Dualities.md#the-catalog-of-the-volumes-dualities>).*

One and the same pattern “$\dashv$” occurs in the volume three times—in three different encodings. We bring them together in *prose* (a single Coq object would require a deep re-unification: the encodings are heterogeneous).

**(1) Levels (Chapter 14.4).**  $\texttt{embed}\dashv\texttt{forget}$ is a genuine categorical adjunction between $\Sys(L)$ and $\Sys(LS L)$, the machine form of complementarity; its unit is an isomorphism, and it is not an equivalence (because of P1). Tier: **0 axioms, `origin/main`**.

**(2) The Galois theory of fields (Part XI).**  The Galois correspondence for $ℚ[\sqrt2,\sqrt3]$ is an *antitone Galois connection*: the lattice of subgroups of $\Gal$ and the lattice of intermediate fields correspond to each other *by reversing inclusion* (`correspondence_inclusion_reversing`), with $[E:ℚ]=|\Gal|=4$ (`degree_equals_galois_order`), and $V_4$ has exactly $5$ subgroups (`klein_four_subgroups`).
[^5]
The antitone Galois connection is *read* as an adjunction between an order and the *opposite* order—the same skeleton “$\dashv$,” reversing the direction; in the formal layer of XI this is a *concrete* table of correspondence and `correspondence_inclusion_reversing`, not a theorem-object of a full poset adjunction.

**(3) Geometry ${}\leftrightarrow{}$ gauge (Part XII, phase 14A).**  Between ordered geometries (“coarser ${}\leq{}$ finer”) and gauge configurations (“more trivial ${}\leq{}$ more excited”) there is a *Galois connection on orders*: $F\circ G\le\mathrm{id}$ is proved literally (`galois_lower_trivial`: $F(G(gc))$ is more trivial than $gc$), and $\mathrm{id}\le G\circ F$ is read through the uniformization of geometry (`galois_upper`); the theorem `geom_gauge_galois` packages the *components* (preservation of vertices, trivialization of connections, uniformization). The physical meaning: coarser geometry ${}\to{}$ more trivial gauge, and conversely (`galois_physical_meaning`).
[^6] *Important:* here a *strict* categorical adjunction does *not* go through—it was deliberately *weakened* to a Galois connection on partial orders (this is the honest finite-process form of duality).

**What unites the catalog.**  The encodings are *heterogeneous*: `LevelAdjunction` is a pointwise adjunction with hypotheses; the Galois theory of fields consists of lattices on `nat`; geometry–gauge is an order $\le$ over ℚ. They are *not* reduced to one Rocq object `Adjunction`, and the catalog honestly remains a *prose* generalization of a *pattern*, not a single machine theorem. But the pattern is one: *left ${}\dashv{}$ right, unit, counit, triangles*—the language in which the volume speaks of dualities.

### Not Every Bridge Is an Adjunction

*From the volume — [chapter 14.5, this section](<math/Volume/14 Category of Systems/05 Adjunctions as a Universal Language of Dualities.md#not-every-bridge-is-an-adjunction>).*

The discipline of the language requires the converse: being able to say where there is *no* adjunction. The bridge E/R/R${}\to{}$gauge is one of these. There the gauge group is the *group of automorphisms* of the E/R/R category: $\Aut(\mathrm{ERR}_N)$ has $N^2-1$ generators, which combine into $SU(3)\times SU(2)\times U(1)$. This is a *functor* plus a *group of automorphisms*, *not* an adjunction.
[^7] In addition, the identification $\Aut(\mathrm{ERR}_N)\cong SU(N)$ is a *continuum* bridge (it requires a topology, which P4 assigns to process limits), not a discrete machine theorem: what is proved is the *finite* structure (the group, the count of generators), while the Lie group is a conceptual bridge.

The lesson is methodological: the categorical language *distinguishes* patterns—adjunction (levels), Galois connection (fields, geometry–gauge), functor-automorphism (gauge). Lumping everything into “adjunction” would be an overclaim; an honest map calls each pattern by its own name. (A detailed analysis of the bridge and its continuum price is in 14.7.)

**Formalization of the subtopic:** [[math/db/src/algebra/GaloisCorrespondenceQ23.v.md|GaloisCorrespondenceQ23.v]] · [[math/db/src/algebra/GaloisDegreeQ23.v.md|GaloisDegreeQ23.v]] · [[math/db/src/algebra/GaloisQ23.v.md|GaloisQ23.v]] · [[math/db/src/foundation/ERRGaugeFunctorSynthesis.v.md|ERRGaugeFunctorSynthesis.v]] · [[math/db/src/LevelAdjunction.v.md|LevelAdjunction.v]] · [[math/db/src/process/ProcessGGGalois.v.md|ProcessGGGalois.v]] · [[math/db/src/stdlib/Adjunction.v.md|Adjunction.v]]

## Formalization of the Topic

12 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/adjunctions-monads|formalization database]].

[[math/db/src/algebra/GaloisCorrespondenceQ23.v.md|GaloisCorrespondenceQ23.v]] · [[math/db/src/algebra/GaloisDegreeQ23.v.md|GaloisDegreeQ23.v]] · [[math/db/src/algebra/GaloisQ23.v.md|GaloisQ23.v]] · [[math/db/src/category/RightAdjointPreservesLimits.v.md|RightAdjointPreservesLimits.v]] · [[math/db/src/category/SetoidCategory.v.md|SetoidCategory.v]] · [[math/db/src/foundation/ERRGaugeFunctorSynthesis.v.md|ERRGaugeFunctorSynthesis.v]] · [[math/db/src/foundation/ERRLink.v.md|ERRLink.v]] · [[math/db/src/LevelAdjunction.v.md|LevelAdjunction.v]] · [[math/db/src/process/ProcessAdjunction.v.md|ProcessAdjunction.v]] · [[math/db/src/process/ProcessGGGalois.v.md|ProcessGGGalois.v]] · [[math/db/src/stdlib/Adjunction.v.md|Adjunction.v]] · [[math/db/src/stdlib/Monad.v.md|Monad.v]]

<script src="/math/db/assets/math-cards.js?v=e361d79dfb" data-mc-boot></script>

---

[^1]: `src/stdlib/Adjunction.v` (5 Qed, 0 Admitted, 0 axioms; in `origin/main`): `Record Adjunction` (`mkAdj`), `triangle_left`/`_right`, `is_adjunction`, `id_adjunction`, `id_adjunction_triangle_left`/`_right`, `id_is_adjunction`, `id_defect_zero`. (The lemma `adjunction_unique_up_to_iso` in the file is a *placeholder* for the identity case, *not* the general theorem on the uniqueness of the right adjoint: the latter has not been formalized.)
[^2]: `src/category/RightAdjointPreservesLimits.v` (3 Qed, 0 Admitted, 0 axioms; **local layer** `src/category/`, commit `90ebd74`, awaiting `git push`): `unit_natural`, `id_adjunction_unit_natural`, `right_adjoint_transpose_roundtrip`, `right_adjoint_preserves_terminal`.
[^3]: `src/stdlib/Monad.v` (20 Qed, 0 Admitted, 0 axioms; in `origin/main`): `Record Monad`, `m_left_id`/`m_right_id`/`m_assoc`; `OptionMonad`, `ListMonad`, `ResultMonad`; `kleisli_assoc`, `kleisli_id_left`/`_right`, `m_map_id`.
[^4]: `src/process/ProcessAdjunction.v` (the process layer, inherits `classic`; in `origin/main`): `level_monad`, `monad_is_identity`, `monad_unit_is_iso`; `level_comonad`, `comonad_counit_is_iso`.
[^5]: `src/algebra/GaloisQ23.v`, `GaloisDegreeQ23.v`, `GaloisCorrespondence.v` (Part XI, 0 axioms; in `origin/main`): `fixed_by`, `base_fixed_by_all`, `correspondence_inclusion_reversing`, `degree_equals_galois_order`, `klein_four_subgroups`.
[^6]: `src/process/ProcessGGGalois.v` (15 Qed, 0 Admitted; the process layer, imports `Classical` and so inherits `classic`; in `origin/main`): `geom_coarser`, `gauge_more_trivial`, `galois_lower_trivial`, `galois_upper`, `geom_gauge_galois`, `galois_physical_meaning`.
[^7]: `src/foundation/ERRGaugeFunctorSynthesis.v` (9 Qed by grep; the banner says “12”; 0 Admitted; in `origin/main`): `distinction_is_category`, `gauge_is_automorphism`, `generators_match_sm`, `err_gauge_synthesis`.
