---
title: "Chapter 5. Adjunctions as a Universal Language of Dualities"
lang: en
translationOf: "math/Том Математика/14 Категория систем/05 Сопряжения как универсальный язык двойственностей.md"
sourceBlob: 8914ba25c3f8329407dba2b61e4eba08400def12
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

Chapter 14.4 presented *one* adjunction—$\texttt{embed}\dashv\texttt{forget}$, the crown of complementarity. This chapter raises its sights: an adjunction is a **universal language of
dualities**, not a one-off construction. One and the same pattern, “left ${}\dashv{}$ right, unit, counit, triangles,” recurs throughout the volume—from levels to Galois theory and geometry–gauge.

We do three things. First, we write out the *general* adjunction $F\dashv G$ (between any categories, not only between levels). Second, we prove the main structural consequence: **a right adjoint preserves limits** (RAPL)—by machine for the terminal object, products and equalizers, with an *honestly exposed* naturality hypothesis. Third, we unfold the *catalog of the volume’s dualities* and honestly mark where a bridge is an adjunction and where it is a different pattern.

**The tiers of the chapter (by the compiler).** The general $F\dashv G$ and the monad are in `stdlib/` (0 axioms); RAPL is in the layer `src/category/` (0 axioms); the geometry–gauge pair is in the process layer (0 axioms); the Galois theory of fields is Part XI (0 axioms). We mark each anchor explicitly.

## The General Adjunction $F\dashv G$

An adjunction between categories $C$ and $D$ is a pair of functors $F:C\to D$ (the *left* one) and $G:D\to C$ (the *right* one) together with a *unit* $\eta$ and a *counit* $\varepsilon$:

$$
\eta_c : c \to G(F c), \quad \varepsilon_d : F(G d) \to d,
$$

subject to two *triangle identities*. In the machine layer this is the record `Record Adjunction` (`adj_left` $F$, `adj_right` $G$, `adj_unit`, `adj_counit`); the identities are formalized as `triangle_left`/`triangle_right`, and their conjunction is `is_adjunction`. The identity adjunction $C\dashv C$ (both functors are the identity) serves as a concrete witness (`id_adjunction`, `id_is_adjunction`); the substantive instances of the record are the adjunction of levels `LevelAdj` (14.4) and the adjunctions on orders (below). An adjoint functor is determined up to natural isomorphism: both the right one (`right_adjoint_unique_up_to_nat_iso`) and the left one (`left_adjoint_unique_up_to_nat_iso`); for right adjoints the isomorphism compatible with the units is unique. [^1] This is the *algebraic skeleton* of duality: the unit and the counit are “almost inverse” natural passages $1\Rightarrow G F$ and $F G\Rightarrow 1$, and the triangles keep track of their coherence.

**The honest boundary of the record.**  `Record Adjunction` carries the *data* (the unit, the counit) and the triangle identities, but does *not* carry a field for the *naturality* of the unit. For most concrete adjunctions naturality holds; as a field of the record, however, it is absent. This will become important already in the next section: the deep theorem about limits *requires* naturality—and we will present it as an *explicit hypothesis*, not as a tacit assumption.

## What a Right Adjoint Preserves: RAPL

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

**An honestly exposed hypothesis.** Transposition becomes a *bijection* only under the naturality of the unit—and that, as was said, the record `Adjunction` does not carry. Therefore we introduce an *explicit* predicate `unit_natural` and add it to the premises of the theorem. This is not a hidden axiom: the hypothesis is *satisfiable*—for the identity adjunction it is proved (`id_adjunction_unit_natural`), and it holds for any adjunction whose unit is a genuine natural transformation. **A model of honest formalization:** the missing condition is *exposed* as a premise rather than smuggled in silently. Under the full set of conditions (`is_natural_adjunction`: the naturality of the unit and the counit and both triangles) a right adjoint also preserves binary products (`right_adjoint_preserves_products`) and equalizers (`right_adjoint_preserves_equalizers`), and a left adjoint preserves the initial object (`left_adjoint_preserves_initial`) and binary coproducts (`left_adjoint_preserves_coproducts`). RAPL is not written as one theorem for an arbitrary diagram: this is a horizon.

## The Monad: The Trace of an Adjunction

Every adjunction has a “shadow” on one side—the *monad* $T=G\circ F$ (and, dually, the *comonad* $F\circ G$). A monad is a pattern of computation: a type constructor with `return` and `bind`, subject to three laws (left/right unit, associativity). In the machine layer this is `Record Monad` with the instances `Option`/`List`/`Result`, Kleisli composition (`kleisli_assoc`), and `m_map`.
[^3]

**From adjunction to monad.** The general theorem is written: under the full set of conditions of an adjunction $F\dashv G$, the functor $T=G\circ F$, the unit $\eta$ and the multiplication $\mu_c=G(\varepsilon_{Fc})$ form a monad—the record `CatMonad` with naturality and three laws (`monad_of_adjunction`). On the category of types `TypeCat` every such monad is translated into the computational record `Monad` (`stdlib_monad_of_typecat_monad`). For the adjunction of levels the monad $T=\texttt{forget}\circ\texttt{embed}$, by the tightness of 14.4, *is the identity* on objects (`level_system_monad_on_objects`; in the process layer, `monad_is_identity`), while the dual comonad $\texttt{embed}\circ\texttt{forget}$ is isomorphic to the identity on the forgettable systems. All of this is without axioms. [^4] The triviality of this monad is a *sign*, not poverty: a unit that is an isomorphism means that the “round trip” of a level adds nothing.

## The Catalog of the Volume’s Dualities

One and the same pattern “$\dashv$” occurs in the volume three times—in three different encodings. We bring them together in *prose* (a single Coq object would require a deep re-unification: the encodings are heterogeneous).

**(1) Levels (Chapter 14.4).** $\texttt{embed}\dashv\texttt{forget}$ is a genuine categorical adjunction between $\Sys(L)$ and $\Sys(LS L)$, the machine form of complementarity; its unit is an isomorphism; `forget` is partial (P1), and this obstruction stands at the level of the identity of the witness: up to isomorphism, neighboring levels above the bottom are equivalent (`level_equiv_above_bottom`, 14.4). Tier: **0 axioms**.

**(2) The Galois theory of fields (Part XI).** The Galois correspondence for $ℚ[\sqrt2,\sqrt3]$ is an *antitone Galois connection*: the lattice of subgroups of $\Gal$ and the lattice of intermediate fields correspond to each other *by reversing inclusion*. In the formal layer of XI these are theorems about the whole lattice: $V_4$ has exactly $5$ subgroups (`v4_subgroups_exactly_five`); inclusion is reversed for every pair of subgroups and in both directions (`galois_inclusion_reversing`); a subgroup is recovered from its fixed field (`Stab_Fix`); $[E:ℚ]=|\Gal|=4$ (`degree_equals_galois_order`). [^5] The antitone Galois connection is an adjunction between an order and the *opposite* order—the same skeleton “$\dashv$,” reversing the direction. A preorder is written as a category with at most one arrow between two elements (`PreorderCat`); a Galois connection and an adjunction of such categories are one and the same (`preorder_adjunction_iff_galois`). The Galois correspondence for $ℚ[\sqrt2,\sqrt3]$ is set out as an instance of the record `Adjunction` (`q23_galois_adjunction`): its counit is an isomorphism on every subgroup (`q23_counit_iso_on_subgroups`), and its unit on every intermediate subalgebra for which it is decided whether $\sqrt2$, $\sqrt3$ and $\sqrt6$ belong to it (`q23_unit_iso_on_subfields`).

**(3) Geometry ${}\leftrightarrow{}$ gauge (Part XII, phase 14A).** Between geometries (“coarser ${}\leq{}$ finer”) and gauge configurations (“more trivial ${}\leq{}$ more excited”) the *components* of duality are proved: $F(G(gc))$ is more trivial than $gc$ on every connection (`galois_lower_trivial`), and all edges of $G(F(\mathcal G))$ receive one and the same length $\tfrac12$ (`galois_upper`); `geom_gauge_galois` assembles them, and the reading is in `galois_physical_meaning`. [^6] *Important:* this pair does not serve as a Galois connection on the geometries and configurations themselves. When the graph changes, $F$ does not preserve order (`F_obj_not_monotone_on_geom_coarser`, `F_obj_not_monotone_same_vertices`); the inequality $\mathcal G\le G(F(\mathcal G))$ fails already for a loop of length $1$ (`geom_coarser_GF_fails_for_length_one`). The exact adjunction holds on quantities: between the defect of a connection $d\ge 0$ and the effective length $w\in(0,1]$, the maps $d\mapsto 1/(1+d)$ and $w\mapsto(1-w)/w$ form a Galois connection and an instance of the record `Adjunction` (`defect_length_galois_adjunction`).

**What unites the catalog.** Three lines are reduced to one record `Adjunction`: levels (`LevelAdj`), the Galois theory of fields (`q23_galois_adjunction`) and the law of effective length (`defect_length_galois_adjunction`); each satisfies `is_natural_adjunction`. The pattern is one: *left ${}\dashv{}$ right, unit, counit, triangles*—the language in which the volume speaks of dualities.

## Not Every Bridge Is an Adjunction

The discipline of the language requires the converse: being able to say where there is *no* adjunction. The bridge E/R/R${}\to{}$gauge is one of these. There the gauge group is the *group of automorphisms* of the E/R/R category; the number of generators $N^2-1$ is set by definition (that of $U(1)$ by a separate one), and from them the count adds up to $SU(3)\times SU(2)\times U(1)$: $8+3+1=12$. This is a *mapping of objects* plus a *group of automorphisms*, *not* an adjunction. [^7] In addition, the identification $\Aut(\mathrm{ERR}_N)\cong SU(N)$ is a *continuum* bridge (it requires a topology, which P4 assigns to process limits), not a discrete machine theorem: what is proved is the *finite* structure—E/R/R is a category, and the automorphisms of each object form a group—while the derivation of the number of generators from the group, and the Lie group, are a horizon (14.7).

The lesson is methodological: the categorical language *distinguishes* patterns—adjunction (levels), Galois connection (fields, effective length), functor-automorphism (gauge). Lumping everything into “adjunction” would be an overclaim; an honest map calls each pattern by its own name. (A detailed analysis of the bridge and its continuum price is in 14.7.)

## E/R/R Analysis: Adjunction as E/R/R

**Rules (L5).** The triangle identities + naturality (honestly exposed where it is needed) + the monad laws; for Galois connections, $F\circ G\le\mathrm{id}\le G\circ F$. These rules *constitute* duality as a structure, not as a metaphor.

**Roles (L4).**  The left adjoint (free-like); the right adjoint (forgetful, *limit-preserving*—RAPL); unit/counit, the passages $1\Rightarrow GF$, $FG\Rightarrow 1$; the monad, the role-trace of the adjunction; the antitone Galois connection, a role-adjunction on *opposite* orders.

**Elements (L1${}+{}$P4).**  Concrete data: `id_adjunction`; $T=\texttt{forget}\circ\texttt{embed}={}$ the identity; the $5$ subgroups of $V_4$ and $[E:ℚ]=4$; the order $\le$ on geometries/gauges. *Not a field of the current record* `Adjunction`: the *naturality* of the unit is needed as a *premise/rule* (exposed as the hypothesis `unit_natural`), not as a ready field of the record. And $\Aut(\mathrm{ERR}_N)\cong SU(N)$ is a continuum limit (P4), not a discrete fact.

| **Component** | **What it determines** | **E/R/R category** |
|---|---|---|
| triangles + naturality + monad laws; $F G\le\mathrm{id}\le GF$ | the constitution of duality | Rule (L5) |
| left ${}\dashv{}$ right; unit/counit; monad-trace | the status of the partner functors | Role (L4) |
| `id_adjunction`; $T={}$ identity; $\lvert V_4\rvert$, $[E:ℚ]$; order $\le$ | computable witnesses | Element (L1${}+{}$P4) |

**P4 diagnostics.** The continuum walls show through precisely in the dualities: $\Aut\cong SU(N)$ requires a topology; the geometry–gauge pair does not serve as an adjunction on the geometries themselves, and the exact adjunction holds between quantities. P4 here is an *indication of scale*, not an exclusion: at the finite-process level duality lives as a connection of the orders of defect and length; its continuum form is a limit, not a ready object.

## What the Chapter Has Prepared

The adjunction has been presented as a *language*: the general $F\dashv G$ with unit, counit, and triangles (`Adjunction.v`); the main consequence—a right adjoint *preserves limits* (RAPL: the terminal object, products, equalizers, by machine, with honestly exposed naturality); the monad as the trace of an adjunction (the general theorem is `monad_of_adjunction`; concretely, the monad of levels, the identity on objects). The catalog of the volume has gathered three dualities (levels / the Galois theory of fields / effective length) under one record and has honestly noted that the bridge E/R/R${}\to{}$gauge is *not* an adjunction but a functor-automorphism.

**Tiers (honestly).** The general adjunction and the monad: `Adjunction.v` (5 `Qed`) + `Monad.v` (20 `Qed`), **0 axioms**. Uniqueness, composition, the preservation of limits and colimits, the monad of an adjunction: `RightAdjointPreservesLimits.v` (3 `Qed`) + `AdjunctionCompleteness.v` (38 `Qed`), **0 axioms**. The adjunction of levels: `LevelForgetFunctor.v` (8 `Qed`), **0 axioms**. The Galois theory of fields: Part XI and `EquivalenceAndGalois.v` (31 `Qed`), **0 axioms**. Geometry–gauge: `ProcessGGGalois.v` (15 `Qed`), the process layer: all its 17 declarations are closed—**0 axioms**.

Next comes Chapter 14.6: *processes as universal constructions* (P4: limits and colimits are processes) and the *topos kit* of `SetoidCat` (finite (co)limits, cartesian closedness, a predicate subobject classifier)—two readings of universal constructions, the process one and the setoid-topos one.

---

[^1]: `src/stdlib/Adjunction.v` (5 `Qed`, 0 `Admitted`, 0 axioms): `Record Adjunction` (`mkAdj`), `triangle_left`, `triangle_right`, `is_adjunction`, `id_adjunction`, `id_adjunction_triangle_left`, `id_adjunction_triangle_right`, `id_is_adjunction`, `id_defect_zero` (the lemma `id_adjunction_is_adjunction` repeats `id_is_adjunction`). The full constructive theory of adjunctions is unfolded in `src/category/AdjunctionCompleteness.v` (38 `Qed`, 0 axioms): `is_natural_adjunction`, the equivalence with a natural bijection of Hom-sets (`HomAdjBijection`, `hom_bijection_of_adj`, `adj_from_hom_bijection_valid`), the uniqueness of the right and the left adjoint up to a canonical natural isomorphism (`right_adjoint_unique_up_to_nat_iso`, `left_adjoint_unique_up_to_nat_iso`), the composition of adjunctions (`compose_adjunction_valid`) and the corpus instance `level_adj_is_natural_adjunction` (from `src/LevelForgetFunctor.v`, 8 `Qed`).
[^2]: `src/category/RightAdjointPreservesLimits.v` (3 `Qed`, 0 `Admitted`, 0 axioms): `unit_natural`, `id_adjunction_unit_natural`, `right_adjoint_transpose_roundtrip`, `right_adjoint_preserves_terminal`. The general finite case of RAPL and the dual LAPL are proved in `src/category/AdjunctionCompleteness.v` (38 `Qed`, 0 axioms): `right_adjoint_preserves_products`, `right_adjoint_preserves_equalizers`, `left_adjoint_preserves_initial`, `left_adjoint_preserves_coproducts`; for the interlevel adjunction `LevelAdj` they yield `forget_functor_preserves_terminal` and `embed_to_forgettable_preserves_initial`.
[^3]: `src/stdlib/Monad.v` (20 `Qed`, 0 `Admitted`, 0 axioms): `Record Monad`, `m_left_id`, `m_right_id`, `m_assoc`; `OptionMonad`, `ListMonad`, `ResultMonad`; `kleisli_assoc`, `kleisli_id_left`, `kleisli_id_right`, `m_map_id`. The general theorem “every natural adjunction induces a categorical monad” is proved in `src/category/AdjunctionCompleteness.v` (38 `Qed`, 0 axioms): `CatMonad`, `monad_of_adjunction`, the instance on the categories of systems `level_system_monad` (on objects it is the identity: `level_system_monad_on_objects`) and the bridge from `CatMonad` on `TypeCat` to the computational record `Monad` (`stdlib_monad_of_typecat_monad`, `adjunction_on_typecat_yields_stdlib_monad`).
[^4]: `src/process/ProcessAdjunction.v` (the process layer; all 37 declarations closed by `Print Assumptions`): `level_monad`, `monad_is_identity`, `monad_unit_is_iso`; `level_comonad`, `comonad_counit_is_iso`.
[^5]: `src/algebra/GaloisCorrespondenceQ23.v` (Part XI; 51 `Qed`; all declarations closed by `Print Assumptions`): `galois_group_is_V4`, `v4_subgroups_exactly_five`, `Fix_is_subfield`, `Stab_Fix`, `galois_inclusion_reversing`, `intermediate_closed`; the summary is `galois_correspondence_Q23`. The basis is `src/algebra/GaloisQ23.v` (`fixed_by`, `base_fixed_by_all`; `correspondence_inclusion_reversing` is a single inclusion in coordinates) and `src/algebra/GaloisDegreeQ23.v` (`degree_equals_galois_order`). The preorder category `PreorderCat`, the equivalence of a Galois connection and an adjunction (`preorder_adjunction_iff_galois`) and the packaging of $\mathrm{Stab}\dashv\mathrm{FixP}$ for $ℚ[\sqrt2,\sqrt3]/ℚ$ into an instance of the record `Adjunction` are set out in `src/category/EquivalenceAndGalois.v` (31 `Qed`, 0 axioms): `q23_galois_adjunction`, `q23_galois_is_natural_adjunction`, the invertibility of the counit on the five subgroups of $V_4$ (`q23_counit_iso_on_subgroups`) and of the unit on the intermediate subalgebras with decided membership of $\sqrt2,\sqrt3,\sqrt6$ (`q23_unit_iso_on_subfields`).
[^6]: `src/process/ProcessGGGalois.v` (15 `Qed`, 0 `Admitted`; the process layer; all 17 declarations closed by `Print Assumptions`): `geom_coarser`, `gauge_more_trivial`, the pointwise properties of the trivialization of connections and the uniformization of lengths `galois_lower_trivial`, `galois_upper`, `geom_gauge_galois`, `galois_physical_meaning` (over the categories and functors of `src/process/ProcessGeomCategory.v`, 24 `Qed`; `src/process/ProcessGaugeCategory.v`, 20 `Qed`; `src/process/ProcessGeomGaugeFunctor.v`, 23 `Qed`; and the class of effective lengths `src/process/ProcessUniversalAdjunction.v`, 24 `Qed`—19 explicit declarations and 10 `Next Obligation` obligations, all 29 closed). In `src/category/EquivalenceAndGalois.v` (31 `Qed`, 0 axioms) it is proved that with a changing graph `F_obj` is not monotone from `geom_coarser` to `gauge_more_trivial` (`F_obj_not_monotone_on_geom_coarser`, `F_obj_not_monotone_same_vertices`), and that the inequality `geom_coarser` between a geometry and its image under the composite of `G_obj` after `F_obj` fails for an edge length $1\ne 1/2$ (`geom_coarser_GF_fails_for_length_one`); there too, on rational defects $d\ge 0$ and thresholds of effective length $w\in(0,1]$ for the law $1/(1+d)$, the exact Galois adjunction `defect_length_galois_adjunction` is built (`defect_length_galois_is_natural_adjunction`).
[^7]: `src/foundation/ERRGaugeFunctorSynthesis.v` (9 Qed; 0 Admitted): `distinction_is_category`, `gauge_is_automorphism`, `generators_match_sm`, `err_gauge_synthesis`.

---

Part: [[14 Category of Systems|Part XIV. The Category of Systems]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/14 Category of Systems/04 Functors Between Levels and Adjunction|Chapter 4. Functors between Levels and Adjunction]] · [[math/Volume/14 Category of Systems/06 Processes as Universal Constructions Setoid as Topos|Chapter 6. Processes as Universal Constructions; Setoid as a Topos]] →
