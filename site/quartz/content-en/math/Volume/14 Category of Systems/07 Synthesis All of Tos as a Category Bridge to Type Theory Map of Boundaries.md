---
title: "Chapter 7. Synthesis: All of ToS as a Category; the Bridge to Type Theory; the Map of Boundaries"
lang: en
translationOf: "math/Том Математика/14 Категория систем/07 Синтез вся ToS как категория; мост к теории типов; карта границ.md"
sourceBlob: 3f88f3625c3ab482cc9e544c11aa98b8ff49ebaa
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

This is the finale of Part XIV. The path traveled: the category as a metasystem (14.1), functors and Yoneda (14.2), the category of systems $\Sys(L)$ with the core of P3 (14.3), the adjunction of levels $\texttt{embed}\dashv\texttt{forget}$ as complementarity (14.4), adjunctions as a language of dualities (14.5), processes and the topos layer as P4 (14.6). It remains to close the circle with three moves:

- to show that **E/R/R itself is a category** (rather than “has a categorical structure”);
- to build a **bridge to type theory** (Curry–Howard as a link);
- to gather in one place the **map of boundaries of Part XIV**—the universe walls, the place of the law of excluded middle, the continuum price, what is NOT formalized.

The flagship of the part, toward which everything led: **the key principles of ToS receive a categorical form as
universal properties**—complementarity is an adjunction, P3 is “isomorphism ${}\neq{}$ Leibniz equality,” P4 is “limits are processes.” The categorical language is the *language* of ToS, not its new subject matter.

## All of E/R/R Is a Category

The highest claim of the synthesis: the E/R/R triad is a *category in the exact sense*—an instance of the same record `Category` as the other categories of the part (`ERRCat`; the exact scope is given below). The objects are finite role-labeled structures (`ERRObject`: the number of elements, the number of roles, the assignment of roles, the rules-interactions). Concrete objects: `err_primary` (2 elements, 2 roles), `err_ternary` ($3,3$), `err_reflexive` ($1,1$)—finite E/R/R seeds which, in the *physical-geometric* reading, correspond to the future $SU(2)$-, $SU(3)$-, and $U(1)$-motifs (this is a reading, not a theorem of the file). An arrow $A\to B$ (`ERRArrow`) is a map that lands in the carrier of $B$ and preserves roles and rules; two arrows are equal when they coincide on the carrier of the source. Arrows run between *different* objects: they order the seeds in one direction—from `err_reflexive` to `err_primary` and from `err_primary` to `err_ternary`; there are no reverse arrows (`seeds_ordered_by_arrows`). The laws of the category (identity, associativity, unit laws, the compatibility of composition with the equality of arrows) are machine-checked. [^1]

**The honest scope.** Composition between *different* objects rests on one rule—the *bound*: an arrow lands in the carrier of its target. The rule is forced: there are two maps that preserve roles and rules and are free of the bound, and their composite does not preserve the roles (`unbounded_morphisms_do_not_compose`); this is where the early attempts stopped, left in the original file under `Abort`. The bounded endomorphisms of the original file (`ERRBMorphism`) are the arrows $A\to A$ of the category `ERRCat`, and its automorphisms are exactly the isomorphisms $A\to A$ of that category (`automorphism_is_iso`, `iso_gives_automorphism`). The automorphisms of each object form a group: identity, associativity, inverse (`gauge_is_automorphism`). The bridge to gauge—**gauge ${}={}\Aut(\mathrm{ERR}_N)$**—is the chain[^2]

$$
\text{Distinction}\to\text{ERR category}\to\Aut\to(N^2{-}1)\ \text{generators}\to SU(3)\times SU(2)\times U(1).
$$

In this chain it is proved that the objects of E/R/R form a category and that the automorphisms of each object form a group. The number of generators $N^2-1$ is set by definition (`aut_generator_count`), and that of $U(1)$ by a separate definition (`u1_not_from_automorphism`); from them goes the count $8+3+1=12$ (`generators_match_sm`). The derivation of this number from the group of automorphisms is a horizon. In the seeds each element is assigned a role of its own, so every automorphism of theirs is the identity (`seed_automorphisms_trivial`); so is any object built from a nested distinction (`automorphisms_of_objects_from_distinction_trivial`). Symmetry arises where several elements share one role: a permutation of two such elements is an automorphism if the rules admit all pairs (`shared_role_gives_symmetry`). The difference is visible on three elements. Three different roles leave one automorphism, the identity. One common role (`err_uniform`, $n=3$) gives exactly six pairwise distinct automorphisms (`err_uniform_3_aut_exactly_six`, `s3_six_pairwise_distinct`), and the order in which they are performed matters (`err_uniform_3_aut_nonabelian`)—these are all the permutations of three elements, the group $S_3$.

`ERRCategory.v` and `ERRCategoryRecord.v` themselves are 0-axiom. The step to Distinction (`ERRGaugeFunctorSynthesis.v`) imports the Distinction files, and the compiler closes its statements without axioms as well.

## The Hierarchy of Categories of ToS

ToS turns out to be a *family* of categories linked by functors and adjunctions, not *one* category:

- $\Sys(L)$, the category of systems of level $L$ (14.3); between levels, $\texttt{embed}\dashv\texttt{forget}$ (14.4);
- $\SetoidCat$, the category of setoids, the working “structure of structures” with a topos kit (14.1, 14.6);
- $[C,D]$, the functor category, where natural transformations live (14.2); the Yoneda lemma is proved in a neighboring session, over natural transformations as records, and the Yoneda embedding as one functor with laws is assembled with levels for each category (the universe wall is below);
- the process category: limits as processes (14.6);
- the **E/R/R category**: the triad itself as objects-and-morphisms (14.7.2).

The categorical language is their common *lingua franca*: the same concepts (object, morphism, functor, adjunction, limit, classifier) are transferred among all of them. This is the metatheoretical turn of the part: the preceding parts of the volume are particular cases of one categorical paradigm.

## The Universe Wall: “The Category of All Categories Is Large”

Where does the synthesis have its honest boundary? Where one wants to assemble “everything” into *one* object. The Yoneda embedding (14.2) is full and faithful *in content*—this is proved. But packaging it as a *single* functor

$$
C^{\mathrm{op}}\ \longrightarrow\ [ C,\ \SetoidCat ]
$$

by means of the record `Category` does not go through: the record has one pair of levels for all categories. The functor category equates the level of objects with the level of arrows, the category of setoids puts the carriers of setoids strictly below the level of objects (hence $\texttt{Setoid.u0} < \texttt{Category.u1}$), and the hom-setoid requires the reverse inequality—Rocq does not accept it, and the refusal is fixed by the command `Fail` (`UniverseWall.v`). [^3] Therefore a single session holds either the functor category or the hom-setoids and the Yoneda lemma. With the levels written out for each category, the embedding is assembled as one functor with all the laws, full and faithful (`uyoneda`, `uyoneda_fully_faithful`; for the category of systems of each level, `systems_yoneda`), and its target stands a level above the hom-sets of the source: this is the exact content of the words “the presheaf category is large.” A related wall is $\Cat$, “the category of all categories,” and the 2-categorical superstructure over it: the record `Category` stands strictly above the level of its objects (the refusal is fixed in the same place).

This is the classical theorem about size, and in ToS it is read as a **P4 boundary**: “all categories” or “all presheaves” is a *potential* collection, not a *completed* object. The same lesson as the colimit-process of 14.6: what does not fit into one level is a process/potency, not a thing. The universe wall is P4 on the categorical storey, not a defect.

## The Bridge to Type Theory

The cartesian closedness of $\SetoidCat$ (14.6) is no accident: **cartesian closed categories are
the typed $\lambda$-calculus**. The Curry–Howard correspondence links three languages: *logic* (propositions), *types* (objects of the exponential), and *computation* (terms). In the E/R/R reading: types are roles, terms are elements, type checking is a rule.

The machine support of this bridge already exists in ToS: the type-theory cluster formalizes a language of expressions and its *safety*—subject reduction, progress, type safety (`SubjectReduction.v`, `Progress.v`, `TypeSafety.v`, `TypeChecker.v`, `Evaluator.v`). Curry–Howard is a *link* between this computational layer and the cartesian closed category of 14.6: “proofs are programs, propositions are types.”

**An honest boundary.**  A *full* categorical semantics of dependent types and **HoTT** / **univalence** are *not* formalized; this is a classical/research reading. The reason is one of principle (see the volume’s decision log): the axiom of infinity of `Mathlib` is ontologically incompatible with P4 (finite actuality). Therefore HoTT remains a *forward bridge*, not a machine result of this volume, while Curry–Howard is a *link* resting on the already proved type safety.

## The Map of Boundaries of Part XIV

Let us gather the tiers and walls of the part in one place—honestly and verifiably.

**The 0-axiom tier.** The whole layer `src/category/` (21 files, 264 `Qed`, 489 declarations): $[C,D]$ and the interchange law of compositions, natural isomorphism, equivalence of categories with transitive gluing and the equivalence of the whole above-bottom tower of levels, the uniqueness of adjoints, the general finite RAPL/LAPL, induced monads and Galois adjunctions on orders, $\SetoidCat$ with pullback squares, image factorization, the classification of regular monomorphisms and the calibration of balancedness through `SetoidUniqueChoice`, the categories of Cauchy processes with the colimit of the diagonal, the Yoneda lemma and embedding, finite (co)limits, exponentials, the predicate classifier, the E/R/R category with the symmetry group $S_3$ on a uniform-role object, the witness of the universe wall, the Yoneda embedding with levels and laws. Plus the general category theory `stdlib/*` and `ERRCategory.v`. Plus the P3 separation (`P3_strictly_stronger_than_iso`). Plus the process side—process limits and adjunctions, the process category—and the synthesis E/R/R${}\to{}$gauge. The tier is assigned by the compiler: by `Print Assumptions` every declaration of the named files is closed.

**Where `classic` (L3) stands.** The law of excluded middle stands a storey lower, in two places: in two lemmas of `ProcessArithmetic.v` about monotone bounded processes (`monotone_bounded_Cauchy`, `decreasing_bounded_Cauchy`) and in five declarations of `Distinction.v`. The files of the Part import these storeys, and the statements of the Part rest on the rest of their content: they all stand in the 0-axiom tier.

**Zero domain axioms.** Like the zeta branch of Part XIII (where `functional_equation_structure` has been a lemma since June 2026), **the categorical layer introduces not a single domain axiom**. Universal properties and the laws of the category are theorems, not postulates. Nor do the statements of the Part pay the logical price L3: the process and foundational files import `Classical`, while the compiler closes the statements named by the Part without it. This is a strong side of the part.

**The continuum price / role-limit.** Continuous adjunctions and limits; the identification $\Aut(\mathrm{ERR}_N)\cong SU(N)$ as a *limit*. The discrete part is proved to this extent: E/R/R is a category, the automorphisms of each object form a group; the number of generators $N^2-1$ is set by definition. The derivation of this number from the group is a horizon; the Lie group is a process limit (P4).

**Size walls (universes).** The embedding-as-functor $C^{\mathrm{op}}\to[C,\SetoidCat]$ in the record `Category` and the presheaf category next to the hom-setoids run into $\texttt{Setoid.u0}<\texttt{Category.u1}$ (one pair of levels for all categories); $\Cat$ of all categories runs into the fact that the record `Category` stands above the level of its objects. The compiler’s refusals are fixed by the command `Fail` (`UniverseWall.v`). The wall is the price of one pair of levels for all categories: with levels for each category, the embedding is assembled as a functor with laws (`YonedaEmbeddingLevels.v`).

**What is NOT formalized (a classical/research reading).** A full topos for *arbitrary* monos without additional principles (unique choice is needed, 14.6; we have a predicate classifier); Kan extensions; higher ($\infty$-)categories; HoTT/univalence; a full categorical semantics of dependent types. These are honest *boundaries*, not gaps: each is called by its own name.

## E/R/R Analysis: All of Part XIV as E/R/R

**Rules (L5).** The axioms of the category + universal properties constitute the categorical language of ToS; the **map of boundaries** is itself a rule—the honest scope (what is 0-axiom, where `classic` stands, what lies beyond the universe wall, what is not formalized).

**Roles (L4).**  Each principle of ToS is a categorical universal property: complementarity ${}={}$ adjunction, P3 ${}={}$ isomorphism ${}\neq{}$ equality, P4 ${}={}$ limits-as-processes; E/R/R objects and morphisms; gauge ${}={}$ automorphisms.

**Elements (L1${}+{}$P4).** Concrete categories: $\Sys(L)$, $\SetoidCat$, $[C,D]$, the process and E/R/R categories; finite role-structures (`err_primary`/`ternary`/`reflexive`). *Not* an element: the large objects—$\Cat$, the Yoneda embedding as a single functor on one pair of levels with the source (the universe wall; with levels for each category it is an element); continuum identifications ($\Aut\cong SU(N)$, a P4 limit).

| **Component** | **What it determines** | **E/R/R category** |
|---|---|---|
| axioms of the category + universal properties + the map of boundaries | the constitution of the categorical language of ToS | Rule (L5) |
| principle ${}={}$ universal property; gauge as an $\Aut$-structure | the status of laws as structures | Role (L4) |
| $\Sys(L)$, $\SetoidCat$, $[C,D]$, the ERR category; finite structures | the built categories as bearers | Element (L1${}+{}$P4) |

**P4 diagnostics.**  The size walls are P4 on the storey of categories: “all categories,” “all presheaves” are a *potency*, not a completed object, just like the colimit in 14.6. ToS here *names the scale* rather than ruling anything out: what is captured by one object, and what by a process/family.

## The Summary of Part XIV and the Bridge to Physics

Part XIV has accomplished a metatheoretical turn: **the laws and principles of ToS are categorical
universal properties**, and E/R/R itself is a category. The machine pillars of the flagship: complementarity as the adjunction $\texttt{embed}\dashv\texttt{forget}$ (14.4); P3 as `P3_strictly_stronger_than_iso` (14.3); P4 as limits-processes and the topos layer $\SetoidCat$ (14.6); the Yoneda embedding (full+faithful, 14.2); and the E/R/R category with gauge ${}={}\Aut$ (14.7). The categorical language is a *language*, not a subject matter: it *describes* what has already been built rather than adding a new ontology.

**Honesty as a method.** The part leaves a neat map: all its statements are in the 0-axiom tier, and the law of excluded middle stands a storey lower, in lemmas named one by one; **zero domain axioms**; the universe walls, named outright; the continuum price and the unformalized, listed by name. This is the style of the volume: not “everything is proved,” but *it is known exactly what is proved, at what price, and where the boundary lies*.

**The bridge to physics.** The categorical language passes on as a ready instrument: systems, processes, dualities, and universal constructions form a common frame for physics. The walls marked here (universes, unique choice, the continuum, HoTT) outline where to grow: a universe-polymorphic `Category`, a process topology for $\Aut\cong SU(N)$. Part XIV comes to completion where ToS turns from a set of results into *one language*—and this language is ready for further work.

---

[^1]: `src/foundation/ERRCategory.v` (13 `Qed`, 0 `Admitted`, **0 axioms**—the file imports only `Stdlib`, without `Distinction` and `Classical`): `ERRObject`, `ERRBMorphism`, `err_bid`, `err_bcompose`, `err_bcompose_assoc`, `err_bid_left`, `err_bid_right`, `err_category_synthesis`—the monoid of bounded endomorphisms on each object. The category with arrows between different objects is `src/category/ERRCategoryRecord.v` (44 `Qed`, 0 `Admitted`; all 63 declarations closed by `Print Assumptions`): `ERRArrow`, `arrow_eq`, `arrow_comp`, `ERRCat`, `unbounded_morphisms_do_not_compose`, `endo_compose_agrees`, `automorphism_is_iso`, `iso_gives_automorphism`, `seeds_ordered_by_arrows`, `distinct_roles_rigid`, `seed_automorphisms_trivial`, `automorphisms_of_objects_from_distinction_trivial`, `shared_role_gives_symmetry`. In `src/category/ProcessAndERRSynthesis.v` (26 `Qed`, 0 axioms) a bijective characterization of the isomorphisms of `err_uniform` is proved (`uniform_iso_iff_bounded_bijection`), together with an exhaustive classification of the non-abelian group $S_3$ of exactly six automorphisms of the three-element object `err_uniform` ($n=3$: `s3_all_six_are_isos`, `err_uniform_3_aut_nonabelian`, `err_uniform_3_aut_exactly_six`, `s3_six_pairwise_distinct`), and a full and faithful functor `UniformERRFunctor` is built (`uniform_err_functor_full_and_faithful`). The parallel categorical and 2-categorical line of the functional systems `FunctionalSystem` is unfolded in `src/foundation/` (`ERRSubobjectClassifier.v`, 7 `Qed`; `ERR2Category.v`, 11 `Qed`; `ERR2CategoryHom.v`, 10 `Qed`; `ERRSystemBridge.v`, 6 `Qed`; all closed by `Print Assumptions`).
[^2]: `src/foundation/ERRGaugeFunctorSynthesis.v` (9 Qed; 0 Admitted; it imports `NestedDistinction`${}\to{}$`Distinction`, while all 10 declarations of the file are closed by `Print Assumptions`): `distinction_is_category`, `gauge_is_automorphism`, `generators_match_sm`, `err_gauge_synthesis`. The number $N^2-1$ is the definition `aut_generator_count` (`src/foundation/ERRAutomorphism.v`); `generators_match_sm` is arithmetic over this definition. The identification $\Aut(\mathrm{ERR}_N)\cong SU(N)$ is a continuum bridge (P4 via process limits), not a discrete theorem (see 14.5 and the map of boundaries below).
[^3]: The wall is fixed by the witness file `src/category/UniverseWall.v` (7 Qed; 6 compiler refusals under `Fail`; all statements closed by `Print Assumptions`): `copresheaf_cat`—the category of functors into setoids is built in this session; the definition of the hom-setoid is rejected, while the same body with a record of its own level is accepted (`hom_wide_setoid`); the embedding with two levels is accepted (`lyoneda_two_levels`), with a single level it is rejected. The earlier functor file `YonedaEmbeddingFunctor.v` was created and *deleted* with the same error: “Cannot enforce `Category.u1` $\le$ `Setoid.u0` because `Setoid.u0` $<$ `Category.u1`.” We did *not* make the general `Category` universe-polymorphic (too invasive for a shared file). The content of Yoneda does not depend on the large object: fullness and faithfulness are proved (14.2). The full record with levels and laws is `src/category/YonedaEmbeddingLevels.v` (23 Qed; 2 compiler refusals under `Fail`; all declarations closed by `Print Assumptions`): its own copies of the records with levels (`UCat`, `UFunctor`, `UNat`, `UFunCat`), while the general `Category` has stayed as it was; `uyoneda` is one functor with laws, `uyoneda_fully_faithful`; `corpus_yoneda` covers each category of the corpus, `systems_yoneda` covers $\Sys(L)$.

---

Part: [[14 Category of Systems|Part XIV. The Category of Systems]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/14 Category of Systems/06 Processes as Universal Constructions Setoid as Topos|Chapter 6. Processes as Universal Constructions; Setoid as a Topos]] · [[math/Volume/15 Computation and the Finitization Boundary/01 Computation as Finitization|Chapter 1. Computation as Finitization—Part XV]] →
