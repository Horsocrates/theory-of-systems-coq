---
title: "The Theory of Systems as a Category"
description: "Category Theory › The Theory of Systems as a Category: All of E/R/R as a category; The wall of universes; The bridge to type theory; The map of the boundaries of category theory."
translationOf: "math/category-theory/tos-as-category.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=ff19423258" data-mc-css>

A topic of the branch [[math/category-theory/index|Category Theory]]: 4 subtopics. The text is assembled from sections of chapter 14.7 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#all-of-err-as-a-category" data-router-ignore data-no-popover="true">All of E/R/R as a category</a><a href="#the-wall-of-universes" data-router-ignore data-no-popover="true">The wall of universes</a><a href="#the-bridge-to-type-theory" data-router-ignore data-no-popover="true">The bridge to type theory</a><a href="#the-map-of-the-boundaries-of-category-theory" data-router-ignore data-no-popover="true">The map of the boundaries of category theory</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## All of E/R/R as a category

### All of E/R/R Is a Category

*From the volume — [chapter 14.7, this section](<math/Volume/14 Category of Systems/07 Synthesis All of Tos as a Category Bridge to Type Theory Map of Boundaries.md#all-of-err-is-a-category>).*

The highest claim of the synthesis: the E/R/R triad carries a *machine-checked categorical endomorphism layer*—not a metaphor and not a “structure resembling a category” (the exact scope is given below). The objects are finite role-labeled structures (`ERRObject`: the number of elements, the number of roles, the assignment of roles, the rules-interactions). Concrete objects: `err_primary` (2 elements, 2 roles), `err_ternary` ($3,3$), `err_reflexive` ($1,1$)—finite E/R/R seeds which, in the *physical-geometric* reading, correspond to the future $SU(2)$-, $SU(3)$-, and $U(1)$-motifs (this is a reading, not a theorem of the file). The morphisms preserve roles and rules; the laws of the category (identity, associativity, unit laws) are machine-checked in `err_category_synthesis`.
[^1]

**The honest scope.**  The category is built on *bounded endomorphisms* (`ERRBMorphism`, role/rule-preserving maps of an object into itself, with an explicit bound $\texttt{ebm\_map} i<\texttt{eo\_size}$). This is exactly the structure that carries *automorphisms*; general composition between *different* objects requires careful tracking of bounds (the file shows early attempts left in place with `Abort`, honestly reflecting where the naive approach stumbled—and their resolution through the bounded variant). For our purpose—*gauge as a group of automorphisms*—this suffices: **gauge ${}={}\Aut(\mathrm{ERR}_N)$**—the chain[^2]

$$
\text{Distinction}\to\text{ERR category}\to\Aut\to(N^2{-}1)\ \text{generators}\to SU(3)\times SU(2)\times U(1).
$$

`ERRCategory.v` itself is 0-axiom; `classic` enters only at the step to Distinction.

### The Hierarchy of Categories of ToS

*From the volume — [chapter 14.7, this section](<math/Volume/14 Category of Systems/07 Synthesis All of Tos as a Category Bridge to Type Theory Map of Boundaries.md#the-hierarchy-of-categories-of-tos>).*

ToS turns out to be a *family* of categories linked by functors and adjunctions, not *one* category:

- $\Sys(L)$, the category of systems of level $L$ (14.3); between levels, $\texttt{embed}\dashv\texttt{forget}$ (14.4);
- $\SetoidCat$, the category of setoids, the working “structure of structures” with a topos kit (14.1, 14.6);
- $[C,D]$, the functor category, where natural transformations and Yoneda live (14.2);
- the process category: limits as processes (14.6);
- the **E/R/R category**: the triad itself as objects-and-morphisms (14.7.2).

The categorical language is their common *lingua franca*: the same concepts (object, morphism, functor, adjunction, limit, classifier) are transferred among all of them. This is the metatheoretical turn of the part: the preceding parts of the volume are particular cases of one categorical paradigm.

**Formalization of the subtopic:** [[math/db/src/foundation/Distinction.v.md|Distinction.v]] · [[math/db/src/foundation/ERRAutomorphism.v.md|ERRAutomorphism.v]] · [[math/db/src/foundation/ERRCategory.v.md|ERRCategory.v]] · [[math/db/src/foundation/ERRGaugeFunctorSynthesis.v.md|ERRGaugeFunctorSynthesis.v]] · [[math/db/src/foundation/NestedDistinction.v.md|NestedDistinction.v]] · [[math/db/src/stdlib/Category.v.md|Category.v]]

## The wall of universes

### The Universe Wall: “The Category of All Categories Is Large”

*From the volume — [chapter 14.7, this section](<math/Volume/14 Category of Systems/07 Synthesis All of Tos as a Category Bridge to Type Theory Map of Boundaries.md#the-universe-wall-the-category-of-all-categories-is-large>).*

Where does the synthesis have its honest boundary? Where one wants to assemble “everything” into *one* object. The Yoneda embedding (14.2) is full and faithful *in content*—this is proved. But packaging it as a *single* functor

$$
C^{\mathrm{op}}\ \longrightarrow\ [ C,\ \SetoidCat ]
$$

does not go through: the presheaf category $[C,\SetoidCat]$ is strictly higher in universe than $C$ ($\texttt{Setoid.u0} < \texttt{Category.u1}$ with the monomorphic record `Category`), and the packaging requires the reverse inequality, which Rocq does not accept.
[^3] The same applies to $\Cat$—“the category of all categories”—and to the 2-categorical superstructure: “the presheaf category is large.”

This is the classical theorem about size, and in ToS it is read as a **P4 boundary**: “all categories” or “all presheaves” is a *potential* collection, not a *completed* object. The same lesson as the colimit-process of 14.6: what does not fit into one level is a process/potency, not a thing. The universe wall is P4 on the categorical storey, not a defect.

**Formalization of the subtopic:** [[math/db/src/stdlib/Category.v.md|Category.v]]

## The bridge to type theory

*From the volume — [chapter 14.7, this section](<math/Volume/14 Category of Systems/07 Synthesis All of Tos as a Category Bridge to Type Theory Map of Boundaries.md#the-bridge-to-type-theory>).*

The cartesian closedness of $\SetoidCat$ (14.6) is no accident: **cartesian closed categories are
the typed $\lambda$-calculus**. The Curry–Howard correspondence links three languages: *logic* (propositions), *types* (objects of the exponential), and *computation* (terms). In the E/R/R reading: types are roles, terms are elements, type checking is a rule.

The machine support of this bridge already exists in ToS: the type-theory cluster formalizes a language of expressions and its *safety*—subject reduction, progress, type safety (`SubjectReduction.v`, `Progress.v`, `TypeSafety.v`, `TypeChecker.v`, `Evaluator.v`). Curry–Howard is a *link* between this computational layer and the cartesian closed category of 14.6: “proofs are programs, propositions are types.”

**An honest boundary.**  A *full* categorical semantics of dependent types and **HoTT** / **univalence** are *not* formalized; this is a classical/research reading. The reason is one of principle (see the volume’s decision log): the axiom of infinity of `Mathlib` is ontologically incompatible with P4 (finite actuality). Therefore HoTT remains a *forward bridge*, not a machine result of this volume, while Curry–Howard is a *link* resting on the already proved type safety.

**Formalization of the subtopic:** [[math/db/src/Evaluator.v.md|Evaluator.v]] · [[math/db/src/Progress.v.md|Progress.v]] · [[math/db/src/SubjectReduction.v.md|SubjectReduction.v]] · [[math/db/src/TypeChecker.v.md|TypeChecker.v]] · [[math/db/src/TypeSafety.v.md|TypeSafety.v]]

## The map of the boundaries of category theory

### The Map of Boundaries of Part XIV

*From the volume — [chapter 14.7, this section](<math/Volume/14 Category of Systems/07 Synthesis All of Tos as a Category Bridge to Type Theory Map of Boundaries.md#the-map-of-boundaries-of-part-xiv>).*

Let us gather the tiers and walls of the part in one place—honestly and verifiably.

**The 0-axiom tier.**  The whole new layer `src/category/` (13 files, $\approx$49 Qed): $[C,D]$, natural isomorphism, equivalence of categories, the RAPL terminal case, $\SetoidCat$, the Yoneda lemma and embedding, finite (co)limits, exponentials, the predicate classifier. Plus the general category theory `stdlib/*` and `ERRCategory.v`. Plus the P3 separation (`P3_strictly_stronger_than_iso`). *A caveat:* the layer `src/category/` is **local** (commit `90ebd74`), 0 axioms *by the local build*; the final `Print Assumptions` check in `origin/main` comes after the `push`.

**The `classic` tier (L3).**  Process-categorical limits and adjunctions (via `ProcessArithmetic`, `ProcessCore`); the process category; the synthesis E/R/R${}\to{}$gauge (via `Distinction`). These are the analytic and foundational storeys—they honestly inherit the Law of Excluded Middle.

**Zero domain axioms.**  Like the zeta branch of Part XIII (where `functional_equation_structure` has been a lemma since June 2026), **the categorical layer introduces not a single
domain axiom**. Universal properties and the laws of the category are theorems, not postulates. This does *not* mean that “the whole layer is 0-axiom”: the process and foundational files inherit `classic` (the logical price L3), but there is not a single *new subject-matter* axiom. This is a strong side of the part.

**The continuum price / role-limit.**  Continuous adjunctions and limits; the identification $\Aut(\mathrm{ERR}_N)\cong SU(N)$ as a *limit* (a topology on top of the finite group of generators). The discrete structure is proved; the Lie group is a process limit (P4).

**Size walls (universes).**  The embedding-as-functor $C^{\mathrm{op}}\to[C,\SetoidCat]$; $\Cat$ of all categories; the presheaf category as an object—all run into $\texttt{Setoid.u0}<\texttt{Category.u1}$ (the monomorphic `Category`).

**What is NOT formalized (a classical/research reading).**  A full topos for *arbitrary* monos (an image factorization is needed; we have a predicate classifier); Kan extensions; higher ($\infty$-)categories; HoTT/univalence; a full categorical semantics of dependent types. These are honest *boundaries*, not gaps: each is called by its own name.

**Formalization of the subtopic:** [[math/db/src/ERR_Categorical.v.md|ERR_Categorical.v]] · [[math/db/src/foundation/Distinction.v.md|Distinction.v]] · [[math/db/src/foundation/ERRCategory.v.md|ERRCategory.v]] · [[math/db/src/process/ProcessArithmetic.v.md|ProcessArithmetic.v]] · [[math/db/src/stdlib/Category.v.md|Category.v]] · [[math/db/src/zeta/FunctionalEquation.v.md|FunctionalEquation.v]]

## Formalization of the Topic

14 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/tos-as-category|formalization database]].

[[math/db/src/ERR_Categorical.v.md|ERR_Categorical.v]] · [[math/db/src/Evaluator.v.md|Evaluator.v]] · [[math/db/src/foundation/Distinction.v.md|Distinction.v]] · [[math/db/src/foundation/ERRAutomorphism.v.md|ERRAutomorphism.v]] · [[math/db/src/foundation/ERRCategory.v.md|ERRCategory.v]] · [[math/db/src/foundation/ERRGaugeFunctorSynthesis.v.md|ERRGaugeFunctorSynthesis.v]] · [[math/db/src/foundation/NestedDistinction.v.md|NestedDistinction.v]] · [[math/db/src/process/ProcessArithmetic.v.md|ProcessArithmetic.v]] · [[math/db/src/Progress.v.md|Progress.v]] · [[math/db/src/stdlib/Category.v.md|Category.v]] · [[math/db/src/SubjectReduction.v.md|SubjectReduction.v]] · [[math/db/src/TypeChecker.v.md|TypeChecker.v]] · [[math/db/src/TypeSafety.v.md|TypeSafety.v]] · [[math/db/src/zeta/FunctionalEquation.v.md|FunctionalEquation.v]]

<script src="/math/db/assets/math-cards.js?v=e361d79dfb" data-mc-boot></script>

---

[^1]: `src/foundation/ERRCategory.v` (0 Admitted; **0 axioms**—the file imports only `Stdlib` (List/PeanoNat/Lia/Bool), without `Distinction` and `Classical`; in `origin/main`): `ERRObject`, `ERRBMorphism`, `err_bid`, `err_bcompose`, `err_bcompose_assoc`, `err_bid_left`/`_right`, `err_category_synthesis`.
[^2]: `src/foundation/ERRGaugeFunctorSynthesis.v` (9 Qed by grep; 0 Admitted; inherits `classic` via `NestedDistinction`${}\to{}$`Distinction`; in `origin/main`): `distinction_is_category`, `gauge_is_automorphism`, `generators_match_sm`, `err_gauge_synthesis`. The identification $\Aut(\mathrm{ERR}_N)\cong SU(N)$ is a continuum bridge (P4 via process limits), not a discrete theorem (see 14.5 and the map of boundaries below).
[^3]: This is a documented wall: the functor file `YonedaEmbeddingFunctor.v` was created and *deleted* with the error “Cannot enforce `Category.u1` $\le$ `Setoid.u0` because `Setoid.u0` $<$ `Category.u1`.” We did *not* make the general `Category` universe-polymorphic (too invasive for a shared file). The content of Yoneda does not depend on the large object: fullness and faithfulness are proved (14.2).
