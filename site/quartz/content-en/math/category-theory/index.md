---
title: "Category Theory"
description: "A branch of the section Mathematics: Categories, Functors and the Yoneda Lemma, The Category of Systems, Adjunctions and Monads, Limits, Processes, Topoi, The Theory of Systems as a Category."
translationOf: "math/category-theory/index.md"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=a5c6f6c1b6" data-mc-css>

A branch of mathematics in the section [[math/index|Mathematics]]: 6 topics, 23 subtopics. The subtopics are drawn from the chapters XIV.1–XIV.7 of the volume; each comes with its places in the volume and the formalization files these places cite.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#categories" data-router-ignore data-no-popover="true">Categories</a><a href="#functors-and-the-yoneda-lemma" data-router-ignore data-no-popover="true">Functors and the Yoneda Lemma</a><a href="#the-category-of-systems" data-router-ignore data-no-popover="true">The Category of Systems</a><a href="#adjunctions-and-monads" data-router-ignore data-no-popover="true">Adjunctions and Monads</a><a href="#limits-processes-topoi" data-router-ignore data-no-popover="true">Limits, Processes, Topoi</a><a href="#the-theory-of-systems-as-a-category" data-router-ignore data-no-popover="true">The Theory of Systems as a Category</a><a href="#how-the-branch-is-assembled" data-router-ignore data-no-popover="true">How the Branch Is Assembled</a></div></nav>

## Categories

**[Text of the topic →](<math/category-theory/categories.md>)** the sections of the volume for this topic in full, with footnotes and formalization.

| Subtopic | In the volume | Formalization |
|---|---|---|
| **[A category as a higher-order system](<math/category-theory/categories.md#a-category-as-a-higher-order-system>)** | **XIV.1** [The Category as an E/R/R Structure of Higher Order](<math/Volume/14 Category of Systems/01 Categories as Metasystems.md#the-category-as-an-err-structure-of-higher-order>) | [[math/db/src/ERR_Categorical.v.md\|ERR_Categorical.v]], [[math/db/src/stdlib/Category.v.md\|Category.v]] |
| **[Universal constructions](<math/category-theory/categories.md#universal-constructions>)** | **XIV.1** [Universal Constructions: An Object Is Determined by Its Role](<math/Volume/14 Category of Systems/01 Categories as Metasystems.md#universal-constructions-an-object-is-determined-by-its-role>) | [[math/db/src/stdlib/Category.v.md\|Category.v]] |
| **[Standard categories](<math/category-theory/categories.md#standard-categories>)** | **XIV.1** [The Standard Categories](<math/Volume/14 Category of Systems/01 Categories as Metasystems.md#the-standard-categories>) | [[math/db/src/stdlib/Category.v.md\|Category.v]] |
| **[The category of setoids SetoidCat](<math/category-theory/categories.md#the-category-of-setoids-setoidcat>)** | **XIV.1** [The Constructive Nature: A Type, Not a “Set”](<math/Volume/14 Category of Systems/01 Categories as Metasystems.md#the-constructive-nature-a-type-not-a-set>) · [The First New Working Category of the Part: SetoidCat](<math/Volume/14 Category of Systems/01 Categories as Metasystems.md#the-first-new-working-category-of-the-part-setoidcat>) | [[math/db/src/category/SetoidCategory.v.md\|SetoidCategory.v]], [[math/db/src/process/ProcessArithmetic.v.md\|ProcessArithmetic.v]], [[math/db/src/stdlib/Category.v.md\|Category.v]] |

All the files the volume assigns to the topic are in the [[math/db/categories|formalization database]].

## Functors and the Yoneda Lemma

**[Text of the topic →](<math/category-theory/functors-yoneda.md>)** the sections of the volume for this topic in full, with footnotes and formalization.

| Subtopic | In the volume | Formalization |
|---|---|---|
| **[Functors](<math/category-theory/functors-yoneda.md#functors>)** | **XIV.2** [The Functor as a Structural Correspondence](<math/Volume/14 Category of Systems/02 Functors Natural Transformations Yoneda Lemma.md#the-functor-as-a-structural-correspondence>) | [[math/db/src/stdlib/Category.v.md\|Category.v]], [[math/db/src/stdlib/D1_DerivedFunctor.v.md\|D1_DerivedFunctor.v]], [[math/db/src/stdlib/Functor.v.md\|Functor.v]] |
| **[Natural transformations](<math/category-theory/functors-yoneda.md#natural-transformations>)** | **XIV.2** [Natural Transformations and the Functor Category \[C,D\]](<math/Volume/14 Category of Systems/02 Functors Natural Transformations Yoneda Lemma.md#natural-transformations-and-the-functor-category-mathcalcmathcald>) · [The Natural Isomorphism: The Inverse Is Natural](<math/Volume/14 Category of Systems/02 Functors Natural Transformations Yoneda Lemma.md#the-natural-isomorphism-the-inverse-is-natural>) | [[math/db/src/category/FunctorCategory.v.md\|FunctorCategory.v]], [[math/db/src/category/NaturalIsomorphism.v.md\|NaturalIsomorphism.v]], [[math/db/src/stdlib/Category.v.md\|Category.v]], [[math/db/src/stdlib/Functor.v.md\|Functor.v]] |
| **[The Yoneda lemma and the Yoneda embedding](<math/category-theory/functors-yoneda.md#the-yoneda-lemma-and-the-yoneda-embedding>)** | **XIV.2** [The Representable Functor and the Yoneda Lemma](<math/Volume/14 Category of Systems/02 Functors Natural Transformations Yoneda Lemma.md#the-representable-functor-and-the-yoneda-lemma>) · [The Yoneda Embedding: An Object Is Determined by Its Roles](<math/Volume/14 Category of Systems/02 Functors Natural Transformations Yoneda Lemma.md#the-yoneda-embedding-an-object-is-determined-by-its-roles>) | [[math/db/src/category/FunctorCategory.v.md\|FunctorCategory.v]], [[math/db/src/category/YonedaEmbedding.v.md\|YonedaEmbedding.v]], [[math/db/src/category/YonedaLemma.v.md\|YonedaLemma.v]], [[math/db/src/stdlib/Category.v.md\|Category.v]] |

All the files the volume assigns to the topic are in the [[math/db/functors-yoneda|formalization database]].

## The Category of Systems

**[Text of the topic →](<math/category-theory/category-of-systems.md>)** the sections of the volume for this topic in full, with footnotes and formalization.

| Subtopic | In the volume | Formalization |
|---|---|---|
| **[The category Sys(L): systems and morphisms](<math/category-theory/category-of-systems.md#the-category-sysl-systems-and-morphisms>)** | **XIV.3** [A System Is an Object, a Morphism Is the Preservation of a Criterion](<math/Volume/14 Category of Systems/03 Category of Systems Sys L.md#a-system-is-an-object-a-morphism-is-the-preservation-of-a-criterion>) · [The Category Sys(L)](<math/Volume/14 Category of Systems/03 Category of Systems Sys L.md#the-category-sysl>) | [[math/db/src/stdlib/Category.v.md\|Category.v]], [[math/db/src/SystemCategory.v.md\|SystemCategory.v]], [[math/db/src/SystemMorphism.v.md\|SystemMorphism.v]] |
| **[Initial and terminal objects](<math/category-theory/category-of-systems.md#initial-and-terminal-objects>)** | **XIV.3** [Initial and Terminal Objects: The Hierarchy from Below](<math/Volume/14 Category of Systems/03 Category of Systems Sys L.md#initial-and-terminal-objects-the-hierarchy-from-below>) | [[math/db/src/SystemCategory.v.md\|SystemCategory.v]] |
| **[The Elements functor](<math/category-theory/category-of-systems.md#the-elements-functor>)** | **XIV.3** [The Elements Functor: Forgetting Down to the Carrier](<math/Volume/14 Category of Systems/03 Category of Systems Sys L.md#the-elements-functor-forgetting-down-to-the-carrier>) | [[math/db/src/ERR_Categorical.v.md\|ERR_Categorical.v]] |
| **[Isomorphism and equality (P3)](<math/category-theory/category-of-systems.md#isomorphism-and-equality-p3>)** | **XIV.3** [The Core of P3: Isomorphism ≠ Leibniz Equality](<math/Volume/14 Category of Systems/03 Category of Systems Sys L.md#the-core-of-p3-isomorphism-neq-leibniz-equality>) | [[math/db/src/ERR_Categorical.v.md\|ERR_Categorical.v]] |
| **[Functors between levels: embed and forget](<math/category-theory/category-of-systems.md#functors-between-levels-embed-and-forget>)** | **XIV.4** [The Hierarchy of Levels: The Relation ll](<math/Volume/14 Category of Systems/04 Functors Between Levels and Adjunction.md#the-hierarchy-of-levels-the-relation-ll>) · [embed: A Level Embeds into the Next](<math/Volume/14 Category of Systems/04 Functors Between Levels and Adjunction.md#embed-a-level-embeds-into-the-next>) · [forget: The Partial Forgetting of a Level](<math/Volume/14 Category of Systems/04 Functors Between Levels and Adjunction.md#forget-the-partial-forgetting-of-a-level>) | [[math/db/src/foundation/LevelStructure.v.md\|LevelStructure.v]], [[math/db/src/foundation/Ordinal.v.md\|Ordinal.v]], [[math/db/src/LevelAdjunction.v.md\|LevelAdjunction.v]], [[math/db/src/LevelFunctors.v.md\|LevelFunctors.v]], [[math/db/src/process/ProcessAdjunction.v.md\|ProcessAdjunction.v]], [[math/db/src/process/ProcessFiniteDim.v.md\|ProcessFiniteDim.v]], [[math/db/src/stdlib/Functor.v.md\|Functor.v]], [[math/db/src/TheoryOfSystems_Core_ERR.v.md\|TheoryOfSystems_Core_ERR.v]], [[math/db/category-of-systems\|1 more]] |
| **[The adjunction embed ⊣ forget and the equivalence of categories](<math/category-theory/category-of-systems.md#the-adjunction-embed--forget-and-the-equivalence-of-categories>)** | **XIV.4** [The Adjunction embed⊣forget Is Complementarity](<math/Volume/14 Category of Systems/04 Functors Between Levels and Adjunction.md#the-adjunction-textttembeddashvtextttforget-is-complementarity>) · [Equivalence of Categories: Sameness up to Role](<math/Volume/14 Category of Systems/04 Functors Between Levels and Adjunction.md#equivalence-of-categories-sameness-up-to-role>) | [[math/db/src/category/EquivalenceOfCategories.v.md\|EquivalenceOfCategories.v]], [[math/db/src/category/IdentityEquivalence.v.md\|IdentityEquivalence.v]], [[math/db/src/LevelAdjunction.v.md\|LevelAdjunction.v]], [[math/db/src/LevelFunctors.v.md\|LevelFunctors.v]], [[math/db/src/process/ProcessAdjunction.v.md\|ProcessAdjunction.v]] |

All the files the volume assigns to the topic are in the [[math/db/category-of-systems|formalization database]].

## Adjunctions and Monads

**[Text of the topic →](<math/category-theory/adjunctions-monads.md>)** the sections of the volume for this topic in full, with footnotes and formalization.

| Subtopic | In the volume | Formalization |
|---|---|---|
| **[Adjunction and the preservation of limits](<math/category-theory/adjunctions-monads.md#adjunction-and-the-preservation-of-limits>)** | **XIV.5** [The General Adjunction F⊣ G](<math/Volume/14 Category of Systems/05 Adjunctions as a Universal Language of Dualities.md#the-general-adjunction-fdashv-g>) · [What a Right Adjoint Preserves: RAPL](<math/Volume/14 Category of Systems/05 Adjunctions as a Universal Language of Dualities.md#what-a-right-adjoint-preserves-rapl>) | [[math/db/src/category/RightAdjointPreservesLimits.v.md\|RightAdjointPreservesLimits.v]], [[math/db/src/stdlib/Adjunction.v.md\|Adjunction.v]] |
| **[The monad](<math/category-theory/adjunctions-monads.md#the-monad>)** | **XIV.5** [The Monad: The Trace of an Adjunction](<math/Volume/14 Category of Systems/05 Adjunctions as a Universal Language of Dualities.md#the-monad-the-trace-of-an-adjunction>) | [[math/db/src/foundation/ERRLink.v.md\|ERRLink.v]], [[math/db/src/process/ProcessAdjunction.v.md\|ProcessAdjunction.v]], [[math/db/src/stdlib/Monad.v.md\|Monad.v]] |
| **[A catalogue of dualities](<math/category-theory/adjunctions-monads.md#a-catalogue-of-dualities>)** | **XIV.5** [The Catalog of the Volume’s Dualities](<math/Volume/14 Category of Systems/05 Adjunctions as a Universal Language of Dualities.md#the-catalog-of-the-volumes-dualities>) · [Not Every Bridge Is an Adjunction](<math/Volume/14 Category of Systems/05 Adjunctions as a Universal Language of Dualities.md#not-every-bridge-is-an-adjunction>) | [[math/db/src/algebra/GaloisCorrespondenceQ23.v.md\|GaloisCorrespondenceQ23.v]], [[math/db/src/algebra/GaloisDegreeQ23.v.md\|GaloisDegreeQ23.v]], [[math/db/src/algebra/GaloisQ23.v.md\|GaloisQ23.v]], [[math/db/src/foundation/ERRGaugeFunctorSynthesis.v.md\|ERRGaugeFunctorSynthesis.v]], [[math/db/src/LevelAdjunction.v.md\|LevelAdjunction.v]], [[math/db/src/process/ProcessGGGalois.v.md\|ProcessGGGalois.v]], [[math/db/src/stdlib/Adjunction.v.md\|Adjunction.v]] |

All the files the volume assigns to the topic are in the [[math/db/adjunctions-monads|formalization database]].

## Limits, Processes, Topoi

**[Text of the topic →](<math/category-theory/limits-topoi.md>)** the sections of the volume for this topic in full, with footnotes and formalization.

| Subtopic | In the volume | Formalization |
|---|---|---|
| **[Limits and colimits as processes](<math/category-theory/limits-topoi.md#limits-and-colimits-as-processes>)** | **XIV.6** [The Process Reading: Limits Are Processes](<math/Volume/14 Category of Systems/06 Processes as Universal Constructions Setoid as Topos.md#the-process-reading-limits-are-processes>) · [The Flagship of P4: The Colimit Is a Process](<math/Volume/14 Category of Systems/06 Processes as Universal Constructions Setoid as Topos.md#the-flagship-of-p4-the-colimit-is-a-process>) | [[math/db/src/process/ProcessArithmetic.v.md\|ProcessArithmetic.v]], [[math/db/src/process/ProcessLimitColimit.v.md\|ProcessLimitColimit.v]] |
| **[The process category](<math/category-theory/limits-topoi.md#the-process-category>)** | **XIV.6** [The Process Category](<math/Volume/14 Category of Systems/06 Processes as Universal Constructions Setoid as Topos.md#the-process-category>) | [[math/db/src/process/ProcessArithmetic.v.md\|ProcessArithmetic.v]], [[math/db/src/process/ProcessCategory.v.md\|ProcessCategory.v]], [[math/db/src/process/ProcessLimitColimit.v.md\|ProcessLimitColimit.v]], [[math/db/src/process/ProcessUniversalAdjunction.v.md\|ProcessUniversalAdjunction.v]] |
| **[Setoids as a topos](<math/category-theory/limits-topoi.md#setoids-as-a-topos>)** | **XIV.6** [The Setoid-Topos Reading: SetoidCat as a Topos Kit](<math/Volume/14 Category of Systems/06 Processes as Universal Constructions Setoid as Topos.md#the-setoid-topos-reading-setoidcat-as-a-topos-kit>) · [The Honest Boundary: A Predicate Topos, Not a Full One](<math/Volume/14 Category of Systems/06 Processes as Universal Constructions Setoid as Topos.md#the-honest-boundary-a-predicate-topos-not-a-full-one>) | [[math/db/src/category/SetoidClassifier.v.md\|SetoidClassifier.v]], [[math/db/src/category/SetoidCoproducts.v.md\|SetoidCoproducts.v]], [[math/db/src/category/SetoidEqualizers.v.md\|SetoidEqualizers.v]], [[math/db/src/category/SetoidExponential.v.md\|SetoidExponential.v]], [[math/db/src/category/SetoidProducts.v.md\|SetoidProducts.v]] |

All the files the volume assigns to the topic are in the [[math/db/limits-topoi|formalization database]].

## The Theory of Systems as a Category

**[Text of the topic →](<math/category-theory/tos-as-category.md>)** the sections of the volume for this topic in full, with footnotes and formalization.

| Subtopic | In the volume | Formalization |
|---|---|---|
| **[All of E/R/R as a category](<math/category-theory/tos-as-category.md#all-of-err-as-a-category>)** | **XIV.7** [All of E/R/R Is a Category](<math/Volume/14 Category of Systems/07 Synthesis All of Tos as a Category Bridge to Type Theory Map of Boundaries.md#all-of-err-is-a-category>) · [The Hierarchy of Categories of ToS](<math/Volume/14 Category of Systems/07 Synthesis All of Tos as a Category Bridge to Type Theory Map of Boundaries.md#the-hierarchy-of-categories-of-tos>) | [[math/db/src/foundation/Distinction.v.md\|Distinction.v]], [[math/db/src/foundation/ERRAutomorphism.v.md\|ERRAutomorphism.v]], [[math/db/src/foundation/ERRCategory.v.md\|ERRCategory.v]], [[math/db/src/foundation/ERRGaugeFunctorSynthesis.v.md\|ERRGaugeFunctorSynthesis.v]], [[math/db/src/foundation/NestedDistinction.v.md\|NestedDistinction.v]], [[math/db/src/stdlib/Category.v.md\|Category.v]] |
| **[The wall of universes](<math/category-theory/tos-as-category.md#the-wall-of-universes>)** | **XIV.7** [The Universe Wall: “The Category of All Categories Is Large”](<math/Volume/14 Category of Systems/07 Synthesis All of Tos as a Category Bridge to Type Theory Map of Boundaries.md#the-universe-wall-the-category-of-all-categories-is-large>) | [[math/db/src/stdlib/Category.v.md\|Category.v]] |
| **[The bridge to type theory](<math/category-theory/tos-as-category.md#the-bridge-to-type-theory>)** | **XIV.7** [The Bridge to Type Theory](<math/Volume/14 Category of Systems/07 Synthesis All of Tos as a Category Bridge to Type Theory Map of Boundaries.md#the-bridge-to-type-theory>) | [[math/db/src/Evaluator.v.md\|Evaluator.v]], [[math/db/src/Progress.v.md\|Progress.v]], [[math/db/src/SubjectReduction.v.md\|SubjectReduction.v]], [[math/db/src/TypeChecker.v.md\|TypeChecker.v]], [[math/db/src/TypeSafety.v.md\|TypeSafety.v]] |
| **[The map of the boundaries of category theory](<math/category-theory/tos-as-category.md#the-map-of-the-boundaries-of-category-theory>)** | **XIV.7** [The Map of Boundaries of Part XIV](<math/Volume/14 Category of Systems/07 Synthesis All of Tos as a Category Bridge to Type Theory Map of Boundaries.md#the-map-of-boundaries-of-part-xiv>) | [[math/db/src/ERR_Categorical.v.md\|ERR_Categorical.v]], [[math/db/src/foundation/Distinction.v.md\|Distinction.v]], [[math/db/src/foundation/ERRCategory.v.md\|ERRCategory.v]], [[math/db/src/process/ProcessArithmetic.v.md\|ProcessArithmetic.v]], [[math/db/src/stdlib/Category.v.md\|Category.v]], [[math/db/src/zeta/FunctionalEquation.v.md\|FunctionalEquation.v]] |

All the files the volume assigns to the topic are in the [[math/db/tos-as-category|formalization database]].

## How the Branch Is Assembled

The branch is assembled from chapters of the volume. Each section of a chapter goes to a subtopic — here or in another branch; the E/R/R analysis of a chapter goes to its home topic; the opening section and the summary of a chapter stay in the volume.

### [14.1 Categories as Metasystems](<math/Volume/14 Category of Systems/01 Categories as Metasystems.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| The Category as an E/R/R Structure of Higher Order | [Category Theory › Categories › A category as a higher-order system](<math/category-theory/categories.md#a-category-as-a-higher-order-system>) |
| Universal Constructions: An Object Is Determined by Its Role | [Category Theory › Categories › Universal constructions](<math/category-theory/categories.md#universal-constructions>) |
| The Standard Categories | [Category Theory › Categories › Standard categories](<math/category-theory/categories.md#standard-categories>) |
| The Constructive Nature: A Type, Not a “Set” | [Category Theory › Categories › The category of setoids SetoidCat](<math/category-theory/categories.md#the-category-of-setoids-setoidcat>) |
| The First New Working Category of the Part: SetoidCat | [Category Theory › Categories › The category of setoids SetoidCat](<math/category-theory/categories.md#the-category-of-setoids-setoidcat>) |
| E/R/R Analysis: The Category as a Structure of Structures | stays in the volume (opening section or summary of the chapter) |
| What the Chapter Has Prepared | stays in the volume (opening section or summary of the chapter) |

### [14.2 Functors, Natural Transformations, the Yoneda Lemma](<math/Volume/14 Category of Systems/02 Functors Natural Transformations Yoneda Lemma.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| The Functor as a Structural Correspondence | [Category Theory › Functors and the Yoneda Lemma › Functors](<math/category-theory/functors-yoneda.md#functors>) |
| Natural Transformations and the Functor Category \[C,D\] | [Category Theory › Functors and the Yoneda Lemma › Natural transformations](<math/category-theory/functors-yoneda.md#natural-transformations>) |
| The Natural Isomorphism: The Inverse Is Natural | [Category Theory › Functors and the Yoneda Lemma › Natural transformations](<math/category-theory/functors-yoneda.md#natural-transformations>) |
| The Representable Functor and the Yoneda Lemma | [Category Theory › Functors and the Yoneda Lemma › The Yoneda lemma and the Yoneda embedding](<math/category-theory/functors-yoneda.md#the-yoneda-lemma-and-the-yoneda-embedding>) |
| The Yoneda Embedding: An Object Is Determined by Its Roles | [Category Theory › Functors and the Yoneda Lemma › The Yoneda lemma and the Yoneda embedding](<math/category-theory/functors-yoneda.md#the-yoneda-lemma-and-the-yoneda-embedding>) |
| E/R/R Analysis: Functor, Naturality, Representation | stays in the volume (opening section or summary of the chapter) |
| What the Chapter Has Prepared | stays in the volume (opening section or summary of the chapter) |

### [14.3 The Category of Systems Sys(L)](<math/Volume/14 Category of Systems/03 Category of Systems Sys L.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| A System Is an Object, a Morphism Is the Preservation of a Criterion | [Category Theory › The Category of Systems › The category Sys(L): systems and morphisms](<math/category-theory/category-of-systems.md#the-category-sysl-systems-and-morphisms>) |
| The Category Sys(L) | [Category Theory › The Category of Systems › The category Sys(L): systems and morphisms](<math/category-theory/category-of-systems.md#the-category-sysl-systems-and-morphisms>) |
| Initial and Terminal Objects: The Hierarchy from Below | [Category Theory › The Category of Systems › Initial and terminal objects](<math/category-theory/category-of-systems.md#initial-and-terminal-objects>) |
| The Elements Functor: Forgetting Down to the Carrier | [Category Theory › The Category of Systems › The Elements functor](<math/category-theory/category-of-systems.md#the-elements-functor>) |
| The Core of P3: Isomorphism ≠ Leibniz Equality | [Category Theory › The Category of Systems › Isomorphism and equality (P3)](<math/category-theory/category-of-systems.md#isomorphism-and-equality-p3>) |
| E/R/R Analysis: The Category of Systems as E/R/R, Categorically | stays in the volume (opening section or summary of the chapter) |
| What the Chapter Has Prepared | stays in the volume (opening section or summary of the chapter) |

### [14.4 Functors between Levels and Adjunction](<math/Volume/14 Category of Systems/04 Functors Between Levels and Adjunction.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| The Hierarchy of Levels: The Relation ll | [Category Theory › The Category of Systems › Functors between levels: embed and forget](<math/category-theory/category-of-systems.md#functors-between-levels-embed-and-forget>) |
| embed: A Level Embeds into the Next | [Category Theory › The Category of Systems › Functors between levels: embed and forget](<math/category-theory/category-of-systems.md#functors-between-levels-embed-and-forget>) |
| forget: The Partial Forgetting of a Level | [Category Theory › The Category of Systems › Functors between levels: embed and forget](<math/category-theory/category-of-systems.md#functors-between-levels-embed-and-forget>) |
| The Adjunction embed⊣forget Is Complementarity | [Category Theory › The Category of Systems › The adjunction embed ⊣ forget and the equivalence of categories](<math/category-theory/category-of-systems.md#the-adjunction-embed--forget-and-the-equivalence-of-categories>) |
| Equivalence of Categories: Sameness up to Role | [Category Theory › The Category of Systems › The adjunction embed ⊣ forget and the equivalence of categories](<math/category-theory/category-of-systems.md#the-adjunction-embed--forget-and-the-equivalence-of-categories>) |
| E/R/R Analysis: The Interlevel Structure as E/R/R | stays in the volume (opening section or summary of the chapter) |
| What the Chapter Has Prepared | stays in the volume (opening section or summary of the chapter) |

### [14.5 Adjunctions as a Universal Language of Dualities](<math/Volume/14 Category of Systems/05 Adjunctions as a Universal Language of Dualities.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| The General Adjunction F⊣ G | [Category Theory › Adjunctions and Monads › Adjunction and the preservation of limits](<math/category-theory/adjunctions-monads.md#adjunction-and-the-preservation-of-limits>) |
| What a Right Adjoint Preserves: RAPL | [Category Theory › Adjunctions and Monads › Adjunction and the preservation of limits](<math/category-theory/adjunctions-monads.md#adjunction-and-the-preservation-of-limits>) |
| The Monad: The Trace of an Adjunction | [Category Theory › Adjunctions and Monads › The monad](<math/category-theory/adjunctions-monads.md#the-monad>) |
| The Catalog of the Volume’s Dualities | [Category Theory › Adjunctions and Monads › A catalogue of dualities](<math/category-theory/adjunctions-monads.md#a-catalogue-of-dualities>) |
| Not Every Bridge Is an Adjunction | [Category Theory › Adjunctions and Monads › A catalogue of dualities](<math/category-theory/adjunctions-monads.md#a-catalogue-of-dualities>) |
| E/R/R Analysis: Adjunction as E/R/R | stays in the volume (opening section or summary of the chapter) |
| What the Chapter Has Prepared | stays in the volume (opening section or summary of the chapter) |

### [14.6 Processes as Universal Constructions; Setoid as a Topos](<math/Volume/14 Category of Systems/06 Processes as Universal Constructions Setoid as Topos.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| The Process Reading: Limits Are Processes | [Category Theory › Limits, Processes, Topoi › Limits and colimits as processes](<math/category-theory/limits-topoi.md#limits-and-colimits-as-processes>) |
| The Flagship of P4: The Colimit Is a Process | [Category Theory › Limits, Processes, Topoi › Limits and colimits as processes](<math/category-theory/limits-topoi.md#limits-and-colimits-as-processes>) |
| The Process Category | [Category Theory › Limits, Processes, Topoi › The process category](<math/category-theory/limits-topoi.md#the-process-category>) |
| The Setoid-Topos Reading: SetoidCat as a Topos Kit | [Category Theory › Limits, Processes, Topoi › Setoids as a topos](<math/category-theory/limits-topoi.md#setoids-as-a-topos>) |
| The Honest Boundary: A Predicate Topos, Not a Full One | [Category Theory › Limits, Processes, Topoi › Setoids as a topos](<math/category-theory/limits-topoi.md#setoids-as-a-topos>) |
| E/R/R Analysis: Universal Constructions as E/R/R | stays in the volume (opening section or summary of the chapter) |
| What the Chapter Has Prepared | stays in the volume (opening section or summary of the chapter) |

### [14.7 Synthesis: All of ToS as a Category; the Bridge to Type Theory; the Map of Boundaries](<math/Volume/14 Category of Systems/07 Synthesis All of Tos as a Category Bridge to Type Theory Map of Boundaries.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| All of E/R/R Is a Category | [Category Theory › The Theory of Systems as a Category › All of E/R/R as a category](<math/category-theory/tos-as-category.md#all-of-err-as-a-category>) |
| The Hierarchy of Categories of ToS | [Category Theory › The Theory of Systems as a Category › All of E/R/R as a category](<math/category-theory/tos-as-category.md#all-of-err-as-a-category>) |
| The Universe Wall: “The Category of All Categories Is Large” | [Category Theory › The Theory of Systems as a Category › The wall of universes](<math/category-theory/tos-as-category.md#the-wall-of-universes>) |
| The Bridge to Type Theory | [Category Theory › The Theory of Systems as a Category › The bridge to type theory](<math/category-theory/tos-as-category.md#the-bridge-to-type-theory>) |
| The Map of Boundaries of Part XIV | [Category Theory › The Theory of Systems as a Category › The map of the boundaries of category theory](<math/category-theory/tos-as-category.md#the-map-of-the-boundaries-of-category-theory>) |
| E/R/R Analysis: All of Part XIV as E/R/R | stays in the volume (opening section or summary of the chapter) |
| The Summary of Part XIV and the Bridge to Physics | stays in the volume (opening section or summary of the chapter) |

---

Formalization files of the branch — [[math/db/category-theory|the branch page in the database]]: 50 files cited by the chapters of the branch.

<script src="/math/db/assets/math-cards.js?v=4c7eb58b5b" data-mc-boot></script>
