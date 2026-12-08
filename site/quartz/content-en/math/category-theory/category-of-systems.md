---
title: "The Category of Systems"
description: "Category Theory › The Category of Systems: The category Sys(L): systems and morphisms; Initial and terminal objects; The Elements functor; Isomorphism and equality (P3); Functors between levels: embed and forget; The adjunction embed ⊣ forget and the equivalence of categories."
translationOf: "math/category-theory/category-of-systems.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=ff19423258" data-mc-css>

A topic of the branch [[math/category-theory/index|Category Theory]]: 6 subtopics. The text is assembled from sections of chapters 14.3 and 14.4 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#the-category-sysl-systems-and-morphisms" data-router-ignore data-no-popover="true">The category Sys(L): systems and morphisms</a><a href="#initial-and-terminal-objects" data-router-ignore data-no-popover="true">Initial and terminal objects</a><a href="#the-elements-functor" data-router-ignore data-no-popover="true">The Elements functor</a><a href="#isomorphism-and-equality-p3" data-router-ignore data-no-popover="true">Isomorphism and equality (P3)</a><a href="#functors-between-levels-embed-and-forget" data-router-ignore data-no-popover="true">Functors between levels: embed and forget</a><a href="#the-adjunction-embed--forget-and-the-equivalence-of-categories" data-router-ignore data-no-popover="true">The adjunction embed ⊣ forget and the equivalence of categories</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## The category Sys(L): systems and morphisms

### A System Is an Object, a Morphism Is the Preservation of a Criterion

*From the volume — [chapter 14.3, this section](<math/Volume/14 Category of Systems/03 Category of Systems Sys L.md#a-system-is-an-object-a-morphism-is-the-preservation-of-a-criterion>).*

A return to Chapter I.4. A *system* at level $L$ carries its elements (`ElemOf` $S$) and a criterion (a role-rule constituting what belongs to the system). A *morphism* $f:S_1\to S_2$ is a map of elements $\texttt{ElemOf} S_1\to\texttt{ElemOf} S_2$ that *preserves the criterion*: it carries “being an element of $S_1$” into “being an element of $S_2$.”

In the machine formalization this is a record with composition and a setoid equality of morphisms.[^1] Composition is associative and the identity is neutral—exactly the conditions for systems and their morphisms to form a category (the next section). The roles of morphisms are introduced as well: the *embedding* (`is_embedding`, injective on elements), the *surjection* (`is_surjection`), and the *isomorphism* (`is_isomorphism`, an invertible pair in both directions).

### The Category $\Sys(L)$

*From the volume — [chapter 14.3, this section](<math/Volume/14 Category of Systems/03 Category of Systems Sys L.md#the-category-sysl>).*

The assembled category is `SystemCat` $L$: the objects are systems of level $L$, the morphisms are `SystemMorphism`, composition is `compose_morphism`, and the equality of morphisms is a setoid equality.[^2]

It is machine-checked that the categorical notions coincide with the systemic ones: an isomorphism in `SystemCat` is equivalent to a system isomorphism (`SystemCat_iso_iff_isomorphism`); an embedding implies being a monomorphism, and a surjection implies being an epimorphism (`embedding_implies_SystemCat_mono`, `surjection_implies_SystemCat_epi`). That is, the categorical language of 14.1 does *describe* systems: the “mono/epi/iso” of the network of arrows are the “embedding/surjection/isomorphism” of systems.

**Formalization of the subtopic:** [[math/db/src/stdlib/Category.v.md|Category.v]] · [[math/db/src/SystemCategory.v.md|SystemCategory.v]] · [[math/db/src/SystemMorphism.v.md|SystemMorphism.v]]

## Initial and terminal objects

### Initial and Terminal Objects: The Hierarchy from Below

*From the volume — [chapter 14.3, this section](<math/Volume/14 Category of Systems/03 Category of Systems Sys L.md#initial-and-terminal-objects-the-hierarchy-from-below>).*

In $\Sys(L)$ there are initial and terminal objects: the *empty system* `empty_system` (a unique arrow from it into any system) and the *unit system* `unit_system` (a unique arrow into it).[^3]

**A P4 subtlety: they cannot be placed at the bottom.**  The construction of `empty_system` and `unit_system` requires a *witness* $w\ll L$—a level *below* $L$. At the level $L1$ there is no such witness (`no_system_at_L1_with_witness`), and `SystemCat` $L1$ is degenerate (`SystemCat_L1_vacuous`); the initial and terminal objects appear only at levels of the form $LS L$ (`SystemCat_LS_has_initial_and_terminal`). This is an honest P4 lesson: “the empty” and “the unit” are *roles in the hierarchy*, not primary objects at the bottom—they themselves rest on a level beneath them. (A parallel with Part X: the empty set is not an object free of presuppositions.)

**Formalization of the subtopic:** [[math/db/src/SystemCategory.v.md|SystemCategory.v]]

## The Elements functor

### The Elements Functor: Forgetting Down to the Carrier

*From the volume — [chapter 14.3, this section](<math/Volume/14 Category of Systems/03 Category of Systems Sys L.md#the-elements-functor-forgetting-down-to-the-carrier>).*

The categorical reading of E/R/R gives the *forgetful functor* “system ${}\mapsto{}$ its elements”:

$$
\texttt{ElementsFunctor}\ L\ :\ \Sys(L)\ \longrightarrow\ \mathbf{TypeCat},
$$

which assigns to an object the type of its elements, and to a morphism its action on elements. It is *faithful* (`ElementsFunctor_faithful`: a morphism is determined by its action on elements) and *preserves isomorphisms* (`ElementsFunctor_preserves_iso`).
[^4]

From the E/R/R standpoint, “elements” are the *image of the forgetful functor*; “roles” are the structure of morphisms; “rules” are the laws of the category and (below) the P3 separation. An isomorphism of systems gives a bijection of their elements (`iso_gives_element_bijection`)—but, as we will now see, it does *not* give the Leibniz equality of the systems.

**Formalization of the subtopic:** [[math/db/src/ERR_Categorical.v.md|ERR_Categorical.v]]

## Isomorphism and equality (P3)

### The Core of P3: Isomorphism $\neq$ Leibniz Equality

*From the volume — [chapter 14.3, this section](<math/Volume/14 Category of Systems/03 Category of Systems Sys L.md#the-core-of-p3-isomorphism-neq-leibniz-equality>).*

This is the center of the chapter and one of the summits of Part XIV. The relation “equality / isomorphism” has been decomposed by machine into two asymmetric halves:

- **Leibniz equality implies isomorphism:** equal systems are isomorphic (`P3_eq_implies_iso`)—the trivial side.
- **Isomorphism does *not* imply Leibniz equality:** there exist systems isomorphic in `SystemCat` but not equal as Rocq objects (`P3_strictly_stronger_than_iso`, `iso_not_implies_P3`).

Together this is `P3_separation_categorical`: *isomorphism is strictly weaker than Leibniz equality*. Isomorphism preserves everything visible “from outside”—the predicate-criterion (`iso_implies_predicate_equiv`), the bijection of elements, well-formedness—but *not* every internal marking: for example, the position bound is *not* invariant under isomorphism (`position_bound_not_iso_invariant`).
[^5]

**Why this is P3.**  P3 (Intensional Identity) asserted that *intensional* identity is finer than extensional coincidence. Here this becomes an exact categorical theorem: “to behave in the same way with respect to all arrows” (isomorphism) is *strictly weaker* than “to be the same object” (Leibniz equality). The link with 14.2 is direct: the Yoneda embedding (the local layer of 14.2) says that an object is determined by its roles *up to isomorphism*—and P3 adds that this precision is *not* identity. The categorical structure works invariantly with isomorphism; Leibniz equality remains a *meta-level* relation of Rocq objects and is not a categorical invariant—this is an *honest* boundary, not a defect.

**Formalization of the subtopic:** [[math/db/src/ERR_Categorical.v.md|ERR_Categorical.v]]

## Functors between levels: embed and forget

### The Hierarchy of Levels: The Relation $\ll$

*From the volume — [chapter 14.4, this section](<math/Volume/14 Category of Systems/04 Functors Between Levels and Adjunction.md#the-hierarchy-of-levels-the-relation-ll>).*

The arrows `embed`/`forget` move along the *spine* of ToS—the strict order on levels. The type `Level` is generated by two constructors (the bottom `L1` and the passage to the next level, `LS`), and the relation $w\ll L$ (“the level $w$ is *below* $L$”) is a well-founded strict order.
[^6] We will need exactly four of its properties: transitivity ($w\ll L\ll LS L\Rightarrow w\ll LS L$), the fact $L\ll LS L$ (each level is below the next), *irreflexivity* $\neg (L\ll L)$—this is P1 itself (the exclusion of self-membership in the form “a level is not below itself”)—and the *decidability* of comparison. Irreflexivity will turn out to be exactly the place where `forget` runs into an obstruction.

### `embed`: A Level Embeds into the Next

*From the volume — [chapter 14.4, this section](<math/Volume/14 Category of Systems/04 Functors Between Levels and Adjunction.md#embed-a-level-embeds-into-the-next>).*

The embedding of a system $S$ from level $L$ into $LS L$ keeps *the same* elements, *the same* criterion, and *the same* witness $w$; only the proof of the witness’s legitimacy changes: it was $w\ll L$ and becomes $w\ll LS L$, via transitivity and $L\ll LS L$. Nothing happens on the elements:

$$
\texttt{ElemOf} (LS L) (\texttt{embed}\ S)\ =\ \texttt{ElemOf} L S
$$

*definitionally* (`embed_obj_elem_eq`, `level_bridge`); a morphism is embedded by the same function on elements (`embed_preserves_structure`).

This is a *full-fledged functor*—`EmbedFunctor` $L:\Sys(L)\to\Sys(LS L)$: it preserves identity and composition, is *faithful* (`embed_faithful`), preserves embeddings, surjections, and isomorphisms (`embed_preserves_embedding`, `embed_preserves_surjection`, `embed_preserves_iso`), and takes the empty system to an initial one (`embed_empty_is_initial`).
[^7] The substantive reading is direct: **the lower level sits in the upper one without distortion**—elements, criterion, and the network of morphisms are transferred one to one. The level-structure is “invisible from below”: from the standpoint of elements, $S$ and $\texttt{embed}\ S$ are indistinguishable.

### `forget`: The Partial Forgetting of a Level

*From the volume — [chapter 14.4, this section](<math/Volume/14 Category of Systems/04 Functors Between Levels and Adjunction.md#forget-the-partial-forgetting-of-a-level>).*

The reverse move lowers a system from $LS L$ to $L$, and here an asymmetry arises. A system on $LS L$ is *forgettable* (`is_forgettable`) if its witness is strictly below $L$:

$$
\texttt{is\_forgettable} L T\ :=\ (\text{the witness of } T)\ \ll\ L.
$$

Only under this hypothesis can one build `forget_obj` $L T H_f:\Sys(L)$: the legitimacy of the witness at the new level is given by the hypothesis $H_f$ itself.

**The P1 obstruction.**  Not every system on $LS L$ is forgettable. Take a system whose witness *equals* $L$ (`witness_L_system`): to forget it would mean obtaining $L\ll L$, which irreflexivity—P1—rules out. Therefore (`witness_L_not_forgettable`)

$$
\texttt{P1\_obstructs\_total\_forget}\ :\ \exists T,\ \neg \texttt{is\_forgettable} L T.
$$

Forgettability itself is *decidable* (`is_forgettable_dec`): for each system one can *compute* whether it can be lowered.

**Why `forget` does not package into a `Functor`.**  Since `forget` is defined only on part of the objects (the hypothesis $H_f$ is needed), it does *not* form an instance of the Rocq structure `Functor` (which requires a total `fobj` on all objects). This is an honest constitution, not laziness of formalization: **the adjunction is written as a set of standalone lemmas with explicit
forgettability hypotheses**, not as a pair of functors.
[^8] Nevertheless *all* the properties of the adjunction—the hom-bijection, naturality, unit, counit, triangles—are proved pointwise (the next section). `forget_mor` is faithful on its domain of definition and preserves embeddings (`forget_faithful`, `forget_preserves_embedding`).

**Formalization of the subtopic:** [[math/db/src/foundation/LevelStructure.v.md|LevelStructure.v]] · [[math/db/src/foundation/Ordinal.v.md|Ordinal.v]] · [[math/db/src/LevelAdjunction.v.md|LevelAdjunction.v]] · [[math/db/src/LevelFunctors.v.md|LevelFunctors.v]] · [[math/db/src/process/ProcessAdjunction.v.md|ProcessAdjunction.v]] · [[math/db/src/process/ProcessFiniteDim.v.md|ProcessFiniteDim.v]] · [[math/db/src/stdlib/Functor.v.md|Functor.v]] · [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]] · [[math/db/src/UniversePolymorphism.v.md|UniversePolymorphism.v]]

## The adjunction embed ⊣ forget and the equivalence of categories

### The Adjunction $\texttt{embed}\dashv\texttt{forget}$ Is Complementarity

*From the volume — [chapter 14.4, this section](<math/Volume/14 Category of Systems/04 Functors Between Levels and Adjunction.md#the-adjunction-textttembeddashvtextttforget-is-complementarity>).*

The heart of the chapter. Between levels there is a natural bijection of hom-sets:

$$
\Hom_{\Sys(LS L)}\!\big(\texttt{embed}\ S,\ T\big)\ \;\cong\;\
  \Hom_{\Sys(L)}\!\big(S,\ \texttt{forget}\ T\big),
$$

from left to right, `adj_forward`; from right to left, `adj_backward`; the two sides are mutually inverse (`level_adjunction`) and natural in $S$ and in $T$ (`adj_natural_S`, `adj_natural_T`, `adj_naturality_square`). By the definition of adjunction this means: **`embed` is the *left* adjoint, `forget` the *right* one.**
[^9]

**The unit and the counit.**  The unit $\eta_S:S\to\texttt{forget}(\texttt{embed} S)$ is an *isomorphism* (`adjunction_unit_is_iso`); moreover, $\texttt{forget}(\texttt{embed} S)=S$ holds *in the Leibniz sense* (`forget_embed_roundtrip`). The counit $\varepsilon_T:\texttt{embed}(\texttt{forget} T)\to T$ is an isomorphism for forgettable $T$ (`adjunction_counit_is_iso_for_forgettable`). Both triangle identities hold (`triangle_identity_1`, `triangle_identity_2`). Since the unit is an isomorphism, the adjunction is “tight”; categorically this means that `embed` is *fully faithful*. *Faithfulness* is proved explicitly by machine (`embed_faithful`), and *fullness* follows from the unit being an isomorphism (`forget_embed_adjunction_tight`); this agrees with what we already knew about `embed` directly.
[^10]

**Why this is complementarity.**  The principle of complementarity asserts that a system has *complementary* aspects that cannot be specified simultaneously. Categorically, this is exactly a pair of adjoints: `embed` *adds* the level-structure, `forget` *removes* it—two complementary views of one structure, neither of which by itself is the full picture. This thesis is assembled by machine: `P2_categorical`/`P2_holds` (the adjunction at every level), `P2_unit_is_iso`, `P2_counit_is_iso_forgettable`, and the summarizing `P2_grand_summary`.
[^11]

**This is *not* an equivalence.**  From the P1 obstruction it follows that `forget` is *not* total, and hence the adjunction is *not* an equivalence of categories (`complementarity_not_equivalence`): among the systems of level $LS L$ there are non-forgettable ones, which cannot be reached from below. This is the *asymmetry* of complementarity (`complementarity_asymmetry`): up-and-down returns the original ($\texttt{forget}\circ\texttt{embed}=\mathrm{id}$), but down-and-up covers only the forgettable part.

### Equivalence of Categories: Sameness up to Role

*From the volume — [chapter 14.4, this section](<math/Volume/14 Category of Systems/04 Functors Between Levels and Adjunction.md#equivalence-of-categories-sameness-up-to-role>).*

The adjunction of levels is a particular (and “tight”) case. The general notion “two categories are one and the same up to role” is *equivalence*. We build it as a ToS structure: `CatEquiv` $C D$ carries two functors $F:C\to D$, $G:D\to C$ and *natural isomorphisms* $\mathrm{id}_C\cong G\circ F$, $F\circ G\cong\mathrm{id}_D$. The inverses of the unit and the counit are carried as *data* (rather than as existence inside Prop), so the symmetry $D\simeq C$ is a mere permutation of fields (`equiv_sym`).
[^12] The unit and the counit turn out to be natural isomorphisms (`ce_unit_is_nat_iso`, `ce_counit_is_nat_iso`), and both functors are *essentially surjective* (`equiv_F_ess_surjective`, `equiv_G_ess_surjective`): every object of the target is isomorphic to the image of some object of the source. Reflexivity is given by the identity equivalence $C\simeq C$ (`id_equiv`), where all four natural transformations are identities.
[^13]

**An echo of P3.**  Equivalence is *weaker* than isomorphism of categories: what is required is only $G\circ F\cong\mathrm{id}$, not $G\circ F=\mathrm{id}$ “exactly.” This is a direct categorical echo of P3 from 14.3: it is natural to measure “sameness” *up to isomorphism*, not up to Leibniz equality.

**The contrast with levels.**  The adjunction $\texttt{embed}\dashv\texttt{forget}$ is even *tighter* than an equivalence requires (the unit is an isomorphism *always*, the counit an isomorphism *on the forgettable part*)—and yet it is *not* an equivalence: `embed` is not essentially surjective (the non-forgettable systems of P1). Hence $\Sys(L)$ sits in $\Sys(LS L)$ as a full role-subpart with a partial return (`forget`) on the forgettable objects, but does not exhaust it. Equivalence, for its part, is the right scale of “sameness up to role” for *whole* categories, and by it we will measure the dualities of the volume in 14.5.

**Formalization of the subtopic:** [[math/db/src/category/EquivalenceOfCategories.v.md|EquivalenceOfCategories.v]] · [[math/db/src/category/IdentityEquivalence.v.md|IdentityEquivalence.v]] · [[math/db/src/LevelAdjunction.v.md|LevelAdjunction.v]] · [[math/db/src/LevelFunctors.v.md|LevelFunctors.v]] · [[math/db/src/process/ProcessAdjunction.v.md|ProcessAdjunction.v]]

## Formalization of the Topic

16 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/category-of-systems|formalization database]].

[[math/db/src/category/EquivalenceOfCategories.v.md|EquivalenceOfCategories.v]] · [[math/db/src/category/IdentityEquivalence.v.md|IdentityEquivalence.v]] · [[math/db/src/ERR_Categorical.v.md|ERR_Categorical.v]] · [[math/db/src/foundation/LevelStructure.v.md|LevelStructure.v]] · [[math/db/src/foundation/Ordinal.v.md|Ordinal.v]] · [[math/db/src/LevelAdjunction.v.md|LevelAdjunction.v]] · [[math/db/src/LevelFunctors.v.md|LevelFunctors.v]] · [[math/db/src/process/ProcessAdjunction.v.md|ProcessAdjunction.v]] · [[math/db/src/process/ProcessFiniteDim.v.md|ProcessFiniteDim.v]] · [[math/db/src/Roles.v.md|Roles.v]] · [[math/db/src/stdlib/Category.v.md|Category.v]] · [[math/db/src/stdlib/Functor.v.md|Functor.v]] · [[math/db/src/SystemCategory.v.md|SystemCategory.v]] · [[math/db/src/SystemMorphism.v.md|SystemMorphism.v]] · [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]] · [[math/db/src/UniversePolymorphism.v.md|UniversePolymorphism.v]]

<script src="/math/db/assets/math-cards.js?v=e361d79dfb" data-mc-boot></script>

---

[^1]: `src/SystemMorphism.v` (17 Qed, 0 Admitted; in `origin/main`; isomorphism is defined constructively, without the Axiom of Choice—the file declares 0 axioms): `ElemOf`, `Record SystemMorphism` (`mkSystemMorphism`), `id_morphism`, `compose_morphism`, `morphism_eq` (+ refl./sym./trans.), `compose_assoc`, `compose_id_left`/`_right`; `is_embedding`, `is_surjection`, `is_isomorphism` (+ `iso_symmetric`, `iso_pair_predicate_equiv`).
[^2]: `src/SystemCategory.v` (29 Qed, 0 axioms; in `origin/main`): `SystemCat` $L$ as a `Category`; `SystemCat_valid`, `SystemCat_comp_is_compose`, `SystemCat_id_is_id`; `SystemCat_iso_iff_isomorphism`, `embedding_implies_SystemCat_mono`, `surjection_implies_SystemCat_epi`, `SystemCat_iso_compose`.
[^3]: `SystemCategory.v`: `empty_system`, `empty_is_initial`; `unit_system`, `unit_is_terminal`; `SystemCat_initial_unique`, `SystemCat_terminal_unique`; `SystemCat_LS_has_initial_and_terminal`.
[^4]: `src/ERR_Categorical.v` (24 Qed, 0 axioms; in `origin/main`): `ElementsFunctor`, `ElementsFunctor_obj`/`_mor`, `ElementsFunctor_faithful`, `ElementsFunctor_preserves_iso`; `iso_gives_element_bijection`.
[^5]: `ERR_Categorical.v`: `P3_eq_implies_iso`, `iso_implies_predicate_equiv`, `P3_strictly_stronger_than_iso`, `iso_not_implies_P3`, `P3_separation_categorical`, `position_bound_not_iso_invariant`, `well_formed_iso_invariant`, `err_decomposition`.
[^6]: `src/TheoryOfSystems_Core_ERR.v`: `Level` (`L1`, `LS`), `level_lt` (the notation $\ll$), `level_lt_trans` (transitivity), `level_lt_LS` ($L\ll LS L$), `level_lt_irrefl` ($\neg L\ll L$—this is P1), `level_lt_dec` (decidability). *A remark:* this concerns the *system* hierarchy `Level`, not ordinals (`foundation/Ordinal.v`) or the geometric DOF levels (`foundation/LevelStructure.v`); these are different notions of “level.”
[^7]: `src/LevelFunctors.v` (30 proved lemmas, 0 Admitted, 0 axioms; in `origin/main`; of these, 3 are closed with `Defined.`—`embed_is_forgettable`, `embed_2_forgettable_to_LS`/`_to_L`—and the rest with `Qed.`): `embed_obj`, `embed_mor`, `EmbedFunctor`, `embed_obj_elem_eq`, `embed_faithful`, `embed_preserves_iso`, `embed_empty_is_initial`, and others.
[^8]: The key remark of `src/LevelAdjunction.v` (lines 11–14): “Since `forget` is partial (requires `is_forgettable`), we cannot form a proper `Functor` instance for it. Instead, we prove all adjunction properties as standalone lemmas with explicit forgettability hypotheses.”
[^9]: The direction is fixed by the bijection itself. An adjunction $F\dashv G$ (where $F$ is the left adjoint and $G$ the right one) is $\Hom_{D}(F c,d)\cong\Hom_{C}(c,G d)$; matching them, $F=\texttt{embed}$, $G=\texttt{forget}$. This is the form “*free* $\dashv$ *forgetful*”: `embed` embeds freely, `forget` forgets the level. The same is confirmed by the unit $\eta_S:S\to\texttt{forget}(\texttt{embed} S)$ (of the form $1\to GF$) and the counit $\varepsilon_T:\texttt{embed}(\texttt{forget} T)\to T$ (of the form $FG\to 1$). The canonical machine statement `P2_categorical` (`ProcessAdjunction.v`) formulates exactly “`Embed` $\dashv$ `Forget`.” In the old *headers* of the files (`LevelAdjunction.v`, `ProcessAdjunction.v`) the reverse *verbal* labeling of the roles may occur; the direction here is fixed by the hom-bijection itself, not by a banner: $\Hom(\texttt{embed} S,T)\cong\Hom(S,\texttt{forget} T)$, hence $\texttt{embed}\dashv\texttt{forget}$.
[^10]: `src/LevelAdjunction.v` (25 Qed, 0 Admitted, 0 axioms; in `origin/main`): `adj_forward`/`adj_backward`, `level_adjunction`, `adj_natural_S`/`_T`, `adjunction_unit_component`/`_is_iso`, `adjunction_counit_component`, `triangle_identity_1`/`_2`, `embed_reflects_iso`, `forget_embed_adjunction_tight`, `adj_preserves_iso`/`adj_reflects_iso`.
[^11]: `src/process/ProcessAdjunction.v`, the synthetic layer of complementarity (0 Admitted; in `origin/main`). The file lies in the *process* layer and imports `Classical`, so it inherits `classic` in its tier—but the re-exported core of the adjunction consists of the same 0-axiom lemmas from `LevelAdjunction.v`. Here too are the monad $\texttt{forget}\circ\texttt{embed}$ (which *is the identity*, `monad_is_identity`) and the comonad $\texttt{embed}\circ\texttt{forget}$ (`comonad_counit_is_iso`).
[^12]: `src/category/EquivalenceOfCategories.v` (7 Qed, 0 Admitted, 0 axioms; **local layer** `src/category/`, commit `90ebd74`, awaiting `git push`): `Record CatEquiv`, `ce_unit_is_nat_iso`, `ce_counit_is_nat_iso`, `equiv_F_ess_surjective`, `equiv_G_ess_surjective`, `equiv_sym`, `equiv_F_preserves_iso`; the definitions `is_ess_surjective`/`is_faithful`/`is_full`. Unlike `LevelFunctors.v`/`LevelAdjunction.v` (in `origin/main`), this section rests on the *local* layer `src/category/`; until the `push` we do not mix its status with the confirmed `origin/main`.
[^13]: `src/category/IdentityEquivalence.v` (2 Qed, 0 axioms; the local layer): `id_equiv`, `id_equiv_unit_components`, `id_equiv_ess_surjective`. Together with `equiv_sym` this gives the reflexivity and symmetry of $\simeq$; transitivity (the gluing of equivalences) is left for later.
