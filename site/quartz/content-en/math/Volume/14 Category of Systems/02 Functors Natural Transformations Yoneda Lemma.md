---
title: "Chapter 2. Functors, Natural Transformations, the Yoneda Lemma"
lang: en
translationOf: "math/Том Математика/14 Категория систем/02 Функторы, естественные преобразования, лемма Йонеды.md"
sourceBlob: a5fb7a24ae9e7e4d0b34169a42ba5684563fe331
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

Chapter 14.1 established the category as a metasystem. This chapter rises to the next storey: *functors*, structure-preserving maps between categories (morphisms of categories); *natural transformations*, morphisms between functors; and, as the culmination, the **Yoneda lemma** and
the **full faithfulness of the Yoneda embedding**.

This is the strongest new chapter of Part XIV: the Yoneda lemma and the fully faithful embedding are here *machine-proved results without axioms*, not a “classical reading.” Their substantive outcome is the exact form of the thesis already built into the setoid equality of 14.1:

> **An object is completely determined by its roles**—by the system of morphisms out of it and into it.

This is the categorical form of P3 (a bridge to 14.3). The basic `Functor.v` is closed without axioms; the compiler also closes the results of the layer `src/category/` without axioms, declaration by declaration (`Print Assumptions`).

## The Functor as a Structural Correspondence

A functor $F:\mathcal{C}\to\mathcal{D}$ is a pair of maps, on objects $F_{\mathrm{obj}}$ and on arrows $F_{\mathrm{mor}}:\Hom_{\mathcal{C}}(a,b)\to\Hom_{\mathcal{D}}(Fa,Fb)$, that preserves structure: $F(\mathrm{id})=\mathrm{id}$ and $F(g\circ f)=F(g)\circ F(f)$.

In Rocq this is a record with three laws.[^1] Besides the preservation of identity and composition, the field `fmor_compat` requires respect for the *setoid* equality of morphisms (`cat_mor_eq`, from 14.1): the functor transfers arrows *up to* their equality rather than “bare arrows.”

**Co- and contravariance.**  A covariant functor preserves the direction of arrows; a contravariant one reverses it—formally this is a functor $\mathcal{C}^{\mathrm{op}}\to\mathcal{D}$ (via `opposite_cat` from 14.1). This subtlety will become essential for the Yoneda embedding (§14.2.7).

**The E/R/R reading.**  A functor is a *role-transfer*: it carries the elements, roles, and rules of the category $\mathcal{C}$ into $\mathcal{D}$, preserving the constitution (identity ${}\to{}$ identity, composition ${}\to{}$ composition). It is machine-checked that a functor preserves isomorphisms (`fmor_preserves_iso`): the role “invertibility” is transferred. The identity functor and the composition of functors (`id_functor`, `compose_functor`) are associative on objects (`compose_functor_assoc`).

**The process reading (a bridge to 14.6).** ToS also has a process side of functoriality. In the formalization it is represented by a numerical model: the correction of level $n$ is defined as $c/2^n$. The derived functors $R^nF$ themselves—a resolution, a functor and its derivatives—are not built in the formalization: this is a horizon.[^2]

## Natural Transformations and the Functor Category $[\mathcal{C},\mathcal{D}]$

A natural transformation $\eta:F\Rightarrow G$ (between functors $F,G:\mathcal{C}\to\mathcal{D}$) is a family of arrows $\eta_a:Fa\to Ga$ consistent with the action on morphisms: for any $f:a\to b$ the square *commutes*, $\eta_b\circ F(f)=G(f)\circ\eta_a$. This is a rule of coherence (L5): the family of components acts “in the same way” throughout the category.

Machine-checked: `Record NatTrans` (`nt_comp`, `nt_natural`); the identity transformation `id_nat_trans` and the *vertical composition* `vert_comp_nat_trans` (the same `Functor.v`).

**The functor category has been built.**  The functors $\mathcal{C}\to\mathcal{D}$ themselves form a category $[\mathcal{C},\mathcal{D}]$: the objects are functors, the morphisms are natural transformations, composition is vertical, and the equality of morphisms is *componentwise*. This category has been *machine-built*, and all its laws are derived *componentwise* from the laws of $\mathcal{D}$.[^3]

## The Natural Isomorphism: The Inverse Is *Natural*

A natural isomorphism is precisely an isomorphism in the functor category $[\mathcal{C},\mathcal{D}]$. Therefore reflexivity, symmetry, and transitivity come *for free* from the general properties of isomorphism (§14.1); each component of a natural isomorphism is an isomorphism (and hence a mono and an epi).[^4]

The substantive theorem of the chapter is `natural_inverse_is_natural`:

> **If a natural transformation is pointwise invertible, then the inverse components
> are *automatically* natural.**

That is, “the inverse of a natural isomorphism is natural” is proved, not postulated. From the standpoint of L5/P4 this matters: the naturalness of the inverse is a *forced* rule that follows from the naturalness of the direct transformation and the invertibility of the components (a diagram chase, 0 axioms), not an additional assumption. The rule constitutes the object (the inverse isomorphism) and leaves it no room to be “unnatural.”

## The Representable Functor and the Yoneda Lemma

**The representable functor.**  Fix an object $x$. The functor $\Hom(x,-):\mathcal{C}\to\SetoidCat$ sends an object $a$ to the *hom-setoid* (the carrier $\Hom_{\mathcal{C}}(x,a)=\texttt{cat\_mor} x a$, with the setoid equality `cat_mor_eq`), and a morphism $f$ to *postcomposition* $g\mapsto f\circ g$. The functor laws follow from the compatibility of composition, the left unit, and the associativity of $\mathcal{C}$. Here the choice of $\mathbf{Setoid}$ in 14.1 pays off: it is precisely the setoid equality of hom-sets that makes $\Hom(x,-)$ a *functor*.[^5]

**The Yoneda lemma.**  For any functor $F:\mathcal{C}\to\SetoidCat$ and object $x$, the natural transformations $\Hom(x,-)\Rightarrow F$ are in *bijection* with the elements of $F(x)$:

$$
\Nat\bigl(\Hom(x,-), F\bigr)\ \cong\ F(x).
$$

The bijection is machine-proved in both directions:

- $Y:\alpha\mapsto \alpha_x(\mathrm{id}_x)$ (evaluate the family at the identity)—`yoneda_to`;
- $Y^{-1}:u\mapsto\bigl(a\mapsto(g\mapsto F(g)(u))\bigr)$—`yoneda_from`;
- $Y\circ Y^{-1}=\mathrm{id}$ (via $F(\mathrm{id})=\mathrm{id}$)—`yoneda_to_from`; $Y^{-1}\circ Y=\mathrm{id}$ (via the naturality of $\alpha$)—`yoneda_from_to`; uniqueness—`yoneda_unique`.

**What the lemma says (E/R/R / P4).**  A natural family is *completely determined by one seed*—the value $\alpha_x(\mathrm{id}_x)\in F(x)$; the naturality square is the *rule of reconstruction* $g\mapsto F(g)(u)$ of the whole family from this seed. Therefore “$\Nat(\Hom(x,-),F)$” is a *finite rule* of reconstruction, not a completed set of all transformations (a cardinality). This clears up the usual puzzle of “how one value knows the whole natural family”: naturality *is* the law, and the element is the seed.

## The Yoneda Embedding: An Object Is Determined by Its Roles

A morphism $h:y\to x$ induces a natural transformation $\Hom(x,-)\Rightarrow\Hom(y,-)$ by precomposition ($g\mapsto g\circ h$). It is machine-proved that this assignment is *full and faithful*:

$$
\texttt{cat\_mor} y x\ =\ \Hom(y,x)\ \cong\ \Nat\bigl(\Hom(x,-), \Hom(y,-)\bigr),
$$

that is, *faithfulness* (distinct morphisms give distinct transformations) and *fullness* (every transformation comes from a morphism) are a direct consequence of the Yoneda lemma with $F:=\Hom(y,-)$. On the left stands precisely $\Hom(y,x)$: this is the *contravariance* of the embedding—the object $x$ goes to $\Hom(x,-)$, and the arrow $h:y\to x$ gives the transformation $\Hom(x,-)\Rightarrow\Hom(y,-)$ (in the code, `yoneda_faithful`, `yoneda_full` over `cat_mor` $y x$).[^6] This is the exact form of the central thesis:

> **an object is completely determined by its system of morphisms**—the categorical form of P3 (the identity
> of an object is through its roles, not through an “internal substance”).

**An honest wall (important).** Fullness and faithfulness are proved *in substance*—as a bijection between a hom-set and the set of natural transformations. Assembling the Yoneda embedding into a *single Functor object* $\mathcal{C}^{\mathrm{op}}\to[\mathcal{C},\SetoidCat]$ by means of the record `Category` *does not go through*: the record has one pair of levels (universes) for all categories, and three constructions tie these levels together incompatibly. The category of setoids puts the carriers of setoids strictly below the level of objects; the functor category $[\mathcal{C},\mathcal{D}]$ equates the level of objects with the level of arrows; the hom-setoid requires the arrows to fit into the carrier of a setoid. In a session that has the functor category, the compiler rejects the definition of the hom-setoid—the refusal is fixed by the command `Fail` in a witness file; the same body with a record of its own level it accepts.[^7] Therefore a single session holds either the functor category or the hom-setoids and the Yoneda lemma. With the levels written out for each category, the embedding is assembled as *one functor with all the laws*—$\mathcal{C}^{\mathrm{op}}\to[\mathcal{C},\mathbf{Set}_v]$ (`uyoneda`): the image of the identity is the identity, the image of a composite is the composite, and the functor is full and faithful (`uyoneda_fully_faithful`).[^8] Its target stands a level above the hom-sets of the source: the compiler requires $v<t\le w$, where $v$ is the level of the arrows of the source, $t$ is the level at which setoids of level $v$ become objects, and $w$ is the level of the objects of the functor category; the same term with a single level it rejects. The embedding has been carried over to every category of the corpus, among them the category of systems $\mathrm{Sys}(L)$ of each level (`corpus_yoneda`, `systems_yoneda`). This is the classical “*the presheaf category is large*”, read through P4: “all functors into all sets” is a ladder of levels, and each of its rungs is a completed category with laws. The wall stands at the record `Category` with one pair of levels for all categories; its place is in the map of boundaries in 14.7.

## E/R/R Analysis: Functor, Naturality, Representation

**Rules (L5).**  The preservation of identity and composition (the constitution of a functor); the naturality square (the coherence of a family); the Yoneda bijection (the rule of reconstructing a family from a seed and the rule “object ${}\leftrightarrow{}$ its representable functor”).

**Roles (L4).**  The functor is a role-transfer (of the structure of $\mathcal{C}$ into $\mathcal{D}$); the natural transformation is a role-family (a coherent set of components); $\Hom(x,-)$ is the role “probing from $x$”; $\alpha_x(\mathrm{id}_x)$ is the role-seed; the Yoneda embedding is the role “to represent an object by its morphisms.”

**Elements (L1${}+{}$P4).** Concrete data: the components $\eta_a$, the morphisms $g:x\to a$, the elements $u\in F(x)$. *Not* an element *in the sense of a completed cardinality*: “the set of all natural transformations” (in the working layer these are natural transformations with componentwise equality / a rule of reconstruction, not a cardinal totality); and the embedding into $[\mathcal{C},\SetoidCat]$ as a single Functor object of the record `Category`—on one pair of levels with the source (the size wall). With levels for each category, the embedding is an element: one functor with laws.

| **Component** | **What it determines** | **E/R/R category** |
|---|---|---|
| preservation of id/composition; naturality square; Yoneda bijection | the constitution of transfer, coherence, and representation | Rule (L5) |
| functor ${}={}$ transfer; nat. trans. ${}={}$ family; $\Hom(x,-)={}$ probe; $\alpha_x(\mathrm{id}_x)={}$ seed | the status of transfers and families | Role (L4) |
| $\eta_a$, $g:x\to a$, $u\in F(x)$ | computable bearers | Element (L1${}+{}$P4) |

**What the analysis removes.** The Yoneda lemma often sounds mystical (“an object knows everything about itself through its arrows”). ToS reads it as a *rule*: naturality forces the reconstruction of a family from one seed, and the embedding makes “object ${}={}$ its roles” an exact bijection. There is no riddle—there is a law (L5) and its seed (L1). And the honest universe wall shows where the categorical language *itself* meets P4: “the category of all presheaves” cannot be assembled together with the embedding into it on a single level; a rung higher, the embedding is assembled as a functor with laws.

## What the Chapter Has Prepared

We have established functors (role-transfer; they preserve isomorphisms), natural transformations, and the *machine-built* functor category $[\mathcal{C},\mathcal{D}]$; we have proved that the inverse of a natural isomorphism is natural; and, as the culmination, the **Yoneda lemma** and the **fully faithful Yoneda embedding** (0 axioms by the compiler: `Print Assumptions`${}={}$“Closed under the global context”). The substantive outcome: *an object is determined by its roles*—the categorical form of P3; the honest wall: the presheaf category cannot be assembled together with the embedding into it on a single level (size, P4).

Next comes Chapter 14.3: the *category of systems* $\mathrm{Sys}(L)$, where the same thesis receives its original, pre-ontological form—`P3_strictly_stronger_than_iso`: isomorphic systems need not be Leibniz-equal. The Yoneda embedding of this chapter is an abstract shadow of the same P3.

---

[^1]: `src/stdlib/Functor.v` (18 Qed, 0 axioms): `Record Functor` (`fobj`, `fmor`, `fmor_compat`, `fmor_id`, `fmor_comp`); `id_functor`, `compose_functor`, `compose_functor_assoc`; the examples `ListFunctor`, `OptionFunctor`, `const_functor`; `fmor_preserves_iso` (a functor preserves isomorphisms).
[^2]: `src/stdlib/D1_DerivedFunctor.v` (20 Qed; all declarations closed by `Print Assumptions`): the number `correction_level` is the correction of level $n$, equal to $c/2^n$; its values are $1$, $1/2$, $1/4$, $1/8$ (`derived_1_at_0`, `derived_1_at_1`, `derived_1_at_2`, `derived_1_at_3`); the sum of the first four corrections is less than $2$ (`derived_sum_bound`). There is no functor in the file: it is a numerical model of a decreasing correction.
[^3]: `src/category/FunctorCategory.v` (4 `Qed`, 0 axioms): `nt_eq` (componentwise equality), `FunctorCat` $\mathcal{C} \mathcal{D}$ as a `Category`; the bridge `FunctorCat_iso_componentwise` (an isomorphism in $[\mathcal{C},\mathcal{D}]$ = a pointwise isomorphism). Whiskering, horizontal composition and the two-dimensional interchange law between vertical and horizontal composition are set out in `src/category/EquivalenceAndGalois.v` (31 `Qed`, 0 axioms): `whisker_left`, `whisker_right`, `horiz_comp_nat_trans`, `nat_trans_interchange`. *The price of the layer (as in 14.1):* `src/category/` (21 files, 264 `Qed`, 489 declarations) has been checked by the compiler declaration by declaration: `Print Assumptions` gives “Closed under the global context”.
[^4]: `src/category/NaturalIsomorphism.v` (7 Qed, 0 axioms): `NaturalIso` as `is_iso` in `FunctorCat`; `nat_iso_id`/`nat_iso_sym`/ `nat_iso_trans`; `nat_iso_components` (a pointwise isomorphism); the components are mono/epi.
[^5]: `src/category/YonedaLemma.v` (3 Qed, 0 axioms): `hom_setoid`, `representable` ($\Hom(x,-):\mathcal{C}\to\SetoidCat$); `yoneda_to`, `yoneda_from`; `yoneda_to_from`, `yoneda_from_to`, `yoneda_unique`.
[^6]: `src/category/YonedaEmbedding.v` (3 Qed, 0 axioms): `yoneda_embed_mor` (precomposition), `yoneda_faithful`, `yoneda_full`.
[^7]: `src/category/UniverseWall.v` (7 Qed; 6 compiler refusals under `Fail`; all statements closed by `Print Assumptions`). The session of the functor category: `copresheaf_cat`—the category of functors into setoids is built; the definition of the hom-setoid (its body taken verbatim from `YonedaLemma.v`) is rejected with the message “Cannot enforce `Category.u1` $\le$ `Setoid.u0` because `Setoid.u0` $<$ `Category.u1`”; the same body with a record of its own level is accepted (`hom_wide_setoid`). Levels written out explicitly: `lyoneda` is the Yoneda embedding as one functor on data; `lyoneda_two_levels` is accepted, the same term with a single level is rejected; the full record with laws is in `YonedaEmbeddingLevels.v`. The files `FunctorCategory.v` and `YonedaLemma.v` do not load together (tried on 2026-12-05: the same error).
[^8]: `src/category/YonedaEmbeddingLevels.v` (23 Qed; 2 compiler refusals under `Fail`; all declarations closed by `Print Assumptions`). Records with levels and laws: `UCat`, `USetoid`, `UFunctor`, `UNat`; `USetCat` and `UFunCat` are categories with the full set of laws. `urep` is $\Hom(x,-)$ as a functor; `uyoneda` is the embedding as one functor: the naturality of the components is `uy_natural`, the functor laws are `uy_compat`, `uy_id`, `uy_comp`. The Yoneda lemma with levels: `uyl_to_from`, `uyl_from_to`, `uyl_unique`; faithfulness and fullness: `uyoneda_faithful`, `uyoneda_full`, `uyoneda_fully_faithful`. The levels of `uyoneda` as the compiler names them: $v<t$, $t\le w$, $u\le w$, $v\le w$, $u\le x$, $v\le x$ ($u$, $v$ are the objects and arrows of the source; $w$, $x$ are the objects and arrows of the functor category). `uyoneda_two_levels` is accepted; the same term with a single level and `urep` with its target on the level of arrows are rejected. Carrying over to the corpus: `of_Category`, `corpus_yoneda`, `corpus_yoneda_fully_faithful`; for the category of systems, `systems_yoneda`, `systems_yoneda_fully_faithful`. The file loads both next to `FunctorCategory.v` and next to `YonedaEmbedding.v`; in the second session the two embeddings coincide on arrows by `reflexivity` (tried on 2026-12-06).

---

Part: [[14 Category of Systems|Part XIV. The Category of Systems]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/14 Category of Systems/01 Categories as Metasystems|Chapter 1. Categories as Metasystems]] · [[math/Volume/14 Category of Systems/03 Category of Systems Sys L|Chapter 3. The Category of Systems Sys(L)]] →
