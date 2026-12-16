---
title: "Chapter 6. Processes as Universal Constructions; Setoid as a Topos"
lang: en
translationOf: "math/Том Математика/14 Категория систем/06 Процессы как универсальные конструкции; Setoid как топос.md"
sourceBlob: fd559cea685f2cf9b4103d7939497a4077588389
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

Chapters 14.1–14.3 worked within a level, 14.4 linked the levels by an adjunction (complementarity), and 14.5 raised the adjunction to a language of dualities. This chapter is about P4 (Finite Actuality)—about how ToS understands *universal constructions*: limits, colimits, exponentials, the subobject classifier. Here ToS has **two readings**, and both dispense with the “completed infinite object”:

- **The process reading (P4 literally):** a limit and a colimit *are processes*. A product is a process of pairs, an equalizer a process of differences, a colimit *the process itself*.
- **The setoid-topos reading (abstract):** the category of setoids $\SetoidCat$ carries a *topos kit* of structures—finite (co)limits, cartesian closedness, a predicate subobject classifier—and all of them are constructive.

**Tiers (honestly, checked by the compiler).** The process reading is the process layer: it depends on `ProcessArithmetic`, where the law of excluded middle stands in two lemmas about monotone bounded processes, while the statements of this chapter do not rest on them—by `Print Assumptions` they are all closed, **0 axioms**. The setoid-topos reading is the layer `src/category/`, also **0 axioms**. The outcome is instructive: the compiler closes both the *concrete* P4 reading and the *abstract* topos reading without the law of excluded middle.

## The Process Reading: Limits Are Processes

Under P4 a universal construction is *computed stage by stage* rather than “assembled” from a completed cone—that is, it *is a process*.
[^1]

**The product is a process of pairs.** $A\times B$ is the pointwise pairing `process_product`: $n\mapsto(R_1 n, R_2 n)$; the projections return the components (`product_fst`/`_snd`; as one lemma, `product_projections`), the pairing is unique (`pairing_unique`: a process of pairs with the given projections coincides stage by stage with `process_product`; together with existence this is the universal property of the product, `product_universal_property`), and if both components are Cauchy, then both projections of the product are Cauchy too (`product_cauchy`). For the process of pairs itself the Cauchy condition is written separately and is equivalent to the Cauchy condition of both components (`pair_process_cauchy_iff_components`).[^7]

**The equalizer is a process of differences.**  $\mathrm{eq}(f,g)$ is `equalizer_process` $f g
= \lambda n. f n - g n$. It converges to zero exactly when $f$ and $g$ are equivalent as processes (`equalizer_converges` and conversely `equalizer_zero_means_equiv`). That is, for processes “to coincide” means that *the equalizer tends to zero*, not “they are equal as completed objects.”

**The coproduct is an interleaving.**  $A+B$ is the alternation (`process_coproduct`): the even positions carry $R_1$, the odd ones $R_2$; the injections land exactly in their places ($R_1(k)$ at position $2k$, $R_2(k)$ at $2k+1$—`coproduct_inj1`/`_inj2`).

## The Flagship of P4: The Colimit Is a Process

The high point of the process reading is the *directed colimit*. A chain of processes $a_0,a_1,a_2,…$ needs no “completed” colimit-object: the **diagonal** serves as one—the process itself

$$
\texttt{chain\_diagonal}\ \mathrm{chain}\ =\ \lambda n. \mathrm{chain} n n
$$

(the definition `chain_diagonal`; `chain_diagonal_unfold` is its unfolding). What makes the diagonal the limit of the chain is the rule of *coherence* (`coherent_chain`): distant members of the chain agree at distant stages. For a coherent chain the diagonal is a Cauchy process (`coherent_diagonal_cauchy`), the chain tends to it (`coherent_chain_tends_to_diagonal`), and the limits of the chain are exactly the processes equivalent to the diagonal (`diagonal_is_the_limit`); the limit of any chain is unique up to the equivalence of processes (`chain_limit_unique`). A particular case is the chain of stages of one process $a$ (`stage_chain`): its coherence is the Cauchy condition (`stage_chain_coherent_iff_cauchy`), and a process is the limit of its stages exactly when it is Cauchy (`stages_tend_to_process_iff_cauchy`). This is P4 in the flesh: “the colimit of the chain $a_0,a_1,…$ is the process $a$ itself”—no completed limit object is required or introduced.

The rule here is load-bearing: the spike chain (member $k$ equals 1 at stage $k$ and 0 at the others) tends to the zero process, while its diagonal is constantly equal to 1—the chain has a limit, and it is a different process (`diagonal_not_limit_without_coherence`). Coherence is a sufficient condition: a step chain tends to its diagonal even without it (`coherence_sufficient_not_necessary`). What is proved is the limit of a chain by the closeness of processes: distant members are arbitrarily close to the diagonal at distant stages. The categorical property is proved under two premises—the coherence of the chain and monotonicity at each stage. In the category `CauchyProcessCat` an arrow is an asymptotic “no greater than”, and an isomorphism is the equivalence of processes (`cauchy_cat_iso_iff_process_equiv`); in it the diagonal of such a chain is a colimit (`coherent_monotone_diagonal_is_categorical_colimit`), unique up to equivalence (`directed_colimit_unique_up_to_process_equiv`). Between two processes there is at most one arrow here, so the colimit is the least upper bound of the chain.[^7]

The same lesson runs through the whole volume: $ℝ$ is a process (Part IV), $\overline{ℚ}$ is a tower without a maximal rung (Part XI), a manifold is a process (Part XII). Categorically it is named in one phrase: **the colimit is the process itself, not a completed object over and above it**. Potential infinity (the process) takes the place of actual infinity (the completed colimit)—exactly what P4 requires.

## The Process Category

Processes are packaged into a *category* in two ways, both in `ProcessAndERRSynthesis.v`. `ProcSpaceCat`: an object is a space of processes with a rational distance at the stages, an arrow is a map of processes that preserves the Cauchy condition and equivalence; the terminal object is `unit_ps`, the binary products are `prod_ps` (`proc_space_has_binary_products`). `CauchyProcessCat`: an object is a single Cauchy process. The early file `ProcessCategory.v` speaks of something else—of maps of systems by levels. [^2] So the compiler decides: by `Print Assumptions` all the declarations of these files and of the process limits are closed, including the Cauchy equalizer (`equalizer_cauchy`). The law of excluded middle stands lower down—in two lemmas of `ProcessArithmetic.v` about monotone bounded processes (`monotone_bounded_Cauchy`, `decreasing_bounded_Cauchy`), and these statements do not rest on them. The process side is the tier **0 axioms** (the map of boundaries is in 14.7).

## The Setoid-Topos Reading: $\SetoidCat$ as a Topos Kit

The abstract side presents universal constructions in the *category of setoids* $\SetoidCat$ (the objects are types with an equivalence, the morphisms are maps that respect it; see 14.1). Here a **topos kit** of structures is assembled—and all of it is **0-axiom**.

**Finite limits.** The terminal object is the unit setoid (`setoid_terminal`); binary products with the universal property (`setoid_prod_beta1`/`_beta2`, `setoid_prod_unique`); equalizers (`eq_equalizes`, `eq_univ`, `eq_unique`). Mathematically, terminal ${}+{}$ binary products ${}+{}$ equalizers form the standard basis of *all* finite limits; these basic components and their universal properties are machine-checked. The first step beyond the basis is also written: in any category a product and an equalizer give a pullback square (`pullback_from_product_and_equalizer`), and in $\SetoidCat$ one exists for every pair of arrows with a common target (`setoid_has_pullbacks`). [^3]

**Finite colimits.**  The initial object is the empty setoid (`setoid_initial`); coproducts with the universal property (`coprod_beta1`/`_beta2`, `coprod_unique`). Initial ${}+{}$ binary coproducts form the standard basis of finite colimits (by machine: these components and their universal properties).
[^4]

**Cartesian closedness.**  The exponential $B^A$ is the setoid of maps $A\to B$ with pointwise equality, with application (`setoid_eval`) and currying (`setoid_curry`); the universal property is the bijection

$$
\Hom(C\times A,\ B)\ \cong\ \Hom(C,\ B^A)
$$

(`exp_beta`, `exp_unique`). Hence $\SetoidCat$ is *cartesian closed*.
[^5]

**The subobject classifier.**  The object of truth values $\Omega=(Prop,\leftrightarrow)$ (at the level of the current setoid layer) with truth `true` and the characteristic arrow `char`: a respecting predicate corresponds to an arrow $A\to\Omega$, and the subobject $\{a\mid P a\}$ is the preimage of truth (`subobject_commute`, `subobject_univ`, `subobject_unique`).
[^6]

**Summary.** $\SetoidCat$ carries finite (co)limits ${}+{}$ cartesian closedness ${}+{}$ a predicate classifier—a **constructive predicate (elementary) topos layer**, entirely 0-axiom (by `Print Assumptions` every declaration is closed). This is the concrete “structure of structures” promised in 14.1.

## The Honest Boundary: A Predicate Topos, Not a Full One

Without axioms the classifier classifies exactly the *regular* monomorphisms—the subsetoids cut out by a rule (`regular_mono_iff_classified_by_omega`). Every arrow has an image, also without axioms: it factors into an epimorphism and a regular monomorphism (`im_factorization_commutes`, `im_surj_is_epi`, `im_incl_is_regular_mono`). The boundary lies further on—where a bijective map has to be inverted.

The price of this step is named exactly. The following three statements are each equivalent to one premise—the principle of unique choice `SetoidUniqueChoice` (“if for each $a$ there is exactly one $b$, then there is a rule $a\mapsto b$”): every arrow that is both a monomorphism and an epimorphism is invertible (`setoid_balanced_iff_unique_choice`); every monomorphism is regular (`all_monos_regular_iff_unique_choice`); every monomorphism is classified (`all_monos_classified_iff_unique_choice`). The premise itself follows from witness extraction (`witness_extraction_gives_unique_choice`); in this layer it is not adopted. Therefore it is honest to speak of a **predicate** topos layer rather than of a full elementary topos. This is not a defect of the construction but its exact domain.

**P4 in both readings.**  The topos constructions are P4 to the same extent as the process ones. The product is *finitely actual* (a pair is a finite bearer); the exponential $B^A$ is a *role-level* internal hom (a setoid with pointwise equality), *not* a cardinal operation on completed sets (cf. Part X); $\Omega=(Prop,\leftrightarrow)$ (at the level of the setoid layer) is an object of values with logical equivalence, *not* “the set of all subsets.” The universal property is everywhere a *rule* of unique factorization, not a completed object over all cones. Both readings are one P4 movement: *the potential instead of the actual*.

## E/R/R Analysis: Universal Constructions as E/R/R

**Rules (L5).**  Universal properties ($\beta$, $\eta$-uniqueness) constitute each construction; on the process side, the preservation of the Cauchy property; on the topos side, pointwise/componentwise setoid equality (role-level, not Leibniz).

**Roles (L4).**  Projections/injections/mediators (limits/colimits); application/currying (the exponential); `char`/the classifier (subobjects); *process-as-colimit*, the role of P4 itself.

**Elements (L1${}+{}$P4).**  Concrete data: the pairs $(R_1 n,R_2 n)$, the differences $f n-g n$, the interleaving, the diagonal $\mathrm{chain} n n$; setoid carriers, $Prop$. *Not* an element: a *completed* infinite limit/colimit (the process side does not introduce it); and the cardinal $B^A$ / a classifier of arbitrary monos (the topos side gives only a *predicate* one).

| **Component** | **What it determines** | **E/R/R category** |
|---|---|---|
| universal properties ($\beta$/$\eta$); Cauchy preservation; coherence of the chain; setoid equality | the constitution of the constructions | Rule (L5) |
| projections/mediators; eval/curry; `char`; process-as-colimit | the status of universal arrows | Role (L4) |
| pairs, differences, diagonal; setoids, $Prop$ | finitely actual bearers | Element (L1${}+{}$P4) |

**P4 diagnostics.**  Both sides are one: *there is no completed infinity*. The colimit is a process, not an object; the exponential is a role-level hom, not a cardinal; the classifier is over respecting predicates, not over all monos. P4 here constructively *builds* rather than rules out.

## What the Chapter Has Prepared

Universal constructions have received two concordant readings. The *process* one (P4 literally): the product is a process of pairs, the equalizer a process of differences, the coproduct an interleaving, and **the colimit is the process itself** (the diagonal $\mathrm{chain} n n$; for a coherent chain it is the limit of the chain, unique up to the equivalence of processes: `diagonal_is_the_limit`)—the flagship of P4. The *setoid-topos* one: $\SetoidCat$ carries finite (co)limits, cartesian closedness, and a predicate subobject classifier—a constructive predicate topos layer. Both readings are one P4 movement: the potential instead of the completed.

**Tiers (honestly).** The process side—`ProcessLimitColimit.v` + `ProcessCategory.v`—is the process layer: all the declarations of both files (28 and 30) are closed—**0 axioms**; the categories of processes are in `ProcessAndERRSynthesis.v` (26 `Qed`), **0 axioms**. The topos side—six files of `src/category/` (`SetoidProducts` 4, `SetoidEqualizers` 3, `SetoidCoproducts` 4, `SetoidExponential` 2, `SetoidClassifier` 4, `SetoidToposCalibration` 26 = **43 `Qed`**)—is **0 axioms**. The honest boundary: a predicate topos, not a full one (the classification of all monomorphisms is equivalent to the principle of unique choice).

Next comes Chapter 14.7, the finale: *all of ToS as a category* (E/R/R itself is a category); the bridge to type theory (Curry–Howard); and the **map of boundaries of Part XIV**—the universe walls (“the category of all categories/presheaves is large”), the place of the law of excluded middle, the continuum price—gathered in one place.

---

[^1]: `src/process/ProcessLimitColimit.v` (20 Qed, 0 Admitted). The module depends on the process stack, where the law of excluded middle stands in two lemmas of `ProcessArithmetic.v`; the statements of the file do not rest on them—by `Print Assumptions` all 28 declarations are closed. Key names: `process_product`, `product_projections`, `equalizer_process`, `equalizer_converges`, `equalizer_zero_means_equiv`, `process_coproduct`, `coproduct_inj1`/`_inj2`, `chain_diagonal`, and others.
[^2]: `src/process/ProcessCategory.v` (20 `Qed`, 0 `Admitted`; all 30 declarations closed by `Print Assumptions`): the bound on the depth of the witness `level_bounded`, the level map of systems `ProcessFunctor` and the endomorphisms `ProcessNatTransComponent` (this file builds no instance of `Record Category` on real processes; and `src/process/ProcessUniversalAdjunction.v`, 24 `Qed`—19 explicit declarations and 10 `Next Obligation` obligations, all 29 closed—belongs to the geometry–gauge class `EffLengthFn` of Chapter 14.5). Instances of the record `Category` for spaces of Cauchy processes and for individual Cauchy processes are built in `src/category/ProcessAndERRSynthesis.v` (26 `Qed`, 0 axioms): `ProcSpaceCat` (the terminal object `proc_space_unit_terminal`, binary products `proc_space_has_binary_products`, the Cauchy criterion for a process of pairs `pair_process_cauchy_iff_components`) and `CauchyProcessCat` (the coincidence of isomorphism with the equivalence of processes `cauchy_cat_iso_iff_process_equiv` and the categorical colimit of the diagonal `coherent_monotone_diagonal_is_categorical_colimit`).
[^3]: `src/category/SetoidProducts.v` (4 `Qed`) and `src/category/SetoidEqualizers.v` (3 `Qed`); 0 `Admitted`, 0 axioms: `unit_setoid`, `setoid_terminal`, `prod_setoid`, `setoid_fst`, `setoid_snd`, `setoid_pair`, `setoid_prod_beta1`, `setoid_prod_beta2`, `setoid_prod_unique`; `eq_setoid`, `eq_incl`, `eq_mediator`, `eq_equalizes`, `eq_univ`, `eq_unique`. The assembly of pullback squares from binary products and equalizers in an arbitrary category and in `SetoidCat` is carried out in `src/category/SetoidToposCalibration.v` (26 `Qed`, 0 axioms): `is_pullback`, `pullback_from_product_and_equalizer`, `setoid_has_pullbacks`.
[^4]: `src/category/SetoidCoproducts.v` (4 Qed, 0 Admitted, 0 axioms): `empty_setoid`/`setoid_initial`, `sum_setoid`/`inl_mor`/`inr_mor`/`sum_copair`, `coprod_beta1`/`_beta2`/`_unique`.
[^5]: `src/category/SetoidExponential.v` (2 Qed, 0 Admitted, 0 axioms): `exp_setoid`, `setoid_eval`, `curry_app`, `setoid_curry`, `exp_beta`, `exp_unique`.
[^6]: `src/category/SetoidClassifier.v` (4 `Qed`, 0 `Admitted`, 0 axioms): `omega_setoid` $=(Prop,\leftrightarrow)$, `setoid_true`, `char`, `char_self`, `sub_setoid`, `subobject_commute`, `subobject_univ`, `subobject_unique`. In `src/category/SetoidToposCalibration.v` (26 `Qed`, 0 axioms) it is proved that the square of a subsetoid is a pullback square (`classifier_square_is_pullback`), that every morphism in `SetoidCat` admits the canonical image factorization into an epimorphism and a regular monomorphism (`setoid_mono_iff_reflects_eq`, `setoid_epi_iff_surj`, `im_factorization_commutes`, `im_surj_is_epi`, `im_incl_is_regular_mono`), and that `omega_setoid` classifies exactly the regular monomorphisms (`regular_mono_iff_classified_by_omega`)—all of this without axioms. The balancedness of `SetoidCat`, the regularity of all monomorphisms and their classification are each equivalent to the premise of unique choice `SetoidUniqueChoice` (`setoid_balanced_iff_unique_choice`, `all_monos_regular_iff_unique_choice`, `all_monos_classified_iff_unique_choice`); the premise is not adopted in the file, and it follows from witness extraction (`witness_extraction_gives_unique_choice`).
[^7]: `src/process/ProcessChainLimit.v` (34 `Qed`, 0 axioms): pairing—`pair_process_eq`, `pairing_unique`, `pairing_unique_leibniz`, `two_pairings_agree`, `product_universal_property`, `pairing_respects_equiv`; chains—`coherent_chain`, `chain_tends_to`, `coherent_diagonal_cauchy`, `coherent_members_near_diagonal`, `coherent_chain_tends_to_diagonal`, `chain_limit_unique`, `chain_limit_respects_equiv`, `diagonal_is_the_limit`, `coherent_limit_is_cauchy`; stages—`stage_chain`, `stage_chain_coherent_iff_cauchy`, `stages_tend_to_process_iff_cauchy`; the boundary—`spike_chain`, `spike_chain_tends_to_zero`, `spike_diagonal_not_zero`, `diagonal_not_limit_without_coherence`, `step_chain`, `coherence_sufficient_not_necessary`; the summary—`process_chain_limit_synthesis`. In `src/category/ProcessAndERRSynthesis.v` (26 `Qed`, 0 axioms) a separate Cauchy condition on a process of pairs `nat -> Q * Q` is introduced (`pair_process_cauchy_iff_components`), and the categorical universal property of the colimit, with transition arrows, is proved for the diagonal of a coherent stagewise monotone chain in `CauchyProcessCat` (`coherent_monotone_diagonal_is_categorical_colimit`, `directed_colimit_unique_up_to_process_equiv`).

---

Part: [[14 Category of Systems|Part XIV. The Category of Systems]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/14 Category of Systems/05 Adjunctions as a Universal Language of Dualities|Chapter 5. Adjunctions as a Universal Language of Dualities]] · [[math/Volume/14 Category of Systems/07 Synthesis All of Tos as a Category Bridge to Type Theory Map of Boundaries|Chapter 7. Synthesis: All of ToS as a Category; the Bridge to Type Theory; the Map of Boundaries]] →
