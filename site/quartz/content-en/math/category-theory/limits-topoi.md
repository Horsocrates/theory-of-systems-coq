---
title: "Limits, Processes, Topoi"
description: "Category Theory › Limits, Processes, Topoi: Limits and colimits as processes; The process category; Setoids as a topos."
translationOf: "math/category-theory/limits-topoi.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=a5c6f6c1b6" data-mc-css>

A topic of the branch [[math/category-theory/index|Category Theory]]: 3 subtopics. The text is assembled from sections of chapter 14.6 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#limits-and-colimits-as-processes" data-router-ignore data-no-popover="true">Limits and colimits as processes</a><a href="#the-process-category" data-router-ignore data-no-popover="true">The process category</a><a href="#setoids-as-a-topos" data-router-ignore data-no-popover="true">Setoids as a topos</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## Limits and colimits as processes

### The Process Reading: Limits Are Processes

*From the volume — [chapter 14.6, this section](<math/Volume/14 Category of Systems/06 Processes as Universal Constructions Setoid as Topos.md#the-process-reading-limits-are-processes>).*

Under P4 a universal construction is *computed stage by stage* rather than “assembled” from a completed cone—that is, it *is a process*.
[^1]

**The product is a process of pairs.**  $A\times B$ is the pointwise pairing `process_product`: $n\mapsto(R_1 n, R_2 n)$; the projections return the components (`product_fst`/`_snd`), the pairing is unique (`product_universal`), and if both components are Cauchy, so is the product (`product_cauchy`).

**The equalizer is a process of differences.**  $\mathrm{eq}(f,g)$ is `equalizer_process` $f g
= \lambda n. f n - g n$. It converges to zero exactly when $f$ and $g$ are equivalent as processes (`equalizer_converges` and conversely `equalizer_zero_means_equiv`). That is, for processes “to coincide” means that *the equalizer tends to zero*, not “they are equal as completed objects.”

**The coproduct is an interleaving.**  $A+B$ is the alternation (`process_coproduct`): the even positions carry $R_1$, the odd ones $R_2$; the injections land exactly in their places ($R_1(k)$ at position $2k$, $R_2(k)$ at $2k+1$—`coproduct_inj1`/`_inj2`).

### The Flagship of P4: The Colimit Is a Process

*From the volume — [chapter 14.6, this section](<math/Volume/14 Category of Systems/06 Processes as Universal Constructions Setoid as Topos.md#the-flagship-of-p4-the-colimit-is-a-process>).*

The high point of the process reading is the *directed colimit*. A chain of processes $a_0,a_1,a_2,…$ needs no “completed” colimit-object: the **diagonal** serves as one—the process itself

$$
\texttt{directed\_colimit}\ \mathrm{chain}\ =\ \lambda n. \mathrm{chain} n n
$$

(`colimit_diagonal`). This is P4 in the flesh: “the colimit of the chain $a_0,a_1,…$ is the process $a$ itself”—no completed limit object is required or introduced.

The same lesson runs through the whole volume: $ℝ$ is a process (Part IV), $\overline{ℚ}$ is a tower without a maximal rung (Part XI), a manifold is a process (Part XII). Categorically it is named in one phrase: **the colimit is the process itself, not a completed object over and above it**. Potential infinity (the process) takes the place of actual infinity (the completed colimit)—exactly what P4 requires.

**Formalization of the subtopic:** [[math/db/src/process/ProcessArithmetic.v.md|ProcessArithmetic.v]] · [[math/db/src/process/ProcessLimitColimit.v.md|ProcessLimitColimit.v]]

## The process category

*From the volume — [chapter 14.6, this section](<math/Volume/14 Category of Systems/06 Processes as Universal Constructions Setoid as Topos.md#the-process-category>).*

When processes are packaged into a *category* (the objects are processes, the morphisms are consistent maps), L3 comes into play: the formalization of the process category *imports* `Classical`.
[^2] This is an honest boundary of tier: the *elementary* process definitions are simple, but already the Cauchy equalizer (`equalizer_cauchy`) and the like rest on the ℚ-Cauchy analysis, and that analysis imports `Classical`. Therefore we *conservatively* assign the process side to the `classic` tier rather than to “0 axioms”; the exact status of particular lemmas is verified via `Print Assumptions` (the map of boundaries is in 14.7).

**Formalization of the subtopic:** [[math/db/src/process/ProcessArithmetic.v.md|ProcessArithmetic.v]] · [[math/db/src/process/ProcessCategory.v.md|ProcessCategory.v]] · [[math/db/src/process/ProcessLimitColimit.v.md|ProcessLimitColimit.v]] · [[math/db/src/process/ProcessUniversalAdjunction.v.md|ProcessUniversalAdjunction.v]]

## Setoids as a topos

### The Setoid-Topos Reading: $\SetoidCat$ as a Topos Kit

*From the volume — [chapter 14.6, this section](<math/Volume/14 Category of Systems/06 Processes as Universal Constructions Setoid as Topos.md#the-setoid-topos-reading-setoidcat-as-a-topos-kit>).*

The abstract side presents universal constructions in the *category of setoids* $\SetoidCat$ (the objects are types with an equivalence, the morphisms are maps that respect it; see 14.1). Here a **topos kit** of structures is assembled—and all of it is **0-axiom**.

**Finite limits.**  The terminal object is the unit setoid (`setoid_terminal`); binary products with the universal property (`setoid_prod_beta1`/`_beta2`, `setoid_prod_unique`); equalizers (`eq_equalizes`, `eq_univ`, `eq_unique`). Mathematically, terminal ${}+{}$ binary products ${}+{}$ equalizers form the standard basis of *all* finite limits; these basic components and their universal properties are machine-checked.
[^3]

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

**Summary.**  $\SetoidCat$ carries finite (co)limits ${}+{}$ cartesian closedness ${}+{}$ a predicate classifier—a **constructive predicate (elementary) topos layer**, entirely 0-axiom (by the local build; after the `push`, a final `Print Assumptions` check). This is the concrete “structure of structures” promised in 14.1.

### The Honest Boundary: A Predicate Topos, Not a Full One

*From the volume — [chapter 14.6, this section](<math/Volume/14 Category of Systems/06 Processes as Universal Constructions Setoid as Topos.md#the-honest-boundary-a-predicate-topos-not-a-full-one>).*

The classifier classifies *respecting predicates* (constructive subsetoids), *not* arbitrary monomorphisms: the latter would need an image factorization, which we do not build. Therefore it is honest to speak of a **predicate** topos layer rather than of a full elementary topos. This is the exact domain of the construction, not its defect: the predicate classifier is exactly what the constructive setoid setting gives.

**P4 in both readings.**  The topos constructions are P4 to the same extent as the process ones. The product is *finitely actual* (a pair is a finite bearer); the exponential $B^A$ is a *role-level* internal hom (a setoid with pointwise equality), *not* a cardinal operation on completed sets (cf. Part X); $\Omega=(Prop,\leftrightarrow)$ (at the level of the setoid layer) is an object of values with logical equivalence, *not* “the set of all subsets.” The universal property is everywhere a *rule* of unique factorization, not a completed object over all cones. Both readings are one P4 movement: *the potential instead of the actual*.

**Formalization of the subtopic:** [[math/db/src/category/SetoidClassifier.v.md|SetoidClassifier.v]] · [[math/db/src/category/SetoidCoproducts.v.md|SetoidCoproducts.v]] · [[math/db/src/category/SetoidEqualizers.v.md|SetoidEqualizers.v]] · [[math/db/src/category/SetoidExponential.v.md|SetoidExponential.v]] · [[math/db/src/category/SetoidProducts.v.md|SetoidProducts.v]]

## Formalization of the Topic

9 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/limits-topoi|formalization database]].

[[math/db/src/category/SetoidClassifier.v.md|SetoidClassifier.v]] · [[math/db/src/category/SetoidCoproducts.v.md|SetoidCoproducts.v]] · [[math/db/src/category/SetoidEqualizers.v.md|SetoidEqualizers.v]] · [[math/db/src/category/SetoidExponential.v.md|SetoidExponential.v]] · [[math/db/src/category/SetoidProducts.v.md|SetoidProducts.v]] · [[math/db/src/process/ProcessArithmetic.v.md|ProcessArithmetic.v]] · [[math/db/src/process/ProcessCategory.v.md|ProcessCategory.v]] · [[math/db/src/process/ProcessLimitColimit.v.md|ProcessLimitColimit.v]] · [[math/db/src/process/ProcessUniversalAdjunction.v.md|ProcessUniversalAdjunction.v]]

<script src="/math/db/assets/math-cards.js?v=4c7eb58b5b" data-mc-boot></script>

---

[^1]: `src/process/ProcessLimitColimit.v` (0 Admitted; in `origin/main`). The file header states `AXIOMS: none`; but the module depends on the process stack, where `ProcessArithmetic` imports `Classical`, so we *conservatively* assign the process side to the `classic` tier (the exact status is by `Print Assumptions`). Key names: `process_product`, `product_universal`, `equalizer_process`, `equalizer_converges`, `equalizer_zero_means_equiv`, `process_coproduct`, `coproduct_inj1`/`_inj2`, `directed_colimit`, and others.
[^2]: `src/process/ProcessCategory.v` (20 Qed, 0 Admitted; inherits `classic`—“inherited from ProcessNoetherian”—and imports `Classical`; in `origin/main`). Next to it is `src/process/ProcessUniversalAdjunction.v` (24 Qed; the process layer; in `origin/main`): the universal adjunction on the process side.
[^3]: `src/category/SetoidProducts.v` (4 Qed) and `SetoidEqualizers.v` (3 Qed); 0 Admitted, 0 axioms; **local layer** `src/category/` (`90ebd74`, awaiting `push`): `unit_setoid`/`setoid_terminal`, `prod_setoid`/`setoid_fst`/`_snd`/`_pair`, `setoid_prod_beta1`/`_beta2`/`_unique`; `eq_setoid`/`eq_incl`/`eq_mediator`, `eq_equalizes`/`eq_univ`/`eq_unique`.
[^4]: `src/category/SetoidCoproducts.v` (4 Qed, 0 Admitted, 0 axioms; the local layer): `empty_setoid`/`setoid_initial`, `sum_setoid`/`inl_mor`/`inr_mor`/`sum_copair`, `coprod_beta1`/`_beta2`/`_unique`.
[^5]: `src/category/SetoidExponential.v` (2 Qed, 0 Admitted, 0 axioms; the local layer): `exp_setoid`, `setoid_eval`, `curry_app`, `setoid_curry`, `exp_beta`, `exp_unique`.
[^6]: `src/category/SetoidClassifier.v` (4 Qed, 0 Admitted, 0 axioms; the local layer): `omega_setoid` $=(Prop,\leftrightarrow)$, `setoid_true`, `char`, `char_self`, `sub_setoid`, `subobject_commute`/`_univ`/`_unique`.
