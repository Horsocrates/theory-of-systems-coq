---
title: "Chapter 2. Lebesgue Measure on the Process Continuum"
lang: en
translationOf: "math/Том Математика/06 Меры и интегрирование/02 Мера Лебега на процессном континууме.md"
sourceBlob: 82e3bf77f12a75750ca752a2875ad4eb0681e6c1
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

### From the Rule to the Continuum

Chapter 6.1 introduced measure as a *rule of assignment*: $\mu(A)=I(\chi_A)$, the integral of the indicator. On intervals this rule gives the exact measure $\mu([c,d])=d-c$ without any passage to the limit; nonnegativity, finite additivity, and monotonicity are its consequences, and countable additivity is the convergence of the process of partial sums. The present chapter extends this rule to the *process continuum* itself—to unions of intervals and to sets given by processes—and brings two reference sets to measure zero: the rational points of an interval and the Cantor set. At the end we analyze the most sensitive question of Part VI: *what is lost without the Axiom of Choice and why this is not a loss.*

### What the Chapter Proves and What It Leaves as a Program

Let us hold to the three levels of rigor introduced in [[math/Volume/06 Measure and Integration/01 Measure as a Process of Assignment#Where the Chapter Stands|§ “Where the Chapter Stands”]] of Chapter VI.1. *Proved without axioms*: the measure of an interval and its invariance under translation and scaling; measure zero for the rational points of an interval and for the Cantor set, as the convergence of a covering process to zero; and also an exact constructive-reverse calibration of the positivity of the measure of the interval $[c,d]$ itself ($c<d$)—the dichotomy “measure zero, or every countable cover has a bound $\ge d-c$” and the equivalence of $\neg\,\mathrm{null\_set}$ on the coded continuum with the measure fan principle `Measure_Fan_Neg` and with weak weak König’s lemma `WWKL` (`ProcessMeasureWeakKonig.v`). *Proved at an explicit price* (L3; and for extracting a path in $2^{\mathbb{N}}$, in addition, the deterministic extraction of a unique Boolean witness `UC_bool`, without `L4_witness`): countable additivity as the convergence of partial sums (Chapter 6.1) and the impossibility of covering the whole interval $[c,d]$ ($c<d$) by a process of measure zero (`em_uc_bool_segment_not_null`). *Remains a program or a classical comparison*: outer measure and Carathéodory measurability (in our order they are neither built nor needed), measure on the whole process continuum as a completed object, and the impossibility of the Vitali set (this is not a theorem of the system but a diagnosis of the absence of a bearer).

*The spine of the exposition here deliberately diverges from the textbook: we do not build a $\sigma$-algebra and an outer measure but extend the rule $\mu=I(\chi)$ directly.*

The title of the chapter designates the *direction* of the extension: what is formally proved here is the measure of an interval, null covers, and the process rules of accumulation, not a completed measure on the totality of all subsets of the continuum.

### The E/R/R Framework of the Chapter

We set out the framework in the generating order Rules $\to$ Roles $\to$ Elements; the full analysis is in § “Analysis in the Generating Order.” The chapter extends the system of measure to the process continuum.

**Rules ($\leftrightarrow$ L5).** On top of $\mu=I(\chi)$ (Chapter 6.1): invariance under translation and scaling; the rule “countable $\Rightarrow$ zero”; accumulation for unions. The P4 layer admits no completed totalities—hence the Vitali set has no bearer.

**Roles ($\leftrightarrow$ L4).** “Measure zero” is the role-limit of a covering process; “measurable” is the role of a distinguishable set; “measure on the continuum” is the role-limit of the extension over $[-N,N]$; “the Vitali set” is a role without a bearer.

**Elements ($\leftrightarrow$ L1${}+{}$P4).** Measures of intervals $d-c$, cover lengths $(1/2)^n$, $(2/3)^n$, partial sums; the completed union and the whole line lie outside the elements.

## The Interval and Its Invariance

The point of support is the measure of an interval. It depends *only on the width*, not on the position: a translation of the interval along the continuum does not change the measure, and a dilation changes it proportionally. Both invariances are proved as exact identities over ℚ.[^1]

*The measure of an interval is not a marking of position but the width of a process of distinction: where the interval stands is indifferent to the measure.*

This already has content. Translation invariance is the very property that in classical theory serves as the *defining* one for Lebesgue measure (the unique translation-invariant measure on the line normalized by the unit interval). For us it is not postulated but *computed* from the fact that the integral of the indicator depends only on the width of the step. A degenerate interval—a single point—has measure zero: a rectangle of zero width. From this it is already visible that “measure zero” does not mean “empty”: measure and how populated a set is are different questions, and this fork will become the main one in § “Sets of Measure Zero: The Countable and the Cantor Set.”

## From Intervals to Unions

The next step is unions. For a *finite* collection of disjoint intervals the measure of the union is the sum of the measures; the base case of two adjacent intervals is proved, $\mu([a,b])+\mu([b,c])=\mu([a,c])$, and the general finite case is a natural repetition of this scheme.[^2]

For a *countable* collection the result of Chapter 6.1 works: the partial sums of measures $S_n=\sum_{k<n}\mu(A_k)$ increase monotonically when the terms are nonnegative, are bounded when the total mass is finite, and therefore form a convergent (Cauchy) process.[^3] The measure of a countable union is, in our reading, the *role-limit* of this process; the completed union $\bigsqcup_k A_k$ as a ready object is not built—it would remain an actual infinity, which P4 does not admit. The substantive part, the convergence of the accumulation of measure, is proved; it does not need the completed object.

## What Outer Measure Would Be—and Why It Is Not Here

At this point the textbook builds *outer measure*: it covers a set by countable collections of intervals and takes the infimum of the total lengths over all covers; then Carathéodory measurability selects the “good” sets by a condition on the splitting of any test set. This is a powerful apparatus—and in our order it is *not needed*.

The reason is simple: measurability for us is already defined differently—as distinguishability, that is, the approximability of the indicator by step functions—and measure as the integral of this indicator. Outer measure and Carathéodory are an alternative route to the same concept, not its foundation. Therefore in ToS they can be introduced as a *classical comparison*, but the spine of the exposition goes past them: *$\sigma$-algebras are not built, and the infimum over all covers is not taken as a completed object.* Here lies the relief that comes from renouncing the Axiom of Choice: a good half of the “fear without AC” concerned precisely the completed $\sigma$-algebra and the nonconstructive infimum, which simply do not arise here.[^4]

## Sets of Measure Zero: The Countable and the Cantor Set

Here the rule-measure shows its strength. A set has *measure zero* if it can be covered by intervals of arbitrarily small total length—more precisely, if the total length of the cover is a process converging to zero. In ToS this is the definition: not “the infimum equals zero” (a completed operation) but *the presence of a covering process converging to $0$* (in the formalization this is the definition `null_set`, the file `ProcessNullCovers.v`).

### The Rational Points of an Interval

The rational points of an interval, the set $ℚ\cap[c,d]$, are countable: they can be enumerated (Chapter 3.3, an explicit traversal). Then the $k$-th point is covered by an interval of geometrically decreasing length, and at stage $n$ the total length of the cover behaves like
$(1/2)^n$—a process converging to zero. Hence $ℚ\cap[c,d]$ has measure zero.[^5]

*A countable dense set can have measure zero: “densely arranged” and “large in measure” are different questions about the process.*

### The Cantor Set

This gap is seen even more sharply in the Cantor set. It is built by trisection: from an interval the middle third is removed, from each remainder again the middle third, and so on; at stage $n$ there remain $2^n$ intervals of length $3^{-n}$, of total length $(2/3)^n$. This total length is a covering process converging to zero, so the Cantor set has measure zero.[^6] But the Cantor set, unlike the rational points, is *classically uncountable*: it has the cardinality of the continuum. In the process line its *measure zero* is proved, and so is its uncountability in the sense of Chapter 4.4: every code of digits $0$ and $2$ names a point of the set (`cantor_point_in_cantor`), different codes name different points (`cantor_points_distinct`), and no sequence of codes names them all—the diagonal code gives a point of the set different from each one listed (`cantor_points_not_enumerable`, the file `ProcessNullCovers.v`). The cardinality of the continuum remains a classical reading: the theorem does not concern sequences of arbitrary processes not given by codes.

**Uncountable—yet of measure zero.** This is not a paradox but a separation of two questions: *counting* asks how many distinguishable processes fit into a set, and *measure* asks what total width they occupy. The Cantor set is uncountable by the first question and null by the second—and both are proved (`cantor_not_enumerable_and_null`). To mix them up is a category mistake, of the same nature as the other diagnoses of the volume.

The three sets build up the full picture: the rational points (countable, measure zero), the Cantor set (uncountable, measure zero), the whole interval (uncountable, measure $d-c$, and *not* of measure zero in the sense of countable covers). The third vertex of this triad—why the whole interval $[c,d]$ with $c<d$ cannot, like $ℚ\cap[c,d]$ and the Cantor set, be covered by a countable covering process with total length tending to zero (`~ null_set`)—is calibrated at **0 axioms** by the methods of constructive reverse mathematics in `ProcessMeasureWeakKonig.v`: the self-similar compression of covers gives a rigid dichotomy of outer measure, $0$ or $\ge d-c$ (`segment_not_null_iff_non_singular_cover`); an exact law of conservation of dyadic mass on trees $2^{<\mathbb{N}}$ shows that the Kleene–Kučera singular trees of recursive analysis would indeed make the coded interval null (`singular_tree_yields_null_coded_segment`); whence, at $0$ axioms, the two-sided equivalence $\mathrm{Measure\_Fan\_Neg}\leftrightarrow \forall c<d,\,\neg\,\mathrm{null\_set}(\mathrm{coded\_segment}\;c\;d)$ is derived (and over L3, a type-theoretic analogue of the Yu–Simpson theorem: the equivalence with weak weak König’s lemma `WWKL`), while classically the positivity of the measure, $\neg\,\mathrm{null\_set}(\mathrm{segment\_points}\;c\;d)$, is proved altogether **without arbitrary choice** (`0` `L4_witness`, `0` `DC`)—the order $0<1$ in the binary tree uniquely fixes the leftmost infinite branch (`em_uc_bool_proves_wkl`, `em_uc_bool_segment_not_null`).[^7] *Cardinality and measure are independent*: neither determines the other; both are answers to different questions about the processes that populate the continuum.

## What Is Lost without the Axiom of Choice—and Why It Is Not a Loss

Classical measure theory knows sets to which measure *cannot* be assigned—the Vitali set—and paradoxical decompositions of the ball (Banach–Tarski) that double the volume. Both constructions rest on one and the same thing: on the *completed* collection of all subsets of the continuum and on the *external choice* of a representative from each equivalence class, that is, on the Axiom of Choice over a ready totality.

In our order neither of these exists as an ontological bearer. P4 does not actualize the completed collection of all subsets; the external choice of a representative from an uncountable family of classes is exactly the operation over completed infinity that ToS replaces with a constructive witness (L4: existence $\to$ presentation), and here there is nothing to present. Therefore the initial *conditions* of the constructions of Vitali and Banach–Tarski do not arise in this frame, and the constructions themselves are not objects of the present measure theory.

*This is not a separate metatheorem of impossibility but a diagnosis of the absence of the needed bearer: the paradoxical constructions are not ruled out by a special law—there is simply nothing for them to be assembled from.*

And this is not a loss. Everything substantive—the measure of intervals, invariance, measures zero, the convergence of accumulation, the convergence theorems (Chapter 6.4)—works without the Axiom of Choice. All that disappears is what was a postulate about a completed nonconstructive totality all along: exactly the layer that produced paradoxes, not theorems. Renouncing it does not impoverish measure theory; it purifies it.

## Measure on the Whole Process Continuum

There remains the question of measure on the *whole* continuum, not on a separate interval. Here ToS stays true to itself: “the whole line” is not a completed object, and therefore measure on it is not a function on a ready collection but a process. The measure of a set $A$ on the whole line is naturally read as the process of its measures on growing intervals $[-N,N]$: for each $N$ the quantity is finite and available, and “measure on the whole continuum” is the role-limit of this expanding process.

This remains a *program* in the same sense as the completed countable union: the finite approximations (the measure on $[-N,N]$) are provable, while the completed limit object is not actualized. In substance nothing is lost: any concrete question about measure concerns a bounded region and is decided at a finite stage $N$.

## E/R/R Analysis: Lebesgue Measure as a Rule on the Continuum

### Analysis in the Generating Order

The framework was set at the beginning of the chapter (§ “The E/R/R Framework of the Chapter”); here we unfold it with a table and a check of correctness. Let us analyze the extended system—Lebesgue measure on the process continuum—in terms of E/R/R, continuing the analysis of Chapter 6.1. The reservation about the level is the same as before: the “system of measure on the continuum” is a substantive interpretation of the construction, not an object literally declared in the code. We conduct the analysis in the generating order Rules $\to$ Roles $\to$ Elements.

**Rules ($\leftrightarrow$ L5).** Besides the rule of assignment
$\mu=I(\chi)$ and its preservations (Chapter 6.1), on the continuum the following are added: invariance under translation and scaling (measure depends only on width); the rule “countable $\Rightarrow$ zero” (a set with a covering process converging to zero has measure zero); the rule of accumulation for unions (convergence of partial sums). The universal layer is the laws L1–L5 and P4, which admits no completed totalities; it is this layer, and not a special exclusion, that leaves Vitali and Banach–Tarski without bearers.

**Roles ($\leftrightarrow$ L4).** “Measure zero” is the role-limit of a covering process; “measurable on the continuum” is the role of a distinguishable set; “measure on the whole continuum” is the role-limit of the expanding process over $[-N,N]$. A *nonexistent* role is also essential: “the non-measurable Vitali set” finds no bearer—there is no element that would occupy it.

**Elements ($\leftrightarrow$ L1${}+{}$P4).** The bearers are finite
at every stage: measures of intervals $(d-c)$, cover lengths $(1/2)^n$ and $(2/3)^n$, partial sums, and measures on $[-N,N]$. Completed objects—an infinite union, the whole line, the collection of all subsets—do not belong to the elements.

| **Component** | **What it determines** | **E/R/R** |
|---|---|---|
| invariance; “countable $\Rightarrow$ zero”; accumulation of unions | HOW the rule-measure behaves on the continuum | Rules ($L5$) |
| measure zero; measurable; measure on $[-N,N]$; (the absent role of Vitali) | WHAT FOR the bearers are significant; which bearer is absent | Roles ($L4$) |
| $d-c$; $(1/2)^n$, $(2/3)^n$; partial sums | WHAT exists at each stage (finite, P4) | Elements ($L1$, P4) |

### What the Analysis Yields

The capstone of the chapter is the diagnosis of “what is lost without AC.” Vitali and Banach–Tarski are *roles without a bearer*: the classical theory assigns them a place, but this place requires a bearer—the completed collection of all subsets and an external choice—and under P4 there is no such bearer. Hence their absence is not a gap in the theory: it is a direct structural consequence of the fact that the continuum in ToS is populated by *processes*, not by completed objects. The same diagnosis has guided the whole volume: to take a role (measure zero, measurability, uncountability) for an object is a confusion of categories; to populate the continuum with completed subsets instead of processes is the same confusion at the level of the whole of measure theory.

The positive part is exactly the one that is proved: the measure of an interval and its invariance, measure zero for the countable and the Cantor sets as convergent processes, and the accumulation of measure for unions. This is enough to pass on to functions: the next chapter introduces measurable functions and the Lebesgue integral as a process, relying on the same step foundation, and brings the notion of “almost everywhere” to classes that echo the point-class of Chapter 4.3.

---

[^1]: `measure_translation`: $\mu([a,a+w])=\mu([b,b+w])$ (the measure depends only on the width $w$); `measure_scale`: $\mu([0,k])=k$. Plus `measure_point_zero` (a degenerate interval has measure zero). All in `LebesgueMeasure.v`, 0 axioms. Stretching and shifting an arbitrary interval: `measure_scaling_nonneg`: $\mu([ka,kb])=k\,\mu([a,b])$ for $k\ge 0$, and `measure_shift_general`: $\mu([a+t,b+t])=\mu([a,b])$ (the file `ProcessMeasureIntervals.v`, 0 axioms).
[^2]: `measure_additive` in `LebesgueMeasure.v` (the case of two adjacent intervals); a chain of $n$ adjacent intervals: `measure_finite_additive_chain`. The process analogue is `measure_process_additive_equiv`: the sum of the measure processes of $[c,d]$ and $[d,e]$ names the same point as the measure process of $[c,e]$; at each stage they differ by no more than one step of the grid—the common point $d$ is counted twice (`measure_process_additive_upto_point`). Both theorems are in the file `ProcessMeasureIntervals.v`, 0 axioms.
[^3]: `sigma_additive_converges` (`ProcessSigmaAdditive.v`), price: L3 (that the limit of a monotonically increasing bounded process in `CauchySeq` forms the least upper bound, `mct_inc_upper_bound` / `mct_inc_least`, is proved in `MonotoneConvergence.v`; the constructive connection of premeasures on undecided predicates with finitely additive measures is analyzed in `nonstandard/SeedMeasureBridge.v`, 0 axioms). More in [[math/Volume/06 Measure and Integration/01 Measure as a Process of Assignment#Countable Additivity as Convergence of a Process|§ “Countable Additivity as Convergence of a Process”]] of Chapter VI.1.
[^4]: The infimum over *all* covers is a completed operation over an infinite collection; in the process reading it is replaced by a concrete covering process with an explicit decreasing estimate (see § “Sets of Measure Zero: The Countable and the Cantor Set”), not by taking an exact bound over a ready totality.
[^5]: Proved, 0 axioms (the file `ProcessNullCovers.v`): around the $k$-th point of the enumeration at stage $n$ an interval of length $(1/2)^n\cdot(1/2)^{k+1}$ is taken; every rational point is covered, and every finite sum of the lengths does not exceed $(1/2)^n$—`rationals_covering_process`; this estimate converges to zero—`rationals_cover_to_zero` (`ProcessRationalsNull.v`). Hence `rationals_null` and `segment_rationals_null`; the general rule for a set exhausted by a sequence of rational points is `countable_null`. It is precisely countability (the enumeration from Chapter 3.3) that makes the total budget of the cover summable.
[^6]: Proved, 0 axioms (the file `ProcessNullCovers.v`): stage $n$ consists of exactly $2^n$ intervals of length $3^{-n}$ (`cantor_stage_count`), their total length equals $(2/3)^n$ (`cantor_stage_total`), the stages are nested (`stage_nested`); the set consists of the points lying in all stages (`in_cantor`); the covering process is `cantor_covering_process`, measure zero is `cantor_null`. The estimate $(2/3)^n$ converges to zero—`cantor_measure_zero` (`ProcessCantorMeasure.v`).
[^7]: `process/ProcessMeasureWeakKonig.v` (100 Qed, 0 axioms—all logical principles are passed as explicit premises; `Print Assumptions`: Closed): (1) the subadditivity of arbitrary unordered overlapping finite covers, `finite_cover_length_lower_bound`, and the derivation of $\neg\,\mathrm{null\_set}$ from countable Heine–Borel compactness (`hb_open_implies_segment_not_null`); (2) the self-similar Cantor amplification of a short cover with bound $r<1$ to `null_set` with rate $r^m\to 0$ (`short_cover_amplifies_to_null_01`) and the equivalence $\forall c<d,\,\neg\,\mathrm{null\_set}(\mathrm{segment\_points}\;c\;d)\leftrightarrow \mathrm{NonSingularCoverOn}$ (`segment_not_null_iff_non_singular_cover`); (3) the exact balance of the dyadic mass of minimal dead nodes and surviving vertices, `tree_dead_plus_surviving_eq_1`, the construction of a null cover of the coded interval from any Kleene–Kučera singular tree (`singular_tree_yields_null_coded_segment`, the formal justification of the `NOT claimed` caveat in `ProcessNullCovers.v`), and the constructive equivalence `measure_fan_iff_coded_segment_not_null` together with the chain `WKL -> WWKL -> ~ null_set (segment_points c d)` (`wkl_implies_wwkl`, `wwkl_implies_segment_not_null`, `wkl_implies_segment_not_null`) and a type-theoretic analogue of the Yu–Simpson theorem with the premise L3, `em_wwkl_iff_coded_segment_not_null` / `em_bin_rep_wwkl_iff_segment_not_null`; (4) the proof of `WKL` and of $\neg\,\mathrm{null\_set}(\mathrm{segment\_points}\;c\;d)$ without arbitrary choice—from `L3_statement` and the unique Boolean choice `UC_bool` through the inductive predicate of the leftmost infinite branch, `LeftmostPrefix` (`em_uc_bool_proves_wkl`, `em_uc_bool_segment_not_null`, `dd_implies_uc_bool`, the summary `continuum_measure_triad_and_wkl_synthesis`).

---

Part: [[06 Measure and Integration|Part VI. Measure and Integration]] · Volume: [[math/index|“Mathematics”]]

Concepts: [[Paradox]]

Navigation: ← [[math/Volume/06 Measure and Integration/01 Measure as a Process of Assignment|Chapter 1. Measure as a Process of Assignment]] · [[math/Volume/06 Measure and Integration/03 Measurable Functions and the Lebesgue Integral|Chapter 3. Measurable Functions and the Lebesgue Integral]] →
