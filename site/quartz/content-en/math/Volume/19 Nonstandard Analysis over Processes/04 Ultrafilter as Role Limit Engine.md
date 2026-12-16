---
title: "Chapter 4. The Ultrafilter as a Role-Limit Engine"
lang: en
translationOf: "math/Том Математика/19 Нестандартный анализ над процессами/04 Ультрафильтр как role-limit-движок.md"
sourceBlob: fb0743a87ff5cbf7db1085848e07674cf3d8dad6
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

Chapter 3 showed that the ring of germs is not a field, and that the cause is one undecided distinction, “which set is large.” To obtain a field (and with it a total order and the full Łoś transfer), this question must be *closed*. It is closed by the ultrafilter.

*The flagship: a free ultrafilter is the rule “what is large,” pushed through to omniscience. It is needed for the field, the order, and transfer; the whole calculus of Chapter 2 lived on the ring of germs without it. Such an ultrafilter is **not** an Element: it cannot be presented (its existence is a fragment of the Axiom of Choice), and where the shadow is given by the process itself, it gives that same shadow, and therefore its scaffolding is **removable**. It is a role-limit engine: a real organizing role, nonconstructive packaging.*

Three steps: the ultrafilter as a 2-valued measure (what it is); the no-go and noncanonicity (why it is a role-limit); and what exactly it adds to the ring, and what it does not change.

## The Ultrafilter Is a 2-Valued Measure

Filter, measure, and algebra are one object in three guises. In the Stone reading an ultrafilter on $ℕ$ is equivalent to a *2-valued Boolean measure* on $\mathcal P(ℕ)$, finitely additive on disjoint unions: to each set $0$ or $1$, $ℕ$ itself receives $1$. This equivalence is proved[^1]. Additivity is necessary in it: “the complement is respected ($m \neg S=\neg m S$), and the measure is monotone” is less than an ultrafilter. Voting by three stages (“large is what two of the three vote for”) satisfies both conditions, yet for it the intersection of two large sets can fail to be large[^7].

Ultrafilters come in two kinds. A *principal* one looks at a single stage $k$: large is what that stage belongs to. It is given—it is a single finite look—and by it the processes become the rational numbers themselves. A *free* one counts every finite set as small[^8]; from here on we speak of it. The constructive core is the *Fréchet premeasure*, and it is *partial*: it gives $1$ to a cofinite set and $0$ to a finite one, but does not totalize all subsets. A set like $E$ it leaves *open* (neither $1$ nor $0$), not because membership in it is undecidable (parity is computable!), but because $E$ is *neither finite nor cofinite*[^2].

A 2-valued uf-measure, by contrast, *totalizes* the open: it is *prime*—for every $S$ exactly one of $S,\neg S$ receives measure $1$ (for a free ultrafilter extending Fréchet, all finite sets are small)[^3]. Thus the filter (undecidedness), the measure (the ultrafilter), and the algebra (the zero divisor of Chapter 3) speak of the same thing—the choice of a side for an undecided set.

*Honestly: the tempting bridge “undecided $=$ non-measurable” is **false**—the set of evens has density $1/2$; it is perfectly measurable by a real-valued measure. Nor does the role-limit lie in being two-valued: a principal measure is two-valued and given. It lies in the conjunction of two demands—**two-valued and free**: to assign a side to every set while reading no finite beginning of it.*

## No-Go and Noncanonicity: Why a Role-Limit

Why is the ultrafilter a role-limit rather than an Element truth? Two machine facts. *No-go*: the Fréchet ring of germs is not a field—the indicator $E$ is nonzero but non-invertible (Chapter 3)[^4]. *Localization and noncanonicity*: the obstacle is visible already on a single undecided set—Evens. Declare “Evens is large” (the quotient by equality on the evens)—and $E$ *becomes a unit* (its own inverse). Declare “Odds is large”—and the same $E$ *becomes zero*. One element, two opposite fates from a free decision[^5]—there is **no** canonical value; the choice lies on the role-limit side.

The price of a free ultrafilter is measured from below. To a given thread assign the set of stages by which it has already fired: if the thread fires, this set is cofinite; if not, it is empty. A free ultrafilter, asked about it, decides whether the thread is always silent: this is $\mathrm{WLPO}$, and together with Markov’s principle, $\mathrm{LPO}$. And noncanonicity is a theorem here: from every free ultrafilter, swapping neighboring stages yields another, with the opposite answer about the evens[^9].

An important caveat about the boundary. The existence of a free ultrafilter on $ℕ$ is *not* a constructive object: it follows from fragments of the Axiom of Choice (the Boolean prime ideal theorem / the ultrafilter lemma) and in general is not provable in ZF. We do not “refute” it and do not break the field axioms, and nothing “allows” “division by zero.” The ultrafilter only gives a *license* to declare an infinite set of zero coordinates negligible—after which there is no longer anything zero to divide by. We present exactly the obstacle that it exists to patch, and we prove that the patching is noncanonical.

## What the Ultrafilter Adds, and What It Does Not Change

What it adds is this. By it every process is equal to zero or invertible, any two processes are comparable, and every quantifier-free formula of an ordered field holds of processes exactly when the set of stages at which it holds is large (Łoś’s theorem in its quantifier-free part)[^10]. The Fréchet filter does half of this: “from some stage on” passes through “and,” but stops at “or.” At every stage $E$ equals $0$ or $1$, yet from no stage on does it equal $0$, nor from any stage on does it equal $1$[^11]. The ultrafilter is needed where “or” and “not” stand in the formula. And it gives a shadow to every bounded process: the measure itself guides the bisection of the segment[^12].

And here is what it does not change. The whole calculus of Chapter 2—the derivative, the integral, the shadow—lived on the *ring* of germs, without an ultrafilter; there was no need to decide “what is large” there. And this is a theorem: if a process has a shadow, every free ultrafilter gives that same shadow. It contributes something of its own only where there is no shadow: to the oscillator one free ultrafilter gives $+1$, another $-1$[^13].

In general form, removability is a meta-theorem about *conservativity*, and it must be taken precisely. Nelson’s theorem speaks of a theory over ZFC; the Axiom of Choice stands in ZFC itself, so this theorem says nothing about removing choice. Another one speaks of that: Hrbacek and Katz built a theory with infinitesimals that is conservative over ZF—without the Axiom of Choice and without free ultrafilters[^6]. ToS makes this removal the default: we work on processes and germs, and the ultrafilter is (removable) formwork.

*A free ultrafilter is a role-limit engine: it coherently chooses a side for all subsets at once (this is a fragment of the Axiom of Choice); it gives the field and transfer—but as an **organizing role**, not a presentable object, and it changes nothing where the shadow is given by the process itself.*

## E/R/R Analysis: The Ultrafilter as a System

Let us analyze by E/R/R in the generating order Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** The holding rule is the selection of “large” sets, carried to the maximum: the ultrafilter decides every subset (it is prime and respects complements). The ToS core is the cofinite Fréchet filter (given constructively); the maximization to a free ultrafilter is a role-limit (a fragment of choice; from below it costs $\mathrm{WLPO}$).

**Roles (L4).** The Fréchet premeasure has the role of the decidable core; the ultrafilter, the role of the total decider ($=$ a 2-valued measure, Stone); the undecided, the role of the open; the zero divisor is the trace of an unclosed choice.

**Elements (L1 + P4).** The bearers are sets $ℕ\to\mathrm{bool}$ and the cofinite filter (the Element core, given constructively), and the principal ultrafilters. A free ultrafilter is *not* an element: it cannot be presented; its existence is a fragment of the Axiom of Choice.

**Well-formedness check.** The rule is the selection of the “large”; the roles are the premeasure, the ultrafilter, the open; the elements are bool-sets and the cofinite filter; there are no overlaps. The ultrafilter as a system: values on sets (the Element aspect), totalization of size (a Role), but *on the undecided the value is free*—an external choice, a role-limit.

**What the analysis yields.** The ultrafilter is one thing: a filter, a 2-valued measure, a license for the field. Its constructive core (Fréchet) is of the Element kind; its maximization is a role-limit, and where the shadow is given by the process itself, it adds nothing. A considerable part of the calculational content we need here already lives on the ring of processes; the field and full transfer require the ultrafilter, but for the standard results used, this formwork is removable.

The ring, the field, and the ultrafilter have converged on one question—invertibility. The next chapter asks what invertibility says about the finitization boundary, and shows that the zero divisor, the ultrafilter measure, and uncountability rest on a single seed $\mathrm{negb}$—the shadow of P1.

---

[^1]: `ultrafilter_iff_two_valued_measure` (in `UltrafilterMeasure`): a filter that decides every set and a two-valued finitely additive measure are the same rules. Machine-checked, 0 axioms.
[^2]: `undecided_premeasure_undetermined`: `undecided` $S$ implies ${\sim}$`cofinite` $S$ and ${\sim}$`finite` $S$; the anchor `evens_premeasure_undetermined`. Machine-checked, 0 axioms.
[^3]: `uf_measure_prime` / `uf_measure_resolves_undecided`; the summary theorem `seed_measure_bridge`. Machine-checked, 10 Qed, 0 axioms.
[^4]: `germ_ring_not_field` (in `UltrafilterRoleLimit`). Machine-checked, 0 axioms.
[^5]: `ultrafilter_decision_required`: $E$ is invertible mod Evens and zero mod Odds; the summary theorem `ultrafilter_role_limit_summary`. Machine-checked, 0 axioms.
[^6]: Both meta-theorems are *cited* here, not reproved: E. Nelson, 1977 (over ZFC); K. Hrbacek, M. Katz, “Infinitesimal analysis without the Axiom of Choice,” Annals of Pure and Applied Logic 172, 2021 (over ZF). The existence of a free ultrafilter is a fragment of the Axiom of Choice and is not asserted.
[^7]: `majority_respects_complement_and_is_not_an_ultrafilter` (in `UltrafilterMeasure`). The definition `is_uf_measure` (in `SeedMeasureBridge`) requires only the whole, the complement, and monotonicity; primeness is already derived from them. Machine-checked, 0 axioms.
[^8]: `every_look_is_an_ultrafilter`, `two_valued_measures_are_given` (in `UltrafilterMeasure`); `a_look_gives_the_rationals` (in `GermFieldByMeasure`). Machine-checked, 0 axioms.
[^9]: `a_free_measure_gives_WLPO`, `a_free_measure_and_markov_give_LPO`, `a_free_measure_reads_no_beginning`, `another_free_measure_disagrees` (in `UltrafilterMeasure`). This is a lower bound: the exact price on the ladder is not established. Machine-checked, 0 axioms; the free ultrafilter stands as a premise throughout.
[^10]: `with_a_measure_the_germs_are_a_field`, `with_a_measure_the_order_is_total`, `truth_is_read_stage_by_stage`, `transfer_without_quantifiers` (in `GermFieldByMeasure`). Machine-checked, 0 axioms.
[^11]: `eventually_passes_and` and `eventually_stops_at_or` (in `GermFieldByMeasure`). Machine-checked, 0 axioms.
[^12]: `a_bounded_process_gets_a_shadow` (in `GermFieldByMeasure`): the shadow is a Cauchy process. Machine-checked, 0 axioms.
[^13]: `the_shadow_does_not_depend_on_the_measure` and `the_shadow_of_the_oscillator_is_the_measure_s_own` (in `GermFieldByMeasure`). Machine-checked, 0 axioms.

---

Part: [[19 Nonstandard Analysis over Processes|Part XIX. Nonstandard Analysis over Processes]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/19 Nonstandard Analysis over Processes/03 A Ring Not a Field One Gap Three Forms|Chapter 3. A Ring, Not a Field: One Gap, Three Forms]] · [[math/Volume/19 Nonstandard Analysis over Processes/05 The Boundary Is Invertibility One Seed Negb|Chapter 5. The Boundary and Invertibility; One Seed negb]] →
