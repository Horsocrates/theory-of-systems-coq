---
title: "Chapter 7. Synthesis: A Map of Mathematics beyond the Boundary"
lang: en
translationOf: "math/Том Математика/19 Нестандартный анализ над процессами/07 Синтез карта математики за границей.md"
sourceBlob: 3ebc36501e2482d6cbdb65e5dfdfb2f6e0f0b585
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

Chapters 1–6 went through the mathematics “beyond the boundary” piece by piece: the infinitesimal as a process, the calculus as one shadow operation, the ring-not-a-field, the ultrafilter as a role-limit engine, the boundary as invertibility with the single seed $\mathrm{negb}$, the registry of the illusory. It remains to bring everything into *one map* and to state the thesis of the part as a whole.

*The flagship of the part: the **calculational content** of this block is processual: the Element core plus *removable* role-limit scaffolding; the boundary runs at exactly one point—**the extension of the Fréchet filter to a free ultrafilter**; and the ZFC phantoms (in the ontology of ToS) stand *to the side* of Element mathematics, not *above* it. The machine heart of the map is the single root: one undecided distinction $\operatorname{undecided} S$ generates all three algebraic forms of the role-limit gap.*

And an honest frame at once (it is also the content of § “What We Do Not Claim: The Horizon”): we do **not** claim that ToS “does all of nonstandard analysis.” We claim exactly three things—the Element core is formalized, the role-limit is honestly marked (and conservativity is cited), the illusory is named.

## The Single Root: One Distinction—Three Forms

The whole role-limit side of the part grows from one place. The *undecided distinction* $\operatorname{undecided} S$ is given by a subset $S\subseteqℕ$ for which both $S$ and its complement hold *infinitely often*: the Fréchet filter (the cofinite one) does not decide “which of them is large.” This is a **positive** property (both occur arbitrarily far out—but not “cofinitely”), not a double negation.

This one property gives, by machine, **three** forms of one gap[^1]:

- **($\times$) zero divisor:** $\ind S\cdot\ind\neg S\sim 0$ (pointwise zero), but neither factor is $\sim 0$—both take the value $1$ infinitely often;
- **($+$) oscillator without a shadow:** $\osc S$ (values $\pm1$) has no shadow—the limit does not exist[^4];
- **(ring) non-invertibility:** $\ind S$ has no inverse—it would vanish on the cofinal complement.

The canonical $\mathrm{undecided}$ set is the evens, $\mathrm{evens}$. This is the structural reason why the germ ring of processes is *a ring, not a field* (Chapter 3): the gap is not an algebraic defect but *one* root in three garbs.

*Honestly about the status. Constructivity here is no accident: all three forms are derived **without** the axiom L3 (excluded middle) precisely because $\mathrm{undecided}$ is given positively (both arbitrarily far out: $S$ and $\neg S$ are cofinal, not cofinite), and not as $\neg(\text{cofinite})$—the latter would require the elimination of a double negation. The genuine content is the **unification** (one root $\to$ three forms) by machine, not a new theorem of nonstandard analysis.*

The same root is also visible algebro-logically (Chapter 5): the anti-fixed point $\negbb b\neq b$—Lawvere’s seed—generates the zero divisor, the prime resolution of the ultrafilter measure, uncountability ($ℕ\to 2^ℕ$), and Russell; and on the ToS core this is the shadow of P1 (no self-membership). One seed—many refractions.

## The Map by Layers

Now the whole part is in one table. The rows are the layers of nonstandard analysis; the columns are the three statuses of the verdict.

| **Layer** | **Element** (process, $0$ ax) | **role-limit** (formwork) | **Illusory** (phantom) |
|---|---|---|---|
| $\infty$-small | the germ ring $ℚ^{ℕ}/$ Fréchet, $\delta=1/(n+1)$, the derivative | the field $^{*}ℝ$ (ultrafilter) | — |
| transfer | Fréchet: “from some stage on” passes through “and” | “or” and “not”: the Łoś transfer by an ultrafilter | — |
| measure, integral | the sum of thin shares $=$ the Riemann integral; the integral of every polynomial | standardization | the non-measurable (Vitali) |
| filters | cofinite (Fréchet); principal ultrafilters | the free ultrafilter-ROLE | ultrafilter-object without a witness; $\betaℕ\setminusℕ$ |
| pathology | the doubling of a single orbit on the sphere | — | Hamel, Banach–Tarski for the ball, a well-ordering of $ℝ$ |

The map reads as one sentence: the left and middle columns are one and the same process mathematics (Element plus *removable* formwork), the right one holds artifacts of the chosen set theory.

And the boundary between the left and the middle runs at *one* point—the extension of the cofinite filter to a free ultrafilter. Two different questions stand here. To ask about every $S$ whether it is cofinite, finite, or undecided costs $\mathrm{LPO}_\omega$. To assign a side to every undecided set, coherently for *all* at once, is no longer an answer to a question but a fragment of choice; from below it costs $\mathrm{WLPO}$[^5]. In the foundation of the project this place is marked by the ladder of principles of omniscience $\mathrm{LLPO}\sqsubset\mathrm{WLPO}\sqsubset\mathrm{LPO}$[^2], and in the registry of set-theoretic assumptions the power set is assigned to the role-limit side[^3] (choice is recorded there as replaced by the law L5; Chapter X.6). This is the same finitization boundary as in the whole volume; its general thesis is the subject of Part XX.

## What We Do Not Claim: The Horizon

The map would be dishonest without an explicit boundary of scope. ToS does **not** reformalize all of nonstandard analysis.

**Claimed (and backed by machine).** (a) The Element core is built: the germ ring over processes, $\delta$, the shadow $\mathrm{st}$, the derivative and the integral of every polynomial—0 axioms (Chapters 1–3). (b) The role-limit is honestly marked (the free ultrafilter, Chapter 4). It is proved that where the shadow is given by the process itself, it changes nothing, and that the transfer of quantifier-free formulas by it holds. *Conservativity*—the general form of removability—is *cited* (Nelson over ZFC; Hrbacek and Katz over ZF, without choice), not reproved. (c) The illusory is named, with one anchor theorem (Banach–Tarski, Chapter 6).

**The horizon (mathematically, not as unfinished work).** Three topics named here before have been begun (Chapter 4). The Łoś transfer for formulas with quantifiers is proved in linear arithmetic, and for a language with multiplication under the premise of a deciding function. Saturation is proved for countable families of germs. From Loeb’s construction the finitely additive part is taken—the shadow of the counting measure. Outside this part there remain saturation for uncountable families, the countably additive Loeb measure, and choice-requiring functional analysis (Hahn–Banach, Tychonoff, Baire). This is an honest horizon: their Element cores (separable, countable, sequential cases) are real and processual, but are not built here; the first theorems about them are in Chapter 20.6.

*And about the unification—honestly. The single root (§ “The Single Root: One Distinction—Three Forms”), the invertibility of the decided, and $\mathrm{negb}=$ the shadow of P1 (Chapter 5) are a **synthesis**: the components are classical (Lawvere, Cantor, Russell, Stone’s two-valued measure, $\det\pm1$). What is genuine is their reduction to one root, by machine, not new theorems.*

## E/R/R Analysis: The Part as One System

Let us analyze *the whole part* by E/R/R in the generating order Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** The holding rule of the part is the three-valued verdict {Element / role-limit / illusory}, bound together by the single root: $\operatorname{undecided} S$ generates the zero divisor, the oscillator, and non-invertibility, and its *resolution* for all $S$ at once is a free ultrafilter (a role-limit). The recurring rule is the invertibility of the germ ring: the indicator of a decided set is zero or invertible.

**Roles (L4).** Infinitesimal / finite / infinitely large are the roles of the dynamic boundary; the shadow is a role-limit; divisor / oscillator / unit are three roles of one gap; the verdict-status is the role of every construction “beyond the boundary”; needs-AC, the witness, and removability are role-diagnostics.

**Elements (L1 + P4).** The bearers are processes $ℕ\toℚ$, actual at every finite stage. $\delta=1/(n+1)$ *is* (a process, actualizable); a concrete nonprincipal ultrafilter as an object *is not*—exactly what P4 does not actualize.

**Well-formedness check.** The rule is the verdict and the single root; the roles are the statuses, the forms of the gap, the diagnostics; the elements are processes $ℕ\toℚ$ and the cofinite Fréchet rules (the ultrafilter measure is a role-limit, not an Element); there are no overlaps. The whole part as a system: the constructions “beyond the boundary” (Elements) receive a status (Roles) by the rule-verdict (Rules), and the only role-limit point is the resolution of the undecided distinction.

**What the analysis of the whole part has yielded.** It has separated the real (the Element core, expressible by processes) from removable scaffolding (role-limit, conservativity) and from phantoms (the illusory, honestly named)—and has reduced the role-limit side to *one* root. Nonstandard analysis has turned out to be not a separate universe of “ideal” numbers but process mathematics in role-limit garb.

With this the part on nonstandard analysis is complete. Its thesis in one line: the calculational content of this block is processual, the boundary runs where the Fréchet filter is extended to a free ultrafilter, and the ZFC phantoms (in the ontology of ToS, where “illusory” is a technical term—no Element referent, not a denial of existence in ZFC) stand to the side of Element mathematics—they are formal objects of the chosen set theory, but not senior to the process content. Bringing the *whole* process program into a single summary is a separate task.

---

[^1]: `nonstandard_synthesis` (in `NonstandardOverProcessesSynthesis.v`, 11 `Qed`): from $\operatorname{undecided} S$ follow `undecided_zero_divisor`, `undecided_no_shadow`, `undecided_non_unit`; the canonical case is `undecided_evens`. Machine-checked, 0 axioms.
[^2]: The ladder is `RoleLimitLadder.v` (14 `Qed`): `lpo_wlpo`, `wlpo_llpo`, `lpo_omega_lpo`, and the countable hierarchy of quantifier depth `QuantifierDepthLadder.v` (25 `Qed`). Four modules of December 2026: on the place of a free measure on the ladder and on countable saturation (`src/nonstandard/FreeUltrafilterLadderAndSaturation.v`, 53 `Qed`), on the Łoś transfer with quantifiers (`src/nonstandard/QuantifiedLosAndLinearElimination.v`, 55 `Qed`), on the calculus of a single shadow and on the exponential and logarithmic series (`src/nonstandard/InfinitesimalCalculusAndTranscendentals.v`, 70 `Qed`), on the shadow of the counting measure, shifts on $ℤ$, and the arguments of Vitali and Hamel (`src/nonstandard/LoebMeasureVitaliAndAmenability.v`, 66 `Qed`). Machine-checked, 0 axioms.
[^3]: `zfc_axiom_ledger` (in `ZFCAxiomLedger.v`, 9 `Qed`): in the table of the registry the value role-limit stands at the power set and only at it (`only_powerset_is_role_limit`); choice is recorded as replaced by the law L5. The registry is a table written by hand: what is checked is the reading of its cells, 0 axioms.
[^4]: `the_oscillator_has_no_shadow` (in `GermDichotomy.v`, 22 `Qed`). Machine-checked, 0 axioms.
[^5]: `three_answers_are_LPO_omega` (in `GermDichotomy.v`, 22 `Qed`); `a_free_measure_gives_WLPO` (in `UltrafilterMeasure.v`, 25 `Qed`) is a lower bound; with Markov’s principle `MP` every rung of the ladder follows from a free measure (`free_measure_and_markov_give_every_rung` in `src/nonstandard/FreeUltrafilterLadderAndSaturation.v`, 53 `Qed`)—also a lower bound. Machine-checked, 0 axioms.

---

Part: [[19 Nonstandard Analysis over Processes|Part XIX. Nonstandard Analysis over Processes]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/19 Nonstandard Analysis over Processes/06 Illusory Constructions of Zfc|Chapter 6. Illusory Constructions of ZFC]] · [[math/Volume/20 Final Synthesis/01 Finitization Boundary|Chapter 1. The Finitization Boundary—Part XX]] →
