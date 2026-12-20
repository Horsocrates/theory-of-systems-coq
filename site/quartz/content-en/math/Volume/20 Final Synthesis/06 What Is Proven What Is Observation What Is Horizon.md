---
title: "Chapter 6. What Is Proved, What Is an Observation, What Is a Horizon"
lang: en
translationOf: "math/Том Математика/20 Заключительный синтез/06 Что доказано, что наблюдение, что горизонт.md"
sourceBlob: 52e5dfa3709a68e1f40e4b1befca31b13e792994
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

The boundary is drawn, the verdict delivered, the map charted. What remains is that without which the synthesis would be not a summary but self-praise—an *honest accounting*: what of all that has been said in the volume is **proved** by machine, what is an **observation** on top of the proved, and what is an open **horizon**, not yet reached.

*The flagship: three registers of honesty. **Proved**—the machine core of the volume ([[Formalization]]): not a single open gap, on two supporting axioms. **Observation**—the syntheses (the boundary, the atlas, the seed, “everything is a process”): backed by instances, but their universality is a matter of interpretation, not a theorem. **Horizon**—the honestly named open edges: the analytic content of zeta, the transfer of formulas with quantifiers for a language with multiplication, Navier–Stokes regularity.*

This chapter hides nothing. The strength of the volume lies precisely in keeping the three registers apart: not passing off an observation as a theorem, and not keeping silent about the horizon.

## Three Registers of Honesty

Every key statement of our final registry stands in exactly one of the three registers, and they must not be mixed.

**Proved** (by machine). The statement is checked by the compiler: the goal is closed, and the axioms used are visible on checking. This is the solid floor—what one can rely on without reservations. If a theorem stands under a premise, the premise is written in the statement itself and is part of what is proved.

**Observation** (synthesis). A form recurring across many machine-checked instances but not derived by one metatheorem. Each instance is solid; the *universality* of the form is a matter of interpretation. The honest word here is “observation over cases,” not “theorem.”

**Horizon** (open). Content that the volume *names* but does not reach by machine: either it requires means beyond the process core, or it has not yet been built. The horizon is not a defect but an honestly marked edge of the map.

## What Is Proved: The Machine Core

The solid floor of the volume is its machine core ([[Formalization]]): *not a single* open gap (0 `Admitted`), and all of it on a surprisingly narrow axiom picture[^1].

**Where the classical layer appears.** An answer about a given process is proved without axioms on both sides of the boundary: both “equal to a finite datum” and “equal to none”; the uncountability of the interval is also proved without axioms—for enumerations with a known rate of convergence (Chapter 10.2). The price enters with the question about all at once: about every number—WLPO; about every closed collection—no less than $\text{LPO}_\omega$[^6]. The Law of Excluded Middle ($L3$) covers these prices at once; on it stand above all the theorems about the structure of the continuum and about a perfect subset. The declaration `L4_witness` (connected with $L4$—Sufficient Reason) turns proved existence into a presentable object.

**Named premises.** Some theorems stand under a premise, and the premise is visible in the statement. The premises are of two kinds. Some are *prices*: WLPO, LPO, Markov’s principle, the Law of Excluded Middle; such theorems say exactly what the question costs. Others are *substantive estimates*; the main one is in the Navier–Stokes problem, where regularity stands *conditionally*—on the bound on the triadic interaction, which is honestly named load-bearing[^2].

## What Is an Observation: The Syntheses of the Volume

Above the solid floor stand the syntheses—and their status must be named exactly. Each is backed by machine instances, but the *universality* of each is an observation, not a derived theorem.

- **The finitization boundary** (Chapter 1). Rotations, roots, orders, and operators ask about one thing: is the process equal to a finite datum[^3]. Each answer is proved; that their question is one is an observation.
- **The reduction atlas** (Chapter 3). Dozens of domain facts are read off one $2\times2$ matrix[^4]. That the matrix answers two independent questions and both are decidable is a theorem; that the atlas is assembled around it is an observation.
- **One seed** (Chapter 19.5). Four exclusions hold exactly when the map of the two answers leaves neither of them in place—this is a theorem[^5]; that the shadow of P1 is seen in the seed is an observation.
- **Everything is a process** (Chapter 5): every object of the volume is relocated onto a process—an organizing ontology, checked in instances, one by observation.

*These four are not theorems about the world but **observations** on top of the proved: forms that are solid by machine in each case and one by interpretation. To call them theorems would be an overstatement; to call them empty would be unjust to the checked instances.*

## What Is a Horizon: The Open Edges

And finally, the honestly named horizons—content that the volume *names* but does not reach by machine.

**The analytic zeta.** The Riemann Hypothesis is read *structurally*—as the symmetry of the reflection of the critical strip; the *analytic* content of the zeros of zeta—the proof of statements about the location of the nontrivial zeros—remains beyond the horizon and is honestly marked as unbuilt.

**The transfer of formulas with quantifiers and Loeb measure.** Nonstandard analysis gave an Element core (germs, the shadow, the derivative, the integral) and an honestly marked role-limit packaging (the ultrafilter); the transfer of formulas *without quantifiers* is proved. Three topics have been begun (Chapter 19.4): the Łoś transfer with quantifiers is proved in linear arithmetic, and for a language with multiplication under the premise of a deciding function; saturation is proved for countable families of germs; from Loeb’s construction the finitely additive part is taken. The horizon is transfer for a language with multiplication without such a premise, saturation for uncountable families, and the countably additive Loeb measure.

**Navier–Stokes regularity.** It stands conditionally—on the load-bearing estimate (§ “What Is Proved: The Machine Core”); removing the condition is an open edge, not a proved result.

**Choice-requiring functional analysis.** In the separable and countable case the theorems of Hahn–Banach, Tychonoff, and Baire do not need full choice, and the first steps on this road have been taken[^6]: Baire’s theorem—for open dense sets given together with a density witness; the Hahn–Banach extension on the space of finite rational vectors—given a rule that at each step chooses a gap point; the compactness of a countable product of finite sets—for coverings given by an inductive bar. The horizon is the same theorems without these conditions, and the nonseparable case.

*The horizon is neither a wall nor a failure. It is the edge of the constructed, named honestly: mathematically, as the uncompleted, not as the hushed-up.*

## E/R/R Analysis and the Final Word

The accounting itself is a *system*; let us analyze it briefly and close the volume.

**Rules (L5).** The holding rule is the sorting by reliability: proved / observation / horizon. It stands above the statements themselves and does not let one register pass for another.

**Roles (L4).** Three roles of every statement: the solid floor, the synthesis-observation, the open edge.
**Elements (L1 + P4).** The bearers are the summary theorems and theorems of the volume themselves, checkable by the compiler; under P4 only the checked is actual, and the horizon is precisely what has not yet been actualized.

**Well-formedness check.** Each statement is in one register; there is no mixing, and the self-assessment of the accounting is honest: this chapter itself stands in the register “observation and horizon,” not passing itself off as a theorem.

And—the final word. The volume has gone from number-as-process to the concluding boundary and carried one principle through twenty parts: P4—there is no completed infinity; only finite stages are actual. Under it a number became a position-role, the continuum a Cauchy process, the manifold charts, the structural layer of the zeros of zeta a fixed point of a reflection, computation finitization, a function observation, the infinitesimal a germ. Not a multitude of ready things but one ontology of process, refracted by domains; one question of the boundary—is the process equal to a finite datum; one line between the constructed and the named. The volume does not claim to have solved more than it has solved: the solid floor is machine-checked, the syntheses are named observations, the horizons horizons. But in this honesty lies its thesis: *mathematics is a process, not a warehouse of completed objects; and what can be constructed is separable from what can only be named*.

---

[^1]: The axiom picture is narrow and auditable. The Element fragments are closed *without axioms* on a mass scale (“Closed under the global context”); the classical layers show their dependence explicitly—above all `classic` (L3, the Law of Excluded Middle: $\forall P,\ P\vee\neg P$) and `L4_witness` (in `src/ToS_Axioms.v`; connected with $L4$—Sufficient Reason, but *not* identical to the whole law). There are no other axioms or abstract parameters in the formalization: more than ninety-nine of every hundred statements are closed without assumptions, and the rest stand on these two. This is not a hidden ZFC base but an explicit list of assumptions.
[^2]: The bound on the coupling of the nonlinear term (Navier–Stokes; the field `B_raw_antisym_bounded` of the record of premises `NSCoupling` in `src/navier_stokes/GalerkinSystem.v`, 31 `Qed`, which is also the lemma `B_coeff_bounded` in `src/navier_stokes/TriadicInteraction.v`, 37 `Qed`): regularity is *conditional* on this estimate. This is not an axiom of the project but an explicitly named premise of the theorems of the section.
[^3]: `finitization_principle` (`src/stdlib/FinitizationPrinciple.v`, 2 `Qed`) and the conjunction of the results of the Final Synthesis `volume_matematika_final_synthesis_0ax` (`src/stdlib/MinkowskiMatrixGatesAndVolumeSynthesis.v`, 53 `Qed`): the summary theorems of the Element arenas and of the prices of questions; “Closed under the global context.” Machine-checked, 0 axioms. The level is synthesis $+$ observation, not a universal theorem.
[^4]: `reduction_atlas_synthesis` (`src/stdlib/ReductionAtlasSynthesis.v`, 9 `Qed`); the two gates at size $2\times2$—`one_matrix_two_gates` (`src/stdlib/TwoGatesOfTheMatrix.v`, 19 `Qed`), and for integer matrices of every size $n\times n$ both questions are decided from finite data—`both_matrix_gates_nxn_element_drawn_0ax` (`src/stdlib/MinkowskiMatrixGatesAndVolumeSynthesis.v`, 53 `Qed`). Machine-checked, 0 axioms. The compression is a structural synthesis, not a metatheorem.
[^5]: `one_seed` (`src/nonstandard/OneSeedFourFaces.v`, 8 `Qed`); the link with P1—`rolelimit_is_p1_shadow` (`src/nonstandard/RoleLimitIsP1Shadow.v`, 6 `Qed`). Machine-checked, 0 axioms. A unification of the classical Lawvere/Cantor/Russell, not new theorems.
[^6]: `what_decides_a_question` (`src/foundation/WhatDecidesAQuestion.v`, 5 `Qed`) and the table of prices of questions `six_tier_question_price_hierarchy_0ax` (`src/foundation/QuestionPriceHierarchyAndCantorBendixson.v`, 47 `Qed`), see Chapter 1; the first theorems on the countable and separable road from the section “What Is a Horizon: The Open Edges”—Baire’s theorem for sets with an explicit density witness, functionals that attain their norm, compactness for coverings given by an inductive bar—are gathered in `constructive_functional_analysis_trio_capstone` (`src/analysis/ConstructiveBaireHahnBanachAndTychonoff.v`, 66 `Qed`; 0 axioms); the Hahn–Banach extension given a rule choosing a gap point is `separable_hahn_banach_c00_0ax` (in the same file).

---

Part: [[20 Final Synthesis|Part XX. The Final Synthesis]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/20 Final Synthesis/05 Map of Volume II Everything Is a Process|Chapter 5. The Map of the Volume: Everything Is a Process]]
