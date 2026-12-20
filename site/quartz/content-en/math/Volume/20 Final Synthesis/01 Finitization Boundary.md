---
title: "Chapter 1. The Finitization Boundary"
lang: en
translationOf: "math/Том Математика/20 Заключительный синтез/01 Граница финитизации.md"
sourceBlob: 74c45aca11815d3232e044c780cf04ec8ea0dbe7
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

One line runs through the whole of the present volume. In Part III a number turned out to be not a pre-existing object but a *position-role*, and the square root of two not a ready point but a *process* of approximations[^1]. In Part IV the principle P4 fixed this very stance: *infinity is a property of processes, not of completed objects*, and uncountability turned out to be a *rule about processes*, not a property of a ready set.

The present chapter closes this line with one observation. Everywhere we asked one question about a process: *is it equal to a finite datum*—a rational number, a finite list, a finite cycle? And in each case analyzed one of two sides was proved. Either a finite datum is presented, and the process is a finitely actual *Element*. Or the process is equal to no finite datum, and its “value” remains a *role-limit* that no stage fills. This dividing line we call the *finitization boundary*.

*The finitization boundary is one question asked in different areas: is the process equal to a finite datum. The price of the answer is set by what the question is asked about: about a given process, about every process, or about a whole collection.*

The thesis of the chapter is twofold. First, the scattered demarcations of the present volume and its applications are *one* question, not a list of independent results. Second—and this is the main point—this question has an *axiom price*, and the price is known. About a given process both sides are proved without axioms. About every process at once the question costs WLPO; about every closed collection, no less than $\text{LPO}_\omega$. The first is a map by instances; the second is theorems.

## What the Chapter Establishes and What It Does Not

Honesty is needed here from the very start. The finitization boundary in the form in which it is asserted below is not a new universal theorem deriving all demarcations from one formula. It is an *observation over concrete cases*: in a number of areas—the kinematics of finite rotations, rational quantum information, finite-order rotations of space, the operator limit, the spectrum, the continuum—one and the same line runs through, and each individual case is *machine-checked*[^2]. The universality of the form is a matter of interpretation, not a proved metatheorem, and it is called just that.

What is proved exactly are the *instances*: concrete role-limits (the impossibility of a rational value for $\sqrt2,\sqrt3,\sqrt5$), concrete closures (finite rotation groups), a concrete operator prohibition, a concrete process non-convergence; the price of the question is proved too, when it is asked about all at once[^13]. What remains a matter of interpretation is the *unity* of the form: that the rotation, the root, the order, and the operator ask about one thing.

## The Terminating Process and Its Role-Limit

Take any object given by a *rule of generation*—a sequence of rational approximations, a step taking a state to the next. By the principle P4 such an object is a *process*, and at each finite stage it gives a finitely actual result—a rational number, an Element. The question that divides everything is one: *is the process equal to a finite datum*?

**A terminating process** is equal to a finite datum. This datum is its terminus, an Element: a rational number, a finite list, a finite cycle. Here the Element is not a primary category but precisely the *terminus* of the process; the process is primary, the Element derived. The process terminates in this sense, and it need not stop at any step: the number one is recorded both by the process $1, 1, 1, …$, which stands still, and by the process $2,\; 1\tfrac12,\; 1\tfrac14,\; 1\tfrac18, …$, which goes on without end. Every rational number has both records; what makes it an Element is equality, while stopping belongs to the record[^14].

**A non-terminating process** is equal to no finite datum, and this is proved. It has no terminus-Element; its “value” remains a *role-limit*—a role that the process approaches but that no finite stage fills with an Element. It is important to name this directly: the role-limit is a *positive* object (a non-terminating process), not “the absence of an Element.” To define it through a lack is a category mistake; it is a process that does not close.

*In each instance analyzed, one of the two sides is proved*—either a finite terminus-Element is presented, or it is proved that there can be no terminus (a role-limit). A general decider that would answer about *every* process has an exact price: to be able to say of each process whether it is equal to a given rational number is the same as having WLPO[^15]. Therefore “there is nothing between them” speaks of *statuses*: once an instance has been classified, it has no third status.

Hence one habitual question becomes clear. “Is $X$ infinite?”, “Is $X$ irrational?”—in the P4 ontology these questions are derivative. $X$ *is* a process, and the first question about a process is whether it is equal to a finite datum. The “irrationality” of $\sqrt2$ is the correct P4 status of a process of approximations: it is equal to no fraction. The statement of the impossibility of a rational value proves precisely *non-termination*.

## One Boundary—Many Areas

The strength of the observation is that one and the same line runs through areas that look incompatible. Each has its own *finite datum* and its own criterion of equality to it, but the question is one.

| **Area** | **Element side** | **Role-limit side** |
|---|---|---|
| Kinematics of rotations | finite order (a closed group) | aperiodic rotation ($\sqrt2,\sqrt3$) |
| Rational information | probability is rational | amplitude normalization ($\sqrt2$) |
| Higher dimension | orders $\{1,2,3,4,6\}$ | icosahedron, order 5 ($\sqrt5$) |
| Operator limit | finite-dimensional operators | canonical commutator |
| Spectrum of a diagonal observable | the eigenvalues are its finite list | the states at an eigenvalue: not given by a list |
| Continuum | rational approximations | the process $\sqrt2$, the whole interval |

The kinematics of finite rotations gives the purest case. A rational *orthogonal* rotation of the plane of finite order—that is, a rational point $(\cos\theta,\sin\theta)\inℚ^2$ on the circle that returns to the initial one after finitely many repetitions—turns out to be exactly one of four: the identity, the half-turn, and the two quarter-turns[^3]. Every other rational rotation *does not close*—for example, the rotation corresponding to the $3$–$4$–$5$ triangle never returns to the start.

The same boundary in *rational quantum information*[^4] runs along the rule of passage from amplitude to probability: the “irrational” normalization lives only in the unobservable layer of amplitudes, while the observable quantity—probability—remains a rational Element. In the operator area the finite-dimensional analogue of the canonical commutator $[A,B]=c\cdot I$ forces $c=0$: a nonzero “constant” has no finite realization and is a role-limit[^5].

In the *spectrum* there are two questions, and the answers to them differ. The eigenvalues of a diagonal observable are exactly its finite list: a state that does not vanish entirely exists at $\lambda$ if and only if $\lambda$ stands in the list[^16]. The states at one eigenvalue are not given by a list: already the multiples of one nonzero state escape every list[^17]. The dichotomy runs in a third place—along *directions*. If a value is recorded in the list once, there is one direction at it; if it is repeated, there are more directions than in any list. Which of the sides holds is decided by the finite list itself, and decided without axioms[^18]. The theorem `spectral_dichotomy` speaks of something else: of the collection of states under a given way of coding them[^6].

## Irrationals as Obstructions: $\sqrt2,\sqrt3,\sqrt5$

The boundary is concentrated in a few concrete role-limits. These are quadratic irrationals—but in our ontology they are not “ready numbers” but non-terminating processes; and each is an obstruction to a quite definite *finite structure*.

**$\sqrt2$** locks the rotation by $45^\circ$: its process of approximations (the sides of nearly isosceles Pythagorean triangles—the legs differ by one, and the hypotenuse exceeds any bound given in advance) improves forever but does not reach a rational value[^7]—therefore the corresponding rotation does not close.

**$\sqrt3$** locks the $60^\circ$ point. Here one sees exactly how a process becomes an obstruction: the cosine of $60^\circ$ is *rational* (equal to one half), but the sine is $\sqrt3/2$—a non-terminating process[^8]. A rational point of the circle requires the termination of *both* coordinates; the cosine-process closes, the sine-process does not; hence a *rational point* $(\cos,\sin)$ of order 6 on the circle is a phantom that has a closed cosine-role but no Element-point (as a matrix in another representation, order 6 is possible—the obstruction belongs precisely to the orthogonal point). It is excluded not by fiat but by the fact that $\sqrt3$ provably does not close.

**$\sqrt5$** locks the icosahedron. In the *rational/crystallographic* arena over $ℚ$ a rotation of finite order is limited to the orders $\{1,2,3,4,6\}$; order 5 is impossible (in the real orthogonal group it of course exists—the obstruction is precisely over $ℚ$), since the trace of a rotation of order 5 satisfies the golden-ratio equation, whose roots are processes around $\sqrt5$, not rational numbers[^9]. This explains why fivefold symmetry—icosahedral quasicrystals—is “noncrystallographic”: over ℚ it remains a role-limit.

*As $\sqrt2$ locks the rotation by $45^\circ$ and $\sqrt3$ the $60^\circ$ point, so $\sqrt5$ locks the icosahedron: each of them is a non-terminating process, and it is precisely its non-termination that is the obstruction.*

It is essential that in space *only* the number responsible for the trace (twice the cosine of the angle) is restricted, not the sine: a rotation matrix can be rational with an irrational sine—the axis “absorbs” the irrationality. Therefore the restriction falls directly on the trace, and it is carried by the same numerical obstruction as in the plane.

## The Finitization Boundary and the Boundary of Constructivity

Now the main point. Let us look not at the content of the demarcations but at their *axiom price*.

Everything listed—the finite orders of rotations, rational probabilities, the crystallographic restriction, the operator prohibition, the impossibility of a rational value for $\sqrt2,\sqrt3,\sqrt5$, the uncountability of the interval[^19]—is proved *without axioms*. *Both* sides of the boundary thus stand without axioms: both “equal to a finite datum” and “equal to none.” The price enters elsewhere—together with a question about *all* objects of a given kind at once. It is known and grows with what is asked about[^13]:

| **What the question is about** | **Price of the answer** |
|---|---|
| a finite datum—a fraction, a matrix, a list (an eigenvalue, the return of the powers) | the answer is computed; for integer matrices, at every size |
| a *record* of a number with a margin: less than $q$ or greater than $p$, where $p<q$ | one finite stage; two records of one number may give different answers |
| the *number* without a margin, when on equality both answers are acceptable: at most $q$ or at least $q$ | exactly LLPO |
| the *number* itself: any question that has two different answers | no less than WLPO; “is it equal to a given fraction” is exactly WLPO; “equal to it or apart from it” is exactly LPO |
| a closed *collection* of processes: is it enumerable or does it contain a perfect part | no less than $\text{LPO}_\omega$; $L3$ and witness extraction (`L4_witness`) suffice[^10] |
| what a program *does* | no program decides |

LLPO is the ability to say, of two searches of which only one can fire, which of them is silent. WLPO is the ability to say of every sequence of answers “yes” and “no” whether it holds only “no.” LPO is the same ability, but a “yes,” if there is one, must also be presented. $\text{LPO}_\omega$ is the ability to say of a countable table of searches whether the number of rows that have fired in it is finite. The Law of Excluded Middle covers all these prices and all those between them and above.

The fourth row says more about number than it seems. Only a question about a *record* is decided for free: take a stage and compare. But a question that belongs to the number itself—that is, gives the same answer on all its records—and has two answers is decided for free by *none*: neither “is it positive,” nor “what is its integer part,” nor “is it equal to zero.” In this exact sense a number does not stand before us as a ready thing: what stands before us is always its record.

*The finitization boundary and the boundary of constructivity are two lines. The first runs between “equal to a finite datum” and “equal to none,” and both of its sides are proved without axioms. The second runs between a question about a given object and a question about every object. They meet in one place: the question of the first boundary, asked about every number at once, is WLPO.*

The demarcation that gathers the instances into one statement turns out itself to be *zero-axiom*[^11]—for the same reason: it gathers answers already given and does not undertake to answer about every process.

Let us also specify the reverse side. Even where external programs see “indeterminism”—non-completion, the openness of the future—our role-limit side remains constructive, *if* it is formulated as a non-terminating process rather than as a ready continuum[^12]. The non-termination of a given process is proved without axioms; what has a price is an answer about all processes at once, that is, talk of a *completed* collection, which P4 does not have.

## E/R/R Analysis: The Boundary as a System

The finitization boundary is itself a *system* in the sense of ToS, and it should be analyzed by E/R/R. Epistemically we went from the observed demarcations (Elements) to their common form (Rules); ontologically the structure is generated in the reverse, generating order: Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** The holding rule is the *criterion of termination*: is the process equal to a finite datum? This rule stands one level above the objects themselves and sorts them. In separate areas the criterion is concrete (the return of an orbit, the integrality of the trace, a place in the finite list of eigenvalues), but the question is one.

**Roles (L4).** Two roles that every object plays: a *terminating process* (it is equal to its terminus, and the terminus is an Element) and a *non-terminating process* (a role-limit, outside the finitely actual). The positions are grounded by structure: the role of an object is defined not by its “nature” but by equality to a finite datum—that is, by its relation to the Rules.

**Elements (L1 + P4).** The bearers are the rational approximations that the process gives at each finite stage, and the termini of terminating processes. Actualization under P4 is *finite*: only finite approximations are actual; where the “value” is a completed limit (the role-limit side), it is *not* actualized as an Element—only the stages are actual. This is what gives all objects their processual character.

**Well-formedness check.** A classified object stands in exactly one role: equality to a finite datum and inequality to all finite data together are impossible, and there is no third role. Self-application, which P1 rules out, does not arise: the rule of sorting stands one level above the objects it sorts; it does not sort itself as an object.

**What the analysis yields.** First, it shows that “is $X$ infinite” is a confusion of categories: it demands that a role-limit be an Element-object, whereas $X$ is a process. Second, it shows where the price comes from: an answer about a given process stands on one rule, and the rule is finite; an answer about every process undertakes to read all rules at once, and the measure of this is WLPO, LPO, and the Law of Excluded Middle.

Thus the line begun in Part III by number-as-process and continued in Part IV by the principle P4 closes here as one question with a known price—and in the following chapters it already works as a ready divider between what has been constructed and the honestly marked remainder.

---

[^1]: Chapter III.4, “From Position to Process,” section “The Square Root of Two as a Functional System”: $\sqrt2$ is decomposed into three layers of the generating order; the exact statement of the impossibility of a rational value is `no_rational_sqrt2` (in `src/analysis/Sqrt2Irrational.v`, 14 `Qed`).
[^2]: Each corresponding file compiles with zero open goals (`0 Admitted`); the axioms used are shown by the check `Print Assumptions`.
[^3]: “A rational orthogonal rotation of finite order $\Leftrightarrow$ one of four” (Niven’s theorem for rational $\cos,\sin$): proved through a bridge between the orbit and the integer trace—`capstone_only_Z4_terminates` and `Z4_terminates` (in `src/stdlib/CliffordCapstone.v`, 12 `Qed`); the $3$–$4$–$5$ rotation—`rotation_345_aperiodic` (in `src/stdlib/NivenGeneral.v`, 13 `Qed`). This concerns precisely the orthogonal arena with rational $\cos,\sin$; in other representations (e.g. $GL_2(\mathbb{Q})$) the orders $3,6$ also occur.
[^4]: These areas are an application to physics; here they serve as an illustration of a single mathematical form, not as the subject of the present volume.
[^5]: The corresponding statement for an arbitrary finite dimension is `no_finite_ccr` (in `src/process/ProcessCanonicalCommutator.v`, 8 `Qed`); the synthesis uses its $2\times2$ representative (`canonical_commutator_2x2` in `src/stdlib/FinitizationBoundary.v`, 3 `Qed`).
[^6]: `spectral_dichotomy` (in `src/physics/SpectralDichotomy.v`, 30 `Qed`): under a given code of states by processes of zeros and ones, the collection of states at $\lambda$, if it is closed, is enumerable or contains a perfect part; it stands on $L3$ (`classic`) and `L4_witness`. At an eigenvalue only the second side holds: if the code distinguishes states and there is a nonzero rational one among them, the first side is empty—`the_enumerable_side_is_empty` (in `src/physics/DirectionsAtAnEigenvalue.v`, 30 `Qed`). And such a code itself has a price: together with Markov’s principle it gives `WLPO` (`a_code_of_states_costs_WLPO` in `src/physics/DirectionsAtAnEigenvalue.v`, 30 `Qed`).
[^7]: `no_rational_sqrt2` (in `src/analysis/Sqrt2Irrational.v`, 14 `Qed`); triangles with legs $a$ and $a+1$ and a hypotenuse greater than any bound—`legs_that_differ_by_one` (in `src/numbertheory/PellEveryNonSquare.v`, 27 `Qed`).
[^8]: `no_rational_sqrt3` (in `src/analysis/Sqrt3Irrational.v`, 8 `Qed`), proved by infinite descent through the primality of three; there is no rational point of the circle with cosine $\tfrac12$—`no_rational_60` (in `src/stdlib/RationalRotationGroup.v`, 7 `Qed`).
[^9]: “There is no rational rotation of order 5” is obtained as follows: the fifth trace polynomial factors, and a nontrivial order 5 forces $x^2+x-1=0$, whence $x=(-1\pm\sqrt5)/2$; a rational root is excluded through `no_rational_sqrt5` (in `src/analysis/Sqrt5Irrational.v`, 8 `Qed`); the theorem is `no_rational_order5` (in `src/stdlib/CrystallographicRestriction.v`, 14 `Qed`). The order of a rational trace is exactly $1,2,3,4$ or $6$—`trace_orders_exactly`; for integer $2\times2$ matrices—`integer_matrix_orders_exactly` (both in `src/stdlib/CrystallographicOrders.v`, 49 `Qed`); for these the order is computed (`exact_order_2x2_spec_0ax`), and the return to the identity matrix is equivalent to $A^{12}=I$ (`gl2z_returns_iff_pow12_0ax`; both in `src/stdlib/MinkowskiMatrixGatesAndVolumeSynthesis.v`, 53 `Qed`). This is the crystallographic restriction over $\mathbb{Q}$.
[^10]: `process_continuum_hypothesis` (in `src/ProcessContinuumHypothesis.v`, 41 `Qed`) and `spectral_dichotomy` (in `src/physics/SpectralDichotomy.v`, 30 `Qed`) stand, according to `Print Assumptions`, on `classic` ($L3$) and on `L4_witness`—a declaration connected with the Law of Sufficient Reason ($L4$) but not equal to the law itself. This is said of what is sufficient. From below it is proved: the dichotomy asked about every tree gives `LPO` (`the_dichotomy_costs_LPO`), and on search trees its price is exactly `LPO` (`the_dichotomy_on_search_trees_is_LPO`; both in `src/foundation/DichotomyOfCollections.v`, 12 `Qed`). Through the family of trees `cascade_tree` the lower bound is raised to `LPO_omega`, the second rung of the ladder of quantifier depth (`dichotomy_of_trees_costs_LPO_omega`, `dichotomy_of_trees_reaches_rung_2` in `src/foundation/QuestionPriceHierarchyAndCantorBendixson.v`, 47 `Qed`; 0 axioms). In the same file the Cantor–Bendixson derivative is continued along ordinal notations (`CB_ord`): every perfect part is preserved at each stage (`perfect_survives_all_ordinals_0ax`), and a stage that has stopped changing is the perfect kernel (`transfinite_stable_stage_is_perfect_kernel_0ax`); that such a stage will be found is not proved there. The finite iterations and the $\omega$-stage are in `src/settheory/CantorBendixsonFull.v` (35 `Qed`). The full price is higher: in reverse mathematics the perfect subtree theorem is equivalent to $\mathrm{ATR}_0$ (S. Simpson, *cited*).
[^11]: `finitization_principle` (in `src/stdlib/FinitizationPrinciple.v`, 2 `Qed`): representatives of the constructive areas in one statement; by `Print Assumptions`—without axioms.
[^12]: The process form of Gisin’s numbers, which reveal their digits in time: the process $\sqrt2$ has a nonzero error at every stage (`gisin_never_exact`), and it has no rational terminus (`gisin_indeterminism`, in `src/stdlib/FinitistQM.v`, 16 `Qed`)—all without axioms. “Indeterminism as non-termination” is constructive.
[^13]: `what_decides_a_question` and `the_prices_stand_in_order` (in `src/foundation/WhatDecidesAQuestion.v`, 5 `Qed`). On finite integer matrices of *arbitrary* size $n\times n$—both gates (`RationalSpectrumDecidable.rational_eigenvalue` from `src/foundation/RationalSpectrumDecidable.v`, 6 `Qed`, and the return of the powers `returns_nxn` through Minkowski’s theorem modulo 3 `minkowski_glnz_torsion_free_mod3_0ax`) are decidable by a terminating procedure (`both_matrix_gates_nxn_element_drawn_0ax` in `src/stdlib/MinkowskiMatrixGatesAndVolumeSynthesis.v`, 53 `Qed`). On a record with a margin—`the_margin_question_is_free`; on a single-valued question about a number—`every_real_question_costs_WLPO` (both in `src/foundation/QuestionsAboutANumber.v`, 35 `Qed`); the table of prices is `six_tier_question_price_hierarchy_0ax` (in `src/foundation/QuestionPriceHierarchyAndCantorBendixson.v`, 47 `Qed`): the weak comparison “$x\le q$ or $q\le x$” is equivalent to `LLPO` (`weak_comparison_of_rated_reals_iff_LLPO`), a witness of apartness from zero out of inequality to zero—to `MP` (`apartness_from_not_zero_iff_MP`), “equal to $q$ or apart from $q$”—to `LPO` (`zero_or_apartness_of_rated_reals_iff_LPO`), and the dichotomy of trees gives `LPO_omega`; the derivations `LPO_omega` $\to$ `LPO` $\to$ `WLPO` $\to$ `LLPO` are proved, while that these principles differ in strength are known metatheorems, which are not in the file; on a program—Rice’s theorem for programs of a defined language (`a_program_is_not_decided` in `src/foundation/WhatDecidesAQuestion.v`, 5 `Qed`). Machine-checked, 0 axioms: `LLPO`, `WLPO`, `MP`, `LPO`, and `LPO_omega` stand in the statements as premises and conclusions, not as assumptions.
[^14]: `both_records` (in `src/analysis/ElementByEquality.v`, 12 `Qed`): every rational number has a record that stops and a record that does not stop. See Chapter 16.1.
[^15]: `equality_of_rated_numbers_is_WLPO`—for processes with a known rate of convergence, and `equality_of_modulated_reals_iff_WLPO`—for Cauchy processes with a given modulus of convergence (`ModulatedCauchy`; in `src/foundation/QuestionPriceHierarchyAndCantorBendixson.v`, 47 `Qed`); in one direction, from the decider to `WLPO`, for every Cauchy process (`equality_with_a_rational_costs_WLPO` in `src/foundation/QuestionsAboutANumber.v`, 35 `Qed`). The weak comparison—“$x\le q$ or $q\le x$,” where for $x=q$ both answers are acceptable—is, for processes with a known rate of convergence, equivalent to `LLPO` (`weak_comparison_of_rated_reals_iff_LLPO` in `src/foundation/QuestionPriceHierarchyAndCantorBendixson.v`, 47 `Qed`); `WLPO` implies `LLPO`, while that there is no converse derivation is a known metatheorem, not proved here. That a discontinuous single-valued function on numbers gives `WLPO` was shown by H. Ishihara.
[^16]: `the_eigenvalues_are_the_list` (in `src/physics/DirectionsAtAnEigenvalue.v`, 30 `Qed`). Machine-checked, 0 axioms.
[^17]: `the_states_at_an_eigenvalue_are_not_a_list`—for lists of processes with a known rate of convergence, without axioms; for every list—`every_list_misses_the_line` (both in `src/physics/DirectionsAtAnEigenvalue.v`, 30 `Qed`), where the Law of Excluded Middle and witness extraction stand as premises.
[^18]: `the_dichotomy_of_directions`, `one_direction`, `more_directions_than_a_list` (for lists of processes with a known rate of convergence); whether a value is repeated in the list is decided by `once_or_again` (all in `src/physics/DirectionsAtAnEigenvalue.v`, 30 `Qed`). Machine-checked, 0 axioms.
[^19]: `unit_interval_uncountable_modulated` (in `src/UnitIntervalUncountableGeneral.v`, 12 `Qed`; a second derivation, through Baire’s theorem on the interval $[a_0,b_0]$, is `baire_reals_not_countable_singletons_0ax` in `src/analysis/ConstructiveBaireHahnBanachAndTychonoff.v`, 66 `Qed`): no enumeration of processes whose rate of convergence is given exhausts the interval—0 axioms. For *every* enumeration of convergent processes the rate must still be presented, and here the price enters: `unit_interval_uncountable_general` (in `src/UnitIntervalUncountableGeneral.v`, 12 `Qed`) stands on `L4_witness` (Chapter 10.2).

---

Part: [[20 Final Synthesis|Part XX. The Final Synthesis]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/19 Nonstandard Analysis over Processes/07 Synthesis Map of Mathematics Beyond the Boundary|Chapter 7. Synthesis: A Map of Mathematics beyond the Boundary—Part XIX]] · [[math/Volume/20 Final Synthesis/02 Finitization without Cutoff|Chapter 2. Finitization without Cutoff]] →
