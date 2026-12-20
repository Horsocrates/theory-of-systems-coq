---
title: "Chapter 5. The Boundary and Invertibility; One Seed negb"
lang: en
translationOf: "math/Том Математика/19 Нестандартный анализ над процессами/05 Граница — это обратимость; одно семя negb.md"
sourceBlob: 1797e973eaa9accf31fb141fd1800294d568b664
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

Chapters 1–4 followed one thread: the infinitesimal is a process; the calculus is a shadow; the ring is not a field because of an undecided distinction; the ultrafilter is the role-limit engine that closes it. This chapter ties the thread into a knot.

*The flagship: in the ring of germs the decided **is seen as invertibility**. The Fréchet filter decides a set exactly when the indicator of this set is zero or invertible, and exactly when it is equal to a rational number; for an undecided set the indicator is a zero divisor. And the four exclusions of the far side rest on **a single seed**—the anti-fixedness $\negbb b\neq b$: the zero divisor (algebra), the primeness of the ultrafilter (measure), uncountability (counting), and [[Russells Paradox|Russell’s paradox]] (membership). And this seed is the **shadow of P1**: the exclusion of self-membership, which the core of ToS tames constructively.*

An honest frame at once: all the bricks here are *classical* (Lawvere, Stone, Cantor, Russell, $\det\pm1$). What is new is not the proof of these facts but their **reduction** to one root—by machine and without new axioms.

## The Boundary and Invertibility; Two Atlases

Chapter 3 gave the characterization: a unit $\Leftrightarrow$ eventually nonzero; a zero divisor $\Leftrightarrow$ zeros occur arbitrarily far out. This is a question of *invertibility*, and it must be distinguished from the question of the finitization boundary—“is the germ equal to a finite datum,” that is, to a rational number. The questions are independent, and all four cases occur: $1$ is invertible and equal to a number; $0$ is equal to a number and non-invertible; the germ $\delta$ is invertible and equal to no number; the indicator of the evens is non-invertible and equal to no number[^11]. They meet on *indicators*: if a set is decided, its indicator is equal to $0$ or $1$—zero or invertible; if it is not decided, neither[^12].

Let us make the poles visible on germs. The infinitesimal $\delta$ (the stage numbered $n$ is $1/(n+1)$) is nonzero at *every* stage—hence it is a *unit*: its inverse is the process $n\mapsto n+1$[^1]. The infinitesimal is not an “almost zero” from which there is nothing left to take: it is a full-fledged invertible germ, and division by it is legitimate at every stage; that it “vanishes” is a property of its *shadow* (Chapter 2), not of the infinitesimal itself. This germ is invertible among *all* germs; among the finite ones it has no inverse, since its inverse is infinitely large[^13]. By contrast, the indicator of the even indices vanishes on the odd ones infinitely often—and is therefore a *zero divisor*: multiplied by the indicator of the odds, it gives zero stage by stage, while not itself being zero[^2]. To decide at which pole a germ lies is to decide whether its zero set is finite. About each germ named here the answer is proved and costs nothing; about *every* germ the question “invertible or a zero divisor” is equivalent to $\mathrm{LPO}_\omega$—a rung above the halting problem[^14].

And this invertibility is one and the same on two arenas. On integer $2\times2$ matrices a unit is exactly $\det=\pm1$: invertibility over $ℤ$ is equivalent to $\det\pm1$ (the inverse is written out explicitly through the adjugate)[^3]. This is the *Element side of the reduction atlas*—five engines of rationality brought into one $2\times2$ matrix (another part of the volume; here only its unit core). On the germ ring every constant $q\neq 0$ is invertible (with inverse $1/q$), and not only a constant. Two atlases—one invertibility[^4].

*Invertibility is relative to the arena: $\det 2$ rules it out over $ℤ$, but not over $ℚ$; the germ $\delta$ is invertible among all germs and non-invertible among the finite ones. Therefore by itself it does not serve as the finitization boundary. It shows the boundary on indicators: the decided is zero or invertible, the undecided is a zero divisor.*

## One Seed $\negbb$—Four Faces

What do the four exclusions of the far side have in common? One anti-fixed point. The complement flip $\negbb$ has no fixed point: $\negbb b\neq b$[^5]. Put in place of $\negbb$ any map $f$ of the two answers into themselves. Each of the four exclusions holds for $f$ *exactly when* $f$ leaves no answer in place, and such a map is unique—negation itself[^15]. In this sense the seed is single, and this is a theorem, not a list:

- **algebra**—the zero divisor: the indicators of the split give $\ind S\cdot\ind\neg S\sim 0$ and $\ind S+\ind\neg S\sim 1$;
- **measure**—the primeness of the ultrafilter: $m(S)\neq m(\neg S)$ is *derived* from $\negbb b\neq b$ (Chapter 4)[^6];
- **counting**—uncountability: there is no surjection $ℕ\to 2^{ℕ}$ (the diagonal $d=\lambda k. \negbb(e_k k)$, Cantor);
- **membership**—Russell: there is no naive comprehension.

The first three are the summary theorem of one bridge[^7]; the fourth is the next step.

*Honestly: this is **not** “all one and the same” by label. The undecided set and the diagonal are *different* objects. What is proved is something else, and exact: four statements—about algebra, measure, counting, and membership—have one and the same necessary and sufficient condition, anti-fixedness.*

## The Root Is the Shadow of P1

What links counting (Cantor) and membership (Russell)? One theorem—Lawvere’s: if $g:X\to(X\to B)$ is point-surjective, then every $f:B\to B$ has a fixed point[^8]. Take $f=\negbb$ (without a fixed point): then a point-surjection *does not exist*. With $X=ℕ$, $B=\mathrm{bool}$ this is Cantor (uncountability); with membership $\mathrm{mem}:X\to(X\to\mathrm{bool})$ it is Russell: there is no naive comprehension[^9].

The classical Russell argument shows that naive self-membership $x\in x$ destroys universal comprehension; and P1 of the ToS core *architecturally* rules out this type of self-membership through levels (no $x\in x$; `russell_paradox_blocked` is a citation—we do not edit the core). In this sense **the seed of the role-limit side, $\negbb$, is the shadow of the excluded self-membership**, and P1 is its constructive prevention at the level of membership.

Let us specify that the far side is not homogeneous—undecidability lives on two axes. On one axis is *membership*: is it computable whether an index lies in the set? For every indicator process, yes; for the halting set, no. On the other is *size*: does Fréchet decide whether the set is large? For a finite set, yes; for an undecided one, no. And here is the subtlety: the indicator of the evens and the indicator of a single point are *both* computable elementwise, but the first is undecided in size, while the second is finite. What distinguishes them is not “the uncomputability of the set” but *the undecidedness of totalization*: the role-limit character lies not in the carrier but in the attempt to assemble it into a whole.

*The map in a single line: the unit stands on the near side; the zero divisor, Cantor, and Russell on the far side[^10]. One generating scheme of the far side—the anti-fixedness of $\negbb$ $=$ the shadow of P1.*

## E/R/R Analysis: The Generating Structure of the Boundary

Let us analyze by E/R/R in the generating order Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** The holding rule is invertibility (relative to the arena): on indicators it distinguishes the decided (zero or invertible) from the undecided (a zero divisor); one seed $\negbb b\neq b$ holds the four exclusions and blocks Element totalization (Cantor, Russell); the root is the exclusion of self-membership (P1).

**Roles (L4).** $\negbb$ is the seed/anti-fixedness; the unit is the pole of the decided; the zero divisor is the pole of the undecided; Lawvere’s theorem is the generator of the no-go; P1 is the taming of the seed.

**Elements (L1 + P4).** The bearers are $\mathrm{bool}/\negbb$, integer matrices, germ units and divisors, the membership relation. They are concrete and finitely actual.

**Well-formedness check.** The rule is invertibility and the seed; the roles are the unit, the divisor, the seed, the taming; the elements are matrices, germs, bool; there are no overlaps. The seed as a system: $\negbb$ is an involution without a fixed point, and *exactly* this generates all four faces; its taming is P1.

**What the analysis yields.** It reduces the far side of the boundary to one *generating scheme*: the anti-fixedness of $\negbb$ is the shadow of self-membership, refracted by different structures (algebra, measure, counting, logic). What is genuine here is this **unification** (the decided seen as invertibility; one seed; the shadow of P1), by machine and without new axioms; Lawvere, Stone, Cantor, and Russell themselves are classical.

It remains to apply the verdict to the constructions “beyond the boundary” themselves. The next chapter is on the illusory constructions of ZFC: the three-part verdict {Element / role-limit / illusory} that ToS delivers on the Hamel basis, the Vitali set, and the Banach–Tarski paradox.

---

[^1]: `delta_is_unit` (in `UnitZeroDivisorBoundary.v`, 11 `Qed`): $\delta$ is nonzero everywhere, the inverse is $n\mapsto n+1$. Machine-checked, 0 axioms.
[^2]: `even_ind_is_zero_divisor` (in `UnitZeroDivisorBoundary.v`). Machine-checked, 0 axioms.
[^3]: `det_pm1_iff_invertible` (in `BoundaryIsInvertibility.v`, 13 `Qed`): $\det$ is multiplicative, the inverse is $\mathrm{adj}$ for $\det=1$ and $-\mathrm{adj}$ for $\det=-1$. Anchors: the unimodular $\left(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\right)$ is invertible, while $\left(\begin{smallmatrix}2&0\\0&1\end{smallmatrix}\right)$ ($\det 2$) is not, over $ℤ$ (but it is invertible over $ℚ$—invertibility is relative to the arena). Machine-checked, 0 axioms.
[^4]: `two_atlases_one_invertibility` (in `BoundaryIsInvertibility.v`, 13 `Qed`): units on both arenas (matrices with $\det\pm1$; constant germs $q\neq0$) and non-units (in the germ arena, zero divisors; in the matrix arena, $\det\neq\pm1$, not zero divisors). Machine-checked, 0 axioms. The link with all five engines of the atlas is a citation.
[^5]: `negb_no_fixpoint` (in `SeedDiagonalBridge.v`, 6 `Qed`). Machine-checked, 0 axioms.
[^6]: The naive bridge “undecided $=$ non-measurable” is *false*: the evens are undecided by the Fréchet filter but measurable with density $1/2$ (`evens_loeb_density_half`, `evens_undecided_by_frechet_yet_loeb_half` in `src/nonstandard/LoebMeasureVitaliAndAmenability.v`, 66 `Qed`). The correct bridge: an ultrafilter is a *two-valued* measure, and the undecided is exactly what the two-valued Fréchet premeasure assigns neither $0$ nor $1$ (`undecided_premeasure_undetermined` in `SeedMeasureBridge.v`, 10 `Qed`). Machine-checked, 0 axioms.
[^7]: `seed_diagonal_bridge` (in `SeedDiagonalBridge.v`, 6 `Qed`): $\negbb b\neq b$ implies Cantor (`cantor_no_surjection`), primeness (`uf_complement_distinct`), and the divisor (`complement_product_zero`). Machine-checked, 0 axioms.
[^8]: `lawvere` (in `RoleLimitIsP1Shadow.v`, 6 `Qed`): the diagonal $h=\lambda y. f(g y y)$ is realized by some $x$. Machine-checked, 0 axioms.
[^9]: `cantor_uncountable` and `russell_no_comprehension`; the summary theorem `rolelimit_is_p1_shadow` (in `RoleLimitIsP1Shadow.v`, 6 `Qed`). Machine-checked, 0 axioms.
[^10]: `only_unit_is_element` is a reading of the table `pole_of`, written by hand; the summary theorem `finitization_boundary_generating_structure` (in `FinitizationBoundaryGeneratingStructure.v`, 11 `Qed`) gathers the statements of the chapter. Machine-checked, 0 axioms.
[^11]: `invertible_and_finitely_given_are_two_questions` (in `GermRing.v`, 31 `Qed`). Machine-checked, 0 axioms.
[^12]: `three_readings_of_a_decided_set` and `undecided_iff_two_zero_divisors` (in `GermDichotomy.v`, 22 `Qed`). Machine-checked, 0 axioms.
[^13]: `invertibility_depends_on_the_ring` (in `GermRing.v`): a finite inverse exists exactly for those germs that, from some stage on, stand away from zero by no less than a given rational number. Machine-checked, 0 axioms.
[^14]: `unit_or_zero_divisor_is_LPO_omega` (in `GermDichotomy.v`, 22 `Qed`); from a free two-valued measure and Markov’s principle `MP` this dichotomy follows (`free_measure_and_markov_give_unit_or_zero_divisor` in `src/nonstandard/FreeUltrafilterLadderAndSaturation.v`, 53 `Qed`). Machine-checked, 0 axioms.
[^15]: `one_seed` (in `OneSeedFourFaces.v`, 8 `Qed`): five readings of a single condition—membership, counting, algebra, measure, and a sequence of answers that stops at none of them; `the_only_such_map_is_negation`. Machine-checked, 0 axioms.

---

Part: [[19 Nonstandard Analysis over Processes|Part XIX. Nonstandard Analysis over Processes]] · Volume: [[math/index|“Mathematics”]]

Concepts: [[Paradox]]

Navigation: ← [[math/Volume/19 Nonstandard Analysis over Processes/04 Ultrafilter as Role Limit Engine|Chapter 4. The Ultrafilter as a Role-Limit Engine]] · [[math/Volume/19 Nonstandard Analysis over Processes/06 Illusory Constructions of Zfc|Chapter 6. Illusory Constructions of ZFC]] →
