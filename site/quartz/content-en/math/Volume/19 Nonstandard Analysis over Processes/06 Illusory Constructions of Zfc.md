---
title: "Chapter 6. Illusory Constructions of ZFC"
lang: en
translationOf: "math/Том Математика/19 Нестандартный анализ над процессами/06 Иллюзорные конструкции ZFC.md"
sourceBlob: 31acd80300efc77293001b9f7828855d3c3f1960
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

Chapters 1–5 went through the real content of nonstandard analysis: process infinitesimals, the shadow, the ring, the ultrafilter, the boundary as invertibility. But “beyond the boundary” there also live constructions of ZFC of another kind—those that exist only inside the formalism, through the Axiom of Choice, without a computable referent. Since ToS is ontological, it must deliver an honest verdict on them.

*The flagship: a three-valued verdict—**Element core / role-limit instrument / illusory**. The Element core is expressible by processes (0 choice, there is a witness); the role-limit instrument is nonconstructive but *removable* scaffolding that delivers something; the illusory is a ZFC phantom without an Element referent, delivering neither a witness nor removable formwork. The flagship anchor is Banach–Tarski. The doubling itself is given without the Axiom of Choice: on an infinite set of points of the sphere with rational coordinates. What does not form is a measure that its motions would preserve ($\mu=2\mu\Rightarrow\mu=0$), and choice enters only where the doubling is carried over to the whole ball.*

And two clarifications at once. The first is terminological: “illusory” here is a *technical term* of ToS, not the everyday “does not exist.” A construction can be a theorem of ZFC and yet have no Element referent in the process ontology; this does **not** mean inconsistency or falsity inside ZFC. The second: we **do not assert** anything illusory (we do not postulate the existence of a Banach–Tarski decomposition)—we only classify, and for the flagship we prove incompatibility with Element preservation.

## Three Classes

Every construction “beyond the boundary” receives exactly one of three statuses. The status and the diagnostics are assigned in the registry by hand; their ground is the theorems and citations named below; what is machine-checked is the consistency of this table[^1]:

- **Element core** ($\neg$AC, there is a witness): the $\delta$-process, the shadow of a convergent process, the derivative of a polynomial—all built in Chapters 1–2, 0 axioms[^2];
- **role-limit instrument** (AC, but removable scaffolding): the free ultrafilter, $^{*}ℝ$-as-a-field—nonconstructive but removable, and they *deliver* something: where the shadow is given by the process itself, every free ultrafilter gives that same shadow, and in general form infinitesimals exist also in a theory that is conservative over ZF without choice (Chapter 4)[^3];
- **illusory** (AC, no witness, not scaffolding): the Hamel basis, the Vitali set, a well-ordering of $ℝ$, Banach–Tarski—pure ZFC phantoms[^4].

*The key distinction is the illusory versus the role-limit instrument: scaffolding is **removable and delivers something** (an Element consequence through conservativity); a phantom delivers **neither an Element witness nor removable formwork** for a process result—it is only an “object” that does not exist on the Element side (which does not prevent it from having consequences *inside* ZFC). The ultrafilter (Chapter 4) is scaffolding; Banach–Tarski is a phantom.*

## The Flagship: Banach–Tarski—What Is Given and Where Choice Enters

Among the illusory there is one for which both sides are proved: the doubling and the exclusion of a measure. The Banach–Tarski paradox *claims*: the unit ball (measure $\mu$) is cut into finitely many pieces that are reassembled by rigid motions into *two* unit balls (measure $2\mu$). Let us sort out what is given here and what is not.

*The doubling is given.* Take words in the letters $a$, $b$ and their inverses, without cancellations. The words beginning with $a$, together with the words beginning with $a^{-1}$ multiplied by $a$, give *all* words; the words beginning with $b$, together with the words beginning with $b^{-1}$ multiplied by $b$, give the same. Four disjoint pieces, two motions—and two copies of the whole. Each piece is decidable; there is no choice here. For the letters one can take rotations of the sphere: $a$ about the third axis, $b$ about the first, both with cosine $3/5$ and sine $4/5$. Different words send the point $(0,1,0)$ to different points. Hence what is doubled is the orbit of this point—an infinite set of points of the sphere with rational coordinates[^6].

*A measure does not form.* If the pieces of a set, without overlapping, fill it twice after the motions, then every nonnegative finitely additive measure that these motions preserve is zero on it: from $\mu=\mu+\mu$ follows $\mu=0$. There is no measure under which all the words together have weight $1$ and which multiplication by the letters preserves. On the line it is otherwise: for the integers the averages over growing windows change under a shift by an infinitesimal, and $ℤ$ cannot be doubled by shifts[^5].

*Choice enters at the next step.* To pass from a single orbit to the whole sphere, and from it to the ball, one must take a point in every orbit *at once*. No rule for this is given, and here the Axiom of Choice stands. This is *why* Banach–Tarski is illusory on the Element side: the pieces of the *whole ball* have no rule by which a point belongs to this or that piece.

*Honestly about what is proved. We do **not** claim “Banach–Tarski is false in ZFC”—in ZFC it is a theorem. We do **not** postulate decompositions of the ball. What is proved is that a single orbit is doubled without choice and that the doubling is incompatible with a nonzero measure preserved by the motions. That the transfer to the whole ball requires choice is classical; it is cited here.*

## What It Means to “Name a Phantom”

The Vitali set (non-measurable), the Hamel basis, a well-ordering of $ℝ$—the same story: each requires full choice and has no definable witness (the classical AC-dependence is cited, not reproved). But their phantomness is *of different types*: for Vitali and Banach–Tarski, through a break with measure; for the Hamel basis, through the absence of a canonical process witness; for a well-ordering of $ℝ$, through the absence of an Element order of this type. ToS names them phantoms—but carefully. The arithmetic cores of the two arguments are proved. For Vitali: distinct rational shifts of a set that has taken no more than one representative from each class do not intersect, and a countable number of equal summands does not add up to a number from $1$ to $2$. For Hamel: an additive map of number-processes that is continuous at zero and equal to zero at the number one is equal to zero everywhere—a coordinate in a Hamel basis would be such a map, and it cannot be continuous[^7].

To name a phantom is not to “refute an axiom.” Free choice is consistent and independent. To name a phantom means this: the Element-describable sets of this block have a constructive measurability status, while non-measurability is *optional*—it arises only where an object is introduced by pure choice without such a process. In the Solovay model (ZF$+$DC), under the metatheoretic assumption that an inaccessible cardinal exists, all sets of *real numbers* are Lebesgue measurable—hence non-measurability is not an Element necessity but a consequence of added choice. A phantom is exactly what choice alone adds, without an Element referent; ToS holds to the Element side and honestly marks the rest as an artifact of the formal system.

*The registry is a synthesis, not new theorems (except for the Banach–Tarski anchor and the arithmetic cores of the arguments of Vitali and Hamel). Its value is honesty: every construction “beyond the boundary” receives an explicit status, and the boundary “real / removable scaffolding / phantom” is written down as an explicit table.*

## E/R/R Analysis: The Verdict Registry as a System

Let us analyze by E/R/R in the generating order Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** The holding rule is the three-valued verdict: illusory $=$ AC $\wedge$ no witness $\wedge$ not scaffolding; role-limit instrument $=$ AC $\wedge$ removable scaffolding; Element core $=$ $\neg$AC $\wedge$ a witness. The flagship rule: $\mu=2\mu\Rightarrow\mu=0$.

**Roles (L4).** A construction is a role-candidate; the verdict is a role-status; needs-AC, the witness, and removability are role-diagnostics; the Element measure is the role-preservation that cuts off the phantom.

**Elements (L1 + P4).** The bearers are the enumeration of concrete constructions, Boolean diagnostics, the $ℚ$-measure. Under P4 the Element core (processes) and the diagnostics themselves are actual; the illusory “objects” (the Banach–Tarski pieces, the non-measurable Vitali set) are exactly what P4 does not actualize.

**Well-formedness check.** The rule is the verdict; the roles are the status and the diagnostics; the elements are the constructions and the measure; there are no overlaps. Banach–Tarski as a system: the pieces of a single orbit (Elements) are given, the motions are rules, but the role of a measure that the motions preserve cannot be assigned to them; the pieces of the whole ball are not given by any rule at all $\Rightarrow$ without a referent $\Rightarrow$ a phantom system.

**What the analysis yields.** It separates the real (expressible by processes) from removable scaffolding and from phantoms—and does so with an explicit table, with one anchor theorem (Banach–Tarski). The illusory is named honestly: consistent, but without an Element referent. It remains to bring the whole part into one map.

All the constructions “beyond the boundary” have received a verdict. The concluding chapter of the part gives a single map: the real content of nonstandard analysis is entirely processual (Element $+$ removable scaffolding by conservativity), while in the ontology of ToS the ZFC phantoms stand to the side of Element mathematics—they are formal objects of the chosen set theory, but not senior to the process content.

---

[^1]: `verdict` (in `IllusoryConstructions.v`, 7 `Qed`) on the enumeration `Construction`; totality `verdict_total`, mutual exclusivity `element_not_illusory`. Machine-checked, 0 axioms.
[^2]: `element_core_props` (in `IllusoryConstructions.v`): `ElementCore` implies $\neg$`needs_AC` and `has_element_witness`; the witnesses are `GermInfinitesimal.v` (19 `Qed`), `StandardPart.v` (12 `Qed`), `deriv_sq` (in `DerivativeViaInfinitesimal.v`, 15 `Qed`). Machine-checked, 0 axioms.
[^3]: `role_limit_scaffold` (in `IllusoryConstructions.v`): `RoleLimitTool` implies `is_conservative_scaffold` and `needs_AC`; the noncanonicity of the ultrafilter is proved in `UltrafilterRoleLimit.v` (8 `Qed`, Chapter 4). Machine-checked, 0 axioms.
[^4]: `illusory_hallmark` (in `IllusoryConstructions.v`): `Illusory` implies `needs_AC`, $\neg$`has_element_witness`, $\neg$`is_conservative_scaffold`. Machine-checked, 0 axioms.
[^5]: `a_doubled_set_has_measure_zero` (for any pieces and motions) and `no_measure_is_kept_by_the_letters` (in `ParadoxicalDoubling.v`, 33 `Qed`). The arithmetic core is `banach_tarski_contradicts_measure`: $\mu=p_1+p_2$, $p_1=\mu$, $p_2=\mu$ imply $\mu=0$; the summary theorem `illusory_constructions_summary` (in `IllusoryConstructions.v`, 7 `Qed`). On the line it is otherwise (`src/nonstandard/LoebMeasureVitaliAndAmenability.v`, 66 `Qed`): for the integers the averages over the windows $[-n,n]$ (`folner_Z`) change under a shift by an infinitesimal (`folner_Z_shift_infinitesimal`), and $ℤ$ is not doubled by shifts: there is no finite collection of pairwise disjoint decidable pieces from which two coverings of $ℤ$ are assembled by shifts (`no_paradoxical_doubling_on_Z_0ax`). Machine-checked, 0 axioms.
[^6]: `the_words_are_doubled`, `turns_are_motions_of_the_sphere`, `the_word_moves_the_point`, `different_words_give_different_points`; the summary theorem `the_doubling_without_choice` (in `ParadoxicalDoubling.v`, 33 `Qed`). That two such rotations generate a free group has long been known; here it is proved by counting remainders modulo $5$. Machine-checked, 0 axioms.
[^7]: The arithmetic cores of the two arguments are in `src/nonstandard/LoebMeasureVitaliAndAmenability.v` (66 `Qed`). For Vitali’s argument: if a set contains no more than one representative of each class under rational shifts, two distinct rational shifts of it do not intersect (`vitali_shifts_disjoint`); for a countable number of equal nonnegative summands the partial sums cannot all be at most $2$ while the sum is at least $1$ (`no_vitali_transversal_sigma_measurable`: the statement contains only this arithmetic claim); a decision, about every Cauchy process, whether it is equal to zero gives `WLPO` (`cauchy_zero_decision_gives_WLPO`). For the Hamel basis: an additive function on $ℚ$ is multiplication by its value at the number one (`q_additive_is_linear_on_Q`); an additive map of Cauchy processes that respects equality, is continuous at zero, and is equal to zero at the number one is equal to zero everywhere (`no_continuous_hamel_projection_0ax`). The Vitali set and the Hamel basis themselves are not built in the file and do not enter the statements of the theorems. Machine-checked, 0 axioms.

---

Part: [[19 Nonstandard Analysis over Processes|Part XIX. Nonstandard Analysis over Processes]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/19 Nonstandard Analysis over Processes/05 The Boundary Is Invertibility One Seed Negb|Chapter 5. The Boundary and Invertibility; One Seed negb]] · [[math/Volume/19 Nonstandard Analysis over Processes/07 Synthesis Map of Mathematics Beyond the Boundary|Chapter 7. Synthesis: A Map of Mathematics beyond the Boundary]] →
