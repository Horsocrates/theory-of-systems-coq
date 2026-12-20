---
title: "Chapter 1. The Ascending Tower of Role-Types"
lang: en
translationOf: "math/Том Математика/18 Процессная иерархия/01 Восходящая башня роль-типов.md"
sourceBlob: f800b696f6ed3f50b3cdd129a763d8926f482de8
translated: 2026-12-16
status: draft
---

## Where the Part Stands

One dividing line has run through the whole volume—the *finitization boundary*. On one side of it is the *Element*: a process equal to a finite datum—finitely actual and provable without axioms. On the other is the *role-limit*: a process to which no finite datum is equal; its “value” is approached but not filled by an Element, and to speak of it as a ready object has a price—from LPO (Chapter 2) to the Law of Excluded Middle[^1]. In Part X this second side carried the “high” constructions of set theory—the completed $\mathcal{P}(ℕ)$, the tower of Borel ranks, the minimal bad sequence of Kruskal’s theorem—and, seen from the familiar classical packaging, it looked like a single blank *wall*: behind it, supposedly, lies completed actual infinity, without which the content cannot be reached.

The present part contests precisely this image. The thesis is simple and checkable:

*The role-limit side is neither a plane nor a wall but an **upward ascent**: a tower of role-types indexed by an ordinal-process, generative (without a top), each storey of which is reachable as a process, while a completed storey-object does not exist.*

This is a direct continuation of the line of the volume. A number turned out to be a process-position rather than a ready point (Part III); a real number, a Cauchy process rather than a completed object (Part IV); the algebraic closure $\overline{ℚ}$, a generative tower without a maximal storey rather than a fully built field (Part XI); a manifold, a process of gluing rather than a ready many-point set (Part XII). The present part adds to this series *the hierarchy itself*: the set-theoretic analogue of the same reframings.

*The flagship of the part: the hierarchy is a process.*

The chapter you are reading is the *core* of the part. It builds the tower itself and proves three of its features: no storey covers the next one, the tower has no top, and the ascent proceeds along ordinal-processes—through the limit $\omega$ and beyond. The subsequent chapters grade the ascent by depth (Chapter 2), trace determinacy (Chapter 3) and well-quasi-ordering (Chapter 4) along it, and gather everything into a summary (Chapter 5).

## What the Chapter Establishes and What It Does Not

Honesty from the very start. The chapter does *not* build the completed cumulative hierarchy $V_\alpha$, the Borel or the projective tower *as a ready object*: such an object is exactly the ZFC packaging that Part X marked as an artifact rather than as reachable content[^2].

What the chapter proves exactly is the *structure of the ascent*: that the tower of role-types strictly ascends, is generative, and is indexed by an ordinal-process. Each of these statements is *machine-checked and requires not a single axiom*[^3]. The applications of the ascent to “high” theorems—and the exact localization of how far one can provably climb along it—are the subject of the following chapters. Full Borel determinacy remains an honest *horizon-ascent* rather than a fully built object; Kruskal’s theorem for trees of every given depth is proved without axioms (`kruskal_bounded_depth_wqo`, file `settheory/ConstructiveHigmanAndBoundedKruskal.v`), and the full one—at the price of L3 (`kruskal_full`, file `settheory/KruskalTheorem.v`): the least bad history in its proof is held by a rule over finite beginnings.

So: the *ascent* is proved; the *completed object* is not built. The difference between them is the very content of the part.

## The Tower of Role-Types

Let us take the basic role of the volume—the role of a *predicate over a countable carrier*, a function $ℕ\to\{\text{yes},\text{no}\}$. This is the same role through which uncountability entered Part IV. Let us set it in tiers.

**The zeroth storey** is the countable carrier itself: the natural number series $ℕ$. (In the code of the foundation the tier is counted from zero—a technical convention of the instrument; for us $ℕ$ is the primary carrier, and one is primary[^4].)

**Storey $k+1$** is the space of predicates over storey $k$: functions $(\text{storey } k)\to\{\text{yes},\text{no}\}$. This is the same role $ℕ\to\{\cdots\}$ *raised by a tier*: instead of predicates about numbers, predicates about predicates, and so on. Each next storey is a space of *decision-processes* over the one below.

| **Storey** | **What it is** | **Role** |
|---|---|---|
| $0$ | the carrier $ℕ$ | basic elements |
| $1$ | predicates over $ℕ$ (the role $ℕ\to\{\text{yes},\text{no}\}$) | decision-processes about numbers |
| $2$ | predicates over storey $1$ | decisions about decisions |
| $\;\vdots$ | $\;\vdots$ | $\;\vdots$ |
| $k+1$ | predicates over storey $k$ | decisions over storey $k$ |

The tower is *processual*: a storey is given by a rule, and its point (a predicate) answers “yes/no” on request. A request to a point of storey 1 is a number; a request to a point of storey 2 is the thread itself, and it is not given as completed. No storey is a completed set-object. This is essential: we build *tiers of roles*, not nested ready sets.

## The Diagonal on Every Storey: Strict Ascent

The tower does not merely stretch upward—the ascent is *strict*: no rule from a given storey covers the next one, and this is proved by a *diagonal* on every tier.

> *No map from storey $n$ to storey $n+1$ covers it entirely.*

The proof is the same Cantor diagonal, raised by a tier. Let $f$ assign to each point of storey $n$ a predicate of storey $n+1$. We build the predicate $g(x)=\neg \bigl(f(x)\bigr)(x)$—“the negation of what $f$ of $x$ says about $x$ itself.” Then $g$ coincides with no $f(x)$: they differ at the point $x$. Hence $f$ does not cover storey $n+1$[^5].

For $n=0$ this is exactly the familiar fact: *there is no enumerator* $ℕ\to(ℕ\to\{\cdots\})$, the very core of uncountability from Part IV. What is new here is that the same diagonal works *on every storey*, and therefore the ascent does not run out of breath at the first step.

## The Width of a Storey Has a Price

The diagonal says exactly what it says: from storey $n$ the next one cannot be covered. How much *wider* the next storey is, it does not say; the answer depends on what pays for a decision about a thread.

A decision about a thread is a point of storey 2. A thread is not given as completed, and only a finite beginning of it can be read. The decisions that read a finite beginning are enumerable: *they are all rows of a single list numbered by the natural numbers*[^9]. If every decision about a thread is of this kind, storey 2 is no wider than the zeroth one, and a predicate over storey 2 that does not distinguish equal decisions reduces to a single thread—and storey 3 is no wider than the first.

It turns out otherwise if a rule is given that, for every thread, says *where* it fires or shows that it never fires. Then no list numbered by numbers covers storey 2[^10]. These two conditions exclude each other. The second is LPO given by a rule; it is given by the Law of Excluded Middle and the indication of a witness taken together. A weaker rule, too, is incompatible with the first condition—one that, for every thread, answers only whether it is silent everywhere and does not name the place where it fires.

*The ascent is free, but the width is paid for: what makes storey 2 wider than a countable list is omniscience; the ascent itself does not need it.*

## No Top: A Generative Structure

From the diagonal on every storey it follows at once that the tower *has no top storey*: above any storey $n$ there is a storey that is not covered from it[^6].

This is the same feature as that of $\overline{ℚ}$ in Part XI (no maximal storey of roots) and of the manifold-process in Part XII (no completing chart): the structure is *generative*, not fully built. To ask “what is the top storey of the tower?” is to demand that a generative process be a completed object; there is no such storey, and the reason is not our weakness but the very arrangement of the ascent.

*The tower of role-types is generative in the same way as $\overline{ℚ}$ and the manifold: above anything reached there is one more, and there is no top.*

## Height as an Ordinal-Process

What *indexes* the ascent? The storeys with finite numbers go along the natural number series, and the limit of this series is $\omega$, which in our foundation is given precisely as the *limit of the process* of numbers[^7]. The height of the finite storeys is therefore *itself an ordinal-process*, not a greatest value attained.

The ascent does not end at $\omega$. Take all the finite storeys together: a point of the *limit* storey is a point of some finite storey taken with its number. No finite storey covers the limit one; and above the limit storey there again stands a space of predicates, and the diagonal again prevents it from being covered[^11]. By the same move the ascent is carried further: storey $\alpha$ does not cover storey $\alpha+\omega$, storey $\omega$ does not cover storey $\omega^\omega$, and neither a finite storey nor storey $\omega$ covers storey $\varepsilon_0$—the limit of the tower $\omega,\ \omega^{\omega},\ \omega^{\omega^{\omega}},\dots$ *Every* ordinal-process has a storey.

And this index *does not close*: beyond any bound there is a higher storey[^8]. By the dichotomy of the level analyzed in the foundation—*bounded means Element, unbounded means role-limit*—the closure of the whole tower lies on the role-limit side: it is reachable only as a process, and never as a completed storey-Element.

*The ascent proceeds along ordinal-processes, through $\omega$ and beyond; its closure is a role-limit, not an object.* Here one sees what distinguishes “the hierarchy as a process” from the classical “hierarchy as an object”: the index of the ascent is itself processual.

## E/R/R Analysis: The Tower as a System

The tower of role-types is itself a *system* in the sense of ToS, and it should be analyzed by E/R/R. Epistemically we went from below—from the storeys to the rule of ascent; ontologically the structure is generated in the reverse, generating order: Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** The holding rule is the *rule of ascent*: the next storey is the space of predicates (a role-type) over the previous one, and the diagonal *forces* strict growth (no storey enumerates the next). Adjoining it is the rule of indexing: the height is taken as the *limit of a process* ($\omega$), not as a completed supremum. The rule stands one level above the storeys and generates them one after another.

**Roles (L4).** Each storey is a *role-type over the previous one*—a role assigned by the rule of ascent, not a pre-existing set. The height plays the role of an *ordinal-process*. The diagonal predicate plays the role of the *witness of the ascent*: it is what shows that the role of the next storey does not reduce to the roles of the lower one. The positions are grounded by structure: a “storey” is defined not by its nature but by its relation to the rule—by being the space of decisions over the one below.

**Elements (L1 + P4).** The bearers are finite stages: the points of the storeys, each of which is a process—a predicate that answers “yes/no” on request. Actualization under P4 is *finite*: what is actual are the stages and storeys reached by a finite construction; the $\omega$-closure of the tower is *not* actualized as a storey-Element—it is a role-limit. This is what gives the whole tower its processual character.

**Well-formedness check.** Each component falls into exactly one category: the rule of ascent is a Rule, the storey and the height are Roles, the point-stages are Elements; none is assigned to two at once. Self-application, which P1 rules out, does not arise: the rule of ascent stands one level above the storeys and is not one of them—the tower does not contain itself as a storey.

**What the analysis yields.** First, it shows that the question “how large is the hierarchy?” is a confusion of categories: it demands that the process-ascent be a completed Element-object, whereas the hierarchy *is* a process. The correct question is a different one—*how far one can provably climb*; and it is answered rung by rung by the following chapters, not by one completed “all.” Second, the analysis explains why the ascent is constructive: the rule, the storeys, and the height are built without appeal to a completed object, and the demand for completed infinity—if it arises at all—concerns only the *completed* limit, not the ascent itself (Chapter 2 will show that this demand, too, is itself graded).

Thus the line begun by number-as-process (Part III) and the principle P4 (Part IV), and continued by the tower $\overline{ℚ}$ (Part XI) and the manifold-process (Part XII), arrives at the hierarchy: *the role-limit side is an ascending ordinal-process, generative and uncompletable*. In the next chapter we will see that this ascent is also *graded by depth*—that questions about processes require different measures of “completed infinity,” that the measure is set by the depth of the question, and that this gradation is visible only under P4.

---

[^1]: The finitization boundary and the boundary of constructivity are two lines; how they differ and where they meet is the subject of the final synthesis of the volume (Chapter 20.1). Only the second is needed here: the price of speaking of a ready object.
[^2]: The volume’s registry of “former walls” (`src/foundation/FormerWallsLedger.v`, 4 `Qed`: `only_completed_infinity_is_a_wall`, `high_walls_dissolve`, `tos_reaches_content_without_completed_object`, `former_walls_are_artifacts`) sums up the verdict: of the classical “high” constructions, the only object that P4 genuinely rules out is completed actual infinity itself; the rest is either reached as an operation-role or built as a process. This is a property of the registry table; the table is machine-checked (0 axioms).
[^3]: The core of the chapter is the files `src/foundation/ProcessHierarchyCore.v` (5 `Qed`), `src/foundation/TowerOfFloors.v` (24 `Qed`), and `src/foundation/TransfiniteTowerAndFloorWidth.v` (49 `Qed`); all their statements are checked completely, with an empty list of axioms used (`Print Assumptions`: “Closed under the global context”). The construction and the diagonal do without L3.
[^4]: Numbering the storeys from zero and starting $ℕ$ at zero in Rocq is a convention of the instrument, not an ontological statement; in substance the zeroth storey is the carrier $ℕ$.
[^5]: The statement “there is no surjection from storey $n$ onto storey $n+1$” is the theorem `cantor_level` (in `src/foundation/ProcessHierarchyCore.v`, 5 `Qed`), machine-checked, 0 axioms. It generalizes the diagonal of uncountability `cantor_bool_seq` (in `src/foundation/PowersetRoleType.v`, 3 `Qed`) from one tier to *every* tier. For storeys 0, 1, and 2 the same comparison is carried out up to equality of values: storey 0 does not cover storey 1, and storey 1 does not cover storey 2, with no premises; whether storey 0 covers storey 2 is decided by the premise—under `DecisionsReadBeginnings` it does, under the rule `FindsOrRefutes` it does not (`non_covering_is_not_transitive_without_omniscience`, `src/foundation/TransfiniteTowerAndFloorWidth.v`, 49 `Qed`).
[^6]: The theorem `no_maximal_level` and the summary `process_hierarchy_is_generative_ascent` (in `src/foundation/ProcessHierarchyCore.v`, 5 `Qed`), machine-checked, 0 axioms.
[^7]: `tower_height_is_limit_process` (in `src/foundation/ProcessHierarchyCore.v`, 5 `Qed`): $\omega$ is the limit of the process of storey numbers—an equality by definition; ordinals are formalized as processes, and a limit ordinal is the limit of a sequence-process, not a completed number. The type of ordinal-processes `Ord` with the records `omega_tower` and `epsilon_0` is in `src/foundation/Ordinal.v` (24 `Qed`); the orders `ord_below` and `olt` with the induction `brouwer_transfinite_ind` are in `src/foundation/OrdinalOrders.v` (40 `Qed`); the Cantor normal form below $\varepsilon_0$ (`decreasing_cnf_sequence_terminates`, `goodstein_sequence_terminates`) is in `src/foundation/CantorNormalForm.v` (39 `Qed`). Machine-checked, 0 axioms.
[^8]: `tower_height_unbounded` (in `src/foundation/ProcessHierarchyCore.v`, 5 `Qed`): the storey number exceeds any bound given in advance. 0 axioms.
[^9]: `readings_are_numbered_by_floor_0`: a decision reads a finite beginning of a thread if and only if it is a row of the list `table`; `floor_2_is_listed_by_floor_0`, `floor_3_is_a_thread`—about the case when every decision is of this kind (the premise `DecisionsReadBeginnings` stands in the statement). File `src/foundation/TowerOfFloors.v` (24 `Qed`), 0 axioms.
[^10]: `floor_2_is_not_listed_by_floor_0` (the premise is the rule `FindsOrRefutes`); `the_two_readings_exclude_each_other`; `excluded_middle_and_a_witness_give_the_rule` (`src/foundation/TowerOfFloors.v`, 24 `Qed`). A weaker rule, too, is incompatible with the first condition: `WLPO_rule` answers without a witness whether a thread is silent everywhere, and it builds a decision about a thread that reads no finite beginning (`WLPO_rule_builds_non_beginning_decision`, `decisions_read_beginnings_refutes_WLPO_rule`); under the first condition a map from storey 1 to storey 2 that does not glue distinct threads together gives `WLPO` (`extensional_injection_level1_to_level2_gives_WLPO`; `src/foundation/TransfiniteTowerAndFloorWidth.v`, 49 `Qed`). 0 axioms. Both conditions are premises: the rule is given by the two axioms of the project, and the compatibility of the first condition with the system without axioms is known from models and is not proved here.
[^11]: `the_ascent_passes_omega`, `no_floor_covers_its_limit`, `diagonal_on_every_floor`: the storey `Floor` is defined for every ordinal-process; the storeys with finite numbers are the same as above (`finite_floors_are_levels`, `src/foundation/TowerOfFloors.v`, 24 `Qed`). Further on, non-covering is carried along limit steps (`no_floor_covers_along_lim_below`): storey $\alpha$ does not cover storey $\alpha+\omega$ (`floor_does_not_cover_its_plus_omega`); storey $\omega$ does not cover storey $\omega^\omega$ (`floor_omega_does_not_cover_omega_tower_1`); neither a finite storey nor storey $\omega$ covers storey $\varepsilon_0$ (`no_finite_floor_covers_epsilon_0`, `floor_omega_does_not_cover_epsilon_0`); the summary about $\varepsilon_0$ is `the_ascent_passes_omega_tower_and_epsilon_0` (`src/foundation/TransfiniteTowerAndFloorWidth.v`, 49 `Qed`). This is proved for pairs of storeys joined by limit steps; for every pair $\alpha<\beta$ there is no theorem. Machine-checked, 0 axioms.

---

Part: [[18 Process Hierarchy|Part XVIII. The Process Hierarchy]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/17 Discrete Mathematics Probability Information/07 Uncertainty Principle in Information|Chapter 7. The Uncertainty Principle in Information—Part XVII]] · [[math/Volume/18 Process Hierarchy/02 Depth Equals Rung of Omniscience|Chapter 2. Depth = Rung of Omniscience]] →
