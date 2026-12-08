---
title: "Computability"
description: "Theory of Computation › Computability: Computation as a process: bounded and unbounded halting; The diagonal and the fixed point; The halting problem; Rice's theorem; The uncountability of the Boolean space; The Kolmogorov facet: Berry and Chaitin; Computation and the finitization boundary."
translationOf: "math/computation/computability.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=a5c6f6c1b6" data-mc-css>

A topic of the branch [[math/computation/index|Theory of Computation]]: 7 subtopics. The text is assembled from sections of chapters 15.1, 15.3 and 15.7 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#computation-as-a-process-bounded-and-unbounded-halting" data-router-ignore data-no-popover="true">Computation as a process: bounded and unbounded halting</a><a href="#the-diagonal-and-the-fixed-point" data-router-ignore data-no-popover="true">The diagonal and the fixed point</a><a href="#the-halting-problem" data-router-ignore data-no-popover="true">The halting problem</a><a href="#rices-theorem" data-router-ignore data-no-popover="true">Rice's theorem</a><a href="#the-uncountability-of-the-boolean-space" data-router-ignore data-no-popover="true">The uncountability of the Boolean space</a><a href="#the-kolmogorov-facet-berry-and-chaitin" data-router-ignore data-no-popover="true">The Kolmogorov facet: Berry and Chaitin</a><a href="#computation-and-the-finitization-boundary" data-router-ignore data-no-popover="true">Computation and the finitization boundary</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## Computation as a process: bounded and unbounded halting

### Computation as a Process

*From the volume — [chapter 15.1, this section](<math/Volume/15 Computation and the Finitization Boundary/01 Computation as Finitization.md#computation-as-a-process>).*

*Computation* in ToS is a process with its own E/R/R triad. Its *elements* are configurations (states of the machine). Its *rule* is the ordered *step*: it is precisely the ORDER of steps (L5) that turns a sequence of configurations into a *computation* rather than an arbitrary list. And its *status* is *halting*: whether the result has been reached (this is a status component, not a role—see the analysis in §15.1.6).

The machine is run to a *finite depth* $n$, not “to the end”—this is P4 (“infinity is a property of process, not of object”):

$$
\mathrm{run} 0 c = c, \quad
  \mathrm{run} (n{+}1) c =
    \begin{cases}
      \mathrm{run} n c, & \text{if } c \text{ has already halted at step } n,\\
      \mathrm{step} (\mathrm{run} n c), & \text{otherwise.}
    \end{cases}
$$

Once the result is reached, the configuration becomes a *fixed point* of the further run (halting is absorbing), and the fact of halting itself is *monotone* in the budget: having appeared at step $n$, it persists for all $m\ge n$.[^1] All these facts are constructive: they require neither classical logic nor choice.

To speak of computation as an *object* rather than a set of scattered definitions, our system binds configuration, step, and status into one *arena*—a model of computation as a single record.
[^2]

### The Element Side: Bounded Halting Is Decidable

*From the volume — [chapter 15.1, this section](<math/Volume/15 Computation and the Finitization Boundary/01 Computation as Finitization.md#the-element-side-bounded-halting-is-decidable>).*

Fix a budget $n$. The question “has the configuration halted within $n$ steps?” is

$$
\mathrm{halts\_in} n c \;:=\; \bigl( \mathrm{halted} (\mathrm{run} n c) = \text{true} \bigr),
$$

and it is **decidable**: for any fixed $n$ there is a *constructive Boolean decision*—run $n$ steps and look at the status. This is a *terminating* procedure, and it is 0-axiom.
[^3] This is the *Element* side of computation: finitely actual, computable, observable. A countdown machine from $3$ halts within the budget—a fact checked by direct computation.

It matters *why* bounded halting is decidable: the budget $n$ makes the process *finite* (P4). The decision does not “guess the future”—it only reads the result of a finite run. There is not a shadow of undecidability here: all the difficulty of the part will arise exactly when the budget is removed.

### The Role-Limit Side: Unbounded Halting

*From the volume — [chapter 15.1, this section](<math/Volume/15 Computation and the Finitization Boundary/01 Computation as Finitization.md#the-role-limit-side-unbounded-halting>).*

Let us remove the budget. *Full* halting

$$
\mathrm{halts} c \;:=\; \exists  n,\ \mathrm{halts\_in} n c
$$

is the completion of the run over *all* budgets. The positive case by itself has a finite witness (if the machine has halted within some $n$, then this is an Element); a **role-limit** arises *as a universal recognition problem*—to decide this predicate for *all* configurations at once (in particular, negatively) requires control over all budgets simultaneously. Dually, *divergence* $\mathrm{diverges} c := \forall n,\
\mathrm{halted} (\mathrm{run} n c)=\text{false}$: the result is not reached at any finite depth; halting and divergence are mutually exclusive.

**P4 diagnostics.**  Unbounded halting is *not* an Element object. To take “does it halt at all?” as a decidable Boolean predicate is to *reify a role-limit into an Element*: a category mistake of the same kind as “infinity as a completed object” (Part IV). The honest formulation is “*a role-limit cannot be finitized into an Element decider*,” not “we cannot compute it.” The exact form of this—the absence of a universal halting decider—is given by the *diagonal* (15.3); here we only draw the cut: the *bounded* is an Element, decidable; the *unbounded* is a role-limit. An increment machine without a halting status gives an example of the negative side: every finite run exists, but there is no result at any budget—divergence, a pure role-limit.

### The Finitization Boundary Made Algorithmic

*From the volume — [chapter 15.1, this section](<math/Volume/15 Computation and the Finitization Boundary/01 Computation as Finitization.md#the-finitization-boundary-made-algorithmic>).*

The cut “boundedly decidable / unboundedly a role-limit” is the **finitization boundary of the project** (Element / role-limit), now in computational form:

$$
\begin{gathered}
\text{terminates with a finite witness (within a fixed budget)} \\
  \Longleftrightarrow\quad \text{Element} \quad\Longleftrightarrow\quad \text{decidable at a finite stage}.
\end{gathered}
$$

Precision is essential here: the unbounded predicate $\mathrm{halts} c:=\exists n,\ \mathrm{halts\_in} n c$ *in a concrete case* may have a finite witness $n$ (if the machine has indeed halted)—and then it is an Element; the role-limit arises in the demand for a *total* decider of this predicate for *all* programs, and it is this decider that the diagonal will rule out (15.3). This is the same line that in Part IV divided the rational (a terminating process) from the irrational (a nonterminating one) and, as a general principle, the constructive from the classical. Computation only makes it *algorithmic*: decidability becomes a property of a concrete procedure at a finite stage.

The boundary has two sides, and one arena carries both. The *undecidable* side has one engine—the diagonal (the fixed-point theorem), which yields halting, Rice, Cantor, and Kolmogorov (15.3). The *decidable* side has one criterion—the discriminant of the reduction atlas (15.4). Between them lies the graded ladder of languages (15.2). All of this is assembled into one machine result—“computation is the finitization boundary”: Element decidability on any machine, the role-limit as one diagonal, the root in Lawvere’s theorem.[^4]

**Formalization of the subtopic:** [[math/db/src/cs/ComputationModel.v.md|ComputationModel.v]] · [[math/db/src/cs/HaltingRoleLimit.v.md|HaltingRoleLimit.v]]

## The diagonal and the fixed point

### One Engine: The Fixed Point

*From the volume — [chapter 15.3, this section](<math/Volume/15 Computation and the Finitization Boundary/03 One Diagonal Halting Rice Cantor Kolmogorov.md#one-engine-the-fixed-point>).*

The heart of the part is a claim that at first sight seems out of proportion to its consequences:

> **the key negative results of computation—halting, Rice, Cantor, Kolmogorov—are
> one fixed-point theorem dressed in different costumes.**

There is no universal halting decider; there is no decider of nontrivial semantic properties; the Boolean space of predicates is not enumerable; complexity is uncomputable. In textbooks these are four different proofs. In our system this is *one* engine, and its name is *Lawvere’s theorem*.

Its form is simple. If a map $\varphi\colon A \to (A\to B)$ is *point-surjective* (every function $A\to B$ is $\varphi(a)$ for some $a$), then *every* endomorphism $f\colon B\to B$ has a fixed point:

$$
\varphi\colon A \to (A\to B)\ \text{point-surjective}
  \quad\Longrightarrow\quad
  \forall  f\colon B\to B,\ \exists  b,\ f(b)=b .
$$

The contrapositive is the working tool: *if some $f$ has NO fixed point, there can be no point-surjection*. And the simplest endomorphism without a fixed point is Boolean negation:

$$
\forall  b\in\BB\colon\quad b \neq \negb b .
$$

This single fact is the seed of *every* diagonal below. Each time, the diagonal object is built so as to become a fixed point of negation—and there is none; the contradiction closes off the decider.[^5]

This is the **first master structure of the part**: *undecidability is one fixed-point theorem*. Below are its four faces; the mirror, *positive* master structure (one discriminant) awaits in 15.4.

### One Diagonal, Four Faces (and Beyond)

*From the volume — [chapter 15.3, this section](<math/Volume/15 Computation and the Finitization Boundary/03 One Diagonal Halting Rice Cantor Kolmogorov.md#one-diagonal-four-faces-and-beyond>).*

Let us gather the faces into one. All four are particular cases of one engine (`diagonal_defeats_decider`), rooted in Lawvere’s theorem:

| **Face** | **Role-limit (ruled out by the diagonal)** | **Machine anchor** |
|---|---|---|
| program | a total halting decider | `no_halting_decider` |
| set | a surjection $A\to(A\to\BB)$ (Cantor) | `cantor_no_surjection` |
| semantics | a decider of a nontrivial property (Rice) | `rice_role_limit` |
| complexity | a decider of the complexity criterion (Berry / Chaitin) | `kolmogorov_role_limit_drawn` |

*Element contrast (number):* the discriminant `rational_split` is *decidable* (`discriminant_element_drawn`)—a bridge to 15.4.

These faces are assembled into one machine result: number (Element), program, set, and complexity are *one* boundary, four faces, a single engine $b\neq\negb b$.[^6] The *decidable* face (number, the discriminant) deliberately stands in the same theorem—it is the very mirror that 15.4 unfolds.

**Faces beyond the four.**  “And beyond” means *the same diagonal scheme* extended to the classical *paradoxes*, not new faces in the capstone of this chapter (it gathers exactly four CS faces, `one_boundary_four_faces`): there is no universal set (Russell), there is no truth predicate (Tarski), the “liar” and “Grelling” are impossible. This is the same diagonal over Prop (the twin $(\neg P)\neq P$ instead of $b\neq\negb b$), with *its own* machine proofs in separate files.[^7] Thus the diagonal unites not only uncomputability but also the paradoxes of reasoning—a bridge to the taxonomy of paradoxes of the Architecture of Reasoning.

**Formalization of the subtopic:** [[math/db/src/cs/LawvereFixedPoint.v.md|LawvereFixedPoint.v]] · [[math/db/src/cs/RussellViaLawvere.v.md|RussellViaLawvere.v]] · [[math/db/src/cs/TarskiUndefinability.v.md|TarskiUndefinability.v]]

## The halting problem

### The Program: There Is No Universal Halting Decider

*From the volume — [chapter 15.3, this section](<math/Volume/15 Computation and the Finitization Boundary/03 One Diagonal Halting Rice Cantor Kolmogorov.md#the-program-there-is-no-universal-halting-decider>).*

Suppose the contrary—there is a *total* decider $D(p,q)$ answering “yes / no” to the question “does the program $p$ halt on the input $q$?” Let us build a *diagonal* program $\Delta$: on the input $p$ it asks $D(p,p)$ and does the *opposite*—it halts exactly when $D$ says “will not halt”:

$$
\Delta(p)\ \text{halts}\quad\iff\quad D(p,p)=\mathrm{false}.
$$

Let us substitute $\Delta$ into itself. We obtain $\Delta(\Delta)\ \text{halts}\iff\Delta(\Delta)\ \text{does not
halt}$—exactly the sought fixed point of negation, which does not exist. Hence a total decider $D$ does not exist.[^8]

Let us compare with 15.1. There *bounded* halting was decidable (Element). What is ruled out here is a *total* decider “for all programs at once,” not a separate run. The diagonal rules out precisely the *reification* of a role-limit into an Element decider: not “we failed to compute,” but “there is no such Element object.”

**Formalization of the subtopic:** [[math/db/src/cs/HaltingRoleLimit.v.md|HaltingRoleLimit.v]]

## Rice's theorem

### Semantics: There Is No Decider of Nontrivial Properties (Rice)

*From the volume — [chapter 15.3, this section](<math/Volume/15 Computation and the Finitization Boundary/03 One Diagonal Halting Rice Cantor Kolmogorov.md#semantics-there-is-no-decider-of-nontrivial-properties-rice>).*

The third face concerns the *meaning* of a program, not its text. *Trivial* semantic properties (always true or always false) are decidable—this is the Element side. But any *nontrivial* semantic property (one that depends only on the computed function and is neither always true nor always false) has *no* decider: from a candidate decider a self-negating witness is built—a program whose property contradicts the verdict—and the same diagonal engine closes off the decider.[^9]

Rice is “halting in general form”: not only halting, but *any* nontrivial property of behavior cannot be finitized into a total decider. The boundary is the same: the trivial (degenerate) is an Element; the substantively semantic is a role-limit.

**Formalization of the subtopic:** [[math/db/src/cs/RiceRoleLimit.v.md|RiceRoleLimit.v]]

## The uncountability of the Boolean space

### The Set: The Boolean Space Is Not Enumerable (Cantor)

*From the volume — [chapter 15.3, this section](<math/Volume/15 Computation and the Finitization Boundary/03 One Diagonal Halting Rice Cantor Kolmogorov.md#the-set-the-boolean-space-is-not-enumerable-cantor>).*

The same construction over sets. No $g\colon A \to (A\to\BB)$ is surjective: the predicate

$$
d(a) := \negb \bigl(g(a)(a)\bigr)
  \quad\text{differs from every } g(a)\ \text{at the point } a,
$$

since $d(a)=\negb(g(a)(a))\neq g(a)(a)$. Hence $d$ is none of the $g(a)$—there is no enumeration of all predicates $A\to\BB$. This is again $b\neq\negb b$, now along the diagonal $a\mapsto g(a)(a)$.[^10]

**The most important distinction (an honest price).**  This diagonal—over the space of *Boolean predicates* $A\to\BB$—is fully **constructive**: neither the Law of Excluded Middle, nor choice, nor a single axiom. The uncountability of the interval is proved without assumptions in the same way—both over binary processes and in the trisection version over $[0,1]$. But the statement about the *structure* of the completed continuum—the dichotomy “at most countable or contains a perfect subset”—is a *different and stronger* one: it rests on the classical layer (L3, classic) together with L4 and lives separately. Our system does *not mix* them: the diagonal is 0-axiom, while the classification of the completed side pays the classical price.[^11]

**Formalization of the subtopic:** [[math/db/src/ProcessContinuumHypothesis.v.md|ProcessContinuumHypothesis.v]] · [[math/db/src/ProcessDiagonal.v.md|ProcessDiagonal.v]] · [[math/db/src/ShrinkingIntervals_ERR.v.md|ShrinkingIntervals_ERR.v]]

## The Kolmogorov facet: Berry and Chaitin

### Complexity: The Kolmogorov Face (Berry/Chaitin)

*From the volume — [chapter 15.3, this section](<math/Volume/15 Computation and the Finitization Boundary/03 One Diagonal Halting Rice Cantor Kolmogorov.md#complexity-the-kolmogorov-face-berrychaitin>).*

The fourth face is the *complexity* of an object (its shortest description). Like halting, it has two sides. The *Element side* is incompressibility *by counting*: for any budget $n$ there are *finitely* many short programs, so some object is not described within $n$—the pure pigeonhole, 0 axioms. The *role-limit side* is a total decider of the *criterion* of complexity (a model-relative $K$-oracle): when the model admits the self-negating Berry / Chaitin witness (“the least number not describable in fewer than $k$ symbols”—which has just described itself), that decider is ruled out by *the same* diagonal.[^12]

**The honest domain.**  Kolmogorov’s $K$ here is *model-relative*: full invariance of $K$ under the choice of machine is NOT claimed (that lies beyond the boundary of what is formalized). The statement is exact: for a fixed model of description, a total decider of the complexity criterion is a role-limit defeated by *the same* $ b\neq\negb b$ as halting and Cantor. Kolmogorov is the *fourth* face.

**Formalization of the subtopic:** [[math/db/src/cs/KolmogorovRoleLimit.v.md|KolmogorovRoleLimit.v]]

## Computation and the finitization boundary

### One Boundary, Both Sides

*From the volume — [chapter 15.7, this section](<math/Volume/15 Computation and the Finitization Boundary/07 Synthesis One Diagonal One Discriminant.md#one-boundary-both-sides>).*

The part has gone through six chapters but has described *one* thing: the finitization boundary made algorithmic. Let us take it in at one glance.

- **Is it possible?** (15.1, 15.3) The central cut: the bounded is an Element, decidable; the unbounded *as a universal recognition problem* is a role-limit. The negative side is held by *one diagonal*: negation has no fixed point, so there is no total decider (of halting, semantics, enumeration, complexity).
- **How to finitize?** (15.2, 15.4, 15.5) The positive side is held by *one discriminant* (perfect square ${}\Rightarrow$ decidable); the reduction atlas reduces many engines to it, the Chomsky ladder grades memory, and fuel ${}+{}$ type safety fold the infinite reduction into a safe finite run.
- **How much does it cost?** (15.6) On the positive side there remains the *price*—a metric of the finitized process; $\mathrm{P}$ vs $\mathrm{NP}$ is posed, not solved.

Not six topics but **one boundary under three angles**: whether, how, and at what cost. And it has two *master structures*—the diagonal and the discriminant—while price is the measure of distance within its positive side.

### The Capstone: Computation = the Finitization Boundary

*From the volume — [chapter 15.7, this section](<math/Volume/15 Computation and the Finitization Boundary/07 Synthesis One Diagonal One Discriminant.md#the-capstone-computation--the-finitization-boundary>).*

All of this is assembled into *one* theorem. Its three conjuncts are exactly the three sides of the picture:

- (1) *Element*: bounded halting is **decidable on any machine** (on the arena of the P4-finite run);
- (2) *one diagonal, four faces*: number (the discriminant) is Element-drawn; program / set / complexity are role-limit-drawn;
- (3) *the root* is the fixed point (Lawvere’s theorem), the common engine of all the faces.

Note: *both* master structures are represented already *within conjunct (2)*: the diagonal through the role-limit faces, the discriminant through `ElementDrawn rational_split`; the full reduction atlas unfolds this discriminant face as a separate layer. That is, “diagonal $\oplus$ discriminant—one boundary” is literally *one conjunction*, not a metaphor.[^13]

This is the thesis of the part: *computation is the finitization boundary made algorithmic*—one arena carries both sides.

### The Map of Boundaries of the Part

*From the volume — [chapter 15.7, this section](<math/Volume/15 Computation and the Finitization Boundary/07 Synthesis One Diagonal One Discriminant.md#the-map-of-boundaries-of-the-part>).*

Where exactly the honest tiers run—just as in the finales of the previous parts.

**0 axioms (dominant).**  The diagonal side (halting, Rice, Cantor over Boolean predicates, Kolmogorov ${}+{}$ the Lawvere root); Element decidability (bounded halting, regular languages, the discriminant atlas, choice without AC); type safety ${}+{}$ fuel; the complexity framework. Everything is machine-checked and 0-axiom.

**classic (L3)${}+{}$L4 — only one face.**  *The dichotomy of the completed continuum*—“at most countable or contains a perfect subset” (a separate, stronger layer; cf. Part IV). The contrast is the point: halting, Cantor-over-predicates, and the uncountability of the interval itself do *not* require classic—the Element side is constructive.

**Zero domain axioms.**  As in Part XIV: not a single subject-matter axiom. The logical price appears only in the layer of the completed continuum (Part IV), not in the computational core of XV.

**Honest non-results and horizons.**  $\mathrm{P}$ vs $\mathrm{NP}$ is a posing, not a solution. Halting / Rice: we prove *un*decidability (and only for a self-applicable language, as a hypothesis, not for all systems). A closed decision procedure of *general degree* is a horizon, not a single procedure. Kolmogorov’s $K$ is model-relative (invariance under the machine is not claimed). Complexity theory is an applied metric and is not retold.

### Bridges

*From the volume — [chapter 15.7, this section](<math/Volume/15 Computation and the Finitization Boundary/07 Synthesis One Diagonal One Discriminant.md#bridges>).*

**To Part XVII (the discrete, probability, information).**  The Kolmogorov face (15.3) is a bridge to Shannon: information as a structural quantity, $K$ its model-relative, uncomputable limit. The dyadic / trit representation and counting estimates will continue the finitization line in the informational arena.

**To physics (quantum computation).**  The same Element / role-limit cut applies to quantum processes: a finite circuit depth is an Element, the idealized limit is a role-limit.

**To Part IV (uncountability).**  The ring closes: the uncountability of the interval is *the same* diagonal as halting and Cantor, and likewise without assumptions. This is *one diagonal pattern*; the classical layer (L3${}+{}$L4) begins in IV one step further—with the dichotomy of the completed continuum.

**To Part XIV (the category).**  Computation is the finitization kernel of the categorical metalanguage: limits-as-processes (P4) and decidability at a finite stage are its algorithmic face.

### What the Part Has Established

*From the volume — [chapter 15.7, this section](<math/Volume/15 Computation and the Finitization Boundary/07 Synthesis One Diagonal One Discriminant.md#what-the-part-has-established>).*

Part XV has given computation a home in our system. The thesis: *computation is the finitization boundary made algorithmic*. Two master structures—**one diagonal** (undecidability as a fixed point) and **one discriminant** (decidability as a perfect square)—the positive face of fuel and type safety, price as a metric; everything is assembled into one capstone and is 0-axiom, except for the honestly set-apart uncountability of the continuum.

And the flagship of the part, worth taking away:

> **undecidability is one diagonal; decidability is one discriminant; and these are two sides of one
> finitization boundary.**

What is not proved is named honestly ($\mathrm{P}$ vs $\mathrm{NP}$, the general degree, the invariance of $K$). The part is closed; next come Part XVI (function as process) and Part XVII, where the same boundary arises in the discrete, the probabilistic, and the informational.

**Formalization of the subtopic:** [[math/db/src/ProcessContinuumHypothesis.v.md|ProcessContinuumHypothesis.v]] · [[math/db/src/ShrinkingIntervals_ERR.v.md|ShrinkingIntervals_ERR.v]]

## Formalization of the Topic

10 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/computability|formalization database]].

[[math/db/src/cs/ComputationModel.v.md|ComputationModel.v]] · [[math/db/src/cs/HaltingRoleLimit.v.md|HaltingRoleLimit.v]] · [[math/db/src/cs/KolmogorovRoleLimit.v.md|KolmogorovRoleLimit.v]] · [[math/db/src/cs/LawvereFixedPoint.v.md|LawvereFixedPoint.v]] · [[math/db/src/cs/RiceRoleLimit.v.md|RiceRoleLimit.v]] · [[math/db/src/cs/RussellViaLawvere.v.md|RussellViaLawvere.v]] · [[math/db/src/cs/TarskiUndefinability.v.md|TarskiUndefinability.v]] · [[math/db/src/ProcessContinuumHypothesis.v.md|ProcessContinuumHypothesis.v]] · [[math/db/src/ProcessDiagonal.v.md|ProcessDiagonal.v]] · [[math/db/src/ShrinkingIntervals_ERR.v.md|ShrinkingIntervals_ERR.v]]

<script src="/math/db/assets/math-cards.js?v=4c7eb58b5b" data-mc-boot></script>

---

[^1]: `src/cs/HaltingRoleLimit.v` (13 Qed, 0 Admitted, **0 axioms**): `run`, `run_absorb` (absorption), `halts_in_mono` (monotonicity in the budget), `halts_not_diverges` (the mutual exclusion of halting and divergence).
[^2]: `src/cs/ComputationModel.v` (3 Qed, **0 axioms**): `Record CompModel` (configurations ${}+{}$ step ${}+{}$ status), `cm_halts_in`, `cm_halts`; a concrete inhabitant of the arena is the countdown machine (`countdown`).
[^3]: `HaltingRoleLimit.v`: `bounded_halting_decidable`, the decidability $\{\mathrm{halts\_in} n c\}+\{\neg \mathrm{halts\_in} n c\}$; the same decidability on the arena is `ComputationModel.cm_bounded_decidable`.
[^4]: `ComputationModel.computation_is_finitization_boundary`: the conjunction of (1) bounded halting is decidable on any machine; (2) one diagonal in four faces; (3) the root is `lawvere_fixed_point`. **0 axioms**. Here it serves as an *orienting* synthesis; it is unfolded in detail in the finale, 15.7.
[^5]: `src/cs/LawvereFixedPoint.v` (**0 axioms**): `point_surjective`, `lawvere_fixed_point`; the theorem `cs_diagonals_are_lawvere` formally assembles the root—`lawvere_fixed_point`, `negb_no_fixpoint`, and the Cantor face; halting / Rice / Kolmogorov use the same $\negb$ engine via `diagonal_defeats_decider`. The seed is `HaltingRoleLimit.negb_no_fixpoint` ($b\neq\negb b$). The universal engine is `src/cs/BoundaryDecidability.diagonal_defeats_decider`: if against every decider there is a self-negating witness, the criterion is role-limit-drawn.
[^6]: The formal capstone of the section is `src/cs/ KolmogorovRoleLimit. one_boundary_four_faces`; it extends `BoundaryDecidability. one_boundary_three_faces`; **0 axioms**.
[^7]: `src/cs/RussellViaLawvere.v` (`russell_no_universal_set`, `liar`, `grelling`, `paradoxes_one_diagonal`; the seed is `not_no_fixpoint`: $(\neg P)\neq P$); `src/cs/TarskiUndefinability.v` (`tarski_no_truth_predicate`, `tarski_from_lawvere`). **0 axioms**.
[^8]: `src/cs/HaltingRoleLimit.v` (**0 axioms**): `no_halting_decider` (there is no decider of self-application under self-programmability, `SelfProgrammable`), `no_total_halting_oracle`. The Element twin is `bounded_halting_decidable` from 15.1.
[^9]: `src/cs/RiceRoleLimit.v` (**0 axioms**): `trivial_property_element_drawn` (the trivial is an Element, decidable), `RiceDiagonal` and `rice_diagonal_exists` (the self-negating witness), `rice_role_limit`, `rice_no_semantic_decider`.
[^10]: `src/cs/HaltingRoleLimit.cantor_no_surjection` (**0 axioms**); as a particular case of Lawvere: `LawvereFixedPoint.cantor_via_lawvere`, `nat_fun_not_enumerable`.
[^11]: Uncountability is `ProcessDiagonal.binary_processes_not_enumerable` and `ShrinkingIntervals_ERR.unit_interval_uncountable_trisect_v2`: 0 axioms (`Print Assumptions`: “Closed under the global context”). The dichotomy of the completed side is `ProcessContinuumHypothesis.process_continuum_hypothesis`: the layer L3 (classic)${}+{}$L4, separate and stronger (cf. Part IV). The contrast is honest: `cantor_no_surjection` and halting do NOT require classic—this is what “the Element side is constructive” means.
[^12]: `src/cs/KolmogorovRoleLimit.v` (**0 axioms**): `incompressible_exists` (Element / counting: for a budget $n$ there is an indescribable object), `kolmogorov_role_limit_drawn` proves the role-limit character of the criterion `Complex` under the Berry / Chaitin diagonal (a particular case of `diagonal_defeats_decider`); this is *not* a theorem on the invariance of $K$ and not a universal machine in full generality.
[^13]: Machine-checked, **0 axioms**: `src/cs/ComputationModel.computation_is_finitization_boundary`, the conjunction of (1) `cm_bounded_decidable` (bounded halting is decidable on any `CompModel`); (2) `one_boundary_four_faces`; (3) `lawvere_fixed_point`.
