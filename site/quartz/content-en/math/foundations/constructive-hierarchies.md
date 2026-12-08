---
title: "Constructive Mathematics and Hierarchies"
description: "Foundations of Mathematics › Constructive Mathematics and Hierarchies: The tower of role-types; The ladder of omniscience: LPO; The determinacy of games; Hierarchy as a process."
translationOf: "math/foundations/constructive-hierarchies.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=ff19423258" data-mc-css>

A topic of the branch [[math/foundations/index|Foundations of Mathematics]]: 4 subtopics. The text is assembled from sections of chapters 10.6, 18.1, 18.2, 18.3 and 18.5 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#the-tower-of-role-types" data-router-ignore data-no-popover="true">The tower of role-types</a><a href="#the-ladder-of-omniscience-lpo" data-router-ignore data-no-popover="true">The ladder of omniscience: LPO</a><a href="#the-determinacy-of-games" data-router-ignore data-no-popover="true">The determinacy of games</a><a href="#hierarchy-as-a-process" data-router-ignore data-no-popover="true">Hierarchy as a process</a><a href="#err-analysis" data-router-ignore data-no-popover="true">E/R/R Analysis</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## The tower of role-types

### The Tower of Role-Types

*From the volume — [chapter 18.1, this section](<math/Volume/18 Process Hierarchy/01 Ascending Tower of Role Types.md#the-tower-of-role-types>).*

Let us take the basic role of the volume—the role of a *predicate over a countable carrier*, a function $ℕ\to\{\text{yes},\text{no}\}$. This is the same role through which uncountability entered Part IV. Let us set it in tiers.

**The zeroth storey** is the countable carrier itself: the natural number series $ℕ$. (In the code of the foundation the tier is counted from zero—a technical convention of the instrument; for us $ℕ$ is the primary carrier, and one is primary[^1].)

**Storey $k+1$** is the space of predicates over storey $k$: functions $(\text{storey } k)\to\{\text{yes},\text{no}\}$. This is the same role $ℕ\to\{\cdots\}$ *raised by a tier*: instead of predicates about numbers, predicates about predicates, and so on. Each next storey is a space of *decision-processes* over the one below.

| **Storey** | **What it is** | **Role** |
|---|---|---|
| $0$ | the carrier $ℕ$ | basic elements |
| $1$ | predicates over $ℕ$ (the role $ℕ\to\{\text{yes},\text{no}\}$) | decision-processes about numbers |
| $2$ | predicates over storey $1$ | decisions about decisions |
| $\;\vdots$ | $\;\vdots$ | $\;\vdots$ |
| $k+1$ | predicates over storey $k$ | decisions over storey $k$ |

The tower is *cumulative and processual*: each storey is finitely constructible at its stage—its point (a predicate) is a process-thread that gives “yes/no” on request—and no storey is a completed set-object. This is essential: we build *tiers of roles*, not nested ready sets.

### The Diagonal on Every Storey: Strict Ascent

*From the volume — [chapter 18.1, this section](<math/Volume/18 Process Hierarchy/01 Ascending Tower of Role Types.md#the-diagonal-on-every-storey-strict-ascent>).*

The tower does not merely stretch upward—it grows *strictly*: each next storey is richer than the previous one, and this is proved by a *diagonal* on every tier.

> *No map from storey $n$ to storey $n+1$ covers it entirely.*

The proof is the same Cantor diagonal, raised by a tier. Let $f$ assign to each point of storey $n$ a predicate of storey $n+1$. We build the predicate $g(x)=\neg \bigl(f(x)\bigr)(x)$—“the negation of what $f$ of $x$ says about $x$ itself.” Then $g$ coincides with no $f(x)$: they differ at the point $x$. Hence $f$ is not surjective, and storey $n+1$ is strictly *wider* than storey $n$[^2].

For $n=0$ this is exactly the familiar fact: *there is no enumerator* $ℕ\to(ℕ\to\{\cdots\})$, the very core of uncountability from Part IV. What is new here is that the same diagonal works *on every storey*, and therefore the tower grows without stopping: the ascent does not run out of breath at the first step.

### No Top: A Generative Structure

*From the volume — [chapter 18.1, this section](<math/Volume/18 Process Hierarchy/01 Ascending Tower of Role Types.md#no-top-a-generative-structure>).*

From the diagonal on every storey it follows at once that the tower *has no top storey*: above any storey $n$ there is a strictly larger one, not covered surjectively from below[^3].

This is the same feature as that of $\overline{ℚ}$ in Part XI (no maximal storey of roots) and of the manifold-process in Part XII (no completing chart): the structure is *generative*, not fully built. To ask “what is the top storey of the tower?” is to demand that a generative process be a completed object; there is no such storey, and the reason is not our weakness but the very arrangement of the ascent.

*The tower of role-types is generative in exactly the same way as $\overline{ℚ}$ and the manifold: above anything reached there is one more, and there is no top.*

## The ladder of omniscience: LPO

### The Zeroth Storey: Decidability without Omniscience

*From the volume — [chapter 18.2, this section](<math/Volume/18 Process Hierarchy/02 Depth Equals Rung of Omniscience.md#the-zeroth-storey-decidability-without-omniscience>).*

The zeroth storey is the carrier ℕ. Here the question of the equality of two elements is *decidable*: for any $m,n$ one can establish in finitely many steps whether they are equal or not[^4]. No omniscience is required: the answer is given by a finite procedure, a pure Element. This is rung 0—the base of the ladder, the Element side of the finitization boundary.

It is essential that decidability here is *not* postulated but simply is: natural numbers are compared by a finite process. Everything that lies on the zeroth storey is free of completed infinity by its very arrangement.

### The Storey of Predicates Is Exactly LPO

*From the volume — [chapter 18.2, this section](<math/Volume/18 Process Hierarchy/02 Depth Equals Rung of Omniscience.md#the-storey-of-predicates-is-exactly-lpo>).*

Let us go up one storey: predicates over ℕ are Boolean threads $g:ℕ\to\{\text{yes},\text{no}\}$. Of such a thread it is natural to ask: *does it ever fire, or does it never fire?* That is:

$$
\bigl(\exists n:\ g(n)=\text{yes}\bigr)\quad\text{or}\quad
  \bigl(\forall n:\ g(n)=\text{no}\bigr).
$$

This is not an innocent question. To answer “never,” one must *survey the whole infinite process* of the thread—that is, complete infinity. The statement that this question always has an answer bears a name: the *limited principle of omniscience* (LPO).

*The question of the storey of predicates—“fires or never”—is exactly LPO.*

And this is not an analogy but an *identity*: the ability to decide the question on this storey is *equivalent* to LPO—no more and no less[^5]. Thus storey 1 receives an exact rung: $\Sigma^0_1$-omniscience, exactly one step of completed infinity above the decidable base.

Here the ontology of the finitization boundary is visible in miniature. “Fires somewhere” is a *terminating* search (the stage is found—stop: an Element). “Never fires” is a *non-terminating* process, a role-limit: no finite stage confirms it. LPO is precisely the demand to decide *which* of the two roles the thread has—and this is already a demand concerning one completed infinity.

### The Ladder of Omniscience

*From the volume — [chapter 18.2, this section](<math/Volume/18 Process Hierarchy/02 Depth Equals Rung of Omniscience.md#the-ladder-of-omniscience>).*

Storey 1 gives the first nontrivial rung, but not the only one. Beyond it there are finer and stronger principles, and they line up into a *ladder* ordered by *how much* completed infinity the question requires (by quantifier depth):

$$
\text{LLPO}\ \prec\ \text{WLPO}\ \prec\ \text{LPO}\ \prec\ \text{LPO}_\omega .
$$

LLPO is an ultra-weak fork principle (“if two events cannot both fire, then one of them never fires”); WLPO decides the truth-value of “never” without a witness; LPO is our storey 1, a decision with a witness; and $\text{LPO}_\omega$ is the *cascade* rung: “do infinitely many threads fire, or only finitely many”—the boundary of boundaries.

The ascending implications are proved: a higher rung implies a lower one[^6]. In particular, the cascade is strictly more demanding than a single question: $\text{LPO}_\omega\to\text{LPO}$ is proved directly[^7]. Thus the ladder grades the role-limit side: the higher up the tower a question rises, the higher its rung of omniscience.

### The Gradation Is Constructive (and Visible Only through P4)

*From the volume — [chapter 18.2, this section](<math/Volume/18 Process Hierarchy/02 Depth Equals Rung of Omniscience.md#the-gradation-is-constructive-and-visible-only-through-p4>).*

Now for the observation for the sake of which the chapter was written.

Take the Law of Excluded Middle. Under it the question of storey 1 is decided *for free*: “either the thread fires somewhere, or it does not” is simply an instance of “either $A$ or not $A$”[^8]. The same holds higher up the ladder: classically *all* the rungs hold. Hence, under the Law of Excluded Middle, *the ladder is flat*—all the principles are theorems, and there is no depth.

*The depth of the storeys is visible only without the Law of Excluded Middle. This is a constructive, P4 phenomenon: classical logic does not distinguish it.*

This is the exact sense in which “the P4 optics is finer than the classical one.” It is neither a new theorem nor a dispute with classical mathematics; it is a known meta-fact—*classically flat, constructively graded*—made explicit by machine. For us it matters in principle: *the depth of the process hierarchy is a property of processes, readable only by a processual view*. Whoever accepts completed infinity for free (through the Law of Excluded Middle) does not see that different storeys require different measures of it—for them everything is already completed. P4, by declining completedness for free, makes the measure visible.

**Formalization of the subtopic:** [[math/db/src/foundation/HierarchyDepthLadder.v.md|HierarchyDepthLadder.v]] · [[math/db/src/foundation/RoleLimitLadder.v.md|RoleLimitLadder.v]]

## The determinacy of games

### The Lowest Rung: Backward Induction without an Oracle

*From the volume — [chapter 18.3, this section](<math/Volume/18 Process Hierarchy/03 Determinacy Up the Hierarchy.md#the-lowest-rung-backward-induction-without-an-oracle>).*

Let us begin with a finite game—a finite tree of positions in which at every leaf it is known whether the one to move wins. The outcome for “the one to move” is computed by *backward induction*: a position is won if there is a move after which the opponent loses. This is a *total computable function* on a finite tree—the answer always exists and is obtained by finite computation[^9].

*On a finite tree determinacy is rung 0: pure backward induction, without any completed tower and without an oracle.*

No hierarchy of power sets arises here: a finite game is the Element side of the finitization boundary. The completed tower one might have expected *was not needed*.

### The Step to the Infinite Is LPO Again

*From the volume — [chapter 18.3, this section](<math/Volume/18 Process Hierarchy/03 Determinacy Up the Hierarchy.md#the-step-to-the-infinite-is-lpo-again>).*

Now let us raise the game to an infinite horizon. We present an open game as a *process of finite truncations*: at horizon $K$ the game is cut down to a finite tree, and its winner is decided by backward induction (rung 0, without an oracle). We obtain an *outcome thread*: at each stage, “does player I win the game truncated at $K$.”

Let us ask about the whole game: *will player I ever win*—that is, does the outcome thread fire at some stage, or does it never fire? But this is *exactly* the question of storey 1 from Chapter 2—“fires or never”—and it is LPO.

And the equality here is complete: the outcome dichotomy *for all* such games is equivalent to LPO—for every Boolean thread is the outcome thread of a suitable game (a game consisting of leaves alone)[^10].

Here is the exact localization for the sake of which the chapter was written:

*The finite rungs of determinacy are free (backward induction, without an oracle); all the “infinity” gathers in **one** step—stitching the truncations into an infinite game—and this step is exactly the LPO rung.*

Nonconstructivity, then, enters the ascent not as a solid wall but *at one point*, and the point is named—the LPO rung. Let us stress: we do *not postulate* it—the theorem is an equivalence (the step and LPO are one and the same), and we only name the rung where the Law of Excluded Middle would be needed. And, like every rung (Chapter 2), it collapses classically: the Law of Excluded Middle decides the outcome dichotomy for every game[^11]—the depth of this step is visible only under P4.

### An Ascent, Not a Wall

*From the volume — [chapter 18.3, this section](<math/Volume/18 Process Hierarchy/03 Determinacy Up the Hierarchy.md#an-ascent-not-a-wall>).*

Let us assemble the picture. The rungs of determinacy are indexed by an ordinal-process: their height is the same $\omega=\mathrm{OLim}$ as that of the tower of Chapter 1[^12], and the ascent is *generative*—there is no maximal rung. The chapter’s summary theorem gathers this into one statement: the finite rung is decidable without an oracle, the open rung is LPO and collapses classically, and the index is an ordinal-process[^13].

What lies above the open rung—the full strategic determinacy of open games and Martin’s Borel tower with its proof-theoretic strength—remains a *horizon*. But this horizon is *not a wall*: it is a *graded ascent* on which we know exactly how far we have climbed (rung 0 is free, rung 1 is LPO), and above lies an open path, not a locked door.

*The “wall” of determinacy has turned out to be an ascent: the reachable bottom is reached as a process, nonconstructivity is localized in one rung, and the height is honestly declared a horizon.*

### What Else Is Provable without Choice: wqo and Finite Determinacy

*From the volume — [chapter 10.6, this section](<math/Volume/10 Set Theory without the Axiom of Choice/06 Synthesis What Is Provable without Choice and Map of Boundaries.md#what-else-is-provable-without-choice-wqo-and-finite-determinacy>).*

Besides the core (countability, the diagonal, Schröder–Bernstein, Cantor), the `settheory/` cluster carries out some “higher” results without choice as well. *Higman’s lemma*: lists over a finite alphabet form a well-quasi-ordering (wqo)—proved for concrete alphabets (one-letter, Boolean, $ℕ$) with Dickson’s lemma at the base.[^14] *Kruskal’s theorem*: finite trees are wqo under homeomorphic embedding—proved for concrete families (chains, forks, growing sequences, trees of depth $\le 1$).[^15] *Cantor–Bendixson*: the derivative of a closed set as a process; the $\omega$-limit is the perfect kernel.[^16] And the *determinacy of finite games* (Zermelo, 1913): every finite game is determined.[^17]

The honest measure is the same everywhere. These results are classically considered “high” (the full Kruskal theorem has great ordinal strength); ToS carries out their *constructive cores for concrete families* without choice—but *not* in full generality. This is what leads to the map of boundaries.

*Without choice, the wqo results (Higman, Kruskal—for concrete families) and finite (Zermelo) determinacy are provable too. These are the constructive cores of “high” theorems, not their full generality.*

**Formalization of the subtopic:** [[math/db/src/foundation/DeterminacyAscent.v.md|DeterminacyAscent.v]] · [[math/db/src/foundation/FiniteGameDeterminacy.v.md|FiniteGameDeterminacy.v]] · [[math/db/src/foundation/RoleLimitLadder.v.md|RoleLimitLadder.v]] · [[math/db/src/settheory/BorelDeterminacy.v.md|BorelDeterminacy.v]] · [[math/db/src/settheory/CantorBendixsonFull.v.md|CantorBendixsonFull.v]] · [[math/db/src/settheory/FiniteTreeEmbedding.v.md|FiniteTreeEmbedding.v]] · [[math/db/src/settheory/HigmanLemma.v.md|HigmanLemma.v]] · [[math/db/src/settheory/KruskalFull.v.md|KruskalFull.v]] · [[math/db/src/settheory/KruskalTree.v.md|KruskalTree.v]] · [[math/db/src/settheory/ZermeloDeterminacy.v.md|ZermeloDeterminacy.v]] · [[math/db/src/ToS_Axioms.v.md|ToS_Axioms.v]]

## Hierarchy as a process

### The First Thread: A Single Ordinal-Process Index

*From the volume — [chapter 18.5, this section](<math/Volume/18 Process Hierarchy/05 Synthesis the Hierarchy Is a Process.md#the-first-thread-a-single-ordinal-process-index>).*

The tower of role-types (Chapter 1) is indexed by the height $\omega$, given as the limit of a process. The ascent of determinacy (Chapter 3) is indexed by its rungs—and their height is *the same* $\omega=\mathrm{OLim}$, the limit of the same numbering process[^18]. This is not a coincidence of notation: both structures are generated by *one* rule—“above what is reached, one more stage”—and the limit is taken as a process, not as a completed supremum.

*The first thread: one index runs through the whole ascent—the ordinal-process $\omega$. The height of the hierarchy is not a number but a process; and it is the same process on each of its segments.*

Hence also the common feature of generativity: neither the tower nor the ascent of determinacy has a maximal storey—above anything reached there is a next one. The ascent is one already by its index.

### The Second Thread: One LPO Rung Recurs

*From the volume — [chapter 18.5, this section](<math/Volume/18 Process Hierarchy/05 Synthesis the Hierarchy Is a Process.md#the-second-thread-one-lpo-rung-recurs>).*

The second thread is deeper and more unexpected. Storey 1 of the tower (Chapter 2) corresponded to the LPO rung—the question “fires or never.” The open rung of determinacy (Chapter 3)—the question “will player I ever win”—also turned out to be exactly LPO. This is *one and the same* rung: to decide the question of storey 1 and to decide open determinacy are *equivalent* abilities[^19].

And the same dose of omniscience—LPO—is the $\Sigma^0_1$-“edge” of the method of well-quasi-ordering over the decidable (Chapter 4): where the decidability of the continuations is lost, exactly this rung begins. The depth of the hierarchy, the ascent of determinacy, and the edge of the wqo method are *one ladder of rungs*, not three parallel ones.

*The second thread: one rung of omniscience—LPO—recurs throughout the ascent. These are not different “infinities” in different problems but one dose, entering at one and the same point.*

And, like every rung (Chapter 2), it is constructive: the Law of Excluded Middle collapses it everywhere in the same way. The unity of the rung is also a P4 fact: the classical view, for which everything is already completed, does not see that this is *the very same* dose.

### The Zero-Axiom Base and Localized Nonconstructivity

*From the volume — [chapter 18.5, this section](<math/Volume/18 Process Hierarchy/05 Synthesis the Hierarchy Is a Process.md#the-zero-axiom-base-and-localized-nonconstructivity>).*

Under both threads lies a common ground: *the bottom of the ascent is free of the oracle*. Finite determinacy is computed by backward induction; the well-quasi-ordering of ℕ, by well-founded descent; equality on the zeroth storey is decidable. All of this is 0 axioms, pure processes of the Element side[^20].

Nonconstructivity, for its part, enters *not throughout* but at precisely named rungs—and this is always the one LPO rung, at the step from the finite to the infinite. A sharp picture results: *the whole lower part of the ascent is axiom-free, while completed infinity gathers into one localized dose*, recurring across the structure but nowhere spread out as a wall.

### The Registry of “Former Walls” Updated

*From the volume — [chapter 18.5, this section](<math/Volume/18 Process Hierarchy/05 Synthesis the Hierarchy Is a Process.md#the-registry-of-former-walls-updated>).*

Part X marked out the “high” constructions of set theory with a registry of “former walls” and left the minimal bad sequence and the Borel tower with the status “process form not invoked.” The present part *raises* this status: their lower rungs are built as processes, and both “walls” move to *“partially rolled back”*[^21].

*Of the classical “high” constructions, the only object that P4 genuinely rules out is completed actual infinity itself. The rest is either reached as an operation-role or built as a process; the “walls” have turned out to be ascents.*

This is the demonstration of the strength of the stance: where the familiar packaging sees a blank boundary that demands a completed object, P4 sees a graded ascent in which the reachable is reached and the unreachable is honestly named a horizon.

### The Hierarchy Is a Process

*From the volume — [chapter 18.5, this section](<math/Volume/18 Process Hierarchy/05 Synthesis the Hierarchy Is a Process.md#the-hierarchy-is-a-process>).*

Now the flagship of the part can be stated directly.

*The hierarchy is a process.*

The role-limit side of the finitization boundary is neither a completed object (the cumulative, Borel, and projective towers as ready sets) nor a blank wall but an *upward ordinal-process ascent of role-types*: generative (without a top), graded by omniscience (depth is visible only under P4), with an axiom-free bottom and nonconstructivity localized in one rung.

This reframing stands in one row with those already traversed in the volume. A real number is a Cauchy process, not a completed object (Part IV). The algebraic closure $\overline{ℚ}$ is a generative tower without a maximal storey (Part XI). A manifold is a process of gluing charts (Part XII). The hierarchy is their set-theoretic sibling: *what classical mathematics thinks of as a completed tower-object is in fact a generative process*.

Let us also speak honestly about the level. The synthesis is the *placement and unification* of the proved stages by two threads, not new “high” theorems; full Kruskal and Borel determinacy remain horizons. The strength of the part lies not in a new summit being taken but in the summit turning out to be *unnecessary*: the content is reached by the ascent, and the completed summit-object was an artifact of the packaging.

## E/R/R Analysis

The E/R/R analysis of chapters 18.1, 18.2, 18.3 and 18.5: this is their home topic — its subtopics take up most of the chapter.

### E/R/R Analysis: The Tower as a System (chapter 18.1)

*From the volume — [chapter 18.1, this section](<math/Volume/18 Process Hierarchy/01 Ascending Tower of Role Types.md#err-analysis-the-tower-as-a-system>).*

The tower of role-types is itself a *system* in the sense of ToS, and it should be analyzed by E/R/R. Epistemically we went from below—from the storeys to the rule of ascent; ontologically the structure is generated in the reverse, generating order: Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** The holding rule is the *rule of ascent*: the next storey is the space of predicates (a role-type) over the previous one, and the diagonal *forces* strict growth (no storey enumerates the next). Adjoining it is the rule of indexing: the height is taken as the *limit of a process* ($\omega$), not as a completed supremum. The rule stands one level above the storeys and generates them one after another.

**Roles (L4).** Each storey is a *role-type over the previous one*—a role assigned by the rule of ascent, not a pre-existing set. The height plays the role of an *ordinal-process*. The diagonal predicate plays the role of the *witness of the ascent*: it is what shows that the role of the next storey does not reduce to the roles of the lower one. The positions are grounded by structure: a “storey” is defined not by its nature but by its relation to the rule—by being the space of decisions over the one below.

**Elements (L1 + P4).** The bearers are finite stages: the points of the storeys, each of which is finitely constructible and is a process-thread (a predicate that answers “yes/no” on request). Actualization under P4 is *finite*: what is actual are the stages and storeys reached by a finite construction; the $\omega$-closure of the tower is *not* actualized as a storey-Element—it is a role-limit. This is what gives the whole tower its processual character.

**Well-formedness check.** Each component falls into exactly one category: the rule of ascent is a Rule, the storey and the height are Roles, the point-stages are Elements; none is assigned to two at once. Self-application, which P1 rules out, does not arise: the rule of ascent stands one level above the storeys and is not one of them—the tower does not contain itself as a storey.

**What the analysis yields.** First, it shows that the question “how large is the hierarchy?” is a confusion of categories: it demands that the process-ascent be a completed Element-object, whereas the hierarchy *is* a process. The correct question is a different one—*how far one can provably climb*; and it is answered rung by rung by the following chapters, not by one completed “all.” Second, the analysis explains why the ascent is constructive: the rule, the storeys, and the height are built without appeal to a completed object, and the demand for completed infinity—if it arises at all—concerns only the *completed* limit, not the ascent itself (Chapter 2 will show that this demand, too, is itself graded).

Thus the line begun by number-as-process (Part III) and the principle P4 (Part IV), and continued by the tower $\overline{ℚ}$ (Part XI) and the manifold-process (Part XII), arrives at the hierarchy: *the role-limit side is an ascending ordinal-process, generative and uncompletable*. In the next chapter we will see that this ascent is also *graded by depth*—that the question on each storey requires a precisely determined measure of “completed infinity,” and that this gradation is visible only under P4.

### E/R/R Analysis: The Ladder as a System (chapter 18.2)

*From the volume — [chapter 18.2, this section](<math/Volume/18 Process Hierarchy/02 Depth Equals Rung of Omniscience.md#err-analysis-the-ladder-as-a-system>).*

The ladder of rungs is itself a *system*, and its analysis by E/R/R—in the generating order Rules $\to$ Roles $\to$ Elements—clarifies what distinguishes “depth” from “width.”

**Rules (L5).** The holding rules are the ascending implications between the rungs (a higher one implies a lower one; proved constructively) and the *collapsing* rule: the Law of Excluded Middle implies every rung. Adjoining them is the boundary of the method: the strictness of the rungs (irreversibility) is *not* established by the rules of this level—it needs a model, and here we stop.

**Roles (L4).** Each rung plays the role of a *measure*: “how much completed infinity the question requires.” The quantifier depth of the question is the index of the rung. The Law of Excluded Middle plays the role of an *oracle* that collapses all the measures into one. The positions are grounded by structure: a rung is defined not by the “nature” of the question but by its relation to the rules—by which implications enter it and leave it.

**Elements (L1 + P4).** The bearers are the Boolean threads $g:ℕ\to\{\cdots\}$ and the finite prefixes that can be surveyed. Under P4 only finite prefixes are actual; the answer “fires” is actualized by a finite stage (an Element), while the answer “never” remains a role-limit—and it is precisely for it that the rung of omniscience is charged.

**Well-formedness check.** Each component is in one category: the implications and the collapse are Rules, the rung-as-measure is a Role, the threads and prefixes are Elements. There is no self-application: the rule that sorts the rungs stands above them and is not one of the rungs.

**What the analysis yields.** It shows that the “depth” of the hierarchy is not a second “width” but a *relation to completed infinity*: a storey is the deeper, the more of it its question requires. And it explains why depth is invisible classically: the oracle L3 equalizes all the measures, erasing the very relation by which depth is measured.

Chapter 1 gave the ascent; this chapter has given its *scale of depth*. In the next chapter the scale will go to work on a concrete problem—the determinacy of games: we will see that nonconstructivity enters the ascent not as a wall but *at one precisely localized point*, and this point is exactly the LPO rung from storey 1.

### E/R/R Analysis: The Ascent of Determinacy as a System (chapter 18.3)

*From the volume — [chapter 18.3, this section](<math/Volume/18 Process Hierarchy/03 Determinacy Up the Hierarchy.md#err-analysis-the-ascent-of-determinacy-as-a-system>).*

Let us analyze the ascent by E/R/R in the generating order Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** The holding rule is *backward induction*: on a finite tree the winner is determined by the move “there is a reply after which the opponent loses.” Adjoining it is the rule of passage to the limit—stitching the finite truncations into an outcome thread—and it is precisely this passage that charges the LPO rung. The third rule is the collapsing one: the Law of Excluded Middle decides the dichotomy for free.

**Roles (L4).** A strategy plays the role of a *process*—a rule leading from a position to a move. The rung plays the role of the *measure of omniscience* of the step (rung 0 for a finite game, LPO for the open horizon). The height of the ascent has the role of an *ordinal-process*.

**Elements (L1 + P4).** The bearers are the finite trees of the truncations and their computable winners. Under P4 the finite truncations are actual; “wins at stage $K$” is a completed search (an Element), while “never wins” is a role-limit, and it is for this that LPO is charged.

**Well-formedness check.** Backward induction, passage-to-the-limit, and the collapse are Rules; the strategy, the rung, and the height are Roles; the finite truncations are Elements; there are no overlaps. There is no self-application: the rule of passage stands above the truncations and is not one of them.

**What the analysis yields.** It shows that “is completed infinity needed for determinacy?” is formulated too coarsely: on the finite rung it is not (backward induction), on the open rung exactly one dose is needed, LPO, and above that lies an honest horizon. The completed tower was packaging, not necessity; what turned out to be necessary is one precisely named rung.

The chapter has given the rollback of one “wall.” In the next chapter the same device is applied to the second—to the minimal bad sequence of Kruskal’s theorem: there too “choice along a completed tower” will turn into a *process over the decidable*, axiom-free.

### E/R/R Analysis: The Hierarchy as a System (chapter 18.5)

*From the volume — [chapter 18.5, this section](<math/Volume/18 Process Hierarchy/05 Synthesis the Hierarchy Is a Process.md#err-analysis-the-hierarchy-as-a-system>).*

Let us analyze by E/R/R not a separate stage now but *the whole ascent* as one system—in the generating order Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** Two holding rules stitch the ascent together: the rule of indexing (“above what is reached, one more stage,” the limit taken as the process $\omega$) and the rule of the rung (the step from the finite to the infinite charges exactly LPO, and the Law of Excluded Middle collapses it in the same way). These two rules are the two threads of the synthesis.

**Roles (L4).** The ascent plays the role of a *process*, not of an object; its height has the role of an ordinal-process; the LPO rung, the role of a single measure of omniscience recurring across the structure. A “former wall” plays the role of a *horizon-ascent*, not of an exclusion.

**Elements (L1 + P4).** The bearers are the finitely reachable stages of all four constructions: the storeys of the tower, the finite truncations of games, the finite segments of descent. Under P4 these are actual; the completed summit-object is not actualized—it is precisely the only object ruled out.

**Well-formedness check.** The rules of indexing and of the rung are Rules; the ascent, the height, the rung, and the horizon are Roles; the finite stages are Elements; there are no overlaps. There is no self-application (P1): the rules stand above the ascent and are not its stages—the hierarchy does not contain itself as a storey. It is precisely this self-non-containment that separates a generative process from the paradoxical “set of all sets.”

**What the analysis yields.** It shows that “how large is the hierarchy” and “does it need completed infinity” are confusions of categories: they demand that the process-ascent be a completed Element-object. The correct questions are *how far one can climb* and *at which rung nonconstructivity enters*—and the part has answered both exactly.

With this the role-limit side receives its process form. The final synthesis of the volume (Part XX) will bring both sides of the finitization boundary together—and now it has something to bring together: not a flat wall but a graded process ascent, built here stage by stage.

## Formalization of the Topic

13 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/constructive-hierarchies|formalization database]].

[[math/db/src/foundation/DeterminacyAscent.v.md|DeterminacyAscent.v]] · [[math/db/src/foundation/FiniteGameDeterminacy.v.md|FiniteGameDeterminacy.v]] · [[math/db/src/foundation/HierarchyDepthLadder.v.md|HierarchyDepthLadder.v]] · [[math/db/src/foundation/ProcessHierarchyCore.v.md|ProcessHierarchyCore.v]] · [[math/db/src/foundation/RoleLimitLadder.v.md|RoleLimitLadder.v]] · [[math/db/src/settheory/BorelDeterminacy.v.md|BorelDeterminacy.v]] · [[math/db/src/settheory/CantorBendixsonFull.v.md|CantorBendixsonFull.v]] · [[math/db/src/settheory/FiniteTreeEmbedding.v.md|FiniteTreeEmbedding.v]] · [[math/db/src/settheory/HigmanLemma.v.md|HigmanLemma.v]] · [[math/db/src/settheory/KruskalFull.v.md|KruskalFull.v]] · [[math/db/src/settheory/KruskalTree.v.md|KruskalTree.v]] · [[math/db/src/settheory/ZermeloDeterminacy.v.md|ZermeloDeterminacy.v]] · [[math/db/src/ToS_Axioms.v.md|ToS_Axioms.v]]

<script src="/math/db/assets/math-cards.js?v=e361d79dfb" data-mc-boot></script>

---

[^1]: Numbering the storeys from zero and starting $ℕ$ at zero in Rocq is a convention of the instrument, not an ontological statement; in substance the zeroth storey is the carrier $ℕ$.
[^2]: The statement “there is no surjection from storey $n$ onto storey $n+1$” is the theorem `cantor_level`, machine-checked, 0 axioms. It generalizes the diagonal of uncountability (`cantor_bool_seq`) from one tier to *every* tier.
[^3]: The theorem `no_maximal_level`, machine-checked, 0 axioms.
[^4]: `level0_decidable`: equality on the zeroth storey is decidable. 0 axioms.
[^5]: `level1_decision_is_LPO`: the decidability of the question “fires or never” on the storey of predicates is *equivalent* to LPO. Machine-checked, 0 axioms.
[^6]: The summary theorem `role_limit_ladder`: $\text{LPO}_\omega\to\text{LPO}\to\text{WLPO}\to\text{LLPO}$ (and $\text{LPO}\to$ Markov’s principle). Machine-checked, 0 axioms.
[^7]: `lpo_omega_lpo`: the ability to decide “finitely or infinitely many firings” implies the ability to decide “does a single thread fire.” 0 axioms.
[^8]: `lem_decides_level1`: the Law of Excluded Middle implies the decidability of the question of storey 1 (that is, LPO). 0 axioms. Likewise the whole top of the ladder: classically $\text{LPO}_\omega$ holds as well.
[^9]: `finite_depth_decidable`: on a finite tree, being a win is *decidable* (a Rocq decision $\{ \cdot \}+\{ \cdot \}$), not merely “classically determined.” Backward induction `mover_wins` is total. 0 axioms.
[^10]: `eventual_decided_is_LPO`: the dichotomy “player I wins at some stage $\vee$ wins at none,” taken over all game-processes, is *equivalent* to LPO. Machine-checked, 0 axioms.
[^11]: `eventual_decided_classical`: the Law of Excluded Middle implies the decidability of the outcome dichotomy (through $\text{LEM}\to\text{LPO}$). 0 axioms.
[^12]: `determinacy_ascent_height_is_omega`: the index of the rung of determinacy is $\omega$ as the limit of a process. 0 axioms.
[^13]: `determinacy_is_ordinal_process_ascent`: finite determinacy $\wedge$ (open rung $=$ LPO) $\wedge$ (L3 collapses) $\wedge$ (index $=\omega$-process) $\wedge$ (no maximal rung). 0 axioms.
[^14]: `HigmanLemma.v`: `is_wqo`, `wqo_nat_le`, `dickson_pair`, `higman_unit`, with the outcome `higman_synthesis`. 15 Qed, uses `classic` (L3).
[^15]: `KruskalFull.v`/`KruskalTree.v`: `chain_wqo`, `fork_wqo`, `growing_wqo`, `depth1_wqo`, with the outcome `L5_from_kruskal`. 15 Qed, 0 new axioms.
[^16]: `CantorBendixsonFull.v`: `CB_deriv` (removal of isolated points), `CB_omega` (the $\omega$-limit); a perfect-or-empty kernel, finite sets are scattered. 20 Qed, 0 axioms.
[^17]: `BorelDeterminacy.v`: `weak_determinacy`, `zero_game_determined`. 15 Qed, 1 axiom (`classic`). NB: contrary to the file name, what is proved is precisely *finite* (Zermelo) determinacy, *not* Borel (Martin) determinacy.
[^18]: In the summary theorem of the research line, both indices—the height of the tower and the height of the ascent of determinacy—are one $\omega$ as the $\mathrm{OLim}$ of the numbering process (`tower_height_is_limit_process`, `determinacy_ascent_height_is_omega`). 0 axioms.
[^19]: `level1_equiv_open_determinacy`: the decidability of the question of storey 1 of the tower is *equivalent* to the decidability of open determinacy—both are LPO. Machine-checked, 0 axioms.
[^20]: The summary theorem `process_hierarchy_synthesis` gathers both threads (a single $\omega$-index $\wedge$ the recurring LPO rung $\wedge$ the constructivity of the gradation) together with the 0-ax base (finite determinacy $\wedge$ `wqo_nat_le`) and the updated registry. Machine-checked, 0 axioms.
[^21]: `walls_upgraded_by_direction`: in the registry of “former walls” the minimal bad sequence (Kruskal) and the Borel tower are moved from “not invoked” to “partially rolled back”—their lower rungs are built as processes (Chapters 3–4); the full forms remain a consistency-strength horizon. 0 axioms.
