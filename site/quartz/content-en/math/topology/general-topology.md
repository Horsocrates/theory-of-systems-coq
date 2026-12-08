---
title: "General Topology"
description: "Topology › General Topology: Open and closed sets over ℚ; An open set as a process of covers; Separation: ℚ is Hausdorff; Connectedness."
translationOf: "math/topology/general-topology.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=a5c6f6c1b6" data-mc-css>

A topic of the branch [[math/topology/index|Topology]]: 4 subtopics. The text is assembled from sections of chapter 5.2 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#open-and-closed-sets-over-ℚ" data-router-ignore data-no-popover="true">Open and closed sets over ℚ</a><a href="#an-open-set-as-a-process-of-covers" data-router-ignore data-no-popover="true">An open set as a process of covers</a><a href="#separation-ℚ-is-hausdorff" data-router-ignore data-no-popover="true">Separation: ℚ is Hausdorff</a><a href="#connectedness" data-router-ignore data-no-popover="true">Connectedness</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## Open and closed sets over ℚ

### From Metric to Topology

*From the volume — [chapter 5.2, this section](<math/Volume/05 Topology and Analysis of Processes/02 Topology and Compactness.md#from-metric-to-topology>).*

#### What the Previous Chapter Built

Chapter 5.1 gave Part V its first analytic notion: distance. There appeared the metric on the rational numbers, the abstract metric space, distance as a process, and—at the very end—a first promise: open balls $B(P,\varepsilon)$ and the notion of “close processes.” The present chapter begins with this promise.

Having distance, we can build *topology*—the science of closeness, neighborhood, and shape. Topology answers questions that the metric only prepares. What does it mean that a set is “open,” that each of its points has a margin of free space around it? What does it mean that two points can be *separated*? What does it mean that a set is “connected,” that from any of its points one can get to any other without leaving the set? And—the central notion of the chapter—what does it mean that a set is *compact*?

#### Two Layers of the Chapter: Topology and Compactness

The chapter falls into two layers, and it is more honest to state the difference between them at once, from the very beginning.

The first layer is *topology* proper: open and closed sets, separation, connectedness. Over $ℚ$ this layer is built *fully and constructively*. The supporting files of the topological layer—`Topology.v`, `ProcessTopOpen.v`, `ProcessTop
Connected.v`—use not a single axiom. Here ToS obtains topology “for free”: from the rational distance alone, without any additional assumptions.

The second layer is *compactness*: the Heine–Borel and Bolzano–Weierstrass theorems. And here the picture changes. Compactness is the place where the rational numbers *reveal their incompleteness*. Over $ℚ$ the classical Heine–Borel theorem is simply *false* (more on this in § 2.5), and the compactness theorems have either to be repaired or to be proved with the help of the *laws of logic* of ToS. Of the files of the compactness layer, `BolzanoWeierstrass.v` relies on $L3$ and, locally, on $L4$; the restored Heine–Borel theorem in `HeineBorel_ERR.v` is proved without assumptions (§ 2.5).

The chapter honestly keeps this boundary. It does not say “all of topology is built without axioms”: that would be untrue of the compactness layer. It says something more precise: the topological layer is constructive; the compactness layer relies on the laws of logic of ToS, and each such appeal is marked in place.

#### On Axiom Status: The Technical and the Ontological

Here we need to agree on words; otherwise the second half of the chapter will sound more alarming than it should.

When the chapter says that a proof “uses the axiom `classic`” or “the axiom `L4_witness`,” it speaks of quite definite objects from the file `ToS_Axioms.v`. These objects are *technical Rocq axioms that implement the ontological laws of logic* of ToS, not foreign crutches or a concession to looseness. The axiom `classic` is $L3$, the Law of Excluded Middle, in the form in which Rocq accepts it. The axiom `L4_witness` is $L4$, the Law of Sufficient Reason.

The difference is one of principle. In purely constructive mathematics, the appearance of `classic` would be an admission of weakness: “we could not construct it here and had to postulate it.” In ToS this is *not so*. $L3$ and $L4$ are laws of logic of ToS, accepted at the level of the system itself (Part I). When a proof “uses `classic`,” it does not depart from rigor: it *explicitly takes into account* that it rests on a law of logic of ToS and is not derived from computational constructivity alone. The technical axioms of Rocq are exactly the bridge by which the ontological laws of logic enter formal verification.

Therefore, whenever the chapter marks an appeal to $L3$ or $L4$, this is an *honest accounting of the level*, not an alarm signal: the given argument rests on a law of logic, and the chapter says on which one. To distinguish “proved constructively” from “proved with support from a law of logic of ToS” is to show the structure of the proof rather than hide it.

#### The Plan of the Chapter

The chapter goes from the simple to the difficult. First come open and closed sets over $ℚ$ (§ 2.2) and the process view of an open set as a process of covers (§ 2.3). Then separation: the Hausdorff property of $ℚ$ (§ 2.4). Next comes the central and most demanding section: compactness and the incompleteness of $ℚ$, the Heine–Borel theorem (§ 2.5). Then total boundedness and $\varepsilon$-nets, with a computational example (§ 2.6). Then Bolzano–Weierstrass, honestly examined together with its axiomatic basis (§ 2.7). And finally connectedness, the unification of the three faces of compactness, and the summary of the chapter (§ 2.8).

There are eleven supporting files—six main ones and five auxiliary process wrappers; all have been checked against the repository verbatim. The topological layer is axiom-free; the compactness layer has $L3$ and $L4$ explicitly accounted for.

### Open and Closed Sets over $ℚ$

*From the volume — [chapter 5.2, this section](<math/Volume/05 Topology and Analysis of Processes/02 Topology and Compactness.md#open-and-closed-sets-over-ℚ>).*

#### The Open Ball and the Open Set

Topology begins with the notion of a *neighborhood*. And the simplest neighborhood can already be built from the material of Chapter 5.1: the *open ball*, the set of all points lying at less than a given radius from the center. We have the distance—that very rational $|x - c|$; the ball is defined by it at once. In Rocq this is written in the file `Topology.v` as follows:

```coq
Definition open_ball (center radius : Q) (x : Q) : Prop :=
  Qabs (x - center) < radius.
```

A point $x$ lies in the ball with center `center` and radius `radius` if the distance from $x$ to the center is strictly less than the radius. Everything is over $ℚ$: center, radius, and point are rational.

From the ball we grow the central notion of topology, the *open set*. We call a set open if each of its points has *a margin of free space*: a ball lying entirely inside the set. Wherever a point is located inside $S$, there is “air” around it—a ball that does not go beyond $S$. In Rocq:

```coq
Definition is_open (S : Q -> Prop) : Prop :=
  forall x, S x -> exists eps, 0 < eps /\
    forall y, open_ball x eps y -> S y.
```

A set $S$ is *open* if each of its points $x$ has a positive radius $\varepsilon$ such that the whole ball $B(x,\varepsilon)$ lies entirely in $S$.

We define a *closed* set through the open one, as the complement of an open set: $S$ is closed if the set of points *outside* $S$ is open. In Rocq this is a direct transcription:

```coq
Definition is_closed (S : Q -> Prop) : Prop :=
  is_open (fun x => ~ S x).
```

And finally, we call a set *bounded* if it fits entirely into some ball around zero.

#### Nineteen Lemmas of Topology over Q

On these definitions we build the whole basic apparatus of point-set topology over $ℚ$—and we build it constructively, without once resorting to an axiom. The nineteen lemmas of `Topology.v` confirm every step; let us list the main ones.

*The ball is open.* An open ball is itself an open set: each of its interior points $y$ has a margin of free space—a ball of radius $r - |y-c|$, which by the triangle inequality does not go beyond $B(c,r)$. This is the lemma `open_ball_is_open`.

*The empty and the full sets are open.* Two degenerate but necessary cases: both the empty set and the whole of $ℚ$ are open (`empty_is_open`, `full_is_open`).

*The union and the intersection of two open sets are open.* Topology is closed under the two basic operations on sets; for the intersection, the margin of free space is taken as the smaller of the two margins. These are `union_two_open` and `intersection_two_open`.

*Intervals.* An open interval $(a,b)$ is an open set, and a closed interval $[a,b]$ is a closed one (`interval_open`, `closed_interval_closed`). These two facts support the whole future theory of compactness: it is precisely the *closed* interval that will turn out to be compact.

*Continuity.* Here we also introduce continuity—at a point (`continuous_at`) and everywhere (`continuous`)—and establish its stability: the identity and constants are continuous, the shift $x \mapsto x+c$ is continuous, and the sum, negation, and composition of continuous functions are continuous. We also prove the lemma that is key for topology, `continuous_preserves_open_preimage`: the preimage of an open set under a continuous map is open. This is the topological *definition* of continuity in an equivalent form; Chapter 5.3 will return to it in detail.

#### Topology over Q, Not over Classes

One clarification, important for the whole chapter. Everything built in `Topology.v` is topology over the *rational numbers*. An open set here is a predicate `Q -> Prop`, a subset of $ℚ$; continuity is a property of functions $ℚ \to ℚ$.

This is *not* topology on the quotient classes `RealPoint`, those classes of equivalent processes by which Part IV defined the point. In the supporting files of *this* chapter, topology lives at the level of $ℚ$. But the *basis* of the metric topology on classes has already been carried over, in a separate file, `RealPointTopology.v`: it defines the open ball on classes `rp_in_ball` (the center is a point, the radius is rational) and proves its *well-definedness* on classes (`rp_in_ball_well_defined`: membership in the ball does not depend on the choice of representative), as well as `rp_in_ball_centre` (the center lies in its ball). The full theory of open and closed sets on classes, however, has not yet been carried over. The chapter will consistently distinguish the rational level and the level of classes: topology over $ℚ$ is a solid constructive foundation; on classes its metric basis has been built (the ball with well-definedness), while the full topology of classes is a direction of further work.

And let us note the main thing about the topological layer: `Topology.v` has nineteen lemmas and *zero axioms*. Open sets, closed sets, continuity, intervals—ToS obtains this whole apparatus purely constructively, from the rational distance alone. Axioms will appear later, when the chapter comes to compactness.

#### E/R/R Analysis: Topology as a System

Topology is a system, and so the E/R/R methodology (Part I) applies to it: analysis into three aspects—Elements, Roles, Rules. Let us carry it out. As with the metric in Chapter 5.1, the analysis imposes nothing from outside; it *unfolds* the labeling that already stands in the header of the supporting file: *elements—points, subsets, balls; roles—the point as position, the ball as neighborhood, the set as region; rules—openness and continuity as constitutions*.[^1] The order of the analysis is ontological, Rules $\to$ Roles $\to$ Elements; cognitively we went the reverse way, from the ball and the open set to the axioms to which they are subject.

The caveat about status is the same as in Chapter 5.1. Topology here lives over the *rational numbers*: an open set is a predicate `Q -> Prop`, and continuity is a property of functions $ℚ \to ℚ$ (§ 2.2.3). In calling this a *system*, we carry out a substantive ontological interpretation; we do not ascribe to the code an object of type `System` $L$. The analysis reads the structure of the file without adding formal content to it.

*Rules—those that hold topology together* (the law $L5$: rules stand above what they organize). And here the analysis clarifies *the main theme of the chapter, the two layers*. The rules of topology are stratified. The *universal layer* is the laws $L1$–$L5$. The *concrete constructive layer* is the two constitutions from the header, *openness* (“each point of a set has a ball inside it”) and *continuity* (“the preimage of an open set is open”), and with them the closure of topology under union and intersection and the facts about intervals—the whole topological apparatus of § 2.2, proved without a single axiom. And then there is the *concrete layer that rests on the laws of logic*: the rules of *compactness*, “a finite subcover exists” and “the process of construction terminates.” As § 2.5 and § 2.7 will show, Bolzano–Weierstrass draws on $L3$ and $L4$, while the restored Heine–Borel does without assumptions. The distinction that runs through the whole chapter—between constructive topology and compactness, which reveals the incompleteness of $ℚ$—is, in the terms of the analysis, a *stratification within Rules*: some rules are constructive, while others explicitly take into account a law of logic of ToS.

*Roles—the significance of positions* (the law $L4$: every role is structurally grounded). The header names three roles: the point plays the role of a *position*, the ball that of a *neighborhood*, the set that of a *region*. These roles are not arbitrary: by $L4$, their ground lies in the rules themselves (a ball *is* a neighborhood precisely because it gives a “margin of free space” around its point; a set *is* a region because openness endows each of its points with such a margin). In the process layer (§ 2.3) the roles of *cover* and *refinement* are added to them: finite collections of balls that cover a set, and the passage to finer collections.

*Elements—the bearers* (the law $L1$ and the principle $P4$). The elements are the points of $ℚ$, the subsets `Q -> Prop`, and the open balls. By $L1$ each point is identical to itself. And in the process form of an open set (§ 2.3) the bearers are *finite* rational covers: the “whole” of an open set is potential, but every snapshot of it is finite and surveyable (lemma `p4_cover_finite`)—a direct manifestation of $P4$.

Let us gather the analysis into a table.

| Component | What it determines | E/R/R |
|---|---|---|
| points of $ℚ$, subsets, balls | bearers | Element |
| point $\to$ position, ball $\to$ neighborhood, set $\to$ region | role positions | Role |
| openness, continuity | constitutions | Rule (constr.) |
| closure under $\cup$/$\cap$, intervals | rules of topology | Rule (constr.) |
| finite subcover, termination | compactness | Rule (Heine–Borel: without assumptions; Bolzano–Weierstrass: $L3$/$L4$) |
| laws $L1$–$L5$ | universal layer | Rule (univ.) |

*Well-formedness.* The labeling is unambiguous: points and balls are elements; position, neighborhood, and region are roles; openness and continuity are rules; no component lays claim to two categories. There is no self-reference: the criterion of openness quantifies over the points of a set and stands *above* them—by $L5$, an operation stands above its operands. Topology is well-formed.

The analysis explains distinctions already drawn in the chapter. The two-layeredness that § 2.1 speaks of as the main lesson turns out to be a stratification of *Rules*: the topological constitutions are constructive; among the compactness rules, it is Bolzano–Weierstrass that rests on the laws of logic. The Hausdorff property (§ 2.4) is the rule by which topology *respects the act of distinction*: distinguishable elements turn out to be spatially separable as well. And the “three faces of compactness” (§ 2.8)—Heine–Borel, Noetherianity, termination of a process—are one Rule-level property, read under $P4$ as *the simplest process, one that terminates in a finite number of steps*. And the same analysis sets the pattern: Part V reads every topological notion as a process pattern with its own E/R/R structure.

**Formalization of the subtopic:** [[math/db/src/analysis/BolzanoWeierstrass.v.md|BolzanoWeierstrass.v]] · [[math/db/src/HeineBorel_ERR.v.md|HeineBorel_ERR.v]] · [[math/db/src/process/ProcessTopConnected.v.md|ProcessTopConnected.v]] · [[math/db/src/process/ProcessTopOpen.v.md|ProcessTopOpen.v]] · [[math/db/src/QIntervalNotCompact.v.md|QIntervalNotCompact.v]] · [[math/db/src/RealPointSetoid.v.md|RealPointSetoid.v]] · [[math/db/src/RealPointTopology.v.md|RealPointTopology.v]] · [[math/db/src/stdlib/Topology.v.md|Topology.v]] · [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]] · [[math/db/src/ToS_Axioms.v.md|ToS_Axioms.v]]

## An open set as a process of covers

*From the volume — [chapter 5.2, this section](<math/Volume/05 Topology and Analysis of Processes/02 Topology and Compactness.md#the-open-set-as-a-process-of-covers>).*

### The Process View

Up to now an open set has been a *predicate* for us, $S : ℚ \to Prop$. This is a static description: for each point it is said whether it is inside or not. But the whole of ToS has trained us to look differently, and it is natural to rethink the open set *in process terms*.

The reasoning here is the same as the one that turned a number into a process of approximations (Part IV). Under $P4$ an open set cannot be a completed subset of $ℝ$: there is no completed $ℝ$. It can, however, be *presented*: by a process of rational covers by balls, a sequence of ever more detailed finite collections of rational balls. Such a process is a *process representation* of openness: a way of showing how an open set unfolds in finite approximations, level by level. An object that classical mathematics thinks of as ready, ToS sees as an unfolding sequence of finite approximations; we apply this same move to the open set. In Rocq the process layer is gathered in the file `ProcessTopOpen.v`.

### Ball, Cover, Process

We build this view from the bottom up. At the base is the rational ball: `in_ball c r x` means $|x-c| < r$, the same construction as in § 2.2. Its basic properties are the same: the center lies in its ball, and—`in_ball_shrink`—if a point is inside a ball, a smaller ball fits around it (again the triangle inequality).

Above the ball is the open set in process form, `is_open_process`, with the same set of lemmas as in § 2.2, only in process language: the empty and the full sets are open, the ball is open (`ball_is_open`), the union and the intersection of open sets are open, and an open interval is open.

And at the top are the *cover* and the *process of covers* proper, which carry the process idea:

```coq
Definition QBallCover := list (Q * Q).

Definition OpenProcess := nat -> QBallCover.

Definition is_refining (op : OpenProcess) : Prop :=
  forall n x, covered_by_balls (op n) x ->
              covered_by_balls (op (S n)) x.
```

`QBallCover` is a finite list of “center, radius” pairs: a finite collection of rational balls. `OpenProcess` is a function from the level number to such a collection: at each level, its own finite cover. `is_refining` is the property of *refinement*: everything covered at level $n$ stays covered at level $n+1$. A cover with levels loses no points; it only adds them.

It is essential that at each level the cover is *finite*, a list of finite length; this is established by the lemma `p4_cover_finite`. And here $P4$ is directly visible: an open set unfolds as an infinite process, but every *snapshot* of it is a finite, surveyable collection of balls. The “whole” of an open set is potential; the “snapshot” is actually finite.

### What the Process View Gives

Why a process form, if `Topology.v` has already given the open set as a predicate? For the same reason that Part IV gave the number as a process. The predicate $S : ℚ \to Prop$ describes the result but not the *path* to it. The process of covers describes *how* an open set is built: level by level, finite collection of balls after finite collection. For the ontology of ToS this is the essence and no stylistic detail: an open set is a process of its rational exhaustion, not a region given all at once.

Let us be precise, however, about what exactly we have *built* here and what we have not. What is built is *infrastructure*: `QBallCover`, `OpenProcess`, `is_refining`, `covered_by_balls`—and its basic properties are proved. What we have *not* proved is the full equivalence theorem: that to every open predicate $S : ℚ \to Prop$ there corresponds a process of covers exhausting exactly $S$, and conversely. Therefore it is honest to call the process of covers a *process representation* of openness, an infrastructure layer, and not a proved identity between all open predicates and processes of covers. The chapter uses it in just this way: as a way of *presenting* openness by finite approximations, not as a theorem about the coincidence of two descriptions. What has been built in `ProcessTopOpen.v` we present as exactly what it is.

And, importantly for the overall picture of the chapter, the process layer, like the topological one, remains *constructive*: `ProcessTopOpen.v`, like `Topology.v`, uses not a single axiom.

**Formalization of the subtopic:** [[math/db/src/process/ProcessTopOpen.v.md|ProcessTopOpen.v]] · [[math/db/src/stdlib/Topology.v.md|Topology.v]]

## Separation: ℚ is Hausdorff

### Separation: $ℚ$ Is Hausdorff

*From the volume — [chapter 5.2, this section](<math/Volume/05 Topology and Analysis of Processes/02 Topology and Compactness.md#separation-ℚ-is-hausdorff>).*

#### To Distinguish Is to Separate

All of ToS grew out of a single act, the act of distinction. To distinguish two objects is the initial step from which everything else begins. This act has a topological face, and it is called the *Hausdorff property*.

A topological space is *Hausdorff* if any two distinct points can be *separated*, that is, placed in disjoint neighborhoods. To distinguish two points logically (to say that they are not equal) and to distinguish them topologically (to separate them into disjoint balls) are, in a Hausdorff space, one and the same. The Hausdorff property is the statement that logical distinction is *supported* spatially.

#### The Theorem hausdorff_Q

Let us establish that $ℚ$ is Hausdorff and trace how this is derived. Given: two distinct rational points $x$ and $y$. Required: to separate them into disjoint balls.

The reasoning is direct. Since $x \neq y$, the distance between them is *positive*; this is a separate fact, the lemma `not_Qeq_pos_dist`: distinct rational numbers have a strictly positive distance. Let us take the radius $e$ equal to half of this distance. If some point $z$ fell into both balls of radius $e$ at once—around $x$ and around $y$—then by the triangle inequality the distance from $x$ to $y$ would be less than $e + e$, that is, less than the distance from $x$ to $y$ itself. This is impossible; hence the balls have no common points, and the points are separated. This is how the theorem `hausdorff_Q` is derived; in `ProcessTopOpen.v` it is written as follows:

```coq
Theorem hausdorff_Q : forall x y : Q,
  ~ (x == y) ->
  exists e : Q, 0 < e /\
    (forall z, Qabs (z - x) < e -> Qabs (z - y) < e -> False).
```

For any two *distinct* rationals $x$ and $y$ there exists a positive radius $e$ such that no point $z$ lies simultaneously in the ball of radius $e$ around $x$ and in the ball of radius $e$ around $y$—exactly what we derived.

#### The Hausdorff Property and the Act of Distinction

It is worth dwelling on why this simple theorem matters ontologically.

ToS begins with the act of distinction: $A = \exists$, and to distinguish is to set a boundary. The lemma `not_Qeq_pos_dist` is a literal embodiment of this at the level of rational numbers: if two numbers are *distinguished* (not equal), there is a *gap* between them, a positive distance. A distinction is never “infinitesimal”: either it is there, and then there is a measurable gap, or it is not there at all.

The Hausdorff property builds a topological storey on top of this. A positive gap between points means that a neighborhood can be outlined around each of them, and these neighborhoods will not merge. Logical distinction ($x \neq y$) unfolds into spatial separation (disjoint balls). The Hausdorff property is a guarantee that the topology of $ℚ$ *respects* the original act of distinction: what is distinguished can also be separated. In the terms of the analysis of § 2.2.4, separation is the rule (Rule) by which topology respects the distinguishability of elements.

And, as before, not a single axiom. `hausdorff_Q` and `not_Qeq_pos_dist` are proved purely constructively. ToS builds the whole topological layer—open sets, closed sets, continuity, separation—without appealing to the laws of logic. This changes in the next section, where the chapter comes to compactness.

**Formalization of the subtopic:** [[math/db/src/process/ProcessTopOpen.v.md|ProcessTopOpen.v]]

## Connectedness

### Connectedness, Unification, and the Summary of the Chapter

*From the volume — [chapter 5.2, this section](<math/Volume/05 Topology and Analysis of Processes/02 Topology and Compactness.md#connectedness-unification-and-the-summary-of-the-chapter>).*

#### Connectedness: Topological Connectedness and Process Paths

There remains the last topological notion: *connectedness*. And with it $ℚ$ behaves instructively: the answer depends on which connectedness one asks about.

In the sense of classical *topological* connectedness, $ℚ$ is *not connected*; moreover, it is totally disconnected. Between any two rational numbers lies an irrational gap along which $ℚ$ can be cut in two. Topologically the rational line crumbles into dust; $ℚ$ has no nontrivial connected subsets.

But there is another notion of passage—and here terminological care is needed, or else a conflict with standard topology will arise. If $ℚ$ lacks connectedness as *wholeness*, let us ask about connectedness as *reachability*: can one get from one rational point to another without leaving the set? For this, let us build a rational linear interpolation, a straight parametrization from $a$ to $b$:

```coq
Definition linear_path (a b t : Q) : Q := a + t * (b - a).
```

`linear_path` gives $a$ at the parameter $t=0$, $b$ at $t=1$, and linear interpolation in between. We define a “path in a set” as follows:

```coq
Definition PathIn (S : Q -> Prop) (gamma : Q -> Q) (a b : Q) : Prop :=
  gamma 0 == a /\ gamma 1 == b /\
  forall t, 0 <= t -> t <= 1 -> S (gamma t).
```

And here is an essential caveat, which the chapter makes directly. The definition of `PathIn` contains *no requirement of continuity* of the map `gamma`. A standard topological path is a *continuous* map of a connected interval; it is continuity that guarantees that the image is connected. `PathIn` requires only that the parametrization hit $a$ and $b$ at the endpoints and stay inside $S$ at every rational parameter. This is *not* standard path-connectedness, and we do not pass it off as such. It is *process path-reachability*: a rational parametrization that carries one point to another without leaving the set. In Rocq this layer is gathered in `ProcessTopConnected.v`.

Therefore the chapter does not call $ℚ$ “path-connected” in the topological sense: that would be false. The chapter says something more precise: $ℚ$ is *process-reachable*. What has been established is this: `linear_path` stays inside the interval and is Lipschitz in $t$, and paths can be reversed and concatenated; `interval_path_connected` gives process reachability for a closed interval; the process form `process_path` is a walker moving from $a$ to $b$ that occupies the parameter $t = n/(n+1)$ at step $n$, and `process_path_cauchy` shows that this process is Cauchy and converges to $b$. This whole layer has zero axioms.

The difference between the two notions is ontologically important. Topological connectedness asks about a *completed* continuum without holes, and $ℚ$ does not form one. Process reachability asks about a *process* of passage, and $ℚ$ builds the process of linear interpolation without difficulty. What for classical topology is a shortcoming of $ℚ$ (total disconnectedness) turns out to be inessential for the process ontology of ToS: what matters is the possibility to *pass through*, not static wholeness—and a rational process path does allow one to pass from point to point. In the terms of the E/R/R analysis (§ 2.2.4), reachability is a role (Role): a process path leading from one point to another.

#### The Three Faces of Compactness

Let us now bring together the different guises of compactness: in ToS there turn out to be three of them, and they are one. Under $P4$, compactness is the *simplest* case of a process: a process that *terminates*, that is completed in a finite number of steps. This simplest case has three names.

*Heine–Borel*: every (uniform) cover has a finite subcover. *Noetherianity*: every bounded ascending chain stabilizes. *Termination*: the process of construction is completed in a finite number of steps. These are three formulations of one thing; in `ProcessTopCompact.v` their unity is secured by the theorem `p4_compactness_summary`, while `compact_eq_noetherian` and `compact_eq_hb` link them pairwise.

It is worth saying precisely, however, what the *status* of these summary theorems is. `p4_compactness_summary` and its relatives are *conjunctions* of what has already been proved, not new results: they gather together theorems established in `HeineBorel_ERR.v` and in the files on Noetherianity. The same applies to the file `ProcessTopUnified.v`, a summary of all the topological material: it lists five subpatterns of topology (open sets, metric, compactness, connectedness, separation) and places topology eleventh in the series of process patterns of ToS. `ProcessTopUnified.v` is an *overview* file, a summary; the chapter refers to it as a map of ground already covered, not as a source of new proofs. And, as agreed in § 2.1, the headers of `ProcessTopCompact.v` and `ProcessTopUnified.v` honestly note that `classic` is inherited from the Noetherianity layer.

The small file `ProcessCompactness.v`, with its theorem `compactness_foundation`, belongs here as well. The name is grand, but, as with `process_space_complete` in Chapter 5.1, in its content it is a *foundation stub*, not a theory of compactness: it records basic facts such as the boundedness of a constant process and the Cauchy property of a constant sequence. The chapter counts it exactly as such and calls things by their proper names.

#### What Has Been Built and What Is Being Prepared

The summary of the chapter comes as three lists, following the discipline of the honest mode.

**Built and checked.**

- The topological layer over $ℚ$—open and closed sets, balls, intervals, continuity, the Hausdorff property, process path-reachability; constructively, without axioms (`Topology.v`, `ProcessTopOpen.v`, `ProcessTopConnected.v`).
- The open set in process form: a process of finite rational covers by balls, with refinement across levels.
- Heine–Borel in the uniform version (`Heine_Borel_uniform`), for covers with a Lebesgue number; proved by bisection.
- The total boundedness of every interval (`totally_bounded_interval`), constructively, through the explicit construction of $\varepsilon$-grids.
- Bolzano–Weierstrass (`bolzano_weierstrass`) in the `CauchySeq` form: every bounded sequence has a Cauchy cluster point (rather than an explicitly constructed subsequence).

**What this rests on.**

- The topological layer, on pure construction, without the laws of logic.
- The compactness layer is not homogeneous: the restored Heine–Borel theorem (`Heine_Borel`, `Heine_Borel_uniform`) is proved without assumptions; the bisection of Bolzano–Weierstrass rests on $L3$ (`classic`, `L3_informative`) and additionally on $L4$ (`L4_witness`). This is an explicit accounting of the level, not a flaw: the technical Rocq axioms implement the ontological laws of logic of ToS.

**Not built in this chapter.**

- The classical Heine–Borel theorem without the uniformity proviso: over $ℚ$ it is *false*, and this is a mathematical fact, not a gap.
- The *full* topology of open sets and compactness on the quotient classes `RealPoint` are not built as a separate structure; the material of this chapter lives at the level of $ℚ$ and of processes over $ℚ$. (The basis of the metric topology on classes—the open ball `rp_in_ball` with well-definedness—is built separately, in `RealPointTopology.v`; see § 2.2.3.)

**Prepares next.** Uniform continuity, the Lipschitz apparatus, and $\varepsilon$-nets are groundwork for Chapter 5.3 on continuity; the compactness of an interval is the instrument on which the intermediate value and extreme value theorems will stand.

#### Summary of the Chapter

Chapter 5.2 has taken the topology of processes from the open ball to the cluster point. Its main lesson concerns the *two layers*. Topology as such—openness, closedness, separation, connectedness—is given to ToS for free, purely constructively, from the rational distance alone. Compactness is given differently: here $ℚ$ reveals its incompleteness, the classical Heine–Borel theorem breaks down, and the theorems are restored either by repair (the Lebesgue number) or by support from the laws of logic of ToS. And this support is an honestly presented structure, not a weakness: $L3$ and $L4$ are laws of logic of ToS, and the audit marks the appeal to them as an accounting of the level, not as a breach.

*The summary of the chapter comes in three parts. First: what is built. The topological layer over $ℚ$—open and closed sets, balls, intervals, continuity, the Hausdorff property, process path-reachability—is built constructively, without a single axiom. The open set has received a process form: a process of finite rational covers by balls. The uniform version of Heine–Borel, the total boundedness of every interval, and the Bolzano–Weierstrass theorem are proved.*

*Second: what this rests on. The topological layer rests on pure construction. The compactness layer is not homogeneous: the restored Heine–Borel theorem is proved without assumptions, while the bisection of Bolzano–Weierstrass rests on $L3$ and additionally on $L4$. The technical Rocq axioms `classic` and `L4_witness` are implementations of the ontological laws of logic of ToS; appealing to them is an explicit accounting of the level of a proof, not a departure from rigor.*

*Third: what remains open. The classical Heine–Borel theorem without the uniformity proviso is false over $ℚ$: this is a mathematical fact. On the quotient classes `RealPoint` the *basis* of the metric topology has been built—the open ball `rp_in_ball` with well-definedness (`RealPointTopology.v`, § 2.2.3); the full theory of open sets and compactness on classes, however, has not been built as a separate structure. The chapter has given the topology of processes and two compactness theorems; continuity, which will stand on this basis, is the subject of the next chapter of Part V.*

**Formalization of the subtopic:** [[math/db/src/analysis/BolzanoWeierstrass.v.md|BolzanoWeierstrass.v]] · [[math/db/src/analysis/HeineBorelComplete.v.md|HeineBorelComplete.v]] · [[math/db/src/HeineBorel_ERR.v.md|HeineBorel_ERR.v]] · [[math/db/src/process/ProcessTopCompact.v.md|ProcessTopCompact.v]] · [[math/db/src/process/ProcessTopConnected.v.md|ProcessTopConnected.v]] · [[math/db/src/process/ProcessTopOpen.v.md|ProcessTopOpen.v]] · [[math/db/src/process/ProcessTopUnified.v.md|ProcessTopUnified.v]] · [[math/db/src/QIntervalNotCompact.v.md|QIntervalNotCompact.v]] · [[math/db/src/RealPointTopology.v.md|RealPointTopology.v]] · [[math/db/src/stdlib/ProcessCompactness.v.md|ProcessCompactness.v]] · [[math/db/src/stdlib/ProcessSpace.v.md|ProcessSpace.v]] · [[math/db/src/stdlib/Topology.v.md|Topology.v]] · and 1 more in the [[math/db/general-topology|formalization database]]

## Formalization of the Topic

15 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/general-topology|formalization database]].

[[math/db/src/analysis/BolzanoWeierstrass.v.md|BolzanoWeierstrass.v]] · [[math/db/src/analysis/HeineBorelComplete.v.md|HeineBorelComplete.v]] · [[math/db/src/HeineBorel_ERR.v.md|HeineBorel_ERR.v]] · [[math/db/src/process/ProcessTopCompact.v.md|ProcessTopCompact.v]] · [[math/db/src/process/ProcessTopConnected.v.md|ProcessTopConnected.v]] · [[math/db/src/process/ProcessTopOpen.v.md|ProcessTopOpen.v]] · [[math/db/src/process/ProcessTopUnified.v.md|ProcessTopUnified.v]] · [[math/db/src/QIntervalNotCompact.v.md|QIntervalNotCompact.v]] · [[math/db/src/RealPointSetoid.v.md|RealPointSetoid.v]] · [[math/db/src/RealPointTopology.v.md|RealPointTopology.v]] · [[math/db/src/stdlib/ProcessCompactness.v.md|ProcessCompactness.v]] · [[math/db/src/stdlib/ProcessSpace.v.md|ProcessSpace.v]] · [[math/db/src/stdlib/Topology.v.md|Topology.v]] · [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]] · [[math/db/src/ToS_Axioms.v.md|ToS_Axioms.v]]

<script src="/math/db/assets/math-cards.js?v=4c7eb58b5b" data-mc-boot></script>

---

[^1]: The verbatim E/R/R labeling in the header of the file `Topology.v`; here it is unfolded following the pattern of Part I.
