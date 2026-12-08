---
title: "Metric Spaces"
description: "Topology › Metric Spaces: Distance and the metric axioms; Distances between processes; Completeness."
translationOf: "math/topology/metric-spaces.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=ff19423258" data-mc-css>

A topic of the branch [[math/topology/index|Topology]]: 3 subtopics. The text is assembled from sections of chapter 5.1 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#distance-and-the-metric-axioms" data-router-ignore data-no-popover="true">Distance and the metric axioms</a><a href="#distances-between-processes" data-router-ignore data-no-popover="true">Distances between processes</a><a href="#completeness" data-router-ignore data-no-popover="true">Completeness</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## Distance and the metric axioms

### Distance between Rational Numbers

*From the volume — [chapter 5.1, this section](<math/Volume/05 Topology and Analysis of Processes/01 Metric on Processes.md#distance-between-rational-numbers>).*

#### The Simplest Case

It is worth beginning with the simplest distance there is in ToS: the distance between two *rational* numbers. Every rational number is finite *as written*: a fraction $p/q$ is given by finite integer data—a pair of integers (Part III)—and it contains neither process, nor approximation, nor infinity. (The type $ℚ$ as such is, of course, infinite—but we are speaking of each individual object in it.) We define the distance between two such numbers just as simply and completely, as the *absolute value of their difference*: the distance between rationals $x$ and $y$ is $|x-y|$. No infinity is involved here: subtracting rationals and taking the absolute value are finite operations, and the result is again rational. In Rocq this is written in the file `MetricSpace.v`:

```coq
Definition Q_dist (x y : Q) : Q := Qabs (x - y).
```

Let us note one peculiarity of the repository at once: the same definition occurs in it under several names. In `ProcessTopMetric.v` it is called `qdist`; in `ProcessGeneral.v`, `Qdist`. All three—`Q_dist`, `qdist`, `Qdist`—are one construction: $|x-y|$ for rational $x,y$. This is one notion in three files, not three different notions. From here on the chapter will use the working name `qdist`; the reader need only remember that behind all three names stands one and the same absolute value of a difference.

| Name | File | Role |
|---|---|---|
| `Q_dist` | `MetricSpace.v` | the metric in the `stdlib` frame |
| `qdist` | `ProcessTopMetric.v` | the process-topological metric |
| `Qdist` | `ProcessGeneral.v` | the distance in the general scheme of processes |

All three are defined identically—`Qabs (x - y)`—and differ only in the file in which, and the purpose for which, they are introduced.

#### The Four Axioms of a Metric

For $|x-y|$ to deserve the name of *distance*, it must satisfy four properties that since Fréchet have made up the definition of a metric. And for the rational distance we do not *postulate* these four properties; we *prove* them, each by direct rational arithmetic. In `MetricSpace.v` four lemmas correspond to them.

*Non-negativity*: $|x-y| \geq 0$ for any $x,y$—distance is never negative (lemma `Q_dist_nonneg`).

*Zero on the diagonal*: $|x-x| = 0$—the distance from a number to itself is zero (`Q_dist_zero`).

*Symmetry*: $|x-y| = |y-x|$—the distance from $x$ to $y$ and from $y$ to $x$ is the same (`Q_dist_sym`).

*The triangle inequality*: $|x-z| \leq |x-y| + |y-z|$—the direct path is no longer than the path through an intermediate point (`Q_dist_triangle`).

The proofs are simple: all four rest on properties of the absolute value of a rational number (`Qabs`)—the absolute value is non-negative, the absolute value of zero is zero, the absolute value does not depend on the sign, and the absolute value of a sum does not exceed the sum of the absolute values. All four properties are obtained by purely rational arithmetic, without any appeal to infinite objects.

Let us note what is *not* in this list. The property of zero on the diagonal is *diagonal*: it says only $|x-x| = 0$. Strict separation—$|x-y| = 0 \Rightarrow x = y$, zero distance only between coinciding numbers—does not stand among these four properties as a separate lemma. For the rational metric it is, of course, true; and it is proved, but *separately*: the lemma `qdist_zero_iff` in `ProcessTopMetric.v` establishes that $|x-y| = 0$ if and only if $x = y$. The chapter will return to this distinction—between zero on the diagonal and strict separation—in § 1.3, where it will prove essential for the abstract frame.

#### Distance Is Positive by Its Nature

It is worth dwelling on the first of the four properties, non-negativity. In ToS it manifests a position of the whole volume and is no accidental technical detail: distance is *structurally positive*. The absolute value of a rational number is non-negative because the absolute value *is* an operation that discards the sign by construction; convenience of postulation plays no part here. A “negative distance” does not occur because of how distance is arranged, and nothing needs to rule it out: from the very start it is a quantity without a sign.

This agrees with the general positive ontology of ToS. Distances, norms, lengths, volumes—all measures of separatedness and extension—are non-negative structurally, not by convention. The chapter will meet structural non-negativity more than once: it will return when we come to the integral of a non-negative function. The metric is its first example in Part V; in the E/R/R analysis (§ 1.3.2) non-negativity will turn out to be one of the *rules* (Rules) that sustain distance.

#### The Level of Rational Numbers

And the last remark of this section—an important one, because it sets the tone for the whole chapter. Everything built in § 1.2—`qdist` and its four properties—works at the level of *rational numbers*. This is the distance between two $ℚ$-numbers, not between processes and not between classes of processes.

Levels will have to be distinguished constantly, and the chapter draws the boundary from the very beginning. Distance on $ℚ$—completed, rational, simple—is the *foundation*. But the object of interest for analysis is a *process*, not a rational number; and the distance between processes is arranged in a more complex way than $|x-y|$. The chapter will move on to it in § 1.4, after first building the general frame, the abstract metric space.

### The Abstract Metric Space

*From the volume — [chapter 5.1, this section](<math/Volume/05 Topology and Analysis of Processes/01 Metric on Processes.md#the-abstract-metric-space>).*

#### The Metric Space as a System

Distance on $ℚ$ is a particular case. To speak of distance in general—between processes, between vectors, between anything at all—we need a general frame: the notion of a *metric space* as such.

At once, one caveat about precision. The abstract frame that we are about to build fixes metric structure *without* a general axiom of separation ($d(x,y)=0 \Rightarrow x=y$); strictly speaking, it would be more honest to call it *metric-like*, or pseudometric. For the rational metric, separation holds and is proved separately (§ 1.3.4); the frame, for its part, takes exactly those hypotheses that are needed for general reasoning. The chapter uses the familiar words “metric space”—this is also the name of the Rocq section itself—but let the strict reader keep this caveat in view from the very beginning.

In ToS terms a metric space is a system with a characteristic set of roles and rules. The elements are the points of the space. The role is distance, the measure of separatedness of two points. The rules are those very four axioms: non-negativity, zero on the diagonal, symmetry, and the triangle inequality; among them the triangle plays the role of the constitution that binds the space into a whole.

We formalize this frame *parametrically*, so that everything proved in it holds at once for every concrete metric space. The means is the Rocq mechanism `Section`: inside the section one fixes a *carrier* (an arbitrary type), a *distance function*, and four *hypotheses* about it, and everything proved inside is automatically true for any carrier and any function that satisfies these hypotheses. In `MetricSpace.v` this is written as follows:

```coq
Section MetricSpaces.

Variable X : Type.
Variable d : X -> X -> Q.

Hypothesis d_nonneg : forall x y, 0 <= d x y.
Hypothesis d_zero : forall x, d x x == 0.
Hypothesis d_sym : forall x y, d x y == d y x.
Hypothesis d_triangle : forall x y z, d x z <= d x y + d y z.
```

$X$ is an arbitrary carrier, $d$ is the distance function, and the four `Hypothesis` entries are the properties that $d$ is obliged to satisfy. Everything proved inside the section is proved *for any* such $X$ and $d$. This is the general theory: one frame, fit for every concrete metric space.

Let us note the methodological choice. Rocq would also allow this frame to be set up through type classes; the ToS formalization deliberately takes a `Section` with explicit parameters. The reason is that explicit parametricity makes dependencies *visible*: looking at a lemma from the section, one sees at once exactly which hypotheses about $d$ it depends on—nothing is hidden in implicit class inference.

#### E/R/R Analysis: The Metric as a System

Since a metric space is a *system*, the E/R/R methodology unfolded in Part I applies to it: every system can be analyzed into three aspects—Elements, Roles, Rules. Let us carry out this analysis. It imposes nothing on the space from outside; it *unfolds* the same labeling that already stands in the header of the supporting file: *elements—points; role—distance as a measure of separatedness; rules—the triangle inequality (as constitution), symmetry, positivity*.[^1] We will conduct the analysis in the *ontological* order—Rules $\to$ Roles $\to$ Elements—although cognitively we traveled the reverse path: first we saw points, then the distance between them, and only then the axioms to which it is subject.

The caveat about status is the same as in the analysis of the `Distinction` record in Part I. In calling a metric space a *system*, we carry out a *substantive* ontological interpretation; in the code it is a parametric `Section` with a carrier and four hypotheses, not an object of type `System` $L$ with an assigned level of the hierarchy. The analysis *reads* the structure; it does not ascribe new formal content to the file.

*Rules—those that hold the space together* (the law $L5$: rules stand above what they organize). Two layers work here. The *universal* one: the laws $L1$–$L5$, common to every system. The *concrete* one: the four axioms of a metric, specific to distance—non-negativity, zero on the diagonal, symmetry, and, above all, the triangle inequality, which plays the role of the *constitution* that binds the space into a connected whole (without it the separate distances would not add up to a single measure). Here too runs the honest boundary noted in § 1.3.4: the abstract `Section` does *not* take strict separation as a general hypothesis and therefore fixes a structure slightly weaker than a full metric. The arrangement of the rules also shows how the positions are filled: the carrier is *given* as a parameter, and the points are not *selected* by an algorithm—the `Section` sets the *potential* (carrier, distance, hypotheses), while concrete spaces—$ℚ$ with `qdist` or the vectors `QVec` with the $L^\infty$ distance—*actualize* it.

*Roles—the significance of positions* (the law $L4$: every role is structurally grounded). There is one role in this system, and it is central: the *distance* $d$, the measure of separatedness of two points, that *for which* the points are significant to one another. This role is not arbitrary: by $L4$, its sufficient reason is the four axioms themselves, thanks to which $d$ is precisely a distance and not just any function of two arguments. From the role of distance unfold the qualitative *positions* on which all further analysis rests: “close” ($d < \varepsilon$) and “far” ($d \geq \varepsilon$), and, when distance is applied along a process, “converges” and “diverges.”[^2]

*Elements—the bearers* (the law $L1$ and the principle $P4$). The elements are the points of the space. In the rational metric these are the numbers of $ℚ$ themselves, finite as written; in the process metric (§ 1.4) the bearers will be *processes*, finite at every stage. By $L1$ each point is identical to itself—without this it could not be stably recognized across different comparisons. And the principle $P4$ explains the already noted feature of the type `d : X -> X -> Q`: the value of the distance at each comparison is a *finite rational* number, not an element of a completed “$ℝ$.” Actualization here is finite by the very arrangement; a “real” distance, should it be needed, will itself turn out to be a process (§ 1.4), not a ready element.

Let us gather the analysis into a table.

| Component | What it determines | E/R/R |
|---|---|---|
| carrier $X$ (points) | what is in the space | Element |
| $d : X \to X \to ℚ$ | measure of separatedness | Role |
| “close”/“far,” “converges”/“diverges” | role positions | Role |
| non-negativity, zero, symmetry | hold $d$ as a distance | Rule (concr.) |
| triangle inequality | constitution | Rule (concr.) |
| laws $L1$–$L5$ | universal layer | Rule (univ.) |

*Well-formedness.* The labeling is unambiguous: points are elements, distance is a role, the axioms are rules, and no component lays claim to two categories at once. There is no self-reference: distance works *over* points—by $L5$, an operation stands one level above its operands—and is not applied to itself. By the criterion of well-formedness introduced in Part I, the metric space is well-formed.

The analysis is no end in itself: it explains choices already made in the chapter. Why distance is *rational-valued* (§ 1.3.3): because elements are actualized finitely ($P4$). Why *separation* is placed outside the axioms of the abstract frame (§ 1.3.4): because it belongs to the *concrete* layer of rules of particular spaces, not to the universal one. Why precisely the *triangle* is called the constitution: because among the rules it alone binds scattered distances into a connected whole. And the same analysis sets the pattern for all of Part V: we will read topology, continuity, the derivative, and the integral as systems, each with its own E/R/R structure, unfolding it from the header of the corresponding file.

#### Distance with Values in the Rationals

One detail of the definition is essential and deserves a separate word. The distance function has the type `d : X -> X -> Q`: distance takes values in the *rational* numbers, not in some “real” ones.

At this level of formalization ToS chooses a *rational-valued* metric: every finite test of distance gives a value in $ℚ$. The choice has a rationale. Under $P4$ there is no completed set of real numbers; the “real” in ToS is itself a process. If distance took values in “$ℝ$,” it would no longer be a simple measure that outputs a ready number but a process—with its own representatives, equivalence, and proof of independence from the choice of representative. Metrics with values in the process reals *can* be introduced—this does not contradict $P4$, so long as such a distance is itself read in process terms—but they require a separate, later layer. The abstract frame of § 1.3 does not build this layer: it takes distance to be *rational*, so that at each comparison of two points $d$ outputs a concrete rational number. And when distance has to be considered as a process, this is done, as § 1.4 will show, not by replacing $ℚ$ with “$ℝ$” in the type of $d$, but by applying $d$ itself along a process, so that it generates a sequence of rational values.

#### Metric or Pseudometric: A Precise Caveat

Care is needed here; otherwise the abstract frame will sound stronger than it is. Among the four hypotheses of the section there is `d_zero`—but let us look closely at its form. `d_zero` asserts *only* that $d(x,x) = 0$: the distance from a point to itself is zero. This is *zero on the diagonal*.

The classical definition of a metric requires more, namely *strict separation*: $d(x,y) = 0 \Rightarrow x = y$, that is, zero distance is possible only between coinciding points. And precisely this stronger hypothesis is *absent* from the abstract section of `MetricSpace.v`: it is not among the four `Hypothesis` entries.

What does this mean? That the abstract section, strictly speaking, fixes not a full metric but a slightly weaker structure—if we keep to strict terminology, closer to a *pseudometric*. This is no omission: for many arguments (convergence, Cauchy, contraction) strict separation is not even needed, and the section honestly takes exactly the hypotheses that do the work. Where separation is required, it is proved *separately* for the concrete space. The rational distance has it: in `ProcessTopMetric.v` the lemma `qdist_zero_iff` establishes that $|x-y| = 0$ if and only if $x = y$. That is, the rational metric has separation, while the abstract frame does not presuppose it as a general hypothesis. The chapter marks this line between them so that a reader who strictly distinguishes a metric from a pseudometric does not take the abstract section for more than it asserts.

#### What Is Proved in the General Frame

Within this frame we introduce the key notions of analysis—those that all of Part V will need later—and prove several general lemmas. There are three notions: a *Cauchy sequence* in a metric space (its values come arbitrarily close to one another beyond some cutoff), the *limit* of a sequence, and a *contraction mapping*. In `MetricSpace.v` they correspond to `is_cauchy_metric`, `is_limit_metric`, and `is_contraction_metric`.

The lemmas are general facts, true in *every* metric space. Non-negativity with the arguments swapped (`d_nonneg_alt`). If a sequence converges to two limits, the distance between these limits is arbitrarily small (`limit_dist_zero`)—the germ of the uniqueness of the limit. Every convergent sequence is Cauchy (`cauchy_of_limit`)—one of the two classical implications between convergence and the Cauchy property. And several lemmas on contraction mappings: the contraction factor is non-negative and strictly less than one, and a contraction does not increase distances.

All this is general theory, proved once, for every metric space. `MetricSpace.v` carries eighteen verified lemmas and uses not a single axiom; of these, seven belong to the abstract section, and the rest belong to the metric on $ℚ$ and the $L^\infty$ metric on `QVec`, discussed below. Further constructions will rest on this general frame, beginning with the next section, where distance first becomes a process.

**Formalization of the subtopic:** [[math/db/src/foundation/Distinction.v.md|Distinction.v]] · [[math/db/src/LinearAlgebra.v.md|LinearAlgebra.v]] · [[math/db/src/process/ProcessTopMetric.v.md|ProcessTopMetric.v]] · [[math/db/src/ProcessGeneral.v.md|ProcessGeneral.v]] · [[math/db/src/stdlib/MetricSpace.v.md|MetricSpace.v]] · [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]]

## Distances between processes

### Two Process Distances: Pointwise and Finite-Horizon

*From the volume — [chapter 5.1, this section](<math/Volume/05 Topology and Analysis of Processes/01 Metric on Processes.md#two-process-distances-pointwise-and-finite-horizon>).*

#### Distance Ceases to Be a Number

Here is the ontological center of the chapter. In classical mathematics the distance between two real numbers $x$ and $y$ is *one number*, $d(x,y) \in ℝ$, ready and completed. Under $P4$ there is no completed $ℝ$, and the “reals” themselves are processes. What, then, is the distance between two processes?

The answer is predictable from the whole logic of Part IV: the distance between processes *is itself a process*. It is a quantity unfolding through levels of refinement, not a completed number. This agrees with the general ontology: everything that was a “real number” in the classical picture is a process in ToS, and distance is no exception. In the terms of the E/R/R analysis (§ 1.3.2) this means that the bearers, the Elements, are now processes—finite at every stage by $P4$—while the role of distance is preserved.

But caution is needed here, and in it lies the whole content of the section. The repository contains *two* different process constructions of distance, and they must not be confused. One is pointwise; the other is truncated, finite-horizon. Let us examine both.

#### Pointwise Distance and the Metric Cauchy Condition

The first construction is the most direct. Two processes $P$ and $Q$ are given; each is a function from the step number to a rational approximation. At each step $n$ they have rational values $P(n)$ and $Q(n)$, and between these rational values there is a distance—that very $|P(n) - Q(n)|$. Gathering these distances over all steps, we obtain a process:

$$
n \;\longmapsto\; |P(n) - Q(n)|.
$$

This is the *pointwise* distance: a process that gives, at each level, the rational discrepancy of the approximations. The object itself is the process, not its “limit value.”

Let us state precisely the status of this definition in the code. There is *no* ready name `rp_dist` for the function $n \mapsto |P(n)-Q(n)|$ in the supporting files of the chapter; the chapter introduces this pointwise distance as a notion. On the other hand, `ProcessTopMetric.v` contains a closely related construction that matters more for analysis—the *metric Cauchy condition*:

```coq
Definition metric_cauchy (a : RealProcess) : Prop :=
  forall eps, 0 < eps ->
    exists N, forall m n, (N <= m)%nat -> (N <= n)%nat ->
      qdist (a m) (a n) < eps.
```

A process $a$ satisfies `metric_cauchy` if its values, measured by the rational distance `qdist`, come arbitrarily close to one another beyond some cutoff. And `ProcessTopMetric.v` proves that this is exactly the ordinary process Cauchy condition:

```coq
Theorem metric_cauchy_equiv : forall a,
  is_Cauchy a <-> metric_cauchy a.
```

`metric_cauchy_equiv` is a bridge between two formulations: “being Cauchy” in the sense of Chapter 4.2 and “being Cauchy” in metric terms via `qdist` are one and the same. This is the best anchor for the thesis “metric as process”: the rational distance `qdist` is applied along a process, and the metric language fits exactly onto the Cauchy apparatus already built.

And one more caveat, concerning a natural expectation. One would like to say: if $P$ and $Q$ are both Cauchy processes, then the pointwise process of distances $n \mapsto |P(n)-Q(n)|$ is Cauchy too. In substance this is true, and the proof is short—by the triangle inequality for the rational absolute value:

$$
\bigl||P_m-Q_m| - |P_n-Q_n|\bigr| \;\leq\; |P_m-P_n| + |Q_m-Q_n|,
$$

so that if the right-hand terms are small (and they are small, since $P$ and $Q$ are Cauchy), the left-hand discrepancy is small as well. A lemma of exactly this kind—“the process of distances of two Cauchy processes is Cauchy”—is now proved: it is `cauchy_dist_is_cauchy` from the file `RealPointMetric.v`, and the estimate itself is recorded as the lemma `dist_of_dists_le`. It was not among the seven *supporting* files of this chapter, but the repository has it; so what is given here is no longer only a proof sketch: the estimate is secured by a separate theorem, and § 1.8.2 will show that, together with compatibility, it yields the metric on classes.

#### The Finite-Horizon Observable Distance

The second construction is a different one, and it must not be confused with the first. It is defined in `ProcessSpace.v` and is called `process_dist`:

```coq
Fixpoint process_dist_aux (f g : RealProcess) (n : nat) : Q :=
  match n with
  | O => Qabs (f 0%nat - g 0%nat)
  | S n' => process_dist_aux f g n' + Qpow (1#2) n * Qabs (f n - g n)
  end.

Definition process_dist (f g : RealProcess) (N : nat) : Q :=
  process_dist_aux f g N.
```

Let us read it carefully. `process_dist` $f\;g\;N$ for fixed $N$ is a *finite weighted sum*: over all steps from $0$ to $N$ the discrepancies $|f(k)-g(k)|$ are taken, each with the weight $(1/2)^k$, and added up. The result has an argument $N$, the horizon, and the sum *depends* on it.

Let us name this construction precisely: `process_dist` is a *finite-horizon observable distance*. It is the distance between two processes as seen *up to level $N$*, up to a finite horizon of observation. The farther the horizon $N$ is pushed, the more steps are taken into account; but for every fixed $N$ this is a finite rational quantity.

It is essential to see what `process_dist` is *not*. It is *not* the pointwise process of distances $n \mapsto |P(n)-Q(n)|$ from the previous subsection: there each step carries one discrepancy, here each horizon $N$ carries the accumulated weighted sum of all discrepancies up to it. (If, however, $f$ and $g$ are fixed and $N$ is let run through the step numbers, then the map $N \mapsto \texttt{process\_dist} f g N$ is itself a process—a process of *accumulated finite-horizon* distances; this is a different process from the pointwise $n \mapsto |P(n)-Q(n)|$, and the two must not be confused.) Nor is `process_dist` a limit distance between classes of processes: there is no passage to a limit in the definition, only a finite horizon. `process_dist` is a convenient measure of how far two processes have diverged *within the surveyable range*; the weight factor $(1/2)^k$ guarantees that distant steps contribute less and less.

Let us gather the three constructions of distance on processes into a table; it fixes the distinction on which the whole section rests:

| Construction | Type | What it measures |
|---|---|---|
| $n \mapsto |P(n)-Q(n)|$ | process over $ℚ$ | pointwise discrepancy at each level (a notion of the chapter; in the seven supporting files it has no name, outside them it is `rp_dist`, § 1.8.2) |
| `process_dist` $P Q N$ | $ℚ$, for fixed $N$ | weighted sum of discrepancies up to horizon $N$ |
| $N \mapsto \texttt{process\_dist} P Q N$ | process over $ℚ$ | accumulated finite-horizon distances |

The first row is the pointwise distance of § 1.4.2; the second is `process_dist` itself from `ProcessSpace.v`, a rational number for a given horizon; the third is the same `process_dist` read as a process in the horizon. All three are legitimate; mixing them is not.

#### ProcessSpace.v as an Infrastructure Layer

Around `process_dist` it is natural to build a small topological apparatus—and it has been built: `cylinder` (agreement of processes on the first $N$ coordinates within a radius), `process_ball` (a ball in the finite-horizon distance), `process_bounded` (boundedness of a process). Basic facts are proved: the distance from a process to itself is zero, the center lies in its ball, a constant process is bounded. All of this is gathered in the file `ProcessSpace.v`.

Here it is important to outline precisely what this layer *is* and what it is not. `ProcessSpace.v` is an *infrastructure* layer: it lays down the rudiments of a topology on the space of processes, but it does not build a full metric on the type of classes `RealPoint`. It contains a theorem with a grand name, `process_space_complete`, and here the chapter is obliged to call things by their proper names. Contrary to its name, `process_space_complete` is *not* a theorem about the completeness of the space of processes. If one reads its proof closely, it turns out to be a simple *conjunction of two already proved trivial lemmas*: “the distance from a process to itself is zero” and “the center lies in its ball.” It is a useful summary of two elementary facts, but not a statement that every Cauchy sequence of processes converges. The name promises more than the theorem gives, and our audit notes this directly. Genuine completeness—and why it is a *notion* here rather than a proved theorem—is the subject of § 1.6.

### The Metric over Processes and the General Scheme

*From the volume — [chapter 5.1, this section](<math/Volume/05 Topology and Analysis of Processes/01 Metric on Processes.md#the-metric-over-processes-and-the-general-scheme>).*

#### The Universal Process Type

Up to now processes have been Cauchy processes over $ℚ$—functions from the step number to a rational approximation. But the notion of a process is broader, and it is worth formalizing in the most general form: a process over an arbitrary type $A$ is simply a function from step numbers to $A$, a step-indexed computation that outputs a value of type $A$ at each step. In `ProcessGeneral.v` this is written as follows:

```coq
Definition GenProcess (A : Type) := nat -> A.
```

A Cauchy process is a particular case, $A = ℚ$. The binary process of Chapter 4.5 is a particular case, $A = \texttt{bool}$. `GenProcess` is the general form of them all.

Over this general type we also build a general apparatus: `observe` (read the value at step $n$), `prefix` (collect the first $n$ values into a list—a finite observation, in the spirit of $P4$), `process_map` (apply a function at each step), `const_process` (the constant process). All this is the content of `ProcessGeneral.v`.

#### The Generalized Cauchy Condition

The main thing the general scheme gives is the *generalized Cauchy condition*. Over any type $A$ equipped with a distance function $\mathit{dist} : A \to
A \to ℚ$, one can ask whether a process stabilizes:

```coq
Definition is_cauchy_gen {A : Type} (dist : A -> A -> Q)
                         (p : GenProcess A) : Prop :=
  forall eps : Q, 0 < eps ->
    exists N : nat, forall m n : nat,
      (N <= m)%nat -> (N <= n)%nat -> dist (p m) (p n) < eps.
```

Note that the distance $\mathit{dist}$ here again has values in $ℚ$—the same logic as in the abstract metric frame of § 1.3. `is_cauchy_gen` generalizes the Cauchy condition of Chapter 4.2 to any type with a rational distance. And it is worth making sure that the generalization has not drifted away from the original notion: for $A = ℚ$ with the distance $|x-y|$, the generalized condition coincides exactly with the ordinary Cauchy condition. This coincidence is confirmed by the lemma `cauchy_Q_equiv` from `ProcessGeneral.v`: `is_cauchy` and `is_cauchy_gen Qdist` are equivalent. In the terms of the analysis of § 1.3.2 this is the same role—distance as a measure of separatedness—generalized to an arbitrary carrier type $A$: the Elements change, while the role of distance itself remains.

A useful lemma of this layer is `process_map_cauchy`: a map that does not *increase* distances sends a Cauchy process to a Cauchy process. And a related one, already in `ProcessTopMetric.v`, is `cauchy_map_lipschitz`: a Lipschitz map preserves the Cauchy property. These lemmas are groundwork for continuity: they say that “good” maps respect convergence. We will return to continuity in § 5.3 of the volume.

#### The Name process_equiv in Different Files

A caveat about names is needed here—a small but important one, because without it confusion comes easily. The name `process_equiv` occurs in the repository in more than one sense.

In `ProcessGeneral.v`, `process_equiv` is a *generalized pointwise* relation: two processes are equivalent if they agree at each step with respect to a given relation $\mathit{eq}_A$ on $A$. In `ProcessCore.v` the name `process_equiv` is borne by a *different* relation, that of *the same limit* for rational processes: two Cauchy processes are equivalent if they converge to the same number (this is the relation of Chapter 4.3 by which the point was built as a class). And in `CauchyReal.v` the related relation of the same limit is called `cauchy_equiv`.

These are different relations, and the coincidence of names is only a coincidence of names. The chapter uses each in its *local* sense and, whenever it mentions `process_equiv`, means the relation defined in the file under discussion. Pointwise agreement (`ProcessGeneral.v`) and the same limit (`ProcessCore.v`) are not the same thing, and the chapter keeps this boundary.

#### The Bridge between Process Types

Part V constantly moves between two types: `CauchySeq` from `CauchyReal.v`, a record that combines a sequence with a proof of its Cauchy property, and `RealProcess` from `ProcessCore.v`, the bare process `nat -> Q`. One type is convenient when the Cauchy property has to be carried along; the other, when the process is regarded as pure computation.

So that the two lines do not remain non-communicating branches, a *bridge* must be built between these types—transitions there and back that preserve the Cauchy property and equivalence. This bridge is built in the file `ProcessBridge.v`: the link is technical but necessary, for without it the `CauchyReal` line and the `ProcessCore` line would develop separately. One more span is added to the same bridge by `ProcessGeneral.v`, in the lemma `cauchy_seq_is_gen_process`: every `CauchySeq` is, in particular, a `GenProcess` over $ℚ$ satisfying the generalized Cauchy condition. Thus the three levels—`CauchySeq`, `RealProcess`, and the general `GenProcess`—turn out to be stitched into one consistent picture, through which the following chapters of Part V will move freely.

**Formalization of the subtopic:** [[math/db/src/CauchyReal.v.md|CauchyReal.v]] · [[math/db/src/process/ProcessBridge.v.md|ProcessBridge.v]] · [[math/db/src/process/ProcessCore.v.md|ProcessCore.v]] · [[math/db/src/process/ProcessTopMetric.v.md|ProcessTopMetric.v]] · [[math/db/src/ProcessGeneral.v.md|ProcessGeneral.v]] · [[math/db/src/RealPointMetric.v.md|RealPointMetric.v]] · [[math/db/src/stdlib/ProcessSpace.v.md|ProcessSpace.v]]

## Completeness

### Completeness: Notion and Boundary

*From the volume — [chapter 5.1, this section](<math/Volume/05 Topology and Analysis of Processes/01 Metric on Processes.md#completeness-notion-and-boundary>).*

#### A Bold Line

This section is the most cautious in the chapter, and it has to begin with a direct thesis, stated without circumlocution.

**In this chapter completeness is first a *notion*; it becomes a theorem for one space—the classes `RealPoint`—in its own notation and at a named price.**

This must be said at once, because here runs the boundary beyond which the careful plan of Part V parts ways with the tempting but false claim that “process analysis is complete.” Chapter 5.1 builds the *definition* of completeness, shows where it remains a definition, and names the theorem into which it has been turned.

#### The Definition of Completeness

Let us begin with what it means for a metric space to be *complete*. This is the property of having “no holes”: a process whose values come close together necessarily converges to something, and this “something” is a point of the space itself. In other words, a space is complete if every Cauchy sequence of its points has a limit. In the abstract section of `MetricSpace.v` we write this as follows:

```coq
Definition is_complete_metric : Prop :=
  forall f : nat -> X, is_cauchy_metric f -> exists l : X, is_limit_metric f l.
```

And here the key word is `Definition`. `is_complete_metric` is a *definition*, a predicate: the *formulation* of the property “being complete.” By itself it asserts nothing about any concrete space. It says *what it means* to be complete, but it does not say that even one space has this property.

#### What Is Not in the Supporting Files

Now for an honest inventory. The seven supporting files of Chapter 5.1 contain *no* theorem that would prove completeness. There is no statement “$ℚ$ is complete” (nor can there be: $ℚ$ is precisely incomplete, since a process of rational approximations to an irrational number is Cauchy but has no rational limit). There is no statement “`CauchyReal` is complete.” There is no statement “the space of processes is complete.” The notion `is_complete_metric` is introduced, but it is not applied, as a proved theorem, to any space.

This is an *honest boundary*, neither a gap nor an unfinished piece of work: the completeness of a concrete process space is a substantive task of formalization. In the seven supporting files of the chapter it is not closed; it is closed outside them—for the space of classes, by the file `RealPointComplete.v` (of which more below).

It is worth specifying what exactly *is proved* about `CauchyReal`. The file `CauchyReal.v` contains the lemma `cauchy_complete_self` and related ones—properties of *the Cauchy representatives themselves*: say, that a process of rational approximations agrees with itself in a suitable sense. These are useful basic facts. But this is *not* full metric completeness of the quotient space of classes: a lemma about a property of a representative and a theorem that every Cauchy sequence of *classes* has a limit are statements of different scale; the second is proved separately, in `RealPointComplete.v`.

And—as already said in § 1.4—`process_space_complete` from `ProcessSpace.v`, despite its grand name, does not prove completeness: it is a conjunction of two trivial lemmas. The name contains the word “complete”; the theorem behind it does not.

#### The Cauchy Proof and a Computable Modulus

There is a tempting argument that must be examined carefully here, because it contains both a true kernel and a dangerous exaggeration. The argument runs as follows: the classical proof of the completeness of a metric space usually relies on the axiom of dependent choice—for each level of precision a suitable index has to be *chosen*; whereas in ToS, supposedly, no choice is needed, because a Cauchy process “already carries” a modulus of convergence.

There is a grain of truth here. The type `CauchySeq` combines a sequence with a proof of its Cauchy property; and in a constructive reading a Cauchy proof does indeed *point to a rule*: to a way of naming the cutoff for a given precision.

But the exaggeration is close at hand too, and it must be named. `CauchySeq` stores the proof of the Cauchy property in Prop—in the world of logical propositions. This is enough for a *logical* formalization of the Cauchy property. But it does *not automatically follow* that from such a proof one can *computationally extract* a modulus of convergence as *data*—as a function “given $\varepsilon$, produce $N$” that can be run to obtain a number. Extracting the modulus as a computable object requires an *informative* variant of the property—for example, the regular Cauchy condition (`is_Regular_
Cauchy` from `ProcessCore.v`) or an explicitly attached modulus. It is no accident that ToS
*distinguishes* `is_Cauchy` and `is_Regular_
Cauchy`: this distinction is exactly what separates the logical property from the one that carries computable data.

Therefore the chapter formulates this cautiously. Not “a Cauchy proof already is an algorithm,” but this: in the ToS reading, a Cauchy proof *points to* a rule for finding the cutoff; and for a computable implementation of this rule an *explicit* modulus or a regular variant of the Cauchy property is useful. The ontological thesis that in ToS existence and constructibility draw close remains in force as an expression of the processuality of the ontology of ToS and as an *interpretation*—but it is not an automatic property of every Prop proof, and the chapter does not pass it off as one.

#### Completeness of the Space of Classes: The Theorem and Its Price

The distinction drawn above receives an exact expression in the formalization. The file `RealPointComplete.v` proves the completeness of the space of classes `RealPoint`—in its own notation. A sequence of points is said to draw together (`class_cauchy`) if the distance `rp_dist` between its far members—and this distance is itself a point—is in the end no greater than any $\varepsilon$; a point $L$ is its limit (`class_limit`) if the distance from the far members to $L$ is small in the same way. Both formulations are correct on classes: replacing the representatives does not change them (`class_cauchy_compat`, `class_limit_compat`).

The limit is built by a diagonal: from the $k$-th point one approximation is taken—at that point’s own cutoff, after which its tail departs no farther than a quantity tending to zero. The diagonal process is a Cauchy process and serves as the limit (`diag_idx_converges`). The whole price of the theorem lies in where the cutoff comes from.

If the representatives are regular—the rate of convergence of each is known in advance (`is_Regular_Cauchy`)—the cutoff is computed, and the theorem `regular_class_complete` rests on no assumption at all. If the representatives are arbitrary, the cutoff of each point has to be *extracted* from the proof of its Cauchy property—from the statement “there exists an index.” This is the work of the Law of Sufficient Reason: the theorem `class_complete_L4` stands on `L4_witness`, applied to a countable family of points, and on it alone; it does not need `classic`.

Two caveats. The distance `rp_dist` takes its values in points, not in rational numbers, so the abstract predicate `is_complete_metric`—it is written for a rational-valued distance—does not literally apply to the space of classes: completeness is proved in the notation `class_cauchy` / `class_limit`. And the limit here is a process, assembled by a rule from the stages of the given processes; completeness is a property of this rule, not a property of a completed totality of points.

#### What Remains

Let us draw a line under the section. In the seven supporting files of Chapter 5.1 completeness is a *notion*: the definition `is_complete_metric`, clean and checkable, applied to no space. Completeness became a theorem outside these files and for one space—the classes `RealPoint`: on no assumption at all for regular representatives, on $L4$ for arbitrary ones. For bare processes `nat -> Q` with the finite-horizon distance `process_dist`, completeness literally fails, for the same reason of rational holes as on $ℚ$ itself (constant processes of rational approximations to $\sqrt{2}$ are Cauchy at every horizon, yet have no rational value at step zero), whereas the passage to completeness of the space of sequences of points `nat -> RealPoint` (or to the ultrametric of coordinate stabilization) remains a direction. This is the “infrastructure mode” of which § 1.1 gave warning: the notion is built, the theorem is named together with its price, the boundary is named, and neither is passed off as the other.

**Formalization of the subtopic:** [[math/db/src/CauchyReal.v.md|CauchyReal.v]] · [[math/db/src/process/ProcessCore.v.md|ProcessCore.v]] · [[math/db/src/RealPointComplete.v.md|RealPointComplete.v]] · [[math/db/src/RealPointMetric.v.md|RealPointMetric.v]] · [[math/db/src/stdlib/MetricSpace.v.md|MetricSpace.v]] · [[math/db/src/stdlib/ProcessSpace.v.md|ProcessSpace.v]] · [[math/db/src/ToS_Axioms.v.md|ToS_Axioms.v]]

## Formalization of the Topic

14 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/metric-spaces|formalization database]].

[[math/db/src/CauchyReal.v.md|CauchyReal.v]] · [[math/db/src/foundation/Distinction.v.md|Distinction.v]] · [[math/db/src/LinearAlgebra.v.md|LinearAlgebra.v]] · [[math/db/src/process/ProcessBridge.v.md|ProcessBridge.v]] · [[math/db/src/process/ProcessCore.v.md|ProcessCore.v]] · [[math/db/src/process/ProcessTopMetric.v.md|ProcessTopMetric.v]] · [[math/db/src/ProcessGeneral.v.md|ProcessGeneral.v]] · [[math/db/src/RealPointComplete.v.md|RealPointComplete.v]] · [[math/db/src/RealPointMetric.v.md|RealPointMetric.v]] · [[math/db/src/RealPointSetoid.v.md|RealPointSetoid.v]] · [[math/db/src/stdlib/MetricSpace.v.md|MetricSpace.v]] · [[math/db/src/stdlib/ProcessSpace.v.md|ProcessSpace.v]] · [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]] · [[math/db/src/ToS_Axioms.v.md|ToS_Axioms.v]]

<script src="/math/db/assets/math-cards.js?v=e361d79dfb" data-mc-boot></script>

---

[^1]: This is the verbatim E/R/R labeling in the header of the file `MetricSpace.v`; here it is only unfolded following the pattern of Part I.
[^2]: These four positions—`close` / `far` / `convergent` / `divergent`—are listed in the `Status` line of the header of `MetricSpace.v`.
