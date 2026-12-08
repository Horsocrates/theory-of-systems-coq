---
title: "Compactness"
description: "Topology › Compactness: Compactness over ℚ and the Lebesgue number; Total boundedness and ε-nets; The Bolzano–Weierstrass theorem."
translationOf: "math/topology/compactness.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=ff19423258" data-mc-css>

A topic of the branch [[math/topology/index|Topology]]: 3 subtopics. The text is assembled from sections of chapter 5.2 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#compactness-over-ℚ-and-the-lebesgue-number" data-router-ignore data-no-popover="true">Compactness over ℚ and the Lebesgue number</a><a href="#total-boundedness-and-ε-nets" data-router-ignore data-no-popover="true">Total boundedness and ε-nets</a><a href="#the-bolzanoweierstrass-theorem" data-router-ignore data-no-popover="true">The Bolzano–Weierstrass theorem</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## Compactness over ℚ and the Lebesgue number

### Compactness: Where $ℚ$ Reveals Its Incompleteness

*From the volume — [chapter 5.2, this section](<math/Volume/05 Topology and Analysis of Processes/02 Topology and Compactness.md#compactness-where-ℚ-reveals-its-incompleteness>).*

#### A Bold Line

This is the central and most demanding section of the chapter, and it has to begin with a direct thesis.

**The classical Heine–Borel theorem over $ℚ$ is *false*. And this is a mathematical fact, not a defect of the formalization.**

The classical Heine–Borel theorem asserts: every open cover of a closed bounded interval has a finite subcover. Over the real numbers this is true. Over the rationals it is not. The chapter neither hides this break nor passes off the desired as the proved: it shows *where* the boundary runs and *how* ToS works with it.

#### The Counterexample

Why the classical Heine–Borel theorem is false over $ℚ$ can be seen from a counterexample. The file `HeineBorel_ERR.v` records the general sense of the obstacle—the classical Heine–Borel theorem requires completeness, which $ℚ$ lacks—while the concrete construction is given here as the chapter’s own illustration.

Let us take an irrational number $\alpha$ lying inside the interval—say, $\alpha = \sqrt{2}/2$ on the interval $[0,1]$. For each rational point $x$ of the interval, let us set the radius

$$
C(x) = \tfrac{1}{2} |x - \alpha|.
$$

This radius is strictly positive: $x$ is rational and $\alpha$ is irrational, so they cannot coincide. Hence the cover is *valid*: each rational point $x$ is covered at least by its own ball.

But this cover has no finite subcover. Suppose a finite collection of centers $x_1, …, x_k$ is chosen. The quantity

$$
d \;=\; \min_i  |x_i - \alpha|
$$

is strictly positive, as the minimum of a finite collection of positive numbers. The ball around the center $x_i$ has radius $\tfrac12|x_i-\alpha|$ and therefore does not reach closer to $\alpha$ than $\tfrac12|x_i-\alpha| \ge
\tfrac12 d$: every point lying closer to $\alpha$ than $\tfrac12 d$ is covered by *none* of the chosen balls. Rational points in this neighborhood of $\alpha$ exist—by the density of $ℚ$—and none of the finitely many balls covers them. A finite collection of centers does not cover the whole rational interval.[^1]

It is essential to see what exactly breaks compactness. The gap at $\alpha$—an irrational point that is *absent* from $ℚ$ and takes no part in the set being covered—is the very “hole” through which the finiteness of the subcover leaks away. The balls shrink as they approach $\alpha$, and the half radius does not let them close over the gap.

The root lies in one word: *incompleteness*. The classical proof of Heine–Borel relies on completeness: nested intervals converge to a point, and this point *is bound to exist*. Over $ℚ$ it is not bound to exist: nested intervals can converge to an irrational gap. Compactness is exactly the place where $ℚ$ reveals the incompleteness of which Chapter 5.1 spoke as a notion. Here the notion becomes a tangible obstacle.

#### The Repair: The Lebesgue Number

We do not leave the broken theorem broken; we *repair* it. The counterexample pointed out what exactly breaks compactness: the radii of the cover can tend to zero at an irrational gap. Hence the repair: to add to the cover a condition that does not admit this pathology and keeps the radii from petering out. Such a condition is the *uniformity* of the cover, or, in classical terms, the existence of a *Lebesgue number*. In Rocq it is written as follows:

```coq
Definition uniform_cover (C : OpenCover) (a b delta : Q) : Prop :=
  delta > 0 /\ forall x : Q, a <= x <= b -> C x >= delta.
```

An ordinary cover (`valid_cover`) only requires that each point have a positive radius—and this, as the counterexample showed, is not enough. `uniform_cover` requires more: there exists a *single* positive $\delta$ that bounds every radius from below. The radii cannot “peter out”: they all have a common lower bound. This is the Lebesgue number: the scale at which the cover works *uniformly* over the whole interval.

With this condition, Heine–Borel is provable again. The argument is bisection: we divide the interval in half, then each half in half again. Since all radii are at least $\delta$, the subdivision can be stopped as soon as the width of a piece becomes less than $\delta$: such a piece is entirely covered by one ball. The Archimedean property of $ℚ$ guarantees that the required fineness is reached in a finite number of steps, and the finite subcover is assembled from a finite number of balls. This derivation is formalized in `HeineBorel_ERR.v` (the bisection descent: `hb_step`, `Qpow2`, `Heine_Borel_by_depth`) and assembled into the theorem:

```coq
Theorem Heine_Borel_uniform : forall (C : OpenCover) (a b delta : Q),
  a < b ->
  uniform_cover C a b delta ->
  exists centers : FiniteSubcover, covers_interval C centers a b.
```

Given a Lebesgue number, a finite subcover *exists*. The theorem `Heine_Borel` is the same statement with the hypothesis of the existence of a Lebesgue number made explicit.

#### What Is Proved and What Is Not

Let us be precise about what exactly has been established. What is proved is the *uniform* version of Heine–Borel, for covers that possess a Lebesgue number. *Full* classical compactness—“every cover has a finite subcover,” without the uniformity proviso—is *not* proved, and cannot be: the counterexample contradicts it. The chapter does not pass off `Heine_Borel_uniform` as the classical theorem. This is an honest repair: the theorem is restored on the class of covers on which it holds over $ℚ$ at all.

#### Axiom Status: What the Check Showed

And, as agreed in § 2.1, let us honestly mark where our argument rests on a law of logic. The file `HeineBorel_ERR.v` contains one step that is not constructive, the lemma `not_coverable_half`: if an interval is not covered by finitely many balls, then one of its halves is not covered either. The statement is true, but to indicate *which* half is not covered, the Law of Excluded Middle is needed; therefore the file imports `ToS_Axioms.v`, and this lemma uses `classic`. The restored theorem, however, takes another path—through the Lebesgue number—and does not depend on this lemma: for `Heine_Borel` and `Heine_Borel_uniform` the command `Print Assumptions` answers “Closed under the global context”—there are no assumptions.

Let us recall the agreement of § 2.1: `classic` is the technical Rocq implementation of $L3$, the Law of Excluded Middle of ToS. Appealing to it is an *explicit accounting of the level*, not a breach in rigor, and the chapter notes it wherever it occurs. The compactness layer, moreover, is *not homogeneous*. Some of its parts are fully constructive—for example, the restored Heine–Borel theorem, the total boundedness of an interval, and the construction of $\varepsilon$-nets, to which the chapter will turn in § 2.6. Others—for example, the bisection arguments about the uncoverable half or the infinitely inhabited half—rest on $L3$. To distinguish “proved constructively” from “proved with support from $L3$” is not pedantry here but an exact description of what each particular theorem stands on. This is precisely the sublayer of *Rules* resting on a law of logic that the analysis of § 2.2.4 singled out.

**Formalization of the subtopic:** [[math/db/src/HeineBorel_ERR.v.md|HeineBorel_ERR.v]] · [[math/db/src/QIntervalNotCompact.v.md|QIntervalNotCompact.v]] · [[math/db/src/ToS_Axioms.v.md|ToS_Axioms.v]]

## Total boundedness and ε-nets

*From the volume — [chapter 5.2, this section](<math/Volume/05 Topology and Analysis of Processes/02 Topology and Compactness.md#total-boundedness-and-varepsilon-nets>).*

### Another Approach to Compactness

Section 2.5 showed that the classical Heine–Borel theorem breaks down over $ℚ$, and repaired it with the condition of a Lebesgue number. Let us now come from another side: *part* of the same gap can be closed by a different notion, *total boundedness*, and over $ℚ$ this notion behaves much more tamely.

The idea is simple. Instead of speaking of covers by arbitrary balls, let us ask for little: that the whole set can be approximated by a *finite grid* of points with any precision given in advance. Such a grid is called an $\varepsilon$-net, and the property of an interval of having an $\varepsilon$-net for each $\varepsilon$ is called total boundedness. In Rocq (the file `HeineBorelComplete.v`) this is written as follows:

```coq
Definition eps_net (pts : list Q) (a b eps : Q) : Prop :=
  forall x : Q, a <= x <= b ->
    exists p : Q, In p pts /\ Qabs (x - p) < eps.

Definition totally_bounded (a b : Q) : Prop :=
  forall eps : Q, eps > 0 ->
    exists pts : list Q, eps_net pts a b eps.
```

`eps_net` is a finite list of points `pts` such that every point of the interval lies at a distance less than $\varepsilon$ from some point of the list. `totally_bounded` is the property of an interval of having such a net for *every* $\varepsilon$: however fine the required precision, a finite grid covering everything with that precision can be found.

### The Main Theorem: An Interval Is Totally Bounded

Let us establish the main thing: every closed interval is totally bounded. In `HeineBorelComplete.v` this is a theorem:

```coq
Theorem totally_bounded_interval : forall a b,
  a <= b -> totally_bounded a b.
```

And, what is important for the ontology of ToS, it is proved *constructively*, by direct construction of the grid. Given $\varepsilon$, we lay out over the interval a uniform rational grid with a step computed from $\varepsilon$ and present it as a finite list of points; every point of the interval turns out to be closer than $\varepsilon$ to some node of the grid. There is no appeal to the laws of logic: the grid is built explicitly (lemma `rational_eps_net`, nodes `grid_points`).

Unlike Heine–Borel, where a genuine difficulty arose over $ℚ$, the total boundedness of an interval is a constructive and unproblematic result. And this is understandable: total boundedness does not require a limit point to *exist*; it requires only that the interval can be *approximated* by a finite grid. And $ℚ$ knows how to approximate finitely without any completeness.

On the same foundation we also build a *bridge to uniform continuity*, groundwork for Chapter 5.3. A Lipschitz map is uniformly continuous (`lipschitz_uniform_cont`); this is the constructive replacement for the classical implication “continuity implies uniform continuity,” which is unprovable over $ℚ$. The sum, scaling, and composition of uniformly continuous functions are again uniformly continuous. `HeineBorelComplete.v` supplies this whole apparatus to Chapter 5.3.

### A Caveat on Axiom Status

An honest caveat is needed here—and it also illustrates a general rule of ToS auditing. The header of the file `HeineBorelComplete.v` declares the status “0 axioms.” But this is the status of the *file according to its header*, not of every theorem in it. Among the lemmas of the file is `mono_bounded_is_cauchy`—“a monotone bounded sequence is Cauchy”—and it *uses* `classic` (through the device `NNPP`, double-negation elimination).

There is no contradiction with the header; there is a reminder of the rule established back in Chapter 4.6: axiom status is checked for a *concrete theorem*, with the command `Print Assumptions`, not ascribed wholesale to a file. `totally_bounded_interval` and the construction of $\varepsilon$-nets are constructive. But `mono_bounded_is_cauchy` rests on $L3$—and, as agreed in § 2.1, this is an *explicit accounting of the level*: the given lemma stands on the Law of Excluded Middle of ToS, and the audit records this.

### A Computational Example: The Grid of an Interval

Total boundedness is a notion that is easy to make *tangible*. This is the third, computational layer of the exposition. Let us take the interval $[0,1]$ and count *how many points* an $\varepsilon$-grid needs for several levels of precision.

The grid is laid out with a step equal to $\varepsilon$; the number of points is the number of steps of length $\varepsilon$ that fit into the unit interval, plus one. Here is the result:

| Precision $\varepsilon$ | Grid step | Points sufficient for $[0,1]$ |
|---|---|---|
| $1/4$ | $1/4$ | $5$ |
| $1/8$ | $1/8$ | $9$ |
| $1/16$ | $1/16$ | $17$ |

Let us read the table. To cover $[0,1]$ with precision $1/4$, five points suffice—$0,\ 1/4,\ 1/2,\ 3/4,\ 1$: every point of the interval lies at a distance less than $1/4$ from one of them. With precision $1/8$, nine points. With precision $1/16$, seventeen. The grid is *finite* for every $\varepsilon$, and its size is computed directly: when $\varepsilon$ is halved, the number of points roughly doubles. This is total boundedness at work: a concrete finite table in place of the abstract “a grid exists.” And everything is computable—no completeness, no passage to a limit, only rational arithmetic.

One technical caveat. The table above shows the most intuitive grid, with a step of exactly $\varepsilon$. The *formal* proof in `HeineBorelComplete.v` is arranged more robustly: the lemma `rational_eps_net` builds a grid with a *half* step $\varepsilon/2$ to guarantee the strict inequality $|x - p| < \varepsilon$ without provisos about the endpoints. The table here is a pedagogical illustration of the orders of magnitude, not the literal `grid_points` of the proof; the code takes a grid twice as dense and thereby avoids fussing with the boundaries.

**Formalization of the subtopic:** [[math/db/src/analysis/DiscreteBolzanoWeierstrass.v.md|DiscreteBolzanoWeierstrass.v]] · [[math/db/src/analysis/HeineBorelComplete.v.md|HeineBorelComplete.v]]

## The Bolzano–Weierstrass theorem

### Bolzano–Weierstrass: Compactness through Bisection

*From the volume — [chapter 5.2, this section](<math/Volume/05 Topology and Analysis of Processes/02 Topology and Compactness.md#bolzanoweierstrass-compactness-through-bisection>).*

#### The Second Theorem of Compactness

Heine–Borel speaks of covers. Compactness also has a second face, dual to the first: the Bolzano–Weierstrass theorem, which speaks of *sequences*. Classically it is formulated as the existence of a convergent subsequence for every bounded sequence. The current formalization proves a close, Cauchy-compatible form. In the terms of ToS, where a limit is a process: every bounded sequence of rational numbers has a *cluster point*—a Cauchy process to which terms of the sequence with large indices come arbitrarily close. It is precisely this formulation—through a cluster point, not through an explicitly constructed subsequence $k : ℕ \to ℕ$—that will be proved.

To prove this theorem is our next step (its formalization is gathered in `BolzanoWeierstrass.v`). And at once, honestly and as agreed in § 2.1, a word about the basis on which it will stand. Unlike the total boundedness of § 2.6, Bolzano–Weierstrass will not be constructive: its proof rests on *two* laws of logic of ToS, $L3$ and $L4$. The header of `BolzanoWeierstrass.v` does not hide its axiom status and declares it directly: *“Axioms: classic ($L3$), L4_witness ($L4$)”*. The chapter makes this basis the crux of the section rather than a footnote in small print—and § 2.7.2 will show exactly where and why the laws of logic come into play.

#### Bisection and the Choice of a Half

The proof is a bisection akin to the one that worked in Heine–Borel, but applied to a sequence. We are given an interval $[a,b]$ in which a bounded sequence $s$ lies. We divide the interval in half. In one of the halves—in at least one—lie *infinitely many* terms of the sequence (there are infinitely many terms in all, and only two halves). We choose such a half, divide again, and so on. The result is a process of nested intervals whose width tends to zero; the “point” to which they contract is the cluster point.

There is exactly one non-constructive step in this argument, and we point it out directly instead of masking it. The step is the *choice of a half*; in Rocq it is written as follows:

```coq
Definition bw_step (s : nat -> Q) (st : BWState) : BWState.
Proof.
  destruct (L3_informative (bw_step_left s st)) as [H | H].
  - exact (mkBW (bw_left st) (bw_mid st)).
  - exact (mkBW (bw_mid st) (bw_right st)).
Defined.
```

To choose whether to go to the left half or to the right, one must *decide* whether the left half contains infinitely many terms. And this, in the general case, cannot be decided constructively: the check “infinitely many” does not terminate in finite time. This is where `L3_
informative` comes in—the informative form of the Law of Excluded Middle: it *settles* that one of the two possibilities holds and makes it possible to split into cases.
The lemma `infinite_pigeonhole`—the infinite version of the pigeonhole principle, “at least one half contains infinitely many”—uses `classic` for the same reason.

By the convention of § 2.1, `L3_informative` and `classic` are technical Rocq implementations of $L3$. The choice of a half rests on the Law of Excluded Middle of ToS. This is the honestly presented structure of the proof, *not* a flaw in it. The Bolzano–Weierstrass bisection is non-constructive *by its very nature*: the “inhabited” half cannot be computed; it can only be *named* by $L3$. ToS accepts $L3$ as a law of logic, and therefore in ToS the theorem is *provable*; but it is provable precisely *with support from a law of logic*, not from pure computation, and the chapter says so directly.

Let us also specify the character of this step. `bw_step` chooses a half by a *classical case analysis* on the proposition “the left half contains infinitely many terms,” via `L3_informative`. This is *not* a full-fledged algorithm for constructing a subsequence by indices, nor a choice of a minimal index. The Bolzano–Weierstrass bisection is a process of constructing nested intervals and a Cauchy cluster point; the non-constructivity is concentrated in exactly one place—in maintaining the status of the “inhabited half” through case analysis—and nowhere else.

#### The Main Theorem

The remaining properties of the bisection are constructive and worked out in detail: each step preserves nesting and the “inhabitedness” of the chosen half; the width after $n$ steps does not exceed $(b-a)/2^n$ and, via the Archimedean property (`bw_width_to_zero`), tends to zero; and the left and right endpoints form Cauchy processes. Putting the choice of a half together with these properties, we obtain the main theorem; in `BolzanoWeierstrass.v` it is written as follows:

```coq
Theorem bolzano_weierstrass : forall (s : nat -> Q) (a b : Q),
  a < b -> bounded_seq s a b ->
  exists L : CauchySeq, is_cluster_point s L.
```

Every bounded sequence in $[a,b]$ has a cluster point, and this point is presented as a `CauchySeq`, a Cauchy process. The predicate `is_cluster_point` is defined in a Cauchy-compatible way: for any precision and any index threshold there is a term of the sequence with a larger index lying closer to the cluster point than required. A dual pair of theorems, `monotone_bounded_cauchy` and `decreasing_bounded_cauchy`, adds that a monotone bounded sequence is itself Cauchy.

#### Bisection as a Process

It remains to translate the result into the process language of ToS; this wrapper is carried by the file `ProcessBW.v`. We regard the left and right endpoints of the bisection as processes over $ℚ$ (`bw_left_process` and `bw_right_process`) and establish that they are monotone (the left ones increase, the right ones decrease), that both are Cauchy, and that they converge to one limit. The theorem `bw_is_process_construction` assembles this into a single E/R/R picture, and `bw_convergence_rate` fixes the rate, $1/2$: the interval is halved at each step.

The process wrapper does not change the axiomatic basis: it adds nothing and takes nothing away, carrying over into the language of processes the theorem as it is—proved, with support from $L3$ and $L4$. The header of `ProcessBW.v` records exactly this: *“classic (inherited from BolzanoWeierstrass)”*.

Ontologically, the Bolzano–Weierstrass bisection is a pure specimen of a ToS process. The cluster point is not given in advance; it is *built*—step by step, division after division, choice of an inhabited half after choice. The result is a Cauchy process unfolding at the rate $1/2$. What classical mathematics has as a ready “limit point” is a process here; and the only place where the process rests on a law of logic rather than on computation is the honestly named choice of a half.

**Formalization of the subtopic:** [[math/db/src/analysis/BolzanoWeierstrass.v.md|BolzanoWeierstrass.v]] · [[math/db/src/CauchyReal.v.md|CauchyReal.v]] · [[math/db/src/process/ProcessBW.v.md|ProcessBW.v]] · [[math/db/src/ToS_Axioms.v.md|ToS_Axioms.v]]

## Formalization of the Topic

8 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/compactness|formalization database]].

[[math/db/src/analysis/BolzanoWeierstrass.v.md|BolzanoWeierstrass.v]] · [[math/db/src/analysis/DiscreteBolzanoWeierstrass.v.md|DiscreteBolzanoWeierstrass.v]] · [[math/db/src/analysis/HeineBorelComplete.v.md|HeineBorelComplete.v]] · [[math/db/src/CauchyReal.v.md|CauchyReal.v]] · [[math/db/src/HeineBorel_ERR.v.md|HeineBorel_ERR.v]] · [[math/db/src/process/ProcessBW.v.md|ProcessBW.v]] · [[math/db/src/QIntervalNotCompact.v.md|QIntervalNotCompact.v]] · [[math/db/src/ToS_Axioms.v.md|ToS_Axioms.v]]

<script src="/math/db/assets/math-cards.js?v=e361d79dfb" data-mc-boot></script>

---

[^1]: This concrete construction is now machine-checked as well—as a *standalone* 0-axiom theorem, not only as the general sense of the obstacle. For $[1,2]\capℚ$ an explicit open cover $U_k=\{x : |x^2-2| > 1/(k{+}1)\}$ is given: it covers the whole rational interval (`covers`, since $x^2\neq 2$) but has no finite subcover (`no_finite_subcover`)—at the cut $\sqrt2$ the quantity $|x^2-2|$ decreases to zero faster than any finite threshold. Together they give `Q_interval_not_compact`; the witness is provided by Pell approximations of $\sqrt2$. Machine-checked, 5 Qed, 0 axioms.
