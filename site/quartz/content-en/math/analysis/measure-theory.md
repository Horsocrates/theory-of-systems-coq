---
title: "Measure Theory and the Lebesgue Integral"
description: "Analysis › Measure Theory and the Lebesgue Integral: Measure from the integral; The domain-explicit majorant; Lebesgue measure and Jordan content; Lebesgue measure on the process continuum; Null sets: countable sets and the Cantor set; Measure without the axiom of choice; Measurable functions and the Lebesgue integral; Convergence theorems: Beppo Levi, dominated, Fatou; The Radon–Nikodym theorem."
translationOf: "math/analysis/measure-theory.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=a5c6f6c1b6" data-mc-css>

A topic of the branch [[math/analysis/index|Analysis]]: 9 subtopics. The text is assembled from sections of chapters 6.1, 6.2, 6.3, 6.4 and 6.5 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#measure-from-the-integral" data-router-ignore data-no-popover="true">Measure from the integral</a><a href="#the-domain-explicit-majorant" data-router-ignore data-no-popover="true">The domain-explicit majorant</a><a href="#lebesgue-measure-and-jordan-content" data-router-ignore data-no-popover="true">Lebesgue measure and Jordan content</a><a href="#lebesgue-measure-on-the-process-continuum" data-router-ignore data-no-popover="true">Lebesgue measure on the process continuum</a><a href="#null-sets-countable-sets-and-the-cantor-set" data-router-ignore data-no-popover="true">Null sets: countable sets and the Cantor set</a><a href="#measure-without-the-axiom-of-choice" data-router-ignore data-no-popover="true">Measure without the axiom of choice</a><a href="#measurable-functions-and-the-lebesgue-integral" data-router-ignore data-no-popover="true">Measurable functions and the Lebesgue integral</a><a href="#convergence-theorems-beppo-levi-dominated-fatou" data-router-ignore data-no-popover="true">Convergence theorems: Beppo Levi, dominated, Fatou</a><a href="#the-radonnikodym-theorem" data-router-ignore data-no-popover="true">The Radon–Nikodym theorem</a><a href="#err-analysis" data-router-ignore data-no-popover="true">E/R/R Analysis</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## Measure from the integral

### Measure from the Integral, Not from a $\sigma$-Algebra

*From the volume — [chapter 6.1, this section](<math/Volume/06 Measure and Integration/01 Measure as a Process of Assignment.md#measure-from-the-integral-not-from-a-sigma-algebra>).*

#### Reversing the Textbook Order

The textbook introduces measure first: a $\sigma$-algebra $\Sigma$ of “measurable sets” is given, on it a function $\mu\colon \Sigma \to [0,\infty]$, and only then, on top of the measure, is the integral built. This order presupposes $\Sigma$ to be *given in advance*—a completed collection of all the sets to which a measure has already been assigned. It is precisely into this presupposition that the Axiom of Choice is built: to speak of sets to which a measure *cannot* be assigned (Vitali), one must first have a completed totality of all subsets from which such a set is “chosen.”

ToS goes the opposite way, following the Bishop–Cheng line: *first the integral, then measure from it.*[^1] The integral has already been built in Part V as a process of accumulation over ℚ. The measure of a set $A$ is defined as the integral of its *indicator*, the characteristic function $\chi_A$, equal to one on $A$ and zero outside it:

$$
\mu(A) \;=\; I(\chi_A).
$$

*Measure is not a marking of a set given in advance but a rule: integrate the indicator. The domain on which the rule works is itself outlined by a process, not given as a ready $\sigma$-algebra.*

#### The Interval: Measure without a Limit

For an interval $[c,d]$ the indicator $\chi_{[c,d]}$ already *is* a step function—a step of height $1$ on $[c,d]$. Its integral requires no passage to the limit: it is the area of a rectangle with sides $1$ and $d-c$. Therefore

$$
\mu([c,d]) \;=\; I(\chi_{[c,d]}) \;=\; 1\cdot(d-c) \;=\; d-c,
$$

and this equality is proved as an exact identity over ℚ, without axioms.[^2] The length $d-c$ is not postulated here as the “measure of the interval” but *computed* from the integral; the agreement with the naive length is a result, not a definition.

#### The Measurable Is the Distinguishable

What does “the set $A$ is measurable” mean in this order? Not “belongs to a $\sigma$-algebra given in advance,” but this: *its indicator is approximated by step functions*, that is, the boundary of $A$ can be outlined with arbitrary precision by finite rational data. This is exactly the sense of “distinguishability” that runs through the whole present volume: the measurable is what a process of finite approximations is able to *separate* from its complement.[^3]

*Measurability is not membership in a completed collection but a role that a set plays with respect to the process of approximation: being separable by finite data.*

Let us state the formal status. In the code this thesis is so far implemented at the basic interval/step level: the characteristic step functions of intervals and the measure of an interval are built. The general predicate “a set $A$ is measurable if and only if its indicator is approximated by step functions” for an arbitrary set is a substantive *reading* and the direction of the next layer, not a theory already fully built in this file.[^4]

From this one sees at once why in this order there is no place for a non-measurable set as an “exception”: Vitali non-measurability is not a property of some concretely presented set but a statement about the completed collection of all subsets, which ToS simply does not have. We will return to this in Chapter 6.2; here it matters only that the question “what if $A$ is non-measurable?” does not precede measure in our order but falls away together with the renunciation of completed totality.

### Nonnegativity and Finite Additivity

*From the volume — [chapter 6.1, this section](<math/Volume/06 Measure and Integration/01 Measure as a Process of Assignment.md#nonnegativity-and-finite-additivity>).*

#### Nonnegativity as a Consequence, Not an Axiom

In Carathéodory’s axiomatics nonnegativity $\mu(A)\ge 0$ is postulated—it is the first axiom of measure. In our order there is nothing to postulate: the indicator $\chi_A$ is nonnegative, the integral of a nonnegative step function is nonnegative, and hence $\mu(A)=I(\chi_A)\ge 0$ *by construction*.[^5] The same holds for the other “axioms of measure”: at the interval/step level the corresponding properties of measure turn out to be *theorems* about the construction.

*Structural nonnegativity*: the properties of measure are not imposed on it from outside by a list of axioms but are traced in the very rule of assignment.

#### Finite Additivity, Monotonicity, the Point

For two *adjacent* intervals $[a,b]$ and $[b,c]$ the indicator of the union is the sum of the indicators, and the integral is additive—therefore their total measure equals $\mu([a,c])$. This is the *base case* of finite additivity; general additivity for an arbitrary list of disjoint intervals would be a natural extension of the same scheme.[^6] Monotonicity is just as transparent: if $A\subseteq B$, then $\chi_A\le\chi_B$ pointwise, and the integral preserves order, hence $\mu(A)\le\mu(B)$. Finally, the measure of a point is zero: the degenerate interval $[a,a]$ gives a rectangle of zero width.

In parallel, the process line contains an *infrastructure* of measure as a process: processes of indicators, the rational interval measure $q_measure=d-c$, outer covers, and predicates for sets of measure zero.[^7] This is not a single factored object “Lebesgue measure” in general form but a set of bridges that allow measure to be *read* as a process of approximation to a number, in the spirit of P4.

### Countable Additivity as Convergence of a Process

*From the volume — [chapter 6.1, this section](<math/Volume/06 Measure and Integration/01 Measure as a Process of Assignment.md#countable-additivity-as-convergence-of-a-process>).*

#### Where Infinity Hides

Countable ($\sigma$-) additivity is the heart of measure theory: for a countable family of pairwise disjoint sets $A_1,A_2,A_3,…$

$$
\mu\Big(\bigsqcup_{k} A_k\Big) \;=\; \sum_{k} \mu(A_k).
$$

Here there are two completed infinities at once: the *completed* countable union $\bigsqcup_k A_k$ on the left and the *completed* sum of the series on the right. The classical theory takes both as ready objects. ToS takes neither as ready—and precisely for this reason can say something exact about $\sigma$-additivity instead of postulating it.

#### The Accumulation of Measure as a Monotone Bounded Process

Let us read the equality as a statement about a *process of accumulation*. The partial sum

$$
S_n \;=\; \sum_{k<n} \mu(A_k)
$$

is the measure of the union of the first $n$ pieces, a finite quantity available at every stage. Since every $\mu(A_k)\ge 0$, the sequence $S_n$ *increases monotonically*.[^8] If all the $A_k$ lie in one bounded interval $[c,d]$ (as happens in practice), then their disjoint pieces taken together cover no more than $[c,d]$, and therefore $S_n\le d-c$ for all $n$: the process is *bounded*.

And a monotone bounded process over ℚ *converges*: it forms a Cauchy sequence.[^9] Thus the *provable core* of $\sigma$-additivity in our reading is a theorem: the process of partial sums of measures converges.

**$\sigma$-additivity is not an equality of two completed
infinities but the convergence of the process of partial sums of measures.** The limit that the classical theory writes as $\mu(\bigsqcup_k A_k)$ is a *role*, the value to which the process converges; reading it as the measure of the countable union is a substantive role of the process, not a built object of a completed union.

#### The Honest Price

There is exactly one price, and it is named. The step “a monotone bounded process converges” is classical: it relies on the Law of Excluded Middle (L3) in the same sense in which the theorem on the monotone convergence of processes rests on it (`monotone_bounded_Cauchy` in the process arithmetic).[^10] The *completed* union $\bigsqcup_k A_k$ as a self-standing object, however, is something ToS does not build: it would remain an actual infinity, which P4 does not admit. But for the content of the theory it is not needed: everything that $\sigma$-additivity says is expressed by the convergence of the process $S_n$, and the convergence is proved.

**Formalization of the subtopic:** [[math/db/src/analysis/LebesgueMeasure.v.md|LebesgueMeasure.v]] · [[math/db/src/process/ProcessArithmetic.v.md|ProcessArithmetic.v]] · [[math/db/src/process/ProcessMeasureIntervals.v.md|ProcessMeasureIntervals.v]] · [[math/db/src/process/ProcessMeasureTheory.v.md|ProcessMeasureTheory.v]] · [[math/db/src/process/ProcessSigmaAdditive.v.md|ProcessSigmaAdditive.v]]

## The domain-explicit majorant

### The Domain-Explicit Dominating Function—the Method of Part VI

*From the volume — [chapter 6.1, this section](<math/Volume/06 Measure and Integration/01 Measure as a Process of Assignment.md#the-domain-explicit-dominating-functionthe-method-of-part-vi>).*

There is a place where the Axiom of Choice enters measure theory more quietly than in Vitali, and therefore more dangerously: the convergence theorems. Their formulations again and again begin with the words “let there exist an integrable dominating function $g$ such that $|f_n|\le g$…”—and in the classical exposition this $g$ is often obtained nonconstructively, “by existence.”

ToS turns silent existence into an *explicit parameter*. The dominating function $g$ is not “some existing function” but a *given* function, presented by a hypothesis; the theorem speaks of a pair $(f_n, g)$, where $g$ is *shown* rather than summoned into existence.[^11] This is a direct application of P4 in the form “existence $\to$ witness” (L4): where the classical theory chooses a dominating function from a completed collection, ToS requires it to be *built and presented*.

*The domain-explicit dominating function is the recurring method of Part VI: whenever the classical theory silently chooses a controlling object, ToS makes it an explicit parameter of the construction.*

This device is not a reservation for the sake of purity; it is what makes the convergence theorems constructive without the Axiom of Choice. In Chapter 6.4 it carries the whole dominated convergence theorem: with $g$ as a parameter, what remains is the purely constructive estimate $| I(f_n)-I(f) |\le I(|f_n-f|)$ and the squeezing of the residual—and then the convergence of the integrals follows *without a single axiom*.[^12]

### The Domain-Explicit Dominating Function

*From the volume — [chapter 6.4, this section](<math/Volume/06 Measure and Integration/04 Convergence Theorems Monotone and Dominated.md#the-domain-explicit-dominating-function>).*

Before passing to dominated convergence, let us return to the method announced in Chapter 6.1: *the dominating function is an explicit parameter, not an object existing by default.* The classical formulation begins with the words “let there exist an integrable $g$ such that $|f_n|\le g$…,” and in the classical proof this $g$ is often given as an existing upper envelope of a class of functions or as a consequence of a previous theorem, rather than presented as data. In ToS $g$ is a *given* function, presented by a hypothesis; domination is a relation that takes $g$ as an explicit argument.[^13]

*Where the classical theory silently chooses a controlling function from a completed collection, ToS requires it to be built and shown.*

It is precisely the explicitness of the dominating function that makes dominated convergence constructive without the Axiom of Choice: with $g$ in hand, what remains is the purely finite arithmetic of estimates, to which we now pass.

**Formalization of the subtopic:** [[math/db/src/process/ProcessConvergenceTheorems.v.md|ProcessConvergenceTheorems.v]] · [[math/db/src/process/ProcessDCT.v.md|ProcessDCT.v]] · [[math/db/src/process/ProcessFatou.v.md|ProcessFatou.v]]

## Lebesgue measure and Jordan content

### Lebesgue Measure versus Jordan Content

*From the volume — [chapter 6.1, this section](<math/Volume/06 Measure and Integration/01 Measure as a Process of Assignment.md#lebesgue-measure-versus-jordan-content>).*

It is useful to see in what way the constructed measure is stronger than a naive “volume.” Jordan content measures a set by finite covers of intervals: one takes a finite collection of intervals covering the set from outside and a finite collection inscribed inside, and checks whether the two estimates meet. This is a *finitely* additive measure, and no more.

The difference between it and Lebesgue measure is exactly one step: from *finite* accumulation to *countable*, that is, to the convergent process of § “Countable Additivity as Convergence of a Process.” And this step has content. Consider the rational points of an interval, the set $ℚ\cap[c,d]$. By Jordan it is *non-measurable*: from inside, not a single interval of positive length fits into it (between any two rationals there is an irrational process whose point the rationals do not fill), and from outside it cannot be covered by finitely many intervals of total length less than the whole length $d-c$. The inner and outer estimates do not meet—the Jordan content is undefined.

Lebesgue measure, in the process reading, gives $ℚ\cap[c,d]$ *zero*. The reason is precisely countability: the rationals can be enumerated (Chapter 3.3), and then the $k$-th point can be covered by an interval whose length decreases geometrically, so that the total length of the cover is a process converging to zero.[^14]

*Lebesgue is stronger than Jordan exactly where finite accumulation gives way to a convergent process. “Lebesgue measure beyond Jordan” is “process beyond the finite.”*

And here the price and the gain of renouncing completed totality are visible at once. The countable set $ℚ\cap[c,d]$ is “uncountably small” in measure, although “dense” in arrangement: measure and cardinality answer different questions about the process, and to confuse them is a category mistake. This is the same diagnosis that guided Part IV.

**Formalization of the subtopic:** [[math/db/src/process/ProcessCantorMeasure.v.md|ProcessCantorMeasure.v]] · [[math/db/src/process/ProcessMeasureIntervals.v.md|ProcessMeasureIntervals.v]] · [[math/db/src/process/ProcessNullCovers.v.md|ProcessNullCovers.v]] · [[math/db/src/process/ProcessRationalsNull.v.md|ProcessRationalsNull.v]]

## Lebesgue measure on the process continuum

### The Interval and Its Invariance

*From the volume — [chapter 6.2, this section](<math/Volume/06 Measure and Integration/02 Lebesgue Measure on the Process Continuum.md#the-interval-and-its-invariance>).*

The point of support is the measure of an interval. It depends *only on the width*, not on the position: a translation of the interval along the continuum does not change the measure, and a dilation changes it proportionally. Both invariances are proved as exact identities over ℚ.[^15]

*The measure of an interval is not a marking of position but the width of a process of distinction: where the interval stands is indifferent to the measure.*

This already has content. Translation invariance is the very property that in classical theory serves as the *defining* one for Lebesgue measure (the unique translation-invariant measure on the line normalized by the unit interval). For us it is not postulated but *computed* from the fact that the integral of the indicator depends only on the width of the step. A degenerate interval—a single point—has measure zero: a rectangle of zero width. From this it is already visible that “measure zero” does not mean “empty”: measure and how populated a set is are different questions, and this fork will become the main one in § “Sets of Measure Zero: The Countable and the Cantor Set.”

### From Intervals to Unions

*From the volume — [chapter 6.2, this section](<math/Volume/06 Measure and Integration/02 Lebesgue Measure on the Process Continuum.md#from-intervals-to-unions>).*

The next step is unions. For a *finite* collection of disjoint intervals the measure of the union is the sum of the measures; the base case of two adjacent intervals is proved, $\mu([a,b])+\mu([b,c])=\mu([a,c])$, and the general finite case is a natural repetition of this scheme.[^16]

For a *countable* collection the result of Chapter 6.1 works: the partial sums of measures $S_n=\sum_{k<n}\mu(A_k)$ increase monotonically when the terms are nonnegative, are bounded when the total mass is finite, and therefore form a convergent (Cauchy) process.[^17] The measure of a countable union is, in our reading, the *role-limit* of this process; the completed union $\bigsqcup_k A_k$ as a ready object is not built—it would remain an actual infinity, which P4 does not admit. The substantive part, the convergence of the accumulation of measure, is proved; it does not need the completed object.

### What Outer Measure Would Be—and Why It Is Not Here

*From the volume — [chapter 6.2, this section](<math/Volume/06 Measure and Integration/02 Lebesgue Measure on the Process Continuum.md#what-outer-measure-would-beand-why-it-is-not-here>).*

At this point the textbook builds *outer measure*: it covers a set by countable collections of intervals and takes the infimum of the total lengths over all covers; then Carathéodory measurability selects the “good” sets by a condition on the splitting of any test set. This is a powerful apparatus—and in our order it is *not needed*.

The reason is simple: measurability for us is already defined differently—as distinguishability, that is, the approximability of the indicator by step functions—and measure as the integral of this indicator. Outer measure and Carathéodory are an alternative route to the same concept, not its foundation. Therefore in ToS they can be introduced as a *classical comparison*, but the spine of the exposition goes past them: *$\sigma$-algebras are not built, and the infimum over all covers is not taken as a completed object.* Here lies the relief that comes from renouncing the Axiom of Choice: a good half of the “fear without AC” concerned precisely the completed $\sigma$-algebra and the nonconstructive infimum, which simply do not arise here.[^18]

### Measure on the Whole Process Continuum

*From the volume — [chapter 6.2, this section](<math/Volume/06 Measure and Integration/02 Lebesgue Measure on the Process Continuum.md#measure-on-the-whole-process-continuum>).*

There remains the question of measure on the *whole* continuum, not on a separate interval. Here ToS stays true to itself: “the whole line” is not a completed object, and therefore measure on it is not a function on a ready collection but a process. The measure of a set $A$ on the whole line is naturally read as the process of its measures on growing intervals $[-N,N]$: for each $N$ the quantity is finite and available, and “measure on the whole continuum” is the role-limit of this expanding process.

This remains a *program* in the same sense as the completed countable union: the finite approximations (the measure on $[-N,N]$) are provable, while the completed limit object is not actualized. In substance nothing is lost: any concrete question about measure concerns a bounded region and is decided at a finite stage $N$.

**Formalization of the subtopic:** [[math/db/src/analysis/LebesgueMeasure.v.md|LebesgueMeasure.v]] · [[math/db/src/CauchyReal.v.md|CauchyReal.v]] · [[math/db/src/MonotoneConvergence.v.md|MonotoneConvergence.v]] · [[math/db/src/nonstandard/SeedMeasureBridge.v.md|SeedMeasureBridge.v]] · [[math/db/src/process/ProcessMeasureIntervals.v.md|ProcessMeasureIntervals.v]] · [[math/db/src/process/ProcessSigmaAdditive.v.md|ProcessSigmaAdditive.v]]

## Null sets: countable sets and the Cantor set

### Sets of Measure Zero: The Countable and the Cantor Set

*From the volume — [chapter 6.2, this section](<math/Volume/06 Measure and Integration/02 Lebesgue Measure on the Process Continuum.md#sets-of-measure-zero-the-countable-and-the-cantor-set>).*

Here the rule-measure shows its strength. A set has *measure zero* if it can be covered by intervals of arbitrarily small total length—more precisely, if the total length of the cover is a process converging to zero. In ToS this is the definition: not “the infimum equals zero” (a completed operation) but *the presence of a covering process converging to $0$*.

#### The Rational Points of an Interval

The rational points of an interval, the set $ℚ\cap[c,d]$, are countable: they can be enumerated (Chapter 3.3, an explicit traversal). Then the $k$-th point is covered by an interval of geometrically decreasing length, and at stage $n$ the total length of the cover behaves like
$(1/2)^n$—a process converging to zero. Hence $ℚ\cap[c,d]$ has measure zero.[^19]

*A countable dense set can have measure zero: “densely arranged” and “large in measure” are different questions about the process.*

#### The Cantor Set

This gap is seen even more sharply in the Cantor set. It is built by trisection: from an interval the middle third is removed, from each remainder again the middle third, and so on; at stage $n$ there remain $2^n$ intervals of length $3^{-n}$, of total length
$(2/3)^n$. This total length is a covering process converging to zero, so the Cantor set has measure zero.[^20] But the Cantor set, unlike the rational points, is *classically uncountable*: it has the cardinality of the continuum. In the present process line only its *measure zero* is proved; uncountability is taken as a classical and structural reading—through the binary branchings of the stages, in the spirit of the uncountability of processes (Chapter 4.4)—and no separate Rocq theorem on the cardinality of the Cantor set itself is used here.

**Uncountable—yet of measure zero.** This is not a paradox but a separation of two questions: *counting* asks how many distinguishable processes fit into a set, and *measure* asks what total width they occupy. The Cantor set is classically uncountable by the first question and *provably* null by the second. To mix them up is a category mistake, of the same nature as the other diagnoses of the volume.

The three sets build up the full picture: the rational points (countable, measure zero), the Cantor set (uncountable, measure zero), the whole interval (uncountable, measure $d-c$). *Cardinality and measure are independent*: neither determines the other; both are answers to different questions about the processes that populate the continuum.

**Formalization of the subtopic:** [[math/db/src/process/ProcessCantorMeasure.v.md|ProcessCantorMeasure.v]] · [[math/db/src/process/ProcessNullCovers.v.md|ProcessNullCovers.v]] · [[math/db/src/process/ProcessRationalsNull.v.md|ProcessRationalsNull.v]]

## Measure without the axiom of choice

### What Is Lost without the Axiom of Choice—and Why It Is Not a Loss

*From the volume — [chapter 6.2, this section](<math/Volume/06 Measure and Integration/02 Lebesgue Measure on the Process Continuum.md#what-is-lost-without-the-axiom-of-choiceand-why-it-is-not-a-loss>).*

Classical measure theory knows sets to which measure *cannot* be assigned—the Vitali set—and paradoxical decompositions of the ball (Banach–Tarski) that double the volume. Both constructions rest on one and the same thing: on the *completed* collection of all subsets of the continuum and on the *external choice* of a representative from each equivalence class, that is, on the Axiom of Choice over a ready totality.

In our order neither of these exists as an ontological bearer. P4 does not actualize the completed collection of all subsets; the external choice of a representative from an uncountable family of classes is exactly the operation over completed infinity that ToS replaces with a constructive witness (L4: existence $\to$ presentation), and here there is nothing to present. Therefore the initial *conditions* of the constructions of Vitali and Banach–Tarski do not arise in this frame, and the constructions themselves are not objects of the present measure theory.

*This is not a separate metatheorem of impossibility but a diagnosis of the absence of the needed bearer: the paradoxical constructions are not ruled out by a special law—there is simply nothing for them to be assembled from.*

And this is not a loss. Everything substantive—the measure of intervals, invariance, measures zero, the convergence of accumulation, the convergence theorems (Chapter 6.4)—works without the Axiom of Choice. All that disappears is what was a postulate about a completed nonconstructive totality all along: exactly the layer that produced paradoxes, not theorems. Renouncing it does not impoverish measure theory; it purifies it.

## Measurable functions and the Lebesgue integral

### The Step Function and Its Integral

*From the volume — [chapter 6.3, this section](<math/Volume/06 Measure and Integration/03 Measurable Functions and the Lebesgue Integral.md#the-step-function-and-its-integral>).*

The brick of the whole construction is the step function: a finite list of steps, each with its own value on its own interval. Its integral is exact and requires no limit: it is a finite sum of areas $\sum_i v_i\cdot w_i$ (value times width), computed in rational arithmetic.[^21]

At this finite level the integral already has all the expected properties, and all of them are proved as exact identities: *additivity under concatenation* (the integral of a joined list of steps is the sum of the integrals of the parts), *homogeneity* (pulling out a constant factor), and *monotonicity* (if one step function is everywhere no greater than another, then its integral is no greater either).[^22] There are no axioms here and no passages to the limit—only finite rational arithmetic. This is the same motif as with the measure of an interval: at the step level the “properties of the integral” are theorems about the construction.

### The Lebesgue Integral as a Process of Accumulation

*From the volume — [chapter 6.3, this section](<math/Volume/06 Measure and Integration/03 Measurable Functions and the Lebesgue Integral.md#the-lebesgue-integral-as-a-process-of-accumulation>).*

On a bounded function the integral is naturally read as a *process of accumulation*: at each stage $n$ there is a finite step sum, and the integral itself is the limit of these sums, a sequence of rational approximations, not a completed number. In the process layer of the code this integral-process *coincides* with the Riemann one—and coincides not by chance: the “Lebesgue process” there is simply *defined* as the Riemann process, so their equivalence is an identity by definition, not a separate substantive theorem.[^23]

*The true power of Lebesgue—to integrate functions inaccessible to the Riemann grid—lives not in another process of accumulation but in another notion of integrable function: in approximability by step functions in the norm $\|\cdot\|_1$.*

It is to this notion, an integrable function as an L¹ limit of step functions, that we now pass; it is the exact route of ToS. The agreement of Lebesgue with Riemann at the step level is proved exactly (the embedding `step_to_l1`); for a broader class of “good” functions it remains an expected next theorem, not a result on which this chapter rests.

### An Integrable Function as a Limit of Step Functions

*From the volume — [chapter 6.3, this section](<math/Volume/06 Measure and Integration/03 Measurable Functions and the Lebesgue Integral.md#an-integrable-function-as-a-limit-of-step-functions>).*

Now the exact definition. An *integrable function* is a Cauchy sequence of step functions in the norm $\|\cdot\|_1$ (the integral of the absolute value): a sequence $f_n$ of step functions for which $\|f_n-f_m\|_1$ becomes arbitrarily small.[^24] Its integral is the limit of the integrals of the approximating step functions; it is defined as a process and is provably stable.[^25]

*The completion is built into the type itself: an L¹ object already is a Cauchy process of step functions, so the representatives of the completion are built directly—this is not a separately proved Riesz–Fischer theorem about a ready quotient space but a way of building the completion by construction.*

This is the same reformulation of completeness that ran through Part V: completeness is not the existence of a completed limit in a ready space but the *constructibility* of the limit-process. An integrable function does not “lie” in an L¹ given in advance; it *is* a process, and L¹ is the type of such processes, considered up to equality almost everywhere (§ “Almost Everywhere and Classes”).

### Preimage Measurability—a Classical Comparison

*From the volume — [chapter 6.3, this section](<math/Volume/06 Measure and Integration/03 Measurable Functions and the Lebesgue Integral.md#preimage-measurabilitya-classical-comparison>).*

Let us return to the textbook definition. Measurability through the preimage—$f^{-1}(U)$ is measurable for every open $U$—is powerful and familiar, but in our order it is *not a foundation but an alternative route*. To speak of the preimages of all open sets one needs a completed $\sigma$-algebra, which ToS does not build ([[math/Volume/06 Measure and Integration/02 Lebesgue Measure on the Process Continuum#What Outer Measure Would Be—and Why It Is Not Here|§ 2.4 “What Outer Measure Would Be—and Why It Is Not Here”]] of Chapter 6.2). Therefore preimage measurability is introduced as a classical comparison, while the spine follows integrability.

The connection between the two notions has content: for “good” functions they coincide, and preimage measurability is a convenient criterion where it applies. But what is *defining* in ToS is integrability, approximability by step functions, precisely because it is constructive and does not require a completed collection of preimages.[^26]

### Almost Everywhere and Classes

*From the volume — [chapter 6.3, this section](<math/Volume/06 Measure and Integration/03 Measurable Functions and the Lebesgue Integral.md#almost-everywhere-and-classes>).*

The last brick is the relation “almost everywhere.” Two integrable functions are naturally *identified* if they differ on a set of measure zero: the integral of their difference then does not feel the distinction. In the process reading this is expressed without any completed “measure zero as an object”: two L¹ functions are equivalent if the integral of the absolute value of their difference converges to zero, that is, $\|f-g\|_1\to 0$.[^27]

**“Almost everywhere” is a mode of identification, not a property of points.** A function in L¹ is not a separate pointwise object but a *class* of functions indistinguishable in the integral norm; distinctions on a set of measure zero are suppressed as inessential.

This is a direct echo of a position of the volume: the set as a mode. A rational number was a *class* of fractions (Chapter 3.2, the relation of $ℚ$-equality); a point of the continuum, a *class* of convergent processes (Chapter 4.3); now an integrable function is a *class* of functions equal almost everywhere. Each time a class is a *mode* in which the system declares inessential those distinctions that do not affect its rule (equality of fractions, equivalence of processes, zero norm of a difference). This is the mode of consideration: ignoring distinctions that are not significant for the system. As in Chapter 4.3, what is formally given are the *representatives* (the type of L¹ processes) and the equivalence *relation* ($\|f-g\|_1\to 0$), but a separate quotient type of L¹ classes is not built: the class remains a mode of reading, not a built object.

**Formalization of the subtopic:** [[math/db/src/analysis/L1Space.v.md|L1Space.v]] · [[math/db/src/analysis/StepIntegral.v.md|StepIntegral.v]] · [[math/db/src/Measure.v.md|Measure.v]] · [[math/db/src/process/ProcessCore.v.md|ProcessCore.v]] · [[math/db/src/process/ProcessL1Integrable.v.md|ProcessL1Integrable.v]] · [[math/db/src/process/ProcessLebesgue.v.md|ProcessLebesgue.v]] · [[math/db/src/process/ProcessMeasureIntervals.v.md|ProcessMeasureIntervals.v]] · [[math/db/src/process/ProcessSimple.v.md|ProcessSimple.v]] · [[math/db/src/stdlib/InvariantMeasureProcess.v.md|InvariantMeasureProcess.v]] · [[math/db/src/stdlib/MeasureEntropy.v.md|MeasureEntropy.v]]

## Convergence theorems: Beppo Levi, dominated, Fatou

### Monotone Convergence (Beppo Levi)

*From the volume — [chapter 6.4, this section](<math/Volume/06 Measure and Integration/04 Convergence Theorems Monotone and Dominated.md#monotone-convergence-beppo-levi>).*

Let the functions increase pointwise, $f_0\le f_1\le f_2\le…$, and be uniformly bounded. Then their integrals increase as well (the integral is monotone) and are bounded above—and an increasing bounded sequence *converges*. This is monotone convergence: $\int f_n$ increases to a limit, and this limit exists as a process.

The proof works in processes and relies on a single classical step—*a monotone bounded process is a Cauchy process*—which stands on the Law of Excluded Middle.[^28]

**The provable core of monotone convergence is a theorem: the process of integrals of an increasing
bounded sequence converges.** “The integral of the limit” $\int\lim_n f_n$ is the *role-limit* of this process; the completed limit function as an object is not needed.

The price, L3, is precisely the price of the lemma `monotone_bounded_Cauchy`: the passage from monotonicity and boundedness to the Cauchy behavior of the process (the same dependence as for countable additivity in Chapter 6.1). This is the *honest and only* price of monotone convergence; it requires no completed measure and no Axiom of Choice.

### Dominated Convergence as a Reduction

*From the volume — [chapter 6.4, this section](<math/Volume/06 Measure and Integration/04 Convergence Theorems Monotone and Dominated.md#dominated-convergence-as-a-reduction>).*

Lebesgue’s dominated convergence theorem states: if $f_n\to f$ pointwise and $|f_n|\le g$ with an integrable $g$, then $\int f_n\to\int f$. ToS decomposes it into three links, and the first two are proved *without axioms*.

*The engine* is the inequality

$$
\Big|\int f_n-\int f\Big| \;\le\; \int |f_n-f|.
$$

The difference of the integrals does not exceed the integral of the absolute value of the difference; this is linearity plus the triangle inequality for finite sums, proved exactly.[^29]

*The envelope*: domination drives the residual under the dominating function:

$$
|f_n-f|\le 2g \;\Longrightarrow\; \int|f_n-f|\le\int 2g.
$$

This is the monotonicity of the integral applied to the domain-explicit dominating function.[^30]

*The squeeze*: if the integral of the residual tends to zero, then by the engine also
$\big|\int f_n-\int f\big|\to 0$, that is, $\int f_n\to\int f$.[^31]

**The engine and the envelope are proved constructively, without a single axiom.** The convergence of the integrals of a dominated sequence *reduces* to one statement: the integral of the residual tends to zero.

And here is the honest boundary. The step “pointwise convergence $f_n\to f$ under a dominating function $g$ implies $\int|f_n-f|\to 0$” is the substantive core of Lebesgue’s theorem (classically it is proved through Fatou’s lemma over a completed measure). ToS takes *it* as an explicit input hypothesis rather than proving it within the system: it is precisely here that the completed measure would live, and precisely this measure is what we do not actualize (P4). What is proved is the *reduction*: the whole arithmetic machine of the interchange (engine and envelope) is assembled constructively, and exactly one infinitary step remains, honestly moved outside.

### Fatou’s Lemma at the Process Level

*From the volume — [chapter 6.4, this section](<math/Volume/06 Measure and Integration/04 Convergence Theorems Monotone and Dominated.md#fatous-lemma-at-the-process-level>).*

ToS keeps Fatou’s lemma—that the integral of the lower limit does not exceed the lower limit of the integrals—at the process level: for nonnegative functions the lower envelope of the sequence of integrals is nonnegative, and under domination it is bounded.[^32] This is the finite-process core of Fatou: at each stage $n$ the quantities are defined and satisfy the required inequalities.

The full Fatou lemma over a completed measure—the one through which the step “residuals $\to 0$” from § “Dominated Convergence as a Reduction” is classically proved—remains beyond the P4 boundary: it requires a formulated lower limit and a measure at the level of a completed ($L^1$/measure) space, a layer that is not actualized in the present chapter. The process core is proved; the completed object is not actualized. This is the same line of honesty as everywhere in Part VI.

**Formalization of the subtopic:** [[math/db/src/process/ProcessArithmetic.v.md|ProcessArithmetic.v]] · [[math/db/src/process/ProcessConvergenceTheorems.v.md|ProcessConvergenceTheorems.v]] · [[math/db/src/process/ProcessCore.v.md|ProcessCore.v]] · [[math/db/src/process/ProcessDCT.v.md|ProcessDCT.v]] · [[math/db/src/process/ProcessFatou.v.md|ProcessFatou.v]] · [[math/db/src/process/ProcessMCT.v.md|ProcessMCT.v]]

## The Radon–Nikodym theorem

### The Martingale Radon–Nikodym Theorem: From a Tower of Measures to a Density in $L^1$

*From the volume — [chapter 6.5, this section](<math/Volume/06 Measure and Integration/05 L1 and L2 Spaces as Processes Completeness as Constructibility.md#the-martingale-radonnikodym-theorem-from-a-tower-of-measures-to-a-density-in-l1>).*

It is precisely this bridge $\|w\|_1^2 \le \|w\|_2^2$ that makes it possible to prove, with no axioms, the classical culmination of the link between measure and integral—the **constructive Radon–Nikodym theorem** (`ProcessLebesgueHaarRadonNikodym.v`, 0 axioms). In the order of ToS a measure on $[0,1]$ is given by a *projective dyadic tower* $\mu = \{\mu_n(i)\}_{i<2^n}$ (`DyadicMeasureTower`): by nonnegative masses of the binary cells $I_{n,i}=[i2^{-n},(i+1)2^{-n})$, made consistent by the rule of finite additivity $\mu_n(i)=\mu_{n+1}(2i)+\mu_{n+1}(2i+1)$. Dividing the mass of a cell by its length $2^{-n}$, we obtain at each stage $n$ a step density $f_n^\mu(x)=2^n\mu_n(i)$ (`rn_step_fun`), which satisfies the exact **martingale property of conditional expectation** $f_n^\mu(i)=\tfrac12\bigl(f_{n+1}^\mu(2i)+f_{n+1}^\mu(2i+1)\bigr)$ (`rn_martingale_property`) and coincides with the $2^n$-term partial sum of the single Haar series of the measure $\mu$ (`rn_eq_haar_partial_sum`, see Chapter 7.4).

From the martingale orthogonality of the increments it follows that the quadratic Rényi energy $E_n(\mu):=\|f_n^\mu\|_{L^2}^2$ is monotonically nondecreasing (`rn_energy_monotone`) and obeys the exact Pythagorean law $\|f_n^\mu-f_m^\mu\|_{L^2}^2 = E_n(\mu)-E_m(\mu)$ for all $m\le n$ (`rn_l2_diff_eq_energy_gap`). Joining it with the Cauchy–Schwarz bridge $\|f_n^\mu-f_m^\mu\|_{L^1}^2 \le \|f_n^\mu-f_m^\mu\|_{L^2}^2$, we obtain the **constructive Radon–Nikodym theorem** (`radon_nikodym_l2_tower`): *if the Rényi energy $E_n(\mu)$ forms a Cauchy process, then the martingale $(f_n^\mu)$ converges to an integrable Radon–Nikodym derivative $\frac{d\mu}{d\lambda}\in\mathrm{L1On}\ 0\ 1$ (`rn_derivative`), whose integral over each dyadic cell $I_{k,i}$ recovers exactly the original mass $\mu_k(i)$*. The picture is closed from both sides: for the quadratic tower $\mu_n(i)=\frac{2i+1}{4^n}$ the energy equals $E_n=\frac43-\frac{1}{3\cdot 4^n}\to\frac43$, and the density so built coincides, in the sense of `l1_on_equiv`, with the continuous function $f(x)=2x$ (`linear_density_rn_is_2x`); by contrast, for the singular Dirac measure $\delta_0$ the energy blows up as $E_n(\delta_0)=2^n$, and the $L^1$ distance between neighboring stages is exactly $1$ at *every* step (`~ l1_close 0 1 (rn_step_fun dirac0_tower (S n)) (rn_step_fun dirac0_tower n) 1`, thanks to the minimality of the norm, `dyadic_sf_norm_minimal`), so that the singular measure is cut off already in `L1On 0 1` itself (`dirac0_singular_not_radon_nikodym`). Absolutely continuous measures with unbounded $L^2$ energy (such as the density $\tfrac{1}{2\sqrt{x}}\in L^1\setminus L^2$, which requires the Dunford–Pettis criterion of uniform integrability) honestly remain outside the energy $L^2$ criterion.

**Formalization of the subtopic:** [[math/db/src/process/ProcessL1Integrable.v.md|ProcessL1Integrable.v]]

## E/R/R Analysis

The E/R/R analysis of chapters 6.1, 6.2, 6.3 and 6.4: this is their home topic — its subtopics take up most of the chapter.

### E/R/R Analysis: Measure as a Rule (chapter 6.1)

*From the volume — [chapter 6.1, this section](<math/Volume/06 Measure and Integration/01 Measure as a Process of Assignment.md#err-analysis-measure-as-a-rule>).*

#### Setup

Let us analyze the constructed system—measure on the process continuum—in terms of E/R/R. We state the reservation about the level at once: the “system of measure” here is a substantive *interpretation* of the construction (the integral of the indicator plus the process of accumulation), not an object literally declared in the code as `System`. The analysis is an ontological comprehension of the structure of the chapter and a reading of the author’s E/R/R headers of the supporting files,[^33] not an attribution of new formal claims to the code.

Recall the distinction adopted in the volume: the abbreviation E/R/R sets the *epistemic* order (Elements $\to$ Roles $\to$ Rules, from the observable to the deep), while the generating (*ontological*) order is the reverse: Rules $\to$ Roles $\to$ Elements. Epistemically the chapter went from observable quantities (lengths, sums) to laws; we conduct the analysis in the generating order.

#### Analysis in the Generating Order

**Rules ($\leftrightarrow$ L5).** At the foundation is the rule of assignment itself: *measure is the integral of the indicator*, $\mu(A)=I(\chi_A)$. Above it are the rules that sustain this assignment: structural nonnegativity, finite additivity, monotonicity with respect to inclusion, and, at the process level, the rule that a monotone bounded process of partial sums converges (countable additivity). The universal layer of these rules is the laws L1–L5 (in particular L3, which pays for convergence); the concrete layer is precisely the formula $\mu=I(\chi)$ and the domain-explicit dominating function.

**Roles ($\leftrightarrow$ L4).** The rules set the roles. “Being measurable” is a role of a set: its indicator is distinguishable by finite approximations. “The measure of a set” is the role of the value that the rule assigns. “The limit $\mu(\bigsqcup_k A_k)$” is a role-limit occupied by the process of accumulation $S_n$. None of these roles is a ready object: they are *functions* in the system, places that elements occupy in relation to the rule.

**Elements ($\leftrightarrow$ L1${}+{}$P4).** The roles select bearers. The bearers here are finite at every stage: the rational values of the measures
$\mu(A_k)$, characteristic step functions, partial sums $S_n$. Under P4 no element is a completed infinity—only finite approximations are actual; the “value” of the system (the limit) is not actualized as an element; what is actualized is the process toward it.

| **Component** | **What it determines** | **E/R/R** |
|---|---|---|
| $\mu(A)=I(\chi_A)$; additivity; “monotone-bounded converges” | HOW the assignment of measure and its preservation are organized | Rules ($L5$) |
| measurability (distinguishability); measure of a set; limit of accumulation | WHAT FOR the bearers are significant: places in the system | Roles ($L4$) |
| $\mu(A_k)\inℚ$; step $\chi$; partial sums $S_n$ | WHAT exists at each stage (finite, P4) | Elements ($L1$, P4) |

#### Well-Formedness Check and What the Analysis Yields

The system is well-formed: each component falls into exactly one E/R/R category, and there is no self-reference (P1). What is essential is what is *absent* here: the rule $\mu=I(\chi)$ does *not* take as its element “the collection of all measurable sets.” A completed $\sigma$-algebra does not exist as a bearer: the domain of the rule is outlined by distinguishability, stage by stage, and is not given as a ready totality. It is precisely the absence of such self-reference (measure as an element of its own domain) that explains why the initial conditions of the classical constructions of Vitali and Banach–Tarski do not arise within this frame: the *completed* totality of all subsets and the external choice of representatives. Therefore these constructions are not objects of the present measure theory. This is not a separate metatheorem of impossibility but a diagnosis of the absence of the needed bearer.

What the analysis yields. It translates the central sentence of the chapter into the language of structure: *measure is a Rule* (a process of assignment), *measurability is a Role* (distinguishability), and the numerical measures and partial sums are *Elements* (finite at every stage). To take measure as a “function on a completed set” is to put the never-completed domain of the Rule in the place of a ready Element-totality—a confusion of categories of the same kind as “number as an object” instead of the role-quantity (Part II), “a point as an object” instead of a class (Chapter 4.3), and “uncountability as a property of a set” instead of a rule about processes (Chapter 4.4). The loss of the Axiom of Choice does not impoverish the theory here: it only removes what was a postulate about a completed totality all along, leaving everything constructive untouched.

The next chapter applies this rule to the process continuum itself: it builds Lebesgue measure on intervals and their unions, brings the countable and the Cantor sets to measure zero, and clarifies *what exactly* is lost without the Axiom of Choice and *why* this is not a loss.

### E/R/R Analysis: Lebesgue Measure as a Rule on the Continuum (chapter 6.2)

*From the volume — [chapter 6.2, this section](<math/Volume/06 Measure and Integration/02 Lebesgue Measure on the Process Continuum.md#err-analysis-lebesgue-measure-as-a-rule-on-the-continuum>).*

#### Analysis in the Generating Order

The framework was set at the beginning of the chapter (§ “The E/R/R Framework of the Chapter”); here we unfold it with a table and a check of correctness. Let us analyze the extended system—Lebesgue measure on the process continuum—in terms of E/R/R, continuing the analysis of Chapter 6.1. The reservation about the level is the same as before: the “system of measure on the continuum” is a substantive interpretation of the construction, not an object literally declared in the code. We conduct the analysis in the generating order Rules $\to$ Roles $\to$ Elements.

**Rules ($\leftrightarrow$ L5).** Besides the rule of assignment
$\mu=I(\chi)$ and its preservations (Chapter 6.1), on the continuum the following are added: invariance under translation and scaling (measure depends only on width); the rule “countable $\Rightarrow$ zero” (a set with a covering process converging to zero has measure zero); the rule of accumulation for unions (convergence of partial sums). The universal layer is the laws L1–L5 and P4, which admits no completed totalities; it is this layer, and not a special exclusion, that leaves Vitali and Banach–Tarski without bearers.

**Roles ($\leftrightarrow$ L4).** “Measure zero” is the role-limit of a covering process; “measurable on the continuum” is the role of a distinguishable set; “measure on the whole continuum” is the role-limit of the expanding process over $[-N,N]$. A *nonexistent* role is also essential: “the non-measurable Vitali set” finds no bearer—there is no element that would occupy it.

**Elements ($\leftrightarrow$ L1${}+{}$P4).** The bearers are finite
at every stage: measures of intervals $(d-c)$, cover lengths $(1/2)^n$ and $(2/3)^n$, partial sums, and measures on $[-N,N]$. Completed objects—an infinite union, the whole line, the collection of all subsets—do not belong to the elements.

| **Component** | **What it determines** | **E/R/R** |
|---|---|---|
| invariance; “countable $\Rightarrow$ zero”; accumulation of unions | HOW the rule-measure behaves on the continuum | Rules ($L5$) |
| measure zero; measurable; measure on $[-N,N]$; (the absent role of Vitali) | WHAT FOR the bearers are significant; which bearer is absent | Roles ($L4$) |
| $d-c$; $(1/2)^n$, $(2/3)^n$; partial sums | WHAT exists at each stage (finite, P4) | Elements ($L1$, P4) |

#### What the Analysis Yields

The capstone of the chapter is the diagnosis of “what is lost without AC.” Vitali and Banach–Tarski are *roles without a bearer*: the classical theory assigns them a place, but this place requires a bearer—the completed collection of all subsets and an external choice—and under P4 there is no such bearer. Hence their absence is not a gap in the theory: it is a direct structural consequence of the fact that the continuum in ToS is populated by *processes*, not by completed objects. The same diagnosis has guided the whole volume: to take a role (measure zero, measurability, uncountability) for an object is a confusion of categories; to populate the continuum with completed subsets instead of processes is the same confusion at the level of the whole of measure theory.

The positive part is exactly the one that is proved: the measure of an interval and its invariance, measure zero for the countable and the Cantor sets as convergent processes, and the accumulation of measure for unions. This is enough to pass on to functions: the next chapter introduces measurable functions and the Lebesgue integral as a process, relying on the same step foundation, and brings the notion of “almost everywhere” to classes that echo the point-class of Chapter 4.3.

### E/R/R Analysis: The Integral as a Rule, the Function as a Role (chapter 6.3)

*From the volume — [chapter 6.3, this section](<math/Volume/06 Measure and Integration/03 Measurable Functions and the Lebesgue Integral.md#err-analysis-the-integral-as-a-rule-the-function-as-a-role>).*

#### Analysis in the Generating Order

The framework was set at the beginning of the chapter (§ “The E/R/R Framework of the Chapter”); here we unfold it with a table and a check of correctness. Let us analyze the system of the Lebesgue integral in terms of E/R/R, continuing the analyses of Chapters 6.1–6.2. The reservation about the level is the same as before: the “system of the integral” is a substantive interpretation of the construction. We conduct the analysis in the generating order Rules $\to$ Roles $\to$ Elements.

**Rules ($\leftrightarrow$ L5).** At the foundation is the integral of a step function (the exact sum $\sum v_i w_i$) and its properties (additivity, homogeneity, monotonicity). Above it are the rule of L¹ completion (an integrable function is a Cauchy sequence of step functions in $\|\cdot\|_1$), the rule of identification almost everywhere ($\|f-g\|_1\to 0$), and the agreement of the integral-process with the Riemann one (on bounded functions, by definition). The universal layer is L1–L5 and P4.

**Roles ($\leftrightarrow$ L4).** “Integrable function” is the role of a process of step approximations (an L¹ class), not a preimage object. “The integral of a function” is the role-limit of the process of step sums. “Almost everywhere” is a role-mode that suppresses distinctions of zero norm. “Measurability” is the role of distinguishability, extended from sets to functions.

**Elements ($\leftrightarrow$ L1${}+{}$P4).** The bearers are finite at every stage: step functions, their exact integrals $\sum v_i w_i$, the terms of the approximating sequence. The completed limit function and the completed L¹ as a ready pleroma do not belong to the elements; only finite approximations are actual.

| **Component** | **What it determines** | **E/R/R** |
|---|---|---|
| integral of a step function; L¹ completion; $\|f-g\|_1\to 0$ | HOW integration and identification are organized | Rules ($L5$) |
| integrable function (L¹ class); integral; “almost everywhere” | WHAT FOR the bearers are significant: role-processes | Roles ($L4$) |
| step functions; $\sum v_i w_i$; terms of the approximation | WHAT exists at each stage (finite, P4) | Elements ($L1$, P4) |

#### What the Analysis Yields

The analysis fixes two things. First: *an integrable function is a Role*—a process of step approximations, read up to equality almost everywhere—not a preimage object in a completed $\sigma$-algebra. To take it for a pointwise object with measurable preimages is to substitute a ready element for a role-process, the same confusion of categories as in the other chapters. Second: *“almost everywhere” is a mode*, the third embodiment of the class-as-role after the rational number (Chapter 3.2) and the point (Chapter 4.3); the system suppresses distinctions that do not affect its rule ($\|f-g\|_1=0$), just as it suppressed the distinctions of fractions ($ℚ$-equality) and of processes (equivalence).

The proved part—the step integral and its properties, the Lebesgue integral as a process, the agreement with Riemann, the L¹ integral as a limit and its classes—gives a firm foundation for the next step. The next chapter raises the question of the *limit under the integral sign*: when the integral of the limit equals the limit of the integrals—the theorems of monotone and dominated convergence, where the domain-explicit dominating function (Chapter 6.1) carries the whole constructive load.

### E/R/R Analysis: The Interchange of Limits as a Rule (chapter 6.4)

*From the volume — [chapter 6.4, this section](<math/Volume/06 Measure and Integration/04 Convergence Theorems Monotone and Dominated.md#err-analysis-the-interchange-of-limits-as-a-rule>).*

#### Analysis in the Generating Order

The framework was set at the beginning of the chapter (§ “The E/R/R Framework of the Chapter”); here we unfold it with a table and a check of correctness. Let us analyze the system of convergence theorems in terms of E/R/R, continuing the analyses of Chapters 6.1–6.3. The reservation about the level is the same as before. We conduct the analysis in the generating order
Rules $\to$ Roles $\to$ Elements.

**Rules ($\leftrightarrow$ L5).** At the foundation is the rule of interchange
$\int\lim=\lim\int$ under conditions. It is split into: “monotone-bounded converges” (monotone convergence, price L3); the *engine*—the difference of the integrals is no greater than the integral of the absolute value of the difference; the *envelope*—domination drives the residual under the dominating function; the *squeezing* of the residual (the formulas are in § “Dominated Convergence as a Reduction”). The universal layer is L1–L5 (in particular L3 for the monotone limit) and P4, which moves the Fatou step beyond the boundary.

**Roles ($\leftrightarrow$ L4).** “The integral of the limit”
$\int\lim_n f_n$ is the role-limit of the process of integrals. The dominating function $g$ is the role-*envelope* that enforces the interchange: an explicit parameter, not an object “by existence” (the methodology of presenting data). “The residual $\int|f_n-f|$” is the role-indicator of closeness, whose tending to zero is precisely the honest input hypothesis.

**Elements ($\leftrightarrow$ L1${}+{}$P4).** The bearers are finite at
every stage: the values of the integrals $\int f_n$, the values of the dominating function $g$, the residuals $\int|f_n-f|$. The completed limit-function and the completed measure through which the full Fatou goes do not belong to the elements.

| **Component** | **What it determines** | **E/R/R** |
|---|---|---|
| interchange $\int\lim=\lim\int$; engine; envelope; “monotone-bounded converges” | HOW the passage of the limit under the integral is organized | Rules ($L5$) |
| integral of the limit; envelope dominating function; residual | WHAT FOR the bearers are significant: roles of the interchange | Roles ($L4$) |
| $\int f_n$; values of $g$; $\int|f_n-f|$ | WHAT exists at each stage (finite, P4) | Elements ($L1$, P4) |

#### What the Analysis Yields

The analysis shows where infinity hides in the interchange of limits and how ToS deals with it. Monotone convergence honestly pays L3 for the single step “monotone-bounded converges.” Dominated convergence is *reduced*: its arithmetic machine (engine and envelope) is proved without axioms, and the only infinitary step—the tending of the residual to zero, classically going through the completed measure and Fatou—is moved out into an explicit hypothesis. The dominating function, moreover, does not “exist” but is *presented* (L4, P4). This is the way ToS makes convergence theorems constructive: not by hiding the infinitary step in a completed object but by naming it and placing it on the boundary.

The proved part—monotone convergence, the engine and envelope of dominated convergence, the process core of Fatou—gives a working apparatus for passing to the limit under the integral. The next chapter assembles *spaces* from the integral—$L^1$ and $L^2$—where this apparatus of convergence finds its natural place, and completeness, as before, turns out to be the constructibility of the limit-process.

## Formalization of the Topic

27 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/measure-theory|formalization database]].

[[math/db/src/analysis/L1Space.v.md|L1Space.v]] · [[math/db/src/analysis/LebesgueMeasure.v.md|LebesgueMeasure.v]] · [[math/db/src/analysis/StepIntegral.v.md|StepIntegral.v]] · [[math/db/src/CauchyReal.v.md|CauchyReal.v]] · [[math/db/src/Countability_Q.v.md|Countability_Q.v]] · [[math/db/src/Measure.v.md|Measure.v]] · [[math/db/src/MonotoneConvergence.v.md|MonotoneConvergence.v]] · [[math/db/src/nonstandard/SeedMeasureBridge.v.md|SeedMeasureBridge.v]] · [[math/db/src/process/ProcessArithmetic.v.md|ProcessArithmetic.v]] · [[math/db/src/process/ProcessCantorMeasure.v.md|ProcessCantorMeasure.v]] · [[math/db/src/process/ProcessConvergenceTheorems.v.md|ProcessConvergenceTheorems.v]] · [[math/db/src/process/ProcessCore.v.md|ProcessCore.v]] · [[math/db/src/process/ProcessDCT.v.md|ProcessDCT.v]] · [[math/db/src/process/ProcessFatou.v.md|ProcessFatou.v]] · [[math/db/src/process/ProcessL1Integrable.v.md|ProcessL1Integrable.v]] · [[math/db/src/process/ProcessLebesgue.v.md|ProcessLebesgue.v]] · [[math/db/src/process/ProcessMCT.v.md|ProcessMCT.v]] · [[math/db/src/process/ProcessMeasureIntervals.v.md|ProcessMeasureIntervals.v]] · [[math/db/src/process/ProcessMeasureTheory.v.md|ProcessMeasureTheory.v]] · [[math/db/src/process/ProcessNullCovers.v.md|ProcessNullCovers.v]] · [[math/db/src/process/ProcessRationalsNull.v.md|ProcessRationalsNull.v]] · [[math/db/src/process/ProcessSigmaAdditive.v.md|ProcessSigmaAdditive.v]] · [[math/db/src/process/ProcessSimple.v.md|ProcessSimple.v]] · [[math/db/src/stdlib/InvariantMeasureProcess.v.md|InvariantMeasureProcess.v]] · [[math/db/src/stdlib/MeasureEntropy.v.md|MeasureEntropy.v]] · [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]] · [[math/db/src/ToS_Axioms.v.md|ToS_Axioms.v]]

<script src="/math/db/assets/math-cards.js?v=4c7eb58b5b" data-mc-boot></script>

---

[^1]: The header of `LebesgueMeasure.v`: “measure is derived from integral,” “we COMPUTE integrals, then DEFINE measure”—a reversal of the standard order “measure $\to$ integral.”
[^2]: In the code the measure of an interval is *defined* as the integral of the indicator, and a separate lemma reduces it to $d-c$ in a single tactic step, `ring`. The corresponding statements are `measure_interval` and `measure_interval_eq`.
[^3]: The header of `LebesgueMeasure.v`: “measurability $=$ distinguishability: a set is measurable when its characteristic function is approximable by step functions. No sigma-algebras, no AC, no completed infinities.”
[^4]: `LebesgueMeasure.v` builds `characteristic_step`, `measure_interval`, and their properties; the formula “measurability $=$ distinguishability” is present there as the author’s programmatic thesis, not as a proved general predicate of measurability.
[^5]: The statement `measure_nonneg` in `LebesgueMeasure.v` (0 axioms).
[^6]: The proved lemma `measure_additive` gives the case of two adjacent intervals: $\mu([a,b])+\mu([b,c])=\mu([a,c])$. Also `measure_monotone` and `measure_point_zero` (the measure of the degenerate interval $[a,a]$ equals zero). All: 0 axioms.
[^7]: In `ProcessMeasureTheory.v`: `measure_process` (the process of an indicator), `q_measure_additive`, `q_measure_monotone`, the predicate of distinguishability at stage $n$ `measurable_at`, as well as outer estimates and predicates for sets of measure zero.
[^8]: The partial sum of measures is `partial_measure`; its monotonicity is `partial_measure_monotone`, and `partial_measure_le` gives the monotonicity of measure with respect to inclusion: more pieces, no less measure.
[^9]: This is exactly what is proved: for nonnegative $\mu(A_k)$ and a common bound on the partial sums, the process $S_n$ is a Cauchy process—the statement `sigma_additive_converges` (`ProcessSigmaAdditive.v`), which relies on `monotone_bounded_Cauchy` from the process arithmetic.
[^10]: In Rocq this is the axiom `classic`; `Print Assumptions` for `sigma_additive_converges` shows it and only it—no new axioms. This is the same dependence as for the monotone convergence theorem (Chapter 6.4).
[^11]: In the code domination is the predicate `dominated`, which takes the dominating function $g$ as an explicit argument: $\forall k x,\ |f_k(x)|\le g(x)$. This is the “domain-explicit dominating function.”
[^12]: The reduction of dominated convergence is `process_dct` (`ProcessDCT.v`), 0 axioms: the engine and the “envelope” dominating function are proved constructively, and the only nonconstructive step (the convergence of the residuals to zero) is moved out into an explicit input hypothesis.
[^13]: The predicate `dominated` in `ProcessFatou.v`: $\forall k x,\ |f_k(x)|\le g(x)$, where $g$ is a parameter. This is a direct P4 reading (a methodology of presenting data, not an axiom used by the file): existence $\to$ presentation.
[^14]: This is proved as a process statement: the total length of the cover at stage $n$ behaves like $(1/2)^n$ and converges to zero—`rationals_cover_to_zero` (`ProcessRationalsNull.v`, 0 axioms). The same device gives measure zero for the Cantor set as well—`cantor_measure_zero` (`ProcessCantorMeasure.v`). The full formalization of this passage for both sets is unfolded in the next chapter.
[^15]: `measure_translation`: $\mu([a,a+w])=\mu([b,b+w])$ (the measure depends only on the width $w$); `measure_scale`: $\mu([0,k])=k$. Plus `measure_point_zero` (a degenerate interval has measure zero). All in `LebesgueMeasure.v`, 0 axioms.
[^16]: `measure_additive` in `LebesgueMeasure.v` (the case of two adjacent intervals); the process analogue is `q_measure_additive` in `ProcessMeasureTheory.v`.
[^17]: `sigma_additive_converges` (`ProcessSigmaAdditive.v`), price: L3. More in [[math/Volume/06 Measure and Integration/01 Measure as a Process of Assignment#Countable Additivity as Convergence of a Process|§ 1.4 “Countable Additivity as Convergence of a Process”]] of Chapter 6.1.
[^18]: The infimum over *all* covers is a completed operation over an infinite collection; in the process reading it is replaced by a concrete covering process with an explicit decreasing estimate (see § “Sets of Measure Zero: The Countable and the Cantor Set”), not by taking an exact bound over a ready totality.
[^19]: Proved: the covering process $(1/2)^n$ converges to zero as a process, `rationals_cover_to_zero` (`ProcessRationalsNull.v`, 0 axioms). It is precisely countability (the enumeration from Chapter 3.3) that makes the total budget of the cover summable.
[^20]: Proved: the covering process $(2/3)^n$ converges to zero, `cantor_measure_zero` (`ProcessCantorMeasure.v`, 0 axioms).
[^21]: The type of a step function and `step_integral` (the area of one step), `step_fun_integral` (the sum) in `StepIntegral.v` (directory `src/analysis/`, 20 proved statements, 0 `Admitted`, 0 axioms).
[^22]: `integral_app` (additivity under concatenation), `integral_scale` (homogeneity), `integral_monotone_step` (monotonicity) in `StepIntegral.v`; `step_integral_nonneg`.
[^23]: In `ProcessLebesgue.v` (directory `src/process/`) `lebesgue_process` is defined as `riemann_process`, and `lebesgue_riemann_equiv` proves their `process_equiv` as an identity. This is a process identification, not a separate construction of Lebesgue at the layer of values.
[^24]: The type `L1Process` and the norm `step_fun_norm` in `L1Space.v` (directory `src/analysis/`, 25 proved statements, 0 `Admitted`, 0 axioms).
[^25]: `l1_integral_approx`—the integral of an L¹ function as an approximating process; `step_to_l1`—the embedding of a step function into L¹; `l1_constant_integral`.
[^26]: The process predicate of the distinguishability of a function at stage $n$ is `measurable_at` in `ProcessMeasureTheory.v`; a separate type of “preimage-measurable function” is not built in the current corpus and is given as a classical comparison.
[^27]: `l1_equiv` in `L1Space.v`: $\forall\varepsilon>0\ \exists N\ \forall n\ge N:\ \|f_n-g_n\|_1<\varepsilon$. This is the L¹ sense of equality almost everywhere; the fully pointwise “they differ only on a set of measure zero” is a substantive reading on top of this core.
[^28]: The statement `process_mct`: for a pointwise increasing and uniformly bounded sequence of integrable functions, the sequence of their integrals is a Cauchy process—`is_Cauchy`. It relies on `riemann_sum_monotone` (pointwise $f\le g$ implies $\int f\le\int g$) and `monotone_bounded_Cauchy`. The price is `classic` (L3); there are no new axioms. In the code the statement is proved for a self-contained rational integral-sum $\int f = w\sum_i f(x_i)$; the transfer to the $L^1$ integral layer is a substantive reading of the same scheme (it uses only the monotonicity and boundedness of the integral process), not a separate theorem of this chapter.
[^29]: `dct_diff_bound` in `ProcessDCT.v` (0 axioms): it relies on the additivity of sums and the componentwise triangle inequality `q_sum_abs_le`.
[^30]: `dct_dom_bound` in `ProcessDCT.v` (0 axioms).
[^31]: `process_dct` in `ProcessDCT.v` (0 axioms): from the convergence of the residuals $\int|f_n-f|\to 0$ follows the convergence of the integrals. The package `process_dct_dominated` combines the envelope and the squeeze.
[^32]: `process_fatou_nonneg` and `process_fatou_bounded` in `ProcessFatou.v` (0 axioms); `dominated_integral_bound` is an estimate of the difference of integrals through the dominating function.
[^33]: The headers give the labeling directly: `LebesgueMeasure.v`—Elements: characteristic step functions, measure as integral; Roles: measure of intervals, additivity, monotonicity; Rules: $\mu(A)=I(\chi_A)$, measure from integration, not from $\sigma$-algebras. `ProcessSigmaAdditive.v`—Rules: nonnegativity $\Rightarrow$ growth, finite mass $\Rightarrow$ boundedness $\Rightarrow$ Cauchy.
