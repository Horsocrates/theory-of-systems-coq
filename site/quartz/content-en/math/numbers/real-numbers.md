---
title: "Real Numbers as Processes"
description: "Numbers › Real Numbers as Processes: RealProcess: the process as a function type; The Cauchy condition and the type of real numbers; Arithmetic and order of processes; Convergence criteria for a process; A point as an equivalence class of processes; 0.999… and 1: two processes of one class; Uncountability of processes: trisection and the diagonal; The process continuum: binary processes."
translationOf: "math/numbers/real-numbers.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=a5c6f6c1b6" data-mc-css>

A topic of the branch [[math/numbers/index|Numbers]]: 8 subtopics. The text is assembled from sections of chapters 2.1, 4.2, 4.3, 4.4 and 4.5 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#realprocess-the-process-as-a-function-type" data-router-ignore data-no-popover="true">RealProcess: the process as a function type</a><a href="#the-cauchy-condition-and-the-type-of-real-numbers" data-router-ignore data-no-popover="true">The Cauchy condition and the type of real numbers</a><a href="#arithmetic-and-order-of-processes" data-router-ignore data-no-popover="true">Arithmetic and order of processes</a><a href="#convergence-criteria-for-a-process" data-router-ignore data-no-popover="true">Convergence criteria for a process</a><a href="#a-point-as-an-equivalence-class-of-processes" data-router-ignore data-no-popover="true">A point as an equivalence class of processes</a><a href="#0999-and-1-two-processes-of-one-class" data-router-ignore data-no-popover="true">0.999… and 1: two processes of one class</a><a href="#uncountability-of-processes-trisection-and-the-diagonal" data-router-ignore data-no-popover="true">Uncountability of processes: trisection and the diagonal</a><a href="#the-process-continuum-binary-processes" data-router-ignore data-no-popover="true">The process continuum: binary processes</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## RealProcess: the process as a function type

### From Principle to Type

*From the volume — [chapter 4.2, this section](<math/Volume/04 Process Real Numbers/02 RealProcess as a Type.md#from-principle-to-type>).*

#### What Chapter 4.1 Has Left Us

The previous chapter brought to full clarity the principle $P4$—the principle of Finite Actuality: every system is finite at any moment, and infinity is a property of process, not of object. The chapter showed where $P4$ comes from, what it makes superfluous in standard mathematics and with what it is incompatible, and ended with a thesis: a real number cannot originally be a ready point—originally it is a *process*, a sequence of rational approximations unfolding according to a rule.

But to *name* a process and to *build* it as a full-fledged object of formalization are different things. Chapter 4.1 named it; the present chapter builds it. Its task is to give the process the definition of a *type*: an object of the Rocq formalization just as definite as the inductive type of the natural numbers or the type of the rationals. Until this definition exists, all talk of a “process real number” remains a promise; Chapter 4.2 fulfills the promise.

#### Why a Type of Functions

Chapter 4.1 has already let slip what this definition will be: a process is a function from the natural numbers to the rationals. Before unfolding the construction in full rigor, it is worth understanding why the type is arranged precisely so and why in this arrangement it is *not arbitrary*.

A process needs to answer a single kind of request: “what is the approximation at step $n$?” The request is given by a natural number—the number of the step; the answer is a rational number—the approximation. An object that gives an output-approximation for every input-number is a *function* from numbers to approximations. ToS already has the natural numbers—the inductive type, the scheme of counting from Part II; ToS already has the rational numbers—finite records, the fractions of Part III. The process requires no new source material: it is a function between two types already built.

This is what makes the choice of type inevitable rather than arbitrary. One could imagine a process in some other way—as an infinite list, as a stream, as a pair of a rule and a state. But every such representation either reduces to a function “step number $\mapsto$ approximation” or smuggles in a completed infinity (an infinite list as a ready object), which $P4$ precisely does not admit. A function from numbers to approximations is the least that suffices and the most that $P4$ allows. The type of the process is read off from the principle, not assigned alongside it.

#### The Plan of the Chapter

What follows builds this type step by step and analyzes its apparatus. First, the bare process as a type of functions and its observation by finite prefixes (§ 2.2). Then the condition that selects, from all processes, those fit to be real numbers: the Cauchy property (§ 2.3). Then the arithmetic of processes and the theorems that it does not lead outside the selected class (§ 2.4). Then the type of a real number proper, in which the bearer and the proof are brought together, and an honest account of the fact that the Rocq formalization of ToS gives this type not in one but in several related designs (§ 2.5). Then the relation by which different processes define one and the same number (§ 2.6), and the structural criteria of convergence (§ 2.7). Finally, the summary and the bridge to Chapter 4.3 (§ 2.8).

The chapter, like the previous ones, is checked against the Rocq formalization line by line. And here we will have to be especially attentive: “the process as a type” is represented in the ToS repository not by one construction but by a family of related ones, and the chapter will honestly show this family without passing it off as one single type. This continues the same line of precision that Chapter 4.1 pursued.

### The Bare Process as a Type of Functions

*From the volume — [chapter 4.2, this section](<math/Volume/04 Process Real Numbers/02 RealProcess as a Type.md#the-bare-process-as-a-type-of-functions>).*

#### The Definition of `RealProcess`

In the ToS Rocq repository the basic process type is defined in the file `ProcessCore.v` and bears the name `RealProcess`.[^1]
The definition is extremely short:

```coq
Definition RealProcess := nat -> Q.
```

A process is a function from the natural numbers to the rationals. A term of type `RealProcess` is a rule that assigns a rational approximation to every step number $n$. There is nothing in the definition beyond this: no convergence condition, no limit, no structure—a bare function.

Let us call such an object a *bare process*—bare in the sense that no conditions have yet been imposed on it. A bare process can behave in any way: approach some value, oscillate without limit, run off. The type `RealProcess` accommodates them all. It is important to grasp this at once: `RealProcess` is *wider* than the class of real numbers. Not every bare process is a number; which processes are numbers will be established in § 2.3. For now `RealProcess` is the general carrier type, the space within which the numbers are yet to be singled out.

The simplest inhabitant of this space is the *constant process*:

```coq
Definition const_process (q : Q) : RealProcess := fun _ => q.
```

At every step it outputs one and the same rational number $q$. This is a process that “has already arrived”: its approximations are not refined, because there is nothing to refine. The constant process will serve as a touchstone in all further constructions—the simplest case on which every definition is tested.

#### `RealProcess` Is a Type of Total Functions

Chapter 4.1, in § 1.8, already made a caveat that needs to be unfolded here. Technically, `nat -> Q` is, in Rocq, a type of *total* functions: a term of this type is defined on *every* $n$, not only on the numbers that have already been requested. It would be inaccurate to say that there is “nothing completed” in `RealProcess`.

The distinction here is the same as the one drawn in § 1.4 for the type `nat`. Formally, the type `RealProcess` *exists*, and a term of this type is a legitimate Rocq object over which one can quantify. ToS does not deny this formal fact. ToS reads a term of type `RealProcess` *operationally*—as a rule that computes a rational answer for a presented number $n$. Under this reading a process is a scheme unfolding on request, not an infinite table of values gathered into one. There is no completed infinity as a set-theoretic object—a ready infinite set of pairs “number, value”—in this reading; but in the formal language of Rocq `RealProcess` is precisely a function type. The chapter holds both levels: the formal (a function type) and the ontological (an operational rule)—and does not substitute one for the other.

The technical side is also worth noting. In Rocq, the notation `nat -> Q` is a function type built *on top of* two already existing types—`nat` and `Q`—and taking them as its domain and codomain. The definition of `RealProcess` does not create either the natural or the rational numbers anew; it *uses* them. This agrees with the ontological derivation of § 2.1.2—the process requires no new source material—but it is important to see where the boundary runs: the ontological derivation explains *why* the type is as it is, while formally `nat` and `Q` are ready types of the Rocq language, built in the previous parts of the volume, and Chapter 4.2 does not re-justify them but applies them.

#### Observing a Process: Prefixes

If a process is read operationally—as a rule answering requests—it is natural to ask: what do we actually *observe* when we have a process in hand? The Rocq formalization gives the answer in the file `ProcessGeneral.v`, and this answer is *finite
prefixes*.[^2]
The file introduces the universal process type `GenProcess A := nat -> A`—a process over any type $A$, which for $A = ℚ$ coincides in essence with `RealProcess`—and two operations of observation:

```coq
Definition observe {A : Type} (p : GenProcess A) (n : nat) : A := p n.

Fixpoint prefix {A : Type} (p : GenProcess A) (n : nat) : list A :=
  match n with
  | O => []
  | S k => prefix p k ++ [p k]
  end.
```

The operation `observe` reads the value at one step. The operation `prefix` gathers the first $n$ values of a process into a finite list. And this—`prefix`—is $P4$ in action, written as a function. Whatever we take from a process, we take a *finite prefix*: a list of length $n$, gathered in $n$ steps. The file proves exactly this: the lemma `prefix_length` establishes that a prefix of length $n$ has exactly $n$ elements, and the lemma `prefix_nth` that the $k$-th element of the prefix is exactly $p(k)$. A process is never presented whole; it is presented in prefixes, and every prefix is finite. This is the Finite Actuality of § 1.1 become an operation: at any moment of observation what is present is a finite list, and only the never-completed process of generating such lists is infinite.

**Formalization of the subtopic:** [[math/db/src/process/ProcessCore.v.md|ProcessCore.v]] · [[math/db/src/ProcessGeneral.v.md|ProcessGeneral.v]]

## The Cauchy condition and the type of real numbers

### The Cauchy Condition: Selecting Numbers from Processes

*From the volume — [chapter 4.2, this section](<math/Volume/04 Process Real Numbers/02 RealProcess as a Type.md#the-cauchy-condition-selecting-numbers-from-processes>).*

#### What the Selection Is For

The type `RealProcess` accommodates all bare processes—convergent, divergent, and oscillating without limit. If a real number is a process, then which of them? Clearly not just any. A process that outputs $0, 1, 0, 1, 0, 1, …$ approaches nothing: it forever rushes between two values. It cannot be called a real number—it does not *refine* any number, it simply lists two. For a process to define a number, its approximations must *converge*—over time come ever closer to one another.

So the type `RealProcess` must be narrowed. A real number is not any bare process but a process that has passed a *selection*: one that satisfies a condition of convergence. ToS, following the classical tradition and the operational spirit of Chapter III.4, formulates this condition as the *Cauchy property*.

#### The Definition of the Cauchy Property

The Cauchy property does not speak of a limit. This is essential: a limit would be a ready number toward which the process is going—and if it is precisely the number that we are building, referring to a ready limit would mean reasoning in a circle. The Cauchy property speaks only of *the process itself*: of the fact that its approximations become arbitrarily close *to one another*.

The Rocq formalization writes this as follows. A process is Cauchy if for every positive precision $\varepsilon$ one can point out a step number $N$ such that any two approximations with numbers not less than $N$ are less than $\varepsilon$ apart. In the file `CauchyReal.v` (discussed in detail in § 2.5) this is the predicate `is_cauchy`:

```coq
Definition is_cauchy (a : nat -> Q) : Prop :=
  forall eps : Q, 0 < eps ->
    exists N : nat, forall m n : nat,
      (N <= m)%nat -> (N <= n)%nat -> Qabs (a m - a n) < eps.
```

Let us read this operationally. “For every precision $\varepsilon$”—however small a discrepancy we name; “one can point out $N$”—there is a cutoff; “any $m, n \ge N$”—from this cutoff on, all approximations; “$|a_m - a_n| < \varepsilon$”—differ by less than the named precision. In other words: demand any tightness you like, and the process will sooner or later enter it and never leave it again. The definition does not mention a limit; it is entirely about the internal behavior of the process. It is an operational, $P4$-compatible condition: it is checked by finite requests and needs no completed object.

#### A Number as a Selected Process

Now we can say precisely what a process real number is in a first approximation: it is a bare process that has passed selection by the Cauchy property. The process $0, 1, 0, 1, …$ does not pass the selection—for a tightness smaller than one no cutoff $N$ can be found, and the approximations forever differ by one.

The processes of rational approximations to $\sqrt{2}$ analyzed in Chapter III.4—the Newton process and the process of convergents of the continued fraction—serve as *motivating examples* of such candidates for numbers. Here, however, precision is needed about what has been proved in the repository about these processes. In the formalization of Chapter III.4, their first steps have been checked, the difference between the two processes has been established, and the quality of approximation has been compared at a concrete step. A full proof that the Newton or the continued-fraction process in particular is a Cauchy process—that is, a separate theorem of the form `is_Cauchy` with an estimate of the rate of convergence—is not presented in the checked fragment and requires a formulation of its own. Chapter III.4 supports the idea that different processes lead to one number; the full check of their convergence in Cauchy form is the subject of a separate theorem. What is said here about $\sqrt{2}$ should be read in this exact sense: $\sqrt{2}$ is an exemplary and vivid candidate for the role of a process number, but precisely as a candidate.

Here, however, we must be precise on one point, and this is the first case where the multiplicity of process constructions in the repository makes itself felt (on which see § 2.5). The Cauchy property in ToS is formalized by *two* predicates in two files. In `CauchyReal.v`, the predicate `is_cauchy`, given above. In `ProcessCore.v`, the predicate `is_Cauchy` (with a capital letter), imposed on `RealProcess`. In meaning this is one and the same condition; formally these are *two different predicates* in two different files, and the chapter will not pretend that they are one. The bridge between them is built by the file `CauchyProcessBridge.v`—§ 2.5 will return to it. For now let us remember the substance: *a number is a process that has passed selection by the Cauchy property*—and which of the two predicates records the selection depends on which of the process lines of the repository we are working in. In the E/R/R analysis (§ 2.8.2) the Cauchy property is the rule of selection that singles out representatives of a number from the bearer-processes.

### The Type of a Real Number

*From the volume — [chapter 4.2, this section](<math/Volume/04 Process Real Numbers/02 RealProcess as a Type.md#the-type-of-a-real-number>).*

#### Bearer and Witness in One Object

Until now a real number has been described in two moves: a bare process (the type `RealProcess`, § 2.2) *plus* a condition of selection (the Cauchy property, § 2.3). A number was a process *and* a proof that the process had passed the selection—but these two things lay apart: the process in one place, its Cauchy property in another.

A full-fledged *type* of a real number brings them together into one object. In Rocq this is done by a record—a structure with fields. The file `CauchyReal.v` introduces the type `CauchySeq`:[^3]

```coq
Record CauchySeq := mkCauchy {
  cs_seq :> nat -> Q;
  cs_cauchy : is_cauchy cs_seq
}.
```

A term of type `CauchySeq` is a *pair*: the first field, `cs_seq`, is the process itself, a function from numbers to rationals; the second field, `cs_cauchy`, is a proof that this process satisfies the Cauchy property. The constructor `mkCauchy` assembles the object from these two components: the bearer and the witness of selection together.

Here we must say at once precisely what `CauchySeq` *is* and what it is not, because the temptation to call it directly “the type of real numbers” is great, and this would be inaccurate. `CauchySeq` is the type of process *representatives* of real numbers. A term of type `CauchySeq` is a process of rational approximations together with a proof that it is a Cauchy sequence; it is a *candidate that has passed selection*, a legitimate representative of some real number. But strictly speaking, `CauchySeq` is not yet the *number* proper. The number arises at the next step—as an *equivalence class* of such representatives under the relation `cauchy_equiv` (on which see § 2.6); this step, quotienting, will be taken by Chapter 4.3. The difference is essential, and the chapter will hold to it: `RealProcess` (§ 2.2) is the bare candidate process; `CauchySeq` is the representative process, a candidate that has passed selection; the number proper is a class of equivalent representatives.

With this caveat it is clear how `CauchySeq` differs from `RealProcess`. The type `RealProcess` was *wider*: it also accommodated divergent processes, which define no number. The type `CauchySeq` cannot accommodate a divergent process: to build a term of type `CauchySeq` with a given bearer, one must present the second field—a proof `is_cauchy` for this bearer; and for a process whose Cauchy property has been *refuted*, no such proof can be presented. Therefore the population of the type `CauchySeq` is exactly the Cauchy processes, that is, the admissible representatives of real numbers, and nothing beyond. The selection of § 2.3 is here not a separate step but part of the arrangement of the type.

A small but important detail of the record is the colon with an arrow in `cs_seq :> nat -> Q`. This is a *coercion*: Rocq allows a term of type `CauchySeq` to be applied directly as a function, automatically taking its first field. If $a$ is a `CauchySeq`, then $a (n)$ means `cs_seq` $a (n)$—the approximation of the representative $a$ at step $n$. The representative can be queried as a process without extracting the bearer by hand. The type remembers that the process representative of a number is *still a process*, only a process with a guarantee.

#### The Constructive Completion of the Rational Numbers

It is worth calling the thing by its classical name. What `CauchyReal.v` builds is the Cauchy *completion* of the field of rational numbers: the standard construction by which mathematics obtains the real numbers from the rationals. The rational numbers are incomplete—they have “holes” like $\sqrt{2}$, sequences of approximations that have nowhere to converge *within* $ℚ$. The completion plugs the holes by declaring the convergent sequence of rational approximations itself to be a real number.

The distinctive feature of ToS lies not in the construction itself but in its reading. The classical exposition says: a real number *is* an equivalence class of Cauchy sequences—a ready object of the quotient set. ToS reads the same construction *processually*: `CauchySeq` is not a point of a ready continuum but a *process with a guarantee of convergence*. The header of the file calls this a “constructive completion”: constructive because every representative is presented explicitly, by its process and its proof, without appeal to completed infinity. The same classical construction, read in the spirit of $P4$.

Precision is needed, however, about what has already been *built* in the file. The words about “an equivalence class of Cauchy sequences” are for now a classical mathematical *reading*, not a ready Rocq object. The file `CauchyReal.v` builds the type of representatives `CauchySeq` and the relation `cauchy_equiv`; it does *not* build a quotient type—a type in which equivalent processes would literally become one term. The real number as an equivalence class is, then, the task of the *next* step, not a construction already realized in this file. Chapter 4.2 gives the representatives and the relation; the transformation of representatives into numbers—quotienting—will be carried out by Chapter 4.3.

#### Three Lines of the Process in the Repository

Now the chapter must say directly what it has hinted at several times. “The process as a type” is represented in the Rocq formalization of ToS not by one construction but by *three* related ones, and a reader who opens the repository will meet all three. Honesty requires naming them and showing how they relate.

*The first line* is `RealProcess := nat -> Q` from `ProcessCore.v` (§ 2.2). The bare process: a function without a built-in proof. The arithmetic of `ProcessArithmetic.v` (§ 2.4) and the formal trace of $P4$ from `ProcessFourPrinciples.v` (Chapter 4.1) stand on it. The Cauchy property here is a separate predicate `is_Cauchy`, imposed *from outside*.

*The second line* is `CauchySeq` from `CauchyReal.v` (§ 2.5.1). A process with a *built-in* Cauchy proof; the type of process representatives of a real number. Its own arithmetic (`cauchy_add` and the rest, § 2.6), its own equivalence relation, its own algebraic laws. This line grew up independently in the repository: `CauchyReal.v` does not even import `ProcessCore.v`.

*The third line* is `GenProcess A := nat -> A` from `ProcessGeneral.v` (§ 2.2.3). A universal process over an *arbitrary* type $A$. It is not a competitor of the first two but a *frame* over them: both `RealProcess` and the bearer of `CauchySeq` are special cases of `GenProcess` with $A = ℚ$. The header of the file says directly that `GenProcess A` is the universal process type and that concrete processes are its special cases.

The three lines are conveniently gathered into a table—all the more so since their Cauchy predicates bear similar, easily confused names:

| **File** | **Type** | **Cauchy predicate** | **Status** |
|---|---|---|---|
| `ProcessCore.v` | `RealProcess`, i.e., `nat -> Q` | `is_Cauchy` | Bare process ${}+{}$ external selection |
| `CauchyReal.v` | `CauchySeq` | `is_cauchy` | Process ${}+{}$ built-in proof |
| `ProcessGeneral.v` | `GenProcess A`, i.e., `nat -> A` | `is_cauchy_gen` | General metric frame |

Let us also note the arrangement of the repository: `CauchyReal.v` and `ProcessGeneral.v` lie in the top-level directory `src/`, while `ProcessCore.v` lies in `src/process/`. This is a historical placement of the files; conceptually all three belong to one process layer.

#### How the Three Lines Relate

`ProcessGeneral.v` does not leave the relation of the three lines to guesswork—it partly proves it. The file introduces the rational metric `Qdist` $x y := |x - y|$ and a general Cauchy property `is_cauchy_gen` relative to an arbitrary metric, and then proves the lemma `cauchy_Q_equiv`:

```coq
Lemma cauchy_Q_equiv : forall (a : nat -> Q),
  is_cauchy a <-> is_cauchy_gen Qdist a.
```

The left-hand side is the predicate `is_cauchy` from `CauchyReal.v`; the right-hand side is the general Cauchy property with the metric `Qdist`. The lemma establishes their equivalence: *the Cauchy property of the second line is a special case of the general Cauchy property of the third*. The next lemma, `cauchy_seq_is_gen_process`, completes the picture: every `CauchySeq` is a `GenProcess` $ℚ$ satisfying the general Cauchy property.

It is worth tracing the connection of the lines to the end. `ProcessGeneral.v` connects the second and third lines—the predicate `is_cauchy` with `is_cauchy_gen`. The first line is now connected with the second by a separate file, `CauchyProcessBridge.v`: the predicates `is_Cauchy` (from `ProcessCore.v`, the first line) and `is_cauchy` (from `CauchyReal.v`, the second) formalize one and the same $\varepsilon$-$N$ condition and turned out to *coincide literally*—so the bridge lemma `is_Cauchy_iff_is_cauchy` ($\texttt{is\_Cauchy} R \leftrightarrow \texttt{is\_cauchy} R$ for every $R$) is proved by a simple unfolding of the definitions. The lemma `process_equiv_iff_cauchy_equiv` connects the equivalence *relations* of the two lines as well, and the function `to_CauchySeq` translates a process of the first line into a representative of the second.

This lifts the earlier caveat: the *direction of synchronization* that the chapter used to name here has been *carried through*. The bridge lemma “for every $R$, `is_Cauchy` $R$ holds if and only if `is_cauchy` $R$ holds” has been built (`is_Cauchy_iff_is_cauchy`), and with the full coincidence of the definitions its proof reduced to unfolding. Operations are carried over by the same bridge: the multiplication of the second line, `cauchy_mul`, yields the multiplication of the first, `process_mul`—with Cauchy preservation and compatibility (`CauchyProcessBridge.v`). So the first and second lines are not “related but formally separate” but *machine-linked*: a passage between them is now a reference to something proved, not only a substantive gesture. The difference that remains is *ontological*, not formal—these are two records of one $\varepsilon$-$N$ condition, and the bridge identifies precisely the records.

#### Which Line the Chapter Takes as the Main One

Since there are three lines, we must say on which of them the rest of Part IV stands. The chapter makes a choice and names it explicitly.

As the main type for building the process real number the chapter takes `CauchySeq`—the second line. The reason is simple: it is precisely `CauchySeq` that is a ready type of *representatives*, equipped with all the necessary apparatus. In it the Cauchy proof is built into the object, not attached from outside; its population is exactly the Cauchy processes, the admissible representatives of numbers; for it the equivalence relation with all the necessary properties and the algebraic laws have already been proved (§ 2.6). When Chapter 4.3 builds the number as an equivalence class, and Chapter 4.4 proves uncountability, it is most convenient to rely on a type of representatives that already carries its guarantee inside.

At the same time `RealProcess` is not discarded. It remains in the exposition as the *bare process*—the process *before* the Cauchy condition is imposed, that same wide space of § 2.2 within which representatives are singled out by selection. The difference of the lines now receives a clear meaning, and it is worth naming it in final form: `RealProcess` is the bare candidate process; `CauchySeq` is the *representative* process, a candidate that has passed selection; the *number* proper is a class of equivalent representatives, and Chapter 4.3 builds it. And `GenProcess` remains the universal frame, a reminder that both are special cases of one idea of a process over a type. The chapter does not merge the three lines into one artificially—it assigns them to roles: frame, candidate, representative—and leaves the number to the next chapter.

### The Type Has Been Built

*From the volume — [chapter 4.2, this section](<math/Volume/04 Process Real Numbers/02 RealProcess as a Type.md#the-type-has-been-built>).*

#### What Has Been Done

The chapter began with the promise of Chapter 4.1: a real number is a process, and the process must be given the definition of a type. The promise has been kept. The type has been built—and built step by step, each step of which was necessary.

First, the bare process: the type `RealProcess` as a function from step numbers to rational approximations, observed by finite prefixes (§ 2.2). Then the realization that the bare process is too wide: the type `RealProcess` also accommodates divergent processes, which define no number, and therefore a selection is needed—the Cauchy property, the $\varepsilon$-$N$ condition on the internal drawing together of the approximations (§ 2.3). Then arithmetic: pointwise additive operations and theorems that they survive the selection—the selected class is closed under addition, subtraction, and scaling (§ 2.4). Then the type of process representatives of a real number, `CauchySeq`: a record that brings a process and a proof of its convergence into one object, so that the population of the type is exactly the Cauchy processes, the admissible representatives of numbers (§ 2.5). Then the equivalence relation, saying when two processes define one number, with proved reflexivity, symmetry, transitivity, and compatibility with arithmetic (§ 2.6). Finally, the structural criteria that make it possible to establish convergence without running through $\varepsilon$ (§ 2.7).

The chapter also honestly showed that “the type of the process” exists in the ToS repository in three related designs—the bare `RealProcess`, the guarantee-equipped `CauchySeq`, and the universal frame `GenProcess`—and assigned them to roles: candidate, representative, frame. As the main type for building the process real number throughout the rest of Part IV, the chapter adopted `CauchySeq`—with the clear caveat that the *number* proper is a class of equivalent representatives, and that the step to it will be taken by Chapter 4.3.

#### E/R/R Analysis: The Process Number as a System

The layers just listed fit together into a system—the process real number—and this system has an E/R/R arrangement (Part I). Let us gather its analysis; it only *names* in E/R/R terms what the chapter has already built. The headers of the supporting files give the labeling directly: `ProcessCore.v` declares the rule *every object is a finite process at each stage* ($P4$); `ProcessArithmetic.v`, *every operation preserves the Cauchy property*.[^4] We conduct the analysis in the ontological order Rules $\to$ Roles $\to$ Elements. A caveat on status: “system” is a substantive interpretation; we are dealing with processes and representatives over $ℚ$, while the *number* proper as a class has not yet been built—Chapter 4.3 provides it.

*Rules* (the law $L5$). The constitution is the principle $P4$: a number is not a completed point but a *process* of rational approximations, finite at every stage; from it follows the very arrangement of the bearer—the function `nat -> Q` (§ 2.2). Adjoining the constitution is a concrete layer of rules: the *Cauchy property* as the rule of selection (what is fit to be a number, § 2.3); pointwise arithmetic, *closed* with respect to the Cauchy property (§ 2.4); the *equivalence* relation with its compatibility with arithmetic—the rule “when two processes define one number” (§ 2.6); the structural criteria of convergence (§ 2.7). The honest boundary: the criterion `monotone_bounded_Cauchy` relies on $L3$ (not on pure construction). A full multiplication of two processes is not among the rules of *this* chapter—but it has been built in the repository (`process_mul`, `cauchy_mul`; § 2.4.3 and Chapter 4.3).

*Roles—the significance of positions* (the law $L4$). Here is the central distinction of the whole chapter, read as role statuses. One and the same bearer-process passes through three roles: the *bare candidate* (`RealProcess`—a process before selection), the *representative* that has passed selection by the Cauchy property (`CauchySeq`—a process with a built-in guarantee), and finally the *number*—a class of equivalent representatives. By $L4$, each status is grounded in its own rule: Cauchy selection makes a process a representative, equivalence gathers representatives into a number. This progression of roles—candidate $\to$ representative $\to$ number—is the backbone of the chapter.

*Elements—the bearers* (the law $L1$ and the principle
$P4$). The elements are the rational approximations $a(n)$ at each step; the bearer itself is a process `nat -> Q`, the simplest being the constant `const_process`. By $L1$, each approximation is identical to itself. By $P4$, the bearer is finite at any level: a process is observed in *prefixes*—finite lists of length $n$ (§ 2.2.3)—and is never presented whole.

Let us gather the analysis into a table.

| Component | What it determines | E/R/R |
|---|---|---|
| approximations $a(n)$; the process `nat -> Q` | bearers (finite, $P4$) | Element |
| statuses: candidate $\to$ representative $\to$ number | role positions | Role |
| $P4$: an object is a finite process at a stage | constitution | Rule |
| the Cauchy property | rule of selection | Rule (concr.) |
| pointwise arithmetic (preserves the Cauchy property) | rules of operations | Rule (concr.) |
| equivalence ${}+{}$ compatibility | the rule “the same number” | Rule (concr.) |
| laws $L1$–$L5$ | universal layer | Rule (univ.) |

*Well-formedness.* The labeling is unambiguous: the approximations and the process are elements, the statuses candidate/representative/number are roles, $P4$ with the Cauchy property and arithmetic are rules. There is no self-reference. Two honest caveats. First, the role “number” is *not yet realized* at the level of this chapter: the bearer and the representatives have been built, while the number as a class is built by Chapter 4.3—so the system here is well-formed *at the level of representatives*. Second, the “inevitability” of the type (§ 2.8.3 below) is a substantive thesis, not a Rocq theorem about the uniqueness of the construction.

 This analysis is the E/R/R foundation of the whole of Part IV. It shows that `RealProcess`, `CauchySeq`, and the number are not three competing definitions but three *role statuses* of one bearer, connected by a rule of selection (Cauchy) and a rule of identification (equivalence); and that $P4$ is the constitution by which a number is a process at all, not a point. Both the quotienting of Chapter 4.3 (the number as a class) and the whole analysis of Part V will stand on this type: metric, continuity, derivative, and integral work over process numbers read in exactly this way.

#### The Type Is Not Arbitrary

In conclusion it is worth returning to the thesis of § 2.1: the type of the process real number is *not arbitrary*. Now this can be seen in full. Each of its layers is forced.

A function from numbers to rationals is forced: a process must answer the request “the approximation at step $n$,” and an object that assigns an approximation to a number is precisely such a function; it requires nothing new beyond the already built $ℕ$ and $ℚ$. The Cauchy condition is forced: without selection the type would accommodate divergent processes that define no numbers. Bringing the bearer and the witness together into the record `CauchySeq` is forced: only so does the population of the type coincide with the admissible representatives of numbers and with nothing beyond. The equivalence relation is forced: without it one number would correspond to a family of unidentified representatives. Each layer is an answer to a definite necessity, not a free choice of the constructor.

Here, however, a precise caveat is needed about what this “inevitability” *is* and what it is not. Rocq confirms the *correctness* of the chosen definitions and proofs: that the type `CauchySeq` has been built without contradictions, and that the theorems about it are proved. Rocq does *not* prove the *uniqueness* of this construction among all possible formalizations of the real number. Mathematics knows other paths too—Dedekind cuts, localic reals, interval representations; ToS chooses the process path for the substantive reasons set out in Chapter 4.1 and in § 2.1, not because the other paths are formally excluded. Therefore “the type is not arbitrary” and “the type is structurally inevitable” are a *philosophical-methodological* conclusion of the chapter: each layer of `CauchySeq` is forced by the task “to build number as a process in the spirit of $P4$.” This is not a Rocq theorem and not a statement about the uniqueness of the construction in general. The chapter puts forward a strong substantive thesis and at once outlines its boundaries—exactly as Chapter 4.1 did with the formal trace of $P4$.

#### The Bridge to Chapter 4.3

The type has been built—but one thing has not been carried through to the end, and Chapter 4.2 leaves it to Chapter 4.3 deliberately. The type `CauchySeq` distinguishes more objects than there are real numbers: to one number there corresponds a whole class of equivalent processes (§ 2.6). The relation identifying them has been built and equipped with all the necessary properties—but the *quotienting* by it, the passage from processes to their classes, has not yet been carried out.

This passage is the subject of Chapter 4.3. It will declare a real number an equivalence class of processes and analyze what becomes a *point* under such a view: the point will turn out to be not an original object but precisely a class—a mode of consideration into which the operator passes when abstracting from the differences between processes with a common limit. There, too, the famous equality of zero point nine repeating and one will receive its analysis. In the terms of the present chapter it will appear as follows: the process of decimal approximations $0.9;\ 0.99;\ 0.999;\ …$ and the constant process `cauchy_const 1` are two *different* representatives, but one equivalence class, and hence one number. The exact form is the definition of a concrete representative for $0.999…$, a constant representative for one, and a proof of their equivalence by `cauchy_equiv`; in the file `process/ProcessNinePoint.v` it is written as follows:

```coq
Definition nine_process : CauchySeq := to_CauchySeq nine_raw nine_raw_is_Cauchy.
Definition one_process  : CauchySeq := cauchy_const 1.
Theorem nine_process_equiv_one : cauchy_equiv nine_process one_process.
```

Here `nine_raw` is the process of truncations $0.9;\ 0.99;\ …$, and `nine_raw_is_Cauchy` is the proof of its Cauchy property; the same theorem for bare processes (`nine_equiv_one`) is analyzed in Chapter 4.3.

The equality $0.999… = 1$ will thus turn out to be not a paradox but a simple consequence of the fact that the two representatives fell into one class. The present chapter has built the type of representatives and the relation `cauchy_equiv`; Chapter 4.3 will carry out the quotienting and analyze this example on it. Chapter 4.4 will then prove the uncountability of processes, Chapter 4.5 will reformulate the question of the continuum, and Chapter 4.6 will close the part.

The present chapter has given Part IV its main building material—the type of process representatives of a real number. Everything that follows works with this type.

*A process representative of a real number is a process of rational approximations that has passed selection by the Cauchy property, taken as an object of a single type. The Rocq formalization of ToS gives this type in three related designs: the bare process `RealProcess`
${}={}$ `nat -> Q` with the external predicate `is_Cauchy`; the type `CauchySeq` equipped with a built-in proof of convergence
${}={}$ `mkCauchy { cs_seq; cs_cauchy }`; and the universal frame `GenProcess A` ${}={}$ `nat -> A`. These designs are connected (the lemma `cauchy_Q_equiv` reduces the Cauchy property of the second line to the general case of the third; the lemma `is_Cauchy_iff_is_cauchy` connects the first line with the second); the chapter assigns the three lines to roles—candidate, representative, frame—and adopts `CauchySeq` as the main type for building the number in Part IV. What is essential: `CauchySeq` is a type of *representatives*, while the *number* proper is a class of equivalent representatives; the quotienting will be carried out by Chapter 4.3. Over the type a pointwise additive arithmetic is defined—addition, subtraction, negation, rational scaling—and it is proved that it preserves the Cauchy property; *this* chapter does not build a full multiplication of two processes (it has been built separately: `process_mul`, `cauchy_mul`). An
equivalence relation `cauchy_equiv` has been introduced with proved reflexivity, symmetry, transitivity, and compatibility with arithmetic—different processes can be representatives of one number. Convergence is established not only by the definition but also by structural criteria—monotonicity with boundedness, a geometric rate. The basic construction `CauchySeq`, the relation `cauchy_equiv`, and the additive arithmetic in `CauchyReal.v` carry zero axioms and zero incomplete proofs; certain structural criteria—for example, monotonicity with boundedness—use the classical logic of $L3$, which is noted specially. The type is not arbitrary: each of its layers is forced by the task of building number as a process in the spirit of $P4$—this is a substantive thesis of the chapter, not a Rocq theorem and not a statement about the uniqueness of the construction among all formalizations of the real number. The real number as an equivalence class of representatives, and the point as such a class, are built by Chapter 4.3.*

**Formalization of the subtopic:** [[math/db/src/CauchyProcessBridge.v.md|CauchyProcessBridge.v]] · [[math/db/src/CauchyReal.v.md|CauchyReal.v]] · [[math/db/src/process/ProcessArithmetic.v.md|ProcessArithmetic.v]] · [[math/db/src/process/ProcessCore.v.md|ProcessCore.v]] · [[math/db/src/process/ProcessFourPrinciples.v.md|ProcessFourPrinciples.v]] · [[math/db/src/process/ProcessNinePoint.v.md|ProcessNinePoint.v]] · [[math/db/src/ProcessGeneral.v.md|ProcessGeneral.v]] · [[math/db/src/Sqrt2Processes.v.md|Sqrt2Processes.v]] · [[math/db/src/stdlib/RefinementSqrt.v.md|RefinementSqrt.v]]

## Arithmetic and order of processes

### The Arithmetic of Processes

*From the volume — [chapter 4.2, this section](<math/Volume/04 Process Real Numbers/02 RealProcess as a Type.md#the-arithmetic-of-processes>).*

#### The Operations Are Pointwise

Arithmetic operations are needed on numbers. If a process real number is a process, then the operations, too, will have to be carried out on processes—and we must say what that means. The Rocq formalization answers in the file `ProcessArithmetic.v`, and the answer is simple: operations on processes are *pointwise*.[^5]
In the current process core the additive operations and scaling by a rational constant are formalized: addition, the opposite process, subtraction, and multiplication by a rational number. To add two processes is to add their approximations at each step separately:

```coq
Definition process_add (R1 R2 : RealProcess) : RealProcess :=
  fun n => R1 n + R2 n.

Definition process_neg (R : RealProcess) : RealProcess :=
  fun n => - (R n).

Definition process_sub (R1 R2 : RealProcess) : RealProcess :=
  fun n => R1 n - R2 n.

Definition process_scale (c : Q) (R : RealProcess) : RealProcess :=
  fun n => c * R n.
```

The sum of the processes $R_1$ and $R_2$ at step $n$ is the sum of the rational numbers $R_1(n)$ and $R_2(n)$; the opposite process changes sign at each step; subtraction and multiplication by a rational constant work likewise, pointwise. The definitions do not go beyond rational arithmetic: at each separate step it is *rational* numbers, finite records, that are added and multiplied. There is nothing infinite in these definitions—there is only a rule that applies the pointwise rational operation at every step on request. The arithmetic of processes inherits the $P4$ arrangement of the process: it too is a scheme, not a completed object.

It is worth noting the boundary of this apparatus at once. The listed operations are the additive ones (addition, negation, subtraction) and scaling by a *rational* constant. A full *multiplication* of two arbitrary process numbers—the operation $R_1, R_2 \mapsto (n
\mapsto R_1(n)\cdot R_2(n))$ with a proof that it preserves the Cauchy property—is not among the operations of `ProcessArithmetic.v`, and the present chapter neither builds nor uses it. Multiplication itself, however, has been built in the repository—in a separate file: `process_mul` with the Cauchy-preservation lemma `mul_preserves_Cauchy` (`CauchyProcessBridge.v`), and, on the packaged line, `cauchy_mul` with the field laws (`RealField.v`). It is indeed more complicated than addition (the estimate of a product involves the boundedness of the factors) and belongs to the construction of the *field*—Chapter 4.3 turns to it (§ 3.6). Here the subject is the type of number and its additive arithmetic; this chapter does not use multiplication, but multiplication is no longer an open direction.

#### The Operations Preserve the Cauchy Property

The pointwise definition of the operations does not in itself guarantee anything yet. A legitimate question arises: if $R_1$ and $R_2$ are numbers—that is, they have passed the selection of § 2.3 and satisfy the Cauchy property—will their sum again be a number? In other words: does arithmetic lead outside the selected class? If it did, the real numbers would not be closed under addition, and the whole construction would lose its meaning.

`ProcessArithmetic.v` proves that it does not. The file contains four preservation theorems:

```coq
Theorem add_preserves_Cauchy : forall R1 R2,
  is_Cauchy R1 -> is_Cauchy R2 -> is_Cauchy (process_add R1 R2).
Theorem neg_preserves_Cauchy : forall R,
  is_Cauchy R -> is_Cauchy (process_neg R).
Theorem sub_preserves_Cauchy : forall R1 R2,
  is_Cauchy R1 -> is_Cauchy R2 -> is_Cauchy (process_sub R1 R2).
Theorem scale_preserves_Cauchy : forall c R,
  is_Cauchy R -> is_Cauchy (process_scale c R).
```

Each asserts one thing: an operation applied to Cauchy processes yields a Cauchy process again. The proofs are classical $\varepsilon$-arguments: for the sum to fit within the precision $\varepsilon$, it suffices for each summand to fit within $\varepsilon/2$, and the triangle inequality for the absolute value of rationals completes the matter. What is essential is not the arrangement of the proofs but their result: *the selected class is closed under arithmetic*. Adding, subtracting, and scaling real numbers, we again obtain real numbers—we do not fall out of the class that the selection of § 2.3 singled out.

#### The Connection with $P4$ of Chapter 4.1

It is worth noticing that these preservation theorems echo what we met in Chapter 4.1. There the predicate `P4_formalized` from `ProcessFourPrinciples.v` was a conjunction of three statements: a Cauchy process exists; a certain operation on Cauchy processes preserves the Cauchy property; the sum of Cauchy processes is a Cauchy process. The third conjunct of `P4_formalized` is exactly the theorem of closure under addition, analogous to `add_preserves_Cauchy` given here.

The second conjunct requires a caveat, and an important one. In `P4_formalized` it is written through `process_product` and `process_fst`: the preservation of the Cauchy property under the first projection of the *product* of processes. The word *product* here refers to the product of processes in the structural, categorical sense—to forming a pair of processes and its projections—and *not* to the arithmetic multiplication of two real numbers $R_1(n)\cdot R_2(n)$. The chapter does not mix these two things. The arithmetic closure that the present chapter actually uses and that `ProcessArithmetic.v` provides is closure under addition, subtraction, negation, and rational scaling (§ 2.4.2); arithmetic multiplication of two processes is not among it, as noted in § 2.4.1.

The connection with Chapter 4.1 is therefore substantive but not literal. Chapter 4.1 spoke of `P4_formalized` as the *formal trace* of the principle $P4$—a machine-checkable core recording that Cauchy processes exist and are closed under *certain* operations. The present section shows additive closure up close, at the level of individual theorems of `ProcessArithmetic.v`. What in Chapter 4.1 was compressed into a single predicate-trace is unfolded here into a working additive arithmetic. The process real number does not merely *exist* as a type—one *computes* with it: additive operations are defined, and they do not destroy its numerical nature. In the terms of § 2.8.2 these are rule-operations (Rules) that preserve the role “number”: the selected class is closed.

### Arithmetic and Order on Classes

*From the volume — [chapter 4.3, this section](<math/Volume/04 Process Real Numbers/03 Point as Equivalence Class of Processes.md#arithmetic-and-order-on-classes>).*

#### Why Compatibility Is Needed

If a point is a class, then it is classes that will have to be added—and here the question of well-definedness arises. A class is given by *any* of its representatives; one class has many representatives. To add two classes, it is natural to take a representative from each and add the representatives. But the result must not depend on *which* representatives we chose: otherwise addition would be an operation not on numbers but on processes, and “the sum of points” would have no meaning.

The requirement is precise: if the representatives are replaced by equivalent ones, the sum must remain in the same class. In the language of § 3.3 this means that the operations must *respect* the relation `cauchy_equiv`. Only operations with this property *descend* from representatives to classes—that is, are well defined on points.

#### Addition and Negation: Compatibility Is Proved

For the additive operations the Rocq formalization proves this property directly. Chapter 4.2 has already cited the corresponding lemmas from `CauchyReal.v`; here they receive their true purpose—the justification of arithmetic on classes:

```coq
Lemma cauchy_add_compat : forall a a' b b' : CauchySeq,
  a ~~ a' -> b ~~ b' -> cauchy_add a b ~~ cauchy_add a' b'.
Lemma cauchy_neg_compat : forall a a' : CauchySeq,
  a ~~ a' -> cauchy_neg a ~~ cauchy_neg a'.
```

`cauchy_add_compat`: both summands have been replaced by equivalent ones—the sum has remained equivalent. `cauchy_neg_compat`: the same for the change of sign. So addition and negation *descend* to classes: the sum of two points and the point opposite to a given one are well defined, and the result does not depend on the choice of representatives. Subtraction is obtained from the same source—as addition of the opposite. On classes, then, there is an additive arithmetic: points can be added, subtracted, and negated, and these are operations on *numbers*, not on randomly chosen processes.

#### Order: A Weaker but Important Fact

With order the situation is subtler, and here the chapter will say exactly what has been proved, no more. In `CauchyReal.v` there is the relation `cauchy_le`—the process “less than or equal to”—and about it the lemma `cauchy_le_of_equiv` is proved:

```coq
Lemma cauchy_le_of_equiv : forall a b : CauchySeq,
  a ~~ b -> cauchy_le a b.
```

It says: equivalent representatives are connected by the relation `cauchy_le` (and, by symmetry, in the reverse direction as well), that is, they are *mutually indistinguishable* by this order. This is a substantive and necessary fact: it means that equivalent processes are not strictly ordered relative to each other—which agrees with their defining one number.

This is the basic direction: the mutual indistinguishability of equivalent representatives. The full compatibility of order with the replacement of a representative is a statement of the form: if
$a \mathbin{\sim\mkern-3mu\sim} a'$ and $b \mathbin{\sim\mkern-3mu\sim} b'$,
then `cauchy_le` $a b$ implies `cauchy_le` $a' b'$;
it is precisely this statement that carries the order relation *from representatives to classes* in full. This lemma—under the name `cauchy_le_compat`—is now *proved*, in the file `RealPointTopology.v`, and with it `cauchy_le_Proper` (the relation `cauchy_le` is compatible with `cauchy_equiv` in both directions). Therefore the result is stronger than the chapter cautiously outlined: *both* the additive structure (through `cauchy_add_compat` / `cauchy_neg_compat`) *and* the order relation (through `cauchy_le_compat`) descend to classes—both are well defined on points, not only on processes.

#### What This Yields

The result of the section is now fuller than it was. The equivalence class is not merely “a bundle of processes”: on classes there is a provably well-defined numerical *ring* structure and a compatible order. Addition, subtraction, and negation descend to classes (§ 3.6.2); order descends fully (`cauchy_le_compat`, § 3.6.3). Multiplication has been built too: `cauchy_mul` (the file `RealField.v`) with proved commutativity, associativity, unit, and distributivity, compatibility with equivalence (`cauchy_mul_compat`), and the morphism `cauchy_mul_Proper` (`RealPointSetoid.v`), which carries it down to the classes; on the bare line of processes it corresponds to `process_mul` (`CauchyProcessBridge.v`). So classes can be added, subtracted, multiplied, and compared—and these are operations on *numbers*, well defined on points. An honest measure remains: the multiplicative inverse (`cauchy_inv_is_cauchy`) is defined only for representatives bounded away from zero—division is partial, as befits a constructive field (a process that is merely *equivalent* to zero cannot be inverted). A full field structure with *total* division is not a gap to be closed but a boundary of the constructive notion of number itself.[^6]

**Formalization of the subtopic:** [[math/db/src/CauchyProcessBridge.v.md|CauchyProcessBridge.v]] · [[math/db/src/CauchyReal.v.md|CauchyReal.v]] · [[math/db/src/process/ProcessArithmetic.v.md|ProcessArithmetic.v]] · [[math/db/src/process/ProcessCore.v.md|ProcessCore.v]] · [[math/db/src/process/ProcessFourPrinciples.v.md|ProcessFourPrinciples.v]] · [[math/db/src/RealField.v.md|RealField.v]] · [[math/db/src/RealFieldApart.v.md|RealFieldApart.v]] · [[math/db/src/RealPointSetoid.v.md|RealPointSetoid.v]] · [[math/db/src/RealPointTopology.v.md|RealPointTopology.v]]

## Convergence criteria for a process

### Structural Criteria of Convergence

*From the volume — [chapter 4.2, this section](<math/Volume/04 Process Real Numbers/02 RealProcess as a Type.md#structural-criteria-of-convergence>).*

#### What Sufficient Conditions Are For

The Cauchy property of § 2.3 is a definition: it says *what it means* to be a convergent process. But checking it directly by the definition—searching for a cutoff $N$ for every precision $\varepsilon$—is not always convenient. Often a process is arranged so that its convergence is visible from its *structure*, without running through $\varepsilon$. Mathematics therefore needs *sufficient conditions* for the Cauchy property: structural criteria from which the Cauchy property follows. The Rocq formalization of ToS provides such criteria, and the present section gathers the main ones.

#### Monotonicity and Boundedness

The first and most important criterion is classical. A process is called *monotonically increasing* if each next approximation is not less than the previous one, and *monotonically decreasing* if it is not greater. `ProcessArithmetic.v` introduces both notions:

```coq
Definition monotone_increasing (R : RealProcess) : Prop :=
  forall n, R n <= R (S n).
Definition monotone_decreasing (R : RealProcess) : Prop :=
  forall n, R (S n) <= R n.
```

And it proves a criterion of convergence—the theorem
`monotone_bounded_Cauchy`:

```coq
Lemma monotone_bounded_Cauchy : forall R ub,
  monotone_increasing R -> (forall n, R n <= ub) -> is_Cauchy R.
```

A monotonically increasing process bounded above by some bound $ub$ is a Cauchy process. The dual theorem, `decreasing_bounded_Cauchy`, asserts the same for a monotonically decreasing process bounded below. In substance this is a familiar principle: a sequence that grows all the time but cannot get over a ceiling must converge—it simply has nowhere to go except to cluster at some value. The criterion is powerful: it reduces the check of convergence to two structural facts—monotonicity and boundedness—neither of which requires running through $\varepsilon$.

The proof in the file relies on the *Archimedean property* of the rational numbers—the lemma `q_archimedean`: for any bound $d$ and any positive quantity $\varepsilon$ there is a natural number $K$ for which $K\varepsilon$ exceeds $d$. This is an important technical support: it is precisely the Archimedean property that keeps a monotone bounded process from “hanging” before it comes to cluster. `ProcessArithmetic.v` does not postulate the Archimedean property but proves it—through integer division.

A caveat on logical status is needed here, and the chapter makes it. Unlike the basic file `CauchyReal.v`, the proof of `monotone_bounded_Cauchy` in `ProcessArithmetic.v` uses *classical logic*: the code applies case analysis through `classic` (the file imports `Classical`). For ToS this is not a new external axiom—`classic` is the already accepted law $L3$ (Chapter 4.1, § 1.2.4)—but the status of this proof should be distinguished from fully constructive lemmas. `CauchyReal.v`, with its basic construction `CauchySeq`, the relation `cauchy_equiv`, and additive arithmetic, manages without `classic` altogether; the structural criterion `monotone_bounded_Cauchy`, by contrast, relies on $L3$. The chapter notes this so as not to pass off a classical criterion as constructive in the same sense in which the basic construction of the type is constructive.

#### Geometric Rate: The Process Gap

The second criterion is of another nature and is connected with the *rate* of convergence. The file `ProcessBounds.v` introduces a structure that can be called a *process gap*.[^7]
This is the record `has_process_mass_gap` with three conditions: the process has a stable positive lower bound; its approximations converge at a *geometric* rate—the discrepancy decreases as a power of some number less than one; and the process decreases monotonically.

The name `has_process_mass_gap` should be read as a *technical term* of the process formalization—the presence of a positive lower gap and a geometric estimate of the rate. It is not a statement about a physical mass gap in the sense of quantum field theory; the caveat is not superfluous, since the ToS repository also contains files of physical content, and the reader might connect the names. Here `has_process_mass_gap` is a purely structural notion of convergence.

The main theorem of the file is `pmg_implies_cauchy`: a process with such a gap is a Cauchy process. A geometric rate is a very strong structural condition: if the discrepancy of the approximations decreases as $r^n$ with $r < 1$, convergence is not merely guaranteed, it is fast. But this condition is *sufficient, not necessary*: the process gap is not a criterion of convergence in general but only one of the paths to it. There exist Cauchy processes that have neither a positive lower bound nor a geometric rate—and the file shows this directly: the theorems `pathological_no_pmg` and `vanishing_no_pmg` establish that the zero process and a process decreasing to zero have no such gap. The gap condition is substantive: it holds for some convergent processes, not for all. The chapter cites it as *one of* the structural criteria for the Cauchy property—not as universal as monotonicity with boundedness, and not as the main one.

#### Completeness: A Process Is Approximated by Rationals

The third topic is not a criterion for the Cauchy property but a *consequence* of it, and this topic concerns completeness. `CauchyReal.v` proves the theorem `cauchy_rational_approx`: every Cauchy process, at sufficiently distant steps, is approximated arbitrarily closely by a *rational* number—one of its own approximations. And the theorem `cauchy_complete_self`, with its two-sided form `cauchy_complete_self_two_sided`: a Cauchy process converges “to itself”: its tail fits within any prescribed precision around any sufficiently distant approximation.

Precision is needed here about what exactly is proved. These two theorems fix the *basic form* of the completeness of the construction: each `CauchySeq` itself provides rational approximations and converges to itself as a process object. This is *not yet* the full metatheorem of metric completeness—not the statement “every Cauchy sequence of process real numbers has a process real number as its limit.” Such a theorem would require a separate formulation: sequences of real numbers, their limits, and a proof that the limit is again a real number. `cauchy_rational_approx` and `cauchy_complete_self` are not equal to it; the full metric completeness of the space of classes of `CauchySeq` is a separate task, going beyond Chapter 4.2. In substance, however, what has been said suffices for the main point: the rational numbers are incomplete ($\sqrt{2}$ “does not fit” in them), while the process construction removes this incompleteness at the basic level—every Cauchy process has something to converge to: itself. And this basic result is proved without completed infinity: `CauchyReal.v` at its base carries zero axioms; the construction is constructive over $ℚ$.

**Formalization of the subtopic:** [[math/db/src/CauchyReal.v.md|CauchyReal.v]] · [[math/db/src/process/ProcessArithmetic.v.md|ProcessArithmetic.v]] · [[math/db/src/process/ProcessBounds.v.md|ProcessBounds.v]] · [[math/db/src/process/ProcessCore.v.md|ProcessCore.v]] · [[math/db/src/RealPointComplete.v.md|RealPointComplete.v]]

## A point as an equivalence class of processes

### When Two Processes Define One Number

*From the volume — [chapter 4.2, this section](<math/Volume/04 Process Real Numbers/02 RealProcess as a Type.md#when-two-processes-define-one-number>).*

#### Different Processes, One Number

Chapter III.4 has already noted—and Chapter 4.1 repeated—that one real number has *many* processes. Not one process of rational approximations leads to $\sqrt{2}$, but different ones: one can approximate $\sqrt{2}$ by decimal fractions, by the convergents of the continued fraction, by Newton iterations. These are different processes—different functions from numbers to rationals, giving different approximations at the same steps. But the number they define is *one*.

So the type `CauchySeq` distinguishes more objects than there are real numbers: to one number there corresponds a whole family of terms of type `CauchySeq`. This is the reason why § 2.5 called `CauchySeq` a type of *representatives* rather than of the numbers themselves: one number has many representatives. To pass from representatives to numbers, we must *identify* the processes that define the same thing. We need a relation: “the process $a$ and the process $b$ define one number.”

#### The Equivalence Relation on Processes

When do two Cauchy processes define one number? When their approximations draw together without limit over time—differ by less than any prescribed precision. This is the same $\varepsilon$-$N$ argument as in the Cauchy property, only now applied to a *pair* of processes. `CauchyReal.v` introduces it as the predicate `cauchy_equiv`:

```coq
Definition cauchy_equiv (a b : CauchySeq) : Prop :=
  forall eps : Q, 0 < eps ->
    exists N : nat, forall n : nat,
      (N <= n)%nat -> Qabs (cs_seq a n - cs_seq b n) < eps.
```

The processes $a$ and $b$ are equivalent if for every precision $\varepsilon$ there is a cutoff $N$ from which on their approximations differ by less than $\varepsilon$. The file introduces a sign for this relation—$a \mathbin{\sim\mkern-3mu\sim} b$ (in the notation of the repository,
`a ~~ b`).

For such a relation to be fit for identifying numbers, it must be an *equivalence relation*—reflexive, symmetric, transitive. `CauchyReal.v` proves exactly this, with three separate lemmas: `cauchy_equiv_refl` (every process is equivalent to itself), `cauchy_equiv_sym` (if $a$ is equivalent to $b$, then $b$ is equivalent to $a$), `cauchy_equiv_trans` (if $a$ is equivalent to $b$, and $b$ to $c$, then $a$ is equivalent to $c$). The three properties are proved; `cauchy_equiv` is a full-fledged equivalence relation on the type `CauchySeq`.

#### Arithmetic Respects Equivalence

An equivalence relation alone is not enough—it must also be *compatible* with arithmetic. If a number can be given by different processes, then the result of addition must not depend on which process-representatives we took. Adding $a$ to $b$, and adding a process $a'$ equivalent to $a$ to a process $b'$ equivalent to $b$, we must obtain equivalent results—otherwise addition would be an operation not on *numbers* but only on processes.

`CauchyReal.v` proves this as well. The file defines the arithmetic of the second line—`cauchy_add`, `cauchy_neg`, `cauchy_sub`, `cauchy_const`—where each operation is a `mkCauchy`: it builds a new `CauchySeq`, immediately equipping the result with a proof that it is again Cauchy (this is the same closure as in § 2.4, but carried out within the second line). And then come the key compatibility lemmas:

```coq
Lemma cauchy_add_compat : forall a a' b b' : CauchySeq,
  a ~~ a' -> b ~~ b' -> cauchy_add a b ~~ cauchy_add a' b'.
Lemma cauchy_neg_compat : forall a a' : CauchySeq,
  a ~~ a' -> cauchy_neg a ~~ cauchy_neg a'.
```

The lemma `cauchy_add_compat` says: replacing the summands by equivalent ones gives an equivalent sum; `cauchy_neg_compat` says the same for the change of sign. Arithmetic *respects* the equivalence relation. This means that the operations are well defined not only on processes but also on *numbers*—on classes of equivalent processes: the result does not depend on the choice of representative.

#### What This Prepares for Chapter 4.3

What has been assembled in this section is a direct bridge to the next chapter. `CauchySeq` gives the processes; `cauchy_equiv` says which of them define one number; reflexivity, symmetry, and transitivity make this relation a genuine equivalence; the compatibility lemmas ensure that arithmetic survives the passage to classes. Everything is ready for the step that Chapter 4.3 will take: to declare a *real number* an equivalence class of processes, and a *point* not an original object but precisely such a class, a mode of consideration into which the operator passes when abstracting from the differences between processes with a common limit. The present chapter has built the type and equipped it with a relation; Chapter 4.3 will carry out the quotienting.

### From Representatives to Number

*From the volume — [chapter 4.3, this section](<math/Volume/04 Process Real Numbers/03 Point as Equivalence Class of Processes.md#from-representatives-to-number>).*

#### What Chapter 4.2 Has Left Us

The previous chapter built the type of the process representative of a real number. It went along the path step by step: the bare process `RealProcess` as a function from step numbers to rational approximations; selection by the Cauchy property, which cuts off divergent processes; the type `CauchySeq`, which brings a process and a proof of its convergence into one object; additive arithmetic, which does not lead outside the selected class; and finally the equivalence relation `cauchy_equiv`, which says when two processes define one and the same number.

And at the last step Chapter 4.2 made an important caveat, for the sake of which the present chapter was written. The type `CauchySeq` is a type of *representatives* of a real number, not of the numbers themselves. One number has *many* representatives: decimal approximations, the convergents of the continued fraction, and Newton iterations all lead to $\sqrt{2}$—different processes, different terms of type `CauchySeq`—yet the number they define is one. Chapter 4.2 built the representatives and equipped them with the relation “to define one number”; but the *number proper*—what is obtained when we stop distinguishing equivalent representatives—it deliberately left to the next chapter.

#### The Unfinished Step: Quotienting

The step to be taken is called *quotienting* in mathematics. Given: a type of representatives and an equivalence relation on it. Required: to pass from the representatives to their *classes*—to unite into one object all the representatives that the relation does not distinguish. The equivalence class will be what we call a *number*; and together with the number, a *point*.

Chapter 4.2 prepared everything necessary for this step. The relation `cauchy_equiv` has been proved reflexive, symmetric, and transitive—that is, it is a full-fledged equivalence relation, by which quotienting is *legitimate*. The additive arithmetic has been proved compatible with this relation—so the operations will survive the passage to classes. All that is missing is the passage itself: the declaration that a real number *is* an equivalence class, and an analysis of what happens to the notion of a point under such a declaration.

#### The Plan of the Chapter

The present chapter takes this step—and takes it not as a purely technical operation but as an ontological turn. If a number is a class of processes, then the *point*—the point of the real line, the familiar atom of continuous magnitude—ceases to be an original object. It turns out to be *derived*: a class of equivalent processes, a mode of consideration into which the operator passes when abstracting from the differences between processes with a common limit.

What follows proceeds thus. First, why the point cannot be primary at all in the $P4$ ontology (§ 3.2). Then the relation “to define one number” and its proved properties (§ 3.3), and right after it what Chapter 4.2 outlined and what needs to be unfolded here: the two representations of the process, `CauchySeq` and `RealProcess`, are formally connected by a bridge (§ 3.3.1). Then the equivalence class as a point (§ 3.4) and the point as a mode, not an object (§ 3.5). Then what happens to arithmetic and order in the passage to classes (§ 3.6). Then the culmination—the analysis of the equality of zero point nine repeating and one (§ 3.7). Finally, the summary and the bridge to Chapter 4.4
(§ 3.8).

The chapter, like the previous ones, is checked against the Rocq formalization line by line, and here we will have to be especially precise on one point—the distinction between a *setoid* and a *quotient type*. The setoid—a type of representatives together with an equivalence relation on it—is now formalized in the ToS repository: the file `RealPointSetoid.v` registers `cauchy_equiv` as an `Equivalence`, names the carrier `RealPoint := CauchySeq`, and proves that the operations are morphisms (`Proper`) respecting the equivalence. The *quotient type* itself—a new type in which equivalent processes would literally become one term—has not been built as a separate object, and *deliberately* so: it would reify a mode into a thing and would require axioms (§ 3.4.3). The chapter does not pass one off as the other: it conducts “the point as a class” on the formalized setoid, and honestly leaves aside the reification into a quotient type as a path that ToS declines by
$P4$. This continues the same line of precision that Chapters 4.1 and 4.2 pursued.

### Why the Point Cannot Be Primary

*From the volume — [chapter 4.3, this section](<math/Volume/04 Process Real Numbers/03 Point as Equivalence Class of Processes.md#why-the-point-cannot-be-primary>).*

#### The Familiar Picture: The Point as an Atom of the Line

In the familiar mathematical picture the point is primary. The real line is thought of as a collection of points already gathered into one; the point is its indivisible atom, a ready object that simply *is*. The number $\sqrt{2}$, on this view, is a definite point occupying its place on the line between $1.41$ and $1.42$; the processes of rational approximation only *point* to it, edging toward a ready place that existed before any approximation.

This picture is so familiar that it seems the only one possible. But it carries within itself exactly the assumption that the principle $P4$ rejects. The collection of all the points of the line is a completed infinity: an uncountable set of atoms gathered into a ready object. The point as an atom of this collection is an element of a completed whole. To accept the point as primary is to accept the completed line as primary; and Chapter 4.1 showed that there is no completed line in the $P4$ ontology.

#### What There Is Not and What There Is

Let us say directly and positively what there is and what there is not. A completed real line—a ready uncountable collection of point-atoms—does not exist: it is a completed infinity, and $P4$ excludes it. Ready points existing *before* any process and *independently* of it do not exist either: the point-atom is an element of that very completed collection.

This does not mean, however, that a symbol or type called $ℝ$ cannot be introduced in the metalanguage. It can be introduced—mathematics does exactly that. $P4$ rules out not the symbol but a certain *reading* of it: $ℝ$ must not be read as a primary completed collection of points existing by itself. In ToS such a symbol must be *recovered*—it must receive meaning as a mode of working with processes, not as a ready given. The distinction is the same as the one Chapter 4.1 drew for the type `nat` and Chapter 4.2 for `RealProcess`: the formal object of the language exists, but it is read operationally, not as a completed actual infinity.

What there is, is processes. Chapter 4.2 built them as full-fledged objects: the type `CauchySeq`, a process of rational approximations with a proof of convergence. The process is *primary* in the sense in which the point cannot be primary: it is presented explicitly, by its rule and its witness, without requiring a completed collection. The process is what $P4$ mathematics *begins* with.

So the order of construction is the reverse of the familiar one. Not “there is a line of points, and processes converge to the points,” but “there are processes, and the point must be *built* from them.” The point does not come before the process; the point comes *after* the process, as the result of some operation on processes. Which operation exactly, the following sections will show; but it is already clear that the point cannot be posited *before* the processes—it can only be *obtained* *from* them.

#### The Point as a Recoverable Mode

Here it is important not to fall into the opposite extreme. To say “there are no ready points” is not to say that the notion of a point is meaningless or that it must be abandoned. Chapter 4.1, in § 1.8, already outlined the right formulation: the point is not abolished—it is *recovered later*, as a derived mode. Chapter 4.2, in § 2.8, repeated this, pointing to quotienting as the mechanism of recovery.

The point, then, is a legitimate notion, but *not in the place* where we are used to seeing it. It is not a foundation but a superstructure; not an input of the construction but its result. The $P4$ ontology does not strike out the point but *rearranges* it: from the primary objects into the derived ones. The present chapter carries out this rearrangement: it shows by which operation on processes the point is recovered and what it turns out to be under such recovery. This operation is quotienting by an equivalence relation, and we now pass to the relation itself.

### The Relation “To Define One Number”

*From the volume — [chapter 4.3, this section](<math/Volume/04 Process Real Numbers/03 Point as Equivalence Class of Processes.md#the-relation-to-define-one-number>).*

#### When Two Processes Define One Number

To build a point from processes, we need to know which processes to *identify*. Two processes define one number when their approximations draw together without limit over time—differ by less than any prescribed precision. Chapter 4.2 has already introduced this relation; here it becomes a working instrument, and it is worth stating it precisely. In the file `CauchyReal.v` it is the predicate
`cauchy_equiv`:

```coq
Definition cauchy_equiv (a b : CauchySeq) : Prop :=
  forall eps : Q, 0 < eps ->
    exists N : nat, forall n : nat,
      (N <= n)%nat -> Qabs (cs_seq a n - cs_seq b n) < eps.
```

Let us read it operationally. Demand any tightness $\varepsilon$ you like—there will be a cutoff $N$ from which on the approximations of the processes $a$ and $b$ differ by less than $\varepsilon$. The file introduces for this relation the sign $\mathbin{\sim\mkern-3mu\sim}$ (in the notation of the repository,
`a ~~ b`).

#### Not Pointwise Equality

Here we must at once forestall a confusion that is easy to make. `cauchy_equiv` does *not* require the processes to coincide at every step. It speaks only of the *limit* of the discrepancy: the difference $|a_n - b_n|$ must eventually fall below every $\varepsilon$, but *at any concrete step* it may be nonzero.

The difference is one of principle. Pointwise equality of processes—“$a_n =
b_n$ for every $n$”—is a completely different, much stricter relation. Two processes can define one point without coinciding at *any* finite step: it suffices that their discrepancy decrease to zero. It is precisely this that will make possible the analysis of the equality $0.999… = 1$ in § 3.7—there the two processes will coincide nowhere, yet the number they define will be one. The relation “to define one number” is `cauchy_equiv`, a relation about a common limit, not about pointwise identity.

#### Three Properties That Make the Relation Fit

For the relation to be fit for quotienting—for building the point as a class—it must be an *equivalence relation*: reflexive, symmetric, transitive. This is not a formal quibble but a substantive requirement. Reflexivity: every process defines the same number as itself—otherwise a process would not belong to its own class. Symmetry: if $a$ defines the same number as $b$, then $b$ defines the same number as $a$—otherwise “being one point” would not be mutual. Transitivity: if $a$ and $b$ define one number, and $b$ and $c$ define one number, then $a$ and $c$ define one number—otherwise the classes would not be stable, and representatives would “flow” between them.

`CauchyReal.v` proves all three. These are the lemmas `cauchy_equiv_refl`, `cauchy_equiv_sym`, and `cauchy_equiv_trans`. The proofs are standard $\varepsilon$-arguments: reflexivity is trivial (the difference is zero), symmetry relies on $|{-}x| = |x|$, and transitivity on the triangle inequality with $\varepsilon$ split in half. What is essential is not the arrangement of the proofs but their result: `cauchy_equiv` is a full-fledged, machine-checked equivalence relation on the type of representatives `CauchySeq`. This is the formal support of everything that follows: precisely because the three properties are proved, quotienting by `cauchy_equiv` will be a well-defined operation rather than an arbitrary grouping of processes.

#### Two Representations of One Process: `CauchySeq` and `RealProcess`

Before building a point from this relation, we must examine one circumstance that Chapter 4.2 outlined and that becomes essential here. Chapter 4.2 showed that the process is represented in the ToS repository by more than one construction: there is the bare `RealProcess`
${}={}$ `nat -> Q` from `ProcessCore.v`, and there is `CauchySeq` from `CauchyReal.v`, equipped with a proof. And on each of the two lines there is *its own* relation “to define one number”: on `CauchySeq`, the `cauchy_equiv` analyzed above; on the bare `RealProcess`, the predicate `process_equiv` from `ProcessCore.v`.

It is important to understand that `process_equiv` is *the same* relation in meaning. Its definition in `ProcessCore.v`:

```coq
Definition process_equiv (R1 R2 : RealProcess) : Prop :=
  forall eps : Q, 0 < eps ->
    exists N : nat, forall n : nat,
      (N <= n)%nat -> Qabs (R1 n - R2 n) < eps.
```

This is *the same* criterion of a common limit—the difference of the approximations falls below every $\varepsilon$—only written for bare processes. It should not be confused with pointwise equality: like `cauchy_equiv`, `process_equiv` says nothing about coincidence at individual steps. (A pointwise relation also exists in the repository—for example, the general `process_equiv` with a parameter in the file `ProcessGeneral.v`, which requires agreement at every step—but this is a *different*, stricter line, and the point is not built by
it.)

Since the relation “to define one number” exists on both lines, a question arises: are the two in agreement? If a representative `CauchySeq` is translated into the bare process `RealProcess`, will the relation be preserved? The Rocq formalization gives the answer explicitly—in the file `ProcessBridge.v`, whose header says directly that `CauchySeq` and `RealProcess` are *one and the same mathematical object*.[^8]
The file builds two translations:

```coq
Definition cauchyseq_to_process (cs : CauchySeq) : RealProcess :=
  fun n => cs_seq cs n.
Definition process_to_cauchyseq (R : RealProcess) (H : is_Cauchy R)
  : CauchySeq := mkCauchy R H.
```

The first forgets the proof and leaves the bare process; the second, receiving a process *together* with a proof that it is Cauchy, packs them into a `CauchySeq`. And the file proves that these translations *preserve the equivalence relation*—and in both directions:

```coq
Lemma cauchy_equiv_to_process_equiv : forall cs1 cs2 : CauchySeq,
  cauchy_equiv cs1 cs2 ->
  process_equiv (cauchyseq_to_process cs1) (cauchyseq_to_process cs2).
Lemma process_equiv_to_cauchy_equiv : forall cs1 cs2 : CauchySeq,
  process_equiv (cauchyseq_to_process cs1) (cauchyseq_to_process cs2) ->
  cauchy_equiv cs1 cs2.
```

The first lemma: equivalence on `CauchySeq` implies equivalence of the translated bare processes. The second: the converse. Together they mean that `cauchy_equiv` and `process_equiv` are *one relation seen on two representations*. The file also proves that the translations are mutually inverse: the lemmas `roundtrip_process_equiv` and `roundtrip_cauchyseq_equiv` establish that a translation there and back returns an object equivalent to the original.

For the present chapter this matters in the following way. When the chapter says below that “a point is an equivalence class of processes,” there is no ambiguity about *which* processes and by *which* relation. The line `CauchySeq` with `cauchy_equiv` and the line `RealProcess` with `process_equiv` are not merely similar—they are formally connected by a bridge proved in `ProcessBridge.v`. The point as a class is one and the same object on whichever of the two representations it is built. The chapter, as agreed, conducts the main line on `CauchySeq`; but this is now a choice of representation, not a choice between different objects.

### The Equivalence Class as a Point

*From the volume — [chapter 4.3, this section](<math/Volume/04 Process Real Numbers/03 Point as Equivalence Class of Processes.md#the-equivalence-class-as-a-point>).*

#### The Class of a Process

Now we can take the step toward which everything has been leading. A process is given—a representative `CauchySeq`. Consider *all* the processes equivalent to it by `cauchy_equiv`: all that define the same number. Let us call this collection the *class* of the given process.

The three proved properties of the relation (§ 3.3.3) guarantee that the classes are arranged correctly. Reflexivity: every process lies in its own class. From symmetry and transitivity a standard fact follows mathematically: two classes either coincide entirely or do not intersect at all—there is nothing in between. In the file `CauchyReal.v` this consequence is not singled out as a separate lemma—what is proved there is precisely `cauchy_equiv_refl`, `cauchy_equiv_sym`, `cauchy_equiv_trans`—but it follows directly from these three as a general property of every equivalence relation: such a relation *partitions* the type of representatives into disjoint classes, and every representative falls into exactly one. A class is a “bundle” of all the processes with a common limit, taken as a whole.

And here is the definition for the sake of which the chapter was written: *a real number is an equivalence class of processes*; *a point is such a class*. To be one point is to lie in one class; to lie in one class is to define one limit. The number $\sqrt{2}$ is not an atom of a ready line but a class: a bundle of all the processes of rational approximation converging to $\sqrt{2}$—decimal, continued-fraction, Newton—taken together as one object.

#### What “Class” Means: A Setoid, Not a Completed Collection

Caution is required here, and it follows directly from $P4$. The words “the class of all processes equivalent to a given one” may sound as if we have formed a new *completed collection*—gathered all the equivalent processes into one as a ready infinite object. But that would bring back the completed infinity that the whole construction precisely avoids. If a point were a completed set of processes, we would not have built a number without completed infinity—we would merely have transferred it from the line to the class.

Therefore “class” must be understood here differently—as a *setoid class*, not as a completed collection. To say “the process $a$ belongs to the class of the process $b$” means exactly one thing: *$a$ is equivalent to $b$ by* `cauchy_equiv`. A class is not a new object assembled from processes and laid on top of them; a class is a *mode of identification*: a way of looking at processes in which equivalent ones are not distinguished. A point is not a completed collection of representatives but the type of representatives taken *together with the relation* by which some of them count as one. In type theory such a pair—a type plus an equivalence relation on it—is called a setoid; and “class” in the present chapter is always a setoid class, a mode, not an object.

In other words, the word “class” has two possible readings here, and the chapter chooses one of them. As a *completed collection*—a ready infinite set of all the representatives—it is not admitted by $P4$. As an *abstraction defined by a relation*—a mode in which equivalent representatives are not distinguished—it is exactly what the notion of a point requires. The chapter everywhere takes the second reading and rejects the first.

#### What the Chapter Does Not Assert: The Quotient Type Has Not Been Built

With the same directness we must say what the Rocq formalization does *not* do. One could go beyond the setoid and build a *quotient type*—a genuinely new type whose terms are the classes themselves, so that equivalent representatives become literally *one* term. Many expositions of the real numbers do exactly this.

There is *no* such quotient type in the ToS repository. The file `CauchyReal.v` builds the type of representatives `CauchySeq` and the relation `cauchy_equiv`; it proves the reflexivity, symmetry, and transitivity of this relation—but it does *not* form a type whose terms would be classes. The chapter states this directly and does not pass off the desired as the accomplished.

It is essential, however, that for the content of the present chapter a quotient type as a separate Rocq object is *not* required—a setoid suffices, and this setoid is formalized. The file `RealPointSetoid.v` registers `cauchy_equiv` as an `Equivalence` (gathering `cauchy_equiv_refl`, `_sym`, `_trans` into one carrier of the setoid structure), names the point carrier `RealPoint := CauchySeq`, and proves that the operations are morphisms: `cauchy_add_Proper` and `cauchy_mul_Proper` respect the equivalence. This is enough to speak of classes correctly: the partition into classes is a direct consequence of the properties of equivalence, and the `Proper` morphisms carry arithmetic down to the classes. “The point as a class” in this chapter is work with this formalized setoid, and it rests entirely on what has been proved. Building a *quotient type* as a separate type, on the other hand, is not a missing link but a path that ToS consciously *declines*: a reified quotient would turn the mode of identification into a self-standing object (the very same $P4$ error as the completed collection, § 3.4.2) and would require axioms (the reals in Rocq have no canonical form; equality is undecidable). The setoid is not a temporary substitute for a quotient type but the axiom-free construction that the point needs.

### The Point as a Mode, Not an Object

*From the volume — [chapter 4.3, this section](<math/Volume/04 Process Real Numbers/03 Point as Equivalence Class of Processes.md#the-point-as-a-mode-not-an-object>).*

#### The Set as a Mode

What has happened to the point is not new for this volume—it is a move that has already occurred, applied to a new subject. Part I and Part II did the same with the *set*: the set in ToS is not a primary container-object but a *mode* of consideration—a way of taking distinguished elements from a certain angle, as gathered into one. A set is not a thing but a view of things. In E/R/R terms (the analysis of § 3.8.2) both the set and the point are *role*-modes, not elements.

The point now receives the same reading. It is not an atom-object lying at the foundation of the line but a *mode* of consideration of processes. To pass to the point is to look at processes in a certain way: to stop distinguishing those of them that define one limit. The point is not an object among objects but an *angle of view* on processes. The volume carries out this move consistently: both the set and the point are derived modes, not primary objects; what is primary is what is distinguished and what unfolds—acts of distinction and processes.

#### What Is Lost and What Is Preserved in the Passage to the Class

The passage from a process to its class is, in substance, an act of *abstraction*. The operator stops paying attention to some features of the process and keeps others in the field of view. It is worth saying precisely which ones.

What is *lost* is the individuality of the process. The decimal approximations of $\sqrt{2}$ and its continued-fraction approximations are different processes: they give different rational numbers at the same steps, converge at different rates, and are arranged by different rules. In the passage to the class, all this leaves the field of view. The class does not remember by which rule the process was generated; it does not remember how fast the discrepancy decreased; it does not remember the concrete approximations at concrete steps.

What is *preserved* is the equivalence invariant: what all the representatives of the class have in common *with respect to* `cauchy_equiv`. Not the concrete manner of motion, but the fact that these motions are connected by equivalence—that they define, in ordinary language, one and the same limit, that is, one and the same class. The class is that in the process which does not depend on the choice of the process among the equivalent ones. The point is the *invariant* of a bundle of processes: what they all share. (The word “limit” here is only the familiar name of this invariant; it is primary not as a ready point but precisely as that common element which the relation `cauchy_equiv` fixes.)

#### The Point Is No Poorer than the Process

It may seem that in such a passage the point is *poorer* than the process—after all, it has “forgotten” the rule, the rate, and the approximations. But this is not an impoverishment; it is a *specialization of the view*. A process carries a great deal of information; part of it concerns the limit, part the very manner of going toward it. When it is precisely the limit that we need—when we ask “*which* number is given,” not “*how* it is computed”—information about the manner becomes an obstacle, superfluous detail. The passage to the class removes the obstacle and leaves the answer to the question asked.

The point, then, is neither less nor more than the process—it is the process *taken from a certain angle*: from the angle at which only the number is visible and the manner is not. This is the meaning of the word “mode.” One and the same process material can be considered as a process—then the rule and the rate matter—or as a point—then only the limit matters. The point and the process are not two different sorts of objects but two modes of working with one material. The $P4$ ontology does not take the point away from the mathematician—it only shows that the point is a *derived* mode into which the operator passes consciously, not a primary given with which one is forced to begin.

### The Point Has Been Built

*From the volume — [chapter 4.3, this section](<math/Volume/04 Process Real Numbers/03 Point as Equivalence Class of Processes.md#the-point-has-been-built>).*

#### What Has Been Done

The chapter began with the step that Chapter 4.2 left unfinished: quotienting. The type of representatives `CauchySeq` and the relation `cauchy_equiv` had been built earlier; the present chapter carried out this passage at the *setoid level*, and this setoid is now formalized (`RealPointSetoid.v`: `Equivalence` + `Proper` morphisms): a real number has been read as a setoid class of representatives under the relation `cauchy_equiv`. A separate *quotient type* in Rocq was not built along the way—and not for lack of means but deliberately (§ 3.4.3): the chapter worked with a formalized setoid and a proved bridge, without reifying the classes into a new type-space of points.

The path was as follows. First, why the point cannot be primary: a ready line of point-atoms is a completed infinity, and $P4$ excludes it; processes are primary, and the point must be *built* from them (§ 3.2). Then the relation “to define one number,” `cauchy_equiv`, with proved reflexivity, symmetry, and transitivity—a relation not reducible to pointwise equality (§ 3.3); and the bridge proved in `ProcessBridge.v`, connecting the two representations of the process into one object (§ 3.3.1). Then the definition: a point is an equivalence class of processes, where *class* is understood as a setoid mode of identification, not a completed collection, and the quotient type is honestly not built as a separate Rocq type (§ 3.4). Then the point as a mode, not an object: a derived angle of view on processes, from which the limit is visible and the manner is not (§ 3.5). Then arithmetic on classes: addition, negation, and multiplication provably descend to classes (`cauchy_mul_Proper`), and order descends fully (`cauchy_le_compat`) (§ 3.6). Finally, the analysis of $0.999… = 1$: two processes, one class, one number, and the “paradox” an artifact of the point picture; the equality is proved by the theorem `nine_equiv_one` (§ 3.7).

#### E/R/R Analysis: The Point as a Class—a System

What has been built in this chapter also has an E/R/R arrangement (Part I), and its analysis crystallizes the main turn of the chapter. The headers of the supporting files give the labeling: `ProcessCore.v` declares the rule *every object is a finite process at each stage* ($P4$); and the relation `cauchy_equiv`/`process_equiv` and the bridge `ProcessBridge.v` give the rule of identification.[^9] We conduct the analysis in the ontological order Rules $\to$ Roles $\to$ Elements. A caveat on status: everything below is a substantive reading; the quotient type has not been built as a separate Rocq type (§ 3.4.3), and “system” here is not an object `System` $L$.

*Rules* (the law $L5$). The constitution is the same as in Chapter 4.2—the principle $P4$: a number is a process, not a completed point, and therefore “class” is read as a setoid mode, not as a completed collection (§ 3.4.2). The main rule of the chapter is the *equivalence relation* `cauchy_equiv` (“to define one limit,” not pointwise equality, § 3.3): it is this relation that identifies processes. Its reflexivity, symmetry, and transitivity make quotienting legitimate (the partition into disjoint classes is a mathematical consequence of these three lemmas). Adjoining it are the rules of compatibility: addition and negation descend to classes (`cauchy_add_compat`, `cauchy_neg_compat`); order does too (`cauchy_le_compat`, § 3.6.3); and the bridge `ProcessBridge.v` brings the two representations of the process into agreement.

*Roles—the significance of positions* (the law $L4$). Here is the very turn of the chapter, read as E/R/R. *The point is a role, not an element.* It is not an object among objects but a *mode* of consideration of processes: an equivalence class, an angle of view from which equivalent processes are not distinguished (§ 3.5). This completes the progression of role statuses of Chapter 4.2: candidate $\to$ representative $\to$ *number* (class); the number-point is the final role, realized by the rule of quotienting. By $L4$ the role is grounded: the class is a structural invariant of a bundle of equivalent processes, not an arbitrary union of them.

*Elements—the bearers* (the law $L1$ and the principle
$P4$). The elements are the representative *processes* (`CauchySeq`) and the rational approximations beneath them. What is essential: the point *is not* an element—processes are primary, and the point is derived from them (§ 3.2). By $L1$ each representative process is identical to itself; by $P4$ it is observed through finite prefixes, and the class is not gathered into a completed collection.

Let us gather the analysis into a table.

| Component | What it determines | E/R/R |
|---|---|---|
| representative processes (`CauchySeq`); approximations | bearers (the point is not an element) | Element |
| point ${}={}$ class ${}={}$ mode of identification | role (derived) | Role |
| $P4$: a number is a process, not a point | constitution | Rule |
| `cauchy_equiv` (refl/sym/trans) | rule of identification | Rule (concr.) |
| compatibility (`add_compat`); the bridge of representations | agreement | Rule (concr.) |
| laws $L1$–$L5$ | universal layer | Rule (univ.) |

*Well-formedness.* The labeling is unambiguous: processes are elements, the point-class is a role, equivalence is a rule. And here the analysis turns into a *diagnosis*: the “paradox”
$0.999… = 1$ (§ 3.7) was a *confusion of categories*—the point-*role* (a class) was taken for an *element*-object, and people asked “is this one point or two?” In the correct labeling the question falls away: two process-elements, one role-class. This is the very diagnosis of paradoxes as a confusion of E/R/R categories that was introduced in Part I.

 The analysis continues the E/R/R foundation of Part IV (Chapter 4.2). If there the process number was read as a progression of roles, here the concluding role—*the point as a class-mode*—receives an explicit meaning: it is not a primary element but a derived role, given by the rule `cauchy_equiv` over the process-elements. Just as the *set* in Parts I–II turned out to be a mode, not a thing, the *point* here turns out to be a mode, not an atom. Chapter 4.4 will ask *how many* such role-classes there are—and the count there will go by classes.

#### The Point Restored to Its Proper Place

The result can be formulated in one sentence. The point has not been abolished or declared meaningless—it has been *restored*, but in its proper place: not as a primary atom with which the construction is forced to begin, but as a derived mode into which the operator passes consciously, quotienting processes by the relation “to define one limit.” What Chapter 4.1 outlined in § 1.8 (“the point is recovered later as a mode”), and Chapter 4.2 prepared with the equivalence relation, the present chapter has brought to completion.

It is worth specifying at once in what exact sense the point has been “built”—the heading of this section is strong, and it needs to be read precisely. The point has been built in the *mathematical-ontological* sense: as a setoid class of equivalent representatives, as a mode of identification of processes by `cauchy_equiv`. What has been built in the Rocq kernel is not a new type-space of points but a *setoid*: an equivalence relation registered as an `Equivalence`, with `Proper` morphisms for the operations (`RealPointSetoid.v`)—that on which the reading of the point as a class rests. The chapter has kept the difference between two things all along: the point as a setoid class—built and formalized; the reified quotient type as a separate Rocq type—deliberately not built (§ 3.4.3, by
$P4$).

The $P4$ ontology, as we see, does not impoverish mathematics. The familiar objects—set, point, number—remain; only their *order* and *status* change. Acts of distinction and processes are primary; the set and the point are derived modes. A real number is a class of processes; and this picture not only loses nothing necessary but also clarifies what remained obscure in the point picture—as the analysis of $0.999… = 1$ showed.

#### The Bridge to Chapter 4.4

If a point is a class of processes, the question of *quantity* immediately arises. How many points are there—that is, how many classes? The processes of rational approximation are immeasurably many; how many classes does `cauchy_equiv` partition them into? Is their set countable, like that of the rational numbers, or uncountable?

This is the subject of Chapter 4.4. It will prove uncountability—a process reading of Cantor’s classical theorem. And here it is important to point out in advance two points of precision that follow directly from the present chapter.

The first concerns *what exactly* the next chapter will prove. Chapter 4.4 will not work with an already built quotient type of points: there is no such type in the repository, as established in § 3.4.3. The file `ProcessUncountable.v`, on which it relies, proves not a theorem about a quotient type but a statement equivalent to uncountability for the setoid approach: for every enumeration of processes there is a Cauchy process (lying, in the file’s formulation, in the interval $[0,1]$) that is *not equivalent* to any element of the enumeration. In other words, no enumeration of representatives covers all the equivalence classes—there is always a class not represented in the enumeration. This is process uncountability: the count goes by classes, and the count does not suffice for all the classes.

The second concerns the sense in which the diagonal process “differs” from the enumerated ones. It differs *by process equivalence*: it is built so as not to fall into one class with the enumerated processes—that is, not to be equivalent to them by `process_equiv`. This must be distinguished from pointwise non-coincidence. Pointwise non-coincidence is *not enough* here: two processes can differ at every finite step and still define one class (like the decimal process and one in § 3.7); and conversely, they can coincide at infinitely many steps without being equivalent. These are simply different properties. The diagonal argument of Chapter 4.4 needs precisely *non-equivalence* by `process_equiv`, not falling into a common class—and the count there will be conducted by classes, as the present chapter has prepared it.

*The result of the chapter is in three parts. First: what a point is. A real number is an equivalence class of processes of rational approximation under the relation “to define one limit”; a point is such a class. A point is not a primary atom of the line but a derived mode: a process taken from the angle from which the limit is visible and the manner of going toward it is not. “Class” is understood as a setoid mode of identification of representatives, not as a completed collection.*

*Second: what has been proved formally. The relation by which the class is built is `cauchy_equiv` from `CauchyReal.v` on the representatives `CauchySeq`; on the bare processes `RealProcess` it corresponds to `process_equiv` from `ProcessCore.v`—the same relation of a common limit on another representation, and the bridge between them is proved in `ProcessBridge.v`. The relation is provably reflexive, symmetric, and transitive (and registered as an `Equivalence` in `RealPointSetoid.v`). Addition, negation, and multiplication of classes are provably well defined (`cauchy_add_compat`, `cauchy_neg_compat`, `cauchy_mul_Proper`); order also descends to classes fully (`cauchy_le_compat`).*

*Third: what has been built and what, deliberately, has not. The passage to classes has been carried out at the formalized setoid level (`RealPointSetoid.v`: `Equivalence` + `Proper` morphisms); a reified quotient type as a separate Rocq type is not built—by $P4$, not for lack of means (§ 3.4.3). Addition, negation, multiplication, and—fully—order have been carried down to the classes (`cauchy_le_compat`); division is partial, as befits a constructive field. The equality $0.999… = 1$ is proved by the theorem `nine_equiv_one` (`process/ProcessNinePoint.v`, without axioms): the decimal and the constant processes are different representatives of one class, and the “paradox” was an artifact of the point picture. How many such classes there are in all—countably or uncountably many—is analyzed by Chapter 4.4.*

**Formalization of the subtopic:** [[math/db/src/CauchyReal.v.md|CauchyReal.v]] · [[math/db/src/foundation/ContinuumLimitIsReal.v.md|ContinuumLimitIsReal.v]] · [[math/db/src/process/ProcessBridge.v.md|ProcessBridge.v]] · [[math/db/src/process/ProcessCore.v.md|ProcessCore.v]] · [[math/db/src/process/ProcessNinePoint.v.md|ProcessNinePoint.v]] · [[math/db/src/process/ProcessUncountable.v.md|ProcessUncountable.v]] · [[math/db/src/ProcessGeneral.v.md|ProcessGeneral.v]] · [[math/db/src/RealPointComplete.v.md|RealPointComplete.v]] · [[math/db/src/RealPointMetric.v.md|RealPointMetric.v]] · [[math/db/src/RealPointSetoid.v.md|RealPointSetoid.v]] · [[math/db/src/RealPointTopology.v.md|RealPointTopology.v]] · [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]]

## 0.999… and 1: two processes of one class

### Process and Atom: On the Notation $0.999…$

*From the volume — [chapter 2.1, this section](<math/Volume/02 Natural Numbers/01 Primacy of One.md#process-and-atom-on-the-notation-0999>).*

#### What the Chapter Needs This Case For

The chapter concludes with the analysis of one concrete case: the notation $0.999…$ and the familiar statement $0.999… = 1$. The case has been chosen not for the sake of polemic with standard mathematics but because it *tests* everything the chapter has established: the primacy of one, its atomicity at the level of the act, operational divisibility, the relativity of levels of consideration. If these propositions are correct, they must give a clear answer to a contested case, and they do.

Let us state the genre at once. What is proved below is not that standard mathematics is *mistaken*: in its own mode, where the notation $0.999…$ by definition means a real number, the equality $0.999… = 1$ is correct. What is proved is something else and more precise: that behind the familiar equals sign, *when the mode is not indicated*, an unspoken change of type is hidden, from a process of approximations to its limit, and that ToS, by making this change explicit, obtains a different, more finely distinguished picture. The case $0.999…$ interests ToS as an example of what *happens* when the ontological nature of a notation remains unspoken.

#### What the Notation $0.999…$ Is

Before asking what $0.999…$ *equals*, we must ask what this notation *is*. The question is usually skipped, and wrongly so, because everything turns on it.

$0.999…$ is a *notation*: a string of symbols in the positional decimal system, in which the digit $9$ stands after the decimal comma, repeated without end. What does this string mean, taken literally? It means an instruction: take $0.9$; then $0.99$; then $0.999$; and continue. The literal content of the notation $0.999…$ is a *scheme for generating approximations*, the sequence
$$
0.9,\quad 0.99,\quad 0.999,\quad 0.9999,\quad …
$$
in which each next term is obtained from the previous one by one more act of refinement, “closer than before.”

In the language of ToS such a scheme is a *process*: an unfolding sequence of acts of distinction, each step of which is a new distinction. This is a legitimate object of ToS, and it is consistent with the principle $P4$: the process can be *continued* without end, but nowhere does a completed infinity arise; there is an infinite possibility of taking one more step, not an attained infinite object. The ellipsis in the notation $0.999…$ means exactly this: “continue,” not “here is a completed infinite result.”

*The notation $0.999…$, taken literally, means a process: a scheme for generating the approximations $0.9,\ 0.99,\ 0.999,\ …$ The ellipsis is a sign of continuability, not a sign of completed infinity. By itself this notation introduces no object other than the process.*

#### Where the “Number” Appears in the Notation

If $0.999…$ means a process, where does the familiar statement come from that $0.999…$ *is a number*, and the number $1$ at that?

It comes from an *additional act*. Standard analysis does not leave $0.999…$ a process: it *reassigns* this notation, declaring that $0.999…$ denotes the *limit* of the scheme of approximations rather than the scheme itself, that is, a single object to which the approximations converge. And then it proves that this limit equals $1$.

It is essential to see what has happened here. The string $0.999…$ itself “contained” no limit: the limit is *put into* it by a definition. The transition from “$0.999…$ is a scheme of approximations” to “$0.999…$ is the limit of the scheme” is not read off from the notation; it is *performed* as an act. And this act, as a rule, goes unspoken: in the familiar exposition, $0.999… = 1$ is presented as a discovered identity, not as the result of a decision to treat the notation in a certain way.

That this is precisely an act, not something self-evident, can be seen from the fact that in standard mathematics the real number *itself* is constructed in different ways, and in all the constructions $0.999…$ as a sequence and $1$ as a number are *different* objects:

- in the construction through fundamental (Cauchy) sequences, a real number is an equivalence class of convergent sequences of rationals; $0.999…$ is one of the sequences, $1$ is a class;
- in the construction through (Dedekind) cuts, a real number is a cut in the set of rationals; $0.999…$ is a scheme generating approximations, $1$ is a cut;
- in the axiomatic specification, a real number is an element of a complete ordered field; $0.999…$ is a notation, $1$ is an element.

In all three cases, to put the sign $=$ between $0.999…$ and $1$, we must *first* translate the left side into the same kind of object as the right: take an equivalence class, or a cut, or an element of a field. This translation is the unspoken act. Before it, $0.999…$ and $1$ are objects of different natures; after it, they are declared to be one.

#### Where the Notation Hides a Change of Type

Now it is clear in what exactly ToS parts ways with the naive reading of $0.999… = 1$, and in what it does *not* part ways with standard analysis.

First, about where there is *no* divergence. In standard mathematics the notation $0.999…$ *by definition* denotes a real number: the limit of the corresponding sequence or its equivalence class. Under such a reading, given in advance, both sides of the equality $0.999… = 1$ lie in *one* type, $ℝ$, and the equality is correct. The law $L1$, $A = A$ (Chapter I.3), which requires that one and the same thing in one and the same type stand on both sides of the equals sign, is *not* violated here: the interpretation of the notation is given, and both objects are real numbers. ToS does not declare the standard equality false in its own mode.

The divergence of ToS is with the *naive* reading, in which the mode is not indicated. If we take $0.999…$ as a *process* generating rational approximations (§ 1.8.2), and $1$ as the unit atom, the number of the first act (§ 1.7), then these are objects of *different modes*: on the left a process, on the right an atom. An unconditional equality cannot be placed between them without a preliminary passage to a common mode, for example, to the equivalence class of processes or to the limit. The danger here lies in the *unspoken confusion* of two levels, the level of the process (raw process) and the level of value or class (quotient/value level), not in any falsity of the standard equality. The notation $0.999… = 1$, taken without an indication of the mode, hides a change of type: the passage from a process of approximations to its limit or equivalence class.

*Without an indication of the mode, the notation $0.999… = 1$ hides a change of type: from a process of approximations to its equivalence class or limit. The danger here lies in the unspoken confusion of the process level and the quotient/value level, not in any falsity of the standard equality, which is correct in the mode of real numbers. The error, if it arises, is an error of the naive reading, not of standard mathematics, where the interpretation of the notation is given.*

#### The Mode of Classes: Where the Equality Is Legitimate

What has been said does not mean that the statement $0.999… = 1$ is false always and in every sense. It means that this statement has a *condition of meaningfulness*, and this condition is a spoken act.

Chapter I.7 established that sets and equivalence classes in ToS are a *mode of consideration*, not primary entities: a way of taking objects while abstracting from some of their distinctions. The passage to equivalence classes is a legitimate operation; it need only be *performed explicitly*, as a conscious act, rather than slip through by default.

In the spoken mode of classes, the statement $0.999… = 1$ is *correct*: if both objects are taken *as equivalence classes* (the process referred to its class, one to its own), then these classes do coincide, and the equality of classes is true. There is no violation of $L1$ here, because on the left and on the right stands an object of one type: a class. The error arises from a *tacit* passage, not from the passage to classes as such: when a result that is true *in the mode of classes* is passed off as an unconditional identity, true *outside any mode*.

ToS thus does not cancel $0.999… = 1$ and does not declare analysis mistaken. ToS *separates* two statements that the naive notation without an indication of the mode merges into one: “$0.999…$ and $1$ are one and the same equivalence class of processes” (true, in the spoken mode of classes; and this is exactly what standard analysis asserts, where the notation by definition means a class or a limit) and “$0.999…$-as-process and $1$-as-atom are one and the same object of one mode” (false: the process and the atom belong to different modes, and the equality between them has been set without a passage to a common mode). The familiar $0.999… = 1$ is dangerous not because it is false (in its own mode it is true) but because by itself it does not indicate its mode, and thereby prompts us to read what is true-in-the-mode-of-classes as an unconditional identity of objects of different modes.

#### Why This Case Matters for ToS

The analysis of the notation $0.999…$ has found a place in the chapter not because of this equality itself but because it shows at work, for the first time, a distinction on which a considerable part of the volume will stand: the distinction between *process* and *atom*.

The case $0.999…$ is a particular and vivid one. But the same distinction will rise to its full size in Part IV. There the real number will be introduced as a *process*, `RealProcess`, an unfolding scheme of rational approximations, not as a point and not as a ready object. The repository already contains the core of this apparatus: the file `src/process/ProcessCore.v` defines `RealProcess` $:= \texttt{nat} \to ℚ$ (a process over $ℚ$ indexed by stages), `const_process` $q$ (the constant process yielding $q$ at every stage), and the relation `process_equiv` (denoted `~~`), which relates two processes *converging to one limit*; `process_equiv` has been proved to be an equivalence relation (reflexive, symmetric, transitive). It is essential that `process_equiv` is *not* pointwise equality: two processes can be `process_equiv` while differing at every single stage.

In this language the position of ToS on $0.999…$ is formulated precisely, and this is a convenient bridge to the future formalization. The notation $0.999…$ corresponds to the process $n \mapsto 1 - 1/10^{ n+1}$; one corresponds to the constant process `const_process` $1$. These two processes are *not* pointwise equal (at every stage the first is strictly less than the second), but they are `process_equiv`: they converge to one limit. The distinction of the three modes from § 1.8 maps onto this directly: as *raw processes*, $0.999…$ and $1$ are different (the difference is pointwise); as *classes under `process_equiv`* they coincide; in the standard notation of the real numbers the equality is legitimate, because the notation already means a class or a limit. A formal check of this picture, through theorems of the form “the process of nines is not pointwise equal to `const_process` $1$” and “the process of nines is `process_equiv` to `const_process` $1$,” belongs to Part IV; `ProcessCore.v` provides a ready language for it, but these theorems about the nines themselves are not yet in the repository. What looks like a particular subtlety in the example of $0.999…$ will turn out in Part IV to be the *general arrangement* of the real number: a real is a process, and convergence is its behavior, not a pointwise equality of the process to a point.

Here, too, it can be seen why a question that sounds acute in the standard frame is in many respects *lifted* in ToS. The acuteness of $0.999… = 1$ arises because the real numbers are taken as a ready set $\mathbb{R}$, in which a process and its limit *must* be one element, or else the set is “incomplete.” ToS does not build $\mathbb{R}$ as a ready set (the reasons are $P4$ and the derived character of sets; unfolded in Part IV). Without a ready $\mathbb{R}$ there is no compulsion to identify the process with the atom. There is a process with its behavior, and there is an atom; they are different; *and this creates no incompleteness*, because ToS does not require the completeness of a ready set. The contested case ceases to be contested as soon as the assumption that gave rise to it is removed.

*The case $0.999…$ matters to ToS as the first appearance of the distinction between process and atom, the distinction on which Part IV will build the real number as a process. In the frame of a ready set $\mathbb{R}$, the identification of a process with its limit is forced by the requirement of completeness; ToS does not introduce this set as a ready object, and the forcing requirement does not arise. The process and the atom remain different, and $L1$ remains in force.*

#### E/R/R Analysis: One-as-First as a System

Before summing up, let us gather what has been covered into an E/R/R analysis (Part I): it secures *why* one is primary and sets the tone for the whole of Part II. The header of the supporting file labels this directly: *elements: counting from distinctions; roles: one is the first distinction, zero is absence; rules: the first is one, zero from absence, the next from distinction*.[^10] We conduct the analysis in the ontological order Rules $\to$ Roles $\to$ Elements. A caveat on status: the “system” here is a substantive interpretation; `one_from_distinction` machine-checks the *chosen registration* (to each distinction, the imprint $1$) and does not *prove* primacy, and the ontological order “$1$ before $0$” rests on `distinction_order` (§ 1.2, § 1.4).

*Rules* (the laws $L1$–$L5$).
The constitution is the rule of registration: the first act of distinction is marked by one (`one_is_first`), every next distinction gives the next number (`succ_from_distinction`); zero comes from the absence of distinction (`zero_from_absence`), not from counting. To these is added the rule of asymmetry: one precedes zero (`distinction_order`, § 1.2.3), not the other way round. And the rule of compatibility: the inversion of primacy is a *reinterpretation* of the type `nat` (two orders, the ontological and the syntactic), not its redefinition (§ 1.4).

*Roles—the significance of positions* (the law $L4$).
One is the role of the *first*: the imprint of the first performed act, the first positive count. Zero is the role of the *boundary*: the mark of the absence of distinctions in a given list or at a given stage, which does not enter the count of acts (§ 1.3). These are two *roles*, not two objects: one is the act itself (§ 1.2.2), not a “set of one”; zero is a boundary mark, not emptiness-as-an-entity. By $L4$ zero is derived: its presence requires an *explanation of absence*, and therefore it is logically later.

*Elements—the bearers* (the law $L1$ and the principle
$P4$). The elements are the acts of distinction themselves, which counting counts over (`ToS_nat` is counting based on distinctions). By $L1$ every act is identical with itself. By $P4$ counting is always a finite list of performed acts: the recording of presence, not the accumulation of a magnitude from emptiness (§ 1.6).

Let us gather the analysis into a table.

| Component | What it determines | E/R/R |
|---|---|---|
| first act $=1$; the next from distinction | the constitution of counting | Rule |
| the asymmetry “$1$ before $0$”; zero from absence | order and boundary | Rule |
| inversion as a reinterpretation of `nat` | two orders (§ 1.4) | Rule |
| one: the first count (imprint of the act) | the role of the first | Role |
| zero: the mark of absence (not a count) | the role of the boundary | Role |
| acts of distinction (`ToS_nat`) | bearers (finite, $P4$) | Element |
| the laws $L1$–$L5$ | the universal layer | Rule (univ.) |

*Well-formedness.* The labeling is unambiguous: the acts are elements, one and zero are roles, registration and asymmetry are rules. $P1$ is observed: counting is a counting of *acts* (elements); number does not count itself. And here the analysis turns into a *diagnosis*, and one that is foundational for the whole of Part II. The standard position “zero is primary” takes zero as a primary *object*, the empty set from which number is built (§ 1.1). This is a confusion of categories: zero is a *role* (boundary, absence), not a grounding object, and one is a *role* (the first count), not a “set of one” (§ 1.2.2). Number is born of the act, of the *presence* of distinction, not of emptiness; to read it as an object built out of nothing is to take a role for an element. ToS will undo the same shift further on as well: for the set, the point, infinity (Part I; Parts III–IV).

What the analysis yields. It lays the *foundation* of the whole of Part II: number is a *role*, the count of performed acts, and one is the first such role. The four paths that the following chapters will take (list, levels, bits, positions) are four bearers of this one role structure; and all four begin with one, for one is the imprint of the first act, prior to any list, level, bit, or position. Having established *by what* one is primary, the chapter hands on to the next chapter the question of *how* the whole natural number series unfolds from it.

#### Summary of the Chapter

The chapter has established the primacy of one and drawn out the consequences of this primacy.

One is primary as the number of the first act of distinction, as the numerical imprint of a performed act. It is available before developed counting: as that which the series later formalizes as the first positive count, not as an already built element of the number series in the full arithmetical sense (§ 1.2). Zero is derived: it is the boundary mark of the series of performed distinctions, neither an object nor emptiness-as-an-entity, and it does not enter the count of performed acts (§ 1.3). The inversion of primacy is a reinterpretation of the type `nat`, not its redefinition: the syntactic order of constructors and the ontological order of justification are distinguished, and their divergence is the content of the inversion (§ 1.4). The independently built position of ToS echoes a stable motif of European and other traditions of thought about number, from the Pythagoreans to Spencer-Brown; this is a converging parallel, not a proof (§ 1.5). To count in ToS is to record the number of performed distinctions, not to accumulate a magnitude from emptiness (§ 1.6). What is divisible or indivisible is what the number fixes at a given level, not the number itself: one as the counting imprint of one act is not divided, whereas the symbol $1$ in the role of an element of $ℚ$, of the length of the interval $[0,1]$, or of the neutral element of multiplication takes part in operations of division; what is divided is the structure in which $1$ plays the role of a measure, not the primary one-as-count (§ 1.7). And where the ontological nature of a notation remains unspoken, as in $0.999… = 1$, the naive reading confuses the process of approximations with its limit; ToS removes this confusion by making explicit the change of mode that the familiar notation hides (§ 1.8).

It has been established by what one is primary. It has not yet been established how the *whole* natural number series arises from this primary one, from the repeatability of the first act. This is the subject of the next chapter. Chapter II.2 opens the first of the four paths by which ToS arrives at the natural numbers, the cardinal path: number as the length of a list of performed distinctions.

### The Famous “Paradox”

*From the volume — [chapter 4.3, this section](<math/Volume/04 Process Real Numbers/03 Point as Equivalence Class of Processes.md#the-famous-paradox>).*

The equality $0.999… = 1$ is one of the best-known stumbling blocks of school mathematics. Intuition resists: $0.999…$ “looks smaller” than one, “falls short” of it, as though an infinitesimal gap remained between them. And yet mathematics insists that this is *one and the same number*.

The present chapter gives this equality a natural reading—and, more importantly, shows that the “paradox” arises *only* in the point picture, while in the process picture it does not arise. This is a good test of the whole construction: if the point as a class works, then the most disputed school example must become clear in it.

**Formalization of the subtopic:** [[math/db/src/foundation/AsymmetricDistinction.v.md|AsymmetricDistinction.v]] · [[math/db/src/foundation/CountingPresence.v.md|CountingPresence.v]] · [[math/db/src/foundation/CountingSideSynthesis.v.md|CountingSideSynthesis.v]] · [[math/db/src/foundation/NumberIsVolume.v.md|NumberIsVolume.v]] · [[math/db/src/foundation/PrimalityOfOne.v.md|PrimalityOfOne.v]] · [[math/db/src/process/ProcessCore.v.md|ProcessCore.v]] · [[math/db/src/process/ProcessEquivLimit.v.md|ProcessEquivLimit.v]] · [[math/db/src/process/ProcessNinePoint.v.md|ProcessNinePoint.v]]

## Uncountability of processes: trisection and the diagonal

### The Question of the Number of Points

*From the volume — [chapter 4.4, this section](<math/Volume/04 Process Real Numbers/04 Uncountability of Processes.md#the-question-of-the-number-of-points>).*

#### What Chapter 4.3 Left Behind

The previous chapter built the point. It built it as an equivalence
class of processes—the bundle of all processes of rational
approximations with a common limit, taken as one whole under the
relation `cauchy_equiv`—and not as a primary atom of a ready line:
there is no such atom in the $P4$-ontology. The real number turned out to
be a class; the point, a derived mode rather than an original
givenness.

As soon as this point appears, a question arises at once that it is
natural to ask about anything built: *how many* of them are there? How
many points—that is, how many classes? There are unsurveyably many
rational approximations; into how many classes does `cauchy_equiv`
divide them? The question is not an idle one: on the answer depends
whether the process line resembles the customary one or is arranged
differently.

#### The Classical Answer and Its Price

Classical mathematics answers this question with Cantor’s famous
theorem: the points of an interval are *uncountably many*. They cannot be
numbered by the natural numbers; no sequence $x_0, x_1, x_2, …$ will
exhaust the interval $[0,1]$. The proof is the diagonal argument: from
any presented list one builds a point that is absent from the list.

This answer is famous, but in its classical presentation it carries
exactly the assumption that the whole present volume declines. An
“uncountable set” is a completed infinity of a special, higher kind: a
collection that is *larger* than the infinite collection of natural
numbers, not merely an infinite collection. To say “the interval is
uncountable” in the classical sense is to accept that the interval *is*
a ready uncountable set of points. And $P4$ does not admit completed
infinite sets—still less “super-large” ones.

A natural concern arises: will $P4$-mathematics lose Cantor’s theorem?
If there is no completed uncountable set, then there would seem to be
nothing to speak of when one speaks of its uncountability. The present
chapter shows that the concern is groundless: Cantor’s theorem is not
lost—it is *reformulated*, and, reformulated, it turns out to be a
statement about processes rather than about a set.

#### The Plan of the Chapter

The plan of the chapter is as follows. First, what “uncountability”
*cannot* mean under $P4$, and what its correct, process formulation is
(§ 4.2). Then this formulation itself, through enumerations of
processes: what `Enumeration` is and why an enumeration must be
*regular* (§ 4.3, § 4.4). Then the arrangement of the diagonal
construction: why it divides an interval into *three* parts rather than
two (§ 4.5), and how this division yields a diagonal process with three
proved properties (§ 4.6). Then the transfer of the result into the
language of the process core (§ 4.7). Finally, the summary, an honest
account of the logical means on which the result rests, and the bridge
to Chapter 4.5 (§ 4.8).

The chapter, like the previous ones, is checked against the Rocq
formalization line by line. Its reasoning rests on two files. The
construction of the diagonal process and the uncountability theorem
itself are proved in the file `ShrinkingIntervals_ERR.v`; the process
reformulation of the result is in the file `ProcessUncountable.v`. The
chapter will keep these two files apart throughout: the first *builds*
and *proves*, the second *translates* what has been proved into the
language of the process core. And where the formalization states
a condition—the regularity of the enumeration—the chapter will state
it as well, without presenting the
result as stronger than it is proved.

### What “Uncountability” Cannot Mean under $P4$

*From the volume — [chapter 4.4, this section](<math/Volume/04 Process Real Numbers/04 Uncountability of Processes.md#what-uncountability-cannot-mean-under-p4>).*

#### The Classical Formulation and Its Subject

Cantor’s classical theorem asserts: the set of points of the interval
$[0,1]$ is uncountable—there is no bijection between it and the set of
natural numbers $ℕ$. This statement has a *subject*—two ready sets,
$[0,1]$ and $ℕ$—and it says that there is no one-to-one correspondence
between them. It is a statement about sets: it takes two completed
objects and compares them by “size.”

Under $P4$ this statement has no subject—at least not all of it. $P4$
no longer admits the set $ℕ$ as a completed collection; but one can
still work with $ℕ$ as a type whose range of values is generated by a
process (Chapter 4.1). The “set of all points of the interval” as a
ready completed collection, however, is exactly what, as Chapters
4.1–4.3 showed, the $P4$-ontology *does not have*. A completed $[0,1]$,
assembled from ready point-atoms, does not exist. Hence the classical
“the set $[0,1]$ is uncountable,” in its original form, lacks the
subject it speaks of: there is no set whose uncountability could be
asserted.

#### What Cannot and What Can Be Kept

Let us say plainly what *cannot* be kept of the classical theorem under
$P4$. The picture of two ready sets of different “size” cannot be kept.
The “uncountable set” as an object—a completed collection larger than
$ℕ$—cannot be kept. The very setting “let us compare the cardinalities
of two completed infinities” cannot be kept: there are no completed
infinities in $P4$, so there is nothing to compare.

But something—and something essential—*can* and *must* be kept. What is
kept is the *substantive core* of the diagonal argument: the indication
that every attempt to number the points *fails*. This indication can be
expressed without resorting to completed sets at all. Not “the set
$[0,1]$ is larger than the set $ℕ$,” but: *any process of enumerating
the points*—with the refinement of admissibility that will be
introduced below—*does not cover them all*. However one numbers, there
will always remain a point that has received no index. This statement
is about *processes of enumeration* and their *limitation*, not about
completed collections—and it does not contradict the $P4$-ontology.

#### Uncountability as a Statement about Processes

This is how $P4$ reformulates uncountability. Not “there exists an
uncountable set” but “there *does not exist* a process of enumeration
that would cover all the process points of the interval.” In E/R/R terms
(the analysis of § 4.8.2) this is the *rule* level: the impossibility
for an enumerator process to cover all the class-roles—not a judgment
about a completed set. The statement becomes *negative* and
*processual*: it speaks of an impossibility—of the fact that a process
of a certain kind (an enumerating one) cannot do a certain thing (cover
everything)—and it says this about processes, not about sets. The file
of the Rocq formalization devoted to this theorem formulates its
content in exactly these terms: under $P4$, “uncountability” means that
no enumeration process captures all Cauchy processes—this is a
statement about processes, not about a set.[^11]

#### Why Intervals, Not Digits

Before building the diagonal process, it is worth mentioning one choice
of means that the formalization makes from the very beginning. The
classical diagonal argument is most often presented through *decimal
digits*: from a list of numbers one builds a new number whose $n$-th
digit differs from the $n$-th digit of the $n$-th number of the list.
For process mathematics this is a poor carrier for the proof, and
Chapter 4.3 has already shown why. Extracting a digit is a
*discontinuous* operation: for a number on the boundary between two
decimal intervals, the digit “jumps.” And it is sensitive to double
representations: $0.999…$ and $1.000…$ are two digit
representations of one point, one class (§ 3.7 of Chapter 4.3), and an
argument that works with digits stumbles over such duality.

Therefore the formalization of $ToS$ builds the diagonal *without
digits*. The carrier is *nested intervals* and *rational estimates*: at
each step the diagonal process *narrows the interval* in which the
future limit lies, stepping away from the place where the next
enumerated process is, rather than “choosing a digit.” The interval
diagonal is continuous by construction and insensitive to double
representations—it works with approximations as rational numbers, not
with their positional notations. The following sections unfold
precisely this interval construction.

### Enumeration of Processes

*From the volume — [chapter 4.4, this section](<math/Volume/04 Process Real Numbers/04 Uncountability of Processes.md#enumeration-of-processes>).*

#### What an Enumeration Is

To state “no process of enumeration covers all the points,” one must
first define exactly what an *enumeration* is. Intuitively, it is an
attempt to number the points: a process that at step $n$ presents the
$n$-th point. In `ShrinkingIntervals_ERR.v` the definition looks like
this:

```coq
Definition Enumeration := nat -> RealProcess.
```

An enumeration is a function from indices to processes. This notation
is worth a close look, because it contains an essential feature.

#### A Process That Yields Processes

In the classical picture an enumeration is a list of *ready numbers*:
$x_0, x_1, x_2, …$, where each $x_n$ is a point-atom. In the process
picture this cannot be so: there are no ready point-atoms. Therefore
the $n$-th term of an enumeration is itself a *process*: a process of
rational approximations to a point, not a point.

Let us unfold the types. A bare process is a function from step numbers
to rational approximations: `RealProcess` ${}={}$ `nat -> Q`. And an
enumeration is a function from indices to processes:
`Enumeration` ${}={}$ `nat -> RealProcess`. Substituting
one into the other:

$$
\texttt{Enumeration} \;=\; \texttt{nat} \to (\texttt{nat} \to ℚ).
$$

An enumeration is a *process that yields processes*. It is an object
one level higher: where an ordinary process yields a rational number at
each step, an enumeration yields a whole process at each step. The
diagonal argument will work over a process that itself generates
processes, not over a table of ready real numbers as in the classical
exposition. Schematically:

$$
E 0 : \texttt{RealProcess}, \quad
E 1 : \texttt{RealProcess}, \quad
E 2 : \texttt{RealProcess}, \quad …
$$

each term $E n$ is a process of rational approximations to some point.

It should be noted at once that an enumeration may be *redundant*: two
different indices may yield equivalent processes—that is, two
representatives of one and the same point (of one class by
`process_equiv` from Chapter 4.3). This does not hinder the theorem—on
the contrary, it makes it stronger: the theorem asserts that however the
enumeration is arranged, *even with repetitions*, there will be a
point—a class—not represented by any of its terms. The enumeration is
free to spend indices on repetitions; the theorem says that even without
repetitions it would still miss at least one class.

#### Admissible Enumeration: Regularity

Not every function `nat -> RealProcess` will do as an enumeration of
the points of the interval. Two conditions are needed. First, each term
must be a *genuine* process of a point—convergent, that is, Cauchy;
otherwise it defines no point. Second, all terms must lie *in the
interval* $[0,1]$—it is the points of precisely this interval that we are
numbering.

`ShrinkingIntervals_ERR.v` introduces two admissibility predicates. The
first, the weaker one:

```coq
Definition valid_enumeration (E : Enumeration) : Prop :=
  forall n, is_Cauchy (E n) /\ (forall m, 0 <= E n m <= 1).
```

Each term is a Cauchy process and lies in $[0,1]$. The second predicate
is stronger, and it is the one the main theorem will need:

```coq
Definition valid_regular_enumeration (E : Enumeration) : Prop :=
  forall n, is_Regular_Cauchy (E n) /\ (forall m, 0 <= E n m <= 1).
```

Here each term is required to be not merely Cauchy but *regular*
Cauchy—`is_Regular_Cauchy`. What this means and why it is required is
the subject of the next section. The file proves that a regular
enumeration is also an ordinary one (the lemma
`valid_regular_implies_valid`): regularity is a strengthening of the
notion of admissibility, not a departure from it.

#### The Exact Formulation of Uncountability

Now uncountability can be stated exactly. It asserts: for every
*regular* enumeration of processes of points of the interval $[0,1]$
there exists a Cauchy process lying in $[0,1]$ that is not equivalent
to any term of the enumeration. However many points the enumeration
numbers, there will be a point—a process—that bypasses it.

It is worth fixing at once what this formulation does *not* say, so as
not to read it as stronger than it is. It speaks of *regular*
enumerations, not of arbitrary enumerations of Cauchy processes: a term
of the enumeration must have a known modulus of convergence (§ 4.4). And
it speaks of processes of the *unit interval*, not of “all processes” in
general: both the diagonal process and all terms of the enumeration lie
in $[0,1]$. This, however, does not weaken the result to something
insignificant—on the contrary. Uncountability is found already *within
a single interval*: the matter lies in the very process structure of an
arbitrarily small piece of the continuum, not in the “size of the whole
line.” One interval is enough for a regular enumeration to fail.

### Why the Enumeration Must Be Regular

*From the volume — [chapter 4.4, this section](<math/Volume/04 Process Real Numbers/04 Uncountability of Processes.md#why-the-enumeration-must-be-regular>).*

#### Convergence and the Rate of Convergence

The Cauchy property says that the process *converges*: for every
precision the approximations, in due course, draw closer together than
it. But it says nothing about *when* this “in due course” will come. The
witness of the Cauchy property is a function that, given a precision
$\varepsilon$, yields a cutoff $N$; and this witness is hidden inside an
existential quantifier. Knowing only that a process is Cauchy, we know
that a cutoff *exists*, but not *which* one.

Regularity corrects this situation. A *regular* Cauchy process is a
process with a rate of convergence *known in advance*. In
`ShrinkingIntervals_ERR.v` regularity is given by a quite concrete
estimate rather than abstractly (“the rate is somehow known”):

```coq
Definition is_Regular_Cauchy (R : RealProcess) : Prop :=
  forall m n : nat, (m > 0)%nat -> (n > 0)%nat ->
    Qabs (R m - R n) <= (1 # Pos.of_nat m) + (1 # Pos.of_nat n).
```

The discrepancy between the approximations at steps $m$ and $n$ is
bounded by the sum $\tfrac1m + \tfrac1n$. This is an *explicit,
written-out formula*, not the existence of a hidden modulus: by step $m$
the process has certainly come within $\tfrac1m$, or a little more, of
its limit. The rate of convergence ceases to be hidden—it is written
directly into the definition.

#### Bishop’s Idea

The requirement of regularity is a substantive principle coming from
Bishop’s constructive analysis, not a technical whim. Bishop observed:
to *work* with a process, it is not enough to know that it converges;
one must know *how fast*. Only then does the process become a genuinely
computational object—one can say in advance how far to go to obtain an
approximation of the required precision.

Under $P4$ this idea fits especially naturally. If the process is
primary and the point derived, then the process must be *controllable*:
the operator must be able not merely to launch it but also to know how
many steps remain to the needed precision. Regularity is exactly
controllability written out as a formula. A regular process is a process
one can *use*, not only one about which it is known that it converges.
The file proves that regularity does not lead out of the class of
convergent processes—a regular Cauchy process is also an ordinary
Cauchy process (the lemma `Regular_implies_Cauchy`); regularity only
adds to convergence the knowledge of its rate.

#### What the Diagonal Argument Needs Regularity For

Now one can see why regularity is needed precisely *here*. At each step
$n$ the diagonal process must “step away” from the $n$-th enumerated
process $E(n)$—move aside from the place where $E(n)$ is. But *where* is
$E(n)$? $E(n)$ is a process; at different steps it yields different
rational approximations. To step away from it meaningfully, the
diagonal construction must look at some *definite* approximation of
$E(n)$ and be sure that this approximation is already *close* to the
limit—that the further steps of $E(n)$ will not carry it far.

It is precisely for this certainty that regularity is needed. Were
$E(n)$ merely a Cauchy process, the construction would not know at
which step its approximation is already reliable: the cutoff exists but
is not presented. For a regular process, however, the rate is known by
a formula—and the construction can *compute* the step number (in the
code it is called `trisect_ref` $n$) at which the approximation of
$E(n)$ is guaranteed to have entered a narrow neighborhood of the limit.
Knowing this, it can step away safely: away from the place where $E(n)$
*will certainly remain*, not from a random approximation. Regularity is
what turns “step away from $E(n)$” from an indefinite intention into a
feasible operation.

Hence the reservation attached to the formulation of uncountability.
The theorem is proved for *regular* enumerations; for arbitrary
enumerations of Cauchy processes—without a guarantee of the rate—it is
not established in the repository. This can be read both as a narrowing
and as a refinement of the notion of an admissible enumeration: under
$P4$ an enumeration of points *ought* to give controllable, regular
access to each point—otherwise it is not quite an enumeration but
merely a collection of processes without control over them. On this
reading, regularity does not limit the theorem; it specifies what it
means to enumerate points honestly.

### Trisection, Not Bisection

*From the volume — [chapter 4.4, this section](<math/Volume/04 Process Real Numbers/04 Uncountability of Processes.md#trisection-not-bisection>).*

#### The Plan of the Diagonal through Intervals

The diagonal process is built as follows. Take the interval $[0,1]$. At
step $n$ look where the $n$-th enumerated process $E(n)$ is, and
*narrow* the current interval to a part of it that *steps away* from
$E(n)$. The intervals nest inside one another and contract; their
midpoints form a process—the diagonal one. Since at step $n$ the
interval has moved away from $E(n)$, the limit of the diagonal will turn
out to be separated from $E(n)$—the diagonal will not coincide with any
enumerated process.

The whole question is how exactly to “narrow while stepping away.” And
here the construction faces a fork on which it depends whether the
proof goes through or not.

#### The Edge Difficulty of Bisection

The simplest way is *bisection*: divide the interval in half. See in
which half—left or right—$E(n)$ is, and take the *other*.
`ShrinkingIntervals_ERR.v` implements this approach (the construction
`avoid_E`, `diagonal_intervals`), but itself marks it as *superseded* by
a better one—because of the edge difficulty.

The difficulty is this. The construction does not know the position of
$E(n)$ *exactly*—it knows it *approximately*, through one of the
rational approximations of the process $E(n)$. Around this
approximation there is an ineliminable uncertainty—let us call it a
*confidence interval*: the strip $[ \text{approximation}-\delta,\;
\text{approximation}+\delta ]$, inside which the limit of $E(n)$ certainly
lies, though exactly where is unknown. And here is the trouble: this
strip may *straddle the midpoint* of the interval being divided. Then
it is unclear in which half $E(n)$ is: part of the confidence interval
lies to the left of the midpoint, part to the right. Whichever half is
chosen as the “opposite” one, the *limit* of $E(n)$ may turn out to be
in it too—right at the boundary. Bisection stumbles on this edge case:
“the enemy is exactly at the midpoint,” and there is nowhere to step
away to.

#### The Solution: Division into Three

Trisection removes this difficulty geometrically. Instead of two halves,
the interval is divided into *three* equal thirds—each a third of the
original in width. The Rocq formalization introduces, for the choice of
a third, a type with three values and three corresponding operations:

```coq
Inductive TrisectChoice : Set := TC_Left | TC_Middle | TC_Right.
```

The idea is simple. The confidence interval around the approximation of
$E(n)$ has some width—say, $2\delta$. If this width is *shorter* than
one third, then the confidence interval, however it lies, cannot meet
all three thirds at once. Hence at least one third is *free*—the
confidence interval does not touch it, and $E(n)$ cannot get into it.
It is into this free third that the construction narrows the interval.
“The enemy exactly at the midpoint” is no longer a threat: even
straddling the boundary of two thirds, the confidence interval, being
shorter than a third, leaves the third third untouched. The choice of
the free third is performed by the function `smart_trisect_choice`; it
is arranged as a *deterministic branching* on rational inequalities, not
as a “choice” in any problematic sense—more on this in § 4.8.

#### Synchronization of Parameters

For the argument to go through, the key inequality must be
*guaranteed*: the width of the confidence interval is less than the
width of a third—for *all* steps at once, not for some single step.
This is where the regularity of § 4.4 is needed: it makes it possible to
link three quantities so that the inequality always holds. In the
current code the parameters are synchronized as follows:

$$
\texttt{ref}(n) = 48\cdot 3^{n}, \quad
\delta(n) = \frac{1}{24\cdot 3^{n}}, \quad
\text{width}(n) = \frac{1}{3^{n}}.
$$

Here $\texttt{ref}(n)$ is the number of the step at which the approximation of
$E(n)$ is taken (regularity guarantees that by this step $E(n)$ is
already close to its limit); $\delta(n)$ is the half-width of the
confidence interval; the width is the size of the interval after $n$
trisections, decreasing as $1/3^n$. With this synchronization we have

$$
2 \delta(n) \;<\; \frac{\text{width}(n)}{3}
\quad\text{for all } n,
$$

and this is a proved lemma (`trisect_delta_bound`): twice the
half-width of the confidence interval is always less than the width of
a third. No edge cases remain—the inequality holds for every $n$, and a
free third is *always* found.[^12]

The width of the nested intervals decreases geometrically, as
$1/3^n$—a threefold contraction at each step; from this follows the
Cauchy property of the diagonal process (§ 4.6.2). In the process
reformulation this rate is recorded as a separate quantity—
`diagonal_convergence_rate`, equal to $1/3$.

### The Diagonal Process

*From the volume — [chapter 4.4, this section](<math/Volume/04 Process Real Numbers/04 Uncountability of Processes.md#the-diagonal-process>).*

#### The Construction

Putting the trisection together, we obtain the diagonal process. We
start with the interval $[0,1]$. At each step $n$ we take the
approximation of $E(n)$ at step $\texttt{ref}(n)$, build around it a
confidence interval of half-width $\delta(n)$, find a free third, and
narrow the current interval to it. This yields a sequence of nested,
contracting intervals. The *diagonal process* is the process of their
midpoints: at step $n$ it yields the midpoint of the $n$-th interval. In
the Rocq formalization it is called `diagonal_trisect_v2`.

Three properties of the diagonal process are proved, and together they
give the uncountability theorem. Let us analyze them one by one.

#### The Diagonal Is a Cauchy Process

First: the diagonal process *converges*—it is a Cauchy process. This is
the lemma `diagonal_trisect_v2_is_Cauchy`. The proof rests on the
contraction of the intervals: the width of the $n$-th interval is
$1/3^n$, and the powers of three grow without bound (the Archimedean
lemma `Archimedean_pow3` from the same file). Hence for every precision
$\varepsilon$ there is a step after which the intervals are already
narrower than $\varepsilon$; and the midpoints, from this step on, all
lie in one narrow interval and therefore differ by less than
$\varepsilon$. The diagonal is a genuine process of a point, not a
divergent collection of rational numbers.

#### The Diagonal Lies in the Interval

Second: the diagonal process does not leave $[0,1]$. This is the lemma
`diagonal_trisect_v2_in_unit`: at every step the value of the diagonal
is contained between $0$ and $1$. The proof is simple in essence: the
initial interval is $[0,1]$, and each third lies inside the interval
being divided—trisection does not lead outside. The midpoint of any of
the nested intervals therefore remains in $[0,1]$. This property is
needed for the diagonal to be a *legitimate rival* of the enumerated
processes: they lie in $[0,1]$ by the admissibility condition, and so
does the diagonal—otherwise the comparison would not be quite fair.

#### The Diagonal Differs from Every Enumerated Process

The third property is the core of the proof: the diagonal process is
*not equivalent to any* enumerated process. This is the lemma
`diagonal_trisect_v2_differs_from_E_n`. Here we must recall what “not
equivalent” means. In `ShrinkingIntervals_ERR.v` it is the predicate
`not_equiv`:

```coq
Definition not_equiv (R1 R2 : RealProcess) : Prop :=
  exists eps, eps > 0 /\ forall N, exists m,
    (m > N)%nat /\ Qabs (R1 m - R2 m) >= eps.
```

This is a *positive* statement about a persistent gap, not merely the
negation of the convergence of the difference to zero: there exists
$\varepsilon > 0$ such that after any cutoff $N$ there is a step
$m > N$ at which the discrepancy between the processes is at least
$\varepsilon$. The gap need not stand at *every* late step—the
definition does not require this; it requires that the discrepancy
*reach* $\varepsilon$ *again and again*, arbitrarily far along the
course of the process. Two processes related by `not_equiv` are
separated *in substance*, not “in the limit”: the discrepancy between
them does not fade—it recurs without bound.

Why the diagonal is separated in this way from every $E(n)$. At step
$n+1$ the construction narrowed the interval to a third *free* of the
confidence interval of $E(n)$. The diagonal, from this step on, lies
*inside* the chosen third; while $E(n)$—by the construction of the free
third—is separated from this third, on the other side of the gap. The
gap has a computable positive width (it is obtained from the same
synchronization $2\delta < \text{width}/3$). This gap serves as the
threshold $\varepsilon$ in `not_equiv`: the discrepancy between the
diagonal and $E(n)$ reaches it again and again, arbitrarily far along
the steps. The diagonal differs from $E(n)$ neither by accident nor “in
the limit”—it is separated from it by a persistent gap, and this is
proved for *every* $n$.

#### The Main Theorem

Together the three properties make up the uncountability theorem. In
`ShrinkingIntervals_ERR.v` it is written as follows:

```coq
Theorem unit_interval_uncountable_trisect_v2 :
  forall E : Enumeration,
  valid_regular_enumeration E ->
  exists D : RealProcess,
    is_Cauchy D /\
    (forall m, 0 <= D m <= 1) /\
    (forall n, not_equiv D (E n)).
```

Let us read it word for word. For every enumeration $E$, if it is
*regularly admissible*, there exists a process $D$ such that: $D$ is
Cauchy; $D$ lies in $[0,1]$; and for every $n$ the process $D$ is not
equivalent to $E(n)$. The process $D$ is precisely the diagonal
`diagonal_trisect_v2`, and the three conjuncts are the three properties
analyzed.

One point of precision in the signature deserves mention. Of the
diagonal $D$ the theorem asserts that it is a *Cauchy* process
(`is_Cauchy`)—but it does *not* assert that it is *regular*. Regularity
is required of the *enumerated* processes—so that the construction can
know where they are (§ 4.4); the constructed diagonal itself is declared
only as a convergent process in $[0,1]$. The regularity of the diagonal
is not part of the signature of the main theorem, and the chapter does
not assert it: the formalization has proved exactly what is
written—`is_Cauchy`, lying in the interval, and non-equivalence to all
the terms.

### The Process Reformulation

*From the volume — [chapter 4.4, this section](<math/Volume/04 Process Real Numbers/04 Uncountability of Processes.md#the-process-reformulation>).*

#### What a Translation Is Needed For

The theorem of the previous section is proved in
`ShrinkingIntervals_ERR.v`—a file that took shape around nested
intervals and has its own working language. Meanwhile the main process
core of ToS—the file `ProcessCore.v`, analyzed in Chapters 4.2 and
4.3—speaks a slightly different language. For the uncountability
theorem to take its place in the common line of process mathematics, it
must be *translated* into the terms of `ProcessCore`. A separate file is
devoted to this—`ProcessUncountable.v`.

It is important to separate the roles of the two files at once, without
mixing them. `ShrinkingIntervals_ERR.v` is the file where the diagonal
is *built* and the theorem *proved*; all the heavy work—trisection,
synchronization, the gap—is there. `ProcessUncountable.v` is a
*translator* file: it does not build the diagonal anew and does not
prove uncountability from scratch; it *transfers* what has already been
proved into the language of the process core. Its own theorem rests
directly on `unit_interval_uncountable_trisect_v2`.

#### A Bridge between Two Notations of the Cauchy Property

The translation requires one technical bridge. The Cauchy property is
written slightly differently in the two files. In
`ShrinkingIntervals_ERR.v` the cutoff is taken with a strict
inequality—the approximations draw together for steps *strictly
greater* than $N$. In `ProcessCore.v` it is taken with a non-strict
one, for steps *not less* than $N$. The difference is small and purely a
matter of quantifiers—one and the same convergence condition in two
presentations—but formally these are two different predicates, and they
must be linked. `ProcessUncountable.v` links them by the lemma
`si_cauchy_compat`: the two notations of the Cauchy property are
equivalent. This is a bridge, like the bridge between `is_Cauchy` and
`is_cauchy` in Chapter 4.2: a proved equivalence of two formulations of
one content, not an identity of terms.

A similar bridge is needed for the “difference” of processes. In
`ShrinkingIntervals_ERR.v` difference is expressed by the predicate
`not_equiv` (a persistent gap $\varepsilon$); in `ProcessCore.v` there
is the equivalence relation `process_equiv` (Chapter 4.3).
`ProcessUncountable.v` proves the lemma
`not_equiv_implies_not_process_equiv`: if processes are related by
`not_equiv`, then they are *not* equivalent by `process_equiv`.

#### Uncountability in the Language of the Process Core

With these bridges the theorem carries over. In `ProcessUncountable.v`
its process version looks like this:

```coq
Theorem process_uncountable :
  forall E : Enumeration,
  valid_regular_enumeration E ->
  exists D : RealProcess,
    is_Cauchy D /\
    (forall m, 0 <= D m /\ D m <= 1) /\
    (forall n, ~ process_equiv D (E n)).
Proof.
  intros E Hvalid.
  destruct (unit_interval_uncountable_trisect_v2 E Hvalid)
    as [D [HD1 [HD2 HD3]]].
  ...
```

The same uncountability—but in the types of `ProcessCore`. And the
structure of the proof is visible at once: it *destructures* the result
of the main theorem (`destruct … unit_interval_uncountable_trisect_v2`)
and recasts its three conjuncts through the bridges. The translator file
is honest about its source: it does not claim to be an independent
proof; it translates.

#### One Point of Precision: $\neg$ process_equiv and not_equiv

A subtlety must be noted here, so as not to read the translated theorem
as stronger than the original. The original theorem in
`ShrinkingIntervals_ERR.v` gives `not_equiv`—a *positive* statement
about a persistent gap: a threshold $\varepsilon$ is presented that the
discrepancy reaches again and again, arbitrarily far along the steps.
The translated theorem in `ProcessUncountable.v` gives
$\neg \texttt{process\_equiv}$—the *negation* of equivalence.

The bridge leads *in one direction*: `not_equiv` implies
$\neg \texttt{process\_equiv}$, and this implication is proved. The converse
implication—that a persistent gap can be *extracted* from the negation
of equivalence—is not singled out as a separate lemma in the
repository. It is therefore most exact to put it this way: at the level
of the current formalization, `not_equiv` is the more *informative*
statement—it carries an explicit gap-witness; while
`ProcessUncountable.v` uses only a *consequence* of this fact, the
negation of `process_equiv`. This is a difference in the *level of
informativeness* of the two formulations in the present code, not a
claim that one statement is unconditionally, mathematically strictly
weaker than the other.

#### The Connection with Chapter 4.3: The Diagonal as a New Class

The translation into the language of `process_equiv` gives a direct
junction with Chapter 4.3. There the point was understood as a setoid
class of processes: for representatives of `CauchySeq`, by the relation
`cauchy_equiv`, and for bare `RealProcess`, by the relation
`process_equiv` agreeing with it (the bridge between the two relations
is proved in `ProcessBridge.v`, § 3.3.1). These are two different
relations on two representations, but linked by a bridge—one and the
same “defining one number.” Processes in one class are one point. The
translated theorem says that the diagonal does not stand in the
relation `process_equiv` to any enumerated process. In the language of
Chapter 4.3 this means: the diagonal *represents a new class*—a point
that is not in the enumeration. The enumeration has numbered some
classes; the diagonal presents a class that did not get into the
numbering.

Here, as in Chapter 4.3, one should be careful with the word “class.”
The quotient type of points—a type whose terms would be the classes
themselves—is not built in the repository (Chapter 4.3, § 3.4.3);
Chapter 4.4 does not claim it either. But the *relation* that separates
the classes from one another—`process_equiv`—is built and proved, and
it is this relation that works in the formal theorem: the diagonal is
separated from every $E(n)$ by this relation. Uncountability *pertains*
to classes—but it is expressed through a relation, not through a ready
quotient type: the theorem speaks of equivalence classes, not of bare
processes as separate entries, and formally expresses this by the
relation `process_equiv`.

And the diagonal is separated from $E(n)$ precisely *by the equivalence
relation*, not pointwise. Chapter 4.3 foretold this in § 3.8: the
difference needed for the diagonal argument is a non-coincidence *by*
`process_equiv`, a failure to fall into a common class—not a pointwise
non-coincidence (which, as we have seen, is both insufficient and not
required). The diagonal may at individual steps be arbitrarily close to
$E(n)$—what matters is that it does not fall into one class with it:
the discrepancy between the diagonal process and $E(n)$ cannot become
zero in the sense of process equivalence. The analysis of § 4.8.2 brings
together this echo of the role-classes of Chapter 4.3: the count is kept
by classes, and the diagonal presents a new class-role.

**Formalization of the subtopic:** [[math/db/src/CauchyProcessBridge.v.md|CauchyProcessBridge.v]] · [[math/db/src/CauchyReal.v.md|CauchyReal.v]] · [[math/db/src/process/ProcessBridge.v.md|ProcessBridge.v]] · [[math/db/src/process/ProcessCore.v.md|ProcessCore.v]] · [[math/db/src/process/ProcessUncountable.v.md|ProcessUncountable.v]] · [[math/db/src/ProcessContinuumHypothesis.v.md|ProcessContinuumHypothesis.v]] · [[math/db/src/RealPointSetoid.v.md|RealPointSetoid.v]] · [[math/db/src/ShrinkingIntervals_ERR.v.md|ShrinkingIntervals_ERR.v]] · [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]] · [[math/db/src/ToS_Axioms.v.md|ToS_Axioms.v]] · [[math/db/src/UnitIntervalUncountableGeneral.v.md|UnitIntervalUncountableGeneral.v]]

## The process continuum: binary processes

### From Quantity to Structure

*From the volume — [chapter 4.5, this section](<math/Volume/04 Process Real Numbers/05 Process Continuum.md#from-quantity-to-structure>).*

#### What Chapter 4.4 Left Behind

The previous chapter carried the process reading of Cantor’s theorem
through to the end. Uncountability turned out to be a statement about
processes, not a property of a completed set—there is no such set in
the $P4$-ontology: no regular enumeration of Cauchy processes covers all
the process classes of the unit interval. For every such enumeration a
diagonal process is built that did not enter the numbering.

And at the very end Chapter 4.4 left a question—open, deliberately not
prejudging the answer. The rational points are *countable*: a process of
enumeration exists for them. The process classes of the interval escape
every regular enumeration. There is some difference between the former
and the latter. But *what* is it? How exactly do the process classes
differ from the countable rational points—if one speaks in a language
other than that of completed cardinalities?

#### The Temptation of Cardinality and Why It Does Not Fit

Classical mathematics answers this question instantly and habitually:
the difference is in *cardinality*. The rationals are “countably many”;
the points of the interval are “uncountably many”; and the second is
strictly larger than the first. And once this is so, the next classical
question arises, the famous *continuum hypothesis*: is there a
cardinality *strictly between* the countable one and the cardinality of
the continuum? Is there a collection of points that is no longer
countable but still “smaller” than the whole interval?

Under $P4$ this line of reasoning is unavailable from the very first
step. “Cardinality” is a characteristic of a completed set: how many
elements it has, taken all at once, as a ready collection. And $P4$ does
not admit completed sets of points (Chapters 4.1–4.3). To ask “what is
the cardinality of the continuum” or “is there an intermediate
cardinality” is already to accept what has been rejected: that the
continuum *is* a ready set with a definite number of elements. Under
$P4$ the question of an intermediate cardinality does not receive a
false answer—it loses its subject altogether. In the E/R/R analysis
(§ 5.7.5) the continuum will turn out to be a structural *type*—a role,
not an object—rather than a cardinality.

#### The Transition to the Question of Structure

But losing the subject does not mean that there is nothing left to ask.
Under $P4$ the question is reformulated. Not “how many elements are in
the collection” but “how the collection is *arranged*.” Not a measure of
magnitude, but a *type of structure*. Instead of “what is the
cardinality”—“what kind of collection of processes is this: can it be
traversed by an enumeration, or does it branch so that a traversal is
impossible?”

This shift—from quantity to structure—is what the present chapter is
about. It will show that closed collections of processes have exactly
*two* structural types, and that there is no intermediate type between
them. This statement is the process theorem about the continuum; and,
as will be seen, it is a proved *dichotomy*, not a question about
cardinality.

#### The Plan of the Chapter

To state and justify this dichotomy, the chapter will need to change its
working model. Chapters 4.2–4.4 worked with Cauchy processes over
$ℚ$—a model close to the customary number line. The present chapter
passes to *binary* processes—the Cantor space $2^ℕ$. Why the change of
model is needed and what justifies it is the subject of § 5.2. Then
come the diagonal argument in the new model, which turns out to be
simpler than the former one (§ 5.3); the apparatus of trees and closed
collections (§ 5.4); perfect subtrees (§ 5.5); and, as the culmination,
the Cantor–Bendixson dichotomy itself (§ 5.6) and its reading in the
role of the process version of the continuum question (§ 5.7). The
concluding section sums up not only the chapter but the whole of
Part IV (§ 5.8).

The chapter, like the previous ones, is checked against the Rocq
formalization line by line. This time there are three supporting files,
and they form an ascending line. `ProcessTypes.v` introduces the types
of binary processes, trees, and collections. `ProcessDiagonal.v` builds
the diagonal argument on them. `ProcessContinuumHypothesis.v` proves
the central theorem—the structural dichotomy. And where the
formalization states conditions—the closedness of the collection, the
reliance on the laws of logic—the chapter will state them along with it.

### Another Model: Binary Processes

*From the volume — [chapter 4.5, this section](<math/Volume/04 Process Real Numbers/05 Process Continuum.md#another-model-binary-processes>).*

#### What the Change of Model Is For

Chapters 4.2–4.4 built the real number as a Cauchy process over $ℚ$: a
function from step numbers to rational approximations,
`RealProcess` ${}={}$ `nat -> Q`. This model is close to the customary
number line and is good when one needs to speak of *magnitudes*—of the
number to which a process converges, how fast, in what interval it
lies.

But the present chapter asks about the *structure* of collections, not
about magnitudes. And for a conversation about structure the Cauchy
model is inconvenient. To see the structure of a collection of
processes—its branching, its capacity or incapacity to be
traversed—one needs the apparatus of *trees*: branching schemes along
which a process lays its path. Over Cauchy processes such an apparatus
is built with difficulty: a rational approximation is not a “fork”; no
branching is visible in it.

Therefore the chapter passes to another model—simpler and directly
suited to a conversation about structure. To *binary* processes.

#### The Binary Process

A binary process is a process that at each step yields one of two
values—“yes” or “no,” $1$ or $0$, `true` or `false`—rather than a
rational approximation. In `ProcessTypes.v` the definition is as short
as can be:

```coq
Definition BinProcess := nat -> bool.
```

A function from step numbers to Boolean values. At step $0$ the process
says “yes” or “no,” at step $1$ again one of the two, and so on. A
binary process is an infinite sequence of binary choices.

The collection of all binary processes—all functions
`nat -> bool`—is called the *Cantor space* and is denoted $2^ℕ$. This is
a classical object, and it is on it that the present chapter will work.

As before with `RealProcess` (Chapter 4.2), a $P4$ reservation is needed
here. `nat -> bool` is a formal *type* of the Rocq language, not an
ontologically primary completed collection of all binary sequences. ToS
reads it as a type of *process rules*, not as a ready set taken all at
once: a binary process is a rule that answers every finite request—a
step number $n$—with the value `true` or `false`. “All binary processes”
is a manner of speaking about a type of rules, not about a completed
infinite collection; and when below the chapter asks whether this or
that collection of such processes is enumerable, it will be asking
precisely about rules and their traversal, not about ready sets.

#### The Binary Model Is Not the Interval

Here an important reservation must be made at once, so that no false
identification arises. The Cantor space $2^ℕ$ is *not* the interval
$[0,1]$ and not the model with which Chapters 4.2–4.4 worked. There is,
of course, a connection between them: an infinite sequence of zeros and
ones can be read as the binary expansion of a number from $[0,1]$, and
classically the Cantor space is closely intertwined with the continuum.
This connection is now formalized as well—in one direction: the file
`ProcessBinReal.v` builds the translation `bin_to_real`, which assigns
to every binary process a point of the interval (the partial sums
$\sum_k \mathrm{bit}_k/2^{k+1}$, lying in $[0,1]$). But there is no
*identity*, and this is visible right in the translation: the binary
expansion is ambiguous—$0.0111…$ and $0.1000…$ define one
point—and the proved lemma `bin_ones_equiv_one`
($0.111\ldots_2 = 1$ as an equality of points) serves as the model
case. Because of this ambiguity $2^ℕ$ and $[0,1]$ are arranged
differently; the translation is not one-to-one, and the Cantor space,
strictly speaking, is not the interval.

For the present chapter this is a convenience, not a hindrance. The
chapter is concerned with *structure*, and $2^ℕ$ is a cleaner
structural model than $[0,1]$: it has no rational approximations, no
edge complications with double representations *inside* the argument
(each step is simply `true` or `false`), and the branching is directly
visible. The binary model is a separate branch of the process
formalization of the continuum: a structural double of the Cauchy model
on which the theorem about structure is proved more cleanly, not a
replacement for it. Chapter 4.4 worked in the Cauchy model on the
interval; Chapter 4.5 works in the Cantor model—and this is a deliberate,
stated transition.

#### Equality of Binary Processes

When should two binary processes be considered *one*? Here one more
separation is needed—from the notion of equivalence of the previous
chapters.

In `ProcessTypes.v` the equality of binary processes is `bp_eq`:

```coq
Definition bp_eq (p q : BinProcess) : Prop := forall n, p n = q n.
```

Two binary processes are equal if they coincide *at every step*—in all
coordinates. This is *pointwise* equality.

And here it is important not to confuse things. In Chapters 4.3–4.4
processes were compared *not* pointwise. There the relation
`process_equiv` linked Cauchy processes with a *common limit*: two
processes could diverge at every step, yield different approximations,
and still be equivalent if they converged to one number. The point there
was a class under such a relation of “the same limit.”

In the binary model everything is different. `bp_eq` is precisely
pointwise coincidence, not “the same limit.” And what is considered here
is the binary processes themselves as sequences—not classes by the
limit. This is a deliberate choice of model: the previous chapters built
the point as a class; this chapter works with process-sequences
directly. A collection of binary processes—`BinCollection`—is simply a
collection of such sequences:

```coq
Definition BinCollection := BinProcess -> Prop.
```

And the *enumerability* of a collection is the existence of a process
that traverses it:

```coq
Definition is_enumerable (C : BinCollection) : Prop :=
  exists f : nat -> BinProcess,
    forall p, C p -> exists n, bp_eq (f n) p.
```

A collection $C$ is enumerable if there is a function $f$ from indices
to binary processes covering every member of $C$: for any $p \in C$
there is an index $n$ with `bp_eq` $(f n)\;p$. Enumerability is exactly
“the collection can be traversed by a countable list.” The whole chapter
will be built around this notion—enumerable or not.

### Uncountability Again—but Simpler

*From the volume — [chapter 4.5, this section](<math/Volume/04 Process Real Numbers/05 Process Continuum.md#uncountability-againbut-simpler>).*

#### The Diagonal for Binary Processes

The first thing worth doing in the new model is to make sure that
Cantor’s theorem still holds in it: binary processes are also
uncountably many; no enumeration covers them. This is needed both in
itself and as a run-up to the main result of the chapter. And here a
pleasant discovery is made: in the binary model the diagonal argument
turns out to be *much simpler* than the trisection construction of
Chapter 4.4.

The basis is two short operations from `ProcessDiagonal.v`. The first is
the *flip*, Boolean negation:

```coq
Definition flip (b : bool) : bool :=
  match b with true => false | false => true end.
```

`flip` changes `true` into `false` and back. The second is the *diagonal
process* itself:

```coq
Definition diagonal (f : nat -> BinProcess) : BinProcess :=
  fun n => flip (f n n).
```

From an enumeration $f$ a binary process is built that at step $n$
yields the *flipped* $n$-th value of the $n$-th process of the
enumeration. This is Cantor’s classical diagonal in its pure form: we go
along the diagonal of the table “process number $\times$ step number”
and flip everywhere.

#### Why There Are No Edge Difficulties Here

It is worth pausing on the contrast with Chapter 4.4. There the diagonal
process had to be built by trisection—by dividing an interval into three
parts—and all because of the *edge difficulty*: the position of an
enumerated Cauchy process is known only approximately, the confidence
interval may straddle a boundary, and a simple “go the other way” does
not work. Regularity, the synchronization of parameters, and the free
third were needed.

In the binary model none of this is needed, and the reason is simple.
The value of a binary process at step $n$ is simply `true` or `false`:
one of two *exact* options, not a rational approximation surrounded by
uncertainty. To “step away” from it is simply `flip`: to take the other
option. No approximation, no confidence interval, no boundary that could
be straddled. Nor is there an analogue of the problem $0.999… = 1$—the
duality of representation that hindered the digit argument in
Chapter 4.3: the coordinate of a binary process is unambiguous. `flip`
*guarantees* a non-coincidence in one coordinate—and this is enough.

#### The Diagonal Differs from Every Process

The key property of the diagonal is the lemma `diagonal_differs`:

```coq
Lemma diagonal_differs : forall f n,
  ~ bp_eq (diagonal f) (f n).
```

The diagonal process is not equal (by `bp_eq`) to any member of the
enumeration. The proof fits into one thought: if `diagonal` $f$
coincided with $f n$ at every step, it would coincide at step $n$ too;
but at step $n$ the diagonal by construction yields `flip` $(f n n)$—the
flipped value—and the flipped value is not equal to the original
(`flip_neq`). A contradiction.

And here is what is essential. This lemma is proved *without any
axioms*. The file checks this by machine with the command `Print Assumptions`, and for `diagonal_differs` it shows: not a single
axiom; the proof is closed. The trisection diagonal of Chapter 4.4 is
closed in the same way; here the construction is more transparent
still: `flip` is computed, the
non-coincidence is checked, and no law of excluded middle is required.
The binary diagonal is *constructive* in the full sense.

#### Cantor’s Theorem in the Binary Model

Uncountability follows immediately from `diagonal_differs`.
`ProcessDiagonal.v` formulates it as follows:

```coq
Theorem cantor_for_processes :
  forall f : nat -> BinProcess,
  exists g, forall n, ~ bp_eq g (f n).
```

For every enumeration $f$ there exists a binary process $g$ not equal to
any $f n$—and this $g$ is simply `diagonal` $f$. The file also presents
the same result as a direct negation of the enumerability of the whole
space:

```coq
Theorem binary_processes_not_enumerable :
  ~ exists f : nat -> BinProcess,
      forall p, exists n, bp_eq (f n) p.
```

No function $f$ from indices to binary processes covers them all: the
diagonal always escapes.

Let us state exactly what this theorem is *not*. It is *not* the same
theorem as `unit_interval_uncountable_trisect_v2` of Chapter 4.4. That
one spoke of Cauchy processes in the interval $[0,1]$; this one speaks
of binary processes in the Cantor space $2^ℕ$. Two different models—two
different Cantor theorems, even if about “one and the same thing” in
the informal sense. The binary one is simpler and more constructive; and
it clears the ground for the main result. Uncountability is
established; now the question is not “how many” processes there are,
but *how* their collections *are arranged*.

**Formalization of the subtopic:** [[math/db/src/process/ProcessBinReal.v.md|ProcessBinReal.v]] · [[math/db/src/process/ProcessCore.v.md|ProcessCore.v]] · [[math/db/src/ProcessContinuumHypothesis.v.md|ProcessContinuumHypothesis.v]] · [[math/db/src/ProcessDiagonal.v.md|ProcessDiagonal.v]] · [[math/db/src/ProcessTypes.v.md|ProcessTypes.v]] · [[math/db/src/ShrinkingIntervals_ERR.v.md|ShrinkingIntervals_ERR.v]]

## Formalization of the Topic

33 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/real-numbers|formalization database]].

[[math/db/src/CauchyProcessBridge.v.md|CauchyProcessBridge.v]] · [[math/db/src/CauchyReal.v.md|CauchyReal.v]] · [[math/db/src/foundation/AsymmetricDistinction.v.md|AsymmetricDistinction.v]] · [[math/db/src/foundation/ContinuumLimitIsReal.v.md|ContinuumLimitIsReal.v]] · [[math/db/src/foundation/CountingPresence.v.md|CountingPresence.v]] · [[math/db/src/foundation/CountingSideSynthesis.v.md|CountingSideSynthesis.v]] · [[math/db/src/foundation/NumberIsVolume.v.md|NumberIsVolume.v]] · [[math/db/src/foundation/PrimalityOfOne.v.md|PrimalityOfOne.v]] · [[math/db/src/process/ProcessArithmetic.v.md|ProcessArithmetic.v]] · [[math/db/src/process/ProcessBinReal.v.md|ProcessBinReal.v]] · [[math/db/src/process/ProcessBounds.v.md|ProcessBounds.v]] · [[math/db/src/process/ProcessBridge.v.md|ProcessBridge.v]] · [[math/db/src/process/ProcessCore.v.md|ProcessCore.v]] · [[math/db/src/process/ProcessEquivLimit.v.md|ProcessEquivLimit.v]] · [[math/db/src/process/ProcessFourPrinciples.v.md|ProcessFourPrinciples.v]] · [[math/db/src/process/ProcessNinePoint.v.md|ProcessNinePoint.v]] · [[math/db/src/process/ProcessUncountable.v.md|ProcessUncountable.v]] · [[math/db/src/ProcessContinuumHypothesis.v.md|ProcessContinuumHypothesis.v]] · [[math/db/src/ProcessDiagonal.v.md|ProcessDiagonal.v]] · [[math/db/src/ProcessGeneral.v.md|ProcessGeneral.v]] · [[math/db/src/ProcessTypes.v.md|ProcessTypes.v]] · [[math/db/src/RealField.v.md|RealField.v]] · [[math/db/src/RealFieldApart.v.md|RealFieldApart.v]] · [[math/db/src/RealPointComplete.v.md|RealPointComplete.v]] · [[math/db/src/RealPointMetric.v.md|RealPointMetric.v]] · [[math/db/src/RealPointSetoid.v.md|RealPointSetoid.v]] · [[math/db/src/RealPointTopology.v.md|RealPointTopology.v]] · [[math/db/src/ShrinkingIntervals_ERR.v.md|ShrinkingIntervals_ERR.v]] · [[math/db/src/Sqrt2Processes.v.md|Sqrt2Processes.v]] · [[math/db/src/stdlib/RefinementSqrt.v.md|RefinementSqrt.v]] · [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]] · [[math/db/src/ToS_Axioms.v.md|ToS_Axioms.v]] · [[math/db/src/UnitIntervalUncountableGeneral.v.md|UnitIntervalUncountableGeneral.v]]

<script src="/math/db/assets/math-cards.js?v=4c7eb58b5b" data-mc-boot></script>

---

[^1]: `ProcessCore.v` of the ToS Rocq repository (directory `src/process/`). The file is declared in the repository as the single source of the basic process definitions. The names `RealProcess`, `is_Cauchy`, `const_process`, and `process_equiv` used below come from it.
[^2]: `ProcessGeneral.v` of the ToS Rocq repository (directory `src/`), 16 proved statements, 0 `Admitted`, 0 axioms. The file builds a general theory of the process over an arbitrary type; on it in more detail, see § 2.5.
[^3]: `CauchyReal.v` of the ToS Rocq repository (directory `src/`), 21 proved statements, 0 `Admitted`, 0 axioms. The header of the file: “Cauchy reals: constructive completion of $ℚ$”—the constructive completion of the rational numbers.
[^4]: The E/R/R labeling in the headers of `ProcessCore.v` and `ProcessArithmetic.v`; here it is unfolded on the model of Part I.
[^5]: `ProcessArithmetic.v` of the ToS Rocq repository (directory `src/process/`), 17 proved statements, 0 `Admitted`. The file works with the type `RealProcess` from `ProcessCore.v`. On the status of axioms, see the caveat in § 2.7.2.
[^6]: This partiality is formalized as an *apartness field*. Being bounded away from zero is the predicate `apart0` (a presented rational gap $q<|x|$), and the theorem `apart_has_inverse` gives: the multiplicative inverse exists *exactly* for elements apart from zero; all together, `apartness_field`. Thus the partiality of division is not a defect but a proved constructive structure. Machine-checked, 6 Qed, 0 axioms.
[^7]: `ProcessBounds.v` of the ToS Rocq repository (directory `src/process/`), 11 proved statements, 0 `Admitted`, 0 axioms. In the code the structure is called `has_process_mass_gap`; the name “process gap” used in the text conveys the meaning—the presence of a stable positive lower bound.
[^8]: `ProcessBridge.v` of the ToS Rocq repository (directory `src/process/`), 10 proved statements, 0 `Admitted`, 0 axioms. The header of the file: to connect `CauchySeq` and `RealProcess`, making the bridge between them explicit.
[^9]: The E/R/R labeling in the headers of `ProcessCore.v` and `ProcessBridge.v`; here it is unfolded on the model of Part I.
[^10]: The E/R/R labeling is in the header of the file `PrimalityOfOne.v`; the asymmetry “one before zero” is in `AsymmetricDistinction.v`. Here it is unfolded on the model of Part I.
[^11]: `ProcessUncountable.v` of the ToS Rocq repository (directory `src/process/`); the header comment of the file. The exact formal version, as will be seen in § 4.3–4.4, requires a *regular* enumeration (`valid_regular_enumeration`): an enumeration with controllable, regular access to each process, not an arbitrary enumeration of Cauchy processes.
[^12]: A reservation about the cross-check: some of the explanatory comments in `ShrinkingIntervals_ERR.v` use an earlier numerical notation for the parameters (with the factor $12$ instead of $48$ and $24$). The present chapter gives the *definitions as they actually stand* in the code—`trisect_ref` and `trisect_delta`—not the outdated comments; this discrepancy does not affect the validity of the lemma $2\delta < \text{width}/3$, since the lemma is proved for the definitions, not for the comments.
