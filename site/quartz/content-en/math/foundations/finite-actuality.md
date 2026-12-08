---
title: "Finite Actuality and the Finitization Boundary"
description: "Foundations of Mathematics › Finite Actuality and the Finitization Boundary: P4: infinity as a process; The infinity of the natural numbers as a scheme; P4 and the classical axioms; P4 and Brouwer's intuitionism; P4 as a filter: the strength of derivation; The finitization boundary: a terminating process and its role-limit; Finitization without truncation; Build, hold as scaffolding, name; The process reading of mathematics: the object becomes a process; Three registers: proved, observation, horizon."
translationOf: "math/foundations/finite-actuality.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=a5c6f6c1b6" data-mc-css>

A topic of the branch [[math/foundations/index|Foundations of Mathematics]]: 10 subtopics. The text is assembled from sections of chapters 2.2, 4.1, 4.6, 20.1, 20.2, 20.4, 20.5 and 20.6 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#p4-infinity-as-a-process" data-router-ignore data-no-popover="true">P4: infinity as a process</a><a href="#the-infinity-of-the-natural-numbers-as-a-scheme" data-router-ignore data-no-popover="true">The infinity of the natural numbers as a scheme</a><a href="#p4-and-the-classical-axioms" data-router-ignore data-no-popover="true">P4 and the classical axioms</a><a href="#p4-and-brouwers-intuitionism" data-router-ignore data-no-popover="true">P4 and Brouwer's intuitionism</a><a href="#p4-as-a-filter-the-strength-of-derivation" data-router-ignore data-no-popover="true">P4 as a filter: the strength of derivation</a><a href="#the-finitization-boundary-a-terminating-process-and-its-role-limit" data-router-ignore data-no-popover="true">The finitization boundary: a terminating process and its role-limit</a><a href="#finitization-without-truncation" data-router-ignore data-no-popover="true">Finitization without truncation</a><a href="#build-hold-as-scaffolding-name" data-router-ignore data-no-popover="true">Build, hold as scaffolding, name</a><a href="#the-process-reading-of-mathematics-the-object-becomes-a-process" data-router-ignore data-no-popover="true">The process reading of mathematics: the object becomes a process</a><a href="#three-registers-proved-observation-horizon" data-router-ignore data-no-popover="true">Three registers: proved, observation, horizon</a><a href="#err-analysis" data-router-ignore data-no-popover="true">E/R/R Analysis</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## P4: infinity as a process

### The Principle of Finite Actuality

*From the volume — [chapter 4.1, this section](<math/Volume/04 Process Real Numbers/01 P4 Infinity as Process.md#the-principle-of-finite-actuality>).*

#### Where the Volume Stands

Three parts lie behind us. Part I derived from a single starting point—from the fact that something is—the act of distinction and its five laws; Part II built the natural number series as the length of a list of distinctions; Part III unfolded the integers and the rational numbers from the natural series and showed that the rational numbers are enumerable, and then that behind the number-position there stands an object of another kind, the number-process. The last chapter of Part III analyzed the first such process, $\sqrt{2}$, and brought the exposition to a threshold: the process as an object in its own right has been named but not built.

Part IV crosses this threshold. It introduces the *process* as a full-fledged type—an object of formalization just as definite as a natural or a rational number—and carries all the consequences through this construction: for the ontology of number, for uncountability, for the question of the continuum, and for which familiar assumptions of classical mathematics turn out to be unnecessary along the way. Everything built in Part IV and beyond will be built *on processes*; Part IV therefore lays the foundation, and the foundation must be laid with care.

Before building the process as a type (the next chapter will do this), we must bring to full clarity the *principle* that justifies this type. The principle is called $P4$. It has been at work in the volume since the very construction of the natural number series, but at work without a developed exposition: it was mentioned where it was needed and applied, yet it did not receive a chapter of its own. The present chapter gives it such a chapter.

#### $P4$: What It Asserts

Let us begin with what $P4$ *asserts*—and give the statement verbatim, in the formulation that the exposition of ToS gives it.[^1]
The principle bears the name *Finite Actuality* (so it is called in the original), and its statement consists of two sentences:

**$P4$ (Finite Actuality).**
*Every system is finite at any moment. Infinity is a property of process, not of object.*

Let us read closely. The first sentence is about *a system at a moment*: whatever we take—any system at all, at any stage of its unfolding—what is taken *at the given moment* is finite. Not “small,” not “bounded by a number we know,” but precisely finite: it consists of a finite number of distinguished elements. The second sentence says where infinity goes: it does not vanish, it *changes its bearer*. Infinity is a property of the *process*—of how the system unfolds, step by step, without a last step—and not a property of the *object*, not a characteristic of any system taken at a moment. The course is infinite; every frame of this course is finite.

From here—and only from here, as a *consequence*—we obtain what is usually put in place of the principle itself: “there is no completed infinity.” If every system at a moment is finite, and infinity belongs only to the process, then a “completed infinity”—an infinite system taken as a ready, existing object—is a combination of the uncombinable: infinity is ascribed to what, by $P4$, it cannot belong to, an object rather than a process. The chapter will return more than once to the formula “there is no completed infinity”; but it is important to see from the very beginning that this is a *conclusion* from $P4$, not $P4$ itself. The principle itself is *affirmative*: it says what there is (a finite system at every moment, infinity as a property of the course), not what there is not.

The distinction that $P4$ draws is ontological, not quantitative. The dispute is not about “how much” there is in all; the dispute is about *what* infinity belongs to—the object or the process. Standard mathematics accepts infinite sets as primary objects: Zermelo–Fraenkel axiomatics contains the Axiom of Infinity, which directly postulates an infinite set as an existing object. $P4$ places infinity in the unfolding of the object, not in the object itself. And from this alone, as the following sections will show, everything else follows—both which familiar assumptions turn out to be unnecessary and what a real number must be.

#### The Plan of the Chapter

The chapter answers seven questions, and each following section takes one of them. What exactly $P4$ says and what its formal status is (§ 1.2). Where $P4$ comes from—from which starting points already introduced it follows (§ 1.3). Where $P4$ has already been at work in the preceding parts (§ 1.4). How $P4$ relates to the classical axioms—which of them it makes superfluous and with which it is incompatible, and this will require special precision (§ 1.5). What $P4$, on the contrary, leaves fully workable (§ 1.6). How $P4$ relates to Brouwer’s intuitionism, its nearest historical predecessor (§ 1.7). And finally, what $P4$ prepares for the construction of the process as a type—the bridge to Chapter 4.2 (§ 1.8).

A special caveat concerns § 1.5. ToS has a machine-checked formalization in the Rocq system, and this chapter, like the chapters of Part III, is checked against it line by line. The formalization shows that the relation of $P4$ to the standard axioms is arranged more *subtly* than a simple “$P4$ rules out the axiom.” Two different layers of statements are at work there, and the chapter will carefully separate them. A hasty formulation here would be an error, not a simplification.

### Exact Formulation and Formal Status

*From the volume — [chapter 4.1, this section](<math/Volume/04 Process Real Numbers/01 P4 Infinity as Process.md#exact-formulation-and-formal-status>).*

#### From Formulation to Formalization

§ 1.1 gave the formulation of $P4$ verbatim: every system at a moment is finite; infinity is a property of process. This formulation is affirmative—it says what *is*. The present section shows how this statement looks in the machine-checked formalization of ToS and what its *status* is there: whether it is a definition or an axiom, something proved or something accepted.

To anticipate: in the formalization $P4$ also appears affirmatively—and even more sharply than in the prose. The formalization does not write “there is no completed infinite object”; that cannot even be written directly, since it is a statement about *nonexistence*. It writes the opposite—*what* exists: processes of a definite kind, which behave in a definite way. Let us examine this—first the formalization itself (§ 1.2.2), then its ontological reading (§ 1.2.3), then its logical ground (§ 1.2.4).

#### $P4$ in the Formalization: What Is Built

In the ToS Rocq repository the four principles—$P1$, $P2$, $P3$, $P4$—are gathered in one file, `ProcessFourPrinciples.v`, and each receives a formal definition there.[^2]
In an explanatory comment the file itself characterizes $P4$ in one line: `P4: Process — everything is a process (nat -> Q)`—in mathematical notation, “$P4$: Process—everything is a process ($ℕ \to ℚ$).” Note that here too the formulation is *affirmative*: it says what everything *is* (a process), not what does not exist.

The definition of $P4$ in this file is built in agreement with this characterization—but is not equal to it. It is affirmative and consists of three parts. *First*, there exists a process that is a Cauchy process—an unfolding sequence of rational approximations, convergent in the operational sense that Chapter III.4 called the Cauchy property. *Second*, Cauchy processes are closed under multiplication: the product of two such processes is again a Cauchy process. *Third*, they are closed under addition: the sum of two Cauchy processes is again a Cauchy process. Formally, this is the predicate `P4_formalized`, the conjunction of these three statements; here it is, verbatim, in Rocq notation:

```coq
Definition P4_formalized : Prop :=
  (exists R : RealProcess, is_Cauchy R)
  /\ (forall R1 R2 : RealProcess, is_Cauchy R1 -> is_Cauchy R2 ->
        is_Cauchy (process_mul R1 R2))
  /\ (forall R1 R2 : RealProcess, is_Cauchy R1 -> is_Cauchy R2 ->
        is_Cauchy (process_sum R1 R2)).
```

And the theorem `P4_holds_formalized` proves that `P4_formalized` is true. The witness for the first part is the constant process `const_process 0`, the simplest of the Cauchy processes; closure under product and sum is proved by separate lemmas of process arithmetic.

Precision is needed here—and the chapter insists on it from the very start of its account of the formalization. The file `ProcessFourPrinciples.v` does *not* formalize the whole ontological thesis of $P4$ in a single theorem. It fixes its *process core*: the existence of Cauchy processes and the closure of the basic arithmetic operations on them. The philosophical formula of $P4$—“every system at a moment is finite; infinity is a property of process”—is wider than this core. `P4_formalized` is a machine-checkable formal *trace* of this formula, not its full equivalent. What is proved—and proved honestly—is precisely the conjunction of three process statements; and when the chapter says below that “$P4$ is proved in Rocq,” this should be read in this exact sense: what is proved is the formal process trace of $P4$, the predicate `P4_formalized`.

Why is the formalization arranged as a statement about the presence of processes rather than as a direct record of “there is no completed infinity”? Not because a negative statement cannot be written in Rocq: it can be written—Rocq proves statements of the form “there is no $x$ with the property $P$” and “$P$ implies falsehood” in a perfectly ordinary way, and § 1.5 will show such a proof in the repository itself. The point is different: the bare phrase “there is no completed infinity” requires a precise formal *bearer*—a definition of what exactly is to count as a completed infinite object. That is why the formalization goes two ways: here, in `ProcessFourPrinciples.v`, it builds the affirmative core (Cauchy processes exist), while the incompatibility of completed infinity with $P4$ is proved separately, in the files of § 1.5, and is proved only *after* precise definitions of a completed infinite object and of stage-boundedness are introduced there.

The file goes further and lists named instances of processes. It declares the inductive type `ProcessInstance`—exactly twelve constructors, each named after a definite kind of process: the arithmetic process, the product process, the process of partial sums of a series, the process of the difference quotient (the derivative), the process of Riemann sums (the integral), the process of Picard iterations (the solution of an ordinary differential equation), and so on.[^3]
And here—precision again. `ProcessInstance` is an inductive type of *labels*: twelve label constructors, each of which *names* a kind of process pattern. The lemmas `twelve_instances` and `all_instances_nodup` prove exactly two things about the list of these labels—that it has length twelve and that it has no repetitions. This is *not* in itself a proof of the existence of twelve concrete Cauchy processes with all their analytic properties: the corresponding constructions and theorems—the derivative as a process, the integral as a process, and the rest—live in separate files of the process part of the repository. `ProcessInstance` fixes the *nomenclature* of the twelve patterns; their substantive development is the subject of other files and other chapters of the volume.

#### $P4$ as an Ontological Thesis

The positive formalization of § 1.2.2 says that Cauchy processes exist and behave as a closed arithmetic domain. The ontological thesis of $P4$ adds to this a statement about *status*: the process is that through which the infinite enters mathematics—and the only thing through which it enters. Infinity *as a scheme*, not *as an object*. In the E/R/R labeling this means: infinity is a *rule*, not an element (the analysis of § 1.8.3).

Let us unfold this opposition. “Infinity as an object” means the thought that an infinite collection can be taken whole—that there is, for example, the *set* of all natural numbers, a ready object in which all the natural numbers are already gathered and present simultaneously. “Infinity as a scheme” means something else: there is a *rule*—“zero is a number; every number is followed by a number”—and this rule can be applied without end, but at no moment of its application does a ready, gathered “all” arise. Every concrete natural number is accessible—it can be built in a finite number of steps; “all the natural numbers at once,” as an existing object, are inaccessible, and not because there are too many of them, but because “at once” contradicts the very nature of a rule that acts *step by step*.

$P4$ as an ontological thesis asserts: infinity-as-a-scheme suffices for mathematics, and it alone is meaningful. The natural number series is a scheme (a rule of construction), not an object (a completed set). The process $\sqrt{2}$ is a scheme of rational approximations, not an object (a ready point). This is the same distinction of “data versus behavior” that Chapter III.3 introduced for countability: a completed object would be *data*, a finite ready record; a scheme is *behavior*, the capacity to answer the request “give step $n$.” $P4$ says: the infinite enters mathematics only as behavior.

Here it is worth pausing to bring together what the chapter has already distinguished several times along the way—for the confusion of these things is precisely the typical error to which $P4$ is especially exposed. $P4$ has *three* distinct levels, and they are not identical.

*The first level* is the ontological principle: every system at a moment is finite; infinity is a property of process, not of object. This is the philosophical-methodological thesis of ToS, the formulation from section 2.2.4 (§ 1.1).

*The second level* is the formal predicate `P4_formalized` from `ProcessFourPrinciples.v`: Cauchy processes exist, and the basic arithmetic operations preserve the Cauchy property. This is the machine-checkable process trace of the ontological principle, proved by the theorem `P4_holds_formalized`.

*The third level* consists of the incompatibility theorems from the files `P4CompletedInfinity.v` and `P4Prohibits*`: under the special definitions `CompletedInfSet`, `P4_stage_bounded`, and `bridge`, completed infinity leads to a contradiction.

These three levels are connected—the second and the third are formal supports of the first—but they are not equal. The ontological principle is wider than any single Rocq theorem; `P4_formalized` proves the process core, not the whole thesis; the incompatibility theorems prove it for *their own* definitions, not unconditionally. The chapter will hold to this distinction everywhere, and the reader will not go wrong in gathering it into one table:

| **Level** | **Content** | **Status** |
|---|---|---|
| Ontological $P4$ | Every system at a moment is finite; infinity is a property of process, not of object | Philosophical-methodological principle of ToS |
| `P4_formalized` | Cauchy processes exist; sum and product preserve the Cauchy property | Proved in `ProcessFourPrinciples.v` |
| Incompatibility layer | `CompletedInfSet` ${}\land{}$ `P4_stage_bounded` ${}\land{}$ `bridge` ${}\to{}$ `False` | Proved in `P4CompletedInfinity.v` |

The formal levels—the second and the third—are not identical to the philosophical $P4$ of the first level; but together they give it strong machine-checkable support. It is precisely so—as support, not as a full equivalent—that all the chapter’s further references to the Rocq formalization should be understood.

#### Formal Status: Which Axioms Stand behind $P4$

Since the chapter insists on checking against the formalization, it is obliged to answer precisely the question of the *logical ground* as well—on which axioms the Rocq formalization of ToS stands at all. The answer matters, because a principle of “no completed infinity” that secretly relied on the Axiom of Infinity would be strange.

In the intended-foundation layer of ToS, *two* logical axioms are singled out, and both are declared in one file, `ToS_Axioms.v`.[^4]
The first is $L3$, the Law of Excluded Middle: for every proposition $P$, $P \lor \lnot P$ holds. In Rocq this is the standard axiom `classic`; ToS borrows it from the standard library and re-exports it. The second is $L4$, the Law of Sufficient Reason in formalized form: from a proved existence a witness can be extracted. Formally, this is the axiom `L4_witness`: for every type $A$ and every predicate $P$ on it, if $\exists x, P(x)$, then a concrete $x$ can be presented together with a proof of $P(x)$.

The words “two axioms are singled out” refer to the intended-foundation layer—to the assumptions ToS *deliberately* lays at its foundation. Technically, individual files of the repository may contain local declarations and parameters—say, a local redeclaration of `classic` in one of the foundation files, or an uninterpreted parameter in the file on $\Pi^1_1$-comprehension (on which see § 1.5). These should be distinguished from the fundamental logical axioms of the theory: a local declaration of the already accepted `classic` adds nothing new, and a declared parameter is not a logical axiom of choice or of infinity. ToS has two fundamental logical axioms.

Special precision is needed here, because $L4$ is easily mistaken for the Axiom of Choice. `L4_witness` is *not* an axiom of choice in the set-theoretic sense in which choice is the simultaneous extraction of representatives from a *completed family* of sets: the Axiom of Choice takes a whole family of nonempty sets at once and gives each of its members its own representative; $L4$ extracts a witness from *one* existential statement. In the *ontological* sense of ToS this is precisely the distinction needed: $L4$ says that a single existence is determinate—if something is, it is something identifiable—and does not sanction a completed simultaneous choice over an arbitrary collection.

But it would be inaccurate to say that `L4_witness` “does not allow choice” or is “immeasurably weaker than the Axiom of Choice” in the usual technical sense. In its form—a polymorphic passage from `exists` to `sig`, from a proof of existence to the pair “witness plus proof”—`L4_witness` is a principle of indefinite description, and in the type-theoretic sense it has *choice-like* strength: given a family of existence proofs, one can build from it a function that outputs a witness for each index. The chapter therefore distinguishes two things. The ontological Axiom of Choice is a completed simultaneous choice over a completed family; $L4$ does not sanction such a choice, and in this sense ToS does not use it. The technical strength of `L4_witness` as a principle of indefinite description, however, is real, and it should not be passed off as something “immeasurably weaker than any choice.”

What is essential is something else: neither the Axiom of Infinity nor the set-theoretic Axiom of Choice is among the foundations of ToS. A separate file of the repository is devoted to this—`ProcessAxiomAudit.v`.[^5]
Here again honesty is needed about *what* this file does. `ProcessAxiomAudit.v` is *not* an automatic dependency crawler, not a theorem that mechanically runs through the whole repository. The file itself states that it relies on the results of the `Print Assumptions` command, run separately; inside Rocq it *records and formalizes the summary* of this audit—it classifies the dependencies of the key results and fixes meta-classifications. Its definition `key_results_hold` gathers six key results into one proof object, and the `Print Assumptions` command that stands in the file right after it answers: “Closed under the global context”—not one of the six rests on any assumption. The conclusion about the whole formalization the file records in a comment, and it is verified by a complete run of `Print Assumptions`: there are no axioms of infinity, choice, univalence, or functional extensionality; two logical assumptions are at work—`classic` and `L4_witness`. In the process part almost all declarations have no assumptions at all; `classic` enters a few dozen theorems, and `classic` together with $L4$ enters one group—the process Bolzano–Weierstrass theorem (`ProcessBW.v`). So the ToS preprint that speaks of “the single axiom `classic`” and the file `ToS_Axioms.v`, which declares two axioms, do not contradict each other: the process part manages almost entirely without assumptions, $L3$ enters a few of its theorems, and $L4$ enters one group.

Let us sum up the formal status. $P4$ is not an axiom. In the file `ProcessFourPrinciples.v` the formal trace of $P4$ is *defined* (as the predicate `P4_formalized`) and *proved* (by the theorem `P4_holds_formalized`); the proof rests on no assumption at all (`Print Assumptions`: “Closed under the global context”). When the chapter says that $P4$ is “proved in Rocq,” exactly this is meant: what is proved is the machine-checkable process trace of the principle—the predicate `P4_formalized`—not the whole ontological thesis. To see *where* the principle comes from in substance—from which starting points of ToS it follows—let us pass to the next section.

### Where $P4$ Comes From

*From the volume — [chapter 4.1, this section](<math/Volume/04 Process Real Numbers/01 P4 Infinity as Process.md#where-p4-comes-from>).*

#### Derivation from the Laws of Logic

$P4$ is *derived*—from starting points already accepted in Part I. The exposition of ToS gives this derivation a precise form: in the very section 2.2.4 from which the formulation of $P4$ is taken, the principle is derived from two laws of logic—$L1$ and $L5$—and the derivation takes six
steps.[^6]

Its course is as follows. By $L5$ (Order, the hierarchical dimension), every level must be completed before operations at the next level up begin: completion means that all the elements of level $n$ are determinate before the operations of level $n+1$ proceed. Distinction, as Part I established, is an *act*—not an instantaneous ready fact but an operation that is performed. Suppose now that some system at moment $t$ has infinitely many elements; this would mean that infinitely many distinctions have already been completed. But each distinction is an act; an infinite number of completed acts would require either an infinite elapsed time (which contradicts the words “at moment $t$”) or an infinite number of acts completed in finite time without sequential order (which contradicts $L5$). Consequently, at any moment $t$ only finitely many distinctions have been completed—every system at a moment is finite. And infinity enters as a quality of the *process*: the process of adding elements has no bound—for every $n$, $n+1$ is reachable—but at no moment is the process complete. This is $P4$, and this is exactly its formulation from § 1.1.

$P4$ is thus a *substantively derivable* consequence of starting points already accepted: the derivation of section 2.2.4 obtains it from $L1$ and $L5$, adding nothing to the foundations of ToS. But a caveat must be made at once, without which the word “derived” would mislead. This derivation is *substantive*, philosophical-methodological; it is carried out in the exposition of ToS, not in Rocq. The Rocq formalization does *not* reproduce the chain $L1 \land L5 \Rightarrow P4$ as a proved theorem. The file `ProcessFourPrinciples.v` does not derive $P4$ from the laws of logic—it proves the formal process predicate `P4_formalized` (through the constant process and the closure lemmas, § 1.2.2); moreover, in this file $P4$ is characterized as *independent*—the theorem `P4_independent` establishes the existence of a Cauchy process at any level regardless of the other principles. So “is derived” here and “is proved in Rocq” in § 1.2 are two different statements about two different levels (see the table of § 1.2.3): the first concerns the ontological derivation of the principle, the second the machine-checkable process trace. The chapter keeps them apart and does not pass one off as the other.

With this caveat, the present section does not repeat the formal derivation step by step—the substantive derivation is given above—but shows the same thing in another way: $P4$ is the application, to the case of the infinite, of three positions that the volume has developed from the very beginning—operational divisibility, the understanding of the set as a mode of consideration, and the principle of positive existence. The three positions are three facets of the same thing that the formal derivation extracts from $L1$ and $L5$. Let us examine each.

#### Operational Divisibility: Atomicity Is Relative

The first position is operational divisibility. Part I, analyzing the structure of a system, showed that *atomicity is relative*: to be an element, something simple and indivisible, is not an absolute property of an object but its position relative to the existing state of the system of distinctions. One and the same object is taken as an element at one level of consideration and at another is opened up as a system of parts. Divisibility is not a property that an object possesses once and for all; it is performed—in an act that draws a new distinction within what was previously simple.

Let us apply this to infinite division. Completed infinity, in one of its guises, is the demand that *all* the distinctions within some object be drawn *at once*—that infinite divisibility be not a process but an existing fact, the ready result of all divisions together. But operational divisibility says precisely that divisibility is an act, not an existing fact. One cannot “have already drawn” an infinite number of distinctions; distinction is performed, and every concrete performed distinction is finite. $P4$ is the application of this position to the limit: absolute, completed infinite divisibility is impossible not because it is difficult, but because “completed” contradicts “divisibility as an act.”

#### The Set as a Mode: The List Is Prior to the Set

The second position is the understanding of the set as a mode of consideration. Part I drew a distinction between the *list* and the *set*. The list is primary: it is a sequence of elements written out in order, as it was built. A set is a list taken in a special mode—a mode in which order and multiplicity are deliberately forgotten, in which the operator has agreed to look only at membership. A set is not a separate entity alongside the list; it is the list seen from a certain angle.

Completed infinity implies “an infinite list composed in its entirety.” But composing a list is a process: the elements are written out one after another. The position “the set as a mode” shows that an infinite set, too, is thinkable only as a mode of consideration of some list—and an infinite list is a process of writing out that does not complete. $P4$ is an application of this position as well: the process of composing an infinite list *never* completes, and therefore a “completed infinite set” is a mode of consideration of a nonexistent object—a ready infinite list.

#### Positive Existence: To Be Is to Be Actualized

The third position is the principle of positive existence. ToS understands existence positively: to exist is to be actualized through an act—to be the result of a performed distinction, not to passively “be on hand” in a ready universe of objects. This principle has a direct consequence for the infinite. An infinite collection of acts “already actualized simultaneously” is impossible: acts are performed in a hierarchy, one after another, sequentially. “All acts at once” is not a big act—it is no act at all, but a refusal to understand existence as an act.

Here $P4$ is closest to its source. If to exist is to be actualized, and actualization proceeds step by step, then “completed infinity” demands the impossible: an infinite number of actualizations carried out not step by step but at once. $P4$ is a direct consequence of the positive understanding of existence, applied to infinite cases.

#### $P4$ as a Specialization of the Accepted Starting Points

The three positions converge on one thing. Operational divisibility: divisibility is an act, and infinite divisibility-as-a-fact is impossible. The set as a mode: an infinite set is a mode of consideration of an infinite list, and that list is a never-completing process. Positive existence: to be is to be actualized, and an infinite collection of simultaneous actualizations is impossible. Each of the three, applied to the case of the infinite, yields one and the same: infinity enters mathematics as a scheme of construction, not as a completed object. This is $P4$.

$P4$ is thus a *specialization of three already accepted positions* to the case of infinity—and, in the substantive derivation of section 2.2.4, a consequence derivable from $L1$ and $L5$. The volume notes that the starting points laid down in Part I have a definite consequence concerning the infinite, and gives this consequence a name. At the same time—recall the caveat of § 1.3.1—two levels must be kept apart: *in substance*, $P4$ is derived from the three positions and from $L1, L5$; *formally*, what is proved in Rocq is not this derivation but the process predicate `P4_formalized` (§ 1.2.2). At neither level is $P4$ a separate axiom: it is either derived in substance or appears as a proved process trace. A principle that discloses what is already laid down in the foundations requires of the reader no separate trust beyond what has already been given to the laws of logic of Part I: $P4$ is in this sense *free*—it costs exactly as much as the starting points already accepted, and not a jot more.

### Where $P4$ Has Already Been at Work

*From the volume — [chapter 4.1, this section](<math/Volume/04 Process Real Numbers/01 P4 Infinity as Process.md#where-p4-has-already-been-at-work>).*

#### A Principle Recognized in Retrospect

$P4$ receives a developed formulation only in this chapter—but it began to work in the volume much earlier. This is a pedagogical move usual for ToS: a principle first acts in concrete analyses, on live material, and the reader sees it at work; and only when it has already been recognized in several independent places is it given an explicit definition. Thus the reader comes to the definition not empty-handed but with a stock of cases that the definition generalizes. Let us gather these cases.

#### The Natural Number Series as an Inductive Type (Part II)

The earliest and purest appearance of $P4$ is in Part II, in the construction of the natural number series. The natural number series was introduced there not as a set but as an *inductive type*: a rule is given—zero is a number, and every number is followed by a number—and the natural numbers are exactly what this rule generates.

This is already $P4$ in action, though its name has not yet been spoken. An inductive type is a scheme of construction, not a completed object. Every concrete natural number—a hundred, a thousand, any given one—is accessible: it is built in a finite number of applications of the rule. “All the natural numbers as a ready, gathered set” do not figure in this picture at all—not because they have been forgotten, but because the inductive type does not presuppose them. Rocq realizes this directly: the natural number series `nat` is an inductive type, and every argument about all natural numbers—every sum, every limit, every check of convergence—goes through the induction principle, not through an appeal to “the set of all naturals.” The induction principle is a rule of inference; it does not require the natural numbers to be gathered together anywhere. Part II, in building counting, already stood on $P4$.

A precise caveat is needed, however. Formally, `nat` *exists*—as a type of the Rocq language, and one can quantify over this type: the notation “for every $n : \texttt{nat}$” is perfectly legitimate. ToS does not deny this formal fact: the type `nat` exists. ToS gives up only one *reading* of this type—the reading on which `nat` would be the completed actuality of all natural numbers, a ready, gathered set. Here `nat` is understood as an inductive scheme of generation and reasoning; the quantifier “for every $n$” is read as a reference to this scheme, to the induction principle, not to a survey of a ready infinite collection. This distinction—between a type as a scheme and a type as a completed set—will be important throughout Part IV.

#### Non-Completion as Ontology (Part I)

Even earlier—in Part I—$P4$ was present in the form of a general ontological motif that can be called non-completion. Part I, analyzing the act of distinction and the hierarchy of levels, pursued the thought that a process does not have to complete into a ready object in order to be full-fledged—that non-completion is not a flaw, not a missing result, but a *positive* ontological feature. An object that unfolds and does not fold up into a point is not “worse” than a completed object; it is of another kind.

This directly prepared $P4$. If non-completion is a full-fledged way of existing, then infinity-as-a-scheme (which precisely does not complete) needs no justification by reference to a completed object. Part III already made explicit use of this: $\sqrt{2}$ was analyzed there as a process that does not fold up into a ready point and is full-fledged in this very not-folding-up. Non-completion, from an ontological motif of Part I, became a working instrument of Part III—and both rested on what is now called $P4$.

#### Data versus Behavior (Part III)

The third return is to Chapter III.3, to the distinction between data and behavior. Analyzing the countability of the rational numbers, that chapter separated two things: *data*—a finite ready record that can be presented in its entirety—and *behavior*—the capacity to answer requests, which is never presented in its entirety but shows itself on demand. A rational number is data: a pair of integers, a finite record. A process is behavior: a rule that answers the request “the value at step
$n$.”

Chapter III.3 showed that countability is a property of data, not of behavior: finite records are enumerable, and the Calkin–Wilf traversal of the rational numbers enumerates precisely them. To the space of behaviors the notion of a traversal does not apply in the same sense in which it applies to finite data—and precision is needed here, because *computable* behaviors, given by programs, are precisely *enumerable*: they can be traversed as programs. Uncountability concerns not the computable processes but the *space of all process behaviors* $ℕ \to ℚ$ (or the corresponding class of Cauchy processes): it has a status different from that of finite data. This distinction is $P4$ taken from the side of epistemology: a completed object would be data, a finite ready thing; infinity-as-a-scheme is behavior. When Part IV, in the following chapters, proves the uncountability of processes, it will rely on exactly this—and Chapter 4.4 will draw the distinction between the enumerable computable processes and the uncountable space of process behaviors with all the necessary care. The root is here, in Chapter III.3, and this root is
$P4$.

#### Irrationals as Processes (Part III)

The fourth and most direct return is to Chapter III.4, which immediately precedes this one. That chapter showed that $\sqrt{2}$ is not a position on the rational marking, not a ready point lying somewhere apart from the fractions approximating it, but a *process*: an unfolding sequence of rational approximations. Chapter III.4 analyzed this process into its composition—as a functional system with rules, roles, and elements—and showed, on the example of two different processes, that the process representation of $\sqrt{2}$ does not have to be unique: different rules of approximation can coincide in the first steps and diverge further on, behaving differently in the quality of approximation. The stronger thesis—that all the processes giving $\sqrt{2}$ form a single open class, equivalent with respect to some equivalence relation on processes—Chapter III.4 did not prove; it is a program of further formalization and will be expressed through the equivalence relation on processes in the subsequent chapters of Part IV.

This is $P4$ almost at full strength, but still on one particular example—on one irrationality. Chapter III.4 showed $P4$ at work; the present chapter formulates it; the next, Chapter 4.2, generalizes it—it builds the *process in general* as a type, for which $\sqrt{2}$ was only the first sample. So Chapter III.4 is the immediate bridge: it left the exposition exactly where the principle had to be named and the construction generalized.

#### What the Returns Show

The four returns—to the inductive `nat` of Part II, to the non-completion of Part I, to the distinction of data and behavior in Chapter III.3, to the number-process of Chapter III.4—show one thing. $P4$ is not introduced in this chapter for the first time; it is only *named* here for the first time. The principle has worked in the volume since the very construction of the natural number series; it acted in four independent places, on different material, and every time in one and the same way: the infinite was taken as a scheme, not as an object. The chapter does not ask the reader to believe in a new assumption; it shows the reader that they have already seen $P4$ at work four times, and now only draws a line under what has been seen.

### The Bridge to the Construction of the Process

*From the volume — [chapter 4.1, this section](<math/Volume/04 Process Real Numbers/01 P4 Infinity as Process.md#the-bridge-to-the-construction-of-the-process>).*

#### What Follows from $P4$

$P4$ has been formulated verbatim, derived in substance from $L1$ and $L5$, recognized in the earlier work of the volume, analyzed from the side of what it makes superfluous and what it is incompatible with, and related to intuitionism. It remains to ask: what *follows* from all this for the construction of number?

What follows is this. If every system at a moment is finite, and infinity is a property of process, then in the $P4$ ontology a real number should not be read as a ready point of a completed line. The familiar picture thinks of a real number as a point: $\sqrt{2}$, $\pi$, $e$—each is a ready point on the completed number line, and the decimal notation only approximately names this point. But the completed number line is a completed infinity—an uncountable set of ready points gathered into one—and $P4$ does not make such an object the original ontological bearer.

This is an *ontological* statement, and its boundaries are worth outlining at once. The chapter does not say that the point picture is false or that it must be expelled from mathematics. It says that the point cannot be the *original* bearer: what is originally given is the process, and the familiar point is recovered *later*—as an equivalence class of processes, as a mode of consideration into which the operator passes when there is a need to abstract from the differences between processes that give one and the same limit. The $P4$ ontology does not abolish the point but *rearranges* it: from a primary object it becomes a derived mode. How exactly this is arranged is the subject of Chapter 4.3; here it is only important that “a real number is not a ready point” does not rule out the point but indicates its true, derived place.

#### What Is Possible Instead of the Point

What, then, is possible? Exactly what Chapter III.4 has already shown on $\sqrt{2}$: a *process*—a sequence of rational approximations unfolding according to a rule. A real number in the $P4$ ontology is a process, not a point; a scheme, not a completed object; behavior, not data. Chapter III.4 established this for one irrationality and analyzed it into its composition. Part IV must now take the general step: build the *process in general* as a full-fledged type of the formalization—one for which $\sqrt{2}$ was only the first sample, and the twelve patterns from `ProcessFourPrinciples.v` (§ 1.2.2) only the first twelve.

In the Rocq formalization of ToS this type is called `RealProcess` and is defined—extremely simply—as the type of functions from the natural numbers to the rationals, `nat -> Q`. To each step $n$ the process assigns a rational approximation. The simplicity of the definition is not accidental: it directly expresses $P4$. The natural numbers are an inductive type, a scheme; the rational numbers are finite records; a function between them is a rule that gives a finite answer to the request “step $n$.”

And here is the chapter’s last caveat about precision. Technically, `RealProcess := nat -> Q` is, in Rocq, a type of *total functions*: a term of this type assigns a value to *any* $n$, not only to those already requested. It would be wrong to say that there is “nothing completed at all” in `RealProcess`. ToS reads such a term *operationally*: as a rule that outputs a rational value for a presented $n$—and in this operational reading the process is a scheme, not a collection. The precise statement is therefore this: `RealProcess` is not a completed *set* of rational values in the set-theoretic sense—there is no completed infinity as a ZFC object in it; but in the formal language of Rocq it is precisely a functional object, a type of total functions, and the $P4$ ontology rests on the *operational reading* of this object, not on denying that it is a function type. It is with this caveat that the words about `RealProcess` being $P4$ written as a type definition should be understood: it is $P4$ under the operational reading of a function as a rule.

#### E/R/R Analysis: Infinity as a Scheme, Not an Object

Before passing to the construction, let us consolidate by an E/R/R analysis (Part I) *how* $P4$ is arranged in the labeling of elements, roles, and rules. This chapter analyzes not a number system but a *principle*, and the analysis here is less about composition and more about which *level* of the labeling $P4$ holds. The caveat on status is stricter than usual and repeats the three levels of $P4$ (§ 1.2): the ontological thesis; its machine-checkable *trace* `P4_formalized` (proved); and the conditional
incompatibility layer (theorems under precise definitions of completed infinity). We conduct the analysis in the ontological order
Rules $\to$ Roles $\to$ Elements.

*Rules* (the principle $P4$). $P4$ is the *constitution of the level of elements*: infinity enters mathematics *as a scheme*—the rule “zero is a number; every number is followed by a number,” applicable without end—and not *as an object*, a ready, gathered “all” (§ 1.2.3). In substance $P4$ is derived from $L1$ and $L5$ (§ 1.3), but precisely *in substance*: the chain
$L1\land L5\Rightarrow P4$ is not proved in Rocq, while the trace of $P4$ (`P4_formalized`: Cauchy processes exist and are closed under arithmetic) is proved independently. The incompatibility layer adds: under a precise definition of a completed infinite object, such an object is incompatible with $P4$ (`P4CompletedInfinity.v`, the theorem `completed_inf_contradicts_P4`; `nat`, for its part, is a rule of induction, not a ready set), and the choice function *as a rule* is compatible with $P4$, while *as a completed graph* it is not
(§ 1.5).

*Roles—the significance of positions* (the law $L4$). Infinity receives the role of a *scheme*—a potentially extendable rule, not an existing collection. Every stage plays the role of a *finite actualization*. And the *point* (a ready real number) under $P4$ turns from a primary object into a *derived role*—an equivalence class of processes, a mode of consideration (Chapter 4.3): $P4$ does not abolish the point but moves it to its true, derived place.

*Elements—the bearers* (the law $L1$ and $P4$ itself). Only *finitely actualized* objects remain bearers: every natural number is constructible in a finite number of steps, every stage of a process is a finite rational record. There is no completed infinite object at the level of elements. A caveat of precision (§ 1.8.2): the type `RealProcess := nat -> Q` in Rocq is a type of *total* functions; $P4$ rests on the *operational* reading of the term (a rule giving an answer for a presented $n$), not on denying that this is a function type.

Let us gather the analysis into a table.

| Component | What it determines | E/R/R |
|---|---|---|
| $P4$: infinity as a scheme, not an object | constitution of the elements | Rule |
| the trace `P4_formalized` (Cauchy processes exist and are closed) | proved core | Rule |
| incompatibility layer (`nat` is a rule, not a set) | conditional incompatibility | Rule |
| infinity is a scheme; the point is a derived mode | roles | Role |
| finite actualizations (stages, `nat`, records) | bearers (finite) | Element |
| laws $L1$–$L5$ (here $L1$, $L5$) | universal layer | Rule (univ.) |

*Well-formedness.* The labeling is unambiguous and here turns into the *root diagnostics* of the whole volume. To take infinity for an *object* (a completed set, a ready line) is a confusion of categories: a scheme-rule is read as an element-object. $P4$ is precisely the principle that rules out this confusion: it holds infinity at the level of *rules*, not of *elements*. And every particular diagnosis of the volume is a case of it: number is a role, not an object (Part II); the point is a class-mode, not an object (Chapter 4.3); uncountability is a rule about processes, not the size of a set (Chapter 4.4); a rational number is a class by `Qeq`, not a quotient object (Chapter III.2). The honest boundary: the three levels of $P4$ are not to be merged—what is proved is the *trace*
`P4_formalized`, while the full ontological thesis and the substantive derivation from $L1\land L5$ lie beyond any single Rocq theorem.

What the analysis yields. It lays the *foundation* of the whole of Part IV: since infinity is a rule-scheme, not an object, the real number is built as a *process* (Rule), not as a ready point (Element); and the point returns later as a derived role-class (Chapter 4.3). $P4$, analyzed by E/R/R, is the constitution under which the whole of process analysis unfolds—and the chapter now passes on to its plan.

#### Where Part IV Is Going

Part IV is occupied with the construction and study of this type. Chapter 4.2 gives `RealProcess` a full definition—with arithmetic, with a metric, with the Cauchy condition that singles out the meaningful processes—and shows that this type arises not arbitrarily but as a structurally inevitable construction. Chapter 4.3 analyzes what a “point” is in the process ontology: the point turns out to be not an object but an equivalence class of processes—a mode of consideration into which the operator passes when there is a need to abstract from the differences between processes that give one and the same limit; the same chapter analyzes the famous equality of zero point nine repeating and one. Chapter 4.4 proves the uncountability of processes by a diagonal argument—and proves it as a consequence of the distinction of data and behavior, not as a riddle about the sizes of infinities. Chapter 4.5 reformulates the question of the continuum. Chapter 4.6 closes the part, drawing up the balance of what $P4$ cuts off and what it leaves, and placing ToS in the landscape of foundations.

The present chapter has been a philosophical-methodological introduction to all of this. It did not build the process—it justified the principle for the sake of which the process will be built. Now the principle $P4$ has been presented in full strength: formulated precisely, derived from the foundations, checked against the formalization, delimited from hasty readings. With this foundation Part IV can get down to work—and Chapter 4.2 begins it by giving the process the definition of a type.

*$P4$ is the principle of Finite Actuality: every system is finite at any moment, and infinity is a property of process, not of object. In substance it is derived from $L1$ and $L5$, and the three positions of the volume (operational divisibility, the set as a mode, positive existence) are its facets; that completed infinity “does not exist” is a conclusion from the principle, not the principle itself. In $P4$ three levels should be distinguished: the ontological principle; its formal process trace `P4_formalized`, proved in Rocq (Cauchy processes exist; sum and product preserve the Cauchy property); and the incompatibility theorems, which show that completed infinity is incompatible with $P4$ stage-boundedness under special definitions. These levels are a support of the principle, not its full equivalent. ToS has two fundamental logical axioms, $L3$ and $L4$; neither the Axiom of Infinity nor the set-theoretic Axiom of Choice is among them, which is recorded by a documented meta-audit. The formalization develops the relation of $P4$ to the classical axioms in two layers: dispensability (the work of an axiom can be done without it—shown for infinity, finite choice, transfinite recursion, and $\Pi^1_1$-comprehension) and incompatibility (completed infinity, as formalized, contradicts $P4$ stage-boundedness given the bridge—conditional but rigorous theorems). At the same time $P4$ leaves the main body of mathematics working: numbers, finite collections, induction, constructive proofs, processes, and process analysis. ToS is constructivism with classical logic—a combination possible because $L3$ speaks of the completed act of distinction, and $P4$ of an infinite collection; ToS separates these two stances into different levels. From $P4$ it follows that a real number is not originally a ready point—the point is recovered later as a mode of consideration of processes; what a real number is originally—a process—and how this process is built as a type is shown by Chapter 4.2.*

**Formalization of the subtopic:** [[math/db/src/foundation/P4CompletedInfinity.v.md|P4CompletedInfinity.v]] · [[math/db/src/foundation/RecordingIsBedrock.v.md|RecordingIsBedrock.v]] · [[math/db/src/process/ProcessAxiomAudit.v.md|ProcessAxiomAudit.v]] · [[math/db/src/process/ProcessBW.v.md|ProcessBW.v]] · [[math/db/src/process/ProcessCore.v.md|ProcessCore.v]] · [[math/db/src/process/ProcessFourPrinciples.v.md|ProcessFourPrinciples.v]] · [[math/db/src/settheory/ChoicePriceMap.v.md|ChoicePriceMap.v]] · [[math/db/src/Sqrt2Processes.v.md|Sqrt2Processes.v]] · [[math/db/src/ToS_Axioms.v.md|ToS_Axioms.v]]

## The infinity of the natural numbers as a scheme

### $P4$ and Infinity

*From the volume — [chapter 2.2, this section](<math/Volume/02 Natural Numbers/02 Counting as Length of a List of Distinctions.md#p4-and-infinity>).*

#### The Postponed Question

Twice in the course of the chapter one and the same limitation has arisen, and twice its analysis has been postponed. § 2.5.4: *every* number is realizable, but not “all numbers at once.” § 2.6.4: induction has power over *every* number, but does not traverse the series in a completed way. In both cases ToS asserted something about any individual member of the series and refrained from asserting anything about the series *as a whole*.

This restraint requires explanation. The natural number series is infinite: anyone will say so, and ToS does not object. But what does “infinite” mean? If the cardinal path has built every number and has not built “all numbers at once,” is the series it has built infinite, and in what sense? The present section answers, and the answer rests on a principle that has not yet sounded explicitly in Part II: $P4$.

#### The Objection: Is “for Every $n$” Not an Appeal to Completed Infinity?

Let us state the objection in full force, because it is natural and the whole construction is tested on it.

The cardinal path has proved a theorem of the form “for every $n \ge 1$ a list of $n$ distinctions is realizable” (§ 2.5). The words “for every $n$” seem to range over the *whole* natural number series. And to range over the whole series is to traverse an infinite collection of numbers. Does not the very statement “for every $n$” then mean that the infinite collection of all natural numbers is *already present* as a completed object, for otherwise over what would “every” range? And if so, then ToS, declaring in § 2.5.4 its refusal of “all numbers at once,” in fact breaks this refusal: the quantifier “for every” seems already to require completed infinity.

The objection is serious. If it is correct, the cardinal path is internally contradictory: it builds the series term by term, denying a ready collection, and at the same time seems to presuppose this collection by the quantifier “for every.” The answer of ToS shows that the objection rests on a confusion of two different things.

#### Universal Quantification as a Scheme, Not as an Object

What is confused is the *quantifier* and the *collection*. The objection reads “for every $n$” as if it were a traversal of a present collection: as if, to assert “for every $n$, $P$ holds,” we had to have the collection of all $n$ and go through it. But universal quantification is not arranged this way.

In ToS, as in the strict constructive treatment in general, the statement “for every $n$, $P(n)$ holds” is a *scheme*, *not* a statement about a completed collection: an obligation that *for any presented* $n$ a proof of $P(n)$ can be presented. The statement “for every $n$” does not describe a traversed infinity; it *promises an answer to a request*: whatever $n$ you name, a proof of $P(n)$ will be built.

And ToS has shown exactly this (§ 2.6.4): for any presented $n$ a finite chain base – step – … – step leads to $P(n)$. There is no traversal of an infinite collection here; there is a *finite* chain, its own for each request. “For every $n$” is true because *for any request* a finite answer is guaranteed, not because an infinite collection has been gone through. The quantifier is a scheme “on request,” not an object “the whole collection.”

*The statement “for every $n$” neither describes nor requires a completed collection of all numbers. It is a scheme: for any presented $n$ a proof can be built, by a finite chain, its own for each $n$. The quantifier “for every” is a promise of an answer to a request, not a traversal of a present infinity.*

Precision is needed here about the formal side. In Rocq the statement `forall n : nat, P n` is a *dependent function type* over `nat`: its inhabitant is a function that, for an arbitrary input `n : nat`, returns a proof of `P n`. Therefore it would be imprecise to say that the quantifier *has no domain at all*: it does have a domain, the type `nat`, and `nat` as a type is already given in Rocq. The precise formulation is different: `forall n : nat, P n` does not require *enumerating* all `n` and does not presuppose `nat` as *gone through to the end as a completed collection*; it requires a *single construction*, a function, that works for an arbitrary *presented* `n`. The distinction “scheme versus object” drawn above is thus a distinction between the *traversal of a completed collection* and a *single procedure on request*, not a claim that the quantifier has no domain. The domain `nat` exists; what does not exist is a requirement to present `nat` as a traversed actual totality. The quantifier is the type of functions “for any $n$, build $P(n)$,” and precisely for this reason it is compatible with a term-by-term construction of the series that is never gone through to the end.

Thereby the objection of § 2.7.2 is answered. “For every $n$” does not presuppose “all numbers at once”: it is compatible with a term-by-term construction of the series, for it is itself only a promise that the construction will reach any requested member.

#### Infinity as Possibility, Not as Collection: $P4$

What has been said is a particular case of a general principle of ToS, and now it can be named. This is $P4$, derived in Chapter I.4 from the law $L5$.

Let us state $P4$ in its own formulation, without substituting a paraphrase for it. $P4$, the *principle of Finite Actuality*, says: by $L5$ every process has a sequential structure, stage after stage; at each stage a finite number of steps has been completed, and each step adds a finite number of elements, so that the outcome of every stage is finite. Applied to systems, this means: at each individual stage a *finite* number of elements is actually present. The principle speaks precisely about a *stage*, about what is present at each individual step; it does not speak about “the collection of all stages” and does not introduce it.

From $P4$, taken in this precise form, there follows, already as a *consequence* and not as the principle itself, what is essential for infinity. Since only what is present at an individual stage is actual, and every stage is finite, there is no *completed actually infinite object* in ToS: there is no stage at which the infinite would be present. Infinity remains, but as a *process*, not as an object: as an unbounded sequence of stages, none of which is the last. Thus $P4$ turns into a potential understanding of infinity: infinity is the possibility of the unbounded unfolding of a process, not a ready collection of everything unfolded at once.

The natural number series is infinite in this sense, and only in this sense. Its construction is a process in the sense of $P4$: every stage is a finite list of distinctions (§ 2.3), and at every stage a finite number of performed acts is present. There is no *last* stage (after every performed act one more can be performed, § 2.5.2), and therefore the construction of the series is unboundedly continuable. But “unboundedly continuable” does not mean “completed”: the possibility of taking one more step is always there, but a stage at which the whole series would be present is not, for every stage is finite.

Let us apply this to the results of the chapter. “Every number is realizable” (§ 2.5) now reads precisely: for any requested number the construction *can be brought* to it; at some finite stage it is actual. “Not all numbers at once” (§ 2.5.4) reads just as precisely: there is no stage at which the whole series would be present, for every stage is finite by $P4$. These two statements are not in contradiction, as might have seemed: they are two sides of one *potential* understanding of infinity. The series is infinite as an *inexhaustible possibility of counting*, not as its *exhausted outcome*.

It is worth specifying what exactly ToS denies when it speaks of the absence of completed infinity, and in what form this denial is formalized. ToS does *not* assert absolutely that “there is no collection of all natural numbers in any sense.” What is asserted is more precise: the natural number series is not a *completed actuality*; there is no stage at which the whole series would be actually presented. Formally, the incompatibility of completed infinity with $P4$ is analyzed in the repository file `P4CompletedInfinity.v`, and analyzed *conditionally*: the corresponding theorem derives a contradiction not from the mere existence of an infinite series but from *three* premises together: from the predicate of completed membership (`CompletedInfSet`, “every $n$ belongs to $S$”), from stage-boundedness by $P4$ (`P4_stage_bounded`), and from a *bridge* (`bridge`) that translates membership in the series into actual presentedness at a finite stage. In other words: completed infinity contradicts $P4$ *under the condition of a bridge* connecting membership with actuality at a stage. This is the precise form of the denial: what ToS rejects is precisely the *combination* of completed membership with stage-wise actuality, that is, the representation of the whole series as present at some stage, not the quantifier “for every $n$” (which, as shown in § 2.7.3, is legitimate without a completed collection).

*$P4$ is the principle of Finite Actuality: at every individual stage of a process a finite number of elements is actual. From this the potential understanding of infinity follows as a consequence: there is no completed infinite object; infinity is a process, unbounded continuability, not a ready collection. The natural number series is infinite in exactly this way: “every number is realizable” and “all numbers are not given at once” are two sides of this; the series is inexhaustible as a possibility of counting and therefore not completed as its outcome.*

#### What Follows for What Comes Next

The potential understanding of infinity is a feature that will run through the whole of Part II and beyond, not a reservation of the cardinal path; it is worth indicating where it leads.

First of all, it explains why the natural number series in ToS is the series $1, 2, 3, …$ and nothing beyond it. It contains no “number $\infty$,” no final member, no collection-as-a-whole present *as an actuality* over the numbers. The infinity of the series is not one more object of it; it is a *property of the construction*: its unbounded continuability. This is a direct consequence of $P4$, and it sets ToS apart from constructions in which the natural number series is taken as a *completed actuality*, as a collection actually presented in its entirety (§ 1.1).

Further, the potential understanding of infinity is the very thing that allowed Chapter II.1 to analyze the notation $0.999…$ (§ 1.8). There $0.999…$ was analyzed as a *process*, a continuable scheme of approximations, not a completed object; and the agreement of this with $P4$ was noted, but $P4$ had not yet been named. Now it has been named: $0.999…$ as a process and the natural number series as a potential infinity stand on one principle. Let us stress, as in Chapter II.1, the precise sense of this. ToS does *not* deny the standard equality $0.999… = 1$ in the mode of real numbers, where the notation by definition means a limit or an equivalence class. What is at issue is the distinction of *modes*: the raw process of approximations, the constant process, and the equivalence class of processes are different modes, and an unconditional equality is appropriate only after the passage to a common mode. Part IV will unfold this formally through the type `RealProcess` (the file `ProcessCore.v`: `RealProcess` $:=\texttt{nat}\toℚ$) and the relation `process_equiv`, the equivalence of processes *by limit*, proved to be an equivalence relation and not reducible to pointwise equality. Infinity as process is a common feature of the numbers of ToS, not a peculiarity of one contested case.

With this the cardinal path is complete. The chapter has shown: counting is the recording of the number of performed distinctions; the form of multiplicity is the list; the presence of a number is its realizability by a list of distinctions; every number is realizable; induction grows out of the repeatability of the act; and the infinity of the series is the potential infinity of the construction, by $P4$. One last thing remains: to see that the path traveled here independently by ToS coincides with a long-standing line of thought about number as a multiplicity of one. With this the chapter concludes.

**Formalization of the subtopic:** [[math/db/src/foundation/CountingStages.v.md|CountingStages.v]] · [[math/db/src/foundation/P4CompletedInfinity.v.md|P4CompletedInfinity.v]] · [[math/db/src/process/ProcessCore.v.md|ProcessCore.v]] · [[math/db/src/process/ProcessEquivLimit.v.md|ProcessEquivLimit.v]]

## P4 and the classical axioms

### $P4$ and the Classical Axioms

*From the volume — [chapter 4.1, this section](<math/Volume/04 Process Real Numbers/01 P4 Infinity as Process.md#p4-and-the-classical-axioms>).*

#### Dispensability and Incompatibility

It is customary to say that $P4$ *cuts off* a number of axioms of standard mathematics—the Axiom of Infinity, the Axiom of Choice, and others. This is true, but the word “cuts off” is vague, and the vagueness is dangerous here. It can mean at least two different things: either “the formalization of ToS manages without this axiom—it is simply not needed,” or “$P4$ is *incompatible* with this axiom—one cannot accept both at once.” These are two different statements, and the second is strictly stronger than the first.

The Rocq formalization of ToS contains both layers—and contains them separately, as two generations of files. Moreover, it documents this difference itself: one of the files describes directly in its header *what changed* between the generations.[^7]
The present section analyzes both layers in order: first the early one, the layer of *dispensability* (§ 1.5.2–1.5.3), then the later one, the layer of *incompatibility* (§ 1.5.4–1.5.5), and in § 1.5.6 it shows how they relate. To say hastily “$P4$ rules out the Axiom of Choice” is to lump the two layers together and to lose the precision that the formalization actually achieves.

#### The First Layer: The Axiom Is Not Needed

The early layer of the formalization is represented by a group of files with a common name of the form `P4_Eliminates_*`—one for each axiom.
Each such file proves a statement of one and the same kind: the work for the sake of which standard mathematics introduces the given axiom is performed in the $P4$ ontology *without* it—by means that $P4$ provides anyway. The axiom is not refuted; it turns out to be *superfluous*. Let us call this layer the layer of dispensability and analyze it on the example of four axioms.

*The Axiom of Infinity.* The file `P4_Eliminates_Infinity.v` shows that everything for the sake of which the Axiom of Infinity is introduced is done through the inductive type `nat`.[^8]
The file builds and proves the induction principle (as a built-in rule, not an axiom), partial sums, a convergence predicate, strong induction, the factorial, and the boundedness of a finite list. The final theorem `P4_eliminates_Infinity` is *not* a negation of the Axiom of Infinity; it is a *conjunction of four positive facts*: the induction principle works, every $n$ is finite, the factorial of five equals one hundred twenty, the partial sum of the first natural numbers is computed. The meaning of the theorem is exactly “here is a demonstration: all this works, and the Axiom of Infinity was not needed for it.” The axiom is not refuted—it is shown to be unnecessary.

*The Axiom of Choice.* The file `P4_Eliminates_AC.v` is arranged in the same
way.[^9]
In the $P4$ ontology every set at stage $N$ is a finite list—a process taken up to step $N$. Choosing a representative from a finite nonempty list requires no axiom: one can take the *first* element—the head of the list. This is the $L5$ resolution: canonical choice in the order of construction. The file proves lemmas of finite choice, a finite version of Zorn’s lemma (the maximum of a list), and a theorem on choice over a finite front: for a fixed finite $N$ and nonempty lists $F(n)$ with $n < N$, the choice function is built explicitly—as taking the head.[^10]
With this, choice at the level of dispensability is exhausted: for a finite front the axiom is not required. The same file also has a theorem without a restriction on $N$—for the family `family` indexed by *all* natural numbers; its status is subtler, and the chapter will return to it in § 1.5.5. Here let us fix what is beyond dispute: for the choice that the $P4$ ontology actually makes—choice from finite lists on a finite front—the Axiom of Choice is not needed.

*Transfinite recursion.* The file `P4_Eliminates_ATR.v` takes arithmetical transfinite recursion—in reverse mathematics, an axiom.[^11]
The file declares an inductive type of ordinals—with constructors for zero, successor, and limit—and transfinite recursion is defined as an ordinary `Fixpoint` function over this type. Rocq’s termination checker accepts it as structural recursion. The upshot: transfinite recursion is not an axiom but a *definition*. What reverse mathematics postulates is, in the $P4$ ontology, simply written down as a function.

*Comprehension by second-order formulas.* The file
`P4_Eliminates_Pi11.v` analyzes $\Pi^1_1$-comprehension—the scheme that separates out a subset by a formula with a quantifier over all functions from the natural numbers to the natural numbers.[^12]
The file introduces a $P4$-restricted *reading* of functional quantification: instead of a quantifier over all functions $ℕ \to ℕ$, a quantifier over program codes $c : ℕ$ is taken, and the function is recovered through the parameter `eval_program` (“run code $c$ on input
$n$”). Under this reading the quantifier “over all functions” reduces to the quantifier “over all codes $c$”—to ordinary arithmetical quantification over the natural numbers—and $\Pi^1_1$-comprehension yields an arithmetical analogue of the corresponding arguments.

A precise caveat is needed here, and the chapter insists on it. The file does *not* prove that every classical function $ℕ \to ℕ$ has a program code—there is no such statement in it. It *redefines the mode* of quantification over functions as quantification over codes; this is a $P4$-restricted reading, not a theorem that the class of all functions coincides with the class of programs. And `eval_program` here is neither a proved statement nor a defined function but an *uninterpreted declared parameter*: a constant without a definition, corresponding to a universal Turing machine and allowing one to speak of programs inside Rocq without building an interpreter. The chapter notes this for precision—and because the other three files of the layer of dispensability manage entirely without such declarations.

#### What the Layer of Dispensability Has in Common

The four files are arranged on one pattern. None of them proves the negation of an axiom. Each takes the work for the sake of which the axiom is introduced—the generation of the natural numbers, the choice of a representative, transfinite recursion, the separation of a subset—and performs this work by the means of the $P4$ ontology: an inductive type, the head of a list, a `Fixpoint` function, a program code. The upshot in all four cases is the same: *the axiom is not needed*. This is the early layer—the layer of *reinterpretation* (as the formalization itself calls it): $P4$ provides an alternative, and the axiom becomes superfluous.

The layer of dispensability is valuable, but it has a limit. It says: “here is how to do without the axiom.” It does *not* say: “the axiom cannot be accepted together with $P4$.” Logically it leaves open the possibility that the axiom can nevertheless be added—there is simply no reason to. This remaining possibility is closed by the second layer.

#### The Second Layer: The Axiom Is Incompatible

The later layer of the formalization is represented by files with names of the form
`P4Prohibits*` and the core common to them—the file `P4CompletedInfinity.v`.[^13]
This layer proves not dispensability but *incompatibility*: $P4$ and completed infinity together lead to a contradiction. Let us examine how exactly this is arranged—and where the boundary of what is proved runs.

The file `P4CompletedInfinity.v` introduces three definitions. A *completed infinite set* is a predicate $S$ on the natural numbers for which *every* $n$ is a member of $S$ (symbolically: $\forall n, S(n)$). *$P4$ stage-boundedness* is a property of “actuality”: at every stage the number of actual elements is bounded above by some ceiling. The *bridge* is a condition connecting these two pictures: if $n$ is a member of the completed set, then $n$ is actual already at stage zero.

And then the central theorem, `completed_inf_contradicts_P4`, states: a completed infinite set, $P4$ stage-boundedness, and the bridge together lead to a contradiction. The proof is short and transparent. $P4$ stage-boundedness gives a concrete ceiling for stage zero—some number $B$. The completed set, by definition, contains *every* natural number—in particular, the number $B+1$. The bridge makes $B+1$ actual at stage zero. But the ceiling says that everything actual at stage zero does not exceed $B$—that is, $B+1 \le B$. Contradiction.

#### The Axiom of Choice in the Second Layer

How exactly the incompatibility extends to the Axiom of Choice is shown by the file `P4ProhibitsAC.v`.[^14]
The Axiom of Choice over the natural number series is the statement that for every family of nonempty lists indexed by the natural numbers there exists a choice function. The file observes: such a choice function is *itself* a completed infinite object—its graph (the collection of pairs “index, chosen value”) is total, defined for every natural index. The theorem `ac_implies_completed` proves this: from the Axiom of Choice over the natural number series follows the existence of a function whose graph is a completed infinite set. And then—by the theorem of the preceding paragraph—together with $P4$ stage-boundedness and the bridge, a contradiction results. The whole argument is also gathered into a single theorem—`ac_completed_graph_contradicts_P4`. Beside it stand two theorems about the boundary of what is proved: the same contradiction is yielded by the graph of *any* everywhere-defined function taken as a completed whole (`completed_graph_contradicts_P4`); and choice from nonempty lists is itself a theorem—the head of the list (`AC_on_nat_as_rule`).

Precision is needed here, and the chapter insists on it. The file
`P4ProhibitsAC.v` does *not* prove the closed statement “the Axiom of Choice is false.” It proves: the Axiom of Choice yields a completed infinite object; and a completed infinite object *together with* $P4$ stage-boundedness *and* the bridge is contradictory. This is a *conditional* theorem: the contradiction arises when all three premises are present. Its strength lies in the fact that $P4$ stage-boundedness is a direct formalization of $P4$, and the bridge is a natural condition connecting “being a member” with “being actual.” But it is still a statement relative to the *internal definitions* of the formalization (“completed set,” “stage-boundedness,” “bridge”—as they are written in `P4CompletedInfinity.v`), not the statement “the Axiom of Choice is contradictory in Zermelo–Fraenkel theory.” The formalization proves a strictly defined, honest, and strong thing—and exactly that, no more.

Here too the apparent tension between the two files on choice—the early `P4_Eliminates_AC.v` and the later `P4ProhibitsAC.v`—is removed. The early one proves that choice is *not needed* (the head of the list); the later one, that choice is *incompatible* (it yields a completed infinity). Is this not a contradiction? No, and the resolution is subtle. The point lies in the *mode of reading* the choice function. The finite theorem `P4_eliminates_AC_finite` (§ 1.5.2) speaks of a finite front $N$: here the choice function is a finite object, and the question is settled. But `P4_Eliminates_AC.v` also contains a theorem for a family indexed by *all* natural numbers. Such a total choice function can be read in two ways. If it is read as a process *rule*—a prescription that outputs a choice for any *presented* index—it is $P4$-compatible: each request receives a finite answer, and there is no completed object. If it is read as a completed *graph*—a total collection of pairs $(i, f(i))$ for all $i$ at once, gathered into one—we land exactly in the mode of `P4ProhibitsAC.v`: such a graph is a completed infinity, and together with stage-boundedness and the bridge it yields a contradiction. The difference between the two files, then, does not reduce to “a finite list versus an infinite family”; it lies in the mode of reading the choice function itself: a process rule or a completed graph. $P4$ keeps the first and cuts off the second.

#### How the Two Layers Relate

The formalization of ToS also records how the two layers relate—with the file
`P4ProhibitionSynthesis.v`.[^15]
In substance the relation is this: the layer of incompatibility is stronger than the layer of dispensability—if something is incompatible with $P4$, then $P4$ thereby already supplies an alternative to it, since the impossible has to be replaced by something; the converse is false—the presence of an alternative does not mean that the original is incompatible.

The file also contains a theorem with a telling name—`prohibition_implies_reinterpretation`. But here it is important not to overrate it. In its formulation it states: *if* completed infinity is incompatible with $P4$-boundedness given the bridge, *then* potential infinity holds. In its proof, however, it is arranged simply: it does *not use* the premise—it proves the conclusion directly, returning the lemma on the existence of potential infinity already proved in the repository (`potential_inf_exists`). Therefore `prohibition_implies_reinterpretation` is not a formalization of a *nontrivial logical dependence* “exclusion entails reinterpretation.” It is rather a synthetic *summary*: a documented record of the fact that the repository *has* an incompatibility theorem and *separately* has a proved alternative (potential infinity). It should not be presented as a nontrivial proof of logical entailment; the substantive relation of the layers—the one stated in the previous paragraph—is true, but it is grounded in reasoning, not in this particular theorem.

Let us bring the two layers together. When the chapter says that $P4$ *cuts off* the Axiom of Infinity or the Axiom of Choice, it means exactly the following. First (the layer of dispensability): the work of these axioms is performed in the $P4$ ontology without them—by an inductive type, the head of a list, a `Fixpoint` function, a program code; this has been checked by the four files `P4_Eliminates_*`: in the output of `Print Assumptions` for their theorems there is neither the Axiom of Infinity nor the Axiom of Choice. Second (the layer of incompatibility): completed infinity—in the form in which it is formalized by the predicates of `P4CompletedInfinity.v`—is *incompatible* with $P4$ stage-boundedness in the presence of the bridge; and the Axiom of Choice over the natural number series yields precisely such a completed infinity. These are conditional theorems relative to the internal definitions of the formalization—strong and honest, but conditional all the same. What the chapter does *not* assert is that a closed “the Axiom of Choice is false,” in the sense of set theory, has been proved in Rocq. The cutting off is real and formally checked; its exact meaning is set by two layers, not by a slogan.

### What $P4$ Leaves

*From the volume — [chapter 4.1, this section](<math/Volume/04 Process Real Numbers/01 P4 Infinity as Process.md#what-p4-leaves>).*

#### Cutting Off and Preserving: Two Sides

§ 1.5 showed what $P4$ cuts off. It is natural to read this as an impoverishment: mathematics loses axioms, and therefore loses possibilities. The present section shows that this reading is wrong. $P4$ cuts off completed infinity—but everything done in mathematics *without* appeal to completed infinity, and that is the overwhelming part of it, remains in full force. And the same file of the formalization that proves incompatibility proves preservation right alongside: the theorem `P4_preserves_three` establishes that $P4$ is *compatible* with three things—potential infinity, finite choice, and inductive types. Cutting off and preserving are two sides of one principle, and the second must be presented as distinctly as the first.

#### Natural Numbers, Integers, Rationals

First of all, $P4$ leaves the whole construction of Parts II and III in force. The natural number series is an inductive type, a scheme of construction; it is not only compatible with $P4$, it is the exemplary instance of what $P4$ allows infinity to be. The integers are a two-sided coordinate marking built over the natural number series; the rational numbers are a commensurable marking with a fractional step. None of these constructions appeals to completed infinity: every integer, every rational number is a finite record built in a finite number of steps. Everything Part III proved about the integers and the rational numbers—including their enumerability—stands unshaken under $P4$. Enumerability, moreover, is a property that $P4$ precisely clarifies: it speaks of the presence of a traversal procedure, that is, of a scheme, not of a ready, gathered set.

#### Finite Collections and Induction

$P4$ leaves finite collections—entirely and without reservations. A finite list can be taken as a ready object: it *is* a ready object, and its construction completes. A set as a mode of consideration of a finite list is legitimate. Choosing a representative from a finite nonempty list is legitimate; it is taking the head (§ 1.5.2). $P4$ restricts the *completedness of the infinite*, not completedness as such; the finite completes by its very nature.

$P4$ also leaves induction—entirely. The induction principle is a rule of inference: to prove a statement for all natural numbers, it suffices to prove it for zero and to prove the step. This rule does not require the natural numbers to be gathered into a ready set; it requires only the scheme of their construction, and the scheme is the inductive type. Strong induction, recursion, definitions through `Fixpoint`—$P4$ leaves all of this, and the file `P4_Eliminates_Infinity.v` (§ 1.5.2) is a direct demonstration: induction, recursion, partial sums, the factorial—all work, and work without the Axiom of Infinity.

#### Constructive Proofs of Existence

$P4$ leaves proofs of existence—but in a definite form. Under $P4$, to prove that something exists is to *present* this something: to point out a witness, give a construction, describe the rule by which the object is built. This is the content of $L4$ (§ 1.2.4): from a proved existence a witness is extracted. A proof of existence “by presentation” is fully compatible with $P4$, because the presented witness is a finite object or a finitely described scheme.

What $P4$ does not leave is proofs of existence “by the impossibility of absence” in the form in which the witness is not presented and cannot in principle be presented. But this restriction is milder than it seems: ToS keeps $L3$ (the Law of Excluded Middle) (§ 1.7 will analyze this in detail), and therefore reasoning by contradiction remains available. $P4$ touches not the Law of Excluded Middle but only the appeal to completed infinity as an *object* over which reasoning is conducted. The overwhelming majority of classical proofs of existence are either already constructive or translate into constructive form—and remain in force.

#### Processes and Analysis

Finally—and this is the main thing for the whole rest of the volume—$P4$ leaves processes. A process is a function from the natural numbers to the rationals, a scheme unfolding step by step; it is the very form in which $P4$ allows the infinite to be. Everything built on processes, $P4$ does not merely tolerate—it is its foundation.

And analysis is built on processes. Chapter III.4 has already shown how $\sqrt{2}$ becomes a process and how convergence and the Cauchy property are defined operationally; the following parts of the volume will unfold differentiation, integration, series, and the solution of differential equations on this foundation. The ToS repository already has a considerable process corpus of analysis—files on the intermediate value theorem, the extreme value theorem, the Bolzano–Weierstrass and Heine–Borel theorems, and others. The detailed status of each of these results—what exactly is proved, which definitions it rests on, which logical means it uses—should be analyzed in the corresponding chapters of the volume, and the chapter will not run ahead here. For § 1.6 one thing is essential: the process ontology does not destroy analysis but gives it working material. The analysis that classical mathematics usually conducts over a completed continuum, the $P4$ ontology conducts over processes. One should not expect every formulation to carry over verbatim: some definitions and theorems take on a modified, operational form in process analysis—but in substance analysis remains analysis, and its material, by the analysis of § 1.5, becomes sturdier, not poorer.

#### What the Cutting Off Costs

Let us draw up the balance. $P4$ leaves: the natural numbers, integers, and rationals; finite collections and operations on them; induction, recursion, strong induction; constructive proofs of existence; processes and the whole of analysis built on processes. This is not a remainder that survived the cutting off, but the *main body* of mathematics. $P4$ cuts off completed infinity—an object that on closer inspection (§ 1.5) turns out to be either unnecessary or incompatible with the accepted ontology. What is cut off, in other words, is not a working part of mathematics but a definite assumption about the nature of the infinite—an assumption without which the working part stands perfectly well. What exactly is lost in the process, and why the loss is not burdensome, is the subject not of the present chapter but of Chapter 4.6, which closes Part IV; here it is enough to say that the balance of cutting off and preserving comes out decisively in favor of preserving.

**Formalization of the subtopic:** [[math/db/src/foundation/P4_Eliminates_AC.v.md|P4_Eliminates_AC.v]] · [[math/db/src/foundation/P4_Eliminates_ATR.v.md|P4_Eliminates_ATR.v]] · [[math/db/src/foundation/P4_Eliminates_Infinity.v.md|P4_Eliminates_Infinity.v]] · [[math/db/src/foundation/P4_Eliminates_Pi11.v.md|P4_Eliminates_Pi11.v]] · [[math/db/src/foundation/P4CompletedInfinity.v.md|P4CompletedInfinity.v]] · [[math/db/src/foundation/P4ProhibitionSynthesis.v.md|P4ProhibitionSynthesis.v]] · [[math/db/src/foundation/P4ProhibitsAC.v.md|P4ProhibitsAC.v]] · [[math/db/src/foundation/P4ProhibitsImpredicative.v.md|P4ProhibitsImpredicative.v]]

## P4 and Brouwer's intuitionism

*From the volume — [chapter 4.1, this section](<math/Volume/04 Process Real Numbers/01 P4 Infinity as Process.md#p4-and-brouwers-intuitionism>).*

### What the Comparison Is For

$P4$ has an important historical predecessor—the intuitionist program in the foundations of mathematics, begun by Luitzen Brouwer at the beginning of the twentieth century and developed afterward by Arend Heyting and others. The comparison with it is no tribute to erudition: it clarifies the place of ToS more precisely than any description from within. Intuitionism was the first in modern times to refuse to regard completed infinity as ontologically primary—and therefore, having seen *where* ToS converges with intuitionism and *where* it diverges, the reader will also see what is distinctive in the position of ToS.

### Where $P4$ Converges with Intuitionism

There are three points of convergence, and they are essential.

*The first is the refusal of completed infinity as primary.* Brouwer insisted that the infinity of mathematics is an infinity of becoming, not of being—a potential infinity, not an actual one. This is exactly the thesis of $P4$: infinity as a scheme, not as an object. In refusing the completed infinite, $P4$ and intuitionism coincide almost word for word.

*The second is constructivity.* Intuitionism requires a proof of existence to present the object: “exists” means “here it is, built.” ToS requires the same—this is the content of $L4$ and the general spirit of the $P4$ ontology (§ 1.6.4). To prove existence is to give a construction.

*The third is suspicion of the Axiom of Choice.* Intuitionism traditionally rejects the Axiom of Choice in its full form precisely because it postulates simultaneous choice over an infinite family—a completed infinity of choices. ToS comes to the same conclusion—and comes to it, as § 1.5 showed, through a formalized analysis: full choice yields a completed infinite object incompatible with $P4$.

On all three points ToS and intuitionism are allies. And the understanding of mathematics as an *activity*, as a process of construction rather than the description of a ready, eternal reality, is also common to them.

### Where $P4$ Diverges from Intuitionism

But there is also a divergence, and a deep one—so deep that the two positions are usually considered incompatible. The divergence concerns the attitude toward the *Law of Excluded Middle*.

Brouwer rejects the Law of Excluded Middle. For an intuitionist, the statement “$P$ or not-$P$” has no right to be considered true until $P$ is proved or not-$P$ is proved; as long as neither has been built, there is no ground for the disjunction. Intuitionistic logic is therefore nonclassical: neither the Law of Excluded Middle in its full scope nor double-negation elimination holds in it.

ToS *accepts* the Law of Excluded Middle. Moreover, it accepts it not as an additional axiom-concession but as one of the five laws of logic derived in Part I from a single starting point. Part I showed: the act of distinction that separates $A$ from not-$A$ is by its very nature *exhaustive*—it leaves no third region assigned neither to $A$ nor to not-$A$. This exhaustiveness of the completed act of distinction is the Law of Excluded Middle, $L3$. In Rocq it enters as the axiom `classic` (§ 1.2.4) precisely because the Rocq system is constructive by design, and $L3$ is built on top of it; but in ToS $L3$ is not arbitrary—it is a theorem about the arrangement of distinction.

### $P4$: Constructivism with Classical Logic

Hence the exact characterization of the position of ToS: *it is constructivism with classical logic*. With intuitionism ToS shares a constructive ontology: infinity is potential, existence requires a witness, there is no completed infinite. What distinguishes ToS from intuitionism is classical logic: the Law of Excluded Middle is kept.

This combination is rare—constructive ontology and classical logic are usually considered to pull in different directions. ToS shows how these two stances can be *separated by levels*. The key lies precisely in the distinction of levels. $L3$ is a law about the *completed act of distinction*: once the act is performed, $A$ is separated from not-$A$ exhaustively. $P4$ is a principle about *infinite collections*: infinity does not complete into an object. These two statements concern different things—one the act, the other the collection—and therefore need not collide. One can hold classical logic at the level of individual completed acts of distinction and at the same time hold a constructive, process ontology at the level of the infinite. Intuitionism rejected $L3$ because it tied it precisely to completed infinity—to “a survey of all cases.” ToS separates what intuitionism tied together, and can therefore take from intuitionism its constructive ontology without paying for it by giving up classical logic.

It is worth stating what this reasoning does *not* assert. It does not claim a metatheorem of consistency—that a formal system with classical logic and a process ontology is provably free of contradictions. Such a statement would be a strong metatheoretical result, and the chapter does not make it. What is said is more modest and more precise: *within* the ToS frame the two stances are assigned to different levels—logic answers for the completed act of distinction, ontology for infinite collections—and at these different levels they have nothing to conflict over.

In the landscape of the foundations of mathematics ToS therefore occupies a place of its own—between classical formalism, for which completed infinity is the primary material, and intuitionism, for which classical logic is unacceptable. ToS takes logic from the first and ontology from the second, and shows that such a combination is free of contradiction. A detailed placement of ToS among the other approaches to foundations is the subject of Chapter 4.6; here it is enough that this place exists and that it is distinctive.

**Formalization of the subtopic:** [[math/db/src/ToS_Axioms.v.md|ToS_Axioms.v]]

## P4 as a filter: the strength of derivation

### What the Chapter Needs a Filter For

*From the volume — [chapter 4.6, this section](<math/Volume/04 Process Real Numbers/06 P4 as a Filter.md#what-the-chapter-needs-a-filter-for>).*

#### Five Recastings and a Step Back

Part IV has gone through five recastings. Infinity became a process
rather than a ready set (Chapter 4.1). The real number became a process
of rational approximations rather than a point-atom (Chapter 4.2). The
point became a class of equivalent processes rather than a primary
givenness (Chapter 4.3). Uncountability became the impossibility for a
regular enumeration to cover all classes rather than a property of a
completed set (Chapter 4.4). The continuum became a structural dichotomy
of closed collections rather than an uncountable set or a measure of
cardinality (Chapter 4.5).

Each time, one and the same movement: from a completed object to a
process, from a ready collection to a structure, from a measure of
magnitude to a type of structure. Part IV carried out this movement
through machine-checked junctures and honestly marked conceptual
transitions. But behind it another, less visible movement was going on
all the time—and now, in the last chapter of the part, it is worth
making it explicit.

In all the chapters of the volume—not only those of Part IV—a
*reservation about precision* accompanied the construction.
Proved—but proved in such-and-such a sense. Rests on such-and-such an
axiom. This formulation is a substantive interpretation, not a machine
theorem. This result is the author’s thesis, not a consequence of the
code. The volume kept a double record: what is built—and what the
*strength* of what is built is. The present chapter takes a step back
and names the discipline to which this second record was subject.

#### Summary of Part IV

Before naming the discipline, let us survey the whole course of
Part IV—for it is precisely its material that the chapter will
classify.

The part began with an alarm: if $P4$ is accepted—if infinity is only a
property of a process and there are no completed infinite objects—will
not the classical analysis of the real number collapse together with
them? Five chapters answered this alarm, and the answer took shape as
follows. $P4$ does *not* destroy the basic structures of analysis; it
changes their *carrier*. Infinity ceases to be a ready set and becomes a
process, never completed but finite at every moment (Chapter 4.1). The
real number ceases to be a point and becomes a process of rational
approximations (Chapter 4.2). The point ceases to be primary and becomes
a class of equivalent processes (Chapter 4.3). Uncountability ceases to
be a property of a completed set and becomes the impossibility for a
process enumeration to cover all classes (Chapter 4.4). The continuum
ceases to be an uncountable set and becomes a structural dichotomy
(Chapter 4.5).

The classical result is not lost in this—it is *translated*: it
receives a process carrier and in the new form is proved by machine,
without completed infinities. Part IV did not preserve the whole of
classical analysis as a single whole—it did not set itself such a task;
it showed on key results *how* $P4$ rebuilds the basic structures on
process carriers, and that this rebuilding is possible, rigorous, and
checkable.

#### $P4$ as a Filter: The Central Thesis

The discipline in question can be named in a single formula. Up to now
$P4$ has appeared as an ontological principle: infinity is a property of
a process. But it also has a second, methodological role.

*$P4$ is not a machine that turns every successful interpretation into a
proved result. $P4$ is a **filter**: it distinguishes the forced, the
natural, the chosen, the compatible, and the external. Therefore a
mature theory must not only build objects but also classify the
strength of the connection of each construction with the original
principles.*

This second role is the subject of the chapter. The filter adds no new
objects to the volume; it brings order into what has already been
built—separating what *follows* from the starting points from what is
merely *compatible* with them, what is *chosen* among possibilities,
what is *accepted* from outside, and what *remains open*. Without such a
filter, a theory rich in constructions imperceptibly slides into
overstatement: every successful model begins to sound like a proved
truth. The filter stops this sliding.

#### The Plan of the Chapter

The chapter is arranged as follows. First, the two scales of strength by
which ToS assesses its results: the scale of *derivation strength*
(§ 6.2) and the scale of *IF-conditions* (§ 6.3). Then an analysis of
the filter itself as an E/R/R system (§ 6.4). Then the application of
the filter to the *mathematical* corpus of the volume (§ 6.5): what in it
is proved, what is accepted, what is chosen. Then the two sides of the
filter: what $P4$ *cuts off* (§ 6.6) and what it *keeps* (§ 6.7). Then
an honest catalog of what is *open* (§ 6.8). And finally, the summary of
Part IV and the place of the volume in the landscape of foundations
(§ 6.9).

### Derivation Strength: Five Grades

*From the volume — [chapter 4.6, this section](<math/Volume/04 Process Real Numbers/06 P4 as a Filter.md#derivation-strength-five-grades>).*

#### What a Scale Is For

To say of a result “it is proved” is not enough—one must say *to what
extent* it is connected with the original starting points. One thing is
a statement that follows from $P1$–$P4$ by pure algebra, without a
single choice. Another is a statement true *under* some additional
assumption. A third is a statement merely *compatible* with the starting
points but not forced by them. These cases must not be conflated, and
ToS distinguishes them by a formal scale.

#### Five Grades

The scale is introduced in the Rocq repository by the type
`DerivationStrength` with five values.[^16] Here they are, from the
strongest to the weakest:

| Grade | What it means |
|---|---|
| `FullyDerived` | follows from $P1$–$P4$ alone, without choices |
| `DerivedWithInput` | derived given an input parameter |
| `Constrained` | the starting points narrow it to a finite number of possibilities |
| `ConsistentWith` | compatible with the starting points but not forced by them |
| `ExternalInput` | postulated, not derived |

Precision is needed here about the *material* of the scale. In the file
itself this scale is applied first of all to the results of the *future
physical layer*—not to the mathematics of the present volume. The file
classifies physical results: some are marked `FullyDerived` (three of
them, by its count), others `DerivedWithInput` (two), `Constrained`
(two), `ConsistentWith` (one); in total, eight classified results (the
theorem `total_classified`). These results themselves are the subject of
physics; what matters here is *the scale itself*, which we will
take as an instrument, not their nature.

#### A Documented Meta-Audit, Not a Scanner

The status of this file must be stated plainly, so that no false
impression arises. `ProcessAxiomAudit.v` is *not* an automatic
dependency crawler that itself scans the repository and labels each
theorem. It is a *documented* meta-audit: the strength labeling was
entered by the author on the basis of the results of the command
`Print Assumptions`, run separately for each theorem. The file *records*
the conclusion of this audit as a set of definitions and checkable
lemmas (for example, `fully_derived_strongest`), but by itself it
*scans* nothing.

The file carries the same reservation about the *axiom price*. Six key
results are gathered in it into one proof object—`key_results_hold`—and
at every build the `Print Assumptions` command answers about it: “Closed
under the global context”—there are no assumptions. About the whole
formalization the file speaks in a comment: two logical assumptions are
at work—`classic`, that is, $L3$, and `L4_witness`, the law of
sufficient reason, which enters the theorems of nine files, not counting
the axiom file; the axioms of choice, infinity, univalence, and
functional extensionality are not used. This is a *documented* statement
about the audit; it is verified by a complete run of `Print Assumptions`
over all theorems, not by the file itself.

### IF-Conditions: Forced / Natural / Chosen

*From the volume — [chapter 4.6, this section](<math/Volume/04 Process Real Numbers/06 P4 as a Filter.md#if-conditions-forced--natural--chosen>).*

#### The Second Scale

The scale of derivation strength answers the question “how closely is
the result connected with the starting points.” The second scale
refines the first from another side: it asks *what kind* of condition
stands *before* the result. This scale—the type `IFStrength`—is
introduced in a separate file[^17] and has three values: `Forced`
(follows from $P1$–$P4$ without choice), `Natural` (the simplest,
generic case, but not forced), and `Chosen` (a definite choice among
several possibilities).

#### “Follows” versus “Is Compatible”

The distinction that the two scales draw together is the fundamental
distinction of a mature theory: between “$X$ *follows* from the starting
points” and “$X$ is *compatible* with the starting points.” The first
means: having accepted the starting points, one cannot reject $X$. The
second means only: $X$ can be accepted without falling into
contradiction with the starting points—but it can also be left
unaccepted. A theory that does not distinguish these two passes off
compatibility as derivability and thereby overstates its strength.

And here the file is honest in its *count*. Of the twelve derivations
analyzed in it, four turned out `Forced`, five `Natural`, three `Chosen`
(the lemmas `derivation_count_forced`, `derivation_count_natural`,
`derivation_count_chosen`). *Not everything is derived*—and this is said
plainly, with a number.

#### “Not Everything Is Derived” as Honesty

The acknowledgment that only a third of the derivations are `Forced`,
and the rest `Natural` or `Chosen`, is the *maturity* of the theory, not
its weakness. A theory in which everything is `Forced` is either trivial
or dishonest: it either asserts nothing substantive or passes off its
choices as necessities. The strength of a theory lies in knowing exactly
and naming plainly what is forced, what is natural, and what is
chosen—not in declaring everything forced. The two scales of ToS serve
precisely this knowledge.

### The Filter on the Mathematics of the Volume

*From the volume — [chapter 4.6, this section](<math/Volume/04 Process Real Numbers/06 P4 as a Filter.md#the-filter-on-the-mathematics-of-the-volume>).*

#### An Author’s Retrospective, Not a Coq Table

In the meta-files themselves the scales are applied first of all to the
results of the future physical layer. In this chapter we use the same
scales as a *retrospective instrument* for the mathematical corpus of
the volume. This is the *author’s* classification of results already
proved, not a separate Coq table automatically labeling Parts II–IV.
The repository has no file that would list the mathematical theorems of
the volume with their strength statuses; the labeling below was derived
by the author from the chapters themselves and from their axiom price,
checkable by the command `Print Assumptions`.

#### Two Independent Axes

The labeling is best carried out along *two* axes, for they are
connected but do not coincide. The first axis is the *axiom price*: how
many and which logical axioms stand behind the result (zero; one, $L3$;
two, $L3$ and $L4$). The second axis is the *type of inferential
strength*: whether the result is forced by the starting points or is a
choice of representation. A low axiom price is not the same as full
derivability: a result can be constructive (zero axioms) and at the same
time rest on a *choice* of model; and vice versa. A zero axiom price
speaks of the *purity* of the proof within the chosen formalization;
`FullyDerived` speaks of the *strength* of the connection of the result
with the starting points. These are different judgments.

#### A Slice of the Mathematical Results

Let us apply both axes to the key results of Parts II–IV.

| Status | Mathematical results of the volume |
|---|---|
| 0 axioms, constructively | the countability of $ℚ^{+}$ via the Calkin–Wilf tree (Chapter III.3, `Countability_Q.v`); the irrationality of $\sqrt{2}$ constructively, without $L3$ (Chapter III.4, `Sqrt2Irrational.v`); the basic process constructions `RealProcess`/`is_Cauchy`/`process_equiv` (`ProcessCore.v`); the uncountability of processes of the unit interval relative to regular enumerations (Chapter 4.4, `ShrinkingIntervals_ERR.v`) |
| $L3 + L4$ | the Cantor–Bendixson dichotomy for closed collections of binary processes (Chapter 4.5; $L4$ in the countable union) |
| Choice of model or representation | the binary model $2^{ℕ}$ versus the Cauchy model (Chapter 4.5); the choice of a class representative, the registration of the unit (Chapter II.1), the encoding format |

This slice is honest in both directions. On the one hand, the core of
the volume stands *cheaply* and *firmly*: the countability of the
rationals and the irrationality of $\sqrt{2}$ cost not a single axiom
and are proved constructively; so is process arithmetic; and the
uncountability of the processes of the interval is proved without
assumptions as well. On the other hand, the dichotomy of Part IV rests
on logical axioms—on $L3$ and $L4$—and this
must be named, not hidden. And finally, a number of forks are a
*choice*, not a derivation: which model of the continuum, which
representative of a class, from which number to count—here ToS chooses
deliberately, and this choice is the role `Chosen`, not `Forced`.

### What $P4$ Cuts Off

*From the volume — [chapter 4.6, this section](<math/Volume/04 Process Real Numbers/06 P4 as a Filter.md#what-p4-cuts-off>).*

#### Completed Infinity as the Primary Carrier

The main thing that $P4$ cuts off is *completed infinity* as the
original ontological carrier. It cuts off the *postulate* of a ready
infinite set as an actual object given all at once—not the axiom of
infinity as an entry in the Rocq language (the type `nat` and function
types are legitimate types of the language, § 4.1). Where the classics
take the completed number line, the completed set of all naturals, the
uncountable set of points—there $P4$ does not admit the original object
and requires a process. Part IV carried out this cutting off
retrospectively on five examples (§ 6.1): each time a completed object
was replaced by a process carrier.

#### Impredicative Completed-Set Constructions—as Carriers

One must be more careful with impredicativity. It would be wrong to say
that $P4$ “cuts off impredicativity in general”: the logical level
Prop in Rocq itself carries impredicative features, and many files of
the volume work at this level (the perfect kernel of § 4.5 is a
Prop-valued witness). $P4$ does not rule out Prop as a logical level.
What $P4$ cuts off is the turning of impredicatively given collections
into *primary ontological objects* of analysis: defining a real number
or the continuum through a collection that quantifies over itself as a
ready object. The logical instrument Prop remains; only its ontological
translation into a completed carrier-object is ruled out.

#### The External Axiom of Choice—but Not the Law of Witnessing

And separately—about the Axiom of Choice, for here it is easiest to say
too much. $P4$ does not use the external set-theoretic *Axiom of
Choice* as an ontological principle of building objects: in the process
ontology there is no act of simultaneous choice over a completed family
of sets. But it would be inexact to say “there is no choice at all.”
ToS has $L4$—the law of sufficient reason, `L4_witness` in the
formalization—and it performs work *resembling* choice, but at the
level of witnesses: from a proof of existence it extracts a concrete
witness. In Chapter 4.5 this law works directly—in the countable union
of enumerable families (`countable_union_enum`) it extracts for each
class its enumerator. Therefore the correct formula is not “there is no
choice” but this: *there is no external ZFC axiom of choice; there is a
local law of witnessing, $L4$, within ToS*—choice-like in technical
strength, but not set-theoretic in substance.

### What $P4$ Keeps

*From the volume — [chapter 4.6, this section](<math/Volume/04 Process Real Numbers/06 P4 as a Filter.md#what-p4-keeps>).*

#### A Retrospective Table of What Has Been Built

Cutting off is matched by preserving. And here it is important to
name directly *what has been built or justified over five chapters* on
process carriers, rather than repeat the discussion of Chapter 4.1 about
*why* $P4$ admits this or that. Let us gather this into a table of the
process forms built or justified in Chapters 4.1–4.5.

| Classical subject | What $P4$ keeps (process form) |
|---|---|
| infinity | a process of generation, never completed, finite at every moment |
| real number | a Cauchy process—`RealProcess`, a convergent sequence of rational approximations |
| point | a setoid class of equivalent representatives (by `process_equiv`) |
| uncountability | the impossibility for a regular traversal to cover all classes |
| continuum | the dichotomy of closed binary collections (enumerable or perfect) |

This is the answer to the original alarm of Part IV. Analysis is not
lost—it has received a process corpus: number, point, limit,
derivative, integral, uncountability, continuum—all this is in the
volume, but with a process carrier instead of a completed one. $P4$
keeps mathematics; it only changes *what* it is made *of*.

### What Remains Open

*From the volume — [chapter 4.6, this section](<math/Volume/04 Process Real Numbers/06 P4 as a Filter.md#what-remains-open>).*

#### A Working Map, Not a Repository File

The maturity of a theory is visible also in its naming plainly what has
*not been done*. Below is the working numbering of a backlog of
$F$-tasks. These are *not* names of Coq theorems and not a repository
file: this is a map of open formalization tasks, derived from the
previous chapters of the volume and compiled by the author. (The code of
the $P4$ program has its own catalog of what is open—the file
`ProcessOpenQuestions.v`, “what remains”; but its items are physical,
and its own honest final assessment is given for the physical layer.
Here, by contrast, the subject is the mathematical tasks of the present
volume.)

#### Open Problems of the Mathematics of the Volume

The main open problems are these.

*The quotient type of points is not built* ($F$-10). The point rests on
the setoid reading—a class by `process_equiv`; a genuine quotient type,
in which equivalent processes are one term, does not exist in the
repository. Both the metric and the topology on classes stand on it.

*A full enumeration of $ℚ$* ($F$-17). The Calkin–Wilf tree enumerates
only the *positive* rationals; a full bijection $ℕ\leftrightarrowℚ$
with sign and zero is a standard extension not secured by a theorem.

*A bridge between the models* ($F$-19). The reals as Cauchy processes
(Chapters 4.2–4.4) and the continuum as $2^{ℕ}$ (Chapter 4.5) live in
*different* models; a full translation between them—$2^{ℕ}\leftrightarrow
[0,1]$—does not exist in the code: only the direct `bin_to_real` is formalized (Chapter 4.5).

*The derivation $L1\wedge L5\Rightarrow P4$* ($F$-18). The derivation of
the principle $P4$ itself from the laws is carried out in the volume *in
substance*, not by machine: in the code $P4$ stands as an independent
predicate, without a formal chain from the laws.

This catalog is a map of the way, not an admission of failure. Each
problem is named because it *can* be named exactly: it follows from what
has already been built and awaits formalization.

**Formalization of the subtopic:** [[math/db/src/analysis/Sqrt2Irrational.v.md|Sqrt2Irrational.v]] · [[math/db/src/Countability_Q.v.md|Countability_Q.v]] · [[math/db/src/CountabilityQValues.v.md|CountabilityQValues.v]] · [[math/db/src/foundation/P4CompletedInfinity.v.md|P4CompletedInfinity.v]] · [[math/db/src/process/ProcessArithmetic.v.md|ProcessArithmetic.v]] · [[math/db/src/process/ProcessAxiomAudit.v.md|ProcessAxiomAudit.v]] · [[math/db/src/process/ProcessBinReal.v.md|ProcessBinReal.v]] · [[math/db/src/process/ProcessCore.v.md|ProcessCore.v]] · [[math/db/src/process/ProcessDerivedVsConsistent.v.md|ProcessDerivedVsConsistent.v]] · [[math/db/src/process/ProcessOpenQuestions.v.md|ProcessOpenQuestions.v]] · [[math/db/src/process/ProcessUncountable.v.md|ProcessUncountable.v]] · [[math/db/src/ProcessContinuumHypothesis.v.md|ProcessContinuumHypothesis.v]] · and 6 more in the [[math/db/finite-actuality|formalization database]]

## The finitization boundary: a terminating process and its role-limit

### The Terminating Process and Its Role-Limit

*From the volume — [chapter 20.1, this section](<math/Volume/20 Final Synthesis/01 Finitization Boundary.md#the-terminating-process-and-its-role-limit>).*

Take any object given by a *rule of generation*—a sequence of rational approximations, a step taking a state to the next. By the principle P4 such an object is a *process*, and at each finite stage it gives a finitely actual result—a rational number, an Element. The question that divides everything is one: *does the process close*?

**A terminating process** closes in finitely many steps. Its terminus is an Element: the rational value at which the process arrives and stops. Here the Element is not a primary category but precisely the *terminus* of a terminated process; the process is primary, the Element derived.

**A non-terminating process** provably does not close. It has no terminus-Element; its “value” remains a *role-limit*—a role that the process approaches but that no finite stage fills with an Element. It is important to name this directly: the role-limit is a *positive* object (a non-terminating process), not “the absence of an Element.” To define it through a lack is a category mistake; it is a process that does not close.

*In each instance analyzed, one of the two sides is proved*—either a finite terminus-Element is presented, or it is proved that there can be no terminus (a role-limit). We do not assert a universal algorithm deciding this dichotomy *for all* processes: “there is nothing between them” means not a general decider but the absence of a third *status* once a concrete instance has already been classified.

Hence one spurious question falls away at once. “Is $X$ infinite?”, “Is $X$ irrational?”—in the P4 ontology these are not primary questions. $X$ *is* a process; of a process it is meaningful to ask only whether it closes. The “irrationality” of $\sqrt2$ is neither a defect nor a property of a ready object but the correct P4 status of a process of approximations: it does not terminate in an Element. The statement of the impossibility of a rational value is a proof precisely of *non-termination*, not of a “flaw.”

### One Boundary—Many Areas

*From the volume — [chapter 20.1, this section](<math/Volume/20 Final Synthesis/01 Finitization Boundary.md#one-boundarymany-areas>).*

The strength of the observation is that one and the same line runs through areas that look incompatible. Each has its own *criterion of termination*, but the form of the division is one—a dichotomy without a middle.

| **Area** | **Element side** | **Role-limit side** |
|---|---|---|
| Kinematics of rotations | finite order (a closed group) | aperiodic rotation ($\sqrt2,\sqrt3$) |
| Rational information | probability is rational | amplitude normalization ($\sqrt2$) |
| Higher dimension | orders $\{1,2,3,4,6\}$ | icosahedron, order 5 ($\sqrt5$) |
| Operator limit | finite-dimensional operators | canonical commutator |
| Spectrum | discrete (enumerable) | continuum (a perfect subset) |
| Continuum | rational approximations | the process $\sqrt2$, the whole interval |

The kinematics of finite rotations gives the purest case. A rational *orthogonal* rotation of the plane of finite order—that is, a rational point $(\cos\theta,\sin\theta)\inℚ^2$ on the circle that returns to the initial one after finitely many repetitions—turns out to be exactly one of four: the identity, the half-turn, and the two quarter-turns[^18]. Every other rational rotation *does not close*—for example, the rotation corresponding to the $3$–$4$–$5$ triangle never returns to the start. It closes or it does not—and nothing in between.

The same boundary in *rational quantum information*[^19] runs along the rule of passage from amplitude to probability: the “irrational” normalization lives only in the unobservable layer of amplitudes, while the observable quantity—probability—remains a rational Element. In the operator area the finite-dimensional analogue of the canonical commutator $[A,B]=c\cdot I$ forces $c=0$: a nonzero “constant” has no finite realization and is a role-limit[^20]. And the spectral dichotomy—“the spectrum is discrete or continuous, and there is no intermediate cardinality”[^21]—is *not* a separate fact but the same “there is nothing between them.” The finitization boundary *is* a dichotomy, everywhere; its spectral guise is only the sharpest form.

### The Finitization Boundary Is the Boundary of Constructivity

*From the volume — [chapter 20.1, this section](<math/Volume/20 Final Synthesis/01 Finitization Boundary.md#the-finitization-boundary-is-the-boundary-of-constructivity>).*

Now the main point. Let us look not at the content of the demarcations but at their *axiom price*.

All the listed results of the Element side—the finite orders of rotations, rational probabilities, the crystallographic restriction, the operator no-go—are proved *without axioms*. The very *non-termination* of the role-limit is constructive too: the impossibility of a rational terminus for $\sqrt2,\sqrt3,\sqrt5$ is proved without classical choice. The classical axiom price appears not with the role-limit as a process but where the talk is of a *completed* continuum object: the spectral dichotomy and the dichotomy of closed collections of processes, in the current formalization, *inherit* the Law of Excluded Middle ($L3$) and the associated witness parameter[^22]. The uncountability of the interval itself is proved without assumptions.

This is no accident.

*The Law of Excluded Middle is needed for talk of a *completed* continuum—of a perfect subset, of an uncountable set as a ready object. The Element side is constructive; so is the non-termination of the role-limit as a process. The classical layer enters only with the *completed* form of the infinite.*

Hence the working map: in the instances considered, the finitization boundary coincides with the boundary of *axiom price*. One and the same line divides ontology (Element / role-limit), logic (constructive / requiring $L3$ in completed form), and spectrum (discrete / continuous)—but this is a synthetic map by instances, not a proved identity. The demarcation that gathers the instances of the Element side into one statement turns out itself to be *zero-axiom*[^23]—and its own axiom status is testimony to the principle: it is constructive precisely because it gathers only the Element side.

Let us also specify the reverse side. Even where external programs see “indeterminism”—non-completion, the openness of the future—our role-limit side remains constructive, *if* it is formulated as a non-terminating process rather than as a ready continuum[^24]. The Law of Excluded Middle is required not for non-termination as such, but for talk of a *completed* infinite object—which P4 does not have.

## Finitization without truncation

### The Granular Floor

*From the volume — [chapter 20.2, this section](<math/Volume/20 Final Synthesis/02 Finitization without Cutoff.md#the-granular-floor>).*

Take the role-limit $\sqrt D$ for a natural $D>0$ that is *not* a perfect square (a non-terminating process)[^25]. Its approximations are rational numbers $p/q$ (with denominator $q\ge 1$), and each of them is a finitely actual Element. Let us ask about the *square error*: how far $(p/q)^2$ lies from $D$.

It is convenient to measure this error by an integer. Let

$$
g(p,q)\;=\;q^2 D - p^2 \;\in\; ℤ.
$$

This is an *integer*—a combination of integers from the integer coordinates of the approximation. And here termination is at work: *$g(p,q)$ never becomes zero*. For $g=0$ would mean $q^2 D = p^2$, that is, $(p/q)^2 = D$—and that is precisely the rational value of the process $\sqrt D$, its termination in an Element. For a non-square $D$ there is no such termination; hence $g(p,q)\neq 0$[^26]. And a nonzero integer is at least one in absolute value:

$$
|g(p,q)| \;=\; |q^2 D - p^2| \;\ge\; 1.
$$

*This is the granular floor.* The square error[^27] $\bigl|D - (p/q)^2\bigr| = |g(p,q)|/q^2$ cannot be less than $1/q^2$: between a rational square and the non-square $D$ there always lies an integer “gap” at least one wide.

It is essential that this floor is neither a postulate nor an additional assumption about the grain of the world. It is a *consequence of the non-termination* of $\sqrt D$: precisely because the process does not close into an Element, the integer gap $g$ does not become zero. The number that in the previous chapter locked rotations and symmetries here locks precision: it does not let the square of a rational approximation coincide with $D$, and the gap does not collapse at any stage.

### Bounded Resolution versus the Unbounded Process

*From the volume — [chapter 20.2, this section](<math/Volume/20 Final Synthesis/02 Finitization without Cutoff.md#bounded-resolution-versus-the-unbounded-process>).*

The floor $1/q^2$ depends on the denominator $q$—on the “resolution” of the approximation. Here lies the whole difference between a cutoff and a process.

**Bounded resolution.** Let a theory admit only denominators $q\le Q$—a finite grain is imposed, an upper bound on precision. Then $q\le Q$ implies $1/q^2 \ge 1/Q^2$, and therefore *every* approximation of the theory has the error

$$
\bigl|D - (p/q)^2\bigr| \;\ge\; 1/q^2 \;\ge\; 1/Q^2.
$$

The deviation from the role-limit does not go below the fixed quantity $1/Q^2$, and no admissible approximation defeats this quantity[^28]. A cutoff leaves a *non-collapsing* gap—a fixed bottom.

**The unbounded process.** Our role-limit side introduces no grain: the denominator is a quantity of the process, bounded above by nothing. And then the bottom *is beaten*—this is ensured by the *Pell process*: for a positive non-square $D$ the equation $p^2-Dq^2=1$ has solutions with arbitrarily large $q$, for which the integer gap is minimal, $|g(p,q)|=1$, and hence the error is exactly $1/q^2 < 1/Q^2$[^29]. The process descends below any bottom given in advance.

*Bounded resolution gets stuck above the floor $1/Q^2$; the unbounded process beats this floor and drives the error toward zero, without reaching zero at any stage.* The first is a cutoff; the second is a role-limit.

This clarifies the ontological status of the role-limit. It is approached by rational Elements *arbitrarily precisely*—the error has no positive bottom—but it is *not reached* at any stage, for the integer gap is never zero. This is the non-terminating process in exact form: improvable everywhere, completed nowhere. The finite actuality of each stage (a rational approximation) gets along perfectly well with the absence of a smallest grain.

### Finitization Is Not a Cutoff

*From the volume — [chapter 20.2, this section](<math/Volume/20 Final Synthesis/02 Finitization without Cutoff.md#finitization-is-not-a-cutoff>).*

Now let us assemble the verdict. Two stances that are easy to confuse are separated once and for all by the numerical dichotomy.

*Finite actuality* (P4) requires that every actualized stage of a process be a finite rational Element. *A finite substrate* is a stance of another kind: a smallest grain, bounded resolution $q\le Q$, a cutoff of the world from below. The previous section showed that these are not the same: the unbounded process (P4) beats any floor, whereas a finite substrate holds a non-collapsing gap $1/Q^2$. P4 gives the first and does not imply the second.

*From “amplitudes are processes” it does not follow that “the substrate is granular.” To obtain a cutoff, a separate assumption about a smallest grain is needed—an assumption that P4 does not make.*

Hence an honest summary for the application to physics[^30]. Programs that cut the world off from below with a finite resolution—models introducing a finite rational resolution (a maximal denominator $q\le Q$)—by their very stance predict a fixed deviation from the continuum description: the floor $1/Q^2$, which experiment, descending to smaller gaps, refutes in principle[^31]. The ℚ-view predicts *zero* such deviation: its error beats any floor. For quantities representable by such role-limits, it coincides with the continuum description.

Therefore the contribution here is not a prediction but a *demarcation*. The ℚ-ontology of process is empirically indistinguishable from ordinary mechanics; it differs from the programs that introduce a finite substrate—and this distinguishability is provable: they predict a non-collapsing floor, and it does not. Non-termination as the openness of a process (the future is not predetermined, the digit has not yet been issued) is, on our side, compatible with the ordinary predictions[^32]; a finite substrate is not.

## Build, hold as scaffolding, name

### Three Classes: To Construct, to Hold as Scaffolding, to Name

*From the volume — [chapter 20.4, this section](<math/Volume/20 Final Synthesis/04 Construct or Name.md#three-classes-to-construct-to-hold-as-scaffolding-to-name>).*

Every construction *in the chapter’s registry* receives exactly one of three statuses[^33].

**Element core (constructs).** There is a process witness, 0 choice. The theory *constructs* the object; it is actualized at each finite stage. This is a terminating process or a directly presentable construction.

**role-limit instrument (holds as scaffolding).** A classical principle is needed—choice, an ultrafilter, or the Law of Excluded Middle (these are *different* levels of price), but the construction is *conservative*—in the corresponding metatheoretical sense: for standard statements of the language under consideration, a standard consequence obtained through it has a standard proof (Nelson). Hence the scaffolding is *removable* and at the same time *delivers* an Element consequence. The free ultrafilter, the field $^{*}ℝ$ (Part XIX).

**illusory (names).** Choice is needed, there is *no* witness, and it is *not* removable scaffolding—it delivers neither an Element witness nor removable formwork for the class of Element results under consideration (although in ZFC itself it may have consequences). The Hamel basis, the Vitali set, a well-ordering of $ℝ$, Banach–Tarski.

*The key distinction constructing $/$ naming: scaffolding is **removable and delivers something**; a phantom delivers neither an Element witness nor removable formwork—although in ZFC itself it may have consequences.*

In the registry of set-theoretic assumptions, the power set and choice are assigned to the same role-limit side[^34]—that is, the very ladder on which the phantoms live is marked as the side of scaffolding, not of the Element.

### What the Volume Constructs

*From the volume — [chapter 20.4, this section](<math/Volume/20 Final Synthesis/04 Construct or Name.md#what-the-volume-constructs>).*

The main thing is positive: most of the volume is *Element core*, built with a process witness. Let us go through the volume.

- A number is a position-role, $\sqrt2$ is a process of approximations, not a ready point (Part III)[^35];
- $ℝ$ is a Cauchy process, not a completed object (Part IV and beyond);
- the Galois group of $ℚ[\sqrt2,\sqrt3]$ is a process-tower of extensions with four distinct automorphisms (Part XI)[^36];
- a manifold is a process of charts (Part XII);
- the Riemann Hypothesis is a fixed point of the reflection of the critical strip (Part XIII), *structurally*: the reflection itself is an isometry, not a contraction[^37];
- computation is finitization; halting is a role-limit (the part on computation)[^38];
- a function is a process, not a ready graph (Part XVI);
- the calculus of the nonstandard is the shadow $\mathrm{st}$ over germs (Part XIX)[^39].

Each item has a checked Element fragment or a structural anchor in its part—but not each is a full classical theorem in the traditional sense (for the Riemann Hypothesis this is a *structural* fragment, not a proof of RH). This is the main body of the volume: not *named* but **constructed**.

### What the Volume Merely Names; the Flagship Banach–Tarski

*From the volume — [chapter 20.4, this section](<math/Volume/20 Final Synthesis/04 Construct or Name.md#what-the-volume-merely-names-the-flagship-banachtarski>).*

Now the side “names.” The Hamel basis, the Vitali set, a well-ordering of $ℝ$—each requires full choice, has no definable witness (the classical AC-dependence is *cited*, not reproved), and does not serve as removable formwork: it delivers no Element witness. Their phantomness, moreover, is *of different types*: Vitali and Banach–Tarski break the measuring referent; the Hamel basis has no canonical process witness; a well-ordering of $ℝ$ sets an order made by choice, without an Element procedure. The theory *places* them as artifacts of the chosen set theory—it removes the claim to an Element referent, which means “there is no describable, Element-measurable witness,” not “false in ZFC.”

The flagship is the only illusory construction with a proved theorem. The Banach–Tarski paradox *claims*: a ball is cut into finitely many pieces and reassembled by rigid motions into *two* balls. If a nonzero, motion-invariant, finitely additive Element measure were defined *on all the pieces of the decomposition*, the doubling would give $\mu=\mu+\mu$, whence $\mu=0$—a contradiction[^40]. Hence the pieces have no Element referent *as measurable geometric pieces*—that is *why* the paradox is illusory on the Element side. Honestly: we do **not** claim “Banach–Tarski is false in ZFC” (in ZFC$+$AC it is a theorem); the dispelling takes place at the level of the referent.

*This verdict was already at work in the nonstandard part (Chapter 6 of Part XIX, the registry of constructions “beyond the boundary”); here it is a **volume-wide** sorting: removable scaffolding versus phantom, over everything the volume has produced.*

**Formalization of the subtopic:** [[math/db/src/foundation/ZFCAxiomLedger.v.md|ZFCAxiomLedger.v]]

## The process reading of mathematics: the object becomes a process

### One Move: The Object Becomes a Process

*From the volume — [chapter 20.5, this section](<math/Volume/20 Final Synthesis/05 Map of Volume II Everything Is a Process.md#one-move-the-object-becomes-a-process>).*

Let us name the move directly, once. Classically an object is a *completed thing*: a number is a point on the line, a set is an assembled whole, a function is a ready graph. The principle P4 does not admit this: there is no completed infinity; only finite stages are actual. Hence every object *of this chapter’s map* to which classical mathematics addresses the question “is it infinite? irrational? uncountable?” is read differently: it *is* a process, and the process question becomes primary—is there a finite terminus, what witness has been presented, where does the boundary of the role run.

Made once—in Part III for number, in Part IV for the principle—this move is not repeated anew afterward but *spreads*. A number becomes a position-role; $\sqrt2$, a process of approximations whose “irrationality” is not a flaw but the correct P4 status: non-termination. From that moment on every subsequent object of the volume enters already as a process—and the task of a part is only to present its process witness.

### The Map of the Volume

*From the volume — [chapter 20.5, this section](<math/Volume/20 Final Synthesis/05 Map of Volume II Everything Is a Process.md#the-map-of-the-volume>).*

One and the same replacement—a ready object by a process—has run through the whole volume. Let us gather it into a map[^41].

| **Part** | **Classically (a ready object)** | **As a process (ToS)** |
|---|---|---|
| III | number; $\sqrt2$ as a point | position-role; $\sqrt2$ is a non-terminating process of approximations |
| IV–VI | $ℝ$ as a completed set | a Cauchy process; uncountability is a rule about processes, not a property of a set |
| X | set through choice | structural order without the Axiom of Choice |
| XI | $\overline{ℚ}$ as a completed wall | an ascending process-tower; Galois $ℚ[\sqrt2,\sqrt3]$—the group $V_4$ |
| XII | manifold as a point set | a process of charts and gluings |
| XIII | zeta zeros as ready points | RH is a fixed point of the reflection (*a structural fragment*, not a proof of RH) |
| XIV | category as a ready abstraction | categories and functors are a process organization of roles and morphisms |
| XV | algorithm; decidability | computation is finitization; halting is a role-limit |
| XVI | function as a ready graph | a process of observing values |
| XVIII | hierarchy as completed levels | ascending levels as a process (no maximal stage) |
| XIX | hyperreals as numbers | $\delta$ is a process; $^{*}ℝ$ is role-limit garb over germs |

Eleven rows—eleven domains, one replacement. The left column is the completed object that classical mathematics looks at as a thing; the right is the same object as a process, finitely actual at each stage and marked by the finitization boundary.

### One Ontology—Many Faces

*From the volume — [chapter 20.5, this section](<math/Volume/20 Final Synthesis/05 Map of Volume II Everything Is a Process.md#one-ontologymany-faces>).*

The map reads not as a list but as *one* statement. These are not eleven reframings that happen to be similar but one ontology refracted by domains: everywhere a *process* in place of a completed thing. Geometry, number theory, algebra, and analysis spoke of one thing in different languages.

And this ontology joins the two other unities of the finale into one whole.

**One boundary.** In each classified instance of the map we either present a terminus-Element, or prove the impossibility of a given terminus (a role-limit), or mark the question as a horizon—we do not assert a general decider for all processes (Chapter 1). This line of finitization runs through *every* row of the map: a rational point versus $\sqrt2$, a finite order versus the icosahedron, a discrete spectrum versus a continuous one.

**One root.** The far side of the boundary is not a scattering of pathologies but *one scheme*: the undecided distinction, the anti-fixed point, the shadow of P1’s exclusion of self-membership (Part XIX). The zero divisor, uncountability, non-measurability, [[Russells Paradox|Russell’s paradox]] are different faces of this scheme (of anti-fixedness), not literally one object.

*The volume is three unities reducing to one: one ontology (process), one boundary (finitization $=$ invertibility), one root (the shadow of P1). Three aspects of one thing—mathematics under the principle P4.*

This is the level of synthesis: each of the three unities is backed by machine in instances, but their merging itself is an *observation* that organizes the volume, not a proved universal theorem. That is what we will call it.

## Three registers: proved, observation, horizon

### Three Registers of Honesty

*From the volume — [chapter 20.6, this section](<math/Volume/20 Final Synthesis/06 What Is Proven What Is Observation What Is Horizon.md#three-registers-of-honesty>).*

Every key statement of our final registry stands in exactly one of the three registers, and they must not be mixed.

**Proved** (by machine). The statement is checked by the compiler: the goal is closed, and the axioms used are visible on checking. This is the solid floor—what one can rely on without reservations.

**Observation** (synthesis). A form recurring across many machine-checked instances but not derived by one metatheorem. Each instance is solid; the *universality* of the form is a matter of interpretation. The honest word here is “observation over cases,” not “theorem.”

**Horizon** (open). Content that the volume *names* but does not reach by machine: either it requires means beyond the process core, or it has not yet been built. The horizon is not a defect but an honestly marked edge of the map.

### What Is an Observation: The Syntheses of the Volume

*From the volume — [chapter 20.6, this section](<math/Volume/20 Final Synthesis/06 What Is Proven What Is Observation What Is Horizon.md#what-is-an-observation-the-syntheses-of-the-volume>).*

Above the solid floor stand the syntheses—and their status must be named exactly. Each is backed by machine instances, but the *universality* of each is an observation, not a derived theorem.

- **The finitization boundary $=$ the boundary of constructivity** (H1). The Element side is zero-axiom, the continuum side requires L3—checked on concrete arenas (rotations, spectrum, roots)[^42]; the unity is an observation.
- **The reduction atlas** (H78): dozens of domain facts are read off one $2\times2$ matrix[^43].
- **One seed** (the P1 shadow): the far side of the boundary is generated by the anti-fixedness of $\mathrm{negb}$[^44].
- **Everything is a process** (Chapter 5): every object of the volume is relocated onto a process—an organizing ontology, checked in instances, one by observation.

*These four are not theorems about the world but **observations** on top of the proved: forms that are solid by machine in each case and one by interpretation. To call them theorems would be an overstatement; to call them empty would be unjust to the checked instances.*

### What Is a Horizon: The Open Edges

*From the volume — [chapter 20.6, this section](<math/Volume/20 Final Synthesis/06 What Is Proven What Is Observation What Is Horizon.md#what-is-a-horizon-the-open-edges>).*

And finally, the honestly named horizons—content that the volume *names* but does not reach by machine.

**The analytic zeta.** The Riemann Hypothesis is read *structurally*—as the symmetry of the reflection of the critical strip; the *analytic* content of the zeros of zeta—the proof of statements about the location of the nontrivial zeros—remains beyond the horizon and is honestly marked as unbuilt.

**Full transfer and Loeb measure.** Nonstandard analysis gave an Element core (germs, the shadow, the derivative, the integral) and an honestly marked role-limit packaging (the ultrafilter); the *full* Łoś transfer and Loeb measure in general form are the horizon.

**Navier–Stokes regularity.** It stands conditionally—on the load-bearing estimate (§ “What Is Proved: The Machine Core”); removing the condition is an open edge, not a proved result.

**Choice-requiring functional analysis.** Hahn–Banach, Tychonoff, and Baire have real Element cores (separable, countable, sequential cases), but in general form they are not built here.

*The horizon is neither a wall nor a failure. It is the edge of the constructed, named honestly: mathematically, as the uncompleted, not as the hushed-up.*

**Formalization of the subtopic:** [[math/db/src/ShrinkingIntervals_ERR.v.md|ShrinkingIntervals_ERR.v]]

## E/R/R Analysis

The E/R/R analysis of chapters 20.1, 20.2, 20.4, 20.5 and 20.6: this is their home topic — its subtopics take up most of the chapter.

### E/R/R Analysis: The Boundary as a System (chapter 20.1)

*From the volume — [chapter 20.1, this section](<math/Volume/20 Final Synthesis/01 Finitization Boundary.md#err-analysis-the-boundary-as-a-system>).*

The finitization boundary is itself a *system* in the sense of ToS, and it should be analyzed by E/R/R. Epistemically we went from the observed demarcations (Elements) to their common form (Rules); ontologically the structure is generated in the reverse, generating order: Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** The holding rule is the *criterion of termination*: does the process close in finitely many steps? This rule stands one level above the objects themselves and sorts them. Adjoining it is the *form* of the sorting—a dichotomy without a middle: it closes *or* it does not; there is no third. In separate areas the criterion is concrete (the return of an orbit, the integrality of the trace, the enumerability of the spectrum), but the form is one.

**Roles (L4).** Two roles that every object plays: a *terminating process* (its terminus is an Element) and a *non-terminating process* (a role-limit, outside the finitely actual). The positions are grounded by structure: the role of an object is defined not by its “nature” but by whether the rule closes it—that is, by its relation to the Rules.

**Elements (L1 + P4).** The bearers are the rational approximations that the process gives at each finite stage, and the termini of terminating processes. Actualization under P4 is *finite*: only finite approximations are actual; where the “value” is a completed limit (the role-limit side), it is *not* actualized as an Element—only the stages are actual. This is what gives all objects their processual character.

**Well-formedness check.** Each object falls into exactly one role (it closes or it does not), and there is no third category; no component is assigned to two at once. Self-application, which P1 rules out, does not arise: the rule of sorting stands one level above the objects it sorts; it does not sort itself as an object.

**What the analysis yields.** First, it shows that “is $X$ infinite” is a confusion of categories: it demands that a role-limit be an Element-object, whereas $X$ is a process. Second, it explains the coincidence with the boundary of constructivity: the Element side is generated by a terminating rule and is therefore constructive; the role-limit side is a non-terminating process, and only talk of its *completed* limit brings in the classical axiom.

Thus the line begun in Part III by number-as-process and continued in Part IV by the principle P4 closes here as a single boundary—and in the following chapters it already works as a ready divider between the constructive core and the honestly marked remainder.

### E/R/R Analysis: The Floor as a System (chapter 20.2)

*From the volume — [chapter 20.2, this section](<math/Volume/20 Final Synthesis/02 Finitization without Cutoff.md#err-analysis-the-floor-as-a-system>).*

The granular floor is itself a *system* in the sense of ToS, and it should be analyzed by E/R/R. Epistemically we went from the observed approximations (Elements) to their numerical law (Rules); ontologically the structure is generated in the reverse, generating order: Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** The holding rule is the *criterion of termination of the root*: the integer gap $g(p,q)=q^2D-p^2$ becomes zero if and only if $\sqrt D$ terminates in an Element, that is, when $D$ is a perfect square. For a role-limit the gap is not zero, whence $|g|\ge 1$—the floor. The second layer of the rule is sorting by *resolution*: whether it is bounded ($q\le Q$) or not. These two rules stand above the approximations themselves and set their status.

**Roles (L4).** Two roles played by a configuration of approximation: the *configuration of bounded resolution* (an Element stuck above the floor $1/Q^2$—the cutoff side) and the *unbounded process* (a role-limit that beats every floor). The positions are grounded by structure: the role is defined not by the “nature” of the number but by whether the resolution is bounded by a rule—that is, by its relation to the Rules.

**Elements (L1 + P4).** The bearers are the integer gap $g(p,q)$ and the rational approximations $p/q$ that the process gives at each finite stage. Actualization under P4 is finite: only the stages and their integer gaps are actual; $\sqrt D$ itself as a completed limit is *not* actualized as an Element—only the approximations are actual. That is exactly why the error has no positive bottom, yet does not reach zero either.

**Well-formedness check.** Once the mode of resolution is fixed, each configuration is classified unambiguously (the resolution is bounded or not); no component is assigned to two at once. There is no self-application, which P1 rules out: the rule about resolution stands one level above the approximations it sorts and does not sort itself as an approximation.

**What the analysis yields.** First, it shows that “is there a smallest grain?” and “is the world cut off from below?” are the same confusion of categories as “is $\sqrt2$ a completed number”: they demand that an unbounded process be a bounded substrate-object. Second, it names the source of the demarcation: the floor is positive precisely because the root does not terminate—that is, granular deviation is a theorem about numbers, and it is precisely its absence that distinguishes the unbounded process from a finite substrate.

Thus the role-limit side, outlined in the previous chapter, receives an exact form here: it is an *unbounded* process, not a cutoff. The finite actuality of a stage and the finiteness of the substrate are different stances, and number separates them; from here on the present work uses this distinction as ready, separating process non-termination from any assumption about a smallest grain.

### E/R/R Analysis: The Verdict as a System (chapter 20.4)

*From the volume — [chapter 20.4, this section](<math/Volume/20 Final Synthesis/04 Construct or Name.md#err-analysis-the-verdict-as-a-system>).*

The verdict itself is a *system* in the sense of ToS; let us analyze it by E/R/R in the generating order Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** The holding rule is the three-valued verdict {Element core / role-limit / illusory} by the criterion “construct or name”: is there a process witness; is the scaffolding removable, and does it deliver; neither the one nor the other. The flagship rule: $\mu=2\mu\Rightarrow\mu=0$.

**Roles (L4).** Status-of-construction, status-of-scaffolding, status-of-name—three roles of each construction; the role-diagnostics are whether choice is needed, whether there is a witness, and removability; the Element measure is the role-preservation that cuts off the phantom.

**Elements (L1 + P4).** The bearers are the concrete constructions of the volume and the $ℚ$-measure of the flagship. Under P4 the Element core (processes) and the diagnostics are actual; the illusory “objects” (the Banach–Tarski pieces, the non-measurable Vitali set) are exactly what P4 does not actualize.

**Well-formedness check.** In the chapter’s finite registry the statuses are given as disjoint—each construction receives exactly one; there are no overlaps. The verdict as a system: the “pieces” (Elements) are declared measure-preserving (Roles), but Element preservation rules this out (Rules) $\Rightarrow$ pieces without a referent $\Rightarrow$ a phantom system.

**What the analysis yields.** It separates the constructed (process) from removable scaffolding (role-limit, conservativity) and from the named phantom (the illusory)—over the whole volume, with one anchor theorem. And it shows where the ontological seam of the volume runs: not between the “useful” and the “useless” but between what the theory *constructs* and what it merely *names*.

The sorting is done. It remains to show the positive side as a whole: the next chapter draws a single map—every object of the volume, relocated onto processes, from number to nonstandard analysis.

### E/R/R Analysis: The Map as a System (chapter 20.5)

*From the volume — [chapter 20.5, this section](<math/Volume/20 Final Synthesis/05 Map of Volume II Everything Is a Process.md#err-analysis-the-map-as-a-system>).*

The map itself is a *system* in the sense of ToS; let us analyze it by E/R/R in the generating order Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** The holding rule is the move of relocation: every object is read as a process, and the primary question becomes a process question—is there a finite terminus, what witness has been presented, where is the boundary of the role. This rule stands above all domains and gives them a common language.

**Roles (L4).** Two roles of every object of the volume: the *completed thing* (the classical role, which P4 removes) and the *process* (the ToS role, a finitely actual bearer). Every object of the map—from number to the $\infty$-small—plays the role of a process.

**Elements (L1 + P4).** The bearers are the concrete processes $ℕ\toℚ$ of each part: the approximations of $\sqrt2$, the tower of extensions, the charts of the manifold, the stages of zeta, germs. Under P4 only finite stages and finite termini are actual; there is no completed *infinite* object-thing among the Elements (finite objects—a matrix, a graph, a rational number—of course exist).

**Well-formedness check.** Every object falls into the role of a process; the completed thing is not actualized as an Element—hence there is no double assignment. Self-application, which P1 rules out, does not arise: the rule of the map is not applied to itself as an object of the same level.

**What the analysis yields.** It shows that the diversity of the parts is only apparent: one move (object $\to$ process), one boundary, one root. The volume is not an encyclopedia of separate topics but a single ontology of process, unfolded across domains.

The positive map has been drawn. One last thing remains—an honest summary: what of all that has been said is *proved*, what is an *observation*, and what is an open *horizon*. With this the concluding chapter closes the volume.

### E/R/R Analysis and the Final Word (chapter 20.6)

*From the volume — [chapter 20.6, this section](<math/Volume/20 Final Synthesis/06 What Is Proven What Is Observation What Is Horizon.md#err-analysis-and-the-final-word>).*

The accounting itself is a *system*; let us analyze it briefly and close the volume.

**Rules (L5).** The holding rule is the sorting by reliability: proved / observation / horizon. It stands above the statements themselves and does not let one register pass for another.

**Roles (L4).** Three roles of every statement: the solid floor, the synthesis-observation, the open edge.
**Elements (L1 + P4).** The bearers are the summary theorems and theorems of the volume themselves, checkable by the compiler; under P4 only the checked is actual, and the horizon is precisely what has not yet been actualized.

**Well-formedness check.** Each statement is in one register; there is no mixing, and the self-assessment of the accounting is honest: this chapter itself stands in the register “observation and horizon,” not passing itself off as a theorem.

And—the final word. The volume has gone from number-as-process to the concluding boundary and gathered all of mathematics under one principle: P4—there is no completed infinity; only finite stages are actual. Under it a number became a position-role, the continuum a Cauchy process, the manifold charts, the structural layer of the zeros of zeta a fixed point of a reflection, computation finitization, a function observation, the infinitesimal a germ. Not a multitude of ready things but one ontology of process, refracted by domains; one boundary separating the constructed from the named; one root of the far side. The volume does not claim to have solved more than it has solved: the solid floor is machine-checked, the syntheses are named observations, the horizons horizons. But in this honesty lies its thesis: *mathematics is a process, not a warehouse of completed objects; and what can be constructed is separable from what can only be named*.

## Formalization of the Topic

32 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/finite-actuality|formalization database]].

[[math/db/src/analysis/Sqrt2Irrational.v.md|Sqrt2Irrational.v]] · [[math/db/src/CauchyProcessBridge.v.md|CauchyProcessBridge.v]] · [[math/db/src/Countability_Q.v.md|Countability_Q.v]] · [[math/db/src/CountabilityQValues.v.md|CountabilityQValues.v]] · [[math/db/src/foundation/CountingStages.v.md|CountingStages.v]] · [[math/db/src/foundation/P4_Eliminates_AC.v.md|P4_Eliminates_AC.v]] · [[math/db/src/foundation/P4_Eliminates_ATR.v.md|P4_Eliminates_ATR.v]] · [[math/db/src/foundation/P4_Eliminates_Infinity.v.md|P4_Eliminates_Infinity.v]] · [[math/db/src/foundation/P4_Eliminates_Pi11.v.md|P4_Eliminates_Pi11.v]] · [[math/db/src/foundation/P4CompletedInfinity.v.md|P4CompletedInfinity.v]] · [[math/db/src/foundation/P4ProhibitionSynthesis.v.md|P4ProhibitionSynthesis.v]] · [[math/db/src/foundation/P4ProhibitsAC.v.md|P4ProhibitsAC.v]] · [[math/db/src/foundation/P4ProhibitsImpredicative.v.md|P4ProhibitsImpredicative.v]] · [[math/db/src/foundation/RecordingIsBedrock.v.md|RecordingIsBedrock.v]] · [[math/db/src/foundation/ZFCAxiomLedger.v.md|ZFCAxiomLedger.v]] · [[math/db/src/process/ProcessArithmetic.v.md|ProcessArithmetic.v]] · [[math/db/src/process/ProcessAxiomAudit.v.md|ProcessAxiomAudit.v]] · [[math/db/src/process/ProcessBinReal.v.md|ProcessBinReal.v]] · [[math/db/src/process/ProcessBW.v.md|ProcessBW.v]] · [[math/db/src/process/ProcessCore.v.md|ProcessCore.v]] · [[math/db/src/process/ProcessDerivedVsConsistent.v.md|ProcessDerivedVsConsistent.v]] · [[math/db/src/process/ProcessEquivLimit.v.md|ProcessEquivLimit.v]] · [[math/db/src/process/ProcessFourPrinciples.v.md|ProcessFourPrinciples.v]] · [[math/db/src/process/ProcessOpenQuestions.v.md|ProcessOpenQuestions.v]] · [[math/db/src/process/ProcessUncountable.v.md|ProcessUncountable.v]] · [[math/db/src/ProcessContinuumHypothesis.v.md|ProcessContinuumHypothesis.v]] · [[math/db/src/ProcessTypes.v.md|ProcessTypes.v]] · [[math/db/src/settheory/ChoicePriceMap.v.md|ChoicePriceMap.v]] · [[math/db/src/ShrinkingIntervals_ERR.v.md|ShrinkingIntervals_ERR.v]] · [[math/db/src/Sqrt2Processes.v.md|Sqrt2Processes.v]] · [[math/db/src/ToS_Axioms.v.md|ToS_Axioms.v]] · [[math/db/src/UnitIntervalUncountableGeneral.v.md|UnitIntervalUncountableGeneral.v]]

<script src="/math/db/assets/math-cards.js?v=4c7eb58b5b" data-mc-boot></script>

---

[^1]: The formulation of $P4$ is quoted from the work: Horsocrates, “Theory of Systems: A First-Principles Foundation for Mathematics” (PhilArchive, 2026), section 2.2.4. Quoted in the original English. The full derivation of the principle from the laws of logic, briefly set out below in § 1.3, is also given there.
[^2]: `ProcessFourPrinciples.v` of the ToS Rocq repository (directory `src/process/`); the file contains 25 proved statements, 0 `Admitted`; it imports the classical module, but none of its theorems applies the axiom `classic`—for all of them `Print Assumptions` answers “Closed under the global context” (on the axiom, see § 1.2.4). The theorem names cited below come from this file.
[^3]: The type `ProcessInstance`, the list `all_instances`; the lemma `twelve_instances` proves that the list has length twelve, and the lemma `all_instances_nodup` that it has no repetitions.
[^4]: `ToS_Axioms.v` of the ToS Rocq repository (directory `src/`); 3 proved derived statements, 0 `Admitted`. The file is titled as declaring the fundamental logical axioms of the theory.
[^5]: `ProcessAxiomAudit.v` (directory `src/process/`), 10 proved statements.
[^6]: Horsocrates, “Theory of Systems” (PhilArchive, 2026), section 2.2.4, heading: “$P4$: Finite Actuality (derived from L1 $+$ L5)” and the six-step derivation that follows.
[^7]: `P4ProhibitionSynthesis.v` (directory `src/foundation/`); the introductory comment of the file contrasts the early layer (“$P4$ makes the axiom unnecessary”) with the later one (“$P4$ is incompatible with completed infinities”) and records that the second is stronger than the first.
[^8]: `P4_Eliminates_Infinity.v` (directory `src/foundation/`), 10 proved statements, 0 `Admitted`, 0 new axioms.
[^9]: `P4_Eliminates_AC.v` (directory `src/foundation/`), 0 `Admitted`, 0 new axioms.
[^10]: The theorem `P4_eliminates_AC_finite`: for every family `family` and every finite front $N$, if `family` $i$ is nonempty for $i < N$, then the choice of the head of the list lands in `family` $i$ for all $i < N$. This is a *finite*, stage-wise formulation of choice; it is precisely this formulation that is unconditionally compatible with $P4$.
[^11]: `P4_Eliminates_ATR.v` (directory `src/foundation/`), 17 proved statements, 0 `Admitted`, 0 new axioms.
[^12]: `P4_Eliminates_Pi11.v` (directory `src/foundation/`), 15 proved statements. Unlike the three preceding files, this file contains a declared parameter (see below).
[^13]: `P4CompletedInfinity.v` (directory `src/foundation/`), 9 proved statements, 0 `Admitted`, 0 new axioms. This is the core on which the files `P4ProhibitsAC.v` and `P4ProhibitsImpredicative.v` rely.
[^14]: `P4ProhibitsAC.v` (directory `src/foundation/`), 12 proved statements, 0 `Admitted`, 0 new axioms; it relies on `P4CompletedInfinity.v`.
[^15]: `P4ProhibitionSynthesis.v` (directory `src/foundation/`), 6 proved statements, 0 `Admitted`. The file proves `P4_prohibits_three` (incompatibility with three things: completed sets, the choice function taken as a completed graph, and [[Russells Paradox|Russell’s paradox]]) and `P4_preserves_three` (compatibility with three: potential infinity, finite choice, inductive types).
[^16]: The type `DerivationStrength` and its applications are in the file `ProcessAxiomAudit.v` of the ToS Rocq repository (directory `src/process/`).
[^17]: `ProcessDerivedVsConsistent.v` of the ToS Rocq repository; the type `IFStrength`, the record `DerivationRecord`, the list `all_derivations`.
[^18]: “A rational orthogonal rotation of finite order $\Leftrightarrow$ one of four” (Niven’s theorem for rational $\cos,\sin$): proved through a bridge between the orbit and the integer trace. This concerns precisely the orthogonal arena with rational $\cos,\sin$; in other representations (e.g. $GL_2(ℚ)$) the orders $3,6$ also occur.
[^19]: These areas are an application to physics; here they serve as an illustration of a single mathematical form, not as the subject of the present volume.
[^20]: The corresponding statement for an arbitrary finite dimension is `no_finite_ccr`; the synthesis uses its $2\times2$ representative.
[^21]: `spectral_dichotomy`: within the *process* continuum hypothesis adopted in the project, not an arbitrary ZFC theorem about all spectra; in the current formalization it inherits $L3$.
[^22]: The technical Rocq object `L4_witness` is a declaration in the code connected with the Law of Sufficient Reason ($L4$), but it is *not* the law itself (not to be confused with a full-fledged axiom L4); “inherit” is meant according to `Print Assumptions` (sufficient dependencies in the current layer), not as a claim of minimality.
[^23]: The synthesis file, which ties representatives of all the constructive areas into one statement, checks as “Closed under the global context”—that is, without axioms.
[^24]: This is checked directly on the process formalization of Gisin’s numbers that reveal their digits in time: the process $\sqrt2$ has an exact nonzero error at every stage and does not reach a rational terminus—all without axioms. “Indeterminism as non-termination” is constructive.
[^25]: “$\sqrt D$ is a role-limit $\Leftrightarrow$ $D$ is not a perfect square” is proved in general form: a rational value of the square root would force $D$ to be a perfect square. This is `rational_square_is_perfect`; for each individual $D$ the impossibility of a rational value is `not_perfect_square_irrational`.
[^26]: This statement—`nonsquare_gap_nonzero`—reduces “the impossibility of an exact hit” to a theorem about the root: the termination of $\sqrt D$ is exactly “$D$ is a perfect square.” The physical consequence, as we will see, turns out to be this theorem about numbers.
[^27]: The floor is formulated for the *square* error $|D-r^2|$; for the error of the value itself, $|\sqrt D-r|$, a related estimate is obtained by dividing by $\sqrt D+r$.
[^28]: The uniform lower bound for all configurations of resolution $q\le Q$ is `granular_deviation`; on the integer scale it is $q^2 \le Q^2 |q^2 D - p^2|$.
[^29]: The existence of such approximations with arbitrarily large denominator is a property of the process going back to Pell’s equation: the integer gap takes the value $1$ at infinitely many stages, while the denominator grows without bound. The corresponding statement is `tos_beats_granular`.
[^30]: This section is an application to physics; it illustrates the numerical form on finite-precision readings of quantum mechanics and is not part of the subject of the present volume.
[^31]: As a *numerical illustration* (not a physical Bell model): the correlation optimum is the role-limit $\sqrt8=2\sqrt2$; the rational approximation $14/5$ to it has the square error $8-(14/5)^2=4/25$. Any model that fixes a maximal denominator $Q$ leaves a similar nonzero floor; the unbounded process has no such floor. Likewise “a ceiling on the number of qubits”: a finite rational resolution gives an upper bound on the complexity of an exactly representable state, whereas the denominator $2^{m}$ of the process is unbounded.
[^32]: This is the same side that the previous chapter called constructive non-termination: the process $\sqrt D$ has an exact nonzero error at every stage and does not reach a terminus—all without axioms. “The finite precision of a stage” and “a finite substrate” diverge precisely here.
[^33]: The three-valued verdict is a function on the enumeration of constructions (`illusory_constructions_summary`, 8 Qed): illusory $\Rightarrow$ choice needed, no witness, not scaffolding; Element core $\Rightarrow$ 0 choice, a witness exists; role-limit $\Rightarrow$ conservative scaffolding. Machine-checked, 0 axioms.
[^34]: `zfc_axiom_ledger` (in `ZFCAxiomLedger`, 10 Qed): the power set and choice are placed as role-limit steps. Machine-checked, 0 axioms.
[^35]: $\sqrt2$ does not reach a rational value—`no_rational_sqrt2` (`analysis/Sqrt2Irrational`). This is a proof of *non-termination*, constructive; the Element side is 0-axiom.
[^36]: `galois_group_four_distinct` (`algebra/`): $V_4$ as four distinct automorphisms; $\overline{ℚ}$ is given as an ascending process, not as a ready wall.
[^37]: `RH_critical_strip_symmetric`, `reflect_zero_nontrivial` (`zeta/ContractionZeros`). This is a *structural* reading (a zero formally $=$ Cauchy $\wedge$ critical strip); the analytic functional equation is the horizon (Chapter 6).
[^38]: The file `cs/HaltingRoleLimit` (13 Qed, 0 axioms): the same diagonal as in uncountability.
[^39]: `nonstandard_synthesis` (`nonstandard/`, 10 Qed): one root $\to$ three forms of the gap. Machine-checked, 0 axioms.
[^40]: `banach_tarski_contradicts_measure` (the summary theorem `illusory_constructions_summary`): $\mu=p_1+p_2$, $p_1=\mu$, $p_2=\mu$ imply $\mu=0$. Machine-checked, 0 axioms.
[^41]: The anchors are checked against the corresponding chapters: $\sqrt2$—`no_rational_sqrt2`; Galois—`galois_group_four_distinct`; the Riemann Hypothesis—`RH_critical_strip_symmetric` (a *structural* anchor, not a proof of RH); computation—`cs/HaltingRoleLimit`; the $\infty$-small—`nonstandard_synthesis`; $ℝ$ as a Cauchy process, the manifold, function—by the files of their parts. The Element fragments presented are, as a rule, 0-axiom (Chapter 1).
[^42]: `finitization_principle` (`stdlib/FinitizationPrinciple`): the summary theorem of the Element arenas; “Closed under the global context.” Machine-checked, 0 axioms. The level is synthesis $+$ observation, not a universal theorem.
[^43]: `reduction_atlas_synthesis` (`stdlib/ReductionAtlasSynthesis`). Machine-checked, 0 axioms. The compression is a structural synthesis, not a metatheorem.
[^44]: `rolelimit_is_p1_shadow` (`nonstandard/RoleLimitIsP1Shadow`). Machine-checked, 0 axioms. A unification of the classical Lawvere/Cantor/Russell, not new theorems.
