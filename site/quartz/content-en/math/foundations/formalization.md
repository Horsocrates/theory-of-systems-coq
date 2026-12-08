---
title: "Formalization and Type Theory"
description: "Foundations of Mathematics › Formalization and Type Theory: Layers of formal work: axiom, theorem, derived principle; Constructions of the Theory of Systems and classical objects; What is built into the Calculus of Inductive Constructions (CIC)."
translationOf: "math/foundations/formalization.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=a5c6f6c1b6" data-mc-css>

A topic of the branch [[math/foundations/index|Foundations of Mathematics]]: 3 subtopics. The text is assembled from sections of chapter 1.6 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#layers-of-formal-work-axiom-theorem-derived-principle" data-router-ignore data-no-popover="true">Layers of formal work: axiom, theorem, derived principle</a><a href="#constructions-of-the-theory-of-systems-and-classical-objects" data-router-ignore data-no-popover="true">Constructions of the Theory of Systems and classical objects</a><a href="#what-is-built-into-the-calculus-of-inductive-constructions-cic" data-router-ignore data-no-popover="true">What is built into the Calculus of Inductive Constructions (CIC)</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## Layers of formal work: axiom, theorem, derived principle

### The Layers of Formal Work

*From the volume — [chapter 1.6, this section](<math/Volume/01 First Distinction and Laws of Logic/06 Axiomatic Minimum and Status Mechanism.md#the-layers-of-formal-work>).*

#### The Setting of the Chapter

Chapter 5 ended with an observation: formal work in ToS lives at two
levels—at the level of Elements, where operations are applied to
ready-made determinacies, and at the level of Roles and Rules, where the
arrangement is specified within which determinacies receive their
positions. This two-level picture has a concrete *technical* consequence,
which the present chapter unfolds: behind the working formal apparatus
stands a small, clearly surveyable collection of statements declared in
the repository as `Axiom`—that is, as statements that have no proof
inside the type system of CIC.

Before analyzing each such statement separately, it is important to
establish exactly what it *is* in ToS and what it *is not*. This
clarification is fundamental, because without it a discussion of
technique is easily taken for a discussion of postulates.

**What the axioms of ToS are not.** 
The axioms declared in the file `ToS_Axioms.v` of the repository are
*not* the author’s choice. They are not “what we decided to accept
instead of something else.” They are not postulates competing with the
postulates of other theories—such as the axioms of $\mathrm{ZFC}$ or the
axioms of $\mathrm{NBG}$—on the principle “this system chooses some
axioms, that one others, and the choice is a matter of convenience or
taste.”

**What the axioms of ToS are.** 
They are *technical attestations* that certain structural facts, which
in ToS are *derivable* from the arrangement of the act of distinction,
cannot be formally proved inside the type system of CIC. They mark the
places where ontologically primary laws meet the concrete features of
the implementing platform—and where the formal checking of the
corresponding statements requires an explicit declaration in Coq.

This is a precise technical characterization, not a philosophical
nuance. The Law of Excluded Middle ($L3$) follows ontologically from the
structure of the act of distinction and from the laws $L1$, $L2$,
analyzed in Chapter 3. But CIC, as a formal theory, is *constructive* by
default: in it, $L3$ *is not derived* as a theorem for an arbitrary
proposition $P$. Therefore, in order to work in Coq with $L3$ in its
classical form, the repository declares the axiom `classic`. This is not
a *choice* by ToS to accept $L3$ additionally; it is the *registration in
code* of the fact that the ontologically derivable $L3$ requires an
explicit declaration in CIC. The substantive justification of $L3$
remains a derivation from the act of distinction, not a postulate.

The axiom `L4_witness`, connected with the law $L4$ (sufficient reason /
self-grounding), has the same character. In substance, $L4$ is derived
from the arrangement of the act of distinction together with the other
laws; technically, the extraction of a witness from a pure existential is
not derivable in CIC without an explicit declaration; that declaration is
the axiom `L4_witness`.

*Formally, `classic` and `L4_witness` are genuine axioms: in the Rocq
system they are statements accepted by the checking system without proof,
and `L4_witness` is declared directly through `Axiom`. Ontologically,
however, they are not foundations of ToS: in the place of each such axiom
stands an ontologically primary law ($L3$, $L4$), derivable from the
arrangement of the act of distinction, and `Axiom` in the code is a way to
register this law in the CIC environment, which otherwise does not have
it. In short: formally, an axiomatic status in CIC; ontologically, a
derivational status in ToS. We shall hold to this terminological pair
throughout the chapter.*

#### Three Layers of Formal Work

With these clarifications made, formal work in the ToS-Coq repository
naturally divides into three layers.

**Layer A: the CIC platform.** 
The first layer is what is available in Rocq *by the very fact* of the
implementation of CIC as a type system. It includes:

- **Inductive types.** A way of specifying new types by listing their constructors (as `nat := O | S nat`). This is a *formation rule* built into the language of types, not an axiom; induction principles (`nat_ind` and its analogues) are derived automatically for every declared inductive type.
- **The universe hierarchy.** The type Prop, the type `Type`$_0$, `Type`$_1$, and so on—a structural hierarchy that does not allow a type to contain a type of its own level. This is the structural counterpart of the principle $P1$ (Chapter 4) built into CIC; [[Russells Paradox|Russell’s paradox]] is blocked here before it can even be written down.
- **$\beta$-reduction, recursion, unification.** The computational part of CIC: the rules by which terms are simplified, equalities are checked, and definitions are unfolded. These rules work automatically, without special axioms.
- **The type Prop as the universe of propositions.** In CIC the type Prop is singled out specially: its inhabitants are propositions (not data), and for them the principle of *propositional proof irrelevance* is adopted in *extractions*, but not inside the theory itself. This is a structural convention of the platform, not a separate axiom.

It is essential that the choice of CIC as the implementation platform is
not accidental. CIC structurally supports the position of ToS: the
hierarchy of universes supports $P1$, and inductive types support
potential (but not completed) infinity, which agrees with $P4$
(Chapter 4). This is what makes it possible to work in the ToS repository
with a minimal number of explicit declarations: a significant part of the
substantive requirements of ToS is already structurally built into CIC.

**Layer B: the technical attestations of $L3$ and $L4$ in CIC.** 
The second layer is two statements declared in the file
`ToS_Axioms.v` of the repository[^1] as `Axiom`. They are:

- **`classic`**—the statement that for every proposition $P$, $P \vee \neg P$ holds. In substance, the law $L3$, derived in ToS from the arrangement of the act of distinction (Chapter 3, § 3.4). Technically, a declaration needed for working with $L3$ in the CIC environment, which does not have it by default.
- **`L4_witness`**—the statement that from an existence $\exists x.  P(x)$ one can extract a concrete element $x$ together with a proof of $P(x)$. In substance, the formal apparatus of self-grounding by the law $L4$ (Chapter 3, § 3.5). Technically, a declaration needed for the constructive extraction of a witness in CIC.

This layer is discussed in detail in § 6.2 (`classic`) and § 6.3
(`L4_witness`) of the present chapter. One thing is essential now:
*beyond the CIC platform, ToS-Coq has no other `Axiom` declarations*.

**Layer C: the definitions and theorems of ToS.** 
The third layer is all the remaining content of the repository: the
record `Distinction`, the construction `distinction_of`, the lemma
`co_constitution`, the $E/R/R$ structure (Chapter 4), the theorems
$L1$–$L5$ (Chapter 3), the theorems $P1$–$P4$ (Chapter 4), and the work
of the subsequent parts of the present volume. These are definitions and
proved statements; they introduce no new axioms but work on the two lower
layers.

*All the content of the ToS repository that goes beyond the CIC platform
reduces *logically* to two laws requiring axiomatic registration—$L3$
and $L4$. These registrations are not founding postulates; they are
technical marks that indicate the places where ontologically primary laws
meet the concrete type system of CIC. (Technically, $L3$ is registered in
more than one place in the current repository—see § 6.2; this is a
matter of synchronization, not an extension of the axiomatics.)*

#### A Terminological Clarification: $L4$ and `L4_level`

Before passing to the analysis of each of the two `Axiom` declarations
separately, it is necessary to remove one terminological difficulty that
arises in the repository for technical reasons and that the volume will
systematically keep apart.

In the volume, $L4$ is the *Law of Sufficient Reason*, the fourth of the
laws of logic, analyzed in Chapter 3 (§ 3.5). In substance: every
statement requires a ground that secures its status; in the formal part,
this is the law of the self-grounding of an instance of `Distinction`
through the presentation of a witness.

The repository also contains the technical designation `L4_level` in one
of the main files of the
code[^2].
This is the *fourth level* of the type hierarchy
`Level := L1 | LS Level`, defined as `LS (LS (LS L1))`—that is, as the
third step of succession above the base level $L_1$. This object belongs
to the structure of the $P1$ hierarchy, not to a law of logic.

To avoid confusion, the volume keeps the following distinction:

- $L4$ (the notation for a law)—a law of logic, the fourth of the five laws.
- `L4_level` (entirely in monospace)—a technical object of Coq, the fourth level of the type hierarchy.

At the first appearance of a technical name, the volume always states
explicitly that the code is meant, not the law. The axiom analyzed in
§ 6.3 below, `L4_witness`, belongs to the law $L4$, not to the level
`L4_level`; its name contains “L4” precisely because of its connection
with the law.

#### Axiom, Theorem, Derived Principle

In the remaining part of the present chapter we shall regularly use the
distinction among three categories of formal statements: the *axiom*,
the *theorem*, and the *derived principle*. It is not useless to spell
them out explicitly before they begin to work on concrete examples.

**An axiom**  in CIC is a statement declared by the directive `Axiom` and
accepted by the type checker without proof. A statement from an axiom is
available in all files that import the module in which the axiom is
declared. From the point of view of the code checker, an axiom is a
request: “take this on faith.” The substantive justification of an axiom
is a separate question; in ToS, as already said, both axioms have an
exact substantive ground (the derivability of $L3$ and $L4$ from the
arrangement of the act of distinction), even though inside CIC they are
declared as `Axiom`.

**A theorem**  in CIC is a statement derived from previously introduced
definitions, axioms, and other theorems by an explicit proof (by tactics
or terms). A proved theorem is automatically checked by the type checker.

**A derived principle**  is a statement that is formally a theorem but in
substance plays a role analogous to an axiom and is systematically
applied in further work. In ToS such derived principles are, for example,
`L3_informative` and `L4_definite` in `ToS_Axioms.v`: they are not
declared as axioms but proved from `classic` and `L4_witness`, and they
are systematically used in subsequent code.

The distinction among axiom, theorem, and derived principle is the only
technical categorial labeling needed for the remaining work of the
present chapter. With these clarifications we pass to the analysis of
the first of the two axioms—`classic`, the technical attestation of the
law $L3$ in CIC.

### The Derivational Nature of the Position of ToS

*From the volume — [chapter 1.6, this section](<math/Volume/01 First Distinction and Laws of Logic/06 Axiomatic Minimum and Status Mechanism.md#the-derivational-nature-of-the-position-of-tos>).*

#### Postulate and Derivation

Before passing to the analysis of the structural incompatibilities of ToS
with classical axioms (§ 6.5), it is useful to fix the very *nature* of
the position of ToS with respect to postulates—a nature that differs
essentially from that of the classical axiomatic foundations and that
determines how the comparison of ToS with such foundations should be
understood *at all*.

**The postulational position.** 
In the classical axiomatic foundations of mathematics—from $\mathrm{ZFC}$
to $\mathrm{NBG}$ and beyond—the basic method is as follows. A set of
statements—*axioms*—is chosen and declared accepted. This set fixes what
counts in the system as true “by definition”; all the remaining content is
derived from the axioms. The axioms themselves are justified *outside*
the system—by arguments of mathematical convenience, agreement with
intuition, historical tradition, explanatory power. Inside the system the
axioms are true simply because they have been accepted.

In this position, *to accept one thing or another* is, in an essential
sense, a *choice* by the author of the axiomatization. $\mathrm{ZFC}$
*chooses* the Axiom of Choice; constructive systems *do not choose* it;
different scholars may propose different sets, and the dispute over which
set is “more correct” is conducted outside the formal system—by means of
substantive persuasion.

**The derivational position.** 
ToS works on a different basis. Here no set of axioms is chosen for the
subsequent derivation of everything else. Here *everything is
derived*—from a single initial fact: the act of distinction is possible,
and its structure is observable. From this structure the five Laws are
derived ($L1$–$L5$, Chapter 3); from them, the four Principles
($P1$–$P4$, Chapter 4); from these, the $E/R/R$ analysis, the
construction `Distinction`, and the subsequent parts of the volume.

The technical declarations in `ToS_Axioms.v`—`classic` and
`L4_witness`—are *not* postulates of ToS. ToS as a theory does not build
its content on a set of postulates; its starting point is *one*
structural fact—the act of distinction is possible—and from this fact
the Laws $L1$–$L5$, the Principles $P1$–$P4$, and the whole subsequent
apparatus are derived. As for `classic` and `L4_witness` in the
repository—these are, as was already said in § 6.1 and § 6.3,
declarations that have a *formal-axiomatic* status in CIC and an
*ontological-derivational* status in ToS: formally they are axioms of the
platform; ontologically, the registration of the already derived Laws
$L3$ and $L4$.

*The starting point of ToS is one structural fact: the act of
distinction. All the content of ToS is derived from the arrangement of
this fact. The declarations `classic` and `L4_witness` have a
formal-axiomatic status in CIC but an ontological-derivational status in
ToS: they register in the code Laws that have already been derived, and
they do not serve as the foundation of the theory. Therefore a comparison
of ToS with $\mathrm{ZFC}$ “by whose axioms are better” is ill-posed:
these systems are arranged differently—$\mathrm{ZFC}$ postulates, while
ToS traces a derivation from one structural fact.*

#### Why Comparing ToS with ZFC by the Strength of Axioms Is Ill-Posed

The question of comparing ToS with other formal systems naturally arises.
In classical proof theory it is customary to characterize a system by the
*deductive strength* of its axioms—by how extensive a set of theorems is
derivable from it. The more is accepted, the stronger the system; the
less, the weaker. On this scale $\mathrm{ZFC}$ is stronger than systems
without the Axiom of Choice, and constructive systems without $L3$ are
weaker than $\mathrm{ZFC}$.

There is a temptation to place ToS on this scale. The temptation is
deceptive, and understanding why it is deceptive gives an exact
understanding of the position of ToS.

**What “taking a place on the scale of strength” means.** 
To place a theory on the scale of strength is to treat it as a *set of
postulates* compared with other sets of postulates by the extent of what
is derivable. This applies to $\mathrm{ZFC}$, to $\mathrm{NBG}$, to
constructive systems—to systems that *are* sets of postulates and offer
themselves precisely in that capacity.

**Why ToS is not such a set.** 
ToS does not offer itself as a set of postulates. The technical
declarations `classic` and `L4_witness` in the repository do *not*
characterize the position of ToS as “such-and-such a chosen
axiomatization.” They mark the points at which Laws *already derived* in
ToS require technical registration in CIC—and nothing more.

The axioms of $\mathrm{ZFC}$ are justified substantively: they are
offered as a successful shaping of the intuitive concepts of set and
membership. The technical declarations of ToS are justified by
*derivation*: the Law of Excluded Middle is derived from the totality of
the act of distinction, the Law of Sufficient Reason from the
self-grounding of distinction. These two ways of justification differ in
nature.

**What a comparison “on the merits” would be.** 
To compare ToS with $\mathrm{ZFC}$ on the merits would mean asking: *does
$\mathrm{ZFC}$ derive its axioms from anything*, as ToS derives its Laws?
The answer: $\mathrm{ZFC}$ does not derive its axioms. They are accepted.
A comparison by deductive strength keeps its meaning when two *sets* of
postulates are compared; for ToS, in which there is no “set of
postulates” at all, such a comparison turns out to be a translation from
one language—the derivational—into a foreign one—the postulational.

*A comparison of ToS with $\mathrm{ZFC}$ by “strength” is technically
possible but loses its meaning methodologically. One can calculate that
`classic` plus `L4_witness` is deductively weaker than $\mathrm{ZFC}$
with its Axiom of Choice. But this calculation in no way reflects the
fact that in ToS `classic` and `L4_witness` are not an axiomatics chosen
as an alternative to the axioms of $\mathrm{ZFC}$. They are technical
attestations of Laws already *derived* in ToS, registering these Laws in
CIC; ToS has no axiomatics of its own as its foundation.*

#### What “Strength” Means in the Position of ToS

If a comparison by the amount of what is accepted does not apply to ToS,
a counter-question arises: what characterizes the *strength* of the
position of ToS? What makes it a working formal system rather than simply
a less postulational version of the classical approach?

The answer lies in the *precision of derivation*. The strength of ToS
lies not in the amount of what is accepted but in the *density* of the
derivational connection between the initial fact and each subsequent
statement. Each Law of logic is derived from the structure of the act of
distinction through the steps analyzed in Chapter 3. Each Principle is
derived from the Laws through the steps analyzed in Chapter 4. The record
`Distinction` is derived from the requirements for fixing the act of
distinction; `co_constitution`, from the joint definition of the sides.
And so on.

This derivational fabric is not a “small axiomatics.” It is a *single
structure of derivation*, proceeding from one point and unfolding into a
full apparatus. The points at which an `Axiom` declaration is required
are the two places where this derivation meets the features of the CIC
platform, nothing more. They are not the “foundations” of the derivation;
they are technical attestations that the derivation has reached points at
which a particular platform requires registration.

**Consequence for the rest of the chapter.** 
§ 6.5 below discusses classical axioms and constructions that are
*incompatible* with the position of ToS. It is essential to understand
in what sense they are incompatible. They are *not* rejected as
“postulates that ToS chooses not to accept”—such a choice would come from
the postulational position, in which ToS does not stand. They turn out to
be excluded as a *consequence*: the derivation from the act of
distinction, unfolded in ToS, excludes them as structurally impossible.
The principle $P4$ of Chapter 4 is a *theorem*, not an axiom (it is
derived from the arrangement of the act of distinction through a chain of
steps); and this theorem has a consequence: completed infinity as an
object is structurally impossible. The Axiom of Choice, which requires
completed infinity for its formulation, turns out to be incompatible with
$P4$—not by our refusal, but by strict formal consequence.

Having fixed the derivational nature of the position of ToS and having
indicated that the incompatibilities with classical constructions are
*consequences* of the derivation, not *choices* from a list of
candidates, we pass to the analysis of the concrete incompatibilities
formally proved in the repository.

### Ontological Laws and Technical Axioms

*From the volume — [chapter 1.6, this section](<math/Volume/01 First Distinction and Laws of Logic/06 Axiomatic Minimum and Status Mechanism.md#ontological-laws-and-technical-axioms>).*

#### Two Kinds of What Is Present in Formal Work

One distinction has run through the whole of the present chapter, and it
should now be brought together and fixed as a methodological instrument.
In the formal work of ToS, statements of *two different kinds* are
present, and confusing these kinds is the source of the most frequent
misunderstandings regarding the position of ToS.

**Ontological Laws.** 
The first kind is the Laws $L1$–$L5$ (Chapter 3) and the Principles
$P1$–$P4$ (Chapter 4). They are *derived* from the arrangement of the act
of distinction. Their justification is derivation: each of them is
obtained by a chain of steps from a single structural fact. They do not
depend on the platform on which the formal work is carried out: the Law
of Identity or the Law of Sufficient Reason is what it is regardless of
whether ToS is implemented in CIC, in another type system, or without any
formalization at all.

**Technical axioms.** 
The second kind is the declarations `classic` and `L4_witness` in the
file `ToS_Axioms.v`. They are *not derived* inside CIC—they are declared
by the directive `Axiom`. Their presence is due to a concrete
circumstance: CIC is constructive by default and does not derive $L3$ and
the apparatus of witness extraction as theorems. The technical axioms are
the *registration* in code of the already derived Laws $L3$ and
$L4$—a registration needed precisely because the CIC platform is arranged
in a particular way.

*An ontological Law and a technical axiom are different kinds.
A Law is derived from the act of distinction and does not depend on the
platform. A technical axiom is a declaration due to the arrangement of a
particular platform. In the place of `classic` and `L4_witness`
stand the ontologically primary Laws $L3$ and $L4$; these declarations
themselves are only the form in which the Laws are registered in CIC.*

#### The Criterion: Invariance with Respect to the Platform

The distinction between the two kinds can be made operational—by setting
a *criterion* that makes it possible to determine, for every statement of
the formal work of ToS, to which kind it belongs.

**The criterion.** 
A statement belongs to the kind of *ontological Laws* if it is
*invariant with respect to the platform*: when the type system in which
the formalization is carried out is changed, it remains the same—because
its justification lies in the derivation from the act of distinction,
not in the arrangement of the platform.

A statement belongs to the kind of *technical axioms* if it *depends on
the platform*: its presence, its form, or its very existence is due to the
fact that a particular platform is arranged in a particular way. With a
change of platform such a statement could disappear, change, or become a
theorem.

**Applying the criterion.** 
The law $L3$ (Excluded Middle) is invariant: it is derived from the
totality of the act of distinction (Chapter 3) and remains the same in
whatever system the formalization is carried out. The declaration
`classic` depends on the platform: it exists *because* CIC is
constructive. In a type system in which Excluded Middle is built in, the
declaration `classic` would be unnecessary—while the law $L3$ would
remain exactly the same.

Similarly, $L4$ (Sufficient Reason) is invariant; the declaration
`L4_witness` depends on the fact that CIC does not derive witness
extraction constructively.

#### A Thought Experiment: Changing the Platform

The criterion of invariance is clarified by a thought experiment.

Let us imagine that ToS is formalized not in CIC but in some other type
system—one in which Excluded Middle is *built in* (that is,
$P \vee \neg P$ is derived as a theorem for any proposition). In such a
system the declaration `classic` *would not be needed*: what it
registers, the platform would provide itself.

What would change in ToS under such a transfer? *In the technical
layer*, one declaration would disappear (`classic` would become
unnecessary). *In the ontological layer*, *nothing*. The law
$L3$ would remain derived from the totality of the act of distinction,
just as it was. The totality of the act of distinction does not depend on
a change of platform; neither does the derivation of $L3$ from it.

This experimental shift reveals the boundary exactly. What *can
disappear or change* with a change of platform is the technical layer.
What *remains unchanged* with a change of platform is the ontological
layer. The Laws $L1$–$L5$ and the Principles
$P1$–$P4$ belong to the second; `classic` and
`L4_witness`, to the first.

*The technical axioms of ToS change together with the platform: on one
platform they are needed, on another they are not. The ontological Laws
of ToS do not change with any platform: they are derived from the act of
distinction, and this derivation is not accountable to any platform. This
is precisely why the Laws are the foundation of ToS, while the technical
axioms are only an artifact of implementation.*

#### Why the Distinction Is Necessary

Without a clear distinction between the two kinds, the position of ToS
is read incorrectly—and in two opposite ways.

**The first error: taking the technical axioms for the foundation.** 
If `classic` and `L4_witness` are taken for “the real foundations of
ToS,” there arises a picture of ToS as one more postulational theory:
“here is a system; it has chosen such-and-such two axioms.” This picture
is false. Formally, `classic` and `L4_witness` are genuine axioms of
CIC; ontologically, however, they are technical declarations that
register two Laws on the platform, not the *foundations* of ToS. The
ontological foundation of ToS is the derivation from the act of
distinction, and it has a derivational, not an axiomatic, status.

**The second error: taking the Laws for “mere axioms.”** 
The opposite error is to regard the Laws $L1$–$L5$ as “mere axioms among
others,” a set of postulates that ToS has chosen instead of the
postulates of $\mathrm{ZFC}$. This picture is false as well. The Laws are
neither chosen nor postulated; they are *derived*. To call them axioms is
to erase the derivational nature of ToS analyzed in § 6.4.

**The exact picture.** 
Between these two errors lies the exact picture. ToS has an ontological
foundation—the derivation from the act of distinction, unfolding into the
Laws and Principles. ToS has a technical layer—two declarations that
register two of the Laws on a particular platform. The first is the
foundation; the second, an artifact of implementation. Merging them into
one (“the axioms of ToS”) erases precisely the feature that distinguishes
ToS from postulational foundations.

#### “Axiomatic Minimum”: The Exact Reading

The present chapter is called “The Axiomatic Minimum and the Status
Mechanism.” The analysis carried out allows us to read this title
exactly.

“Axiomatic minimum” does *not* mean “the minimal set of foundations of
ToS.” Formally ToS does have axioms—two declarations in CIC; but they are
not its ontological *foundation*: the foundation is the derivation from
the act of distinction, which has a derivational status, not the status
of a postulate.

“Axiomatic minimum” means the minimal amount of *technical
declarations* needed to carry ToS through a formal check in CIC. This
amount is two declarations, `classic` and `L4_witness`. They are minimal
not in the sense of “we chose to take fewer,” but in the sense of “CIC,
by its arrangement, requires exactly this many, and no more”: everything
else that ToS needs is either built into the platform (§ 6.7) or derived
(Laws, Principles, definitions, theorems).

*The axiomatic minimum of ToS is not the minimum of what ToS *stands*
on, but the minimum of what ToS *declares* on a particular platform. ToS
stands on the derivation from the act of distinction; ToS declares two
technical axioms in CIC. The first is the foundation, unchanging; the
second is an implementation minimum, dependent on the platform. The
chapter is about how little of the second is required when the first is
arranged as a derivation.*

With this distinction—between ontological Laws and technical axioms—the
chapter on the formal foundations of ToS is complete in its main part.
One subject remains that goes beyond formal technique proper but is
closely connected with it: the question of non-completion—of how the
process ontology of ToS relates to the openness found in mathematics
itself and beyond it. The concluding section of the chapter is devoted
to this.

**Formalization of the subtopic:** [[math/db/src/foundation/BinarityVsTotality.v.md|BinarityVsTotality.v]] · [[math/db/src/foundation/Distinction.v.md|Distinction.v]] · [[math/db/src/foundation/P4CompletedInfinity.v.md|P4CompletedInfinity.v]] · [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]] · [[math/db/src/ToS_Axioms.v.md|ToS_Axioms.v]]

## Constructions of the Theory of Systems and classical objects

### The Constructions of ToS and Their Relation to Classical Objects

*From the volume — [chapter 1.6, this section](<math/Volume/01 First Distinction and Laws of Logic/06 Axiomatic Minimum and Status Mechanism.md#the-constructions-of-tos-and-their-relation-to-classical-objects>).*

#### The Setting of the Section

§ 6.4 fixed that at the foundation of ToS lies not a set of axioms but a
*derivation* from a single structural fact—the act of distinction. From
this derivation ToS obtains its own constructions—its own infinity, its
own mechanism of choice, its own way of specifying objects, its own
hierarchy of levels. These constructions live independently and need no
appeal to classical material for their justification.

However, contemporary mathematical practice uses a number of classical
constructions—the Axiom of Choice, the Axiom of Infinity, completed
infinite sets, impredicative definitions—which are accepted in
foundations such as $\mathrm{ZFC}$ and noticeably shape the face of
contemporary mathematics. Since ToS claims to be a working formal
apparatus, it is natural to ask: which of these classical items are found
in ToS, and which are not?

*It is essential* that the question is posed *after* our constructions
have already been derived, and it does not have the character of a
choice. It is a question of *observing* the result: which classical
objects turn out to be constructible in our system and which do not, and
why precisely so.

#### Constructions Derived in ToS

Let us list the main constructions obtained in ToS as consequences of the
arrangement of the act of distinction—without appeal to classical
axiomatics.

**Process infinity.** 
It follows from the principle $P4$ (Chapter 4) that infinity in ToS is a
*process*, not an object. The natural numbers are specified as the
inductive type $ℕ := O \mid S ℕ$: each individual number is finite and
obtained by a finite number of applications of the constructor $S$; for
every number already obtained there exists the next one. Infinity works
*potentially*—as the possibility of unfolding, not as a ready-made
collection of all numbers at once.[^3]

**The mechanism of choice through $L5$.** 
The law $L5$ (Chapter 3, § 3.6) gives ontological priority: the
hierarchically senior has precedence over the junior. In the formal
apparatus this turns into a *mechanism of choice by ontological
seniority that respects the hierarchy*: for a nonempty finite list, $L5$
determines which element has the status of “first.” Extracting an element
from a nonempty list is an operation laid into the construction itself:
$L5$ does not choose between equally valid alternatives but realizes the
ontological order laid into the structure.[^4]

**The stratification of levels.** 
The principle $P1$ (Chapter 4) gives the hierarchy of levels: $L1$,
`LS L1`, `LS (LS L1)`, and so on. Objects are distinguished by levels; an
object of level $L$ cannot contain objects of the same level. This
stratification is built into the type system of CIC through the universe
hierarchy ($Prop$, $\texttt{Type}_0$, $\texttt{Type}_1$, $…$); in substance it
expresses a structural consequence of the act of distinction—the
impossibility of self-inclusion, analyzed in Chapter 4.

**The $E/R/R$ structure.** 
From the arrangement of distinction unfolded in Chapter 4, the separation
of roles and rules of formation is derived: every system has a level of
elements (Elements), a level of roles (Roles), and a level of rules
(Rules). This separation works in the formal part as well, as a
structural principle of organization: roles correspond to types, rules
to dependencies between types, elements to values. A detailed analysis
of the $E/R/R$ mechanism for the case of choice is given in § 6.6 below.

**Inductive definitions.** 
The objects of ToS are specified *inductively*—by listing constructors,
not by quantification over a totality. An object of an inductive type is
the result of a finite number of applications of constructors; its
construction is fully transparent and requires no appeal to any completed
collections.

This way of specifying objects is not a choice of implementation; it is a
direct consequence of $P4$: everything actually presented is finite, and
every definition of an object works through this actual finiteness.

*The constructions listed—process infinity, the $L5$ mechanism, the
stratification of levels, $E/R/R$, inductive definitions—are obtained in
ToS from the arrangement of the act of distinction. They exist
independently, as consequences of the derivation, not as an answer to the
classical axioms. The further analysis—of which parts of classical
mathematics prove reproducible in these constructions and which do
not—is an *observation of the result*, not a revision of the
constructions themselves.*

#### Which Classical Objects Are Reproduced

Some classical constructions find a full or close analogue in ToS.

**The natural numbers.** 
The classical concept of “the set of natural numbers” is partly
reproduced: each individual number is available in ToS as an element of
the inductive type $ℕ$; all of first-order arithmetic works. What is not
reproduced is the understanding of $ℕ$ as a *ready-made collection of
all* natural numbers; more on this below.

**Finite arithmetic and combinatorics.** 
All finite operations—addition, multiplication, factorial, finite sums,
finite products—work in full. The file `P4_Eliminates_Infinity.v`
contains concrete examples: `factorial(5) = 120`, finite partial sums,
and the like.

**Finite choice.** 
In a finite situation—when the indexed family of existentials is
finite—choice is made through the $L5$ mechanism, as described above.
This is the structural counterpart of what in classical theory is
trivially provable for finite families without appeal to the Axiom of
Choice. In ToS the same result is achieved through its own apparatus, not
through a weakened variant of the classical one.

**Induction as a principle of proof.** 
The principle of induction over the natural numbers, `nat_ind`, is
derived automatically for the inductive type $ℕ$—this is a standard
feature of CIC. Proofs by induction work in ToS exactly as in classical
arithmetic: for the base and the step—and then the statement extends to
all natural numbers.

**Constructive concrete ordinals.** 
The principle called “Arithmetical Transfinite Recursion”
($\mathrm{ATR}_0$) in reverse mathematics motivates in ToS a construction
of transfinite iteration through `Fixpoint` definitions on the inductive
type of ordinals
`Ord := OZero | OSucc Ord | OLim (nat -> Ord)`.
Precision is needed here. A file of the repository[^5] shows that certain schemes of transfinite
iteration can be realized as *structural recursion* on the inductive type
of ordinals, accepted by the means of CIC without a separate axiom. This
is a *$P4$-version of the motif* $\mathrm{ATR}_0$, and *not* a proof that
the whole classical system $\mathrm{ATR}_0$ of reverse mathematics is
entirely reduced to a definition: the file contains no such proof and
does not claim it. To put it exactly: transfinite iteration over a
concrete inductive type of ordinals is constructive; full equivalence
with $\mathrm{ATR}_0$ is a question beyond the scope of this file.

**Second-order quantification over functions.** 
In reverse mathematics, the principle $\Pi^1_1$-Comprehension asserts the
existence of sets singled out by $\Pi^1_1$-formulas (quantification over
functions $ℕ \to ℕ$). ToS introduces a *$P4$-bounded, computable* version
of such quantification: a function is considered as a process-program
encoded by a natural number, and “quantification over all functions” is
replaced by quantification over program codes[^6]. This
gives an *arithmetical analogue* of the corresponding arguments, but it is
*not* a literal reproduction of classical $\Pi^1_1$-Comprehension over
*all* functions $ℕ \to ℕ$: the claim that every function $ℕ \to ℕ$ is a
program is not proved by the file—the reduction is built into the
definition of $P4$-quantification. The exact formula: ToS replaces
quantification over all functions by its $P4$-computable version, and in
this version the $\Pi^1_1$ motif becomes arithmetical.

#### Which Classical Objects Are Not Reproduced

Some classical constructions turn out to be impossible to build in ToS.
This is the result of structure, not a consequence of refusal: the means
by which these constructions are specified in the classical setting are
absent in ToS, and an attempt to reproduce them runs into a structural
contradiction with the principles already derived.

**Completed infinity as a ready-made object.** 
In classical mathematics the existence of some infinite set *as a whole*
is postulated—as an object available for operating with: “the set of all
natural numbers exists.” In $\mathrm{ZFC}$ this postulation takes the
form of the Axiom of Infinity.

In ToS infinity is a process. The statement “all natural numbers exist as
a ready-made object” would mean the presence of a predicate true for all
$n : ℕ$ simultaneously and *actually*—that is, an actual infinite
totality of what is presented. This comes into contradiction with $P4$.
Here, however, precision is needed as to the form in which the
contradiction is proved. A file of the repository[^7]
proves a contradiction *in the presence of three premises*: a completed
infinite set (`CompletedInfSet`), the $P4$-boundedness of actuality at
each stage (`P4_stage_bounded`), and a *bridge* (`bridge`) that
translates membership in the completed set into actual presentedness at
stage 0. That is, the formal theorem is this: completed infinity
contradicts $P4$ *in the presence of a bridge* connecting membership with
actuality at a stage. The philosophical interpretation of ToS is
broader—completed infinity as a ready-made object is rejected in
principle; but the Rocq theorem has precisely a conditional form, and one
should not ascribe to the code an unconditional exclusion of “any completed
infinity.”

**The Axiom of Choice in its full formulation.** 
The Axiom of Choice asserts the existence of a choice function
$f : I \to A$ for an arbitrarily large indexed family of existentials. If
$I$ is potentially infinite, such a function *as an object* means the
simultaneous holding of infinitely many values—that is, a completed
infinity. For the reason already analyzed, this is not built in ToS: the
presence of a choice function $f : ℕ \to ℕ$ produces the graph
$\{(n, f(n)) \mid n \in ℕ\}$—a completed infinite object, incompatible
with $P4$.[^8]

The work for which classical mathematics requires the Axiom of Choice is
performed in ToS by the $L5$ mechanism—but *only* for finite families.
The case of infinite families has no analogue in ToS for a principled
reason: simultaneous choice over infinitely many independent places is
structurally incompatible with the process nature of infinity.

**Russell’s paradox.** 
The construction “the set of all sets that do not contain themselves,”
on which Russell’s paradox is built, requires two structural
presuppositions. *First*, the possibility of specifying a set through a
property that objects can have with respect to themselves (that is, the
ambiguity “an object can be both a set and an element of the same
level”). *Second*, a completed totality of all sets.

In ToS both presuppositions are absent. The first is blocked by $P1$: the
hierarchy of levels (Chapter 4) does not admit self-inclusion; an object
of level $L$ cannot contain objects of the same level. The second is
blocked by $P4$: in ToS there is no completed totality of all objects.

In ToS, Russell’s paradox is not an “avoided paradox”: it simply *cannot
be formulated*. The construction on which it is built has no place in the
system.[^9]

**Impredicative definitions through a totality.** 
Definitions of the kind “$X$ is the object having such-and-such a
property among all objects of its type,” in which what is being defined
quantifies over a totality of which it is itself a part, are impossible in
ToS precisely because the system has no corresponding *completed*
totalities. Their role is played by inductive definitions, in which an
object is specified by *listing* constructors, not by selection from a
totality.

#### The Rocq Standard Library: Which Modules Are Not Used

The Rocq standard library contains a number of modules that implement
classical constructions which turned out to be impossible in ToS:

- `Coq.Logic.ClassicalDescription`—the definition of an object through a property, relying on the Axiom of Choice.
- `Coq.Logic.ClassicalEpsilon`—Hilbert’s $\epsilon$-operator, which chooses an arbitrary witness, relying on the Axiom of Choice.
- `Coq.Logic.IndefiniteDescription`—indefinite description, another form of choice.

These modules are not imported in the ToS repository. This is not an exclusion
in the sense of an act of will—it is a natural consequence of the fact
that these modules bring into CIC what ToS does not have (the Axiom of
Choice and its variants). Were they imported, a construction would appear
in the repository that has no ground in the derivation from the act of
distinction. In a comment of the file `ToS_Axioms.v` the corresponding
modules are explicitly marked as unused—this mark is a technical
reminder, not an additional rule.

Having fixed the relation of the constructions of ToS to classical
material—what of the classical is reproducible, what is not, and why
precisely so—we pass to a detailed analysis of the central apparatus that
performs in ToS the work of the Axiom of Choice without accepting it.
This apparatus—the mechanism of status transfer through the structure
$E/R/R$—is unfolded in § 6.6.

**Formalization of the subtopic:** [[math/db/src/foundation/P4_Eliminates_AC.v.md|P4_Eliminates_AC.v]] · [[math/db/src/foundation/P4_Eliminates_ATR.v.md|P4_Eliminates_ATR.v]] · [[math/db/src/foundation/P4_Eliminates_Infinity.v.md|P4_Eliminates_Infinity.v]] · [[math/db/src/foundation/P4_Eliminates_Pi11.v.md|P4_Eliminates_Pi11.v]] · [[math/db/src/foundation/P4CompletedInfinity.v.md|P4CompletedInfinity.v]] · [[math/db/src/foundation/P4ProhibitsAC.v.md|P4ProhibitsAC.v]] · [[math/db/src/foundation/P4ProhibitsImpredicative.v.md|P4ProhibitsImpredicative.v]] · [[math/db/src/foundation/ZFCAxiomLedger.v.md|ZFCAxiomLedger.v]] · [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]] · [[math/db/src/ToS_Axioms.v.md|ToS_Axioms.v]]

## What is built into the Calculus of Inductive Constructions (CIC)

### What Is Built into CIC Structurally

*From the volume — [chapter 1.6, this section](<math/Volume/01 First Distinction and Laws of Logic/06 Axiomatic Minimum and Status Mechanism.md#what-is-built-into-cic-structurally>).*

#### The Setting: The Third Layer

In § 6.1 the formal work of ToS was divided into three layers: the CIC
platform (Layer A), the two technical declarations `classic` and
`L4_witness` (Layer B), and the definitions and theorems of ToS
(Layer C). Sections § 6.2–6.6 analyzed Layer B and part of Layer C. The
present section returns to Layer A—to the platform.

This return is not a digression. The essential fact is that a
significant part of the structural requirements of ToS is *already built
into* CIC—not as axioms declared by someone, but as the arrangement of
the type system itself. This is why the ToS repository manages with only
two technical declarations: the CIC platform is structurally consonant
with the position of ToS, and much of what would otherwise have to be
introduced explicitly is already present in CIC by construction.

To analyze what exactly is built in is to understand exactly *where the
boundary runs* between what ToS adds and what it receives from the
platform. Without such an analysis it is easy to take the built-in
properties of CIC for hidden axioms of ToS—which they are not.

#### The Universe Hierarchy and $P1$

The first thing built into CIC structurally is the *hierarchy of
universes*.

In CIC every type itself has a type. The type Prop (the universe of
propositions) and the type `Set` have the type `Type`$_0$; `Type`$_0$ has
the type `Type`$_1$; and so on—upward along an infinite (in the potential
sense) hierarchy. The essential property of this hierarchy: *a universe
does not contain itself*. There is no type that would be an inhabitant of
itself; `Type`$_n$ always inhabits the strictly higher `Type`$_{n+1}$.

This arrangement is the structural counterpart of the principle $P1$
(Chapter 4): a hierarchy of levels in which an object cannot contain an
object of its own level or itself. CIC implements $P1$ not as a declared
axiom but as a *built-in rule of type formation*: an attempt to write a
type that inhabits itself does not pass type checking—such an expression
in CIC is simply not well-formed.

**Consequence: Russell’s paradox is inexpressible.** 
As already noted in § 6.5, Russell’s paradox cannot even be formulated in
ToS. Now it is clear at what level this is blocked. “The set of all sets
that do not contain themselves” requires an object capable of containing
objects of its own level (including, possibly, itself). In CIC such an
object *cannot be written*: the universe hierarchy does not allow “the
set of all sets” to be expressed as an object inhabiting the same level
as its elements. The paradox is blocked neither by an axiom nor by an
after-the-fact check—it is blocked by the fact that *the corresponding
expression is not a well-formed type*.

In the repository the hierarchy of levels of ToS[^10] is built on top of
the universe hierarchy of CIC: the formal type hierarchy of ToS rests on
the one that CIC already has.

#### Inductive Types and $P4$

The second built-in property is the mechanism of *inductive types*.

In CIC a new type can be specified by listing its *constructors*. The
standard example is the natural numbers: `nat` is specified by two
constructors—`O` (zero) and `S` (the passage to the next). Every
inhabitant of `nat` is the result of a finite number of applications of
constructors: `O`, `S O`, `S (S O)`, and so on. There is no *infinite*
inhabitant—one obtained by an infinite number of applications of
`S`—in `nat`.

This arrangement is the structural counterpart of the principle $P4$
(Chapter 4): what is actually presented is finite, and infinity works
potentially. The inductive type `nat` gives exactly this: each individual
number is finite (obtained in a finite number of steps), and at the same
time every number has a next one (the constructor `S` is always
applicable). Precision is needed here. `nat` in CIC *is* an inductive
type and therefore an object of the language—one *can* quantify over it
(`forall n : nat, …`); it would be wrong to say that “CIC has no type of
all natural numbers.” The type `nat` exists. The question is how ToS
*reads* this type: *not* as a completed set in the set-theoretic
sense—as a totality gathered as a whole—but as a *rule of generation*,
by which every inhabitant is obtained by a finite number of applications
of a constructor. CIC does not compel us to read `nat` as a completed
infinite collection; ToS uses this freedom and reads it as a process. The
difference here lies in the *interpretation* of the type `nat`, not in
its presence or absence.

**The induction principle is derived automatically.** 
For every declared inductive type CIC *automatically* builds the
corresponding induction principle—for `nat` it is `nat_ind`. This
principle is not declared as an axiom: it is a direct consequence of how
an inductive type is arranged. Proofs by induction in ToS rest on these
automatically built principles, not on separate declarations.

#### Computation as a Built-In Rule

The third built-in property is the *computational semantics* of CIC.

The terms of CIC are not static: they *compute*. The application of a
function to an argument is simplified ($\beta$-reduction); definitions
are unfolded; expressions over constructors are computed down to a
result. The equality of two terms in CIC is checked, among other ways,
*by computation*: if two expressions reduce to one and the same thing,
they are equal by definition, without any proof.

This computational part is neither an axiom nor a declaration. It is a
*built-in rule* of the type system: CIC is by construction not only a
language for writing statements but also a language of computation. When
ToS checks that `factorial 5` equals `120`, this is checked *by
computation*—the system unfolds the definition of the factorial and
calculates; no axiom is needed for this.

What is essential for the position of ToS is that computability is built
in. What is defined through a finite procedure of construction *is
computed*—and computed without appeal to anything except the built-in
rules of reduction. This agrees with the process ontology of ToS: the
construction of an object is its computation.

#### Why the Platform’s Consonance Is Not a Proof of the Position

The built-in properties of CIC analyzed above—the universe hierarchy,
inductive types, the computational semantics—are structurally consonant
with the principles of ToS: $P1$, $P4$, the process ontology. There is a
temptation to strengthen this observation into the claim: “CIC *proves*
the position of ToS” or “CIC *confirms* the truth of ToS.” Such a
strengthening would be a methodological error, and it is important to
understand why.

CIC is an *implementation environment*. The fact that ToS can be
implemented in CIC without doing violence to the platform—that the
principles of ToS fit the arrangement of CIC naturally, not against
it—is evidence of the *realizability* of ToS, not of the *truth* of its
initial structural fact. The truth of the position of ToS is grounded by
the derivation from the act of distinction (Chapters 1–4), not by
consonance with any platform.

One can imagine a different type system in which ToS would not fit so
naturally; this would mean only that the given platform is a less
convenient implementation environment, and it would say nothing about
the truth or falsity of the position of ToS. And conversely: the
consonance of CIC and ToS does not make the position of ToS “true because
CIC is arranged this way.”

*The consonance of CIC and ToS works in one direction: it shows that the
position of ToS is *realizable*—that its principles can be carried
through a rigorous formal check without coming into conflict with the
platform. It does not work in the opposite direction: CIC does not
*ground* the position of ToS. The grounding lies in the derivation from
the act of distinction; CIC only shows that this derivation withstands
formalization.*

This result leads to the last substantive question of the chapter. If
`classic` and `L4_witness` are technical declarations, not ontological
foundations; if the built-in properties of CIC are an implementation
environment, not axioms of ToS; then what exactly does the *ontological*
status of the Laws $L1$–$L5$ consist in, and how does it differ from the
status of everything technical? The next section is devoted to this distinction—between ontological Laws and technical
axioms.

**Formalization of the subtopic:** [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]] · [[math/db/src/ToS_Axioms.v.md|ToS_Axioms.v]]

## Formalization of the Topic

15 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/formalization|formalization database]].

[[math/db/src/foundation/BinarityVsTotality.v.md|BinarityVsTotality.v]] · [[math/db/src/foundation/Distinction.v.md|Distinction.v]] · [[math/db/src/foundation/LawsFromDistinction.v.md|LawsFromDistinction.v]] · [[math/db/src/foundation/P4_Eliminates_AC.v.md|P4_Eliminates_AC.v]] · [[math/db/src/foundation/P4_Eliminates_ATR.v.md|P4_Eliminates_ATR.v]] · [[math/db/src/foundation/P4_Eliminates_Infinity.v.md|P4_Eliminates_Infinity.v]] · [[math/db/src/foundation/P4_Eliminates_Pi11.v.md|P4_Eliminates_Pi11.v]] · [[math/db/src/foundation/P4CompletedInfinity.v.md|P4CompletedInfinity.v]] · [[math/db/src/foundation/P4ProhibitsAC.v.md|P4ProhibitsAC.v]] · [[math/db/src/foundation/P4ProhibitsImpredicative.v.md|P4ProhibitsImpredicative.v]] · [[math/db/src/foundation/PrinciplesFromLaws.v.md|PrinciplesFromLaws.v]] · [[math/db/src/foundation/ZFCAxiomLedger.v.md|ZFCAxiomLedger.v]] · [[math/db/src/navier_stokes/TriadicInteraction.v.md|TriadicInteraction.v]] · [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]] · [[math/db/src/ToS_Axioms.v.md|ToS_Axioms.v]]

<script src="/math/db/assets/math-cards.js?v=4c7eb58b5b" data-mc-boot></script>

---

[^1]: The corresponding file is `src/ToS_Axioms.v` in the repository `theory-of-systems-coq`.
[^2]: The corresponding file is `src/TheoryOfSystems_Core_ERR.v` in the repository.
[^3]: The formal check of this arrangement is in the file `src/foundation/P4_Eliminates_Infinity.v` of the repository `theory-of-systems-coq`.
[^4]: The formalization of the mechanism is the function `L5_choose` in the file `src/foundation/P4ProhibitsAC.v` and the theorem `AC_is_L5` in the file `src/foundation/P4_Eliminates_AC.v`.
[^5]: The file `src/foundation/P4_Eliminates_ATR.v`. The theorem `P4_eliminates_ATR0` in it fixes the base and step equations of the iteration (`iterate_pred` at `OZero` and at `OSucc`).
[^6]: The file `src/foundation/P4_Eliminates_Pi11.v`. In it `Program := nat`, and `eval_program` is declared as a `Parameter`; the theorem `P4_eliminates_Pi11` establishes the equivalence of the $P4$-defined quantification `P4_forall_functions` with quantification over `nat`.
[^7]: The file `src/foundation/P4CompletedInfinity.v`, the type `CompletedInfSet`. The theorem `completed_inf_contradicts_P4`.
[^8]: The formal proof of the incompatibility is in the file `src/foundation/P4ProhibitsAC.v`.
[^9]: The formal check is in the file `src/foundation/P4ProhibitsImpredicative.v`, the theorem `P4_dissolves_russell`.
[^10]: The type `Level` and the relation `level_lt` in the file `src/TheoryOfSystems_Core_ERR.v`; the formal hierarchy of ToS is built on top of the universe hierarchy of CIC.
