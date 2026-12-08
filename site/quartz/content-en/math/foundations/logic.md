---
title: "Logic"
description: "Foundations of Mathematics › Logic: The problem of the beginning and the position A = ∃; The limit of formalizing the first principle; The act of distinction and its four moments; The Distinction record in Rocq and its minimality; Prop or bool: logical realism; The co-definition of A and ¬A; Negation: an operation or an aspect; The five laws of logic as theorems; The law of identity (L1); The law of non-contradiction (L2); The law of excluded middle (L3) and the axiom classic; The law of sufficient reason (L4) and L4_witness; The law of order (L5); Paradoxes as construction errors."
translationOf: "math/foundations/logic.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=a5c6f6c1b6" data-mc-css>

A topic of the branch [[math/foundations/index|Foundations of Mathematics]]: 14 subtopics. The text is assembled from sections of chapters 1.1, 1.2, 1.3, 1.4, 1.5, 1.6 and 10.1 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#the-problem-of-the-beginning-and-the-position-a--" data-router-ignore data-no-popover="true">The problem of the beginning and the position A = ∃</a><a href="#the-limit-of-formalizing-the-first-principle" data-router-ignore data-no-popover="true">The limit of formalizing the first principle</a><a href="#the-act-of-distinction-and-its-four-moments" data-router-ignore data-no-popover="true">The act of distinction and its four moments</a><a href="#the-distinction-record-in-rocq-and-its-minimality" data-router-ignore data-no-popover="true">The Distinction record in Rocq and its minimality</a><a href="#prop-or-bool-logical-realism" data-router-ignore data-no-popover="true">Prop or bool: logical realism</a><a href="#the-co-definition-of-a-and-a" data-router-ignore data-no-popover="true">The co-definition of A and ¬A</a><a href="#negation-an-operation-or-an-aspect" data-router-ignore data-no-popover="true">Negation: an operation or an aspect</a><a href="#the-five-laws-of-logic-as-theorems" data-router-ignore data-no-popover="true">The five laws of logic as theorems</a><a href="#the-law-of-identity-l1" data-router-ignore data-no-popover="true">The law of identity (L1)</a><a href="#the-law-of-non-contradiction-l2" data-router-ignore data-no-popover="true">The law of non-contradiction (L2)</a><a href="#the-law-of-excluded-middle-l3-and-the-axiom-classic" data-router-ignore data-no-popover="true">The law of excluded middle (L3) and the axiom classic</a><a href="#the-law-of-sufficient-reason-l4-and-l4_witness" data-router-ignore data-no-popover="true">The law of sufficient reason (L4) and L4_witness</a><a href="#the-law-of-order-l5" data-router-ignore data-no-popover="true">The law of order (L5)</a><a href="#paradoxes-as-construction-errors" data-router-ignore data-no-popover="true">Paradoxes as construction errors</a><a href="#err-analysis" data-router-ignore data-no-popover="true">E/R/R Analysis</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## The problem of the beginning and the position A = ∃

### The Problem of the Beginning

*From the volume — [chapter 1.1, this section](<math/Volume/01 First Distinction and Laws of Logic/01 First Principle A Equals Exists.md#the-problem-of-the-beginning>).*

#### The Regress of Justification

Every mathematical statement requires justification. When we assert that
$\sqrt{2}$ is an irrational number, we rely on a proof; the proof relies
on properties of the integers; the properties of the integers rely on
those of the natural numbers; and the natural numbers are built as an
inductive type with its own formation rules. The chain of justifications
goes *deeper*, and the natural question is this: where does it end? Does
it end at all?

If we suppose that the chain of justifications *has no end*, we obtain
an infinite regress. Each statement rests on the previous one, each
previous one on one still earlier, and so on to infinity. In such a
system *no* statement is justified: justification requires passing
through the whole chain, and an infinite chain cannot be passed through.
A regress without end is, in effect, an *absence* of justification. One
cannot point to what exactly a given particular statement stands on if
its grounds stretch away into infinity.

This result is structural, not rhetorical. Aristotle in the *Posterior
Analytics*[^1] puts it this way: for science to be possible, there must be
*starting points*—statements that we accept *not on the basis of* other
statements. Without such starting points scientific knowledge is
impossible.

In the terminology of the Methodological Introduction, the regress of
justification is a direct requirement of the *Law of Sufficient Reason*.
Sufficient Reason says: every statement requires a ground. An infinite
regress *does not satisfy* this requirement, because it presents no
*actual ground* for any single statement; it only promises a ground at
infinity. Sufficient Reason requires the ground to be *available* at a
definite point of the chain, not postponed into the unreachable. Thus
the problem of the beginning is a consequence of the very work of Logic
on the structure of justification, not the result of an arbitrary
decision that “one has to stop somewhere.”

#### Three Classical Strategies of Stopping

The history of the foundations of mathematics has offered three
different answers to the problem of the beginning. Each answer accepts
the structural necessity of stopping, and each interprets its nature in
its own way.

**Euclid’s strategy: self-evident truths.**  In the *Elements*, Euclid
formulates five postulates and five common notions—statements accepted
without proof. The first postulate, “to draw a straight line from any
point to any point” (trans. T. L. Heath), is not proved; it is accepted
as *self-evident*. The nature of
this self-evidence is substantive: the postulate describes a real
property of geometric objects, one that is seen directly, without the
mediation of other statements. Euclid’s strategy presupposes that the
mathematician has *intuitive access* to the starting points: they are
“seen” to be true.

**Hilbert’s strategy: formal rules of the game.**  In the foundational
program that Hilbert developed at the beginning of the twentieth century,
axioms lose their substantive self-evidence. Axioms are *formal
statements* in a strictly defined language; their function is to set the
rules of inference, not to describe reality. Hilbert is known for the
thesis that instead of “points, straight lines, planes” one can say
“tables, chairs, beer mugs,” as long as the relations given by the axioms
are observed.
For Hilbert, the nature of the starting points is *conventional*: we
*choose* axioms on grounds of convenience, consistency, and
fruitfulness. The substantive truth-value of an individual axiom ceases
to matter; what matters is only the formal consistency of the system as a
whole.

**Brouwer’s strategy: fundamental intuition.**  Brouwer and his
followers in intuitionism rejected both Euclid’s self-evident truths and
Hilbert’s formal conventions. For Brouwer, mathematics is the *mental
activity* of a subject, unfolding in time. The primary starting point is
a *fundamental intuition*: the capacity of consciousness to distinguish
“one step” and “the next step,” thereby producing a sequence. From this
intuition the natural number series is derived, and from the natural
number series all of constructive mathematics. For Brouwer, the nature of
the starting point is *phenomenological*: it is rooted in the structure
of consciousness, neither in external reality nor in choice.

#### What Is Common and What Differs

The three strategies differ in the *nature* of the starting point:
substantive intuition (Euclid), formal convention (Hilbert),
phenomenological givenness (Brouwer). Yet all three agree on one thing:
*a stopping point of justification is necessary*, and this stopping point
has a specific status that sets it apart from the statements inside the
theory. A starting point is not proved; it is relied upon.

The difference shows in how each strategy answers the question “but why
precisely these starting points?” Euclid answers: “because they are
self-evident”—but self-evidence appeals to an intuition that the
formalism itself cannot check. Hilbert answers: “because we chose
them”—but the choice seems arbitrary, and in 1931 Gödel showed that even
the consistency of the choice cannot be established from within the
system itself.[^2] Brouwer answers: “because they are rooted
in the structure of consciousness”—but the phenomenological analysis of
consciousness is not itself a mathematical method.

Each strategy thus *redistributes* the problem of the beginning rather
than *removing* it: what gets justified is the choice of a *type* of
starting point, in place of the starting point itself. The regress
persists, shifting from the level of the theory to the level of the
metatheory. And at the metatheoretical level the discussion takes other
forms—philosophical, methodological, pragmatic. Here it becomes clear
that in the three classical strategies the question of the beginning
stays *within methodology*: it concerns *how* we choose foundations,
while *what* foundations are by their ontological nature lies outside
it.

#### The Aporia of the First Premise

The structure of the problem becomes especially distinct in one
classical formulation—the question of the *first premise* of reasoning.
This question was already discussed in antiquity, in a line going back
to Aristotle and his analysis of the conditions of demonstration. It is
posed thus: *how is the first premise of reasoning to be proved?*

- If we demand a proof of the first premise, it ceases to be first: it becomes intermediate, resting on a still earlier statement. The regress goes off to infinity.
- If we agree that the first premise is *not* proved, we accept something without justification. Yet the *whole* remaining edifice of the theory rests on this unjustified starting point. The rigor of the theory—the ideal of mathematics—turns out to be founded on a nonrigorous foundation.

This aporia can be written in the form of a structural statement:

$$
\begin{aligned}
    &\text{Stopping the regress requires an explanation} \\
    &\text{that cannot itself be regressive.}
  \end{aligned}
$$

This is *the formula of the problem of the beginning*. It outlines a
structural condition that any solution must satisfy; it does not
describe a solution. Any theory of foundations is obliged to say *what
exactly* works as the starting point, *what status* this starting point
has, and *how* handling it differs from handling the ordinary statements
of the theory.

#### The Position of the Volume on the Problem of the Beginning

The question “where to begin?” is not a philosophical decoration placed
in front of the mathematical content of the volume. It is the *first
mathematical question*. Before we formalize number, function, or space,
before we write a single definition in Rocq, we must decide: *what do we
accept* as the condition of the very possibility of this formalization?

In this respect the volume takes a special position relative to the three
classical strategies. It neither *chooses* among them nor
*proposes* a fourth strategy as a methodological alternative on a par
with the previous ones. The present volume works on the ontological basis
established in [[Metaphysics|“Metaphysics”]], and this basis *already gives an
answer* to the question of the nature of the starting point—an answer
that goes beyond methodological choice and moves the discussion into the
ontological register.

In “Metaphysics”, the problem of the beginning is resolved
by *discovering* what is the starting point structurally, not by
*selecting* a suitable starting point (as with Euclid, Hilbert, and
Brouwer)—that is, by discovering what *is* the starting point because it
*cannot not be* the starting point, rather than because we so decided.
This discovery is the work of Logic considering the very primary
givenness of existence.

The content of this discovery is the subject of “Metaphysics”. The
volume rests on its result: the *primary
fact* of existence (written as $A = \exists$), which we shall accept in
the next section and which will serve as the starting point of the
mathematical unfolding. From the standpoint of the present volume this fact is
the *primary givenness* on which mathematical work becomes possible—not
the choice of a strategy and not the proposal of a fourth alternative.

In § 1.2 we consider this primary fact substantively: what it asserts,
why it is not empty, how it witnesses itself. In § 1.3 we show that a
direct attempt to formalize it by the means of Rocq runs into a
structural boundary—and this boundary is ontologically substantive: it
says something important about the relation between a formal system and
what the system stands on. In § 1.4 we pass to the *first
formalizable*—the act of distinction, which will prove to be the first
object that we can write in Rocq and with which the mathematical
work of the volume proper begins.

Correct handling of the boundary between the pre-formal and the
formalizable is the central methodological position of the volume, to
which we shall return many times: in Part IV (in discussing the principle
$P4$—infinity as a property of processes rather than of completed
objects), in Part X (in discussing sets as a mode of consideration), and
in Chapter 14.4 (in discussing the fundamental openness of the category
$\mathbf{ToS}$). Each time the structure of the work will be the same:
*acknowledge* the boundary, *do not attempt* to formalize what lies
beyond it, and *move on* to the nearest formalizable object on this side
of the boundary.

### The Thesis $A = \exists$: A Substantive Discussion

*From the volume — [chapter 1.1, this section](<math/Volume/01 First Distinction and Laws of Logic/01 First Principle A Equals Exists.md#the-thesis-a--exists-a-substantive-discussion>).*

#### The Formula and Its Reading

Having established in § 1.1 that the volume rests on the ontological
resolution of the problem of the beginning given in “Metaphysics”, we can now
present the *primary fact* itself on which mathematical work stands.

This fact is written by the formula

$$
A = \exists,
$$

read as: *something exists*. More precisely: some $A$ *is*, where $A$ is
a variable for *any something*—not a pointer to some particular
object—and $\exists$ is taken as underived: *the very fact of being*,
prior to distinguishing what exactly exists.

The formula $A = \exists$ is neither a definition
nor an axiom. It is the record of a *primary fact*, established in
“Metaphysics” and accepted by the volume as the ground of the further
unfolding. From the standpoint of the metaphysical exposition, this fact
is discovered by analyzing the work of Logic on its own primary
givenness; from the standpoint of the present volume, it is taken *as a
point of support*—that from which mathematical work can begin.

Before considering the substantive content of the formula, let us draw
two lines of demarcation: let us indicate what $A = \exists$ *is not*, in
order to avoid natural confusions.

**Not Anselm’s ontological argument.**  Anselm of Canterbury, in the
*Proslogion* (eleventh century), proposed deriving the existence of God
from the very concept of God as “that, than which nothing greater can be
conceived”: what exists in reality is greater than what exists only in the
mind; therefore, if God is that than which nothing greater can be
conceived, God exists in reality.[^3] The formula $A = \exists$ asserts
nothing of the kind. What is at issue here is the *acknowledgment* of
existence as an initial givenness, not the *derivation* of existence
from a concept. $A$ is simply *something*, about whose existence we can
speak because it already is; it is not “something whose definition
requires existence.”

**Not the Parmenidean $\tau\acute{o} \acute{\varepsilon}\sigma\tau\iota\nu$ as an ontological thesis.** 
Parmenides, in the poem *On Nature*, asserts that what is, is, and what
is not, is not[^4]. The formula $A = \exists$ can be read as akin to this
assertion, but there is an essential difference between them. Parmenides
advances an ontological thesis about the *character of being*: being is
one, motionless, without parts, opposed to becoming. The formula
$A = \exists$ says nothing about the *character* of what exists. It fixes
*only the fact that existence takes place*—without determining *what*
the existing is like or *how much* of it there is. This is a minimal
statement on which the most diverse ontological positions converge.
Parmenides, Heraclitus, Aristotle, Spinoza, Leibniz—all would agree with
$A = \exists$, parting ways in the further description of the character
of what exists.

#### Why the Statement Is Not Empty

A mathematician confronted with the formula $A = \exists$ will naturally
ask: *what in it has content*? If $A$ is an arbitrary “something” and
all that is asserted is that it “exists,” is the formula not empty? Does
it not reduce to the tautology “what exists, exists”?

The substantive content of the formula comes to light when we examine
*the attempt to deny it*. Suppose we have presented the formula
$A = \exists$ and now try to assert the opposite:

$$
\neg(A = \exists)  \text{ i.e. }  \text{“nothing exists”}.
$$

This statement, however, meets a structural difficulty. Its very
utterance requires:

- The *existence* of the one who utters it (the denier).
- The *existence* of the negative statement itself (as an act of thought or speech).
- The *existence* of a context in which the denial has a definite content (the difference between “exists” and “does not exist” must be established).

Structurally: to *deny* existence, one must exist. This is a concrete
logical observation, not a rhetorical objection. If nothing existed,
there would exist neither the denial, nor the act of denial itself, nor
the one who denies—and so the statement “nothing exists” would not be
uttered, would not be thought, would not take place. Performing the act
of denial *presupposes* the very thing that is denied. This is a
*performative self-refutation*, not a formal contradiction within an
already given calculus: the very act of asserting uses what the content
of the assertion denies.

Let us write this structurally. Let $E$ be the statement “something
exists,” and $\neg E$ its denial. Schematically—as a meta-level pointer
to the structure of self-refutation, not as a formula of an already
given object language—this can be written as follows:

$$
\neg E \;\Longrightarrow\; \neg(\text{the statement } \neg E \text{ exists}),
$$

which contradicts the very fact that $\neg E$ *is asserted*. This record is not a proof of $E$ in a formal
system: at this point we do not yet have a formal system, and the record
itself mixes the object level ($\neg E$) with the meta level (the
presence of the assertion). It is an *observation* of the structural
impossibility of denial, not a theorem.

Here it becomes clear what the content of $A = \exists$ consists in.

- Structurally, $A = \exists$ is *not empty*, because its denial is *structurally impossible*. A statement whose denial is impossible *by the inner structure of denial, not by the weakness of the denier*, carries content—the content of *the ineliminability of some “is.”*
- $A = \exists$ *stands opposed to absolute nothingness*—the state that Parmenides called “is not” and that is unutterable: one can neither think nor speak of it without falling into contradiction. The content of $A = \exists$ is precisely the denial of absolute nothingness as structurally inadmissible.
- $A = \exists$ is *a presupposition of the theory*. If nothing exists, there is neither reasoning, nor a reasoner, nor an object of reasoning. The very presence of the present theory—the mathematical work of the volume, the reader, the physical text on which these words are written—is *testimony* that $A = \exists$ holds. Work that did not presuppose the primary fact of existence could not be carried on.

#### Self-Witnessing as the Work of Logic

The structure we have just described—a statement whose denial leads to
contradiction through itself—has a special name in the Methodological
Introduction: *self-witnessing*.

Self-witnessing is the mode in which a statement *confirms itself
through its own nature*, with no need of external justification. In
“Metaphysics” this property is tied to the very nature of
Logic: Logic is self-witnessing through being that which grounds.

Applied to $A = \exists$, this means the following. The paradox of
denial that we considered in the previous subsection *is not* something
external to Logic. It *is* a direct manifestation of the work of Logic
at the most primary level—the work of the Law of Sufficient Reason.

Let us unfold this claim. Sufficient Reason says: every statement
requires a ground. Let us apply Sufficient Reason to the statement
“$A = \exists$”: what is the ground of this statement? And let us apply
it to the denial “$\neg(A = \exists)$”: what is the ground of the
denial? For $A = \exists$ the ground is the very fact of existence
(including the existence of the reasoning, of the assertion, and of the
one who reasons); for $\neg(A = \exists)$ *no ground can be presented*,
because any attempt to present one already uses what is denied.
Sufficient Reason *does not admit* a statement for which a ground is
*impossible*. Therefore $\neg(A = \exists)$ is excluded by the very work
of Logic, and $A = \exists$ is affirmed by that same work.

This gives the following important turn. What looked like a
“paradox”—the self-contradictoriness of denying existence—is the *normal
work of Logic* on its primary structure, not a *paradox* in the sense of
a problem awaiting resolution. Sufficient Reason, applied at the most
primary level, gives $A = \exists$ as the only statement that has a
ground, and $\neg(A = \exists)$ as a statement for which a ground is
*structurally impossible*.

In this sense $A = \exists$ is *the first thing that Logic establishes
about itself* when it turns to the question of existence, *not the first
proposition laid down by “Metaphysics”*. The self-witnessing of $A = \exists$
is Sufficient Reason at work.

#### Substantive Content through the Philosophical Tradition

The formula $A = \exists$ and its self-witnessing status are not our
invention. This thesis belongs to a great
philosophical tradition, and the volume can rely on this tradition as on
*converging independent testimonies* to a structural fact.

**Parmenides.**  Already in the fifth century BCE, Parmenides formulates
the ineliminability of existence as a fundamental philosophical thesis.
In the poem *On Nature* he distinguishes two ways of inquiry: the way of
what *is and cannot not be*, and the way of what *is not and necessarily
is not*[^5].
The second way, however, proves *impassable*: “For thou canst not know
what is not—that is impossible—nor utter it”[^6]. What Parmenides calls “impassability” is precisely the
structural impossibility of denial of which we have spoken: the way of
“is not” cannot be traveled, because traveling it already requires
being.

Parmenides formulates this differently from the way we do here and
builds it into a further ontological thesis about the character of being
(one, motionless, eternal), which this volume does not fully share. But
the *structural core*—the ineliminability of existence through the
impossibility of denial—is established by Parmenides for the first time
in the history of philosophy, and it remains valid.

**Aristotle.**  In Book IV of the *Metaphysics*, Aristotle formulates
the Law of Non-Contradiction—the first principle of all that is and of
all reasoning[^7].
His argument in IV.4 shows that one who denies the Law of
Non-Contradiction cannot say anything without making use of it[^8]. The
structure of the argument is the same as in our discussion of the
self-witnessing of $A = \exists$: *the very act of denial* uses what is
denied. Aristotle applies this structure to the Law of
Non-Contradiction; our “Metaphysics” applies it at a deeper level—to the very
fact of existence.

**Descartes and Augustine.**  The early modern period gives a well-known
formulation of self-witnessing in the context of doubt. In the
*Meditations*, Descartes reaches the point at which radical doubt runs
into its own limit: even supposing that I am deceived about everything,
I cannot doubt that I doubt, and hence that I exist as one who
doubts[^9]. Twelve centuries before Descartes, Augustine formulates the
same discovery in the form *si fallor, sum*—“if I am deceived, I
am”[^10].

Structurally, Descartes’s *cogito* and Augustine’s *si fallor* are
applications of $A = \exists$ to a *particular* case—the existence of
the one who thinks. They show that the ineliminability of existence
manifests itself at the individual level as well: an individual cannot
deny their own existence without falling into contradiction, just as
Logic cannot deny existence as such. The volume does not use the *cogito*
as an independent ground (that is already a step toward subjectivity,
which has a specific place in “Metaphysics”), but it
acknowledges the *cogito* as *converging testimony* to the same
structural fact.

**Heidegger.**  In *Being and Time* (1927) and later works, Heidegger
introduces the *ontological difference* between *being* (*Sein*) and
*beings* (*Seiendes*)[^11]. *A being* is any concrete “something”: a
thing, a fact, an event. *Being* is *that something is*, *the very fact
of the being of anything*, irreducible to any concrete being.

The formula $A = \exists$ is closer precisely to the second—to being in
Heidegger’s sense. $A$ is left indeterminate (any something); $\exists$
fixes *the very fact of being*. This agrees with Heidegger’s program of
a *return to the question of being*, and “Metaphysics”
largely follows this program. The present volume, resting on the ontology of
“Metaphysics”, inherits this distinction without unfolding it to its full
Heideggerian depth.

**Wittgenstein.**  The *Tractatus Logico-Philosophicus*, in § 6.44,
gives a formulation especially close to the content of $A = \exists$:
“*Not how the world is, is the mystical, but that it is*”[^12].
Wittgenstein separates the *how* of the world (the subject matter of
science) from the *that* of the world (the subject matter—in his
view—of mystical contemplation; philosophy, for its part, must remain
silent). The volume does not follow Wittgenstein in his conclusion about
silence, but it fixes the same distinction: $A = \exists$ asserts
precisely the *that* of the world, not the *how*.

This convergence of testimonies—Parmenides, Aristotle, Descartes,
Augustine, Heidegger, Wittgenstein, so different in their epochs,
languages, and methodological stances—upon one and the same
structural fact testifies to its *ineliminability*. $A = \exists$ is
neither our invention nor a thesis on which only
“Metaphysics” insists. It is a structural discovery to which the
philosophical tradition returns at every major stage of its development,
reformulating it in the language of its time.

#### $A = \exists$ and Mathematical Work

A natural objection, for which we must be prepared: “All this is
philosophy. What does $A = \exists$ have to do with the mathematical work
of the volume proper?”

A direct and essential one.

Mathematics as we know it *already rests* on $A = \exists$ at the most
basic level—in the work of the existential quantifier $\exists$. When we
write

$$
\exists x \in ℕ.\; x > 0,
$$

we assert that some natural number greater than zero *exists*. The
quantifier $\exists$ itself, however, is not *defined* within the theory
that uses it. It works at the level of the theory’s very *language*, not
at the level of its content. No definition of $\exists$ can be given by
the means of a theory that does not use $\exists$ or a construction
equivalent to it—we would run into circularity.

In terms of the type theory CIC, on which Rocq is built and on which our
formal apparatus works, two levels must be distinguished here. A type
can be *formed*—that is, be a correct object of the language, built by
the type-formation rules; this does not yet mean that it is *inhabited*.
The inhabitedness of a type means the presence of a *term* of that
type—an object having the given type. Under the Curry–Howard
correspondence, for propositions inhabitedness corresponds to the
presence of a proof. These two levels do not coincide: a type can be
impeccably formed and yet empty—such, for example, is the type `False`
in `Prop`, a correct object of the language that has not a single
inhabitant.

The basic case of an inhabited type: the type $ℕ$ of natural numbers is
inhabited because it has *constructors*—$0$, $S(0)$, $S(S(0))$, and so
on. Each constructor produces a concrete term of type $ℕ$ and thereby
confirms that the type $ℕ$ is *not empty*—that natural numbers *are*.

Therefore the formal inhabitedness of a type is *not identical* to the
first principle $A = \exists$. Inhabitedness is already an *internal*
mode of existence—the existence of a term within a working type system.
The first principle itself lies *lower*: it is the condition for there
being language, types, terms, and formation rules at all—and the very
difference between formed and inhabited, between inhabited and empty.
Let us look closely: the inhabitedness of the type $ℕ$ rests on the fact
that the constructors $0$, $S$ themselves *are*, given in the type
system. And the very fact that they are given—that they can be written,
mentioned, applied—is a manifestation of *the same primary fact*
$A = \exists$. If nothing existed, the constructors would not exist
either; if the constructors did not exist, there would be no type $ℕ$;
if there were no type $ℕ$, there would be no mathematics of numbers.

This does not mean that $A = \exists$ is an “axiom of arithmetic.” It
means that $A = \exists$ *is at a level below the axioms of
arithmetic*—at the level of the conditions of the very possibility of
writing the axioms down. The Peano axioms formulate *properties* of the
natural numbers; they *presuppose* that the natural numbers are. Their
“are” is not introduced by the Peano axioms; the axioms accept it as the
condition of the very possibility of formulating them.

So it is at every level of mathematics. A group exists as a structure
because its elements *are* and the group operation *is*. A topological
space exists because points and open sets *are*. A category exists
because its objects and morphisms *are*. At every level $A = \exists$
works as *the condition of the very possibility* of speaking about the
mathematical objects of that level.

This work of $A = \exists$ remains *implicit* in ordinary mathematical
practice: the mathematician uses the quantifier $\exists$, type
constructors, and notations for objects without asking what “existence”
is in general. The volume makes this work *explicit* at the very first
stage. Having acknowledged $A = \exists$ as the primary fact, we obtain a
ground for the whole further unfolding: we *unfold* the naturals, the
reals, groups, and spaces from that basic “is” which already works at
the ontological level, rather than *postulating* their existence.

In this sense the formula $A = \exists$ is not an “introduction to
mathematics” in the ordinary sense of the word. It is *the presentation
of what mathematics already stands on*, and the condition without which
its unfolding would lack a ground.

Having established the primary fact $A = \exists$ substantively, having
considered its converging testimonies in the philosophical tradition,
and having traced its connection with ordinary mathematical practice, we
pass to the natural question: *can this fact be written in a formal
system*? Can $A = \exists$ be formulated as a statement in Rocq? The
next section is devoted to this question.

## The limit of formalizing the first principle

### The Boundary of Formalization

*From the volume — [chapter 1.1, this section](<math/Volume/01 First Distinction and Laws of Logic/01 First Principle A Equals Exists.md#the-boundary-of-formalization>).*

#### The Natural Attempt

Having established in § 1.2 the primary fact $A = \exists$ as the
substantive ground of the volume, we face a natural question that any
mathematician accustomed to working in a strictly formal system must
ask: *how is this fact to be written in Rocq*?

In other words: if $A = \exists$ is the statement on which mathematical
work stands, should not the first line of our repository be precisely
its record? Should there not be, say, a definition

```coq
Axiom A_exists : True.
```

or some other axiom of this kind, fixing $A = \exists$ as a formal
statement to which all further theorems can refer?

This move seems natural. It corresponds to the usual practice of
mathematical formalization: if there is a statement on which the theory
rests without proof, let us write it down as an axiom. Hilbert’s
foundational program, which we examined in § 1.1.2, requires exactly
this—to define a formal system as a set of axioms and rules of
inference. If $A = \exists$ is the ground of the volume, it must have a
place in the formal system of Rocq in which this volume is written.

This section shows that this natural move *does not work*, and
discovers why it does not. The discovery is no criticism of the method;
on the contrary, it *confirms* the ontology of “Metaphysics” and clarifies
the status of $A = \exists$ as a primary fact rather than a postulate.

#### What the Entry `Axiom A_exists : True` Does

Let us examine carefully what exactly happens if we add to the system
the entry

```coq
Axiom A_exists : True.
```

To understand this, we need to recall what `True` is in CIC, on which
Rocq is built.

`True` is an inductive type with a single constructor:

```coq
Inductive True : Prop :=
  | I : True.
```

The type `True` is *inhabited*: it has the inhabitant `I`. This means
that the statement `True` in Rocq is *already provable without any
axioms*, because the inhabitant `I` provides a direct witness. At any
point of any proof one can write `exact I` and close any subgoal of the
form `True`.

What does the axiom `Axiom A_exists : True` add to the system CIC?
Technically: the name `A_exists`, referring to a witness of the type
`True`. What new information does it give the system? *None*. The type
`True` already had the witness `I`; adding a name for *the very same*
(or an equivalent) witness extends neither the set of theorems nor the
capabilities of the system.

This is the first move in discovering the boundary. The attempt to
formalize $A = \exists$ through the trivial type `True` *degenerates*.
The entry either *tells nothing new* (if it is formally equivalent to
what is already in the system) or *introduces a name without content*
(if it claims something that `True` does not contain, while formally
having the same type).

#### The Attempt through `Inhabited`

A natural objection: “`True` is an unsuitable choice. Let us try another
formalization—say, through the type class `Inhabited`.”

In Rocq and in the standard library `Coq.Logic.Inhabited` there is a
type class asserting that a certain type is *inhabited*, that is, has at
least one inhabitant:

```coq
Class Inhabited (X : Type) : Prop :=
  inhabited_witness : X.
```

(The exact definition in the standard library differs slightly, using
`inhabits`, but this is immaterial for our discussion.)

If we wanted to formalize “something exists” through this construction,
the attempt would look like this:

```coq
Axiom A_exists_inhabited :
  exists (X : Type), Inhabited X.
```

or, equivalently,

```coq
Axiom A_exists_inhabited :
  exists (X : Type) (x : X), True.
```

Here we have tried to write the statement “there exists a type that has
an inhabitant”—in other words, “something exists” in formal form.

This move does not work either—but in a way different from the first.

**In substance.**  In the system CIC we already have, for example, the
type `unit` with its single inhabitant `tt`, or the type `nat` with the
inhabitants `0, 1, 2, …`—and so on. The statement “there exists a type
that has an inhabitant” is *already provable* in CIC, without any
axioms:

```coq
Theorem some_type_inhabited :
  exists (X : Type) (x : X), True.
Proof.
  exists unit. exists tt. exact I.
Qed.
```

Declaring this statement an axiom is redundant: it is provable as it
stands. If instead we try to declare as an axiom precisely “the
existence of something *prior to* particular types” (without presenting
`unit` or `nat` as a witness), we will need *something that is a type*
and yet *is not any of the types already defined*. There is no such
object in CIC.

**Structurally.**  To prove `Inhabited X` for some `X`, one needs a
*concrete inhabitant*. Otherwise the proof is impossible. But if
confirming the existence of `X` requires its inhabitant, and inhabitants
are objects that *already* exist in the type system, then we have
returned to the same question: *where* do these objects in the type
system come from? The answer: they appear *through the work of the type
system itself, which rests on CIC, which in turn rests on the fact that
existence *is**.

This is the same circularity as in the first attempt, only more
explicit. To formalize $A = \exists$ through `Inhabited`, one must
present a type with an inhabitant. But *presenting* a type with an
inhabitant *already uses* the fact that types and inhabitants *are*.
Formalizing $A = \exists$ requires $A = \exists$ as the condition of its
very possibility.

#### The Structure of the Boundary

Two attempts—through `True` and through `Inhabited`—are enough to see
the structure of the discovery. One could try several more
variants—through `ex` in the standard library, through more general type classes,
through higher sorts of types—but in every case *one and the same*
structure will be found:

- Either the entry is formally equivalent to what is already in CIC *without any axiom*, and adding it is redundant.
- Or the entry requires for its proof the *presentation* of a concrete existing object, *and this presentation is exactly what we were trying to formulate as an axiom*.

In both cases $A = \exists$ *cannot be written* as an independent
statement of the formal system. This is not because we have failed to
find the right formulation. It is because *the formal system itself
already works on the ground of $A = \exists$*, and the attempt to write
this ground from inside the system runs into a structural circularity:
the ground is *the condition of the very possibility* of the system; it
*is not* an object of the system.

Let us write this structure formally. Let $S$ be a formal system with
language $L(S)$—the set of well-formed formulas that $S$ is able to
express. A statement $\phi$ is written in the system $S$ if
$\phi \in L(S)$.

**Claim.** 

Within an already given formal system $S$, every formula that claims to
express $A = \exists$ as the ground of the system itself falls into one
of two situations:

1. it becomes an ordinary internal formula or axiom of the system $S$—and thereby already presupposes the language, rules, and objects of $S$;
2. it degenerates into the trivial inhabitedness or provability of what $S$ already has.

Consequently, $A = \exists$ cannot be an *internal ground* of the system
$S$ in the same sense in which an ordinary axiom is an internal ground
of a theory. It can only be a *pre-formal condition of the possibility*
of formalization itself.

We do not prove this claim formally: in the strict sense, no such proof
exists, because what is at issue is a metatheoretical observation, not a
theorem within one system. We *discover* it through the analysis of
concrete attempts (as was done in the subsections “What the Entry Axiom
A_exists : True Does” and “The Attempt through Inhabited”) and through
structural reasoning about the status of formal systems as technical
implementations of an already-working Logic (see the Methodological
Introduction, the section on Logic as the structure of being).

**The boundary is ontologically substantive.**  The thesis of the section “The
Structure of the Boundary” should not be read as a defect of the method
or a limitation of formalization. It is the *discovery* of a structural
property of what we are trying to write down. The boundary says:

> $A = \exists$ is *not an object formalizable within a formal
> system*; it is *the condition of the very possibility of a formal system*.

In other words: the attempt to write $A = \exists$ in Rocq is like an
attempt to paint the whole room in which the painter stands from inside
the picture itself—without stepping beyond the canvas. The image could
include a mirror reflecting part of the room with the painter, but both
the mirror and its observer ultimately remain *outside* the picture
itself. Internal formal means cannot encompass the condition of their
own possibility.

In the terms of “Metaphysics”: Logic cannot be written in
a formal system, because a formal system *is* a technical implementation
of Logic, not Logic itself; $A = \exists$ cannot be written in a formal
system, because a formal system *works* on the ground of the fact of
existence without defining it.

#### Connection with the Incompleteness Theorems

Here one important clarification is in order, especially for a reader
familiar with Gödel’s results. The thesis of the section “The Structure of the
Boundary” *is not* Gödel’s incompleteness theorem, but it is
*structurally akin* to what Gödel showed.

Gödel’s first theorem[^13] establishes that in any consistent formal
system $S$ capable of expressing arithmetic *there exist true statements
about the natural numbers that are not provable in $S$*. These
statements belong to the language $L(S)$—that is, they are *expressible*
in $S$—but their proof lies beyond $S$.

The thesis of the section “The Structure of the Boundary” is different. It speaks not
of the *unprovability* of a formula in the system but of the fact that
$A = \exists$ cannot be an *internal ground* of the system. Every formula
claiming to express $A = \exists$ as the ground of $S$ either becomes an
ordinary internal formula of $S$ (and thereby already presupposes the
system) or degenerates into a triviality. Here the boundary lies between
what the system *states* within itself and what is *the condition of its
own possibility*, rather than between the expressible and the provable.

The difference can be pictured as follows:

- Gödel: within a formal system there are expressible but *unprovable* formulas. The boundary lies between the *expressible* and the *provable*.
- The present volume: for $A = \exists$ the boundary lies *earlier*—between *what is expressible by the formal system* and what is *the condition of the possibility* of this formal system. The boundary lies between the *expressible* and the *presupposition of expressibility*.

These boundaries are not identical, but they belong to one structural
type: *both* are discoveries that a formal system has a *limit*—something
that lies in its relations to its own ground rather than in its content.
Gödel showed a limit within the system; here we fix a limit *at the
entrance* to the system, before the first axiom is written.

In the Methodological Introduction we said that formal systems are
*technical implementations* of Logic. Gödel adds: even as technical
implementations, they are *incomplete*—they cannot encompass everything
that Logic establishes at their level. The thesis of the section “The Structure of the
Boundary” says: they cannot encompass the conditions of their own
possibility either. Both discoveries clarify the status of a formal
system as a *means*, not as a *ground*.

#### Objections and Replies

The natural objections to the thesis “The Structure of the Boundary” are
worth stating explicitly.

**Objection 1.**  “Perhaps we simply have not found the right
formalization. There must be a better formulation in which $A = \exists$
is expressible without circularity.”

*Reply.* Every concrete attempt displays *the very same* structure—either
degeneration into triviality or a return to the condition. This is a
consequence of the *nature* of $A = \exists$ as a condition of the formal
system, not an imperfection of one particular formulation. It is like
the impossibility of defining the operation of equality through
equality, or of deriving the rules of inference from those very rules:
the structure does not allow it.

Moreover, the argument in the subsection “The Structure of the Boundary”
was *structural*, not tied to a particular formulation: to express
$A = \exists$ in $L(S)$, one must either use the inhabitants of the
system (but their existence is exactly what we are trying to write down)
or introduce an entry formally equivalent to truths the system already
has (and then the entry tells nothing). No “new, better formulation”
gets around this structural dilemma.

**Objection 2.**  “But Hilbert’s program works—we postulate axioms and
develop the theory. Why does this not work here?”

*Reply.* Hilbert’s program postulates axioms for *particular* objects:
the Peano axioms for the natural numbers, the axioms of geometry for
points and lines, the group axioms for elements and an operation. These
axioms are inside the formal system, fixing *properties* of definite
objects. They work *within* an already-accepted $A = \exists$; they do
not *axiomatize existence as such*.

This is easy to see. The Peano axiom “there exists $0 \in ℕ$” is the
*presentation* of the particular object $0$ as an element of the type
$ℕ$, given that both $0$ and $ℕ$ *are* as objects of the language; it is
not an axiomatization of existence. The axiom works at the level of the
*properties* of $ℕ$, not at the level of the *presence* of $ℕ$. The present volume
does not reject Hilbert’s program at its own level; it points out that
*below* the axiomatic level lies the condition of the very possibility
of these axioms, and that this condition has a different status.

**Objection 3.**  “ZFC has the axiom of the existence of the empty set:
$\exists x. \forall y. y \notin x$. This is a *direct* axiomatization of
existence. Why does it work there but not here?”

*Reply.* The empty set axiom in ZFC axiomatizes *the existence of a
particular set with a definite property* (being empty). It works within
the already-accepted language of first-order predicate logic. All the
linguistic elements of this language *are*—they are *presupposed* before
the axiom. Before the empty set axiom is written down, ZFC already
*works on the ground* of the facts that (a) there is a predicate
language, (b) there are formulas of this language, (c) there are
variables and the existential quantifier, (d) there is the membership
relation $\in$, (e) there is a mode of reasoning about sets as objects of
the theory.

The symbol $\emptyset$ itself appears only *after* this—as the notation
for an object whose existence and uniqueness are established within the
theory; it is not a primitive symbol of the language. All the listed
items are manifestations of $A = \exists$ *at a level below the axiom*.
The empty set axiom axiomatizes the existence of *one particular set*;
it does not axiomatize existence *in general*. The volume does not
criticize ZFC for this: ZFC *makes no claim* to axiomatize existence in
general, and it works correctly within its own framework. We merely
point out that the question of *existence in general*, unlike the
existence of the empty set, has a different status and is not subject
to axiomatization in the ordinary sense.

**Objection 4.**  “Then philosophy is not mathematics. Perhaps there is
no need to introduce any form of $A = \exists$ at the very beginning;
perhaps we should simply start from particular axioms, as ordinary
mathematics does?”

*Reply.* This is indeed a possible approach—it is how ordinary
mathematics works. The present volume does otherwise *for two reasons*.

First, ordinary mathematics, without asking about $A = \exists$,
*implicitly* accepts it at every step. The volume makes this explicit in
order to *present* the ground that works in any case, not in order to
change ordinary work.

Second, and more important: the next chapter (Chapter 2) unfolds the
*first formalizable* object—the act of distinction. This object
*implicitly* rests on $A = \exists$, like any formal construction. But
in Chapter 3 the act of distinction will become the ground for *deriving*
the laws of logic as theorems of Rocq. For this structure to work—for it
to be clear what the act of distinction itself stands on and in what
relation it stands to Logic (which, as we know from the Methodological
Introduction, is ontologically primary)—$A = \exists$ must be fixed
*before* formalization. Otherwise the act of distinction would appear as
the “first principle” in the formal sense, which is ontologically wrong:
it is the *first formalizable*, not the *first as such*.

The distinction between the *first as such* ($A = \exists$, pre-formal)
and the *first formalizable* (the act of distinction, written in Rocq) is
the central methodological work of Chapter 1 and Chapter 2. The volume
makes this distinction explicit so that it works throughout all the
subsequent parts.

Having established the structural boundary of the formalization of
$A = \exists$, considered its substance, and answered the natural
objections, we pass to the last section of Chapter 1—a description of
how the volume handles this boundary and of the step that follows its
acknowledgment.

### What to Do with the Boundary: The Transition to the Act of Distinction

*From the volume — [chapter 1.1, this section](<math/Volume/01 First Distinction and Laws of Logic/01 First Principle A Equals Exists.md#what-to-do-with-the-boundary-the-transition-to-the-act-of-distinction>).*

#### Not to Explain, but to Move On

Having established in § 1.3 the boundary of the formalization of
$A = \exists$ and discovered that this boundary is ontologically
substantive, we face a natural methodological question: *what next*?

Several answers to this question are possible. One path is to *unfold*
the discussion of the boundary. Whole volumes could be devoted to
analyzing what lies on the other side: the relation between Logic and a
formal system, the nature of the condition, the asymmetry between the
expressible and the presuppositions of expressibility. In the twentieth
century Heidegger, Levinas, and Derrida devoted substantial texts to this
work, and each of them is a philosophical tradition of its own, with its
own terminology, methodology, and subtleties.

The volume does not take this path. This is not because the path is
unimportant or fruitless; the task of the volume is simply different.
The present volume is a mathematical unfolding on the ontological basis
established in “Metaphysics”. The detailed discussion of the boundary between
the pre-formal and the formal belongs to the metaphysical exposition and
receives its full development there. The volume *inherits* the
result of this analysis and moves on to its own task.

The strategy of the volume with respect to the boundary is as follows:

> Acknowledge the boundary of formalization, do not try to *shrink* or
> *bypass* it, and move on to the nearest formalizable object on this
> side of the boundary.

This is a working method, not a philosophical digression. The
acknowledgment of the boundary was made in § 1.3 (the Proposition “The
Structure of the Boundary”). Now we must take the second step: *find*
the object that, resting on $A = \exists$, is the *first* thing the volume
can write formally—that is, formalize in Rocq and work with as an object
of mathematical theory.

In other words, the question changes. We no longer ask *what is
$\exists$?*—a question that leads into “Metaphysics”. We
ask *what is the first formalizable after $\exists$?*—a question that
leads into Chapter 2 and beyond.

This shift—from *ontology* (what is) to *operational ontology* (how to
work with it)—is characteristic of the whole volume. The volume
does not stop at every boundary for a substantive analysis of it; it
*fixes* boundaries where they occur and *passes on* to working with what
lies on this side of the boundary. This strategy will recur many
times—in Part IV (the boundary separating completed actual infinity as
an object from infinity as a property of processes; the principle $P4$),
in Part X (the boundary of “the set as a primary object”),
and in Chapter 14.4 (the boundary of “the universe of everything,” the
openness of the hierarchy). Each time the structure of the work will be
the same: *acknowledge*, *do not shrink*, *move on*.

#### Tracing the Conditions: Applying Sufficient Reason to $A = \exists$

To find the first formalizable after $A = \exists$, we neither *choose*
it from a list of possible options nor *postulate* a convenient object.
We *trace* the work of Logic on the very fact $A = \exists$ and fix what
this work discovers. This is a discovering move, in keeping with the
very nature of $A = \exists$ as a fact (not an axiom); to whoever traces
it attentively, something opens up that was there all along—*already
working* in the very primary givenness of existence, neither chosen nor
assigned.

The course of the discovery is as follows. We have $A = \exists$ as a
primary fact. We apply to it the *Law of Sufficient Reason*: what are
the conditions that make this fact possible? What *must be* for the
existence of anything to take place? This is not a rhetorical question;
Sufficient Reason is the work of Logic, and Logic by its nature leaves
no fact without a ground.

The detailed discovery of these conditions is the task of
“Metaphysics”. For the present volume it is enough to rest on its result and
briefly repeat what is essential.

“Metaphysics” shows that for the existence of anything to take place, *there
must be a structure* in which the distinguishable *would be*
distinguishable. Namely:

- What exists must be *identical to itself*—otherwise it would not be a determinate *something* but would merge into the indistinguishable. *The Law of Identity*.
- What exists cannot at once *be* and *not be* in the same respect—otherwise the very difference between “is” and “is not” would lose its meaning, and $A = \exists$ would assert nothing. *The Law of Non-Contradiction*.
- The distinguishable must *unfold* in a structure where one thing is the condition for another—otherwise all distinctions would arise simultaneously and without relation to one another, which is chaos, not structure. *The Law of Order*.

These are *conditions* that Sufficient Reason, applied to $A = \exists$,
discovers to be *necessary*—*not axioms we have arrived at* and *not
rules we have chosen*. Without any one of them the existence of anything
is impossible.

Derived from Identity and Non-Contradiction is the *Law of Excluded
Middle*: if something *is* (Identity) and cannot be at once itself and
not itself (Non-Contradiction), then between “is” and “is not” *there is
no third*—nothing that would be neither the one nor the other. In
“Metaphysics” this law is recognized as derived; in the
formalization of the present volume, as we recall from the Methodological
Introduction, it receives the status of an independent $L3$ for
technical reasons of Rocq.

These laws—Identity, Non-Contradiction, Excluded Middle (derived),
Order—are *the structure of Logic itself*, which makes the fact
$A = \exists$ possible. They are ontologically *primary*: they do not
*follow* from existence; they are *its conditions*. “Metaphysics” unfolds
this picture in full; the volume accepts it and passes on to its properly
mathematical task.

*The position of Sufficient Reason.* Sufficient Reason does not enter
this list as one more law. Sufficient Reason is a *meta-law*, the very
action of Logic through which the listed laws are discovered as
conditions. Applying Sufficient Reason to $A = \exists$ is precisely the
move by which the other laws were revealed; Sufficient Reason works
*over* them, not *alongside* them. This agrees with the thesis of
“Metaphysics”: Sufficient Reason is grounding itself, not one
of the grounded. Later we shall see that in the act of distinction, too,
Sufficient Reason acts as the meta-structure in which all four fields of
the record work, rather than as one of its conditions.

Here it is important to distinguish the ontological and formal levels at
once, so that no terminological ambiguity arises later. In the
ontological exposition, Sufficient Reason is a meta-law—the very action
of Logic, which demands a ground. In the formal record of the volume,
this action has several distinct technical traces, and they must not be
confused. In the structure `Distinction` it shows itself as the
self-grounding of distinction: from the positive side follows the
negation of the negative one. In the axiomatic layer it shows itself
differently—as the requirement of a definite witness for individual
existence. And throughout the volume it works as the general
methodological principle of an explicit ground. These technical traces
neither *exhaust* Sufficient Reason nor are *identified* with it: each
expresses only one working side of the meta-law within the formal
system. When below we speak of the law $L4$ as a theorem of the
formalization, what is meant is precisely one of these traces, not
Sufficient Reason in its ontological fullness.

#### The Simplest Manifestation of the Laws: The Act of Distinction

Having established that the conditions of existence are the laws of
Logic, we can now pose a mathematically precise question: *what is the
simplest structural movement in which these laws manifest themselves
jointly and which is accessible to a formal record*?

This question is a question of *ascertainment*, not a question of
choice. The laws of Logic work always and everywhere there is existence;
but the simplest structural movement in which they manifest themselves
*as a single whole* has a definite form. This form we discover; we do
not invent it.

The simplest structural movement is the *division* of some “is” into a
positive and a negative side. Let us examine it carefully:

- The positive side is what *is* in the sense of the division being made. The statement `positive`. The Law of Identity applies to it: the positive side is identical to itself—`positive` is `positive`.
- The negative side is what the positive *is not*. The statement `negative`.
- The Law of Non-Contradiction requires that the positive and the negative cannot hold at once. `exclusive`: $\neg(\texttt{positive} \wedge \texttt{negative})$.
- Between the positive and the negative there is no third; together they exhaust the possible sides of the division. `exhaustive`: $\texttt{positive} \vee \texttt{negative}$. (This is Excluded Middle, derived from Identity and Non-Contradiction in the ontology of “Metaphysics” but written in the Rocq formalization as an independent field.)

Over all this works the *Law of Sufficient Reason* as a meta-law.
Sufficient Reason is *the very action of Logic* in which distinction
takes place; it is not one of the four laws listed. Let us unfold this
claim in substance.

Without Sufficient Reason, the division of what exists into the positive
and the negative would be an act without a ground—a random cut in
something that has no cause in itself to be cut in just this way.
Sufficient Reason *makes* distinction *possible* by requiring that for
something to be distinguished there must be a *ground* for the
distinction—a contentful side that *is*, and a side that *is not*,
resting on the first. Each field of the record of the act of distinction
works not *by itself* but through Sufficient Reason:

- The field `positive` has content because there is a ground for asserting it; Sufficient Reason requires that this content be presented.
- The field `negative` has meaning because there is a ground for the negation: precisely *this*, and nothing else, is posited as absent.
- The field `exclusive` requires a ground for exclusivity: *why exactly can these two sides not coincide*? Sufficient Reason requires that exclusivity rest on the structure of the division itself rather than be an arbitrary condition.
- The field `exhaustive` requires a ground for exhaustiveness: *why exactly do these two sides together cover everything*? Sufficient Reason requires that exhaustiveness be a manifestation of the structure rather than an accidental addition.

In this sense Sufficient Reason is the *meta-law* of structure—the law by
which the other laws work. Each of the four fields of the act of
distinction works through Sufficient Reason; and the act of distinction
itself, as a structural whole, is *the work of Sufficient Reason on the
simplest possible content*—on the very fact that something is, in which
no further distinctions have yet been made.

 Thus the act of distinction is *the simultaneous
manifestation of all the laws of Logic*: of Identity and
Non-Contradiction in the content of the fields; of Excluded Middle in
their jointness; of Sufficient Reason in the very work of distinction as
a grounded act. None of the laws can be removed without the structure
falling apart: remove Identity, and `positive` ceases to be determinate;
remove Non-Contradiction, and `exclusive` loses its force; remove
Excluded Middle, and `exhaustive` becomes arbitrary; remove Sufficient
Reason, and the act of distinction itself loses its ground, becoming
random.

This is the *minimal structure* in which the work of Logic is expressed
in full. There is nothing smaller: anything smaller would not contain all
the laws; anything larger would already contain additional structures
not justified at this level (relations between divisions, properties of
each side, a hierarchy of divisions—all of this will come in later
chapters).

This structural movement we call the *act of distinction*. And it is
precisely this act that the volume *discovers* as the first
formalizable: it ascertains this act as the simplest manifestation of
all the laws of Logic (including Sufficient Reason) accessible to a
record in Rocq; it neither chooses nor assigns it.

#### In What Sense the Act of Distinction Is “First”

The word “first,” applied to the act of distinction, requires precise
clarification, since it works in several senses at once, and it is
important not to confuse them.

**First in the ontology: generating time.**  In [[Metaphysics|“Metaphysics”]], time begins with the first act: “The first act is the first moment: time begins.” Before the first act, Logic and the Source exist, but there are no events; accordingly, there is no sequence; and there is no time either. Time *is born* in the very act of distinction—as the structure of the sequence of acts that starts from the first distinction.

In this sense the act of distinction is *temporally first* in the most
exact sense of the word: it *generates* time itself as a structure. Not
“first there was one distinction, then another in time”—but *in this
first act time begins to be*, and all subsequent distinctions are placed
along this structure of sequence.

The present volume does not unfold this ontology in its fullness: that is the work of [[Metaphysics|“Metaphysics”]], and a reader who wishes to obtain it should turn to it. But the volume
*inherits* the result: the act of distinction is the act through which
time itself becomes possible as a structure, not one of many events
occurring in time.

**First in the record of the volume: structurally basic.**  In the
mathematical work of the volume the act of distinction plays the role of
the *first formalizable*: the first object that is written in Rocq and
from which what follows is *derived*. This role is *structural*, not
temporal (it asserts neither the order in which the chapters were
written nor the order of the author’s research): the act of distinction
lies at the foundation of the deductive chain, and every
subsequent object of the volume (number systems, functions, spaces,
categories) unfolds from it through a sequence of formalizations.

This structural role agrees with temporal primacy in the ontology:
precisely because the act of distinction generates time itself as a
sequence, it also turns out to be that with which any structural chain
*begins*. Not “because we ordered it so,” but because without it there
would be no sequence—neither ontologically (time) nor structurally
(deduction).

**First in the record in Rocq: technically prior.**  In the repository
`theory-of-systems-coq` the record `Distinction` historically appeared
earlier than the other main structures and serves as the basis for
further definitions. This is a technical fact about the order of files
and theorems in the repository, with no claim to an ontological
statement.

All three senses of “first”—ontological (generates time), structural
(basic for deduction), technical (priority in the repository)—agree with
one another, but they have different grounds and work at different
levels. When we say that the act of distinction is *the first
formalizable in the volume*, we use all three senses at once, since in
our case they coincide on one object.

The properties of the act of distinction as the first formalizable—that
it rests on $A = \exists$ without being identified with it; that it is
formalizable in CIC; that it is minimal; that further structures are
derivable from it (the laws of logic as theorems, typing, the
co-definition of positive/negative)—are *observable characteristics* of
the discovered object. They do not *guide a choice* (because there was
no choice); they *record what the discovered object has*.

#### A Preview of the Act of Distinction

The first formalizable in the volume is the act of distinction. It will be
introduced and unfolded in Chapter 2; here we merely outline what
Chapter 2 will contain.

The *act of distinction* is formalized in CIC as a record with four
fields:

```coq
Record Distinction := mkDistinction {
  positive    : Prop;
  negative    : Prop;
  exclusive   : ~(positive /\ negative);
  exhaustive  : positive \/ negative
}.
```

Here `positive` and `negative` are two statements representing the
positive and the negative sides of the distinction; `exclusive` is the
statement of their mutual exclusion; `exhaustive` is the statement of
their joint exhaustiveness (between the positive and the negative sides
there is no “third” in the form of an empty space).

In substance, `negative` is read as the negative side of the
positive—what the positive *is not*. Technically, however, the field
`negative` in the record `Distinction` is left an *independent* field of
type `Prop`: the record does not require the syntactic equality
`negative = ~ positive`. The connection between `positive` and
`negative` is given by the proofs of `exclusive` and `exhaustive`, not by
an equality. The canonical case is the construction `distinction_of`,
which builds a distinction from a proposition $P$ by choosing the
negative side equal to $\neg P$; but the general record `Distinction` is
wider: it keeps a broader structural form, leaving the negative side an
explicit field of the act. This distinction between the general and the
canonical case will be important in Chapter 2.

The type `Distinction` is a record with four fields, and each of its
instances is a *particular* distinction, given by particular `positive`
and `negative` together with confirmations of their exclusivity and
exhaustiveness. This is the first *explicitly constructive* object of
the volume: a formal construction that Rocq accepts into its language and
that one can work with—not a mention, not a description, not a
reference.

Chapter 2 will consider the nature of each of the four fields; the
reason for typing in `Prop` (rather than in `bool`—a central
methodological position connected with logical realism); the
construction `distinction_of`, which builds the corresponding
distinction from any proposition $P$; and the minimality of the record
(the necessity of each field).

Chapter 3 will show that the laws of logic $L1, L2, L3, L4$ are
*derived* from the structure `Distinction` as theorems of Rocq about the
properties of this record. The Law of Order $L5$ will be included in the
unified scheme of laws, but it is not extracted from the four fields of
`Distinction` as directly as $L1$–$L4$: its formal carrier is a separate
structure of levels, `Level`, with the relation `<<`. Therefore $L5$ is
the next layer of the formalization, connecting the act of distinction
with the hierarchy; its status will be discussed separately.

The later chapter on the co-definition of the positive and the negative
will unfold *co-definition*: one cannot build a `Distinction` having
only one of the sides. The positive and the negative *co-arise* in the
act itself, and this co-arising structure is the basis for the further
understanding of dualities in the volume.

The later chapter on the axiomatic layer of Rocq will spell out the
technical axioms on which work with `Distinction` rests (`classic` and
`L4_witness`), and will unfold for the first time the mechanism that
replaces the Axiom of Choice—the transfer of status through E/R/R with
the use of $L4$ and $L5$.

Chapter 7 will gather the ontological positions of the volume, to which
it will return throughout all subsequent parts.

#### What We Have Gained

Before closing § 1.4 (and with it Chapter 1), let us sum up what has been
achieved, since this result matters not only for Chapter 1 but for all
the further work of the volume.

The boundary of the formalization of $A = \exists$ has been neither
*discarded* nor *ignored*. It has been *fixed* where it structurally
lies—between the formal system and the condition of its possibility.
This is the correct way to handle the boundary: *do not try* to write it
down (which, as we saw in § 1.3, leads to degeneration or circularity),
and *do not pretend* that it is absent (which would be carelessness, a
hidden appeal to what has been denied recognition).

Within the formal system, the volume has a concrete ground: the act of
distinction as the first formalizable. From it are derived the laws of
logic (Chapter 3), typing (Chapter 2.4), and the ontology of the
positive-negative (Chapter 4). The further work of the volume receives a
firm foundation in the form of a formal object on which it rigorously
stands.

At the same time $A = \exists$ remains a *pre-formal ground* to which
the volume refers—through the Methodological Introduction, through the
discussion in Chapter 1, through the returns to it in later
parts—but which it does not *appropriate* into its formal language. This
is respect for the structural boundary. What is ontologically primary
(Logic, $\exists$, Sufficient Reason as the action of Logic) remains
*outside* the formal system and belongs to “Metaphysics”.
What is mathematically the *first formalizable* (the act of
distinction) becomes the central object of Chapter 2 and the foundation
of the whole present volume.

#### Connection with the Whole Volume

The strategy unfolded in Chapter 1—*distinguish the pre-formal and the
formal, acknowledge the boundary, move on to the nearest
formalizable*—is the *methodological matrix* of the volume. This matrix
will work at different levels through all 20 parts. A brief preview of
the most important returns:

- **Part IV.** The principle $P4$: infinity is a property of processes, not of completed objects. No exclusion is introduced here; what is *stated* here is a structural fact about the nature of infinity—infinity as a completed object does not exist, since completedness and inexhaustibility are incompatible characteristics. What exists is an infinite *process* as an actual entity, unfolding step by step. The first formalizable in this ontology is `RealProcess` as a function $ℕ \to ℚ$: the primary object of analysis, from which the functions that $ℝ$ performs classically are then reconstructed.
- **Part X.** Sets as a mode of consideration. The boundary lies between the list as an ontologically primary structure and the set as an abstract “already-gathered” object. The first formalizable on this side of the boundary is the list as an inductive type, on which an operator works in a mode that ignores some of the attributes.
- **Chapter 14.4.** The fundamental openness of the category $\mathbf{ToS}$. The boundary lies between the concrete levels of the hierarchy $\Sys(L_0), \Sys(L_1), …, \Sys(L_n)$ and a hypothetical “universe of everything,” which this volume does not formalize as a completed object. The first formalizable on this side of the boundary is the very scheme of transition between levels (the functors `forget` and `embed` with their adjunction).

In each case *one and the same* matrix works:

1. Discovery of the boundary: the substantive observation that some object (actual infinity, the completed set of everything, the universe of types) cannot be formalized without degeneration or circularity.
2. Acknowledgment of the boundary: fixing that the object *is not subject* to formalization in the volume, and keeping respect for this fact rather than attempting to get around it.
3. Movement to the nearest formalizable: finding the object that, resting on the pre-formal, is the *first* formalizable on this side of the boundary.

In this sense Chapter 1 is not only an introduction to Part I but *a
model of the methodology of the whole volume*. Each subsequent
discovery of a structural boundary will repeat the structure of
discovery unfolded here—but in the context of concrete mathematical
work. Having mastered this structure in Chapter 1, the reader has an
instrument that will work many times over.

Chapter 1 is complete. The next chapter unfolds the act of
distinction—the first formalizable—as a full-fledged mathematical
construction: a record with four fields, typed in `Prop`, formalized in
Rocq, and ready to serve as the ground for all the further work of the
volume.

**Formalization of the subtopic:** [[math/db/src/foundation/Distinction.v.md|Distinction.v]] · [[math/db/src/foundation/DistinctionCoDefinition.v.md|DistinctionCoDefinition.v]] · [[math/db/src/LevelForgetFunctor.v.md|LevelForgetFunctor.v]] · [[math/db/src/process/ProcessCore.v.md|ProcessCore.v]] · [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]] · [[math/db/src/ToS_Axioms.v.md|ToS_Axioms.v]]

## The act of distinction and its four moments

### From “Is” to “Distinguished”

*From the volume — [chapter 1.2, this section](<math/Volume/01 First Distinction and Laws of Logic/02 Act of Distinction and Its Record.md#from-is-to-distinguished>).*

#### The Indistinctness of Existence before Distinction

Chapter 1 established the primary fact $A = \exists$, discovered the boundary of its formalization, and pointed to the act of distinction as the first formalizable. Now, at the beginning of Chapter 2, we are to *unfold* this pointer: to consider the act of distinction no longer methodologically (as the point to which the present work passes after acknowledging the boundary) but *in substance*—what exactly takes place in it, what its structure is, and why it is fit to serve as the ground of mathematical work.

Let us begin with how $A = \exists$ and the act of distinction are related.

The statement $A = \exists$ says that something *is*, and it says nothing more. It is a maximally substantive minimal statement: it fixes the fact of existence and leaves everything else entirely *indeterminate*. What exactly is? How much of it is there? What is it like? What is its inner structure? All these questions lie beyond $A = \exists$. What exists, as it is given in $A = \exists$, is *indistinct*: it is, but in this “is” nothing determinate has yet been singled out.

In the terms of [[Metaphysics|“Metaphysics”]], this ontological state has a precise description. Before acts of distinction, there are Logic and the Source—two systems that must be and always are—but there are no *events*, no distinguishable inner structures, no sequence. This is not “emptiness”: Logic and the Source exist; but this is existence that is *not yet differentiated*. The act of distinction is the meeting of form and content: Logic (form) recognizes a potential in the Source (content) and applies form to it. The Source is unchanged by this: actualization is manifestation, not extraction. With the act, the *determinacy* of structure appears: the division into the actualized and the non-actualized, into what is singled out by distinction and what it is not.

The present work does not unfold this metaphysics; its full exposition belongs to “Metaphysics.” Mathematically, however, it is important for us to fix the structural fact that follows from it: *determinacy arises through distinction*. Before distinction, what exists has in principle no structural characteristics on which mathematical work could rely. With distinction the first structural characteristic appears: the division into sides.

#### The First Determinate Statement: About the Boundary

If $A = \exists$ is indistinctness, then the first *determinate* statement must be a statement *about a boundary*: that something is *this* and is not *that*.

This formulation is exact. A boundary is the only object that introduces determinacy without presupposing it. An object, a property, a relation presuppose the determinacy of what is already given: to speak of an *object*, one must know its type; to speak of a *property*, one must have its bearer; to speak of a *relation*, one must have the objects it connects. In § 1.4 these possibilities were not treated as candidates for the first formalizable (the work there went differently—by tracing the conditions that make $A = \exists$ possible), but here we can use them as a *contrast*: each of them requires something already given and therefore cannot be the *first* determining gesture.

A boundary, by contrast, requires nothing prior except that within which it is drawn. To draw a boundary, it is enough to have the indistinct “is” already asserted by $A = \exists$ and the work of Logic, which is capable of distinguishing. What exists, within which the boundary is drawn, *already is*—no act of distinction cancels this fact. But the *sides* as determinate sides—what is *this* resting on what is *not that*—appear together with the act itself. Distinction *actualizes* a structural relation that before it existed only as a possibility, not as determinacy.

This agrees with how [[Metaphysics|“Metaphysics”]] describes the act of distinction. The Source is unchanged by actualization: actualization is manifestation, not extraction. The act *does not create* the Source; it applies form to its potential. So too in each particular act of distinction: the material within which the boundary is drawn exists before this act as well—but as determinate *sides* of a division, as the structural relation “this resting on not that,” it first appears in the act itself. Distinction is ontologically productive by *actualizing determinacy* in what exists, not by *creating* what exists.

In the later chapter on the co-definition of the positive and the negative, this principle will be unfolded in full. Here it is enough for us to fix it as the condition under which the act of distinction can play the role of the first determining gesture: it *does not presuppose* an already divided existent; it *actualizes* the structure of division within what exists.

#### Converging Testimonies in the Tradition

The idea that *distinction* (rather than an object, a relation, or a property) is the structural origin of determinacy has a long tradition in philosophy and mathematics. ToS does not base itself on this tradition—its grounding belongs to “Metaphysics”—but it is useful to point to converging independent testimonies: they show that the position we have discovered was not invented by us from scratch but recurs in the tradition at different stages of its development.

**Spencer-Brown.**  In *Laws of Form* (1969)[^14], George Spencer-Brown begins with a single operation: “*Draw a distinction*.” From this gesture, conveyed by a single graphic sign, he unfolds the whole of mathematical logic, including the propositional calculus and fragments of arithmetic. For Spencer-Brown, distinction is the *utterly simple* mathematical action on which everything else stands, and there is nothing structurally simpler that would precede it.

Spencer-Brown’s approach, for all its originality, shares a structural skeleton with ToS: distinction as the primary action from which everything further is derived. The differences in detail are substantial (Spencer-Brown works in a graphic notation, and his calculus does not cover quantification or richer constructions), but the *methodological gesture*—to begin with one act of distinction—is shared.

**Saussure and structural linguistics.**  In the *Course in General Linguistics*[^15], Ferdinand de Saussure formulates one of the central theses of the twentieth century: *the meaning of a sign arises not through a direct relation to what it signifies but through its differentiation from other signs*. “In language there are only differences without positive terms.”

This position is a linguistic formulation of the same structural fact. Saussure shows that for a sign to *mean*, there must be a system of other signs from which it differs. Without a differential structure, no sign has content. And again: difference here is not *found* between ready-made signs; it *makes* them signs.

**Heidegger: the ontological difference.**  In *Being and Time* (1927) and in *Identity and Difference*[^16] (1957), Martin Heidegger introduces the *ontological difference*—the difference between *being* (*Sein*) and *beings* (*Seiendes*). This is a structurally primary difference, without which the very posing of the question of being is impossible.

Heidegger’s approach is far from the mathematical one, yet the same intuition is clearly at work in it: a *primary distinction* is not a choice between existing alternatives; it *opens* the possibility for there to be alternatives at all. The difference between being and beings is not a description of two separated entities but the condition of the very possibility of speaking of beings as beings.

**Derrida: *différance*.**  In *Différance*[^17] (1968), Jacques Derrida introduces a neologism that unites two senses of the French verb *différer*: “to differ” and “to defer.” *Différance* is a structure in which difference *produces* identity rather than following from it.

For all the specificity of Derrida’s approach—for him difference is *ontologically, radically primary*, and the identity of objects turns out to be an effect of difference—the structural move coincides in its general direction with what is at work in the act of distinction: the positive side has identity (the law $L1$) only by resting on its distinction from the negative side. ToS does not follow Derrida in his more radical conclusions about the absence of a stable ontology, but it records the same structural observation: distinction *actualizes* the identities of the sides; it does not presuppose them as given in advance.

**Metaphysics.**  Finally, the testimony that matters most for us. In [[Metaphysics|“Metaphysics”]], the act of distinction occupies a central place: it is the meeting of form and content—Logic (form) recognizes a potential in the Source (content) and applies form to it. Logic and the Source are two systems that must be and always are; only the space of actualized distinctions grows—the record of their meetings. The act does not *create* the Source: actualization is manifestation, not extraction. And it is precisely through acts of distinction that time itself becomes possible as the structure of the sequence of acts. ToS rests on this result: the act of distinction is not one of many possible starts but the structurally primary point at which the possibility of determinacy first passes into actuality.

*Accordingly, mathematics as a language of description* begins its work from the act of distinction: mathematics records the structure of acts of distinction found in reality; it does not create a separate world of “mathematical entities.” The position fixed in the Methodological Introduction—mathematics is a language for describing the logical structure of reality—receives, in [[Metaphysics|“Metaphysics”]] and in the analysis of the act of distinction, its first mathematical application: `Distinction`, as a formal record in the language of Rocq, is a record of the logical structure of real acts of distinction, not a self-standing mathematical entity.

This convergence—from Spencer-Brown, working in mathematical logic, through Saussure’s structural linguistics and Heidegger’s ontology, to Derrida’s poststructuralism and “Metaphysics”—is not a proof of the position of ToS. Proof and grounding belong to the present volume’s own line: the derivation of the laws and principles from $A = \exists$. But this convergence shows that the idea of the primacy of distinction is not an arbitrary invention of the author: it arises again and again in different traditions—mathematical, linguistic, philosophical—as a stable structure of thought that is reached independently from different sides. It is testimony to the aptness of the initial idea, not a substitute for its grounding.

Having established that the act of distinction is the object through which the present work passes from the pre-formal $A = \exists$ to formalizable mathematical work, we can now consider its structure *in substance*: what exactly takes place in it, which four moments are combined in it, and how they are connected with one another. The next section is devoted to this.

### The Structure of the Act of Distinction

*From the volume — [chapter 1.2, this section](<math/Volume/01 First Distinction and Laws of Logic/02 Act of Distinction and Its Record.md#the-structure-of-the-act-of-distinction>).*

#### Four Moments of One Act

When an act of distinction takes place, four moments manifest themselves in it *simultaneously*:

- **The positive side**—what *is* in the sense of the division being made.
- **The negative side**—what the positive *is not*.
- **Mutual exclusion**—the impossibility of the positive and the negative coinciding at once.
- **Joint exhaustiveness**—the absence of a third: the positive and the negative together cover everything possible in this distinction.

These four moments are *not four independent statements* but *four aspects of one act*. This point requires special attention, since it sets the act of distinction apart from any sum of independent statements that one might suppose.

When we say that the moments are aspects, we mean the following. It is impossible to produce the positive side without at the same time producing the negative one (*this* is *this* as distinct from what?). It is impossible to produce both sides without at the same time fixing their mutual exclusion (otherwise they would merge, and there would be no division). It is impossible to produce a division without at the same time asserting its exhaustiveness (otherwise there would remain room for a “third,” and the original “is” would not be divided). Each moment *requires* the others; none can be produced in isolation from the rest.

In this sense the act of distinction is a *synchronous unity* of four moments. They are distinguishable for analysis—we can speak of each separately, as we are doing now—but ontologically they are *simultaneous* and *mutually require one another*. The entry `Record Distinction`, which we shall introduce in “Formalization in Rocq: The Entry `Record Distinction`,” will reflect this unity as *one structure with four fields*, not as a set of independent statements.

Let us now consider each of the four moments in substance.

#### The Positive Side: What “Is” Means in Distinction

The positive side is what *is* in the sense of the division being made. This formulation needs clarification, since the word “is” works here in a different sense than in $A = \exists$.

In $A = \exists$, “exists” is the *primary fact of existence in general*, prior to any distinction. In the act of distinction, “is” refers to one of the sides of the division: the positive side *is* in the sense of being *singled out* by the act, resting on the fact that it *is not* the negative side. Here “is” is a *determinate* “is,” structurally different from “is” as such.

In the terms of “Metaphysics,” the positive side is the *actualized* pole of the distinction. Distinction, as we saw in “From ‘Is’ to ‘Distinguished,’” actualizes a structural relation that existed as a possibility. The positive side is one of the two poles of this actualized relation—the one to which the act of singling out itself refers.

The Law of Identity $L1$ applies to the positive side: it is identical to itself throughout the whole theory. This is an *ontological* application of the Law of Identity, not a formal rule: the positive side is a *determinate* side, and as such it is stably identical to itself in all contexts where this distinction is in force. Without this self-identity the positive side could not take part in further structures—statements about it would not be stable, and references to it would lose their determinacy.

An illustrative example. When a mathematician asserts “the number $n$ is even,” an act of distinction is performed in which the positive side is the statement “$n$ is even.” This positive side is *identical* to itself: at any point of the further reasoning, turning to the statement “$n$ is even,” the mathematician means one and the same thing. If the positive side were not identical to itself, the statement itself would become indeterminate.

#### The Negative Side: “Not This” as a Full Participant

The negative side is what the positive *is not*. Here, too, an important clarification is needed, since the everyday understanding of negation can be misleading.

The negative side *is not* “nothing,” “emptiness,” or “absence.” It is the *other side* of the division, with its own content, its own determinacy, and its own ontological status, equal to that of the positive side. In the act of distinction the negative side is *just as actualized* as the positive one; the only difference is that the act’s *singling out* is directed at the positive side, while the negative side stands as that by resting on which the positive is determined.

In other words, the act of distinction *does not single out* the positive from an indeterminate background; it *divides* what exists into two determinate poles, one of which is called positive (the singled-out one) and the other negative (that by resting on which the singling out is determined). Both poles *equally are*, as actualized sides of the division.

This point is essential. In standard mathematical work, negation is sometimes understood as the *complement with respect to the universe*: “not $P$” means “everything in the universe except $P$.” This is a *set-theoretic* understanding of negation, in which the negative is defined through the positive and the universe. The act of distinction works *prior to* this understanding: in it the negative side is not defined as a complement of something earlier; it *co-arises* with the positive side in one act.

Let us take the earlier example. The statement “the number $n$ is even” is the positive side. The negative side—“the number $n$ is not even”—is just as determinate and contentful. It is not “everything else”; it is a *concrete* statement with its own structure and its own meaning. Without this determinacy the act of distinction would be incomplete.

The full unfolding of the principle of the co-arising of the positive and the negative is the subject of the later chapter on the co-definition of the positive and the negative. Here it is important for us to fix the structural fact: the negative side is a full participant in the act, not its “remainder” or “background.”

#### Mutual Exclusion: What Is Impossible in One Respect

The third moment of the act of distinction is the assertion of an *impossibility*: the positive and the negative sides cannot hold at once in one respect.

This is the work of the Law of Non-Contradiction $L2$ within the act itself. Without mutual exclusion the division itself would fall apart: if the positive could at the same time be the negative, the boundary between them would be fictitious, and the whole act would reduce to the assertion that *something is* (without any determinate *what*).

Formally, mutual exclusion is written as follows:

$$
\neg(\text{positive} \wedge \text{negative}).
$$

In natural language: “it is impossible for the positive and the negative to hold at once.” This formulation is an inner part of the act of distinction, not an external commentary on it. When an act of distinction takes place, this impossibility is *asserted by the act itself*, not postulated separately.

**A subtlety: “in one respect.”**  The Law of Non-Contradiction and the mutual exclusion corresponding to it work *relative to a concrete act of distinction*, not *in general*. This is an important clarification, since without it one could arrive at the mistaken conclusion that one and the same entity cannot be the positive side in one distinction and the negative side in another.

Meanwhile, this is an entirely ordinary situation. Take the number $4$. In the distinction “even / odd” it stands on the positive side (even). In the distinction “less than 10 / not less than 10” it is again on the positive side. In the distinction “equal to 5 / not equal to 5” it is on the negative side. *In one respect* it occupies a definite place; *in different respects* it can occupy different ones. There is no contradiction here, since what is at issue are *different* acts of distinction, and mutual exclusion works within each of them.

Aristotle, in *Metaphysics* IV.3, formulates the Law of Non-Contradiction with precisely this qualification: “*It is impossible for the same attribute at once to belong and not to belong to the same thing and in the same relation*”[^18]. The words “in the same relation” are the key ones. They show that the Law of Non-Contradiction leaves room for different distinctions of one object in different contexts; what it excludes is only simultaneous membership in both sides of *one* distinction.

#### Joint Exhaustiveness: That There Is No Third between the Sides

The fourth moment of the act of distinction is the assertion of the *completeness* of the division: the positive and the negative sides together cover everything possible in this distinction. Between them there is no “third”—nothing that would be neither positive nor negative.

This is the work of the Law of Excluded Middle within the act itself. Formally:

$$
\text{positive} \vee \text{negative}.
$$

“Either the positive holds or the negative holds; there is no third.”

Care is needed in the formulation here. In “Metaphysics,” as was pointed out in the Methodological Introduction, the Law of Excluded Middle is *derived* from Identity and Non-Contradiction. If something *is* (Identity) and cannot at once be and not be (Non-Contradiction), then between “is” and “is not” *there is no third*—nothing that would be neither the one nor the other. This is a consequence of the joint work of the first two laws, not a self-standing third law.

In the formal system Rocq, however, in which the present work is carried out, the Law of Excluded Middle is *not derivable* as a theorem: for an arbitrary proposition $P$ there is no constructive proof of $P \vee \neg P$. For this reason it receives in the formalization the status of a self-standing $L3$—technically a separate field of the record `Distinction` and a separate axiom `classic`, on which the construction `distinction_of` rests (“The Construction distinction_of: Building a Distinction from a Proposition”).

This is a particular case of the difference between the ontological and the formal numbering of the laws, discussed in the Methodological Introduction. Ontologically, joint exhaustiveness *follows* from mutual exclusion together with the identity of the sides; formally, it is *introduced* as a separate field and rests on an axiom. In substance this is one and the same statement; its status within the formal system is technically separate.

For the act of distinction itself, what matters is that exhaustiveness is an inner moment, not an external condition. When an act of distinction takes place, this completeness is *asserted by the act itself*: the act divides what exists into two sides, leaving no room for a third. If such room remained, the division would be incomplete, and the act would not be an act of *distinction* in the full sense.

#### Over Everything: The Work of Sufficient Reason

The four moments—the positive side, the negative side, mutual exclusion, joint exhaustiveness—form the structure of the act of distinction. But they do not work by themselves. Over the whole act works the Law of Sufficient Reason—the meta-structure in which the four moments are *grounded* as moments of the act being performed.

Let us unfold this claim. Sufficient Reason, as was established in the Methodological Introduction and in [[math/Volume/01 First Distinction and Laws of Logic/01 First Principle A Equals Exists#What to Do with the Boundary: The Transition to the Act of Distinction|§ 1.4 “What to Do with the Boundary: The Transition to the Act of Distinction”]] of Chapter 1, is not one of the laws alongside the others. Sufficient Reason is *the very action of Logic*, in which grounding exists as a structure. Applied to the act of distinction, this means that each of the four moments has a *ground*, and the act itself as a whole has a ground for taking place as it does and not otherwise.

Concretely:

- The positive side has content because there is a ground for asserting it—a substantive cause for singling out precisely this side and not another. Without such a ground the singling out would be arbitrary, and the act would cease to be an act of *distinction*, turning into a random cut.
- The negative side has meaning because there is a ground for the negation—a substantive cause for taking precisely *this* as what the positive *is not*. Without such a ground the negative side would be empty or arbitrarily filled.
- Mutual exclusion rests on a ground: *why exactly can these two sides not coincide*? The answer must lie in the very structure of the sides, not in an arbitrary condition imposed from outside.
- Joint exhaustiveness rests on a ground: *why exactly do these two sides together cover everything possible*? The answer lies in the nature of the division itself—in its being drawn *along a definite boundary* that leaves no third.

These four grounds are not four independent facts; they are the *joint manifestation* of the one meta-structure of Sufficient Reason applied to the four moments of one act. Sufficient Reason *does not enter* the record of the act as one more field; Sufficient Reason is that *through which* the four fields have force.

In the formal system Rocq this claim shows itself in a specific way. Sufficient Reason is not written as a separate field or axiom; its work shows itself in the fact that building a concrete instance of `Distinction` requires presenting *justifications* for all four fields. One cannot write a `Distinction` with arbitrary field values without presenting their joint consistency; the compiler will reject such an entry. In this sense Rocq as a formal system *builds* the work of Sufficient Reason into its foundation: every definition must be grounded (these are the types), every theorem must be proved (these are the proof terms), every construction must be checkable (this is the kernel of the system). Sufficient Reason works as an *organizing principle* of the formal system, not as one of its statements.

This move—understanding Sufficient Reason as a meta-structure that shows itself in the organization of the work rather than as a separate axiom—will be at work throughout the present volume. Each time we require a constructive building, an explicit criterion, an algorithmically checkable condition, we shall be applying Sufficient Reason—implicitly, but systematically.

Here, however, a distinction must be drawn at once, without which later references to Sufficient Reason and to the law $L4$ may get mixed up. In the present volume we shall distinguish *three* levels at which one and the same ontological principle of sufficient reason appears.

*The first: ontological Sufficient Reason.* This is the very action of Logic that demands a ground—the meta-structure described above. It is neither a field of the record `Distinction` nor a theorem of Rocq; it is that *through which* the record and the theorems have force.

*The second: the law $L4$ in the `Distinction` layer.* This is the self-grounding of distinction, formally expressible in Rocq as the statement `positive D -> ~ negative D`: given the positive side, the negative side is negated. The ground of this negation is given by the very fact of the positive side together with exclusivity—the field `exclusive`. Chapter 3 will derive $L4$ precisely in this form, as a theorem about the record.

*The third: witnessing in the axiomatic layer.* This is a separate technical trace of the same principle: the requirement that individual existence have a *definite witness*. This level is the subject of a later chapter; here we only note that it differs both from ontological Sufficient Reason and from the law $L4$ in the `Distinction` layer.

These three levels should not be confused: ontological Sufficient Reason is a principle, $L4$ is a theorem about the record, witnessing is a technical device of the axiomatic layer. All three are manifestations of one principle of sufficient reason, but they work at different levels of the formalization.

#### Four Moments and Five Laws

Let us take interim stock of the structure of the act of distinction from the standpoint of the laws of Logic.

| **Moment of the act** | **Corresponding law** | **Formalization** |
|---|---|---|
| The positive side | $L1$ (Identity) | `positive : Prop` |
| The negative side | $L1$ (Identity) | `negative : Prop` |
| Mutual exclusion | $L2$ (Non-Contradiction) | `exclusive` |
| Joint exhaustiveness | $L3$ (Excluded Middle) | `exhaustive` |
| The grounding of the act | Sufficient Reason (meta-law) | built into Rocq |

The Law of Identity $L1$ works twice—once for each of the two sides. The Law of Non-Contradiction $L2$ works once, providing mutual exclusion. The Law of Excluded Middle $L3$ works once, providing joint exhaustiveness. Sufficient Reason works as a meta-structure that shows itself in the very possibility of a grounded building of the act.

The Law of Order $L5$ does not show itself explicitly in this structure; its work concerns the *hierarchy* of acts of distinction, not the structure of a single act. It will be introduced in the later chapter on the structure of levels—as the self-standing structure `Level`, which formalizes the order of levels.

Thus all the laws of Logic manifest themselves in the act of distinction—some as substantive requirements on the structure of a single act, others as organizing principles of work with acts as a whole. This agrees with what was discovered in § 1.4 of Chapter 1: the act of distinction is *the simplest manifestation of the work of the laws of Logic accessible to a formal record*.

With the structure of the act of distinction established—four moments working as aspects of one act, under the meta-structure of Sufficient Reason—we can now turn to the formal record. The next section will present `Record Distinction` in Rocq and the connection of its four fields with the four moments analyzed above.

**Formalization of the subtopic:** [[math/db/src/foundation/Distinction.v.md|Distinction.v]] · [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]]

## The Distinction record in Rocq and its minimality

### Formalization in Rocq: The Entry `Record Distinction`

*From the volume — [chapter 1.2, this section](<math/Volume/01 First Distinction and Laws of Logic/02 Act of Distinction and Its Record.md#formalization-in-rocq-the-entry-record-distinction>).*

#### The Record

Having established the substantive structure of the act of distinction—four moments working as aspects of one act under the meta-structure of Sufficient Reason—we pass to its formal record in the system Rocq. This is the first formal object of the present volume with which machine checking works directly.

The record has the following form:

```coq
Record Distinction := mkDistinction {
  positive   : Prop;
  negative   : Prop;
  exclusive  : ~(positive /\ negative);
  exhaustive : positive \/ negative
}.
```

Each of the four fields formalizes one of the four moments of the act analyzed in “The Structure of the Act of Distinction”:

- `positive : Prop`—the positive side of the distinction. A statement denoting what *is* in the sense of the division being made.
- `negative : Prop`—the negative side of the distinction. A statement denoting what the positive *is not*.
- `exclusive : ~(positive /\ negative)`—mutual exclusion. A proof that the positive and the negative cannot hold at once.
- `exhaustive : positive \/ negative`—joint exhaustiveness. A proof that one of the two necessarily holds.

The name of the constructor, `mkDistinction`, follows the usual Rocq convention for record constructors: the prefix `mk` stands for *make*. Given four fields with the right types, one can build an instance of the record by the call `mkDistinction p n e h`, where `p, n, e, h` are the values of the corresponding fields.

#### What `Record` Is in Rocq

For the reader who is familiar with standard mathematics but has not worked with Rocq before, let us explain the construction `Record`.

`Record` is a syntactic construction of Rocq equivalent to an inductive type with a single constructor. That is, the entry

```coq
Record Distinction := mkDistinction {
  positive   : Prop;
  negative   : Prop;
  exclusive  : ~(positive /\ negative);
  exhaustive : positive \/ negative
}.
```

is formally equivalent to the definition

```coq
Inductive Distinction : Type :=
  | mkDistinction :
      forall (positive negative : Prop),
        ~(positive /\ negative) ->
        positive \/ negative ->
        Distinction.
```

together with automatically generated *projections* (the functions `positive`, `negative`, `exclusive`, `exhaustive`, which extract the corresponding fields from an instance). The `Record` form is more compact and more convenient to work with; in substance it does not differ from the inductive definition.

What does it mean “to define the type `Distinction`”? A new type is introduced into the type system of Rocq, whose instances are tuples of four consistent values. What does it mean “to have an instance of `Distinction`”? It means having concrete values for all four fields, the third and fourth fields being *proofs* of the corresponding statements in terms of the first two. Without these proofs an instance cannot be built: the Rocq compiler will reject an entry in which `exclusive` does not prove $\neg(\texttt{positive} \wedge
\texttt{negative})$ or `exhaustive` does not prove $\texttt{positive} \vee \texttt{negative}$.

This is one of the manifestations of what we discussed in “Over Everything: The Work of Sufficient Reason”: Sufficient Reason is built into the very work of Rocq. It is impossible to build an act of distinction without explicitly presenting grounds for all four of its moments. The formal system requires justifications; the requirement of grounds is the work of Sufficient Reason.

Here it is important to distinguish two cases at once—the *general* record and the *canonical* construction—for in the text that follows we use both, and confusing them leads to imprecision. In the general record `Distinction`, the field `negative` is a *self-standing* proposition of type `Prop`. It is *not* defined syntactically as the negation of the field `positive`: the connection between the positive and the negative sides is given by the fields `exclusive` and `exhaustive`—exclusivity and exhaustiveness—not by an equality. The canonical case—the construction `distinction_of`, to which the chapter will pass in “The Construction distinction_of: Building a Distinction from a Proposition”—chooses the negative side equal to $\neg P$: for an arbitrary proposition $P$ it builds the canonical distinction of $P$ and $\neg P$. The general record is thus wider than the canonical construction: it leaves the negative side an explicit part of the act, without reducing it in advance to the negation of the positive. When below we speak of the negative side as “what the positive is not,” what is meant is the canonical case; the general record does not require this.

#### Equivalent Mathematical Notation

For convenience of reference in the main text, besides the Rocq notation we shall use standard mathematical notation. The act of distinction as a tuple is written as follows:

$$
D = (P, N, \varepsilon, \eta),
$$

where

- $P : \mathbf{Prop}$ is the positive side;
- $N : \mathbf{Prop}$ is the negative side;
- $\varepsilon$ is a proof of $\neg(P \wedge N)$;
- $\eta$ is a proof of $P \vee N$.

The type of all acts of distinction we shall denote by $\mathbf{Distinction}$; this is a *mathematical notation*, meaning the type of the objects considered in the general text of the volume. In Rocq listings and in references to the formal code we shall use the monospaced `Distinction`—the name under which the same type figures in the repository. This is *one and the same content* in two notations: $\mathbf{Distinction}$ for mathematical work in the main text, `Distinction` for formal work in code blocks. For a concrete instance $D \in \mathbf{Distinction}$, its fields are accessible through the standard projections:

$$
\text{positive}(D) = P, \quad
  \text{negative}(D) = N, \quad
  \text{exclusive}(D) = \varepsilon, \quad
  \text{exhaustive}(D) = \eta.
$$

Note that $\varepsilon$ and $\eta$ are *proofs*, not *truth values*. This is a consequence of typing in `Prop`, which we shall discuss in detail in “Why Prop and Not bool: The Position of Logical Realism.” Here we fix only this: $\varepsilon$ and $\eta$ carry *structural* information—they show *how* exclusivity and exhaustiveness are established in the given distinction—and do not reduce to the Boolean values “true/false.”

#### The Universe `Prop`

A few words about the universe `Prop`, in which the fields `positive` and `negative` live. The full discussion of the choice of `Prop` (as opposed to `bool`) and of the position of *logical realism* connected with it is the subject of the next section, “Why Prop and Not bool: The Position of Logical Realism.” Here we indicate the technical side.

In CIC—the Calculus of Inductive Constructions, on which Rocq is built—there is a hierarchy of universes:

- `Prop`—the universe of *propositions*, that is, of statements. The elements of `Prop` are *statements* that can be proved or refuted.
- `Set`—the universe of *computable data*. The elements of `Set` are types of concrete values: `nat` (natural numbers), `bool` (Boolean values), `list` (lists), and so on.
- `Type`—a more general universe that encompasses `Prop` and `Set` and admits definitions of higher-order types.

When we write `positive : Prop`, we fix that the positive side is a *statement* (something that can be true or false), not a computable value and not a data type. The same holds for `negative`. The fields `exclusive` and `exhaustive` have no type declaration of their own in the form `Prop`; they are declared with a concrete type that depends on the values of `positive` and `negative`—namely $\neg(\texttt{positive} \wedge \texttt{negative})$ and $\texttt{positive} \vee \texttt{negative}$.

This is a characteristic feature of *dependent types* in CIC: the type of a field can depend on the values of other fields. The record `Distinction` uses this possibility: the types of the third and fourth fields are constructed from the first two. If we tried to define `Distinction` in a system without dependent types (for example, in an ordinary typed theory), this would require workarounds.

#### What the Formalization Gives

Let us sum up what we have obtained together with the entry `Record Distinction`.

**The first formal object of the present volume.**  Up to this point the exposition worked at the substantive level: formulations, discussions, references to “Metaphysics.” With the introduction of `Distinction` there appears the *first* object that the Rocq compiler accepts into its language, that can be written in a file, checked by machine, and used in further definitions. This transition is central for all the subsequent work: with it *properly mathematical* work begins.

**A universal template for subsequent structures.**  The record `Distinction` sets the pattern by which the subsequent structures of the volume will be built. The idea “fix the type, specify its fields, require justifications” works in all the parts:

- In Part IV, the record `CauchyProcess` as a process with a convergence field.
- In Part XI, the record `Group` as a structure with an operation, an identity element, inverse elements, and associativity fields.
- In Part XII, the record `Category` as a structure with objects, morphisms, composition, and fields of associativity and identity.

Each time the approach is the same: a structure is a record with fields; the fields divide into *carriers* (data) and *justifications* (proofs of properties). This is the work of Sufficient Reason at the mathematical level: each structure has its grounds, and these grounds are a full part of its formal definition.

**Readiness for deriving the laws.**  With the record `Distinction` in hand, we have the ground for further steps. In Chapter 3 the laws of logic $L1, L2, L3, L4$ will be *derived* as theorems about the properties of this record. Each of the four fields will yield the corresponding statement, and the proof of that statement will be trivial—it will reduce to a projection onto the corresponding field or to a simple transformation. Chapter 3 will show this in detail.

Having established the record `Distinction`, we must now explain the essential technical and philosophical choice that lies at its foundation: why the fields `positive` and `negative` are typed in `Prop` and not in `bool`. This question has not only a formal but also a central ontological meaning, to which we pass in the next section.

### The Construction `distinction_of`: Building a Distinction from a Proposition

*From the volume — [chapter 1.2, this section](<math/Volume/01 First Distinction and Laws of Logic/02 Act of Distinction and Its Record.md#the-construction-distinction_of-building-a-distinction-from-a-proposition>).*

#### Statement of the Problem

Having established the record `Distinction` and grounded its typing in `Prop`, we face a natural question. We have the *form* of the act of distinction—four fields with definite types. But we do not yet have a single *concrete* instance. Can it be shown that this form is not empty?

Moreover, can an instance of `Distinction` be built from an *arbitrary* proposition? If such a way exists, it *connects* the record `Distinction` with the whole universe of statements of Rocq: every proposition available for consideration in the formal system receives a corresponding distinction.

The natural candidate: for a proposition $P$, take

- the positive side $:= P$,
- the negative side $:= \neg P$.

This is the most obvious way to build a distinction from a statement: to single out the statement itself as the positive side and its negation as the negative side. Let us call this construction `distinction_of`.

In this section we implement `distinction_of` formally, examine which axioms of Rocq it depends on, and discuss its substantive meaning.

#### What Is Described in Reality

Before passing to the formal definition, let us spell out what this construction describes in reality—in keeping with the position, fixed in the Methodological Introduction, that mathematics is a language for describing the logical structure of the real.

In reality, `distinction_of` $(P)$ describes the following phenomenon: *every substantive statement about the real automatically generates a structure of distinction between the state in which this statement holds and the state in which it does not hold*.

In other words, if in reality one can say “$P$”—say, “the number $n$ is even,” “the function $f$ is continuous at the point $x_0$,” “this molecule has a $C_3$ symmetry axis”—then together with this statement there arises a structural distinction between the *situation where $P$ holds* and the *situation where $P$ does not hold*. This distinction is not a separate phenomenon but an *inseparable aspect* of the statement itself: to assert $P$ is *at the same time* to distinguish the case $P$ from the case $\neg P$.

The construction `distinction_of` formalizes this aspect: it shows that the structure of distinction is already contained in the very structure of a statement. There is no need to create an act of distinction *separately* for each proposition—the statement by itself already carries it within as its own logical structure.

This agrees with what was established in Chapter 1: the act of distinction is the simplest manifestation of the work of the laws of Logic, and this work *is already taking place* whenever there is a substantive statement. `distinction_of` makes this taking place *explicit* in the formal record.

#### The Definition in Rocq

The formal definition of `distinction_of` in Rocq:

```coq
Definition distinction_of (P : Prop) : Distinction :=
  mkDistinction P (~ P) _ _.
```

Here the underscores `_` stand in place of *proof obligations*—they must be replaced by concrete proofs of the fields `exclusive` and `exhaustive`. These obligations are as follows:

- `exclusive`: $\neg(P \wedge \neg P)$, the law of non-contradiction for the proposition $P$.
- `exhaustive`: $P \vee \neg P$, the law of excluded middle for the proposition $P$.

Let us examine each of them.

**The proof of `exclusive`.**  The statement $\neg(P \wedge \neg P)$ is provable in Rocq *without any axioms*, constructively. The proof is simple: suppose $P \wedge \neg P$, that is, we have at once $p : P$ and $np : \neg P$. By definition, $\neg P$ is a function $P \to \mathtt{False}$. Applying $np$ to $p$, we obtain an element of type `False`, which is the required contradiction.

In Rocq this is written:

```coq
Lemma no_contradiction_P : forall P : Prop, ~(P /\ ~ P).
Proof.
  intros P [p np]. exact (np p).
Qed.
```

The tactic `intros P [p np]` introduces $P$ as a parameter and splits the hypothesis $P \wedge \neg P$ into two: $p : P$ and $np : \neg P$. The command `exact (np p)` applies $np$ (of type $P \to \mathtt{False}$) to $p$ (of type $P$), obtaining an element of type `False`, which completes the proof.

This is a manifestation of the Law of Non-Contradiction $L2$ on a concrete proposition $P$. The law works *universally*: for any $P$, the statement $\neg(P \wedge \neg P)$ is established by one and the same short argument.

**The proof of `exhaustive`.**  Here the situation is different. In pure CIC, the statement $P \vee \neg P$—the law of excluded middle—is *not derivable* for an arbitrary proposition $P$. This is a most important fact, deserving explicit analysis.

#### Dependence on the Axiom `classic`

In CIC, the Calculus of Inductive Constructions on which Rocq is built, all constructive buildings must be *explicit*: a term proving a statement must be presented algorithmically.

Applied to $P \vee \neg P$, this means: to prove constructively “either $P$ or $\neg P$” for an arbitrary $P$, one must *present* a concrete path—a proof of $P$ or a proof of $\neg P$. But for an arbitrary $P$ such a path is *unknown*: we do not know whether a concrete $P$ holds or not without knowing the very content of $P$.

Put differently: an algorithm that for any proposition $P$ would return a proof of $P$ or a proof of $\neg P$ *does not exist*. Many propositions (for example, statements about infinite sets, existence statements, many number-theoretic conjectures) have no known constructive solution and may have none in principle. Therefore, in pure CIC, the law of excluded middle as a universal statement is *not a theorem*.

**The axiom `classic`.**  To work with the law of excluded middle in full generality, Rocq provides the axiom:

```coq
Axiom classic : forall P : Prop, P \/ ~ P.
```

This axiom postulates that for any proposition $P$, $P \vee \neg P$ holds. It is not proved constructively (as we have seen); it is *accepted* as a statement of classical logic.

In ToS the acceptance of `classic` is grounded ontologically: according to “Metaphysics,” the Law of Excluded Middle is one of the conditions of the work of Logic on $A = \exists$. In reality there is *always* a determinate state of affairs: either something holds or it does not (in one respect). That we have no algorithm to establish, for each concrete $P$, which of the two it is does not cancel the ontological fact: the state of affairs is determinate.

Constructive undecidability is an epistemological limitation (the impossibility of always learning which of the two holds); `classic` as an axiom fixes ontological determinacy (one of the two always holds). The acceptance of this axiom is a clear expression of the position of logical realism discussed in “Why Prop and Not bool: The Position of Logical Realism”: Logic is ontologically primary, and computability is its particular case.

One caveat is important here, so as not to ascribe to `classic` more than it gives. The axiom `classic P` gives a proof of the disjunction $P \vee \neg P$ in `Prop`—but it does *not* give a computable test that would return `true` or `false` depending on which side holds. In other words, `classic` asserts that one of the two is true but does not indicate which. For building the field `exhaustive` this is enough: `exhaustive` is a proof of $P \vee \neg P$, not a computed indicator of the side. But if an *informative* choice of branch is needed later—computational branching that depends on whether $P$ holds—`classic` alone is not enough: an additional principle of witnessing is needed, discussed in the later chapter on the axiomatic layer of ToS.

**Double numbering and status.**  The Methodological Introduction fixed the following: in the ontology of “Metaphysics” the Law of Excluded Middle is *derived* from Identity and Non-Contradiction; in the formal system Rocq it is a *self-standing* $L3$ resting on the axiom `classic`. This is a particular case of the double numbering of the laws, and it concerns precisely the construction `distinction_of`: the field `exhaustive` in a record `Distinction` built from an arbitrary proposition $P$ rests on `classic`.

A detailed discussion of all the technical axioms on which ToS rests (`classic` and `L4_witness`), and the ontological clarification of their status, is the subject of the later chapter on the axiomatic layer of ToS. Here it is important for us to fix that `distinction_of`, as a universal construction, requires `classic`, and that this requirement is ontologically grounded.

#### The Full Proof in Rocq

Taking the above into account, the full definition of `distinction_of` in Rocq has the form:

```coq
Definition distinction_of (P : Prop) : Distinction.
Proof.
  apply (mkDistinction P (~ P)).
  - (* exclusive : ~(P /\ ~ P) *)
    intros [p np]. exact (np p).
  - (* exhaustive : P \/ ~ P *)
    apply classic.
Defined.
```

Let us go through it line by line.

- `Definition distinction_of (P : Prop) : Distinction.`—we declare a function that takes a proposition $P$ and returns an act of distinction. Using a period instead of `:=` switches Rocq into interactive mode, which allows the construction to proceed step by step with tactics.
- `apply (mkDistinction P (~ P)).`—we apply the constructor `mkDistinction`, fixing the first two arguments (`positive := P` and `negative := ~ P`). Two goals remain: the proof obligations for the fields `exclusive` and `exhaustive`.
- The first goal: `~(P /\ ~ P)`. We unpack the hypothesis into $p : P$ and $np : \neg P$, apply $np$ to $p$, and obtain `False`. This is written in one line: `intros [p np]. exact (np p).`
- The second goal: `P \/ ~ P`. We apply the axiom `classic`: `apply classic.`
- `Defined.` (rather than `Qed.`)—completes the construction, making the definition *transparent* for further work (the terms `distinction_of` $(P)$ can be unfolded in other proofs).

In mathematical notation the same object is written more briefly:

$$
\text{distinction\_of}(P) \;=\; \big(P, \neg P, \varepsilon_P, \eta_P\big),
$$

where $\varepsilon_P$ is a proof of $\neg(P \wedge \neg P)$ (constructive), and $\eta_P$ is a proof of $P \vee \neg P$ (resting on `classic`).

#### What `distinction_of` Shows

Let us sum up in substance. The construction `distinction_of` shows the following.

**The universality of the record `Distinction`.**  Here it is worth separating two different claims—the *nonemptiness* of the form and its *universality*—for they require different things. That the type `Distinction` is not empty is seen already in the simplest example: a distinction can be built from `True` and `False`, and no classical principle is needed for this—the exclusivity and exhaustiveness of the pair `True` / `False` are proved directly. But `distinction_of` does more than show nonemptiness: it establishes the *universality* of the record. For *every* proposition $P$ there is a corresponding distinction `distinction_of` $(P)$—the canonical distinction of $P$ and $\neg P$. There are no propositions for which an act of distinction cannot be built. And it is precisely this universality, not mere nonemptiness, that requires the classical principle `classic`: in order to present, for an *arbitrary* $P$, the field `exhaustive`—a proof of $P \vee \neg P$. The type `Distinction` is thus not merely nonempty: it is rich enough to cover the whole universe of propositions—and the price of this richness is the appeal to `classic`.

**The canonical structure of a statement.**  Every proposition carries within itself the *canonical* distinction between itself and its negation. This distinction *is not chosen from outside*—it is given by the statement itself, as soon as the statement has meaning. To assert $P$ is at the same time to distinguish $P$ and $\neg P$; `distinction_of` makes this simultaneity explicit in the formal record.

**A bridge between statements and acts.**  `distinction_of` is a bridge between two levels of work: the level of *statements* in Rocq and the level of *acts of distinction* as the structural objects of the present work. Any statement available in Rocq can be considered *as* a distinction and worked with in this structure—through the four fields `positive`, `negative`, `exclusive`, `exhaustive`.

**Preparation for deriving the laws.**  From `distinction_of` the laws of logic $L1, L2, L3, L4$ will be derived as theorems about the properties of `Distinction`. Chapter 3 will show concretely that for any $D : \texttt{Distinction}$, in particular for $D = \texttt{distinction\_of} (P)$, formal statements expressing the classical laws of logic are checked. This is the central result of Part I.

**Connection with operational realism.**  `distinction_of` agrees with the fixed ontological position: mathematics as a language for describing the logical structure of the real. The construction does not *create* a distinction where there was none; it *makes explicit* the logical structure already present in the statement itself. This is the structure of the *real*: in any real situation where the statement $P$ has meaning, the distinction between $P$ and $\neg P$ has meaning as well.

With the construction `distinction_of` in hand, we are ready to consider the question of the *minimality* of the record `Distinction`: can one do with fewer fields without losing substantive work? The next section is devoted to this.

### Minimality of the Record: Can One of the Four Fields Be Removed?

*From the volume — [chapter 1.2, this section](<math/Volume/01 First Distinction and Laws of Logic/02 Act of Distinction and Its Record.md#minimality-of-the-record-can-one-of-the-four-fields-be-removed>).*

#### Posing the Question

The record `Distinction` has four fields: `positive`, `negative`, `exclusive`, `exhaustive`. A natural question, especially for a mathematical audience: *is this a minimal set*? Can the same substantive work be obtained with fewer fields?

This question is not aesthetic. In [[math/Volume/01 First Distinction and Laws of Logic/01 First Principle A Equals Exists#What to Do with the Boundary: The Transition to the Act of Distinction|§ 1.4 “What to Do with the Boundary: The Transition to the Act of Distinction”]] of Chapter 1 it was established that the first formalizable must stand *at the point of balance* between minimality and productivity. If the record were redundant, we would obtain additional structure not justified by proximity to the boundary of formalization. If the record were insufficient, we would lose the possibility of deriving further structures from it (the laws of logic, further constructions). Minimality is a structural characteristic that must be *shown*, not *postulated*.

The method of showing is structural analysis: let us consider what happens without each of the fields in turn and make sure that in each case the record loses the status of a *distinction*. This is not a rigorous proof in a formal system (the minimality of `Distinction` is a metatheoretical observation about the choice of formalism, not a theorem inside Rocq), but a concrete structural analysis on which our choice stands.

#### Without the Fields `positive` or `negative`

The obvious case: without one of the sides *there is no division itself*. A record with three fields—for example, `positive`, `exclusive`, `exhaustive` without `negative`—would be syntactically meaningless: the fields `exclusive` and `exhaustive` refer to `negative` in their types ($\neg(\texttt{positive} \wedge
\texttt{negative})$ and $\texttt{positive} \vee \texttt{negative}$, respectively). Without `negative` these types cannot even be written.

This case requires no detailed analysis: `positive` and `negative` are the two sides of the division; without both there is no division. More interesting are the cases where the sides themselves are in place but one of the conditions (`exclusive` or `exhaustive`) is absent.

#### Without the Field `exclusive`

Consider a record from which the field `exclusive` has been removed:

```coq
Record Distinction_NoExcl := mkDistinction_NoExcl {
  positive   : Prop;
  negative   : Prop;
  exhaustive : positive \/ negative
}.
```

What have we obtained?

In this structure `positive` and `negative` can be *true at once*. No condition excludes their coinciding. This means that we can build an instance of such a record with contradictory content:

```coq
Definition trivial_both : Distinction_NoExcl :=
  mkDistinction_NoExcl True True (or_introl I).
```

Here `positive := True`, `negative := True`; the field `exhaustive` is trivially satisfied (`True $\vee$
True`—even one of the sides gives the whole condition). We obtain a “record” in which both sides are at once *true*—which is a direct violation of the very nature of division.

**What this means structurally.**  Without the field `exclusive`, *mutual exclusion* as part of the structure is lost. The Law of Non-Contradiction $L2$ ceases to be built into the record itself—it works “from outside,” and one would have to check separately each time that the concrete `positive` and `negative` are in fact incompatible.

This is not merely an inconvenience. It is a *loss of the ontological function* of the record. A distinction is by definition a structural division into two *incompatible* sides; removing the condition of incompatibility, we obtain not a distinction but merely *a pair of statements one of which holds*. This is an entirely different object, expressing merely a disjunction of two propositions rather than the work of Logic on $A = \exists$.

**In the terms of “Metaphysics.”**  The four moments of the act of distinction, as we saw in “Four Moments of One Act,” are aspects of one act that mutually require one another. Removing mutual exclusion means removing one of these aspects. The remaining aspects lose their connection with being aspects of a *distinction*: they become merely components of a pair of statements, not the structure of an act.

#### Without the Field `exhaustive`

Consider the reverse case—a record without the field `exhaustive`:

```coq
Record Distinction_NoExh := mkDistinction_NoExh {
  positive  : Prop;
  negative  : Prop;
  exclusive : ~(positive /\ negative)
}.
```

What have we obtained now?

Here `positive` and `negative` can be *false at once*. The condition of exclusivity is trivially satisfied when both statements are false (false statements cannot coincide in a true conjunctive statement). We can build:

```coq
Definition trivial_neither : Distinction_NoExh :=
  mkDistinction_NoExh False False
    (fun H => match H with conj h _ => h end).
```

`positive := False`, `negative := False`; the condition `exclusive` is trivial (if both are false, their conjunction is false too, and its negation is true). We obtain a “record” in which *neither side holds*—which is likewise a direct violation of the very nature of division.

**What this means structurally.**  Without the field `exhaustive`, *joint exhaustiveness* as part of the structure is lost. The Law of Excluded Middle $L3$ ceases to be built into the record—a “third way” may appear, a state “neither positive nor negative,” which destroys the idea of a *complete* division.

And again: this is a loss of ontological function. A distinction is a *complete* division of what exists into two sides, with no gap between them. Removing the condition of exhaustiveness, we obtain not a distinction but merely *a pair of incompatible statements* between which a third option can slip through. This is a different object—such a structure would suit, for example, the description of a three-valued logic or of intermediate states, but not work with the *simplest* act of distinction, in which exhaustiveness guarantees the completeness of the division.

#### Summary: The Four Fields Are Necessary

The structural analysis shows that each of the four fields of `Distinction` carries its own work, and the removal of any of them leads to the loss of the status of a *distinction*.

| **Field** | **Work** | **What is lost without it** |
|---|---|---|
| `positive` | The content of the positive side | A side of the division is absent |
| `negative` | The content of the negative side | A side of the division is absent |
| `exclusive` | The impossibility of the sides coinciding | The sides can be true at once—the division falls apart |
| `exhaustive` | The absence of a third between the sides | The sides can be false at once—a “third way” appears |

Each field is responsible for one piece of work in the structure of the act of distinction; none duplicates another; none can be derived from the rest.

This minimality must be understood precisely. It is *not* an absolute metatheorem about the impossibility of any other encodings of the act of distinction. One can imagine another record as well—for example, one that stores only a single base proposition, with the negative side defined as its negation, exclusivity proved trivially, and exhaustiveness obtained by applying the classical principle. Such an encoding would be poorer in expressiveness, but it is formally possible. The minimality at issue here is the minimality of the *chosen structural record* `Distinction`, in which the positive and the negative sides are represented *explicitly*, while exclusivity and exhaustiveness are *inner fields* of the act. In another encoding part of this structure could be computed or derived—but then precisely that ontological explicitness of the sides and their connections for the sake of which `Distinction` is introduced would be lost. The statement “no field is derivable from the rest” holds *within* this record: once we have decided to represent all four moments explicitly, none of the four fields is redundant.

**A metaphysical parallel.**  This structural minimality agrees with the metaphysical position analyzed in “Four Moments of One Act”: the four moments of the act of distinction are aspects of one whole that mutually require one another, and none can be separated without the act falling apart. The formal record reflects the ontological structure: the four fields of `Distinction` correspond to the four moments, and their jointness is not a technical convenience but a *direct reflection* of the structural integrity of the act.

#### Can the Record Be Extended?

It is logical to ask the converse as well: if four fields are the minimum, can a fifth be *added* to obtain a richer structure?

Formally, yes: nothing prevents us from adding an extra field. Such an extension, however, *would not be the first formalizable* in the sense of Chapter 1: it would contain additional structures not justified by proximity to the boundary of formalization.

In other words, at the very first step of mathematical work we have no other objects that could justify additional structures in the record of a distinction. Each field must be justified *by itself*, not by reference to objects of the theory already at hand. At the level of the act of distinction taken in its purity, four fields are *enough*; more is redundant.

**Further extensions come in later chapters.**  This does not mean that the present volume introduces no structures that extend `Distinction`. On the contrary, the later chapters will bring:

- In Chapter 6 (Part I), the type `Level` as a self-standing structure for formalizing the Law of Order $L5$. `Level` *does not enter* `Distinction` itself, because $L5$ concerns the hierarchy of acts of distinction, not the inner structure of a single act.
- In Part III, structures of relations between distinctions, resting on `Distinction` as the base object but introducing their own superstructure.
- In Part XI, algebraic structures (groups, rings), in which `Distinction` is used indirectly, through records about the properties of elements and operations.

Each of these extensions is *justified* by the level of work at which it is introduced. But in the record `Distinction` itself, as the first formalizable, these extensions are absent. The minimality of the record means that *at the beginning* we carry with us no structure beyond what is strictly necessary for the act of distinction itself.

#### Preparation for Chapter 3 and Beyond

The minimality of `Distinction` has a direct consequence for Chapter 3, in which the laws of logic $L1, L2, L3, L4$ will be *derived* from this record as theorems of Rocq.

Since each of the four fields of the record is responsible for a concrete piece of work (the identity of the sides, exclusion, exhaustiveness, joint grounding through Sufficient Reason), *each* of the derived laws will naturally rest on one of the fields or on their combination. Chapter 3 will show this concretely: $L1$ is derived from `positive` and `negative` (the identity of the sides); $L2$, from `exclusive`; $L3$, from `exhaustive`; $L4$, as the self-grounding of distinction: from the positive side together with `exclusive` (the presence of the positive side and exclusivity give a ground for negating the negative side).

Minimality guarantees that this connection will be *clean*: each law rests on exactly the part of the record that is necessary, without redundant details. This is one more manifestation of `Distinction` standing at the ontologically right level: the structure is minimal in content and at the same time rich in consequences.

Having established the minimality of the record, we can pass to the last substantive question of Chapter 2: how are the positive and the negative sides related? Can a `Distinction` be built with only one of them? A preview of this topic is the subject of the next section, with its full unfolding in the later chapter on the co-definition of the positive and the negative.

**Formalization of the subtopic:** [[math/db/src/CauchyReal.v.md|CauchyReal.v]] · [[math/db/src/foundation/BinarityVsTotality.v.md|BinarityVsTotality.v]] · [[math/db/src/foundation/Distinction.v.md|Distinction.v]] · [[math/db/src/foundation/DistinctionCoDefinition.v.md|DistinctionCoDefinition.v]] · [[math/db/src/foundation/TotalityNow.v.md|TotalityNow.v]] · [[math/db/src/stdlib/Category.v.md|Category.v]] · [[math/db/src/stdlib/GroupTheory.v.md|GroupTheory.v]] · [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]] · [[math/db/src/ToS_Axioms.v.md|ToS_Axioms.v]]

## Prop or bool: logical realism

### Why `Prop` and Not `bool`: The Position of Logical Realism

*From the volume — [chapter 1.2, this section](<math/Volume/01 First Distinction and Laws of Logic/02 Act of Distinction and Its Record.md#why-prop-and-not-bool-the-position-of-logical-realism>).*

#### A Natural Question

A mathematical reader, seeing `positive : Prop` and `negative : Prop` in the record `Distinction`, may ask a natural question. Distinction is a division into “yes” and “no”; why not use `bool`, the standard type of Boolean values, designed precisely for binary alternatives? The record would look like this:

```coq
Record Distinction_bool := mkDistinction_bool {
  positive_b : bool;
  negative_b : bool;
  ...
}.
```

This question is not technical. The answer requires clarity about *what* distinction *is* and about *which ontology* of a formal system ToS accepts. The present section—the central philosophical section of Chapter 2—is devoted to this answer. It unfolds in several steps: the technical difference between `Prop` and `bool` in CIC; the philosophical difference between proof-irrelevance and proof-relevance; the position of logical realism; the relation to constructivism, Platonism, and formalism; the consequences for the whole of the present volume.

#### The Difference between `Prop` and `bool` in CIC

Let us begin with the technical side.

**`bool` is a type of values.**  `bool` in Rocq is an inductive type with two constructors:

```coq
Inductive bool : Set :=
  | true  : bool
  | false : bool.
```

A statement about a Boolean variable $b : \texttt{bool}$ is *decided by computation*. If we have an expression returning `bool`, we can *compute* it and obtain, in a finite number of steps, either `true` or `false`. For example, the expression `Nat.eqb 2 2` (Boolean equality of natural numbers) computes to `true`; `Nat.eqb 2 3`, to `false`. In both cases the checking algorithm is available and terminates.

In this sense `bool` is a type of *computable results of checking*. Every statement written in `bool` is *decidable*: there is an algorithm giving the answer “yes” or “no” in a finite number of steps.

**`Prop` is a type of statements.**  `Prop` is the universe of *propositions*—statements that can be true or false but are *not necessarily* decided by computation. A statement $P : \texttt{Prop}$ is *proved* by building a *term* (an object in type theory) that has type $P$. The existence of such a term guarantees the truth of $P$.

The key difference: `Prop` *does not presuppose a checking algorithm*. A statement $P : \texttt{Prop}$ can be:

- proved, if the corresponding term has been built;
- refuted, if $\neg P$ has been proved (that is, a term of type $P \to \mathtt{False}$ has been built);
- undecidable within the current system, if neither $P$ nor $\neg P$ is provable without introducing additional axioms.

But the *meaning* of the statement $P$ *does not depend* on the presence or absence of a checking algorithm. $P$ has meaning and structure regardless of whether we can check it by computation.

**A simple example of the difference.**  A Boolean predicate is good where we have a decision procedure in advance: for example, `Nat.eqb n m`—the check of equality of two natural numbers—returns `true` or `false` in a finite number of steps. But statements with quantifier structure—of the form `forall n, exists p,\
…`—naturally live in `Prop`: they have an inner logical structure (quantifiers, connectives) and require a *proof*, not a single computed value `true`. For some such statements one can build an associated Boolean test and prove a lemma connecting the test with the statement (a so-called *reflection* lemma); but `bool` by itself does not replace propositional structure—it stores the result of a computation, not the statement itself with its quantifiers and proof.

This is a characteristic example of `Prop` being *wider* than `bool`. Everything that is decidable by computation is expressible in `bool` (and in `Prop` as well, through a correspondence); but statements with quantifier structure that do not reduce to a single computable test live in `Prop`.

#### Proof-Irrelevance and Proof-Relevance

Besides the technical difference in the mode of verification, there is a subtler difference between `Prop` and `bool`, connected with the *status of proofs* (or, in the case of `bool`, of values).

**Proof-irrelevance.**  If a statement $P : \texttt{Prop}$ has two different proofs $p_1 : P$ and $p_2 : P$, are they considered *different*? In standard mathematical practice, no. A proof is valuable because it establishes truth; different paths to one truth are considered equivalent as proofs. This position is called *proof-irrelevance*—the indistinguishability of proofs.

In `bool`, proof-irrelevance is trivial: each Boolean value has *exactly one* way of being itself. `true` is `true`, `false` is `false`; there are no “different ways of being `true`.”

**Proof-relevance.**  In a subtler version of type theory, proofs have *structure*, and different proofs of one theorem can carry *different information*. This position is called *proof-relevance*—the distinguishability of proofs. It is characteristic of Martin-Löf’s intensional type theory and of homotopy type theory (HoTT), where proofs of identity are interpreted as paths in a topological space, and different paths may be homotopically inequivalent.

**The position of ToS.**  The present volume uses standard CIC, where `Prop` does *not* by default have strict proof-irrelevance, but in most concrete arguments we can accept it (for our purposes of structural analysis, different proofs of one lemma are equivalent).

But *the very structure* of the object `Distinction` is *relevant*. Different acts of distinction, even if they lead to one and the same abstract fact, can be *structurally different*: different positive sides, different negative sides, different justifications of exclusivity and exhaustiveness. The record stores this structure; it does not reduce the act to a simple Boolean outcome.

In this sense the choice of `Prop` instead of `bool` *preserves structural information* where `bool` would lose it. If we wrote `positive : bool`, we would reduce the positive side to one of two values (`true` or `false`); the whole structure of the statement, its content, its connection with other statements—all of this would vanish. The choice of `Prop` preserves this content as part of the formal object.

Let us stress that what is essential for the choice of `Prop` is *not* the difference between proof-irrelevance and proof-relevance as such—this question is secondary for our purposes—but the difference between a *proposition* and a *computed result*. `Prop` preserves the statement itself: its quantifiers, connectives, dependencies, its place in a proof. `bool` preserves only the result of a computable test—one bit. For the record `Distinction`, in which the positive and the negative sides are *statements* with an inner logical structure, it is precisely the former that is essential. The question of the status of proofs—whether they are relevant or irrelevant—matters here only insofar as it sets off this main difference.

#### Logical Realism: The Basic Position

Let us pass from the technical analysis to the position that underlies it. This position was established in the Methodological Introduction and works throughout the present volume; here it receives its concrete application to the choice of `Prop`.

**What logical realism says.**  Logic is the structure of being itself, not the rules of a formal system or computational algorithms. Reality exists *in accordance with* logic; without logical structure—without the self-identity of things, without the impossibility of $A$ and $\neg A$ at once, without a ground by which one thing *is* and another *is not*—there would be no reality at all. Logic is *discovered* as the condition of the very possibility of existence; it is neither *chosen* nor *created*.

From this position follows a definite view of mathematical statements. When we assert that the positive side of a distinction *is something*, we assert a structural fact *about the real*—about a property of real things, about the structure of real processes, about the logic of real phenomena. The positive side is not a statement about “a mathematical object as an entity” but *a formal record of a statement about the structure of what is*. This fact may be algorithmically checkable (in the rare cases when the problem is decidable) or not (in most substantive cases). But regardless of whether a checking algorithm exists, the statement *has meaning* (since it describes a real structure) and *has structure* (since it works in a formal record in the language of mathematics).

This agrees with the understanding of mathematics as a language for describing the logical structure of reality, fixed in the Methodological Introduction: the positive side of a distinction records an aspect of real structure; it has meaning because what is described *is*.

**From realism, the choice of `Prop`.**  This is precisely the reason why ToS types the positive and the negative sides of the act of distinction in `Prop`, not in `bool`.

In writing `positive : Prop`, we assert that the positive side of a distinction *is a statement*—something that can be true or not true, something that has a structure irreducible to a computable value. A statement exists as a structural object; its truth-value is established by proof, not by a checking algorithm.

If we chose `bool`, we would in effect be saying that the positive side of a distinction *is a computable result*—one of two outcomes given in advance. This reduces the act of distinction to an algorithm; an algorithm, in turn, is a technical implementation, not an ontological structure. The choice of `bool` would thereby reduce Logic to computability—which contradicts the ontological primacy of Logic established in “Metaphysics.”

**Logic is primary; computability is a particular case.**  This is the central methodological position of the whole work of ToS. Computability is a *particular case* of the work of Logic—the case in which the structure of a statement is such that it admits an algorithmic solution. But not every work of Logic is computable, and not every true statement has a checking algorithm. Gödel showed this formally for arithmetic (there exist true arithmetical statements unprovable in a given formal system); “Metaphysics” shows it ontologically (Logic as the structure of being *does not reduce* to the technique of computation).

The choice of `Prop` is the consistent carrying out of this position at the most basic level. The present volume begins with it; from it everything further branches out.

#### Constructivism and the Theory of Systems

A common objection from a constructively minded reader may run as follows: “If ToS emphasizes explicit constructions, finite procedures, and checkability, why is the first formal object typed through `Prop` rather than through the computable `bool`? Is not a computable type closer to the spirit of constructivism?”

The answer is important and therefore requires care—including in the very posing of the question. Constructive mathematics and type theory do *not* work predominantly with Boolean values: they work actively with types, propositions, dependent types, witnesses, and proofs. `bool` is an important instrument for decidable predicates, but it is not a synonym for constructivism. Therefore the objection cannot be understood as “constructivism $=$ `bool`”; the question is subtler, and the answer to it follows below.

**ToS does not reject constructivity.**  As was shown in the Methodological Introduction and in the preview of Chapter 5, ToS uses the $E/R/R$ mechanism with an explicit transfer of status, without the Axiom of Choice. This is a typically *constructive* approach—even more strictly constructive than standard classical mathematics. The principle $P4$ (infinity as a property of processes, Part IV) is a direct constructive position: work with the infinite proceeds through explicit processes, not through appeal to “completed” infinite objects.

ToS works constructively *wherever possible* and demonstrates that many classical results remain provable without appeal to non-constructive axioms (Choice, Infinity as a completed object).

**What is rejected is the reduction of Logic to computability.**  The difference is subtle but essential. ToS does not assert that *Logic is computation*—that every true statement has a checking algorithm, or that *nothing exists* outside the algorithmically checkable.

This reduction is characteristic of Brouwer’s radical intuitionism in his early works: “to exist mathematically” was identified with “to be constructible in consciousness in a finite number of steps.” ToS accepts the constructive methodology (concrete constructions instead of abstract postulates), but not *ontological* intuitionism (the identification of existence with constructibility).

In terms of positions: ToS is a *moderate realism* that uses constructive methods. Logic exists as the structure of being (realism); work with mathematical descriptions proceeds through constructive buildings (methodological constructivism). These two positions are consistent and complement each other.

**Concretely, for the choice of `Prop`.**  The entry `positive : Prop` agrees both with the realist reading (there is a structural fact about the real that does not depend on the existence of a checking algorithm) and with the constructive reading. But the constructive reading must be understood precisely here. It does *not* consist in the requirement to *prove* `positive` in order to build a `Distinction`: this is not required. The positive side `positive` is a *statement*, not a proved statement; to build an instance of `Distinction`, one must present two propositions `positive` and `negative` and—here is where constructivity comes in—*proofs* of the declared connections between them: `exclusive` (exclusivity) and `exhaustive` (exhaustiveness). The constructive aspect consists in these connections having to be presented as proof terms rather than postulated. A proof of `positive` itself will be needed only when we wish to establish that the positive side actually holds—but that is a separate step, not needed for building the record. The two readings—realist and constructive—do not contradict each other; they cover different aspects of one position.

#### Relation to Platonism and Formalism

To clarify the position of ToS fully, let us place it in the wider landscape of philosophies of mathematics.

**Platonism.**  Gödel, Mac Lane (in some respects), and a considerable part of working mathematicians are Platonists in the broad sense: mathematical objects exist independently of us, in an ideal realm (or, in more restrained formulations, as objective structures that mathematics *discovers* rather than creates).

From the standpoint of ToS, there is a deep truth in Platonism—the idea that mathematical objects are *real*, do not depend on the individual subject, and have an objective structure. This part of Platonism agrees with the operational realism of ToS formulated in the Methodological Introduction.

What ToS does not share is the strong ontological thesis about the *place* of mathematical objects (a separate ideal realm). ToS works with mathematical descriptions as *structural actualizations* that unfold through acts of distinction. They are objective and real, but their mode of existence is not a “separate realm” but an *actualized structure* in the action of Logic on $A = \exists$.

**Formalism.**  Hilbert, in his foundational program: mathematics is a *game of symbols* played by formal rules. “Existence” in mathematics reduces to the *consistency* of symbolic manipulations; the question of what these symbols “mean” in substance is bracketed out.

From the standpoint of ToS, there is truth in formalism as well: a formal system with its rules of inference *is* the technical basis of mathematical work. Rocq as a formal system is the Hilbertian program in its modern type-theoretic implementation.

What ToS does not share is the reduction of mathematics *as a whole* to a symbolic game. ToS works in a formal system, but not *from* a formal system: a formal system is a technical implementation of the work of Logic, not its ground. The content of mathematical statements is given ontologically (through the work of Logic on $A = \exists$); formalization is a subsequent step of recording.

**The operational realism of ToS is a third position.**  The position of ToS formulated in the Methodological Introduction is a *third position*: it *reformulates* the question on other grounds rather than reconciling Platonism and formalism as a compromise between them. ToS accepts that mathematics is a language for describing the logical structure of reality. From this position it follows that *mathematical “objects” do not have the primary ontological status of a separate realm of entities*—neither as ideal entities in a self-standing realm (Platonism) nor as formal constructions outside all reality (formalism). Their status is *derivative*: they are *stable formal records of logical structures discovered in what really exists*. This is not a denial of the objectivity of mathematics: mathematical structures are stable and do not depend on arbitrariness—but their stability is the stability of a record of the real, not of a separate ideal world.

|  | **Platonism** | **Formalism** | **The operational realism of ToS** |
|---|---|---|---|
| The nature of “mathematical objects” | Ideal entities in a separate realm | Symbols in a formal game | Formal records of the logical structures of the *real* |
| Mode of access | Insight into the ideal | Manipulation of symbols by rules | Discovery of structure in reality; formalization in Rocq |
| Status of truth | Correspondence to the ideal | Consistency of inference | Adequacy to the real being described; formal checkability in Rocq |
| “Pure mathematics” (without applications) | Genuine (it explores the ideal) | Genuine (any consistent rules) | Genuine only if it describes a real logical structure |

The three dimensions—the nature of the records, the mode of access, the status of truth—are consistent with one another and form a single position. The choice of `Prop` instead of `bool` is a concrete manifestation of this position at the most basic level of formal work: the positive side of a distinction *is not a computable value*; it is a formal record of a statement about the structure of the real; `Prop`, as the universe of statements, naturally accommodates such a record, and `bool`, as a type of computable values, does not.

#### Implications for the Subsequent Parts

The choice of `Prop` in the record `Distinction` is not a local decision concerning only “Formalization in Rocq: The Entry `Record Distinction`.” From this point on, all further work will be conducted in the `Prop` style. Every statement about mathematical objects is a proposition, not a Boolean value. This will make it possible to work with objects whose *truth-value* is nontrivial (it requires proof) while their *structure* is clear.

Let us briefly indicate where this position will show itself in the subsequent parts, and *what in reality* each of these formalisms describes.

**Part IV: `RealProcess` and analysis.**  Processes of approximation really exist—geometric approximations of the length of a circle, measurements of physical quantities with increasing precision, iterative computations. These processes have a common logical structure: a sequence of approximations with convergence. The type `RealProcess := nat -> Q` is a formal record of this structure in the language of Rocq. The process itself, $r : \texttt{nat} \to \texttt{Q}$, is a computable function living in `Set`. But statements about the process—that it converges, that it represents a concrete geometric or physical value, that it dominates another process—are propositions in `Prop`. In the subsequent parts this will be used as a working approach to the formalization of classical analysis: the data and the processes themselves live in computable types, while statements about their convergence and about the values they represent are formulated in `Prop` (see the discussion of the principle $P4$ and of the continuum hypothesis in the Methodological Introduction).

**Part V: topology.**  Continuous processes really exist—motion, deformation, the transfer of a state from one point of space to a neighboring one. They have a common logical structure: the preservation of “closeness” under transformations. The openness of a set, closedness, compactness, connectedness are formal records of aspects of this structure in the language of topology. They are propositions in `Prop`, not computable predicates: for many real topological properties there is no direct checking algorithm. Work in `Prop` here is not a choice of convenience but a way of preserving the logical structure of really discoverable properties of continuous processes.

**Part XII: category theory.**  Families of structures of one kind with systematic transfers between them really exist—physical systems and their transformations, data types in programming and the functions between them, algebraic structures and homomorphisms. These families have a common logical structure: the composition of transfers, identity transfers, the matching of domains. The categorical apparatus is a formal record of this logic in the language of Rocq. The equality of morphisms, the commutativity of diagrams, the existence of universal constructions are propositions about the real structure of connections in the families. An attempt to reduce them to `bool` would destroy the very possibility of working with these real structures.

**Part XV: quantum information.**  Quantum systems with their measurable properties really exist—the orthogonality of states, unitary evolution, Hermitian observables, limits on information (entropy). These properties have a logical structure expressed in the formalism of Hilbert spaces. The record of the properties of quantum states and operators in Rocq consists of propositions in `Prop`. The structural properties of physical systems are statements about real structure, not results of computations: for many interesting properties there is no direct checking algorithm, and work in `Prop` serves as the natural way of recording them.

In all four cases one and the same connection is at work: *processes and structures really exist; mathematics records their logical structure formally; in Rocq these records live as propositions, not as computable values, because the real structures being described are in general not decidable by a checking algorithm*. The choice of `Prop` instead of `bool` is the systematic carrying out of this position through all the subsequent work.

Thus the choice of `Prop` in the record `Distinction` is not a local technical detail but a *decision of principle* that shapes the face of the present volume. It is a concrete manifestation of the position of logical realism at the very initial level of formal work. All the subsequent mathematical work begins with it and passes through it, and in it the ontological position of “Metaphysics” and the technical practice of work in Rocq are brought into agreement.

Having established the record `Distinction` and grounded its typing in `Prop`, we can now pass to the universal construction that builds a distinction from any proposition. This construction, denoted `distinction_of`, is a bridge between the general statements of Rocq and concrete acts of distinction. The next section is devoted to it.

**Formalization of the subtopic:** [[math/db/src/foundation/Distinction.v.md|Distinction.v]] · [[math/db/src/foundation/DistinctionCoDefinition.v.md|DistinctionCoDefinition.v]] · [[math/db/src/process/ProcessCore.v.md|ProcessCore.v]]

## The co-definition of A and ¬A

### The Co-Definition of the Positive and the Negative

*From the volume — [chapter 1.2, this section](<math/Volume/01 First Distinction and Laws of Logic/02 Act of Distinction and Its Record.md#the-co-definition-of-the-positive-and-the-negative>).*

#### The Impossibility of Building a `Distinction` without Both Sides

Having established the minimality of the record `Distinction`, we can make one more structural observation, which will have essential consequences for all the further work. From the definition

```coq
Record Distinction := mkDistinction {
  positive   : Prop;
  negative   : Prop;
  exclusive  : ~(positive /\ negative);
  exhaustive : positive \/ negative
}.
```

it follows that to build an instance of `Distinction`, one must present *both* sides—both `positive` and `negative`—together with the justifications `exclusive` and `exhaustive` that explicitly connect these sides. One cannot “have only the positive and put off the negative”: the record will not accept such a construction, since the types of the fields `exclusive` and `exhaustive` require both sides in their definitions.

This is a formal, syntactic fact about the record. But behind it stands a structural ontological principle that deserves to be spelled out explicitly.

#### The Structural Unity of the Sides

When we define `positive := P`, we at the same time define `negative` structurally as $\neg P$—this is exactly how the universal construction `distinction_of` $(P)$, analyzed in “The Construction distinction_of: Building a Distinction from a Proposition,” works. The positive side *is defined by resting on* the negative one, and vice versa: the very *what* that the positive side posits has meaning only through its distinction from what the negative side *negates*.

In other words, the positive and the negative *do not exist separately*; they are *co-defined* in one act.

This principle is a deep ontological fact about the structure of distinction, consistent with the position fixed in the Methodological Introduction: mathematics as a language for describing the logical structure of reality. In reality there is no “positive without its negative”—every statement about the real acquires meaning through its distinction from what it *does not assert*. To say “this is a $C_3$ symmetry axis” is at the same time to say what this axis *is not* (not $C_2$, not $C_4$, not $C_6$). To say “the function $f$ is continuous at the point $x_0$” is at the same time to say that it is not *discontinuous* at this point. The positive content of a statement and its negation *come together*.

The record `Distinction`, which requires both sides in one act of building, reflects this structural feature of the real. It is not that one side exists first and then the second is “added” to it. Both are *actualized* in the very act of distinction—this agrees with what we saw in “From ‘Is’ to ‘Distinguished’”: distinction does not *create* what exists but *actualizes* in it the structure of division.

With this section the main content of Chapter 2 is complete. The record `Distinction` has been introduced; its typing in `Prop` has been grounded; the universal construction `distinction_of` has been built; the minimality of the record has been shown; the principle of the co-definition of the positive and the negative has been fixed. It remains to sum up Chapter 2—what has been achieved. The last section is devoted to this.

### Distinction versus Separation

*From the volume — [chapter 1.5, this section](<math/Volume/01 First Distinction and Laws of Logic/05 Co Definition of A and Not A.md#distinction-versus-separation>).*

#### Where We Have Come From

By the beginning of the present chapter, the chain traced in Chapters 1–4
has reached its final link. From the pre-formal first principle
$A = \exists$, the act of distinction was singled out as the first
formalizable; this act received the record `Distinction` with four fields
(Chapter 2); from the structure of the record the laws $L1$–$L5$ were
derived (Chapter 3); after the laws, the principles $P1$–$P4$ and the
structure $E/R/R$ were introduced as the next ontological layer, and in
Chapter 4 its metaphysical application to the Absolute as well.

*Architecturally*, these links form the chain

$$
A = \exists \;\to\; \texttt{Distinction} \;\to\;
  L1\text{–}L5 \;\to\; P1\text{–}P4 \;\to\; E/R/R.
$$

At the same time, as was noted in Chapters 3 and 4, in the *current*
formalization the links of this chain are represented by different files
and are not always brought together into one single theorem: the
derivation of $L1$–$L5$ from `Distinction` and the derivation of
$P1$–$P4$ from the laws are formal theorems, whereas the bridge
$P1$–$P4 \to E/R/R$ is an architectural interpretation, and the
application of $E/R/R$ to the Absolute is a metaphysical step, not a
machine-checked one. The present chapter does not move the chain further.
It returns to its *first link*—the record `Distinction`—and unfolds what
was fixed in its arrangement but not fully disclosed in substance.
Namely: the positive and negative sides of the act of distinction are not
two separate things that are afterward somehow related. They co-arise in
the act itself, and this co-arising is a *central* property of the
structure, not an auxiliary remark about `Distinction`.

In § 2.6 of the present work this was designated as the impossibility of
building `Distinction` having only one of the sides. At that point the
observation played a *minimalist* role: it entered the general check of
the minimality of the record—every field is necessary. Now, after the
whole derivational chain has been unfolded, the same structural feature
acquires another meaning: it is the substantive expression of the fact
that *negation* in the Theory of Systems is an *aspect of the primary
act*, not an operation on something already ready-made. This is the main
position of the present chapter, and unfolding it requires first fixing
how co-definition differs from all other kinds of connection between
sides.

Let us begin by contrasting two stances: the separation of the
ready-made and distinction in a single act.

#### Two Stances: Separation and Distinction

In the standard stance toward working with opposites, the world consists
of *ready-made* objects. There exists an object $A$—a particle, a
statement, a concept. An *operation* of negation can be performed on this
object. The operation yields another object—$\neg A$—which by
construction is “what is not $A$.” Structurally, this stance has three
steps:

1. An object $A$ is given—by itself, without $\neg A$.
2. The operation of negation is applied: $\neg(\cdot)$.
3. A second object $\neg A$ is obtained—by itself, as the result of applying the operation.

*Time* in these three steps has no physical meaning; what is at issue is
*logical order*: first there is $A$, then $\neg A$ as something
derivative. Let us call this stance **the separation of the ready-made**:
work with two objects, one of which is primary while the second is
obtained from the first by an operation.

In the stance unfolded in ToS, the picture is different. There is no
primary object $A$ to which an operation yielding $\neg A$ is afterward
applied. There is an *act of distinction* in which both sides—what is
singled out and that against which it is singled out—arise *jointly*.
Structurally, this stance has a single step:

1. An act of distinction is performed; in this act $A$ and $\neg A$ are given simultaneously as two sides of one arrangement.

Let us call this stance **distinction in a single act**: work with one
structure that has two sides as its *aspects*, not as two independent
objects connected with each other in a derivative way.

*The separation of the ready-made and distinction in a single act are not
two descriptions of one operation. They are two different ontological
stances regarding what negation is and what the status of its sides is.*

In the first stance, negation is an *action* on an object; in the second,
it is a *structural condition* for an object to be designated as $A$ at
all. In the first, $A$ can be thought separately from $\neg A$; in the
second, such separate thinking is impossible, since without indicating
what $A$ *is not*, $A$ itself has not yet been singled out.

#### An Objection: Is This Not One and the Same?

The first objection to the difference between the two stances runs as
follows. Suppose there is an operation of negation
$\neg(\cdot) : Prop \to Prop$. Applied to $A$, it yields $\neg A$. But
this very operation is *defined* so that $\neg A$ and $A$ are mutually
exclusive and jointly exhaust the space of possibilities. Does this not
give the same as a single act? Why introduce a difference between two
stances if the result is one and the same?

The difference here lies in the *ontological status* of the objects,
*not in the result*. In the stance of the separation of the ready-made,
$A$ is there *before* the operation is applied: it is thought of as a
meaningful object by itself, its properties can be established and fixed,
and only after that is the action performed that yields $\neg A$. In the
stance of distinction in a single act, $A$ *has no* meaningful status
before the act of distinction: until what $A$ is not has been singled
out, there is no $A$ itself as a determinacy either. There exists only the
pre-formal indistinction analyzed in § 2.1.

This difference has concrete consequences. If $A$ is there before
$\neg A$, one can ask: “what are the properties of $A$ considered in
isolation, without reference to $\neg A$?” This question has meaning
within the separation of the ready-made, for $A$ as a ready-made object
has properties of its own. Within distinction in a single act this
question *has no content*: to speak of $A$ without $\neg A$ is to speak of
what has not yet been singled out as a determinacy, that is, of the
pre-formal, to which formal predicates do not apply.

#### Co-Definition: A Definition in the Strict Sense

For the further work to be exact, let us fix what precisely is meant by
*co-definition*.

**Co-definition** is the structural simultaneity of specification in
which neither side can be indicated before the other—neither by the
order of construction, nor by logical inference, nor by epistemic access.

This definition calls for clarification in three directions, since
co-definition is easily confused with three other kinds of connection
between objects.

**Co-definition and mutual dependence.** 
In *mutual dependence* there are two objects $X$ and $Y$, existing
independently, between which a relation is established by which each
depends on the other. For example, the pressure and the volume of a gas
in an isothermal process are connected by the relation
$PV = \mathrm{const}$: knowing one, one can determine the other. But $P$
and $V$ as physical quantities exist *by themselves*—they can be measured
separately, they have dimensions, they can figure in other equations
independently. Mutual dependence is a *relation* imposed on
already-existing objects.

Co-definition in our sense is different. The positive and negative sides
of the act of distinction have no status *by themselves* between which a
relation is afterward established. They appear as *sides of one
arrangement*, and outside this arrangement they do not exist as
determinacies. Metaphorically: $P$ and $V$ are two objects on a table tied
together with a rope; the positive and negative sides are the two ends of
one rope, and outside it there are neither ends nor sides.

**Co-definition and equivalence.** 
In classical logic, *equivalence* asserts $P \iff Q$, that is, $P$ holds
if and only if $Q$ holds. This is a symmetric relation between two
propositions that are *both* meaningful outside the equivalence. One can
ask about $P$ separately—whether it is provable, whether it is false, in
which models it is satisfied. Equivalence only fixes that these questions
receive one and the same answer for $P$ and for $Q$.

Co-definition is not equivalence. The positive and negative sides of the
act of distinction are not equivalent—on the contrary, they are mutually
exclusive (the field `exclusive`). But it is precisely through this
mutual exclusivity that they *do* determine each other: what
$\mathit{positive} D$ means is determined by its being *not*
$\mathit{negative} D$, and conversely. Equivalence is a relation between
independently meaningful propositions; co-definition is their *joint*
acquisition of meaningfulness.

**Co-definition and mutual derivability.** 
One can imagine a situation in which a statement $B$ is formally derived
from a statement $A$, and conversely. For example, in groups: “the
element $g$ commutes with all elements” and “$g$ belongs to the center of
the group” are two statements derivable from each other by the
definition of the center. Each of them *uses* concepts already introduced
in group theory, and each is meaningful by itself as a statement about
the element $g$. Derivability is a *logical* step performed on already
determined statements.

Co-definition works *one step deeper*—where formal inference cannot yet
be performed, since the very determinacies between which an inference
could be performed are not yet there. Co-definition specifies these very
determinacies; formal inference is possible only *after* co-definition
has taken place.

The upshot of the three distinctions can be written as follows. Mutual
dependence is a relation between ready-made objects. Equivalence is a
relation between ready-made propositions. Mutual derivability is a formal
step on ready-made statements. Co-definition is the *simultaneous
acquisition* of their determinacy by two sides in one structural act; all
of the above presupposes a co-definition that has already taken place and
works on its result.

#### Connection with § 2.6

In § 2.6 of the present work it was shown that one cannot build
`Distinction` having only the positive side without the negative one, and
vice versa. Technically this was expressed through the structure of the
constructor `mkDistinction`, which requires all four fields at once: no
field can be presented without the others.

This conclusion was obtained in the context of discussing the
*minimality* of the record: every field is necessary, and none can be
removed without loss of structure. Co-definition then appeared as one of
four observations about the impossibility of removal, alongside the
discussion of the fields `exclusive` and `exhaustive`.

Now the same structural feature is considered in another role—as a
*general ontological position* with respect to negation, not as one of
four particular observations. That the positive and the negative are
co-defined is not a particular, technical property of the record
`Distinction`; it is a *consequence* of how ToS sees the very operation
of negation: as an *aspect of the primary act*, not as an operation on a
ready-made object.

#### Where in the Volume Separation Works and Where Distinction Works

The distinction between the two stances should not be understood
polemically, as if the stance of the separation of the ready-made were
wrong and the stance of distinction in a single act were right. Both
stances have their own domain of application.

The separation of the ready-made is the natural stance in all situations
where objects *already* exist and the operation of negation is applied to
them as to something given. When a mathematician writes $\neg(x = y)$,
the mathematician relies on $x = y$ as an already-determined statement,
and its negation is a meaningful operation yielding another statement.
This is a working rule of classical logic, and it remains in force.

Distinction in a single act is a deeper stance, working at another level.
It answers the question: *where* does the determinacy $x = y$ as such,
which can then be subjected to negation, come from in the first place?
The answer: from an act of distinction in which $x = y$ and $\neg(x = y)$
co-arise as two sides of an arrangement; only after this co-arising can
one work with one of the sides, applying formal operations to it.

ToS does not cancel the work of classical logic at its own level; ToS
*deepens* it, pointing to the structure without which this work would be
impossible. The distinction between the stances is the distinction
between the *working level* of formal logic (the separation of the
ready-made) and the *ontological ground* of this work (distinction in a
single act). The detailed relation between these two levels is the
central content of § 5.4 of the present chapter.

Having fixed the conceptual difference between separation and
distinction and having defined co-definition in the strict sense, we can
now turn to how this difference is expressed in the record `Distinction`
itself—as a *formal* arrangement in which four fields are specified by
one constructor that requires their simultaneous presentation.

### The Formal Expression of Co-Definition

*From the volume — [chapter 1.5, this section](<math/Volume/01 First Distinction and Laws of Logic/05 Co Definition of A and Not A.md#the-formal-expression-of-co-definition>).*

#### The Record as the Simultaneous Presentation of Four Fields

In § 5.1 co-definition was fixed as the structural simultaneity of
specification: no side of a distinction can be indicated before the
other—neither by the order of construction, nor by logical inference, nor
by epistemic access. Let us now show how this simultaneity is expressed in
the record `Distinction`—as a structural arrangement of the type itself,
not as a commentary on its property.

Let us recall the record:

```coq
Record Distinction := mkDistinction {
  positive   : Prop;
  negative   : Prop;
  exclusive  : ~ (positive /\ negative);
  exhaustive : positive \/ negative
}.
```

The following is essential. `Record` in Rocq is a construction that, to
build an instance, requires the *simultaneous* specification of values
for *all* the declared fields. One cannot present two fields and leave
the other two unwritten: then CIC has no instance—there is only an
intention to build one, not carried through to the end. Only at the
moment when *all four* fields `positive`, `negative`, `exclusive`,
`exhaustive` are given concrete values is the constructor `mkDistinction`
successfully applied, producing an instance of the type `Distinction`.

This fact is a general property of records in typed languages, not a
peculiarity of Rocq. A record formally determines that an instance is a
*quadruple* of values consistent in their types. A quadruple lacking one
element is not a quadruple with the fourth missing; it is *nothing*, an
object not yet built.

#### Dependent Typing: The Connection of Fields within the Record

In the record `Distinction` the four fields are not structurally on an
equal footing. The fields `positive` and `negative` are ordinary values of
type Prop. But the types of the fields `exclusive` and `exhaustive`
*depend* on the already specified values of `positive` and `negative`:

- The type of the field `exclusive` is $\neg (\texttt{positive} \wedge \texttt{negative})$. This expression has no meaning until `positive` and `negative` are specified: $\wedge$ and $\neg$ have to be applied to *something*.
- The type of the field `exhaustive` is $\texttt{positive} \vee \texttt{negative}$. The same remark holds: disjunction requires both sides as concrete propositions.

This kind of typing is a standard construction of CIC, in which the types
of later fields of a record may refer to the values of earlier fields.
Here it yields the following structural consequence: *the field
`exclusive` cannot be built apart from the fields `positive` and
`negative`*, since the very *type* of this field mentions both. The same
holds for `exhaustive`.

In substance, this means that mutual exclusivity and joint exhaustiveness
are not independent statements existing by themselves and then
“attached” to the two sides. They are *statements about the two sides*,
and without the sides they have no subject matter. Structurally this is
the same connection as that between “$x$ is greater than $y$” and $x, y$
themselves: without $x$ and $y$ a statement of comparison has no meaning.
In the record `Distinction` this connection is fixed in the type system
itself, not in comments and not in informal explanations.

#### The Constructor `mkDistinction` as a Single Act

The application of the constructor `mkDistinction` is a formal *single
act* of building an instance. The signature of the constructor is:

$$
\texttt{mkDistinction} :
  \forall (p n : Prop),\;
  \neg(p \wedge n) \;\to\; (p \vee n) \;\to\; \texttt{Distinction}.
$$

The constructor takes *four* arguments, one after another, and returns an
instance of the type `Distinction`. An application of the constructor to
three arguments is not yet an instance; it is a *partially applied*
function waiting for the fourth argument. Only when all four arguments
are supplied is a ready `Distinction` obtained.

This means the following. The type system *can* contain a partially
applied constructor—for example, the expression `mkDistinction P`—but
this is *not* an instance of `Distinction`: it is a well-formed term of a
function type, waiting for the remaining arguments. What the type system
does *not* contain is an *object of the type* `Distinction` in which only
the positive side would be specified while the negative side, `exclusive`,
and `exhaustive` would not. Either there is a completed instance of
`Distinction` with all four components supplied and consistent in their
types, or there is an uncompleted application of the constructor—a
function, not an instance. An intermediate object “`Distinction` with
only one side” does not occur in CIC.

*A completed instance of `Distinction` is the formal expression of what
§ 5.1 called distinction in a single act. It is not an object with one
side to which the second is added later, but an instance for which all
four components are integrally required at once.*

It is worth stressing that the *syntactic* order of the constructor’s
arguments ($p$ before $n$, both before `exclusive`, and so on) is a
feature of the notation. Structurally, all four components are *equally
necessary* for a completed instance; the syntactic order in which they
are listed is not an ontological order in which the sides appear.

#### The Case `distinction_of P`: One Proposition, Both Sides

In the record `Distinction` the sides $\texttt{positive}$ and
$\texttt{negative}$ are two independent fields. In principle they can be
specified by entirely different propositions, provided that `exclusive`
and `exhaustive` can be proved. But Rocq has a construction that, from an
arbitrary proposition $P$, builds the corresponding distinction *in one
action*:

```coq
Definition distinction_of (P : Prop) : Distinction :=
  mkDistinction
    P                               (* positive   *)
    (~ P)                           (* negative   *)
    (fun H => match H with          (* exclusive  *)
              | conj p np => np p
              end)
    (classic P).                    (* exhaustive *)
```

In this case—the most telling one for the topic of co-definition—all four
fields are produced from *one* argument $P$:

- The field `positive` is $P$.
- The field `negative` is $\neg P$—not as a “second object” that we introduced in some separate way, but as the syntactic inversion of the same $P$, of type Prop, through the logical connective $\neg$.
- The field `exclusive` is a *constructive* proof of the incompatibility of $P$ and $\neg P$—the lambda expression $\lambda H.\; \mathrm{match}\; H\; \mathrm{with}\; \langle p, np \rangle \Rightarrow np  p$, which works for any $P$ without appeal to any axioms.
- The field `exhaustive` is an application of the classical axiom `classic`: $P \vee \neg P$. This axiom is the subject of a separate discussion, to which the present work will return in a later chapter on the axiomatic layer.

What `distinction_of P` shows: to build the *canonical* distinction with
respect to $P$, one needs one proposition $P$ *plus* the principle $L3$
adopted in ToS, formally represented as the axiom `classic`. The negative
side $\neg P$ and the proof of incompatibility `exclusive` are built
without additional substantive data—directly from the arrangement of the
logical connectives. Joint exhaustiveness `exhaustive`, by contrast, is
*not* built constructively: it requires $L3$, that is, an appeal to
`classic`. The exact formula is therefore this: *one proposition $P$
specifies both sides and their incompatibility; their joint
exhaustiveness is added by the principle $L3$*.

In other words, the act of distinction formalized in `Distinction` is
launched *from one* proposition—but contains *from the very start* both
sides and both links between them. Not “there is $P$, and then we shall
add $\neg P$ and the links,” but rather: “there *is* $P$, and this means
that there are $P$, $\neg P$, their incompatibility, and their
exhaustiveness—one structural whole, described by an instance of the type
`Distinction`.”

#### What “Co-Definition Is Built into the Type” Means

Summing up what has been said, we obtain the following.

In typed programming languages and in systems of formal inference such as
Rocq, what *cannot be built* is what *is not there* in the sense of the
formal system. Not “exists, but may not be built”; rather, it *does not
exist as an object of the given type*. This is neither a moral injunction nor a
methodological recommendation—it is a structural property of the type.

Applied to `Distinction`, this means: *an instance of this type with one
side and without the other does not exist*. It does not exist in Rocq,
does not exist in CIC, does not exist in any system that implements a
record with dependent fields. And this is a fact about the *type*, not an
empirical fact checkable by enumeration: the very form of `Record` with
such field types does not admit it.

*The co-definition of the positive and the negative is not an additional
property that `Distinction` *possesses*; it is the arrangement that
`Distinction` *is*.*

Between these formulations there is an essential difference. A
*property* of an object is a statement that can be proved or refuted for
the object. An *arrangement* is that without which the object ceases to
be itself. If co-definition of the sides were removed from `Distinction`
(say, by allowing instances with one side), the result would be *another
type*, not `Distinction` with fewer properties—a type that ToS does not
use, because it does not express the structure of the act of
distinction.

Having fixed what is written in the type, let us now turn to the reverse
side of the same observation: what exactly is *impossible* to build if
one tries to do without one of the sides or without one of the links.

### The Impossibility of a One-Sided `Distinction`

*From the volume — [chapter 1.5, this section](<math/Volume/01 First Distinction and Laws of Logic/05 Co Definition of A and Not A.md#the-impossibility-of-a-one-sided-distinction>).*

#### From Positive Content to What Is Ruled Out

§ 5.2 fixed the *positive* content of co-definition: the record
`Distinction` is arranged so that its four fields are specified
*simultaneously*, the types of the fields `exclusive` and `exhaustive`
depend on `positive` and `negative`, and the constructor `mkDistinction`
is a single application that takes all four arguments at once. This is
what is written in the type.

Let us now consider the *reverse* side of the same observation: what is
*impossible* to build if one tries to do without one of the sides or
without one of the links between them. This analysis introduces no new
structures; it only *unfolds* the consequences of what was fixed in
§ 5.2—but it is precisely through the analysis of what cannot be done
that it becomes especially clear to what extent co-definition *is* the
mode of existence of `Distinction` and *not* an additional property of
it.

#### What “Impossible” Means in a Typed System

In colloquial speech, “impossible to build” may sound like a rhetorical
turn—as if no one has built it yet, or the construction is too
complicated. In the type system of CIC it is a precise technical and
theoretical statement.

When we say that *an instance of `Distinction` cannot be built without
the negative side*, we mean the following: *there exists no expression*
in the language of CIC that would have the type `Distinction` while doing
without a specified value of the field `negative`. It exists neither as a
program, nor as a proof, nor as any other form of term: type checking in
any correct implementation of CIC, including Rocq, will reject any such
expression as syntactically ill-formed.

*Impossibility in a type system is structural, not empirical,
impossibility. What does not have the correct type does not exist as an
object of the given type—regardless of effort, time, and ingenuity.*

This is an important point. In Chapter 3 the laws $L1$–$L5$ were derived
as *theorems* about an arbitrary `Distinction`—statements that *hold* on
every instance. In § 5.3 of the present chapter we pass to another kind
of statement: statements *about the very existence of instances*. These
statements work at the level of the *conditions of possibility* of being
an instance of this type, not at the level of the *properties* of
`Distinction`. Accordingly, they are established by a direct structural
analysis of the type, not by deriving a theorem.

#### Impossibility without the Negative Side

Suppose we want to build an instance of `Distinction` having only the
positive side—some proposition $P$—and without introducing the negative
one. Structurally this means supplying the constructor `mkDistinction`
with one argument $P$ and trying to obtain an instance.

Supplying `mkDistinction P` yields not a `Distinction` but a *partially
applied function* waiting for the remaining arguments. To pass from this
function to an instance, one must supply it with a second proposition—the
value of the field `negative`. Without this proposition the constructor
cannot be fully applied, and no instance arises.

One may object: “what if we simply skip the field `negative`—for
example, leave it unfilled?” A typed system has no such action.
`negative` is declared as a field of type Prop; at the moment the
constructor is applied, this field *must* receive a concrete value of
type Prop. The words “leave unfilled” have no formal counterpart: either
the field has a value, or the constructor has not been applied.

One may object differently: “what if we set `negative` equal to
`True`—that is, supply an identically true statement as the negative
side?” This case is substantively instructive. The constructor
`mkDistinction`—we shall come to this in a moment—also requires proofs
of `exclusive` and `exhaustive`, with types that mention both sides. If
`positive` is $P$ and `negative` is `True`, then `exclusive` must have
the type $\neg (P \wedge \texttt{True})$,
which is equivalent to $\neg P$. This is no longer a statement about the
arrangement of a distinction but simply the assertion that $\neg P$ is
true—which in the general case is false. Consequently, supplying `True`
as the negative side does not build a distinction for an arbitrary $P$;
it works only when $\neg P$ holds.

In substance this means: if we try to bypass the “real” negation—$\neg P$—
and slip some other statement into the role of the negative side, then
either the record is not built (the types of `exclusive` and `exhaustive`
are not provable), or it is built but *does not express the distinction
with respect to $P$*: it expresses a distinction with respect to
something else. `Distinction` itself is not obtained *in any* sense
without a substantive negative side.

#### Impossibility without the Field `exclusive`

Let us pass to the two other fields. The field `exclusive` has the type
$\neg (\texttt{positive} \wedge \texttt{negative})$—a statement about the mutual
incompatibility of the sides. What happens if one tries to build the
record without this field?

Structurally: it is impossible, because a record `Distinction` without
this field simply *does not exist* in CIC. But let us consider a more
interesting scenario: imagine that we have *defined* another type—say,
`WeakDistinction`—with three fields instead of four, without `exclusive`.
What do we lose?

By the theorem `L2_from_distinction`[^19], the field `exclusive` in the
record `Distinction` *is identically* the law $L2$ for the given
instance: $\neg (\texttt{positive} D \wedge \texttt{negative} D)$.
In other words, it is *the field of the record itself* that is the
structural realization of $L2$ on this instance, *not a separate*
statement derived from something else.

Accordingly, removing the field `exclusive` means that on the resulting
structure the law $L2$ ceases to hold *structurally*: the resulting type
admits instances in which the positive and negative sides *can hold
together*.

But if the sides of a distinction can hold together, it is no longer a
distinction. In substance: if $P$ and $\neg P$ can hold at the same
time, there is no *gap* between them that makes $P$ and $\neg P$ *two
sides* rather than one indistinct situation. A record without `exclusive`
describes *co-presence*—a structure in which both propositions are
present without distinct separation—rather than an act of distinction
with two sides. This is not Distinction; it is another, degenerate
construction.

#### Impossibility without the Field `exhaustive`

The picture with the field `exhaustive` is symmetric. Its type is
$\texttt{positive} \vee \texttt{negative}$. By the theorem
`L3_from_distinction`[^20],
this field identically realizes $L3$ on the instance.

Removing the field `exhaustive` yields a type on which $L3$ does not hold
structurally: situations become possible in which *neither* the positive
*nor* the negative side holds—a “third” appears between them, a kind of
gap covered by neither side.

In substance: if neither $P$ nor $\neg P$ holds, then $P$ has *not yet
been singled out* as a determinate statement—neither in its affirmation
nor in its negation. This is the pre-formal indistinctness analyzed in § 2.1:
the situation *before* the act of distinction. A record without
`exhaustive` describes the *absence* of an act of distinction, not the
act itself; it describes a *splitting in two* without full coverage, not
a division with a boundary.

Combining the two preceding subsections: `exclusive` rules out the
*overlap* of the sides, and `exhaustive` rules out a *gap* between them.
Without both of these exclusions, the positive and negative sides are
simply two propositions that can do anything at all with each other—not
two sides of one distinction.

#### The Lemma `co_constitution` and the Exact Formal Support of Co-Definition

The ToS Rocq repository[^21] contains a lemma whose name refers to
co-definition:

```coq
Lemma co_constitution : forall P : Prop,
  (P -> exists Q, Q = ~P) /\ ((~P) -> exists Q, Q = P).
```

Precision is required here as to *what exactly* this lemma proves. Its
proof in the repository—`split; intro H; eexists; reflexivity`—is
trivial, and this triviality is telling: the premises $P$ and $\neg P$
are in fact *not used* in it. The simpler statements
$\forall P,\ \exists Q,\ Q = \neg P$ and
$\forall P,\ \exists Q,\ Q = P$ are provable just as well. Therefore
`co_constitution` is *not* a strong proof of co-definition in the sense of
a dependence of the truth-values or the meaningfulness of the sides. Its
content is more modest: as soon as a proposition $P$ is given as an
object of the language, the expression $\neg P$ is already syntactically
available as a proposition. This is a *minimal syntactic trace* of
co-definition, not a full formalization of the chapter’s central thesis.

The exact formal support for the chapter’s thesis is given by *other*
statements—about the connection of the sides within a full instance of
`Distinction`. In any `Distinction` the negative side is logically
equivalent to the negation of the positive one, and vice versa:

`negative D <-> ~ positive D`  and  `positive D <-> ~ negative D`.

These equivalences are proved *from the fields* of the record: the
direction `negative D -> ~ positive D` follows from the field `exclusive`
(the incompatibility of the sides), and the converse
`~ positive D -> negative D` from the field `exhaustive`
(exhaustiveness). It is they that directly express what the chapter says:
the sides are not specified syntactically one through the other, but in a
full distinction they are logically co-defined through two rules,
`exclusive` and `exhaustive`.[^22]

It is essential that these equivalences are precisely logical
*equivalences* ($\leftrightarrow$), *not* syntactic equalities of
propositions. Formally we obtain `negative D <-> ~ positive D` but *not*
`negative D = ~ positive D`: the passage from $P \leftrightarrow Q$ to
$P = Q$ would require a separate principle (propositional
extensionality), which is not adopted in the basic axioms of ToS. This
distinction is important: the sides are co-defined logically but not
identified syntactically.

#### Co-Definition and the Five Laws

Summing up the three preceding subsections, we obtain:

- Without the negative side an instance of `Distinction` is not built: the very types of the fields `exclusive` and `exhaustive` require mentioning it.
- Without the field `exclusive`, $L2$ is structurally lost, and the record describes co-presence, not distinction.
- Without the field `exhaustive`, $L3$ is structurally lost, and the record describes a splitting with a gap, not distinction.

All three “withouts” lead to *another* structure that does not express
the act of distinction, not to a weakened `Distinction`. The
co-definition of the sides is *interlocked* with the very structural laws
through which `Distinction` is what it is; it is not one of the
properties of `Distinction` that could be isolated and carefully
weakened.

The following observation is especially important, and precision is
required here as to what the formalization fixes. In the file
`Distinction.v` the single theorem `five_properties_of_distinction`
asserts that for every $D : \texttt{Distinction}$ *four* properties of
distinction hold: stability ($L1$), exclusivity ($L2$), exhaustiveness
($L3$), and self-grounding ($L4$). The fifth law $L5$ does not enter this
theorem: $L5$ concerns the hierarchy of *levels* and is not a property of
an individual instance $D$. It is added in the file
`LawsFromDistinction.v`: the unifying theorem
`five_laws_from_distinction` brings in the hierarchical layer there, and
$L5$ is represented in it by the irreflexivity of the base level and does
not depend on the particular $D$ (as analyzed in Chapter 3).[^23]

This observation has an essential meaning in light of the present
section: if co-definition were not built into the structure, one could
build a `Distinction` on which some of the properties hold and others do
not. But precisely because co-definition is *inseparable* from the
arrangement of the record, any successful construction of an instance
*immediately gives* all four structural properties $L1$–$L4$; the
hierarchical $L5$ is secured by a separate layer of the formalization.

*The co-definition of the sides and the holding of the structural
properties $L1$–$L4$ are one structural circumstance considered from two
sides—from the side of the sides and from the side of the laws—not two
independent properties of `Distinction`.*

#### What the Impossibility Shows

Let us pass from listing the impossibilities to answering the question:
*what does* this impossibility *show* as a whole, as a philosophical
observation about the work of ToS?

The impossibility of a one-sided `Distinction` means that *there is no
substantive stage* at which the act of distinction would have only one
side without the other. In particular:

- There is no stage “there is a positive side, but the negative one has not yet arisen.” This stage—grammatically formulable—is not structurally realized.
- There is no stage “there are two sides, but they are not yet separated.” This stage is impossible as well: the separation is the field `exclusive` itself, without which there are no two *sides*, only two arbitrary propositions.
- There is no stage “there are two sides, separated, but with something else between them.” This stage is excluded by the field `exhaustive`: there is no third.

In other words, in ToS one cannot describe a “partial” distinction in
which some part of the structure is present while another has not yet
arrived. Either the act of distinction is there, and then all four fields
and all five structural consequences are there, or it is not, and then we
have the pre-formal indistinctness to which `Distinction` as a type does not
apply.

This conclusion has an important methodological consequence, to which we
turn in § 5.4: the operation of negation in ToS does not work on
statements “taken separately.” It works only on statements already
involved in an act of distinction—that is, on the fields `positive` and
`negative` of some instance of `Distinction`. This means that negation is
an *aspect of the arrangement* that gives designations the status of
meaningful propositions, not an *operation applied afterward*.

Having fixed that doing without one of the sides or without one of the
links is structurally impossible, let us pass to a detailed discussion of
the operation of negation itself—to the distinction between its two
roles: the classical operation, acting on ready-made statements, and the
aspect of the primary act, which makes these statements possible.

### Parallels and Anticipations

*From the volume — [chapter 1.5, this section](<math/Volume/01 First Distinction and Laws of Logic/05 Co Definition of A and Not A.md#parallels-and-anticipations>).*

#### Converging Parallels

The intuition of the co-definition of sides—the idea that opposites arise
as sides of one arrangement, rather than being independent entities
between which a relation is afterward established—is not new. It shows
through in several traditions of thought remote from one another in time,
language, and cultural context: in structural linguistics, in Hegelian
dialectics, in classical Chinese philosophy, in Buddhist philosophy (Madhyamaka). These
traditions did not communicate with one another; they differ in method,
vocabulary, and subject matter. And yet each of them—by different means
and in different terms—arrives at one and the same structural
observation.

We regard this similarity of remote traditions as a *heuristic
parallel*, not as evidential support for ToS: the agreement of independent
perspectives raises the *plausibility* that the observation captures
something structural, but by itself it *proves* nothing. The formal force
of the chapter’s thesis lies in the arrangement of the record
`Distinction` analyzed in the preceding sections, not in these
parallels.

The present work adds to these parallels something of a different
nature: the *formal* tracing of co-definition in the record
`Distinction`. The dependent types of the fields `exclusive` and
`exhaustive`, which require both sides for their very meaningfulness,
give co-definition an exact form—independently of how it was seen by
Saussure, by Hegel, or in Eastern texts. This formal result is
conveniently understood precisely against the background of traditions
in which a similar structure was seen in substance but could not be
formalized—for lack of a suitable formal apparatus, not for lack of
effort.

In the present section we consider four traditions: Saussurean
structural linguistics, Jakobson’s structuralism that developed from it,
Hegelian dialectics, and the Eastern traditions (yin-yang and Nāgārjuna’s
dependent origination). Each is considered briefly—just enough to single
out the point at which it echoes co-definition and the point at which its
treatment differs from the formal apparatus of ToS. Let us stress in
advance: these are parallels and anticipations, not testimony in the
evidential sense.

#### Saussure: Meaning through Difference

Of all the traditions under consideration, the most exact parallel to
co-definition is found in Ferdinand de Saussure. His *Course in General
Linguistics*[^24] formulates one of the central theses of structural
linguistics—that in language there are only differences.

The substantive content of this thesis is as follows. The meaning of a
sign—a word, a morpheme, any linguistic element—is not a property
inherent in the sign *by itself*. A sign has no meaning in isolation.
The meaning of a sign is its *position* in a system of other signs—that
by which it *differs* from its neighbors, which compete with it for a
role in the same paradigm.

**Saussure’s example.** 
The French word *mouton* and the English *sheep* designate one and the
same animal, the sheep. One might think that these two words have one and
the same meaning. But English has a separate word, *mutton*, for the meat
of the sheep, while French does not: the same *mouton* designates both
the animal and its meat. The meaning of the English *sheep* is *not
equal* to the meaning of the French *mouton*—precisely because *sheep*
stands in a system with *mutton*, whereas *mouton* stands in a system
where there is no such opposition. The meaning of *sheep* is constituted
by its *difference* from *mutton*; without this difference the meaning
would be different.

**Structural content.** 
The main thing in Saussure’s position is the thesis of the *relational*
nature of meaning, not the thesis of the arbitrariness of the sign (that
is another, separate line). A sign has no content apart from the system;
the content of a sign *is its role* in a system of differences, and this
role cannot be indicated without indicating other roles.

This is structural content directly parallel to what the record
`Distinction` shows: the positive side has no content outside the act of
distinction; its content is *its role* in the arrangement, and this role
is not singled out without indicating the negative side.

**Point of difference.** 
Here is where Saussure’s finding differs from the formal finding.
Saussure works at the level of a *general observation* about the
structure of meaning; his apparatus is descriptive, not formal. He has no
*record* that fixes co-definition as a concrete structural arrangement.
The thesis “in language there are only differences” remains a statement
about language in general, not a *formalizable* construction.

The record `Distinction` gives co-definition what the Saussurean
apparatus does not give: an *exact form*. Not a general thesis but a
concrete type in CIC, on which one can work formally—prove theorems,
derive consequences, rely on it in further constructions. This does not
mean that the formal result “goes further” than Saussure’s—it means that
one and the same structure is seen from two sides: from the side of the
analysis of meaning and from the side of formal arrangement. Both
readings are heuristically parallel and point to one and the same
structural motif.

#### Jakobson’s Structuralism: Binary Oppositions

The line set by Saussure was developed in the first half of the
twentieth century in the works of Roman Jakobson and the Prague
Linguistic Circle. Jakobson showed that in phonology the values of
phonemes are expressed through *binary oppositions*: the sound “b” in
Russian differs from “p” by one feature—voicing (in everything else they
are the same)—and the whole phonological system of a language can be
described as the intersection of several such oppositions.

Structurally, this is the same picture as co-definition in
`Distinction`: the two sides of an opposition have meaning only as sides
of the opposition, not as independent entities—“voicing” has content
only in a pair with “voicelessness.” Jakobson’s material essentially
illustrates the same relational arrangement as Saussure’s, only on
phonological material; we therefore confine ourselves to this compact
indication. The point of difference from ToS is the same as with
Saussure: Jakobson works within the subject matter of linguistics,
whereas the record `Distinction` is not tied to language and concerns the
very structure of singling out a determinacy in any domain.

#### Hegel: Dialectical Co-Arising

A different parallel to co-definition—more general, but also more
nebulous—shows through in Hegel. In the *Science of Logic*[^25] Hegel unfolds what is customarily called the *dialectical
movement of concepts*. A caveat is needed here. In popular reception,
Hegelian dialectics is often described through the scheme
thesis–antithesis–synthesis; but as a brief description of his own
method this scheme is disputable and simplifies Hegelian logic (Hegel
himself did not formulate this triad in this form). What matters for us
is not this scheme but a deeper motif—the *mutual determinacy of
opposites*; it is this motif that we single out in the Hegelian material.

With respect to the topic that interests us, the following observation of
Hegel’s is essential. Pure *being* (Sein) and pure *nothing* (Nichts),
taken in their absolute indeterminacy, turn out in Hegel to be identical:
without any inner determinations, “something is” and “there is nothing”
are equally empty in content. Their difference appears only in
*becoming* (Werden)—the movement from one to the other, in which each
receives determinacy *through* its opposite. Being is not there before
nothing; nothing is not there before being; both co-arise in a single
movement of becoming.

**Structural content.** 
Hegel’s idea, in its abstract form, resonates directly with
co-definition: opposites do *not* exist as ready-made objects between
which a relation is afterward established. They co-arise in one movement;
their identity is mutual determination through opposition.

**First point of difference: time.** 
Hegelian co-arising unfolds in *time*—in the *movement* of becoming. This
is a temporal structure. `Distinction` in ToS does not unfold in time:
the four fields are integrally required for one instance, built by a
single application of the constructor
`mkDistinction`. Co-definition
in ToS is structurally instantaneous, not processual.

This difference is essential. In Hegel, opposites can be thought of as
“arising from each other” in the sense of a movement of thought; in ToS,
opposites are given in a single step, and there is no “movement” in which
one precedes the other. The Hegelian picture admits an interpretation in
which temporal sequence matters; ToS excludes such an interpretation—the
structure of the act of distinction has no inner sequence.

**Second point of difference: sublation.** 
In Hegel, the movement of thesis and antithesis concludes in *sublation*
(Aufhebung)—a special transition in which the opposites are preserved and
at the same time overcome in a synthesis. In ToS there is no sublation at
all. The positive and negative sides of the act of distinction remain two
sides; they do not merge into a synthesis and do not form a third entity
above themselves. `Distinction` has exactly two sides, and the law $L3$
excludes a “third.”

**Third point of difference: formalization.** 
Hegelian dialectics, for all its influence, has never been formalized.
Attempts to formalize it—from Marx to contemporary analytic
treatments—remain interpretations that do not turn Hegelian categories
into a working formal apparatus. `Distinction` is a concrete record with
concrete rules; Hegelian co-arising remains a substantive intuition, not
a formal structure.

To sum up: the structure of co-definition is *visible* in Hegel, and
Hegel articulates it quite deeply—but he articulates it within a frame in
which time, sublation, and an unformalizable dialectic are at work. In
ToS the same structure is found within another frame—structural,
atemporal, formal. What Hegel described as a movement of thought turns
out in formal work to be *the arrangement of a structure*—but these are
two different approaches to one and the same structural fact, not an
appropriation of Hegel’s thought by formalism.

#### The Eastern Tradition: Metaphorical Anticipations

Let us briefly mention two more traditions in which the intuition of
co-definition is especially distinct, but in a form far from
formalization.

**Yin-yang in classical Chinese philosophy.** 
In the *I Ching*[^26] and in later Daoist thought, the central pair *yin*
and *yang* appears as two sides of one arrangement of the world, not as
two independent principles between which an opposition has been
established. Yin without yang *has no meaning*: darkness without light is
not darkness; the feminine without the masculine is not the feminine;
the passive without the active is not the passive. Each is determined
*through* the other and does not exist apart from it.

This formulation—substantively parallel to co-definition in
`Distinction`—has in the Chinese tradition an *imagistic*, not a formal,
character. It works as a way of *looking* at the world, not as a formal
apparatus in which theorems can be proved.

**Pratītyasamutpāda in Nāgārjuna.** 
Nāgārjuna’s *Mūlamadhyamakakārikā* (second–third century
CE)[^27] unfolds the principle of
*pratītyasamutpāda*—“dependent origination.” According to this
principle, no entity exists *by itself*; everything that exists *arises*
in dependence on other existing things and has no independent identity.
Applied to opposites, this means: neither opposite is by itself; both
co-arise as sides of a mutual dependence.

Here, too, the parallel with co-definition is direct. But here, too,
there is no formalization: pratītyasamutpāda is a general philosophical
thesis about all that exists, not a concrete type in a formal system.

**What is common, what differs.** 
The Eastern traditions—yin-yang and pratītyasamutpāda—see in
co-definition a *general principle of the arrangement of what exists*.
They go beyond concrete oppositions (as in Saussure and Jakobson) and
beyond a concrete movement of concepts (as in Hegel) to a general
ontological position: *nothing exists independently; everything is
determined through another*.

ToS, in the formal part of the present volume, makes no such general
ontological claim. `Distinction` is the formalization of a concrete act of
distinction, not a claim about all that exists. The formula “nothing
exists independently; everything is determined through another” is too
broad for a technically oriented chapter, and we take it *only* as a
heuristic parallel, not as evidential support for ToS. The ontological
position of the present work—which [[Metaphysics|“Metaphysics”]] develops and which shows
through in Chapter 4 on $E/R/R$—echoes the Eastern one in its structure:
the whole system $E/R/R$ works so that the elements of a system receive
their determinacy through Roles, and Roles through Rules; no level is
determined in isolation. The same structural regularity that the Eastern
traditions *see* in the general arrangement of what exists is traced in
ToS by formal means—neither as a borrowing of the Eastern position nor as
a proof from it, but as one more heuristic parallel to the same
structural motif.

#### What Formalization Gives

All four traditions—Saussure, Jakobson, Hegel, the Eastern texts—*see*
co-definition. Each describes it by its own means and in its own terms.
Each remains at the level of a substantive intuition, a philosophical
position, or a descriptive model; none carries co-definition through to a
formal record in which it would become a *working instrument*.

Here is what the formalization of ToS adds to this picture.

**First: precision.** 
A formal record makes explicit what remained blurred in the traditions.
Saussure’s co-definition is a general thesis about meaning; co-definition
in Hegel is a movement of concepts; yin-yang is an image. `Distinction`
is a *concrete* structure with four *concrete* fields and a *concrete*
dependence among them. Precision here does not mean narrowing—on the
contrary: the exact form reveals a structure that blurred formulations
concealed.

**Second: checkability.** 
A formal record makes it possible to *prove* statements about
co-definition. The lemmas analyzed in § 5.3 and the theorems derived in
Chapter 3 are formal results that hold in CIC. Saussure’s “in language
there are only differences” is not a theorem and cannot be proved or
refuted; it is a general observation. The statements of ToS about
co-definition are formal theorems checked by Rocq.

**Third: the possibility of unfolding.** 
A formal record makes it possible to *build* further constructions on its
basis. `Distinction` is the foundation on which the laws $L1$–$L5$
(Chapter 3) and the principles $P1$–$P4$ (Chapter 4) stand; on this
basis number systems (Part III), function spaces, group structures, and
much else will be built in later parts. Saussure, Hegel, the Eastern
texts—each stopped at co-definition as an observation *about* the
structure of what exists; ToS makes co-definition a *working instrument*
on which what follows is built.

*The formalization of ToS neither cancels the substantive intuitions of
the traditions nor appropriates them. Co-definition is a structural fact
of the act of distinction, and ToS finds it just as independently as
Saussure found it in the analysis of meaning and Hegel in the analysis of
the movement of concepts. Formal work gives this one and the same
structural fact an exact, checkable, and unfoldable form—and thereby
makes available as an apparatus what without form remained a substantive
observation.*

Having fixed the place of co-definition in the tradition and the nature
of what its formal discovery in `Distinction` adds to it, let us pass to
the concluding substantive observation of the present chapter—an
observation about two methodological stances, whose distinction works
not only in formal work but also in the very approach to knowing.

### Two Methodological Stances

*From the volume — [chapter 1.5, this section](<math/Volume/01 First Distinction and Laws of Logic/05 Co Definition of A and Not A.md#two-methodological-stances>).*

#### Returning to the Two Stances

In § 5.1 of the present chapter, the difference between two stances
toward working with opposites was introduced—the separation of the
ready-made and distinction in a single act. This difference was
introduced as a *conceptual* frame within which the formal observations
were then unfolded: about the record `Distinction` (§ 5.2, § 5.3), about
the status of negation (§ 5.4), and about the converging testimonies in
the tradition (§ 5.5).

Now, in the final section of the chapter, the same conceptual pair is
considered from another side: *methodologically*—as a way of *working*
with determinacies in formal activity, not as a thesis about the structure
of the act of distinction. These two stances have concrete consequences
for *how* the work of a mathematician unfolds, and these consequences
deserve to be fixed separately—as a methodological observation that will
apply in all subsequent parts of the present volume, not as a moral
exhortation.

#### Distinction in the Mathematician’s Work

The stance of distinction—when work is carried on within the frame “there
is a structure that has two sides co-defining each other”—manifests
itself in mathematical work as follows.

**First: introducing an object together with its complement.** 
When a mathematician introduces a new object—a class, a relation, a
structure—that against which this object is singled out is introduced at
the same time. An even number is introduced as one side of the dichotomy
even/odd, not “by itself”—this dichotomy is exact for the integers and
the natural numbers (for other structures it would have to be stipulated
separately). A prime number is introduced within the classification of
the natural numbers, not in isolation: alongside it stand the composite
numbers—and the special case of one, which is neither prime nor
composite. A group is introduced together with its homomorphisms into
other groups—that is, with that by which this particular group *differs*
from other groups with the same underlying set. A category, as we shall
see in Part VIII, is introduced at once with both aspects—objects and
arrows—which do not exist one without the other.

This simultaneity of introducing an object and its complement is not an
aesthetic feature—it is a structural consequence of the fact that the
determinacy of an object *is specified* by its place among neighboring
determinacies. An isolated definition that does not indicate how the
object differs from its neighbors is a name, not a definition.

**Second: checking roles when working with a structure.** 
In the stance of distinction, working with a structure includes
*checking* that the roles in the structure are filled consistently. These
are checks of the kind “do the elements correspond to their roles?” and
“are the rules that hold the structure together satisfied?”—the very
well-formedness check analyzed in § 4.9.3 of Chapter 4 and connected with
the $E/R/R$ analysis.

In the stance of distinction such checks are natural and regular: when a
structure is specified as an arrangement with roles and rules, it is
natural to look at whether the rules are satisfied. In the stance of the
separation of the ready-made such checks are irregular: if the objects
are “already given,” the question of their consistency with roles does
not arise—roles do not work at all.

**Third: preserving the connection between levels.** 
The generating order (Chapter 4) states: rules specify roles, roles
select elements. This sequence must not be violated. In the stance of
distinction the connection between levels *is preserved*: every concrete
object of work stays together with the rules and roles through which it
was introduced. In the stance of separation the connection *can* be lost:
an object detached from its structural ground loses determinacy—but this
loss is not immediately visible to one who uses the object as
ready-made.

#### Separation and the Loss of Connection

The stance of the separation of the ready-made—when work is carried on
within the frame “there are ready-made objects on which we perform
operations”—is not an erroneous stance. It works at its own level, and
the greater part of everyday mathematical work takes place precisely
within it. When one computes a derivative, proves a theorem about limits,
or solves a differential equation, one works with objects as ready-made,
without returning each time to the structural question of how these
objects are constituted.

The problem arises from the *automatism* of this stance, not from its
use—when it is applied to situations in which the structural question is
essential but is not asked, because the working stance does not see it.

**First scenario: paradoxes.** 
[[Russells Paradox|Russell’s paradox]][^28] arises precisely in the
stance of the separation of the ready-made: “the set of all sets that do
not contain themselves” is introduced as a ready-made object, without
checking whether this record is consistent with the structure of levels
($P1$, the hierarchy). In the stance of distinction no such object arises
at all: the record fails the well-formedness check before a paradox could
form.

**Second scenario: the fragmentation of formal domains.** 
If different formal domains—algebra, analysis, topology, category
theory—develop as self-enclosed disciplines, without holding on to the
connection between their foundations, a fragmentation of mathematical
knowledge arises. Each domain becomes an independent system of ready-made
objects; connections between domains are established *later*, through
special constructions—functors, equivalences, translations. In the stance
of distinction these connections are present *from the very start*:
different domains are different actualizations of one structure $E/R/R$,
and their connection is a structural circumstance, not a later addition.

**Third scenario: ontological forgetfulness.** 
The subtlest scenario is when work in the stance of the separation of the
ready-made leads to oblivion of the pre-formal foundations on which formal
work stands. The objects of mathematics begin to seem self-sufficient—as
existing “by themselves,” without reference to the structure of the act
of distinction, to the laws of logic, to the Absolute as a meta-system.
This is precisely the loss of the ontological ground that “Metaphysics”
analyzes and that in the present volume receives a counterweight through the
rigorous methodology of the first formalizable, analyzed in Chapter 1.

*Distinction and separation are not two opposed methodologies, one of
which is right and the other not. They are two stances working at
different levels of depth. The separation of the ready-made is the
working stance of everyday formal activity; distinction in a single act
is the structural stance to which one must return whenever everyday work
runs up against foundations.*

#### Between the Levels

It is useful to formulate the relation between the two stances still
more precisely. It is a correlation of the levels at which they work, not
a choice between them.

**At the level of Elements**  the stance of the separation of the
ready-made works. Here there are concrete propositions, numbers,
functions, elements of groups, points of spaces. Operations work with
them, theorems are applied to them, they are substituted into formulas.
This is the working surface of mathematics, and on it the stance of
separation is adequate.

**At the level of Roles and Rules**  the stance of distinction in a
single act works. Here the questions concern positions and the rules that
link them, not objects. Here it is essential that the positive and
negative sides are co-defined, that the elements correspond to the roles,
that the rules hold the structure together. At this level the stance of
the separation of the ready-made does not work—because there are no
objects here in the usual sense; there is an *arrangement* in which
objects receive their positions.

**The transition between levels**  occurs when work *with* objects
meets a question *about* objects. When a mathematician computes a
derivative, the work proceeds in the stance of separation. When the
mathematician asks “but what is a derivative?”, the work passes to the
level of Roles—to the question of what role the derivative plays in the
structure of analysis, what rules hold it in place, what place it
occupies in the overall arrangement. Here the stance of distinction
works.

Understood in this way, the pair distinction/separation does not oppose
two ways of doing mathematics; it distinguishes *two levels* at which
mathematics works—levels that in ToS are both preserved, both needed,
and both at work.

With this final methodological observation Chapter 5 is complete.
Chapter 6 of the present part discusses the technical axioms of Rocq on
which work with `Distinction` rests—the classical axiom `classic` and
the axiom `L4_witness`, which implements the mechanism of status transfer
through E/R/R in place of the Axiom of Choice. The theme of co-definition
unfolded in the present chapter will return in later parts each time
structures with pairs of sides are at issue—from duality in categories
(Part VIII) to inverse elements in groups (Part XI).

**Formalization of the subtopic:** [[math/db/src/foundation/Distinction.v.md|Distinction.v]] · [[math/db/src/foundation/DistinctionCoDefinition.v.md|DistinctionCoDefinition.v]] · [[math/db/src/foundation/LawsFromDistinction.v.md|LawsFromDistinction.v]] · [[math/db/src/ToS_Axioms.v.md|ToS_Axioms.v]]

## Negation: an operation or an aspect

### Negation: Operation or Aspect

*From the volume — [chapter 1.5, this section](<math/Volume/01 First Distinction and Laws of Logic/05 Co Definition of A and Not A.md#negation-operation-or-aspect>).*

#### Posing the Distinction

The preceding sections of the present chapter showed that the positive
and negative sides of the act of distinction are co-defined in one
structural act. Let us now take the next step and consider what this
co-definition means for the very *concept* of negation. In ordinary
dealings with logic, negation is understood in *one* way—as an operation
that turns one statement into another. In ToS it turns out that negation
has *two* distinct statuses, which are not distinguished in the standard
setting but work ontologically at different levels.

These two statuses can be designated as follows:

1. **Negation as an operation**—an action that is applied to an already-given proposition and returns a new proposition.
2. **Negation as an aspect**—one of the two sides of the act of distinction, co-arising with the other side rather than obtained by applying an action.

*The claim developed in the present section: both statuses work in ToS,
but *at different levels*. The operation is secondary; the aspect is
primary. Between them there is a structural relation, not a
contradiction.*

Let us unfold both statuses in turn.

#### The Classical Operation $\neg : Prop \to Prop$

In classical and intuitionistic logic, as well as in their implementation
in CIC, negation is a *syntactic operation*. Formally:

$$
\neg : Prop \to Prop, \quad \neg P \;\stackrel{\mathrm{def}}{=}\; P \to \bot.
$$

That is, the *negation* of a proposition $P$ is the statement
“$P$ implies falsehood.” Precision in the sense of Curry–Howard matters
here: a proof of $\neg P$ is a *function* that builds an element of the
empty type $\bot$ from any supposed proof of $P$, that is, derives a
contradiction. The formula $\neg P$ is the object-level statement
$P \to \bot$ inside CIC, not the meta-statement
“$P$ has no proof”: it is important not to conflate these two readings—
$\neg P$ speaks of the *presence of a function* $P \to \bot$, not of the
absence of anything. The definition is given through the arrow and the
type $\bot$ (the empty type, an identically false proposition).

This operation is worked with as follows. First some proposition $P$ is
given—for example, “the natural number $n$ is prime” (for some
particular $n$). Then $\neg$ is applied to this proposition, and a new
proposition $\neg P$ is obtained—“$n$ is not prime.” A proof that a
particular $n$—for example, $n = 4$—is not prime is the construction of a
term of type $\neg P$, that is, the construction of a function from $P$
to $\bot$—that is, of a way to derive a contradiction from the assumption
“$4$ is prime” (for example, by presenting the factorization
$4 = 2 \cdot 2$, which contradicts the definition of primality).

In this setting negation is:

- a *two-place link*: it relates *two* propositions—the original $P$ and the derived $\neg P$;
- *asymmetric*: $P$ is there *before* $\neg P$—precisely because $\neg P$ is obtained by *application* to $P$;
- *definable*: $\neg P$ is given by a formula through $\to$ and $\bot$, and requires no additional structure beyond the apparatus already available in CIC.

This operation is correct, it works, and it is used in the ToS repository
at every step. In particular, in the expression `distinction_of P` the
negative side is specified precisely as $\neg P$—an application of the
classical operation to $P$. ToS has no dispute with classical negation.

#### Negation as a Role in the Record `Distinction`

But alongside the operation another status of negation is at work, one
fixed in the record `Distinction` itself. Let us consider the signature
of the record once more:

```coq
Record Distinction := mkDistinction {
  positive   : Prop;
  negative   : Prop;
  exclusive  : ~ (positive /\ negative);
  exhaustive : positive \/ negative
}.
```

In this signature the field `negative` has type Prop—that is, it is
simply a proposition, alongside the field `positive`. The field
`negative` is *not defined* as $\neg \texttt{positive}$. The signature contains
no equation of the form:

$$
\texttt{negative} \;=\; \neg \texttt{positive}.
$$

In principle, when a particular instance of `Distinction` is built, the
fields `positive` and `negative` may be entirely arbitrary
propositions—provided that proofs of `exclusive` and `exhaustive` can be
presented.

The construction `distinction_of P` is *one particular way* of building a
`Distinction`—a way in which the negative side is specified precisely as
$\neg P$. But the record `Distinction` *by itself* does not require
`negative` to be the result of applying $\neg$ to `positive`. The record
requires only that the two sides be *mutually exclusive and jointly
exhaustive*—conditions that can be satisfied in different ways.

*In the record `Distinction` the field `negative` is a *position*
syntactically independent of the field `positive`. The record specifies
the role; the way the role is filled is a separate question, settled upon
actualization, not by the record itself.*

#### The Syntactic and the Logical Levels

The observation just made requires an essential clarification, without
which it may be understood too strongly. The clarification concerns two
different levels at which the relation between `positive` and `negative`
works.

**The level of syntax.** 
At the level of the syntax of CIC, the fields `positive` and `negative`
in the record `Distinction` are independent. The signature contains no
equation linking them. When a particular instance is built, *any*
proposition may be supplied for `negative`—provided that proofs of
`exclusive` and `exhaustive` can be presented. The record does not
*write* “`negative` is the negation of `positive`”; it *leaves open* what
`negative` will be in each particular case.

**The level of logic.** 
At the level of logical content, matters stand differently. From the
proofs of `exclusive` and `exhaustive`—that is, from the very
requirements of mutual exclusivity and joint exhaustiveness—it follows
that `negative` and $\neg \texttt{positive}$ are *logically equivalent*.

This statement is easy to check structurally. If `exclusive` asserts
$\neg (\texttt{positive} \wedge \texttt{negative})$, and `exhaustive` asserts
$\texttt{positive} \vee \texttt{negative}$, then taken together they are *equivalent*
to the statement $\texttt{negative}
\leftrightarrow \neg \texttt{positive}$:

- From `negative` follows $\neg \texttt{positive}$—this is a reformulation of `exclusive` (if `positive`, then not `negative`, and contrapositively).
- From $\neg \texttt{positive}$ follows `negative`—this is a direct application of `exhaustive`: one of the sides must hold, and if not the positive one, then the negative one.

In other words, *any* proposition that, together with `positive`,
satisfies `exclusive` and `exhaustive` turns out to be logically
equivalent to $\neg \texttt{positive}$. In content, `negative` is *always* the
negation of `positive`, even if syntactically it is written differently.

**What exactly the record shows.** 
The observation that the record `Distinction` makes does not consist in
`negative` differing in content from $\neg \texttt{positive}$. In content they
coincide, and this coincidence is a direct consequence of the
requirements of mutual exclusivity and joint exhaustiveness. The
observation lies elsewhere: the *role* “negative side” is specified in
the record *independently* of the *operation* $\neg$. The record says:
“there are two positions satisfying such-and-such conditions.” The
operation $\neg$ is *one of the ways* to specify the contents of the
second position starting from the contents of the first—and in the case
of `distinction_of` this is exactly how matters stand. But the record
does *not define* the second position through the operation; the record
defines the second position through its *structural role* in the act of
distinction.

*Syntactically, `negative` is independent of $\neg \texttt{positive}$;
logically, it is equivalent to it. The record `Distinction` fixes the
syntactic level: the role “negative side” is introduced independently of
the operation $\neg$, although in content the two coincide in every
instance.*

#### What This Distinction Is Needed For

A natural question arises: if at the logical level `negative` and
$\neg \texttt{positive}$ coincide, does their syntactic independence matter?
Could one simply accept that `negative` *is* $\neg \texttt{positive}$ and
simplify the record?

It does matter. The distinction between the syntactic and the logical
levels fixes that the *concept* of the negative side is not *derived*
from the concept of the positive side by applying an operation. This is
an ontological claim about the status of the two sides in the act of
distinction, not a technical remark about the syntax of CIC.

**First structural consequence.** 
If `negative` were defined syntactically as $\neg \texttt{positive}$,
the negative side would be a *derivative* construction over the positive
one—what results when an operation has been applied to `positive`. This
is precisely the stance of the separation of the ready-made analyzed in
§ 5.1: first $A$, then $\neg A$ as the result of an action.

The record `Distinction` leaves both sides in *equal* syntactic status:
neither is “the result of an operation on the other.” This agrees with
the stance of distinction in a single act: both sides co-arise as sides
of a structure, not as an object and its derivative.

**Second structural consequence.** 
In the $E/R/R$ analysis (“Connection with E/R/R: The Level of the Schema
and the Level of the Instance”), the field names `positive` and
`negative` at the level of the record schema are role slots. If
`negative` depended syntactically on `positive`, the *slot* “negative
side” would conceptually reduce to an *operation* on the contents of the
slot “positive side.” This would mix the level of role slots with the
level of their filling: a slot is the name of a position, whereas an
operation works with the contents of positions. The syntactic
independence of the fields makes it possible to keep this separation
clean.

**Third structural consequence.** 
Other structures in ToS are possible—not `Distinction`—in which a
similar picture, “two sides co-arising as sides of an arrangement,” is
found, but in which there is *no* operation through which one side would
be expressed syntactically through the other. The record `Distinction`,
with the syntactic independence of its fields, serves as a model for such
structures; if `Distinction` were written with `negative` $=$
$\neg \texttt{positive}$, it would be a *degenerate* case, not representative
of the general pattern.

#### Connection with E/R/R: The Level of the Schema and the Level of the Instance

The observation just made receives an exact formulation in terms of the
$E/R/R$ analysis unfolded in Chapter 4. Here, however, it is necessary to
separate explicitly *two levels of reading* the record—otherwise an
apparent contradiction with the formalization will arise.

The point is that the words `positive` and `negative` designate *two
different things*: the *name of a field* in the record schema and the
*value of this field* in a particular instance. At the level of the
schema of the record `Distinction` as a type, the field names `positive`
and `negative` are *role slots*, the positions “positive side” and
“negative side.” At the level of a particular instance
$D : \texttt{Distinction}$, the values `positive` $D$ and `negative` $D$ are
concrete propositions, and it is they that are the *elements* of the
E/R/R analysis: the file `ERRFromDistinction.v` defines the list of
elements as `err_elements D = [ positive D; negative D ]`. Accordingly,
the resulting labeling has two levels:

| Component | Level | E/R/R category |
|---|---|---|
| `positive`, `negative` (field names of the schema) | record schema | Roles (slots) |
| `positive` $D$, `negative` $D$ (values) | instance $D$ | Elements |
| `exclusive` $D$, `exhaustive` $D$ | instance $D$ | Rules |

Both readings are legitimate and do not contradict each other: they
belong to different levels. When the present chapter says that
`positive` and `negative` are *roles*, it speaks of the level of the
schema: the name of the position (“positive side,” “negative side”) is
specified by the record `Distinction` itself, whereas the filling of the
position—a concrete proposition—appears upon actualization, and at the
level of the instance this filling is an element.

In the labeling at the level of the schema, the negative side is the
*second position in one structure*, symmetric to the first, and not the
“opposite” of the positive side taken as a ready-made object. Both
positions are on an equal footing: neither has ontological precedence
over the other. The symmetry of the record is visible directly from its
signature: the fields `positive` and `negative` are both declared in the
same way (of type Prop), with no indication that one is “original” and
the other “obtained from the original.”

From the standpoint of the generating order (Chapter 4): first the
*rules* are specified (the type `Distinction`, the requirements
`exclusive` and `exhaustive`), *then* the *roles* are distributed
(`positive` and `negative` as positions), and only *after that* are
*elements* selected for the roles (concrete propositions upon
actualization). Negation as an operation works at the level of
Elements—when there is already a proposition, another one is matched to
it through the syntactic $\neg$. Negation as an aspect works at the level
of Roles—a position is specified into which a proposition can then be
placed.

#### The Relation of Operation and Aspect across the Levels of E/R/R

It is essential that these two statuses of negation—operation and
aspect—neither contradict nor compete with each other. They work at
different levels.

**The level of Elements (negation as an operation).** 
At this level there are concrete propositions—$P$, $Q$, “$n$ is prime,”
“$n$ is even,” “$a$ divides $b$,” and so on. The operation $\neg$ takes a
proposition and returns another proposition. Classical logic works at
this level, and works correctly. All theorems proving $\neg P$ for a
particular $P$ remain proved.

**The level of Roles (negation as an aspect).** 
At this level there are as yet no concrete propositions—there is the
structure of the act of distinction, in which *two positions* are singled
out. These positions are called “positive side” and “negative side,” but
their filling is a matter of actualization. At this level the negative
side is not the result of applying an operation; it is the *second
position*, coexisting with the first by the structure of the act.

**The connection of the levels.** 
When a particular act of distinction is performed *with respect to* the
proposition $P$ (that is, when `distinction_of P` is applied), the two
levels are combined: the concrete filling of the positions `positive` and
`negative` is given precisely by applying the operation $\neg$ to
$P$. In this particular case operational negation and aspectual negation
*coincide in result*—but not in the structure on which they work.

*Classical negation is not canceled. It is **embedded**
in a more general structure: the operation $\neg$ is one of the ways of
filling the role `negative`, not a definition of what this role is.*

#### Consequences for Understanding Operations in the Volume

The distinction between operation and aspect has several important
consequences, to which the present work will return in later parts.

**First: the status of operations as a methodological position.** 
In standard mathematics it is customary to speak of “operations”
(addition, multiplication, negation, differentiation, projection) as if
they were *primary* objects acting on ready-made elements. ToS shows that
every such operation—if considered structurally—has an aspectual double:
what the operation *does* is, at a deeper level, the *disclosure* of an
aspect already built into the structure. Negation is the simplest and
most telling case here, since it is built into the very record of the act
of distinction.

**Second: the primacy of structure over procedure.** 
In the formalism of CIC an instance of `Distinction` exists as a *whole*
with four fields—not as the result of a step-by-step application of
operations. This agrees with the general ontological position of ToS
analyzed in Chapter 4: *Rules are primary* with respect to Roles, and
Roles with respect to Elements (the generating order). Structure
specifies the possibilities of procedures; procedures do not create
structure.

**Third: a limit on “operationalization.”** 
Not every structure can be adequately described by listing operations on
its elements. If a structure contains *co-defined* aspects—like
`positive` and `negative` in `Distinction`—then an attempt to present
these aspects as “an object and the result of an operation on it”
distorts the structure: the co-arising, inseparable from the arrangement
itself, is missed.

The distinction between operation and aspect is a particular case of a
more general regularity: what appears in formal work as a procedure is
often the *unfolding* of an already-present structure. This line will run
through the entire present work. In particular, in Part III (number
systems) and in Part XI (group structures), similar observations will be
applied to such operations as addition and the inverse element of a
group.

Having fixed the structural distinction between operational and
aspectual negation, let us consider how the co-definition of the positive
and the negative—as a structural fact of the act of distinction—is found
not only in the formal record `Distinction` but also in several different
traditions of philosophical and scientific thought, and what the
*converging testimony* of these independent findings consists in.

**Formalization of the subtopic:** [[math/db/src/foundation/Distinction.v.md|Distinction.v]] · [[math/db/src/foundation/DistinctionCoDefinition.v.md|DistinctionCoDefinition.v]] · [[math/db/src/foundation/ERRFromDistinction.v.md|ERRFromDistinction.v]]

## The five laws of logic as theorems

### From Structure to Theorems: Statement of the Problem

*From the volume — [chapter 1.3, this section](<math/Volume/01 First Distinction and Laws of Logic/03 Deriving the Laws of Logic from Distinction.md#from-structure-to-theorems-statement-of-the-problem>).*

#### What Was Established in Chapter 2

Chapter 2 introduced the record `Distinction` with four fields: the positive side, the negative side, mutual exclusion, and joint exhaustiveness. These four fields, as was shown in [[math/Volume/01 First Distinction and Laws of Logic/02 Act of Distinction and Its Record#The Structure of the Act of Distinction|§ 2.2 “The Structure of the Act of Distinction”]], correspond to the four moments of the act of distinction analyzed in substance. The minimality of the record ([[math/Volume/01 First Distinction and Laws of Logic/02 Act of Distinction and Its Record#Minimality of the Record: Can One of the Four Fields Be Removed?|§ 2.6 “Minimality of the Record: Can One of the Four Fields Be Removed?”]]) guarantees that each field carries its own work and that none can be removed without losing the very structure of distinction.

At the close of Chapter 2, in [[math/Volume/01 First Distinction and Laws of Logic/02 Act of Distinction and Its Record#Preparation for Chapter 3 and Beyond|§ 2.6.7 “Preparation for Chapter 3 and Beyond”]], a correspondence was indicated to which Chapter 3 now turns systematically:

- The Law of Identity $L1$ rests on the fields `positive` and `negative` (the self-identity of the sides).
- The Law of Non-Contradiction $L2$ rests on the field `exclusive`.
- The Law of Excluded Middle $L3$ rests on the field `exhaustive`.
- The Law of Sufficient Reason $L4$ rests on the very structure of the record as a whole—through the requirement of justifications for all the fields.

This correspondence is not a rhetorical observation. In the present chapter each of the listed statements will be *formally proved* by the means of Rocq. The technical support is the file `LawsFromDistinction.v` of the ToS-Coq repository.

#### The Laws of Logic and Their Derivation as Theorems

**The ontological primacy of the laws of logic.**  First of all, it is important to fix the ontological status of the laws of logic. According to [[Metaphysics|“Metaphysics”]] and the position fixed in the Methodological Introduction, the laws $L1$, $L2$, $L3$, $L4$, $L5$ are *ontologically primary*. They do not *follow* from anything more primary; they are the very structure of the work of Logic on $A = \exists$, the conditions of the very possibility of the existence of anything determinate. Without them there would be no acts of distinction, no record `Distinction`, and no formal system whatsoever. This is a fact of ontology, not a consequence of mathematical work.

**What “derivation as a theorem” means.**  Nevertheless, within the *formal system* Rocq, the laws of logic can be *derived as theorems*—that is, represented as provable statements about the properties of the record `Distinction`. This is not an ontological claim but a *methodological step* within the formal system: having the record `Distinction`, we formulate a law of logic as a statement about its properties and present a proof of this statement by the means of Rocq.

The difference is important. When we say that the law $L1$ “is derived as a theorem about `Distinction`,” we do *not* assert that in reality the law of identity arises from the act of distinction or depends on it. We assert something else: in the formal record in the language of Rocq there is a structural correspondence between the fields of `Distinction` and the laws of logic, and this correspondence can be fixed as a statement provable in Rocq.

**What this gives.**  This formal result has essential methodological significance without canceling the ontological primacy of the laws. In the formal system we obtain an explicit *structural expression* of how the laws of logic work at the very first level accessible to formalization—the level of the act of distinction. The fields of `Distinction` do not *bring the laws into being*; they *manifest* their work in the simplest recordable form. If in reality the laws of logic work wherever there is determinacy of existence, then the record `Distinction` is the formal object on which this work becomes *traceable step by step* in the formal system.

According to the position fixed in the Methodological Introduction—mathematics as a language for describing the logical structure of reality—the formal theorems of Chapter 3 *describe* how the laws of logic manifest themselves in the simplest formalizable structure. They do not *create* the laws, do not *postulate* them, do not *derive* them from anything more primary. They only make visible the structure of the work of Logic that in reality is always at work.

**Double numbering at work.**  The Methodological Introduction already fixed the double numbering of the laws: ontological (“Metaphysics”) and formal (Rocq). *Ontologically*, Sufficient Reason works as a meta-law over all the others; Identity and Non-Contradiction are primary as structural conditions; the Law of Excluded Middle is ontologically *derived* from them; the Law of Order is a structural condition of hierarchy. *Formally*, in Rocq all five laws are represented by self-standing theorems: $L3$ rests on the axiom `classic`, $L5$ on the separate type `Level`. This duality is not a contradiction but two levels of one work: ontological status and formal proof.

#### The Technical Source of the Derivation

The technical basis of the present chapter is the file `LawsFromDistinction.v` (directory `src/foundation/`) of the ToS-Coq repository. The file imports two dependencies:

```coq
From ToS Require Import foundation.Distinction.
From ToS Require Import TheoryOfSystems_Core_ERR.
```

The first import is the record `Distinction` and the related constructions (including `distinction_of`) analyzed in Chapter 2. The second is the file containing the type `Level` and the order structures connected with it (the formalization of $L5$).

The file contains *twenty-two theorems* that implement the formal representation of all five laws and their combinations; this number is fixed in the file itself by the definition `laws_theorem_count`. The laws are represented by *unequal* numbers of forms: the number of forms of each law corresponds to its formal status.

- $L1$ and $L2$ have three forms: the general form (in the standard logical formulation for an arbitrary proposition, for example `Law_of_Identity : forall A, A = A`), the structural form (as a statement about an arbitrary `Distinction`, for example `L1_through_distinction`), and the canonical form (applied to the canonical distinction `distinction_of` $(P)$).
- $L3$ has three forms: the general form through the axiom `classic`, the structural form through the field `exhaustive`, and the equivalence theorem `L3_independence`.
- $L4$ has four forms: self-grounding, contraposition, canonical double negation, and classical double-negation elimination.
- $L5$ is placed in a separate apparatus of the type `Level` and is represented by its own set of theorems about the order of levels.

Such an *unequal* distribution of forms is not accidental: it reflects the difference in the formal status of the laws—$L1$ and $L2$ are constructive and read directly from the record, $L3$ requires a classical axiom, $L4$ has several working sides, and $L5$ rests on a separate layer of formalization. The chapter analyzes each law in the number of forms in which it is actually represented in the file.

Let us pass to the first law—the Law of Identity—and to its formal representation as a theorem about `Distinction`.

### Unifying Theorems

*From the volume — [chapter 1.3, this section](<math/Volume/01 First Distinction and Laws of Logic/03 Deriving the Laws of Logic from Distinction.md#unifying-theorems>).*

The five preceding sections presented the formal derivations of each of the laws $L1$, $L2$, $L3$, $L4$, $L5$ separately. The file `LawsFromDistinction.v` also contains theorems that *unite* these laws into a single structure. These unifying theorems are not a sum of what has already been said but self-standing formal statements showing that the laws work *jointly* in one and the same record `Distinction`, in one and the same hierarchy `Level`, in agreement with one another.

#### Five Laws at Once: `five_laws_from_distinction`

The central unifying theorem in `LawsFromDistinction.v` formulates all five laws as a joint property of an arbitrary `Distinction` in the context of the levels `Level`:

```coq
Theorem five_laws_from_distinction : forall D : Distinction,
  (* L1: stability  *) (positive D = positive D
                        /\ negative D = negative D) /\
  (* L2: exclusivity *) (~ (positive D /\ negative D)) /\
  (* L3: totality   *) (positive D \/ negative D) /\
  (* L4: self-grounding *) (positive D -> ~ negative D) /\
  (* L5: hierarchy  *) (forall l : Level, ~ (l << l)).
```

This statement formulates that for every act of distinction $D$ all five structural conditions hold *at once*: the identity of both sides, the exclusivity of the sides, their exhaustiveness, self-grounding, and the hierarchy of levels.

The unifying theorem gives each of the five laws in its *full* form. The law $L1$ is represented by the identity of *both* sides—both the positive, `positive D = positive D`, and the negative, `negative D = negative D`. The law $L5$ is represented by a general statement of irreflexivity *for every level*, $\forall l,\ \neg(l \ll l)$, not only for the base one. Thus the theorem does not cut down any of the laws for the sake of brevity: each of the five conjuncts is the law in the same strength in which it was analyzed separately in “The Law of Identity ($L1$)”–“The Law of Order ($L5$).”

The proof of the theorem is the conjunction of the proofs of each of the laws separately, analyzed in “The Law of Identity ($L1$)”–“The Law of Order ($L5$).” In substance the theorem shows that the five laws *do not compete* and *do not contradict one another*: they are five aspects of one structural integrity, each of which works at full strength without canceling the others.

#### The Existence of a Consistent `Distinction`: `laws_consistent`

The next theorem of `LawsFromDistinction.v` gives an *existential* result:

```coq
Theorem laws_consistent : exists D : Distinction,
  positive D /\ ~ negative D.
```

The statement: there exists an act of distinction $D$ in which the positive side holds and the negative side does not. In other words, the structure `Distinction` is *not empty* even in the strict sense that an instance with concrete determinate content is realizable in it—one that is not only formally admissible but also substantively consistent.

The existence of such an instance is a nontrivial formal result. The definition of `Distinction` as a record with four fields does not by itself guarantee that any instance at all can be built with substantively nonzero fields. The theorem `laws_consistent` shows that the building is possible: the universal construction `distinction_of` $(P)$, analyzed in [[math/Volume/01 First Distinction and Laws of Logic/02 Act of Distinction and Its Record#The Construction distinction_of: Building a Distinction from a Proposition|§ 2.5 “The Construction distinction_of: Building a Distinction from a Proposition”]] of Chapter 2, gives the required instance for any provable proposition $P$.

In substance this means that the laws of logic represented in the record `Distinction` are *realizable*. They are not empty, do not contradict themselves, and leave room for the existence of objects that satisfy all of them at once. This agrees with the ontological position: the structure of the real work of Logic cannot be empty, since the real *is*.

#### Paired Unions: `L1_L2_combined` and `L3_L4_combined`

Besides the general five and the existential theorem, `LawsFromDistinction.v` contains *paired* unions that group the laws two by two:

```coq
Theorem L1_L2_combined : forall D : Distinction,
  positive D = positive D /\ ~ (positive D /\ negative D).

Theorem L3_L4_combined : forall D : Distinction,
  (positive D \/ negative D) /\ (positive D -> ~ negative D).
```

The first theorem (`L1_L2_combined`) unites the identity of the positive side and the impossibility of the positive and the negative being present at once. In substance, this is a structural characteristic of *the determinacy of one side*: the positive is the positive, and it *is not* at the same time the negative.

The second theorem (`L3_L4_combined`) unites joint exhaustiveness and self-grounding. In substance, it is a structural characteristic of *the completeness of division with grounding*: either the positive or the negative, and if the positive, then not the negative.

**What the paired unions are for.**  The paired unions are not random combinations. They single out two blocks of meaning within the structure of a single act of distinction:

- The block $L1 + L2$: *determinacy and incompatibility*. A side is itself, and it is not itself and not-itself at once. This is the minimal structural condition of *any determinacy whatsoever*, provable *fully constructively*, without appeal to `classic`.
- The block $L3 + L4$: *completeness and groundedness*. There is no third between the sides, and the presence of one side grounds the absence of the other. This is the structural condition of *the completeness of division*, in which a dependence on the axiom `classic` appears (through `exhaustive`).

The paired unions thus do not duplicate the general five but *structure* it into two levels: the primary constructive conditions ($L1, L2$) and the conditions requiring the classical axiom ($L3, L4$ in full form). $L5$ works at a separate level of the hierarchy and does not enter these paired unions.

#### What the Collection of Theorems Shows

The twenty-two theorems of the file `LawsFromDistinction.v`—three forms for $L1$, three for $L2$, three for $L3$, four for $L4$, five for $L5$, plus four unifying ones—jointly show the following.

**The five laws work in one structure.**  The record `Distinction` with four fields and the type `Level` with its order operator form *one* formal structure in which all five laws receive their formal representations. This means that the laws are not “added” to one another from different sources; they are *read* from one and the same structure from different angles.

**Minimality is confirmed.**  Each law rests on a concrete place in the structure:

- $L1$, on the fields `positive` and `negative` (through the reflexivity of their types `Prop`);
- $L2$, on the field `exclusive`;
- $L3$, on the field `exhaustive` (and on the axiom `classic` in the general form);
- $L4$, on the self-grounding lemma, derivable from the field `exclusive`;
- $L5$, on the type `Level` and the operator $\ll$.

This is a structural confirmation of the minimality of the record analyzed in [[math/Volume/01 First Distinction and Laws of Logic/02 Act of Distinction and Its Record#Minimality of the Record: Can One of the Four Fields Be Removed?|§ 2.6 “Minimality of the Record: Can One of the Four Fields Be Removed?”]] of Chapter 2—but this minimality must be understood precisely. What is at issue is the minimality of the *chosen structural interface*, not an absolute metatheorem about the impossibility of any other encodings. One can imagine another formalization as well—for example, one where the negative side is defined as $\neg P$, so that part of the fields would be computed rather than stored. The claim of the chapter is more modest and more precise: *if* we want to store explicitly the positive side, the negative side, their exclusivity, their exhaustiveness, and the level of the hierarchy, *then* each of these places carries separate formal work, irreducible to the others—the four fields of `Distinction` plus the type `Level`. This is a claim about the minimality of this ontologically transparent record, not about the impossibility of other formalizations.

**Consistency through `laws_consistent`.**  Precision matters here. The theorem `laws_consistent` is *not* a metatheoretical proof of the consistency of the whole formal system Rocq or of the whole formalization of ToS—an internal theorem of Rocq cannot give such a proof. It shows a more modest but important fact: the record `Distinction` is *inhabited* by a concrete instance in which the positive side holds and the negative side does not. This is the local realizability of the record, a sanity check: the structure is not empty and admits a substantive example. From this it is clear that the five laws represented in the record `Distinction` leave room for the existence of an object that satisfies them jointly—but to assert the consistency of the whole system on the basis of this one theorem would be an exaggeration.

**Connection with the fixed ontology.**  In accordance with the position fixed in the Methodological Introduction and spelled out in “From Structure to Theorems: Statement of the Problem” of the present chapter, the formal theorems $L1$–$L5$ neither *create* nor *ground* the laws of logic. These laws are ontologically primary; their work in reality does not depend on any formal system. The collection of theorems of `LawsFromDistinction.v` shows something else: that the simplest formalizable object (the record `Distinction`) already carries within itself all five laws as its *structural properties*, accessible to machine checking. This is formal evidence of how deeply the work of Logic is built into the very possibility of determinate existence: even a minimal formal record of the act of distinction is insufficient to hide any of the five laws—all of them manifest themselves in it ineliminably.

**Formalization of the subtopic:** [[math/db/src/foundation/Distinction.v.md|Distinction.v]] · [[math/db/src/foundation/DistinctionCoDefinition.v.md|DistinctionCoDefinition.v]] · [[math/db/src/foundation/LawsFromDistinction.v.md|LawsFromDistinction.v]] · [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]]

## The law of identity (L1)

*From the volume — [chapter 1.3, this section](<math/Volume/01 First Distinction and Laws of Logic/03 Deriving the Laws of Logic from Distinction.md#the-law-of-identity-l1>).*

### Formulation

The Law of Identity is the statement that something is identical to itself. Ontologically, it is *a structural condition of determinacy itself*: without identity the positive side of a distinction could not be a *determinate* side and would merge into the indistinguishable (see [[math/Volume/01 First Distinction and Laws of Logic/02 Act of Distinction and Its Record#The Positive Side: What “Is” Means in Distinction|§ 2.2.2 “The Positive Side: What “Is” Means in Distinction”]] of Chapter 2). The law is neither *introduced* by us nor *derived* from anything more primary—it is a condition of the very possibility of the existence of anything determinate.

In the formal system Rocq, the law is represented by a statement about an arbitrary proposition:

$$
\forall A : \mathbf{Prop},\quad A = A.
$$

In terms of the act of distinction: the positive side is identical to itself; the negative side is identical to itself.

### Three Forms of the Theorem

The file `LawsFromDistinction.v` represents $L1$ in three forms, corresponding to three levels of work: general propositions, the structure `Distinction`, and the canonical distinction.

**The general form: `Law_of_Identity`.**  The simplest formulation, for an arbitrary proposition:

```coq
Theorem Law_of_Identity : forall (A : Prop), A = A.
Proof. reflexivity. Qed.
```

The proof consists of a single tactic, `reflexivity`—a tactic built into Rocq that closes goals of the form $x = x$ by direct reference to the rule of type equality (reflexivity). This means that the statement is *computably* recognized by the system as trivially true—without appeal to any axioms, without any substantive work.

**Through the structure of distinction: `L1_through_distinction`.**  The law expressed as a statement about an arbitrary act of distinction:

```coq
Theorem L1_through_distinction : forall D : Distinction,
  positive D = positive D /\ negative D = negative D.
Proof. intro D; split; reflexivity. Qed.
```

Here it is asserted that both sides of an arbitrary act of distinction—the positive and the negative—are identical to themselves. The proof: take an arbitrary $D$, split the conjunction into two goals, and close each with the tactic `reflexivity`. Again: not a single axiom, not a single substantive step.

**The canonical form: `L1_distinction_preserves`.**  The law applied to the canonical distinction built from an arbitrary proposition:

```coq
Theorem L1_distinction_preserves : forall P : Prop,
  positive (distinction_of P) = P.
Proof. reflexivity. Qed.
```

Here it is asserted that the positive side of the canonical distinction built from $P$ is $P$ itself. This is the formal fixing of the fact that the construction `distinction_of` $(P)$, analyzed in [[math/Volume/01 First Distinction and Laws of Logic/02 Act of Distinction and Its Record#The Construction distinction_of: Building a Distinction from a Proposition|§ 2.5 “The Construction distinction_of: Building a Distinction from a Proposition”]] of Chapter 2, *preserves* the content of the original proposition in the positive side—which is a direct expression of $L1$: $P$ remains $P$, without turning into anything else.

### The Triviality of the Proofs

All three proofs are one or two tactics, with no appeal to axioms. This does *not* mean that the law of identity is “too simple” or that its formal derivation shows nothing. The triviality of the proofs is a sign that the *record* `Distinction` already carries within itself all the information necessary for $L1$.

Concretely: the fields `positive` and `negative` have type `Prop` (see [[math/Volume/01 First Distinction and Laws of Logic/02 Act of Distinction and Its Record#Why Prop and Not bool: The Position of Logical Realism|§ 2.4 “Why Prop and Not bool: The Position of Logical Realism”]]); propositions in CIC automatically satisfy the reflexivity of type equality; `positive` and `negative`, as sides of an act of distinction, are *by definition* determinate propositions, not indistinct ones. The proof of $L1$ does not *add* anything to this arrangement—it only *fixes* it as a theorem.

In this sense the triviality of the proof is *methodological evidence*: $L1$ corresponds so directly to the structure of the fields `positive` and `negative` that there are no additional steps between the structure and the law. The Law of Identity is *already built* into the very typing of the record.

### Substantive Meaning

In keeping with the fixed position—mathematics as a language for describing the logical structure of reality—these formal theorems describe a concrete aspect of the work of Logic in what really exists.

In reality, every determinacy presupposes the identity of what is determined. If a concrete physical system has a definite state, this state *is this state* and not another. If the mathematical statement “the function $f$ is continuous at the point $x_0$” has meaning, then this statement itself is identical to itself in any context where it is used—otherwise the very notion of “asserting” would lose its meaning. If a chemical molecule has a $C_3$ symmetry axis, then it is precisely $C_3$, not $C_2$ or $C_4$.

The $L1$ theorems in Rocq do not create this structural fact of reality. They give it a *formal record* in the terms of the record: the positive side is identical to itself (`L1_through_distinction`); the construction of the canonical distinction preserves the original proposition (`L1_distinction_preserves`). These theorems are not statements about reality itself but properties of the *formal object* `Distinction`, which agrees with reality because the record is built as a formalization of the real structure of the act of distinction.

With $L1$ it has been established that the positive and the negative sides of a distinction preserve their identity. The next law, $L2$, concerns their *relation*: the impossibility of their coinciding at once.

**Formalization of the subtopic:** [[math/db/src/foundation/Distinction.v.md|Distinction.v]] · [[math/db/src/foundation/LawsFromDistinction.v.md|LawsFromDistinction.v]]

## The law of non-contradiction (L2)

*From the volume — [chapter 1.3, this section](<math/Volume/01 First Distinction and Laws of Logic/03 Deriving the Laws of Logic from Distinction.md#the-law-of-non-contradiction-l2>).*

### Formulation

The Law of Non-Contradiction is the statement that something cannot be itself and not itself at once in one respect. Ontologically, it is *a structural condition of the very possibility of division*: without the mutual exclusion of the positive and the negative sides, the division itself would fall apart, since the “positive” and the “negative” sides would merge into one (see [[math/Volume/01 First Distinction and Laws of Logic/02 Act of Distinction and Its Record#Mutual Exclusion: What Is Impossible in One Respect|§ 2.2.4 “Mutual Exclusion: What Is Impossible in One Respect”]] of Chapter 2). Like $L1$, $L2$ is not a consequence of mathematical work but a condition of the very possibility of the existence of anything determinate.

In the formal system Rocq, the law is represented by a statement about an arbitrary proposition:

$$
\forall A : \mathbf{Prop},\quad \neg(A \wedge \neg A).
$$

In terms of the act of distinction: the positive and the negative sides cannot hold at once.

### Three Forms of the Theorem

The file `LawsFromDistinction.v` represents $L2$ in three forms, parallel to the forms of $L1$ (“The Law of Identity ($L1$)”).

**The general form: `Law_of_NonContradiction`.**  For an arbitrary proposition:

```coq
Theorem Law_of_NonContradiction : forall (A : Prop), ~(A /\ ~A).
Proof. intros A [Ha Hna]. exact (Hna Ha). Qed.
```

The proof contains three tactics:

- `intros A [Ha Hna]`—the introduction of the parameter $A$ and the decomposition of the hypothesis $A \wedge \neg A$ into its components: `Ha : A` (a proof of $A$) and `Hna : ~ A` (a proof of $\neg A$).
- `exact (Hna Ha)`—the application of `Hna` (of type $A \to \mathtt{False}$) to `Ha` (of type $A$), which gives an element of type `False`—the contradiction that was to be obtained.
- `Qed`—the completion of the proof.

Unlike $L1$, here there *is* substantive work: we use the functional nature of negation ($\neg A = A \to \mathtt{False}$) to obtain a contradiction. But this work is *constructive*: it requires no appeal to any axioms. $L2$ is provable by the means of CIC itself, without extensions.

**Through the structure of distinction: `L2_from_distinction`.**  The law expressed as a statement about an arbitrary `Distinction`:

```coq
Theorem L2_from_distinction : forall D : Distinction,
  ~(positive D /\ negative D).
Proof. exact L2_exclusivity. Qed.
```

The proof is one line: `exact L2_exclusivity`, where `L2_exclusivity` is an auxiliary lemma[^29] expressing the work of the field `exclusive` as a statement about an arbitrary `Distinction`. The field `exclusive D` itself has the type $\neg(\texttt{positive} D \wedge \texttt{negative} D)$, that is, it *is* a direct proof of the required statement for a concrete $D$; the lemma `L2_exclusivity` merely generalizes this to a statement about *any* $D$.

This is a characteristic feature of work with records in Rocq, discussed in [[math/Volume/01 First Distinction and Laws of Logic/02 Act of Distinction and Its Record#Over Everything: The Work of Sufficient Reason|§ 2.2.6 “Over Everything: The Work of Sufficient Reason”]] of Chapter 2: the fields of a record are *by themselves* proofs of the corresponding statements. The $L2$ theorem through the structure of distinction is merely the formal registration of the fact that the proof already exists, built into the record itself.

**The canonical form: `L2_canonical`.**  The law for an arbitrary proposition, repeating the content of the general form, but in terms of the canonical distinction:

```coq
Theorem L2_canonical : forall P : Prop, ~(P /\ ~P).
Proof. intros P [Hp Hnp]. exact (Hnp Hp). Qed.
```

The proof repeats the general form word for word—`L2_canonical` and `Law_of_NonContradiction` are identical in content. The difference lies only in the position in the file and in the name. Here it is important to clarify in what sense this form is *canonical*: the theorem is so called *not* because it syntactically contains `distinction_of`—it works with an arbitrary proposition $P$ directly—but because it concerns the canonical pair $P  /  \neg P$, which underlies the construction `distinction_of` $(P)$. Canonicity here is by subject matter (the canonical pair), not by the syntax of the entry.

### The Field `exclusive` as a Built-In Proof

The essential difference between $L2$ and $L1$ in formal structure is as follows. For $L1$ the proof is trivial, since the reflexivity of type equality is built into CIC itself. For $L2$, however, the proof rests on a concrete *field* of the record—`exclusive`. Without this field the law $L2$ *would not follow* from the record `Distinction`; it would have to be postulated separately or proved in a complicated way.

This agrees with the minimality of the record analyzed in [[math/Volume/01 First Distinction and Laws of Logic/02 Act of Distinction and Its Record#Minimality of the Record: Can One of the Four Fields Be Removed?|§ 2.6 “Minimality of the Record: Can One of the Four Fields Be Removed?”]] of Chapter 2: it was shown that without the field `exclusive` the record loses the status of a *distinction*, since the positive and the negative sides can coincide. Chapter 3 gives a formal correlate of this observation: without the field `exclusive`, the theorem `L2_from_distinction` *could not be proved*.

Thus the field `exclusive` plays a double role: in substance it fixes the mutual exclusion of the sides of the act of distinction; formally it is a built-in proof of $L2$ for every `Distinction`.

### Substantive Meaning

In keeping with the fixed position—mathematics as a language for describing the logical structure of reality—the $L2$ theorems describe a concrete aspect of the work of Logic in what really exists.

In reality, the simultaneous presence and absence of one and the same feature *in one respect* is impossible. A molecule cannot at once have and not have a $C_3$ symmetry axis (in one respect, relative to a concrete geometry and axis). An electron cannot at once be and not be in a given quantum state (for a given system of measurements). The statement “the function $f$ is continuous at the point $x_0$” cannot at once be true and false (for a given $f$ and a given $x_0$).

The qualification “in one respect” is key, and it was already analyzed in [[math/Volume/01 First Distinction and Laws of Logic/02 Act of Distinction and Its Record#Mutual Exclusion: What Is Impossible in One Respect|§ 2.2.4 “Mutual Exclusion: What Is Impossible in One Respect”]] of Chapter 2, with reference to Aristotle’s formulation in *Metaphysics* IV.3. The same object (for example, a chemical substance) can have *one* symmetry in one respect and lack *another* in another respect; there is no contradiction here. The Law of Non-Contradiction excludes only the simultaneous presence and absence of *one and the same* feature *in one and the same respect*.

The $L2$ theorems in Rocq do not create this structural fact of reality. They give it a formal record through the field `exclusive`: within an arbitrary act of distinction, the positive and the negative sides cannot hold at once. This formal record agrees with reality because the record `Distinction` is built as a formalization of the real structure of the act of distinction.

With $L1$ and $L2$, the identity of the sides and the impossibility of their coinciding at once have been established. The next law, $L3$, concerns the *completeness* of the division: the absence of a third between the sides.

**Formalization of the subtopic:** [[math/db/src/foundation/Distinction.v.md|Distinction.v]] · [[math/db/src/foundation/LawsFromDistinction.v.md|LawsFromDistinction.v]]

## The law of excluded middle (L3) and the axiom classic

### The Law of Excluded Middle ($L3$)

*From the volume — [chapter 1.3, this section](<math/Volume/01 First Distinction and Laws of Logic/03 Deriving the Laws of Logic from Distinction.md#the-law-of-excluded-middle-l3>).*

#### The Double Status of the Law

The Law of Excluded Middle occupies a special place among the laws of logic. Ontologically, it is the condition of the *completeness of division*: in every act of distinction in which the identity of the sides ($L1$) and their exclusivity ($L2$) are already at work, no room remains for a “third”—something that would be neither the positive nor the negative side. This is a consequence of the joint work of the first two laws at the structural level: if there is identity and there is exclusivity, then there is no longer any space between the sides for anything else.

*Ontologically*, then, $L3$ is a *derived* law, deduced from the joint work of $L1$ and $L2$. This derivation is fixed in “Metaphysics” and briefly recalled in [[math/Volume/01 First Distinction and Laws of Logic/02 Act of Distinction and Its Record#Joint Exhaustiveness: That There Is No Third between the Sides|§ 2.2.5 “Joint Exhaustiveness: That There Is No Third between the Sides”]] of Chapter 2: if something determinately *is* (Identity) and cannot at once be and not be (Non-Contradiction), then the very structure of distinction leaves no room for a third. This is a structural consequence, not a self-standing condition.

A caveat is needed here, to avoid misunderstanding. What has been said is *not* a claim that $L3$ is *formally derived* from $L1$ and $L2$ in intuitionistic logic. Within CIC such a derivation is impossible: intuitionistic logic accepts both the reflexivity of equality and non-contradiction but does *not* prove $P \vee \neg P$ for an arbitrary proposition $P$. What is at issue is an *ontological* thesis of ToS: a complete act of distinction leaves no third region between the positive and the negative sides. This is a thesis about the structure of distinction, not a theorem of a formal calculus. Formally, this completeness is fixed through the axiom `classic`—precisely because the ontological thesis has no constructive formal counterpart.

*Formally*, however, in Rocq $L3$ as a statement *for an arbitrary proposition*, $\forall P : \mathbf{Prop},\;
P \vee \neg P$, is *not derivable* constructively. The reason was discussed in [[math/Volume/01 First Distinction and Laws of Logic/02 Act of Distinction and Its Record#Joint Exhaustiveness: That There Is No Third between the Sides|§ 2.2.5 “Joint Exhaustiveness: That There Is No Third between the Sides”]] of Chapter 2: to prove a disjunction constructively for an arbitrary $P$, one must *present* a concrete path—a proof of $P$ or a proof of $\neg P$. But without knowing the content of $P$, an algorithm for such a presentation is impossible. Therefore in CIC the law is fixed as the *axiom* `classic`.

Herein lies the double status of $L3$: ontologically derived (from $L1$ and $L2$ in the structure of distinction), formally self-standing (since CIC does not reproduce the ontological derivation). This duality is not a contradiction but a manifestation of the difference between the ontological structure of Logic and the technical capabilities of a concrete formal system.

#### Formulation

In the formal system Rocq, the law is represented by a statement about an arbitrary proposition:

$$
\forall A : \mathbf{Prop},\quad A \vee \neg A.
$$

In terms of the act of distinction: for an arbitrary $D : \texttt{Distinction}$, $\texttt{positive} D \vee \texttt{negative} D$ holds.

#### The Axiom `classic` and Its Role

In the file `Distinction.v`, and through it in `LawsFromDistinction.v`, the following axiom is postulated:

```coq
Axiom classic : forall P : Prop, P \/ ~ P.
```

This axiom is one of the two fundamental axioms of the ToS-Coq repository (the second is `L4_witness`, discussed in the later chapter on the axiomatic layer). It asserts that for every proposition $P$, $P \vee \neg P$ holds.

**A comment of principle from the repository.**  In the source code of the file `LawsFromDistinction.v`, a comment is attached to this axiom that deserves to be quoted explicitly:

> L3 is not an EXTRA axiom: it IS our formalization of “distinction is
> exhaustive”. classic = L3.

This statement calls for clarification—and for precision. Technically, `classic` *is* an axiomatic extension of the constructive basis of CIC: in the pure Calculus of Inductive Constructions the statement $\forall P,\ P \vee \neg P$ is not provable, and `classic` is added to the system as a classical principle. This technical fact should not be denied. But the quoted comment speaks of something else—not of the technical status of `classic` in CIC but of its place *within* ToS. And here `classic` is not an external, extraneous addition to the ontology: it is the *formal record* of the law $L3$—of one of the four moments of the act of distinction, joint exhaustiveness ([[math/Volume/01 First Distinction and Laws of Logic/02 Act of Distinction and Its Record#Joint Exhaustiveness: That There Is No Third between the Sides|§ 2.2.5 “Joint Exhaustiveness: That There Is No Third between the Sides”]] of Chapter 2). The field `exhaustive` in the record `Distinction` *is* a concrete manifestation of the same content: it postulates that for a concrete act of distinction $D$ one of the two sides necessarily holds. The axiom `classic` generalizes this to a statement about an arbitrary proposition.

Thus the two levels must be kept apart. At the level of *technique*, `classic` is an axiomatic extension of CIC. At the level of the *ontology* of ToS, `classic` is not *added* to the structure `Distinction` as something alien; it *expresses* in general form what is already built into the record itself through the field `exhaustive`. This is a formal correlate of the ontological position: joint exhaustiveness is a necessary moment of the act of distinction, without which the division itself would be incomplete.

**The ontological grounding of accepting the axiom.**  The acceptance of `classic` in ToS is grounded ontologically: according to “Metaphysics,” in reality there is *always* a determinate state of affairs—either something holds or it does not (in one respect). That we have no algorithm to establish, for each concrete proposition $P$, which state of affairs holds does not cancel the ontological fact: the state of affairs is determinate. Constructive undecidability is an epistemological limitation (the impossibility of always finding out); the axiom `classic` is the fixing of ontological determinacy (one of the two always holds).

#### Formal Theorems

The file `LawsFromDistinction.v` represents $L3$ in three forms.

**The general form: `Law_of_ExcludedMiddle`.**  The law in the standard formulation for an arbitrary proposition:

```coq
Theorem Law_of_ExcludedMiddle : forall (A : Prop), A \/ ~A.
Proof. exact classic. Qed.
```

The proof is one line: `exact classic`. The theorem is a direct application of the axiom `classic` to an arbitrary proposition. This is the literal expression of what the comment quoted above formulates in words: `classic = L3`.

**Through the structure of distinction: `L3_from_distinction`.**  The law expressed as a statement about an arbitrary `Distinction`:

```coq
Theorem L3_from_distinction : forall D : Distinction,
  positive D \/ negative D.
Proof. exact L3_totality. Qed.
```

The proof rests on the auxiliary lemma `L3_totality`[^30], which expresses the work of the field `exhaustive` as a statement about an arbitrary `Distinction`. The field `exhaustive D` itself has the type $\texttt{positive} D \vee \texttt{negative} D$, that is, it *is* a direct proof of the required statement for a concrete $D$; the lemma `L3_totality` generalizes this to a statement about *any* $D$.

Unlike `Law_of_ExcludedMiddle`, `L3_from_distinction` *does not require* a direct appeal to the axiom `classic` in its proof—the field `exhaustive` is enough for it. However, the very existence of the field `exhaustive` with arbitrary contents in the record `Distinction` is provided, in the final analysis, by the same axiom: the universal construction `distinction_of` $(P)$ ([[math/Volume/01 First Distinction and Laws of Logic/02 Act of Distinction and Its Record#The Construction distinction_of: Building a Distinction from a Proposition|§ 2.5 “The Construction distinction_of: Building a Distinction from a Proposition”]] of Chapter 2) rests on `classic` in building the field `exhaustive` for an arbitrary $P$. Thus `classic` works in `distinction_of`, while `L3_from_distinction` works with an already built `Distinction`.

**The equivalence of `classic` and $L3$-through-distinction:
`L3_independence`.**  The file contains one more theorem about $L3$, which completes the picture:

```coq
Theorem L3_independence :
  (forall D : Distinction, positive D \/ negative D)
  -> (forall P : Prop, P \/ ~ P).
Proof. intros _ P. exact (classic P). Qed.
```

It asserts that excluded middle for every act of distinction implies excluded middle for every proposition. Together with `L3_from_distinction`, which gives the converse direction, this shows that $L3$-through-distinction and `classic` are *equivalent in strength*—the same identity `classic` $=$ $L3$, now carried through in both directions. The name of the theorem, `L3_independence`, indicates its role: $L3$ does not *reduce* to the other laws; it carries its own content, exactly coinciding with the content of `classic`. It is worth stating precisely, however, what the theorem does *not* do: it does not prove—and cannot prove *within* Rocq—the metatheoretical thesis that constructive logic satisfies $L1, L2, L4,
L5$ but not $L3$ (this thesis is genuinely metatheoretical, for it speaks of a system *without* `classic`, whereas we work in a system *with* `classic`). The theorem fixes the internally accessible part: the exact coincidence of $L3$-through-distinction and `classic`.

#### The Field `exhaustive` and the Connection with Minimality

The situation parallels the case of $L2$: for $L3$, the proof `L3_from_distinction` rests on a concrete *field* of the record—`exhaustive`. Without this field the law $L3$ *would not follow* from the record `Distinction`.

This again agrees with the minimality of the record analyzed in [[math/Volume/01 First Distinction and Laws of Logic/02 Act of Distinction and Its Record#Minimality of the Record: Can One of the Four Fields Be Removed?|§ 2.6 “Minimality of the Record: Can One of the Four Fields Be Removed?”]] of Chapter 2: it was shown that without the field `exhaustive` the record loses the status of a *complete* division, since a “third way” may turn up between the sides. Chapter 3 gives the formal correlate: without the field `exhaustive`, the theorem `L3_from_distinction` would not be provable; one would have to apply `classic` separately, for each concrete $D$, to the concrete $\texttt{positive} D$ and $\texttt{negative} D$, which contradicts the idea of the *structure* of distinction as a self-standing object.

Thus the fields `exclusive` and `exhaustive` play parallel roles: in substance they fix two sides of the completeness of division (exclusivity and exhaustiveness); formally they serve as built-in proofs of $L2$ and $L3$, respectively, for every `Distinction`.

#### Substantive Meaning

In keeping with the fixed position—mathematics as a language for describing the logical structure of reality—the $L3$ theorems describe a concrete aspect of the work of Logic in what really exists.

In reality, every determinate state of affairs *is determinate*: either something holds or it does not. A molecule either has a $C_3$ symmetry axis or does not (in one respect, relative to a concrete geometry). An integer is either even or not. A statement is either true for a given situation or not. There is no third—no state “neither true nor false”—in the real ontology of determinate existence.

The qualification “in one respect,” discussed in connection with $L2$, applies here as well: one and the same object can be in different states with respect to different features or in different respects, and in each respect the law $L3$ works separately.

The $L3$ theorems in Rocq do not create this structural fact of reality. They give it a formal record through the field `exhaustive` and the axiom `classic`: within an arbitrary act of distinction, the positive or the negative side necessarily holds. The axiom `classic` does not *add* anything to the structure of the act of distinction—it only *expresses* in general form the fact that is already built into the record itself through the field `exhaustive`.

With $L1$, $L2$, and $L3$, the identity of the sides, the impossibility of their coinciding, and the absence of a third between them have been established. The next law, $L4$, turns to the *groundedness* of the act of distinction itself, and here the work goes beyond a single record `Distinction` to its properties as a structure.

### `classic`: The Technical Attestation of $L3$ in CIC

*From the volume — [chapter 1.6, this section](<math/Volume/01 First Distinction and Laws of Logic/06 Axiomatic Minimum and Status Mechanism.md#classic-the-technical-attestation-of-l3-in-cic>).*

#### The Declaration and Its Source

The statement declared in the file `ToS_Axioms.v` as `classic` has the
signature:

```coq
classic : forall P : Prop, P \/ ~P.
```

In words: for every proposition $P$, either $P$ or $\neg P$ holds. This
is the classical Law of Excluded Middle.

In the ToS repository `classic` is not declared anew. In the line of the
file `ToS_Axioms.v`:

```coq
Require Export Coq.Logic.Classical_Prop.
```

the standard module `Classical_Prop` of the Rocq library, in which
`classic` is already declared as an `Axiom`, is imported and re-exported.
After this line the statement `classic` is available in all files that
import `ToS_Axioms`.

That `classic` is taken from the standard library is *not* an accidental
circumstance: the author of the ToS repository does not invent a separate
variant of the Law of Excluded Middle but uses what is already fixed in
the Rocq platform—the very fact that working with classical logic in CIC
requires an explicit declaration exists in Rocq independently of ToS.

A precise remark on the current state of the repository is, however,
necessary. Logically, the project has *two* assumed axiomatic
declarations—$L3$ and $L4$. Technically, however, $L3$ is registered in
more than one place: besides the re-export from `ToS_Axioms.v`, in some
early foundation files—in particular, in `Distinction.v`—$L3$ is declared
*locally*, by the direct line
`Axiom classic : forall P : Prop, P \/ ~ P`,
with the accompanying comment “1 axiom (classic = L3).” In substance this
is the very same $L3$; but technically it is a separate local `Axiom`
declaration, not reduced to the central `ToS_Axioms.v`. Therefore the
thesis “everything beyond the CIC platform fits into two declarations”
should be understood *logically* (two laws—$L3$ and $L4$), not as a claim
that the code contains exactly two physical `Axiom` lines. This is a
place that should be synchronized in the repository: remove the local
`Axiom classic` from `Distinction.v` and replace it with an import of
`ToS_Axioms`, bringing the project to a single center of axioms.

#### Why CIC Does Not Have $L3$ by Default

To understand why `classic` has to be declared as an `Axiom` (rather than
derived as a theorem), one must have a clear picture of the
*constructive* character of CIC.

In CIC a proof of a proposition $P$ is the *construction* of an object of
type $P$. For a proposition $P \vee Q$, the construction is an indication
of which of the two sides is chosen, together with a proof of that side:
either a proof of $P$ placed in the *left* branch or a proof of $Q$ placed
in the *right* branch. In the particular case $P \vee \neg P$, the right
branch is a proof of $\neg P$, that is, a function $P \to \bot$.

Applied to $P \vee \neg P$, this means the following. To prove
$P \vee \neg P$ constructively for an *arbitrary* proposition $P$, one
must, for every such $P$, either build a proof of $P$ or build a function
from $P$ to $\bot$. But if $P$ is an *arbitrary* proposition, we have no
general way of doing either: which particular $P$ we shall have to handle
is unknown until a concrete $P$ is received. Constructing an indication of
the left or the right side for all $P$ at once is constructively
impossible.

**An example of structural undecidability.** 
Consider the following class of propositions. Let $p$ be a natural
number encoding a program (for example, in the sense of a universal
Turing machine or an equivalent model), and let $x$ be a natural number
given as input to this program. The proposition $H(p, x)$—“the program
$p$ halts on input $x$”—is a concrete statement for each pair $(p, x)$.

For individual concrete $(p, x)$ the value of $H(p, x)$ may be known: for
some programs halting is obvious, for others it is provably impossible.
However, there is no *general* algorithm deciding $H(p, x)$ for an
arbitrary pair—this is Turing’s classical result (the halting problem is
structurally undecidable). This is *not* a statement about the limits of
our present knowledge; it is a *proved* structural fact about the absence
of a general decider.

Accordingly, for an arbitrary pair $(p, x)$ one cannot in general
constructively present *either* a proof of $H(p, x)$ *or* a proof of
$\neg H(p, x)$—not for an epistemic reason (“we do not know yet”) but for
a structural one (no general constructive method exists). Nevertheless,
by $L3$, for each concrete pair exactly one of the two holds. It is
precisely this situation—where $L3$ is structurally true but not
constructively derivable—for the sake of which `classic` is declared in
the ToS repository.

**What CIC gives without `classic`.** 
CIC does not rule out $L3$—it simply does not *derive* it as a general
theorem. If for a concrete proposition $P$ a proof of $P$ or a proof of
$\neg P$ is known, the constructive system accepts it; if decidability
has been proved for $P$ (the existence of an algorithm that answers, for
each case, whether $P$ holds or not), this too does not require
`classic`. `classic` becomes necessary precisely when the work is carried
on with an *arbitrary* proposition for which neither a proof, nor a
refutation, nor decidability is known in advance.

**A methodological remark.** 
The declaration `classic` secures work with $L3$ for arbitrary
propositions, but this does not mean that in ToS every statement of
existence should be justified through `classic`. When the existence of a
mathematical object—a number, a function, a structure—is at issue, the
preferred path is not to enumerate candidates in the hope of finding one
but to present a *formula of construction*, that is, a *process* that
produces this object. A process on $ℕ$ works potentially—by $P4$,
$ℕ$ is an inductive rule unfolded step by step, not a completed set; and
the existence of an object given by a process is a *property of the
process*, not the result of a lucky enumeration.

In this sense `classic` is a technical means applicable where other paths
are not feasible (as in the case of structural undecidability), not the
preferred way of working with existence in ToS. In substance ToS inclines
toward a process ontology—existence through construction—and turns to
`classic` when the corresponding process is impossible *by structure*,
not for lack of effort.

*In CIC the Law of Excluded Middle is *not* ruled out. It is not
*derived* as a general theorem. Declaring `classic` as an `Axiom` is the
formal way of introducing it into the system while keeping strict control
over where exactly it is used.*

#### $L3$ as a Structural Law of the Act of Distinction

The fact that CIC does not derive $L3$ as a general theorem says nothing
about the *substantive* status of $L3$. This is a limitation of a *formal
system*, not a statement about the structure of the act of distinction.

The substantive justification of $L3$ is in Chapter 3, § 3.4. Let us
briefly recall the structure of the derivation. By its structure the act
of distinction is *total*: when $A$ is singled out from $\neg A$,
everything that is not $A$ is assigned to $\neg A$ by that very act. No
*third* region, belonging neither to $A$ nor to $\neg A$, is left in the
act of distinction itself. If such a region arises, this means that the
distinction *was not* an act of distinction with respect to $A$—that is,
a *different* distinction took place, or the distinction did not take
place.

In the record `Distinction` this totality is fixed by the field
`exhaustive : positive \\/ negative`, which *requires* a proof that one
of the sides holds. This field is the formal expression of $L3$ within
`Distinction`; and it is this field that requires `classic` when
`distinction_of P` is built for an arbitrary proposition $P$.

The substantive path:

- the totality of the act of distinction;
- $L3$ as a law;
- the field `exhaustive` in the record `Distinction`;
- `classic` as an `Axiom` in `ToS_Axioms.v`, because CIC by default does not derive $L3$.

The technical path:

- CIC is constructive;
- $L3$ requires a declaration;
- `classic` is declared as an `Axiom`;
- work with `Distinction` becomes possible for arbitrary propositions.

These two paths *meet* in one line of code—the declaration of `classic`
as an `Axiom`[^31].
Substantive derivability and the technical necessity of a declaration
coincide here in result but differ in nature.

#### Derived Principles from `classic`

From `classic`, as from an initial statement, the ToS repository derives
several frequently used derived principles. They are theorems (not
axioms), but they are systematically applied in further code; it is
useful to fix them already in the present section.

**Double negation (`NNPP_from_L3`).** 
The statement $\neg \neg P \to P$—so-called *double negation*—is
classically valid but not constructively derivable. In the ToS repository
it is proved:

```coq
Lemma NNPP_from_L3 : forall P : Prop, ~~P -> P.
Proof. intros P Hnn. destruct (classic P); [assumption | contradiction]. Qed.
```

The proof applies `classic` to $P$, examines both cases ($P$ holds—then
$P$ is what is sought; $\neg P$ holds—then from
$\neg \neg P$ and $\neg P$ we obtain a contradiction), and in each case
completes the proof.

**The computational version (`L3_informative`).** 
CIC distinguishes between the propositional disjunction $P \vee Q$
(type Prop) and the informative disjunction $\{P\} + \{Q\}$ (type `Set`
or `Type`). The first asserts the *existence* of one of the cases; the
second makes it possible to distinguish *computationally* which of the
cases holds.

The ToS repository proves:

```coq
Lemma L3_informative : forall P : Prop, {P} + {~P}.
```

The proof rests on `classic` (as the source of $L3$ in propositional
form) and on `L4_witness` (as the source of the possibility of extracting
a concrete case from existence)—that is, on *both* axioms of ToS. This
statement is essential: it makes it possible to pass from a statement of
the existence of one of the sides to the *computational* distinguishing
of this side.

Here it is important to avoid an inaccuracy. `L3_informative` is *not*
required for the construction `distinction_of`: as can be seen from the
file `Distinction.v`, `distinction_of` $(P)$ lives in Prop and, for the
field `exhaustive`, uses only `classic` $P : P \vee \neg P$—a
propositional disjunction, not the informative $\{P\}+\{\neg P\}$.
`L3_informative` is needed in *other* places—where a branch must be
distinguished computationally, that is, where a passage from a
propositional disjunction to an informative one (from Prop to `Type`) has
to be made. It is precisely for such a passage that *both* axioms are
needed; `distinction_of` makes no such passage.

Having fixed `classic` as the first of the two `Axiom` declarations in
ToS and its substantive connection with the law $L3$, we pass to the
analysis of the second declaration—`L4_witness`, the technical
attestation of the law $L4$ in CIC.

**Formalization of the subtopic:** [[math/db/src/foundation/Distinction.v.md|Distinction.v]] · [[math/db/src/foundation/DistinctionCoDefinition.v.md|DistinctionCoDefinition.v]] · [[math/db/src/foundation/LawsFromDistinction.v.md|LawsFromDistinction.v]] · [[math/db/src/settheory/BorelDeterminacy.v.md|BorelDeterminacy.v]] · [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]] · [[math/db/src/ToS_Axioms.v.md|ToS_Axioms.v]]

## The law of sufficient reason (L4) and L4_witness

### The Law of Sufficient Reason ($L4$)

*From the volume — [chapter 1.3, this section](<math/Volume/01 First Distinction and Laws of Logic/03 Deriving the Laws of Logic from Distinction.md#the-law-of-sufficient-reason-l4>).*

#### Ontological Status: A Meta-Law

The Law of Sufficient Reason occupies a special position in ToS among the five laws of logic, different from that of $L1$, $L2$, and $L3$.

Ontologically, according to “Metaphysics,” $L4$ is a *meta-law*. It does not work “alongside” Identity, Non-Contradiction, and Excluded Middle as one of several equal laws; it works *over* them, as the very action of Logic in which grounding becomes possible. $L1$, $L2$, $L3$ are structural conditions of determinacy; $L4$ is the meta-structure in which these conditions have force, since each of them is *grounded*.

Applied to the act of distinction, this means that each of the four moments of the act (the identity of the sides, exclusivity, exhaustiveness, the division itself) has a *ground*, and the act itself as a whole has a ground for taking place as it does and not otherwise ([[math/Volume/01 First Distinction and Laws of Logic/02 Act of Distinction and Its Record#Over Everything: The Work of Sufficient Reason|§ 2.2.6 “Over Everything: The Work of Sufficient Reason”]] of Chapter 2). Without the work of $L4$, the other laws would remain empty formal requirements, connected with no determinate real structure.

This meta-role of $L4$ is expressed in Rocq in two ways. On the one hand, it is *built into* the very type system of CIC: every definition requires grounding (these are the types), every theorem requires a proof (these are the proof terms), every construction must be checkable (this is the kernel of the system). This built-in character was discussed in [[math/Volume/01 First Distinction and Laws of Logic/02 Act of Distinction and Its Record#Over Everything: The Work of Sufficient Reason|§ 2.2.6 “Over Everything: The Work of Sufficient Reason”]] of Chapter 2 as “the work of Sufficient Reason as an organizing principle of the formal system.”

On the other hand, Rocq also has a *concrete* formal expression of $L4$—as a *property* of the record `Distinction`. The present section is devoted to this expression.

#### Formalization: Self-Grounding

In `LawsFromDistinction.v`, the law of Sufficient Reason is formalized through the statement of the *self-grounding* of the act of distinction. The content of this statement is as follows: for an arbitrary `Distinction` $D$, if the positive side holds, then the negative side does not hold.

In formal notation:

$$
\forall D : \texttt{Distinction},\quad
  \texttt{positive} D \;\to\; \neg \texttt{negative} D.
$$

**Why precisely this formulation.**  At first glance this entry may seem remote from the classical Sufficient Reason (“everything has a ground”). But the connection is substantive and deserves clarification.

The positive side $\texttt{positive} D$ is the *grounding* of the determinacy of the act of distinction—of the fact that the given act distinguishes precisely *this* and not something else. If the positive ground holds, then the opposite side *has no ground* for holding at the same time—otherwise the act would cease to be an act of distinction. The statement $\texttt{positive} D \to \neg \texttt{negative} D$ is thus an expression of the fact that *the presence of a ground* for one side *closes off* the ground for the opposite one. Self-grounding *is* the structural manifestation of Sufficient Reason at the level of the record: each field of `Distinction` is grounded not from outside but through its connection with the other fields.

**Connection with the field `exclusive`.**  Formally, the statement $\texttt{positive} D \to \neg \texttt{negative} D$ is derived from the field `exclusive`, which has the type $\neg(\texttt{positive} D \wedge \texttt{negative} D)$. These are equivalent forms: “not both at once” is equivalent to “if one, then not the other.” In substance, however, these forms express different aspects of one structure: `exclusive` is a symmetric statement of incompatibility; `L4_self_grounding` is a directed statement that the presence of one side excludes the other. Sufficient Reason works in both forms, but in self-grounding it shows itself as an *asymmetric* consequence, which corresponds to the ontological character of grounding.

#### Four Forms of the Theorem

The file `LawsFromDistinction.v` represents $L4$ in four forms. The first two are symmetric applications of self-grounding to the two sides of an arbitrary $D$; the last two are classical consequences for an arbitrary proposition.

**The direct form: `Law_of_SufficientReason`.**  Self-grounding from the positive to the negation of the negative:

```coq
Theorem Law_of_SufficientReason : forall D : Distinction,
  positive D -> ~ negative D.
Proof. exact L4_self_grounding. Qed.
```

The proof is one line: `exact L4_self_grounding`, where `L4_self_grounding` is an auxiliary lemma[^32] expressing self-grounding as a statement about an arbitrary `Distinction`. The lemma rests on the field `exclusive` (through an equivalent transformation).

**The contrapositive form: `L4_contra`.**  Self-grounding in the reverse direction:

```coq
Theorem L4_contra : forall D : Distinction,
  negative D -> ~ positive D.
Proof. exact L4_contrapositive. Qed.
```

If the negative side holds, then the positive side does not. This is a statement symmetric to `Law_of_SufficientReason`, resting on the same structural connection of the fields of the record.

**The canonical form: `L4_canonical`.**  Self-grounding for an arbitrary proposition (without appeal to `Distinction`):

```coq
Theorem L4_canonical : forall P : Prop, P -> ~~P.
Proof. intros P Hp Hnp. exact (Hnp Hp). Qed.
```

The statement: if $P$ holds, then the negation of $P$ does not hold—equivalently, “$P$ holds $\Rightarrow$ one cannot at the same time assert $\neg P$.” This is a standard rule of intuitionistic logic, provable *constructively*, without appeal to `classic`. As in the case of `L2_canonical`, the form is called canonical by subject matter, not by syntax: the theorem works with an arbitrary proposition $P$ directly and does not contain `distinction_of`, but it concerns the canonical pair $P  /  \neg P$ that underlies `distinction_of` $(P)$.

**Double negation: `L4_double_negation`.**  Here the form of the law requires the *reverse* implication:

```coq
Theorem L4_double_negation : forall P : Prop, ~~P -> P.
Proof. intros P Hnnp. destruct (classic P) as [Hp | Hnp].
  - exact Hp.
  - exfalso. exact (Hnnp Hnp). Qed.
```

The statement: if the double negation of $P$ holds, then $P$ itself holds as well. This is a *classical* result, not derivable constructively: the proof rests on the axiom `classic` (applied to an arbitrary $P$ to obtain the cases $P$ or $\neg P$, after which the argument is completed by handling each case).

**The connection of `L4_canonical` and `L4_double_negation`.**  These two theorems express *opposite directions* in one pair of statements: $P \to \neg\neg P$ (provable constructively) and $\neg\neg P \to P$ (requires `classic`). The direct direction expresses that the presence of a ground for $P$ excludes a ground for $\neg P$; the reverse direction, that the absence of a ground for $\neg P$ is itself a ground for $P$. The first is a structural consequence of exclusivity; the second is a manifestation of the completeness of division (the same as $L3$). Therefore the second direction requires the same axiom.

This deserves special emphasis. Despite the name `L4_double_negation` and its placement in the $L4$ block, the formal dependence of this theorem is $L3$: double-negation elimination is proved through `destruct (classic P)` and therefore rests on the classical axiom. Hence `L4_double_negation` is better understood not as a pure consequence of the self-grounding of $L4$ but as a *meeting point* of $L4$ and $L3$: the form belongs to the $L4$ block, while the formal carrier is $L3$.

#### The Axiom `L4_witness`

The ToS-Coq repository has a second fundamental axiom (besides `classic`) connected with $L4$—the axiom `L4_witness`. Its role is to provide the *witnessing* of individual existence, not an arbitrary *choice*: the passage from the statement `exists x, P x` to a definite witness `{x | P x}`. This is a formal trace of the thesis of the determinedness of existence, and it *should not* be confused with the Axiom of Choice: the Axiom of Choice builds a choice function for an arbitrary family of sets, whereas `L4_witness` extracts a witness from a *single* fact of existence. In the context of the E/R/R status-transfer mechanism, this is the central technical means.

Here we only mention the existence of this axiom. Its detailed discussion is in the later chapter on the axiomatic layer of ToS, which analyzes both fundamental axioms (`classic` and `L4_witness`) and their relation to the principle $P4$ (the renunciation of the Axiom of Choice) and to the status-transfer mechanism in E/R/R.

#### Substantive Meaning

In keeping with the fixed position—mathematics as a language for describing the logical structure of reality—the $L4$ theorems describe a concrete aspect of the work of Logic in what really exists.

In reality, every determinate state of affairs has a ground for being as it is. A molecule has a $C_3$ symmetry axis by virtue of the concrete geometry of the arrangement of its atoms and bonds, not arbitrarily. An integer is even by virtue of its concrete construction as a multiple of two, not “by chance.” The statement “the function $f$ is continuous at the point $x_0$” is true by virtue of the fact that for every $\varepsilon > 0$ there exists a corresponding $\delta$; it is not true out of nowhere.

At the same time, the presence of a ground for one determinacy *closes off* the ground for its opposite *in one respect*. If a molecule has a $C_3$ axis, then in the same geometric respect it does not have an “absence of a $C_3$ axis.” If a number is even, then in the same arithmetical respect it is not odd. The self-grounding of the act of distinction formally expresses this structural connection.

The special ontological status of $L4$ as a meta-law shows itself in the fact that in all the examples given, the *ground* of a concrete determinacy’s holding lies not “beside” the fact but *beneath* it—in a more fundamental structure of the real. The molecule has $C_3$ *thanks to* the concrete structure of its bonds; the number is even *thanks to* its concrete construction; the statement is true *thanks to* the concrete structure of the function. This underlying of grounds is a manifestation of the meta-role of $L4$ as the very action of Logic in which groundedness becomes possible.

The $L4$ theorems in Rocq do not create this structure of reality. They give its formal expression in the simplest form: the self-grounding of `Distinction` as the fact that the presence of one side excludes the other. The full unfolding of Sufficient Reason as the organizing principle of the whole formal system—through types, proofs, constructions—works at a broader level that does not reduce to a single theorem.

With $L1$, $L2$, $L3$, $L4$, four laws concerning the structure of a single act of distinction have been established. The last, $L5$, concerns the *hierarchy* of acts of distinction and works at another level, which requires a separate formal structure. We pass to it in the next section.

### `L4_witness`: The Technical Attestation of $L4$ in CIC

*From the volume — [chapter 1.6, this section](<math/Volume/01 First Distinction and Laws of Logic/06 Axiomatic Minimum and Status Mechanism.md#l4_witness-the-technical-attestation-of-l4-in-cic>).*

#### The Declaration

The second of the two `Axiom` declarations of ToS, declared in the file
`ToS_Axioms.v`, has the following signature:

```coq
Axiom L4_witness : forall (A : Type) (P : A -> Prop),
  (exists x, P x) -> {x : A | P x}.
```

In words: for every type $A$ and predicate $P : A \to
Prop$, if there exists an element $x : A$ satisfying $P$, then this
element can be *extracted* together with a proof of $P(x)$.

Unlike `classic`, which is re-exported from the Rocq standard library,
`L4_witness` is declared directly in the ToS-Coq repository. The Rocq
standard library has analogous constructions, but in the ToS repository
all of them are *excluded* from import[^33]. The reason
for the exclusion will become clear in the course of the present section and is
analyzed in detail in § 6.4.

#### From `exists` to `sig`: What the Axiom Does

To understand exactly what `L4_witness` asserts, one must have a clear
picture of the difference between two related constructions of CIC—
`exists` and `sig`.

**Propositional existence (`exists`).** 
The notation `exists x, P x` has type Prop. It is a *proposition*
asserting that *some* $x$ satisfying $P$ exists. Precision is needed
here. A proof of `exists x, P x` in CIC is usually built through the
constructor `ex_intro` and *contains* a concrete witness $x_0$. But since
this proof lives in Prop, the elimination restriction applies to it: in
general, $x_0$ *cannot* be extracted as a computational value of type
`Type`. It is therefore wrong to say that the proposition
`exists x, P x` “carries no witness”; it is more exact to say that the
witness *is there* in its proof but is in general *inaccessible* as a
computational value. It is this inaccessibility, not the absence of a
witness, that constitutes the barrier.

**Informative existence (`sig`).** 
The notation $\{x : A \mid P x\}$—short for `sig P`—has type `Type`. It
is a *pair* consisting of an element $x_0 : A$ and a proof of $P(x_0)$.
Unlike the propositional construction, this one *gives access* to the
witness: having an object of type $\{x : A \mid P x\}$, one can
computationally extract its first component and work with it further.

**The barrier between Prop and Type.** 
In CIC there is a structural barrier between these two constructions.
Having a proof of `exists x, P x` (that is, an object of type Prop), one
*cannot* in general constructively build from it an object of type
$\{x : A \mid P x\}$ (of type `Type`). This barrier is connected with
*singleton elimination*—a rule of CIC that by and large does not allow
propositional objects to be used to build informative ones, in order to
keep the propositional level independent of the computational one.

The axiom `L4_witness` precisely *overcomes* this barrier: it asserts
that the passage from the propositional form $\exists x.  P(x)$ to the
informative form $\{x : A \mid P x\}$ is *always possible*. This is the
technical content of the axiom.

#### The Substantive Ground: The Determinacy of Existence

Why `L4_witness` corresponds precisely to the law $L4$ requires an exact
substantive analysis, since technically it is a statement about the
extraction of a witness, whereas in substance $L4$ (Chapter 3, § 3.5) is
the Law of Sufficient Reason. The connection between these two
formulations is as follows.

**Existence = determinacy.** 
In the position of ToS, existence is never “being as a fog.” To exist is
to be *set apart* from what is not, that is, to be *determinate*. This is
the content of [[Metaphysics|“Metaphysics”]] and the content of the law $L4$ unfolded in
Chapter 3. When we assert “there exists an $x$ satisfying $P$,” we assert
the presence of a *determinate* $x$, distinguishable from everything
else, not a vague possibility of something of the kind.

Applied to the existential $\exists x.  P(x)$, this means the following:
if this existential is true, the existing $x$ is *some particular* $x$,
not “a cloud of possibilities.” The fact that the name of this $x$ is not
shown in the propositional notation is a feature of the *notation*, not of
the structure of existence. Structurally, $x$ is determinate; formally,
`L4_witness` gives a way to *access* this determinacy.

**Self-grounding as the meaning of $L4$.** 
In Chapter 3 (§ 3.5) the Law of Sufficient Reason was formulated through
the idea of *self-grounding*: every act of distinction presents within
itself the ground of its own realizability—the witness with respect to
which the distinction took place. For $\exists x.  P(x)$ such a witness
is $x_0$ itself, satisfying $P$: the *presence* of $x_0$ is the ground of
the truth of the existential.

In the formal part, the axiom `L4_witness` translates this substantive
observation into constructive form: “where there is a ground, there is
access to it.” If an insurmountable barrier stood between an existential
and its witness, a state of affairs would be possible in which existence
is asserted without the possibility of accessing what exists. Such a
state of affairs contradicts the position of ToS, and `L4_witness`
formally excludes it.

*Extracting a witness by `L4_witness` is not an act of *choice* from a
set of possible options. It is the *acknowledgment* that existence is
always determinate. The witness is not chosen; it *is presented* as the
ground of the very fact of existence.*

#### The Distinction from the Axiom of Choice

It is easy to look at the signature of `L4_witness` as a “little Axiom
of Choice”: in both cases an element is extracted from a statement of
existence. Such a view is superficial and mistaken. The difference
between the two statements—`L4_witness` and the Axiom of Choice—is
structural and essential.

**What `L4_witness` works with.** 
*One* existential $\exists x.  P(x)$ is taken, and *one* witness is
extracted from it. There is no “choice between alternatives” here: for
the given $P$ the witness is already determined (structurally), and the
axiom only gives constructive access to it. This is a *local* operation,
concerning one particular existential.

**What the Axiom of Choice works with.** 
A *family* of existentials $\{\exists x.  P(i, x) \mid
i \in I\}$ is taken, indexed by some set $I$, and the existence of a
*choice function* $f : I \to A$ is asserted, which for each index $i$
presents the corresponding witness. This is a *global* operation,
requiring a consistent choice over all indices at once, while for
different $i$ the witnesses are independent.

**Where the difference lies.** 
`L4_witness` says: “each individual existence is determinate.” The Axiom
of Choice in its set-theoretic sense says: “witnesses can be consistently
chosen for an arbitrarily large family of existences simultaneously.” The
first is a statement about the determinacy of each existence separately;
the second, a statement about the possibility of gathering them
simultaneously into a function. The difference here is *structural*,
categorial: `L4_witness` extracts a witness from one existential, whereas
the set-theoretic Axiom of Choice asserts a choice function for a
completed family of sets.

**A technical caveat: choice-like strength.** 
Here, however, an honest technical caveat is needed, without which the
distinction would sound stronger than it is. It would be *wrong* to claim
that `L4_witness` “does not allow the Axiom of
Choice to be derived” at all. `L4_witness` is declared as a principle
*polymorphic* over `Type`:

$$
\texttt{L4\_witness} : \forall (A : \texttt{Type}) (P : A \to Prop),\;
  (\exists x,\ P x) \;\to\; \{x : A \mid P x\}.
$$

From such a form, if a family of existences is given as a function
$\forall i : I,\ \exists x : A_i,\ P_i x$, a choice function *is built*:
it suffices to apply `L4_witness` under a lambda over $i$ and take the
first projection. That is, as a type-theoretic principle of passage from
`exists` to `sig`, `L4_witness` has *choice-like* strength—in essence it
is the principle of indefinite description.

The correct formulation is therefore as follows. `L4_witness` *is not*
the Axiom of Choice in the set-theoretic sense of choice from a completed
family of sets—and it is precisely this set-theoretic AC that the
principle $P4$ does not admit, as a completed infinity (§ 6.5). But as a
polymorphic type-theoretic principle, `L4_witness` has choice-like
strength: given a family of proofs of existence, it allows one to define
a function that chooses a witness at each index. In the volume these two
things must be kept apart: the set-theoretic AC, incompatible with $P4$,
which `L4_witness` is *not*, and the *type-theoretic* strength of
`L4_witness` as a principle of description. What separates ToS from
theories with set-theoretic AC is not the absence of choice-like strength
at the level of types but the refusal of a *completed* family of
simultaneous choices.

A full analysis of the hierarchy of classical axioms and of the place of
`L4_witness` in it is given in § 6.4.

#### A Derived Principle: `L4_definite`

From `L4_witness` the repository derives the principle `L4_definite`,
which concerns *unique* existentials:

```coq
Lemma L4_definite : forall (A : Type) (P : A -> Prop),
  (exists! x, P x) -> {x : A | P x}.
```

Here $\exists! x.  P(x)$ is the standard notation for “there exists a
unique $x$ satisfying $P$.” The statement `L4_definite` extracts this
unique $x$ as an informative value of type $\{x :
A \mid P x\}$.

In substance, `L4_definite` is a strictly weaker version of
`L4_witness`: it requires not merely existence but existence *and
uniqueness*. The proof in the repository reduces it to `L4_witness`
trivially: $\exists x.  P(x)$ is extracted from $\exists! x.  P(x)$, and
`L4_witness` is applied.

One thing is essential: even if `L4_witness` should seem to someone “too
strong,” there is an explicitly stated weaker form—one that works only in
the case of unique existences—and this form is fixed in the repository
separately. This makes it possible to distinguish explicitly in the code
between situations that require the full strength of `L4_witness` and
situations in which `L4_definite` suffices.

Having fixed `L4_witness` as the second of the two `Axiom` declarations
of ToS, its substantive connection with the law $L4$, and its fundamental
difference from the Axiom of Choice, we pass to an exact formal analysis
of the hierarchy of classical axioms, in which `L4_witness` occupies a
strictly determined place.

**Formalization of the subtopic:** [[math/db/src/foundation/Distinction.v.md|Distinction.v]] · [[math/db/src/foundation/LawsFromDistinction.v.md|LawsFromDistinction.v]] · [[math/db/src/foundation/MetaPairStrength.v.md|MetaPairStrength.v]] · [[math/db/src/settheory/ChoicePriceMap.v.md|ChoicePriceMap.v]] · [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]] · [[math/db/src/ToS_Axioms.v.md|ToS_Axioms.v]]

## The law of order (L5)

*From the volume — [chapter 1.3, this section](<math/Volume/01 First Distinction and Laws of Logic/03 Deriving the Laws of Logic from Distinction.md#the-law-of-order-l5>).*

### The Level at Which $L5$ Works: The Hierarchy of Acts

The Law of Order differs from $L1$, $L2$, $L3$, $L4$ in the *level* of its action. The first four laws concern the structure of a *single* act of distinction—the identity of the sides, exclusivity, exhaustiveness, groundedness. $L5$ *makes possible* the very structure of *relations between* acts of distinction—their sequence, hierarchy, ordering.

Ontologically, $L5$ is a structural condition of *the very possibility of hierarchy*: every determinate existence unfolds at definite levels, and these levels stand in a relation of order. One level precedes another; one act of distinction logically or structurally presupposes another. Without this ordering there would be no sequence of reasoning, no possibility of *building* one thing on another—no formal system and no mathematical work at all.

This position is unfolded in a separate work by the author on the methodology of E/R/R[^34], where $L5$ is shown to be the condition of the very possibility of any determinate system. *Horizontally*, $L5$ shows itself in any sequence of elements at one level—in their ordering relative to one another. *Vertically*, in the hierarchy of levels: the elements of a system of level $n+1$ are themselves systems of level $n$. In the present chapter we touch only on the *formal* side of $L5$: the theorems proved in `LawsFromDistinction.v`. The full methodological unfolding of $L5$ through E/R/R is the subject of Chapter 4 of the present volume.

### The Formal Apparatus: The Type `Level`

Since $L5$ *gives* the hierarchy itself—makes it possible as a structure—its formalization requires a *separate* structure, one in which one can speak of levels and the relations between them. In ToS-Coq this structure is the type `Level`, defined in the file `TheoryOfSystems_Core_ERR.v`.

`Level` is introduced as an inductive type representing the levels of the hierarchy. In the current formalization in `TheoryOfSystems_Core_ERR.v`, $L_1$ is *not* an atomic level in the sense of “the level of atoms” but *the fundamental level of Logic and the ground*; the next level, $L_2$, is built over it, $L_3$ over $L_2$, and so on. On `Level` a strict order operator $\ll$ is defined (formally `level_lt`, abbreviated `<<`); the entry $l_1 \ll l_2$ reads: *$l_1$ is more fundamental, closer to the ground, than $l_2$*. A function `level_depth : Level -> nat` is also defined, giving the depth of each level.

Here we do not unfold the definitions of `Level` and $\ll$ in full—they belong to the later chapter on the structure of levels, which discusses the formal apparatus of $L5$ as a self-standing structure, its role in the work of E/R/R, and its connection with the principles $P1$ (*Level Separation*) and $P2$ (*Hierarchy*). In the present section we concentrate on the *theorems* that formulate the properties of this structure as a formalization of $L5$.

### The Theorems of $L5$

The file `LawsFromDistinction.v` represents $L5$ through five theorems about the properties of the type `Level`.

**Irreflexivity: `L5_hierarchy`.**  No level precedes itself:

```coq
Theorem L5_hierarchy : forall l : Level, ~ (l << l).
Proof. exact level_lt_irrefl. Qed.
```

This is the central structural property of the order. If a level preceded itself, the hierarchy would lose its meaning—it would be impossible to speak of “higher” and “lower,” since every level would be both higher and lower than itself. Irreflexivity guarantees that the hierarchy is a *strict* structure, not a cyclic one.[^35]

**Transitivity: `L5_transitivity`.**  The order is transitive:

```coq
Theorem L5_transitivity : forall l1 l2 l3 : Level,
  l1 << l2 -> l2 << l3 -> l1 << l3.
Proof. exact level_lt_trans. Qed.
```

If $l_1$ precedes $l_2$ and $l_2$ precedes $l_3$, then $l_1$ precedes $l_3$. This is a standard property of a strict order, ensuring that the hierarchy is consistent: a chain of relations leads from any lower level to any higher one through the intermediate ones.

**A concrete relation: `L5_concrete`.**  A concrete manifestation of the order:

```coq
Theorem L5_concrete : L1 << L2.
Proof. exact L1_lt_L2. Qed.
```

The atomic level $L_1$ precedes the level $L_2$. This is not a general statement about arbitrary levels but a concrete one, fixing a concrete relation in the hierarchy. $L_2 \ll L_3$ and so on are proved similarly.

**A chain: `L5_chain`.**  The combination of concrete relations into a chain:

```coq
Theorem L5_chain : L1 << L2 /\ L2 << L3.
Proof. split.
  - exact L1_lt_L2.
  - exact L2_lt_L3. Qed.
```

The atomic level precedes the second, and the second precedes the third. Combining two concrete statements demonstrates that the hierarchy *extends* through the levels successively, forming a chain.

**The absence of infinite descent: `L5_no_infinite_descent`.**  Every level has a finite depth:

```coq
Theorem L5_no_infinite_descent : forall l : Level,
  exists n : nat, level_depth l = n.
Proof. intro l. exists (level_depth l). reflexivity. Qed.
```

For every level $l$ there exists a natural number $n$ expressing its depth. The name `L5_no_infinite_descent` should be understood as an *interpretation*, not as the literal content of the theorem. Formally, the theorem proves a weaker statement: each level is assigned a finite natural depth, and this follows trivially from the definition of `level_depth`. It does *not* formulate or prove the absence of an infinite descending chain as a statement about the relation on sequences of levels—that is, it does not assert $\neg \exists f : \mathbb{N} \to \texttt{Level},\
\forall n,\ f(n{+}1) \ll f(n)$. The substantive interpretation is nonetheless legitimate: since `Level` is given inductively and each level has a finite depth, the very construction of the type points to the absence of non-well-founded descent—the hierarchy is grounded from below, and a descent through the levels sooner or later reaches the fundamental level $L_1$. But it is important to distinguish: *this* is an interpretation resting on the inductive arrangement of `Level`, whereas the theorem `L5_no_infinite_descent` itself fixes only the finiteness of depth. The property agrees with the principle $P4$ (constructivity, the completedness of processes), which will be analyzed in detail in the later chapter on the axiomatic layer.

### What the $L5$ Theorems Show

Unlike $L1$–$L4$, the $L5$ theorems are not tied to a single record `Distinction`. They work with a self-standing structure—the type `Level` and the operator $\ll$. This is a structural manifestation of the fact that $L5$ *gives* the very possibility of a hierarchy of acts and does not work on the structure of a single act.

At the same time, the connection with `Distinction` is preserved at the ontological level: every act of distinction takes place *at a definite level*, and the passage from one act to another (for example, from distinguishing types of numbers to distinguishing types of functions over them) is a passage between levels. The record `Distinction` formalizes the structure of a single act; the type `Level` formalizes the structure of relations between the levels at which acts take place.

The five $L5$ theorems—irreflexivity, transitivity, concrete relations, the chain, the absence of infinite descent—characterize the order $\ll$ as strict, transitive, concretely realizable, and grounded from below. These are the minimal structural conditions under which the hierarchy can work as a basis for the formal derivation of more complex structures, which is what happens in the subsequent parts of the present volume.

### Substantive Meaning

In keeping with the fixed position—mathematics as a language for describing the logical structure of reality—the $L5$ theorems describe a concrete aspect of the work of Logic in what really exists.

In reality, every determinate structure *unfolds at levels* that stand in a relation of order. In the physical world: the level of elementary particles, the level of atoms, the level of molecules, the level of macroscopic bodies—each subsequent level is built on the preceding one and has no meaning without it. In mathematics: the level of the natural numbers, the level of sets of natural numbers, the level of functions over these sets—the same hierarchy. In reasoning: the recognition of an object, its clarification, the selection of a framework, comparison, inference—steps arranged in a definite order, without which reasoning falls apart.[^36]

The irreflexivity of the order ($l \not\ll l$) expresses that a level cannot precede itself—a molecule does not precede a molecule, a number does not precede itself, a step of reasoning does not precede itself. Transitivity ($l_1 \ll l_2 \wedge l_2 \ll l_3 \to l_1 \ll l_3$) expresses that hierarchical relations are consistent: if elementary particles precede atoms and atoms precede molecules, then particles precede molecules. The absence of infinite descent expresses that the hierarchy has a ground—some base level below which there is nothing.

The $L5$ theorems in Rocq do not create these structural facts of reality. They give them formal expression through the type `Level` and the operator $\ll$. The full disclosure of $L5$ as a structural condition of all work with hierarchical systems is in the later chapters: in the chapter on the structure of levels (the formal apparatus) and in the chapter on the methodology of E/R/R (in which $L5$ corresponds to the category *Rules*—the rules that order the work of a system).

With $L1$, $L2$, $L3$, $L4$, $L5$, all five laws of logic have been established in their formal representation in Rocq. The file `LawsFromDistinction.v` also contains theorems that unite these laws into a single structure—we pass to them in the next section.

**Formalization of the subtopic:** [[math/db/src/foundation/Distinction.v.md|Distinction.v]] · [[math/db/src/foundation/GroundedOrderedStructure.v.md|GroundedOrderedStructure.v]] · [[math/db/src/foundation/L5_as_Theorem.v.md|L5_as_Theorem.v]] · [[math/db/src/foundation/LawsFromDistinction.v.md|LawsFromDistinction.v]] · [[math/db/src/foundation/MetaPairStrength.v.md|MetaPairStrength.v]] · [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]]

## Paradoxes as construction errors

### Paradoxes as a Confusion of E/R/R Categories

*From the volume — [chapter 1.4, this section](<math/Volume/01 First Distinction and Laws of Logic/04 ERR Ontology of a System.md#paradoxes-as-a-confusion-of-err-categories>).*

In § “Application to Distinction”–“Application to distinction_of” the E/R/R methodology worked as a *constructive* instrument: we analyzed well-built structures and made sure that they are well-formed. The present section reverses the direction: E/R/R is applied as a *diagnostic* instrument to structures in which something goes wrong—to the classical paradoxes.

The central observation: paradoxes are *diagnostic signals* that the E/R/R arrangement has been violated in the construction—not deep mysteries revealing the limits of reason. Under correct diagnosis a paradox is not *solved*: it is *laid open*—it becomes visible where exactly the construction violates the categorial arrangement, and the very question the paradox poses turns out to be ill-posed.

***Paradoxes are a confusion of E/R/R categories: one and the
same object attempts to play two different categorial
roles at once.***

#### The Diagnostic Function of E/R/R

**Laying open, not solving.**  There is a difference in principle between two approaches to paradoxes: solving and laying open. To solve a paradox is to answer the question it poses: “is the lying sentence true?” or “does Russell’s set contain itself?” To *lay a paradox open* is to show that the question itself is ill-posed and has no meaningful content, since the construction underlying it violates the structure.

Laying open is not evasion. It is *exact diagnosis*: an indication of where exactly the construction goes beyond the bounds of a correct categorial labeling. Once the diagnosis has been made, the paradox receives no answer: it ceases to be a question.

**E/R/R as a universal diagnostic instrument.**  Since every correct system has an E/R/R structure, any construction claiming the status of a system must be analyzable through the three categories—Elements, Roles, Rules—unambiguously and without self-reference. Paradoxes are precisely those constructions for which such an analysis is *impossible*: one and the same entity attempts to occupy the places of different categories at once. This is a structural violation that is formalized in Rocq and checked by machine.[^37]

#### The Place of Structural Paradoxes in the General Classification

In a broader work on the diagnosis of paradoxes[^38], paradoxes are classified by the type of violation:

- *Structural paradoxes* violate the vertical arrangement by confusing E/R/R categories; there is self-reference in the construction itself. These include the paradoxes of Russell, the Liar, Grelling, Cantor, Burali-Forti, Berry, Richard, Curry, Yablo, and others.
- *Defective paradoxes* contain a flaw in the premises (conceptual indeterminacy, a hidden contradiction, a false premise, a category mistake). These include, in particular, the sorites paradox, the paradox of the Ship of Theseus, Zeno’s paradoxes, and the paradoxes of infinity (Hilbert, Galileo, Banach–Tarski).
- *Non-paradoxes* are counterintuitive but correct results containing no contradiction (Monty Hall, the [[Birthday Paradox|birthday paradox]], [[Simpsons Paradox|Simpson’s paradox]]).

In the present section we analyze in detail the *structural* paradoxes—those that are resolved directly through E/R/R diagnosis. Defective paradoxes and non-paradoxes require other instruments, which lie beyond the scope of the present work.

#### Russell’s Paradox: Element `=` Rule

**The construction.**  Consider the set $R$ of all sets that do not contain themselves. The question is: does $R$ contain itself? If $R \in R$, then by definition $R \notin R$; if $R \notin R$, then by definition $R \in R$. A contradiction.

**E/R/R diagnosis.**  In Russell’s construction one and the same entity—the set $R$—occupies two categories at once:

- As an Element: $R$ acts as a candidate for its own membership; the question “$R \in R$?” presupposes $R$ as an element.
- As a Rule: $R$ is defined by the rule “does not contain itself” and itself plays the role of the criterion by which its own membership is checked.

In other words: *Element `=` Rule*. The object attempts to be at once that which is classified and that which classifies.

**The violation of $P1$.**  In “$P1$: Hierarchy” it was shown that $P1$ (Hierarchy, $S \notin S$) is derived from $L1 + L5$. Applied to Russell’s paradox: a set cannot be its own element, since the organizer and the organized stand at different levels. The construction $R \in R$ requires $\text{Level}(R) < \text{Level}(R)$, which violates the irreflexivity of $L5$.

**Laid open formally.**  In the repository Russell’s construction is formalized as `russell_system` in `ERRWellFormedness.v` and checked for well-formedness—the result is `false`. This is established by machine by two theorems in two files: the lemma `russell_ill_formed` in `ERRWellFormedness.v` itself (directly about `russell_system`) and the lemma `russell_is_ill_formed` in `ParadoxDiagnosis.v` (through the map `paradox_system`, which assigns to a type of paradox its E/R/R system).[^39]

**The historical solution and its place in the E/R/R picture.**  The classical solution—Russell’s theory of types—distributes sets and elements over different types, making self-membership syntactically inexpressible. The Axiom of Regularity in ZFC formulates the same requirement by ruling out $\in$-cycles. Both solutions are particular cases of the general $P1$: the organizer and the organized are different levels.

#### The Liar Paradox: An Element Applies a Rule to Itself

**The construction.**  The statement $L$: “This statement is false.”[^40] If $L$ is true, then $L$ is false; if $L$ is false, then $L$ is true. A contradiction.

**E/R/R diagnosis.**  The statement $L$ occupies two positions:

- As an Element: $L$ is the statement itself, toward which the truth-value evaluation is directed.
- As a Rule: $L$ applies the operation of truth-value evaluation to itself—it contains this very operation within itself.

This is a special case: *an Element applies a Rule to itself*. The self-referential application of evaluation leads to this: the statement must exist *before* its own evaluation (as an object) and at the same time *contain* this evaluation (as part of itself).

**The violation of $L5$.**  By $L5$, operations stand at a level above that to which they are applied. Truth-value evaluation is an operation working on a statement as on an object. Including the evaluation in the statement itself merges the levels of operation and operand, which is structurally impossible.

**Laid open formally.**  The Liar construction is formalized as `liar_system`; the theorem `liar_is_ill_formed` establishes its ill-formed status.

**The connection with Tarski’s hierarchy.**  Tarski separated the object language and the metalanguage: the truth-value evaluation of the statements of the object language is carried out in the metalanguage, at a level above. This is a particular case of the hierarchy of levels. The relation to our approach must be formulated precisely. Tarski builds an *open* hierarchy of languages and metalanguages, continuing upward without bound. In ToS the hierarchy of levels `Level` is arranged similarly in one respect and differently in another: each *particular* level has a finite depth relative to the ground (this is the content of $L5$ and of the theorem `L5_no_infinite_descent`), but the hierarchy itself *has no internal upper bound*—it continues upward without bound through the constructor of the next level. That is, the difference does not lie in “our hierarchy is finite, while Tarski’s is infinite”: it is true that each level is reachable in a finite number of steps from the ground, and at the same time there are unboundedly many levels.

#### Grelling’s Paradox: Rule `=` Element

**The construction.**  A word is called *heterological* if it does not describe itself (for example, “long” is a short word and does not describe itself). Is the word “heterological” heterological? If yes, then by definition it does *not* describe itself, that is, it is not heterological; if no, then it describes itself, and hence it is heterological.

**E/R/R diagnosis.**  The word “heterological” occupies two positions:

- As a Rule: it is a property (a rule of the applicability of a predicate) working on words.
- As an Element: in the test for self-applicability it is itself considered as a word to which the rule is applied.

Here *Rule `=` Element*. The rule attempts to be its own operand.

**The violation of the hierarchy.**  A property (a predicate) and the object to which it is applied are different levels ($L5$). The property “heterological” is applied at the second-order level—to words themselves as objects of the first-order level. Applying the property *to itself* requires the property to be at two levels at once, which is impossible by $P1$.

**Laid open formally.**  `grelling_system` is ill-formed; the theorem `grelling_is_ill_formed`.

**A historical parallel.**  Russell’s stratification of types: predicates on words stand at a level above words; the application of a predicate to the predicate itself as to a word is blocked syntactically.

#### [[Cantors Paradox|Cantor’s Paradox]] and the Burali-Forti Paradox

**Cantor’s paradox.**  The set of all sets $U$. It must contain all sets, including itself, which gives $U \in U$.

*E/R/R diagnosis*: $U$ occupies two positions—as a System (the whole system of all sets) and as an Element (a member of itself). This is *System `=` Element of itself*. A direct violation of $P1$.

**The Burali-Forti paradox.**  The set of all ordinal numbers. Its order type is an ordinal greater than all ordinals, which contradicts its own definition as the set of all of them.

*E/R/R diagnosis*: the totality of all ordinals $\Omega$ occupies two positions—as a Totality (the set itself) and as an Element (entering into this totality). Structurally the same error: *Totality `=` Element of itself*.

**Laid open formally.**  Both constructions are structurally equivalent to Russell’s construction: the self-membership of a totality. In the repository they are represented through `russell_system` (Cantor) and `grelling_system` (Burali-Forti) as concretizations of the general pattern of self-membership.[^41]

**The historical solution.**  In ZFC the renunciation of the universal set and the passage to proper classes (NBG, MK) formalize exactly the exclusion that $P1$ expresses: totalities cannot be their own elements.

#### Unified Diagnosis

**The main theorem.**  All five paradoxes analyzed are structurally ill-formed. In Rocq this is fixed by a single theorem:

```coq
Theorem all_paradoxes_ill_formed : forall p : ParadoxType,
  is_well_formed (paradox_system p) = false.
```

where `ParadoxType` enumerates the five paradoxes and `paradox_system` assigns to each of them a formal construction.[^42]

**The unified table.**  All five structural paradoxes are brought together in a single table by the type of violation of the E/R/R categories:

| **Paradox** | **E/R/R violation** | **Hist. solution** |
|---|---|---|
| Russell | Element `=` Rule | Theory of types |
| Liar | Element applies Rule to itself | Tarski’s hierarchy |
| Grelling | Rule `=` Element | Stratification of types |
| Cantor | System `=` Element of itself | No univ. set |
| Burali-Forti | Totality `=` Element of itself | Proper classes |

**The contrapositive.**  If a system is well-formed, it cannot coincide with any of the paradoxical constructions. This is fixed by the theorem `well_formed_paradox_free`: well-formedness *excludes* paradoxicality.

**The connection with the principles $P1$–$P4$.**  The principles analyzed in “The Four Principles” work as structural blocks against paradoxes:

- $P1$ (Hierarchy) blocks the paradoxes of Russell, Cantor, and Burali-Forti by ruling out self-membership.
- $P2$ (Criterion Precedence) blocks the Liar by requiring that truth-value evaluation be defined before it is applied to a statement.
- $P3$ (Intensional Identity) distinguishes “empty” systems with different criteria—unlike ZFC, where there is a unique empty set.
- $P4$ (Finite Actuality) lays open the paradoxes of infinity (Hilbert, Galileo, Banach–Tarski), which the classification counts as *defective*: they arise from treating infinity as a completed object.

#### Counterexamples: Well-Formed Systems

The diagnostic function of E/R/R works in both directions. Not only do paradoxes receive an exact diagnosis: well-formed systems are *verified* as correct.

**The natural numbers.**  The structure of the natural numbers is analyzed through E/R/R as follows:

- Elements: particular natural numbers $1, 2, 3, …$ as bearers.
- Roles: the position “one” (the beginning) and the position “successor” (for each number).
- Rules: the universal layer ($L1$–$L5$) and the concrete layer (the rules of construction—one and successor).

The categories are unambiguous; there is no self-reference.[^43] The natural numbers are a well-formed system.

**Chess.**  The game of chess is also analyzed through E/R/R:

- Elements: the particular pieces on the board and the squares of the board.
- Roles: the types of pieces (king, queen, bishop, and so on), the types of squares, the notions of position and move.
- Rules: the universal layer and the concrete layer (the rules of moves, the conditions of victory).

Each piece is precisely an element, not a rule; each rule is precisely a rule, not a piece. The categories do not mix; there is no self-reference. Chess is a well-formed system.[^44]

**Consequence: the criterion works both ways.**  E/R/R diagnosis distinguishes paradoxes from well-formed systems exactly and formally. Paradoxes are revealed as ill-formed automatically (Rocq compiles and checks); well-formed systems—from arithmetic to games—pass the check. This is a systematic criterion that does not depend on the particular features of the structure under consideration.

With the analysis of paradoxes as the diagnostic work of E/R/R we complete the substantive unfolding of the chapter. The unfolded structure—the record `Distinction`, the laws $L1$–$L5$, the principles $P1$–$P4$, the E/R/R arrangement, and the hierarchy of levels—becomes the basis for the following chapters, in which the formal apparatus will receive further technical refinements and will be applied to subtler questions of metamathematics.

### The Rule of Levels and Paradox-Freedom by Construction

*From the volume — [chapter 10.1, this section](<math/Volume/10 Set Theory without the Axiom of Choice/01 Set as a System Not an Object.md#the-rule-of-levels-and-paradox-freedom-by-construction>).*

The order of levels is given by a strict relation $l_1 \ll l_2$ (“$l_1$ is more fundamental than $l_2$”). It is *irreflexive*: no level is below itself. In ToS this is not a postulate but a *theorem*: $l \ll l$ entails a strict decrease of the natural-number depth of the level, which is impossible.[^45] Hence the principle P1: *no self-membership*.

P1 does the work that in ZFC is partly carried by the Axiom of Foundation (Regularity): the exclusion of self-membership and of cyclic totalization across levels. The forms are *functionally kindred* but do not literally coincide: ZFC *adds* Foundation as a separate axiom to rule out $\in$-cycles; ToS makes them *structurally impossible*—the exclusion is a consequence of the definition of a level, not a superfluous postulate.

The condition of *well-formedness* of a system is exactly this: the criterion domain lies strictly below the system itself (P2). Russell’s famous “set of all sets that do not contain themselves” fails precisely this condition—its criterion would have to range over its own level. Therefore it is not ruled out *ad hoc*; it simply *does not form* as a well-formed system.[^46]

*The order of levels is a role-rule constituting the theory; its irreflexivity is the condition of well-formedness that makes the system paradox-free by construction. Where ZFC excludes by an axiom, ToS does not form by structure.*

### Paradoxes as Category Mistakes

*From the volume — [chapter 10.1, this section](<math/Volume/10 Set Theory without the Axiom of Choice/01 Set as a System Not an Object.md#paradoxes-as-category-mistakes>).*

The three classical paradoxes—Russell’s, Cantor’s, and Burali-Forti’s—are, from the standpoint of ToS, *one* move: the reification of a *role/rule-totality* (“the set of all …,” “the level of all …”) as a completed Element-object.

**Russell.** $R=\{x \mid x\notin x\}$ is impredicative: it is defined through quantification over a totality that includes it. Under P1 (hierarchy) and P4 (Finite Actuality) it does not form: there is no completed totality of “all sets,” and self-membership is impossible.[^47]

**Burali-Forti.** “The set of all ordinals” leads to an ordinal greater than all ordinals. In ToS the corresponding device—“the level of all levels”—is impossible *structurally*: for any candidate for the top $M$, its *successor* $\mathrm{LS} M$ no longer lies below-or-equal to $M$. The top escapes by one step—and so for every candidate.[^48]

**Cantor’s paradox of the universal set.** “The set of all sets” (and its diagonal companion) is blocked in ToS by the same rule: the system “of all systems of level $L_2$” would require a criterion over level $L_2$, while the criterion must be strictly below.[^49]

The diagnosis is one: the phrase “$X$ of all $X$” names a *rule* (an order of generation), not an Element-object. The paradox arises at exactly the moment when this rule is demanded *as a completed thing*. To remove the paradox is to return the phrase to its true category: a role/rule, not an element.

*The paradox is a role-diagnostic: it points to the reification of a rule-totality as an Element. P1 removes level self-reference, and P4 rules out completed totality as an Element; together they return all three (Russell, Burali-Forti, Cantor) to a category mistake—not by a separate exclusion for each, but by a change of category.*

**Formalization of the subtopic:** [[math/db/src/cs/RussellViaLawvere.v.md|RussellViaLawvere.v]] · [[math/db/src/foundation/Distinction.v.md|Distinction.v]] · [[math/db/src/foundation/ERRActualization.v.md|ERRActualization.v]] · [[math/db/src/foundation/ERRBeingAndStatus.v.md|ERRBeingAndStatus.v]] · [[math/db/src/foundation/ERRGrandTour.v.md|ERRGrandTour.v]] · [[math/db/src/foundation/ERRStratification.v.md|ERRStratification.v]] · [[math/db/src/foundation/ERRSubobjectClassifier.v.md|ERRSubobjectClassifier.v]] · [[math/db/src/foundation/ERRWellFormedness.v.md|ERRWellFormedness.v]] · [[math/db/src/foundation/LawsFromDistinction.v.md|LawsFromDistinction.v]] · [[math/db/src/foundation/P4CompletedInfinity.v.md|P4CompletedInfinity.v]] · [[math/db/src/foundation/P4ProhibitsImpredicative.v.md|P4ProhibitsImpredicative.v]] · [[math/db/src/foundation/ParadoxDiagnosis.v.md|ParadoxDiagnosis.v]] · and 5 more in the [[math/db/logic|formalization database]]

## E/R/R Analysis

The E/R/R analysis of chapter 10.1: this is its home topic — its subtopics take up most of the chapter.

### E/R/R Analysis (chapter 10.1)

*From the volume — [chapter 10.1, this section](<math/Volume/10 Set Theory without the Axiom of Choice/01 Set as a System Not an Object.md#err-analysis>).*

Let us gather the structure of the chapter in the generating order.

| **Layer** | **Content** |
|---|---|
| *Rules* (L5) | the order of levels $\ll$ (P1, irreflexive); criterion${}+{}$P2 (domain strictly below)—they do the work of Separation; the hierarchy as a constitutive rule |
| *Roles* (L4) | set ${}={}$ System; $\in{}={}$`element_at` (position); “being a collection,” “being a member” |
| *Elements* (L1${}+{}$P4) | at each stage, finite data; a completed infinite collection is a role-limit, not an Element |

**Well-formedness.** A system is well-formed $\Longleftrightarrow$ its criterion domain is strictly below (P2); the irreflexivity of $\ll$ guarantees the absence of $\in$-cycles *by construction*.

**What it yields.** Foundation $\to$ a theorem (`level_lt_irrefl`); the work of Separation is done by
criterion${}+{}$P2; paradoxes $\to$ structurally impossible. The strong axioms lose their work as soon as one stops reifying a collection as an Element.

**Diagnosis.** The root error is “the set as a completed object”; every strong axiom and every paradox is a particular manifestation of it.

**Honest boundaries.** The principle L4 (witness extraction from a single $\exists$) is not the Axiom of Choice as a completed graph, but its strength is choice-like: choice over any family follows from it ([[Formalization]]); this is clarified in 10.4. The power set *as an object* is not built here (only the type of bool-predicates, 10.3). ToS does not prove the metatheoretical independence of AC (forcing, models): what is at issue is an *object-level* bypass of choice.

*A set is a role-System; membership is a role; the hierarchy is a rule; completed infinity is a role-limit. A strong axiom and a paradox are two forms of one error: the reification of a role/rule as an Element.*

## Formalization of the Topic

38 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/logic|formalization database]].

[[math/db/src/CauchyReal.v.md|CauchyReal.v]] · [[math/db/src/Countability_Q.v.md|Countability_Q.v]] · [[math/db/src/cs/RussellViaLawvere.v.md|RussellViaLawvere.v]] · [[math/db/src/foundation/BinarityVsTotality.v.md|BinarityVsTotality.v]] · [[math/db/src/foundation/Distinction.v.md|Distinction.v]] · [[math/db/src/foundation/DistinctionCoDefinition.v.md|DistinctionCoDefinition.v]] · [[math/db/src/foundation/ERRActualization.v.md|ERRActualization.v]] · [[math/db/src/foundation/ERRBeingAndStatus.v.md|ERRBeingAndStatus.v]] · [[math/db/src/foundation/ERRFromDistinction.v.md|ERRFromDistinction.v]] · [[math/db/src/foundation/ERRGrandTour.v.md|ERRGrandTour.v]] · [[math/db/src/foundation/ERRStratification.v.md|ERRStratification.v]] · [[math/db/src/foundation/ERRSubobjectClassifier.v.md|ERRSubobjectClassifier.v]] · [[math/db/src/foundation/ERRWellFormedness.v.md|ERRWellFormedness.v]] · [[math/db/src/foundation/GroundedOrderedStructure.v.md|GroundedOrderedStructure.v]] · [[math/db/src/foundation/L5_as_Theorem.v.md|L5_as_Theorem.v]] · [[math/db/src/foundation/LawsFromDistinction.v.md|LawsFromDistinction.v]] · [[math/db/src/foundation/MetaPairStrength.v.md|MetaPairStrength.v]] · [[math/db/src/foundation/P4CompletedInfinity.v.md|P4CompletedInfinity.v]] · [[math/db/src/foundation/P4ProhibitsImpredicative.v.md|P4ProhibitsImpredicative.v]] · [[math/db/src/foundation/ParadoxDiagnosis.v.md|ParadoxDiagnosis.v]] · [[math/db/src/foundation/PrinciplesFromLaws.v.md|PrinciplesFromLaws.v]] · [[math/db/src/foundation/PrinciplesFromLawsDerived.v.md|PrinciplesFromLawsDerived.v]] · [[math/db/src/foundation/PrinciplesToERR.v.md|PrinciplesToERR.v]] · [[math/db/src/foundation/TotalityNow.v.md|TotalityNow.v]] · [[math/db/src/foundation/TransfiniteInductionLevel.v.md|TransfiniteInductionLevel.v]] · [[math/db/src/IntensionalIdentity.v.md|IntensionalIdentity.v]] · [[math/db/src/LevelForgetFunctor.v.md|LevelForgetFunctor.v]] · [[math/db/src/physics/Orthogonality.v.md|Orthogonality.v]] · [[math/db/src/process/ProcessCore.v.md|ProcessCore.v]] · [[math/db/src/SchroederBernstein_ERR.v.md|SchroederBernstein_ERR.v]] · [[math/db/src/settheory/BorelDeterminacy.v.md|BorelDeterminacy.v]] · [[math/db/src/settheory/CantorTheoremGeneral.v.md|CantorTheoremGeneral.v]] · [[math/db/src/settheory/ChoicePriceMap.v.md|ChoicePriceMap.v]] · [[math/db/src/stdlib/Category.v.md|Category.v]] · [[math/db/src/stdlib/GroupTheory.v.md|GroupTheory.v]] · [[math/db/src/stdlib/Topology.v.md|Topology.v]] · [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]] · [[math/db/src/ToS_Axioms.v.md|ToS_Axioms.v]]

<script src="/math/db/assets/math-cards.js?v=4c7eb58b5b" data-mc-boot></script>

---

[^1]: Aristotle, *Posterior Analytics*, I, 3 (72b5–25). Aristotle considers three positions on the starting point of scientific knowledge: infinite regress, circularity, and the existence of fixed starting points. He rejects the first two and accepts the third.
[^2]: Gödel, K. *On Formally Undecidable Propositions of Principia Mathematica and Related Systems*, 1931. Gödel’s second theorem establishes that in any formal system capable of expressing arithmetic, the statement of the consistency of this system is not provable by the means of the system itself.
[^3]: Anselm of Canterbury, *Proslogion*, II–IV. English edition: *Proslogium*, trans. Sidney Norton Deane (Chicago: Open Court, 1903). The argument was later reproduced in various forms by Descartes (*Meditations*, V) and Leibniz (*Monadology*, §44–45); it was subjected to critical analysis by Kant (*Critique of Pure Reason*, B 620–630) and, in the twentieth century, by Russell.
[^4]: Parmenides, fr. B6 DK. See also fr. B2: “The first, namely, that It is, and that it is impossible for it not to be … The other, namely, that It is not, and that it must needs not be.” English edition: trans. John Burnet, in *Early Greek Philosophy*, 2nd ed. (London: Adam and Charles Black, 1908).
[^5]: Parmenides, fr. B2.3–5 DK. Greek: $\dot{\eta}$ $\mu\grave{\varepsilon}\nu$ $\ddot{o}\pi\omega\varsigma$ $\ddot{\varepsilon}\sigma\tau\iota\nu$ $\tau\varepsilon$ $\kappa\alpha\grave{\iota}$ $\dot{o}\varsigma$ $o\dot{v}\kappa$ $\ddot{\varepsilon}\sigma\tau\iota$ $\mu\grave{\eta}$ $\varepsilon\tilde{\iota}\nu\alpha\iota$…
[^6]: Parmenides, fr. B2.7–8 DK. English edition: trans. John Burnet, in *Early Greek Philosophy*, 2nd ed. (London: Adam and Charles Black, 1908).
[^7]: Aristotle, *Metaphysics*, IV.3, 1005b19–23.
[^8]: Ibid., IV.4. Aristotle argues that whoever denies the law must speak, and one who speaks says *something*, that is, asserts a definite meaning; without this there is no meaningful speech.
[^9]: Descartes, *Meditations on First Philosophy*, II. Latin original, AT VII 25: “*Ego sum, ego existo, quoties a me profertur, vel mente concipitur, necessario esse verum*”—“I am, I exist, is necessarily true each time it is expressed by me, or conceived in my mind.” English edition: trans. John Veitch (Chicago: Open Court, 1913).
[^10]: Augustine, *The City of God*, XI.26. Latin: *Si enim fallor, sum*. English edition: trans. Marcus Dods, in *Nicene and Post-Nicene Fathers*, First Series, vol. 2, ed. Philip Schaff (Buffalo: Christian Literature Publishing, 1887).
[^11]: Heidegger, M. *Being and Time*, §§1–7; especially §2 on the difference *Sein/Seiendes*. English edition: *Being and Time*, trans. John Macquarrie and Edward Robinson (New York: Harper & Row, 1962).
[^12]: Wittgenstein, L. *Tractatus Logico-Philosophicus*, § 6.44. German: *Nicht wie die Welt ist, ist das Mystische, sondern dass sie ist*. English edition: trans. C. K. Ogden (London: Kegan Paul, Trench, Trubner, 1922).
[^13]: Gödel, K. *Über formal unentscheidbare Sätze der Principia Mathematica und verwandter Systeme I*, 1931. English translation: “On Formally Undecidable Propositions of Principia Mathematica and Related Systems I,” in *From Frege to Gödel: A Source Book in Mathematical Logic, 1879–1931*, ed. Jean van Heijenoort (Cambridge, MA: Harvard University Press, 1967).
[^14]: Spencer-Brown, G. *Laws of Form*. London: Allen & Unwin, 1969.
[^15]: Saussure, F. de. *Cours de linguistique générale*, 1916. English edition: *Course in General Linguistics*, trans. Wade Baskin (New York: Philosophical Library, 1959).
[^16]: Heidegger, M. *Identität und Differenz*. Pfullingen: Neske, 1957. English edition: *Identity and Difference*, trans. Joan Stambaugh (New York: Harper & Row, 1969).
[^17]: Derrida, J. *Marges de la philosophie*. Paris: Minuit, 1972. English edition: *Margins of Philosophy*, trans. Alan Bass (Chicago: University of Chicago Press, 1982).
[^18]: Aristotle, *Metaphysics*, IV.3 1005b19–23. Greek original (ed. W. D. Ross, 1924): τὸ γὰρ αὐτὸ ἅμα ὑπάρχειν τε καὶ μὴ ὑπάρχειν ἀδύνατον τῷ αὐτῷ καὶ κατὰ τὸ αὐτό. The English quotation in the text: trans. Hugh Tredennick, Loeb Classical Library (Cambridge, MA: Harvard University Press, 1933); Tredennick’s “relation” is what this chapter calls “respect.”
[^19]: In the file `LawsFromDistinction.v` the theorem `L2_from_distinction` asserts that $\neg(\texttt{positive} D \wedge \texttt{negative} D)$ for every $D : \texttt{Distinction}$, and its proof is a direct application of `L2_exclusivity`—that is, a direct reference to the field `exclusive` of the record.
[^20]: Analogously to `L2`: in `LawsFromDistinction.v` the theorem `L3_from_distinction` asserts $\texttt{positive} D \vee \texttt{negative} D$ for every $D$ and is proved by a direct appeal to the field `exhaustive`.
[^21]: The lemma is located in the file `Distinction.v`, in the section marked as co-constitution.
[^22]: In the current version of the repository these equivalences are not stated as separate named lemmas: their formal content is fully secured by the fields `exclusive` and `exhaustive`, but the file does not yet contain standalone lemmas `negative_iff_not_positive` and `positive_iff_not_negative`. Adding them would make the formal support of co-definition explicit; this is a natural direction for refining the repository.
[^23]: A detailed analysis of the unifying theorem and of the form in which $L5$ enters it is given in § 3.7 of Chapter 3.
[^24]: *Cours de linguistique générale*, published in 1916 from notes of lectures given in 1906–1911, by Saussure’s students (Ch. Bally and A. Sechehaye). The cited thesis is from Part II, Chapter IV, “Linguistic Value” (section 4). In the original: “dans la langue il n'y a que des différences.” Translations of the phrase vary across editions; the text gives its sense rather than a literal rendering.
[^25]: *Wissenschaft der Logik*: first edition 1812–1816, second edition 1832.
[^26]: The *Book of Changes*, one of the oldest monuments of Chinese thought; it took shape as a corpus from the end of the second millennium BCE; in the form known to the European tradition, from the tenth to the third centuries BCE.
[^27]: *Mūlamadhyamakakārikā*—Nāgārjuna’s principal work, the central text of the Madhyamaka school of philosophy.
[^28]: The paradox was briefly mentioned in § 4.2.2 of Chapter 4 in connection with the principle $P1$; the full discussion is in § 4.8 of Chapter 4, after the introduction of the meta-system of the Absolute.
[^29]: The lemma `L2_exclusivity` is defined in the file `Distinction.v`.
[^30]: The lemma `L3_totality` is defined in the file `Distinction.v`.
[^31]: More precisely, through the line `Require Export Coq.Logic.Classical_Prop` in the file `ToS_Axioms.v`: `classic` is declared as an `Axiom` in the Rocq standard library and re-exported from there.
[^32]: The lemma `L4_self_grounding` is defined in the file `Distinction.v`.
[^33]: These are the modules `Coq.Logic.ClassicalDescription`, `Coq.Logic.ClassicalEpsilon`, and `Coq.Logic.IndefiniteDescription`, listed in a comment of the file `ToS_Axioms.v` as excluded from import.
[^34]: Horsocrates, *The E/R/R Framework: Structure, Resolution, and the Diagnosis of Paradoxes*, April 2026.
[^35]: The proof rests on the lemma `level_lt_irrefl` from the file `TheoryOfSystems_Core_ERR.v`.
[^36]: The application of $L5$ to the structure of reasoning itself—through the six domains of reasoning $D_1$–$D_6$ (Recognition, Clarification, Framework Selection, Comparison, Inference, Reflection)—is the subject of the branch [[Architecture of Reasoning|“Architecture of Reasoning”]]. In the present volume we merely point to this fact as one more manifestation of the general structural condition $L5$.
[^37]: The formal apparatus is in the files `ERRWellFormedness.v` (the criterion of well-formedness) and `ParadoxDiagnosis.v` (the unified analysis of five paradoxes). The main theorem `all_paradoxes_ill_formed` establishes that all the classical paradoxes are structurally ill-formed.
[^38]: The full classification of $46$ classical paradoxes into three classes (structural, defective, non-paradoxes) and a detailed method of domain analysis are in the author’s separate work on the diagnosis of paradoxes through the architecture of reasoning. In the present section we confine ourselves to structural paradoxes, since it is precisely they that are analyzed directly through E/R/R diagnosis.
[^39]: In `PrinciplesFromLaws.v` (“$P1$: Hierarchy”) there is also a separate theorem `P1_blocks_russell`, fixing that $P1$ blocks Russell’s construction.
[^40]: Formally: $L \Leftrightarrow \neg L$.
[^41]: The theorems `cantor_is_ill_formed` and `buraliforti_is_ill_formed` in the file `ParadoxDiagnosis.v` establish the ill-formed status of both constructions—through the map `paradox_system`, in which Cantor is assigned `russell_system` and Burali-Forti `grelling_system`.
[^42]: The full synthesis is in the theorem `paradox_diagnosis_synthesis`, which unites: (1) the ill-formed status of all the paradoxes; (2) the contrapositive `well_formed_paradox_free`; (3) the exact classification of violations for each paradox.
[^43]: This is fixed in `ERRWellFormedness.v` by the theorem `nat_well_formed`: the formal representation of the natural numbers as an `ERRSystem` passes the check `is_well_formed`.
[^44]: The theorem `chess_well_formed`.
[^45]: `level_lt_irrefl` and `P1_no_self_membership` (`TheoryOfSystems_Core_ERR.v`): $\forall l,\ \lnot(l \ll l)$, proved via `level_depth` (strictly decreasing under $\ll$). Constructively, without axioms.
[^46]: `russell_paradox_blocked` (`TheoryOfSystems_Core_ERR.v`): the Russell collection cannot be built at any level. See also `P4ProhibitsImpredicative.v`: the impredicative definition $R=\{x \mid x\notin x\}$ requires a completed totality of “all sets,” which P4 does not admit.
[^47]: `P4ProhibitsImpredicative.v`: $R$ requires a completed totality; P1${}+{}$P4 exclude it.
[^48]: `no_universal_level` (`TransfiniteInductionLevel.v`, this work): $\lnot \exists \text{Top},\ \forall L,\ L \ll \text{Top} \lor L = \text{Top}$. Proved via the successor $\mathrm{LS}$; constructively, 0 axioms. The same file gives well-founded induction on the hierarchy of levels.
[^49]: `cantor_paradox_blocked_v1` (`TheoryOfSystems_Core_ERR.v`).
