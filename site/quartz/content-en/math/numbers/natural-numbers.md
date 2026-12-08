---
title: "Natural Numbers"
description: "Numbers › Natural Numbers: One is primary, zero is a boundary; Divisibility as an act; Counting as the length of a list of distinctions; The hierarchical path: number as a level; The binary path: number as a count of binary choices; The structural path: number as a position; Induction: four justifications; Four paths, one series."
translationOf: "math/numbers/natural-numbers.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=a5c6f6c1b6" data-mc-css>

A topic of the branch [[math/numbers/index|Numbers]]: 8 subtopics. The text is assembled from sections of chapters 2.1, 2.2, 2.3, 2.4 and 2.5 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#one-is-primary-zero-is-a-boundary" data-router-ignore data-no-popover="true">One is primary, zero is a boundary</a><a href="#divisibility-as-an-act" data-router-ignore data-no-popover="true">Divisibility as an act</a><a href="#counting-as-the-length-of-a-list-of-distinctions" data-router-ignore data-no-popover="true">Counting as the length of a list of distinctions</a><a href="#the-hierarchical-path-number-as-a-level" data-router-ignore data-no-popover="true">The hierarchical path: number as a level</a><a href="#the-binary-path-number-as-a-count-of-binary-choices" data-router-ignore data-no-popover="true">The binary path: number as a count of binary choices</a><a href="#the-structural-path-number-as-a-position" data-router-ignore data-no-popover="true">The structural path: number as a position</a><a href="#induction-four-justifications" data-router-ignore data-no-popover="true">Induction: four justifications</a><a href="#four-paths-one-series" data-router-ignore data-no-popover="true">Four paths, one series</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## One is primary, zero is a boundary

### The Standard Position: Zero Is Primary

*From the volume — [chapter 2.1, this section](<math/Volume/02 Natural Numbers/01 Primacy of One.md#the-standard-position-zero-is-primary>).*

#### Three Forms of the Primacy of Zero

In standard mathematics, zero occupies the first place in the construction of the natural numbers. This position is carried out along at least three independent paths, and each of them deserves consideration, since it is relative to them that ToS makes its move.

**The axiomatic path: Peano.** In the Peano axioms, the natural number series is given by a base element and an operation. The base element is zero; the operation is the passage to the next, the *successor*. Every natural number is either zero or the successor of some natural number. In the formalization adopted in Rocq, this is written as an inductive type[^1]

```coq
Inductive nat := O | S : nat -> nat.
```

Here `O` is a constructor without arguments, and it is named first. One is not a separate constructor: it is `S O`, the successor of zero. Two is `S (S O)`, and so on. In this construction zero is the *initial point*, and every other number is obtained from it by finitely many applications of the successor. No number precedes zero; zero is not a successor, and therefore it is the *first thing* with which the natural number series begins.

**The set-theoretic path: von Neumann.** In the construction of the natural numbers through sets, which goes back to von Neumann, each natural number is identified with a definite set. Zero is the empty set $\varnothing$. One is the set containing the empty set: $\{\varnothing\}$. Two is $\{\varnothing, \{\varnothing\}\}$, the set whose elements are zero and one. In general form: the next number is the set of all the previous ones.

Here, too, zero is primary, and for the same reason for which the empty set is primary. The empty set is the simplest object of set-theoretic ontology: its construction requires *no* elements. Every nonempty set presupposes its elements as already available; the empty set presupposes nothing. It is therefore natural to begin the construction of the numbers with it, and the number assigned to it is zero.

**The categorical path: the initial object.** In the category-theoretic description, the natural number series arises as an object of a special kind: the carrier of a structure given by a map from a distinguished point and by the successor operation.[^2] The distinguished point, the image of the unique map from the terminal object, plays the role of zero. In this description, too, zero is that *from which* the structure is counted: it is the point to which the “empty input” is mapped, and everything else is defined relative to it.

#### What Unites the Three Paths

The three paths differ in technique but agree on one thing: zero is the *reference point*. It is named first (Peano), assigned to the simplest object (von Neumann), placed at the beginning of the structure (the categorical path). In all three cases the remaining numbers are defined *through* zero and *after* it.

Precision is needed here. The three paths agree *structurally* (everywhere the natural number series is given through a distinguished initial, zero, element and the operation of succession), but *ontologically* they differ. Only von Neumann’s construction is genuinely set-theoretic: there the initial element is the *empty set*. Peano arithmetic and the type `nat` in Rocq need not rest on the empty set: `nat` is an inductive type with the zero *constructor* `O`, and `O` here is a base point, not “nothing.” The categorical natural numbers object is given by an arrow $1 \to N$, where $1$ is the *terminal* object, which is likewise nonempty. It is therefore incorrect to say that all three paths are united by a single set-theoretic ontology of an “initial nothing.”

*The primacy of zero in standard mathematics is not an arbitrary convention. In the set-theoretic path it follows from the ontology of the empty set; in the type-theoretic and categorical paths, from the choice of a *base point* (the zero constructor, the terminal object) as the origin of the count. What is common to all three is the structural role of the initial element, not one and the same ontology of “nothing.”*

From this we can see where exactly ToS will part ways with the standard position. The divergence will lie in *ontology*, not in the technique of constructing the number series and not in arithmetic: in *what* is taken as the origin of the count and *why*. ToS takes as its beginning the *act of distinction*, neither emptiness nor an indifferent base point; and the act of distinction is presence, not emptiness. What follows from this for the beginning of the number series is the subject of the next section.

### The Position of the Theory of Systems: One Is Primary

*From the volume — [chapter 2.1, this section](<math/Volume/02 Natural Numbers/01 Primacy of One.md#the-position-of-the-theory-of-systems-one-is-primary>).*

#### The First Act of Distinction Is One

The initial object of ToS is the act of distinction, not the empty set. Chapter I.2 analyzed its arrangement: the act of distinction posits a positive side and a negative side, and these two sides are mutually exclusive and jointly exhaustive. The act does not exist without both sides, and the sides do not exist without the act.

Let us ask a question that has no meaning for set-theoretic ontology but has one for the ontology of ToS: *how many acts of distinction have been performed when the first has been performed*? The answer is direct: *one*. Not one side: there are two sides. Not one object: the object is not yet under consideration; the act is. *One act* has been performed, and this “one” is the first number that appears in the system.

It is essential that this “one” is not the result of counting. Counting is a process that is itself analyzed below, in § 1.6 and in Chapter II.2. Before any counting, before a list, a length, or a multiplicity appears, there is the *fact that the act has been performed*. This fact already has a number: one. One is the *cardinality of what has been performed*: the measure of the fact that the act has been carried out, taken before this measure is computed in any way.

In the repository this is fixed by the simplest possible definition. To each act of distinction, that is, to each object of type `Distinction`, a number is assigned, and this number is one:

```coq
Definition one_from_distinction (D : Distinction) : nat := 1.

Theorem one_is_first_from_existence :
  forall D : Distinction, one_from_distinction D = 1%nat.
Proof. reflexivity. Qed.
```

The definition is deliberately trivial, and its triviality is substantive. It does not *compute* the number of the act and does not *prove* the primacy of one in the strict sense; it *registers* the adopted interpretation: the decision to read each act of distinction as one unit. The theorem `one_is_first_from_existence` is proved by the single word `reflexivity`, that is, it machine-checks this computation: in the given formal interpretation every `Distinction` object, regardless of what exactly it distinguishes, receives the numerical imprint `1`. The ontological load itself, the statement “the act of distinction is one,” remains a substantive thesis of the chapter rather than a consequence of the code: the code registers the chosen reading and checks its consistency, while this reading is grounded by the ontology of the act of distinction (§ 1.2), not by a theorem. Here ToS makes explicit what remains unspoken in the standard construction: before counting objects, we must *have the act* by which they are distinguished, and ToS reads this act as one.

#### One as an Act, Not as a Set of One

The position of ToS is more radical than it seems at first reading, and it is worth separating it from a close but different statement.

Standard mathematics also has one and can also obtain it early. In von Neumann’s construction, one is $\{\varnothing\}$, the set containing the empty set. This is a *one-element set*. But it is obtained *after* zero and *through* zero: to form $\{\varnothing\}$, we must already have $\varnothing$. One is secondary here: it is “a set in which there is one element,” and this “one” is counted relative to emptiness.

ToS asserts something else. ToS says: one is *the act itself*, not a set containing one element. The difference can be expressed as follows. In the set-theoretic picture, “one” is a *property of what has been gathered*: we took the empty set, placed it in a new set, obtained a collection, and counted that it has one member. In the picture of ToS, “one” is *what has been performed itself*: there is an act, and the act *is* one; it does not “contain one,” it “is one.”

*The standard position: one is a set in which there is one element. The position of ToS: one is one act. In the first case “one” is counted in a gathered collection; in the second, “one” is the very measure of what has been performed, which needs no collection in order to be.*

This difference is not verbal. It follows from it that in ToS one is available *earlier* than any collection, any set, any counting, because it is the imprint of the very first act rather than the outcome of gathering. And it is precisely for this reason that it is primary: nothing in the system precedes the first act of distinction, and the first act of distinction *is* one. In terms of E/R/R, one here is a *role* (the first count, the imprint of the act), not an element-object (analysis in § 1.8.7).

#### Why One and Not Zero: The Structural Asymmetry

What has been said suffices to assert that in ToS one is primary. But a subtler question remains. The act of distinction posits *two* sides, the positive and the negative. Are they not symmetric? And if they are symmetric, why is the first number one (one side is marked) rather than, say, two (two sides), and why does zero turn out to be *behind* one rather than on a par with it?

The answer is that the two sides of the act of distinction are *not symmetric*. Their asymmetry is structural. The repository file `AsymmetricDistinction.v` fixes it formally; let us analyze it precisely.

**The negative is defined through the positive.** When a distinction is built from a proposition $P$, its positive side is $P$ itself, and its negative side is $\neg P$:

```coq
Theorem positive_is_given : forall P : Prop,
  positive (distinction_of P) = P.
Proof. reflexivity. Qed.

Theorem negative_depends_on_positive : forall P : Prop,
  negative (distinction_of P) = (~P).
Proof. reflexivity. Qed.
```

The positive side is *given*: it is $P$, and its definition is *direct*. The negative side is *defined through* the positive: it is $\neg P$, the result of a logical operation applied to $P$. To specify the negative, we must *already have* the positive to which negation is applied; the converse does not hold.

Precision is required here; otherwise the statement is easily distorted. The asymmetry is *not* temporal. The positive side does not arise “earlier in time” than the negative: both arise in one and the same act of distinction, simultaneously (Chapter I.2: the co-definition of the sides). The asymmetry is *definitional*: the positive is defined directly, the negative through the positive. And definitional dependence is stronger than dependence by co-definition. The positive and the negative equally *need* each other in order to be *determinate as sides* (without distinctness from something, $P$ is not the distinguished $P$); but the first is *given*, and the second is *derived by negation*.

**The marked side.** This definitional primacy is what ToS calls *markedness*. The positive side is the marked one: the one through which the other is defined. The negative is the unmarked one. And here is the formal bridge from markedness to number:

```coq
Definition mark   (D : Distinction) (h : positive D) : nat := 1.
Definition unmark (D : Distinction) (h : negative D) : nat := 0.

Theorem marked_greater_than_unmarked : forall D p n,
  (unmark D n < mark D p)%nat.
Proof. intros. unfold mark, unmark. lia. Qed.
```

One is assigned to the marked side, zero to the unmarked. This assignment is not arbitrary: one goes to the side that is *given*, zero to the side that is *derived through the given one*. And since the marked is definitionally primary, its number is primary too. *Therefore* the first recognizable magnitude is one, and zero stands behind it.

**A technical caveat on the status of `mark` and `unmark`.** This formal bridge must be read carefully. The functions `mark` and `unmark` take as their second argument a *proof*, an object of type `positive D` or `negative D`, rather than *a side as a role*. For one and the same distinction `D`, proofs of *both* sides at once are impossible: the field `exclusive` of the record `Distinction` rules out exactly `positive D /\ negative D`. Therefore the theorem `marked_greater_than_unmarked` in its literal form, `forall D p n, unmark D n < mark D p`, compares two numerical values under hypothetically given proofs, not two *really compatible* sides of one distinction. This is a *proof-level* construction: formally it is weaker than the role-level statement “the marked role corresponds to $1$, the unmarked to $0$.”

This last statement is formalized more precisely through a *role-side* than through proofs, for example as follows:

```coq
Inductive DistinctionSide := Marked | Unmarked.

Definition side_value (s : DistinctionSide) : nat :=
  match s with Marked => 1 | Unmarked => 0 end.

Theorem marked_role_gt_unmarked_role :
  side_value Unmarked < side_value Marked.
Proof. simpl. lia. Qed.
```

Here precisely two *roles*, `Marked` and `Unmarked`, are compared as values of one enumerated type, and the inequality $0 < 1$ expresses the priority of the marked role without appeal to proofs of the sides. `mark` / `unmark` meanwhile keep their meaning as a *proof-level interpretation* of the same priority: they show what number a side receives *when* it is presented by a proof. The substantive argument of the chapter (one marks the marked, given, side; zero marks the unmarked, derived, one) rests on the role-level distinction; `mark` / `unmark` are its proof-level shadow.[^3]

Here a second, deeper asymmetry is added to the definitional one. Chapter I.7 established positive ontology: everything that exists ontologically exists *positively*; non-being is not a special kind of being existing alongside being; what is not simply is not, and is no special object called “absence.” Positive ontology bears directly on the distribution of one and zero over the sides of the act. The positive side is *presence*: what the act has posited. The negative side is “not this”; it is fully real *as a side of the act* (Chapter I.2: the co-definition of the sides), but it is not an independent presence existing separately from the positive and on a par with it. One marks what *is*; zero marks what *is not*. And by positive ontology only presence can be primary: what is not cannot be posited first, because to be posited is to be presence. The asymmetry of the marked and the unmarked is thus not only definitional (the first is given, the second derived) but also ontological (the first is presence, the second marks its absence). Both asymmetries point in the same direction: one is primary.

From here, too, comes a warning that will be essential in § 1.3. If zero marks absence, and by positive ontology absence is not a special object, then zero cannot be introduced in ToS as an object-alongside-the-numbers formalizing some entity, “emptiness.” By what it is then introduced is analyzed in the section that follows the structural asymmetry; here it suffices to fix that positive ontology *rules out* a primary zero as an ontological figure, not as the least of the numbers.

**A distinction cannot be reversed.** One could object: is the marking of the positive side not the arbitrariness of an observer, who could just as well have marked the negative one? The file `AsymmetricDistinction.v` answers this formally. An operation `swap_distinction` is defined, which interchanges the sides, and it is proved that the interchange yields a *different* distinction, not the same one:

```coq
Theorem distinction_asymmetric : forall P : Prop,
  positive (distinction_of P)
    <> positive (swap_distinction (distinction_of P)).
Proof. (* ... uses classic ... *) Qed.
```

Interchanging the sides is a passage to the distinction $\neg P$ instead of $P$, to a *different* act. The sides are not interchangeable: the distinction $P$ and the distinction $\neg P$ are two different records, not one record read in two ways.[^4] The asymmetry is thus *inherent* in the act, not imposed on it from outside. It is precisely the positive side that is marked, because definitional primacy is a property of the arrangement of distinction, not the choice of whoever looks at the distinction.

#### “Before” and “After”: The First Numerical Imprint

The structural asymmetry has a direct consequence with which it is convenient to close the section, because it sets the through-line of the whole of Part II.

From the asymmetry of the sides, the act of distinction receives an *orientation*: a direction from the marked to the unmarked. The file `AsymmetricDistinction.v` introduces for the sides, taken in their orientation, the names `before` and `after`:

```coq
Definition before (D : Distinction) : Prop := positive D.
Definition after  (D : Distinction) : Prop := negative D.

Theorem before_after_exclusive : forall D : Distinction,
  ~ (before D /\ after D).
Theorem before_after_exhaustive : forall D : Distinction,
  before D \/ after D.
```

“Before” and “after” are the positive and the negative sides taken with their orientation; they are mutually exclusive ($L2$) and jointly exhaustive ($L3$), exactly as the sides of the act, which is what they are. One act of distinction generates “before” and “after,” and this generation is one: one act, one distinguished pair with its direction.

Here lies the seed of the whole construction of the natural number series toward which Part II is heading. *One* act of distinction gives “before” and “after.” *Repetition* of the act (one more distinction, now between “what was performed earlier” and “what is being performed now”) gives “before—after—after.” The formal imprint of such repetition is the natural number; Chapters II.2–II.5 are devoted to unfolding this imprint. One stands at the beginning as the *first act* from which repetition keeps count, not as the least of the numbers and not as a “set of one.”

The structural asymmetry analyzed above is not confined to the foundations of arithmetic. The header of the file `AsymmetricDistinction.v` notes that the same asymmetry, the definitional primacy of one side over the other, shows through beyond number systems as well: behind the directedness of time, behind the predominance of matter over antimatter. These connections belong to physics and are not analyzed here; it suffices to note that in ToS the *primacy of one over zero* is one of the manifestations of the general asymmetry of the act of distinction, the asymmetry that sets the given apart from what is derived through the given, rather than an isolated feature of arithmetic.

### What Zero Is

*From the volume — [chapter 2.1, this section](<math/Volume/02 Natural Numbers/01 Primacy of One.md#what-zero-is>).*

#### Statement of the Problem

The previous section established that the act of distinction is primary and that its number is one. Through positive ontology, it also closed zero’s path to primacy: zero marks absence, which by positive ontology is not a special object, and therefore zero cannot be posited first.

But it does not follow that there is no zero in ToS at all. In the type `nat` the constructor `O` is present; arithmetic uses it; the statement “zero distinctions have been performed” is meaningful and sometimes true. Zero is needed. The question of the present section is *by what it is introduced*, not “is there a zero”: what formal and ontological status it receives if being a primary object is closed to it.

The problem is subtler than it seems, and it is precisely positive ontology that creates the subtlety. The simplest answer, “zero is emptiness, absence as such,” is closed: it would return us to an ontology in which “absence” is an object alongside the objects that are present, and ToS holds no such ontology. Hence zero must be introduced so that it does *not* turn out to be a name for an object-emptiness. How exactly is analyzed below.

#### Zero as a Boundary, Not as an Object

Let us draw the distinction between two ways in which something can “be zero” on a simple observation.

When we say “there is no sixth finger on the hand,” we do not point to a special object, an “absent finger,” lying somewhere next to the five that are present. We report something about the *five that are present*: there are exactly five of them, and there is no sixth among them. “There is no sixth finger” is a statement about what is present, taken from its *boundary*: about where what is present ends. It does not introduce the sixth finger as an object of a special, negative kind.

So it is with zero. Zero is the *boundary* of the series of distinctions: the mark of where the count of distinctions *begins*, before the first performed act. It is not an object, “absence of distinction,” lying next to the distinctions that are present. It is related to the acts of distinction as “there is no sixth finger” is related to the five that are present: it speaks about them (that there might have been none of them) without adding an object to them.

This is the status consistent with positive ontology. Zero is introduced *neither* as an object-alongside-the-numbers *nor* as a name of emptiness. It is introduced as a *boundary mark*: a limiting value relative to which the series of performed distinctions is counted, but which is not itself a performed distinction. In the repository the file `PrimalityOfOne.v` fixes this as follows:

```coq
Definition zero_from_no_distinction : nat := 0.

Theorem zero_is_absence :
  zero_from_no_distinction = 0%nat.
```

Precision is needed here in reading the code. `zero_from_no_distinction` is the *numerical value* `0` assigned to the situation “no distinctions have been presented”; the theorem `zero_is_absence` checks that this value is indeed `0`. It is essential what this code does *not* assert: it does *not* say that in the whole universe there exists not a single `Distinction` object. Such a statement would simply be false: the type `Distinction` is inhabited (for example, `distinction_of True` exists, and the file `Distinction.v` fixes this by the lemmas `one_distinction_exists` and `two_distinctions_exist`). Zero in ToS means the absence of presented distinctions *in a given counting context* (in a given list, at a given stage), not the absence of distinctions *in general*. In other words: zero does not mean that not a single act of distinction has been performed in the world; it means that not a single one has been presented in the list *under consideration* or at the stage *under consideration*. The numerical value `0` is assigned precisely to this *local* boundary.

*Zero in ToS is neither an object called “absence” nor a statement about the emptiness of the universe of distinctions. Zero is the boundary mark of the series of performed distinctions in a given context: a numerical value assigned to the state of affairs “in this list, at this stage, not a single distinction has been presented.” Absence is not introduced as an entity; it is relative to the context of counting.*

It is worth noting that this treatment of zero is *not* temporal. “Before the first act” does not mean “earlier in time” here: there is as yet no temporal order in which the act would be “later”; that order is itself something distinguished (physics). The “before” in the expression “before the first act” is *logical*, not chronological: it indicates a position in the order of *justification*, not in the flow of time. Zero is the boundary of the series in the sense of the order of justification: that relative to which the series of distinctions is determined as a series.

#### Zero Is Not a Count of Distinctions

The boundary status of zero has a precise formal consequence, and it matters for the whole of Part II: *zero does not enter the count of distinctions*. (In the E/R/R analysis this is a role-boundary, not an object; § 1.8.7.) Let us analyze this carefully, because here the repository contains a subtlety that is easy to miss.

The file `Distinction.v` defines a predicate that assigns to a number the possibility of being realized by a list of distinctions:

```coq
Definition distinction_count (n : nat) : Prop :=
  exists Ds : list Distinction, length Ds = n.
```

This predicate is *technical*: it only asks whether there exists a list of distinctions of a given length. And for `n = 0` the answer is positive: the empty list has length zero:

```coq
Theorem zero_distinctions : distinction_count 0.
Proof. exists nil. reflexivity. Qed.
```

From the standpoint of `distinction_count`, zero is “realizable”: the empty list corresponds to it. But this is a statement *about the length of a list*, not about a count of *acts*. The empty list is a list in which *nothing has been performed*, not a list in which zero acts of distinction have been performed as something substantive. It has a length, zero; it contains no performed distinction.

To express a count of *acts*, a count in the ontological sense that Part II holds, a stricter predicate is needed. The file `PrimalityOfOne.v` introduces it:

```coq
Definition distinction_count_from_one (n : nat) : Prop :=
  exists Ds : list Distinction, length Ds = n /\ 1 <= n.
```

`distinction_count_from_one` adds to the technical length the condition $1 \le n$: the count of acts begins with one. And then the direct opposite of what was proved for `distinction_count` is proved about zero:

```coq
Theorem zero_not_a_count : ~ distinction_count_from_one 0.
Proof.
  intros [Ds [_ H]]. inversion H.
Qed.

Theorem first_count_is_one : distinction_count_from_one 1.
Proof.
  exists (cons (distinction_of True) nil).
  split. reflexivity. apply le_n.
Qed.
```

`zero_not_a_count` asserts: zero *is not* a count of distinctions. The proof is short (the condition $1 \le 0$ is false, and `inversion` closes this), but in substance it says something essential. The count of distinctions, taken as a count of *performed acts*, begins with one; zero does not fall into it. And `first_count
_is_one` shows where it begins: the first count is one, and a list of one distinction corresponds to it.

#### What Two Predicates Are For

A question may arise: why does the repository keep *two* counting predicates, `distinction_count` and `distinction_count_from_one`, if they differ only in the fate of zero? Is this not redundancy? The answer is no, and it clarifies the arrangement of the whole construction.

The two predicates answer two different questions, and both questions are legitimate.

`distinction_count` answers a *technical* question: what is the length of a given list of distinctions? Length is a characteristic of a list as a data structure, and the empty list is a full-fledged structure of length zero. This predicate is needed wherever lists as such are concerned: lengths, indices, concatenations. It does *not* carry the ontological load of a count of acts; it works on the “layer of syntax” in the sense that Chapter I.6 introduced for the layers of formal work.

`distinction_count_from_one` answers an *ontological* question: how many acts of distinction have been *performed*? And here zero drops out, by the meaning of the question rather than by a technical oversight. “Zero acts” is a *boundary statement* about the absence of performance, not a positive count of what has been performed. “Three acts” is a positive characteristic of what is present, three performances; “zero acts” is not a characteristic of the same kind: it indicates a boundary, the state of affairs “nothing has been performed.” Therefore ToS sets the technical length of the empty list apart from the ontological count of the acts that are present. The predicate `distinction_count_from_one` draws exactly the line that positive ontology requires: the count of what has been performed begins with presence, that is, with one.

*The separation of the two predicates is the formal imprint of the separation of two layers. On the layer of syntax, zero is the legitimate length of the empty list; here `distinction_count` works. On the layer of ontology, zero is not a count of performed acts; here `distinction_count_from_one` works, and it begins with one.*

It is essential that this separation is not a conflict. The two predicates do not contradict each other; they speak about different things. The statements `distinction_count 0` (true: the length of the empty list is zero) and $\neg$ `distinction_count_from_one` `0` (true: zero is not a count of performed acts) are compatible without any tension: the first is about the length of a structure, the second about the number of acts. A conflict would arise only from a confusion of layers, if the technical length of the empty list were read as the ontological statement “zero acts of distinction have been performed.” ToS does not admit this confusion, and the two predicates are the formal means of not admitting it.

The cardinal path to the natural number series, which Chapter II.2 will unfold, will go through `distinction_count_from_one`: through the count of performed acts, which begins with one. The technical `distinction_count` will remain where it is appropriate: in work with lists as data structures. The natural number as the *imprint of performed distinctions* is built on the ontological predicate, and therefore it is built *from one*.

What has been said is conveniently summarized in a table. Zero is not denied in ToS; only *primacy* is refused to it; and this is seen most clearly if we separate the three modes in which zero is spoken of at all:

| Mode | What zero is | Where this works |
|---|---|---|
| Syntax of `nat` | the constructor `O`, the base point of the type | the standard type `nat` |
| List | the length of the empty list | the predicate `distinction_count` $0$ |
| Ontology of ToS | the boundary of the series of performed acts, the absence of anything presented | does not enter `distinction_count_from_one` |

The first two modes are legitimate and are not disputed: `O` is a correct constructor, and the empty list is a correct structure of length zero. ToS parts ways with the standard position only in the third mode: at the level of ontology, zero is not a count of performed acts and is therefore not primary.

#### What Zero Inherits from One

It is worth closing the section with a clarification that ties zero back to one and forestalls a possible misunderstanding.

What has been said does not mean that zero in ToS is “worse” than the other numbers or less legitimate. Zero is fully legitimate: as a boundary mark it is necessary, and arithmetic cannot do without it. What has been said means something else: zero is *derived*. Its meaning is set *relative to* the series of performed distinctions: it is the boundary of *this* series. Without the series of distinctions that it bounds, zero would have no content: a boundary is a boundary of something.

Here a complete inversion relative to the standard picture described in § 1.1 becomes visible. There zero is primary and one is derived: one is `S O`, the successor of zero; it is defined *through* zero. In ToS the order of justification is the reverse: one is primary as the first act, and zero is derived as the boundary of the series that the acts form. Zero is defined *through* one (through the series whose beginning one is), not one through zero.

*In the standard picture, one is the successor of zero. In ToS, zero is the boundary of the series whose beginning is one. The order of justification is inverted: what is derived is what is defined through another, not what is smaller.*

This inversion of the order of justification (not of the order of magnitudes) is, in substance, the main thesis of the chapter. The next section (§ 1.4) analyzes how it coexists with the fact that in the type `nat` the constructor `O` does stand syntactically first; the section shows that the syntactic order and the order of justification are different things and that their divergence is not a contradiction.

### The Ontological Order versus the Syntactic: Compatibility with `nat`

*From the volume — [chapter 2.1, this section](<math/Volume/02 Natural Numbers/01 Primacy of One.md#the-ontological-order-versus-the-syntactic-compatibility-with-nat>).*

#### The Objection from the Arrangement of the Type `nat`

The previous sections carried out the inversion: one is primary, zero is derived. But this inversion runs into a visible obstacle, and the obstacle must be analyzed directly, without going around it.

ToS is formalized in Rocq, and the natural numbers in Rocq are the type `nat` of the standard library. Its definition is known (§ 1.1):

```coq
Inductive nat := O | S : nat -> nat.
```

Here `O`, a constructor without arguments, is named *first*. One is not a separate constructor: it is `S O`. Syntactically zero precedes one: to write one, we must apply `S` to `O`, that is, zero must already be at hand.

The objection is formulated as follows. *The chapter asserts the primacy of one. Yet it itself uses the type `nat`, in which zero is syntactically primary: it is the base constructor, and one is defined through it. Does the arrangement of `nat` not refute the central thesis of the chapter? And if ToS seriously holds the primacy of one, should it not redefine `nat`, making one the base constructor and deriving zero?*

The objection is substantial, and the answer to it is the subject of the present section. The answer consists of two parts. First: ToS does *not* redefine `nat`, and there are weighty reasons for this. Second: it does not redefine it *because* the syntactic order of constructors and the ontological order of justification are different things, and their divergence is exactly the distinction that the chapter draws, not a contradiction.

#### Why ToS Does Not Redefine `nat`

Technically, redefining `nat` is possible. Nothing prevents us from declaring an inductive type of our own, say, with a base constructor “one” and an operator generating both the numbers beyond it and the boundary zero. ToS does not do this, and the refusal is *grounded*, not dictated by convenience.

**Compatibility.** The type `nat` of the standard library carries the whole arithmetic of Rocq: addition, multiplication, order, divisibility, the theory of prime numbers, the induction principle, thousands of proved lemmas. A type of its own would cut ToS off from this body of results: every theorem would have to be proved anew. This is not merely laborious; it would mean that the number systems of ToS exist *apart from* mathematics rather than *within* it. The task of ToS is the opposite: to show that its ontology lies at the foundation of *ordinary* mathematics, not to build an alternative mathematics.

**The isomorphism is unavoidable anyway.** Suppose ToS defined its own type; let us provisionally call it “the type with a base one.” Whatever it was, it would turn out to be *isomorphic* to `nat`: being discrete, with an initial element and a successor operator, it cannot fail to be isomorphic to the standard natural number series; this will be shown in Chapter II.3 using the example of the type `Level`. Isomorphic types carry one and the same mathematics. Hence a redefinition of `nat` would give no *new* mathematical content: it would give the same `nat` under another name, at the price of losing compatibility. Paying such a price for a renaming is unreasonable.

**The inversion requires no new type.** And most importantly: the inversion that the chapter carries out has *no need* of a new type. It is an inversion of the *ontological interpretation*, not of *syntax*. And an interpretation is not written into a type; it is laid over the type. One and the same `nat` can be read ontologically in different ways, and this is exactly what ToS does: it takes the standard type and reads it *from one*. How such a reading is possible without contradicting the arrangement of the type is analyzed in the next subsection.

#### Two Orders

The resolution of the objection lies in distinguishing two orders that are easy to confuse, because both concern “what comes earlier and what later,” but they are earlier and later *in different senses*.

**The syntactic order of constructors.** In the inductive type `nat` the constructor `O` is named first, `S` second. This is the *syntactic* order: the order in which the constructors are listed in the definition of the type, and the order in which values of the type are *built*. To build `S O`, we must first have `O`. In this sense, the sense of building a term, zero precedes one.

**The ontological order of justification.** But there is another order as well, the order of *justification*: what receives its *meaning* through what. Chapter I.6, analyzing the layers of formal work, already drew this distinction for the general case; here it is applied to `nat`. In the order of justification, what is primary is what carries meaning independently, and what is derived is what receives meaning *through* another. And in this order, as § 1.2 and § 1.3 showed, one is primary: it is the imprint of the first act of distinction, carrying meaning by itself; zero, by contrast, is the boundary of the series of performed distinctions, receiving its meaning through this series.

*The syntactic order is the order of building terms: in it, `O` precedes `S O`. The ontological order is the order of the justification of meaning: in it, one precedes zero. These are two different orders on one and the same type, and they point in opposite directions.*

The opposition of directions is not a contradiction. There would be a contradiction if both orders were *one* order asserting different things about itself. But these are two different relations. “`O` is built before `S O`” and “one grounds zero” are compatible in the same way as “the foundation is laid before the roof” and “the roof is what the foundation is laid for”: the first concerns the order of construction, the second the order of purpose, and they legitimately diverge.

In the repository both orders are present explicitly, and their distinctness is fixed formally. The file `AsymmetricDistinction.v` defines the order of distinction, the order in which the marked side comes before the unmarked:

```coq
Definition distinction_order : nat * nat := (1, 0).

Theorem one_precedes_zero_in_distinction :
  fst distinction_order = 1 /\ snd distinction_order = 0.
Proof. split; reflexivity. Qed.
```

`distinction_order` is the pair $(1, 0)$: one in the first place, zero in the second. This is the ontological order, the order of justification, written down as an object. It coexists with the standard numerical order $0 < 1$, in which zero is less than one and in this sense “earlier.”

The file `PrimalityOfOne.v` fixes the same duality, but in another form, and this form must be stated precisely, so as not to ascribe to the code more than there is in it. In `PrimalityOfOne.v` we read:

```coq
Definition tos_first   := 1%nat.
Definition tos_absence := 0%nat.

Theorem tos_ordering : (tos_absence < tos_first)%nat.
Proof. unfold tos_absence, tos_first. lia. Qed.

Theorem orderings_dual :
  (tos_absence < tos_first)%nat /\ (0 < 1)%nat.
Proof. unfold tos_absence, tos_first. split; lia. Qed.
```

Let us read this carefully. `tos_first` is `1`, `tos_absence` is `0`; the theorem `tos_ordering` asserts the inequality `tos_absence` `<` `tos_first`, that is, since `tos_absence` is `0` and `tos_first` is `1`, in substance $0 < 1$. The theorem `orderings_dual` in this file, strictly speaking, does not fix two *opposite pairs*: after unfolding the definitions, both of its conjuncts reduce to one and the same inequality $0 < 1$. Therefore the *formal* record of the duality of the two orders as the pair $(1,0)$ against the pair $(0,1)$ is contained precisely in `AsymmetricDistinction.v`, in `distinction_order` and `one_precedes_zero_in_distinction`, while `PrimalityOfOne.v` registers the same idea in a weaker form: the numerical order $0 < 1$ is in place, and the ontological name of the beginning (`tos_first`) is assigned to one, not to zero.[^5]

In substance, the conclusion does not change because of this. *Two* orders are present in the system: the numerical order by magnitude, in which $0 < 1$, and the ontological order of justification, in which one is primary (the pair $(1,0)$ in `distinction_order`). ToS does not cancel the numerical order $0 < 1$: by magnitude zero is less than one, and arithmetic makes use of this. ToS only adds to it a *second* order, that of justification, in which one is primary, and insists that these two orders must not be confused.

#### A Semantic Shift, Not a Redefinition

Now the objection from § 1.4.1 receives a complete answer.

ToS uses the standard type `nat`. The constructor `O` in it is syntactically primary, and ToS does not change this. But ToS sets its own *ontological reading* of the type: `O` is interpreted as a boundary mark (§ 1.3), not as a primary entity; `S O`, as the imprint of the first performed act, primary in the order of justification; `S n`, as “after $n$ performed acts, one more has been performed.” The type is taken as standard; the *meaning* with which it is endowed is set by ToS.

This is precisely the *semantic shift*: a redefinition of the interpretation of the type, not of the type itself. The file `PrimalityOfOne.v` carries out this shift through definitions and theorems that fix the *reading* of the standard `nat`, not through a new inductive type: `tos_first`, marking one as the first recognizable magnitude; `tos_absence`, reading zero as a boundary; `tos_ordering`, setting the order of justification. The syntax of Rocq remains untouched; the semantic layer changes.

*ToS reinterprets `nat`; it does not redefine it. The type remains standard; the whole arithmetic of Rocq is preserved. What changes is the ontological reading: `O` is the boundary, `S O` is the first act, and the order of justification proceeds from one. The syntactic order and the order of justification are distinguished, and their divergence is the content of the inversion, not an obstacle to it.*

This move, work on a standard syntax with a nonstandard semantics, is neither a trick nor a particular contrivance of the present chapter. It will recur in Part II twice more. Chapter II.3 will take the type `Level`, syntactically identical to `nat`, and endow it with a *different* interpretation, a hierarchical one. Chapter II.5, summing up, will formulate the general principle: one and the same formal object admits several ontological readings, and ToS makes consistent use of this.[^6] The present section has given the first and simplest case of this device; and it has also disposed of the objection with which it began: the arrangement of `nat` does not refute the primacy of one, because it speaks of a different order.

### The Historical Tradition: One as a Principle

*From the volume — [chapter 2.1, this section](<math/Volume/02 Natural Numbers/01 Primacy of One.md#the-historical-tradition-one-as-a-principle>).*

#### What History Is Here For

The inversion carried out in § 1.2–1.4 may at first sight seem an innovation of ToS, a technical peculiarity of one formal system. The present section shows that this is not so. ToS arrives at the primacy of one independently, from its own metaphysics ($A = \exists$) and its own ontology of the act of distinction, without relying on any preceding tradition. But European thought about number arrived at the same primacy independently throughout its whole history, long before any formalization: at the intuition that one is the beginning, while zero is derived or absent altogether. The present section *compares* these independent approaches.

Let us stress from the very beginning, so that there is no misunderstanding about the genre of the section: ToS does *not inherit* other doctrines of number; it neither borrows nor continues other lines of thought. Its path is independent and is derived in § 1.2–1.4 from the arrangement of the act of distinction. The historical part here is a *comparison*, not a genealogy and not an appeal to predecessors: a juxtaposition of the independently built position of ToS with the positions at which earlier thought arrived by its own paths.

The historical part here is neither an ornament nor an argument from authority. It does a precise job. If the primacy of one were an accidental feature of ToS, it would be natural to expect earlier thought about number to be indifferent to it. But, as shown below, in different traditions of thought about number, remote from one another in time and context, the motif of the primacy of one or of unity regularly appears, whereas the primacy of zero is historically *late* and came to European mathematics with difficulty. This is not a proof of the position of ToS but a *converging parallel*: the repeated appearance of one motif in independent traditions raises the plausibility that the inversion of ToS answers to something in the subject matter itself, and not only in the chosen formalism.[^7]

#### The Pythagorean Monad

The earliest and most distinct assertion of the primacy of one is the Pythagorean one. For the Pythagoreans, one, the *Monad* (*monas*), was the *beginning* of number rather than one of the numbers: that from which the numbers are generated and without which they do not exist.[^8] The Monad is not the “first number” in the series; it is the *principle* of the series, its source.

For the present chapter two features of this doctrine are essential.

The first: the Pythagoreans had *no zero as a number at all*. And this is a consequence of their ontology, not a gap in their arithmetic. Number for them is *something*: a definite plurality, a counted multiplicity. “Nothing” cannot be a number, for the number would have nothing to count. The absence of zero among the Pythagoreans is a direct expression of the position that ToS formulates through positive ontology: what is present is counted, and absence is not a special object of counting.

The second: the Pythagorean Monad is *generative*. The numbers do not lie about as a ready-made set; they *proceed* from one. Two is the first departure from unity, and from there the series unfolds as generation. This generative role of one is close to what ToS will express in Chapters II.2–II.5: the natural number series is *built* by repeating the primary, not given; and the primary is one.

ToS does not share the Pythagorean metaphysics of number as a whole, the doctrine of numbers as substances of which the world is composed. But in the structural core (one as the beginning, zero as a non-number, the series as generation) the independently built position of ToS and the Pythagorean intuition coincide. ToS came to this core by its own path, the Pythagoreans by theirs; the result is the same for both.

#### The Neoplatonic One: Plotinus and Proclus

Neoplatonism carried the intuition of the primacy of unity to its limit. In Plotinus, the *One* (*to hen*) stands above Being itself: it is the source from which Being proceeds, and therefore it is *prior* to all determinacy, all multiplicity, every “is.”[^9] All that is, is *after* the One and *through* it.

This metaphysics does not admit a direct transfer into ToS, and it is important to say where the boundary runs. ToS does not place one “above being”: its first principle is $A = \exists$, and one in ToS is the number of the act of distinction, that is, something *within* the domain of what exists, not above it. The Plotinian One and the one of ToS are not the same thing.

But in one structural feature the comparison reveals an exact coincidence, and it is essential. Neoplatonism thinks of generation as a *descent from unity to multiplicity*: first the one, then, through a series of stages, manifoldness. Multiplicity is *derived* from unity, not the other way round. This is exactly the order of justification of ToS: one is primary, and the manifold (the number series) unfolds from it by repetition. Proclus, in his commentary on the first book of Euclid, applies this scheme directly to mathematics: he arranges mathematical objects along the stages of descent from indivisible unity to divisible multiplicity. In Proclus, one stands on the side of the indivisible beginning; the series, on the side of what is produced.

The Neoplatonic tradition thus adds to the Pythagorean intuition a *sharpening* of it rather than a new assertion: what is primary is the one *as the source* of the rest, not merely the one among the rest. The position of ToS coincides with this sharpening as well, but in a weakened, non-metaphysical form: for ToS, one is the source of the *number series*, not the source of being. ToS arrived at this formulation independently, deriving it from the arrangement of the act of distinction, not from the Neoplatonic scheme; the coincidence with the Neoplatonists is *stated* here, not used as a support.

#### Frege: Number as a Property of a Concept

What ToS shares with the Pythagoreans and the Neoplatonists is an intuition; with Frege, something more precise: a way of *defining* number under which one and zero receive their places by their nature, not by convention.

Frege defined number as a *property of a concept*[^10]: a number is a characteristic of a concept, not of things; it indicates to how many objects the concept applies. To the concept “moon of the Earth” belongs the number one; to the concept “planet of the solar system,” another number; and so on. Number is ascribed to a *concept*, through what falls under the concept.

For the present chapter what matters is how precisely one and zero arise under such a definition, and in what order.

In Frege, one corresponds to a concept under which *exactly one* object falls. The simplest case is the concept “object identical with $a$”: one object falls under it, $a$ itself, and the number of this concept is one. One is thus connected with the *presence of a definite object*: with the fact that something is, and is this.

In Frege, zero corresponds to a concept under which *nothing* falls. And (here is the point essential for ToS) Frege specifies such a concept quite definitely, not as “emptiness in general”: the concept “object not identical with itself,” that is, the concept $x \neq x$. No object falls under it, because every object is identical with itself ($L1$); and the number of this concept is zero.

Frege’s definition of zero agrees with ToS more precisely than it might seem. Zero arises here as the number of a *logically impossible* concept, a concept that directly contradicts the Law of Identity, not as a primary entity. Zero is *derived*: to obtain it, we must already have the law $L1$ at our disposal and build a concept that violates this law. One, by contrast, rests on the simple presence of an object. In Frege, as in ToS, one stands closer to presence and zero farther from it; and zero is defined through a logical construction rather than given directly.[^10]

#### Cantor: One as the Principle of Assembly

Georg Cantor is the creator of set theory, of that very set-theoretic ontology relative to which ToS declared its divergence in § 1.1.[^11] All the more telling is it that in Cantor, too, one retains a special status: the status of a *principle*, not of an ordinary element.

In Cantor’s understanding of a set, one is that through which the manifold is gathered into *one*. To count a set is to put its elements into one-to-one correspondence with units; cardinality is the result of such a correlation. One works here as the *measure of assembly*: a set receives a number insofar as its elements are matched with units and then gathered under *one* number.

ToS parts ways with Cantor on the main point, the question of *completed infinity*, of the set as a ready object; this divergence is analyzed further on in Part II and unfolded in Chapter II.5. But on the role of one there is no divergence. In Cantor, too, one is more than the least of the numbers: it is that by which counting *is carried on* and by which the manifold is reduced to one. Even in the set-theoretic frame, where zero is syntactically primary (as $\varnothing$), one keeps the function of a principle. This shows that the primacy of one *as a principle* does not contradict even the ontology with which ToS disputes on other points: the dispute concerns infinity and the set, not the role of one.

#### Spencer-Brown: The First Distinction

The last testimony is the closest to ToS, because it concerns *distinction*, from which ToS derives number, rather than number directly.

George Spencer-Brown in *Laws of Form*[^12] begins the construction of the whole of logic with a single injunction: *draw a distinction*. The first act, the drawing of a distinction, presupposes nothing before itself; it is the beginning from which everything else unfolds. The whole volume is built as the unfolding of the consequences of *one* primary gesture.

The resemblance to ToS is especially distinct here: a coincidence of the very setting of the problem, not an analogy. This does not mean that one derives from the other: Chapter I.2 already noted Spencer-Brown among the converging testimonies about the structure of the act of distinction, precisely as an independent testimony, not as a source. For the present chapter, what is essential is the numerical consequence of his initial gesture. The first distinction is *one*. Not zero distinctions (in Spencer-Brown nothing begins with zero: an “undrawn distinction” is the absence of a beginning, not a beginning), and not many at once, but one. For him, as in ToS, counting begins with the first performed gesture, not with emptiness, and this first gesture is one.

It would be wrong to compare ToS with *Laws of Form* as with a predecessor whose work ToS continues: ToS continues nobody’s line. The resemblance here is of another kind. Spencer-Brown came by his own path to the view that construction begins with one primary distinction; ToS came by its own path to the record `Distinction` and to one as the numerical imprint of the first act, which Chapters II.2–II.5 unfold into the full construction of the natural number series. The two edifices are independent; the fact that they converge at the starting point is the content of the comparison.

#### What This Convergence Yields

The six testimonies (the Pythagorean Monad, the Neoplatonic One, Proclus on mathematics, Frege on the number of a concept, Cantor on the unit of assembly, Spencer-Brown on the first distinction) belong to different epochs and to different philosophical frameworks, in many respects incompatible with one another. A Pythagorean and Frege would agree on almost nothing; Cantor and ToS part ways on the very concept of the infinite. All the weightier is that on which they *converge*: one is primary *as a principle* (as the beginning, the source, the measure, the first act), while zero, where it exists at all, is *late and derived*.

*The primacy of one, at which ToS arrives independently from the arrangement of the act of distinction, turns out to be a position with which a stable intuition of European thought about number coincides, from the Pythagoreans to Spencer-Brown, rather than an innovation. The primacy of zero is a historically late position, which became entrenched together with the set-theoretic foundation. The coincidence of the independently built position of ToS with a long-standing and repeatedly attested intuition is an indication that the inversion answers to something in the subject matter itself.*

Here an understandable misunderstanding must be forestalled. What has been said is not the argument “true because ancient.” The historical prevalence of an intuition proves nothing by itself: the argument for the primacy of one is given in § 1.2–1.4 and rests on the arrangement of the act of distinction, not on anyone’s authority. The comparison of testimonies does a different, more modest job: it shows that the inversion of ToS is *not arbitrary*, that the independently built position has coincided with what those who thought about number noticed repeatedly and separately, long before any formalization. The justification of the inversion is given by § 1.2–1.4; the comparison testifies that the justified position answers to a stable feature of the subject matter itself, not to a peculiarity of one formalism.

One more thing. The fact that the primacy of zero is historically late does not make it an error. The introduction of zero as a full-fledged number is one of the major achievements of mathematics, and ToS does not dispute it: zero exists in ToS, it is necessary, and it has been assigned a precise place (§ 1.3). What ToS disputes is the *primacy* of zero, not its *presence*; and it disputes it by pointing to the order of justification, not by referring to the antiquity of the opposite intuition. History only testifies that this order was always discernible.

### Counting as Presence, Not as Accumulation from Zero

*From the volume — [chapter 2.1, this section](<math/Volume/02 Natural Numbers/01 Primacy of One.md#counting-as-presence-not-as-accumulation-from-zero>).*

#### Two Pictures of Counting

Sections § 1.2–1.5 established the inversion: one is primary, zero is derived. Until now this concerned *numbers*, what stands at the beginning of the number series. The present section shows that the inversion also concerns *counting*, the very action by which numbers are applied. If what is primary changes, what counting is changes too.

Let us distinguish two pictures of counting: the one that implicitly accompanies the primacy of zero, and the one that follows from the primacy of one.

**Counting as accumulation from zero.** If zero is primary, it is natural to think of counting as a *movement from emptiness*. We start with zero, with “nothing has been counted,” and add one unit at a time: zero, then one, then two. Each step *adds* a unit to what has already been accumulated. Counting in this picture is *accumulation*: successive addition setting out from an empty beginning. The number at which counting has ended is the *outcome of accumulation*, the sum of the units added.

This picture is consistent with the set-theoretic construction (§ 1.1) and with the syntactic order of `nat` (§ 1.4): we start with `O`, apply `S`, accumulate. It is familiar; the school count “zero, one, two, three” entrenches precisely this picture.

**Counting as the recording of presence.** If one is primary, the picture is different. To count is to *record the number of distinctions already performed*, not to accumulate from emptiness. To count something is to establish how many acts of distinction *have already been carried out*: “this here,” “this here,” “this here.” Counting here does not add units to an accumulated total; it *registers what is present*, marks the measure of what is.

In this picture counting begins with the first “this here,” with one (§ 1.2), not with zero. Each next step *marks one more performed distinction* rather than “adding to the sum.” The number at which counting has ended is the *measure of what is present*, how many distinctions are at hand, not the outcome of accumulation.

#### What Changes in Intuition

The difference between the two pictures is worth making tangible on a simple example.

Suppose we need to count the fingers on a hand. In the picture of accumulation, the count looks like this: “we start with zero; here is a finger: one; here is another: two; …; five.” Zero here is the starting position through which counting *passes* before reaching the first finger. In the picture of presence, the count looks different: “here is a finger: one distinction; here is another: two distinctions; …; five distinctions.” Zero here is not a starting position and takes no part in the count at all: counting *begins* with the first “here is a finger,” and five is five performed distinctions “this finger here,” not the result of adding to emptiness five times.

Where is zero in the picture of presence? It appears in only one case: when *there is no occasion for counting*. “There are zero fingers on the hand” means “not a single *finger here* was found that counting could mark,” not “counting passed through zero and stopped.” Zero is the *absence of an occasion*: exactly the boundary of the series, as established in § 1.3, not a point through which counting passes on its way to the numbers.

*In the picture of accumulation, counting passes through zero on the way from emptiness to number. In the picture of presence, counting begins with the first distinction; zero is the absence of an occasion to count, not a point that counting passes through. To count is to record the measure of what is present, not to accumulate from emptiness.*

Let us stress that what is at issue is the *intuition* that accompanies the technique of calculation, not the technique itself. Technically both pictures give the same numbers: five fingers are five fingers whatever the way of counting them. What changes is the *understanding* of what the result means, not the result. In the picture of accumulation, “five” answers the question “how much has been added to zero?” In the picture of presence, “five” answers the question “how many distinctions are at hand?” The numerical value is one and the same; the meaning of the question differs.

#### Why the Picture of Presence Is More Precise for ToS

The picture of presence is more than another way of speaking about counting: it corresponds more precisely to the ontology of ToS, and it is worth saying in what exactly.

**Agreement with positive ontology.** The picture of accumulation implicitly gives zero a substantive role: zero is the *start*, the initial state through which counting passes. This endows “emptiness” with a positive function, the function of a beginning. But positive ontology (§ 1.2.3) rules out exactly this: absence is not a special object capable of being a beginning. The picture of presence is consistent with positive ontology: the beginning of counting is the first *presence*, the first performed distinction, not emptiness. What is present is counted; emptiness is only the name of the situation in which there is nothing to count, not that *from which* counting proceeds.

**Agreement with processuality.** Chapter I.7 established that the ontology of ToS is processual: what is primary is the act, not a ready object. Counting as the recording of presence is processual in the same sense: it is the marking of *performed acts* of distinction. Counting as accumulation tends toward a different, substantial picture: it presents number as an *accumulated magnitude*, as if units were things piled up in one place. The picture of presence is free of this: it speaks of the number of *what has been performed*, not of an accumulated substance.

**Agreement with the counting predicate.** Finally, the picture of presence is a direct reading of the predicate `distinction_count_from_one` (§ 1.3.3). This predicate says: the number $n$ *is* in the system insofar as there exists a list of $n$ performed distinctions. It registers the *presence* of performed acts and their number; it does not describe an accumulation from zero. “To count” in the sense of this predicate is exactly “to establish for which $n$ a list of $n$ distinctions is at hand.” The picture of presence is the verbal expression of what the predicate `distinction_count_from_one` expresses formally.

#### The Transition to the Cardinal Path

The present section completes the first half of the chapter, the half that established the primacy of one and the derived character of zero and analyzed the consequences of the inversion for the beginning of the number series and for counting. What has been obtained can be summed up in one proposition: *to count in ToS is to record the number of performed acts of distinction, and this counting begins with one*.

This proposition requires unfolding. To say “number is the measure of performed distinctions” is not enough: we must *build* the natural number series from this measure, showing how exactly performed distinctions give number, how the whole series arises from the possibility of repeating the act, and how this series is connected with the induction principle. Such a construction is the cardinal path to the natural numbers, and it makes up the content of the next chapter.

Chapter II.2 will take the intuition of the present section, counting as the recording of presence, and turn it into a construction. The list of performed distinctions, its length, the ontological counting predicate, the lemma on the realizability of every number, the origin of induction in the repeatability of the act: all of this will unfold the first of the four paths by which ToS arrives at the natural number series. The picture of presence, described here in substance, will receive its full formal apparatus there.

Before passing to this, the chapter still has to consider two more subjects without which the primacy of one is not fully understood. The first is the divisibility of one: can one be divided, and what does it mean that something is divided (§ 1.7). The second is the notation $0.999… = 1$, on which the inversion and the operational nature of divisibility are tested on a concrete and contested case: without an indication of the mode, this notation hides a change of type, from a process of approximations to its limit (§ 1.8). The chapter now turns to them.

**Formalization of the subtopic:** [[math/db/src/foundation/AsymmetricDistinction.v.md|AsymmetricDistinction.v]] · [[math/db/src/foundation/Binarity.v.md|Binarity.v]] · [[math/db/src/foundation/CountingPresence.v.md|CountingPresence.v]] · [[math/db/src/foundation/Distinction.v.md|Distinction.v]] · [[math/db/src/foundation/DistinctionCoDefinition.v.md|DistinctionCoDefinition.v]] · [[math/db/src/foundation/DistinctionSideRole.v.md|DistinctionSideRole.v]] · [[math/db/src/foundation/IndivisibleDistinction.v.md|IndivisibleDistinction.v]] · [[math/db/src/foundation/PrimalityOfOne.v.md|PrimalityOfOne.v]] · [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]]

## Divisibility as an act

*From the volume — [chapter 2.1, this section](<math/Volume/02 Natural Numbers/01 Primacy of One.md#divisibility-as-an-act>).*

### What a Chapter on One Needs the Question of Divisibility For

The first half of the chapter established the primacy of one and analyzed the consequences of the inversion for the beginning of the number series and for counting. Before passing to the construction of the series (Chapter II.2), one question about one itself remains to be considered: the question of its *divisibility*.

The question is not an idle one. If one is primary (the first act of distinction, the imprint of what has been performed), it is natural to ask: is it *divisible*? Can one be divided, and if so, does this not undermine its primacy: what kind of “first” is it if it splits into parts? And if it is indivisible, then in what sense, and does an “indivisible one” not bring back the substantial picture of the atom that ToS rejects?

The answer of ToS to this question is an *application of what has already been established*, not a new doctrine. Chapter I.7 established operational divisibility. The present section applies it to one. Therefore it neither introduces the position anew nor repeats its justification: it shows that the divisibility of one is a particular case of operational divisibility, and traces the consequences.

### Divisibility Is a Performed Distinction

We must begin with what divisibility *is* in ToS, because here ToS departs from familiar usage, and the departure is essential.

In the familiar picture, divisibility is a *property of an object*. An object is either divisible (it can be divided into parts) or indivisible (it cannot), and this property belongs to it *in itself*, without relation to anything. Asking “is the object divisible?” in this picture, we ask about its inner nature.

ToS answers differently. Divisibility is a *performed distinction*, not a property belonging to an object in itself. An object is divisible *insofar as* an act of distinction has been performed within it, decomposing it into sides. If such an act has been performed (if relative to $X$ a distinction has been drawn yielding, say, $X = \langle A, B\rangle$), then $X$ is divisible, and divisible *into* $A$ and $B$. If such an act has *not* been performed, then $X$ is not decomposed into anything: it is *atomic*.

The shift here is the same one that runs through the whole chapter: from substance to act. “Divisible” in ToS does not describe a hidden arrangement of the object awaiting discovery. “Divisible” means: *the act of decomposition has already been performed*. Divisibility is an *event*, a drawn distinction, not a predisposition. And like every distinction in ToS, it is performed *relative to* some level of consideration at which it is drawn (Chapter I.4, the hierarchy of levels $P1$).

This is exactly operational divisibility: atomicity is relative; indivisibility indicates the level at which the object is not decomposed, not an absolute property of the object. ToS does not *postulate* this view anew for one: it *recognizes* in the divisibility of one a case of operational divisibility.

### The Atom as a State, Not a Nature

Operational divisibility has a direct consequence for the concept of the atom, and it is worth spelling it out separately, because it changes the meaning of the word.

If divisibility is a performed distinction, then an *atom*, an object within which no distinction has been performed, is an atom *by state*, not *by nature*. The atomicity of an object is a characteristic of the current state of the system of distinctions, not of the object’s hidden arrangement: relative to this state, no decomposition has *yet* been carried out within the object. An atom is “not decomposed here and now,” not “indecomposable in principle.”

It follows that atomicity is *revisable*. An object atomic relative to the present state of distinctions ceases to be an atom as soon as a distinction is performed within it. What changes is the state of the system of distinctions, not the object: what was not decomposed turns out to be decomposed, and the former atom reveals sides.

**Example: the quark.** An illustrative case is the quark. In the present state of physical knowledge, the quark appears as atomic: no structure has been distinguished within it; there is no performed act that would decompose the quark into constituents. But ToS does not assert that the quark is indivisible *by nature*, without relation to any state of knowledge. ToS asserts only that relative to the *present* state of distinctions the quark is atomic. If a future distinction decomposes the quark into sides, the quark will cease to be an atom, and this will be neither an error of the earlier judgment nor a transformation of the quark itself. The earlier judgment was correct: *at its level of distinctions* the quark is atomic. The new judgment is correct too: at the *new* level it is a system. Atomicity was and remains a characteristic of a state, not of a nature.[^13]

### The Dispute between Atomism and Continuity

Operational divisibility allows a new look at an old dispute, the dispute between atomism and continuity: does what is consist, in the final analysis, of indivisible atoms, or does it admit division without limit? ToS does not *decide* this dispute in favor of one of the sides; it shows that the dispute is *imprecisely posed*.

Both classical positions, the atomist and the continuist, are *substantial*: each ascribes to divisibility the status of a property belonging to what is, in itself. The atomist asserts: what is, in itself, has the property of being decomposable only down to a limit. The continuist asserts: what is, in itself, has the property of being divisible without limit. They dispute *which* property belongs to what is, but they agree that divisibility *is* such an inherent property.

ToS parts ways with both on this common presupposition. Divisibility is a performed distinction (§ 1.7.2), not an inherent property. And if so, the question “is what is divisible in the final analysis?” loses the meaning that the dispute put into it. At each given level of consideration there is what has *already* been decomposed (the current systems) and what has *not yet* been decomposed (the current atoms). “In the final analysis,” that is, without relation to any level, divisibility is not defined at all, because divisibility is *by definition* relative to the level at which a distinction has or has not been drawn.

*The dispute between atomism and continuity presupposes that divisibility is a property of what is in itself, and its parties differ only on which property it is. ToS rejects the presupposition itself: divisibility is a performed distinction, relative to a level. The question “is what is divisible in the final analysis” receives no answer because it is posed outside the relativity without which divisibility is not defined, not because it is difficult.*

It is worth being precise about what is asserted here. ToS does not declare the dispute meaningless and does not deny its participants a subject matter. ToS redescribes the subject matter: what the atomist and the continuist took to be a description of *what is* is in fact a description of the *process of distinguishing* what is. The atomist rightly notes that at every level there is something undecomposed; the continuist rightly notes that everything undecomposed can be decomposed at a lower level. Both correct halves belong to the operational structure of distinction, not to what-is-in-itself, and, once referred to it, they cease to contradict each other.

### Levels of Consideration of One

Now we can return to the question with which the section began: is *one* divisible? But first the question must be made more precise; otherwise the answer will come out imprecise.

One in ToS is a *number*: the imprint of the first act, the measure of what has been performed (§ 1.2). A number, however, is not what is divided. By § 1.7.2, what is divided is that *within which* a distinction has been performed: some *system*. Therefore the strictly posed question is not “is one divisible” but this: *is the system that one fixes divisible*? One as a number is not divisible at any level; what is divisible or indivisible is *what one marks at a given level*. And the answer is operational: it depends on which system one fixes at the level under consideration.

The question “is one divisible in general, without relation to a level” can now be answered definitely, and the answer is *no*. The number “one” is not divisible at any level or without relation to any level: divisibility is a performed distinction *within a system* (§ 1.7.2), and a number is a mark, not a system. Within a mark there is nothing to decompose. This exhausts the answer to the question as literally posed. Another question, however, is meaningful, about what the number marks rather than about the number: which system one fixes at *each* of the levels where it occurs in ToS, and whether this system is divisible. There are five such levels; they are worth listing, since this is at the same time a map of how one will behave further on in the volume.

**The level of the act (the present chapter).** Here one is the number of the first act of distinction, and what it fixes is the *act* itself, taken as a whole. Within this act-as-a-whole no distinction has been performed: the act is taken as one thing performed. The system that one marks here (the act itself) is *not decomposed*: at this level it is atomic. It is indivisible because no decomposing act has been carried out here, not because such is its nature.

**The level of the list (Chapter II.2).** At the level of the cardinal path, one fixes a *list of one distinction*. This list as a system is likewise not decomposed: within its single element no distinction has been drawn. It is essential to separate two operations that are easily confused. To *decompose* a list of one element is to draw a distinction *within* it; there is no such distinction here, and in this sense the system is not divisible. To *lengthen* a list is to attach one more distinction to it, passing to a list of two; this is *not* a division of one, and not a division at all, but a passage to a *different* number, to two. Division seeks structure *within* what there is; lengthening places *one more* alongside. One is not divided by the fact that the list can be lengthened: lengthening the list is the path to two (Chapter II.2), not a decomposition of one.

**The level of the interval (Part III).** When the rational numbers appear in Part III, one will fix the *interval* $[0, 1]$. Here the system marked by one *is* divisible: relative to the interval, distinctions are drawn that decompose it into rational parts, a half, a third, and so on. What is divisible here is the *interval*, a system, not the number “one”: the number still only marks this system as a whole. This does not contradict atomicity at the level of the act: the act marked by one there and the interval marked by one here are different systems at different levels, and the fact that the first is not decomposed while the second is violates no law.

**The level of the process (Part IV).** In Part IV, one will fix a *process* of convergence, structured from within without limit. This system, the process, is divisible without limit: within it an ever finer structure of approximations is distinguished. And again what is divisible is the *process*, not the number: one marks the process as a whole, while it is the inner arrangement of the process that yields to decomposition.

**The level of an element of a structure (Parts III and beyond).** It is worth naming separately the level at which the symbol $1$ appears as an *element of an algebraic structure*: the neutral element of multiplication in a ring or a field. At this level expressions of the form $1/2$, $1/3$ are entirely legitimate: in the field $ℚ$ or $ℝ$, one takes part in the operation of division, and the expressions “half of one” and “a third of one” have a precise meaning. This does not contradict what has been said. What is divided here is $1$ *in the role* of an element of a structure, of a measure, of a boundary, not the *primary one-as-count*, the numerical imprint of one act. One act of distinction does not become two because a new distinction has later been drawn within the system it marks; but $1$ as an element of a field is divided, because a field is a structure with a given operation of division. The objection “how can one be indivisible if there is $1/2$” is answered precisely by this distinction: $1/2$ is the division of an *element of a field*, not the division of the one-as-count.

The five levels do not contradict one another, and it is now clear why there is no contradiction even in appearance. It would arise if *one and the same system* were declared both divisible and indivisible; that would violate $L2$. But the systems are *different*: the act, the list, the interval, the process, the element of a structure. At each level one fixes its own system; the number “one” as the counting imprint of the act is one and the same throughout, while the systems it marks are different, and each is divisible or not according to its own state of distinctions.

Let us summarize the five levels in a table; it is at the same time a map of how one will behave in the later parts of the volume:

| Level | What one marks | Is what is marked divisible |
|---|---|---|
| act (this chapter) | one act of distinction | no: the act is taken as one performed whole |
| list (Ch. II.2) | a list of one distinction | not divisible as a list, but can be lengthened |
| interval (Part III) | the interval $[0,1]$ | yes: the interval is divisible into rational parts |
| process (Part IV) | a convergent process of approximations | yes: the inner structure of the process is distinguishable by stages |
| element of a structure (Parts III and beyond) | $1$ as the neutral element of a ring / field | yes: $1/2$, $1/3$ are legitimate operations of division |

In all five rows the primary one-as-count, the numerical imprint of one act, remains indivisible; what is divided is *what is marked*, a system or a structure, according to its level. The table makes it plain that “one is indivisible” and “there is $1/2$” do not contradict each other: they belong to different rows. The consistency is secured by the same $P1$, the hierarchy of levels, on which operational divisibility stands: “divisible / indivisible” always refers to a *system at a concrete level*, not to the number and not to all levels at once. The transitions between levels are the subject of later parts of the volume; for the present chapter it is essential only that the levels are distinguished and that the number “one,” remaining *one*, fixes its own system at each level.

*What is divisible or indivisible is the system that one fixes at a given level, not the primary one-as-count. One as the counting imprint of one act is not divided. The system (the act, the list, the interval, the process, the element of a structure) is divisible or not according to its state of distinctions: the act and the list are not decomposed, the interval and the process are decomposable, and $1$ as an element of a field takes part in division. This is one counting number marking different systems at different levels, not five different ones and not a contradiction, in accordance with operational divisibility, by which atomicity is always relative to a level.*

This exhausts the question of the divisibility of one, and the primacy of one has held. The divisibility of the interval $[0,1]$, of a process of convergence, or of $1$ as an element of a field does not undermine the primacy of the one-as-count: primacy was asserted of one as the numerical imprint of the first act (§ 1.2), and it is precisely this one-as-count that is not divided. What is divisible are the systems and structures that one marks at other levels; but their divisibility is their property at their levels and does not touch the first act.

One last thing remains. Operational divisibility and the relativity of levels, analyzed here, give ToS an instrument for a case that is considered simple in a naive exposition but in fact hides an unspoken change of mode: the notation $0.999… = 1$. With it the chapter concludes.

## Counting as the length of a list of distinctions

### From One Act to Several

*From the volume — [chapter 2.2, this section](<math/Volume/02 Natural Numbers/02 Counting as Length of a List of Distinctions.md#from-one-act-to-several>).*

#### What “Several Acts” Means

One is one act of distinction (§ 1.2). To build the number series from it, we must understand what *several* acts means, and understand it precisely, because a nontrivial step is hidden here.

“Two acts of distinction”: what is this? It is tempting to answer: two acts are simply an act and another act, placed side by side. But such an answer is insufficient, and its insufficiency is instructive. For us to have *two* acts rather than one, the first act and the second must be *distinguished*; otherwise they would merge into one, and the count would not move from one. And to distinguish the first act from the second is to perform *one more* distinction: the distinction between “the act already performed” and “the act being performed now.”

From this we see that counting is not a passive piling up of ready acts. Counting is itself an activity of distinction. To pass from one act to two, a new distinction is performed: the distinction of the acts themselves from one another. “Several acts” are possible *because* the act of distinction can be performed repeatedly, and each repetition, being a new act, can itself be told apart from the previous ones.

#### The Repeatability of the Act

Let us name directly the property on which the whole cardinal path rests: the act of distinction is *repeatable*. Having performed the act, we can perform it again, and again. Nothing in the arrangement of the act limits the number of repetitions: the act of distinction is not “used up,” not “exhausted”; performing it does not close off the possibility of performing it once more.

Repeatability must be understood correctly; otherwise it gets distorted in one of two directions.

*Repeatability is not identical reproduction.* To repeat an act is not to obtain literally the very same act. The second act differs from the first already in that it is the *second*: it is performed relative to a state of affairs in which the first act *already* is. The repetition of the act of distinction itself creates a difference: a difference of order, the difference between “before” and “now.” If repetition yielded an identical act, no “two” would arise; it arises precisely because the repeated act occupies a *different* place in the order than the original one.

*Nor is repeatability the presence of a ready stock of acts.* To say “the act is repeatable” is not to say that all future repetitions already lie somewhere, an infinite stock of acts awaiting use. There is no ready stock. Repeatability is the *possibility of performing one more act*, not the *presence* of all acts at once. This distinction, between the possibility of continuation and the presence of something completed, is essential, and it will return in § 2.7 as the first working application of the principle $P4$. For now it suffices to note: “the act is repeatable” means “having performed $n$ acts, we can perform the $(n{+}1)$-th,” not “all acts have already been performed.”

#### The Recursion of Counting

Putting together what has been said, we obtain the structure that lies at the foundation of counting.

There is the first act of distinction: one. It is repeatable: a second act can be performed. But the second act, in order to be the *second*, requires a distinction from the first, and this distinction is itself an act. And this act is repeatable too: we can pass to a third, which again will require a distinction from those already performed. The structure is *recursive*: each step of counting rests on the previous ones and generates the ground for the next.

This recursion is to be traced to its formal structure. The recursion of counting carries three features at once: there are *several* acts (multiplicity); they are *ordered*, there is a first, a second, an $n$-th (order, $L5$); and all of them together are taken as *one* number (unity). The structure in which these three features are joined is not chosen from a set of possible ones: it is *forced* by what the recursion of counting already is. Having traced where the recursion leads, the chapter will discover this structure; it will turn out to be the list. The chapter now passes to it, not choosing it but tracing the derivation up to it.

### The Technical Predicate: `distinction_count`

*From the volume — [chapter 2.2, this section](<math/Volume/02 Natural Numbers/02 Counting as Length of a List of Distinctions.md#the-technical-predicate-distinction_count>).*

#### The List of Distinctions and Length as an Act of Tallying

The derivation has led to the list as the structure of the multiplicity of acts (§ 2.2). Let us give this a precise notation.

The act of distinction is recorded in ToS as `Distinction` (Chapter I.2). A list of acts of distinction is, accordingly, an object of type `list Distinction`: a list whose elements are distinctions. Such a list is the imprint of some number of performed acts: to a list of $n$ distinctions correspond $n$ performed distinctions, taken in their order.

The cardinal path leads to number through the *length* of such a list, and precision is needed here; otherwise a presupposition alien to ToS will slip into the construction. The length of a list is *not* a property inherent in the list as a ready object, something that “lies” in the list and only remains to be “read off.” At the primary level ToS knows nothing ready-made in which properties lie in advance (Chapter I.7, processuality; § 1.7.2: every characteristic is a performed distinction). The length of a list *is the result of an act*, the act of tallying: an act that goes through the list distinction by distinction and registers how many performed acts it has met in it. Length is not *inherent* in the list; it is *obtained* when the act of tallying has been performed.

This is a direct continuation of § 1.6: to count is to record the number of performed distinctions. The length of a list of distinctions is exactly this recorded number: how many performed acts the tally registers after going through the list. The concept of length thus brings nothing new into ToS: it is the application of counting-as-recording to the list. Formally the tally is written by the function `length`; but this function does not “read off a number inherent in the list”; it *produces* a number as the outcome of going through the list. It is through the length of a list of distinctions, through this outcome of the tally, that the first formal concept of the present chapter is introduced.

#### The Definition of `distinction_count`

ToS introduces a predicate connecting a natural number $n$ with the lists of distinctions whose tally gives $n$. Formally it is written as follows:[^14]

```coq
Definition distinction_count (n : nat) : Prop :=
  exists Ds : list Distinction, length Ds = n.
```

Let us read the definition. `distinction_count` is a *predicate* on the natural numbers: to each $n$ it assigns a proposition (`Prop`). The proposition is this: *there exists a list of distinctions whose length equals* $n$. The predicate `distinction_count` $n$ is true if such a list exists, and false otherwise.

It is essential what this definition is *not*. It is not a redefinition of the natural number: $n$ here is an already available natural number of type `nat`, and the predicate only *asserts something about it*. Nor is it the statement “the number $n$ equals the length of a list”: the predicate does not equate $n$ with a length; it *asks about the existence* of a list of the required length. `distinction_count` is precisely a predicate: a characteristic that a number either has or does not have.

#### Zero and the Empty List

Let us apply the definition to zero: an instructive case, and instructive precisely in how zero behaves in it.

Is `distinction_count` $0$ true? By the definition this means: does there exist a list of distinctions whose tally gives zero? Such a list exists: it is the empty list, the list without a single element. Formally this is witnessed:

```coq
Lemma zero_distinctions : distinction_count 0.
Proof. exists []. reflexivity. Qed.
```

The proof presents the empty list (`[]`). But here it is important to read correctly what exactly happens when it is tallied; otherwise zero will be misunderstood.

Tallying is the act of going through a list while registering the performed acts met (§ 2.3.1). And length is the outcome of a performed tally. Let us apply this to the empty list.

The query “what is the length of the empty list?” is a query about the outcome of a tally, and this query is *legitimate*: its object, the empty list, is a formed system (E/R/R, § 2.2.4), a full-fledged structure of type `list Distinction` to which tallying applies. A sufficient reason ($L4$) for the act of tallying *is* present here: the ground is that the object of the query is a list. The tally is legitimately performed, and in going through the empty list it meets not a single element. Therefore its outcome is $0$: not the positive length of a series of performed acts but the *boundary result* of a correctly performed tally, recording that no distinctions were met.

What, then, is zero? Zero here is not the number of what has been performed; it is the *value of a tally that ended without meeting an element*. The tally took place (there was a ground: the object is a list), went through the list to the end, and met not a single act, and its outcome was $0$. This is exactly the zero of Chapter II.1: a *boundary mark*, the result of a tally that makes manifest the absence of distinctions met (§ 1.3.2), neither an object nor a property nor a positive count of what has been performed. The empty list carries no “positive length”; it is the imprint of the fact that *nothing* has been performed, and zero is the outcome of the tally that registered this fact.

Here it is worth answering a question that arises by itself: why does a query for the length of the empty list give *zero* rather than an *error*? The difference between the two outcomes is not accidental, and it clarifies the nature of zero. A query ends in an error when it is *meaningless*: when it addresses a quality that the object lacks even in principle. To ask for the length of something that is not a list at all, an act or a number, is to ask a question that has no logical connection with its object; such a question has not merely “received no value”: it had no right to be asked, and the answer to it is an error. A query for the length of the empty list is *not of this kind*. The empty list *is* a list, a formed system for which tallying is defined. A query addressed to it is *meaningful* and *executable*: the tally is legitimately performed and runs to the end. Its outcome, $0$, is a full-fledged result, not a refusal: the tally went through the list and registered that no elements were met. That is why the empty list gives zero and not an error: the tally is defined and executed (hence not an error), but no distinctions were met (hence not a positive value but the boundary zero). An error would lie beyond the boundary of a meaningful query; zero stands *within* it, as the legitimate outcome of a tally that met not a single act.

Here it is useful to name directly the formal fact on which everything rests. The function `length` is *total*: to every list term, including `nil`, it assigns a term of type `nat`, and `length nil` reduces computationally to `0`; that is why `zero_distinctions` is provable. This is not a side circumstance that ontology has to “work around”; on the contrary, it is precisely the formal side of what has been said: the tally of the empty list is defined and its result is $0$. The ontological reading only *names* this $0$: as the boundary outcome of a tally that met no elements, not as a “measured positive length.” Syntax returns the term `0`; ontology reads this `0` as the boundary of the series of positive lengths, not as a positive count of what has been performed.

The three senses in which $0$ appears here are conveniently distinguished by a table:

| Level | What $0$ is |
|---|---|
| the type `nat` | the constructor `O`, the base point of the type |
| the function `length` | the result of tallying the empty list (`length nil` reduces to `0`) |
| the ontology of ToS | the boundary of positive counting: the outcome of a tally that met not a single performed act |

The first two levels are formal and indisputable; the third is an ontological reading that does not dispute the first two but only *names* the obtained $0$ a boundary, not a positive count.

From this we see that the fact that `distinction_count` $0$ is true does *not* mean that zero is the number of performed acts of distinction. Chapter II.1 (§ 1.3) established the opposite: zero is not a count of performed acts. There is no contradiction here, and seeing why matters for the whole chapter.

`distinction_count` $0$ is true, and legitimately true: the list `nil` exists, its tally is defined, and `length nil` is `0`. But *what* is witnessed by this is “there exists a list whose tally legitimately ended without meeting a single element, and the outcome of this tally is zero,” not “there exists a list whose tally gave the positive length zero.” To witness the *boundary outcome of a tally* is not the same as to *count what has been performed*. The empty list is a list in which *nothing has been performed*, not a list in which “zero acts have been performed” as some substantive event. It contains no performed distinction; there is only a tally that went through the list and met no elements, with the outcome zero. `distinction_count` honestly records this outcome, but what it records is precisely the boundary result of a tally, not a positive count of what has been performed.

#### The Technical Layer

What has been said puts `distinction_count` in a quite definite place: on what Chapter I.6 called the *technical layer* of formal work.

`distinction_count` answers a technical question: for which $n$ does there exist a list of distinctions whose tally gives $n$? This is a question about lists and the outcomes of tallying them, about which outcomes of tallying are attainable at all. The question is legitimate and necessary: there is no doing without the tallying of lists. But it is *not* a question about the count of performed acts of distinction. `distinction_count` does not carry the ontological load of a count of what has been performed: it registers the outcome of a tally, including the outcome “nothing was met,” abstracting from the fact that a list of distinctions is the imprint of *performed* acts.

This is exactly why `distinction_count` alone, by itself, does not constitute the cardinal path. The cardinal path leads to the natural number series as the imprint of *performed distinctions*, and the count of what has been performed, as Chapter II.1 established, begins with one, and zero does not enter it. `distinction_count`, for which being true at zero is only the boundary outcome of tallying the empty list, does not fit this role: it answers a different question, about tallying in general, not about the count of performed acts.

*`distinction_count` is a technical predicate: it reports for which $n$ there exists a list of distinctions whose tally gives $n$. For zero it is true, but true because tallying the empty list legitimately gives the result $0$, not because zero is the number of performed acts. This is a registration of the form of data, not a count of what has been performed. The cardinal path requires a different predicate: one that counts performed acts and therefore begins with one.*

ToS introduces such a predicate; the chapter passes to it, and through it to the cardinal path proper, in the next section.

### The Ontological Predicate: `distinction_count_from_one`

*From the volume — [chapter 2.2, this section](<math/Volume/02 Natural Numbers/02 Counting as Length of a List of Distinctions.md#the-ontological-predicate-distinction_count_from_one>).*

#### What the Technical Predicate Lacks

The technical predicate `distinction_count` (§ 2.3) reports for which numbers there exists a list of distinctions of the required length. For the cardinal path this is not enough, and the shortfall lies in exactly one thing: the technical predicate counts the *length of a list*, whereas the cardinal path must count *performed acts of distinction*.

The difference is not verbal. Tallying the empty list legitimately gives the result $0$ (§ 2.3.3): the tally is defined, went through the list, and met not a single element. There are no performed acts in the empty list: the empty list is the imprint of the fact that *nothing* has been performed. The technical predicate `distinction_count` credits zero as the boundary outcome of tallying the empty list; the cardinal path, counting *performed acts*, finds not a single performed act in the empty list and therefore begins with one, with the first performed distinction. Chapter II.1 (§ 1.3) established this as an ontological proposition; now it must receive a formal predicate that answers to it.

#### The Definition of `distinction_count_from_one`

ToS introduces such a predicate, the predicate of the count of performed acts. Formally it is written as follows:[^15]

```coq
Definition distinction_count_from_one (n : nat) : Prop :=
  exists Ds : list Distinction, length Ds = n /\ 1 <= n.
```

The predicate `distinction_count_from_one` differs from the technical `distinction_count` by one added condition, $1 \le n$. Let us read it: a number $n$ satisfies the predicate if there exists a list of distinctions of length $n$ *and moreover* $n$ is not less than one. The first condition is the same as in the technical predicate: the existence of a list of the required length. The second, $1 \le n$, is precisely the formal record of the fact that the count of what has been performed begins with one.

Precision is needed here about what this predicate *formally* is. As written, `distinction_count_from_one` differs from the technical predicate *only* by the conjunct $1 \le n$, nothing more. It does *not* check that the elements of the list are precisely “performed acts”; it keeps no history of their performance; it does not distinguish stages; it does not require the acts to be pairwise distinct. Formally it is a *positivity filter*: a predicate that cuts off the zero boundary and lets through every $n \ge 1$ for which a list of the required length exists. Therefore its ontological meaning, the count of *performed acts of distinction*, is not contained in the formal record alone; it is set by the *interpretation* of the chapter, which reads a list of distinctions as the imprint of performed acts. The formal record and the ontological reading work together here: the record separates the positive count from the zero boundary, and the interpretation endows this positive count with the meaning of a count of what has been performed.

The added condition is small in appearance and essential in meaning. It draws the boundary established in Chapter II.1: zero is the boundary of the series, not a count of performed acts (§ 1.3). The technical predicate did not draw this boundary and credited zero; `distinction_count_from_one` draws it. This is what allows it to be read *ontologically*: as a predicate answering the question “how many acts of distinction have been performed,” not the question about the lengths of lists in general. Let us stress once more: this ontological reading itself is the work of interpretation, while the formal contribution of the predicate consists in the condition $1 \le n$, which separates the positive count from the zero boundary.

#### Zero Drops Out, One Enters

Let us see what the predicate `distinction_count_from_one` says about two boundary cases, zero and one. About each, exactly what the ontology of Chapter II.1 requires is established; the formal record of these statements is given below.

**Zero is not a count.**

```coq
Theorem zero_not_a_count :
  ~ distinction_count_from_one 0.
Proof.
  intro H. destruct H as [_ [_ Hge]]. lia.
Qed.
```

The theorem `zero_not_a_count` asserts: the predicate `distinction_count_from_one` does *not* hold for zero. The proof is short: if zero satisfied the predicate, $1 \le 0$ would be among the conditions, and this is false, so the tactic `lia` closes the case. In substance the theorem says: zero is not a count of performed acts of distinction. Not “a list of length zero does not exist” (it does exist, § 2.3.3), but precisely this: zero is not the number of *what has been performed*, because in zero there is nothing performed.

**One is the first count.**

```coq
Theorem first_count_is_one :
  distinction_count_from_one 1.
Proof.
  exists [distinction_of True].
  split; [reflexivity | lia].
Qed.
```

The theorem `first_count_is_one` asserts: the predicate holds for one. The proof presents a list of one distinction, `[distinction_of True]`, a list with a single element, and checks two conditions: its length equals one (`reflexivity`), and $1 \le 1$ (`lia`). Both hold. One is the first count of performed acts: a list of one performed distinction corresponds to it.

Together the two results outline the beginning of the cardinal path exactly as Chapter II.1 described it: zero drops out of the count of what has been performed, and one is the first number of this count. What in § 1.3 was an ontological proposition has here become a proved pair of theorems.

The difference between the two predicates is conveniently summarized in a table:

| Predicate | Formal record | What it counts | Zero |
|---|---|---|---|
| `distinction_count` | `exists Ds,` `length Ds = n` | the technical length of a list | admits |
| `distinction_count_from_one` | `exists Ds,` `length Ds = n` `/\ 1 <= n` | the positive count of acts (under the ontological reading) | excludes |

The table makes the nature of the difference explicit: formally it reduces to a single conjunct, $1 \le n$, and in substance to the boundary between the tallying of lists in general and the count of what has been performed, which begins with one.

#### What “the Number Is in the System” Means

The predicate `distinction_count_from_one` makes it possible to say precisely what the presence of a natural number means in ToS.

The number $n$ *is in the system* of ToS insofar as there exists a list of $n$ performed distinctions and $n \ge 1$. Not “the number $n$ is given as an element of a ready set” and not “the number $n$ is postulated by an axiom,” but: the number $n$ is, insofar as it is *realizable* as the imprint of $n$ performed acts of distinction.

This is an ontological move, and it is worth naming it directly. The being of a number in ToS is being *through realization*. A number does not lie ready-made; a number is insofar as a list of distinctions realizing it can be presented. The existence of a number is made dependent on the possibility of its realization by acts of distinction, exactly as the existence of everything in ToS is made dependent on the act ($A = \exists$, Chapter I.1).

From this we see in what sense the cardinal path is a *path to* the natural number series and not its postulation. The path does not declare $\mathbb{N}$ ready-made; it shows how each natural number *receives being* in ToS: through realization by a list of performed distinctions. It remains to show that this path can be traveled for *every* natural number, that there is no number that would fail to be realized. This is the content of the next section.

*`distinction_count_from_one` is the predicate of the cardinal path: formally it is a positivity filter (the existence of a list of length $n$ with $n \ge 1$), and under the ontological reading of the chapter it is the count of performed distinctions. A number $n$ satisfies it if there exists a list of $n$ distinctions and $n \ge 1$. Zero does not satisfy it (`zero_not_a_count`); one does (`first_count_is_one`). To be a number in ToS is to be realizable as the imprint of performed acts of distinction.*

### The Realizability of Every Number

*From the volume — [chapter 2.2, this section](<math/Volume/02 Natural Numbers/02 Counting as Length of a List of Distinctions.md#the-realizability-of-every-number>).*

#### What Remains to Be Shown

The previous section established what the presence of a number in ToS means: the number $n$ is in the system insofar as it is realizable as the imprint of $n$ performed acts of distinction, as a list of $n$ distinctions for which $n \ge 1$ (§ 2.4.4). This is a definition of presence. But a definition by itself does not yet guarantee that the *whole* natural number series is present.

Indeed, the predicate `distinction_count_from_one` might turn out to hold only for *some* numbers. What was proved in § 2.4 so far covers one (`first_count_is_one`). And the rest? Is two realizable, that is, does there exist a list of exactly two distinctions? And the number one hundred? And a number written with a thousand digits? The cardinal path will be a path to the *natural number series* only when it has been shown that *no* natural number drops out: for every $n \ge 1$ a list of $n$ distinctions is realizable.

This is what is to be shown. The statement toward which the section is heading is this: for any $n \ge 1$ the predicate of counting from one holds. ToS establishes it as a theorem; formally it is written as follows:

```coq
Theorem positive_nat_is_distinction_count : forall n,
  (1 <= n)%nat -> distinction_count_from_one n.
```

Let us read it: whatever the natural number $n$, if $n \ge 1$, then $n$ satisfies the predicate of counting from one: a list of $n$ distinctions is realizable. The section analyzes *how* this is established and what follows from it.

#### The Increment Step: One More Distinction

The realizability of every number rests on one simple step, the step of *increment*. It is the formal imprint of the repeatability of the act (§ 2.1.2): having performed some number of acts, we can perform one more.

ToS writes the attachment of a new distinction to a list as follows:

```coq
Definition add_distinction (Ds : list Distinction) (D : Distinction) :=
  D :: Ds.

Theorem add_distinction_increments : forall Ds D,
  length (add_distinction Ds D) = S (length Ds).
```

The first of the records given, `add_distinction`, places the new distinction $D$ at the *beginning* of the list $Ds$; technically this is `D :: Ds`, attachment at the head. This calls for a caveat about order. In the prose of the chapter the acts are performed “first, second, third” in the chronological sense; but `D :: Ds` puts the new act at the head of the list, not at its end. Therefore the list of distinctions is more conveniently read here as a *stack*: the head holds the *last* performed act, the tail the earlier ones. This does not affect the length, and the cardinal path needs precisely the length, but it matters for the interpretation of order: under this reading, “the first element of the list” is the act latest in time. If a chronological left-to-right reading is needed somewhere, it is given by the alternative operation of attachment at the end of the list (`snoc`); the cardinal path of the present chapter does not need it, since it rests on length, not on the direction of order.

The theorem `add_distinction_increments` checks something obvious and essential: tallying the incremented list gives one more than tallying the original. To attach a distinction is to increase the count by one. This is precisely the formal record of the fact that to perform one more act of distinction is to make the count larger by one.

**What distinguishes the repetitions of the act.** Here it is worth removing one possible puzzlement. In the formal proofs, lists of distinctions are built from *one and the same* canonical element: `first_count_is_one` presents `[distinction_of True]`, and `succ_is_new_distinction` attaches `distinction_of True` to an already available list. A list of three distinctions is thus `[distinction_of True; distinction_of True; distinction_of True]`: three *occurrences* of one value. Hence the novelty of an act is encoded here *not* by a difference of content: two elements of a list can be one and the same canonical distinction. Their difference as acts is given by *position*, the occurrence in the list: the first occurrence and the second occurrence are different repetitions of the act, even when their inner content coincides. This agrees with Chapter II.1 (§ 1.3, where the novelty of an act was given by repetition, not by a difference of value) and rests directly on the Law of Order $L5$: it is order and position, not the content of an element, that make a list of three repetitions a list *of three* rather than of one. Counting counts occurrences, and therefore it is the repeatability of one act, not a variety of contents, on which the cardinal path rests.

Hence the key step of the cardinal path: if the number $n$ is realizable, then the number $n + 1$ is realizable too. ToS establishes this as follows:

```coq
Theorem succ_is_new_distinction : forall n,
  distinction_count_from_one n ->
  distinction_count_from_one (S n).
```

`succ_is_new_distinction` says: the realizability of $n$ implies the realizability of $n + 1$. The proof is direct: take a list realizing $n$ and attach one more distinction to it; the incremented list realizes $n + 1$. In substance the theorem says what Chapter II.1 would call the passage to the next number: *the next number is the present one plus one more performed act*. The operation of succession is the performance of a new distinction, not an ascription from outside.

#### From One to Every Number

Now both parts are at hand. One is realizable: this is `first_count_is_one` (§ 2.4.3); a list of one distinction has been presented. And every passage from $n$ to $n + 1$ preserves realizability: this is `succ_is_new_distinction` (§ 2.5.2). Joining these two gives the realizability of every number.

ToS establishes the joining by the theorem `positive_nat_is_distinction`
_`count`; its proof is arranged as follows. An arbitrary $n \ge 1$ is taken. If $n$ is one, realizability is given directly (`first_count_is_one`). If $n$ is greater than one, it is $n' + 1$ for some $n' \ge 1$; by the assumption $n'$ is realizable, and then by `succ_is_new_distinction` $n$ is realizable too. Thus realizability, having one as its beginning, *reaches* every $n \ge 1$.

*Every natural number is realizable: for every $n \ge 1$ there exists a list of $n$ performed distinctions. This rests on two propositions (one is realizable, and the passage from $n$ to $n + 1$ preserves realizability), whose joining carries realizability from one to any number.*

A caveat about the status of what has been proved is necessary here. The formal theorem `positive_nat_is_distinction_count` works *within* the already available type `nat`: it takes an arbitrary `n : nat` and shows that for $n \ge 1$ there exists a list of distinctions of length $n$. Therefore the theorem does *not* create the type of natural numbers anew and does not build `nat` from `Distinction`; it shows that every positive value of the *already given* type `nat` is *realizable* as the length of a list of distinctions. The result is a realization result, not a type-forming one: ToS does not claim to derive the type `nat` itself; it claims that the cardinal path can be traveled for every positive `nat`. This answers a possible objection, “you use `nat` to build `nat`”: `nat` as a type is taken ready-made from Rocq; the contribution of ToS is the ontological reading of its positive values as imprints of performed distinctions, not the construction of this type.

That the proof is arranged in just this way, a beginning plus a preserved passage, is no accident: this is the form of *induction*. Where induction comes from in ToS, and why here it grows out of the repeatability of the act rather than being brought in from outside, is analyzed in the next section. Here let us note only that the proved realizability of every number already rests on the inductive form, and thereby leads to the question about it.

#### Every Number, but Not “All Numbers at Once”

The realizability of every number must be read precisely; otherwise more is read into it than there is. The theorem says: *for every* $n \ge 1$ a list of $n$ distinctions is realizable. It does *not* say that all these lists are realized *at once*, that somewhere there is a ready collection containing lists of all lengths together.

The difference here is essential, and it is directly connected with how ToS understands infinity. “Every number is realizable” means: whatever number we take, *for it* a list is realizable; the act of building it can be performed. This is a statement about *each individual* number, taken separately. “All numbers are realized at once” would mean something else: that all the lists have already been built and gathered into one completed object. ToS asserts the first; the second it does not assert, and not by accident.

*“Every number is realizable” is a statement about each individual number, taken separately: for it a list of distinctions can be built. It is not a statement that all the lists have been built and gathered into a ready collection. The cardinal path gives the first and does not give the second.*

Why ToS does not take the second step, does not gather all numbers into a ready completed collection, and why this refusal is a direct consequence of the principle $P4$ rather than a shortcoming, is analyzed in § 2.7. But first we must consider the inductive form on which the proof of the present section relied, and show that in ToS it is not an axiom but grows out of the arrangement of counting. This is the subject of § 2.6.

### The Multiplicity of One

*From the volume — [chapter 2.2, this section](<math/Volume/02 Natural Numbers/02 Counting as Length of a List of Distinctions.md#the-multiplicity-of-one>).*

#### The Dual Nature of Number in the Cardinal Path

The cardinal path has been built (§ 2.1–2.7). Before closing the chapter, it is worth looking closely at one feature of what has been built, a feature that remained implicit in the course of the work and can now be named.

The number $n$ in the cardinal path is a list of $n$ performed distinctions (§ 2.4). Two seemingly opposite indications are joined in this definition. On the one hand, the number $n$ is a *multiplicity*: $n$ distinctions, $n$ performed acts, $n$ elements of a list, the many. On the other hand, the number $n$ is a *unity*: *one* number, one imprint, one system-list taken as a whole. The number of the cardinal path is dual: it is the many gathered into one.

This duality is neither a contradiction nor a stretch. It follows directly from how the path has been built. Multiplicity, because a number is a list of *several* distinctions (§ 2.2). Unity, because all these distinctions are repetitions of *one* act (§ 2.1.2) and are gathered into *one* list as one E/R/R system (§ 2.2.4). The many of a number is the many of repetitions; the unity of a number is the unity of the repeated act and the unity of the gathering list. Number is the *multiplicity of one*: one taken so many times, and these times gathered back into one.

#### E/R/R Analysis: Number-as-List as a System

The chapter has already carried out the E/R/R analysis of this path, in § 2.2.4, for the list as a system: *Rules*—the rule of succession ($L5$); *Roles*—ordered positions; *Elements*—distinctions. Let us now gather it into a table, adding the proved counting predicates (§ 2.3–2.4) and potential infinity (§ 2.7), and check well-formedness. A caveat on status: the “system” here is a substantive interpretation over the standard list; the formal predicates `distinction_count` and `distinction_count_from_one` are proved (`Distinction.v`, `PrimalityOfOne.v`), but the ontological reading is carried by the prose.

| Component | What it determines | E/R/R |
|---|---|---|
| the rule of succession ($L5$); the recursion of counting | the constitution of the list | Rule |
| length = act of tallying; `distinction_count` ($+$ filter $1\le n$) | counting and positivity | Rule |
| $P4$: the series is potentially infinite | potentiality | Rule |
| length = number; positions “first,” “$n$-th” | role-quantity | Role |
| distinctions (repetitions of one act); the list | bearers (finite, $P4$) | Element |
| the laws $L1$–$L5$ (here $L5$) | the universal layer | Rule (univ.) |

*Well-formedness.* The labeling is unambiguous: the distinctions are elements, length and positions are roles, the rule of succession is a rule. $P1$ is observed: length counts *distinctions* (elements), not itself. The diagnosis of this chapter has already been carried out in § 2.2.4 and is a case of the general one: the *list* (a complete system with a rule of succession) versus the *set* (the same system with the rule of succession suppressed); the cardinal path requires precisely the list, for counting carries succession, which the set suppresses. And the boundary case is clean: the empty list gives length zero, the correct outcome of a tally that met no elements, not an “error” and not “unmanifestness” (§ 2.3.3). The honest boundary: `distinction_count_from_one` is a positivity filter ($1\le n$), not a check of the “performedness” of acts; the induction is the standard one on `nat`, not derived from distinction (§ 2.6).

What the analysis yields. This is the *first* of the four paths: number is a *role*-quantity, the length of a list of repeated distinctions, and the same role structure (beginning and succession) will recur on levels (Chapter II.3), bits (Chapter II.4), and positions (Chapter II.5), the chapter that will bring the four paths together. The cardinal path gives this structure its first embodiment and secures the duality of number, the *multiplicity of one* (§ 2.8.1): the many of repetitions gathered into one system-list.

#### An Independent Convergence with Long-Standing Thought

The understanding of number as a multiplicity of one is not new for European thought, and here, as in § 1.5, a comparison is appropriate. It must be made precisely: ToS arrived at the multiplicity of one by its *own* path, from its own derivation (§ 2.1–2.7), and inherits nobody’s tradition. The coincidence that will be noted is a convergence of independent paths, not a descent of ToS from predecessors. And the status of this coincidence must be named directly: it is *heuristic support*, neither a proof nor a genealogy. That the motif of the multiplicity of one arises in several independent traditions raises the plausibility that the derivation of ToS itself has hit upon something inherent in the subject matter rather than an artifact of its own formalism; but such a convergence does not and cannot carry the strict weight of a proof.

**Leibniz.** In line with ToS stands a long-standing definition: number is that which relates to the unit as a line to a line, a multitude of units, a single gathering of the repeated one.[^16] This definition takes number as precisely dual: the unit as what is repeated, and number as the *gathered multiplicity* of its repetitions. ToS arrives at the same from its own ground: one is the first act (§ 1.2), number is the gathered multiplicity of its repetitions (§ 2.8.1). The coincidence is exact, and all the more telling because the paths to it are *different*: there, a definition of number through its relation to the unit; here, a derivation of number from the act of distinction.

**Brouwer.** Independently, a convergence with the intuitionist understanding of number also comes to light.[^17] In it, the natural number is a *construction*, not an object of a ready set: the result of a mental step repeated a definite number of times; and the whole number series is a *freely continuable* unfolding of these steps, not a completed collection. ToS, going its own way, arrives at the same: a number is *realizable* by the construction of a list (§ 2.4), and the series is infinite only potentially, as the continuability of the construction (§ 2.7). Here the convergence concerns not only the multiplicity of one but also the understanding of infinity, and again it is a convergence of independent paths: intuitionism proceeds from the arrangement of mathematical intuition, ToS from the arrangement of the act of distinction.

**Husserl.** One more convergence is with the description of how number *arises* for consciousness: number there is the outcome of an act of *collecting*, an act that grasps the many as one without abolishing the many.[^18] Multiplicity is not erased in unity, and unity does not fall apart into multiplicity: the act of collecting holds both sides. ToS arrives at the same through the composition of its list: a list is the many of distinctions gathered into one as a system (§ 2.2.4), and this gathering is an act, not a ready givenness. And again the roads are independent: there, a description of an act of consciousness; here, a derivation of the structure of the list.

*The understanding of number as a multiplicity of one, a duality of the many and unity, is found in Leibniz, in intuitionism, and in the description of the collecting act. ToS arrives at it independently, from the derivation of number as a list of repeated distinctions. ToS does not turn the coincidence of different paths into a proof: it is heuristic support; the derivation of ToS itself arrives at a structure that has already been recognized many times in the history of thought, and this raises the plausibility that the structure answers to the subject matter.*

It is also worth speaking of the *boundary* of the convergence, so that the comparison remains precise. What coincides is the understanding of the *structure* of number: the duality of the one and the many, number as a gathered multiplicity. No coincidence in everything is asserted: each of the approaches named has its own ground, its own system, its own further consequences, and ToS neither reduces itself to any of them nor appropriates any of them. What has been noted is exactly a convergence at one point, and it is valuable precisely because the paths to this point diverged in everything else.

#### Summary of the Chapter

The chapter has traveled the first of the four paths of ToS to the natural number series, the cardinal path.

The path began with the passage from one act to several: “several acts” are possible because the act of distinction is repeatable, and counting is itself an activity of distinction (§ 2.1). The derivation of repeatable, ordered counting led, by necessity rather than by choice, to the list as the form of multiplicity: the set, lacking order and derived, does not answer to the derivation, whereas the list carries order ($L5$) and in the E/R/R analysis turns out to be a complete system, while the set is the same system with the rule of succession suppressed (§ 2.2). The length of a list of distinctions was defined as the outcome of an act of tallying, not as an inherent property; for the empty list the tally legitimately gives the result zero, the boundary outcome of a tally that met not a single element (§ 2.3). The technical predicate of tallying was separated from the ontological predicate of counting from one, `distinction_count_from_one`, for which zero is not a count and one is the first count (§ 2.4). It was shown that every natural number is realizable: one is realizable, and the passage from $n$ to $n + 1$ preserves realizability (§ 2.5). The induction principle on which this rests turned out to be the verbal record of the construction itself, not an axiom: the base answers to the first act, the step to repeatability (§ 2.6). And the infinity of the series, by the principle $P4$, is a potential infinity: the unbounded continuability of the construction, not a completed collection (§ 2.7). Finally, the number of the path built appeared as the multiplicity of one, a duality of the many of repetitions and the unity of what is repeated, in which ToS independently converges with a long-standing line of thought (§ 2.8).

Thus the cardinal path has been traveled: the natural number is the length of a list of performed distinctions, and the whole natural number series is generated by the repeatability of the first act.

But this is only *one* of the paths. ToS arrives at the natural number series four times, not once (see the introduction to the chapter), and the cardinal path is only the first. The next chapter opens the second, the *hierarchical* path: number as a level in a hierarchy, generated by ascent through the rungs of organization rather than by setting one more distinction alongside. The same natural number series will be obtained from a different derivation, from the law $L5$ and the structure of levels that it gives. That one and the same series is reachable by several independent paths is an indication of the stability of the subject matter, not redundancy; ToS will gather the meaning of this in Chapter II.5.

**Formalization of the subtopic:** [[math/db/src/foundation/CountingPresence.v.md|CountingPresence.v]] · [[math/db/src/foundation/CountingStages.v.md|CountingStages.v]] · [[math/db/src/foundation/Distinction.v.md|Distinction.v]] · [[math/db/src/foundation/DistinctionCoDefinition.v.md|DistinctionCoDefinition.v]] · [[math/db/src/foundation/PrimalityOfOne.v.md|PrimalityOfOne.v]]

## The hierarchical path: number as a level

### The Second Path

*From the volume — [chapter 2.3, this section](<math/Volume/02 Natural Numbers/03 Hierarchical Path Number as Level.md#the-second-path>).*

#### One Series, Several Paths

Chapter II.2 traversed the cardinal path to the natural number series: a number is the length of a list of performed distinctions, and the whole series is generated by the repeatability of the first act. The path was carried through to the end—from one to any number, with induction and potential infinity grounded along the way.

One might consider the matter settled at this point: the series $1, 2, 3, …$ has been obtained, and its arrangement has been clarified. But ToS arrives at the natural number series more than once. Chapter II.1 (§ 1.1) already indicated that there are four paths to $ℕ$, and the cardinal path is only the first. The present chapter opens the second.

Why a second path, if the series has already been built? Because *the same* series, obtained from a *different* derivation, reveals in the natural number series an inevitability that is structural rather than accidental. If $ℕ$ arose in ToS in only one way, one could suspect that it is an artifact of that one way—a peculiarity of cardinal counting and nothing more. But when several independent derivational roads lead to one series, the series turns out to be that to which ToS is compelled to come from different sides, rather than the consequence of a particular device. The multiplicity of paths is evidence, not redundancy.

#### How the Second Path Differs from the First

The cardinal and the hierarchical paths lead to one series but start from different things. The difference lies in what each path takes as its *basis*.

The cardinal path (Chapter II.2) starts from the *repeatability of the act*. Its starting point is the act of distinction, which can be performed and, once performed, performed again. A number there is the imprint of the performed repetitions gathered into a list; the natural number series is generated by the fact that one more distinction can be appended to a list of distinctions.

The hierarchical path starts from something else: from the *Law of Order*, $L5$, and the vertical arrangement that this law sets for every system. Its starting point is the *hierarchy of levels*, not the repeatability of the act: systems are arranged as rungs, some levels closer to the ground and others farther from it, rather than mixed together. On this path a number will arise as a *level*—as a rung in the hierarchy, not as the length of a list—and the natural number series as the series of these rungs.

The difference of starting points is essential. The cardinal path says nothing about levels; the hierarchical path says nothing about lists. These are *different* derivations: they do not rest on each other, and neither is derived from the other. And precisely for this reason the coincidence of their result—the fact that both arrive at the series $1, 2, 3, …$—is significant: these are two roads that have converged independently, not one argument retold twice.

#### What Lies Ahead in the Chapter

The chapter will traverse the hierarchical path step by step. First we establish what the path rests on: the law $L5$ and the hierarchy of levels it gives (§ 3.2). Then we show that the hierarchy has a ground, that it is finite from below, and why the series of levels therefore begins, and begins with one (§ 3.3). Next comes the core of the path: a level is a number, because the arrangement of levels exactly reproduces the arrangement of the natural number series (§ 3.4). Then we show that ascent through the levels generates the series without bound upward (§ 3.5). After this the hierarchical path will be compared with the cardinal one: two paths, one series (§ 3.6). It will be shown that here, too, induction grows out of the arrangement of the hierarchy rather than being an axiom (§ 3.7). And the chapter will close with the transition to the third path (§ 3.8).

*The hierarchical path is the second of the paths by which ToS reaches the natural number series. It starts from the Law of Order $L5$ and the hierarchy of levels it gives, not from the repeatability of the act, as the cardinal path does. On this path a number is a level of the hierarchy; the natural number series is the series of levels. The coincidence of the results of two independent paths shows that $ℕ$ is a structural inevitability rather than the artifact of a single device.*

### The Law $L5$ and the Hierarchy of Levels

*From the volume — [chapter 2.3, this section](<math/Volume/02 Natural Numbers/03 Hierarchical Path Number as Level.md#the-law-l5-and-the-hierarchy-of-levels>).*

#### What the Path Rests On

The hierarchical path starts from the law $L5$ and the hierarchy of levels it gives. Both have already been introduced in Part I: $L5$ in Chapter I.3, the hierarchy of levels in Chapter I.4. The present section briefly collects what the path will rest on, with references to the places where it was established, rather than rediscovering them.

#### The Law $L5$: The Condition of the Possibility of Hierarchy

Let us state $L5$ in its own formulation from Chapter I.3, without substituting a paraphrase for it. The laws $L1$–$L4$ concern the structure of *a single* act of distinction: the identity of its sides, their exclusivity, exhaustiveness, and groundedness. $L5$, the Law of Order, differs from them in the level at which it acts: it makes possible the very structure of the *relations between* acts of distinction—their sequence, their ordering, their hierarchy. Ontologically, $L5$ is *the structural condition of the very possibility of hierarchy*: every determinate existence unfolds on determinate levels, and these levels stand in a relation of order—one level precedes another.

Chapter I.3 distinguished two sides in the action of $L5$. *Horizontally*, $L5$ manifests itself in the ordering of elements on one level—in their standing in order relative to one another. *Vertically*, it manifests itself in the hierarchy of levels: the elements of a system of level $n + 1$ are themselves systems of level $n$. The cardinal path (Chapter II.2) rested on the horizontal side of $L5$—on the order of acts in a list. The hierarchical path rests on the *vertical* side—on the hierarchy of levels. One law, two sides; the two paths take different ones.

#### The Hierarchy of Levels

What the hierarchy of levels is was established by Chapter I.4 (§ 4.7). Systems of different complexity are not arranged pell-mell, as equals. They form a hierarchy in which a more complex system has more fundamental systems as its elements: the elements of a system of level $n + 1$ lie on more fundamental levels. In the nearest and most graphic case these are systems of level $n$, exactly one rung lower; but the formal idea is broader: all that is required is the relation “lower in level,” not necessarily exactly one step down. This is the vertical arrangement set by $L5$.

The hierarchy is not an additional postulate. Chapter I.4 derived it from what had already been established—from the joint work of $L5$ and the principle $P1$: $L5$ places the organizer above the organized, and $P1$ requires the level of the organized to be strictly below the level of the organizer. Applying this: the elements of a given system are themselves organized, that is, they are themselves systems—but one level lower. The hierarchy of levels is a structural consequence of $L5$ and $P1$ rather than a separate assumption.

This arrangement has a feature worth noting in advance, since it will be needed later. The hierarchy of levels is not *one* fixed ladder. $L5$ sets the *form* of hierarchicality—the relation “a level lower / a level higher”—and this form applies *recursively*, at different scales. There is the *external* hierarchy, the hierarchy of large domains: its ground is Logic, above it is mathematics, and above mathematics are more derivative domains. And there are *internal* hierarchies, hierarchies of levels within a single domain: within mathematics, for example, the natural numbers serve as the ground, above them stand systems of numbers, and above those, systems of such systems. The external and the internal hierarchies are one and the same arrangement of levels applied at different scales, not different arrangements. That every hierarchy, whatever its scale, has *one and the same* form is essential for the hierarchical path: it is precisely this form, and not any particular hierarchy, that the path will take as its basis.

A caveat is needed here so that what follows is not misread. One should distinguish the *global* type of levels, in which the base level, `L1`, is Logic, the ground of everything, from *domain-relative* hierarchies, in which one object or another plays the role of a *local* ground. When we say that within mathematics the natural numbers serve as the ground, this does *not* mean renaming the global `L1`: the natural numbers do not “become Logic.” What is meant is the application of *the same form* of hierarchy within a single domain—a local ladder with its own ground, which in the global hierarchy itself occupies some level above `L1`. The hierarchical path takes as its basis precisely the *form* of hierarchy, indifferent to scale; which object serves as the ground—global Logic or the local numbers—depends on which hierarchy is under consideration.

#### The Type of Levels and the Order Relation

Since $L5$ *gives* the hierarchy itself—makes it possible as a structure—the formalization of $L5$ requires a separate structure in which one can speak of levels and the relations between them. ToS introduces such a structure: the type of *levels*, `Level`.

`Level` represents the levels of the hierarchy: there is the level $L_1$, and there are levels above it. A strict order operator is defined on levels—written $\ll$—and the notation $l_1 \ll l_2$ reads: *$l_1$ is closer to the ground than $l_2$*, that is, $l_1$ is more fundamental and $l_2$ more derivative. The semantics of this order is set by $L5$: it is the very order of levels that $L5$ makes possible.

The operator $\ll$ has properties proved in ToS as theorems that formalize $L5$. It is *irreflexive*: no level is closer to the ground than itself—formally, $\neg (l \ll l)$. This is a direct expression of the principle $P1$: nothing precedes itself, otherwise the hierarchy would lose its meaning. It is *transitive*: if $l_1$ is closer to the ground than $l_2$, and $l_2$ than $l_3$, then $l_1$ is closer to the ground than $l_3$. Irreflexivity and transitivity together make $\ll$ a *strict order* relation—what turns a collection of levels into a *hierarchy*.

*The law $L5$ is the condition of the very possibility of hierarchy: the levels of existence stand in a relation of order. The vertical side of $L5$ is the hierarchy of levels, in which the elements of a system of level $n + 1$ lie on more fundamental levels (in the nearest case, of level $n$); it is a consequence of $L5$ and $P1$, not a separate postulate. $L5$ is formalized by the type of levels `Level` with the strict order operator $\ll$ (“closer to the ground”), irreflexive and transitive. It is on this vertical structure that the hierarchical path rests.*

The hierarchy of levels is given. But the path to the natural number series needs one more thing: that the hierarchy have a *beginning*—a ground below which there are no levels. That the hierarchy is finite from below, and why, is the subject of the next section.

### The Hierarchy Is Finite from Below

*From the volume — [chapter 2.3, this section](<math/Volume/02 Natural Numbers/03 Hierarchical Path Number as Level.md#the-hierarchy-is-finite-from-below>).*

#### What the Hierarchy Needs a Beginning For

The hierarchy of levels is given (§ 3.2): levels stand in the strict order relation $\ll$, some closer to the ground, others farther. But for the path to the natural number series this is not yet enough. The natural number series has a *beginning*: one (Chapter II.1). If the hierarchical path is to lead to the series of levels, the series of levels must also have a beginning—a *base* level below which there is nothing.

The question, then, is this: does the hierarchy have a bottom? Does it not go down without end, so that for every level there would be a still more fundamental one, and another, and so on without limit? If the hierarchy went down infinitely, it would have no beginning; then the series of levels would have no beginning either, and the hierarchical path would not lead to the natural number series, which begins with one. The present section shows that the hierarchy of ToS is *finite from below*: it has a ground.

#### The Base Level

Every hierarchy of levels has a least level—the ground, below which there are no levels. ToS calls it the base level.

It is important here not to narrow the concept of the ground. “Ground” is a *relative* concept: the ground is the bottom of a *given* hierarchy, that below which there are no levels *in it*. What exactly occupies the base level depends on which hierarchy is under consideration. For the external hierarchy of large domains (§ 3.2.3), the ground is Logic: the layer on which the laws $L1$–$L5$ themselves work as the conditions of all determinacy; Logic is that with which any system is possible at all, rather than one of the systems inside the hierarchy, and therefore it is at the ground. For the internal hierarchy of mathematics the ground is different: the natural numbers, below which there are no systems in *this* hierarchy. Hierarchies have different grounds; what they have in common is that the ground *exists*.

And this common feature is what the hierarchical path rests on. The path is tied neither to the external hierarchy nor to any internal one; it takes the *form* of hierarchy as such. And as regards the ground, this form is the same in all hierarchies: there is a base level, least in the order $\ll$, below which there are no levels. It is this level, irrespective of what populates it, that we discuss from here on.

In the type of levels `Level`, the base level is a separate, primary element: `L1`. All other levels are obtained from it by stacking; it itself is obtained from nothing—it is not stacked over anything else; it is that with which stacking begins.

#### Finiteness from Below Is an Arrangement, Not a Postulate

That the hierarchy is finite from below is a consequence of the arrangement of the type of levels.

The type `Level` is arranged as follows. It has the base level `L1`, and there is a single way to obtain a new level: to *stack* it over one already present. ToS denotes the stacking operation by `LS` (*next level*): from a level $l$ it gives the level `LS` $l$, which stands one rung farther from the ground. There are no other ways to obtain a level: every level *either* is the base `L1` *or* is stacked by the operation `LS` over some level.

From this, finiteness from below follows by itself. Take any *concrete* level and begin to descend—to pass from a level to the one over which it is stacked. Each step down removes one stacking `LS`. But the stackings by which a given level is obtained are *finite* in number: the level is obtained from `L1` by finitely many applications of `LS`, otherwise it would not be a level of the type `Level`. Hence the descent from a given level *comes up against* `L1` after finitely many steps—and there is nowhere further to go: `L1` is stacked over nothing, and there is nothing more to remove. For *each concrete* level the descent downward is finite: it removes finitely many stackings and comes up against the ground.

It is worth stating at once the exact boundary of this claim. What has been said concerns descent *from any concrete level*: such a descent is finite because the number of stackings by which the level is obtained is finite. This is *not* the same as asserting a general theorem on the nonexistence of *any* infinitely descending sequence of levels—a theorem of the form “there is no function $f : \texttt{nat} \to \texttt{Level}$ with $f(n{+}1) \ll f(n)$ for all
$n$.” Such a theorem is not used in the hierarchical path and is not proved in the cited files; it would require a separate formalization (resting on the decrease of `level_depth` along $\ll$, see below).[^19]
The chapter needs only a weaker and directly grounded claim: for each *presented* level the descent is finite and comes up against the ground.

This can also be seen from the side of the operator $\ll$. The statement $l \ll \texttt{L1}$—“$l$ is closer to the ground than the base level”—is *false* for every $l$: nothing is closer to the ground than the ground itself. Below `L1` the order operator points to nothing—not because there is an “empty level” there, but because there *is no level* there. Descent along $\ll$ breaks off at `L1`, since below `L1` the order operator has nothing to match. Formally this is supported by properties of the operator $\ll$ proved in `TheoryOfSystems_Core_ERR.v`: the lemma `level_lt_depth` (depth strictly decreases down the order) and the lemma `level_lt_irrefl` (no level is below itself). The direct minimality of the ground and the upward openness of the hierarchy could conveniently be expressed by two more short lemmas—$\neg (l \ll \texttt{L1})$ for every $l$ (there are no levels below the ground) and $l \ll \texttt{LS} l$ (above every level there is a next one); both are trivially provable from the definition of $\ll$, and adding them to the main file would make the chapter’s reliance on the code direct.[^20]

*Every hierarchy of levels is finite from below: it has a base level—the ground—below which there are no levels. This is the arrangement of the type of levels, not a postulate: every level either is the base or is stacked over another in finitely many steps, and therefore descent from any presented level comes up against the ground after finitely many steps. Infinite descent from a given level is impossible—but this is a claim about each concrete level, not a general theorem about arbitrary descending sequences.*

#### Why the Hierarchy Has No “Negative Bottom”

The hierarchy is finite from below—but does this not mean that it simply “comes up against” the base level, while thought is entitled to ask: what is *beneath* the ground? Should the hierarchy not be continued downward—to a “level below the ground,” to something still more original?

This question has no object, and ToS explains why through positive ontology (Chapter I.7). By positive ontology, everything that exists ontologically exists *positively*: there are no “negative objects,” and nonbeing is not a special kind of being. A level is something posited—it exists positively or does not exist at all. A “level below the ground” would be a level that is stacked over nothing and is not itself the ground—that is, posited by nothing and not posited as the original either. There is no such level because there is nothing to *posit* there, not because ToS excludes it by special decree: below the base level of a given hierarchy there is nothing from which one more level could be posited. “Beneath the ground” it is not *empty*—there is simply *no place* there for a level.

In other words, finiteness from below is not a halt before something not yet traversed. It is not a boundary behind which something is hidden. The base level is the bottom of the hierarchy in the full sense—*the one below which there are no levels*, not “the lowest of those traversed so far.”

#### Why the Series Begins—and Begins with One

Now we can say what finiteness from below gives the path to the natural number series.

It gives, first, a *beginning*. Since the hierarchy has a base level, the series of levels—if, as § 3.4 will show, levels are numbers—has a first term. The natural number series does not hang without a beginning; it begins where the hierarchy begins—at the ground.

It gives, second, a beginning precisely *with one*, not with zero. Here the hierarchical path converges with what Chapter II.1 established for the cardinal one. ToS assigns to a level its *depth*—the distance from the ground, counted in rungs. The depth of the base level `L1` is *one*: the ground is the *first* level, not a “zeroth level”—it is itself a level, present and posited, not the absence of a level. The echo of Chapter II.1 is exact here: just as the first performed act of distinction is one, not zero (§ 1.2), so the first level of the hierarchy—the ground—is one, not zero. Zero in the hierarchy would mark the *absence* of a level; but the ground is a level that is present, and therefore one corresponds to it.

*The finiteness of the hierarchy from below gives the path to the natural number series a beginning: the series of levels has a first term—the ground. And it gives a beginning precisely with one: the depth of the base level is one, because the ground is a level that is present, not the absence of a level. Here the hierarchical path converges with the cardinal one: the primacy of one is confirmed from a second, independent side.*

The hierarchy has a ground, and the series of levels has a beginning. It remains to show the main thing: that the series of levels *is* the natural number series—that a level is a number. This is the subject of the next section.

### Level as Number: `LS` Is `S`

*From the volume — [chapter 2.3, this section](<math/Volume/02 Natural Numbers/03 Hierarchical Path Number as Level.md#level-as-number-ls-is-s>).*

#### What Remained to Be Shown

The hierarchy of levels has a ground (§ 3.3) and grows by stacking. This is enough to take the main step of the hierarchical path: to show that the series of levels *is* the natural number series—that a level is a number.

This step is not an equation by resemblance. It will be shown rigorously: the type of levels `Level` and the type of natural numbers are arranged *in one and the same way*, and therefore the series of levels and the natural number series are one and the same structure, presented twice.

#### How the Natural Number Series Is Arranged

First, briefly, how the natural number series is arranged. The cardinal path (Chapter II.2) showed this in substance: the series begins with one and grows by passing to the next number. This arrangement has exactly two components. The first: there is an *initial* number, one. The second: there is the operation of *succession*—the passage from a number to the one following it; ToS denotes it by `S` (from the Latin *successor*, “the one who follows”). Every natural number *either* is one *or* is obtained from some number by applying `S`. There are no other numbers, and there is no other way to obtain them.

This is how the natural number series is arranged: an initial element plus an operation of succession that generates the next element from each element. This is the *arrangement* of the series, not a description of it from outside: the series *is* what is generated by one and the repeated application of `S`.

#### How the Hierarchy of Levels Is Arranged

Now, how the hierarchy of levels is arranged; § 3.3 has already shown this, and here we need only set it alongside. The hierarchy has exactly two components. The first: there is a *base* level—the ground, `L1`. The second: there is the operation of *stacking*—the passage from a level to the next one, which stands one rung farther from the ground; ToS denotes it by `LS` (*next level*, level successor). Every level *either* is the base `L1` *or* is obtained from some level by applying `LS`. There are no other levels, and there is no other way to obtain them.

Let us set the two arrangements side by side. The natural number series: the initial element `1`, the operation of succession `S`. The hierarchy of levels: the initial element `L1`, the stacking operation `LS`. *This is one and the same arrangement.* The base level corresponds to the initial number; the stacking operation corresponds to the operation of succession. In both cases: one primary element plus one operation that generates the next element from each element, and everything is generated from the primary element by repeating that operation.

#### `LS` Is `S`

The coincidence of the arrangements is neither accidental nor approximate. ToS introduces the type of levels `Level` as an *inductive* type—a type every object of which *either* is the base element *or* is obtained by applying a single operation to an already built object of the same type. Formally, `Level` is written as follows:[^21]

```coq
Inductive Level : Set :=
  | L1 : Level
  | LS : Level -> Level.
```

The first line: `L1` is a level—the base one, obtained from nothing. The second: `LS` is an operation that gives, from every level, a level—the one following it. And that is *all*: the type `Level` is exhausted by the base level and stacking.

But the type of natural numbers is arranged in exactly the same way—as an inductive type with a base element and one operation of succession. Precision is needed here. Strictly speaking, `Level` and the type `nat` are *not one and the same* type in Rocq: they are two different inductive declarations, and `LS` is not literally the same constructor as `S`—they act on different types. But both types have *one and the same inductive form*: a base element and one successor constructor. Therefore they are *structurally isomorphic*—and through the isomorphism of `Level` with `nat` the constructor `LS` goes over *exactly* into `S`. In this sense, and only in this sense, `LS` is `S`: one operation of succession taken on two isomorphic types, not the identity of two Coq objects. The heading “`LS` is `S`” should be read thus: `LS` is `S` transferred to the type of levels through the isomorphism.

Hence the result of the hierarchical path. Since `Level` and the type of natural numbers have one and the same inductive form—a base element plus an operation of succession—they are *structurally isomorphic*: two realizations of one inductive scheme, not one type in Rocq. The series of levels $\texttt{L1}, \texttt{LS} \texttt{L1},
\texttt{LS} (\texttt{LS} \texttt{L1}), …$ and the natural number series $1, 2, 3, …$ are one inductive scheme in two presentations—neither two independent series nor literally one Coq type. In this sense the natural number $n$ *is* a level: the level that stands $n - 1$ stackings away from the ground.

*The type of levels `Level` and the type of natural numbers are two inductive types of one form—a base element plus an operation of succession—rather than one and the same type in Rocq. They are structurally isomorphic. Under the isomorphism, `LS` (the stacking of a level) goes over exactly into `S` (the succession of a number); in this sense `LS` is `S` taken on the type of levels. The series of levels and the natural number series are two realizations of one inductive scheme; a number is a level of the hierarchy.*

#### The Depth of a Level as a Bridge to Number

The identity of the arrangements can also be presented explicitly, by a correspondence that ToS introduces specially. This is the *depth* function of a level.

The depth of a level is the number of stackings separating it from the ground, counting the ground as the first level. ToS defines it as follows: the depth of the base level `L1` is one; the depth of the level `LS` $l$ is the depth of $l$ increased by one. Formally:

```coq
Fixpoint level_depth (l : Level) : nat :=
  match l with
  | L1    => 1
  | LS l' => S (level_depth l')
  end.
```

The depth function assigns a natural number to each level and thereby serves as a *bridge* between the type of levels and the natural number series. This assignment is the role of the level in the E/R/R analysis (§ 3.8.2): the depth is the number of the level.
Two of its features are essential. The first: the depth of the base level is *one*, not zero—the ground is a level that is present, and the first number corresponds to it, not a mark of absence (§ 3.3.5). The second: each stacking `LS` increases the depth by exactly one—a step along the hierarchy corresponds exactly to a step along the natural number series. The second feature is fixed by a simple lemma:

```coq
Lemma level_depth_LS : forall l,
  level_depth (LS l) = S (level_depth l).
Proof. reflexivity. Qed.
```

The lemma is almost trivial—it is proved by a single `reflexivity`—but it is substantive: it shows that `LS` on levels and `S` on numbers agree elementwise through `level_depth`.

Depth does not *add* numbers to the hierarchy from outside; it only *reads* the arrangement already present: since `Level` is arranged like the natural number series, each level *already* has its number, and `level_depth` presents this number. The bridge does not join two banks—it shows that there is one bank.

That the hierarchy of levels is isomorphic to the natural number series, and that the properties which the standard exposition introduces by axioms of counting turn out to be properties of the inductive type of levels, ToS also establishes formally—by a separate group of proved theorems. But precision is needed here, otherwise the formal side will be read as stronger than it is; let us examine it in three steps.

**Two layers of level numbering.** 
The repository has *two* functions that assign a number to a level, and they give *different* results for the ground. In the main file `TheoryOfSystems_Core_ERR.v`, the function `level_depth` (the listing above) assigns to the base level `L1` the depth *one*: `level_depth L1 = 1`. In the separate file `L5_NatFromHierarchy.v`, the function `level_to_nat` assigns to the base level *zero*: there `level_to_nat LBase = 0`. These are *two different assignments*, not a contradiction, and it is necessary to distinguish them:

| Level | `level_depth` (Core) | `level_to_nat` (separate file) |
|---|---|---|
| `L1` / `LBase` | 1 | 0 |
| `LS L1` / `LSucc LBase` | 2 | 1 |
| `LS (LS L1)` / `LSucc (LSucc LBase)` | 3 | 2 |

The right column is a *technical indexing* by the standard `nat`, which starts at `0`: this is the ordinary isomorphism of the inductive type of levels with the standard `nat`, and it is *not* specific to ToS. The left column is the *ToS reading*: depth as a *positive* level, where the ground is the first level that is present, not the absence of a level. The thesis of the chapter is precisely the left column: the ontological depth of a level is read from one. This is *not* a claim that the standard `nat` ceases to start at `0`; the standard indexing stays as it is. ToS only reads *depth* from one—the ground is a level that is present, and the first positive number corresponds to it.

**The isomorphism of the standalone type.** 
The file `L5_NatFromHierarchy.v`[^22]
proves the isomorphism of the type of levels with the standard `nat`, and proves it rigorously. But *technically* this file uses *its own copy* of the type of levels: it declares `Inductive Level := LBase | LSucc` and does not import the main file. Therefore its theorems should be read as a formalization of *a structure of the same form*, not literally as theorems about the Core type `Level` from `TheoryOfSystems_Core_ERR.v` (where the constructors are named `L1` and `LS`). The two types are isomorphic in form—a base and one successor constructor—but they are two different Coq declarations. For full synchronization of the repository it would be desirable to move the corresponding lemmas to the main type `Level` or to make the file import the Core definition; until then the isomorphism is proved *for the standalone copy* of the structure of levels.

**What follows from this.** 
With these caveats the formal side is clear. It is proved that the inductive structure “a base plus one successor constructor” is isomorphic to the standard `nat`; under the isomorphism the step `LSucc` goes over exactly into `S`. On the hierarchical path the natural numbers are not introduced by assumption: the structure of every hierarchy of levels *already* is the structure of the natural number series, and this is *discovered*, not postulated. The thesis that *depth* is read from one is, for its part, an ontological reading (the left column of the table), consistent with `level_depth` of the main file.

A level is a number. It remains to go through this result in motion—to see how ascent through the levels *generates* the natural number series. This is the subject of the next section.

### Ascent as the Generation of the Series

*From the volume — [chapter 2.3, this section](<math/Volume/02 Natural Numbers/03 Hierarchical Path Number as Level.md#ascent-as-the-generation-of-the-series>).*

#### From the Identity of Arrangements to Motion

The previous section established the identity of the arrangements: the type of levels and the type of natural numbers are structurally isomorphic—two realizations of one inductive scheme (§ 3.4). This was established, so to speak, at rest—by presenting the two types and collating their components. Now the same result must be gone through in motion: we must see how the series of levels is not merely *isomorphic* to the natural number series but is *generated*—and generated by ascent through the hierarchy.

This is what the hierarchical path was heading toward. The cardinal path generated the natural number series by appending a distinction to a list (Chapter II.2); the hierarchical path generates it by *ascent*—by stacking level over level. The present section goes through this generation.

#### A Step of Ascent Is the Addition of One

Ascent through the hierarchy is the application of the operation `LS`: from the level $l$ to the level `LS` $l$, which stands one rung farther from the ground. One step of ascent is one stacking.

What this step gives in numbers is shown by the depth function (§ 3.4.5). The depth of the level `LS` $l$ is the depth of $l$ increased by one. Hence one step of ascent—one application of `LS`—increases the depth by exactly one. Ascending one rung is exactly the *addition of one* to a number.

Here the hierarchical path converges with the cardinal one, and converges at an essential point. The cardinal path showed (Chapter II.2, § 2.5.2) that to append one more distinction to a list is to increase the count by one—the operation of succession is the appending of a distinction. The hierarchical path shows the same about another operation: to stack one more level over a level is to increase the depth by one—the operation of succession is stacking. One and the same operation of succession appears on the two paths with two of its sides: as the addition of a distinction and as the stacking of a level. The `S` of the cardinal path and the `LS` of the hierarchical one are `S` seen twice.

#### Ascent Is Unbounded

The natural number series has no last number: every number has a next one. The hierarchical path must show the same about levels: that ascent does not come up against a *highest* level, that above every level there is a next one.

ToS establishes this directly from the arrangement of the type `Level`. The operation `LS` is defined on *every* level: whatever the level $l$, the expression `LS` $l$ is a level—the one following $l$. There is no level to which `LS` would be inapplicable; hence there is no *highest* level beyond which there would be nothing to stack. Above every level there is a next one, because above every level `LS` gives a level. Formally this is conveniently expressed by two short lemmas—that every level has a level stacked over it, and that every level is below the level stacked over it:

```coq
Lemma level_has_successor :
  forall l : Level, exists l', l' = LS l.
Proof. intro l. exists (LS l). reflexivity. Qed.

Lemma every_level_below_its_successor :
  forall l : Level, l << LS l.
Proof. intro l. simpl. left. reflexivity. Qed.
```

The first lemma says that the stacked level always exists; the second, that it really stands *higher* (the original level is closer to the ground than the level stacked over it). Both are proved immediately from the definitions of `LS` and $\ll$. Together they mean exactly this: ascent does not come up against any highest level.[^23]

The hierarchy, finite from below (§ 3.3), is *unbounded above*. And these are two sides of one arrangement of the type `Level`, not two independent properties: the base level `L1` gives the hierarchy its bottom; the everywhere-defined operation `LS` gives it unbounded ascent. A bottom and openness upward are the same as in the natural number series: one at the beginning, and no last number.

#### Ascent Generates the Series

Now the generation of the series is fully visible. We begin at the ground—with the base level `L1`, to which one corresponds. We apply `LS`—we ascend one rung; the depth becomes two. We apply `LS` once more—the depth becomes three. Each step of ascent adds one; each level reached is the next natural number. Ascent, begun from the ground and continued without bound, *generates* the whole natural number series:

$$
\texttt{L1} \;\xrightarrow{\;\texttt{LS}\;}\;
\texttt{LS} \texttt{L1} \;\xrightarrow{\;\texttt{LS}\;}\;
\texttt{LS} (\texttt{LS} \texttt{L1}) \;\xrightarrow{\;\texttt{LS}\;}\;
\cdots
$$

$$
1 \;\xrightarrow{\;+1\;}\; 2 \;\xrightarrow{\;+1\;}\;
3 \;\xrightarrow{\;+1\;}\; \cdots
$$

Two lines, one motion. Ascent through the levels and counting along the natural number series are one and the same generation, written in two notations.

*Ascent through the hierarchy generates the natural number series: begun from the ground (to which one corresponds) and continued by applications of `LS` (each of which adds one to the depth), it gives level after level—number after number. The hierarchy is finite from below and unbounded above; by this very fact it is the natural number series: with a beginning and without an end.*

#### The Infinity of the Series of Levels

About the infinity of the series of levels one must say the same as Chapter II.2 said about the infinity of the natural number series—and on the same grounds.

Ascent is unbounded: above every level there is a next one. But the unboundedness of ascent is not the presence of a *completed collection of all levels*. By the principle $P4$—the principle of Finite Actuality (Chapter II.2, § 2.7)—what is actual at every stage is finite; the series of levels is infinite *potentially*—as the unbounded continuability of ascent, not as a ready collection of all levels at once. There is no *highest* level—but neither is there a level-collection that would stand above all levels and contain them all at once.

Precision is needed here, otherwise the claim may be read as stronger than it is. ToS does *not* deny that levels can be spoken of as a whole in the *metalanguage*: formally, the type `Level` exists—it is an inductive type of Rocq (`Level : Set`), and one can speak of all the levels of this scheme in the metalanguage. What is denied is something else: within *the hierarchy itself* there is no level that would contain all levels as its elements. The distinction here is among three things: the type `Level` as an inductive type of the language (it exists); a level-system that would have all levels as its elements (there is none—it would violate $P1$, since it would contain itself as well); and the completed actuality of all levels at one stage (there is none, by $P4$). What ToS rules out is not the metalinguistic description of the type `Level` but the conversion of the open hierarchy into a completed object *on one of its own levels*. Metalinguistic talk about the type and intra-hierarchical completedness are different things; ToS denies the second, not the first.

Here the hierarchical path arrives at the same place as the cardinal one, and this is *one and the same* limitation, seen from a second side. The natural number series is the inexhaustible possibility of ascent, not its exhausted result. The hierarchical path adds nothing new to the infinity of the natural number series; it confirms that the series is infinite potentially, by $P4$—from whichever side one approaches it.

The natural number series has been generated a second time—by ascent through the levels. It remains to compare the two paths traversed and to see that they gave one series. This is the subject of the next section.

**Formalization of the subtopic:** [[math/db/src/foundation/L5_NatFromHierarchy.v.md|L5_NatFromHierarchy.v]] · [[math/db/src/foundation/LawsFromDistinction.v.md|LawsFromDistinction.v]] · [[math/db/src/foundation/LevelAscent.v.md|LevelAscent.v]] · [[math/db/src/foundation/LevelNatIso.v.md|LevelNatIso.v]] · [[math/db/src/foundation/MetaPairStrength.v.md|MetaPairStrength.v]] · [[math/db/src/foundation/Ordinal.v.md|Ordinal.v]] · [[math/db/src/foundation/OrdinalOrders.v.md|OrdinalOrders.v]] · [[math/db/src/foundation/TransfiniteInductionLevel.v.md|TransfiniteInductionLevel.v]] · [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]] · [[math/db/src/UniversePolymorphism.v.md|UniversePolymorphism.v]]

## The binary path: number as a count of binary choices

### The Third Path

*From the volume — [chapter 2.4, this section](<math/Volume/02 Natural Numbers/04 Binary Path Number as Count of Binary Choices.md#the-third-path>).*

#### Where the First Two Paths Looked

Part II has traversed two paths to the natural number series. The cardinal path (Chapter II.2) obtained the series from the repeatability of the act of distinction: a number is the length of a list of performed distinctions. The hierarchical path (Chapter II.3) obtained the same series from the Law of Order: a number is a level of the hierarchy. Both paths have been carried to the end, and both arrived at one series.

Before opening the third path, it is worth noting *what* each of the first two *looked at*—because the third path will look differently, and this different view is the whole point.

The cardinal path looked at the performed distinctions as a *list*: it asked *how many* there are, and a number was the length of this list. The hierarchical path looked at distinctions as *rungs*: it asked how high the hierarchy had risen, and a number was a level. Different questions—but in both cases the gaze is directed *outside* a single act: the act of distinction is taken as something *already performed*, as a ready unit, and one counts how many such units are in the list or on what rung they stand. What happens *inside* a single act, neither path asked.

#### Where the Third Path Looks

The third path looks *inside* a single act of distinction.

It takes *one* act, rather than a list of acts or their hierarchy, and asks: how is it arranged? What happens when one distinction is performed? And the answer—which will be obtained in § 4.2 from the laws of logic—is this: every act of distinction is *a choice between two*. To distinguish $A$ is to posit $A$ against $\neg A$—and nothing third: nothing intermediate, nothing fourth. A single act of distinction is *binary*.

It is from this binarity that the third path to the natural number series will unfold. If one act is a binary choice, then to perform $n$ acts is to make $n$ binary choices; and a number will appear as *the count of binary choices*—as the length of a binary record. On this path the natural number will reveal its kinship with the concept that mathematics and modern science call *information*: for the unit of information—the bit—is exactly one binary choice.

#### How the Third Path Differs from the First Two

The difference of starting points is worth naming directly, because the independence of the third path rests on it.

The cardinal and the hierarchical paths took the act of distinction as a *whole* and counted such wholes—in a list or in a hierarchy. The third path *opens up* the act: it looks at what *one* act is in its internal arrangement, not at how many acts have been performed. Its starting point is binarity; neither the cardinal path nor the hierarchical one says anything about binarity, just as the third path says nothing about the length of a list or about level.

This is a third independent derivation. It does not rest on the first two and is not derived from them: the list of distinctions and the hierarchy of levels take no part in it. And therefore, if the third path arrives at the same natural number series—and it will—this will be a third independent piece of evidence that the series $1, 2, 3, …$ is a structural inevitability rather than a peculiarity of a single device.

#### What Lies Ahead in the Chapter

The chapter will traverse the binary path step by step. First the main thing will be established—that the act of distinction is binary—and established by derivation from the laws of logic $L2$ and $L3$ rather than by observation (§ 4.2). Then we show that one binary act is a unit of information, a bit, and that ToS arrives at the bit by its own path, independently of information theory (§ 4.3). Next comes the core of the path: number as the count of binary choices, as the length of a binary record (§ 4.4). Then we show that the growth of the binary record generates the natural number series (§ 4.5). After this the binary path will be compared with the two already traversed: three paths, one series (§ 4.6). It will be shown that here, too, induction is not an axiom (§ 4.7). And the chapter will close with the transition to the fourth and last path (§ 4.8).

*The binary path is the third path of ToS to the natural number series. The first two paths looked at the act of distinction from outside—as a ready unit that is counted in a list or placed in a hierarchy. The third path looks inside a single act and takes its binarity as the basis: every distinction is a choice between two. From the binarity of the act, number will unfold as the count of binary choices, and the natural number series will reveal its kinship with the concept of information.*

### The Binarity of the Act of Distinction

*From the volume — [chapter 2.4, this section](<math/Volume/02 Natural Numbers/04 Binary Path Number as Count of Binary Choices.md#the-binarity-of-the-act-of-distinction>).*

#### What Is to Be Established

The third path stands on one ground: the act of distinction is binary. If this ground is firm, everything further will unfold from it; if it is shaky, the path will not stand either. Therefore the binarity of the act will be *derived* here—from the laws of logic already established in Part I—rather than declared or taken from observation.

Binarity means something definite: every act of distinction divides *into exactly two parts*. Into two, and exactly two—not into three, not into one, not into a continuous range of intermediate shades. It is this “exactly two” that must be grounded: we must show that there are *no fewer* than two parts and *no more* than two. The first will be given by the law $L2$, the second by the law $L3$.

#### The Law $L2$: No Fewer Than Two Parts

Let us state $L2$ in its formulation from Chapter I.3. The Law of Non-Contradiction is the statement that something cannot be itself and not itself at the same time in the same respect; formally, for an arbitrary proposition, $\neg (A \wedge \neg A)$. Ontologically, as Chapter I.3 established, $L2$ is *the structural condition of the very possibility of division*: without the mutual exclusion of the positive and the negative sides, division itself would fall apart, since the “positive” and the “negative” sides would merge into one.

Let us apply this to the act of distinction. To distinguish is to single out $A$ against $\neg A$. Precision is needed here about what exactly $L2$ does. The very *fact* of two sides is set by the *structure of distinction*, not by the law $L2$: the positive and the negative sides are already present as the two sides of the act—in the record `Distinction` these are the fields `positive` and `negative`, in the type `Side` from `Binarity.v` the two constructors `Marked` and `Unmarked`. The law $L2$ does *not create* these sides out of nothing; formally $L2$ is $\neg (A \wedge \neg A)$, and it speaks of *two already given* sides: it rules out their *merging*, their holding at once. What, then, does $L2$ give for binarity? It provides the *separateness* of the two sides, not “the appearance of two out of nothing”: what is posited as $A$ is not at the same time $\neg A$. Without this separateness binarity would fall apart—the “positive” and the “negative” sides would merge into one, and there would be no distinction at all. Therefore the exact role of $L2$ is this: it *keeps separate* the two sides given by the structure of the act, and thereby guarantees that the act of distinction has *no fewer than two* sides—for two separate sides cannot turn out to be one.

#### The Law $L3$: No More Than Two Parts

Let us state $L3$ in its formulation from Chapter I.3. The Law of Excluded Middle is the statement that in every division something is $A$ or $\neg A$, and no third is given; formally, for an arbitrary proposition, $P \vee \neg P$. Ontologically, as Chapter I.3 established, $L3$ is *the condition of the completeness of division*: in every act of distinction in which the identity of the sides ($L1$) and their exclusivity ($L2$) are already at work, there remains no room for a “third”—something that would be neither the positive nor the negative side.

Let us apply this to the act of distinction. The distinction has singled out $A$ and $\neg A$. The law $L3$ says that this singling out *exhausts everything*: there is no *third* side—nothing that would be neither $A$ nor $\neg A$. And here the same precision is needed as for $L2$. Formally $L3$ is $P \vee \neg P$: a statement about a proposition and its negation. Taken by itself, in an *empty* space, $P \vee \neg P$ does not rule out introducing *one more* syntactic label: it says that for every *$P$* either it or its negation holds—but it does not limit in advance how many “sides” there can be at all. The exact formulation is this: $L3$ acts *within the already given frame* of distinction, not in an empty space. If the sides of the act are represented by the type `Side` with the constructors `Marked` and `Unmarked`, then $L3$ *exhausts* precisely this given space: every element of the type `Side` is *either* `Marked` *or* `Unmarked`, and the type provides for nothing else. This is how the formal record fixes the absence of a third side: by the fact that the frame of distinction *already* has exactly two sides and $L3$ asserts their exhaustiveness—not by a decree “do not introduce a third label.” And since the space of sides is a frame of two from the start, and it is exhausted, the act of distinction has *no more than two* sides.

#### Exactly Two: The Act of Distinction Is Binary

Let us put the two conclusions together. By $L2$, the two sides of the act *do not merge*—they are separate, and therefore there are no fewer than two of them. By $L3$, the given frame of two sides is *exhausted*—there is no third, and therefore there are no more than two of them. No fewer than two and no more than two means *exactly two*.

It is worth naming precisely how this is fixed formally, without attributing to the code more than it contains. In the file `Binarity.v` of the ToS Rocq repository the sides of distinction are represented by a *separate* type rather than derived from `Distinction`: `Inductive Side := Marked | Unmarked` is declared—a type with two constructors (`Marked` is the positive side, `Unmarked` the negative). The file `Binarity.v` does not import `Distinction.v` and does not build `Side` as a theorem from the fields `positive` / `negative` / 
`exclusive` / `exhaustive` of the record `Distinction`. Therefore the connection with $L2$ and $L3$ must be stated precisely: in the prose, binarity is *grounded* through $L2$ and $L3$—$L2$ keeps the sides separate, $L3$ exhausts the given frame; in `Binarity.v` this grounding is *fixed* through the separate type `Side` with two constructors and two lemmas about them: `L2_exclusive` (`Marked <> Unmarked`—the constructors are distinct) and `L3_exhaustive` (`forall s : Side,
s = Marked \/ s = Unmarked`—every element of the type
is exhausted by two cases). Binarity, therefore, is not *derived* in the code from the record `Distinction`—it is *given* by the type `Side` and *confirmed* by two lemmas corresponding to $L2$ and $L3$.[^24] Every act of distinction divides into exactly two parts: into $A$ and $\neg A$, and into nothing more.

*The act of distinction is binary, and this is grounded, not assumed. By the law $L2$, the positive and the negative sides do not merge—there are no fewer than two sides. By the law $L3$, the given frame of two sides is exhausted, no third is given—there are no more than two sides. No fewer and no more than two is exactly two: every distinction divides into $A$ and $\neg A$, and into nothing beyond. Formally this is fixed by the type `Side` from `Binarity.v`—two constructors and two lemmas corresponding to $L2$ and $L3$.*

This conclusion does not mean that ToS has *chosen* the binary numeral system among others—preferring binary to ternary or decimal. There is no choice here (the mode of ToS is derivation, not choice). The binarity of the act of distinction is not a system for writing numbers; it is *the arrangement of the act itself*, and this arrangement is compelled by the laws $L2$ and $L3$. Decimal, ternary, or any other notation for numbers is a later convention, a matter of convenience; the binarity of *the act of distinction* is how the act is arranged before any notation, not a convention. It is on this arrangement, and not on a chosen numeral system, that the third path stands.

#### What Follows from This

The consequence of the binarity of the act lies close at hand, and the whole rest of the chapter will be occupied with it. If one act of distinction is a binary choice—a choice between $A$ and $\neg A$—then every distinction is an answer to one question of the form “$A$ or $\neg A$?”: a question with two possible answers and no third. To perform $n$ distinctions is to answer $n$ such questions. And on this path a number will appear as *the count of binary questions* answered—the count of binary choices.

But before counting binary choices, it is worth naming what *one* such choice is. One answer to the question “$A$ or $\neg A$?” has a name—and this name came from the science of information. The next section shows that one binary choice is a *bit*, and that ToS arrives at the bit by its own path.

### Number as the Count of Binary Choices

*From the volume — [chapter 2.4, this section](<math/Volume/02 Natural Numbers/04 Binary Path Number as Count of Binary Choices.md#number-as-the-count-of-binary-choices>).*

#### From One Bit to Number

One act of distinction is one bit—one binary choice (§ 4.3). This is enough to take the main step of the binary path: to show that a natural number is the *count* of binary choices.

The move is simple and follows the model of the cardinal path. The cardinal path (Chapter II.2) counted acts of distinction as elements of a list: a number is the length of the list. The binary path counts acts of distinction as binary choices: a number is the count of binary choices made. The difference lies in *what* the act is taken as: on the cardinal path, as an indecomposable unit of a list; on the binary path, as one bit, one “yes or no.” What is counted, however, is one and the same: the performed acts.

#### A Number Is the Count of Bits

To perform a series of distinctions is to make a series of binary choices: the first, the second, the third. Each choice is one bit. The count of bits made is a natural number: one bit is one, two bits are two, three bits are three, and so on.

This can also be said through the record. To record the binary choices made is to write them out in a row—each with its own symbol, zero or one, according to which of the two sides is posited. The result is a *binary record*—a string of binary symbols. And on the binary path the natural number is *the length of this record*: the number of binary symbols in it, the number of positions. Three binary choices—a record of three symbols—the number three.

Let us stress that it is precisely the length. On the binary path the natural number is not the *value* of the binary record as a code—not the number that the record “denotes” in the binary numeral system. It is *the number of symbols* in the record, the length of the string of binary choice. The binary path counts choices; it does not interpret them as the digits of a code.

**On the formal status of the binary record.** 
Editorial precision is needed here about what the code already contains. The file `Binarity.v` contains the type `Side` (with the lemmas $L2$ / $L3$) and combinatorial lemmas about $2^K$. The layer of *binary records*—the definitions `Bit`, `BitString`, `bit_length`, `add_bit`, and the theorems about the length of a record and about positive binary counting—has now been built on top of it, in the separate file `BitString.v`. This is a direct transfer of the cardinal apparatus of Chapter II.2 to the type `Side`:

```coq
Definition Bit := Side.
Definition BitString := list Bit.
Definition bit_length (bs : BitString) : nat := length bs.

Definition add_bit (b : Bit) (bs : BitString) : BitString := b :: bs.

Lemma add_bit_increments_length : forall b bs,
  bit_length (add_bit b bs) = S (bit_length bs).
Proof. reflexivity. Qed.

Definition positive_bit_count (bs : BitString) : Prop :=
  (bit_length bs >= 1)%nat.

Lemma nonempty_positive_count :
  forall bs, bs <> [] -> positive_bit_count bs.
```

With this layer, “one bit is the first positive count” receives a direct anchor: the record `one_bit := [Marked]` with the lemma `one_bit_length` ($\texttt{bit\_length one\_bit} = 1$); and *the positivity of the count of every nonempty record* receives the lemma `nonempty_positive_count` (“a nonempty record has `bit_length` $\ge 1$”). The count here is taken from the side of the *record* (the predicate `positive_bit_count` on `BitString`) rather than indexed by a number; the number side (“for every $n \ge 1$ there is a record of length $n$”) is read off it directly and parallels the already proved `positive_nat_is_distinction_count` from `PrimalityOfOne.v`. The whole layer is 7 theorems, *without a single axiom*; the formal anchor of the binary path is now both the type `Side` with $L2$ / $L3$ and `BitString.v`, built on top of it.

#### The Fork: $K$ Binary Choices, Not $2^K$ Outcomes

Here the binary path passes a fork, and it is important to see which of the two directions it takes—because the second direction would lead aside rather than to the natural number series.

The binary choice is connected with the number two twice over, and these two connections are easily confused. On the one hand, there is the *count* of binary choices—how many bits have been made: $K$ bits. On the other hand, there is the *number of outcomes*—how many different strings of length $K$ can be composed of binary symbols: there are $2^K$ such strings. These are *different* quantities. With three bits, the count of choices is three, while the number of possible strings is $2^3$, that is, eight.

The binary path to the natural number series goes through the *first* quantity—through $K$, the count of binary choices made. It is $K$ that is the natural number of this path: three choices made—the number three. The quantity $2^K$—the number of outcomes—is *not* the number that the binary path extracts from the binary record. By itself, $2^K$ is of course also a natural number; the point is not that it is “not a number.” The point is that it answers a *different* question: “how many *distinguishable* strings of length $K$ are possible,” not “how many choices have been made.” This is a question about combinations, and ToS will take it up later, when building structures richer than the series out of natural numbers. Here, though, the path goes strictly through $K$: a number is the count of binary choices, not the number of their possible outcomes. In terms of E/R/R, this is the distinction between role and element: $K$ is a role-quantity, $2^K$ is the cardinality of another set (§ 4.8.2).

*On the binary path the natural number is the count of binary choices—the count of bits made, the length of the binary record. It is $K$—how many choices have been made—not $2^K$—how many strings they could yield. The path counts the choices themselves, not their possible outcomes.*

#### One Bit Is the First Positive Number

The binary path, like the two previous ones, begins with one—and the beginning here is exactly the same.

The least that the binary path *counts* is *one* binary choice: one distinction, one bit. The same care is needed here as on the cardinal path (Chapter II.2, § 2.3.3). One should distinguish the *technical length* of the empty record from the *positive count* of choices made. The empty binary record—a record without a single bit—exists as a full-fledged object of the formal theory of lists, and its length is $0$: counting the empty record legitimately ends in zero. But the positive binary count—the count of binary choices *made*—begins with one bit: with the first binary choice made. Zero here is neither the first bit nor a positive count; it is the technical length of the empty record—a boundary, not the first number of counting. The first thing that the binary path counts as *made* is one binary choice, and *one* corresponds to it: the first positive number of the binary path.

Here the binary path converges with the cardinal and the hierarchical paths at the same point at which those converged with each other. The cardinal path began the series with one—with the first performed act (Chapter II.1, § 1.2). The hierarchical path began with one—with the base level (Chapter II.3, § 3.3.5). The binary path begins with one—with the first binary choice made. Here, too, zero is not the first number of counting: “zero bits” is the technical length of the empty record, not the first positive binary count. The primacy of one is confirmed from a third, independent side.

A natural number is the count of binary choices, and its counting begins with one. It remains to show how the growth of the binary record generates the whole natural number series. This is the subject of the next section.

### The Binary Record Generates the Series

*From the volume — [chapter 2.4, this section](<math/Volume/02 Natural Numbers/04 Binary Path Number as Count of Binary Choices.md#the-binary-record-generates-the-series>).*

#### From Number to Series

A natural number is the count of binary choices—the length of a binary record (§ 4.4). This was established, so to speak, for a single number: a given record corresponds to a given number. Now we must show that the binary path gives *the whole series*, not separate numbers—that the growth of the binary record generates $1, 2, 3, …$ in full.

The move here is the same as the one the two previous paths made. The cardinal path generated the series by appending a distinction to a list; the hierarchical, by stacking a level. The binary path generates the series by *adding a bit*—one more binary choice to those already made.

#### To Add a Bit Is to Pass to the Next Number

Suppose some number of binary choices has been made—there is a binary record of some length, and some natural number corresponds to it. Let us make one more binary choice—one more distinction, one more bit. The record has become one symbol longer.

What did this give the number? The length of the record increased by one: where there were $K$ symbols, there are now $K + 1$. And since a number is the length of the record (§ 4.4), adding one bit has increased the number by exactly one. To add a bit is to pass from a number to *the one following it*.

Adding a bit, then, is the operation of succession. What on the cardinal path was the appending of a distinction to a list, and on the hierarchical path the stacking of a level, is on the binary path *the lengthening of the binary record by one symbol*. Three operations, and all three are one operation of succession `S`, taken in three forms: `S` is “one more distinction in the list,” “one more level over a level,” “one more bit in the record.” On the binary path `S` is the adding of a bit.

It is worth specifying on which side the bit is added. For the *length* of the record this is immaterial: whether the new bit is added on the left (`b :: bs`, at the head) or on the right (`bs ++ [b]`, at the end), the length increases by exactly one in both cases—and it is precisely the length that the binary path needs. For the record *as a string of symbols*, by contrast, the side of addition is essential, and there are two natural readings here: if the record is read *chronologically*—the first choice, the second, the third from left to right—the new bit is conveniently added *on the right*, at the end; if the record is read as a *stack* of choices made, the new bit is added *on the left*, at the head, and the head holds the last choice made. The binary path to the natural number series rests on length and is therefore indifferent to the side of addition; but it is useful to name the side explicitly, so that the order of symbols in the record does not remain ambiguous.

#### Growing the Record Generates the Series

Now the generation of the series is fully visible. We begin with the least—with one binary choice, a one-symbol record; one corresponds to it. We add a bit—a two-symbol record, the number two. We add another bit—a three-symbol record, the number three. Each addition of a bit lengthens the record by a symbol and increases the number by one; each length reached is the next natural number. The growth of the binary record, begun from a one-symbol record and continued without bound, generates the whole natural number series:

$$
[ \square ] \;\xrightarrow{\;+ \text{bit}\;}\;
[ \square \square ] \;\xrightarrow{\;+ \text{bit}\;}\;
[ \square \square \square ] \;\xrightarrow{\;+ \text{bit}\;}\;
\cdots
$$

$$
1 \;\xrightarrow{\;+1\;}\; 2 \;\xrightarrow{\;+1\;}\;
3 \;\xrightarrow{\;+1\;}\; \cdots
$$

Two lines, one motion. The growth of the binary record and counting along the natural number series are one and the same generation, written in two forms.

#### The Third Manifestation of One Structure

Here the binary path arrives at the same place as the two previous paths—and it is worth naming exactly where.

The natural number series is arranged from two things: there is an initial element—one—and there is an operation of succession that generates the next number from each number (Chapter II.2, § 2.5; Chapter II.3, § 3.4). All three paths traversed gave exactly this arrangement, differing only in what the initial element and the operation of succession turned out to be on each. On the cardinal path: the initial element is the first distinction in the list, the operation of succession is the appending of a distinction. On the hierarchical path: the initial element is the base level, the operation of succession is the stacking of a level. On the binary path: the initial element is the first bit, the operation of succession is the adding of a bit.

Three paths—three manifestations of one and the same structure: an initial element plus an operation of succession. The binary path builds neither a *different* series nor a series arranged *differently*—it shows the same structure of the natural number series once more, in its third embodiment. In the E/R/R analysis (§ 4.8.2) this is one role structure of number on a third bearer.

*The growth of the binary record generates the natural number series: begun from a one-symbol record (to which one corresponds) and continued by adding bits (each addition increases the length, and with it the number, by one), it gives length after length—number after number. Adding a bit is the operation of succession `S`, taken on the binary path. This is the third manifestation of one structure of the natural number series—an initial element and an operation of succession.*

#### The Infinity of the Series of Binary Lengths

About the infinity of the series generated by the growth of the record one must say the same as Chapters II.2 and II.3 said about the infinity of the natural number series—and on the same grounds.

The growth of the record is unbounded: one more bit can be added to every binary record—one more binary choice can be made. There is no *last* record beyond which nothing could be added. But the unboundedness of growth is not the presence of a *completed collection of all binary records at once*. By the principle $P4$—the principle of Finite Actuality (Chapter II.2, § 2.7)—what is actual at every stage is only a finite record of finite length; the series of binary lengths is infinite *potentially*—as the unbounded continuability of growth, not as a ready collection of all lengths.

Here the binary path arrives at the same place as the cardinal and the hierarchical paths, and this is one and the same limitation, seen from a third side. The natural number series is the inexhaustible possibility of adding a bit, not the exhausted result of such adding. The binary path adds nothing new to the infinity of the natural number series; it confirms from a third side that the series is infinite potentially, by $P4$.

The natural number series has been generated a third time—by the growth of the binary record. It remains to compare the three paths traversed and to see that they gave one series. This is the subject of the next section.

**Formalization of the subtopic:** [[math/db/src/foundation/Binarity.v.md|Binarity.v]] · [[math/db/src/foundation/BitString.v.md|BitString.v]] · [[math/db/src/foundation/BitStringCount.v.md|BitStringCount.v]] · [[math/db/src/foundation/Distinction.v.md|Distinction.v]] · [[math/db/src/foundation/DistinctionSideRole.v.md|DistinctionSideRole.v]] · [[math/db/src/foundation/PrimalityOfOne.v.md|PrimalityOfOne.v]]

## The structural path: number as a position

### The Fourth Path

*From the volume — [chapter 2.5, this section](<math/Volume/02 Natural Numbers/05 Structural Path Number as Position in a System.md#the-fourth-path>).*

#### Where the Three Paths Traversed Looked

Part II has traversed three paths to the natural number series. The cardinal path (Chapter II.2) obtained the series from the repeatability of the act of distinction: a number is the length of a list of distinctions. The hierarchical path (Chapter II.3) obtained the same series from the Law of Order: a number is a level. The binary path (Chapter II.4) obtained it from the binarity of the act: a number is the count of binary choices. Three paths have been carried to the end, and all three arrived at one series.

Before opening the fourth and last path, it is worth noting what the three traversed paths had in common—because the fourth path will depart from this common ground.

All three paths looked at *distinctions*. The cardinal path counted them in a list; the hierarchical placed them on rungs; the binary looked closely inside a single act of distinction. What changed was *how* a path took distinction—as an element of a list, as a rung, as a binary choice—but the object of the gaze was each time distinction: a single act or a series of acts. What distinctions *form* once they have come together, none of the three paths asked.

#### Where the Fourth Path Looks

The fourth path looks at the *system*.

Distinctions do not remain a scattering. Coming together, they form a *system*—a determinate whole that has its own order, its own places, its own arrangement. Part I showed this: everything determinate is an E/R/R system—a collection of elements bearing roles according to rules (Chapter I.4). The first three paths looked at distinctions as material; the fourth looks at what has *formed* from this material—at the system taken as a whole.

And it asks: how is a system arranged? Not “how many distinctions are in it” and not “on what rung are they,” but what it means *to be a system*. The answer, which will be obtained in § 5.2 from the laws $L5$ and $L4$, is this: to be a system is to be *an ordered collection of distinguishable places*. Every system has places, and these places are ordered: the first, the second, the third. From this arrangement—from the series of places of every system—the fourth path to the natural number series will unfold: number as a *position* in a system, as a place in a structure.

#### How the Fourth Path Differs from the First Three

The difference of starting points is worth naming directly, for the independence of the fourth path rests on it.

The first three paths took a distinction—single or in a series—and derived number from it. The fourth path takes the *system* and derives number from its arrangement. The list of distinctions, the hierarchy of levels, the binarity of the act—none of these takes part in the fourth path as an initial premise; it starts from something else—from what it means to be a determinate whole. This is a fourth independent derivation: it does not rest on the first three and is not derived from them.

#### What Lies Ahead in the Chapter

The chapter will traverse the structural path and then bring all four together. First we establish what a system is: that to be a system is to be an ordered collection of distinguishable places, and this will be established from the laws $L5$ and $L4$ (§ 5.2). Then we show that a place in a system is a number: a position (§ 5.3). Next, that the series of positions of every system is the natural number series (§ 5.4). After this the fourth path will also be traversed from the side of motion: a system does not only *have* places—it *counts*, it measures itself by number, and E/R/R as a process will show this (§ 5.5). Then all four paths will be compared: four paths, one series (§ 5.6). It will be shown that here, too, induction is not an axiom (§ 5.7). And the chapter—and with it the whole of Part II—will conclude with a synthesis: the four paths will be brought together, and the common thing owing to which they converge on one series will be named (§ 5.8).

*The structural path is the fourth and last path of ToS to the natural number series. The first three paths looked at distinctions—as a list, as rungs, as a binary choice. The fourth looks at the system that distinctions form, taken as a whole: its starting point is the arrangement of a system as a system. From this arrangement number will unfold as a position in a system.*

### Structure Is Ordered Distinguishable Places

*From the volume — [chapter 2.5, this section](<math/Volume/02 Natural Numbers/05 Structural Path Number as Position in a System.md#structure-is-ordered-distinguishable-places>).*

#### What Is to Be Established

The fourth path stands on one ground: on what a system is. If it is clear what it means to be a system, everything further will unfold from this; and if it is unclear, the path will not stand either. Therefore we must begin with the arrangement of a system—and establish it by derivation from the laws established in Part I rather than by description.

The statement to be grounded is this: *to be a system is to be an ordered collection of distinguishable places*. This statement has two components—“distinguishable places” and “ordered”—and each rests on its own law: the distinguishability of places is given by the law $L4$, the ordering by the law $L5$.

#### The Law $L4$: Places Are Distinguishable

Let us state $L4$ as it is understood in Chapter I.3. The Law of Sufficient Reason is the statement that everything determinate has a ground for being precisely what it is. Chapter I.3 showed the special position of $L4$: it is a *meta-law*—it works over $L1$, $L2$, $L3$ as the very action of Logic in which the determinate becomes *grounded*. Applied to a system, $L4$ means: every element of a system has a ground for being in it—for having a *role*. An element without a role, without a ground for being there, is indistinguishable from what is not in the system (Chapter I.4).

Let us apply this to the places of a system. A place in a system is a place *for a role*: it is a place precisely because something on it bears a definite role. Precision is needed here about what exactly $L4$ gives. The law $L4$ requires every *occupied* place to be *role-grounded*—the element standing on it must have a ground-role; an element without a role, without a ground for being there, is indistinguishable from what is not in the system (Chapter I.4). This is what $L4$ *proves*: every occupied place has a role grounding. What $L4$ does *not* give by itself is that *different* places necessarily have *different* roles: two places can bear similar or even one and the same role. Therefore the distinguishability of places in the strict sense is not provided by $L4$ alone. $L4$ gives that every occupied place is role-grounded—it stands in the system for a reason; the *distinguishability* of places as different ones is supplied by the link of $L4$ with $L5$: even if two positions bear similar roles, they are distinguishable as *different positions of the order*. The law $L4$, by requiring a role ground for every occupied place, keeps the places of a system from being an indifferent homogeneous mass; but that each place is *this* place and not another is finally provided by $L5$—the order to which the chapter turns next.

#### The Law $L5$: Places Are Ordered

Let us state $L5$ in its formulation from Chapter I.3. The Law of Order is the statement that every determinacy carries order and hierarchy; its vertical side is the hierarchy of levels, its horizontal side is sequence. Applied to a system, $L5$ means: the places of a system are *ordered*—they stand in the relation “before—after,” “above—below”—rather than being heaped together as equals.

Let us apply this to the places of a system. The places that $L4$ made distinguishable, $L5$ arranges into an *order*: among them there is a first, there is the one following it, there is the one following that. The places of a system are a *series*—an ordered sequence of them—not a scattering of distinguishable points. The law $L5$, by requiring order of every determinacy, thereby orders the places of a system.

#### Structure *Is* Ordered Distinguishable Places

Let us put the two conclusions together. By $L4$, every occupied place of a system is role-grounded—the element standing on it has a ground-role. By $L5$, the places are ordered—they stand in a series, and are therefore distinguishable as different positions of the order. Role-grounded and ordered places are precisely what a system consists of.

This must be said precisely, otherwise the fourth path will be misunderstood. One might think that first there is a system—some ready whole—and then the laws $L4$ and $L5$ *bring* distinguishability and order *into* it, as furnishings are brought into a finished house. This is not so. $L4$ and $L5$ *constitute* the system; they are not *added* to it. There is no system *before* order that would then be ordered: to be an ordered collection of distinguishable places is *to be* a system, and “to be a system” means nothing beyond this. Remove the order and the distinguishability of places, and there will remain no system to which they were previously applied; nothing will remain, for the system *is* them.

Therefore it is right to say “a system *is* ordered distinguishable places,” not “a system *has* ordered distinguishable places.” Structure is the very order of distinguishable places, not a container of order. This distinction is essential for the whole path: the fourth path derives number from what a system *is*, not from something that the system *adds* to itself.

*To be a system is to be an ordered collection of distinguishable places. The role grounding of every occupied place is given by the law $L4$: the element standing on a place has a ground-role. The ordering—and thereby the distinguishability of places as different positions of the order—is given by the law $L5$: the places stand in a series. And these laws are not brought into a ready system—they constitute it: structure does not *have* ordered distinguishable places, it *is* them. This is the ground of the fourth path.*

#### What Follows from This

The consequence of the arrangement of a system lies close at hand, and the rest of the chapter will be occupied with it. If a system is an ordered collection of distinguishable places, then every system has a *series of places*: the first place, the second, the third. And this series is neither brought in nor chosen: it is the very form of structuredness, that without which a system is not a system.

It remains to show that a place in this series is a natural number—that the series of places of every system is the natural number series. To this—through the concept of position—the chapter turns in the next section.

### Position as Number

*From the volume — [chapter 2.5, this section](<math/Volume/02 Natural Numbers/05 Structural Path Number as Position in a System.md#position-as-number>).*

#### A Place in the Series Is a Position

Every system has a series of places: the places are distinguishable and ordered (§ 5.2). This is enough to take the main step of the fourth path—to show that a place in this series is a natural number.

Let us call a place in the ordered series of places a *position*. A position is neither the place itself nor what stands on the place; a position is *which in order* this place is in the series. The first place occupies the first position, the place after it the second, the next one the third. A position answers the question “at which place in order?”—and the answer is the indication of the place in the sequence.

#### A Position Is a Natural Number

A position is a natural number. The first position is one, the second is two, the third is three. The series of positions of every system—the first, the second, the third, and so on—is exactly the natural number series.

ToS fixes this in the arrangement of a structured system. A system taken from the side of its places is a *structured system*—a system in which each place is assigned what stands on it. ToS sets this assignment as a function of *position*: a position is assigned the element occupying it.[^25] And the type of position in this assignment is `nat`—the type of natural numbers. A position in a system *is* a natural number.

#### The Circle Removed

Here the fourth path passes a place that requires special clarity. One could object as follows. The path promised to derive the natural number—and arrived at the claim that a position “is `nat`,” a natural number. Is this not a derivation of number from number? Has it not simply been said that a natural number is a natural number—and has the whole path not turned out to be a circle?

The objection is answered, and seeing exactly how is important for the whole path.

There would be a circle if `nat` stood at the *beginning* of the path—if the fourth path *started* from the claim that a system has positions numbered by natural numbers. Then the natural number series would be a premise, and its “derivation” would be empty. But the path does not start from this. It starts from the laws $L4$ and $L5$—from the fact that every system is an ordered collection of distinguishable places (§ 5.2). This is the premise of the path, and there are no natural numbers in it: neither $L4$ nor $L5$ speaks of numbers. From this premise the path *derives*: since the places are distinguishable and ordered, the system has a series of places; since there is a series of places, there is also a position—which in order; and the series of positions is the natural number series. The natural number stands at the *end* of the derivation, not at the beginning.

That in the ToS repository the type `Position` is defined directly as `nat` is not a premise of the path, but neither is it a machine derivation of the natural number series. Precision is needed here. In Rocq the entry `Position := nat` of course *uses* the already available type `nat`—a type given by the language. Therefore the machine formalization neither *creates* the natural number series anew nor *derives* it from $L4$ and $L5$ as a theorem. It *fixes* the reading chosen by ToS: the positionality of a system has the same form as the natural number series and can therefore be written through `nat`. Two layers must be kept apart here. The ontological derivation—from $L4$ and $L5$, which contain no numbers—explains *why* such an entry is meaningful: the series of positions is, by its arrangement, the natural number series. The technical entry `Position := nat` *makes use* of this: it takes the ready `nat` and thereby makes position convenient for further proofs. To read `Position := nat` as a *premise* of the path would be to confuse a convenient entry with a ground; to read it as a *machine derivation* of `nat` from the system would be to attribute to the code more than it contains. The right reading lies in between: the derivation grounds, the technical entry fixes, and the formal entry comes *after* the derivation, not *instead of* it.

*A position—a place in the ordered series of places of a system—is a natural number. This is not a circle: the path starts from the laws $L4$ and $L5$, which contain no numbers, and *derives* the series of positions as the natural number series. That the formalization sets the type of position as `nat` is neither a premise of the derivation nor a machine derivation of `nat` from the system, but a technical entry that makes use of the ready `nat`; the derivation explains why such an entry is meaningful.*

#### What the Position Has Given

The fourth path has obtained its number. On the cardinal path a number was the length of a list, on the hierarchical a level, on the binary the count of bits; on the structural path a number is a *position*—a place in the ordered series of places of a system.

And it is worth noting what makes this number distinctive among the four. The first three paths counted something *outside* a ready system: acts of distinction, the rungs of their hierarchy, binary choices. The fourth path found number *inside* the system—as its own arrangement: every system already carries a series of positions within itself, for it is ordered distinguishable places. On the structural path number does not come to the system from outside—it is the very form in which a system is a system.

It remains to show that the series of positions is the whole natural number series—with a beginning, with an operation of succession, without an end. This is the subject of the next section.

### The Series of Positions Is the Natural Number Series

*From the volume — [chapter 2.5, this section](<math/Volume/02 Natural Numbers/05 Structural Path Number as Position in a System.md#the-series-of-positions-is-the-natural-number-series>).*

#### From Position to Series

A position is a natural number (§ 5.3). This was established for a single position: a given place in the series corresponds to a given number. Now we must show that the structural path gives *the whole series*, not separate numbers—that the series of positions of every system is the natural number series in full, with a beginning, with an operation of succession, without an end.

The natural number series is arranged from two things: there is an initial element, and there is an operation of succession that generates the next number from each number (Chapter II.2, § 2.5; Chapter II.3, § 3.4). Let us show that the series of positions carries exactly this arrangement.

#### The First Position Is the Beginning

The series of positions has a beginning—the *first* position. More precisely: every *nonempty* system whose places form an ordered series has a first place—and the first position corresponds to it.

This follows from the arrangement of the system. The places of a nonempty system are ordered (§ 5.2): they stand in the relation “before—after.” And since a nonempty series of places is ordered, among its places there is a *first*—the one before which there are no places in the system. Were the series of places without a first place, every place would be preceded by another, and another, without limit—but then the system would have no beginning either, nothing with which it begins as an ordered whole. An ordered nonempty collection of places has a first place; the first position corresponds to the first place.

A caveat about the formal side is needed here. In the current Rocq code the type `Position` is set as `nat`, and the field `ss_assignment` is a *partial* function: it may return `None` for every position (an empty system) or be occupied only on a sparse set of positions. Therefore “the first position” does not follow from `StructuredSystem` automatically—it requires that the system be nonempty and that its occupied positions form an ordered initial series. The present chapter speaks precisely of such a—*normalized*—representation of a system: one in which the occupied places go in a row, the first, the second, the third. The more general partial function `Position -> option Element` of the current code does not impose normalization; it can be added as a separate condition.[^26]

And the first position is *one*, not zero. Two layers must be separated here—exactly as in Chapter II.3 when `level_depth` and `level_to_nat` were separated. Technically, since `Position` is set as `nat` in the Rocq code, *zero-based* indexing is possible: the first technical index is $0$. This is an index numbering, convenient for the formal record. The ToS positional *number* that interests the present chapter is *shifted*: the number $1$ corresponds to the first position that is present, $2$ to the second, and so on. The connection of the two numberings is simple: the ToS number of a position is the technical index plus one—which can be written by the function `pos_number p := S p` (then `pos_number 0 = 1`, `pos_number 1 = 2`).[^27] Ontologically, however, the first position is one because the first place of a system is a place that is *present*, an occupied one: something on it bears a role. A “zeroth position” in the ToS sense would mean a place that does not exist—the absence of a place; but the first place of a system is a place that is present, and therefore one corresponds to it. Here the structural path converges with the three traversed: just as the first act of distinction, the base level, and the first bit are one, not zero (§ 1.2; § 3.3.5; § 4.4.4), so the first position of a system is one. The primacy of one is confirmed from a fourth and last side.

#### The Next Position Is the Operation of Succession

The series of positions has an operation of succession—the passage to the *next* position.

This too follows from the arrangement of the system, but it requires precision regarding $P4$. The places are ordered: after every place except the *last* there stands a next place—the one that comes after it in the order “before—after.” The passage from a place to the one following it is the passage from a position to the next position: from the first to the second, from the second to the third. And this passage increases the number of the position by exactly one—the next position is the position greater by one.

Three things must be distinguished here, otherwise what has been said would come into contradiction with the principle $P4$ (Finite Actuality, Chapter II.2, § 2.7). In a *concrete finite* system the passage to the next position is defined *up to the last* actual position: a finite series of places has a last place, and after it there is no next place in this system. In the *open scheme* of extensible systems the next position can always be *conceived*—the series of places can be continued by adding another place. And in the natural number series *as a form*, every number has a next one. Strictly speaking, the operation of succession belongs to the *general form* of the positional series—the form that a concrete finite system actualizes only up to its last place—rather than to each completed finite system as an actual passage. This is the same potential understanding of the series as on the three previous paths: the series of positions is unbounded *potentially*, as the continuability of the scheme, not as a completed infinite system.

The passage to the next position, then, is the operation of succession. What on the cardinal path was the appending of a distinction to a list, on the hierarchical path the stacking of a level, and on the binary path the adding of a bit, is on the structural path *the passage to the next place of the positional series*. Four operations, and all four are one operation of succession `S`, taken in four forms. On the structural path `S` is the passage to the next position—an operation that belongs to the form of the positional series.

#### The Series of Positions Is the Natural Number Series

Let us put both components together. The series of positions has a beginning—the first position, to which one corresponds. The series of positions has an operation of succession—the passage to the next position, which increases the number by one. An initial element plus an operation of succession is precisely the arrangement of the natural number series (§ 5.4.1). The same precision is needed here as above. The *form* of the series of positions is the natural number series: positionality as such—a beginning and the passage to the next—has exactly the arrangement of $ℕ$. But a *concrete* system actualizes not this whole series but only a fragment of it: the occupied places of a finite system form a finite initial segment $1, 2, …, n$, and in the general case the partial function `ss_assignment` may also set another, sparse assignment. Therefore the exact formula is this: the *positional form* of a system is the natural number series—the type of positions has the arrangement of $ℕ$; a concrete system, by contrast, actualizes a finite initial fragment of this form or some other partial assignment of positions. Not “the series of positions of every system is the whole of $ℕ$,” but “the form of positionality is $ℕ$, and every system actualizes a fragment of it.”

This can also be presented by generation—the generation of the *form* itself. We begin with the first position—one corresponds to it. We pass to the next position—two. We pass on again—three. Each passage to the next place gives the next position, the next natural number; the positional form, unfolded by the passage from place to place, has the arrangement of the whole natural number series:

$$
\text{pos.}_1 \;\xrightarrow{\;\text{next}\;}\;
\text{pos.}_2 \;\xrightarrow{\;\text{next}\;}\;
\text{pos.}_3 \;\xrightarrow{\;\text{next}\;}\;
\cdots
$$

$$
1 \;\xrightarrow{\;+1\;}\; 2 \;\xrightarrow{\;+1\;}\;
3 \;\xrightarrow{\;+1\;}\; \cdots
$$

Two lines, one motion. The unfolding of the positional form and counting along the natural number series are one and the same generation.

ToS fixes the ordering of positions formally. The law $L5$ holds in a structured system: one and the same element stands on a single position, and the positions are arranged in order.[^28] The series of positions is a series precisely because it carries order; and an ordered form with a beginning and an operation of succession is the natural number series.

*The positional form of every system is the natural number series. It has a beginning—the first position, to which one corresponds; it has an operation of succession—the passage to the next place, which increases the number by one. A concrete system actualizes a fragment of this form. This is the fourth manifestation of one structure of the natural number series—an initial element and an operation of succession.*

#### The Fourth Manifestation of One Structure

Here the structural path arrives at the same place as the three previous paths.

The natural number series is arranged from an initial element and an operation of succession. All four paths gave exactly this arrangement, differing only in what the initial element and the operation of succession turned out to be on each. On the cardinal path: the first distinction in the list and the appending of a distinction. On the hierarchical: the base level and stacking. On the binary: the first bit and the adding of a bit. On the structural: the first position and the passage to the next place. Four paths—four manifestations of one structure.

The structural path builds neither a *different* series nor a series arranged *differently*. It shows the same structure of the natural number series—an initial element plus an operation of succession—in its fourth and last embodiment. In the E/R/R analysis (§ 5.8.2) this is one role structure of number on a fourth and last bearer.

The natural number series has been generated a fourth time—by the unfolding of the series of positions. It remains to traverse the structural path from the side of motion as well—to see the system that counts—and then to compare all four paths. The chapter turns to the first of these in the next section.

### The System That Counts Itself

*From the volume — [chapter 2.5, this section](<math/Volume/02 Natural Numbers/05 Structural Path Number as Position in a System.md#the-system-that-counts-itself>).*

#### Two Sides of the Structural Path

So far the structural path has taken the system *at rest*: as a ready whole that has ordered distinguishable places, and it has counted these places—the positions (§ 5.2–5.4). This is one side of the path, the static one. But an E/R/R system has another side as well. Part I showed that E/R/R is a *process*, not a frozen triple: the rules determine the roles, and the roles are distributed among the elements (Chapter I.4). A system can be taken in action as well as at rest.

Taken in action, the system reveals one more relation to number, and it deserves to be named separately. A system does not only *have* places that can be counted from outside. A system *counts by itself*: its own action is, among other things, counting. Number turns out to be not only *what* is counted in a system but also *that by which* the system measures itself.

#### The E/R/R Process Produces a Measure

Let us take the E/R/R system as a process. ToS describes its direction strictly: *rules—roles—elements*. First there are the rules of the system; the rules determine the *roles*—the places in the system that are to be occupied, each with a requirement that the occupant must meet; and only then are *elements* selected for the roles—those that satisfy the requirement of the role. What is primary is the role, not the element: an element enters the system insofar as there is a role for which it fits, not on its own account. This is the work of the law $L4$: an element has a *ground* for being in the system, and this ground is its correspondence to the requirement of the role.[^29]

Number takes part in this selection at every step. To determine whether an element meets the requirement of a role, the system *measures* its correspondence—assigns to it a measure of how far it satisfies the requirement. This measure is a number: to an element corresponds its *weight*, expressed by a natural number, and the weight is composed of partial evaluations of correspondence, which are numerical too. It is by weight that it is decided whether the element takes the role or not. And where a role admits many and one must be chosen—the first among those that fit—the resolution also proceeds by number: by the order of the candidate positions.[^30] Without number this selection could not proceed: the system could neither measure an element’s correspondence to a requirement, nor compare two correspondences, nor choose one of those that fit.

#### Number as the Self-Measure of the System

What has been said can be reduced to one thing. An E/R/R system, in acting, *measures*—and the measure it uses is a natural number. Number is the *self-measure* of the system: that by which the system measures the correspondence of an element to the requirement of a role. To be a system in action—to select for roles the elements that meet their requirements—the system is compelled to count.

And it is worth seeing in what sense the static and the dynamic sides converge in *one* natural number series—and in what sense they do not. In § 5.3–5.4 number was a *place* in the system—a position in the series of places; here number is a *measure of correspondence*, the weight by which an element comes to occupy a place. Position and weight are *not* literally one and the same value: position answers the question “*where*?”—on which place of the series the element stands; weight answers the question “*how far does it correspond*?”—what the measure of the element’s right to take the role is. These are two different system functions, and formally they are two different uses of `nat`: `Position` in one file, `ent_weight` in another. The unity of position and weight lies in the fact that both functions of the system use *one and the same numerical form*—the natural number series—not in their being one value. One syntax of the natural number—two system roles: place and measure. The static side (the system has a series of place-roles) and the dynamic side (the system measures correspondence in order to fill these places) converge in one *form* of number, not in one *number*—in the same natural number series, read once as the order of places and once as the measure of correspondence.

*An E/R/R system taken in action does not only have places that can be counted—it counts by itself: in selecting elements for roles, it measures the correspondence of each element to the requirement of the role, and this measure is a natural number. Number is the self-measure of the system. Position and weight are two system functions (place and measure), not one value; they are united in using one numerical form—one natural number series.*

#### What the Structural Path Needs the Dynamic Side For

The dynamic side adds something essential to the structural path, and it is worth naming exactly what.

The static side (§ 5.2–5.4) showed that every system *has* a series of positions. This could leave the impression that number is something external for a system: the series of places exists, but the system itself seems indifferent to it, and someone from outside counts the places. The dynamic side removes this impression. The system is not indifferent to number: it *counts by itself*, number is its own action. The natural number series does not lie beside the system as something that could be applied to it—it works *inside* the system as that by which the system arranges itself.

With this the structural path completes Part II in substance. The first three paths showed that the natural number series can be *obtained* from distinction—by different roads. The fourth path showed more: that the natural number series is not only obtainable but also *works*—that every system carries it within itself and acts by it. Number has turned out to be the form in which a system is and acts, not a result that the system produces and leaves behind.

The structural path has been traversed—both from the side of rest and from the side of motion. It remains to compare all four paths and to bring them together. The chapter turns to the comparison in the next section.

**Formalization of the subtopic:** [[math/db/src/foundation/ERRProcess.v.md|ERRProcess.v]] · [[math/db/src/foundation/L5_NatFromHierarchy.v.md|L5_NatFromHierarchy.v]] · [[math/db/src/foundation/StatusFromERR.v.md|StatusFromERR.v]] · [[math/db/src/foundation/StructuralPath.v.md|StructuralPath.v]] · [[math/db/src/Roles.v.md|Roles.v]] · [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]]

## Induction: four justifications

### Where Induction Comes From

*From the volume — [chapter 2.2, this section](<math/Volume/02 Natural Numbers/02 Counting as Length of a List of Distinctions.md#where-induction-comes-from>).*

#### Induction as the Support of the Previous Section

The proof of the realizability of every number (§ 2.5.3) had a definite form: a beginning (one is realizable) and a preserved passage (the realizability of $n$ implies the realizability of $n + 1$). From these two a conclusion about *every* $n \ge 1$ was obtained. This form of reasoning, a beginning plus a passage yielding a conclusion about the whole series, is *mathematical induction*.

In mathematics induction is usually introduced as an *axiom*, one of the Peano axioms, accepted without derivation. The present section shows that in ToS matters stand differently: here induction *grows out of* the arrangement of counting, out of the repeatability of the act of distinction, rather than being postulated. This does not mean that ToS “proves the Peano axiom”: the point is a different one, namely that in ToS the induction principle need not be introduced as a separate postulate, for it is already contained in the way the number series is built.

#### What Induction Asserts

Let us recall the form of the induction principle without reproducing its schoolbook presentation. The principle says: for some property to hold for *every* natural number, two things suffice: that it hold for the *first* number (the base), and that its holding for $n$ imply its holding for $n + 1$ (the step). The base and the step together entail the conclusion: the property holds for the whole series.

The force of the principle lies in this “together entail.” The base is one; the step is one; yet the conclusion concerns an infinite series of numbers. Where do two finite premises get power over the whole series? In the axiomatic presentation there is no answer: induction is *postulated*, and asking why it holds is not done. ToS answers this question.

#### Induction Is the Form of the Repeatable Act

The answer of ToS is simple and consists in seeing that induction is not brought into the number series from outside: it is the *verbal record of how the series is arranged*.

The number series in ToS is not given ready-made (§ 2.5.4). It is *built*, by repetition of the act of distinction (§ 2.1). This construction has exactly two components and no others. The first: there is the *first* act, one (§ 1.2). The second: every performed act is *repeatable*; after it one more can be performed, and this is the passage from $n$ to $n + 1$ (§ 2.5.2, `succ_is_new_distinction`). The first act and repeatability: that is all the series is made of.

Let us compare this with the induction principle. The base of induction: the property holds for the first number. The first component of the construction: there is a first act. The step of induction: holding for $n$ implies holding for $n + 1$. The second component of the construction: the act is repeatable; after $n$, $n + 1$ is performed. *The base of induction answers to the first act; the step of induction answers to the repeatability of the act.* This is one and the same thing expressed in two ways, not a resemblance and not an analogy: induction says about the construction of the series the same thing that ToS says about it when analyzing the repetition of the act.

*The induction principle is not brought into the number series from outside. The base of induction is the first act of distinction; the step of induction is the repeatability of the act. Induction is the verbal record of that very construction of the series by repetition of the act which ToS has been tracing since § 2.1. That is why in ToS induction is not an axiom: it is contained in the arrangement of counting.*

A caveat about the formal layer is necessary here; otherwise what has been said may be understood more strongly than it is. The machine proof of the theorem `positive_nat_is_distinction_count` (§ 2.5.3) uses *standard induction on* `nat`, the tactic `induction`, which relies on the induction principle for the type `nat` built into Rocq. That is, in the formal layer ToS does *not* derive the induction principle itself from `Distinction`: the induction principle for `nat` is taken ready-made together with the type `nat`. The machine theorem shows something else: that *under* standard induction on `nat` the realizability of positive numbers through lists of distinctions is preserved at every step. The ontological explanation of the present section answers a substantive question, not a formal one: *why* precisely the inductive form, base plus preserved step, corresponds to the arrangement of counting in ToS. The answer (induction is the record of the construction of the series by repetition of the act) remains in force as the ontological justification of the *applicability* of the inductive form; it neither is nor claims to be a formal derivation of the induction principle from the act of distinction. The formal layer uses induction on `nat`; the ontological layer explains why this form is appropriate here.

#### Why Two Premises Have Power over the Whole Series

Now the question of § 2.6.2 receives an answer too: where do the base and the step, two finite premises, get power over the whole infinite series?

This power comes from the same place as the series itself. The series is nothing other than the first act, repeated, and repeated again, and so on (§ 2.5.3). Every number of the series is *reached* from one by a finite number of repetitions; otherwise it would not be in the series. And the base and the step are exactly the first act and one repetition. Therefore what holds for the base (for the first act) and is preserved by the step (by one repetition) is preserved along every finite chain of repetitions as well, that is, it holds for every number reached. The base and the step have power over the whole series because *the whole series consists* of applications of the base and the step, not because of some special might of the principle. Induction “reaches” every number exactly as the construction itself reaches it (§ 2.5.3): step by step, and each number is reached in a finite number of steps.

It is also clear what induction does *not* give, and this matters for § 2.7. Induction allows a conclusion about *every* number of the series, for every number is reachable by a finite chain. It neither gives nor presupposes a *completed* traversal of the whole series at once: the conclusion “for every $n$” is obtained not by going through the infinite series to the end but by the fact that *for any presented* $n$ a finite chain base–step–…–step leads to it. Induction works “on request, for each,” not “at once, for all.” This distinction is the same as in § 2.5.4 (“every number, but not all at once”), and it leads directly to the principle $P4$.

#### Induction and the Formal Record

It is worth saying how what has been said relates to the formal side of the matter.

In Rocq the natural numbers are the type `nat`, and the induction principle for it is available as `nat_ind`; it is part of the arrangement of the inductive type. It may seem that induction in ToS is thereby *accepted* together with the type `nat` after all, not derived. But this is a confusion of two layers, already distinguished in § 1.4 and § 2.3.3.

On the layer of the formal record, induction is indeed given together with the inductive type `nat`: that is how Rocq is arranged. On the layer of the ontology of ToS the question is different: not “is the principle available in Rocq” but “*why* does it hold, what in the subject matter itself answers to it.” And the answer has been given above: induction holds because the number series is built by repetition of the act, and the base and the step are the first act and a repetition. Rocq provides induction as a ready instrument; ToS *explains* why this instrument is applicable, why the number series is such that induction over it is legitimate. The inductive arrangement of the type `nat` in Rocq is the formal reflection of what ToS has established in substance: the series is generated by the first act and its repetition.

*That Rocq gives induction together with the type `nat` is a fact of the layer of the formal record. Why induction is legitimate is a question of ontology, and ToS answers it: the series is built by the first act and repetition, and induction is the record of this construction. The formal availability of the principle does not cancel the fact that in ToS it is justified, not postulated.*

With this the cardinal path is almost complete: it has been shown what the presence of a number means (§ 2.4), that every number is realizable (§ 2.5), and that the induction on which this rests grows out of the arrangement of counting (§ 2.6). One question remains, and it has already been postponed twice. *Every* number is realizable, but not “all at once”; induction has power over *every* number, but does not traverse the series in a completed way. What this means for the *infinity* of the natural number series, and why ToS speaks of it precisely in this way, is analyzed in the next section.

### Induction on Levels

*From the volume — [chapter 2.3, this section](<math/Volume/02 Natural Numbers/03 Hierarchical Path Number as Level.md#induction-on-levels>).*

#### The Postponed Question

In § 3.4 it was noted that the proof of the identity of `Level` and the natural number series rests on the inductive arrangement of the type of levels—and that we would have to return to induction. We return now.

Chapter II.2 showed on the cardinal path that induction in ToS is not an axiom: the base corresponds to the first act of distinction, the step to the repeatability of the act, and the principle of induction is a verbal record of how the series is built (§ 2.6). The hierarchical path comes to the series differently—through ascent through the levels rather than through the repeatability of the act. Hence induction must be grounded anew here as well: we must show that on the hierarchical path, too, it grows out of the arrangement rather than being introduced as a postulate.

#### Induction on Levels

The principle of induction for the natural number series was stated in Chapter II.2 (§ 2.6.2): for a property to hold for every number, it suffices that it hold for the first number (the base) and that its holding for $n$ imply its holding for $n + 1$ (the step).

Since the series of levels is the natural number series (§ 3.4), the same principle can be read on levels as well. *Induction on levels:* for a property to hold for every level of the hierarchy, two things suffice—that it hold for the base level (the base), and that its holding for a level $l$ imply its holding for the stacked level `LS` $l$ (the step). The base and the step together entail that the property holds for every level.

#### The Base Is the Ground, the Step Is Stacking

Why induction on levels is legitimate can be seen from how the hierarchy is arranged. And the answer here is of the same nature as in Chapter II.2; only the components are different.

The hierarchy is composed of two things, and it has no others (§ 3.3, § 3.4). The first: there is a *base* level—the ground. The second: every level other than the ground is *stacked* over another by the operation `LS`. Let us compare this with induction. The base of induction: the property holds for the base level; the first component of the hierarchy: there is a base level. The step of induction: holding for $l$ implies holding for `LS` $l$; the second component: every level is stacked by the operation `LS`. *The base of induction corresponds to the ground; the step of induction corresponds to stacking.*

Hence its legitimacy. Every level of the hierarchy *either* is the ground *or* is stacked over another level by finitely many applications of `LS` (§ 3.3.3). A property that holds for the ground (the base) and is preserved by stacking (the step) then holds along every finite chain of stackings—that is, for every level. Induction on levels holds sway over the whole hierarchy because the hierarchy consists entirely of the ground and the stackings over it, not by some special power of the principle.

*Induction on levels is not an axiom. The base of induction corresponds to the ground of the hierarchy, the step of induction to the stacking operation `LS`. Induction on levels is a verbal record of how the hierarchy is composed—of the ground and stackings; and it holds sway over the whole hierarchy because the hierarchy consists entirely of them.*

It is worth clarifying how this relates to the formal side. In Rocq, induction on `Level` is not introduced as a separate axiom: the principle `Level_ind` is *automatically generated* by the very inductive declaration of the type `Level`—this is what Rocq does with every inductive type. That is, at the formal layer induction on levels is given together with the type, not postulated over and above it. Ontologically this corresponds exactly to the thesis of ToS: the base and the step of induction are not imposed on the hierarchy from outside—they *express* its arrangement, the structure of the ground and stacking. The formal automaticity of `Level_ind` and the ontological fact that induction is nowhere to be found as a separate postulate are two sides of one thing: induction on levels is contained in how `Level` is built.

#### The Same Induction, a Different Grounding

It is worth saying precisely how induction on levels relates to the induction of the cardinal path (§ 2.6).

The induction is *the same* in form. Since the series of levels is isomorphic to the natural number series, induction on levels and induction on numbers have one and the same form—a base plus a preserved step. But the same precision is needed here as in § 3.4 regarding `LS` and `S`. Strictly speaking, `Level_ind` (the induction principle for the type of levels) and `nat_ind` (the induction principle for `nat`) are *not* literally one and the same Coq object: they are different induction principles, since they belong to different inductive types. Rocq *generates* each of them *automatically* from the declaration of its type. Through the isomorphism of `Level` with `nat` these two principles have one and the same form and carry over into each other—but what is at issue is the *structural coincidence* of the inductive scheme, not the literal equality of two Coq objects. `Level_ind` is `nat_ind` transferred to the type of levels through the isomorphism—exactly as `LS` is `S` transferred to levels (§ 3.4.4).

But the *grounding* of induction differs on the two paths—and that is the whole point. The cardinal path grounded induction in the repeatability of the act: the base is the first act, the step is one more act (§ 2.6.3). The hierarchical path grounds it in the arrangement of the hierarchy: the base is the ground, the step is stacking. One and the same principle of induction receives two independent groundings on the two paths. And this is the same as what happened with the natural number series itself (§ 3.6): one principle, not two; two independent paths to one principle, not two groundings of one and the same argument. The coincidence testifies here just as it testified there: induction is not an arbitrarily accepted axiom—it is that to which ToS is compelled to come in tracing the arrangement of the series, from whichever side one approaches this arrangement.

*Induction on levels and induction on numbers are one principle, because the series is one. But its grounding differs on the two paths: the cardinal path derives induction from the repeatability of the act, the hierarchical path from the arrangement of the hierarchy. One principle, two independent groundings—and this, like the coincidence of the paths themselves, is an argument that induction is something discovered, not a postulate.*

The hierarchical path has been traversed completely: the natural number series has been obtained as the series of levels and compared with the cardinal one, and induction on it has been grounded. It remains to sum up the chapter and pass to the third path. This is the subject of the concluding section.

### Induction on Binary Records

*From the volume — [chapter 2.4, this section](<math/Volume/02 Natural Numbers/04 Binary Path Number as Count of Binary Choices.md#induction-on-binary-records>).*

#### Induction on the Third Path as Well

The two previous paths showed that induction in ToS is not an axiom. The cardinal path grounded it in the repeatability of the act: the base is the first act, the step is one more act (Chapter II.2, § 2.6). The hierarchical path grounded it in the arrangement of the hierarchy: the base is the ground, the step is stacking (Chapter II.3, § 3.7). The binary path comes to the series by a third road—through the growth of the binary record—and induction must be grounded here anew, according to the arrangement of this path.

#### Induction on Binary Records

The principle of induction for the natural number series was stated in Chapter II.2 (§ 2.6.2): for a property to hold for every number, it suffices that it hold for the first number (the base) and that its holding for $n$ imply its holding for $n + 1$ (the step).

Since on the binary path a number is the length of a binary record (§ 4.4), the same principle can be read on records. *Induction on binary records:* for a property to hold for every binary record, two things suffice—that it hold for a one-symbol record (the base), and that its holding for a record of length $K$ imply its holding for the record lengthened by one bit, of length $K + 1$ (the step). The base and the step together entail that the property holds for every binary record.

#### The Base Is the First Bit, the Step Is the Adding of a Bit

Why induction on binary records is legitimate can be seen from how a record grows. The answer is of the same nature as on the two previous paths; only the components are different.

A binary record is composed of two things, and it has no others (§ 4.4, § 4.5). The first: there is a least record—a one-symbol record, one bit. The second: every record longer than one symbol is obtained from a shorter one by *adding* a bit. Let us compare this with induction. The base of induction: the property holds for a one-symbol record; the first component: there is a one-symbol record. The step of induction: holding for a record of length $K$ implies holding for a record of length $K + 1$; the second component: every record is obtained by adding a bit. *The base of induction corresponds to the first bit; the step of induction corresponds to the adding of a bit.*

Hence its legitimacy. Every binary record *either* is a one-symbol record *or* is obtained from a shorter one by finitely many additions of a bit. A property that holds for a one-symbol record (the base) and is preserved by the adding of a bit (the step) then holds along every finite chain of additions—that is, for every record. Induction on binary records holds sway over all records because every record consists of the first bit and the additions to it, not by some special power of the principle.

*Induction on binary records is not an axiom. Its base corresponds to the least record—one bit; its step, to the adding of a bit. Induction is a verbal record of how a binary record grows—from the first bit and additions; and it holds sway over all records because every record consists of them.*

Two clarifications are needed here—about the *base* and about the *form* of this induction.

**The base: one position or one content.** 
The statement “the base is a one-symbol record” is exact for properties that depend only on the *length* of the record: for them it does not matter which bit stands in the one-symbol record. But if the property being proved depends on the *contents* of the record—on which bits exactly stand in it—the base must be checked for *both* one-symbol records: for `[Marked]` and for `[Unmarked]`. Formally, the base of a content-dependent property is `forall b : Bit, P [b]`—$P$ for every one-symbol record—rather than “$P$ for one record.” The binary path to the natural number series uses properties that depend on length, and for them the base “a record of length one” suffices; but where a property touches the content of the record, the base should be taken in full form—over both one-symbol cases.

**The form: induction on nonempty records.** 
Induction on binary records with the base “one bit” is *not* ordinary induction on lists. Standard list induction has the empty list `[]` as its base, whereas here the base is a one-symbol record. Therefore the binary path corresponds not to the standard list principle but to a separate principle of induction on *nonempty* binary records—with the base over one-symbol records and a step that preserves nonemptiness. Formally it can be written as follows:

```coq
Lemma nonempty_bitstring_ind :
  forall (P : BitString -> Prop),
    (forall b : Bit, P [b]) ->
    (forall b bs, bs <> [] -> P bs -> P (b :: bs)) ->
    forall bs, bs <> [] -> P bs.
```

This formulation corresponds directly to the prose of the present section: the base is `forall b, P [b]` (every one-symbol record), and the step is that $P$ for a nonempty record implies $P$ for the record lengthened by a bit. Standard induction on `nat` (or the induction on records equivalent to it through the condition $1 \le \texttt{length}$) gives the same result; the principle `nonempty_bitstring_ind` merely writes it in a form that corresponds directly to the binary path.[^31]

#### The Same Induction, a Third Grounding

Induction on binary records and induction on numbers are one principle. Since the series of binary lengths is the natural number series, induction on records and induction on numbers cannot be two principles: the principle of induction is a principle *for the natural number series*, and the series is one.

But the grounding of induction on the three paths is threefold—and that is the whole point. The cardinal path derived induction from the repeatability of the act; the hierarchical, from the arrangement of the hierarchy; the binary, from the growth of the binary record. One principle of induction receives three independent groundings on the three paths. And this is the same as what happened with the natural number series itself (§ 4.6): one principle, not three; three independent paths to one principle, not three retellings of one argument. The coincidence testifies here just as it testified for the series: induction is not an arbitrarily accepted axiom—it is that to which ToS comes in tracing the arrangement of the series, by whatever road one approaches this arrangement.

#### Infinity

Infinity on the binary path has already been discussed (§ 4.5.5): the growth of the binary record is unbounded, but this unboundedness is potential, by $P4$—the inexhaustible possibility of adding a bit, not a completed collection of all records. There is no need to repeat this conclusion; it is only worth connecting it with induction.

The connection is this. Induction on binary records holds sway over *every* number of the series precisely because the series is not a completed collection. Induction does not survey all records at once—they cannot be surveyed at once, since there are potentially infinitely many of them. It is arranged differently: it gives the property for the first bit and carries it over by the adding of a bit—and thereby covers *any* record that growth will reach. Induction and potential infinity agree: induction is precisely the way of judging the whole series that does not require the series to be completed. What held for the cardinal and the hierarchical paths (Chapter II.2, § 2.7; Chapter II.3, § 3.5) holds here as well.

The binary path has been traversed: the natural number series has been obtained as the series of binary lengths and compared with the two previous paths, and induction on it has been grounded. It remains to sum up the chapter and pass to the fourth and last path. This is the subject of the concluding section.

### Induction on Positions

*From the volume — [chapter 2.5, this section](<math/Volume/02 Natural Numbers/05 Structural Path Number as Position in a System.md#induction-on-positions>).*

#### Induction on the Fourth Path as Well

The three paths traversed showed that induction in ToS is not an axiom. The cardinal path grounded it in the repeatability of the act: the base is the first act, the step is one more act (Chapter II.2, § 2.6). The hierarchical grounded it in the arrangement of the hierarchy: the base is the ground, the step is stacking (Chapter II.3, § 3.7). The binary grounded it in the growth of the binary record: the base is the first bit, the step is the adding of a bit (Chapter II.4, § 4.7). The structural path comes to the series by a fourth road—through the series of positions of a system—and induction must be grounded here anew, according to the arrangement of this path.

#### Induction on Positions

The principle of induction for the natural number series was stated in Chapter II.2 (§ 2.6.2): for a property to hold for every number, it suffices that it hold for the first number (the base) and that its holding for $n$ imply its holding for $n + 1$ (the step).

Since on the structural path a number is a position in a system (§ 5.3), the same principle can be read on positions. *Induction on positions:* for a property to hold for every position of a system, two things suffice—that it hold for the first position (the base) and that its holding for a position imply its holding for the position following it (the step). The base and the step together entail that the property holds for every position.

#### The Base Is the First Position, the Step Is the Passage to the Next

Why induction on positions is legitimate can be seen from how the series of positions is arranged. The answer is of the same nature as on the three previous paths; only the components are different.

The series of positions is composed of two things, and it has no others (§ 5.4). The first: there is a *first* position—the one before which there are no places in the system. The second: every position other than the first is a position *following* some position—obtained by passing to the next place. Let us compare this with induction. The base of induction: the property holds for the first position; the first component of the series: there is a first position. The step of induction: holding for a position implies holding for the next; the second component: every position is obtained by passing to the next. *The base of induction corresponds to the first position; the step of induction corresponds to the passage to the next position.*

Hence its legitimacy. Every position of a system *either* is the first *or* is obtained from the first by finitely many passages to the next (§ 5.4). A property that holds for the first position (the base) and is preserved by the passage to the next (the step) then holds along every finite chain of passages—that is, for every position. Induction on positions holds sway over all positions because every position consists of the first position and the passages to the next, not by some special power of the principle.

*Induction on positions is not an axiom. Its base corresponds to the first position of a system; its step, to the passage to the next position. Induction is a verbal record of how the series of positions is composed—of the first position and passages; and it holds sway over all positions because every position consists of them.*

It is worth clarifying the formal side. Since in the current code `Position := nat`, induction on positions *technically coincides* with standard induction on `nat`: it is ordinary `nat`-induction applied to the type of positions, not a new principle machine-derived from `StructuredSystem`. The ontological sense of the section lies in the fact that ToS *explains* why the positional structure of a system has precisely this inductive form—the first position and the passage to the next—not in Rocq generating a *new* induction principle here. The formal layer makes use of the ready `nat`-induction; the ontological layer grounds its applicability to positions.

A caveat about numbering is also needed—the same as in § 5.4.2. At the *technical* level positions are indexed from zero (`Position := nat`, the first index is $0$), and the standard position $0$ is the base of `nat`-induction. At the *ToS* level the positional number is shifted: `pos_number p = S p`, and the first position carries the number $1$. Induction on the technical index (with base $0$) and induction on the positive positional number (with base $1$) express *one and the same* structure—a base plus the passage to the next; the only difference is the number from which counting starts. When the present section says “the base is the first position,” the ToS number is meant; technical `nat`-induction gives exactly the same result, starting the count from zero.

#### The Same Induction, a Fourth Grounding

Induction on positions and induction on numbers are one principle. Since the series of positions is the natural number series (§ 5.4), induction on positions and induction on numbers cannot be two principles: the principle of induction is a principle *for the natural number series*, and the series is one.

But the grounding of induction on the four paths is fourfold—and that is the whole point. The cardinal path derived induction from the repeatability of the act; the hierarchical, from the arrangement of the hierarchy; the binary, from the growth of the binary record; the structural, from the arrangement of the series of positions. One principle of induction receives four independent groundings on the four paths. And this is the same as what happened with the natural number series itself (§ 5.6): one principle, not four; four independent paths to one principle, not four retellings of one argument. The coincidence testifies here just as it testified for the series: induction is not an arbitrarily accepted axiom—it is that to which ToS comes in tracing the arrangement of the series, by whatever road one approaches this arrangement.

#### Infinity

About infinity on the structural path we need speak only briefly—and it will be, for the fourth time, the same as what has been said three times.

The *positional form* of a system is potentially infinite: it can be continued—for every place of the positional series a next place can be conceived. But this is the potential infinity of the *form*, not a completed collection of all positions at once, and not an infinite actual system. By the principle $P4$—the principle of Finite Actuality (Chapter II.2, § 2.7)—an *actual* system at a given stage has only a finite number of occupied positions, a finite fragment of the positional series. The form has no *last* position—but a concrete system is finite, and in it there is a last occupied position. The openness of the series of positions is a property of the form, not a property of every actual system; the form can be continued, while a concrete system is finite at every stage.

And here, as on the three previous paths, induction and potential infinity agree. Induction on positions holds sway over *every* position precisely because the series of positions is not completed: induction does not survey all positions at once—there are potentially infinitely many of them—but gives the property for the first and carries it over by the passage to the next, thereby covering any position that the series will reach. The structural path adds nothing new to the infinity of the natural number series; it confirms from a fourth and last side that the series is infinite potentially, by $P4$.

The structural path has been traversed completely: the natural number series has been obtained as the series of positions of a system, gone through both at rest and in motion, and compared with the three previous paths, and induction on it has been grounded. It remains to bring all four paths together and to sum up Part II. This is the subject of the concluding section.

**Formalization of the subtopic:** [[math/db/src/foundation/Binarity.v.md|Binarity.v]] · [[math/db/src/foundation/BitString.v.md|BitString.v]] · [[math/db/src/foundation/BitStringCount.v.md|BitStringCount.v]] · [[math/db/src/foundation/CountingStages.v.md|CountingStages.v]] · [[math/db/src/foundation/Distinction.v.md|Distinction.v]] · [[math/db/src/foundation/LevelAscent.v.md|LevelAscent.v]] · [[math/db/src/foundation/PrimalityOfOne.v.md|PrimalityOfOne.v]] · [[math/db/src/foundation/StructuralPath.v.md|StructuralPath.v]] · [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]]

## Four paths, one series

### Comparison with the Cardinal Path

*From the volume — [chapter 2.3, this section](<math/Volume/02 Natural Numbers/03 Hierarchical Path Number as Level.md#comparison-with-the-cardinal-path>).*

#### How the Paths Differ

The two paths to the natural number series have been traversed separately—the cardinal in Chapter II.2, the hierarchical in § 3.1–3.5. The present section sets them side by side. The comparison here is neither a choice of the better one nor a check of one path by the other: both have been carried to the end, and both are sound. They need to be set side by side in order to see *what* exactly coincided and what this coincidence means. But we should begin with how the paths differ.

The paths differ in their derivation—in what they start from and by what operation they generate the series.

The cardinal path starts from the *repeatability of the act of distinction*. A number on it is the length of a list of performed distinctions; the generating operation is the appending of one more distinction to the list. The side of the law $L5$ it rests on is the horizontal one: the order of acts in a list.

The hierarchical path starts from the *vertical arrangement* set by $L5$. A number on it is a level of the hierarchy; the generating operation is the stacking of one more level over a level—ascent. The side of $L5$ it rests on is the vertical one: the hierarchy of levels.

The difference is not superficial. The paths are independent *as derivational schemes*: one starts from a list of repeated acts and does not use the concept of level; the other starts from the hierarchy of levels and does not use the concept of list; one builds the series *outward*, laying distinctions side by side, the other *upward*, stacking levels. These are two different derivations, and neither is derived from the other. But their independence is an independence of *schemes of construction*, not independence from the common frame of ToS: both paths work within the same laws $L1$–$L5$ and the principle $P4$, and both rest on the primacy of one (Chapter II.1) and on the potential understanding of infinity. Moreover, both are rooted in the one law $L5$—but in different sides of it: the cardinal path rests on the *horizontal* side of $L5$ (the order of acts in a list), the hierarchical on the *vertical* side (the hierarchy of levels). The paths are independent in derivation and united by the frame; precisely this makes their coincidence significant.

#### Where the Paths Coincided

For all the difference in derivation, the result of the two paths is *one*. And this coincidence is exact rather than approximate—a coincidence in the very arrangement.

The cardinal path gave a series with a beginning—one—and the operation of succession `S`: the appending of a distinction. The hierarchical path gave a series with a beginning—the base level, to which one corresponds—and the operation of succession `LS`: the stacking of a level. But `S` and `LS` are, as § 3.4 showed, one and the same operation of succession taken on two types; and the number one of the cardinal path and the number one of the hierarchical path are one and the same first number. Both paths gave *the natural number series*—one series, not two similar ones: with the same number one at its beginning, the same operation of succession, and the same potential infinity by $P4$.

The paths diverge in their starting point and in their generating operation—and converge completely in the result. Different derivations led to an *identical* series.

The difference and the coincidence of the two paths are conveniently summarized in a table:

| Path | Basis | Operation | Number |
|---|---|---|---|
| cardinal (Ch. II.2) | the list of performed distinctions | append one more distinction | the length of the list |
| hierarchical (this chapter) | the hierarchy of levels | stack one more level | the depth of the level |

The two left columns show how the paths *differ*—in basis and in operation; the right column shows that the result in both cases is one and the same natural number, read once as a length and once as a depth.

#### Why Two Paths Do Not Give Two Dimensions

Here we should examine a tempting thought that may arise and that, left unchecked, would lead us astray.

The thought is this. The two paths are independent; the cardinal builds the series outward, the hierarchical upward. Do they not thereby set *two axes*—a horizontal and a vertical one—and do two axes not set a *plane*? Does geometry not arise from the two paths to number—a plane whose points are pairs “a number on one axis, a number on the other”?

The thought does not go through, and it is important to see why. Two axes set a plane only when they are *independent* in their result—when the point $(3, 5)$ differs from the point $(5, 3)$, when the number on one axis and the number on the other can differ. But the cardinal and the hierarchical paths are not like that. They are independent in *derivation* but not in result: they give *one and the same* series, not two different series—this is exactly what § 3.6.2 established. Their “independence” is an independence of roads, not of results.

Two paths that give one and the same series are not two axes of a plane. They are two descriptions of *one line*. If we are to speak of axes at all, these are two axes on which the number is always the same—and such axes do not unfold into a plane; they *coincide*. The hierarchical path does not *add* a second dimension to the cardinal one; it traverses the same dimension *once more*, by another road.

*The two paths to the natural number series set neither two dimensions nor a plane. They are independent in derivation but give an identical result—one and the same series. They are two descriptions of one line, not two axes. The hierarchical path adds no dimension—it traverses the same one again.*

How new dimensions arise from numbers—how structures richer than the natural number series are built—is the subject of later parts of the work, and they will be *derived*, each by its own derivation, rather than extracted from the presence of two paths. Here, by contrast, what matters is the opposite: that two independent paths gave *one*. In terms of E/R/R, a path is a role-mode of access to the series, not a separate series-object (analysis in § 3.8.2).

#### What the Coincidence of the Paths Means

The coincidence of two independent paths is precisely what made the second path worth traversing.

Were the natural number series reachable in ToS by only one road, there would remain room for doubt: is $ℕ$ not an artifact of that road—a peculiarity of cardinal counting and nothing more? One path shows that the series *can* be built this way; it does not show that the series could not have been otherwise. The second path removes the doubt. The natural number series has been obtained from another starting point, by another operation, resting on another side of $L5$—and *the same* series has been obtained. Hence the series is not tied to a particular device: ToS comes to it from different sides, and each time comes to the same series.

This is an argument for the *structural inevitability* of the natural number series. Not “ToS is able to build $ℕ$” (one path would have shown that too), but “$ℕ$ is that to which the derivation of ToS is compelled to come, from whichever side one approaches it.” The coincidence of independent paths testifies to the subject matter: to the fact that the natural number series was *discovered*, not invented.

*The coincidence of two independent paths is an argument for the structural inevitability of the natural number series. One path would have shown that $ℕ$ can be built; two independent paths giving the same series show that $ℕ$ is that to which the derivation of ToS is compelled to come from any side. The natural number series was discovered, not invented.*

The two paths have been compared. ToS, however, comes to the natural number series four times, not twice (§ 3.1); two more paths lie ahead. But first it is worth returning to a question postponed in § 3.4—induction: on the hierarchical path, too, it is not an axiom. This is the subject of the next section.

### Comparison with the Two Paths Traversed

*From the volume — [chapter 2.4, this section](<math/Volume/02 Natural Numbers/04 Binary Path Number as Count of Binary Choices.md#comparison-with-the-two-paths-traversed>).*

#### How the Three Paths Differ

Three paths to the natural number series have been traversed: the cardinal in Chapter II.2, the hierarchical in Chapter II.3, the binary in § 4.1–4.5. The present section sets them side by side—in order to see what coincided and what this means, without choosing the best or checking one by another. We should begin with how the three paths differ.

They differ in their starting point—in what they look at, and by what operation they generate the series.

The cardinal path looks at the performed distinctions *as a list* and asks how many there are. A number is the length of the list; the operation of succession is the appending of a distinction to the list.

The hierarchical path looks at distinctions *as rungs* and asks how high the hierarchy is. A number is a level; the operation of succession is the stacking of a level over a level.

The binary path looks *inside* a single act and asks how it is arranged. A number is the count of binary choices, the length of a binary record; the operation of succession is the adding of a bit to the record.

The difference of starting points is essential. A list, a hierarchy, the binarity of an act are three different things; no path takes its *initial* unit of counting from what another rests on. The cardinal path derives the unit from the performed act-in-a-list, the hierarchical from a rung of the hierarchy, the binary from the internal binarity of a single act. These are three derivations independent in the *source* of the unit, and none is derived from the others.

Here, however, precision is needed, otherwise the independence will be exaggerated. The binary path is independent of the first two *in the source* of the unit of counting: it takes the unit from the binarity of the act, not from a list of acts and not from the hierarchy of levels. But as soon as the binary choices are *recorded* in a string, the passage from the string to the number again uses the *cardinal* mechanism—the length of the record. The length of a binary record is the same operation as the length of a list of distinctions in Chapter II.2: counting the elements of a sequence laid out in a row. Therefore the independence of the binary path is an independence in *where* the unit comes from (a bit, rather than an element of a list or a level), not in *how* the number is assembled from units. The operation of assembly—length—is shared by the binary and the cardinal paths. This does not weaken the binary path: it really does give a new, third source of the unit of counting; but it builds the series out of these units by the same mechanism of length, and it is more honest to say so directly.

#### Where the Three Paths Coincided

For all the difference of starting points, the result of the three paths is *one*, and the coincidence is exact—in the very arrangement of the series.

Each path gave a series with a beginning—one—and an operation of succession generating the next number from each number. The cardinal: one is the first distinction, succession is the appending of a distinction. The hierarchical: one is the base level, succession is stacking. The binary: one is the first bit, succession is the adding of a bit. The beginnings of all three paths are one and the same number one; the operations of succession of all three are one and the same operation `S`, taken in three forms (§ 4.5.4). And the infinity in all three cases is one—potential, by $P4$.

The three paths diverge in their starting point and in what the operation of succession appears as—and converge completely in the result. Three different derivations led to an *identical* series: to one and the same
$1, 2, 3, …$.

#### Three Paths, One Series

The coincidence of three independent paths strengthens the argument for the sake of which Part II traverses them.

Chapter II.3 (§ 3.6.5) already noted that the coincidence of two independent paths is an argument for the structural inevitability of the natural number series—that $ℕ$ was discovered, not invented. The third path strengthens this argument. Were there two paths, one could still suppose that they are implicitly related—that both derivations, for all their difference, somehow rest on a common, unnamed ground, and that the coincidence of their result is therefore not so surprising. The third path, starting from something quite different—from the arrangement of a single act—makes such a supposition less and less plausible. Three roads now lead to one and the same series $ℕ$, laid from three different places: from the list, from the hierarchy, from binarity. The more independent paths converge at one point, the clearer it is that this point is that to which the roads are *compelled* to come, not a crossroads of chance roads.

*Three independent paths—the cardinal, the hierarchical, and the binary—give an identical natural number series: the same number one at the beginning, one operation of succession in three forms, one potential infinity by $P4$. The coincidence of three paths strengthens the argument for the structural inevitability of $ℕ$: the more independent roads converge at one point, the clearer it is that the derivation of ToS is compelled to come to this point.*

#### Groundwork for the Synthesis

The comparison of the three paths leads to a question that Part II leaves open for now—and it is worth naming it without resolving it here.

Three paths give one series. But *why* do they give one series? What exactly makes the list of distinctions, the hierarchy of levels, and the binary record *three forms of one thing*? To say that all three give the structure “an initial element plus an operation of succession” does not yet explain why such different derivations arrive at this structure. Behind the coincidence of the three paths there evidently stands something common—what makes the natural number series the inevitable result of each of them.

The binary path does not resolve this question: it is enough for it to show that the third path leads to $ℕ$ and arrives there. To resolve the question is the task of the synthesis with which Part II will conclude: to gather the four paths together and to name the common thing owing to which they converge. The binary path leaves this question as groundwork.

The three paths have been compared. It remains to show that on the binary path, too, induction is not an axiom, and to sum up the chapter. This is the subject of the following sections.

### Comparison with the Three Paths Traversed

*From the volume — [chapter 2.5, this section](<math/Volume/02 Natural Numbers/05 Structural Path Number as Position in a System.md#comparison-with-the-three-paths-traversed>).*

#### How the Four Paths Differ

Four paths to the natural number series have been traversed: the cardinal in Chapter II.2, the hierarchical in Chapter II.3, the binary in Chapter II.4, the structural in § 5.1–5.5. The present section sets them side by side—in order to see what coincided and what this means, without choosing the best or checking one by another. We should begin with how the four paths differ.

They differ in their starting point—in what they look at, and by what operation they generate the series.

The cardinal path looks at distinctions *as a list* and asks how many there are. A number is the length of the list; the operation of succession is the appending of a distinction to the list.

The hierarchical path looks at distinctions *as rungs* and asks how high the hierarchy is. A number is a level; the operation of succession is the stacking of a level over a level.

The binary path looks *inside* a single act of distinction and asks how it is arranged. A number is the count of binary choices; the operation of succession is the adding of a bit to the record.

The structural path looks at the *system* that distinctions form and asks how this whole is arranged. A number is a position in the system; the operation of succession is the passage to the next place.

The difference of starting points is essential—but it must be named precisely. The four paths are not independent in the sense of not using the common frame of ToS: all four work within the same laws $L1$–$L5$ and the principle $P4$, and all four rest on the primacy of one (Chapter II.1) and on the E/R/R ontology of Part I. Moreover, the structural path rests directly on $L4$ and $L5$ and on positions as `nat`—that is, it also uses the motif of order, which it shares with the hierarchical path. The independence of the four paths is an independence of the *semantic source of number*: each path takes number from its own source—the cardinal from the length of a list of distinctions, the hierarchical from the depth of a level, the binary from the length of a binary record, the structural from a position in a system. A list, a hierarchy, the binarity of an act, the arrangement of a system are four different things, and no path takes *its source* of number from another. Four derivations independent in source and united by the frame; precisely this makes their coincidence significant.

#### Where the Four Paths Coincided

For all the difference of starting points, the result of the four paths is *one*, and the coincidence is exact—in the very arrangement of the series.

Each path gave a series with a beginning—one—and an operation of succession generating the next number from each number. The cardinal: one is the first distinction, succession is the appending of a distinction. The hierarchical: one is the base level, succession is stacking. The binary: one is the first bit, succession is the adding of a bit. The structural: one is the first position, succession is the passage to the next place. The beginnings of all four paths are one and the same number one; the operations of succession of all four are one and the same operation `S`, taken in four forms. And the infinity in all four cases is one—potential, by $P4$.

The four paths diverge in their starting point and in what the operation of succession appears as—and converge completely in the result. Four different derivations led to an *identical* series: to one and the same $1, 2, 3, …$.

#### Four Paths, One Series

The coincidence of four independent paths brings to completion what Part II traverses them for.

Chapters II.3 and II.4 already noted that the coincidence of independent paths is an argument for the structural inevitability of the natural number series—that $ℕ$ was discovered, not invented; and with each new path the argument grew stronger. The fourth path strengthens it for the last time. Were there two or three paths, one could still suppose—though with a stretch—some hidden kinship of the derivations, a common undeclared premise, owing to which the coincidence of their result is not so surprising. Four paths, laid from four different places—from the list, from the hierarchy, from the binarity of the act, from the arrangement of the system—exhaust such a supposition. Four roads lead to one and the same series $ℕ$, and there is no point from which all four would have started as from a common source: they diverge at the very beginning and converge only in the result. When four independent roads lead to one place, this place is that to which a road guided by the derivation of ToS is *compelled* to come, wherever it began—not a crossroads of chance trails.

*Four independent paths—the cardinal, the hierarchical, the binary, and the structural—give an identical natural number series: the same number one at the beginning, one operation of succession in four forms, one potential infinity by $P4$. The coincidence of four paths brings the argument for the structural inevitability of $ℕ$ to completion: four roads from four different places converge at one point, and this point is that to which the derivation of ToS is compelled to come.*

#### The Last Question of Part II

The comparison of the four paths brings Part II to its last question.

Four paths give one series. Chapter II.4 (§ 4.6.4) already named this question as groundwork: *why* do such different derivations arrive at one series? What makes the list of distinctions, the hierarchy of levels, the binary record, and the series of positions *four forms of one thing*? To say that all four give the structure “an initial element plus an operation of succession” does not yet explain why each of the paths arrives at this structure—it is a description of the coincidence, not its cause.

Now that all four paths have been traversed, the question can and must be resolved. Behind the coincidence stands something common—that owing to which four independent roads converge at one point. To name this common thing and thereby close Part II is the task of the synthesis, to which the chapter turns in the concluding section. First, however, we must show that on the structural path, too, induction is not an axiom: this completes the traversal of the fourth path, and the chapter turns to it before the synthesis.

### Synthesis and Summary of Part II

*From the volume — [chapter 2.5, this section](<math/Volume/02 Natural Numbers/05 Structural Path Number as Position in a System.md#synthesis-and-summary-of-part-ii>).*

#### What the Chapter Has Covered

The chapter has traversed the fourth and last path of ToS to the natural number series—the structural path.

The path began with a new view of distinction. The first three paths looked at distinctions—as a list, as rungs, as a binary choice; the fourth turned to what distinctions *form* once they have come together—to the system taken as a whole (§ 5.1). Then it was established what a system is: by the law $L4$ the places of a system are distinguishable—each has its own role; by the law $L5$ the places are ordered—they stand in a series; and these laws are not brought into a ready system but constitute it, so that structure does not *have* ordered distinguishable places but *is* them (§ 5.2). Hence the core of the path: a place in the ordered series of places is a position, and a position is a natural number; and this is not a circle, since the path starts from the laws $L4$ and $L5$, which contain no numbers, while
`Position := nat` is a technical entry that makes use of the ready
`nat`—neither a premise of the derivation nor a machine derivation of $ℕ$ from the system (§ 5.3). The series of positions was traversed as the natural number series: the first position is one, the passage to the next place is the operation of succession—the fourth manifestation of one structure (§ 5.4). Then the structural path was also traversed from the side of motion: an E/R/R system does not only have places—in acting, it measures the correspondence of elements to the requirements of roles, and this measure is a number; number is the self-measure of the system (§ 5.5). Finally, the four paths were compared: different in their starting point, they give an identical series (§ 5.6), and induction on the structural path proved to be a record of the arrangement of the series of positions, not an axiom (§ 5.7).

Thus the structural path has been traversed: a natural number is a position in a system, and the whole natural number series is the series of positions that every system carries within itself by the laws $L4$ and $L5$.

#### E/R/R Analysis: The Number-Position as a System

Of the four paths, the structural one is the closest to E/R/R (Part I): a position *is* a role—a place in a system—and the chapter has traversed both of its sides: the static (§ 5.2–5.4: places are distinguishable and ordered, a position is a number) and the dynamic (§ 5.5: an E/R/R system, in acting, measures correspondence; number is the self-measure). The headers of the supporting files give the labeling: *elements—$L1$, roles—$L4$, rules—$L5$* (`Roles.v`), and the E/R/R process runs in the direction Rules $\to$ Roles $\to$ Elements (`ERRProcess.v`, § 5.5).[^32] A caveat on status: the “system” here is a substantive interpretation (`StructuredSystem` with a partial assignment of places); `ss_L5_valid` fixes only one side of uniqueness, the first position requires nonemptiness (§ 5.3–5.4), and `process_entity` currently assigns only `Candidate`/`Invalid` (§ 5.5).

*Rules* (the laws $L5$, $L4$).
The constitution of the system is two laws: $L5$ orders the places (they stand in a series), $L4$ grounds the roles (an occupied place has a ground—the role that its occupant meets). Their linkage gives the series: the first position and the passage to the next—beginning and succession. To the statics, dynamics is added (§ 5.5): E/R/R is a *process*—the rules check (the agreement gate), roles are assigned according to the check (status), and elements are selected for the roles (by weight). $L1$–$L5$ all act; $L4$ and $L5$ are the distinctive ones.

*Roles—the significance of positions* (the law $L4$). The role here is literally a position: the place “where?” in the ordered series, and number is this position-role. The dynamic side gives a second role layer—*weight*: the measure “how far does it correspond?” Position and weight are two system functions, not one value, but one numerical form (§ 5.5.3). Number acts in both roles: both as place and as measure.

*Elements—the bearers* (the law $L1$ and the principle $P4$). The elements are the occupants of places (the assignment `ss_assignment` is partial: a place may stay empty). By $L1$, each is identical to itself. By $P4$, a concrete system actualizes a *fragment* of the positional form—a finite number of occupied places—whereas the form of the series of positions itself is potentially infinite (§ 5.7).

Let us gather the analysis into a table.

| Component | What it determines | E/R/R |
|---|---|---|
| $L5$ (the order of places) + $L4$ (the groundedness of a role) | the constitution of the system | Rule |
| the E/R/R process: gate $\to$ weight $\to$ status | the dynamics of selection | Rule |
| position: the place “where?”; number = position | the role of a place | Role |
| weight: the measure “how far does it correspond?” | role-self-measure | Role |
| occupied places (`ss_assignment`, partial) | bearers (a fragment, $P4$) | Element |
| laws $L1$–$L5$ (here $L4$, $L5$) | universal layer | Rule (univ.) |

*Well-formedness.* The labeling is unambiguous: the occupants of places are elements, position and weight are roles, $L4$/$L5$ and the E/R/R process are rules. $P1$ is observed: places are positions *inside* the system, the order is strict (no place precedes itself), and the system is not a position within itself. And here the analysis turns into a *diagnosis*—a concluding one at that. The fourth path makes *explicit* what the three previous paths showed implicitly: number is always a *role*—a count, a level, a number of bits, a position—not a self-standing element-object hanging outside every system. To take number for such an object is the same confusion of categories as taking a set or a point for a self-standing object (on this, Part I). Number *is a position in a structure*, a role; the structural path names this directly.

What the analysis yields. It leads to the synthesis of Part II (§ 5.8.3): since number is a role set by beginning and succession, the four paths are *one* role structure (one syntax) on four bearers (four semantics, § 5.8.4). The structural path is the E/R/R reading of number: it takes number directly as a position-role and shows that by the same numerical form the system *counts* itself as well (§ 5.5). In this way E/R/R links all four paths and closes Part II; the further extensions (integers, rationals) Part III will build as new systems of roles over the positions of number.

#### Synthesis: Why Four Paths Give One Series

Four paths have been traversed. Each went from its own place and by its own road—and all four arrived at one and the same natural number series. Part II left a question open: *why*? What makes the list of distinctions, the hierarchy of levels, the binary record, and the series of positions four forms of one thing? Now that all the paths have been traversed, this question can be answered.

The answer is this: four paths give one series because all four start from *one thing*—the act of distinction—and the natural number series is the *form* of this act.

Let us trace this. The cardinal path took the act of distinction and counted how many acts are in a list. The hierarchical took the act and looked at how acts are stacked over one another. The binary took the act and looked closely at its binary arrangement. The structural took the system—but a system of ToS is nothing other than distinctions that have come together, the act of distinction unfolded into a whole. All four paths, however much they differ, take *one and the same thing*—the act of distinction—and only look at it from different sides: from the side of repeatability, from the side of hierarchy, from the side of binarity, from the side of the whole that has formed.

And the natural number series arises on all four paths because it is *the form of the act of distinction itself*—how the act of distinction is *arranged*, regardless of the side from which one looks at it. The act of distinction is repeatable—and repeatability gives a series: the first act, the second, the third. The act of distinction stacks—and stacking gives a series: the first level, the second, the third. The act of distinction is binary—and the binary record gives a series: the first bit, the second, the third. Distinctions come together into a system—and the system gives a series: the first position, the second, the third. Everywhere one and the same: *beginning and succession*, one and an operation that gives the next number from every number. This arrangement—beginning and succession—is the natural number series; and it belongs to the act of distinction as such, not to any one side of it. That is why every path that proceeds from distinction arrives at the natural number series: it arrives at the form of what it came from.

*Four paths give one natural number series because all four start from the act of distinction, and the natural number series is the form of this very act—how the act of distinction is arranged. Repeatability, hierarchy, binarity, composition into a system are four sides of one act; and from every side one and the same arrangement shows through: beginning and succession. This arrangement is $ℕ$.*

#### One Syntax, Several Semantics

What has been said can also be expressed thus. The natural number series has one *syntax* and several *semantics*.

The syntax is the arrangement of the series: an initial element and an operation of succession that gives the next element from each element. This syntax is *one*: all four paths gave exactly it, without discrepancies. The semantics is *what* the initial element and the operation turn out to be on a given path: what they *mean*. And there are *several* semantics. On the cardinal path one means the first distinction, and succession the appending of a distinction. On the hierarchical, one means the base level, succession stacking. On the binary, one means the first bit, succession the adding of a bit. On the structural, one means the first position, succession the passage to the next place. Four semantics—four readings of one and the same syntax.

Herein lies the resolution of the question of the four paths. The paths neither build four different series nor build one series in four ways: they give one series—one syntax—and confer four semantics on it. The natural number series appears as a pure form—the form of beginning and succession—which distinction, from whichever side one takes it, is *compelled* to generate, and which admits of being read in different ways while remaining the same form.

#### Summary of Part II

Part II set itself the task of showing that the natural number series is a *structural inevitability*—that $ℕ$ is that to which the derivation of ToS is compelled to come, rather than something invented, postulated, or chosen among possible constructions. At the level of ontological derivation this task has been accomplished.

It was accomplished as follows. Chapter II.1 established the primacy of one: the natural number series begins with one—the number of the first act of distinction—and zero is a mark of absence, not the first number. Then four chapters traversed four independent paths to the natural number series: the cardinal—number as the length of a list of distinctions (Chapter II.2); the hierarchical—number as a level (Chapter II.3); the binary—number as the count of binary choices (Chapter II.4); the structural—number as a position in a system (the present chapter). Four paths, starting from four different places and not taking the *source* of number from one another, arrived at one and the same series. And the present section has named why: the natural number series is the form of the act of distinction itself, and every path that proceeds from distinction arrives at this form.

This gives an ontological proof of what was sought. At the level of the derivation of ToS, the natural number series is not one of the possible constructions that ToS has preferred to others. It is what comes forward inevitably as soon as the act of distinction is posited—for it is the form of this act. The four paths are four pieces of evidence for one inevitability: number is born together with distinction and is inseparable from it. This is an ontological proof, an argument of derivation, not a single machine-checked chain of theorems: the formal anchors of the individual steps have been analyzed in the corresponding chapters and their accompanying remarks, while here the *argument* for the structural inevitability of $ℕ$ has been brought together.

#### Transition to Part III

Part II has traversed the natural number series to the end: it has established its primacy, its arrangement, its inevitability. Let us agree on notation: in this volume the symbol $ℕ$ denotes the *positive* natural number series $1, 2, 3, …$—the series of ToS, which begins with one (Chapter II.1). This differs from the widespread convention according to which $0 \in ℕ$; the standard type `nat` of the Rocq repository, for its part, includes $0$ as a constructor, and wherever it is discussed this is specified separately. In the notation adopted here, $ℕ = \{1, 2, 3,
…\}$, and it is precisely this series that Part II has traversed. But the natural number series is not the whole of number. It is its *beginning*.

In the natural number series the larger cannot be subtracted from the smaller—and this shortfall will compel the extension of the series to the integers. In the integers one cannot divide without remainder—and this shortfall will compel going on to the rational numbers. ToS will traverse each extension just as it traversed the natural number series: as a derivation—as what has already been achieved compels—not as an adopted convention. Part III is devoted to this—to the integers and the rational numbers, and then to the interval and the real numbers.

The natural number series has been traversed. Number begins with it; and with it ToS begins the count of its path through mathematics.

**Formalization of the subtopic:** [[math/db/src/foundation/ERRProcess.v.md|ERRProcess.v]] · [[math/db/src/foundation/FourPathsOneSeries.v.md|FourPathsOneSeries.v]] · [[math/db/src/foundation/StructuralPath.v.md|StructuralPath.v]] · [[math/db/src/Roles.v.md|Roles.v]] · [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]]

## Formalization of the Topic

28 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/natural-numbers|formalization database]].

[[math/db/src/foundation/AsymmetricDistinction.v.md|AsymmetricDistinction.v]] · [[math/db/src/foundation/Binarity.v.md|Binarity.v]] · [[math/db/src/foundation/BitString.v.md|BitString.v]] · [[math/db/src/foundation/BitStringCount.v.md|BitStringCount.v]] · [[math/db/src/foundation/CountingPresence.v.md|CountingPresence.v]] · [[math/db/src/foundation/CountingStages.v.md|CountingStages.v]] · [[math/db/src/foundation/Distinction.v.md|Distinction.v]] · [[math/db/src/foundation/DistinctionCoDefinition.v.md|DistinctionCoDefinition.v]] · [[math/db/src/foundation/DistinctionSideRole.v.md|DistinctionSideRole.v]] · [[math/db/src/foundation/ERRProcess.v.md|ERRProcess.v]] · [[math/db/src/foundation/FourPathsOneSeries.v.md|FourPathsOneSeries.v]] · [[math/db/src/foundation/IndivisibleDistinction.v.md|IndivisibleDistinction.v]] · [[math/db/src/foundation/L5_NatFromHierarchy.v.md|L5_NatFromHierarchy.v]] · [[math/db/src/foundation/LawsFromDistinction.v.md|LawsFromDistinction.v]] · [[math/db/src/foundation/LevelAscent.v.md|LevelAscent.v]] · [[math/db/src/foundation/LevelNatIso.v.md|LevelNatIso.v]] · [[math/db/src/foundation/MetaPairStrength.v.md|MetaPairStrength.v]] · [[math/db/src/foundation/Ordinal.v.md|Ordinal.v]] · [[math/db/src/foundation/OrdinalOrders.v.md|OrdinalOrders.v]] · [[math/db/src/foundation/PrimalityOfOne.v.md|PrimalityOfOne.v]] · [[math/db/src/foundation/PrinciplesFromLaws.v.md|PrinciplesFromLaws.v]] · [[math/db/src/foundation/StatusFromERR.v.md|StatusFromERR.v]] · [[math/db/src/foundation/StructuralPath.v.md|StructuralPath.v]] · [[math/db/src/foundation/TransfiniteInductionLevel.v.md|TransfiniteInductionLevel.v]] · [[math/db/src/Roles.v.md|Roles.v]] · [[math/db/src/settheory/ListModes.v.md|ListModes.v]] · [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]] · [[math/db/src/UniversePolymorphism.v.md|UniversePolymorphism.v]]

<script src="/math/db/assets/math-cards.js?v=4c7eb58b5b" data-mc-boot></script>

---

[^1]: The type `nat` of the Rocq standard library; the constructor `O` is zero, `S` is the successor. A detailed discussion of this type and of its relation to the construction of ToS is in § 1.4.
[^2]: The natural numbers as an initial object, or the initial algebra of the functor $1 + (-)$; the categorical path will be considered in detail in the part of the volume devoted to the categorical organization of mathematics. Here it is drawn on only as the third form in which zero receives primary status.
[^3]: The type `DistinctionSide` and `side_value` are absent from the current repository; this is a proposal for strengthening `AsymmetricDistinction.v`. Until it is incorporated, the formal carrier of the priority remains the pair `mark` / `unmark` in its proof-level form, plus `distinction_order` $=(1,0)$.
[^4]: The proof of `distinction_asymmetric` relies on the axiom `classic`, the technical attestation of $L3$ in CIC (Chapter I.6). This is appropriate: the statement “$P$ and $\neg P$ do not coincide” is a statement about the *determinacy* of a distinction, and the determinacy of a distinction is exactly what $L3$ provides. Here `classic` works as the formal trace of a structural law of the act of distinction, not as an imported assumption.
[^5]: This divergence of form is a matter for synchronizing the repository. For `orderings_dual` in `PrimalityOfOne.v` to fix precisely two opposite pairs, it would have to be rewritten through `tos_conceptual_ordering` $:= (1,0)$ and `number_ordering` $:= (0,1)$, as has already been done for `distinction_order` in `AsymmetricDistinction.v`. Until such synchronization, the volume relies on `distinction_order` as the formal carrier of the pair $(1,0)$.
[^6]: A detailed consideration of the relation “one syntax, several semantics,” including the answer to the objection that working on the standard `nat` deprives ToS of originality, is in Chapter II.5. There, too, is the connection with the fact that some difficulties of the set-theoretic foundation are symptoms of interpretation, not of syntax.
[^7]: The device of converging parallels was already used in Part I, in Chapter I.2 and in the historical section of Chapter I.5. Here the same device is applied to the primacy of one. Let us stress its status: the parallel is heuristic, not demonstrative.
[^8]: The doctrine of the Monad is known from later testimonies; the main sources are Aristotle, *Metaphysics* I.5, and the compilation by Theon of Smyrna, “Exposition of Mathematical Matters Useful for Reading Plato.” No direct Pythagorean texts have survived, and the reconstruction of the doctrine of the Monad relies on the doxographic tradition.
[^9]: Plotinus, *Enneads*, treatise VI.9, “On the Good, or the One.” Proclus applies the scheme of descent to mathematics in the *Commentary on the First Book of Euclid’s “Elements”* (prologue).
[^10]: The coincidence is all the more noticeable because the starting points differ. Frege works within the logicist program and in a concept-theoretic framework; ToS, in the processual ontology of the act of distinction. That two such different frameworks converge on the derived character of zero and on its connection with the violation of $L1$ is one more converging testimony in the sense of § 1.5.1.
[^11]: Cantor formulates the concept of a set as a collection into one whole of definite, distinguishable objects in “Beiträge zur Begründung der transfiniten Mengenlehre” (1895), § 1.
[^12]: G. Spencer-Brown, *Laws of Form* (1969); the construction begins with the injunction “Draw a distinction” in ch. 2.
[^13]: The example of the quark is an illustration of the operational view, not a statement of physics. The question of the structure of the quark belongs to physics; here the quark is drawn on only as a vivid case of an object that is atomic relative to the *present* state of distinctions.
[^14]: The predicate `distinction_count`, like the type `Distinction` and the theorems about it (`zero_distinctions` and onward), is defined in the file `Distinction.v` of the ToS Rocq repository. Here and below, the names of repository files are given for reference.
[^15]: The predicate `distinction_count_from_one` and the theorems pertaining to it (`first_count_is_one`, `zero_not_a_count`, `add_distinction`, `succ_is_new_distinction`, `positive_nat_is_distinction_count`) are defined in the file `PrimalityOfOne.v` of the ToS Rocq repository. Here and below in the chapter, the names of repository files are given for reference.
[^16]: The definition of number through its relation to the unit goes back to the Euclidean tradition (*Elements*, Book VII, definitions 1–2: the unit, and number as a multitude of units); Leibniz develops the understanding of number as a collection of units in a number of works on the foundations of arithmetic and on combinatorics.
[^17]: L. E. J. Brouwer develops the understanding of the natural number as a mental construction and of the number series as a freely continuable unfolding in his works on the foundations of intuitionist mathematics, beginning with the dissertation “Over de grondslagen der wiskunde” (1907).
[^18]: E. Husserl analyzes the origin of the concept of number from the act of collective apprehension (kollektive Verbindung) in the *Philosophy of Arithmetic* (Philosophie der Arithmetik, 1891).
[^19]: Formally, the decrease of depth along the order is fixed in `TheoryOfSystems_Core_ERR.v` by the lemma `level_lt_depth`: from $l_1 \ll l_2$ it follows that $\texttt{level\_depth} l_1 < \texttt{level\_depth} l_2$. From it the nonexistence of an infinitely descending chain is *derivable* (through the impossibility of an infinitely descending sequence in `nat`), but as a separate theorem about chains this has not yet been formalized in the repository.
[^20]: The current `TheoryOfSystems_Core_ERR.v` does not contain these two lemmas (`L1_minimal` and `level_lt_successor`) as separate named statements, although both follow immediately from the definition of `level_lt`. This is a matter for future synchronization of the repository.
[^21]: The type `Level`, like the depth function `level_depth` below, is defined in the file `TheoryOfSystems_Core_ERR.v` of the ToS Rocq repository; the theorems on the order relation of levels are in the file `LawsFromDistinction.v`. Here and below, file names of the repository are given for reference.
[^22]: In the file `L5_NatFromHierarchy.v`: the maps `level_to_nat` and `nat_to_level`, together with two round-trip lemmas—`level_nat_level` and `nat_level_nat`—establish that they are mutually inverse.
[^23]: The current `TheoryOfSystems_Core_ERR.v` does not contain these two lemmas as separate named statements, although both follow trivially from the definitions; adding them is a matter for future synchronization of the repository. In substance, the upward openness of the hierarchy is already ensured by the fact that the constructor `LS` is total.
[^24]: The lemma `exactly_two_sides` available in `Binarity.v` coincides in formulation with `L3_exhaustive` (and is proved through it), and therefore fixes only exhaustiveness, not the distinctness of the sides. So that “exactly two” should receive a single formal carrier—the pair “distinct *and* exhausting”—these definitions have now been built: in the file `BitString.v` (on top of `Binarity.v`) the synthetic theorem `side_binarity := Marked <> Unmarked /\ (forall s, s = Marked \/ s = Unmarked)` is proved (from `L2_exclusive` and `L3_exhaustive`); and for the literal “count of sides $=2$” there is the list `all_sides := [Marked; Unmarked]` with lemmas of completeness (`all_sides_complete`) and length (`all_sides_length`: `length all_sides = 2`). See the summary of the chapter.
[^25]: The structured system is formalized in the file `TheoryOfSystems_Core_ERR.v` of the ToS Rocq repository by the type `StructuredSystem`. Its field `ss_assignment` is a *partial* function from `Position` to an element—a function into `option` of the element, so that a position may also be unoccupied. The type `Position` is defined there as `nat`. The law `ss_L5_valid` fixes *one* side of uniqueness: one and the same element cannot occupy two different positions (if $e$ stands at $p_1$ and at $p_2$, then $p_1 = p_2$). The other side—that one position does not carry two different elements—is already ensured by the fact that `ss_assignment` is a function: to every position it assigns at most one element. Stronger conditions—that every position is occupied, that the occupied positions form an initial segment, that the system has a first position—do *not* follow from `StructuredSystem` as it is currently defined and must be set separately. Here and below, file names of the repository are given for reference.
[^26]: Formally this would require predicates such as `nonempty_structured` (there exists an occupied position) and `first_occupied_position` (an occupied position not greater than any other occupied one). The current `TheoryOfSystems_Core_ERR.v` does not have these predicates; this is a matter for synchronization of the repository.
[^27]: The function `pos_number` does not exist in the current code; it is given as a natural way of reconciling `Position := nat` with the ToS numbering of positions from one. See the summary of the chapter.
[^28]: This requirement is expressed in the file `TheoryOfSystems_Core_ERR.v` by the condition `ss_L5_valid` of the structured system. As noted in § 5.3.2, `ss_L5_valid` fixes one side of uniqueness (one element—one position); the ordering of positions as such is ensured by the fact that `Position` is `nat` with its order.
[^29]: This process is formalized in the file `ERRProcess.v` of the ToS Rocq repository; its direction is designated there as Rules $\to$ Roles $\to$ Elements. The selection of an element for a role is described by the function `process_entity`: the properties of an element (`GateSignals`) are combined into the *agreement gate* (`compute_gate`)—a check of four conditions on whether the element meets the requirement; from the gate the *weight* (`compute_weight`) is computed—a natural number, the measure of correspondence, which becomes zero when the gate is not passed (the theorem `zero_gate_law`). It must, however, be stated precisely what `process_entity` does *now*: according to the result of the gate, it assigns the element one of two statuses—`Candidate` (the gate is passed) or `Invalid` (it is not passed). A richer status machine—one in which weights are *compared* among candidates and the first, maximal one is chosen from them (the statuses `PrimaryMax`, `SecondaryMax`, `HistoricalMax` are declared in the type `Status`)—is not yet engaged in the current `process_entity`: it distinguishes only `Candidate` and `Invalid`. Resolution among candidates—the choice of one of many that fit—is formalized in the separate file `Roles.v` by the mechanism `resolve_role` (through `L5_resolve`), and it works by candidate *positions*, not by the weights of `ERRProcess.v`. A full status-and-weight machine, in which weight determines the first among candidates, would require linking `ERRProcess.v` with `resolve_role` of the role layer; at present these are two separate mechanisms. Here and below, file names of the repository are given for reference.
[^30]: In the current formalization these two parts are distributed across files: the computation of weight and the assignment of the status `Candidate` / `Invalid` are in `ERRProcess.v`, and the choice of the first of the candidates by minimal position is in `Roles.v` (`resolve_role`). The full link “weight determines the first” requires joining them; see the note above and the summary of the chapter.
[^31]: The principle `nonempty_bitstring_ind`, like the whole layer of binary records (`Bit`, `BitString`, `bit_length`, `add_bit`), has now been built—in the file `BitString.v` on top of `Binarity.v` (the latter gives the type `Side` and the lemmas $L2$ / $L3$). The principle is proved there in exactly the form given; see the summary of the chapter.
[^32]: The labeling comes from the headers of `Roles.v` and `ERRProcess.v`; the type `StructuredSystem` and `Position` come from `TheoryOfSystems_Core_ERR.v`.
