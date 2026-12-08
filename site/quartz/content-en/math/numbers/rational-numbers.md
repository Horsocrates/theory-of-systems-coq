---
title: "Rational Numbers"
description: "Numbers › Rational Numbers: Commensurability and commensurate marking; Division by zero as structural nonsense; The field of rational numbers; Divisibility of the unit segment; Countability of the rationals: the Calkin–Wilf tree."
translationOf: "math/numbers/rational-numbers.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=ff19423258" data-mc-css>

A topic of the branch [[math/numbers/index|Numbers]]: 5 subtopics. The text is assembled from sections of chapters 3.2 and 3.3 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#commensurability-and-commensurate-marking" data-router-ignore data-no-popover="true">Commensurability and commensurate marking</a><a href="#division-by-zero-as-structural-nonsense" data-router-ignore data-no-popover="true">Division by zero as structural nonsense</a><a href="#the-field-of-rational-numbers" data-router-ignore data-no-popover="true">The field of rational numbers</a><a href="#divisibility-of-the-unit-segment" data-router-ignore data-no-popover="true">Divisibility of the unit segment</a><a href="#countability-of-the-rationals-the-calkinwilf-tree" data-router-ignore data-no-popover="true">Countability of the rationals: the Calkin–Wilf tree</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## Commensurability and commensurate marking

### Where Commensurable Marking Unfolds From

*From the volume — [chapter 3.2, this section](<math/Volume/03 From Naturals to Rationals/02 Rational Numbers.md#where-commensurable-marking-unfolds-from>).*

#### What the Previous Chapter Gave and Did Not Give

Chapter III.1 went through the integers—the coordinate marking that unfolded from the act of distinction taken as a directed movement from the reference point. This marking is two-sided: positions lie on both sides of the chosen reference point.

But the step of this marking is *whole and indivisible* in the mode in which the integers carry out the marking. The reference point, one step, two, three; in the mode of integer marking there is not a single marked point between the reference point and the position $+1$. And this is not because a distinction is *impossible* there—it is because the given mode of marking sets no internal marks of the step: the integers mark with the step as an indivisible measure, and, staying in their mode, they have nothing to say about a position between two neighboring integers. This is no flaw of the integers—they mark exactly what they mark, and they mark it flawlessly. But coordinate marking carries within itself one more side, one more mode, which the integers have not touched.

The present chapter will take the act of distinction from this side, not yet gone through, and trace what unfolds from it. This is how the rational numbers will be obtained—and obtained, like the integers, by tracing what is already laid down in the act of distinction, not by making up for a shortfall.

#### The Act of Distinction Taken Inside the Step

The integers answered the question: on which side of the reference point, and by how many *whole* steps, a position is taken. Let us now take another question—one *inside* the step rather than *outside* it. What lies between the reference point and the position $+1$? What do half a step, a third of a step, two fifths of a step mean?

To ask this is to perform an act of distinction inside the step. Until now the step has been an indivisible measure: the marking moved by it without looking inside. But to distinguish a point *between* the reference point and the position $+1$ is an act of distinction like any other: to draw a boundary, to separate one thing from another. Having performed it, we mark inside the step a point that was not in the marking before.

And as soon as this point is marked, one more side of the marking unfolds. Not two-sidedness—two-sidedness was given by the integers. What unfolds is *commensurability*: the possibility of carrying out the marking with a *fractional* step, smaller than a whole one, and of speaking of positions lying between the integers. A rational number is a position in such a marking—a commensurable one.

#### Commensurable Marking Is Obtained, Not Introduced

It is worth naming directly the manner in which the chapter proceeds here, for it is the same manner as in the chapter on the integers.

Commensurable marking *can* also be motivated in the habitual way—as an extension in which division becomes performable: in the integers not every division comes out evenly ($7$ is not divisible by $3$), and fractions supply this performability. Such a motivation is not false, and the chapter does not reject it. But in ToS it is not *primary*. The primary motive here is positive, not negative (not “something is lacking in the integers”): the act of distinction is taken *inside* the step, and thereby commensurable marking unfolds. ToS traces what unfolds from the act of distinction taken inside the step—and sees that a marking with a fractional step unfolds. That division turns out to be performable in this marking is a *gain* of such unfolding, its consequence, not a task set in advance. The integers are in no way deficient here: they mark with a whole step, and mark it flawlessly. It is just that the whole step is not the only thing that unfolds from the act of distinction; the fractional one unfolds as well, once the act of distinction is performed inside the step.

*The integers gave a marking with a whole, indivisible step. The act of distinction performed *inside* the step—the distinction of a point between the reference point and the neighboring integer position—unfolds commensurable marking: a marking with a fractional step, in which positions between the integers are meaningful. A rational number is a position in a commensurable marking. The primary motive here is positive—the act of distinction taken inside the step—while the performability of division is a gain of this unfolding, not a task set in advance.*

#### What Lies Ahead for the Chapter

Commensurable marking has unfolded; next we must go through its arrangement. And the first thing that requires examination is commensurability itself: what kind of relation connects the fractional step with the whole one. The chapter begins with it.

### What Commensurability Is

*From the volume — [chapter 3.2, this section](<math/Volume/03 From Naturals to Rationals/02 Rational Numbers.md#what-commensurability-is>).*

#### Commensurability Is a Relation of Multiplicities

Commensurable marking has unfolded from the act of distinction taken inside the step (§ 2.1). Now we must say exactly what *commensurability* itself is—the relation by which the fractional step is connected with the whole one.

The commensurability of two steps is a *relation of their multiplicities*—an indication of how many steps of one kind make up how many steps of the other. Let us take the fraction $p/q$ apart into its components—and do so exactly, for $p/q$ can be read in two ways, and it is important not to mix the two readings.

The first reading is the *positional* one, and in this chapter it is the main one. For the position $p/q$, the denominator $q$ sets the *scale*: the unit step is divided into $q$ equal parts, and the new small step equals $1/q$ of the former one. The numerator $p$ says *how many* such small steps are taken. Then $p/q$ is the position obtained by the $p$-fold repetition of the small step $1/q$:

$$
\frac{p}{q} \;=\; p \cdot \frac{1}{q}.
$$

The sign shows the side relative to the reference point. Thus $2/5$ is the position obtained by a twofold repetition of the step $1/5$: the unit step is divided into five parts, and two are taken.

The second reading takes $p/q$ as a *new step*: a step that, repeated $q$-fold, gives $p$ former steps. The two readings agree—they describe one commensurability from different sides—but in the present chapter the positional one will be the main one: $p/q$ is first of all a *position* in a commensurable marking, not a new step.

Let us gather the components of the position $p/q$ into a table:

| Component | Meaning |
|---|---|
| sign | the side relative to the reference point |
| $q$ | scale: into how many equal parts the unit step is divided |
| $1/q$ | the small step—the $q$-th part of the unit step |
| $p$ | the number of small steps taken from the reference point |
| $p/q$ | a position in the commensurable marking: $p$ times $1/q$ |

A rational number is precisely a position in a marking carried out with the commensurable step $1/q$. The position $2/5$ is a point standing two small steps from the reference point, each of which is a fifth of the unit step. Commensurability connects two markings—the former one and a finer one—by the relation of their steps.

#### Commensurability Requires the Step to Be a System

Here lies the ontological knot of the whole chapter, and it must be gone through slowly.

The commensurability $p/q$ speaks of the *division* of the former step into $q$ parts. But something can be divided into parts only when this something has an *internal arrangement*—when there is something to divide it into. If the step is taken as an *atom*—as something having no internal distinctions—then there is nothing to divide it into: inside an atom there are no parts, no boundaries along which a division could run. “A third of an atom” is meaningless because an atom is by definition that inside which there are no distinctions, not because it is ruled out.

Commensurability, then, makes sense only where the step is taken as a *system*—as something open to internal distinctions. Then “a third of a step” is meaningful: it is a finer distinction *inside* the step, a boundary drawn where there was no boundary before. But precision is needed here: new boundaries alone are not yet enough. Dividing the step into $q$ parts requires $q-1$ new acts of distinction inside it—but $q-1$ boundaries placed at random would divide the step into *arbitrary*, unequal parts. Rational commensurability requires more: that all $q$ parts obtained be *equal*—be one and the same small step. Therefore a *rule of uniformity* must be added to the $q-1$ boundaries: the parts cut off by the boundaries are one and the same repeated step $1/q$. Without this rule there would simply be a partition of the interval into pieces, not a rational marking. Rationality is not “there are points inside the step” but “the points are generated by a repeated equal small step”: $q-1$ boundaries *plus* uniformity, plus the retained order of the parts. Such a division can be performed only if the step is a system capable of accommodating these distinctions.

This is the work of the same distinction of levels that ToS draws everywhere. One and the same step can be taken as an atom—and then it is indivisible—and as a system—and then it is divisible. Which level of consideration to choose is decided by the task. The integers (Chapter III.1) took the step as an atom: for marking by integer positions the internal arrangement of the step is not needed, and there the step is indivisible. The rational numbers take the step as a system: commensurable marking is precisely a marking in which the step is open to internal distinctions.

*The commensurability of two steps is a relation of their multiplicities: the position $p/q$ is the $p$-fold repetition of the small step $1/q$. Commensurability makes sense only where the step is taken as a system—as something open to internal distinctions. Dividing the step into $q$ equal parts requires not only $q-1$ new boundaries but also a rule of uniformity: all the parts are one and the same small step. A step taken as an atom is indivisible: inside an atom there are no boundaries along which a division could run. Commensurable marking is a marking in which the step is taken as a system, not as an atom.*

#### What Remains to Be Clarified

What has been said rests on the fact that one and the same step—and, in particular, the unit of the marking itself—can be taken now as an atom, now as a system. But Part II established one as the first act of distinction, as an atom. Is there not a contradiction here? This question—about the double status of one—comes up next.

### The Double Status of One

*From the volume — [chapter 3.2, this section](<math/Volume/03 From Naturals to Rationals/02 Rational Numbers.md#the-double-status-of-one>).*

#### An Apparent Contradiction

Commensurability requires the step to be taken as a system—as something open to internal distinctions (§ 2.2). In particular, it requires this of the *unit* of the marking: it is possible to speak of a third of the unit, of two fifths of the unit, only when the unit is divisible, when there is something inside it to divide it into.

But Part II established something else about one. Chapter II.1 showed: one is *the first act of distinction itself*. The first act is that with which every distinction begins, and there are no distinctions inside it: it is itself the boundary that draws a difference, not something along which a boundary runs. In this sense one, as Part II takes it, is *atomic*: “a third of the first act” is as meaningless as “a third of an atom” in general (§ 2.2).

One and the same symbol—“$1$”—thus turns out to be now an atom, now a system. In Part II one is indivisible; in the present chapter one is divided into any number of parts. Does Part III not contradict what Part II established—and itself?

#### Two Levels of Consideration of One

There is no contradiction, and the appearance of it is removed by the same distinction by which the chapter on the integers removed the apparent contradiction about zero (Chapter III.1, § 1.4). The sign “$1$” works at two different *levels of consideration*, and at each it carries its own status.

At the level of *counting*, one is the first act of distinction. The question here is how many acts have been accomplished; one is the answer “one act,” and this act is atomic: it is the boundary of a distinction, and there is nothing to divide it into. This is how Part II established one, and Part III does not revoke this.

At the level of *commensurable marking*, one is something else—an *interval*, not an act. It is the unit interval of the marking, the stretch from the reference point to the position $+1$. And this interval is a system: inside it distinctions can be drawn—points lying between its ends can be marked. At this level one is divisible, and “a third of one” is meaningful: it is a point marked inside the unit interval by an act of finer distinction.

One sign, two levels, two statuses. At the level of counting, “$1$” is the first act, an atom. At the level of marking, “$1$” is the unit interval, a system. This is one observation—that the sign “$1$” is used in two different jobs—rather than two contradictory statements about one object. To ask “so is one divisible or indivisible?” is to fail to notice that the question is underdetermined: it depends on the level. In counting, indivisible. In marking, divisible.

#### The Same Change of Mode as for Zero

It is worth seeing that exactly the move by which Chapter III.1 dealt with zero is repeated here.

With zero it was like this. In the mode of counting (Part II), zero is a mark of the absence of accomplished acts. In the mode of marking (Chapter III.1), zero is the name of the reference point—an existing chosen point. One sign, two modes, two statuses; and Chapter III.1 showed that this is a change of mode, which ToS spells out explicitly, not a contradiction.

With one it is the same. In the mode of counting, one is the first act, an atom. In the mode of marking, one is the unit interval, a system. One sign, two levels, two statuses. And as with zero, this is a change of the level of consideration, not a contradiction. Coordinate marking in general is a different mode from counting: counting asks “how much has been accomplished,” marking asks “where is the position.” The signs “$0$” and “$1$,” passing from counting into marking, change their ontological status together with the mode: zero turns from a mark of absence into the reference point, one from an act-atom into an interval-system. ToS spells out such changes rather than leaving them silent; standard mathematics uses the same signs in both modes without noting the transition, and so the divisibility of one seems something self-evident, whereas it is a property of one only *at the level of marking*.

*The sign “one” works at two levels. At the level of counting (Part II), one is the first act of distinction—an atom, indivisible. At the level of commensurable marking (the present chapter), one is the unit interval—a system, divisible into any number of parts. This is a change of the level of consideration, not a contradiction—the same as for zero (Chapter III.1, § 1.4): zero turns from a mark of absence into the reference point, one from an act-atom into an interval-system. ToS spells out the transition that standard mathematics leaves silent.*

It is convenient to gather the modes in which the sign “one” works into a table:

| Mode | What “one” is | Divisible? |
|---|---|---|
| counting (Part II) | the first act of distinction | no: an atom |
| integer marking (Chapter III.1) | one step of the marking | its inside is not considered |
| commensurable marking (this chapter) | the unit interval | yes |
| the field $ℚ$ (§ 2.6) | the multiplicative unit | yes: inverse elements are defined relative to it |

One sign “$1$,” four modes. In counting, one is an atom; in integer marking, a step into which that mode does not look; in commensurable marking, a divisible unit interval; in the field, the neutral element of multiplication. To mix up the modes would be to take the divisibility or indivisibility of one for its unconditional property, whereas it is a property of one *in the given mode*.

#### What Follows from This

The double status of one has been resolved: at the level of marking one is a divisible interval, and commensurability over it is legitimate. But before building commensurable marking further, we must examine one special case—the one where commensurability is demanded with zero, with a denominator equal to the reference point. This is division by zero, and the next section is about it.

**Formalization of the subtopic:** [[math/db/src/CommensurationQ.v.md|CommensurationQ.v]]

## Division by zero as structural nonsense

*From the volume — [chapter 3.2, this section](<math/Volume/03 From Naturals to Rationals/02 Rational Numbers.md#division-by-zero-as-structural-nonsense>).*

### A Special Case: The Denominator Is the Reference Point

The commensurability $p/q$ sets the fractional step through the denominator $q$—through the number of parts into which the former step is divided (§ 2.2). The denominator is a natural number: into two parts, into three, into five. But what if one demands a commensurability in which the denominator equals *zero*—$p/0$?

Standard mathematics answers this by ruling it out: one may not divide by zero. This exclusion is correct, but in the standard exposition it is presented as a *rule*—as a condition that must be observed because otherwise paradoxes result. ToS answers differently and more deeply: commensurability with zero is *structural nonsense*—the absence of an action as such, not an excluded action—and the matter does not rest on a rule that excludes it.

### There Is Nothing to Commensurate with Zero

Let us examine what the commensurability $p/q$ would mean for $q = 0$.

The commensurability $p/q$, by § 2.2, means: the new step is such that $q$ of its repetitions make up $p$ former ones. Let us substitute $q = 0$. It comes out: the new step is such that *zero* of its repetitions make up $p$ former ones. But zero repetitions are the *absence of an act*—nothing has been repeated, not a single step has been taken. Commensurability at $q = 0$ would require setting a step through what has not been accomplished—defining a measure while relying on the absence of any application of it. This is not a difficult task, nor one that is ruled out—it is the *absence* of a task: there is nothing to set and nothing to set it from.

Let us say the same more precisely—through the *equation of commensurability*. The commensurability $p/q$ requires finding a new step $u$ such that $q$ repetitions of this step make up $p$ former steps:

$$
q \cdot u \;=\; p.
$$

It is here that we must check what becomes of this equation at $q = 0$. Let us substitute: $0 \cdot u = p$. And let us examine two cases.

If $p \neq 0$, the equation $0 \cdot u = p$ *has no solution*: zero repetitions of any step give zero, not $p$; no step $u$ satisfies the condition. There is no commensurability, for there is no step sought.

If, however, $p = 0$, the equation $0 \cdot u = 0$ holds for *any* $u$: every step satisfies it. And this is no better than the first case but the same nonsense from the other side: the equation does not *single out* any definite step; there are too many solutions; the measure is not set. Again there is no commensurability—now from a loss of determinacy rather than from a lack of a solution.

In both cases—$p \neq 0$ and $p = 0$—the condition $q \cdot u = p$ at $q = 0$ ceases to set a measure: either there is no solution at all, or it is not unique and therefore determines nothing. The denominator $q$ is the *number of parts* into which the unit step is divided, the number of repetitions of the small step—neither a coordinate position nor the reference point. And $q = 0$ means an attempt to set a scale through a zero number of parts, not “dividing the reference point”—and a zero number of parts sets no measure. “Dividing by zero” does not go beyond the bounds of what is permitted—it does not even reach the point of being an action: the equation of commensurability at $q = 0$ defines no operation.

### Why Division by Zero Cannot Be “Fixed”

From this one can also see why division by zero cannot be “fixed”—have its definition completed so that it would give a result after all.

From time to time it is proposed to define $p/0$ after all—to declare it equal to infinity or to a special symbol. But every such attempt runs into new incongruities: if $p/0$ is infinity, then what is $0 \cdot$ infinity, and so on. In the standard exposition this looks like a series of technical inconveniences. ToS explains why the inconveniences are ineliminable: there is nothing whose definition could be completed. $p/0$ is not an *underdefined* expression that lacks a value and whose definition could be completed by a felicitous convention. It is an expression that *sets no operation*: commensurability with zero does not “not yet have a value”—it is not a commensurability at all. One cannot complete the definition of what has not been begun; one cannot finish saying an unsaid sentence that has no predicate.

Division by zero is not kept out of the rational numbers by a special exclusion imposed from outside. It *itself* does not enter them—for the same reason for which commensurability in general requires two existing measures, not one. The condition $q \neq 0$ in the construction of the rational numbers is not an exclusion; it is a record of the fact that commensurability is given only where there is something to commensurate with.

*Division by zero in ToS is structural nonsense, not an action that a rule excludes. The commensurability $p/q$ requires finding a step $u$ for which $q \cdot u = p$. At $q = 0$ this equation ceases to set a measure: if $p \neq 0$, there is no solution at all; if $p = 0$, any step satisfies it, and therefore none is determined. The denominator is a number of parts, not a coordinate reference point. Division by zero does not have its definition completed by a felicitous convention, for there is nothing to complete: it sets no operation. The condition $q \neq 0$ is a record of the fact that commensurability requires two existing measures, not an exclusion.*

### What Has Been Examined

The special case has been examined: commensurability is given with a nonzero denominator, and this condition follows from what commensurability is, rather than being brought in by an exclusion. In E/R/R terms this is well-formedness: the denominator-role is a number of parts, and zero parts do not realize it (§ 2.8.3). Now commensurable marking can be recorded formally—we can see how the rational number appears in a rigorous construction. The next section is occupied with this.

**Formalization of the subtopic:** [[math/db/src/CommensurationQ.v.md|CommensurationQ.v]]

## The field of rational numbers

### The Formal Construction

*From the volume — [chapter 3.2, this section](<math/Volume/03 From Naturals to Rationals/02 Rational Numbers.md#the-formal-construction>).*

#### The Rational Numbers in the Standard Library

Commensurable marking has been gone through in prose; let us record it formally. As with the integers, ToS does not build the rational numbers anew: there is a ready construction for them in the standard library of Rocq, and ToS takes it as a working instrument.[^1]

A rational number is given by a record with two fields:

```coq
Record Q : Set := Qmake {
  Qnum : Z;
  Qden : positive
}.
```

The two fields correspond to the two components of commensurability. The field `Qnum`—the numerator—is an integer: a position in the two-sided marking of the integers, how many former steps are taken and on which side of the reference point. The field `Qden`—the denominator—is a number of type `positive`: into how many parts the former step is divided. Here it is worth making a reservation about the word `positive`, so as not to overload it. The type `positive` in Rocq is a *technical* inductive type of the positive integers in binary notation, part of the standard library; it is *not* the philosophical “positivity of existence” of which Chapter III.1 spoke. Its meaning in the given record is simple and purely constructive: `positive` has no zero among its values, and therefore the denominator is *constructively nonzero*. Thereby the condition $q \neq 0$ (§ 2.4) turns out to be *built into the type itself*: the denominator simply cannot be zero, and the formal record does not admit division by zero by the arrangement of the type, not by an exclusion. Philosophically this agrees well with the ToS reading of the denominator as a number of existing parts: the number of parts cannot be zero (§ 2.4)—but the agreement itself should not be read as if the technical type `positive` and ontological positivity were one and the same.

#### The Equality of Fractions

One and the same commensurable position is written by different fractions. The step two of which give one former step and the step four of which give two former steps are one and the same step; the fractions $1/2$ and $2/4$ give one position. Formally this is expressed by the condition of equality of fractions:

$$
\frac{p}{q} = \frac{r}{s}
\quad\text{if and only if}\quad
p \cdot s = r \cdot q.
$$

The fractions $1/2$ and $2/4$ are equal, since $1 \cdot 4 = 2 \cdot 2$. Technical precision is needed here as to how this is arranged in Rocq. The type `Q`, as the record above shows, is a `Record`: a pair of a numerator and a denominator. It is *not* a quotient type—a type in which all equivalent fractions are literally identified and merged into one object. The records `1#2` and `2#4` are *different* objects of type `Q`—different pairs—and by the structural equality of records (`=`) they are *not* equal. Rational equality is given by a *separate* equivalence relation—`Qeq`, which in Rocq is customarily written with the sign `==`; and it is by this relation, by `Qeq`, that the fractions `1#2` and `2#4` are equal. Three things must be distinguished here: the structural equality of records $p/q = r/s$ as pairs (`=` in Rocq); rational equality $p/q \mathrel{==} r/s$, that is, $p \cdot s =
r \cdot q$ (`Qeq`); and the mathematical idea of a *class* of equivalent fractions. The standard library implements the first and the second separately: `Q` is a type of pairs, and `Qeq` is a relation on it; the third—the equivalence class—is a mathematical reading to which `Qeq` gives access, not the literal arrangement of the type `Q`.

This condition—$p \cdot s = r \cdot q$—is the formal record of the fact that one commensurable position is representable by different fractions. At the level of the *ontology of marking*, the rational number is the commensurable position itself: what is common to all the notations $1/2, 2/4, 3/6,
…$—a position independent of the fraction by which it was written.
At the level of the *formal record* of Rocq, this common element is expressed by the relation `Qeq`, not by merging the records into one object: the records remain different, and `==` makes them equal. A concrete fraction—$1/2$ or $2/4$—is only one representation; the rational position is what `Qeq` declares common to them. In the E/R/R analysis (§ 2.8.3) the rational is a *class*-role (by `Qeq`), not a quotient object; this prepares the reading of the point as a class in Chapter 4.3.

#### The Construction via the Field of Fractions

The record via numerator and denominator is not the only way to give the rational numbers. There is another, more general one, and it clarifies the place of the rational numbers among other numerical constructions.

The rational numbers are the *field of fractions* of the integers. The construction of the field of fractions is as follows: a ring without zero divisors is given—in our case the ring of integers—and from it a field is built whose elements are pairs “a numerator from the ring, a nonzero denominator from the ring,” taken with the same identification of equivalent pairs. For the ring of integers, the field of fractions is precisely the rational numbers.

This construction is general: it applies not only to the integers, and in the Part devoted to algebra it will be gone through in full. Here it suffices to note that the rational numbers are the *field of fractions* of a quite definite ring, not an accidental construction, and both records—via numerator and denominator and via the field of fractions—give one and the same object. Rocq uses the first as computationally convenient; the second indicates the place of the rational numbers in the general structure of algebraic constructions.

*ToS takes the rational numbers ready-made from the standard library of Rocq: the type `Q` is a record (`Record`) of the numerator `Qnum` (an integer) and the denominator `Qden` (the type `positive`—a technical type of positive integers, without zero). The nonzeroness of the denominator is built into the type: the formal record does not admit division by zero by its arrangement, not by an exclusion. The type `Q` is not a quotient type: `1#2` and `2#4` are different records, equal not structurally but by the separate rational equality `Qeq` (the sign `==`), that is, when $p \cdot s = r \cdot q$. The rational position is what `Qeq` declares common to all such records.*

#### What Has Been Recorded

Commensurable marking has received a formal record. Next the chapter turns to what this marking gives that is new compared with the integers—to the property of being a *field*.

### The Rational Numbers as a Field

*From the volume — [chapter 3.2, this section](<math/Volume/03 From Naturals to Rationals/02 Rational Numbers.md#the-rational-numbers-as-a-field>).*

#### What Commensurability Adds

Commensurable marking has been built and recorded. It is now worth asking what it gives *beyond* what the integers gave—what the structural gain of the transition to the rational numbers consists in.

This gain lies in *division*. On the integers addition, subtraction, and multiplication were performed, and the result was each time an integer: the integers are closed under these three operations. But division takes an integer out of the integers: in the integers $7$ cannot be divided by $3$—there is no integer position that would correspond to a third of seven steps. Commensurable marking has given precisely this missing position: $7/3$ is a point of the commensurable marking standing seven steps divided by three from the reference point. In the rational numbers, division—by a nonzero number—always has a result, and this result is a rational number.

This structural difference has an exact name. The integers are a *ring*; the rational numbers are a *field*. Let us examine what these two words mean.

#### Ring and Field

A *ring* is a number system in which addition, subtraction, and multiplication are defined, and none of the three leads outside it. The integers are a ring: the sum, difference, and product of integers are always integers. But division is not among the operations of a ring: a ring does not require every element to have a *multiplicative inverse*—one such that the product of the element by it gives one. The integer $2$ has no such inverse among the integers: the number that gives one in a product with two is $1/2$, and $1/2$ is not an integer.

A *field* is a ring in which, over and above the three operations, there is a fourth as well: every element except zero has a multiplicative inverse, and therefore division by every nonzero element is performable. The rational numbers are a field: every nonzero rational number $p/q$ has a multiplicative inverse—$q/p$—and their product is one.

The transition from ring to field is precisely the structural gain of commensurable marking. The integers are a ring because they mark with a whole step, and the multiplicative inverse of an integer does not, generally speaking, fall into integer positions. The rational numbers are a field because they mark with a commensurable step, and the multiplicative inverse always finds itself a commensurable position. A field is a ring in which commensurability has made division performable everywhere—except at zero.

#### The Inverse Element Exists Positively

About the multiplicative inverse element something must be said separately—exactly what the chapter on the integers said about the opposite element (Chapter III.1, § 1.7).

The multiplicative inverse of a nonzero rational number $p/q$ is mathematically written as $q/p$—numerator and denominator change places. A technical reservation about the sign is needed here. In $ℚ$ the numerator can be negative (the field `Qnum` is an integer, $ℤ$), while the denominator in the implementation of `Q` must be positive (the type `positive`). Therefore, with a negative numerator $p$, the notation $q/p$ cannot be understood literally—$p$ cannot stand in the denominator. Under inversion the sign *is carried over into the numerator*: the inverse of $(-3)/4$ is $-4/3$, not $4/(-3)$. In general form, the inverse fraction of $p/q$ with negative $p$ is written as $-q/|p|$; the denominator remains positive. This is the same coordinate role of the sign as everywhere (Chapter III.1): the sign belongs to the numerator-position, while the denominator is a number of parts and is therefore positive.

It is easy to take “inverseness” for some deficiency or for a negation—to suppose that the inverse element is something opposite to the existence of the original. This would be an error of the same kind as taking a negative number to exist “in the minus” (Chapter III.1, § 1.1). The inverse element is a *positively existing* rational number—a commensurable position just like $p/q$, deficient in nothing.

Its “inverseness” is an *operational characteristic*, not an ontological status. To call $q/p$ the inverse of $p/q$ is to say one thing about it: the product of $p/q$ by $q/p$ is one. This is a property of the *operation*—of what comes out in multiplication—not a property of existence. In the same way, the opposite element in the integers (Chapter III.1, § 1.7) was a positively existing position with the operational property “in a sum with the original it gives zero.” In both cases the word “opposite” or the word “inverse” points to the operational role of the element, not to a deficient mode of its existence. The inverse element is—and is positively; it is called inverse by virtue of what the operation gives.

*The integers are a ring: addition, subtraction, and multiplication do not lead outside them, but not every element has a multiplicative inverse. The rational numbers are a field: every nonzero element $p/q$ has the multiplicative inverse $q/p$, and division by a nonzero number is performable everywhere. The transition from ring to field is the structural gain of commensurable marking. The inverse element $q/p$ exists positively—it is a full-fledged commensurable position; its “inverseness” is an operational characteristic (the product gives one), not a deficient mode of existence—just like the opposite element of the integers.*

#### The Rational Numbers Are the First Field

It is worth noting the place of the rational numbers in the general structure of number systems, to which the chapter will return in the Part on algebra.

The natural numbers were not a field—there is not even subtraction everywhere in them. The integers are a ring, but not a field. The rational numbers are the *first field* arising on the path of ToS from the act of distinction: the first number system in which all four operations of arithmetic are performable, division by a nonzero number included. This statement is worth refining by mode. The rational numbers are a field as the *standard algebraic system* $ℚ$—the one in which both coordinate sides are unbounded and in which addition, multiplication, and inverses are defined everywhere (except for division by zero). It is precisely the fullness of the four operations, taken over the whole of $ℚ$, that is the property of a field; and it belongs to $ℚ$ as the full coordinate system of commensurable displacements. In the Part devoted to algebra, the field of rational numbers will become the ground for further constructions; here it suffices to note that commensurable marking has brought the number system to the fullness of the four operations—and this fullness, taken over the whole standard $ℚ$, is what is called a field.

#### What Has Been Established

The rational numbers have been recognized as a field—a number system with four performable operations. The next section turns to what commensurable marking gives *inside* the unit interval—to its divisibility.

**Formalization of the subtopic:** [[math/db/src/CommensurationQ.v.md|CommensurationQ.v]]

## Divisibility of the unit segment

*From the volume — [chapter 3.2, this section](<math/Volume/03 From Naturals to Rationals/02 Rational Numbers.md#the-divisibility-of-the-unit-interval>).*

### The Unit Interval as a System of Positions

Commensurable marking has been recognized as a field. It is now worth looking at what this marking gives *inside* one step—inside the unit interval, the stretch from the reference point to the position $+1$.

The unit interval, taken at the level of marking, is a system (§ 2.3): it is open to internal distinctions, and points can be marked inside it. These points are commensurable positions lying between the reference point and the unit: $1/2$ is the midpoint of the interval, $1/3$ and $2/3$ are the points dividing it into three, and so on. The unit interval is thus not an empty stretch but a *system of commensurable positions* enclosed between its two ends.

### The Interval Is Divided into Any Number of Parts

How many distinctions can be drawn inside the unit interval? Any number.

The interval is divided in two—the point $1/2$ is marked. It is divided in three—$1/3$ and $2/3$ are marked. It is divided into $n$ parts—for every $n \ge 2$ the interior positions $1/n, 2/n, …, (n-1)/n$ are marked. For every natural $n \ge 2$ such a division gives interior points: the commensurability $1/n$ sets a small step $n$ of which make up the unit, and this step is a legitimate commensurable position. For $n = 1$ the division is trivial: no interior points arise—the interval remains a single part, which agrees with the emptiness of the list $1/n, …, (n-1)/n$ for $n = 1$.

Moreover, division does not stop at what has once been carried out. Between two already marked points of the unit interval a new one can be marked—one more, finer distinction can be drawn. This can also be indicated by a formula: if $a/b < c/d$ are two commensurable positions, then between them lies, for example, their *mediant*

$$
\frac{a + c}{b + d},
$$

a new commensurable position obtained from the two given ones. Thus between $1/3$ and $1/2$ lies the mediant $2/5$; between $2/5$ and $1/2$, the mediant $3/7$; and so on without limit. The full theory of the density of $ℚ$—that between *any* two rational positions there lies a rational one, and indeed infinitely many—the chapter does not unfold here; that is the subject of later Parts. Here it suffices to see that commensurable marking admits repeated internal distinction: the unit interval as a system is open not merely to some single depth of distinctions but to ever finer ones—however many of them have been drawn, the next one can be drawn.

This is the work of the same distinction of levels that has run through the whole chapter. The unit interval is divisible not because it has been made so but because it is taken as a system; and every division is the performance of a new act of distinction inside this system. Dividing an interval into parts is not the breaking up of a ready thing but the drawing of distinctions where there were none before.

### The Sign of a Rational Position

It is worth returning briefly to the sign—now as applied to rational positions. For exactly what the chapter on the integers established about the sign works here (Chapter III.1, § 1.5).

The rational position $-3/4$ is a position in the commensurable marking with step $1/4$, standing three such steps from the reference point on the side that convention has marked with the minus. The minus sign attached to it carries—as with an integer—a *side*, not a deficient existence. The position $-3/4$ itself is an existing point of the commensurable marking and exists positively, on a par with any other. Commensurability brings nothing new into the picture of the sign: it has only made the marking denser, adding positions between the integers, while the two sides of the reference point and the meaning of the sign have remained the same as Chapter III.1 established them.

And the asymmetry of the two sides is the same as with the integers, and it must be understood in the same way. Commensurable marking is built over the two-sided marking of the integers and inherits its arrangement. As Chapter III.1 showed (§ 1.3, § 1.5), the minus side is *not* an ontological descent below what is present and is *not* finite: it is the second coordinate orientation, extendable in the same way as the plus side. What commensurable marking inherits from the integers is the *coordinate meaning of the sign*, not a finiteness of the minus side: the minus of a rational number does not mean negative existence—it means the opposite orientation of a displacement relative to the reference point. Splitting the step makes the marking *denser*—it adds positions between the integers on both sides of the reference point—but both sides remain equally extendable. There is an asymmetry of plus and minus, but it lies in the *status* of the sides, not in their extent: the plus direction coincides with the direction in which the series is generated, the minus direction is a purely coordinate mirror. As a coordinate system $ℚ$ is symmetric; this symmetry is the symmetry of the coordinate record, not the symmetry of positive and negative existence.

*The unit interval, taken at the level of marking, is a system of commensurable positions. It is divided into any number of equal parts: for every $n \ge 2$ the positions $1/n, …, (n-1)/n$ are marked; and between any two marked points a new one can be marked. Division is the drawing of new acts of distinction inside the interval, not the breaking up of a ready thing. The sign of a rational position carries a side, as with an integer: the minus is a coordinate orientation, not negative existence. $ℚ$ is symmetric as a coordinate system; the asymmetry of plus and minus lies in the status of the sides, not in the finiteness of one of them.*

### What Has Been Shown

Commensurable marking has been gone through to the end: it has been built, recorded, recognized as a field, and its divisibility inside the unit interval has been shown. Next the chapter sums up and outlines what unfolds beyond the rational numbers. This is the subject of the concluding section.

**Formalization of the subtopic:** [[math/db/src/CommensurationQ.v.md|CommensurationQ.v]]

## Countability of the rationals: the Calkin–Wilf tree

### What Countability Means in the Theory of Systems

*From the volume — [chapter 3.3, this section](<math/Volume/03 From Naturals to Rationals/03 Countability of the Rationals.md#what-countability-means-in-the-theory-of-systems>).*

#### The Question Left by the Previous Chapter

Chapter III.2 built the rational numbers—a coordinate marking with a commensurable step—and at the end it left a question that it had only indicated. The rational numbers are positions of a commensurable marking, and this marking is not completed: after every position reached there is a next one; every interval is divisible still more finely. Can one then speak of the rational numbers as a *list*—enumerate them one after another so that every one is reached?

This question—about the *countability* of the rational numbers—is the subject of the present chapter. But before answering it, we must agree on what the word “countability” means in ToS at all. Standard mathematics and ToS understand it differently, and the difference is not verbal.

#### Countability in the Standard Exposition

The standard definition is as follows. A set $X$ is called *countable* if there exists a bijection $f \colon ℕ \to X$—a one-to-one correspondence between the natural numbers and the elements of $X$. A set is countable if such a function *exists*.

In this definition two things are taken as self-evident. The first: $ℕ$ and $X$ are taken as *ready sets*—completed collections lying at hand, between which a correspondence is established. The second: countability is the *existence* of a function—a fact that the function is there in principle, regardless of whether it has been presented.

For standard mathematics both assumptions are habitual and work. And it is worth saying directly at once: ToS does *not* declare the standard definition inapplicable. The property of countability itself can perfectly well be expressed formally too—as a statement about the injectivity and surjectivity of some function; it is in precisely this form that it is proved in Rocq, and ToS uses this proof. The difference between ToS and the standard exposition lies not in the standard notion’s being inapplicable but in the *methodological form* that ToS requires of countability. As Part II already showed, ToS does not take infinite collections as ready (the principle $P4$): the natural number series is a potentially continuable series, not a completed set; and the rational numbers, as Chapter III.2 showed, are a potential marking, not a completed set. Therefore ToS requires of countability not merely a *statement of the existence* of a correspondence but a stronger form: an *explicit traversal* that can be computed, traced step by step, and inverted. Not “the function is there in principle,” but “here is the procedure, and it works.” Countability in ToS is read operationally—and the chapter goes on to build this operational form.

#### Countability as a Traversal Procedure

ToS redefines countability operationally.

*A collection is countable if there exists a constructive procedure that, for every natural number $n$, builds the $n$-th element of the traversal, and an inverse procedure that, for every element, finds its index.*

This is a *working possibility*, not a “fact about a set.” Countability in this sense means: one can start the traversal, and the traversal will reach any element in a finite number of steps. Not “a bijection between two ready collections exists,” but “there is a procedure, and it works”: an index is presented—the procedure builds the element; an element is presented—the procedure finds the index.

It is worth stipulating that this is a *strengthened* form of countability. Ordinary countability in standard mathematics can be given in different ways—by a surjection $ℕ \to X$, an injection $X \to ℕ$, a bijection, or an enumeration—and not every one of these forms requires being able to *effectively find the index* of a presented element. The requirement of an inverse procedure—“from an element, find its index”—is stronger than the minimal one: it is effective indexing with computable inversion. In this chapter ToS takes precisely the strong, operational form: not only the procedure $n \mapsto x_n$ but also its inverse. This is a working strengthening, and it is chosen for a reason: for the rational numbers such a strengthened form, as the chapter will show, is available—the traversal of the Calkin–Wilf tree is invertible, and the inverse pass is also built explicitly.

The difference from the standard definition lies in what is being spoken of, not in rigor. The standard definition speaks of a *correspondence between sets*; the operational one, of a *procedure* that can be started and traced. The standard one asks “does a function exist”; the operational one, “is there a traversal, and does it reach.” For a collection that is a potential marking rather than a completed set, only the second is meaningful: one cannot establish a correspondence with what has not been gathered into a ready whole—but one can set a procedure that traverses this potential.

#### What Remains to Be Shown

The countability of the rational numbers thus means the presence of a *working traversal procedure*—one by which every rational number is reachable in a finite number of steps and which assigns an index to every rational number—not the existence of a bijection with a ready set.

The present chapter will present such a procedure. Instead of referring to an existence theorem, it will build the traversal explicitly—trace its arrangement and show that it reaches every rational number. First, however, we must say why an explicit construction is necessary here and a reference to existence is not enough. This is how the chapter continues.

### What an Explicit Bijection Is Needed For

*From the volume — [chapter 3.3, this section](<math/Volume/03 From Naturals to Rationals/03 Countability of the Rationals.md#what-an-explicit-bijection-is-needed-for>).*

#### The Standard Proof of Countability

Standard mathematics proves that the rational numbers are countable, and proves it briefly. The argument runs as follows. Every rational number is a pair—a numerator and a denominator—that is, the rational numbers are a subset of the product of the integers by the nonzero integers. The product of two countable collections is countable—this is a well-known theorem. Hence its subset is countable as well. Therefore the rational numbers are countable.

The proof is correct, and within standard mathematics there is nothing to object to in it. It is only worth noting by what exactly it proves countability. It proves it *through general theorems*: it refers to the theorem on the countability of products and subsets, which in turn refers to its own grounds, and in the end it is asserted that a bijection between the natural and the rational numbers *exists*. Such a route is correct—but it hides the very *mechanism* of the traversal: what the bijection is, how it is arranged, what it gives on the input $n = 5$ or $n = 100$—none of this is directly visible from a proof through general theorems. One should not, however, fall into caricature: standard mathematics is *not* limited to this abstract route—textbook proofs often give an explicit diagonal enumeration of pairs, as well as traversals of trees such as the Calkin–Wilf or the Stern–Brocot tree. ToS does not reproach the standard approach for a lack of rigor. It merely *chooses*, of the two possible routes, the explicit one rather than the abstract one: to build a concrete enumeration function and its inverse pass, rather than to refer to the theorem on the countability of products.

#### Why This Is Not Enough for the Theory of Systems

For ToS such a proof is unsatisfactory—and unsatisfactory in substance, not in rigor.

Countability in ToS (§ 3.1) is the presence of a *working traversal procedure*, not the existence of a bijection. To say “a bijection exists” is to answer a different question. The operational understanding of countability asks: *is there a traversal, and does it reach every element*? The answer “a function carrying out the traversal exists in principle” does not close this question: the existence of a function and the presence of a procedure that can be started and traced are not one and the same.

To refer to an existence theorem is to make a move that ToS everywhere marks specially: to pass from the question “how to build it” to the question “is there one, by a theorem.” ToS does not rule out such a move in standard mathematics, but it is not itself content with it: for ToS, *to exist* is to be built, actualized by a concrete act, not to be derivable from a theorem as an abstract possibility. Countability proved by reference to existence remains a statement that a traversal *could be*; countability in the sense of ToS requires that the traversal *be* presented.

#### An Explicit Procedure Is Required

Hence what the present chapter must do. Not refer to a theorem but *present* a traversal: set a concrete procedure that can be computed, traced step by step, and checked to reach every rational number.

And such a procedure exists. It is called the *Calkin–Wilf enumeration*, and it is arranged so that it builds a rational number from every index and the index from every rational number, and builds them *computably*: every step is a concrete action that can be performed and checked. ToS formalizes this enumeration completely—and formalizes it, importantly, *constructively*: without references to abstract existence theorems, by construction alone.

*The standard proof of the countability of the rational numbers refers to existence theorems: a bijection between the natural and the rational numbers exists. ToS is not content with this: for it, countability is the presence of a working traversal procedure, not the existence of a function. Therefore the chapter does not refer to a theorem but presents the traversal explicitly—a concrete, computable procedure that builds a rational number from an index and an index from a rational number. This procedure is the Calkin–Wilf enumeration.*

#### Toward the Construction of the Enumeration

The Calkin–Wilf enumeration rests on one elegant structure—a tree in which the rational numbers are placed so that its traversal becomes direct and visual. The chapter begins the construction with this tree.

### The Calkin–Wilf Tree

*From the volume — [chapter 3.3, this section](<math/Volume/03 From Naturals to Rationals/03 Countability of the Rationals.md#the-calkinwilf-tree>).*

#### The Positive Rational Numbers as Pairs

The construction of the traversal begins with the positive rational numbers—with the positions of the commensurable marking on one side of the reference point. It is on them that the traversal will be set; its extension to all the rational numbers, together with zero and the negative side, is added afterward and simply (§ 3.5).

A positive rational number is taken here via a *pair* of natural numbers—a numerator and a denominator.[^2] In Rocq this is written as follows:

```coq
Definition QPos := (positive * positive)%type.
```

The type `QPos` is the type of *all* positive pairs $(a, b)$: the first component is the numerator, the second the denominator. Two reservations are needed here. The first concerns the type `positive`. In the standard library of Rocq, `positive` is a separate *technical* type of positive natural values in binary notation; it is not identical to the type `nat` with the condition $n > 0$, and it is not the primary series $ℕ$, beginning with one, of which Part II spoke. Its role in this chapter is simple and purely auxiliary: it guarantees that the numerator and the denominator are positive, and in particular that the denominator is not zero. The second reservation concerns the relation between pairs and rational *values*. The type `QPos` contains all pairs, including reducible ones: $(2, 4)$ and $(1, 2)$ are different elements of `QPos`. But the Calkin–Wilf tree, as the chapter will show, enumerates precisely those pairs in which the numerator and the denominator are *coprime*; these irreducible pairs serve as the *canonical representatives* of the positive rational numbers. Taking a positive rational number via a pair is convenient in that it removes from the very start any concern about the sign and about zero: a pair of `positive` admits neither, by the arrangement of the type.

#### The Root and Two Children

The Calkin–Wilf tree places the positive rational numbers at its nodes so that each one enters the tree *exactly once*. It is arranged by three rules.

The *root* of the tree is the fraction $1/1$:

```coq
Definition cw_root : QPos := (1, 1).
```

The *left child* of a node $a/b$ is the fraction $a/(a+b)$; the *right child* is the fraction $(a+b)/b$:

```coq
Definition cw_left  (ab : QPos) : QPos :=
  let (a, b) := ab in (a, a + b).
Definition cw_right (ab : QPos) : QPos :=
  let (a, b) := ab in (a + b, b).
```

From the root $1/1$, to the left lies $1/2$, to the right $2/1$. From $1/2$, to the left $1/3$, to the right $3/2$. From $2/1$, to the left $2/3$, to the right $3/1$. And so on without end: every node gives two children; the tree branches infinitely.

#### Three Properties of the Tree

The Calkin–Wilf tree is not an arbitrary layout of fractions at nodes but a structure with three properties, and all its strength lies in these properties.

*The first: every positive rational number stands in the tree, and stands there exactly once.* Precision is needed here about what is to count as “the same” number. If a rational number is understood as a *value*, then each positive rational value appears in the tree exactly once—no omissions, no repetitions. If, however, a fraction is understood as a *raw pair* of a numerator and a denominator, then the tree enumerates only the *irreducible* pairs, not all pairs: a reducible notation like $2/4$ does not appear in the tree—it is already represented by the node $1/2$. In other words, the tree traverses the irreducible pairs as canonical representatives, and in this sense each positive rational value is reached once.

*The second: every fraction in the tree is irreducible.* In each node the numerator and the denominator are coprime—they have no common divisor greater than one. The tree does not generate $2/4$ or $3/6$; it generates $1/2$ at once, in irreducible form. This property is not brought in by a check but follows from the arrangement of the tree: the root $1/1$ is irreducible, and both rules—the left child and the right—preserve irreducibility. ToS proves this formally—by a theorem that the greatest common divisor of the numerator and the denominator in each node equals one.[^3]

*The third: the tree is binary.* Every node has exactly two children—left and right. This is what makes the tree suitable for traversal: the path to any node is a finite sequence of choices “left or right,” and such a sequence, as the next section will show, can be recorded by a number.

*The Calkin–Wilf tree places the positive rational numbers at its nodes: the root is $1/1$, the left child of a node $a/b$ is $a/(a+b)$, the right one is $(a+b)/b$. The tree has three properties: every positive rational number stands in it exactly once; every fraction in it is irreducible (which ToS proves formally); the tree is binary—every node has two children. It is these properties that make the tree the basis of the traversal of the rational numbers.*

#### From the Tree to the Traversal

The tree has been built, and its three properties named. But the tree by itself is not yet a traversal: it places the rational numbers at nodes, but it does not line them up in a sequence numbered by the natural numbers. To obtain a traversal—a procedure that gives the $n$-th rational number from the index $n$—one must go through the nodes of the tree in some order. How this order is set and how it connects the natural numbers with the nodes is examined in the next section.

### The Traversal of the Tree: Navigation by a Binary Path

*From the volume — [chapter 3.3, this section](<math/Volume/03 From Naturals to Rationals/03 Countability of the Rationals.md#the-traversal-of-the-tree-navigation-by-a-binary-path>).*

#### The Path to a Node Is a Sequence of Choices

The Calkin–Wilf tree places the positive rational numbers at nodes (§ 3.3). To obtain a traversal from it, the nodes must be connected with the natural numbers—so that a node is found for every index, and an index for every node. One simple observation about the arrangement of the tree makes this possible.

To every node of the tree there leads a *unique path* from the root. The tree is binary: from every node there are two exits—left and right. Hence the path from the root to any node is a finite sequence of choices: left, right, left again, and so on to the required node. The root is the empty path, a sequence of zero choices. Its left child is a sequence of one choice, “left”; its right child, of one choice, “right.” And so on: to every node corresponds its own sequence of choices, belonging to it alone, and to every finite sequence of choices corresponds its own node.

#### A Sequence of Choices Is Recorded by a Number

A finite sequence of choices “left or right” can be recorded by a *number*—and this is the key to the whole traversal.

A natural number in binary notation is nothing other than a finite sequence of binary digits. ToS uses this directly. The path to a node is encoded by a natural number according to three rules: the number $1$ is the path to the *root*; if a number $p$ encodes the path to some node, then the number written as $p$ with an appended binary zero encodes the path to its *left* child, and $p$ with an appended binary one, the path to its *right* child. In Rocq, where a natural number of type `positive` is itself built from binary constructors, this is written directly:

```coq
Fixpoint cw_node (p : positive) : QPos :=
  match p with
  | xH    => cw_root            (* 1 = root *)
  | xO p' => cw_left  (cw_node p')   (* left child *)
  | xI p' => cw_right (cw_node p')   (* right child *)
  end.
```

The function `cw_node` reads a number as a path and goes through the tree from the root to the required node.[^4] The constructor `xH`—one—gives the root. The constructors `xO` and `xI` intuitively correspond to adding one more binary step to an already given path—a passage to the left or to the right child: `xO` leads to the left child of the node to which the rest of the path leads, `xI` to the right one. The technical details of the order of bits in the inductive representation of the type `positive` do not matter here; one thing matters: each of the two constructors unambiguously encodes the next passage through the tree. Thus every number of type `positive` is read as a route through the tree, and to every route corresponds a node—a positive rational number.

#### The Enumeration

It remains to connect with the nodes the *natural numbers* of the traversal—$0, 1, 2, 3, …$—rather than numbers of type `positive`, so that the traversal starts from zero, as befits an enumeration. This is done by a shift by one:

```coq
Definition enum_QPos (n : nat) : QPos :=
  cw_node (Pos.of_nat (S n)).
```

The enumeration `enum_QPos` takes a natural number $n$, adds one to it, and reads the result as a path through the tree. The shift by one is needed because paths are numbered from one (path $1$ is the root), while the traversal is numbered from zero.

Let us trace its first steps. Index $0$: path $1$, the root—the fraction $1/1$. Index $1$: path $2$, which is a binary zero appended to one—the left child of the root, the fraction $1/2$. Index $2$: path $3$, a binary one appended to one—the right child of the root, $2/1$. Index $3$: path $4$—the left child of the node with path $2$, that is, the left child of the fraction $1/2$—$1/3$. Index $4$: path $5$—the right child of the fraction $1/2$—$3/2$. The traversal lines up the positive rational numbers in a sequence:

$$
\tfrac{1}{1}, \;\; \tfrac{1}{2}, \;\; \tfrac{2}{1}, \;\;
\tfrac{1}{3}, \;\; \tfrac{3}{2}, \;\; \tfrac{2}{3}, \;\;
\tfrac{3}{1}, \;\; …
$$

This is the Calkin–Wilf enumeration: a procedure that, from every index $n$, builds the $n$-th positive rational number, and builds it *computably*—every step is a concrete action: add one, read the binary digits, go through the tree.

*The path from the root of the tree to any node is a finite sequence of choices “left or right,” and such a sequence is recorded by a natural number in binary form: one is the root, an appended binary zero is the left child, an appended one is the right child. The function `cw_node` reads a number as a path and finds the node; the enumeration `enum_QPos` shifts the numbering to zero and builds a positive rational number from the index $n$. The first terms of the traversal are $1/1, 1/2, 2/1, 1/3, 3/2, …$. This is a computable procedure: every step is a concrete action.*

#### What Is Missing for a Bijection

Half the work is done: there is a procedure that builds a rational number from an index. But countability in the sense of ToS (§ 3.1) also requires the converse—a procedure that finds the index of a rational number—and requires a proof that the two procedures exactly invert each other. With this—the inverse procedure and the proof of the bijection—the chapter is occupied next.

### The Inverse Procedure and the Bijection

*From the volume — [chapter 3.3, this section](<math/Volume/03 From Naturals to Rationals/03 Countability of the Rationals.md#the-inverse-procedure-and-the-bijection>).*

#### From a Fraction to Its Index

The enumeration builds a fraction from an index (§ 3.4). Countability in the sense of ToS also requires the converse: from a fraction, its index. This inverse procedure is arranged as transparently as the direct one, and it rests on the same connection of a node with a path.

A positive rational number $a/b$ is given. To find its index is to trace the path from its node *back* to the root. This is done according to the arrangement of the tree. If $a = b$, the fraction is $1/1$—the root itself; the path is empty. If $a < b$, the fraction is the *left* child of some node: the left child of a node $c/d$ is $c/(c+d)$, so the parent node is recovered as $a/(b-a)$. If $a > b$, the fraction is a *right* child, and the parent is $(a-b)/b$. Repeating this step, we climb from a node to its parent, from the parent to its parent, and so on to the root, recording along the way whether each node was a left or a right child. In Rocq this is written as follows:

```coq
Fixpoint path_to_node_fuel (fuel : nat) (a b : positive)
  : positive :=
  match fuel with
  | O => xH
  | S fuel' =>
      if (a =? b) then xH
      else if (a <? b)
           then xO (path_to_node_fuel fuel' a (b - a))
           else xI (path_to_node_fuel fuel' (a - b) b)
  end.
```

The climb to the root is always finite—the number of steps is bounded by the sum of the numerator and the denominator—and this sum is passed as the first argument.[^5] The path traversed, read as a number, is what is sought; subtracting one from it gives the index in the traversal:

```coq
Definition index_of_QPos (ab : QPos) : nat :=
  Pos.to_nat (path_to_node ab) - 1.
```

#### The Two Procedures Invert Each Other

There are, then, two procedures: the direct one—from index to fraction—and the inverse one—from fraction to index. For them together to make up a bijection, they must *exactly invert* each other: passing from an index to a fraction and back, one returns to the same index; passing from a fraction to an index and back, one returns to the same fraction.

ToS proves both—by two round-trip theorems. The first: for every path laid through the tree, the inverse procedure recovers exactly this path. The second: for every irreducible fraction taken to an index and back, exactly this fraction is recovered.[^6] The condition of irreducibility in the second theorem is essential: the inverse procedure recovers a fraction correctly only for irreducible fractions—but the tree, as § 3.3 showed, contains no others, so the condition is satisfied for every one of its nodes.

#### The Main Theorem

Hence the main theorem of the chapter: the enumeration of the positive rational numbers is a bijection.

```coq
Theorem Q_positive_countable :
  (forall n m, enum_QPos n = enum_QPos m -> n = m) /\
  (forall a b, Z.gcd (Z.pos a) (Z.pos b) = 1%Z ->
     exists n, enum_QPos n = (a, b)).
```

The theorem asserts two things about the enumeration. The first half: it is *injective*—different indices correspond to different fractions; the traversal does not repeat itself. The second: it is *surjective*—every irreducible fraction is reached by the traversal; none is omitted. Injectivity and surjectivity together mean that the enumeration is a one-to-one correspondence between the natural numbers and the positive rationals. The countability of the positive rational numbers has been proved—and proved by presenting a working traversal, not by reference to existence.

One thing must be said specially about this proof. It is *fully constructive*: it is carried out by construction alone, without a single reference to abstract principles of existence. In particular, it does not use the Law of Excluded Middle—in any form. For ToS this is essential: countability here is not only *asserted* but also *built*—and this construction is a full-fledged proof that the statement is true. A constructive proof is no less a proof than any other: a procedure has been presented every step of which can be computed and checked, and it has been proved—rigorously—that this procedure traverses all the positive rational numbers, omitting nothing and repeating nothing. That the statement of countability is true is secured by the very traversal presented and by the proofs of its properties; “built” is not opposed here to “proved” but is the way in which ToS proves.

#### All the Rational Numbers

What has been proved—and proved *formally*, by the theorem `Q_positive_countable`—concerns the *positive* rational numbers in irreducible representation. The extension of the traversal to *all* rational numbers—together with zero and the negative side—is now also secured by theorems: both the direct pass (a surjection) and the inverse one (from a rational, its index), and with them the complete bijection $ℕ \leftrightarrow ℚ$. The chapter gives the formula of the traversal and points to the theorems that close it.

The negative rational numbers are the same positive positions taken on the other side of the reference point (Chapter III.2, § 2.7); zero is the reference point itself. The traversal of all rational numbers is obtained from the traversal of the positive ones as follows. Zero is given the index $0$; then the indices alternate—odd ones carry the positive copy of the traversal, even ones (except zero) the negative one. In explicit notation, if $\operatorname{enum}_{ℚ^+}$ is the traversal of the positive rationals built above, the complete traversal $E \colon ℕ \to ℚ$ is given as follows:

$$
E(0) = 0, \quad
E(2n+1) = +\operatorname{enum}_{ℚ^+}(n), \quad
E(2n+2) = -\operatorname{enum}_{ℚ^+}(n).
$$

Every rational number—positive, negative, or zero—receives its own index in this alternation, and to every index corresponds exactly one rational number.

Here one must be exact about the status of this step—and it is now *closed*. In the file `Countability_Q.v` the formula given above is implemented literally: the function `enum_Q` sets $\operatorname{enum}_ℚ(0)=0$, assigns the positive copy of the traversal to an odd index, and the negative one to an even index (except zero). An *inverse* function `index_of_Q` is built for it: for an arbitrary rational—through reduction to irreducible form and the inverse pass for the positive ones—it finds its index, handling zero, plus, and minus. Both have been proved mutually inverse—by the theorems `enum_Q_index_id` ($\texttt{enum\_Q} (\texttt{index\_of\_Q} q) \mathrel{==} q$) and `index_of_Q_enum_id` ($\texttt{index\_of\_Q} (\texttt{enum\_Q} n) = n$)—and the theorem `Q_bijection` connects them:

`(forall n, index_of_Q (enum_Q n) = n)  /\ (forall q, enum_Q (index_of_Q q) == q)`.

This is a *complete bijection $ℕ \leftrightarrow ℚ$ with computable inversion*—now not only for the positive rationals but for the whole of $ℚ$, constructively and *without a single axiom* (`Print Assumptions
Q_bijection`: “Closed under the global context”).

One precision of formulation remains—not a limitation but the right measure. The bijection connects $ℕ$ with $ℚ$ *taken up to* `Qeq`: the inverse pass goes through the reduction `Qred`, so that $2/4$ and $1/2$ receive one index. It cannot be otherwise—on raw notations of fractions there is no bijection, for $2/4$ and $1/2$ are different notations of one number (§ 2.5). Hence `index_of_Q_enum_id` is exact on $ℕ$ (equality of indices), while `enum_Q_index_id` holds up to `Qeq` on $ℚ$; together this is precisely a bijection of rational *values*.

*The inverse procedure `path_to_node` traces, from a fraction, the path from its node to the root and finds the index. Two round-trip theorems prove that the direct and the inverse procedures exactly invert each other. The main theorem `Q_positive_countable` asserts that the enumeration is injective and surjective—that is, it is a bijection for the *positive* rational numbers. The proof is fully constructive, without the Law of Excluded Middle: countability is not merely asserted but built—and the construction is the way of proving it. The traversal of all rational numbers—with zero and the negative side—is implemented by the function `enum_Q` according to the formula $E(0)=0$, $E(2n+1)=+\operatorname{enum}(n)$, $E(2n+2)=-\operatorname{enum}(n)$; the inverse pass `index_of_Q` is built for it, and the theorem `Q_bijection` proves that they are mutually inverse—a complete bijection $ℕ \leftrightarrow ℚ$ (up to `Qeq`, 0 axioms) now for the whole of $ℚ$.*

#### What Has Been Proved

The countability of the rational numbers has been proved—by building an explicit, computable, constructively grounded traversal. It remains to understand what this result means ontologically: what the rational numbers turn out to be, given that they can be traversed in this way. The chapter turns to this in the next section.

### What Countability Means Ontologically

*From the volume — [chapter 3.3, this section](<math/Volume/03 From Naturals to Rationals/03 Countability of the Rationals.md#what-countability-means-ontologically>).*

#### The Rational Numbers Are Reachable by a Traversal

The countability of the rational numbers has been proved by building a traversal (§ 3.5). It is now worth saying what this result means in substance—what the rational numbers turn out to be, given that they can be traversed in this way.

First of all, what countability does *not* mean. It does not mean that all the rational numbers are gathered into a ready, completed collection that the traversal “counts over.” Chapter III.2 showed: the rational numbers are a potential marking, not a completed set, and Chapter III.3 does not revoke this. The traversal does not gather the rational numbers into a ready whole; it *reaches* them.

And here is what countability means positively. The rational numbers are *reachable by a traversal*—they can be represented as a potentially continuable list given by a traversal procedure, not as a ready, completed list lying at hand. Every individual rational number is reachable: start the traversal—and in a finite number of steps it will reach this number, name its index, build its fraction. There is no need to hold an infinite collection at hand; a procedure that reaches every member of it is enough. Countability is a property of this procedure—of its reaching—not a property of a gathered set.

#### Ordinary Infinity

From countability it also follows what the infinity of the rational numbers is like.

The natural number series is potentially infinite: after every number there is a next one ($P4$, Part II). The rational numbers, at first glance, are arranged more richly: they not only stretch out to the sides, like the natural number series, but also condense—between any two of them lies one more (Chapter III.2). It may seem that this double inexhaustibility—both into the distance and into depth—means there are “more” rational numbers than natural ones, that their infinity somehow exceeds the infinity of the series.

Countability shows that this is not so. Since there is a traversal putting the natural numbers and the rational ones into one-to-one correspondence, every rational position has a finite index in the traversal and is reached in a finite number of steps. The denseness of the marking does not make the rational numbers less reachable: between two positions lies one more—but it too receives its finite index, and the traversal reaches it. The rational numbers are an *ordinary* infinity—the same as that of the natural number series: potential, reachable, enumerable. ToS does not describe this in the language of a “greater” or “lesser” infinity, the language of comparing sizes: it is precisely this language that ToS rethinks. The exact statement is simpler and stronger—denseness does not take the rational numbers beyond the bounds of what a traversal reaches; every one of them is enumerable and has a finite index. The rational numbers have no infinity that would exceed the infinity of the series.

This is an important result for ToS, and it is important in that it outlines a boundary. Everything the chapter has gone through so far—the natural numbers, the integers, the rationals—fits into one kind of infinity: potential and enumerable. Whether there is an infinity of another kind—and where the boundary of the enumerable runs—is a question that the rational numbers do not yet pose; it will arise later.

#### Countability and the Mode of Consideration

It is worth connecting what has been said with how ToS speaks of infinite collections in general.

Part II established: “the set of all natural numbers” is not a completed object lying ready; it is a list, a scheme of construction, taken in abstraction from order and time. The same holds for the rational numbers. “The field of all rational numbers” is not a gathered whole; to speak of the rational numbers as a whole is to take them in a special *mode of consideration*—to abstract from the fact that the marking is not completed and to consider the list of its positions as if it were given all at once.

Countability clarifies what this mode rests on and why it is legitimate. To take an uncompleted list “as a whole” is permissible exactly insofar as there is a procedure reaching every one of its members. Countability is precisely the presence of such a procedure. It does not turn the potential into the completed—the rational numbers do not become a ready collection through it—but it justifies the mode in which they are spoken of as a whole: behind this “whole” stands a working traversal, not a gathered infinity. Countability is the operational ground of the mode of consideration in which a potential marking is spoken of as a list.

*Countability does not gather the rational numbers into a completed collection—it means that every rational number is processually reachable: the traversal reaches it in a finite number of steps. It follows from countability that the rational numbers are an ordinary infinity—the same as that of the natural number series: the denseness of the marking does not make their infinity greater. And countability justifies the mode in which an uncompleted marking is spoken of as a list: behind this list stands a working traversal, not a gathered infinity.*

#### Toward the Next Distinction

The rational numbers have turned out to be enumerable—an ordinary, reachable infinity. But the chapter has also noted a boundary: the question of whether every infinity is like this has not yet been posed. The approach to it lies in one distinction that the Calkin–Wilf enumeration makes visible: the distinction between *data* and *behavior*. The chapter continues with it.

### Data and Behavior

*From the volume — [chapter 3.3, this section](<math/Volume/03 From Naturals to Rationals/03 Countability of the Rationals.md#data-and-behavior>).*

#### Why the Rational Numbers Could Be Traversed

The chapter has traversed the rational numbers—it has presented a procedure reaching every one of them. It is worth asking *why* this succeeded—what exactly in the arrangement of a rational number made the traversal possible. The answer to this question outlines the boundary of the enumerable and leads up to what lies beyond it.

A rational number can be traversed because it is a *finite amount of data*. The whole rational number is given without remainder by a pair of natural numbers—a numerator and a denominator (§ 3.3). This pair is finite: the numerator is a concrete natural number, the denominator is a concrete natural number, and that is all. To write down a rational number is to write down two numbers—an expression of finite length that can be written out completely and held before one in its entirety.

This is the condition of traversability—but it must be named exactly, or else it will sound stronger than is true. Not every “collection of finite data” is enumerable: if “data” could be finite objects over an uncountable stock—say, one-element lists whose single element is taken from an uncountable collection—then the collection of such finite data would be uncountable too. Finiteness of the *amount* of data does not by itself give enumerability. The exact condition is different: every collection of *finite expressions over a countable alphabet* is enumerable—finite records composed from a countable stock of signs or from a finite set of constructors. *Such* collections can always be traversed: they can be ordered by length and by signs and gone through in sequence, as the chapter went through the pairs of fractions along the tree. The rational numbers are precisely such: the canonical record of a rational number is a finite pair of natural numbers, a finite expression over a countable stock. The enumerability of the rational numbers is a particular case of this general fact: *a collection of finite expressions of a countable type can be traversed*.

#### A Process Is Infinite Behavior

But not everything mathematics speaks of is a finite amount of data. There are objects of another kind—and ToS will meet them in the next Part.

Let us take a *process*—say, an infinite sequence of rational approximations refining some magnitude step by step. Precision is needed here, or else what is said will come into contradiction with the fact that a process often *can* be given finitely. Three things must be distinguished. An *individual computable* process may well have a finite description—a finite rule, a program: “at step $n$ output such-and-such a fraction.” But a process as *behavior* is not identical to this finite record: it unfolds as an infinite sequence of answers—$0$, $1$, $2$, and so on without end—and its whole course, its whole graph, is an infinite object. And, finally, a process as an *arbitrary function* $ℕ \to ℚ$ need not have a finite description at all: computable processes are only a part of all functions $ℕ \to ℚ$.

It is here that this difference—between *data* and *behavior*—runs. Data are something recorded, finite, present in their entirety. Behavior is a way of answering unfolded over the whole infinity of steps; an individual computable behavior is given by a finite rule, but behavior itself, as an infinite sequence of answers, is not *exhausted* by a finite record. And the decisive point: whereas the *collection* of finite expressions—finite programs—is enumerable on a par with other finite data, the *collection of all functions* $ℕ \to ℚ$ does *not* reduce to the collection of finite programs: there are more functions than finite rules, and not every one is given by a rule. A rational number is data. A process is behavior; and the collection of all processes-as-functions is not the same as the enumerable collection of finite data.

#### The Boundary of the Enumerable

Here is the boundary toward which the chapter has been leading, and here too is the groundwork for what unfolds beyond the rational numbers.

Collections of finite expressions of a countable type are enumerable—the chapter has shown and explained this: their members are finite records over a countable stock, and such records can be traversed. The natural numbers, the integers, the rationals—all are finite data, and all are enumerable (§ 3.6). But the collection of *all processes*—all functions answering with a rational number at every step—is arranged differently. An individual computable process is given by a finite program, and programs, as finite expressions, are enumerable; but the collection of *all* functions $ℕ \to ℚ$ does not reduce to the collection of finite programs, and the grounds on which finite data are enumerable cannot be applied to it. Whether the collection of all processes is enumerable the present chapter does not decide; it only notes that this question is a *different* one and that there are no grounds here for an affirmative answer.[^7]

With this the boundary is outlined. On one side of it are finite data: the natural, integer, and rational numbers, an ordinary enumerable infinity. On the other, infinite behavior—processes; and their infinity may be of another kind. Part IV will take up precisely this other side: it will build processes as an object in their own right and examine whether they are enumerable. The present chapter only names the boundary without crossing it. In E/R/R terms, this is the boundary between finite *data* (the rational is an element) and infinite *behavior* (a process); see the analysis in § 3.8.3.

*The rational numbers could be traversed because each of them is a finite amount of data—a pair of natural numbers, an expression of finite length. Every collection of finite expressions over a countable alphabet or a finite set of constructors is enumerable; the rational numbers are precisely such. A process—a rule answering with a rational number at every step without end—is given by a finite program as an individual computable behavior, but the collection of all functions $ℕ \to ℚ$ does not reduce to the collection of finite programs. Here the boundary runs: finite data (the natural, integer, and rational numbers) are enumerable; whether the collection of all processes is enumerable is a question for Part IV.*

#### Toward the Chapter’s Summary

The chapter has gone through the countability of the rational numbers—from the operational meaning of countability to the explicit traversal and to its ontological significance—and has outlined the boundary beyond which processes lie. It remains to bring together what has been covered and to outline the transition to the next chapter. With this the chapter concludes.

**Formalization of the subtopic:** [[math/db/src/Countability_Q.v.md|Countability_Q.v]] · [[math/db/src/CountabilityQValues.v.md|CountabilityQValues.v]] · [[math/db/src/stdlib/SternBrocot.v.md|SternBrocot.v]]

## Formalization of the Topic

5 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/rational-numbers|formalization database]].

[[math/db/src/CommensurationQ.v.md|CommensurationQ.v]] · [[math/db/src/Countability_Q.v.md|Countability_Q.v]] · [[math/db/src/CountabilityQValues.v.md|CountabilityQValues.v]] · [[math/db/src/stdlib/RingField.v.md|RingField.v]] · [[math/db/src/stdlib/SternBrocot.v.md|SternBrocot.v]]

<script src="/math/db/assets/math-cards.js?v=e361d79dfb" data-mc-boot></script>

---

[^1]: The type `Q` of rational numbers is defined in the standard library of Rocq—in the module `QArith`. Like the type `Z` of integers (Chapter III.1, § 1.6), `QArith` is part of Rocq itself, not of the ToS Rocq repository.
[^2]: Here and below, the formal constructions of this chapter—the type of pairs, the tree, the traversal functions, the theorems—are given according to the file `Countability_Q.v` of the ToS Rocq repository. The names of repository files are given for reference.
[^3]: The preservation of irreducibility is proved in the file `Countability_Q.v`: lemmas about the left and the right child (the greatest common divisor is preserved under each of the two rules) and the theorem `cw_node_coprime`—that in every node of the tree the numerator and the denominator are coprime.
[^4]: The function `cw_node` and the enumeration `enum_QPos` are defined in the file `Countability_Q.v` of the ToS Rocq repository.
[^5]: The functions `path_to_node` and `index_of_QPos`, as well as the theorems of this section, are defined and proved in the file `Countability_Q.v` of the ToS Rocq repository. The first argument `fuel` is a technical device of Rocq: it carries a number of steps known to be sufficient, so that the recursion is explicitly finite. `fuel` does *not* mean that the procedure requires an external, unchecked bound: it is a standard way of making the recursion structural for Rocq’s checking system, and it is then *proved* by a theorem that the chosen fuel is always sufficient—that the result does not depend on how many extra steps are allotted beyond those needed.
[^6]: The round-trip theorems—`path_cw_node_roundtrip` and `cw_node_path_roundtrip`—are proved in the file `Countability_Q.v`.
[^7]: This contrast is already outlined in the comments to the file `Countability_Q.v`: rational points are enumerable as finite objects—pairs of a numerator and a denominator—whereas rational processes (sequences of approximations) have a different status and require separate analysis. The file notes directly that the collection of functions $ℕ \to ℚ$ is not enumerated in this way.
