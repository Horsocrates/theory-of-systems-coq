---
title: "Field Theory"
description: "Algebra › Field Theory: A field as a role-extension; The degree of an extension as a tier; Algebraic numbers and the minimal polynomial; The rational root test; Finite fields F_p; Norm forms and the Hurwitz tower; The algebraic closure of ℚ as a process."
translationOf: "math/algebra/field-theory.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=a5c6f6c1b6" data-mc-css>

A topic of the branch [[math/algebra/index|Algebra]]: 7 subtopics. The text is assembled from sections of chapters 11.1, 11.2, 11.4 and 11.6 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#a-field-as-a-role-extension" data-router-ignore data-no-popover="true">A field as a role-extension</a><a href="#the-degree-of-an-extension-as-a-tier" data-router-ignore data-no-popover="true">The degree of an extension as a tier</a><a href="#algebraic-numbers-and-the-minimal-polynomial" data-router-ignore data-no-popover="true">Algebraic numbers and the minimal polynomial</a><a href="#the-rational-root-test" data-router-ignore data-no-popover="true">The rational root test</a><a href="#finite-fields-f_p" data-router-ignore data-no-popover="true">Finite fields F_p</a><a href="#norm-forms-and-the-hurwitz-tower" data-router-ignore data-no-popover="true">Norm forms and the Hurwitz tower</a><a href="#the-algebraic-closure-of-ℚ-as-a-process" data-router-ignore data-no-popover="true">The algebraic closure of ℚ as a process</a><a href="#err-analysis" data-router-ignore data-no-popover="true">E/R/R Analysis</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## A field as a role-extension

### Field as Role-Extension

*From the volume — [chapter 11.1, this section](<math/Volume/11 Algebra Fields Galois/01 Field as Role Extension Degree as Tier.md#field-as-role-extension>).*

The bearer that the classical theory calls “the field $ℚ[\sqrt d ]$” is in ToS a *role-extension*: $ℚ$, playing the role of the base, with the adjoined symbol $\sqrt d$ under the rule $(\sqrt d)^2=d$. An element of such a field is not a point of a mysterious continuum but *finite data over $ℚ$*: a pair $(a,b)$ meaning $a+b\sqrt d$. Addition and multiplication are defined on pairs by the rules[^1]

$$
(a,b)+(c,d) = (a+c,\;b+d), \quad
  (a,b)\cdot(c,d) = (ac+bd d,\;ad+bc),
$$

and every nonzero element has the norm $N(a+b\sqrt d)=a^2-d b^2\inℚ$, by which the inverse is built. The field does not precede these rules as an object—it is *constituted* by them as a role.

A decisive subtlety, echoing all of Parts II–IV. In the *field* $ℚ[\sqrt2]$ the symbol $\sqrt2$ is a *finite coordinate* with the rule $x^2=2$, *not* the analytic Cauchy process $( n\mapsto$ approximation $)$. These are two different representations of one number: the *analytic* one (a role-limit of a process, P4-infinite) and the *algebraic* one (a finite symbol plus a rule). The algebraic representation *terminates in finite data*—and therefore algebraic numbers are in this sense *more P4-actual* than a general real, which needs a nonterminating process. The same finiteness lets ToS distinguish roles within an extension: $i\inℚ[i]$ has *finite order* ($i^4=1$, an Element-role of the group $ℤ_4$), as does $\omega\inℚ[\omega]$ with $\omega^3=1$ (an Element-role of $ℤ_3$), whereas $\sqrt2$ is not a root of unity (infinite multiplicative order); its process reading is the topic of Chapter 11.2.

Multistorey extensions remain just as finite. The field $ℚ[\sqrt2,\sqrt3]$ is *quadruples* of rational coordinates: an element is

$$
a + b\sqrt2 + c\sqrt3 + d\sqrt6, \quad (a,b,c,d)\inℚ^4,
$$

with the rules for multiplying surds $\sqrt2\cdot\sqrt2=2$, $\sqrt3\cdot\sqrt3=3$, $\sqrt2\cdot\sqrt3=\sqrt6$, $\sqrt6\cdot\sqrt6=6$. This is a *record* (Record) of four fields with values in $ℚ$—exactly the object on which Chapter 11.5 will present the genuine automorphisms and the Galois correspondence.[^2]

Here the generating order of ToS is at work: *Rules* $\to$ *Roles* $\to$ *Elements*. First the *rule* of algebraicity ($x^2=d$, the minimal polynomial) sets what is adjoined at all; then the *role* of the extension is defined (a base with an adjoined surd); and only then do the *elements* become clear—the actual finite coordinates at each stage.

*A field is a role-extension of $ℚ$ by an adjoined surd, given by finite coordinates; $\sqrt d$ in a field is a finite symbol with the rule $x^2=d$, not a Cauchy process. An algebraic number is algebraically finite; it becomes a role-limit only in the analytic representation.*

### The Framework of a Field: The Abstract Structure and Its Role

*From the volume — [chapter 11.1, this section](<math/Volume/11 Algebra Fields Galois/01 Field as Role Extension Degree as Tier.md#the-framework-of-a-field-the-abstract-structure-and-its-role>).*

A legitimate question arises: where, then, is the *abstract* field—a structure with axioms of associativity, distributivity, and invertibility? In ToS it *is there*—as a *framework*: a record with operations and the proved axioms of a ring and a field.[^3] But the role of this framework in ToS differs from its role in the classical theory. The classical theory *starts* from the abstract field and descends to examples; ToS starts from *concrete degree-tiered extensions* and keeps the abstract record as a *confirming frame*—a check that the concrete $ℚ[\sqrt d ]$ do indeed satisfy the axioms.

This is the same “level B” discipline as in the whole volume: *the theory leads, the repository confirms*. The abstract `Record Field` is not the substantive core of the part—the core remains the reachable tier of degree and the norm form. The framework is instantiated by concrete extensions, not the other way around; and precisely because the concrete is finite and computable, the whole cluster does without axioms.

*The abstract structure of a field is a role-framework (a record with axioms) that confirms the concrete extensions, not a primary object. The theory leads with the concreteness of tiers; the record $\mathrm{Field}$ certifies it.*

**Formalization of the subtopic:** [[math/db/src/algebra/FieldQ23.v.md|FieldQ23.v]] · [[math/db/src/algebra/GaloisQ23.v.md|GaloisQ23.v]] · [[math/db/src/algebra/PermutationGroups.v.md|PermutationGroups.v]] · [[math/db/src/algebra/QuadraticExtension.v.md|QuadraticExtension.v]] · [[math/db/src/algebra/QuadraticFieldsQ.v.md|QuadraticFieldsQ.v]] · [[math/db/src/algebra/SolvableGroup.v.md|SolvableGroup.v]] · [[math/db/src/stdlib/CliffordField.v.md|CliffordField.v]] · [[math/db/src/stdlib/FiniteGroup.v.md|FiniteGroup.v]] · [[math/db/src/stdlib/GroupTheory.v.md|GroupTheory.v]] · [[math/db/src/stdlib/RingField.v.md|RingField.v]]

## The degree of an extension as a tier

### Degree as the Tier of a Role

*From the volume — [chapter 11.1, this section](<math/Volume/11 Algebra Fields Galois/01 Field as Role Extension Degree as Tier.md#degree-as-the-tier-of-a-role>).*

If a field is a role-extension, then its *degree* $[L:ℚ]$ is the *tier of the role*: how many independent storeys of surds the bearer carries. The degree is not an abstract number attached to a ready object but a *measure of the height of a construction*. The base tier is $ℚ$ itself (degree $1$, pure Elements). Adjoining a square surd raises it to tier $2$: $[ℚ[\sqrt2]:ℚ]=2$. The supporting polynomial here is $x^2-2$, and its degree is computed as $2$;[^4] it turns out to be *minimal* because it has no rational root—and this is exactly the irrationality of $\sqrt2$ (a polynomial of degree $2$ without a rational root is irreducible over $ℚ$).[^5]

The tiers combine by the tower law. For $ℚ[\sqrt2,\sqrt3]$ the expected tier $4$ is confirmed by *two independent layers*. The first is the *nondegenerate tower* $2\cdot2$: each storey is an honest extension of degree $2$ (see below). The second is the *four explicit automorphisms* ($\mathrm{id}$; $\sigma:\sqrt2\mapsto-\sqrt2$; $\tau:\sqrt3\mapsto-\sqrt3$; their composition $\sigma\tau$), pairwise distinct in their action on the surds, so that the symmetry group has four elements (the Klein group $V_4$). In the formalization this is laid out as a *coincidence* of the dimension of the basis with the order of the group: $[ℚ[\sqrt2,\sqrt3]:ℚ]=|\Gal|=4$.[^6]

What makes this tier *genuine* rather than bookkeeping of coordinates is the *nondegeneracy of the tower*: the second storey does not reduce to the first. It is proved that $\sqrt3\notinℚ[\sqrt2]$—no pair $(a,b)$ gives $(a+b\sqrt2)^2=3$. The proof is purely algebraic over $ℚ$, without any embedding into $ℝ$: if $a+b\sqrt2$ squared equals $3$, then $2ab=0$ and $a^2+2b^2=3$; for $b=0$ we get $a^2=3$ (no rational root), for $a=0$, $(2b)^2=6$ (no rational root).[^7] Thus the tower $ℚ\subsetneqℚ[\sqrt2]\subsetneqℚ[\sqrt2,\sqrt3]$ is nondegenerate: each step is an honest extension of degree $2$.

Degree-as-tier immediately turns into a *measure of obstruction*—the topic of Chapters 11.2 and 11.3. Doubling the cube and trisecting the angle require reaching tier $3$ (a cubic minimal polynomial), unreachable by the quadratic tower ($\sqrt2$-tools); this is not a “shortage of tools” but a *rule about the tier*. But this is running ahead: here it matters only that degree in ToS is a role-tier of a construction, not a property of a completed object.

*Degree is the tier of a role-extension: $[ℚ[\sqrt2]:ℚ]=2$, $[ℚ[\sqrt2,\sqrt3]:ℚ]=4$ (proved: four automorphisms ${}={}$ the order of the group; the tower $2\cdot2$). The tier is genuine because $\sqrt3\notinℚ[\sqrt2]$—the tower is nondegenerate.*

**Formalization of the subtopic:** [[math/db/src/algebra/FieldExtension.v.md|FieldExtension.v]] · [[math/db/src/algebra/FieldQ23.v.md|FieldQ23.v]] · [[math/db/src/algebra/GaloisDegreeQ23.v.md|GaloisDegreeQ23.v]] · [[math/db/src/algebra/IndependenceQ23.v.md|IndependenceQ23.v]] · [[math/db/src/algebra/QuadraticExtension.v.md|QuadraticExtension.v]] · [[math/db/src/analysis/Sqrt2Irrational.v.md|Sqrt2Irrational.v]]

## Algebraic numbers and the minimal polynomial

### Algebraic Number as Role-Limit of a Process

*From the volume — [chapter 11.2, this section](<math/Volume/11 Algebra Fields Galois/02 Algebraic Number as Role Limit Minimal Polynomial.md#algebraic-number-as-role-limit-of-a-process>).*

What does “$\sqrt2$ is irrational” mean in the optics of ToS? Not “$\sqrt2$ is a defective thing without a rational name,” but *the process of approximation to $\sqrt2$ closes at no rational stage*. The formal core is *infinite descent*: if one supposes that an irreducible fraction $p/q$ gives $\sqrt2$ (that is, $p^2=2q^2$), then a strictly smaller pair with the same property is built, and so on without bottom—which cannot happen in the natural numbers. Hence there is no rational point: the process is forever open.[^8]

This is the positive reading of irrationality: $\sqrt2$ is a *role-limit* of the process $(q_n)$. As a process object, $\sqrt2$ is built by approximations in the already developed theory of the reals of Parts II–IV (`RealProcess`${}={}(ℕ\toℚ)$); the formal support of *this* chapter, however, is a negative fact: no rational stage closes the rule $x^2=2$. “Irrationality” turns from a defect into a *characteristic of the process*: it does not terminate in $ℚ$.

The model example is the *golden ratio* $\varphi$. It is the limit of the ratios of consecutive Fibonacci numbers $F_{n+1}/F_n$ and the value of the simplest continued fraction $[1;1,1,1,…]$—the most slowly converging of all. No convergent (no $F_{n+1}/F_n$) equals $\varphi$ exactly, and no rational number satisfies the defining relation $x^2=x+1$.[^9]
Therefore $\varphi$ is the purest illustration of a role-limit: the process (Fibonacci / continued fraction) is fully determined and finitely actual at each stage, and its limit exists only as a *role* that the process approaches without ever reaching it in $ℚ$.

*Irrationality is not a defect but a property of a process: the process does not close in $ℚ$ (infinite descent is its formal core). The numbers $\sqrt2$, $\varphi$ are role-limits of a process (of approximations, Fibonacci, a continued fraction), not completed points of the continuum.*

### The Minimal Polynomial as the Rule of Algebraicity

*From the volume — [chapter 11.2, this section](<math/Volume/11 Algebra Fields Galois/02 Algebraic Number as Role Limit Minimal Polynomial.md#the-minimal-polynomial-as-the-rule-of-algebraicity>).*

If a number is a role-limit of a nonterminating process, then by what can it be *grasped* at all? The answer of ToS: by a *finite rule*—the minimal polynomial. $\sqrt2$ obeys the rule $x^2-2=0$, $\sqrt[3]{2}$ the rule $x^3-2=0$, $\varphi$ the rule $x^2-x-1=0$. Each such rule is *finite data* (a short list of rational coefficients), and it is precisely the rule that turns an infinite process of approximation into a *finite algebraic role* of fixed degree.[^10]

Here the generating order of ToS is seen in all its purity. The *rule* (the minimal polynomial) is primary: it says what the number must obey. The *role* (being an algebraic number of degree $d$—a role-limit tamed by this rule) is secondary. The *Elements* (rational approximations $q_n$, convergents of a continued fraction, steps of descent) are actual at each finite stage. The degree of the rule is exactly the tier from 11.1: $x^2-2$ is tier 2, $x^3-2$ is tier 3.

Hence a clean definition of algebraicity in the spirit of ToS: *a number is algebraic if its infinite process of approximation is tamed by a finite rule*. And at once the contrast with *transcendental* numbers ($\pi$, $e$) comes into view: these are processes *without* a finite algebraic rule of the form $p(x)=0$, $p\inℚ[x]$—role-limits that no polynomial with rational coefficients catches.[^11] Minimality, though, is here a mathematical reading: in the formal layer (`FieldExtension.v`) the polynomial is given as a *supporting* one and its degree is *computed*, while *minimality* is read off from separate lemmas. For $\sqrt2$: the irreducibility of $x^2-2$ over $ℚ$ is its irrationality—a quadratic polynomial without a rational root is irreducible.

*The minimal polynomial is a finite rule-bridge: it tames an infinite process of approximation, making the number an algebraic role of degree $d$. The order: rule (polynomial)
$\to$ role (algebraic number) $\to$ Elements (approximations). The transcendental is a process without such a rule.*

**Formalization of the subtopic:** [[math/db/src/algebra/FieldCbrt2.v.md|FieldCbrt2.v]] · [[math/db/src/algebra/FieldExtension.v.md|FieldExtension.v]] · [[math/db/src/algebra/IrreducibilityQ.v.md|IrreducibilityQ.v]] · [[math/db/src/analysis/Sqrt2Irrational.v.md|Sqrt2Irrational.v]] · [[math/db/src/analysis/Sqrt3Irrational.v.md|Sqrt3Irrational.v]] · [[math/db/src/analysis/Sqrt5Irrational.v.md|Sqrt5Irrational.v]] · [[math/db/src/foundation/LiouvilleBeyondAlgebraic.v.md|LiouvilleBeyondAlgebraic.v]] · [[math/db/src/process/ProcessCore.v.md|ProcessCore.v]] · [[math/db/src/stdlib/ContinuedFractions.v.md|ContinuedFractions.v]] · [[math/db/src/stdlib/CubicRoleLimit.v.md|CubicRoleLimit.v]] · [[math/db/src/stdlib/GoldenFibonacci.v.md|GoldenFibonacci.v]] · [[math/db/src/stdlib/LagrangeTheorem.v.md|LagrangeTheorem.v]] · and 1 more in the [[math/db/field-theory|formalization database]]

## The rational root test

### The General Rational Root Test: One Rule Instead of Many

*From the volume — [chapter 11.2, this section](<math/Volume/11 Algebra Fields Galois/02 Algebraic Number as Role Limit Minimal Polynomial.md#the-general-rational-root-test-one-rule-instead-of-many>).*

How do we know that a process will *not* close in $ℚ$—that $\sqrt2$, $\sqrt3$,
$\sqrt5$, $\sqrt[3]{2}$ are irrational? Each case can be handled by a separate descent (this is how the irrationality files are built). But there is *one rule* covering all these cases at once—*Gauss’s lemma* in general form: if integers $x,y$ are coprime and $x$ divides the power $y^{ n}$, then $x=\pm1$. Hence the *rational root test*: the $n$-th root of an integer is either an integer or irrational—no middle (non-integer rational) is given.[^12]

This rule is *economical* in the sense that ToS values: instead of a set of uniform descents (for $\sqrt2$, $\sqrt3$, $\sqrt5$, $\sqrt[3]2$, …) it gives a *single criterion* that decides by divisibility whether the process of root extraction will close in $ℚ$. All quadratic surds are the special case $n=2$, cubic ones $n=3$; none of them (except roots of exact powers) is rational. The rule-tier and the rule-irrationality merge here: the test says that $\sqrt[3]2$ is *irrational* ($x^3-2$ has no rational root); and since for a *cubic* the absence of a rational root is equivalent to irreducibility over $ℚ$, the minimal polynomial has *degree 3* (tier 3).

This at once prepares Chapter 11.3. If $\sqrt[3]2$ is tier 3, then it is unreachable by the quadratic tower (by tiers of the form $2^k$): it is proved that $\sqrt[3]2\notinℚ[\sqrt2]$.[^13] Doubling the cube, trisecting the angle, the heptagon—all these are attempts to close a *cubic* process by *quadratic* means; the impossibility here is a theorem about the tier (the rule of the test), not a shortage of tools. This is the topic of the next chapter.

*Gauss’s lemma in general form is one rule instead of many descents: the $n$-th root of an integer is an integer or irrational. It settles irrationality at one stroke and fixes the tier ($\sqrt[3]2$ is tier 3, unreachable by the quadratic tower).*

**Formalization of the subtopic:** [[math/db/src/algebra/QuadraticTower.v.md|QuadraticTower.v]] · [[math/db/src/algebra/RationalRootTest.v.md|RationalRootTest.v]] · [[math/db/src/foundation/H1AlgebraicDecider.v.md|H1AlgebraicDecider.v]] · [[math/db/src/foundation/H1AlgebraicElement.v.md|H1AlgebraicElement.v]] · [[math/db/src/foundation/MonicRationalRoot.v.md|MonicRationalRoot.v]] · [[math/db/src/stdlib/AngleTrisection.v.md|AngleTrisection.v]] · [[math/db/src/stdlib/CubicRoleLimit.v.md|CubicRoleLimit.v]]

## Finite fields F_p

*From the volume — [chapter 11.4, this section](<math/Volume/11 Algebra Fields Galois/04 Symmetry Groups over Q Norm Forms Finite Fields.md#finite-fields-ff_p>).*

The third positive structure is the *finite field*. Take $ℤ/pℤ$ for a prime $p$: $\{0,1,…,p-1\}$ with addition and multiplication modulo $p$. This is a *field*—every nonzero element is invertible. ToS reads $\FF_p$ as a *role-field of finite order*: the whole structure is finite, actual, without any role-limit.

Invertibility is not an abstract postulate but a *computable* fact. For $p=5$ and $p=7$ the inverses are presented by an explicit function, and it is checked that every nonzero element has an inverse.[^14]

Finite order is seen in the multiplicative group $\FF_p^{\times}$. Classically it is cyclic of order $p-1$; the formal layer, however, proves a more modest but sufficient fact: every nonzero element returns to one in a number of steps dividing $p-1$—this is *Fermat’s little theorem*. For $p=5$ this is $a^4\equiv1$, for $p=7$, $a^6\equiv1$.[^15] This closes the gap that an earlier layer of Part XI honestly noted:
$\FF_p$ as a field is now built.

An honest reservation about the tiers: the “field” here is represented through the key field role—*the invertibility of the nonzero elements* (and the absence of an inverse for zero); the full set of field axioms and the general $\FF_p$ for an arbitrary prime are not formalized as a theorem. What is formalized are concrete primes ($p=5,7$) with explicit inverses and Fermat—samples of the same finite computable structure.

*$\FF_p=ℤ/pℤ$ is a role-field of finite order: the nonzero elements are invertible (built for $p=5,7$), and every nonzero element has finite order dividing $p-1$ (Fermat; the cyclicity of $\FF_p^{\times}$ is a classical frame). A finite, actual structure without a role-limit.*

**Formalization of the subtopic:** [[math/db/src/algebra/FiniteFieldFp.v.md|FiniteFieldFp.v]] · [[math/db/src/algebra/PrimeField.v.md|PrimeField.v]] · [[math/db/src/numbertheory/EulerFermat.v.md|EulerFermat.v]] · [[math/db/src/stdlib/RingField.v.md|RingField.v]]

## Norm forms and the Hurwitz tower

*From the volume — [chapter 11.4, this section](<math/Volume/11 Algebra Fields Galois/04 Symmetry Groups over Q Norm Forms Finite Fields.md#norm-forms-and-the-hurwitz-tower>).*

A norm form is a rule of finite order in another sense: the *multiplicativity of the norm*. If each tuple of coordinates is assigned a norm $\norm{\cdot}$ such that $\norm{z\cdot w}=\norm z\cdot\norm w$, then the product of unit elements is again a unit—the unit sphere is closed under multiplication. ToS reads this as a *role-measure of finite order*: which dimensions admit such a multiplicatively stable multiplication.

The answer is the famous tower $1,2,4,8$, and in each storey multiplicativity is a concrete *identity* over $ℚ$:

- dimension $1$: $(ab)^2=a^2b^2$—the trivial norm;[^16]
- dimension $2$ (complex numbers): the two-square identity (Brahmagupta–Fibonacci), $\norm{z}=a^2+b^2$ is multiplicative;[^17]
- dimension $4$ (quaternions): Euler’s *four*-square identity, $\norm{z}=a^2+b^2+c^2+d^2$;[^18]
- dimension $8$ (octonions): Degen’s *eight*-square identity.[^19]

Multiplicativity immediately implies that the unit elements are *closed* under multiplication. In dimension $4$ (quaternions) they form a *group*; in dimension $8$ (octonions), where multiplication is nonassociative, they form a closed nonassociative structure—a *Moufang loop*, not a group.[^20] The classical Hurwitz theorem states that there are *no other* dimensions with a multiplicative norm over $ℚ$—only $1,2,4,8$.[^21]

An honest reservation about the tiers of formalization. The repository proves that the tower *exists*—the four identities and the closure of the units in $1,2,4,8$. *Exceptionality* (that the dimensions $3,5,6,7,…$ admit no norm) is the content of the Hurwitz theorem proper and is not formalized here as a general theorem; it is cited as a mathematical frame.[^22]

*A norm form is a rule-measure of finite order: the multiplicativity $\norm{z\cdot
w}=\norm z\cdot\norm w$. The identities $1,2,4,8$ (Brahmagupta, Euler, Degen) give the closure of the units; the exceptionality of these dimensions (Hurwitz) is a mathematical frame.*

**Formalization of the subtopic:** [[math/db/src/algebra/NormTowerUnits.v.md|NormTowerUnits.v]] · [[math/db/src/foundation/GapPythagoreanBoundary.v.md|GapPythagoreanBoundary.v]] · [[math/db/src/foundation/NormFormTowerBridge.v.md|NormFormTowerBridge.v]] · [[math/db/src/stdlib/HurwitzTower.v.md|HurwitzTower.v]] · [[math/db/src/stdlib/RationalQuaternions.v.md|RationalQuaternions.v]]

## The algebraic closure of ℚ as a process

*From the volume — [chapter 11.6, this section](<math/Volume/11 Algebra Fields Galois/06 Synthesis and Map of Boundaries.md#the-algebraic-closure-of-ℚ-as-a-process>).*

The most unexpected rethinking of the part concerns the *algebraic closure* $\overline{ℚ}$. The classical theory takes it as a completed object—a single field containing the roots of all polynomials (for an arbitrary field, via Zorn’s lemma). It is tempting to enter it into the “wall”: here, one might say, is a completed infinite totality that P4 does not let in. But this is a *mistake*: $\overline{ℚ}$ is *not a wall but a process*.

Let us analyze it by the layers of ToS. *Every* individual algebraic element, *when given by a minimal polynomial and a root selector* (an isolating interval or an index), has a finite description—it *terminates* in finite data, and is therefore in this sense *more P4-actual* than a general real, which needs a nonterminating Cauchy process. The *totality*, by contrast, is not a completed Element but an *$ℕ$-indexed ascending tower* of finite extensions

$$
ℚ \subset ℚ[\sqrt2] \subset ℚ[\sqrt2,\sqrt3] \subset ℚ[\sqrt2,\sqrt3,\sqrt5] \subset \cdots,
$$

which has *no maximal rung* and in which *every* element is localized at some finite rung.[^23] This is precisely the type of object the whole volume has dealt with: a process over finite stages, like `RealProcess`.

The moral repeats the device of Part X. The classical demand “build the closure as a ready thing” mixes two statements: the *Rule*—“the roots of any rational polynomial lie in *some* finite extension” (true, constructive, and precisely what mathematics actually uses)—and the completed *Element*—“there exists a *single* object with all the roots of all polynomials *at once*” (a Platonist surplus). ToS keeps the rule (the process) and discards the surplus. The formal file proves precisely the *tower ontology* of the process (no maximal rung, every element finitely localized), and *not* a full algorithm for factoring and adjoining all the roots; that for $ℚ$ *itself* the closure is constructive (without choice, factorization over $ℚ$ is algorithmic) is a classical / mathematical reading on top of this model.

*The algebraic closure of $ℚ$ is not a completed object but a process: an ascending tower of finite extensions without a maximal rung, every element finitely localized. The classical “closure-as-a-thing” is a surplus over a constructive rule; ToS holds the rule, as in Part X.*

**Formalization of the subtopic:** [[math/db/src/algebra/AlgebraicClosureProcess.v.md|AlgebraicClosureProcess.v]] · [[math/db/src/algebra/RadicalTower.v.md|RadicalTower.v]] · [[math/db/src/process/ProcessCore.v.md|ProcessCore.v]]

## E/R/R Analysis

The E/R/R analysis of chapters 11.1, 11.2 and 11.4: this is their home topic — its subtopics take up most of the chapter.

### E/R/R Analysis (chapter 11.1)

*From the volume — [chapter 11.1, this section](<math/Volume/11 Algebra Fields Galois/01 Field as Role Extension Degree as Tier.md#err-analysis>).*

Let us gather the structure of the chapter in the generating order.

| **Layer** | **Content** |
|---|---|
| *Rules* (L5) | the minimal polynomial as the rule of algebraicity ($\sqrt2\mapsto x^2-2$); the rules for multiplying surds ($\sqrt2\cdot\sqrt2=2$, $\sqrt2\cdot\sqrt3=\sqrt6$); the tower law of tiers ($2\cdot2=4$); the ring/field axioms as the rule of a well-formed structure |
| *Roles* (L4) | field ${}={}$ role-extension ($ℚ$ with an adjoined surd); degree ${}={}$ the tier of a role ($1\subset2\subset3$); $\sqrt2={}$ a formal generator / a finite coordinate with the rule $r^2=2$ (the process reading—11.2); $i,\omega={}$ finite algebraic roles (a preview of 11.4–11.5) |
| *Elements* (L1${}+{}$P4) | at each stage, finite data over $ℚ$: pairs $(a,b)\inℚ[\sqrt d ]$, quadruples $(a,b,c,d)\inℚ[\sqrt2,\sqrt3]$, lists of coefficients of a polynomial; the abstract correspondence $L/K\mapsto\Aut(L/K)$ for an arbitrary $L/K$ is *not* an Element |

**Well-formedness.** An extension is well-formed as an algebraic structure: the coordinates are closed under $+,\cdot$ and have a norm in $ℚ$; a tier is well-formed when the tower is nondegenerate ($\sqrt3\notinℚ[\sqrt2]$); the abstract record, by the ring/field axioms. Each component falls into exactly one E/R/R category.

**What it yields.** Extensions of $ℚ$ are finite pairs/records, 0 axioms. Degree is a tier with a proved tower law ($[ℚ[\sqrt2,\sqrt3]:ℚ]=4$). The genuineness of the tier is a theorem of independence. The abstract field is a confirming framework, not a source.

**Diagnosis.** The root error that the chapter removes is the reification of *the field and its degree as a completed object*. ToS returns them to their category: a field is a role, a degree is a tier of a construction.

**Honest boundaries.** The abstract $\Aut(L/K)$ for an arbitrary $L/K$ is not built here (concretely—in 11.5 for $ℚ[\sqrt2,\sqrt3]$). The general tower law for arbitrary extensions is not proved—only for concrete quadratic families. The detailed map of boundaries is in 11.6.

*A field is a role-extension; a degree is a tier; the minimal polynomial and the rules of surds are rules; the abstract record is a framework. The substantive core is the reachable tier, not a completed object.*

### E/R/R Analysis (chapter 11.2)

*From the volume — [chapter 11.2, this section](<math/Volume/11 Algebra Fields Galois/02 Algebraic Number as Role Limit Minimal Polynomial.md#err-analysis>).*

Let us gather the structure of the chapter in the generating order.

| **Layer** | **Content** |
|---|---|
| *Rules* (L5) | the minimal polynomial as the rule of algebraicity ($\sqrt2\mapsto x^2-2$, $\sqrt[3]2\mapsto x^3-2$, $\varphi\mapsto x^2-x-1$); the general Gauss’s lemma / rational root test as a rule: whether the process of the root will close in $ℚ$; infinite descent as the rule of irrationality |
| *Roles* (L4) | algebraic number ${}={}$ a role-limit of a process tamed by a finite rule; “irrational” ${}={}$ a nonterminating process; degree ${}={}$ tier; $\varphi={}$ the role-limit of Fibonacci / the continued fraction $[1;1,1,…]$ |
| *Elements* (L1${}+{}$P4) | at each stage, finite data: rational approximations $q_n$, convergents of a continued fraction, Fibonacci ratios, steps of descent, lists of coefficients of a polynomial; the completed irrational as a point of the continuum is *not* an Element |

**Well-formedness.** A number is well-formed as an algebraic role when its process is a Cauchy process (the approximations converge, in the sense of the theory of the reals of Parts II–IV) *and* there exists a finite algebraic rule $p(x)=0$, $p\inℚ[x]$, which the limit obeys (minimality and degree—by separate lemmas). Irrationality is a property of the process (it does not terminate), not a missing property of an imaginary object.

**What it yields.** The irrationality of $\sqrt2,\sqrt3,\sqrt5,\sqrt[3]2,\varphi$ consists of theorems about processes (descent; “never reached”). Algebraicity is a finite rule over a process. The general Gauss’s lemma is a single criterion instead of a scattering of descents. Degree is a tier, immediately yielding an obstruction (tier 3 vs the quadratic tower).

**Diagnosis.** The root error is “an irrational number as a ready defective object.” ToS returns it to its category: a number is a role-limit of a process; irrationality is a characteristic of the process; algebraicity is the presence of a finite rule.

**Honest boundaries.** The minimality of the polynomial in the strict sense goes through the absence of a rational root (for $\sqrt2$ this is irrationality; the general analysis of irreducibility is by the rational root test). ToS does not build a formal theory of *transcendence* ($\pi$, $e$) here—the contrast “a process without a finite rule” is given conceptually, not as a proved theorem.

*An algebraic number is a role-limit of a process plus a finite rule (the minimal polynomial); irrationality is a property of the process; the general Gauss’s lemma is a single rule of closure. The substantive core is a rule that tames a process, not a ready object.*

### E/R/R Analysis (chapter 11.4)

*From the volume — [chapter 11.4, this section](<math/Volume/11 Algebra Fields Galois/04 Symmetry Groups over Q Norm Forms Finite Fields.md#err-analysis>).*

Let us gather the structure of the chapter in the generating order.

| **Layer** | **Content** |
|---|---|
| *Rules* (L5) | the multiplicativity of the norm as a rule of finite order (the identities $1,2,4,8$); the group axioms of rotations; arithmetic modulo $p$ and invertibility as the rule of a field |
| *Roles* (L4) | norm form ${}={}$ role-measure of finite order; $i,\omega={}$ Element-roles of finite order ($ℤ_4,ℤ_3$); $\FF_p={}$ role-field of finite order; order of a symmetry ${}={}$ a role ($C_n$, $n\in\{1,2,3,4,6\}$) |
| *Elements* (L1${}+{}$P4) | finite data: the coordinates of quaternions/octonions in $ℚ$, the identities of squares, the elements $\{0,…,p-1\}$ and their inverses, roots of unity; “all dimensions with a norm” / “all $\FF_p$” as a completed object is *not* an Element |

**Well-formedness.** A structure is well-formed when it is closed and finite: the unit sphere is closed under multiplication (the multiplicativity of the norm); $\FF_p$ has inverses for all nonzero elements; a rotation group returns to the identity in a finite number of steps. Finite order is the common criterion of well-formedness.

**What it yields.** Roots of unity are finite Element-roles ($i^4=1$, $\omega^3=1$). Norm forms give the closure of the units in $1,2,4,8$ (Brahmagupta/Euler/Degen; in dimension 8 this is a Moufang loop). $\FF_p$: the invertibility of the nonzero elements and Fermat for $p=5,7$ (the cyclicity of $\FF_p^\times$ is a classical frame). All are finitely actual and multiplicatively stable.

**Diagnosis.** Unlike 11.3 (exclusions of the tier), the error here would be a different one—to take norm forms or $\FF_p$ for *infinite* objects. ToS stresses their *finite order*: these are the most “earthly” algebraic roles—terminating and closed.

**Honest boundaries.** The exceptionality of the Hurwitz tower (*only* $1,2,4,8$) and the general $\FF_p$ for all primes are mathematical frames; what is formalized are *positive* samples (the identities $1,2,4,8$ and closure; $\FF_5,\FF_7$ with Fermat). The roots of unity $i,\omega$ are taken as roles of finite order, developing 11.1.

*Finite multiplicative order is the common thread: roots of unity (Element-roles), norm forms ($1,2,4,8$), $\FF_p$ (the invertibility of the nonzero elements and Fermat for $p=5,7$). The substantive core is a finite, closed, multiplicatively stable structure, not an infinite object.*

## Formalization of the Topic

47 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/field-theory|formalization database]].

[[math/db/src/algebra/AlgebraicClosureProcess.v.md|AlgebraicClosureProcess.v]] · [[math/db/src/algebra/FieldCbrt2.v.md|FieldCbrt2.v]] · [[math/db/src/algebra/FieldExtension.v.md|FieldExtension.v]] · [[math/db/src/algebra/FieldQ23.v.md|FieldQ23.v]] · [[math/db/src/algebra/FiniteFieldFp.v.md|FiniteFieldFp.v]] · [[math/db/src/algebra/GaloisCorrespondenceQ23.v.md|GaloisCorrespondenceQ23.v]] · [[math/db/src/algebra/GaloisDegreeQ23.v.md|GaloisDegreeQ23.v]] · [[math/db/src/algebra/GaloisQ23.v.md|GaloisQ23.v]] · [[math/db/src/algebra/IndependenceQ23.v.md|IndependenceQ23.v]] · [[math/db/src/algebra/IrreducibilityQ.v.md|IrreducibilityQ.v]] · [[math/db/src/algebra/NormTowerUnits.v.md|NormTowerUnits.v]] · [[math/db/src/algebra/PermutationGroups.v.md|PermutationGroups.v]] · [[math/db/src/algebra/PrimeField.v.md|PrimeField.v]] · [[math/db/src/algebra/QuadraticExtension.v.md|QuadraticExtension.v]] · [[math/db/src/algebra/QuadraticFieldsQ.v.md|QuadraticFieldsQ.v]] · [[math/db/src/algebra/QuadraticTower.v.md|QuadraticTower.v]] · [[math/db/src/algebra/QuinticUnsolvable.v.md|QuinticUnsolvable.v]] · [[math/db/src/algebra/RadicalTower.v.md|RadicalTower.v]] · [[math/db/src/algebra/RationalRootTest.v.md|RationalRootTest.v]] · [[math/db/src/algebra/SolvableGroup.v.md|SolvableGroup.v]] · [[math/db/src/algebra/SplittingFieldQ23.v.md|SplittingFieldQ23.v]] · [[math/db/src/analysis/Sqrt2Irrational.v.md|Sqrt2Irrational.v]] · [[math/db/src/analysis/Sqrt3Irrational.v.md|Sqrt3Irrational.v]] · [[math/db/src/analysis/Sqrt5Irrational.v.md|Sqrt5Irrational.v]] · [[math/db/src/foundation/GapPythagoreanBoundary.v.md|GapPythagoreanBoundary.v]] · [[math/db/src/foundation/H1AlgebraicDecider.v.md|H1AlgebraicDecider.v]] · [[math/db/src/foundation/H1AlgebraicElement.v.md|H1AlgebraicElement.v]] · [[math/db/src/foundation/LiouvilleBeyondAlgebraic.v.md|LiouvilleBeyondAlgebraic.v]] · [[math/db/src/foundation/MonicRationalRoot.v.md|MonicRationalRoot.v]] · [[math/db/src/foundation/NormFormTowerBridge.v.md|NormFormTowerBridge.v]] · [[math/db/src/numbertheory/EulerFermat.v.md|EulerFermat.v]] · [[math/db/src/process/ProcessCore.v.md|ProcessCore.v]] · [[math/db/src/Sqrt2Processes.v.md|Sqrt2Processes.v]] · [[math/db/src/stdlib/AngleTrisection.v.md|AngleTrisection.v]] · [[math/db/src/stdlib/CliffordField.v.md|CliffordField.v]] · [[math/db/src/stdlib/ContinuedFractions.v.md|ContinuedFractions.v]] · [[math/db/src/stdlib/CrystallographicOrders.v.md|CrystallographicOrders.v]] · [[math/db/src/stdlib/CubicRoleLimit.v.md|CubicRoleLimit.v]] · [[math/db/src/stdlib/FiniteGroup.v.md|FiniteGroup.v]] · [[math/db/src/stdlib/GoldenFibonacci.v.md|GoldenFibonacci.v]] · [[math/db/src/stdlib/GroupTheory.v.md|GroupTheory.v]] · [[math/db/src/stdlib/HurwitzTower.v.md|HurwitzTower.v]] · [[math/db/src/stdlib/LagrangeTheorem.v.md|LagrangeTheorem.v]] · [[math/db/src/stdlib/MetallicRatios.v.md|MetallicRatios.v]] · [[math/db/src/stdlib/RationalQuaternions.v.md|RationalQuaternions.v]] · [[math/db/src/stdlib/RingField.v.md|RingField.v]] · [[math/db/src/ToS_Axioms.v.md|ToS_Axioms.v]]

<script src="/math/db/assets/math-cards.js?v=4c7eb58b5b" data-mc-boot></script>

---

[^1]: For $ℚ[\sqrt2]$ vs $ℚ[i]$, the concrete records and closure are in `CliffordField.v`: $ℚ[\sqrt2]$ *really* contains a square root of $2$ but does *not* contain $i$ (`i_not_in_Qsqrt2`), and $ℚ[i]$ does not contain $\sqrt2$ (`no_gaussian_sqrt2`).
[^2]: `GaloisQ23.v`: `Record E := mkE {c0 c1 c2 c3}` with the coordinatewise equality `Eeq` and the multiplication `Emul` implementing the rules of surds. This is the free $ℚ$-module on the basis $\{1,\sqrt2,\sqrt3,\sqrt6\}$.
[^3]: `RingField.v`: `Record Ring` and `Record Field` with the full set of axioms. Similarly `GroupTheory.v`: `Record Group` (see also the solvability engine of Chapter 11.5, where the abstract group is used in earnest).
[^4]: `FieldExtension.v`: `sqrt2_poly`${}=[-2;0;1]$ (that is, $x^2-2$), and `ext_degree_sqrt2_is_2` proves that the `poly_degree` of this polynomial equals $2$. The file itself *computes* the degree without proving irreducibility.
[^5]: `no_rational_sqrt2` (`analysis/Sqrt2Irrational.v`): $\forall r\inℚ,\ r\cdot r\neq2$. Hence the minimality of $x^2-2$ and the basis $\{1,\sqrt2\}$ in the mathematical reading.
[^6]: `GaloisDegreeQ23.v`: `galois_group_four_distinct` (the four automorphisms are pairwise distinct), `ext_degree`${}={}$`galois_order`${}=4$, the tower law `tower_law`: $2\cdot2=4$. Degree $4$ here is the dimension of the formal model (the free $ℚ$-module on the basis $\{1,\sqrt2,\sqrt3,\sqrt6\}$), which coincides with the number of automorphisms; its faithfulness to the real field is secured by the nondegeneracy of the tower (below).
[^7]: `IndependenceQ23.v`: `sqrt3_not_in_Qsqrt2`, relying on the irrationality of $\sqrt3$ and $\sqrt6$. Together with `GaloisDegreeQ23.v` this makes degree $4$ genuine rather than a formal dimension.
[^8]: `no_rational_sqrt2` (`analysis/Sqrt2Irrational.v`): $\forall r\inℚ,\ r\cdot r\neq2$, via descent over $ℤ$. Similarly `no_rational_sqrt3` (`Sqrt3Irrational.v`) and `no_rational_sqrt5` (`Sqrt5Irrational.v`). For the cube root—`cbrt2_irrational` with the explicit descent lemma `descent_to_zero_2` (`stdlib/CubicRoleLimit.v`).
[^9]: `golden_never_exact` and `no_rational_golden` ($\lnot\exists q\inℚ,\ q^2=q+1$) in `stdlib/GoldenFibonacci.v`; `cf_phi_never_reached` and the link of the convergents with the Fibonacci numbers (`cf_ones_fib`) in `stdlib/ContinuedFractions.v`; `golden_ratio_irrational` in `stdlib/MetallicRatios.v`.
[^10]: `FieldExtension.v`: `sqrt2_poly`${}=x^2-2$, `cbrt2_poly`${}=x^3-2$ (as lists of coefficients), `eval_poly`, `is_root`, `poly_degree`; `ext_degree_cbrt2_is_3` ($\sqrt[3]2$ is tier 3).
[^11]: This is a *heuristic E/R/R reading*, not a formal definition of transcendence (ToS does not build one here). The contrast: algebraic ${}={}$ process ${}+{}$ a finite algebraic rule $p(x)=0$, $p\inℚ[x]$; transcendental ${}={}$ a process *without* such a rule (its approximations may have a different finite generating rule, but not a polynomial one over $ℚ$).
[^12]: `coprime_div_pow_unit` and `nth_root_integer_or_irrational` (`algebra/RationalRootTest.v`, 0 axioms). This is a *generalization* of the earlier test, which in the repository existed only for the cube (`coprime_div_cube_unit`, `AngleTrisection.v`); now it covers any degree $n$. The corollaries `gauss_square`/`gauss_cube` recover the special cases $n=2,3$.
[^13]: `cbrt2_not_in_Qsqrt2` (`stdlib/CubicRoleLimit.v`): no element $a+b\sqrt2$ gives $2$ when cubed.
[^14]: `F5_field` ($\mathtt{has\_inverses}\ 5\ \mathtt{inv5}$) and `F7_field` ($\mathtt{has\_inverses}\ 7\ \mathtt{inv7}$) in `algebra/FiniteFieldFp.v` (0 axioms): the inverses are given by the functions `inv5`, `inv7`, and zero has no inverse (`zero_no_inverse_F7`).
[^15]: `fermat5` ($a^4\bmod5=1$ for $1\le a\le4$) and `fermat7` ($a^6\bmod7=1$ for $1\le a\le6$) in `FiniteFieldFp.v`. Thus every nonzero element has finite order dividing $p-1$.
[^16]: `one_square` (`stdlib/HurwitzTower.v`).
[^17]: `two_square` (ibid.).
[^18]: `four_square` and `euler_four_square` (`HurwitzTower.v`, `RationalQuaternions.v`).
[^19]: `eight_square` (`HurwitzTower.v`).
[^20]: `unit_quaternion_closed` (`RationalQuaternions.v`), `unit_octonion_closed` (`HurwitzTower.v`): the product of units is again a unit. `HurwitzTower.v` itself notes that the octonion unit structure is a Moufang loop, not a group.
[^21]: The bridge to rotation groups: `foundation/NormFormTowerBridge.v` (5 Qed, 0 axioms)—the dimension-2 storey of the norm tower *is* the rational circle $\mathrm{SO}(2,ℚ)$ (`n2_rung_is_SO2Q_closure`), with the concrete triple $3{:}4{:}5$ ($(\tfrac35)^2+(\tfrac45)^2=1$, `unit_345_n2`) and the closure of the unit quaternions of storey 4 (`unit_quaternion_closed`). The algebraic *gate* for landing on this circle is `foundation/GapPythagoreanBoundary.v` (11 Qed, 0 axioms): the rationality of an eigenvalue $\Leftrightarrow$ the Pythagorean property $\Leftrightarrow$ the discriminant is a perfect square (`gap_element_iff_pythagorean`, `gap_element_iff_disc_square`), decidable over $ℤ$ (`gap_element_decidable_Z`); the same triple $3{:}4{:}5$ (`bcs_345_element`). Machine-checked, 0 axioms.
[^22]: That is, the formal layer is *positive* (the identities $1,2,4,8$ and closure); the impossibility of the other dimensions is a classical result, not reformalized.
[^23]: `algebra/AlgebraicClosureProcess.v` (0 axioms): the abstract tower `AlgTower` (rungs, dimensions, embeddings with strict growth); `no_maximal_rung` (there is no maximal rung), `tower_unbounded` (the dimensions exceed any bound), `germ_finitely_sited` (every element of the colimit is localized at a finite rung), the capstone `closure_is_a_process`. The concrete instance `multiquadratic` is a multiquadratic tower of dimensions $2^n$; its rung 2 coincides in dimension with $[ℚ[\sqrt2,\sqrt3]:ℚ]=4$ from 11.5.
