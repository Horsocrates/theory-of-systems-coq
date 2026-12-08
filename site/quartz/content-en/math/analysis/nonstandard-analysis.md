---
title: "Nonstandard Analysis"
description: "Analysis › Nonstandard Analysis: The infinitesimal as a process; The ring of germs and the ideal of infinitesimals; The standard part (the shadow); The derivative and the integral through infinitesimals; A ring, not a field: one gap; The ultrafilter as the engine of the role-limit; The boundary as invertibility; the seed negb; The map of mathematics beyond the boundary."
translationOf: "math/analysis/nonstandard-analysis.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=a5c6f6c1b6" data-mc-css>

A topic of the branch [[math/analysis/index|Analysis]]: 8 subtopics. The text is assembled from sections of chapters 19.1, 19.2, 19.3, 19.4, 19.5 and 19.7 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#the-infinitesimal-as-a-process" data-router-ignore data-no-popover="true">The infinitesimal as a process</a><a href="#the-ring-of-germs-and-the-ideal-of-infinitesimals" data-router-ignore data-no-popover="true">The ring of germs and the ideal of infinitesimals</a><a href="#the-standard-part-the-shadow" data-router-ignore data-no-popover="true">The standard part (the shadow)</a><a href="#the-derivative-and-the-integral-through-infinitesimals" data-router-ignore data-no-popover="true">The derivative and the integral through infinitesimals</a><a href="#a-ring-not-a-field-one-gap" data-router-ignore data-no-popover="true">A ring, not a field: one gap</a><a href="#the-ultrafilter-as-the-engine-of-the-role-limit" data-router-ignore data-no-popover="true">The ultrafilter as the engine of the role-limit</a><a href="#the-boundary-as-invertibility-the-seed-negb" data-router-ignore data-no-popover="true">The boundary as invertibility; the seed negb</a><a href="#the-map-of-mathematics-beyond-the-boundary" data-router-ignore data-no-popover="true">The map of mathematics beyond the boundary</a><a href="#err-analysis" data-router-ignore data-no-popover="true">E/R/R Analysis</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## The infinitesimal as a process

### The Infinitesimal Is a Process

*From the volume — [chapter 19.1, this section](<math/Volume/19 Nonstandard Analysis over Processes/01 Infinitesimal as Process.md#the-infinitesimal-is-a-process>).*

Take $\delta_n = 1/(n+1)$: $1, \tfrac12, \tfrac13, …$ This is a *process*, finitely actual at every stage (P4): at stage $n$ we have before us a concrete rational number, not a completed object. It has two different statuses, which classical intuition confuses.

*As an element* $\delta$ is **nonzero**: $1/(n+1)\neq 0$ for every $n$—and even as a germ $\delta\not\sim 0$ (there is no tail on which $\delta_n=0$). *As a role* $\delta$ is **infinitesimal**: for every standard $\varepsilon>0$, from some $n$ on, $|\delta_n|<\varepsilon$ holds[^1].

This is where the old riddle “is the infinitesimal zero or not?” falls away. Nonzeroness is a *fact about elements* ($\delta_n\neq 0$); infinitesimality is a *role* (the behavior of the process in the limit). They do not contradict each other, because they belong to different levels: $\delta$ is not a number with a paradoxical property but a *process*. In the next chapter the same move will rigorously lay open Berkeley’s paradox of the “ghosts of departed quantities”: the ghost is the shadow operation, taken at the end, not a substitution of zero.

**Formalization of the subtopic:** [[math/db/src/nonstandard/GermInfinitesimal.v.md|GermInfinitesimal.v]]

## The ring of germs and the ideal of infinitesimals

### The Ring of Germs: $\omega\cdot\delta=1$ and the Trace of the Missing Ultrafilter

*From the volume — [chapter 19.1, this section](<math/Volume/19 Nonstandard Analysis over Processes/01 Infinitesimal as Process.md#the-ring-of-germs-omegacdotdelta1-and-the-trace-of-the-missing-ultrafilter>).*

Processes $ℕ\toℚ$ are added and multiplied pointwise and identified as *germs*—by the Fréchet filter: $x\sim y$ if $x_n=y_n$ for all $n\ge N$, for some $N$ (cofinite agreement). This rule is given *constructively*: it requires no choice on $2^{ℕ}$ and does not select one of two infinite parts (although for arbitrary processes it is not a total Boolean decider). We work with germs at the *setoid* level—processes modulo $\sim$, with operations compatible with $\sim$ (congruent); an explicit quotient type is not needed, and no ultrafilter is used. This is the ring of germs $ℚ^{ℕ}/\text{Fréchet}$.

$\delta$ is *invertible* in the ring of germs: its inverse representative is the process $\omega_n=n+1$ ($1,2,3,…$, an infinitely *large* quantity), and $\omega\cdot\delta\sim 1$[^2]. The infinitely large and the infinitesimal are mutually inverse processes; there is no mystery, just the ordinary $1/(n+1)\cdot(n+1)=1$.

But the ring of germs is precisely **a ring, not a field**: it has *zero divisors*. The indicator of the evens $E_n=[ n\text{ even} ]$ and the indicator of the odds $O_n=[ n\text{ odd} ]$ are both nonzero as germs (each equals $1$ infinitely often), but their product is pointwise zero: $E\cdot O\sim 0$[^3].

*Zero divisors are the machine TRACE of the missing ultrafilter. An ultrafilter would decide “the set of evens is large OR the set of odds is,” identifying one of $E,O$ with $1$ and the other with $0$—and thereby removing this particular zero divisor. Without this decision both are nonzero, while the product is zero. The undecidedness of “what is large” is the role-limit gap itself (Chapter 3); a field requires closing it (Chapter 4).*

### The Infinitesimals Form an Ideal

*From the volume — [chapter 19.1, this section](<math/Volume/19 Nonstandard Analysis over Processes/01 Infinitesimal as Process.md#the-infinitesimals-form-an-ideal>).*

Infinitesimals behave algebraically as the “negligible”: the sum of two infinitesimals is infinitesimal, and the product of a finite quantity and an infinitesimal is infinitesimal[^4]. That is, the infinitesimals form an *ideal* in the ring of finite germs—the algebraic backbone of the notion “negligibly small,” on which the whole technique of $\infty$-small quantities rests: to discard an infinitesimal correction is to factor by this ideal. The chapter’s capstone gathers four facts—$\delta$ is nonzero-and-$\infty$-small, $\omega\cdot\delta=1$, zero divisors, the ideal—into one machine-checked statement[^5].

**Formalization of the subtopic:** [[math/db/src/nonstandard/GermInfinitesimal.v.md|GermInfinitesimal.v]]

## The standard part (the shadow)

### The Shadow: The Standard Part as a Partial Function

*From the volume — [chapter 19.2, this section](<math/Volume/19 Nonstandard Analysis over Processes/02 Shadow Derivative Integral Calculus as One Operation St.md#the-shadow-the-standard-part-as-a-partial-function>).*

The standard part $\st(x)$ is the standard value to which the process $x$ is infinitely close. Where it exists, it is **unique**: two limits of one convergent process coincide—this is the L5 determinism of the shadow (mathematically, the ordinary uniqueness of the limit)[^6]. This is the Element side.

But the shadow is **partial**. The canonical witness is the oscillator $\mathrm{alt}(n)=(-1)^n$: $1,-1,1,-1,…$ It is *bounded* but *not Cauchy* and **has no shadow**[^7]. To assign it a shadow, one must CHOOSE which subsequence is the limit: “the evens are large”—shadow $+1$; “the odds are large”—shadow $-1$. Two incompatible values[^8]—there is no canon: the shadow is completed only by an external choice of tail (the even or the odd subsequence), and an ultrafilter is the global version of such a choice (a role-limit, Chapter 4).

*And here is the machine bridge to Chapter 1: $\mathrm{alt}=E-O$, the difference of the same indicators of the evens and the odds whose PRODUCT was a zero divisor[^9]. One undecided Evens/Odds split shows itself twice: additively, as an oscillator without a shadow; multiplicatively, as a zero divisor. The same boundary, two algebraic forms.*

**Formalization of the subtopic:** [[math/db/src/nonstandard/StandardPart.v.md|StandardPart.v]]

## The derivative and the integral through infinitesimals

### The Derivative through the Infinitesimal: Berkeley’s Paradox Laid Open

*From the volume — [chapter 19.2, this section](<math/Volume/19 Nonstandard Analysis over Processes/02 Shadow Derivative Integral Calculus as One Operation St.md#the-derivative-through-the-infinitesimal-berkeleys-paradox-laid-open>).*

The derivative is the shadow of the difference quotient. Take $f(x)=x^2$. The increment $\delta$ is nonzero at every step, so division is legitimate (no $0/0$), and pointwise

$$
\frac{f(x+\delta)-f(x)}{\delta}=2x+\delta
$$

*exactly*—an identity of field algebra on the Element side[^10]. The remainder is exactly $\delta$; the shadow removes it, and $f'(x)=2x$ **exactly**[^11].

This is where Berkeley’s paradox is laid open. The classical charge against fluxions is that they divide by $o$ as by a nonzero quantity, THEN set $o=0$—phantoms of vanished quantities (Berkeley’s *ghosts of departed quantities*). There is no contradiction: $\delta$ is a process, at every step $\delta_n>0$ (we divide legitimately), and nowhere does it “become” zero; “$o=0$” is a separate operation, the taking of the *shadow* (the limit of the process). The ghost is $\delta_n$: nonzero at each step, vanishing only in the shadow.

The same device carries the cube through as well: from the identity $(f(x+\delta)-f(x))/\delta = 3x^2+3x\delta+\delta^2$ the remainder $3x\delta+\delta^2$ is bounded by $(3|x|+1) \delta$ and vanishes in the shadow, so that $f'(x^3)=3x^2$ **exactly**[^12]. And the finitization boundary: the limits $2x$ and $3x^2$ are *rational* for rational $x$, and the processes $2x+\delta_n$ and $3x^2+3x\delta_n+\delta_n^2$ converge INSIDE the Element side—on the checked powers ($1,x,x^2,x^3$) the boundary is not crossed. The general polynomial theorem is the next step; for nonpolynomial functions additional limit estimates arise (the general $x^n$ and transcendental $f$ are the horizon).

### The Integral Is the Shadow of a Hyperfinite Sum

*From the volume — [chapter 19.2, this section](<math/Volume/19 Nonstandard Analysis over Processes/02 Shadow Derivative Integral Calculus as One Operation St.md#the-integral-is-the-shadow-of-a-hyperfinite-sum>).*

The integral is the same shadow operation, only over a sum. The left Riemann sum for $f(x)=x$ with $n$ subintervals (step $1/n$—the same infinitesimal grid $\delta$ as the increment of the derivative; points $k/n$) is $\sum_{k<n}(k/n)(1/n)$. This is a *process of finite sums* (hyperfinite in the process reading), not a substituted formula; its closed form is expressed through Gauss’s sum $\sum_{k<n}k=n(n-1)/2$, proved over $ℕ$[^13]. Explicitly, the sum equals $\tfrac12-\tfrac{1}{2n}$ (the finite sum itself), and its *shadow* (the limit of the process) equals $\int_0^1 x=\tfrac12$ **exactly**[^9]: the grid $\delta$ is nowhere zero (we summed legitimately), $\tfrac12$ is reached only in the shadow, and the remainder $\tfrac{1}{2n}$ vanishes.

*Here is the heart of nonstandard analysis: $\int=\st\!\big(\sum f(k\delta) \delta\big)$ and $f'=\st\!\big(\Delta f/\delta\big)$—BOTH halves of the calculus are one operation $\st$ over processes with an infinitesimal $\delta$. And again the Element: the limits $\tfrac12$ and $\tfrac13$ are rational—integrating the checked powers does not cross the boundary.*

By the same device $\int_0^1 x^2=\tfrac13$ is also closed by machine (through $6\sum k^2=n(n-1)(2n-1)$: the sum is $\tfrac13-\tfrac1{2n}+\tfrac1{6n^2}$, the shadow $=\tfrac13$)[^14]. The general $\int_0^1 x^n=\tfrac1{n+1}$ (Faulhaber/Bernoulli sums) and the integral of an arbitrary smooth function remain the horizon—the arena of the Riemann theory of the integral.

**Formalization of the subtopic:** [[math/db/src/nonstandard/DerivativeViaInfinitesimal.v.md|DerivativeViaInfinitesimal.v]] · [[math/db/src/nonstandard/HyperfiniteSum.v.md|HyperfiniteSum.v]]

## A ring, not a field: one gap

### A Ring, Not a Field

*From the volume — [chapter 19.3, this section](<math/Volume/19 Nonstandard Analysis over Processes/03 A Ring Not a Field One Gap Three Forms.md#a-ring-not-a-field>).*

A field has no zero divisors: if $xy=0$, then $x=0$ or $y=0$. The germ ring of processes *violates* this rule. The indicator of the evens $E$ and that of the odds $O$ are both nonzero as germs, but $E\cdot O\sim 0$ (Chapter 1). Hence $E$ is nonzero but **non-invertible**: its inverse would be $1/E(n)=1/0$ at the odd indices. The Fréchet ring of germs is not a field[^15].

Invertibility in the ring of germs has an exact characterization: *a unit $\Leftrightarrow$ eventually nonzero* (then the inverse is the termwise $1/x$ on the tail), and *a zero divisor $\Leftrightarrow$ zeros occur arbitrarily far out* (the zero set is infinite—cofinal in the order of $ℕ$, not necessarily cofinite)[^16]. The infinitesimal $\delta=1/(n+1)$ is a *unit* (nonzero everywhere, with inverse $\omega=n+1$); the indicator $E$ is a *zero divisor*[^17]. Thus algebra divides: what is eventually nonzero is invertible (the Element); what vanishes infinitely often is the gap.

### One Gap, Three Forms

*From the volume — [chapter 19.3, this section](<math/Volume/19 Nonstandard Analysis over Processes/03 A Ring Not a Field One Gap Three Forms.md#one-gap-three-forms>).*

Where does a zero divisor come from? From an *undecided distinction*. Let us call a set $S$ **undecided** if both it and its complement occur *infinitely often*—for every $N$ there is $n\ge N$ with $n\in S$ (this is *cofinality in the order* of $ℕ$, **not** cofiniteness: the complement need not be finite). $E$ (the evens) and $O$ (the odds) are the canonical example: both are infinite, but neither is cofinite. The definition is *positive* (both infinitely often), without double negation—therefore everything below is constructive, without the law of excluded middle.

And this one property generates **three** forms of one gap[^4]:

- **multiplication**—a zero divisor: $\ind S\cdot\ind\neg S\sim 0$, but neither factor is $\sim 0$;
- **addition**—an oscillator without a shadow: $\osc S=\ind S-\ind\neg S$ has no constant shadow (this is exactly the $\mathrm{alt}$ of Chapter 2);
- **the ring**—non-invertibility: $\ind S$ is not a unit.

*Three algebraic faces—multiplication, addition, invertibility—of one and the same thing: Fréchet does not decide which of $S,\neg S$ is “large.” This is a genuine unification (one root $\to$ three forms), not a new theorem of nonstandard analysis—the forms themselves are classical; what is new is their reduction to one root, by machine and without `classic`.*

### The Gap Concerns Size, Not Membership

*From the volume — [chapter 19.3, this section](<math/Volume/19 Nonstandard Analysis over Processes/03 A Ring Not a Field One Gap Three Forms.md#the-gap-concerns-size-not-membership>).*

What exactly is undecidable? Not *membership*: to check $n\in E$ is to compute the parity of $n$, and this is decidable elementwise for every set *represented by a Boolean predicate* $ℕ\to\mathrm{bool}$[^18]. What is undecidable is *size*—“is $S$ large.” The Fréchet filter decides only the extreme cases: cofinite sets are large, finite ones small; for $E$ and $O$ it does not choose a side. The singleton $\{0\}$ is finite (its size is decided—an Element), while $E$ is undecided[^19]. The far side of the boundary is therefore *graded*: the Element (both axes decided) $\sqsubset$ the LPO rung (membership decidable, size not: $E$) $\sqsubset$ the Turing rung (membership undecidable: halting).

*The gap lives in **totalization**, not in the set: $E$ is computable elementwise, but “is it large” requires an external decision. And this decision is stronger than a one-off one: $\mathrm{LPO}$ decides *one* limiting alternative, whereas an ultrafilter decides *coherently for all* subsets of $ℕ$ at once. This is a global choice principle (a fragment of the Axiom of Choice), standing above the one-off $\mathrm{LPO}/\mathrm{WLPO}/\mathrm{LLPO}$ decisions.*

The zero divisor is the honest price of “a ring, not a field”: the machine trace of the fact that the distinction “large/small” has been left undecided. Closing it is the task of the next chapter.

**Formalization of the subtopic:** [[math/db/src/nonstandard/NonstandardOverProcessesSynthesis.v.md|NonstandardOverProcessesSynthesis.v]] · [[math/db/src/nonstandard/UltrafilterRoleLimit.v.md|UltrafilterRoleLimit.v]] · [[math/db/src/nonstandard/UndecidedHierarchy.v.md|UndecidedHierarchy.v]] · [[math/db/src/nonstandard/UnitZeroDivisorBoundary.v.md|UnitZeroDivisorBoundary.v]]

## The ultrafilter as the engine of the role-limit

### The Ultrafilter Is a 2-Valued Measure

*From the volume — [chapter 19.4, this section](<math/Volume/19 Nonstandard Analysis over Processes/04 Ultrafilter as Role Limit Engine.md#the-ultrafilter-is-a-2-valued-measure>).*

Filter, measure, and algebra are one object in three guises. In the Stone reading an ultrafilter on $ℕ$ is equivalent to a *2-valued Boolean measure* on $\mathcal P(ℕ)$, finitely additive on disjoint unions: to each set $0$ or $1$, $ℕ$ itself receives $1$, the complement is respected ($m \neg S=\neg m S$), and the measure is monotone[^20]. The constructive core is the *Fréchet premeasure*, and it is *partial*: it gives $1$ to a cofinite set and $0$ to a finite one, but does not totalize all subsets. A set like $E$ it leaves *open* (neither $1$ nor $0$), not because membership in it is undecidable (parity is computable!), but because $E$ is *neither finite nor cofinite*[^21].

A 2-valued uf-measure, by contrast, *totalizes* the open: it is *prime*—for every $S$ exactly one of $S,\neg S$ receives measure $1$ (for a nontrivial ultrafilter extending Fréchet, all finite sets are small)[^22]. Thus the filter (undecidedness), the measure (the ultrafilter), and the algebra (the zero divisor of Chapter 3) turn out to be one object.

*Honestly: the tempting bridge “undecided $=$ non-measurable” is **false**—the set of evens has density $1/2$; it is perfectly measurable by a real-valued measure. The role-limit lies not in “non-measurability” but in the demand for an **exactly 2-valued** measure (choosing a side for every set): density-$1/2$ is Element-like, while the 2-valued uf-measure is a role-limit.*

### No-Go and Noncanonicity: Why a Role-Limit

*From the volume — [chapter 19.4, this section](<math/Volume/19 Nonstandard Analysis over Processes/04 Ultrafilter as Role Limit Engine.md#no-go-and-noncanonicity-why-a-role-limit>).*

Why is the ultrafilter a role-limit rather than an Element truth? Two machine facts. *No-go*: the Fréchet ring of germs is not a field—the indicator $E$ is nonzero but non-invertible (Chapter 3)[^23]. *Localization and noncanonicity*: the whole obstacle is exactly one undecided set, Evens. Declare “Evens is large” (the quotient by equality on the evens)—and $E$ *becomes a unit* (its own inverse). Declare “Odds is large”—and the same $E$ *becomes zero*. One element, two opposite fates from a free decision[^24]—there is **no** canonical value; the choice lies on the role-limit side.

An important caveat about the boundary. The existence of a free ultrafilter on $ℕ$ is *not* a constructive object: it follows from fragments of the Axiom of Choice (the Boolean prime ideal theorem / the ultrafilter lemma) and in general is not provable in ZF. We do not “refute” it and do not break the field axioms, and nothing “allows” “division by zero.” The ultrafilter only gives a *license* to declare an infinite set of zero coordinates negligible—after which there is no longer anything zero to divide by. We present exactly the obstacle that it exists to patch, and we prove that the patching is noncanonical.

### Needed Only for the Field; the Scaffolding Is Removable

*From the volume — [chapter 19.4, this section](<math/Volume/19 Nonstandard Analysis over Processes/04 Ultrafilter as Role Limit Engine.md#needed-only-for-the-field-the-scaffolding-is-removable>).*

And here is the key point: the ultrafilter is needed **only** to make the ring a field (a total order, the full Łoś transfer). But the whole calculus of Chapter 2—the derivative, the integral, the shadow—lived on the *ring* of germs, without any ultrafilter. There was no need to decide “what is large” there.

And there is a formal backbone to this—*conservativity*. A known meta-theorem (Nelson): nonstandard analysis is conservative over standard mathematics (ZFC)—every *standard* statement provable by means of $^{*}ℝ$ is provable without them as well. Hence the role-limit scaffolding (the ultrafilter) is **removable** for real content[^25]. ToS makes this removal the default: we work on processes and germs, and the ultrafilter is (removable) formwork.

*The ultrafilter is a role-limit engine: it coherently chooses a side for all subsets at once—and precisely by this it is stronger than the one-off $\mathrm{LPO}$ (it is a fragment of the Axiom of Choice); it gives the field and the full transfer—but as an **organizing role**, not a presentable object, and one removable by conservativity.*

**Formalization of the subtopic:** [[math/db/src/nonstandard/SeedMeasureBridge.v.md|SeedMeasureBridge.v]] · [[math/db/src/nonstandard/UltrafilterRoleLimit.v.md|UltrafilterRoleLimit.v]]

## The boundary as invertibility; the seed negb

### The Boundary Is Invertibility; Two Atlases

*From the volume — [chapter 19.5, this section](<math/Volume/19 Nonstandard Analysis over Processes/05 The Boundary Is Invertibility One Seed Negb.md#the-boundary-is-invertibility-two-atlases>).*

Chapter 3 gave the characterization: a unit $\Leftrightarrow$ eventually nonzero; a zero divisor $\Leftrightarrow$ zeros occur arbitrarily far out. Hence the finitization boundary is a question of *invertibility*: the Element side is the units, the role-limit side is their absence.

Let us make the poles visible on germs. The infinitesimal $\delta$ (the stage numbered $n$ is $1/n$) is nonzero at *every* stage—hence it is a *unit*: its inverse is the process $n\mapsto n$[^26]. The infinitesimal is not an “almost zero” from which there is nothing left to take: it is a full-fledged invertible Element, and division by it is legitimate at every stage; that it “vanishes” is a property of its *shadow* (Chapter 2), not of the infinitesimal itself. By contrast, the indicator of the even indices vanishes on the odd ones infinitely often—and is therefore a *zero divisor*: multiplied by the indicator of the odds, it gives zero stage by stage, while not itself being zero[^27]. To decide at which pole an element lies is to decide whether its zero set is finite; and in the general case this is the halting problem.

And this invertibility is one and the same on two arenas. On integer $2\times2$ matrices a unit is exactly $\det=\pm1$: invertibility over $ℤ$ is equivalent to $\det\pm1$ (the inverse is written out explicitly through the adjugate)[^28]. This is the *Element side of the reduction atlas*—five engines of rationality brought into one $2\times2$ matrix (another part of the volume; here only its unit core). On the germ ring a unit is a constant $q\neq 0$ (with inverse $1/q$). Two atlases—one invertibility[^29].

*In this atlas the finitization boundary lies not “between numbers” but **between the invertible and the non-invertible**—and invertibility is relative to the arena ($\det 2$ rules it out over $ℤ$, but not over $ℚ$). The Element pole is the units; the far side is non-unitness, and in the germ arena, especially sharply, the zero divisors (though not every non-invertibility is a zero divisor).*

### One Seed $\negbb$—Four Faces

*From the volume — [chapter 19.5, this section](<math/Volume/19 Nonstandard Analysis over Processes/05 The Boundary Is Invertibility One Seed Negb.md#one-seed-negbbfour-faces>).*

Where does the role-limit side come from? From one anti-fixed point. The complement flip $\negbb$ has no fixed point: $\negbb b\neq b$[^30]. Through the complementary split $S/\neg S$ this single seed generates, by machine, four role-limit phenomena:

- **algebra**—the zero divisor: the indicators of the split give $\ind S\cdot\ind\neg S\sim 0$;
- **measure**—the primeness of the ultrafilter: $m S\neq m \neg S$ is *derived* from $\negbb b\neq b$ (Chapter 4)[^31];
- **counting**—uncountability: there is no surjection $ℕ\to 2^{ℕ}$ (the diagonal $d=\lambda k. \negbb(e_k k)$, Cantor);
- **membership**—Russell: there is no naive comprehension.

The first three are the summary theorem of one bridge[^32]; the fourth is the next step.

*Honestly: this is **not** “all one and the same” by label. The undecided set and the diagonal are *different* objects. What is proved is something else, and exact: one map $\negbb$ (the complement flip) *generates* all four—algebra, measure, counting, membership.*

### The Root Is the Shadow of P1

*From the volume — [chapter 19.5, this section](<math/Volume/19 Nonstandard Analysis over Processes/05 The Boundary Is Invertibility One Seed Negb.md#the-root-is-the-shadow-of-p1>).*

What links counting (Cantor) and membership (Russell)? One theorem—Lawvere’s: if $g:X\to(X\to B)$ is point-surjective, then every $f:B\to B$ has a fixed point[^33]. Take $f=\negbb$ (without a fixed point): then a point-surjection *does not exist*. With $X=ℕ$, $B=\mathrm{bool}$ this is Cantor (uncountability); with membership $\mathrm{mem}:X\to(X\to\mathrm{bool})$ it is Russell: there is no naive comprehension[^34].

The classical Russell argument shows that naive self-membership $x\in x$ destroys universal comprehension; and P1 of the ToS core *architecturally* rules out this type of self-membership through levels (no $x\in x$; `russell_paradox_blocked` is a citation—we do not edit the core). In this sense **the seed of the role-limit side, $\negbb$, is the shadow of the excluded self-membership**, and P1 is its constructive prevention at the level of membership.

Let us specify that the far side is not homogeneous—undecidability lives on two axes. On one axis is *membership*: is it computable whether an index lies in the set? For every indicator process, yes; for the halting set, no. On the other is *size*: does Fréchet decide whether the set is large? For a finite set, yes; for an undecided one, no. And here is the subtlety: the indicator of the evens and the indicator of a single point are *both* computable elementwise, but the first is undecided in size, while the second is finite. What distinguishes them is not “the uncomputability of the set” but *the undecidedness of totalization*: the role-limit character lies not in the carrier but in the attempt to assemble it into a whole.

*The verdict map closes the picture: among these four phenomena only the *unit* is at the Element pole of invertibility; the zero divisor, Cantor, and Russell are all at the role-limit pole[^35]. One boundary—invertibility; one generating scheme of the far side—the anti-fixedness of $\negbb$ $=$ the shadow of P1.*

**Formalization of the subtopic:** [[math/db/src/nonstandard/BoundaryIsInvertibility.v.md|BoundaryIsInvertibility.v]] · [[math/db/src/nonstandard/FinitizationBoundaryGeneratingStructure.v.md|FinitizationBoundaryGeneratingStructure.v]] · [[math/db/src/nonstandard/RoleLimitIsP1Shadow.v.md|RoleLimitIsP1Shadow.v]] · [[math/db/src/nonstandard/SeedDiagonalBridge.v.md|SeedDiagonalBridge.v]] · [[math/db/src/nonstandard/UnitZeroDivisorBoundary.v.md|UnitZeroDivisorBoundary.v]]

## The map of mathematics beyond the boundary

### The Single Root: One Distinction—Three Forms

*From the volume — [chapter 19.7, this section](<math/Volume/19 Nonstandard Analysis over Processes/07 Synthesis Map of Mathematics Beyond the Boundary.md#the-single-root-one-distinctionthree-forms>).*

The whole role-limit side of the part grows from one place. The *undecided distinction* $\mathrm{undecided} S$ is given by a subset $S\subseteqℕ$ for which both $S$ and its complement hold *infinitely often*: the Fréchet filter (the cofinite one) does not decide “which of them is large.” This is a **positive** property (both occur arbitrarily far out—but not “cofinitely”), not a double negation.

This one property gives, by machine, **three** forms of one gap[^1]:

- **($\times$) zero divisor:** $\mathrm{ind} S\cdot\mathrm{ind} \neg S\sim 0$ (pointwise zero), but neither factor is $\sim 0$—both take the value $1$ infinitely often;
- **($+$) oscillator without a shadow:** $\mathrm{osc} S$ (values $\pm1$) has no constant shadow—the limit does not exist;
- **(ring) non-invertibility:** $\mathrm{ind} S$ has no inverse—it would vanish on the cofinal complement.

The canonical $\mathrm{undecided}$ set is the evens, $\mathrm{evens}$. This is the structural reason why the germ ring of processes is *a ring, not a field* (Chapter 3): the gap is not an algebraic defect but *one* root in three garbs.

*Honestly about the status. Constructivity here is no accident: all three forms are derived **without** the axiom L3 (excluded middle) precisely because $\mathrm{undecided}$ is given positively (both arbitrarily far out: $S$ and $\neg S$ are cofinal, not cofinite), and not as $\neg(\text{cofinite})$—the latter would require the elimination of a double negation. The genuine content is the **unification** (one root $\to$ three forms) by machine, not a new theorem of nonstandard analysis.*

The same root is also visible algebro-logically (Chapter 5): the anti-fixed point $\mathrm{negb} b\neq b$—Lawvere’s seed—generates the zero divisor, the prime resolution of the ultrafilter measure, uncountability ($ℕ\to 2^ℕ$), and Russell; and on the ToS core this is the shadow of P1 (no self-membership). One seed—many refractions.

### The Map by Layers

*From the volume — [chapter 19.7, this section](<math/Volume/19 Nonstandard Analysis over Processes/07 Synthesis Map of Mathematics Beyond the Boundary.md#the-map-by-layers>).*

Now the whole part is in one table. The rows are the layers of nonstandard analysis; the columns are the three statuses of the verdict.

| **Layer** | **Element** (process, $0$ ax) | **role-limit** (formwork) | **Illusory** (phantom) |
|---|---|---|---|
| $\infty$-small | the germ ring $ℚ^{ℕ}/$ Fréchet, $\delta=1/(n+1)$, the derivative | the field $^{*}ℝ$ (ultrafilter) | — |
| transfer | Fréchet: the cofinite filter / eventual equality | the full Łoś transfer | — |
| measure, integral | hyperfinite $=$ Riemann; Loeb as the limit of finite ones | standardization | the non-measurable (Vitali) |
| filters | cofinite (Fréchet) | ultrafilter-ROLE ($\mathrm{LPO}_\omega$) | ultrafilter-object without a witness; $\betaℕ\setminusℕ$ |
| pathology | — | — | Hamel, Banach–Tarski, a well-ordering of $ℝ$ |

The map reads as one sentence: the left and middle columns are one and the same process mathematics (Element plus *removable* formwork by conservativity), the right one holds artifacts of the chosen set theory.

And the boundary between the left and the middle runs at *one* point—the maximization of the cofinite filter to a nonprincipal ultrafilter, that is, the omniscience $\mathrm{LPO}_\omega$ (a coherent decision of “is $S$ large” for *all* subsets at once). In the foundation of the project this place is marked by the ladder of principles of omniscience $\mathrm{LLPO}\sqsubset\mathrm{WLPO}\sqsubset\mathrm{LPO}$[^36], and in the registry of set-theoretic assumptions the power set and choice are assigned to the role-limit side[^37]. This is the same finitization boundary as in thesis H1 of the whole volume: *the finitization boundary $=$ the boundary of constructivity*.

### What We Do Not Claim: The Horizon

*From the volume — [chapter 19.7, this section](<math/Volume/19 Nonstandard Analysis over Processes/07 Synthesis Map of Mathematics Beyond the Boundary.md#what-we-do-not-claim-the-horizon>).*

The map would be dishonest without an explicit boundary of scope. ToS does **not** reformalize all of nonstandard analysis.

**Claimed (and backed by machine).**
(a) The Element core is built: the germ ring over processes, $\delta$, the shadow $\mathrm{st}$, the derivative and the integral—0 axioms (Chapters 1–3).
(b) The role-limit is honestly marked (ultrafilter $=$ omniscience, Chapter 4), and *conservativity*—what makes the scaffolding removable—is *cited* (Nelson, in the corresponding metatheoretical sense and for standard statements of the language under consideration: a standard consequence obtained through NSA scaffolding has a standard proof), not reproved.
(c) The illusory is named, with one anchor theorem (Banach–Tarski, Chapter 6).

**The horizon (mathematically, not as unfinished work).** The full Łoś transfer, Loeb measure in general form, saturation, choice-requiring functional analysis (Hahn–Banach, Tychonoff, Baire)—remain outside this part. This is an honest horizon: their Element cores (separable, countable, sequential cases) are real and processual, but are not built here.

*And about the unification—honestly. The single root (§ “The Single Root: One Distinction—Three Forms”), the boundary as invertibility, and $\mathrm{negb}=$ the shadow of P1 (Chapter 5) are a **synthesis**: the components are classical (Lawvere, Cantor, Russell, Stone’s two-valued measure, $\det\pm1$). What is genuine is their reduction to one root, by machine, not new theorems.*

**Formalization of the subtopic:** [[math/db/src/foundation/RoleLimitLadder.v.md|RoleLimitLadder.v]] · [[math/db/src/foundation/ZFCAxiomLedger.v.md|ZFCAxiomLedger.v]] · [[math/db/src/nonstandard/NonstandardOverProcessesSynthesis.v.md|NonstandardOverProcessesSynthesis.v]]

## E/R/R Analysis

The E/R/R analysis of chapters 19.1, 19.2, 19.3, 19.4, 19.5 and 19.7: this is their home topic — its subtopics take up most of the chapter.

### E/R/R Analysis: The Germ as a System (chapter 19.1)

*From the volume — [chapter 19.1, this section](<math/Volume/19 Nonstandard Analysis over Processes/01 Infinitesimal as Process.md#err-analysis-the-germ-as-a-system>).*

Let us analyze the ring of germs by E/R/R in the generating order Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** The holding rule is *germ equality* (the Fréchet filter): $x\sim y$ under cofinite agreement. The ring operations are pointwise and compatible with $\sim$ (congruent). The roles are read from the *eventual* behavior of the process, not from individual values.

**Roles (L4).** The germ class; three roles by the behavior of the process: *finite*—a bounded process, *infinitely large*—an unbounded one, *infinitesimal*—one tending to zero (in the standard $\varepsilon$-sense). $\delta$ is the canonical infinitesimal, $\omega$ the canonical infinitely large quantity (inverse to $\delta$ in the ring). Invertibility is the role of a unit; a zero divisor is the role of the gap.

**Elements (L1 + P4).** The bearers are processes $ℕ\toℚ$, finitely actual at every stage: $\delta_n=1/(n+1)$, $\omega_n=n+1$, the even/odd indicators. There is no completed “infinitesimal number”—only a process.

**Well-formedness check.** The rule is germ equality; the roles are infinitesimal / finite / infinitely large; the elements are rational processes; there are no overlaps. $\delta$ itself is a complete E/R/R system: the rule-descent $n\mapsto 1/(n+1)$ (Archimedean decrease), the role “$<$ every standard $\varepsilon$,” and the elements, rational values.

**What the analysis yields.** It removes the riddle of the infinitesimal: $\delta$ is nonzero (an element) and $\infty$-small (a role)—this is not a paradox but two levels of one process. And it names the boundary: the ring of germs is the Element core (decidable, 0 axioms); the field $^{*}ℝ$ (a total order, full transfer) requires closing the gap of the zero divisors with an external ultrafilter—a role-limit, and this is the horizon of Chapter 4. Zero divisors are the honest price of “a ring, not a field”: the machine trace of that very undecided distinction.

The infinitesimal has been built as a process. The next chapter brings the *shadow* (the standard part) and the *derivative* through the infinitesimal: one operation $\mathrm{st}$, on which the whole calculus rests, and a rigorous laying open of Berkeley’s paradox.

### E/R/R Analysis: Calculus as a Shadow (chapter 19.2)

*From the volume — [chapter 19.2, this section](<math/Volume/19 Nonstandard Analysis over Processes/02 Shadow Derivative Integral Calculus as One Operation St.md#err-analysis-calculus-as-a-shadow>).*

Let us analyze by E/R/R in the generating order Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** The holding rule is the shadow $\st$: single-valued where it exists (L5 determinism); $\delta\neq 0$ at every step makes division and summation legitimate; the difference quotient and the Riemann sum are *exact* identities (the derivative plus remainder $\cdot\delta$; the closed form through Gauss’s sum), and the shadow removes the remainder. One operation $\st$ generates both halves of analysis.

**Roles (L4).** $\delta$ has the role of the increment and the grid (infinitesimal, nonzero); the difference quotient, the role of the slope of the secant; the Riemann sum, the role of the approximation of area; $\st$, the role of the shadow; the derivative and the integral are the tangent and the area as shadows.

**Elements (L1 + P4).** The bearers are processes $ℕ\toℚ$: $\delta_n=1/(n+1)$, the difference quotients $2x+\delta_n$, the partial sums $\tfrac12-\tfrac{1}{2n}$. They are finitely actual at every stage; the shadow is not a term of the process but its limit.

**Well-formedness check.** The rule is the shadow and the exact identities; the roles are the increment, the slope, the area, the shadow; the elements are rational processes; there are no overlaps. The oscillator $\mathrm{alt}$ is an element as a system: the values $\pm 1$ alternate, the role is the oscillator, while the value of the shadow is *not determined internally* $\Rightarrow$ the system is incomplete $\Rightarrow$ an external choice is needed (a role-limit).

**What the analysis yields.** It reduces the calculus to one shadow operation over the infinitesimal and names where it remains on the Element side (polynomials: the limits $2x$ and $\tfrac12$ are rational) and where the role-limit begins (the shadow of a bounded divergent process requires a choice of subsequence). And it connects the additive form of the gap (an oscillator without a shadow) with the multiplicative one (the zero divisor of Chapter 1): one Evens/Odds split.

From this split the next chapter extracts the common root: one undecided distinction generates *three* algebraic forms—a zero divisor, an oscillator without a shadow, and non-invertibility. The ring of germs is not a field, and there is exactly one reason for this.

### E/R/R Analysis: The Undecided Distinction as a System (chapter 19.3)

*From the volume — [chapter 19.3, this section](<math/Volume/19 Nonstandard Analysis over Processes/03 A Ring Not a Field One Gap Three Forms.md#err-analysis-the-undecided-distinction-as-a-system>).*

Let us analyze by E/R/R in the generating order Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** The holding rule is the *undecided distinction*: $S$ and $\neg S$ are both cofinal (positively, constructively). From it come three forms: a zero divisor (multiplication), an oscillator without a shadow (addition), non-invertibility (the ring). A field would require deciding “what is large” by an external choice.

**Roles (L4).** $\ind S$ is the indicator; $\osc S$ is the oscillator; invertibility is the role of a unit (eventually nonzero); a zero divisor is the role of the gap (the zero set is cofinal); size is the role of the undecided (the $\mathrm{LPO}$ axis), membership the role of the decidable (the Turing axis, below the boundary).

**Elements (L1 + P4).** The bearers are processes $ℕ\toℚ$ and sets $ℕ\to\mathrm{bool}$: $E,O$ (undecided), $\{0\}$ (finite), $\delta$ (a unit). They are finitely actual; membership is decidable on each, but size is not.

**Well-formedness check.** The rule is the undecided distinction; the roles are the indicator, the oscillator, the unit, the divisor; the elements are processes and bool-sets; there are no overlaps. $E$ as a system: the values $1,0,1,0,…$ (Elements), the role of indicator and of divisor (Roles), while the unit status is *not determined internally*—the rule of invertibility is external (Fréchet does not decide “is the set of evens large”) $\Rightarrow$ the system is not closed internally (it requires external closure) $\Rightarrow$ a role-limit.

**What the analysis yields.** It reduces everything to one root: the undecided distinction “what is large” generates three algebraic forms of the gap, and the ring of germs is not a field precisely because this question is left open. The Element side consists of eventually nonzero units; the role-limit side, of zero sets that recur arbitrarily far out, decidable only by a global fragment of choice (above the one-off $\mathrm{LPO}$ decisions).

The ring will become a field only at the price of an external, noncanonical choice. The next chapter presents the ultrafilter as a role-limit engine: what it decides, why it cannot be presented, and why, by conservativity, its scaffolding is removable.

### E/R/R Analysis: The Ultrafilter as a System (chapter 19.4)

*From the volume — [chapter 19.4, this section](<math/Volume/19 Nonstandard Analysis over Processes/04 Ultrafilter as Role Limit Engine.md#err-analysis-the-ultrafilter-as-a-system>).*

Let us analyze by E/R/R in the generating order Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** The holding rule is the selection of “large” sets, carried to the maximum: the ultrafilter decides every subset (it is prime and respects complements). The ToS core is the cofinite Fréchet filter (given constructively); the maximization to an ultrafilter is a role-limit (a fragment of choice, above the one-off $\mathrm{LPO}$).

**Roles (L4).** The Fréchet premeasure has the role of the decidable core; the ultrafilter, the role of the total decider ($=$ a 2-valued measure, Stone); the undecided, the role of the open; the zero divisor is the trace of an unclosed choice.

**Elements (L1 + P4).** The bearers are sets $ℕ\to\mathrm{bool}$ and the cofinite filter (the Element core, given constructively). A nontrivial ultrafilter itself is *not* an element: it cannot be presented; its existence is a fragment of the Axiom of Choice.

**Well-formedness check.** The rule is the selection of the “large”; the roles are the premeasure, the ultrafilter, the open; the elements are bool-sets and the cofinite filter; there are no overlaps. The ultrafilter as a system: values on sets (the Element aspect), totalization of size (a Role), but *on the undecided the value is free*—an external choice, a role-limit.

**What the analysis yields.** The ultrafilter is one thing: a filter, a 2-valued measure, a license for the field. Its constructive core (Fréchet) is of the Element kind; its maximization is a role-limit and is removable by conservativity. A considerable part of the calculational content we need here already lives on the ring of processes; the field and full transfer require the ultrafilter, but for the standard results used, this formwork is removable.

The ring, the field, and the ultrafilter have converged on one question—invertibility. The next chapter lays it open as the unifying backbone: the finitization boundary *is* invertibility, and one seed $\mathrm{negb}$ generates the zero divisor, the ultrafilter measure, and uncountability—the shadow of P1.

### E/R/R Analysis: The Generating Structure of the Boundary (chapter 19.5)

*From the volume — [chapter 19.5, this section](<math/Volume/19 Nonstandard Analysis over Processes/05 The Boundary Is Invertibility One Seed Negb.md#err-analysis-the-generating-structure-of-the-boundary>).*

Let us analyze by E/R/R in the generating order Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** The holding rule is invertibility (relative to the arena): the Element pole is inhabited by units, the role-limit pole by non-units (in the germ arena, sharply, by zero divisors); one seed $\negbb b\neq b$ generates the role-limit phenomena and blocks Element totalization (Cantor, Russell); the root is the exclusion of self-membership (P1).

**Roles (L4).** $\negbb$ is the seed/anti-fixedness; the unit is the Element pole; the zero divisor is the role-limit pole; Lawvere’s theorem is the generator of the no-go; P1 is the taming of the seed.

**Elements (L1 + P4).** The bearers are $\mathrm{bool}/\negbb$, integer matrices, germ units and divisors, the membership relation. They are concrete and finitely actual.

**Well-formedness check.** The rule is invertibility and the seed; the roles are the unit, the divisor, the seed, the taming; the elements are matrices, germs, bool; there are no overlaps. The seed as a system: $\negbb$ is an involution without a fixed point, and *exactly* this generates all four faces; its taming is P1.

**What the analysis yields.** It reduces the far side of the boundary to one *generating scheme*: the anti-fixedness of $\negbb$ is the shadow of self-membership, refracted by different structures (algebra, measure, counting, logic); the near side is the units (the atlas). What is genuine here is this **unification** (boundary $=$ invertibility; one seed; the shadow of P1), by machine and without new axioms; Lawvere, Stone, Cantor, and Russell themselves are classical.

It remains to apply the verdict to the constructions “beyond the boundary” themselves. The next chapter is on the illusory constructions of ZFC: the three-part machine verdict {Element / role-limit / illusory} that ToS delivers on the Hamel basis, the Vitali set, and the Banach–Tarski paradox.

### E/R/R Analysis: The Part as One System (chapter 19.7)

*From the volume — [chapter 19.7, this section](<math/Volume/19 Nonstandard Analysis over Processes/07 Synthesis Map of Mathematics Beyond the Boundary.md#err-analysis-the-part-as-one-system>).*

Let us analyze *the whole part* by E/R/R in the generating order Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** The holding rule of the part is the three-valued verdict {Element / role-limit / illusory}, bound together by the single root: $\mathrm{undecided} S$ generates the zero divisor, the oscillator, and non-invertibility, and its *resolution* is exactly the ultrafilter (a role-limit). The recurring rule of the boundary is the invertibility of the germ ring.

**Roles (L4).** Infinitesimal / finite / infinitely large are the roles of the dynamic boundary; the shadow is a role-limit; divisor / oscillator / unit are three roles of one gap; the verdict-status is the role of every construction “beyond the boundary”; needs-AC, the witness, and removability are role-diagnostics.

**Elements (L1 + P4).** The bearers are processes $ℕ\toℚ$, actual at every finite stage. $\delta=1/(n+1)$ *is* (a process, actualizable); a concrete nonprincipal ultrafilter as an object *is not*—exactly what P4 does not actualize.

**Well-formedness check.** The rule is the verdict and the single root; the roles are the statuses, the forms of the gap, the diagnostics; the elements are processes $ℕ\toℚ$ and the cofinite Fréchet rules (the ultrafilter measure is a role-limit, not an Element); there are no overlaps. The whole part as a system: the constructions “beyond the boundary” (Elements) receive a status (Roles) by the rule-verdict (Rules), and the only role-limit point is the resolution of the undecided distinction.

**What the analysis of the whole part has yielded.** It has separated the real (the Element core, expressible by processes) from removable scaffolding (role-limit, conservativity) and from phantoms (the illusory, honestly named)—and has reduced the role-limit side to *one* root. Nonstandard analysis has turned out to be not a separate universe of “ideal” numbers but process mathematics in role-limit garb.

With this the part on nonstandard analysis is complete. Its thesis in one line: the calculational content of this block is processual, the boundary runs along the maximization of the filter to omniscience, and the ZFC phantoms (in the ontology of ToS, where “illusory” is a technical term—no Element referent, not a denial of existence in ZFC) stand to the side of Element mathematics—they are formal objects of the chosen set theory, but not senior to the process content. Bringing the *whole* process program into a single summary is a separate task.

## Formalization of the Topic

15 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/nonstandard-analysis|formalization database]].

[[math/db/src/foundation/RoleLimitLadder.v.md|RoleLimitLadder.v]] · [[math/db/src/foundation/ZFCAxiomLedger.v.md|ZFCAxiomLedger.v]] · [[math/db/src/nonstandard/BoundaryIsInvertibility.v.md|BoundaryIsInvertibility.v]] · [[math/db/src/nonstandard/DerivativeViaInfinitesimal.v.md|DerivativeViaInfinitesimal.v]] · [[math/db/src/nonstandard/FinitizationBoundaryGeneratingStructure.v.md|FinitizationBoundaryGeneratingStructure.v]] · [[math/db/src/nonstandard/GermInfinitesimal.v.md|GermInfinitesimal.v]] · [[math/db/src/nonstandard/HyperfiniteSum.v.md|HyperfiniteSum.v]] · [[math/db/src/nonstandard/NonstandardOverProcessesSynthesis.v.md|NonstandardOverProcessesSynthesis.v]] · [[math/db/src/nonstandard/RoleLimitIsP1Shadow.v.md|RoleLimitIsP1Shadow.v]] · [[math/db/src/nonstandard/SeedDiagonalBridge.v.md|SeedDiagonalBridge.v]] · [[math/db/src/nonstandard/SeedMeasureBridge.v.md|SeedMeasureBridge.v]] · [[math/db/src/nonstandard/StandardPart.v.md|StandardPart.v]] · [[math/db/src/nonstandard/UltrafilterRoleLimit.v.md|UltrafilterRoleLimit.v]] · [[math/db/src/nonstandard/UndecidedHierarchy.v.md|UndecidedHierarchy.v]] · [[math/db/src/nonstandard/UnitZeroDivisorBoundary.v.md|UnitZeroDivisorBoundary.v]]

<script src="/math/db/assets/math-cards.js?v=4c7eb58b5b" data-mc-boot></script>

---

[^1]: `delta` $=1/(n{+}1)$, `delta_nonzero` ($\delta\not\sim 0$ as a germ), `delta_infinitesimal` (the role of the $\infty$-small: $\forall\varepsilon>0\;\exists N\;\forall n\ge N\;|\delta_n|<\varepsilon$), the definition `g_infinitesimal` (in `GermInfinitesimal`). Machine-checked, 0 axioms.
[^2]: `omega` $=n{+}1$, `omega_infinite` (the role of the $\infty$-large), `omega_delta_one` ($\omega\cdot\delta\sim 1$ as germs). Machine-checked, 0 axioms.
[^3]: `even_ind`, `odd_ind`, `zero_divisors_exist`: $E\not\sim 0$, $O\not\sim 0$, but $E\cdot O\sim 0$. Machine-checked, 0 axioms.
[^4]: `infinitesimal_add` (closure under addition) and `finite_times_infinitesimal` (finite $\times \infty$-small $=\infty$-small), with the definitions `g_finite`/`g_infinitesimal` (in `GermInfinitesimal`). Machine-checked, 0 axioms.
[^5]: `germ_ring_infinitesimal_summary` (in `GermInfinitesimal`): the summary theorem of the Element core. Machine-checked, 19 Qed, 0 axioms.
[^6]: `shadow_unique`: `converges` $x L_1$ and `converges` $x L_2$ imply $L_1=L_2$; convergence is taken two-sidedly ($-\varepsilon<x_n-L<\varepsilon$), purely linearly. Constants converge to themselves and have a shadow (`const_has_shadow`). In `StandardPart`. Machine-checked, 0 axioms.
[^7]: `alt_bounded`, `alt_not_cauchy`, `no_shadow_for_alt`: $\mathrm{alt}$ is bounded ($|\cdot|\le 1$), but neighboring terms differ by $2$, and a supposed shadow $L$ would have to lie near $+1$ and near $-1$ at once—a contradiction. In `StandardPart`. Machine-checked, 0 axioms.
[^8]: `alt_shadow_mod_evens` (shadow $=1$) and `alt_shadow_mod_odds` (shadow $=-1$). In `StandardPart`. Machine-checked, 0 axioms.
[^9]: `alt_decomp`: $\mathrm{alt}_n=E_n-O_n$. In `StandardPart`. Machine-checked, 0 axioms.
[^10]: `dq_sq`: $\mathrm{diffquot} f_{\mathrm{sq}} x n = 2x+\delta_n$, given $\delta_n\neq 0$ (`delta_nonzero`). In `DerivativeViaInfinitesimal`. Machine-checked, 0 axioms.
[^11]: `deriv_sq` (the flagship): `converges`$(\mathrm{diffquot} f_{\mathrm{sq}} x) (2x)$; plus $f'(x)=1$ (`deriv_id`) and $f'(c)=0$ (`deriv_const`). The summary theorem `derivative_summary`. Machine-checked, 15 Qed, 0 axioms.
[^12]: `dq_cube` (the exact identity) and `deriv_cube`: $f'(x^3)=3x^2$ through the shadow, the remainder estimated through $Q_{\mathrm{abs}}$. In `DerivativeViaInfinitesimal`. Machine-checked, 0 axioms.
[^13]: `rsumlin_closed` (the termwise sum in closed form, not a substituted formula) and `sumk_closed_Q` ($2\sum k=n(n-1)$). In `HyperfiniteSum`. Machine-checked, 0 axioms.
[^14]: `rsumquad_closed`, `sumk2_closed_Q`, `integral_xsq_converges` (in `HyperfiniteSum`). Machine-checked, 0 axioms.
[^15]: `germ_ring_not_field` (in `UltrafilterRoleLimit`): $\exists$ a nonzero non-invertible element ($E$); supporting lemmas `even_ind_not_zero`, `even_ind_not_invertible`. Proved for the canonical indicators $E/O$ (that NO choice-free quotient is a field is an honest extrapolation). Machine-checked, 0 axioms.
[^16]: `unit_iff_eventually_nonzero` and `zero_divisor_iff_cofinal_z` (in `UnitZeroDivisorBoundary`); constructively (an explicit $1/x$, positive cofinality, `Qmult_integral`). Machine-checked, 0 axioms.
[^17]: `delta_is_unit`, `even_ind_is_zero_divisor` (in `UnitZeroDivisorBoundary`). Machine-checked, 0 axioms.
[^18]: `bool_pred_decidable` (in `UndecidedHierarchy`): every set given by a predicate $ℕ\to\mathrm{bool}$ is decidable elementwise. Machine-checked, 0 axioms.
[^19]: `undecided_evens`, `singleton_finite`, the summary theorem `undecided_hierarchy` (in `UndecidedHierarchy`). Machine-checked, 0 axioms.
[^20]: `is_uf_measure` (in `SeedMeasureBridge`): $m(ℕ)=1$, $m \neg S=\neg m S$ (prime), monotonicity. Machine-checked, 0 axioms.
[^21]: `undecided_premeasure_undetermined`: `undecided` $S$ implies ${\sim}$`cofinite` $S$ and ${\sim}$`finite` $S$; the anchor `evens_premeasure_undetermined`. Machine-checked, 0 axioms.
[^22]: `uf_measure_prime` / `uf_measure_resolves_undecided`; the summary theorem `seed_measure_bridge`. Machine-checked, 10 Qed, 0 axioms.
[^23]: `germ_ring_not_field` (in `UltrafilterRoleLimit`). Machine-checked, 0 axioms.
[^24]: `ultrafilter_decision_required`: $E$ is invertible mod Evens and zero mod Odds; the summary theorem `ultrafilter_role_limit_summary`. Machine-checked, 0 axioms.
[^25]: Conservativity is a classical meta-theorem (Nelson, 1977), *cited* here, not reproved; the existence of a nontrivial ultrafilter is a fragment of the Axiom of Choice and is not asserted.
[^26]: `delta_is_unit` (in `UnitZeroDivisorBoundary`): $\delta$ is nonzero everywhere, the inverse is $n\mapsto n$. Machine-checked, 0 axioms.
[^27]: `even_ind_is_zero_divisor`. Machine-checked, 0 axioms.
[^28]: `det_pm1_iff_invertible` (in `BoundaryIsInvertibility`): $\det$ is multiplicative, the inverse is $\mathrm{adj}$ for $\det=1$ and $-\mathrm{adj}$ for $\det=-1$. Anchors: the unimodular $\left(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\right)$ is invertible, while $\left(\begin{smallmatrix}2&0\\0&1\end{smallmatrix}\right)$ ($\det 2$) is not, over $ℤ$ (but it is invertible over $ℚ$—invertibility is relative to the arena). Machine-checked, 0 axioms.
[^29]: `two_atlases_one_invertibility` (the summary theorem, 13 Qed): Element $=$ units on both arenas (matrices with $\det\pm1$ $\oplus$ eventually nonzero germs); role-limit $=$ non-units (in the germ arena these are, sharply, zero divisors; in the matrix arena, $\det\neq\pm1$, not zero divisors). Machine-checked, 0 axioms. The link with all five engines of the atlas is a citation.
[^30]: `negb_no_fixpoint`. Machine-checked, 0 axioms.
[^31]: The naive bridge “undecided $=$ non-measurable” is *false*: the evens are undecided by the Fréchet filter but measurable with density $1/2$. The correct bridge: an ultrafilter is a *two-valued* measure, and the undecided is exactly what the two-valued Fréchet premeasure assigns neither $0$ nor $1$ (`undecided_premeasure_undetermined`). Machine-checked, 0 axioms.
[^32]: `seed_diagonal_bridge` (in `SeedDiagonalBridge`, 7 Qed): $\negbb b\neq b$ implies Cantor (`cantor_no_surjection`), primeness (`uf_complement_distinct`), and the divisor (`complement_product_zero`). Machine-checked, 0 axioms.
[^33]: `lawvere` (in `RoleLimitIsP1Shadow`): the diagonal $h=\lambda y. f(g y y)$ is realized by some $x$. Machine-checked, 0 axioms.
[^34]: `cantor_uncountable` and `russell_no_comprehension`; the summary theorem `rolelimit_is_p1_shadow` (6 Qed). Machine-checked, 0 axioms.
[^35]: `only_unit_is_element` and the summary theorem `finitization_boundary_generating_structure` (in `FinitizationBoundaryGeneratingStructure`): the unified picture A1/A2/B1/B2/D. Machine-checked, 0 axioms.
[^36]: The ladder is `RoleLimitLadder` (9 Qed): `lpo_wlpo`, `wlpo_llpo`, `lpo_omega_lpo`. Machine-checked, 0 axioms.
[^37]: `zfc_axiom_ledger` (in `ZFCAxiomLedger`, 10 Qed): the power set and choice are placed as role-limit steps. Machine-checked, 0 axioms.
