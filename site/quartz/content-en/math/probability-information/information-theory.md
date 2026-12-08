---
title: "Information Theory"
description: "Probability and Information › Information Theory: Distinction as a bit; Shannon entropy; Mutual information and the Kullback–Leibler divergence; Entropy: the dyadic and the irrational; Kolmogorov complexity; The Shannon–Kolmogorov bridge; The informational uncertainty principle; Information as a quantity of distinctions."
translationOf: "math/probability-information/information-theory.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=ff19423258" data-mc-css>

A topic of the branch [[math/probability-information/index|Probability and Information]]: 8 subtopics. The text is assembled from sections of chapters 2.4, 17.5, 17.6 and 17.7 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#distinction-as-a-bit" data-router-ignore data-no-popover="true">Distinction as a bit</a><a href="#shannon-entropy" data-router-ignore data-no-popover="true">Shannon entropy</a><a href="#mutual-information-and-the-kullbackleibler-divergence" data-router-ignore data-no-popover="true">Mutual information and the Kullback–Leibler divergence</a><a href="#entropy-the-dyadic-and-the-irrational" data-router-ignore data-no-popover="true">Entropy: the dyadic and the irrational</a><a href="#kolmogorov-complexity" data-router-ignore data-no-popover="true">Kolmogorov complexity</a><a href="#the-shannonkolmogorov-bridge" data-router-ignore data-no-popover="true">The Shannon–Kolmogorov bridge</a><a href="#the-informational-uncertainty-principle" data-router-ignore data-no-popover="true">The informational uncertainty principle</a><a href="#information-as-a-quantity-of-distinctions" data-router-ignore data-no-popover="true">Information as a quantity of distinctions</a><a href="#err-analysis" data-router-ignore data-no-popover="true">E/R/R Analysis</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## Distinction as a bit

### Distinction as a Bit

*From the volume — [chapter 2.4, this section](<math/Volume/02 Natural Numbers/04 Binary Path Number as Count of Binary Choices.md#distinction-as-a-bit>).*

#### One Binary Choice

The act of distinction is binary (§ 4.2): it is a choice between two—$A$ or $\neg A$, and nothing third. Let us now name what *one* such choice, taken by itself, is.

One act of distinction is an answer to one question of the form “$A$ or $\neg A$?”—a question that has exactly two possible answers. To perform a distinction is to *resolve* this question: to posit one of the two. Before the act the question is open—both possibilities are there; after the act it is closed—one possibility has become posited. One act of distinction removes *one* two-valued uncertainty.

Here it is worth separating three things that are easily merged, and whose merging would make what follows imprecise. The first is the *frame* of distinction: the very presence of two sides, $A$ and $\neg A$, given by the structure of the act. The second is the *outcome* of distinction: which of the two sides is posited in a given act. The third is the *bit*: one fixed outcome of the two possible ones. The frame $A/\neg A$ sets the *possibility* of a binary outcome; the outcome *resolves* this possibility; the bit corresponds to exactly one resolved binary outcome. When it is said below that “an act of distinction is a bit,” this bundle is meant: the act, taken with its binary frame and its resolved outcome, is one bit.

#### The Bit

The removal of one two-valued uncertainty—the answer to one “yes or no” question—has an exact name in modern science. It is called a *bit*.

The bit is the unit of information introduced in information theory in the mid-twentieth century. In the strict information-theoretic sense, one bit of information corresponds to a binary choice *with equiprobable outcomes*: the amount of information in the answer to a “yes or no” question both of whose answers have probability one half. This is the bit in Shannon’s sense, and it presupposes a probability measure.

The bit at which ToS arrives must be introduced more precisely—and distinguished from Shannon’s. The act of distinction in ToS is not accompanied by a probability distribution: it is a structural choice between two sides, and on this path ToS asserts nothing about the probabilities of the sides. Therefore ToS primarily introduces a *structural* bit: one binary position, one act of choice between two sides, irrespective of probabilities. The structural bit and the Shannon bit coincide *under a condition*: when a probability measure with equiprobable outcomes is added to the binary position, one structural bit carries exactly one Shannon bit of information. Without this condition they differ—if one outcome is almost known in advance, the Shannon measure is less than one bit, whereas the structural bit remains one: one binary position is there regardless of probabilities.

Let us now set the *structural* bit specifically alongside the act of distinction. The act of distinction, as § 4.2 showed, is one binary choice: $A$ or $\neg A$. The structural bit is one binary position: yes or no. This is *one and the same*: the frame “$A$ or $\neg A$?” and the frame “yes or no?” are one binary frame, and one resolved outcome in it is one structural bit. One act of distinction is one structural bit.

#### Independent Convergence, Not Borrowing

To say “an act of distinction is a bit” is easily read as borrowing: as if ToS took a ready concept from information theory and applied it to distinction. This reading is wrong, and it is important to correct it.

ToS does not borrow the bit. The bit is *derived* here anew, by a path of its own—from the laws $L2$ and $L3$ (§ 4.2). ToS did not presuppose a binary unit and did not look for one; it traced the arrangement of the act of distinction and discovered that the act is binary—and a binary choice is exactly what another tradition has named a bit. The coincidence was discovered, not laid down as a foundation.

And it is worth seeing in what way this coincidence goes deeper than mere consonance—but seeing it precisely, without injustice to information theory. Information theory *adopts* the binary choice as the natural minimal unit of a distinguishable message and builds the measure of information through the logarithm to base two. This is not an arbitrary postulate: the choice of a binary unit in information theory is well motivated—it corresponds to the minimal nontrivial distinction. But information theory comes to binarity *from the side of the task of measuring messages*; the question “why does the minimal act of distinction have two sides at all” is not one it poses—it lies outside its subject matter. ToS poses precisely this question and answers it: by $L2$ and $L3$ the act of distinction *cannot* be other than binary—a ternary “unit of distinction” would violate $L3$, and a one-part one would not be a distinction at all. Information theory comes to the binary choice from the task of measuring messages; ToS, from the structure of the act of distinction. This is the convergence of independent paths: two roads, different in their initial question, lead to one binary unit.

*One act of distinction is one structural bit—one binary position, one removal of a two-valued uncertainty. ToS does not borrow the bit from information theory: the bit is derived anew, from the laws $L2$ and $L3$. Information theory comes to the binary unit from the task of measuring messages; ToS, from the structure of the act of distinction. The coincidence of the two paths was discovered, not posited.*

#### The Boundary of the Convergence

For the comparison to remain precise, its boundary is worth drawing.

What coincides is the *unit*: both information theory and ToS arrive at the binary choice as an indivisible unit—the bit. There the convergence ends. ToS takes over from information theory neither its further constructions nor its subject matter. Information theory measures *the transmission of messages over communication channels*; it speaks of coding, of channel capacity, of noise—none of this does ToS borrow from the coincidence, and none of it is introduced into Part II. The resemblance concerns one point—that the unit is a binary choice; everything that information theory builds *on top of* this unit is its own edifice, which has no bearing on the derivation of the natural number series.

ToS takes exactly one thing from the coincidence: the confirmation that the binary choice is a natural unit at which ToS is not alone in arriving. From here ToS will go its own way—counting binary choices and obtaining the natural number series from their count.

#### A Bridge to Physics

The binarity of the act of distinction is the ground of more than the present chapter. It is developed further in physics, and this is worth indicating briefly—without unfolding it.

If every distinction is one bit, then the collection of performed distinctions is measurable in bits—a definite count of binary choices corresponds to it. In physics this line will be unfolded: the count of distinctions, expressed in bits, is linked there with the number of possible microstates of a system and with the entropic measure—with what physics calls the measure of disorder. The current repository already contains formal *preparatory work* for this bridge: the file `Binarity.v` contains the functions `two_pow` and `microstates` and lemmas stating that adding one more distinction *doubles* the number of possible states (the number of states grows as $2^K$). These are combinatorial lemmas about powers of two plus comments outlining the connection with entropy; a full physical derivation of the entropy laws is not yet contained in them and belongs to physics.

Part II does not go into this further: entropy, physical systems, and the laws of their change are the subject of physics, and here it is enough to indicate that the bridge is outlined and that its formal preparatory work exists in the repository. For the natural number series only what has already been established is essential: the act of distinction is binary, and one act is a structural bit.

One binary choice has been named—it is a bit. The main thing remains: to count binary choices and to see that their count is the natural number. This is the subject of the next section.

### The Kinship of Number and Information

*From the volume — [chapter 2.4, this section](<math/Volume/02 Natural Numbers/04 Binary Path Number as Count of Binary Choices.md#the-kinship-of-number-and-information>).*

Beyond the natural number series, the binary path has given one more thing—and it deserves to be named separately.

The path has shown that the natural number and the concept of information are *akin* by their very origin. Both grow from one root—the binarity of the act of distinction. The bit, the unit of information, is one binary choice; a natural number is the count of such choices. Information and counting are two sides of one thing, not two unrelated domains linked only by chance through the binary record: where a distinction is performed, there are both a bit and a unit of counting, for distinction by its arrangement is both.

ToS neither postulates this kinship nor borrows it from information theory. It is *derived*: from the laws $L2$ and $L3$, which gave the binarity of the act. And it is groundwork for what lies ahead: on it, as § 4.3.5 indicated, a bridge is built from the counting of distinctions to the physical measure of disorder. For Part II something more modest is essential: the natural number series obtained by the third path carries within it a kinship with information, as a trace of what the path started from.

**Formalization of the subtopic:** [[math/db/src/foundation/Binarity.v.md|Binarity.v]] · [[math/db/src/foundation/BitStringCount.v.md|BitStringCount.v]] · [[math/db/src/foundation/LandauerFromP4.v.md|LandauerFromP4.v]] · [[math/db/src/foundation/RecordingFromP4.v.md|RecordingFromP4.v]] · [[math/db/src/foundation/RecordingVsDeterminacy.v.md|RecordingVsDeterminacy.v]] · [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]]

## Shannon entropy

### Entropy as the Number of Distinctions

*From the volume — [chapter 17.5, this section](<math/Volume/17 Discrete Mathematics Probability Information/05 Shannon Entropy.md#entropy-as-the-number-of-distinctions>).*

At the base is an identity of counting. To distinguish one of $2^n$ equiprobable outcomes means to ask $n$ binary questions; the number of configurations is $2^n$, and the entropy is exactly $n$ bits, that is, $n$ acts of distinction[^1]. This gives entropy a direct ToS meaning: it is about the *number of distinctions* needed to specify an outcome, not about “disorder.”

Hence at once two structural properties. The number of configurations is *multiplicative* over independent systems ($2^{n+m}=2^n\cdot 2^m$), and entropy is *additive* ($n+m$ bits for a pair of independent systems)[^2]. The information content of a single outcome (for $p>0$) is $-\log p$, and a certain outcome ($p=1$) carries zero information[^3]—one who already knows distinguishes nothing.

### Entropy Is the Unique Measure

*From the volume — [chapter 17.5, this section](<math/Volume/17 Discrete Mathematics Probability Information/05 Shannon Entropy.md#entropy-is-the-unique-measure>).*

Why exactly $-\sum p_i\log p_i$ and not some other formula? On the multiplicative lattice this measure is *unique* among those satisfying additivity and normalization. This Element core of uniqueness is machine-closed; the full Shannon–Khinchin axiomatics (with regularity conditions) is broader—see the end of the section.

Take a measure $f$ on “$n$ equiprobable outcomes,” additive under independent union ($f(m n)=f(m)+f(n)$) and normalized by a fair coin ($f(2)=1$). Then it is *forced* to coincide with $\log_2$ on the whole multiplicative lattice: $f(2^k)=k$, and in general $f(b^k)=k f(b)$—this is proved, and any two such measures coincide on the dyadic lattice[^4].

*Additivity is the same as in the counting of distinctions (Section 5.2): the information of independent systems adds up. It is what forces the logarithm—the unique function that translates the multiplication of configurations into the addition of distinctions.*

Full uniqueness—on *all* $n$, not only on the lattice—requires monotonicity, and here the finitization boundary enters (the next section): monotonicity *squeezes* the non-dyadic values into a narrowing interval, pinning them to an irrational limit. The full theorem in real analysis (via continuity) remains a horizon; the Element core of uniqueness is closed.

**Formalization of the subtopic:** [[math/db/src/foundation/EntropyCountDefinitional.v.md|EntropyCountDefinitional.v]] · [[math/db/src/information/ShannonUniqueness.v.md|ShannonUniqueness.v]]

## Mutual information and the Kullback–Leibler divergence

### Measures of Connection: Mutual Information, KL, Cross-Entropy

*From the volume — [chapter 17.5, this section](<math/Volume/17 Discrete Mathematics Probability Information/05 Shannon Entropy.md#measures-of-connection-mutual-information-kl-cross-entropy>).*

Over entropy a family of measures of connection is built, and all of them are structural identities over ℚ (with an abstract $\log$ as a parameter: for these identities a logarithmic symbol and the algebra of *differences* of entropies suffice): mutual information $I(X;Y)=H(X)+H(Y)-H(X,Y)$ is symmetric; the Kullback–Leibler divergence vanishes on coinciding distributions; the cross-entropy of a distribution with itself coincides with its entropy; the chain rule works[^5]. These identities are the rules by which distinctions are *connected* between systems: how many distinctions are shared, how many are redundant. What is machine-closed is precisely the *identities*; the inequalities (Gibbs’ nonnegativity $D_{KL}\ge 0$, the concavity of entropy) and the limit properties would require additional properties of the logarithm (monotonicity, concavity) and lie beyond this Element layer.

**Formalization of the subtopic:** [[math/db/src/stdlib/InformationTheory.v.md|InformationTheory.v]]

## Entropy: the dyadic and the irrational

### The Dyadic Is an Element, the Irrational a Role-Limit; Landauer

*From the volume — [chapter 17.5, this section](<math/Volume/17 Discrete Mathematics Probability Information/05 Shannon Entropy.md#the-dyadic-is-an-element-the-irrational-a-role-limit-landauer>).*

Where does entropy cross the finitization boundary? Along the decidability of the logarithm. The dyadic case is exact: $\log_2 2^k = k$—a finite bit length, Element. The trit case is not: $\log_2 3$ is irrational, it has no finite bit representation, it is a role-limit[^6]. The same squeeze as in the uniqueness theorem: monotonicity pins $\log_2 3$ by a narrowing ℚ-process—measure-as-process, not a completed number.

And entropy is linked with physics: Landauer’s principle—the erasure of one bit has an energy cost, in physical units $kT\ln 2$[^7]. Information is not an abstraction: an act of distinction has an energy cost, and this links the part with physics.

**Formalization of the subtopic:** [[math/db/src/information/LandauerConnection.v.md|LandauerConnection.v]] · [[math/db/src/stdlib/DyadicBits.v.md|DyadicBits.v]] · [[math/db/src/stdlib/ShannonSynthesis.v.md|ShannonSynthesis.v]]

## Kolmogorov complexity

### Two Measures of Information

*From the volume — [chapter 17.6, this section](<math/Volume/17 Discrete Mathematics Probability Information/06 Kolmogorov Complexity and Algorithmic Information.md#two-measures-of-information>).*

Kolmogorov complexity $K(x)$ is the length of the shortest program (on a fixed model of computation) that outputs the string $x$. This is a *role-limit*: a minimum over all programs. Incompressible strings exist—by pure counting: there are only $2^n-1$ binary programs of length $<n$, while there are exactly $2^n$ strings of length $n$, so at least one string of length $n$ has no description shorter than $n$[^8] (the same pigeonhole as in the first chapter of the part).

The difference from Shannon is fundamental. Shannon ascribes information to a *distribution* (one must know the probabilities); Kolmogorov, to the *string itself* (no probabilities are needed). Randomness in Kolmogorov’s sense is incompressibility: a string is random if its shortest description is the string itself.

### Compression Realizes $K$ from Above

*From the volume — [chapter 17.6, this section](<math/Volume/17 Discrete Mathematics Probability Information/06 Kolmogorov Complexity and Algorithmic Information.md#compression-realizes-k-from-above>).*

Although $K$ is uncomputable, it can be *approximated from above*: every concrete compressor gives a length no smaller than $K$. And here the Element side is at work: prefix codes are *verified*—a binary tree gives a prefix-free code, the Kraft sum $\sum 2^{-l_i}=1$, and on the concrete dyadic distribution $\{\tfrac12,\tfrac14,\tfrac18,\tfrac18\}$ the optimal tree attains an average length of $\tfrac74$ bits—exactly the entropy of this distribution[^9]. Compression also receives a *physical reading*: the observer is modeled as a compressor, and compression itself fits into the same type of process (modes, spectrum, energy) as physical processes do[^10].

*Concrete compression is an Element: a finite code, a computable upper bound on $K$. It is a terminating process of description.*

### $K$ Is Uncomputable—the Fourth Face of One Boundary

*From the volume — [chapter 17.6, this section](<math/Volume/17 Discrete Mathematics Probability Information/06 Kolmogorov Complexity and Algorithmic Information.md#k-is-uncomputablethe-fourth-face-of-one-boundary>).*

$K$ itself, unlike its approximations, is *uncomputable*: in a fixed model there is no total algorithm that outputs $K(x)$ for all $x$. And this uncomputability is *the same diagonal* as halting, Cantor’s Boolean diagonal ($A\to\mathsf{bool}$; uncountability, Part IV), and [[Russells Paradox|Russell’s paradox]], not a separate fact: the assumption of a $K$-decider is defeated by the same diagonal engine[^11].

*$K(x)$ is the fourth face of ONE boundary: discriminant / halting / Cantor / $K(x)$. One diagonal engine, four faces.*

This is the bridge from the applied part to the finitization boundary of the whole project[^12]. The uncomputability of $K$ is a P4 status, neither a defect nor an exclusion: $K$ is a role-limit, a minimum over a never-completable family of programs, reachable only as a process of approximation from above.

**Formalization of the subtopic:** [[math/db/src/foundation/ObserverCompressor.v.md|ObserverCompressor.v]] · [[math/db/src/stdlib/compression/VerifiedHuffman.v.md|VerifiedHuffman.v]]

## The Shannon–Kolmogorov bridge

### The Shannon $\leftrightarrow$ Kolmogorov Bridge

*From the volume — [chapter 17.6, this section](<math/Volume/17 Discrete Mathematics Probability Information/06 Kolmogorov Complexity and Algorithmic Information.md#the-shannon-leftrightarrow-kolmogorov-bridge>).*

The two measures are linked: for a computable distribution the expected Kolmogorov complexity coincides with the Shannon entropy up to a constant (the classical coding theorem; here it is background, not derived): statistical and algorithmic information converge. But the finitization boundary runs *between* them, along decidability.

*Shannon on a finite distribution and concrete compression are Element (decidable, computable). The exact $K$ is a role-limit (uncomputable). Two measures of information, two sides of one boundary.*

The Shannon measure on a finite space is a computable process over ℚ (in dyadic cases, an exact finite number of bits; in general, a number-process, like $\log_2 3$ in Chapter 5); compression gives a computable upper bound on $K$ (Element); but the *exact* $K$ escapes beyond the boundary (role-limit). The measure of information, like everything in this part, is cut by finitization: its finitely computable side is reachable; its exactly minimal side is a process, not a completed object.

## The informational uncertainty principle

*From the volume — [chapter 17.7, this section](<math/Volume/17 Discrete Mathematics Probability Information/07 Uncertainty Principle in Information.md#the-informational-uncertainty-principle>).*

In refining position, we pay with resolution: the more bits of position we demand, the smaller the residual uncertainty of the block, but the *price* of each next bit decreases—and in the basic finite ladder the first (coarse) bit is *the most expensive*[^13]. This is the informational form of the uncertainty relation: a *price curve* of resolution, finite and computable over ℚ, not an exclusion.

*The same structure as in Fourier uncertainty (Part VII) and in quantum uncertainty: two conjugate quantities cannot be brought to zero simultaneously. Here it is resolution against price, and everything is on the Element side.*

In this finite rational model the informational uncertainty principle is a classical 0-axiom statement: a computable ladder of prices of resolution—neither a quantum postulate nor a generally accepted theorem under this name. It *anticipates* the quantum one without needing it, and shows that conjugacy is a structural phenomenon rather than a specifically quantum one.

## Information as a quantity of distinctions

### The Synthesis of the Part: Information as the Number of Distinctions

*From the volume — [chapter 17.7, this section](<math/Volume/17 Discrete Mathematics Probability Information/07 Uncertainty Principle in Information.md#the-synthesis-of-the-part-information-as-the-number-of-distinctions>).*

The part gathers into one statement. *Information is the number of acts of distinction*, and each chapter measured it from its own side: combinatorics *counted* distinctions (Chapter 1), graphs gave them *structure* (Chapter 2), probability *distributed* them (Chapter 3), the Markov process *mixed* them (Chapter 4), Shannon entropy *measured* them and turned out to be the unique measure on the dyadic core (Chapter 5), Kolmogorov complexity *individualized* them (Chapter 6), and uncertainty named their *price* (Chapter 7).

*And everywhere one and the same cut—the finitization boundary: the finite / decidable / 0-axiom (Element) against the limit / uncomputable / continuum / quantum (role-limit). A distinction is finite and exact while it terminates; beyond the limit there is a process.*

Discrete mathematics, probability, and information form one of the best-supported and most thoroughly 0-axiom parts of the volume precisely because their bearers are finite by construction. And their only boundary is the same one the whole project carries: the passage to the completed infinite (limit laws, the uncomputable $K$, continuum measure, the quantum) is the role-limit side. Measurement—the execution of L3—is the very point where a distinction becomes determinate.

## E/R/R Analysis

The E/R/R analysis of chapters 17.5, 17.6 and 17.7: this is their home topic — its subtopics take up most of the chapter.

### E/R/R Analysis: Entropy as a System (chapter 17.5)

*From the volume — [chapter 17.5, this section](<math/Volume/17 Discrete Mathematics Probability Information/05 Shannon Entropy.md#err-analysis-entropy-as-a-system>).*

Let us analyze by E/R/R in the generating order Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** The holding rules are the axioms of the measure of information: additivity under independent union, normalization, nonnegativity; from them the uniqueness theorem forces the form $-\sum p\log p$. Information is a quantity *structured by a logarithmic Rule*: a rule that translates the multiplication of configurations into the addition of measures.

**Roles (L4).** Entropy is the role-measure of uncertainty; mutual information, KL, and cross-entropy are roles of connections between systems; the dyadic value is an Element role (exact bits), the irrational one a role-limit role (a process).

**Elements (L1 + P4).** The bearers are finite distributions over ℚ, concrete numbers of configurations $2^n$, dyadic lengths. Under P4 it is they that are actual; the true $\log_2$ of the non-dyadic (the trit) and the full real-valued measure are role-limits, not completed objects.

**Well-formedness check.** The axioms of the measure and the uniqueness theorem are Rules; entropy and the measures of connection are Roles; finite distributions and dyadic lengths are Elements; there are no overlaps. There is no self-application: the axioms of the measure stand above the distributions.

**What the analysis yields.** It unfolds the flagship: entropy is the number of acts of distinction, and it is unique precisely because the logarithm is the unique function that translates the multiplicativity of configurations into the additivity of the measure. And it names the boundary: the dyadic is exact (Element), the irrational is a role-limit; the same finitization boundary, now in the very measure of information.

The Shannon measure is statistical: it is about a *distribution*. In the next chapter a second measure of information appears—the algorithmic, Kolmogorov measure: about a *concrete string*—and we will build a bridge between the two measures on the two sides of the boundary.

### E/R/R Analysis: Algorithmic Information as a System (chapter 17.6)

*From the volume — [chapter 17.6, this section](<math/Volume/17 Discrete Mathematics Probability Information/06 Kolmogorov Complexity and Algorithmic Information.md#err-analysis-algorithmic-information-as-a-system>).*

Let us analyze by E/R/R in the generating order Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** The holding rule is the *minimization of description*: $K(x)$ is the shortest program that outputs $x$. Adjoining it is the diagonal rule that defeats every presumed $K$-decider (the same as for halting).

**Roles (L4).** $K(x)$ is a role-limit (a minimum over a family of programs); compression is the role of approximation from above; incompressibility is the role of randomness. Shannon and Kolmogorov are two measures (roles) of one information (statistical / algorithmic).

**Elements (L1 + P4).** The bearers are concrete strings and concrete program-codes (Huffman); finite compressions. Under P4 it is they that are actual, together with any *computable upper bound* on $K$; a total $K$-oracle is a role-limit (the diagonal), not a completed object.

**Well-formedness check.** Minimization and the diagonal are Rules; $K$, compression, and the two measures are Roles; strings and codes are Elements; there are no overlaps. In a correct setting the rule of minimization is not a program of its own language; the collapse arises precisely in the attempt to *reify* it as a total decider within the same computational arena—that very diagonal collapse (a P1 shadow).

**What the analysis yields.** It shows that algorithmic information repeats the structure of the whole part: the finitely computable side (compression, upper bounds) is Element, the exactly minimal side ($K$) is a role-limit; and that this boundary is *the same* one that the whole project carries—$K(x)$ as the fourth face of the diagonal boundary.

The two measures of information are brought onto each other; the last step of the part remains—the limit of information itself. In the next chapter: the uncertainty principle in information and the bridge to von Neumann and quantum information (physics).

### E/R/R Analysis: Information as a System (chapter 17.7)

*From the volume — [chapter 17.7, this section](<math/Volume/17 Discrete Mathematics Probability Information/07 Uncertainty Principle in Information.md#err-analysis-information-as-a-system>).*

Let us analyze information as the system of the part—in the generating order Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** The holding rule is the *measure of distinctions*: additive, nonnegative, normalized (Shannon, unique on the dyadic core); adjoining it are the rule of conjugacy (two conjugate quantities cannot be zeroed at once) and the rule of price (Landauer: distinction/erasure has a physical cost).

**Roles (L4).** Entropy, mutual information, and complexity are role-measures; resolution and uncertainty are conjugate roles; measurement is the role of executing L3 (turning the indeterminate into the determinate). Shannon and von Neumann are the classical and quantum roles of one measure (the quantum one in a bridging reading not yet formalized here).

**Elements (L1 + P4).** The bearers are finite distributions, bits, ℚ-prices of resolution. Under P4 it is they that are actual; the von Neumann entropy on a continuum state space and the quantum measures are role-limit / Tier-1, a bridge to physics, not completed objects of this part.

**Well-formedness check.** Measure, conjugacy, and price are Rules; entropy/complexity/resolution/measurement are Roles; finite distributions and bits are Elements; there are no overlaps. There is no diagonal self-application here: the rule of the measure is not an object of the same distributional space.

**What the analysis yields.** It closes the flagship of the part: information is the number of acts of distinction, measurable by a unique measure, having a price (uncertainty, Landauer) and two faces (Shannon’s statistical one and Kolmogorov’s algorithmic one), and cut everywhere by one finitization boundary. Measurement as the execution of L3 is the bridge to the quantum and to physics.

The applied triad of the volume is complete. Information, as the number and as the measure of distinctions, is ready to become the language of physics—the path there leads through von Neumann and the quantum, and within the present volume the path leads to the final synthesis, where both sides of the finitization boundary will meet.

## Formalization of the Topic

14 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/information-theory|formalization database]].

[[math/db/src/foundation/Binarity.v.md|Binarity.v]] · [[math/db/src/foundation/BitStringCount.v.md|BitStringCount.v]] · [[math/db/src/foundation/EntropyCountDefinitional.v.md|EntropyCountDefinitional.v]] · [[math/db/src/foundation/LandauerFromP4.v.md|LandauerFromP4.v]] · [[math/db/src/foundation/ObserverCompressor.v.md|ObserverCompressor.v]] · [[math/db/src/foundation/RecordingFromP4.v.md|RecordingFromP4.v]] · [[math/db/src/foundation/RecordingVsDeterminacy.v.md|RecordingVsDeterminacy.v]] · [[math/db/src/information/LandauerConnection.v.md|LandauerConnection.v]] · [[math/db/src/information/ShannonUniqueness.v.md|ShannonUniqueness.v]] · [[math/db/src/stdlib/compression/VerifiedHuffman.v.md|VerifiedHuffman.v]] · [[math/db/src/stdlib/DyadicBits.v.md|DyadicBits.v]] · [[math/db/src/stdlib/InformationTheory.v.md|InformationTheory.v]] · [[math/db/src/stdlib/ShannonSynthesis.v.md|ShannonSynthesis.v]] · [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]]

<script src="/math/db/assets/math-cards.js?v=e361d79dfb" data-mc-boot></script>

---

[^1]: `entropy_count_is_definitional` (in `EntropyCountDefinitional`): `config_count` $n = 2^n$, `entropy_bits` $n = n$, and $2^{ \mathtt{entropy\_bits} n}=\mathtt{config\_count} n$—entropy is the $\log_2$ of the number of configurations *by the definition of counting*. Machine-checked, 0 axioms.
[^2]: `W_multiplicative` and `entropy_additive`: the number of configurations is multiplicative, entropy is additive under independent union. Machine-checked, 0 axioms.
[^3]: `info_content` $p=-\log p$ (defined for $p>0$); `info_content_certain`: $-\log 1 = 0$. Zero probability is a boundary, excluded case (the content is unbounded), not a finite Element content. Machine-checked, 0 axioms.
[^4]: `f_two_pow` ($f(2^k)=k$), `f_pow_self` ($f(b^k)=k f(b)$), `uniqueness_dyadic` (any two additive normalized measures coincide on $2^k$), the summary theorem `shannon_measure_M1` (in `ShannonUniqueness`). Machine-checked, 0 axioms.
[^5]: `mutual_info` ($=H_x+H_y-H_{xy}$, `mutual_info_symmetric`), `kl_divergence` (`kl_divergence_self_zero`—precisely the *self*-zero $D_{KL}(p\|p)=0$), `cross_entropy` (`cross_entropy_self_eq_entropy`), `chain_rule_entropy`, `mutual_info_via_cond` (in `InformationTheory`). Machine-checked, 0 axioms.
[^6]: `ShannonSynthesis`: the dyadic ($2^k$) is an Element (an exact length of $k$ bits), the trit case ($\log_2 3$) is a role-limit (irrational); it relies on `DyadicBits` (`log2_3_irrational`). As for the peak of binary entropy at $\tfrac12$: what is machine-closed is the *rational Padé-surrogate* measure $S_2$ (`S2_peaks_34`, `S2_peaks_13`: at the points $\tfrac34$ and $\tfrac13$ it is strictly lower than $S_2(\tfrac12)=\tfrac23$)—a check at sample points for $S_2$, not a universal maximum and not the continuous Shannon entropy (its concavity is a horizon). Machine-checked, 0 axioms.
[^7]: `LandauerConnection`: what is machine-closed is the *proportionality structure* of the erasure cost—$\mathtt{landauer\_cost} T b=T\cdot b$ (the cost is $\propto T$, $\propto$ the number of bits, zero at $T=0$; `landauer_connection_synthesis`); the factor $k\ln 2$ is absorbed into natural units. This is a structural/symbolic law linking information and energy, not a full thermodynamic model—a bridge to physics. Machine-checked, 0 axioms.
[^8]: `incompressible_exists` (in `cs/KolmogorovRoleLimit`): for any budget $n$ there are finitely many short programs, so some object is not describable within $n$—pigeonhole, 0 axioms.
[^9]: `VerifiedHuffman` (`huffman_synthesis`): a prefix-free tree, the Kraft equality $\sum 2^{-l_i}=1$, the concrete `tree_4_optimal` with average length $\tfrac74$ for the dyadic $\{\tfrac12,\tfrac14,\tfrac18,\tfrac18\}$ (coinciding with its entropy). This is a *prefix-free structure and a concrete example*, not a general theorem of Huffman optimality among all prefix codes. Informativeness as a measure of the reduction in search cost is `complexity/Informativeness`. Machine-checked, 0 axioms.
[^10]: `ObserverCompressor` (`observer_compressor_synthesis`: measurement/collapse as maximal compression) and `crown/CompressionIsPhysics` (`compression_is_physics_synthesis`: compression as a process of the same type—$N$ modes, spectrum, energy—as sound/light/QM). A structural reading and a bridge to Landauer (Chapter 5) and to physics, not a full thermodynamic model of compression. Machine-checked, 0 axioms.
[^11]: `kolmogorov_role_limit_drawn` and `complexity_decidable_no_diagonal` (in `cs/KolmogorovRoleLimit`): the complexity criterion is drawn *as a role-limit*—given the self-negating Berry/Chaitin diagonal, there is no total terminating decider (an instance of `diagonal_defeats_decider`); a role-limit, not an exclusion, and with no claim to the invariance of $K$ across machines. Machine-checked, 0 axioms.
[^12]: `one_boundary_four_faces` (in `cs/KolmogorovRoleLimit`) extends `one_boundary_three_faces`: $K$ is added to the discriminant, halting, and Cantor. Machine-checked, 0 axioms.
[^13]: `cost_per_bit_16`, `first_bit_most_expensive`, `cost_monotone_*`, `full_resolution_highest_total` (in `heisenberg/InformationUncertainty`): on the concrete chain $K{=}16$ the price of a bit along the ladder of blocks $8\to4\to2$ strictly decreases ($\tfrac12\to\tfrac14\to\tfrac16$), the coarsest bit is the most expensive of all, and all prices are positive. This is a *concrete computable ladder over ℚ*, not a general monotonicity theorem. Machine-checked, 0 axioms.
