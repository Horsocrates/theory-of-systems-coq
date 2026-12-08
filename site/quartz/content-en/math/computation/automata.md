---
title: "Automata and Formal Languages"
description: "Theory of Computation › Automata and Formal Languages: The finite automaton and finite memory; The pumping lemma; The stack and the language aⁿbⁿ; The Chomsky hierarchy."
translationOf: "math/computation/automata.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=ff19423258" data-mc-css>

A topic of the branch [[math/computation/index|Theory of Computation]]: 4 subtopics. The text is assembled from sections of chapter 15.2 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#the-finite-automaton-and-finite-memory" data-router-ignore data-no-popover="true">The finite automaton and finite memory</a><a href="#the-pumping-lemma" data-router-ignore data-no-popover="true">The pumping lemma</a><a href="#the-stack-and-the-language-aⁿbⁿ" data-router-ignore data-no-popover="true">The stack and the language aⁿbⁿ</a><a href="#the-chomsky-hierarchy" data-router-ignore data-no-popover="true">The Chomsky hierarchy</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## The finite automaton and finite memory

### Memory as a Measure of the Distance to the Floor

*From the volume — [chapter 15.2, this section](<math/Volume/15 Computation and the Finitization Boundary/02 Finite Memory and the Chomsky Hierarchy.md#memory-as-a-measure-of-the-distance-to-the-floor>).*

Chapter 15.1 drew the *central cut* of computation: bounded halting is *decidable* (the Element side), unbounded halting is a role-limit. But between the decidable floor and the undecidable top there is no bare wall: the space between them is *graded*, and the parameter of the grading is **memory**.

Our system reads this as follows:

> *how much memory a computation is entitled to occupy is exactly the measure of how far it stands from
> the Element floor.*

Fixed finite memory is the floor itself: everything it recognizes is decidable. Each added memory resource—a stack, a bounded tape, an unbounded tape—is a rung up, toward the role-limit top (halting, 15.3). This chapter lays the floor (the finite automaton), finds its *ceiling* (the pigeonhole wall), takes one step up *concretely* (the language $a^nb^n$ and the grammar that generates it), and then reads the whole Chomsky hierarchy as *one Element / role-limit gradient*, marked out by memory—formalizing the *lowest* rung and reading the whole ladder as a gradient.

### The Finite Automaton: The Element Floor

*From the volume — [chapter 15.2, this section](<math/Volume/15 Computation and the Finitization Boundary/02 Finite Memory and the Chomsky Hierarchy.md#the-finite-automaton-the-element-floor>).*

A finite automaton is a *finite* set of states $Q$, a transition $\delta\colon Q\times\Sigma\to Q$, an acceptance predicate, and a start state. To recognize a word $w$ is to read its symbols one by one, driving the state by $\delta$. What is decisive here is the word *finite*: there are *finitely* many states, and this is a *fixed finite memory*; the run ends in $|w|$ steps; the question “*does the automaton accept $w$?*” is **decidable**—run it and read the acceptance bit.[^1]

This is the *Element* floor of computation: finitely actual, terminating, decidable, 0-axiom. A language is *regular* when some finite automaton recognizes it—that is, when *finite memory suffices*. The floor behaves as a well-behaved Element class: the regular languages are closed under complement, intersection, and union (the last two by the direct product of automata, where the memory is a pair of states). Not a shadow of undecidability: all the difficulty will come exactly when finite memory *ceases* to suffice.

**Formalization of the subtopic:** [[math/db/src/cs/RegularElementFloor.v.md|RegularElementFloor.v]] · [[math/db/src/stdlib/Automata.v.md|Automata.v]]

## The pumping lemma

### The Pumping Lemma: The Wall of Finite Memory

*From the volume — [chapter 15.2, this section](<math/Volume/15 Computation and the Finitization Boundary/02 Finite Memory and the Chomsky Hierarchy.md#the-pumping-lemma-the-wall-of-finite-memory>).*

The floor has a ceiling, and its cause is the pure *pigeonhole principle*. Let the automaton have exactly $k$ states. Run a sufficiently long word: among at least $k{+}1$ visited states two must coincide—some state is *visited twice*. Between the two visits the automaton has gone through a *loop* that returned it to the same state; and the loop can be repeated (“pumped”) any number of times, and each time the automaton will end up in *the same* final state—hence the pumped words are either all accepted or all rejected.[^2]

This reads directly: *finite memory cannot count without bound*—it is forced to loop. The pumping property is the *signature* of bounded memory (the pigeonhole over states), not a trick. And it *marks out the edge of the floor*: every language that requires distinguishing unboundedly many “counts” lies beyond this edge.

**Formalization of the subtopic:** [[math/db/src/cs/PumpingRoleLimit.v.md|PumpingRoleLimit.v]]

## The stack and the language aⁿbⁿ

### The Language $a^nb^n$ beyond the Wall; the First Step Up: The Stack

*From the volume — [chapter 15.2, this section](<math/Volume/15 Computation and the Finitization Boundary/02 Finite Memory and the Chomsky Hierarchy.md#the-language-anbn-beyond-the-wall-the-first-step-up-the-stack>).*

The witness beyond the wall is the language $\{a^nb^n\}$: $n$ letters $a$, then $n$ letters $b$. To accept it, the machine must check that the number of $b$’s equals the number of $a$’s, that is, *count* $n$—and $n$ is unbounded. Finite memory will not suffice. This is proved *unconditionally*, without any “pumping length”: for *any* automaton with *any* finite $Q$, run the prefixes $a^0,a^1,a^2,…$; by the pigeonhole principle two different prefixes $a^i,a^j$ ($i\neq j$) lead to *one and the same* state—and then the automaton *does not distinguish* $a^ib^i\in L$ and $a^jb^i\notin L$:

$$
\begin{gathered}
\exists  i\neq j:\quad \delta^{*}(q_0, a^i)=\delta^{*}(q_0, a^j) \\
  \Longrightarrow\quad
  \text{after appending } b^i \text{ the verdict is the same} — \text{the wrong language is accepted.}
\end{gathered}
$$

Therefore **no** finite automaton recognizes $\{a^nb^n\}$.[^3] Here $\delta^{*}$ is the extended transition (the run over a word).

*Relativity* matters: $\{a^nb^n\}$ is a role-limit *relative to finite memory*, not absolutely. Add *one* resource—a *stack* (last-in, first-out memory)—and counting becomes possible: push a mark on each $a$, pop one on each $b$, accept if the stack has emptied exactly. And indeed, $\{a^nb^n\}$ is *context-free*—it is generated by the grammar

$$
S \;\to\; \varepsilon \;\bigm|\; a S b .
$$

In our system this grammar is written as an inductive predicate and checked in both directions: it generates *exactly* $\{a^nb^n\}$.[^4]

This is how a **proved rung** is made: $\text{regular}\subsetneq\text{context-free}$. The language $\{a^nb^n\}$ lies in the upper class (a context-free grammar generates it) but provably not in the lower one (there is no DFA)—a genuine *strict* inclusion, machine-checked (0 axioms). The characterization of context-free languages by pushdown automata is a standard reading, not formalized separately.

**Formalization of the subtopic:** [[math/db/src/cs/ChomskyHierarchy.v.md|ChomskyHierarchy.v]] · [[math/db/src/cs/PumpingPigeonhole.v.md|PumpingPigeonhole.v]]

## The Chomsky hierarchy

### The Chomsky Ladder as an Element / Role-Limit Gradient

*From the volume — [chapter 15.2, this section](<math/Volume/15 Computation and the Finitization Boundary/02 Finite Memory and the Chomsky Hierarchy.md#the-chomsky-ladder-as-an-element--role-limit-gradient>).*

Putting the rungs together, we obtain a ladder in which each rung *adds memory*:

| **Class** | **Memory** | **Place in the gradient** |
|---|---|---|
| regular | finite control | the Element floor: membership is decidable |
| $\subsetneq$ context-free | ${}+{}$ stack | a *proved* rung (via $a^nb^n$) |
| $\subsetneq$ context-sensitive | ${}+{}$ bounded tape | a tier higher (LBA; not formalized) |
| $\subsetneq$ recursively enumerable | full tape | the top: membership reduces to halting (semi-decidable; 15.3) |

In ordinary textbooks the Chomsky hierarchy is a *taxonomy of grammar formats*. In our system it is **one graded Element / role-limit gradient**, and the parameter of the grading is memory. The bottom is the decidable Element floor; the top is the halting role-limit; each rung adds a memory resource and climbs the gradient. “*How undecidable for a given class of memory*” $={}$“*how far above the floor*.” The hierarchy turns out to be the *fine structure* of the central cut of 15.1: between “boundedly decidable” and “unboundedly a role-limit” there lies a *graded ladder*, not a wall.

**An honest boundary of tier.**  The *lower* tier is machine-checked (0 axioms): the decidability of the floor (`membership_decidable`), its closure, the pigeonhole wall, the DFA nonregularity of $a^nb^n$, and the first strict rung $\text{regular}\subsetneq\text{context-free}$. The rest of the ladder (context-free ${}\subsetneq{}$ context-sensitive ${}\subsetneq{}$ recursively enumerable), the Kleene equivalence (regular expressions${}\leftrightarrow{}$DFA),
and the characterization of context-free languages by pushdown automata are a standard mathematical reading, *not* formalized separately; the undecidability of the top (RE${}={}$halting) is the diagonal of 15.3.

## Formalization of the Topic

5 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/automata|formalization database]].

[[math/db/src/cs/ChomskyHierarchy.v.md|ChomskyHierarchy.v]] · [[math/db/src/cs/PumpingPigeonhole.v.md|PumpingPigeonhole.v]] · [[math/db/src/cs/PumpingRoleLimit.v.md|PumpingRoleLimit.v]] · [[math/db/src/cs/RegularElementFloor.v.md|RegularElementFloor.v]] · [[math/db/src/stdlib/Automata.v.md|Automata.v]]

<script src="/math/db/assets/math-cards.js?v=e361d79dfb" data-mc-boot></script>

---

[^1]: The mechanics of finite automata is in `src/stdlib/Automata.v` (DFA/NFA). The Element floor is `src/cs/RegularElementFloor.v` (9 Qed, **0 axioms**): `run` (the run of the automaton over a word), `accepts` (acceptance), `membership_decidable` (the decidability of membership), `complement_spec`; closure under intersection and union is via the product of automata (`dprod`, `run_prod`, `intersection_spec`, `union_spec`).
[^2]: `src/cs/PumpingRoleLimit.v` (11 Qed, **0 axioms**): a revisited state is a loop (`loop_pump`), pumping preserves the final state (`pump_preserves`); the language $a^nb^n$ is `word_a`, `word_b`, `In_L`; the letter counters `cF`/`cT` and the balance `anbn_balanced` (if $a^j b^i\in L$, then $i=j$).
[^3]: The unconditional absence of a DFA is `src/cs/PumpingPigeonhole.v` (4 Qed, **0 axioms**): the pigeonhole on prefix states (`gpref`, `gpref_collision`) gives `no_dfa_for_anbn_unconditional`.
[^4]: `src/cs/ChomskyHierarchy.v` (8 Qed, **0 axioms**): `CFG_anbn` (the rules $S\to\varepsilon\mid aSb$), `CFG_anbn_iff_In_L` (the grammar generates EXACTLY $a^nb^n$), `regular_recognized` (formally: “some DFA recognizes”), `regular_subsetneq_context_free` (the strict inclusion).
