---
title: "Computational Complexity"
description: "Theory of Computation › Computational Complexity: Complexity as the price of finitization; P and NP."
translationOf: "math/computation/complexity.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=ff19423258" data-mc-css>

A topic of the branch [[math/computation/index|Theory of Computation]]: 1 subtopic. The text is assembled from sections of chapter 15.6 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#complexity-as-the-price-of-finitization-p-and-np" data-router-ignore data-no-popover="true">Complexity as the price of finitization; P and NP</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## Complexity as the price of finitization; P and NP

### The Third Axis: Price

*From the volume — [chapter 15.6, this section](<math/Volume/15 Computation and the Finitization Boundary/06 Complexity as the Price of Finitization.md#the-third-axis-price>).*

Until now the finitization boundary has had two axes. *Is it possible?*—the diagonal (15.3) rules out a total decider. *How to finitize?*—the discriminant (15.4) and fuel (15.5) give a finite procedure where there is one. The third remains:

> **once a computation is finite, what is its *price*?**

*Complexity* in our system is the *price of finitization*: a structural quantity of a finite process (the number of L5 steps, the size of the search). And this quantity is defined *precisely because* the process has been finitized: an unbounded process has no finite price—price is a property of a P4-finite run. In this chapter complexity is considered on the positive, *finitized* side: when a computation or a verification is already given as a finite process, we ask about the price—“how much does it cost,” not “is it possible.” At the same time, *complexity adds no new ontological boundary*: it measures distance *within* the Element side—two processes can be equally finite yet cost radically different amounts. Therefore it is a *metric* of the positive side of the boundary, not a third master structure alongside the diagonal and the discriminant.

The chapter is short on purpose: complexity theory is a large standard discipline (with its own intractability and lower bounds), and we do *not* retell it. Our contribution here is a *frame* (price as a quantity of the finitized side), and its main question we honestly *pose* rather than solve.

### P vs NP: A Posing, Not a Solution

*From the volume — [chapter 15.6, this section](<math/Volume/15 Computation and the Finitization Boundary/06 Complexity as the Price of Finitization.md#p-vs-np-a-posing-not-a-solution>).*

Hence the main open question: does *cheap verification* always imply *cheap search*—that is, $\mathrm{P}=\mathrm{NP}$? In our terms: can a search (a potentially high price) always be folded into a direct Element decider (a low price)?

We hold to this strictly and honestly. In our system this question is *named*—as a *predicate*-definition “NP collapses into P”—but it is **not solved** and is not declared solved.[^1] The chapter gives a *lens*—verification is an Element, search is a price, $\mathrm{P}=\mathrm{NP}$ asks whether the price of search reduces to the price of verification—but not a proof and not a survey of complexity theory. We *pose* the question in the Element / price frame, and there we honestly stop.

**Formalization of the subtopic:** [[math/db/src/cs/PvsNP_Framing.v.md|PvsNP_Framing.v]]

## Formalization of the Topic

1 file: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/complexity|formalization database]].

[[math/db/src/cs/PvsNP_Framing.v.md|PvsNP_Framing.v]]

<script src="/math/db/assets/math-cards.js?v=e361d79dfb" data-mc-boot></script>

---

[^1]: `P_collapses_NP` ($\mathrm{in\_NP}\to\mathrm{in\_P}$) in `PvsNP_Framing.v` is a *definition* (a named open question), not a theorem: neither $\mathrm{P}=\mathrm{NP}$ nor $\mathrm{P}\neq\mathrm{NP}$ is proved or claimed.
