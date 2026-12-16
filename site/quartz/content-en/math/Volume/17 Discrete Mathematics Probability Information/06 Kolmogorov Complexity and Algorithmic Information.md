---
title: "Chapter 6. Kolmogorov Complexity and Algorithmic Information"
lang: en
translationOf: "math/Том Математика/17 Дискретная математика, вероятность, информация/06 Колмогоровская сложность и алгоритмическая информация.md"
sourceBlob: a39fa5a30f836a3ddda80e8400519a16e9ff8d8a
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

Information has a second measure. Shannon entropy (Chapter 5) measures a *distribution*—how many distinctions on average; Kolmogorov complexity $K(x)$ measures a *concrete string*—the length of the shortest program that generates it. Shannon is statistical, Kolmogorov algorithmic; together they are two measures of information on the two sides of the finitization boundary.

*Compression realizes $K$ **from above**—this is an Element (a finite code); $K$ itself is **uncomputable** by the same diagonal engine as halting and uncountability: this is the *undecidable* side of the finitization boundary (role-limit).*

The chapter builds a bridge between the two measures. The uncomputability of $K$ is proved in the computational part (Part XV) for the programs of the language itself; the chapter puts it in its place—on the undecidable side of the boundary—and links it with Shannon.

## Two Measures of Information

Kolmogorov complexity $K(x)$ is the length of the shortest program (on a fixed model of computation) that outputs the string $x$. This is a *role-limit*: a minimum over all programs. Incompressible strings exist—by pure counting: there are only $2^n-1$ binary descriptions of length $<n$, while there are exactly $2^n$ strings of length $n$, so at least one string of length $n$ has no description shorter than $n$ (the same pigeonhole as in the first chapter of the part). The counting says more: among strings of length $n$ the share of those shortened by more than $c$ bits is less than $1/2^c$. Almost all strings are almost incompressible[^1].

The difference from Shannon is fundamental. Shannon ascribes information to a *distribution* (one must know the probabilities); Kolmogorov, to the *string itself* (no probabilities are needed). Randomness in Kolmogorov’s sense is incompressibility: a string is random if its shortest description is the string itself.

## Compression Realizes $K$ from Above

Although $K$ is uncomputable, it can be *approximated from above*. The approximation is a process: at stage $s$ the first programs are surveyed, each is given $s$ steps, and the length of the shortest of those that managed to output $x$ is taken. Every stage is computable and is the length of a genuine description; the stages do not grow, and every description is eventually taken into account. To name the last stage, however, is impossible: a rule that named it for every $x$ would decide whether the shortest description of $x$ is longer than $d$, and there is no such program in the language[^6].

The upper approximation is also given by every concrete code. Here the Element side is at work: for *every* code tree the Kraft sum $\sum 2^{-l_i}$ equals one, and for any frequencies of the symbols the record is no shorter than the entropy. The bound is attained when the frequencies are powers of two: for $\{\tfrac12,\tfrac14,\tfrac18,\tfrac18\}$ the average length is $\tfrac74$ bits—exactly the entropy[^2]. Compression also receives a *physical reading*: the observer is modeled as a compressor, and compression itself fits into the same type of process (modes, spectrum, energy) as physical processes do[^3].

*Concrete compression is an Element: a finite code, a computable upper bound on $K$. It is a terminating process of description.*

## $K$ Is Uncomputable—the Undecidable Side of the Boundary

$K$ itself, unlike its approximations, is *uncomputable*: no program of the language decides, for all $x$ and $d$, whether the shortest description of $x$ is longer than $d$. This is proved by Berry’s reasoning: such a program would allow a short description of an object that has no short description. And this uncomputability is *the same diagonal* as halting, Cantor’s Boolean diagonal ($A\to\mathsf{bool}$; uncountability, Part IV), and [[Russells Paradox|Russell’s paradox]], not a separate fact: in all cases the supposed decider or list meets its own negation on the diagonal[^4].

*Undecidability is one diagonal: halting, Cantor, $K(x)$. Decidability is one terminating criterion, and its pattern is the discriminant. These are two sides of one finitization boundary, and $K(x)$ stands on the first.*

This is the bridge from the applied part to the finitization boundary of the whole project[^5]. The uncomputability of $K$ is a P4 status, neither a defect nor an exclusion: $K$ is a role-limit, a minimum over a never-completable family of programs, reachable only as a process of approximation from above.

## The Shannon $\leftrightarrow$ Kolmogorov Bridge

The two measures are linked: for a computable distribution the expected Kolmogorov complexity coincides with the Shannon entropy up to a constant (the classical coding theorem; here it is background, not derived): statistical and algorithmic information converge. But the finitization boundary runs *between* them, along decidability.

*Shannon on a finite distribution and concrete compression are Element (decidable, computable). The exact $K$ is a role-limit (uncomputable). Two measures of information, two sides of one boundary.*

The Shannon measure on a finite space is a computable process over ℚ (in dyadic cases, an exact finite number of bits; in general, a number-process, like $\log_2 3$ in Chapter 5); compression gives a computable upper bound on $K$ (Element); but the *exact* $K$ lies beyond the boundary (role-limit). And the processes here are different: for $\log_2 3$ the error of each stage is known in advance, whereas a rule for the error of $K$ would decide complexity itself. The measure of information, like everything in this part, is cut by finitization: its finitely computable side is reachable; its exactly minimal side is a process, not a completed object.

## E/R/R Analysis: Algorithmic Information as a System

Let us analyze by E/R/R in the generating order Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** The holding rule is the *minimization of description*: $K(x)$ is the shortest program that outputs $x$. Adjoining it is the diagonal rule that defeats every presumed $K$-decider (the same as for halting).

**Roles (L4).** $K(x)$ is a role-limit (a minimum over a family of programs); compression is the role of approximation from above; incompressibility is the role of randomness. Shannon and Kolmogorov are two measures (roles) of one information (statistical / algorithmic).

**Elements (L1 + P4).** The bearers are concrete strings and concrete program-codes (Huffman); finite compressions. Under P4 it is they that are actual, together with any *computable upper bound* on $K$; a total $K$-oracle is a role-limit (the diagonal), not a completed object.

**Well-formedness check.** Minimization and the diagonal are Rules; $K$, compression, and the two measures are Roles; strings and codes are Elements; there are no overlaps. In a correct setting the rule of minimization is not a program of its own language; the collapse arises precisely in the attempt to *reify* it as a total decider within the same computational arena—that very diagonal collapse (a P1 shadow).

**What the analysis yields.** It shows that algorithmic information repeats the structure of the whole part: the finitely computable side (compression, upper bounds) is Element, the exactly minimal side ($K$) is a role-limit; and that this boundary is *the same* one that the whole project carries: $K(x)$ stands on its undecidable side, next to halting and Cantor.

The two measures of information are brought onto each other; the last step of the part remains—the limit of information itself. In the next chapter: the uncertainty principle in information and the bridge to von Neumann and quantum information (physics).

---

[^1]: `not_every_string_is_shortened` and `few_strings_save_c_bits` (in `cs/DescriptionLength`)—for every way of reading descriptions; if the reading always halts, an incompressible string is *found* by search (`some_string_is_not_shortened`). The general case of a budget is `incompressible_exists` (in `cs/KolmogorovRoleLimit`). Machine-checked, 0 axioms.
[^2]: `CodeTreeLimit`: `kraft_equality_every_tree`, `tree_is_not_shorter_than_entropy`, `tree_reaches_entropy`; the example of four symbols is `VerifiedHuffman` (`tree_4_optimal`, `huffman_synthesis`). That the Huffman tree is better than all others is not asserted here. Informativeness as a measure of the reduction in search cost is `complexity/Informativeness`. Machine-checked, 0 axioms.
[^3]: `ObserverCompressor` (`observer_compressor_synthesis`: measurement/collapse as maximal compression) and `crown/CompressionIsPhysics` (`compression_is_physics_synthesis`: compression as a process of the same type—$N$ modes, spectrum, energy—as sound/light/QM). A structural reading and a bridge to Landauer (Chapter 5) and to physics, not a full thermodynamic model of compression. Machine-checked, 0 axioms.
[^4]: `no_program_decides_complexity` and `no_program_outputs_complex` (in `cs/WhileLanguage`): statements about the programs of the language defined there, without premises about the language and without a claim to the invariance of $K$ across languages. The general form with the diagonal as a premise is `kolmogorov_role_limit_drawn` (in `cs/KolmogorovRoleLimit`). Machine-checked, 0 axioms.
[^5]: `one_boundary_four_faces` (in `cs/KolmogorovRoleLimit`) assembles both sides: the discriminant the decidable one; halting, Cantor, and $K$ the undecidable one. Machine-checked, 0 axioms.
[^6]: `stage_is_a_description`, `stage_does_not_grow`, `stage_reaches_every_description`, `complex_iff_every_stage`, the summary `description_length_is_a_role_limit`; the rule that names the last stage is `a_bound_for_settling_decides` (in `cs/DescriptionLength`). To say “the last stage exists,” LPO is needed (`shortest_description_settles`); without premises it is proved only that it cannot fail to exist (`shortest_description_not_not`). Machine-checked, 0 axioms.

---

Part: [[17 Discrete Mathematics Probability Information|Part XVII. Discrete Mathematics, Probability, Information]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/17 Discrete Mathematics Probability Information/05 Shannon Entropy|Chapter 5. Shannon Entropy]] · [[math/Volume/17 Discrete Mathematics Probability Information/07 Uncertainty Principle in Information|Chapter 7. The Uncertainty Principle in Information]] →
