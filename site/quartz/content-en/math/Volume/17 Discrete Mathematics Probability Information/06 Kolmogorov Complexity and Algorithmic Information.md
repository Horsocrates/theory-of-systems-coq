---
title: "Chapter 6. Kolmogorov Complexity and Algorithmic Information"
lang: en
translationOf: "math/Том Математика/17 Дискретная математика, вероятность, информация/06 Колмогоровская сложность и алгоритмическая информация.md"
sourceBlob: c7d032901e84586c24e0db2d8b30db0da7b48394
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

The upper approximation is also given by every concrete code. Here the Element side is at work: for *every* code tree the Kraft sum $\sum 2^{-l_i}$ equals one, and for any frequencies of the symbols the record is no shorter than the entropy. The bound is attained when the frequencies are powers of two: for $\{\tfrac12,\tfrac14,\tfrac18,\tfrac18\}$ the average length is $\tfrac74$ bits—exactly the entropy. For any frequencies there is a tree whose average length is less than the entropy plus one bit: it is built explicitly, and the Huffman tree is no longer than any other tree with the same symbols[^2]. Compression also receives a *physical reading*: the observer is modeled as a compressor, and compression itself fits into the same type of process (modes, spectrum, energy) as physical processes do. The proved side of this reading is Parseval’s equality: the error of reconstruction equals the energy of the discarded modes up to normalization, and for a given number of modes the least error is given by the modes with the largest coefficients[^3].

*Concrete compression is an Element: a finite code, a computable upper bound on $K$. It is a terminating process of description.*

## $K$ Is Uncomputable—the Undecidable Side of the Boundary

$K$ itself, unlike its approximations, is *uncomputable*: no program of the language decides, for all $x$ and $d$, whether the shortest description of $x$ is longer than $d$. This is proved by Berry’s reasoning: such a program would allow a short description of an object that has no short description. And this uncomputability is *the same diagonal* as halting, Cantor’s Boolean diagonal ($A\to\mathsf{bool}$; uncountability, Part IV), and [[Russells Paradox|Russell’s paradox]], not a separate fact: in all cases the supposed decider or list meets its own negation on the diagonal[^4].

*Undecidability is one diagonal: halting, Cantor, $K(x)$. Decidability is one terminating criterion, and its pattern is the discriminant. These are two sides of one finitization boundary, and $K(x)$ stands on the first.*

This is the bridge from the applied part to the finitization boundary of the whole project[^5]. The uncomputability of $K$ is a P4 status, neither a defect nor an exclusion: $K$ is a role-limit, a minimum over a never-completable family of programs, reachable only as a process of approximation from above.

## The Shannon $\leftrightarrow$ Kolmogorov Bridge

The two measures are linked: for a computable distribution the expected Kolmogorov complexity coincides with the Shannon entropy up to a constant (the classical coding theorem; in this general form it is background here, not derived): statistical and algorithmic information converge. Two estimates on which the theorem rests are proved. From below: whatever descriptions are given to the outcomes, their average length is no less than the entropy—exactly for prefix-free descriptions, with a correction for writing down the length for arbitrary ones. From above: the Huffman block code spends per symbol less than the entropy plus $(1+c)/m$ and an arbitrarily small addition, where $m$ is the length of the block and $c$ is the number of bits allotted to the decoder header[^2]. But the finitization boundary runs *between* them, along decidability.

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

[^1]: `not_every_string_is_shortened` and `few_strings_save_c_bits` (in `src/cs/DescriptionLength.v`, 32 `Qed`)—for every way of reading descriptions; if the reading always halts, an incompressible string is *found* by search (`some_string_is_not_shortened`). The general case of a budget is `incompressible_exists` (in `src/cs/KolmogorovRoleLimit.v`, 5 `Qed`). Machine-checked, 0 axioms.
[^2]: The lower bound and its attainment in the dyadic case are in `src/information/CodeTreeLimit.v` (8 `Qed`: `kraft_equality_every_tree`, `tree_is_not_shorter_than_entropy`, `tree_reaches_entropy`); the example of four symbols is in `src/stdlib/compression/VerifiedHuffman.v` (10 `Qed`: `tree_4_optimal`, `huffman_synthesis`). A code within one bit of the entropy, $H(p)\le \bar{L}<H(p)+1$: the tree `shannon_fano_tree` (`tighten_kraft_exact`, `shannon_fano_tree_within_one_bit_whole`, `shannon_fano_tree_within_one_bit_process`). The Huffman tree `huffman_tree` is no longer than any code tree with the same leaves (`huffman_optimal_every_tree`) and also lies within one bit (`huffman_within_one_bit_of_entropy`). The lower bounds on the weighted length for any list of descriptions—prefix-free and arbitrary (`prefix_kolmogorov_expected_lower_whole`, `plain_kolmogorov_expected_lower_whole`)—and the two-sided estimate of the per-symbol length of the Huffman block code with the rate $1/m$ (`shannon_kolmogorov_block_rate_sandwich`); the length of the shortest description as a function does not enter these estimates, and the length of the decoder header is a parameter. All of this is in `src/information/HuffmanOptimalityAndShannonKolmogorov.v` (104 `Qed`). Informativeness as a measure of the reduction in search cost is in `src/stdlib/complexity/Informativeness.v` (15 `Qed`). Machine-checked, 0 axioms.
[^3]: The observer as a compressor is `src/foundation/ObserverCompressor.v` (13 `Qed`, `observer_compressor_synthesis`: measurement/collapse as maximal compression); compression as a process of the same type—$N$ modes, spectrum, energy—as sound, light, and quantum mechanics is `compression_is_physics_synthesis` (in `src/crown/CompressionIsPhysics.v`, 7 `Qed`). The proved side: the error of reconstruction from the first $K$ Walsh modes equals the discarded energy (`walsh_compression_error_energy`, `walsh_lossless_iff` in `src/process/ProcessWalshReconstruction.v`, 16 `Qed`; `truncation_error_eq` in `src/process/ProcessFourierCompression.v`, 6 `Qed`); the same holds for an arbitrary set of modes, and the $K$ modes with the largest coefficients give the least error among sets of at most $K$ modes (`walsh_mask_parseval_identity`, `best_k_walsh_optimal`, the record `VerifiedCPBridge` in `src/information/HuffmanOptimalityAndShannonKolmogorov.v`, 104 `Qed`). A structural reading and a bridge to Landauer (Chapter 5) and to physics, not a full thermodynamic model of compression. Machine-checked, 0 axioms.
[^4]: `no_program_decides_complexity` and `no_program_outputs_complex` (in `src/cs/WhileLanguage.v`, 33 `Qed`): statements about the programs of the language defined there, without premises about the language. Within this language the length of a description does not depend on the decoder up to a constant: for every decoder program there is a constant by which the description through the universal interpreter `Univ` is longer (`kolmogorov_invariance_univ`), and two universal decoders differ by at most a constant (`universal_decoders_bi_invariant`, in `src/cs/UniversalWhileAndInvariance.v`, 47 `Qed`); these theorems say nothing about other languages. The general form with the diagonal as a premise is `kolmogorov_role_limit_drawn` (in `src/cs/KolmogorovRoleLimit.v`, 5 `Qed`). Machine-checked, 0 axioms.
[^5]: `one_boundary_four_faces` (in `src/cs/KolmogorovRoleLimit.v`, 5 `Qed`) assembles both sides: the discriminant the decidable one; halting, Cantor, and $K$ the undecidable one. Machine-checked, 0 axioms.
[^6]: `stage_is_a_description`, `stage_does_not_grow`, `stage_reaches_every_description`, `complex_iff_every_stage`, the summary `description_length_is_a_role_limit`; the rule that names the last stage is `a_bound_for_settling_decides` (in `src/cs/DescriptionLength.v`, 32 `Qed`). To say “the last stage exists,” `LPO` is needed (`shortest_description_settles`); without premises it is proved only that it cannot fail to exist (`shortest_description_not_not`). Machine-checked, 0 axioms.

---

Part: [[17 Discrete Mathematics Probability Information|Part XVII. Discrete Mathematics, Probability, Information]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/17 Discrete Mathematics Probability Information/05 Shannon Entropy|Chapter 5. Shannon Entropy]] · [[math/Volume/17 Discrete Mathematics Probability Information/07 Uncertainty Principle in Information|Chapter 7. The Uncertainty Principle in Information]] →
