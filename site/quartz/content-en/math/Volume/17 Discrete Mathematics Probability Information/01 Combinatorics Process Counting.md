---
title: "Chapter 1. Combinatorics: Process Counting"
lang: en
translationOf: "math/Том Математика/17 Дискретная математика, вероятность, информация/01 Комбинаторика — процессный счёт.md"
sourceBlob: d18741aef4457be16476e0f284794c38350ebe98
translated: 2026-12-16
status: draft
---

## Where the Part Stands

After the metatheory (Part XIV) and the parts on computation and on function-as-process (XV–XVI), the volume comes to *applied* mathematics. The three disciplines of the present part—combinatorics, probability theory, and information theory—are united by one property: they are *ontologically concrete*. They work with finite lists and algorithmic processes, require neither the Axiom of Choice nor completed uncountable spaces, and therefore fit into the P4 ontology almost without a gap. Everything proved here is proved without a single axiom; where a premise is needed, it is named.

The through-line of the part is *information as the number of acts of distinction*: combinatorics *counts* distinctions, probability *distributes* them, entropy *measures* them. And beneath all three runs the already familiar finitization boundary, which here takes an especially sharp form.

*The flagship of the part (its combinatorial face): finite combinatorics is an
**Element**—it is decidable *by enumeration*; infinite combinatorics is a
**role-limit**.*

The present chapter is about counting. Its thesis: combinatorial quantities are *values of computable processes over finite lists*, not ready numbers over ready sets; and where counting goes off into the infinite, it crosses the finitization boundary onto the role-limit side.

## Counting as a Process

The factorial, the binomial coefficients, and the numbers of combinations are *computable functions*, not “existing” quantities: processes that yield a finite result on a finite input[^1]. A permutation is taken here in the *computational mode*—as a *list without repetitions*; the list is primary, and the group (symmetric) structure appears later as an additional role-organization of these lists. “The set of permutations” is only a mode of considering the list. A combination is also a mode: one and the same finite carrier is counted now as ordered (a list), now as unordered (a multiset-role).

The basic identities confirm the process character of counting. Pascal’s identity is a *step of recursion* (the value of a row of the triangle through the previous one), and the sum of a row gives a power of two:

$$
\sum_{k} \binom{n}{k} = 2^{ n},
$$

and this is a *proved* equality, not an observation[^2]. The symmetry $\binom{n}{k}=\binom{n}{n-k}$ is the identity of *two ways* of counting one and the same thing—exactly operational divisibility: the quantity does not depend on which role (the chosen / the discarded) we count it by.

## The Pigeonhole Principle—the Common Finite Engine

At the foundation of discrete mathematics lies one modest but universal engine—*the pigeonhole principle* (Dirichlet’s box principle): if $n+1$ objects are distributed among $n$ boxes, some box receives two. In our ontology it is *constructive*: on a finite carrier the coincidence not only exists but is *found* by enumeration—a pure Element operation, without any recourse to infinity[^3].

The same principle works in the pumping of automata and in the Chinese remainder theorem: one finite combinatorial principle manifesting itself in different domains. Its infinite relative (if infinitely many objects are distributed among two boxes, some box holds infinitely many of them) lives already on the role-limit side—we will return to it in the flagship of the chapter.

Beside it stands Hall’s marriage theorem—on when every set of a finite family can be given a representative of its own. The pigeonhole principle is the easy half of it: if the representatives are distinct, then in every collection of the sets there are no fewer elements than sets. The hard half is proved by an algorithm: from the family it outputs either the representatives themselves or a collection of sets whose union has fewer elements than there are sets in the collection[^3].

## Generating Functions as Processes

A generating function is a bridge between counting and analysis, and in our ontology it is a *process*: a sequence of coefficients unfolded on demand, not a completed analytic object (exactly the “function as process” of Part XVI). The brightest example is the Catalan numbers.

The Catalan numbers admit a closed form through binomial coefficients,

$$
C_n = \binom{2n}{n} - \binom{2n}{n+1}
$$

(equivalent to the classical form $C_n = \tfrac{1}{n+1}\binom{2n}{n}$), giving $C_0,… = 1,1,2,5,14,42,132,…$—and this is *computed*, step by step[^4]. But deeper lies the *recurrence* as a process rule,

$$
C_{n+1} = \sum_{i=0}^{n} C_i   C_{n-i},
$$

proved by the *first-return bijection* on Dyck paths—a structural argument, not a formulaic one[^5]. The same recurrence is a *generating equation*

$$
C(x) = 1 + x C(x)^2
$$

in the ring of formal series—an equality of coefficient processes, without the question of convergence. And this equation determines the Catalan numbers entirely: the series that satisfies it is unique. From it also follows $(1-2xC)^2 = 1-4x$—the discriminant of a quadratic equation, now in series[^10]. The Motzkin numbers obtain their closed form by the same device[^6].

The lesson is a process one: a generating function does not “exist” somewhere as a whole—it *generates* its coefficients by a rule, and a combinatorial identity is a proved property of this rule, not a coincidence of ready series.

## The Flagship: The Finite Is an Element, the Infinite a Role-Limit

The finitization boundary in combinatorics is seen most sharply in Ramsey theory. The Ramsey number $R(3,3)$ is the least $N$ for which every two-coloring of the edges of the complete graph on $N$ vertices contains a monochromatic triangle.

**$R(3,3)=6$—and this is an Element.** The upper bound is proved *by enumeration*: checking *all* colorings of the $15$ edges of the complete graph on six vertices reveals that a monochromatic triangle *always* arises[^7]. The lower bound is a *witness*: a coloring of the pentagon (the five-vertex cycle) without a monochromatic triangle[^8]. Together they give $R(3,3)=6$—*decidably*, without any completed infinity.

The general case is arranged in the same way. For any $s$ and $t$ there is a computable number of vertices at which in every two-coloring one *finds* either $s$ vertices pairwise joined by the first color or $t$ by the second. Finds in the direct sense: the proof is a search that returns the set of vertices itself. The computable bound is above the exact number: for a triple and a quadruple it gives ten vertices, while the exact number here is nine. It is proved by reasoning, without a search through the colorings: if each of the nine vertices had exactly three edges of the first color, the sum of the degrees would be odd; hence some vertex has at least four of them or at least six edges of the second color. In the first case the answer is seen among the four neighbors, in the second $R(3,3)=6$ works. And on eight vertices there is a coloring without a triple of the first color and without a quadruple of the second[^11].

*Finite Ramsey theory is an Element: the number $R(3,3)$ is found by enumeration, and in the general case a monochromatic set is output by a search whose end is known in advance.*

**Infinite Ramsey theory is a role-limit.** The infinite Ramsey theorem says: in every two-coloring of pairs of natural numbers there is an infinite monochromatic subset. Its price has been measured[^9]. From it follows the infinite pigeonhole principle, and that costs exactly LPO—an answer to the question whether an event will occur in an infinite sequence. Such an answer is not obtained by a finite search, so the infinite theorem lies on the other side of the boundary. The theorem itself is proved with two named premises—excluded middle and a rule that, from a proved “a number exists,” points to this number. And here the pigeonhole principle is at work again—but its *infinite* version, which is what carries counting across the boundary.

*One and the same Ramsey theory is cut by the finitization boundary: the finite number $R(3,3)$ is enumerable (Element), the infinite analogue is a role-limit. One engine (the pigeonhole principle), two sides.*

## E/R/R Analysis: Combinatorics as a System

Let us analyze combinatorics by E/R/R in the generating order Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** The holding rules are the rules of counting: the product of independent choices, the sum of incompatible ones, Pascal’s recursion, the Catalan recurrence $C_{n+1}=\sum C_i C_{n-i}$. Above them stands the common finite engine, the pigeonhole principle. These rules stand one level above the counted objects and give the quantities.

**Roles (L4).** Quantity is a *role-measure* of a finite carrier. “The set of combinations” and “the set of permutations” are *modes* (different roles) of one list, not different objects (operational divisibility). The generating function plays the role of a *process-thread* that generates the coefficients; on the infinite side counting plays the role of a *limit* (infinite Ramsey).

**Elements (L1 + P4).** The bearers are finite lists: permutations (lists without repetitions), edge colorings, lattice paths. Under P4 it is precisely they that are actual; “the set of all colorings” of a finite graph is finite and enumerable (Element), whereas the infinite complete graph is a role-limit, not a completed object.

**Well-formedness check.** The rules of counting are Rules; quantity-as-measure and the modes are Roles; finite lists are Elements; there are no overlaps. There is no self-application: the rule of counting stands above the lists and is not one of them.

**What the analysis yields.** It shows why discrete mathematics fits so comfortably into P4: its bearers are *finite* and *enumerable* by construction, and quantity is the value of a process, not a property of a completed set. And it names its only boundary: the passage to the *completed* infinite (infinite Ramsey, the infinite pigeonhole principle) is the role-limit side—exactly the same finitization boundary that the whole volume carries, not an exclusion, and the price of the passage is named here: LPO.

Counting is in place; in the next chapter the same finite structures acquire edges—we pass to graph theory: connectivity, cycles, and discrete curvature, still on the 0-axiom Element side.

---

[^1]: `fact`, `binomial`, and `pascal_identity` (in `src/stdlib/Combinatorics.v`, 22 `Qed`): computable functions with proved recurrence properties. The cycle structure of permutations through the L5 search for the least period and the canonical representatives of orbits: `cycle_exists`, `cycle_length_minimal` (`src/combinatorics/CycleInPermutation.v`, 19 `Qed`), `orbit_partition` (`src/combinatorics/CycleDecomposition.v`, 11 `Qed`), `orbit_min_smallest` (`src/combinatorics/OrbitMin.v`, 10 `Qed`), the fixed points `fixed_iff_cycle_length_1` (`src/combinatorics/PermutationFixedPoints.v`, 7 `Qed`), the involutions `involution_iff_cycle_12` (`src/combinatorics/PermutationInvolution.v`, 5 `Qed`), and the order of a permutation `perm_identity_iff` (`src/combinatorics/PermutationOrder.v`, 7 `Qed`). Machine-checked, 0 axioms.
[^2]: `row_sum_pow2`: the sum of the $n$-th row of Pascal’s triangle equals $2^n$; `binomial_sym`: $\binom{n}{k}=\binom{n}{n-k}$ (in `src/stdlib/CombinatoricsExt.v`, 12 `Qed`). Machine-checked, 0 axioms.
[^3]: `finite_pigeonhole_engine` (in `src/stdlib/CombinatoricsExt.v`, 12 `Qed`): $n+1$ objects cannot be distributed among $n$ boxes without a repetition. The coincidence itself is found by `first_collision_j_some` and `pigeonhole_via_L5` (in `src/combinatorics/ErdosSzekeres.v`, 12 `Qed`): the first pair with the same box. The pumping of automata (Part XV, `src/cs/PumpingPigeonhole.v`, 4 `Qed`) and the Chinese remainder theorem (Part XIII, `src/numbertheory/ChineseRemainder.v`, 17 `Qed`) are each proved by their own reasoning of the same kind. Systems of distinct representatives and Hall’s marriage theorem: the greedy case `strong_hall_sdr_exists` (`src/combinatorics/HallsMarriage.v`, 14 `Qed`) and the general equivalence `hall_marriage_iff` with the constructive algorithm of augmenting chains `decide_sdr_or_hall_violator` (`decide_sdr_or_hall_violator_spec`, `src/combinatorics/HallMarriageGeneralAndRamsey34.v`, 57 `Qed`). Machine-checked, 0 axioms.
[^4]: `catalan` and the concrete values `catalan_0`, `catalan_1`, `catalan_2`, `catalan_3`, `catalan_4`, `catalan_5`, `catalan_6` ($1,1,2,5,14,42,132$ in `src/stdlib/CombinatoricsExt.v`, 12 `Qed`), and also the explicit derivation through the cycle lemma `catalan_explicit_formula` (in `src/Catalan.v`, 84 `Qed`); zero-indexing is a technical convention of Rocq. Machine-checked, 0 axioms.
[^5]: `catalan_recurrence` (in `src/Catalan_recurrence.v`, 51 `Qed`): the recurrence $C_{n+1}=\sum C_i C_{n-i}$ via the “first-return” bijection on lattice paths; André’s reflection—`catalan_andre_formula` and `catalan_forms_consistent` (in `src/Andre_reflection.v`, 20 `Qed`)—gives an independent check of the closed form. Machine-checked, 0 axioms.
[^6]: `num_motzkin_closed` (in `src/Motzkin.v`, 36 `Qed`): $M_n=\sum_k \binom{n}{2k}C_k$—by extraction of a coefficient, a binomial transform, and the turning of the odd terms into zero. Machine-checked, 0 axioms.
[^7]: `enum_forces_triangle`: the check `mono15` over all $2^{15}$ colorings `all_vectors` is carried out by `vm_compute`; hence `R33_upper`: every coloring yields a triangle (in `src/cs/RamseyBoundary.v`, 15 `Qed`). A pure Element operation: decidable by finite exhaustive search, 0 axioms.
[^8]: `R33_lower` (`hasmono5` on the explicit coloring of the pentagon `c5` gives `false`, in `src/cs/RamseyBoundary.v`, 15 `Qed`): a coloring of the five-vertex cycle without a monochromatic triangle; for a smaller number of vertices a part of it is taken. Together with the upper bound: `ramsey_3_3` ($R(3,3)=6$) and `ramsey_decidable`.
[^9]: `pigeonhole_and_ramsey_across_the_boundary` (in `src/combinatorics/InfinitePigeonholePrice.v`, 19 `Qed`) assembles the prices: at every finite stage the box with the surplus is computed (`finite_pigeonhole_two_colours`); `infinite_ramsey_gives_LPO`; `infinite_pigeonhole_is_LPO`—the infinite pigeonhole principle is equivalent to `LPO` under a rule that writes the answers “yes—no” into one sequence; infinite Ramsey follows from excluded middle together with the rule that points to a number (`infinite_ramsey_from_premises`). The premises stand in the statements themselves. Machine-checked, 0 axioms.
[^10]: `catalan_generating_equation`, `catalan_series_is_the_only_solution`, and `catalan_discriminant` (in `src/combinatorics/CatalanSeries.v`, 7 `Qed`): the equation in the ring of formal series, the uniqueness of its solution, and the equality $(1-2xC)^2=1-4x$. Machine-checked, 0 axioms.
[^11]: `finite_ramsey` and `ramsey_search` (in `src/combinatorics/FiniteRamsey.v`, 16 `Qed`) with the computable bound `ramsey_bound` (`ramsey_bound` gives $6$ for $(3,3)$ and $10$ for $(3,4)$). The exact Ramsey number $R(3,4)=9$ is proved without a search through the $2^{36}$ colorings: the handshaking lemma `handshaking_degree_sum_even` (the sum $9\times 3 = 27$ is odd, so some vertex of $K_9$ has at least four red or at least six blue neighbors), the reduction of six blue neighbors to $R(3,3)=6$ (`R34_upper`), and the coloring of the pairs of eight vertices by the Wagner graph `c8_wagner`, where there is neither a red triple nor a blue quadruple (`R34_lower`; the summary is `ramsey_3_4_exact` in `src/combinatorics/HallMarriageGeneralAndRamsey34.v`, 57 `Qed`). Machine-checked, 0 axioms.

---

Part: [[17 Discrete Mathematics Probability Information|Part XVII. Discrete Mathematics, Probability, Information]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/16 Function as Process/06 Reification Ladder Number Function Functional|Chapter 6. The Reification Ladder: Number → Function → Functional—Part XVI]] · [[math/Volume/17 Discrete Mathematics Probability Information/02 Graph Theory Connectivity Cycles Curvature|Chapter 2. Graph Theory: Connectivity, Cycles, Curvature]] →
