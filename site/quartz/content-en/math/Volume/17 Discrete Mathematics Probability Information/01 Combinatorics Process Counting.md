---
title: "Chapter 1. Combinatorics: Process Counting"
lang: en
translationOf: "math/Том Математика/17 Дискретная математика, вероятность, информация/01 Комбинаторика — процессный счёт.md"
sourceBlob: 983275d4afdc6fc7715aa300f0e4b2cb4a1650dd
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

The general case is arranged in the same way. For any $s$ and $t$ there is a computable number of vertices at which in every two-coloring one *finds* either $s$ vertices pairwise joined by the first color or $t$ by the second. Finds in the direct sense: the proof is a search that returns the set of vertices itself[^11].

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

[^1]: `fact`, `binomial`, and `pascal_identity` (in `stdlib/Combinatorics`): computable functions with proved recurrence properties. Machine-checked, 0 axioms.
[^2]: `row_sum_pow2`: the sum of the $n$-th row of Pascal’s triangle equals $2^n$; `binomial_sym`: $\binom{n}{k}=\binom{n}{n-k}$. Machine-checked, 0 axioms.
[^3]: `finite_pigeonhole_engine` (in `CombinatoricsExt`): $n+1$ objects cannot be distributed among $n$ boxes without a repetition. The coincidence itself is found by `first_collision_j_some` and `pigeonhole_via_L5` (in `combinatorics/ErdosSzekeres`): the first pair with the same box. The pumping of automata (Part XV, `PumpingPigeonhole`) and the Chinese remainder theorem (Part XIII, `ChineseRemainder`) are each proved by their own reasoning of the same kind. Machine-checked, 0 axioms.
[^4]: `catalan` (in `CombinatoricsExt`) with the concrete values `catalan_0..6` ($1,1,2,5,14,42,132$); zero-indexing is a technical convention of Rocq. Machine-checked, 0 axioms.
[^5]: `catalan_recurrence` (in `Catalan_recurrence`): the recurrence $C_{n+1}=\sum C_i C_{n-i}$ via the “first-return” bijection on lattice paths; André’s reflection—`catalan_andre_formula` (in `Andre_reflection`)—gives an independent check of the closed form. Machine-checked, 0 axioms.
[^6]: `num_motzkin_closed` (in `Motzkin`): $M_n=\sum_k \binom{n}{2k}C_k$—by extraction of a coefficient, a binomial transform, and the turning of the odd terms into zero. Machine-checked, 0 axioms.
[^7]: `enum_forces_triangle`: `forallb mono15 (all_vectors 15) = true`—all $2^{15}$ colorings are checked by `vm_compute`; hence `R33_upper`: every coloring yields a triangle. A pure Element operation: decidable by finite exhaustive search, 0 axioms.
[^8]: `R33_lower`: `hasmono5 c5 = false`—an explicit coloring $c_5$ of the pentagon without a monochromatic triangle; for a smaller number of vertices a part of it is taken. Together with the upper bound: `ramsey_3_3` ($R(3,3)=6$) and `ramsey_decidable`.
[^9]: `pigeonhole_and_ramsey_across_the_boundary` (in `combinatorics/InfinitePigeonholePrice`) assembles the prices: at every finite stage the box with the surplus is computed (`finite_pigeonhole_two_colours`); `infinite_ramsey_gives_LPO`; `infinite_pigeonhole_is_LPO`—the infinite pigeonhole principle is equivalent to LPO under a rule that writes the answers “yes—no” into one sequence; infinite Ramsey follows from excluded middle together with the rule that points to a number (`infinite_ramsey_from_premises`). The premises stand in the statements themselves. Machine-checked, 0 axioms.
[^10]: `catalan_generating_equation`, `catalan_series_is_the_only_solution`, and `catalan_discriminant` (in `combinatorics/CatalanSeries`): the equation in the ring of formal series, the uniqueness of its solution, and the equality $(1-2xC)^2=1-4x$. Machine-checked, 0 axioms.
[^11]: `finite_ramsey` and `ramsey_search` (in `combinatorics/FiniteRamsey`) with the computable bound `ramsey_bound` (`ramsey_bound 3 3 = 6`; for larger $s$, $t$ it is above the exact Ramsey number). Machine-checked, 0 axioms.

---

Part: [[17 Discrete Mathematics Probability Information|Part XVII. Discrete Mathematics, Probability, Information]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/16 Function as Process/06 Reification Ladder Number Function Functional|Chapter 6. The Reification Ladder: Number → Function → Functional—Part XVI]] · [[math/Volume/17 Discrete Mathematics Probability Information/02 Graph Theory Connectivity Cycles Curvature|Chapter 2. Graph Theory: Connectivity, Cycles, Curvature]] →
