---
title: "Chapter 2. Graph Theory: Connectivity, Cycles, Curvature"
lang: en
translationOf: "math/Том Математика/17 Дискретная математика, вероятность, информация/02 Теория графов — связность, циклы, кривизна.md"
sourceBlob: 1887f7d2574dfa750c49eeaeed1772e309fc1123
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

A graph is the simplest relational system: a finite list of vertices and a finite list of edges. Nothing beyond this; “the set of vertices” and “the set of edges” are modes of consideration of two lists. After counting (Chapter 1), graphs add a *relation* to finite structures—and almost all the basic questions we consider here remain, in the finite list model, on the Element side: connectivity and acyclicity are *decided by a terminating search*, and the graph Laplacian is computed exactly over ℚ (its spectral invariants are the numerical shadow of the structure).

*A graph is a pair of finite lists; connectivity and cycles are **terminating
processes** (fuel-bounded search), not properties of a completed object.*

The chapter leads from structure (vertices/edges) to connectivity and cycles, then to the graph Laplacian and the spectrum, and closes with bridges: to discrete curvature (Part XII) and to the physical substrate—lattice field theory, tensor and spin networks.

## The Graph as a Finite Structure

A graph is built from the empty one by adding vertices and edges; the membership of a vertex and the presence of an edge are *decidable* predicates (Boolean functions), and the degree of a vertex and the list of neighbors are computable from the list of edges[^1]. We do not start from an abstract set of vertices—we work with a list implementation: there is a concrete pair of lists, and all questions about it are settled by finite exhaustive search of these lists. This is an Element structure by its very construction.

## Connectivity and Acyclicity—Terminating Processes

The main questions about a graph—whether one vertex is *reachable* from another and whether there is a *cycle*—are settled by depth-first search. And the key P4 point: this search *terminates*, because the graph is finite, and the depth of the search is bounded by the number of vertices itself. The bound loses nothing: from every path the repetitions can be removed, and a path without repetitions is no longer than the list of vertices. Therefore the answer of the search is correct in both directions: “yes” when a path exists, “no” when it does not[^2].

*The fuel bound is finitization itself: a search over a finite graph must stop, and reachability becomes an Element predicate.*

On a finite graph the connected components are counted as well. A new edge either joins two components, and their number drops by one, or lies within a single component, and their number stays the same. Hence the count: there are no more vertices than edges and components together; equality is the mark of a forest, that is, of a graph in which the removal of any edge disconnects its ends; and the three definitions of a tree—“connected and without cycles,” “connected and with one edge fewer than vertices,” “without cycles and with one edge fewer than vertices”—are equivalent[^2].

The comparison with the finitization boundary is direct. Reachability in a finite graph is a terminating process (Element). Reachability in an *infinite* graph is already the role-limit side: the search may not terminate. The price has been measured on the simplest such graph, a single infinite path: the answer “arrives—does not arrive” for every path is equivalent to LPO[^7]. Discreteness keeps us on the finite side precisely because the fuel is finite.

## The Laplacian and the Spectrum

It is convenient to gather the structure of a graph into one operator—the *graph Laplacian* $L = D - A$ (degrees minus adjacency). It is computed exactly over ℚ, and its rows *sum to zero*—a structural conservation law, a direct property of the definition[^3].

The spectrum of the Laplacian is a bridge from structure to number. The quadratic form of the Laplacian of every graph equals the sum of the squares of the differences along the edges, so it is nonnegative, and every rational eigenvalue of the Laplacian is nonnegative. The form takes the value zero exactly on functions constant on the connected parts—this is how the operator *recognizes connectivity*: a graph is connected if and only if zero is given only by a constant function[^4]. The eigenvalues are algebraic in general, not necessarily rational; the second-smallest, $\lambda_2$, is called the algebraic connectivity. The spectral entropy compares the “spread” of several chosen graphs, and the spectral gap, in the physical reading, plays the role of the mass gap[^5]. The Laplacian is computed in exact ℚ-arithmetic on a finite matrix: the Element side.

## Discrete Curvature and the Physical Substrate

A graph is not only a combinatorial object but also a *discrete space*. Discrete curvature is defined on it (a bridge to the geometry of Part XII: a manifold as a process of gluing local charts—and its discrete model is a lattice graph), and it serves as the *substrate* of the physical theories: lattice gauge theory lives on a lattice graph, and tensor and spin networks are graphs with data on the edges[^6].

What is essential for the ontology: everywhere here space is *discrete and finite* at every stage—the continuous manifold appears only as a limit-process of lattice refinement (Part XII), not as an initial completed object. In the geometric reading, the lattice graph is the Element substrate, and continuum space arises as a limit-process of refinement.

## E/R/R Analysis: The Graph as a System

Let us analyze the graph by E/R/R in the generating order Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** The holding rule is the *adjacency relation*: which vertices are joined by an edge. From it, by rules, the degree, the neighborhood, reachability (the rule of fuel-bounded search), and the Laplacian $L=D-A$ are derived. The rule of the relation stands above individual vertices and organizes them into a structure.

**Roles (L4).** A vertex and an edge are *elements* of the list carrier, but their graph meaning is a role within the adjacency relation; connectivity/reachability is a *status* of a pair of vertices, computed by the rule of search; the Laplacian is the role of *structure-as-operator* that translates the graph into a spectrum. “The set of vertices” is a mode of consideration of a list (operational divisibility).

**Elements (L1 + P4).** The bearers are finite lists of vertices and edges and the rational entries of the Laplacian matrix. Under P4 the finite structure is actual; the infinite graph and the continuum limit of the lattice are role-limits, not completed objects.

**Well-formedness check.** The adjacency relation and the rule of search are Rules; vertex/edge/connectivity/Laplacian are Roles; finite lists and the ℚ-matrix are Elements; there are no overlaps. There is no self-application: the relation stands above the vertices and is not a vertex.

**What the analysis yields.** It shows that the graph is the purest Element system: finite bearers, decidable predicates, a Laplacian exact over ℚ (the spectrum is its numerical shadow); and that its exit to the continuum (discrete curvature $\to$ smooth manifold, lattice $\to$ field) is the passage to the role-limit, the same one that the whole volume carries. The graph is the place where discrete mathematics meets physics while remaining on the finite side.

The structure and its spectrum are built; in the next chapter a measure is laid onto the finite bearers—we pass to probability as an operational theory over finite spaces, without Lebesgue measure and without the Axiom of Choice.

---

[^1]: `Graph` as a pair of lists `mkGraph`; `has_node`, `has_edge` (Boolean, decidable), `neighbors`, `out_degree`, `well_formed` (in `src/stdlib/Graph.v`, 30 `Qed`). A greedy coloring of the vertices with the choice of the least free color: if every vertex has no more than $K$ neighbors with smaller numbers, the coloring is proper and uses colors from $0$ to $K$—`greedy_coloring`, `greedy_proper_symmetric`, `greedy_uses_at_most_K_plus_1_colors` (in `src/combinatorics/GreedyColoring.v`, 19 `Qed`). Machine-checked, 0 axioms.
[^2]: `is_reachable` and `is_acyclic_bool` (in `src/stdlib/Graph.v`, 30 `Qed`) are Boolean functions computed by fuel-bounded search (fuel $=$ the number of vertices). Their correctness in both directions on every correctly written graph is `is_reachable_correct` and `is_acyclic_correct` (in `src/stdlib/graph/GraphReachability.v`, 13 `Qed`); the shortening of a path is `path_without_repetition`. For undirected graphs: the number of connected components `num_components` and its step on the addition of an edge (`num_components_add_edge`), the inequality $|V|\le |E|+c(G)$ (`euler_components_edges_lower_bound`), the characterization of a forest by the equality $|E|+c(G)=|V|$ (`undir_acyclic_iff_euler`; a forest is defined by the condition “every edge is a bridge”), and the equivalence of the three definitions of a tree (`tree_three_way_equivalence`) are in `src/combinatorics/HallMarriageGeneralAndRamsey34.v` (57 `Qed`). Machine-checked, 0 axioms.
[^3]: `laplacian_is_degree_minus_adjacency`, `laplacian_symmetric`, `laplacian_row_sum_zero` (in `src/stdlib/graph/GraphLaplacianGeneral.v`, 18 `Qed`)—for every finite graph; on the path of four vertices the same is computed explicitly (`graph_laplacian`, `L_row_sum_0`, `L_row_sum_1`, `L_row_sum_2`, `L_row_sum_3` in `src/stdlib/GraphLaplacian.v`, 12 `Qed`). Machine-checked, 0 axioms.
[^4]: `laplacian_energy` (the sum of the squares of the differences along the edges), `eigenvalues_are_nonnegative`, `zero_energy_is_constant_on_parts`, `connected_iff_only_constants` (in `src/stdlib/graph/GraphLaplacianGeneral.v`, 18 `Qed`). Machine-checked, 0 axioms.
[^5]: `src/stdlib/graph/SpectralEntropy.v` (12 `Qed`) and `src/stdlib/graph/GraphPropagator.v` (14 `Qed`): tables of values for several graphs and their comparison; `laplacian_mass_gap_connection` (in `src/stdlib/GraphLaplacian.v`, 12 `Qed`): the matrix entries from which the gap is composed on the path of four vertices. Reading the gap as a mass gap is a bridge to physics, not a theorem about a general graph. Machine-checked, 0 axioms.
[^6]: The discrete Forman curvature along the edges of an adjacency list is `forman_curvature` (in `src/physics/GraphCurvature.v`, 15 `Qed`); the sum of the angle defects of the five Platonic solids equals $4\pi$ (`tetra_defect`, `cube_defect`, `octa_defect`, `dodeca_defect`, `icosa_defect`), and the Euler characteristic of each equals $2$ (`platonic_euler`; in `src/geometry/DiscreteGaussBonnet.v`, 9 `Qed`). The graph zoo and the graph–physics synthesis (`src/stdlib/graph/GraphZoo.v`, 16 `Qed`; `src/stdlib/graph/GraphPhysicsSynthesis.v`, 7 `Qed`; the Anderson model `src/stdlib/graph/AndersonModel.v`, 17 `Qed`) gather the bridges to physics on chosen graphs. Machine-checked, 0 axioms.
[^7]: `reachability_on_infinite_paths_is_LPO` (in `src/stdlib/graph/GraphReachability.v`, 13 `Qed`). Machine-checked, 0 axioms: the equivalence with `LPO` is asserted; `LPO` itself is not assumed.

---

Part: [[17 Discrete Mathematics Probability Information|Part XVII. Discrete Mathematics, Probability, Information]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/17 Discrete Mathematics Probability Information/01 Combinatorics Process Counting|Chapter 1. Combinatorics: Process Counting]] · [[math/Volume/17 Discrete Mathematics Probability Information/03 Probability as an Operational Theory|Chapter 3. Probability as an Operational Theory]] →
