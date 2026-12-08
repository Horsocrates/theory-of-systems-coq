---
title: "Differential Geometry"
description: "Geometry › Differential Geometry: Curvature as angular defect; The Gauss–Bonnet theorem; A manifold as a process; The geodesic as a role-extremal; Geodesic deviation and tides; Regge curvature: discrete gravity."
translationOf: "math/geometry/differential-geometry.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=ff19423258" data-mc-css>

A topic of the branch [[math/geometry/index|Geometry]]: 6 subtopics. The text is assembled from sections of chapters 12.2 and 12.5 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#curvature-as-angular-defect" data-router-ignore data-no-popover="true">Curvature as angular defect</a><a href="#the-gaussbonnet-theorem" data-router-ignore data-no-popover="true">The Gauss–Bonnet theorem</a><a href="#a-manifold-as-a-process" data-router-ignore data-no-popover="true">A manifold as a process</a><a href="#the-geodesic-as-a-role-extremal" data-router-ignore data-no-popover="true">The geodesic as a role-extremal</a><a href="#geodesic-deviation-and-tides" data-router-ignore data-no-popover="true">Geodesic deviation and tides</a><a href="#regge-curvature-discrete-gravity" data-router-ignore data-no-popover="true">Regge curvature: discrete gravity</a><a href="#err-analysis" data-router-ignore data-no-popover="true">E/R/R Analysis</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## Curvature as angular defect

*From the volume — [chapter 12.2, this section](<math/Volume/12 Geometry Manifolds Lie Groups/02 Curvature as Angular Defect Manifold as Process.md#curvature-as-angular-defect>).*

Take a vertex of a polyhedron at which $m$ faces with interior angles $\alpha$ meet. If the neighborhood were flat, the angles would add up to a full turn, $2\pi$. The *angular defect*

$$
\delta \;=\; 2\pi - \sum_{\text{faces at the vertex}} \alpha
$$

measures how *non-flat* the vertex is—and this is precisely curvature concentrated at a point (Regge’s idea). In this layer curvature is presented not as a smeared-out continuous field but as *localized* at the vertices and *discrete*; the continuous tensor is its smooth role-limit.

The observation decisive for ToS: *in units of $\pi$ the defect is rational*. The interior angles of regular faces are rational multiples of $\pi$ (the triangle $\pi/3$, the square $\pi/2$, the pentagon $3\pi/5$), and therefore

$$
\frac{\delta}{\pi} \;=\; 2 - m\cdot\frac{\alpha}{\pi} \;\in\; ℚ .
$$

The magnitude of the angle itself, through $\arccos$, is a role-limit; but *the defect divided by* $\pi$ is a finite rational number, the Element side of curvature. For the tetrahedron, $3$ triangles meet at each of the $4$ vertices, and $\delta/\pi = 2 - 3\cdot\tfrac13 = 1$; for the cube, $2 - 3\cdot\tfrac12 = \tfrac12$; and so on for all five regular solids.[^1]

Curvature-defect also has a purely *combinatorial* face—discrete Ricci curvature on a graph. The Forman curvature of an edge $e=(u,v)$ is assembled from the degrees of its endpoints and their common neighbors; on a chain it is zero (flat), on a triangle and on a complete graph it is positive.[^2] In both cases curvature is a *rule* over finite data (angles, degrees), not a continuous field.

*Curvature is localized and discrete: the angular defect $\delta=2\pi-\sum\alpha$ (Regge) or Forman’s combinatorial Ricci curvature. In units of $\pi$ the defect is rational—the Element side; the angle itself, through $\arccos$, is a role-limit.*

**Formalization of the subtopic:** [[math/db/src/geometry/DiscreteGaussBonnet.v.md|DiscreteGaussBonnet.v]] · [[math/db/src/physics/GraphCurvature.v.md|GraphCurvature.v]]

## The Gauss–Bonnet theorem

### Gauss–Bonnet: Defect Equals Topology

*From the volume — [chapter 12.2, this section](<math/Volume/12 Geometry Manifolds Lie Groups/02 Curvature as Angular Defect Manifold as Process.md#gaussbonnet-defect-equals-topology>).*

Local defects add up to a *global invariant*. Descartes’s theorem (the discrete Gauss–Bonnet) states: the sum of the angular defects over all vertices of a closed polyhedron equals $4\pi$—that is, $2\pi\cdot\chi$ with the Euler characteristic $\chi=V-E+F=2$ for spherical topology. In units of $\pi$ this is

$$
\sum_v \frac{\delta_v}{\pi} \;=\; 2\chi .
$$

For all five Platonic solids the left-hand side equals $4$, and $\chi=2$—and the equality holds identically.[^3] What is essential is this: *a rational sum of defects equals an integer topological invariant*—and this equality does not depend on the (role-limit) value of $\pi$ itself. Curvature on the Element side (rational, in units of $\pi$) *is* topology (the integer $2\chi$).[^4]

The same invariant also has a smooth-simplicial face: a chain complex with boundary $\partial$, the Betti numbers, the Euler characteristic obtained from them, and the Gauss–Bonnet form $\sum\delta=4\pi\chi$.[^5] The two records meet in topology: the *global sum* of discrete defects and the smooth *integral* of the total curvature have one and the same topological invariant $2\chi$. A local discrete defect is not equal to the smooth tensor field at a point—what coincides is precisely the global total curvature.

*The sum of the angular defects ${}={}2\pi\chi$ (Descartes/Gauss–Bonnet): rational (in units of $\pi$) curvature equals the integer topological invariant $2\chi$, independently of the value of $\pi$. The global invariants of discrete and smooth curvature coincide (both ${}={}2\chi$).*

**Formalization of the subtopic:** [[math/db/src/foundation/EulerCharProtectedInteger.v.md|EulerCharProtectedInteger.v]] · [[math/db/src/geometry/DiscreteGaussBonnet.v.md|DiscreteGaussBonnet.v]] · [[math/db/src/stdlib/SimplicialHomology.v.md|SimplicialHomology.v]]

## A manifold as a process

*From the volume — [chapter 12.2, this section](<math/Volume/12 Geometry Manifolds Lie Groups/02 Curvature as Angular Defect Manifold as Process.md#manifold-as-process>).*

Now to the heart of the chapter. What is the *manifold* itself? The classical answer: a smooth body, given in its entirety, with a continuous map of curvature. ToS answers otherwise: a manifold is a *process* of refining triangulation—a sequence of piecewise-flat approximations for which the smooth body is only a *role-limit*.

The most transparent case is the circle. It need not be taken as a ready continuum; it can be *generated* by inscribed rational polygons. The inscribed square with vertices $(\pm1,0),(0,\pm1)$ has area $2$; the rational $12$-gon with vertices $(\pm1,0),(0,\pm1),(\pm\tfrac35,\pm\tfrac45),(\pm\tfrac45,\pm\tfrac35)$ has area $74/25=2.96$. The area *strictly increases* under refinement and stays bounded above by the area of the circumscribed square $[-1,1]^2$, equal to $4$. This is a *monotone bounded rational process* $ℕ\toℚ$, and its limit—the area of the unit disk, $\pi$—*is reached by no finite stage*.[^6]

This is what the flagship rethinking consists in. *“The circle” is the name of a process, not of a completed object.* Each stage is finite rational data (a list of vertices, a rational area); the totality is a monotone bounded process with the limit $\pi$, which is not among the stages. This is literally the same move as $ℝ=$ Cauchy process (Part IV) and $\overline{ℚ}=$ ascending tower (Part XI): what the classical theory reifies into a ready continuum, ToS holds as a never-completing process of approximation.

The same image works in higher dimension and abstractly. A *process-manifold* is a sequence of nested triangulations with a refining mesh, along which the *curvature stabilizes* as the refinement proceeds; the flat and spherical manifolds are described as such processes.[^7] And the general form of “the continuum as the limit of stages” is the *projective limit*: a tower with projections and compatible threads over it, Cauchy stage by stage.[^8] The smooth manifold is the role-limit of this tower, not its maximal rung (there is none), exactly as $\overline{ℚ}$ is the limit of the tower of extensions.

*A manifold is a process of refining triangulation, not a ready continuum. The circle is a monotone bounded process of inscribed rational polygons without a last stage; its area $\pi$ is a role-limit. The same move as $ℝ=$ process and $\overline{ℚ}=$ tower.*

**Formalization of the subtopic:** [[math/db/src/geometry/ManifoldAsLimit.v.md|ManifoldAsLimit.v]] · [[math/db/src/projective/ProjectiveLimit.v.md|ProjectiveLimit.v]] · [[math/db/src/projective/ProjectiveSystem.v.md|ProjectiveSystem.v]] · [[math/db/src/stdlib/ProcessManifold.v.md|ProcessManifold.v]]

## The geodesic as a role-extremal

*From the volume — [chapter 12.5, this section](<math/Volume/12 Geometry Manifolds Lie Groups/05 Geodesics and Gravity Discretely.md#the-geodesic-as-a-role-extremal>).*

A geodesic is an *extremal*: the shortest (or straightest) path between points. ToS holds it *discretely*, and it has two faces.

*The first is the shortest discrete path.* A path is a finite list of rational points; its length is the sum of the distances (rational, in the $\ell^1$ metric, without roots). Then it is provable that *every* path is at least as long as the straight distance between its endpoints, that the two-point path (the one-step realization of the distance) *attains* this minimum, and that inserting a point *on* a segment does not change the length. The proved finite core is precisely this *minimality* and *invariance under refinement*; “the limit of discrete paths” is a role-reading of this core (in $\ell^1$ the minimum is attained already at every finite stage).[^9] Straightness ceases to be a differential condition and becomes a *rule*: the triangle inequality rules out any shortcut by way of a detour.

*The second is the rational orbital extremal.* A geodesic in a gravitational field is an orbit, an extremal of the effective potential. ToS computes it over $ℚ$ on concrete examples: the effective potential, the radius of the innermost stable circular orbit (ISCO), Kepler’s law $T^2/r^3$—all in rational quantities.[^10] Both faces are one role: a geodesic is an *extremal*, realized over $ℚ$ as the shortest discrete path or as a rational orbit, not as the solution of a continuum equation.

*A geodesic is a role-extremal: the shortest discrete path (every path $\geq$ the straight one, invariance under refinement—the limit of discrete paths) or a rational orbit (ISCO, Kepler $T^2/r^3$). Straightness is a rule (the triangle inequality), not a differential condition.*

**Formalization of the subtopic:** [[math/db/src/geometry/DiscreteGeodesic.v.md|DiscreteGeodesic.v]] · [[math/db/src/process/ProcessGeodesic.v.md|ProcessGeodesic.v]]

## Geodesic deviation and tides

### Deviation and Tides: Curvature as Force

*From the volume — [chapter 12.5, this section](<math/Volume/12 Geometry Manifolds Lie Groups/05 Geodesics and Gravity Discretely.md#deviation-and-tides-curvature-as-force>).*

How does a geodesic “know” about curvature? From *deviation*: two neighboring geodesics in a curved space approach or diverge, and the rate of their divergence *is* curvature. This is the geometric name of the *tidal force*: gravity is felt not as an absolute acceleration (free fall removes it—the equivalence principle) but as the *relative* acceleration of neighboring paths.

ToS holds this too discretely and rationally. On a flat patch neighboring paths do not deviate (zero deviation); curvature changes their relative length—in the rational model of the file this is expressed as shortening (a closed path in curvature is shorter than a flat one); locally, free fall is indistinguishable from inertia (the equivalence principle); and the difference of curvature at the source and at the receiver gives the *gravitational redshift*—all in finite rational quantities.[^11] Curvature is not an independent force on top of geometry but a *rule of deviation* of paths; in this geometric P4 frame, “the force of gravity” is read first of all as a role of divergence, not as a primary Newtonian force field.

*Curvature is felt as geodesic deviation (tides): on a plane there is no divergence, curvature shortens, a fall is locally indistinguishable from inertia, the difference of curvature gives the redshift. The force of gravity is a geometric role of the divergence of paths, not an independent Newtonian force.*

**Formalization of the subtopic:** [[math/db/src/gravity/GeodesicDeviation.v.md|GeodesicDeviation.v]]

## Regge curvature: discrete gravity

### Regge Curvature as Discrete Gravity

*From the volume — [chapter 12.5, this section](<math/Volume/12 Geometry Manifolds Lie Groups/05 Geodesics and Gravity Discretely.md#regge-curvature-as-discrete-gravity>).*

Let us gather the thread together. Curvature in ToS (12.2) is an *angular defect*; gravity is curvature; therefore *gravity is an angular defect*. This thesis is formalized by the Regge calculus. On a triangulated space each “hinge” carries a defect $\delta$, and the gravitational *action* is the sum of the defects weighted by the areas of the hinges,

$$
S_{\text{Regge}} \;=\; \sum_{\text{hinges}} \delta \cdot (\text{area}),
$$

—the discrete analogue of the Einstein–Hilbert action $\int R \sqrt{g}$. A flat lattice has zero defect and zero action; curving gives a nonzero rational defect.[^12] Thus gravity over $ℚ$ is presented *as geometry*: a rational defect on the hinges, whose variation gives the discrete field equation.

Here the geometric thread of Part XII joins physics—and here, too, runs the boundary of the volume. The *dynamics* of gravity (evolution, solutions, observables) is developed by physics; for Part XII only the *geometric identity* matters: curvature-defect *is* gravity, and it is finite and rational at every stage. The continuous Einstein equation for a smooth tensor is a role-limit (12.6).

*Gravity ${}={}$ curvature-defect: the Regge action $\sum\delta\cdot$ area is the discrete Einstein–Hilbert, flat ${}\Rightarrow{}$ zero. The geometric identity is finite and rational; the dynamics is the subject of physics, and the continuous Einstein equation is a role-limit.*

**Formalization of the subtopic:** [[math/db/src/process/ProcessDiscreteEinstein.v.md|ProcessDiscreteEinstein.v]] · [[math/db/src/process/ProcessRegge.v.md|ProcessRegge.v]] · [[math/db/src/process/ProcessReggeVariation.v.md|ProcessReggeVariation.v]]

## E/R/R Analysis

The E/R/R analysis of chapters 12.2 and 12.5: this is their home topic — its subtopics take up most of the chapter.

### E/R/R Analysis (chapter 12.2)

*From the volume — [chapter 12.2, this section](<math/Volume/12 Geometry Manifolds Lie Groups/02 Curvature as Angular Defect Manifold as Process.md#err-analysis>).*

Let us assemble the structure of the chapter in the generating order.

| **Layer** | **Content** |
|---|---|
| *Rules* (L5) | the defect $\delta=2\pi-\sum\alpha$ (Regge’s rule); Gauss–Bonnet $\sum\delta=2\pi\chi$ (Descartes); the rule of refinement (inscribed polygons, nested triangulations); $\partial^2=0$ (the chain complex); Forman curvature as a rule on a graph |
| *Roles* (L4) | curvature ${}={}$ role-measure (angular defect); manifold ${}={}$ the role-limit of a refining process; “smoothness” ${}={}$ a process, not an object; $\chi={}$ topological role-invariant; “circle” ${}={}$ the name of a process |
| *Elements* (L1${}+{}$P4) | at each stage, finite data: the numbers $V,E,F$; defects in units of $\pi$ (rational); lists of polygon vertices and their rational areas; degrees of graph vertices; the smooth manifold and the continuous curvature tensor as objects are *not* Elements |

**Well-formedness.** Curvature is well-formed as a defect: the sum of the defects equals the integer invariant $2\chi$ (Gauss–Bonnet). The process-manifold is well-formed: refinement is monotone, bounded, and stabilizes curvature. Each component falls into exactly one E/R/R category.

**What it yields.** Curvature is a rational defect (in units of $\pi$) equal to the integer $2\chi$. The manifold is a concrete monotone process (the circle from polygons), 0 axioms, plus the abstract process-manifold and projective limit.

**Diagnosis.** The root error that the chapter removes is the reification of *curvature as a continuous tensor* and of *the manifold as a ready smooth body*. ToS returns them to their category: curvature is a defect (a rule-measure), the manifold is a process (a role-limit).

**Honest boundaries.** The smooth manifold as a completed continuum, the continuous curvature tensor and the connection, the Riemannian metric are role-limits (the continuum price of Part X). The full map is in 12.6.

*Curvature is a defect (a rule-measure) equal to topology; a manifold is a process (a role-limit). The Element side is rational defects and finite stages; the smooth tensor and the completed continuum are role-limits.*

### E/R/R Analysis (chapter 12.5)

*From the volume — [chapter 12.5, this section](<math/Volume/12 Geometry Manifolds Lie Groups/05 Geodesics and Gravity Discretely.md#err-analysis>).*

Let us assemble the structure of the chapter in the generating order.

| **Layer** | **Content** |
|---|---|
| *Rules* (L5) | geodesic ${}={}$ the rule of the extremal (the triangle inequality; the shortest path); the orbital extremal (the effective potential); the deviation of neighboring paths ${}={}$ curvature; the Regge action $\sum\delta\cdot$ area ${}={}$ the discrete Einstein–Hilbert |
| *Roles* (L4) | geodesic ${}={}$ role-extremal (the limit of discrete paths); gravity ${}={}$ the role of curvature-defect; tides ${}={}$ the role of deviation; “the force of gravity” ${}={}$ the role of the divergence of paths |
| *Elements* (L1${}+{}$P4) | finite data over $ℚ$: lists of path points and their $\ell^1$ lengths; rational ISCO/Kepler/free fall; Regge defects (in units of $\pi$) and the areas of the hinges; the smooth geodesic equation and the continuous Einstein equation over $ℝ$ are *not* Elements |

**Well-formedness.** The geodesic is well-formed as an extremal: every path $\geq$ the straight one (the triangle inequality), the straight path attains the minimum, and refinement does not change it. Gravity is well-formed as a defect: a flat lattice ${}\Rightarrow{}$ zero Regge action.

**What it yields.** The geodesic: the shortest discrete path (0 axioms) and a rational orbit (ISCO, Kepler); deviation: curvature as tides (shortening, redshift, equivalence); Regge: gravity as a defect ($\sum\delta\cdot$ area ${}={}$ the discrete Einstein–Hilbert).

**Diagnosis.** The root error is the reification of *the geodesic as the solution of a continuum equation* and of *gravity as a continuous tensor field*. ToS returns them to their category: the geodesic is a role-extremal (the rule of the shortest path), gravity is curvature-defect (a rule).

**Honest boundaries.** The smooth geodesic equation, parallel transport and the connection, and the continuous Einstein equation over $ℝ$ are role-limits (the continuum price of Part X). The dynamics of gravity belongs to physics. The full map is in 12.6.

*The geodesic is a role-extremal (the shortest path ${}+{}$ the orbit), curvature is felt as deviation (tides), gravity ${}={}$ the Regge defect. The Element side is finite and rational; the smooth equations and the dynamics are role-limits and the subject of physics.*

## Formalization of the Topic

14 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/differential-geometry|formalization database]].

[[math/db/src/foundation/EulerCharProtectedInteger.v.md|EulerCharProtectedInteger.v]] · [[math/db/src/geometry/DiscreteGaussBonnet.v.md|DiscreteGaussBonnet.v]] · [[math/db/src/geometry/DiscreteGeodesic.v.md|DiscreteGeodesic.v]] · [[math/db/src/geometry/ManifoldAsLimit.v.md|ManifoldAsLimit.v]] · [[math/db/src/gravity/GeodesicDeviation.v.md|GeodesicDeviation.v]] · [[math/db/src/physics/GraphCurvature.v.md|GraphCurvature.v]] · [[math/db/src/process/ProcessDiscreteEinstein.v.md|ProcessDiscreteEinstein.v]] · [[math/db/src/process/ProcessGeodesic.v.md|ProcessGeodesic.v]] · [[math/db/src/process/ProcessRegge.v.md|ProcessRegge.v]] · [[math/db/src/process/ProcessReggeVariation.v.md|ProcessReggeVariation.v]] · [[math/db/src/projective/ProjectiveLimit.v.md|ProjectiveLimit.v]] · [[math/db/src/projective/ProjectiveSystem.v.md|ProjectiveSystem.v]] · [[math/db/src/stdlib/ProcessManifold.v.md|ProcessManifold.v]] · [[math/db/src/stdlib/SimplicialHomology.v.md|SimplicialHomology.v]]

<script src="/math/db/assets/math-cards.js?v=e361d79dfb" data-mc-boot></script>

---

[^1]: `DiscreteGaussBonnet.v`: `vertex_defect_pi`${}=2-m\cdot a$ and `total_defect_pi`; `tetra_defect`, `cube_defect`, `octa_defect`, `dodeca_defect`, `icosa_defect`—the sum of the defects of each solid equals $4$ (in units of $\pi$). Machine-checked, 0 axioms.
[^2]: `GraphCurvature.v`: `forman_curvature` $=4-\deg u-\deg v+3 |\text{common neighbors}|$; `chain_flat` (the chain is flat), positive curvature on a triangle and on a complete graph.
[^3]: `DiscreteGaussBonnet.v`: `platonic_euler` ($\chi=2$ for the tetrahedron/cube/octahedron/dodecahedron/icosahedron), `gauss_bonnet_general` (if $\sum\delta/\pi=4$ and $\chi=2$, then $\sum\delta/\pi=2\chi$), and `gauss_bonnet_tetra`.
[^4]: `foundation/EulerCharProtectedInteger.v` (4 Qed, 0 axioms): the Euler characteristic is a *protected integer*, reached by four independent paths ($\chi(S^2)=2$—`sphere_chi_four_ways`; the torus $\chi=0$—`torus_chi_zero`; all Platonic solids $\chi=2$—`all_platonic_chi_2`; the capstone `euler_char_protected_integer`). An observation about the stability of an integer invariant, not a new theorem; machine-checked, 0 axioms.
[^5]: `SimplicialHomology.v`: `triangle_boundary_verified` ($\partial^2=0$), the Betti numbers (`betti_S2/T2/g2`), $\chi$ through the Betti numbers (`euler_from_betti`, `euler_S2`${}=2$), and Gauss–Bonnet $\sum\delta=4\pi\chi$ (`gauss_bonnet_predict`). This is a smooth-topological record of the same invariant; the Element form “$\sum\delta/\pi=2\chi$ for the Platonic solids” is in `DiscreteGaussBonnet.v`.
[^6]: `ManifoldAsLimit.v` (0 axioms): `shoelace` (rational area from the vertices), `square_area`${}=2$, `dodeca_area`${}=74/25$, `refinement_grows_area` (refinement strictly increases the area), `approx` (a strictly increasing bounded process), and `no_maximal_stage` (there is no last stage), the capstone `manifold_is_a_process`.
[^7]: `ProcessManifold.v`: the record `ProcessManifold` (vertices, edges, edge length, the defect at stage $K$), `pm_refining`, `pm_curvature_stable`; the flat and spherical manifolds as processes.
[^8]: `ProjectiveSystem.v`/`ProjectiveLimit.v`: the projective system `ProjSys` with projections, a compatible element as a thread, the stagewise Cauchy property (the metric projective limit).
[^9]: `DiscreteGeodesic.v` (0 axioms): `d1_triangle` (the triangle inequality—the rule of the geodesic), `plen_ge` (every path $\geq$ the straight distance), `straight_is_shortest` (the straight path is the shortest), `geodesic_insert` (invariance under refinement). The $\ell^1$ metric is chosen because it is rational; in it geodesics are not unique (any monotone “staircase”)—an honest peculiarity, and the Euclidean geodesic is a continuum role-limit.
[^10]: `ProcessGeodesic.v`: `effective_potential`, `isco_radius` (the innermost stable orbit—radius $30$ in Schwarzschild units with $M{=}5$), `kepler_T_sq_over_r3` and `kepler_ratio` ($T^2/r^3$ as a rational ratio), `freefall_velocity_sq` (the free-fall velocity at different shells).
[^11]: `gravity/GeodesicDeviation.v`: `metric_deviation` and `curvature_shortens` (in the model of the file, curvature shortens the model length), `zero_deviation_flat` (on a plane there is no deviation), `equivalence_principle_local` (the local indistinguishability of a fall from inertia), `gravitational_redshift` (the frequency shift from the difference of curvature).
[^12]: `ProcessRegge.v`: `deficit_angle` (the valence defect; `deficit_flat`${}=0$ at valence $6$, positive at a smaller one), `Record ReggeLattice`, `regge_action` ($\sum\delta\cdot$ area), `flat_lattice_zero_action`, and the capstone `regge_is_discrete_gr` (Regge as the discrete geometric analogue of the Einstein–Hilbert action; the dynamics is the subject of physics). The discrete variational reading of the field equation is `process/ProcessDiscreteEinstein.v`.
