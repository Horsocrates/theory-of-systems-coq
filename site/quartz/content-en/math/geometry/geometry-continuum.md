---
title: "Geometry and the Continuum"
description: "Geometry › Geometry and the Continuum: The continuum in geometry and the price of axioms; Synthesis and the map of the boundaries of geometry."
translationOf: "math/geometry/geometry-continuum.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=a5c6f6c1b6" data-mc-css>

A topic of the branch [[math/geometry/index|Geometry]]: 2 subtopics. The text is assembled from sections of chapter 12.6 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#the-continuum-in-geometry-and-the-price-of-axioms" data-router-ignore data-no-popover="true">The continuum in geometry and the price of axioms</a><a href="#synthesis-and-the-map-of-the-boundaries-of-geometry" data-router-ignore data-no-popover="true">Synthesis and the map of the boundaries of geometry</a><a href="#err-analysis" data-router-ignore data-no-popover="true">E/R/R Analysis</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## The continuum in geometry and the price of axioms

### The Continuum Is the Price of Part X, Not a New Exclusion

*From the volume — [chapter 12.6, this section](<math/Volume/12 Geometry Manifolds Lie Groups/06 Synthesis and Map of Boundaries.md#the-continuum-is-the-price-of-part-x-not-a-new-exclusion>).*

The key point about the lower tier: it is *not a new* P4 exclusion but an *already named* price. The smooth manifold, the Lie algebra over $ℝ$, the analytic exponential, the continuous curvature tensor—all of them run up against one and the same thing: the *continuum*. And ToS has already analyzed the continuum in Part IV ($ℝ$ is a Cauchy process) and priced it in Part X (uncountability, the price of choice). Geometry adds no *new* barrier here; it inherits *the same* price.

Moreover, on closer inspection most of the “wall” *resolves*:

- the smooth manifold is not a wall but a *process* (a refining triangulation, 12.2): the continuum object becomes a never-completing tower of approximations, like $\overline{ℚ}$ in Part XI;
- the exponential $\exp\colon\g\to G$ is not a wall but the *rational replacement* by Cayley (12.4), which lands exactly on rational rotations;
- continuous curvature is not a wall but a *discrete defect* (12.2, 12.5), whose sum equals an integer topological invariant.

What remains is a narrow honest residue—the *smooth continuum limit* proper (the unique Euclidean geodesic, the continuous tensor, the analytic $\exp$, rotations by irrational angles). It is real, but it is *the same* continuum as in Part X, and Part XII introduces not a single *new* P4 exclusion—unlike, say, the Axiom of Choice in its completed-object form, which Part X directly rejects.

*The boundary of Part XII is the continuum, the same price as the one named in Parts IV and X, not a new exclusion. Much resolves into a process (the manifold), a rational replacement (Cayley), and a defect (curvature); only the smooth continuum limit remains.*

## Synthesis and the map of the boundaries of geometry

### What the Part Has Assembled

*From the volume — [chapter 12.6, this section](<math/Volume/12 Geometry Manifolds Lie Groups/06 Synthesis and Map of Boundaries.md#what-the-part-has-assembled>).*

Part XII has reread geometry through the same optics through which Part X reread set theory and Part XI algebra: it has changed the category of the primary objects and held to the finitely actual. Let us gather what has been covered.

- **12.1—geometry as a rational/lattice structure.** A point is a rational coordinate, a figure a locus under a rule (the Pythagorean tree, stereography, Diophantus’s chord), measure a finite quantity (Pick’s area, the shoelace formula). The edges are $\sqrt{}$-obstructions.
- **12.2—curvature as angular defect; manifold as process.** Curvature is a local defect ($\sum\delta/\pi=2\chi$), the manifold a refining triangulation; the circle is a monotone process of inscribed polygons without a last stage.
- **12.3—rotation groups over $ℚ$.** $\SO(2,ℚ)$ (the multiplicative norm), quaternions and the double cover $\SU(2)\to\SO(3)$, the crystallographic restriction ($1,2,3,4,6$).
- **12.4—the Lie algebra.** $\so(3)\cong\su(2)$ over $ℚ$ as $(ℚ^3,\times)$: the structure constants, the Jacobi identity; the exponential replaced by the rational Cayley map.
- **12.5—geodesics and gravity.** The geodesic is a role-extremal (the shortest discrete path / an orbit); curvature-defect expresses gravity (a geometric reading; the Regge action).

The unified formula of the part. *Within the P4 ontology of ToS* the substantive core of geometry is *a rational and lattice structure, discrete curvature-defect, symmetry groups and a Lie algebra over $ℚ$, and the manifold is a process* (a refining triangulation). All of this is finite rational data at every stage, and the geometric layer of ToS (`src/geometry/`) has been checked as 0-axiom.[^1]

*Geometry-in-ToS is a rational/lattice structure, curvature-defect, symmetry groups, and a Lie algebra over $ℚ$; the manifold is a process. Finitely actual and without axioms.*

### The Map of Boundaries of Part XII

*From the volume — [chapter 12.6, this section](<math/Volume/12 Geometry Manifolds Lie Groups/06 Synthesis and Map of Boundaries.md#the-map-of-boundaries-of-part-xii>).*

An honest boundary describes *the system itself*: what it encompasses and where it runs up against its edge. For Part XII there are two tiers.

| **Layer** | **Content** | **Price** |
|---|---|---|
| The system of ToS geometry *covers* (0 axioms) | rational/lattice geometry (incl. the shoelace formula and the basic cases of Pick); symmetry groups over $ℚ$—$\SO(2,ℚ)$, quaternions ${}+{}$ the double cover $\SU(2)\to\SO(3)$, the crystallographic restriction ($1,2,3,4,6$), finite subgroups; the Lie algebra $\so(3)\cong\su(2)$; curvature ${}={}$ angular defect (Descartes/Gauss–Bonnet, Forman, Regge); manifold ${}={}$ process (refinement / the circle as a limit / the projective limit); $\exp$ replaced by Cayley (2D and 3D); geodesics discretely (the shortest path; ISCO/Kepler orbits) | none |
| The *boundary* of the system ${}={}$ the continuum (role-limit) | the smooth manifold as a completed continuum; the Lie algebra over $ℝ$ and the analytic exponential; the continuous curvature tensor, the connection, and the Einstein equation; the continuous Gauss–Bonnet; the smooth Riemannian metric | continuum |

The upper tier is what the system *is*: finite rational geometry, 0 axioms. The lower is its *edge*: the smooth continuum. The main boundary of the lower tier is precisely the continuum; and the separate unfinished places of the upper layer (Pick’s theorem in full for arbitrary polygons, the full classification of regular lattice polygons, the general parametrization of the rational sphere) are a *work backlog* over $ℚ$, not a new kind of ontological exclusion.

*The map of boundaries of Part XII: the system covers rational geometry, curvature-defect, symmetry groups, the Lie algebra, and the process-manifold (0 axioms); the main boundary is the continuum as a role-limit, and separate unfinished results are a work backlog, not an exclusion.*

### Unity across the Volume

*From the volume — [chapter 12.6, this section](<math/Volume/12 Geometry Manifolds Lie Groups/06 Synthesis and Map of Boundaries.md#unity-across-the-volume>).*

Part XII is not a separate island—it joins what has already been covered at three points.

*One barrier, seen three times.* $\sqrt3$ and $\sqrt5$ surfaced in Part XII more than once: $\sqrt3$ rules out the equilateral triangle on $ℤ^2$ (12.1) and the rotation by $60^\circ$ as a rational point (12.3); $\sqrt5$ rules out the regular pentagon (12.1) and the fifth axis of symmetry (12.3). And in Part XI this is *the same* irreducible quadratic tier: $x^2+x-1=0$ with no rational root. Lattice geometry, symmetry, and the algebraic tier are one structure seen from three angles.

*One move, “object ${}\to{}$ process.”* A real number turned out to be a Cauchy process (Part IV), the algebraic closure an ascending tower (Part XI), and the manifold a refining triangulation (12.2). Each time, what the classical theory takes as a completed continuum object, ToS reads as a never-completing process. This is *one* move on three storeys of the volume.

*One identity, “defect ${}\to{}$ curvature ${}\to{}$ gravity.”* The angular defect (12.2) is curvature, and curvature in the geometric reading of general relativity expresses gravity (12.5); the sum of the defects is topology (Gauss–Bonnet). Geometry, topology, and gravity meet in one finite rational invariant.

*Part XII is one with the volume: the $\sqrt3/\sqrt5$ barrier (lattice/symmetry/algebra) is one; the move “object ${}\to{}$ process” ($ℝ$, $\overline{ℚ}$, the manifold) is one; the identity “defect ${}\to{}$ curvature ${}\to{}$ the geometric reading of gravity” is one.*

**Formalization of the subtopic:** [[math/db/src/gauge/SU2Group.v.md|SU2Group.v]] · [[math/db/src/geometry/CayleySO3.v.md|CayleySO3.v]] · [[math/db/src/geometry/DiscreteGaussBonnet.v.md|DiscreteGaussBonnet.v]] · [[math/db/src/geometry/DiscreteGeodesic.v.md|DiscreteGeodesic.v]] · [[math/db/src/geometry/LieAlgebraSO3.v.md|LieAlgebraSO3.v]] · [[math/db/src/geometry/ManifoldAsLimit.v.md|ManifoldAsLimit.v]] · [[math/db/src/geometry/QuaternionRotation.v.md|QuaternionRotation.v]] · [[math/db/src/geometry/RationalSO3.v.md|RationalSO3.v]] · [[math/db/src/gravity/GeodesicDeviation.v.md|GeodesicDeviation.v]] · [[math/db/src/process/ProcessGeodesic.v.md|ProcessGeodesic.v]] · [[math/db/src/process/ProcessRegge.v.md|ProcessRegge.v]] · [[math/db/src/projective/ProjectiveLimit.v.md|ProjectiveLimit.v]] · and 6 more in the [[math/db/geometry-continuum|formalization database]]

## E/R/R Analysis

The E/R/R analysis of chapter 12.6: this is its home topic — its subtopics take up most of the chapter.

### E/R/R Analysis of the Part (chapter 12.6)

*From the volume — [chapter 12.6, this section](<math/Volume/12 Geometry Manifolds Lie Groups/06 Synthesis and Map of Boundaries.md#err-analysis-of-the-part>).*

Let us assemble the whole of Part XII in the generating order.

| **Layer** | **Content** |
|---|---|
| *Rules* (L5) | the defining equations of figures and Pick’s formula; the defect $2\pi-\sum\alpha$ and Gauss–Bonnet $\sum\delta=2\pi\chi$; the multiplicative norm (two/four squares) and the group axioms; the bracket $[e_i,e_j]=\varepsilon_{ijk}e_k$ with Jacobi; Cayley $(I-K)(I+K)^{-1}$; the extremal of a path (the triangle inequality); the Regge action |
| *Roles* (L4) | figure ${}={}$ locus under a rule; curvature ${}={}$ role-measure (defect); manifold ${}={}$ the role-limit of a refining process; rotation group ${}={}$ role-symmetry; Lie algebra ${}={}$ role-infinitesimal; geodesic ${}={}$ role-extremal; gravity ${}={}$ the role of curvature-defect |
| *Elements* (L1${}+{}$P4) | finite data over $ℚ$: coordinates, lattice points, defects in units of $\pi$, rational points/quaternions/rotation matrices, structure constants, Cayley numerators, discrete paths; the smooth manifold, the continuous curvature tensor, and the analytic $\exp$ over $ℝ$ are *not* Elements |

**Diagnosis of the part.** The root error that Part XII removes is the reification of *the smooth manifold, the continuous Lie group, and the curvature tensor as completed continuum objects*. ToS returns them to their category: geometry is a rational structure, curvature a defect, symmetry a concrete group, the Lie algebra an infinitesimal rule, the manifold a process; the smooth continuum is a role-limit.

*The whole of Part XII is one optics: rules (equations, defect, norm, bracket, Cayley, extremal), roles (locus, measure, symmetry, infinitesimal, limit), and Elements (finite rational data); the smooth continuum is a role-limit, not an Element.*

## Formalization of the Topic

28 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/geometry-continuum|formalization database]].

[[math/db/src/algebra/NormTowerUnits.v.md|NormTowerUnits.v]] · [[math/db/src/algebra/RadicalTower.v.md|RadicalTower.v]] · [[math/db/src/gauge/SU2Group.v.md|SU2Group.v]] · [[math/db/src/geometry/CayleySO3.v.md|CayleySO3.v]] · [[math/db/src/geometry/DiscreteGaussBonnet.v.md|DiscreteGaussBonnet.v]] · [[math/db/src/geometry/DiscreteGeodesic.v.md|DiscreteGeodesic.v]] · [[math/db/src/geometry/LieAlgebraSO3.v.md|LieAlgebraSO3.v]] · [[math/db/src/geometry/ManifoldAsLimit.v.md|ManifoldAsLimit.v]] · [[math/db/src/geometry/QuaternionRotation.v.md|QuaternionRotation.v]] · [[math/db/src/geometry/RationalSO3.v.md|RationalSO3.v]] · [[math/db/src/gravity/GeodesicDeviation.v.md|GeodesicDeviation.v]] · [[math/db/src/physics/GraphCurvature.v.md|GraphCurvature.v]] · [[math/db/src/process/ProcessCore.v.md|ProcessCore.v]] · [[math/db/src/process/ProcessGeodesic.v.md|ProcessGeodesic.v]] · [[math/db/src/process/ProcessRegge.v.md|ProcessRegge.v]] · [[math/db/src/projective/ProjectiveLimit.v.md|ProjectiveLimit.v]] · [[math/db/src/projective/ProjectiveSystem.v.md|ProjectiveSystem.v]] · [[math/db/src/stdlib/ConicDuality.v.md|ConicDuality.v]] · [[math/db/src/stdlib/CrystallographicOrders.v.md|CrystallographicOrders.v]] · [[math/db/src/stdlib/CrystallographicRestriction.v.md|CrystallographicRestriction.v]] · [[math/db/src/stdlib/LatticeEquilateral.v.md|LatticeEquilateral.v]] · [[math/db/src/stdlib/PickTheorem.v.md|PickTheorem.v]] · [[math/db/src/stdlib/ProcessManifold.v.md|ProcessManifold.v]] · [[math/db/src/stdlib/PythagoreanTree.v.md|PythagoreanTree.v]] · [[math/db/src/stdlib/RationalQuaternions.v.md|RationalQuaternions.v]] · [[math/db/src/stdlib/RationalRotationGroup.v.md|RationalRotationGroup.v]] · [[math/db/src/stdlib/RationalSphere.v.md|RationalSphere.v]] · [[math/db/src/stdlib/SimplicialHomology.v.md|SimplicialHomology.v]]

<script src="/math/db/assets/math-cards.js?v=4c7eb58b5b" data-mc-boot></script>

---

[^1]: The geometric layer of ToS: `LieAlgebraSO3.v` (`jacobi`), `QuaternionRotation.v` (`double_cover`), `CayleySO3.v` (`cay_orthogonal_scaled`), `RationalSO3.v`, `DiscreteGaussBonnet.v` (`total_defect_pi`), `ManifoldAsLimit.v` (`no_maximal_stage`, `manifold_is_a_process`), `DiscreteGeodesic.v` (`plen_ge`)—“Closed under the global context” (0 axioms) by `Print Assumptions`. They rest on the existing corpus: `RationalRotationGroup`, `RationalQuaternions`, `SU2Group`, `CrystallographicRestriction`, `PickTheorem`, `ProcessManifold`, `SimplicialHomology`, `ProcessRegge`, `ProcessGeodesic`, `GeodesicDeviation` (their status is given separately by their headers/`Print Assumptions`).
