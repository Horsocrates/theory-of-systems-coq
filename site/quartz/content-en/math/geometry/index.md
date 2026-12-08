---
title: "Geometry"
description: "A branch of the section Mathematics: Rational Geometry, Compass-and-Straightedge Constructions, Differential Geometry, Lie Groups and Lie Algebras, Geometry and the Continuum."
translationOf: "math/geometry/index.md"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=a5c6f6c1b6" data-mc-css>

A branch of mathematics in the section [[math/index|Mathematics]]: 5 topics, 18 subtopics. The subtopics are drawn from the chapters XI.3, XII.1–XII.6 of the volume; each comes with its places in the volume and the formalization files these places cite.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#rational-geometry" data-router-ignore data-no-popover="true">Rational Geometry</a><a href="#compass-and-straightedge-constructions" data-router-ignore data-no-popover="true">Compass-and-Straightedge Constructions</a><a href="#differential-geometry" data-router-ignore data-no-popover="true">Differential Geometry</a><a href="#lie-groups-and-lie-algebras" data-router-ignore data-no-popover="true">Lie Groups and Lie Algebras</a><a href="#geometry-and-the-continuum" data-router-ignore data-no-popover="true">Geometry and the Continuum</a><a href="#how-the-branch-is-assembled" data-router-ignore data-no-popover="true">How the Branch Is Assembled</a></div></nav>

## Rational Geometry

**[Text of the topic →](<math/geometry/rational-geometry.md>)** the sections of the volume for this topic in full, with footnotes and formalization.

| Subtopic | In the volume | Formalization |
|---|---|---|
| **[Points and figures in rational coordinates](<math/geometry/rational-geometry.md#points-and-figures-in-rational-coordinates>)** | **XII.1** [Point and Figure: Geometry from Rational Coordinates](<math/Volume/12 Geometry Manifolds Lie Groups/01 Geometry as Rational and Lattice Structure.md#point-and-figure-geometry-from-rational-coordinates>) | [[math/db/src/stdlib/ConicDuality.v.md\|ConicDuality.v]], [[math/db/src/stdlib/PythagoreanTree.v.md\|PythagoreanTree.v]], [[math/db/src/stdlib/RationalSphere.v.md\|RationalSphere.v]] |
| **[Root obstructions: where the rational runs out](<math/geometry/rational-geometry.md#root-obstructions-where-the-rational-runs-out>)** | **XII.1** [Where the Rational Reaches Its Edge: √-Obstructions](<math/Volume/12 Geometry Manifolds Lie Groups/01 Geometry as Rational and Lattice Structure.md#where-the-rational-reaches-its-edge-sqrtphantomx-obstructions>) | [[math/db/src/stdlib/EisensteinTriples.v.md\|EisensteinTriples.v]], [[math/db/src/stdlib/LatticeEquilateral.v.md\|LatticeEquilateral.v]], [[math/db/src/stdlib/LatticePolygons.v.md\|LatticePolygons.v]] |
| **[Lattices and Pick's formula](<math/geometry/rational-geometry.md#lattices-and-picks-formula>)** | **XII.1** [The Lattice and Integer Measure: Pick’s Area](<math/Volume/12 Geometry Manifolds Lie Groups/01 Geometry as Rational and Lattice Structure.md#the-lattice-and-integer-measure-picks-area>) | [[math/db/src/stdlib/PickTheorem.v.md\|PickTheorem.v]] |

All the files the volume assigns to the topic are in the [[math/db/rational-geometry|formalization database]].

## Compass-and-Straightedge Constructions

**[Text of the topic →](<math/geometry/constructions.md>)** the sections of the volume for this topic in full, with footnotes and formalization.

| Subtopic | In the volume | Formalization |
|---|---|---|
| **[Constructibility as reachability by degree 2](<math/geometry/constructions.md#constructibility-as-reachability-by-degree-2>)** | **XI.3** [Constructibility as Reachability by Degree 2](<math/Volume/11 Algebra Fields Galois/03 Constructibility as Reachability by Degree 2 Greek Impossibilities.md#constructibility-as-reachability-by-degree-2>) | [[math/db/src/algebra/QuadraticTower.v.md\|QuadraticTower.v]], [[math/db/src/stdlib/ConstructiblePolygons.v.md\|ConstructiblePolygons.v]], [[math/db/src/stdlib/qphysics/CyclotomicQ.v.md\|CyclotomicQ.v]] |
| **[The Greek construction problems](<math/geometry/constructions.md#the-greek-construction-problems>)** | **XI.3** [The Greek Impossibilities as Theorems about the Tier](<math/Volume/11 Algebra Fields Galois/03 Constructibility as Reachability by Degree 2 Greek Impossibilities.md#the-greek-impossibilities-as-theorems-about-the-tier>) | [[math/db/src/algebra/FieldCbrt2.v.md\|FieldCbrt2.v]], [[math/db/src/algebra/IrreducibilityQ.v.md\|IrreducibilityQ.v]], [[math/db/src/algebra/QuadraticTower.v.md\|QuadraticTower.v]], [[math/db/src/foundation/H1AlgebraicDecider.v.md\|H1AlgebraicDecider.v]], [[math/db/src/foundation/H1AlgebraicElement.v.md\|H1AlgebraicElement.v]], [[math/db/src/foundation/MonicRationalRoot.v.md\|MonicRationalRoot.v]], [[math/db/src/stdlib/AngleTrisection.v.md\|AngleTrisection.v]], [[math/db/src/stdlib/CubicRoleLimit.v.md\|CubicRoleLimit.v]] |

All the files the volume assigns to the topic are in the [[math/db/constructions|formalization database]].

## Differential Geometry

**[Text of the topic →](<math/geometry/differential-geometry.md>)** the sections of the volume for this topic in full, with footnotes and formalization.

| Subtopic | In the volume | Formalization |
|---|---|---|
| **[Curvature as angular defect](<math/geometry/differential-geometry.md#curvature-as-angular-defect>)** | **XII.2** [Curvature as Angular Defect](<math/Volume/12 Geometry Manifolds Lie Groups/02 Curvature as Angular Defect Manifold as Process.md#curvature-as-angular-defect>) | [[math/db/src/geometry/DiscreteGaussBonnet.v.md\|DiscreteGaussBonnet.v]], [[math/db/src/physics/GraphCurvature.v.md\|GraphCurvature.v]] |
| **[The Gauss–Bonnet theorem](<math/geometry/differential-geometry.md#the-gaussbonnet-theorem>)** | **XII.2** [Gauss–Bonnet: Defect Equals Topology](<math/Volume/12 Geometry Manifolds Lie Groups/02 Curvature as Angular Defect Manifold as Process.md#gaussbonnet-defect-equals-topology>) | [[math/db/src/foundation/EulerCharProtectedInteger.v.md\|EulerCharProtectedInteger.v]], [[math/db/src/geometry/DiscreteGaussBonnet.v.md\|DiscreteGaussBonnet.v]], [[math/db/src/stdlib/SimplicialHomology.v.md\|SimplicialHomology.v]] |
| **[A manifold as a process](<math/geometry/differential-geometry.md#a-manifold-as-a-process>)** | **XII.2** [Manifold as Process](<math/Volume/12 Geometry Manifolds Lie Groups/02 Curvature as Angular Defect Manifold as Process.md#manifold-as-process>) | [[math/db/src/geometry/ManifoldAsLimit.v.md\|ManifoldAsLimit.v]], [[math/db/src/projective/ProjectiveLimit.v.md\|ProjectiveLimit.v]], [[math/db/src/projective/ProjectiveSystem.v.md\|ProjectiveSystem.v]], [[math/db/src/stdlib/ProcessManifold.v.md\|ProcessManifold.v]] |
| **[The geodesic as a role-extremal](<math/geometry/differential-geometry.md#the-geodesic-as-a-role-extremal>)** | **XII.5** [The Geodesic as a Role-Extremal](<math/Volume/12 Geometry Manifolds Lie Groups/05 Geodesics and Gravity Discretely.md#the-geodesic-as-a-role-extremal>) | [[math/db/src/geometry/DiscreteGeodesic.v.md\|DiscreteGeodesic.v]], [[math/db/src/process/ProcessGeodesic.v.md\|ProcessGeodesic.v]] |
| **[Geodesic deviation and tides](<math/geometry/differential-geometry.md#geodesic-deviation-and-tides>)** | **XII.5** [Deviation and Tides: Curvature as Force](<math/Volume/12 Geometry Manifolds Lie Groups/05 Geodesics and Gravity Discretely.md#deviation-and-tides-curvature-as-force>) | [[math/db/src/gravity/GeodesicDeviation.v.md\|GeodesicDeviation.v]] |
| **[Regge curvature: discrete gravity](<math/geometry/differential-geometry.md#regge-curvature-discrete-gravity>)** | **XII.5** [Regge Curvature as Discrete Gravity](<math/Volume/12 Geometry Manifolds Lie Groups/05 Geodesics and Gravity Discretely.md#regge-curvature-as-discrete-gravity>) | [[math/db/src/process/ProcessDiscreteEinstein.v.md\|ProcessDiscreteEinstein.v]], [[math/db/src/process/ProcessRegge.v.md\|ProcessRegge.v]], [[math/db/src/process/ProcessReggeVariation.v.md\|ProcessReggeVariation.v]] |

All the files the volume assigns to the topic are in the [[math/db/differential-geometry|formalization database]].

## Lie Groups and Lie Algebras

**[Text of the topic →](<math/geometry/lie-theory.md>)** the sections of the volume for this topic in full, with footnotes and formalization.

| Subtopic | In the volume | Formalization |
|---|---|---|
| **[Rational rotations SO(2, ℚ)](<math/geometry/lie-theory.md#rational-rotations-so2-ℚ>)** | **XII.3** [Rotation as a Rational Point: The Group SO(2,ℚ)](<math/Volume/12 Geometry Manifolds Lie Groups/03 Rotation Groups over Q So2 Quaternions Su2.md#rotation-as-a-rational-point-the-group-so2ℚ>) | [[math/db/src/stdlib/CircleRotation.v.md\|CircleRotation.v]], [[math/db/src/stdlib/RationalRotationGroup.v.md\|RationalRotationGroup.v]] |
| **[Quaternions and the covering SU(2) → SO(3)](<math/geometry/lie-theory.md#quaternions-and-the-covering-su2--so3>)** | **XII.3** [Quaternions and the Double Cover SU(2)→SO(3)](<math/Volume/12 Geometry Manifolds Lie Groups/03 Rotation Groups over Q So2 Quaternions Su2.md#quaternions-and-the-double-cover-su2toso3>) | [[math/db/src/gauge/SU2Group.v.md\|SU2Group.v]], [[math/db/src/geometry/QuaternionRotation.v.md\|QuaternionRotation.v]], [[math/db/src/geometry/RationalSO3.v.md\|RationalSO3.v]], [[math/db/src/stdlib/GroupTheory.v.md\|GroupTheory.v]], [[math/db/src/stdlib/RationalQuaternions.v.md\|RationalQuaternions.v]] |
| **[The Lie algebra so(3) over ℚ](<math/geometry/lie-theory.md#the-lie-algebra-so3-over-ℚ>)** | **XII.4** [The Bracket as an Infinitesimal Rule: so(3) over ℚ](<math/Volume/12 Geometry Manifolds Lie Groups/04 Lie Algebra and Infinitesimal Structure.md#the-bracket-as-an-infinitesimal-rule-so3-over-ℚ>) | [[math/db/src/geometry/LieAlgebraSO3.v.md\|LieAlgebraSO3.v]] |
| **[The isomorphism so(3) ≅ su(2)](<math/geometry/lie-theory.md#the-isomorphism-so3--su2>)** | **XII.4** [so(3)≅su(2): The Cover Is Invisible Infinitesimally](<math/Volume/12 Geometry Manifolds Lie Groups/04 Lie Algebra and Infinitesimal Structure.md#so3congsu2-the-cover-is-invisible-infinitesimally>) | [[math/db/src/geometry/LieAlgebraSO3.v.md\|LieAlgebraSO3.v]] |
| **[The exponential and the Cayley map](<math/geometry/lie-theory.md#the-exponential-and-the-cayley-map>)** | **XII.4** [The Exponential as a Role-Limit; the Cayley Map](<math/Volume/12 Geometry Manifolds Lie Groups/04 Lie Algebra and Infinitesimal Structure.md#the-exponential-as-a-role-limit-the-cayley-map>) | [[math/db/src/foundation/CayleyFourierMassBridge.v.md\|CayleyFourierMassBridge.v]], [[math/db/src/foundation/CayleyGeometrySpectralBridge.v.md\|CayleyGeometrySpectralBridge.v]], [[math/db/src/foundation/ThreeFifthsUnification.v.md\|ThreeFifthsUnification.v]], [[math/db/src/geometry/CayleySO3.v.md\|CayleySO3.v]], [[math/db/src/stdlib/RationalRotationGroup.v.md\|RationalRotationGroup.v]] |

All the files the volume assigns to the topic are in the [[math/db/lie-theory|formalization database]].

## Geometry and the Continuum

**[Text of the topic →](<math/geometry/geometry-continuum.md>)** the sections of the volume for this topic in full, with footnotes and formalization.

| Subtopic | In the volume | Formalization |
|---|---|---|
| **[The continuum in geometry and the price of axioms](<math/geometry/geometry-continuum.md#the-continuum-in-geometry-and-the-price-of-axioms>)** | **XII.6** [The Continuum Is the Price of Part X, Not a New Exclusion](<math/Volume/12 Geometry Manifolds Lie Groups/06 Synthesis and Map of Boundaries.md#the-continuum-is-the-price-of-part-x-not-a-new-exclusion>) | — |
| **[Synthesis and the map of the boundaries of geometry](<math/geometry/geometry-continuum.md#synthesis-and-the-map-of-the-boundaries-of-geometry>)** | **XII.6** [What the Part Has Assembled](<math/Volume/12 Geometry Manifolds Lie Groups/06 Synthesis and Map of Boundaries.md#what-the-part-has-assembled>) · [The Map of Boundaries of Part XII](<math/Volume/12 Geometry Manifolds Lie Groups/06 Synthesis and Map of Boundaries.md#the-map-of-boundaries-of-part-xii>) · [Unity across the Volume](<math/Volume/12 Geometry Manifolds Lie Groups/06 Synthesis and Map of Boundaries.md#unity-across-the-volume>) | [[math/db/src/gauge/SU2Group.v.md\|SU2Group.v]], [[math/db/src/geometry/CayleySO3.v.md\|CayleySO3.v]], [[math/db/src/geometry/DiscreteGaussBonnet.v.md\|DiscreteGaussBonnet.v]], [[math/db/src/geometry/DiscreteGeodesic.v.md\|DiscreteGeodesic.v]], [[math/db/src/geometry/LieAlgebraSO3.v.md\|LieAlgebraSO3.v]], [[math/db/src/geometry/ManifoldAsLimit.v.md\|ManifoldAsLimit.v]], [[math/db/src/geometry/QuaternionRotation.v.md\|QuaternionRotation.v]], [[math/db/src/geometry/RationalSO3.v.md\|RationalSO3.v]], [[math/db/geometry-continuum\|10 more]] |

All the files the volume assigns to the topic are in the [[math/db/geometry-continuum|formalization database]].

## How the Branch Is Assembled

The branch is assembled from chapters of the volume. Each section of a chapter goes to a subtopic — here or in another branch; the E/R/R analysis of a chapter goes to its home topic; the opening section and the summary of a chapter stay in the volume.

### [11.3 Constructibility as Reachability by Degree 2; Greek Impossibilities](<math/Volume/11 Algebra Fields Galois/03 Constructibility as Reachability by Degree 2 Greek Impossibilities.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| Constructibility as Reachability by Degree 2 | [Geometry › Compass-and-Straightedge Constructions › Constructibility as reachability by degree 2](<math/geometry/constructions.md#constructibility-as-reachability-by-degree-2>) |
| The Greek Impossibilities as Theorems about the Tier | [Geometry › Compass-and-Straightedge Constructions › The Greek construction problems](<math/geometry/constructions.md#the-greek-construction-problems>) |
| The Crystallographic Restriction: The Same Rule in Symmetry | [Algebra › Groups and Symmetries › The crystallographic restriction](<math/algebra/groups-symmetry.md#the-crystallographic-restriction>) |
| E/R/R Analysis | the E/R/R analysis of the topic [Compass-and-Straightedge Constructions](<math/geometry/constructions.md#err-analysis>) |
| Summary and Transition | stays in the volume (opening section or summary of the chapter) |

### [12.1 Geometry as a Rational and Lattice Structure](<math/Volume/12 Geometry Manifolds Lie Groups/01 Geometry as Rational and Lattice Structure.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| Point and Figure: Geometry from Rational Coordinates | [Geometry › Rational Geometry › Points and figures in rational coordinates](<math/geometry/rational-geometry.md#points-and-figures-in-rational-coordinates>) |
| The Lattice and Integer Measure: Pick’s Area | [Geometry › Rational Geometry › Lattices and Pick's formula](<math/geometry/rational-geometry.md#lattices-and-picks-formula>) |
| Where the Rational Reaches Its Edge: √-Obstructions | [Geometry › Rational Geometry › Root obstructions: where the rational runs out](<math/geometry/rational-geometry.md#root-obstructions-where-the-rational-runs-out>) |
| Where the Part Leads | about the volume itself — stays in the volume |
| E/R/R Analysis | the E/R/R analysis of the topic [Rational Geometry](<math/geometry/rational-geometry.md#err-analysis>) |
| Summary and Transition | stays in the volume (opening section or summary of the chapter) |

### [12.2 Curvature as Angular Defect; Manifold as Process](<math/Volume/12 Geometry Manifolds Lie Groups/02 Curvature as Angular Defect Manifold as Process.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| Curvature as Angular Defect | [Geometry › Differential Geometry › Curvature as angular defect](<math/geometry/differential-geometry.md#curvature-as-angular-defect>) |
| Gauss–Bonnet: Defect Equals Topology | [Geometry › Differential Geometry › The Gauss–Bonnet theorem](<math/geometry/differential-geometry.md#the-gaussbonnet-theorem>) |
| Manifold as Process | [Geometry › Differential Geometry › A manifold as a process](<math/geometry/differential-geometry.md#a-manifold-as-a-process>) |
| E/R/R Analysis | the E/R/R analysis of the topic [Differential Geometry](<math/geometry/differential-geometry.md#err-analysis>) |
| Summary and Transition | stays in the volume (opening section or summary of the chapter) |

### [12.3 Rotation Groups over Q: SO(2), Quaternions, SU(2)](<math/Volume/12 Geometry Manifolds Lie Groups/03 Rotation Groups over Q So2 Quaternions Su2.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| Rotation as a Rational Point: The Group SO(2,ℚ) | [Geometry › Lie Groups and Lie Algebras › Rational rotations SO(2, ℚ)](<math/geometry/lie-theory.md#rational-rotations-so2-ℚ>) |
| Quaternions and the Double Cover SU(2)→SO(3) | [Geometry › Lie Groups and Lie Algebras › Quaternions and the covering SU(2) → SO(3)](<math/geometry/lie-theory.md#quaternions-and-the-covering-su2--so3>) |
| Finite Symmetries and the Crystallographic Restriction | [Algebra › Groups and Symmetries › The crystallographic restriction](<math/algebra/groups-symmetry.md#the-crystallographic-restriction>) |
| E/R/R Analysis | the E/R/R analysis of the topic [Lie Groups and Lie Algebras](<math/geometry/lie-theory.md#err-analysis>) |
| Summary and Transition | stays in the volume (opening section or summary of the chapter) |

### [12.4 The Lie Algebra and Infinitesimal Structure](<math/Volume/12 Geometry Manifolds Lie Groups/04 Lie Algebra and Infinitesimal Structure.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| The Bracket as an Infinitesimal Rule: so(3) over ℚ | [Geometry › Lie Groups and Lie Algebras › The Lie algebra so(3) over ℚ](<math/geometry/lie-theory.md#the-lie-algebra-so3-over-ℚ>) |
| so(3)≅su(2): The Cover Is Invisible Infinitesimally | [Geometry › Lie Groups and Lie Algebras › The isomorphism so(3) ≅ su(2)](<math/geometry/lie-theory.md#the-isomorphism-so3--su2>) |
| The Exponential as a Role-Limit; the Cayley Map | [Geometry › Lie Groups and Lie Algebras › The exponential and the Cayley map](<math/geometry/lie-theory.md#the-exponential-and-the-cayley-map>) |
| E/R/R Analysis | the E/R/R analysis of the topic [Lie Groups and Lie Algebras](<math/geometry/lie-theory.md#err-analysis>) |
| Summary and Transition | stays in the volume (opening section or summary of the chapter) |

### [12.5 Geodesics and Gravity, Discretely](<math/Volume/12 Geometry Manifolds Lie Groups/05 Geodesics and Gravity Discretely.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| The Geodesic as a Role-Extremal | [Geometry › Differential Geometry › The geodesic as a role-extremal](<math/geometry/differential-geometry.md#the-geodesic-as-a-role-extremal>) |
| Deviation and Tides: Curvature as Force | [Geometry › Differential Geometry › Geodesic deviation and tides](<math/geometry/differential-geometry.md#geodesic-deviation-and-tides>) |
| Regge Curvature as Discrete Gravity | [Geometry › Differential Geometry › Regge curvature: discrete gravity](<math/geometry/differential-geometry.md#regge-curvature-discrete-gravity>) |
| E/R/R Analysis | the E/R/R analysis of the topic [Differential Geometry](<math/geometry/differential-geometry.md#err-analysis>) |
| Summary and Transition | stays in the volume (opening section or summary of the chapter) |

### [12.6 Synthesis and the Map of Boundaries](<math/Volume/12 Geometry Manifolds Lie Groups/06 Synthesis and Map of Boundaries.md>)

| Section of the chapter | Goes to |
|---|---|
| What the Part Has Assembled | [Geometry › Geometry and the Continuum › Synthesis and the map of the boundaries of geometry](<math/geometry/geometry-continuum.md#synthesis-and-the-map-of-the-boundaries-of-geometry>) |
| The Map of Boundaries of Part XII | [Geometry › Geometry and the Continuum › Synthesis and the map of the boundaries of geometry](<math/geometry/geometry-continuum.md#synthesis-and-the-map-of-the-boundaries-of-geometry>) |
| The Continuum Is the Price of Part X, Not a New Exclusion | [Geometry › Geometry and the Continuum › The continuum in geometry and the price of axioms](<math/geometry/geometry-continuum.md#the-continuum-in-geometry-and-the-price-of-axioms>) |
| Unity across the Volume | [Geometry › Geometry and the Continuum › Synthesis and the map of the boundaries of geometry](<math/geometry/geometry-continuum.md#synthesis-and-the-map-of-the-boundaries-of-geometry>) |
| E/R/R Analysis of the Part | the E/R/R analysis of the topic [Geometry and the Continuum](<math/geometry/geometry-continuum.md#err-analysis>) |
| Summary of Part XII | stays in the volume (opening section or summary of the chapter) |

---

Formalization files of the branch — [[math/db/geometry|the branch page in the database]]: 50 files cited by the chapters of the branch.

<script src="/math/db/assets/math-cards.js?v=4c7eb58b5b" data-mc-boot></script>
