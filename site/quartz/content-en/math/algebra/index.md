---
title: "Algebra"
description: "A branch of the section Mathematics: Field Theory, Galois Theory, Groups and Symmetries."
translationOf: "math/algebra/index.md"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=ff19423258" data-mc-css>

A branch of mathematics in the section [[math/index|Mathematics]]: 3 topics, 13 subtopics. The subtopics are drawn from the chapters XI.1–XI.6, XII.3 of the volume; each comes with its places in the volume and the formalization files these places cite.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#field-theory" data-router-ignore data-no-popover="true">Field Theory</a><a href="#galois-theory" data-router-ignore data-no-popover="true">Galois Theory</a><a href="#groups-and-symmetries" data-router-ignore data-no-popover="true">Groups and Symmetries</a><a href="#how-the-branch-is-assembled" data-router-ignore data-no-popover="true">How the Branch Is Assembled</a></div></nav>

## Field Theory

**[Text of the topic →](<math/algebra/field-theory.md>)** the sections of the volume for this topic in full, with footnotes and formalization.

| Subtopic | In the volume | Formalization |
|---|---|---|
| **[A field as a role-extension](<math/algebra/field-theory.md#a-field-as-a-role-extension>)** | **XI.1** [Field as Role-Extension](<math/Volume/11 Algebra Fields Galois/01 Field as Role Extension Degree as Tier.md#field-as-role-extension>) · [The Framework of a Field: The Abstract Structure and Its Role](<math/Volume/11 Algebra Fields Galois/01 Field as Role Extension Degree as Tier.md#the-framework-of-a-field-the-abstract-structure-and-its-role>) | [[math/db/src/algebra/FieldQ23.v.md\|FieldQ23.v]], [[math/db/src/algebra/GaloisQ23.v.md\|GaloisQ23.v]], [[math/db/src/algebra/PermutationGroups.v.md\|PermutationGroups.v]], [[math/db/src/algebra/QuadraticExtension.v.md\|QuadraticExtension.v]], [[math/db/src/algebra/QuadraticFieldsQ.v.md\|QuadraticFieldsQ.v]], [[math/db/src/algebra/SolvableGroup.v.md\|SolvableGroup.v]], [[math/db/src/stdlib/CliffordField.v.md\|CliffordField.v]], [[math/db/src/stdlib/FiniteGroup.v.md\|FiniteGroup.v]], [[math/db/field-theory\|2 more]] |
| **[The degree of an extension as a tier](<math/algebra/field-theory.md#the-degree-of-an-extension-as-a-tier>)** | **XI.1** [Degree as the Tier of a Role](<math/Volume/11 Algebra Fields Galois/01 Field as Role Extension Degree as Tier.md#degree-as-the-tier-of-a-role>) | [[math/db/src/algebra/FieldExtension.v.md\|FieldExtension.v]], [[math/db/src/algebra/FieldQ23.v.md\|FieldQ23.v]], [[math/db/src/algebra/GaloisDegreeQ23.v.md\|GaloisDegreeQ23.v]], [[math/db/src/algebra/IndependenceQ23.v.md\|IndependenceQ23.v]], [[math/db/src/algebra/QuadraticExtension.v.md\|QuadraticExtension.v]], [[math/db/src/analysis/Sqrt2Irrational.v.md\|Sqrt2Irrational.v]] |
| **[Algebraic numbers and the minimal polynomial](<math/algebra/field-theory.md#algebraic-numbers-and-the-minimal-polynomial>)** | **XI.2** [Algebraic Number as Role-Limit of a Process](<math/Volume/11 Algebra Fields Galois/02 Algebraic Number as Role Limit Minimal Polynomial.md#algebraic-number-as-role-limit-of-a-process>) · [The Minimal Polynomial as the Rule of Algebraicity](<math/Volume/11 Algebra Fields Galois/02 Algebraic Number as Role Limit Minimal Polynomial.md#the-minimal-polynomial-as-the-rule-of-algebraicity>) | [[math/db/src/algebra/FieldCbrt2.v.md\|FieldCbrt2.v]], [[math/db/src/algebra/FieldExtension.v.md\|FieldExtension.v]], [[math/db/src/algebra/IrreducibilityQ.v.md\|IrreducibilityQ.v]], [[math/db/src/analysis/Sqrt2Irrational.v.md\|Sqrt2Irrational.v]], [[math/db/src/analysis/Sqrt3Irrational.v.md\|Sqrt3Irrational.v]], [[math/db/src/analysis/Sqrt5Irrational.v.md\|Sqrt5Irrational.v]], [[math/db/src/foundation/LiouvilleBeyondAlgebraic.v.md\|LiouvilleBeyondAlgebraic.v]], [[math/db/src/process/ProcessCore.v.md\|ProcessCore.v]], [[math/db/field-theory\|5 more]] |
| **[The rational root test](<math/algebra/field-theory.md#the-rational-root-test>)** | **XI.2** [The General Rational Root Test: One Rule Instead of Many](<math/Volume/11 Algebra Fields Galois/02 Algebraic Number as Role Limit Minimal Polynomial.md#the-general-rational-root-test-one-rule-instead-of-many>) | [[math/db/src/algebra/QuadraticTower.v.md\|QuadraticTower.v]], [[math/db/src/algebra/RationalRootTest.v.md\|RationalRootTest.v]], [[math/db/src/foundation/H1AlgebraicDecider.v.md\|H1AlgebraicDecider.v]], [[math/db/src/foundation/H1AlgebraicElement.v.md\|H1AlgebraicElement.v]], [[math/db/src/foundation/MonicRationalRoot.v.md\|MonicRationalRoot.v]], [[math/db/src/stdlib/AngleTrisection.v.md\|AngleTrisection.v]], [[math/db/src/stdlib/CubicRoleLimit.v.md\|CubicRoleLimit.v]] |
| **[Finite fields F\_p](<math/algebra/field-theory.md#finite-fields-f_p>)** | **XI.4** [Finite Fields F\_p](<math/Volume/11 Algebra Fields Galois/04 Symmetry Groups over Q Norm Forms Finite Fields.md#finite-fields-ff_p>) | [[math/db/src/algebra/FiniteFieldFp.v.md\|FiniteFieldFp.v]], [[math/db/src/algebra/PrimeField.v.md\|PrimeField.v]], [[math/db/src/numbertheory/EulerFermat.v.md\|EulerFermat.v]], [[math/db/src/stdlib/RingField.v.md\|RingField.v]] |
| **[Norm forms and the Hurwitz tower](<math/algebra/field-theory.md#norm-forms-and-the-hurwitz-tower>)** | **XI.4** [Norm Forms and the Hurwitz Tower](<math/Volume/11 Algebra Fields Galois/04 Symmetry Groups over Q Norm Forms Finite Fields.md#norm-forms-and-the-hurwitz-tower>) | [[math/db/src/algebra/NormTowerUnits.v.md\|NormTowerUnits.v]], [[math/db/src/foundation/GapPythagoreanBoundary.v.md\|GapPythagoreanBoundary.v]], [[math/db/src/foundation/NormFormTowerBridge.v.md\|NormFormTowerBridge.v]], [[math/db/src/stdlib/HurwitzTower.v.md\|HurwitzTower.v]], [[math/db/src/stdlib/RationalQuaternions.v.md\|RationalQuaternions.v]] |
| **[The algebraic closure of ℚ as a process](<math/algebra/field-theory.md#the-algebraic-closure-of-ℚ-as-a-process>)** | **XI.6** [The Algebraic Closure of ℚ as a Process](<math/Volume/11 Algebra Fields Galois/06 Synthesis and Map of Boundaries.md#the-algebraic-closure-of-ℚ-as-a-process>) | [[math/db/src/algebra/AlgebraicClosureProcess.v.md\|AlgebraicClosureProcess.v]], [[math/db/src/algebra/RadicalTower.v.md\|RadicalTower.v]], [[math/db/src/process/ProcessCore.v.md\|ProcessCore.v]] |

All the files the volume assigns to the topic are in the [[math/db/field-theory|formalization database]].

## Galois Theory

**[Text of the topic →](<math/algebra/galois-theory.md>)** the sections of the volume for this topic in full, with footnotes and formalization.

| Subtopic | In the volume | Formalization |
|---|---|---|
| **[The Galois correspondence for ℚ(√2, √3)](<math/algebra/galois-theory.md#the-galois-correspondence-for-ℚ2-3>)** | **XI.5** [A Genuine Galois Correspondence for ℚ\[√2,√3\]](<math/Volume/11 Algebra Fields Galois/05 Galois Group Concrete Correspondence and Unsolvability of the Quintic.md#a-genuine-galois-correspondence-for-ℚsqrt2sqrt3>) | [[math/db/src/algebra/FieldQ23.v.md\|FieldQ23.v]], [[math/db/src/algebra/GaloisCorrespondenceQ23.v.md\|GaloisCorrespondenceQ23.v]], [[math/db/src/algebra/GaloisQ23.v.md\|GaloisQ23.v]] |
| **[The symmetry group of the roots: from S₃ to S₅](<math/algebra/galois-theory.md#the-symmetry-group-of-the-roots-from-s-to-s>)** | **XI.5** [The Symmetry Group of the Roots: From S₃ to S₅](<math/Volume/11 Algebra Fields Galois/05 Galois Group Concrete Correspondence and Unsolvability of the Quintic.md#the-symmetry-group-of-the-roots-from-s_3-to-s_5>) | [[math/db/src/algebra/GaloisCorrespondence.v.md\|GaloisCorrespondence.v]], [[math/db/src/algebra/GaloisGroup.v.md\|GaloisGroup.v]], [[math/db/src/algebra/PermutationGroups.v.md\|PermutationGroups.v]], [[math/db/src/algebra/SolvableGroup.v.md\|SolvableGroup.v]] |
| **[The unsolvability of the quintic](<math/algebra/galois-theory.md#the-unsolvability-of-the-quintic>)** | **XI.5** [Unsolvability through the Derived Series](<math/Volume/11 Algebra Fields Galois/05 Galois Group Concrete Correspondence and Unsolvability of the Quintic.md#unsolvability-through-the-derived-series>) | [[math/db/src/algebra/GaloisCorrespondence.v.md\|GaloisCorrespondence.v]], [[math/db/src/algebra/PermutationGroups.v.md\|PermutationGroups.v]], [[math/db/src/algebra/QuinticUnsolvable.v.md\|QuinticUnsolvable.v]], [[math/db/src/algebra/SolvableGroup.v.md\|SolvableGroup.v]] |
| **[Galois in the Theory of Systems: the unified picture and the map of boundaries](<math/algebra/galois-theory.md#galois-in-the-theory-of-systems-the-unified-picture-and-the-map-of-boundaries>)** | **XI.6** [Galois-in-ToS: A Unified Picture](<math/Volume/11 Algebra Fields Galois/06 Synthesis and Map of Boundaries.md#galois-in-tos-a-unified-picture>) · [The Map of Boundaries of Part XI](<math/Volume/11 Algebra Fields Galois/06 Synthesis and Map of Boundaries.md#the-map-of-boundaries-of-part-xi>) | [[math/db/src/algebra/QuinticUnsolvable.v.md\|QuinticUnsolvable.v]], [[math/db/src/foundation/H1AlgebraicDecider.v.md\|H1AlgebraicDecider.v]], [[math/db/src/ToS_Axioms.v.md\|ToS_Axioms.v]] |

All the files the volume assigns to the topic are in the [[math/db/galois-theory|formalization database]].

## Groups and Symmetries

**[Text of the topic →](<math/algebra/groups-symmetry.md>)** the sections of the volume for this topic in full, with footnotes and formalization.

| Subtopic | In the volume | Formalization |
|---|---|---|
| **[Symmetry groups over ℚ and elements of finite order](<math/algebra/groups-symmetry.md#symmetry-groups-over-ℚ-and-elements-of-finite-order>)** | **XI.4** [Symmetries and Element-Roles of Finite Order](<math/Volume/11 Algebra Fields Galois/04 Symmetry Groups over Q Norm Forms Finite Fields.md#symmetries-and-element-roles-of-finite-order>) | [[math/db/src/algebra/NormTowerUnits.v.md\|NormTowerUnits.v]], [[math/db/src/algebra/QuadraticFieldsQ.v.md\|QuadraticFieldsQ.v]], [[math/db/src/stdlib/CliffordCeiling.v.md\|CliffordCeiling.v]], [[math/db/src/stdlib/CliffordField.v.md\|CliffordField.v]], [[math/db/src/stdlib/EisensteinMUB.v.md\|EisensteinMUB.v]], [[math/db/src/stdlib/RationalQuaternions.v.md\|RationalQuaternions.v]] |
| **[The crystallographic restriction](<math/algebra/groups-symmetry.md#the-crystallographic-restriction>)** | **XI.3** [The Crystallographic Restriction: The Same Rule in Symmetry](<math/Volume/11 Algebra Fields Galois/03 Constructibility as Reachability by Degree 2 Greek Impossibilities.md#the-crystallographic-restriction-the-same-rule-in-symmetry>); **XII.3** [Finite Symmetries and the Crystallographic Restriction](<math/Volume/12 Geometry Manifolds Lie Groups/03 Rotation Groups over Q So2 Quaternions Su2.md#finite-symmetries-and-the-crystallographic-restriction>) | [[math/db/src/geometry/RationalSO3.v.md\|RationalSO3.v]], [[math/db/src/stdlib/CrystallographicOrders.v.md\|CrystallographicOrders.v]], [[math/db/src/stdlib/CrystallographicRestriction.v.md\|CrystallographicRestriction.v]], [[math/db/src/stdlib/NivenGeneral.v.md\|NivenGeneral.v]], [[math/db/src/stdlib/NivenRationalCosine.v.md\|NivenRationalCosine.v]] |

All the files the volume assigns to the topic are in the [[math/db/groups-symmetry|formalization database]].

## How the Branch Is Assembled

The branch is assembled from chapters of the volume. Each section of a chapter goes to a subtopic — here or in another branch; the E/R/R analysis of a chapter goes to its home topic; the opening section and the summary of a chapter stay in the volume.

### [11.1 Field as Role-Extension; Degree as Tier](<math/Volume/11 Algebra Fields Galois/01 Field as Role Extension Degree as Tier.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| Field as Role-Extension | [Algebra › Field Theory › A field as a role-extension](<math/algebra/field-theory.md#a-field-as-a-role-extension>) |
| Degree as the Tier of a Role | [Algebra › Field Theory › The degree of an extension as a tier](<math/algebra/field-theory.md#the-degree-of-an-extension-as-a-tier>) |
| The Framework of a Field: The Abstract Structure and Its Role | [Algebra › Field Theory › A field as a role-extension](<math/algebra/field-theory.md#a-field-as-a-role-extension>) |
| E/R/R Analysis | the E/R/R analysis of the topic [Field Theory](<math/algebra/field-theory.md#err-analysis>) |
| Summary and Transition | stays in the volume (opening section or summary of the chapter) |

### [11.2 Algebraic Number as Role-Limit; Minimal Polynomial](<math/Volume/11 Algebra Fields Galois/02 Algebraic Number as Role Limit Minimal Polynomial.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| Algebraic Number as Role-Limit of a Process | [Algebra › Field Theory › Algebraic numbers and the minimal polynomial](<math/algebra/field-theory.md#algebraic-numbers-and-the-minimal-polynomial>) |
| The Minimal Polynomial as the Rule of Algebraicity | [Algebra › Field Theory › Algebraic numbers and the minimal polynomial](<math/algebra/field-theory.md#algebraic-numbers-and-the-minimal-polynomial>) |
| The General Rational Root Test: One Rule Instead of Many | [Algebra › Field Theory › The rational root test](<math/algebra/field-theory.md#the-rational-root-test>) |
| E/R/R Analysis | the E/R/R analysis of the topic [Field Theory](<math/algebra/field-theory.md#err-analysis>) |
| Summary and Transition | stays in the volume (opening section or summary of the chapter) |

### [11.3 Constructibility as Reachability by Degree 2; Greek Impossibilities](<math/Volume/11 Algebra Fields Galois/03 Constructibility as Reachability by Degree 2 Greek Impossibilities.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| Constructibility as Reachability by Degree 2 | [Geometry › Compass-and-Straightedge Constructions › Constructibility as reachability by degree 2](<math/geometry/constructions.md#constructibility-as-reachability-by-degree-2>) |
| The Greek Impossibilities as Theorems about the Tier | [Geometry › Compass-and-Straightedge Constructions › The Greek construction problems](<math/geometry/constructions.md#the-greek-construction-problems>) |
| The Crystallographic Restriction: The Same Rule in Symmetry | [Algebra › Groups and Symmetries › The crystallographic restriction](<math/algebra/groups-symmetry.md#the-crystallographic-restriction>) |
| E/R/R Analysis | the E/R/R analysis of the topic [Compass-and-Straightedge Constructions](<math/geometry/constructions.md#err-analysis>) |
| Summary and Transition | stays in the volume (opening section or summary of the chapter) |

### [11.4 Symmetry Groups over Q; Norm Forms; Finite Fields](<math/Volume/11 Algebra Fields Galois/04 Symmetry Groups over Q Norm Forms Finite Fields.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| Symmetries and Element-Roles of Finite Order | [Algebra › Groups and Symmetries › Symmetry groups over ℚ and elements of finite order](<math/algebra/groups-symmetry.md#symmetry-groups-over-ℚ-and-elements-of-finite-order>) |
| Norm Forms and the Hurwitz Tower | [Algebra › Field Theory › Norm forms and the Hurwitz tower](<math/algebra/field-theory.md#norm-forms-and-the-hurwitz-tower>) |
| Finite Fields F\_p | [Algebra › Field Theory › Finite fields F\_p](<math/algebra/field-theory.md#finite-fields-f_p>) |
| E/R/R Analysis | the E/R/R analysis of the topic [Field Theory](<math/algebra/field-theory.md#err-analysis>) |
| Summary and Transition | stays in the volume (opening section or summary of the chapter) |

### [11.5 Galois Group: Concrete Correspondence and Unsolvability of the Quintic](<math/Volume/11 Algebra Fields Galois/05 Galois Group Concrete Correspondence and Unsolvability of the Quintic.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| A Genuine Galois Correspondence for ℚ\[√2,√3\] | [Algebra › Galois Theory › The Galois correspondence for ℚ(√2, √3)](<math/algebra/galois-theory.md#the-galois-correspondence-for-ℚ2-3>) |
| The Symmetry Group of the Roots: From S₃ to S₅ | [Algebra › Galois Theory › The symmetry group of the roots: from S₃ to S₅](<math/algebra/galois-theory.md#the-symmetry-group-of-the-roots-from-s-to-s>) |
| Unsolvability through the Derived Series | [Algebra › Galois Theory › The unsolvability of the quintic](<math/algebra/galois-theory.md#the-unsolvability-of-the-quintic>) |
| E/R/R Analysis and Honest Boundaries | the E/R/R analysis of the topic [Galois Theory](<math/algebra/galois-theory.md#err-analysis>) |
| Summary and Transition | stays in the volume (opening section or summary of the chapter) |

### [11.6 Synthesis and the Map of Boundaries](<math/Volume/11 Algebra Fields Galois/06 Synthesis and Map of Boundaries.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| Galois-in-ToS: A Unified Picture | [Algebra › Galois Theory › Galois in the Theory of Systems: the unified picture and the map of boundaries](<math/algebra/galois-theory.md#galois-in-the-theory-of-systems-the-unified-picture-and-the-map-of-boundaries>) |
| The Algebraic Closure of ℚ as a Process | [Algebra › Field Theory › The algebraic closure of ℚ as a process](<math/algebra/field-theory.md#the-algebraic-closure-of-ℚ-as-a-process>) |
| The Map of Boundaries of Part XI | [Algebra › Galois Theory › Galois in the Theory of Systems: the unified picture and the map of boundaries](<math/algebra/galois-theory.md#galois-in-the-theory-of-systems-the-unified-picture-and-the-map-of-boundaries>) |
| E/R/R Analysis of Part XI | the E/R/R analysis of the topic [Galois Theory](<math/algebra/galois-theory.md#err-analysis>) |
| Summary of Part XI | stays in the volume (opening section or summary of the chapter) |

### [12.3 Rotation Groups over Q: SO(2), Quaternions, SU(2)](<math/Volume/12 Geometry Manifolds Lie Groups/03 Rotation Groups over Q So2 Quaternions Su2.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| Rotation as a Rational Point: The Group SO(2,ℚ) | [Geometry › Lie Groups and Lie Algebras › Rational rotations SO(2, ℚ)](<math/geometry/lie-theory.md#rational-rotations-so2-ℚ>) |
| Quaternions and the Double Cover SU(2)→SO(3) | [Geometry › Lie Groups and Lie Algebras › Quaternions and the covering SU(2) → SO(3)](<math/geometry/lie-theory.md#quaternions-and-the-covering-su2--so3>) |
| Finite Symmetries and the Crystallographic Restriction | [Algebra › Groups and Symmetries › The crystallographic restriction](<math/algebra/groups-symmetry.md#the-crystallographic-restriction>) |
| E/R/R Analysis | the E/R/R analysis of the topic [Lie Groups and Lie Algebras](<math/geometry/lie-theory.md#err-analysis>) |
| Summary and Transition | stays in the volume (opening section or summary of the chapter) |

---

Formalization files of the branch — [[math/db/algebra|the branch page in the database]]: 55 files cited by the chapters of the branch.

<script src="/math/db/assets/math-cards.js?v=e361d79dfb" data-mc-boot></script>
