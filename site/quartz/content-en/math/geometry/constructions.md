---
title: "Compass-and-Straightedge Constructions"
description: "Geometry › Compass-and-Straightedge Constructions: Constructibility as reachability by degree 2; The Greek construction problems."
translationOf: "math/geometry/constructions.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=a5c6f6c1b6" data-mc-css>

A topic of the branch [[math/geometry/index|Geometry]]: 2 subtopics. The text is assembled from sections of chapter 11.3 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#constructibility-as-reachability-by-degree-2" data-router-ignore data-no-popover="true">Constructibility as reachability by degree 2</a><a href="#the-greek-construction-problems" data-router-ignore data-no-popover="true">The Greek construction problems</a><a href="#err-analysis" data-router-ignore data-no-popover="true">E/R/R Analysis</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## Constructibility as reachability by degree 2

*From the volume — [chapter 11.3, this section](<math/Volume/11 Algebra Fields Galois/03 Constructibility as Reachability by Degree 2 Greek Impossibilities.md#constructibility-as-reachability-by-degree-2>).*

What can compass and straightedge do? Intersect lines with lines, lines with circles, circles with circles. Algebraically this means solving linear and *quadratic* equations: each newly constructed segment is obtained by extracting a *square* root from what has already been constructed. Hence each step of a construction raises the tier by exactly a factor of $2$, and the whole accessible domain is a *quadratic tower*

$$
ℚ = K_0 \subset K_1 \subset … \subset K_m, \quad [K_{i+1}:K_i]=2 .
$$

A number is constructible *if and only if* it lies in such a tower; and hence a necessary condition: its degree over $ℚ$ is a *power of two* $2^k$. This is the classical Gauss–Wantzel criterion; ToS reads it as the definition of a *role*: “constructible” means “reachable by tier $2^k$.”[^1]

The positive side: the regular *pentagon* can be constructed. The needed quantity—$2\cos72^\circ=\tfrac{\sqrt5-1}{2}$—lies in $ℚ[\sqrt5]$, that is, at tier 2, reachable by a single quadratic step. It is not rational (it requires $\sqrt5$), but neither is it above tier 2.[^2] The pentagon is the limiting “easy” case: the quadratic tower reaches it.

*Compass and straightedge solve quadratic equations—each step doubles the tier, and the domain is the quadratic tower ($2^k$). “Constructible” ${}={}$ the role of reachability by tier $2^k$. The pentagon ($ℚ[\sqrt5]$, tier 2) is reachable.*

**Formalization of the subtopic:** [[math/db/src/algebra/QuadraticTower.v.md|QuadraticTower.v]] · [[math/db/src/stdlib/ConstructiblePolygons.v.md|ConstructiblePolygons.v]] · [[math/db/src/stdlib/qphysics/CyclotomicQ.v.md|CyclotomicQ.v]]

## The Greek construction problems

### The Greek Impossibilities as Theorems about the Tier

*From the volume — [chapter 11.3, this section](<math/Volume/11 Algebra Fields Galois/03 Constructibility as Reachability by Degree 2 Greek Impossibilities.md#the-greek-impossibilities-as-theorems-about-the-tier>).*

The three famous problems break against one and the same ceiling: they require *tier 3*, while the quadratic tower gives only tiers of the form $2^k$.

**Doubling the cube (the Delian problem).** The edge of a cube of twice the volume is $\sqrt[3]{2}$—tier 3. Already the first quadratic step does not reach it: it is proved that $\sqrt[3]2\notinℚ[\sqrt2]$.[^3] Any constructible quantity has a degree over $ℚ$ dividing some power of two $2^n$; degree $3$ cannot be such—hence $\sqrt[3]2$ lies outside any quadratic tower. The cube is not doubled.

**Trisecting the angle.** To divide $60^\circ$ into three is to construct $2\cos20^\circ$, a root of the cubic equation $q^3=3q+1$ (from $\cos60^\circ=4\cos^3 20^\circ-3\cos20^\circ$). This cubic *has no rational root*; and a cubic without a rational root is irreducible over $ℚ$, so $2\cos20^\circ$ is tier 3, outside the quadratic tower.[^4] Already $60^\circ$ cannot be trisected with compass and straightedge—hence there is no general procedure for an arbitrary angle (individual angles, say $90^\circ$, can be trisected).

**The regular heptagon.** It requires $2\cos\tfrac{2\pi}{7}$—a root of the cubic equation $q^3=-q^2+2q+1$, again *without a rational root*, again tier 3.[^5] The heptagon cannot be constructed with compass and straightedge.

A single diagnosis[^6]: all three are attempts to close a *cubic* process by *quadratic* means. Impossibility here is not “the Greeks failed to find something” but a *theorem about the tier*: tier 3 is structurally unreachable by the quadratic tower. The very rational root test of 11.2 works here as a geometric exclusion.

*Doubling the cube ($\sqrt[3]2$), trisection ($2\cos20^\circ$), the heptagon
($2\cos\tfrac{2\pi}7$)—all require tier 3 (an irreducible cubic), outside the quadratic tower. Impossibility is a theorem about the tier, not a shortage of tools.*

**Formalization of the subtopic:** [[math/db/src/algebra/FieldCbrt2.v.md|FieldCbrt2.v]] · [[math/db/src/algebra/IrreducibilityQ.v.md|IrreducibilityQ.v]] · [[math/db/src/algebra/QuadraticTower.v.md|QuadraticTower.v]] · [[math/db/src/foundation/H1AlgebraicDecider.v.md|H1AlgebraicDecider.v]] · [[math/db/src/foundation/H1AlgebraicElement.v.md|H1AlgebraicElement.v]] · [[math/db/src/foundation/MonicRationalRoot.v.md|MonicRationalRoot.v]] · [[math/db/src/stdlib/AngleTrisection.v.md|AngleTrisection.v]] · [[math/db/src/stdlib/CubicRoleLimit.v.md|CubicRoleLimit.v]]

## E/R/R Analysis

The E/R/R analysis of chapter 11.3: this is its home topic — its subtopics take up most of the chapter.

### E/R/R Analysis (chapter 11.3)

*From the volume — [chapter 11.3, this section](<math/Volume/11 Algebra Fields Galois/03 Constructibility as Reachability by Degree 2 Greek Impossibilities.md#err-analysis>).*

Let us gather the structure of the chapter in the generating order.

| **Layer** | **Content** |
|---|---|
| *Rules* (L5) | the criterion of constructibility (each step is degree $2$; constructible $\Leftrightarrow$ tier $2^k$; Gauss–Wantzel); the rational root test (irreducible cubic $\Rightarrow$ tier 3, outside the tower); the rule of integrality of the trace ($2\cos\tfrac{2\pi}{n}\inℤ \Rightarrow n\in\{1,2,3,4,6\}$) |
| *Roles* (L4) | “constructible” ${}={}$ the role of reachability by tier $2^k$; Greek impossibility ${}={}$ a role requiring tier 3 (outside the tower); the order of a symmetry ${}={}$ a role under the rule of integer trace |
| *Elements* (L1${}+{}$P4) | at each stage, finite data: the constructed points/coordinates of a step, the coordinates of the pentagon in $ℚ[\sqrt5]$, the coefficients of the cubics, the integer traces of rotation matrices; “the set of all constructible numbers” as a completed object is *not* an Element |

**Well-formedness.** A construction is well-formed when each step is an extension of degree $2$ (an intersection of lines/circles); an impossibility is well-formed as a theorem about the tier (tier $3$ does not divide $2^k$); the exclusion of a symmetry is well-formed as a violation of the integrality of the trace. Each component belongs to exactly one E/R/R category.

**What it yields.** The pentagon: reachability of tier 2 ($ℚ[\sqrt5]$). Doubling the cube, trisection, the heptagon: nonconstructibility as tier 3 (irreducible cubics). The exclusion of the fivefold axis: the irrationality of $2\cos72^\circ$. A single mechanism: *the algebraic tier (or integrality) admits or rules out geometry*.

**Diagnosis.** The root error is “the Greek problems as unsolved constructions” (a lack of skill). ToS returns them to their category: these are *theorems about the tier*—a rule about the reachable degree, not a deficit of tools.

**Honest boundaries.** The full Gauss–Wantzel criterion (constructible $\Leftrightarrow$ $2^k$) and the theory of constructions in general form are not formalized here—what is formalized are *concrete* reachability (the pentagon in $ℚ[\sqrt5]$) and obstructions (cubics without a rational root; $\sqrt[3]2\notinℚ[\sqrt2]$), as well as the crystallographic restriction. These are concrete shadows of the general criterion, not the criterion itself.

*Constructibility is the role of reachability by tier $2^k$; a Greek impossibility is a theorem about the required tier 3; the crystallographic exclusion is the same rule in symmetry. The substantive core is the algebraic tier as that which permits and rules out geometry.*

## Formalization of the Topic

10 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/constructions|formalization database]].

[[math/db/src/algebra/FieldCbrt2.v.md|FieldCbrt2.v]] · [[math/db/src/algebra/IrreducibilityQ.v.md|IrreducibilityQ.v]] · [[math/db/src/algebra/QuadraticTower.v.md|QuadraticTower.v]] · [[math/db/src/foundation/H1AlgebraicDecider.v.md|H1AlgebraicDecider.v]] · [[math/db/src/foundation/H1AlgebraicElement.v.md|H1AlgebraicElement.v]] · [[math/db/src/foundation/MonicRationalRoot.v.md|MonicRationalRoot.v]] · [[math/db/src/stdlib/AngleTrisection.v.md|AngleTrisection.v]] · [[math/db/src/stdlib/ConstructiblePolygons.v.md|ConstructiblePolygons.v]] · [[math/db/src/stdlib/CubicRoleLimit.v.md|CubicRoleLimit.v]] · [[math/db/src/stdlib/qphysics/CyclotomicQ.v.md|CyclotomicQ.v]]

<script src="/math/db/assets/math-cards.js?v=4c7eb58b5b" data-mc-boot></script>

---

[^1]: The full Gauss–Wantzel criterion (constructible $\Leftrightarrow$ the degree is $2^k$, via a tower of quadratic extensions) is not formalized in the repository as a general theorem; what is formalized are *concrete* cases of reachability and obstruction (below). This agrees with the discipline of the volume: the theory leads, the repository confirms concrete cases.
[^2]: `stdlib/ConstructiblePolygons.v`: $ℚ[\sqrt5]$ is modeled by pairs, `pentagon_in_Qsqrt5` places the pentagon quantity in $ℚ[\sqrt5]$, and `pentagon_no_rational` ($\lnot\exists q\inℚ,\ q^2+q-1=0$) shows that it is not reachable rationally—exactly tier 2 is needed.
[^3]: `cbrt2_not_in_Qsqrt2` (`stdlib/CubicRoleLimit.v`): no $a+b\sqrt2$ gives $2$ when cubed. `ext_degree_cbrt2_is_3` (`FieldExtension.v`) fixes the degree of the *supporting* polynomial $x^3-2$; the degree $3$ of the number $\sqrt[3]2$ proper is read together with the absence of a rational root (a cubic without one is irreducible; see 11.2).
[^4]: `trisection_no_rational` (`stdlib/AngleTrisection.v`): $\lnot\exists q\inℚ,\ q^3=3q+1$. The chain “a cubic without a rational root $\Rightarrow$ irreducible $\Rightarrow$ tier 3” (see 11.2) gives nonconstructibility.
[^5]: `heptagon_no_rational` (`stdlib/AngleTrisection.v`): $\lnot\exists q\inℚ,\ q^3=-q^2+2q+1$.
