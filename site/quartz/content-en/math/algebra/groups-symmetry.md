---
title: "Groups and Symmetries"
description: "Algebra › Groups and Symmetries: Symmetry groups over ℚ and elements of finite order; The crystallographic restriction."
translationOf: "math/algebra/groups-symmetry.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=a5c6f6c1b6" data-mc-css>

A topic of the branch [[math/algebra/index|Algebra]]: 2 subtopics. The text is assembled from sections of chapters 11.3, 11.4 and 12.3 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#symmetry-groups-over-ℚ-and-elements-of-finite-order" data-router-ignore data-no-popover="true">Symmetry groups over ℚ and elements of finite order</a><a href="#the-crystallographic-restriction" data-router-ignore data-no-popover="true">The crystallographic restriction</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## Symmetry groups over ℚ and elements of finite order

### Symmetries and Element-Roles of Finite Order

*From the volume — [chapter 11.4, this section](<math/Volume/11 Algebra Fields Galois/04 Symmetry Groups over Q Norm Forms Finite Fields.md#symmetries-and-element-roles-of-finite-order>).*

The crystallographically admissible orders $\{1,2,3,4,6\}$ of 11.3 are the orders of the finite *rotation groups* of a lattice: the cyclic $C_n$ for $n\in\{1,2,3,4,6\}$. The rotations themselves are symmetry-roles, and their order is the finite number of steps until the return to the initial state.

Among algebraic numbers, those that play such symmetries are special: they are the *roots of unity*. Here ToS draws the sharp boundary outlined in 11.1. The number $i$ has *finite multiplicative order* ($i^4=1$)—an Element-role of the cyclic group $ℤ_4$; the number $\omega$ ($\omega^3=1$) is an Element-role of $ℤ_3$.[^1] Roots of unity are finite in order but require a finite algebraic extension as their carrier—unlike the rational elements of $\FF_p$. At the same time they *terminate* (a finite cycle, finite data), unlike $\sqrt2,\varphi$—role-limits of nonterminating processes of infinite multiplicative order.

This finite stability is seen in quaternions too. There exists a *rational* unit quaternion with coordinates $(\tfrac12,\tfrac12,\tfrac12,\tfrac12)$ whose norm equals $1$.[^2] In this geometric reading it realizes a rotation of finite order 3. And in the standard (icosahedral) reading, order 5 is rationally *unreachable*: it forces the golden quantity $x^2=x+1$, that is, a role-limit, not a finite rational Element.[^3]
The same demarcation as everywhere in Part XI: finite order is an Element; irrational necessity is a role-limit.

*Roots of unity ($i$: $ℤ_4$, $\omega$: $ℤ_3$) are Element-roles of finite multiplicative order, finitely actual, unlike the role-limits $\sqrt2,\varphi$. Order 3 is rationally realizable (a unit quaternion), order 5 is a role-limit (golden).*

**Formalization of the subtopic:** [[math/db/src/algebra/NormTowerUnits.v.md|NormTowerUnits.v]] · [[math/db/src/algebra/QuadraticFieldsQ.v.md|QuadraticFieldsQ.v]] · [[math/db/src/stdlib/CliffordCeiling.v.md|CliffordCeiling.v]] · [[math/db/src/stdlib/CliffordField.v.md|CliffordField.v]] · [[math/db/src/stdlib/EisensteinMUB.v.md|EisensteinMUB.v]] · [[math/db/src/stdlib/RationalQuaternions.v.md|RationalQuaternions.v]]

## The crystallographic restriction

### The Crystallographic Restriction: The Same Rule in Symmetry

*From the volume — [chapter 11.3, this section](<math/Volume/11 Algebra Fields Galois/03 Constructibility as Reachability by Degree 2 Greek Impossibilities.md#the-crystallographic-restriction-the-same-rule-in-symmetry>).*

The same type of rule—*an algebraic characteristic rules out a configuration*—governs the symmetries of lattices. A rotation of order $n$ preserving a plane lattice has, in the integer basis of the lattice, a matrix with *trace* $2\cos\tfrac{2\pi}{n}$; but the trace of an integer matrix is an *integer*. Hence $2\cos\tfrac{2\pi}{n}\inℤ$, which holds only for
$n\in\{1,2,3,4,6\}$.[^4] Lattice symmetry has no orders $5$ and $\geq7$—the famous exclusion of the fivefold axis.

And again the witness of the exclusion is the algebra of tier 2. For order $5$ the quantity $2\cos72^\circ=\tfrac{\sqrt5-1}{2}$ is *irrational* (golden), and therefore it cannot be the trace of an integer matrix.[^5] The same $\sqrt5$ that *permitted* the pentagon (tier 2 is reachable with compass) *rules out* the fivefold axis of a lattice (an irrational trace). One and the same algebraic fact—one geometry lets it in, the other rules it out, depending on which rule-criterion is applied (power of two versus integer trace).

*The crystallographic restriction is the same type of rule: the integrality of the trace admits only the orders $\{1,2,3,4,6\}$. Order 5 is ruled out by the irrationality of $2\cos72^\circ$ (golden). The algebraic fact about $\sqrt5$ permits the pentagon and rules out the fivefold axis.*

### Finite Symmetries and the Crystallographic Restriction

*From the volume — [chapter 12.3, this section](<math/Volume/12 Geometry Manifolds Lie Groups/03 Rotation Groups over Q So2 Quaternions Su2.md#finite-symmetries-and-the-crystallographic-restriction>).*

The group $\SO(2,ℚ)$ is dense, but almost all of its elements are of *infinite* order: the $3$-$4$-$5$ rotation never returns to the start (its angle is incommensurable with $\pi$).[^6] The question is: what *finite* orders are possible at all for a rotation that preserves a *lattice*? The answer is the famous *crystallographic restriction*: only $1,2,3,4,6$. The general trace (Niven) mechanism excludes all other orders; the exclusion of the axis $5$ is singled out separately as the “golden” obstruction.

The proof rests on the trace. A rotation preserving a lattice has, in an integer basis, an *integer trace*; and in the two-dimensional case the trace of a rotation by the angle $\theta$ equals $2\cos\theta$. Hence $2\cos\theta\inℤ\cap[-2,2]=\{-2,-1,0,1,2\}$, whence $\theta\in\{180^\circ,120^\circ,90^\circ,
60^\circ,0^\circ\}$—the orders $2,3,4,6,1$. The axis $5$ needs the trace $2\cos72^\circ=\tfrac{\sqrt5-1}{2}$—a root of the equation $x^2+x-1=0$, which has *no rational solution*. Therefore the fifth axis is incompatible with the lattice.[^7]

There is no contradiction here with §12.3.2: in $\SO(2,ℚ)$ *both* coordinates $(\cos\theta,\sin\theta)$ are rational, whereas a lattice is preserved by a matrix with a rational *trace* $1+2\cos\theta$—the irrational sine is absorbed by the choice of axis. That is why the rotation *of order 3* lives in $\SO(3,ℚ)$ (the matrix `cyc` is rational) even though $\sin120^\circ$ is irrational.

This is *the same* $\sqrt5$ that in 12.1 ruled out the regular pentagon on $ℤ^2$. The exclusion of the fifth axis, the absence of a rational pentagon, and the irrationality of the golden ratio are three faces of one fact: $x^2+x-1=0$ has no rational root (in Part XI this is the irreducible quadratic tier). The geometry of symmetry, lattice geometry, and the algebraic tier meet at one point.

*Only rotations of orders $1,2,3,4,6$ preserve a lattice: the integer trace ${}=2\cos\theta\in\{-2,…,2\}$; the axis $5$ requires $2\cos72^\circ$—a root of $x^2+x-1$ with no rational solution. The same $\sqrt5$ that rules out the pentagon (12.1).*

**Formalization of the subtopic:** [[math/db/src/geometry/RationalSO3.v.md|RationalSO3.v]] · [[math/db/src/stdlib/CrystallographicOrders.v.md|CrystallographicOrders.v]] · [[math/db/src/stdlib/CrystallographicRestriction.v.md|CrystallographicRestriction.v]] · [[math/db/src/stdlib/NivenGeneral.v.md|NivenGeneral.v]] · [[math/db/src/stdlib/NivenRationalCosine.v.md|NivenRationalCosine.v]]

## Formalization of the Topic

11 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/groups-symmetry|formalization database]].

[[math/db/src/algebra/NormTowerUnits.v.md|NormTowerUnits.v]] · [[math/db/src/algebra/QuadraticFieldsQ.v.md|QuadraticFieldsQ.v]] · [[math/db/src/geometry/RationalSO3.v.md|RationalSO3.v]] · [[math/db/src/stdlib/CliffordCeiling.v.md|CliffordCeiling.v]] · [[math/db/src/stdlib/CliffordField.v.md|CliffordField.v]] · [[math/db/src/stdlib/CrystallographicOrders.v.md|CrystallographicOrders.v]] · [[math/db/src/stdlib/CrystallographicRestriction.v.md|CrystallographicRestriction.v]] · [[math/db/src/stdlib/EisensteinMUB.v.md|EisensteinMUB.v]] · [[math/db/src/stdlib/NivenGeneral.v.md|NivenGeneral.v]] · [[math/db/src/stdlib/NivenRationalCosine.v.md|NivenRationalCosine.v]] · [[math/db/src/stdlib/RationalQuaternions.v.md|RationalQuaternions.v]]

<script src="/math/db/assets/math-cards.js?v=4c7eb58b5b" data-mc-boot></script>

---

[^1]: Here $i,\omega$ are taken as the standard roles of finite order, developing 11.1; their carrier fields are built in a separate layer ($ℚ[i]$—e.g., `stdlib/CliffordField.v`; $\omega$ lives in $ℚ(\sqrt{-3})$). The machine-confirmed positive layer of *this* chapter is quaternions, the norm identities, and finite fields (below).
[^2]: `order3_rational_quaternion` (`stdlib/RationalQuaternions.v`) formally proves $\mathrm{qnorm4}(\tfrac12,\tfrac12,\tfrac12,\tfrac12)=1$—rationality and unit norm; the reading as a rotation of order 3 ($120^\circ$) uses the standard interpretation of unit quaternions as the double cover of $SO(3)$.
[^3]: `order5_rotation_role_limit` (ibid.) formally proves the golden obstruction $\lnot\exists q\inℚ,\ q^2=q+1$—an echo of the crystallographic exclusion of the fivefold axis from 11.3; the full geometric classification of rational quaternions of order 5 is not built here.
[^4]: `stdlib/CrystallographicRestriction.v`: `crystallographic_restriction` (the condition of integrality of the trace) and `realizable_orders` (exactly $\{1,2,3,4,6\}$).
[^5]: `order5_forces_golden` and `no_rational_order5` (`stdlib/CrystallographicRestriction.v`): order $5$ forces a golden (irrational) value of the trace.
[^6]: `NivenRationalCosine.v`: `infinite_order_345`, `orbit_never_returns`—the orbit of $(3,4,5)$ does not return to $(1,0)$ (through a mod-$5$ invariant).
[^7]: `CrystallographicRestriction.v`: the trace recursion `tau_rec`, `order5_forces_golden`, `no_rational_golden` ($\nexists x\inℚ:\ x^2+x-1=0$), `no_rational_order5`, and `realizable_orders` ($1,2,3,4,6$ are realizable). See also `NivenGeneral.v`: $\cos(r\pi)\inℚ\Rightarrow \cos\in\{0,\pm\tfrac12,\pm1\}$.
