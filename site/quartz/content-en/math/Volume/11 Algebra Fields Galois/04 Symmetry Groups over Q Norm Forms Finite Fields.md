---
title: "Chapter 4. Symmetry Groups over Q; Norm Forms; Finite Fields"
lang: en
translationOf: "math/Том Математика/11 Алгебра, поля, Галуа/04 Группы симметрии над Q; норменные формы; конечные поля.md"
sourceBlob: 578d4f4766f08318ef616215e6a1b309f5a3f6d0
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

Chapter 11.3 spoke of *exclusions*: tier 3 is unreachable with compass and straightedge, and the fivefold axis is ruled out for a lattice. This is the negative side—what the algebraic tier does *not* let in. The present chapter turns to the *positive* side: which finite structures are *multiplicatively stable*—closed under multiplication, carrying a norm, having finite order.

The through-line of the chapter is *finite order*. The roots of unity $i,\omega$ have finite multiplicative order ($i^4=1$, $\omega^3=1$)—they are Element-roles, not role-limits. The norm form gives the rule $\norm{z\cdot w}=\norm z\cdot\norm w$, and the elements of unit norm are closed under multiplication—but only in the dimensions $1,2,4,8$ (the Hurwitz tower): in the dimensions $1,2,4$ they form a group, in dimension $8$ a Moufang loop. The finite field $\FF_p$ has a finite multiplicative group in which every nonzero element has finite order (Fermat’s little theorem). All three subjects concern one thing: *a finite, closed, multiplicatively stable structure*, maximally P4-actual.

*From the exclusions of the tier (11.3) to positive finite structures: roots of unity as Element-roles of finite order, norm forms (Hurwitz $1,2,4,8$), finite fields $\FF_p$. The through-line is finite multiplicative order.*

## Symmetries and Element-Roles of Finite Order

The crystallographically admissible orders $\{1,2,3,4,6\}$ of 11.3 are the orders of the finite *rotation groups* of a lattice: the cyclic $C_n$ for $n\in\{1,2,3,4,6\}$. The rotations themselves are symmetry-roles, and their order is the finite number of steps until the return to the initial state.

Among algebraic numbers, those that play such symmetries are special: they are the *roots of unity*. Here ToS draws the sharp boundary outlined in 11.1. The number $i$ has *finite multiplicative order* ($i^4=1$)—an Element-role of the cyclic group $ℤ_4$; the number $\omega$ ($\omega^3=1$) is an Element-role of $ℤ_3$.[^1] Roots of unity are finite in order but require a finite algebraic extension as their carrier—unlike the rational elements of $\FF_p$. At the same time they *terminate* (a finite cycle, finite data), unlike $\sqrt2,\varphi$—role-limits of nonterminating processes of infinite multiplicative order.

This finite stability is seen in quaternions too. There exists a *rational* unit quaternion with coordinates $(\tfrac12,\tfrac12,\tfrac12,\tfrac12)$ whose norm equals $1$.[^2] In this geometric reading it realizes a rotation of finite order 3. And in the standard (icosahedral) reading, order 5 is rationally *unreachable*: it forces the golden quantity $x^2=x+1$, that is, a role-limit, not a finite rational Element.[^3]
The same demarcation as everywhere in Part XI: finite order is an Element; irrational necessity is a role-limit.

*Roots of unity ($i$: $ℤ_4$, $\omega$: $ℤ_3$) are Element-roles of finite multiplicative order, finitely actual, unlike the role-limits $\sqrt2,\varphi$. Order 3 is rationally realizable (a unit quaternion), order 5 is a role-limit (golden).*

## Norm Forms and the Hurwitz Tower

A norm form is a rule of finite order in another sense: the *multiplicativity of the norm*. If each tuple of coordinates is assigned a norm $\norm{\cdot}$ such that $\norm{z\cdot w}=\norm z\cdot\norm w$, then the product of unit elements is again a unit—the unit sphere is closed under multiplication. ToS reads this as a *role-measure of finite order*: which dimensions admit such a multiplicatively stable multiplication.

The answer is the famous tower $1,2,4,8$, and in each storey multiplicativity is a concrete *identity* over $ℚ$:

- dimension $1$: $(ab)^2=a^2b^2$—the trivial norm;[^4]
- dimension $2$ (complex numbers): the two-square identity (Brahmagupta–Fibonacci), $\norm{z}=a^2+b^2$ is multiplicative;[^5]
- dimension $4$ (quaternions): Euler’s *four*-square identity, $\norm{z}=a^2+b^2+c^2+d^2$;[^6]
- dimension $8$ (octonions): Degen’s *eight*-square identity.[^7]

Multiplicativity immediately implies that the unit elements are *closed* under multiplication. In dimension $4$ (quaternions) they form a *group*; in dimension $8$ (octonions), where multiplication is nonassociative, they form a closed nonassociative structure—a *Moufang loop*, not a group.[^8] The classical Hurwitz theorem states that there are *no other* dimensions with a multiplicative norm over $ℚ$—only $1,2,4,8$.[^9]

An honest reservation about the tiers of formalization. The repository proves that the tower *exists*—the four identities and the closure of the units in $1,2,4,8$. *Exceptionality* (that the dimensions $3,5,6,7,…$ admit no norm) is the content of the Hurwitz theorem proper and is not formalized here as a general theorem; it is cited as a mathematical frame.[^10]

*A norm form is a rule-measure of finite order: the multiplicativity $\norm{z\cdot
w}=\norm z\cdot\norm w$. The identities $1,2,4,8$ (Brahmagupta, Euler, Degen) give the closure of the units; the exceptionality of these dimensions (Hurwitz) is a mathematical frame.*

## Finite Fields $\FF_p$

The third positive structure is the *finite field*. Take $ℤ/pℤ$ for a prime $p$: $\{0,1,…,p-1\}$ with addition and multiplication modulo $p$. This is a *field*—every nonzero element is invertible. ToS reads $\FF_p$ as a *role-field of finite order*: the whole structure is finite, actual, without any role-limit.

Invertibility is not an abstract postulate but a *computable* fact. For every prime $p$ the inverse of a nonzero $a$ is $a^{p-2}$—by Fermat’s little theorem. For $p=5$ and $p=7$ the inverses are also presented by an explicit table, and it is checked that every nonzero element has an inverse.[^11]

Finite order is seen in the multiplicative group $\FF_p^{\times}$. Classically it is cyclic of order $p-1$; the formal layer, however, proves a more modest but sufficient fact: every nonzero element returns to one in a number of steps dividing $p-1$—this is *Fermat’s little theorem*. For $p=5$ this is $a^4\equiv1$, for $p=7$, $a^6\equiv1$.[^12] This closes the gap that an earlier layer of Part XI honestly noted:
$\FF_p$ as a field is now built.

An honest reservation about the tiers: for every prime $p$ it is proved that the residues modulo $p$ form a field—the full set of field laws, the inverse $a^{p-2}$ of every nonzero element, exactly $p$ classes—and that the order of every nonzero element divides $p-1$.[^13] The primes $p=5,7$ stand alongside as samples with explicit tables of inverses and orders. Outside the formalization remain the cyclicity of $\FF_p^{\times}$ for an arbitrary prime (for $p=5,7$ it is checked: the generators $2$ and $3$) and the fields of $p^n$ elements for $n>1$.

*$\FF_p=ℤ/pℤ$ is a role-field of finite order: the nonzero elements are invertible (proved for every prime $p$), and every nonzero element has finite order dividing $p-1$ (Fermat; the cyclicity of $\FF_p^{\times}$ is a classical frame). A finite, actual structure without a role-limit.*

## E/R/R Analysis

Let us gather the structure of the chapter in the generating order.

| **Layer** | **Content** |
|---|---|
| *Rules* (L5) | the multiplicativity of the norm as a rule of finite order (the identities $1,2,4,8$); the group axioms of rotations; arithmetic modulo $p$ and invertibility as the rule of a field |
| *Roles* (L4) | norm form ${}={}$ role-measure of finite order; $i,\omega={}$ Element-roles of finite order ($ℤ_4,ℤ_3$); $\FF_p={}$ role-field of finite order; order of a symmetry ${}={}$ a role ($C_n$, $n\in\{1,2,3,4,6\}$) |
| *Elements* (L1${}+{}$P4) | finite data: the coordinates of quaternions/octonions in $ℚ$, the identities of squares, the elements $\{0,…,p-1\}$ and their inverses, roots of unity; “all dimensions with a norm” / “all $\FF_p$” as a completed object is *not* an Element |

**Well-formedness.** A structure is well-formed when it is closed and finite: the unit sphere is closed under multiplication (the multiplicativity of the norm); $\FF_p$ has inverses for all nonzero elements; a rotation group returns to the identity in a finite number of steps. Finite order is the common criterion of well-formedness.

**What it yields.** Roots of unity are finite Element-roles ($i^4=1$, $\omega^3=1$). Norm forms give the closure of the units in $1,2,4,8$ (Brahmagupta/Euler/Degen; in dimension 8 this is a Moufang loop). $\FF_p$ is a field for every prime $p$: the invertibility of the nonzero elements, Fermat, the order of an element divides $p-1$ (the cyclicity of $\FF_p^\times$ for an arbitrary $p$ is a classical frame). All are finitely actual and multiplicatively stable.

**Diagnosis.** Unlike 11.3 (exclusions of the tier), the error here would be a different one—to take norm forms or $\FF_p$ for *infinite* objects. ToS stresses their *finite order*: these are the most “earthly” algebraic roles—terminating and closed.

**Honest boundaries.** The exceptionality of the Hurwitz tower (*only* $1,2,4,8$) and the cyclicity of $\FF_p^{\times}$ for an arbitrary prime are mathematical frames; what is formalized are the identities $1,2,4,8$ and the structure of the units on each storey ($\{1,-1\}$ in dimension $1$, a group in dimensions $2$ and $4$, a Moufang loop in dimension $8$), as well as the field $\FF_p$ for every prime $p$ with the order of an element ($\FF_5,\FF_7$ are samples with tables). The roots of unity $i,\omega$ are taken as roles of finite order, developing 11.1.

*Finite multiplicative order is the common thread: roots of unity (Element-roles), norm forms ($1,2,4,8$), $\FF_p$ (the invertibility of the nonzero elements and Fermat for every prime $p$). The substantive core is a finite, closed, multiplicatively stable structure, not an infinite object.*

## Summary and Transition

The chapter has gathered the positive side of algebra over $ℚ$—finite multiplicatively stable structures. The roots of unity $i,\omega$ have turned out to be Element-roles of finite order ($ℤ_4,ℤ_3$), in sharp contrast with the role-limits $\sqrt2,\varphi$. Norm forms have given the Hurwitz tower $1,2,4,8$ with concrete identities (Brahmagupta, Euler, Degen) and the closure of the units. The finite fields $\FF_p$ (a field for every prime $p$; $p=5,7$ are explicit samples) have shown a finite multiplicative group with Fermat’s little theorem—closing the previously noted gap “there is no $\FF_p$.”

Next comes Chapter 11.5, the center of Part XI: the *Galois group*. The finite symmetries of this chapter will become there the symmetries of *roots*: for $ℚ[\sqrt2,\sqrt3]$ a genuine Galois correspondence will be presented (four automorphisms, the Klein group $V_4$, fixed subfields), and then the unsolvability of the quintic through a genuine engine of the derived series. From finite structures we will pass to finite *symmetries* organizing the roots of an equation.

*Roots of unity are finite Element-roles; norm forms are the tower $1,2,4,8$; $\FF_p$ is the invertibility of the nonzero elements and Fermat (for every prime $p$). Finite order is the thread of positive algebra. Such is the frame before the central chapter on the Galois group and the symmetries of roots.*

---

[^1]: Here $i,\omega$ are taken as the standard roles of finite order, developing 11.1; their carrier fields are built in a separate layer ($ℚ[i]$—e.g., `stdlib/CliffordField.v`; $\omega$ lives in $ℚ(\sqrt{-3})$). The machine-confirmed positive layer of *this* chapter is quaternions, the norm identities, and finite fields (below). The orders are proved in the same separate layer: $i^4=1$ with $i^2\ne1$—`gi_order4`, `gi_not_invol` (`stdlib/CliffordCeiling.v`); $\omega^3=1$ with $\omega\ne1$—`omega_is_element` (`stdlib/EisensteinMUB.v`); $ℚ[i]$ as a field—`Qi_field` (`algebra/QuadraticFieldsQ.v`).
[^2]: `order3_rational_quaternion` (`stdlib/RationalQuaternions.v`) formally proves $\mathrm{qnorm4}(\tfrac12,\tfrac12,\tfrac12,\tfrac12)=1$—rationality and unit norm. Order 3 is proved in `algebra/NormTowerUnits.v`: conjugation by this quaternion permutes the coordinates cyclically, $(w,x,y,z)\mapsto(w,z,x,y)$ (`qhalf_action_formula`); three conjugations in a row return every quaternion, one does not (`qhalf_rotation_has_order_3`). The reading of conjugation as a rotation of space by $120^\circ$ uses the standard interpretation of unit quaternions as the double cover of $SO(3)$.
[^3]: `order5_rotation_role_limit` (`stdlib/RationalQuaternions.v`) formally proves the golden obstruction $\lnot\exists q\inℚ,\ q^2=q+1$—an echo of the crystallographic exclusion of the fivefold axis from 11.3. That order 5 forces it is proved in `algebra/NormTowerUnits.v`: a rational quaternion whose fifth power is a scalar while it is not itself a scalar would give a rational root of $x^2=x+1$ (`order5_quaternion_forces_golden`); therefore there is no such quaternion (`no_rational_quaternion_of_order5`), and $q^5=1$ implies $q=1$ (`rational_quaternion_pow5_one`). The full list of orders attainable by rational quaternions is not built here.
[^4]: `one_square` (`stdlib/HurwitzTower.v`).
[^5]: `two_square` (ibid.).
[^6]: `four_square` and `euler_four_square` (`HurwitzTower.v`, `RationalQuaternions.v`).
[^7]: `eight_square` (`HurwitzTower.v`).
[^8]: `unit_quaternion_closed` (`RationalQuaternions.v`), `unit_octonion_closed` (`HurwitzTower.v`): the product of units is again a unit. In `algebra/NormTowerUnits.v` it is proved that the unit quaternions form a group (`unit_quaternions_form_group`), and that the unit elements of the eight-dimensional multiplication form a Moufang loop: a two-sided identity, the inverse through conjugation, the Moufang identity, and the absence of associativity (`unit_octonions_moufang_loop`). The multiplication is taken from the eight-square identity; its agreement with the standard multiplication table of the octonions has not been checked.
[^9]: The bridge to rotation groups: `foundation/NormFormTowerBridge.v` (5 Qed, 0 axioms)—the unit elements of the dimension-2 storey of the norm tower are closed under multiplication (`n2_rung_is_SO2Q_closure`), with the concrete triple $3{:}4{:}5$ ($(\tfrac35)^2+(\tfrac45)^2=1$, `unit_345_n2`) and the closure of the unit quaternions of storey 4 (`unit_quaternion_closed`). That this storey *is* $\mathrm{SO}(2,ℚ)$ is proved in `algebra/NormTowerUnits.v`: a $2\times2$ matrix with orthonormal columns and determinant $1$ is exactly the matrix of multiplication by a unit element of the storey (`SO2Q_iff_unit_of_rung2`), the product on the storey is the product of matrices (`rot_mul`), and $\mathrm{SO}(2,ℚ)$ is a commutative group (`SO2Q_group`). The algebraic *gate* for landing on this circle is `foundation/GapPythagoreanBoundary.v` (11 Qed, 0 axioms): for a traceless symmetric matrix with the rows $(\varepsilon,\delta)$ and $(\delta,-\varepsilon)$, the rationality of an eigenvalue $\Leftrightarrow$ the Pythagorean property ($\varepsilon^2+\delta^2$ is the square of a rational number) $\Leftrightarrow$ the discriminant is a perfect square (`gap_element_iff_pythagorean`, `gap_element_iff_disc_square`); the same triple $3{:}4{:}5$ (`bcs_345_element`). Landing on the circle and decidability over $ℤ$ are in `algebra/NormTowerUnits.v`: for $(\varepsilon,\delta)\ne(0,0)$ this matrix has a rational eigenvalue if and only if the direction $(\varepsilon,\delta)$ normalizes to a matrix from $\mathrm{SO}(2,ℚ)$ (`gap_matrix_gate`); for integer $\varepsilon,\delta$ the question of the eigenvalue is decidable (`gap_matrix_eigenvalue_decidable_Z`, through `gap_element_decidable_Z` and `gap_eig_iff_elementZ`). Machine-checked, 0 axioms.
[^10]: That is, the formal layer is *positive* (the identities $1,2,4,8$ and closure); the impossibility of the other dimensions is a classical result, not reformalized. Closure in dimension $1$ is `unit_one_closed`; the summary by storeys is `norm_tower_units_ladder` (`algebra/NormTowerUnits.v`): in dimension $2$ the units form a commutative group, in dimension $4$ a noncommutative group, in dimension $8$ a nonassociative Moufang loop.
[^11]: `F5_field` ($\mathtt{has\_inverses}\ 5\ \mathtt{inv5}$) and `F7_field` ($\mathtt{has\_inverses}\ 7\ \mathtt{inv7}$) in `algebra/FiniteFieldFp.v` (0 axioms): the inverses are given by the functions `inv5`, `inv7`, and zero has no inverse (`zero_no_inverse_F7`). For every prime $p$: `fp_inv_r` and `Fp_has_inverses` (`algebra/PrimeField.v`); the general inverse $a^{p-2}$ coincides with the tables (`general_inverse_is_inv5`, `general_inverse_is_inv7`); zero has no inverse for any modulus $p\ge2$ (`zero_no_inverse_general`).
[^12]: `fermat5` ($a^4\bmod5=1$ for $1\le a\le4$) and `fermat7` ($a^6\bmod7=1$ for $1\le a\le6$) in `FiniteFieldFp.v`. Thus every nonzero element has finite order dividing $p-1$. As a theorem on order this is stated for every prime $p$: `residue_order_divides` (`algebra/PrimeField.v`).
[^13]: `algebra/PrimeField.v`: `Fp_field`—$\FF_p$ as an instance of the same record `Field` as $ℚ$ and the quadratic extensions of 11.1 (the carrier is the natural numbers, equality is congruence modulo $p$, the inverse is $a^{p-2}$, from `fermat_little`, `numbertheory/EulerFermat.v`); in the record of residues $0,…,p-1$, `Fp_residues_field`; exactly $p$ classes, `Fp_exactly_p_classes`. Order: an exponent returns an element to the number one if and only if the order divides this exponent (`order_pow_one_iff`); every nonzero residue has an order, and it divides $p-1$ (`residue_order_divides`). The tables of orders and the generators for $p=5,7$: `F5_orders`, `F7_orders`, `F5_units_cyclic`, `F7_units_cyclic`.

---

Part: [[11 Algebra Fields Galois|Part XI. Algebra, Fields, Galois]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/11 Algebra Fields Galois/03 Constructibility as Reachability by Degree 2 Greek Impossibilities|Chapter 3. Constructibility as Reachability by Degree 2; Greek Impossibilities]] · [[math/Volume/11 Algebra Fields Galois/05 Galois Group Concrete Correspondence and Unsolvability of the Quintic|Chapter 5. Galois Group: Concrete Correspondence and Unsolvability of the Quintic]] →
