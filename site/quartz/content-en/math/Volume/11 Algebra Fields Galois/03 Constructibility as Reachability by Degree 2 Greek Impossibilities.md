---
title: "Chapter 3. Constructibility as Reachability by Degree 2; Greek Impossibilities"
lang: en
translationOf: "math/Том Математика/11 Алгебра, поля, Галуа/03 Конструктивность как достижимость степенью 2; греческие невозможности.md"
sourceBlob: 3f8f6eb3c5031727208e9b8c5154830af1f1278d
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

Chapters 11.1 and 11.2 gave two notions. Degree is a *tier*: the height of an extension over $ℚ$ (11.1). The minimal polynomial is a *rule* that tames a process of approximation and fixes the tier; the rational root test decides by divisibility whether the process will close in $ℚ$ (11.2). The present chapter unfolds these two notions into *geometry*.

The millennia-old “Greek impossibilities”—doubling the cube, trisecting the angle, constructing the regular heptagon—are presented by the classical tradition as problems that “could not be solved with compass and straightedge.” ToS redescribes them in the same optics that Part X applied to the strong axioms: this is *not a shortage of tools* but *theorems about the tier*. Compass and straightedge reach exactly the *tier-2 tower*; problems requiring *tier 3* lie outside it *structurally*. Impossibility here is a positive fact about the ceiling of the quadratic tower, not a missing skill.

*Constructibility is the role of reachability by tier 2 (the quadratic tower). The Greek impossibilities are not a shortage of tools but theorems about the tier: they require tier 3, which is structurally outside the quadratic tower.*

## Constructibility as Reachability by Degree 2

What can compass and straightedge do? Intersect lines with lines, lines with circles, circles with circles. Algebraically this means solving linear and *quadratic* equations: each newly constructed segment is obtained by extracting a *square* root from what has already been constructed. Hence each step of a construction raises the tier by exactly a factor of $2$, and the whole accessible domain is a *quadratic tower*

$$
ℚ = K_0 \subset K_1 \subset … \subset K_m, \quad [K_{i+1}:K_i]=2 .
$$

A number is constructible *if and only if* it lies in such a tower; and hence a necessary condition: its degree over $ℚ$ is a *power of two* $2^k$. This is the classical Gauss–Wantzel criterion; ToS reads it as the definition of a *role*: “constructible” means “reachable by tier $2^k$.”[^1]

The positive side: the regular *pentagon* can be constructed. The needed quantity—$2\cos72^\circ=\tfrac{\sqrt5-1}{2}$—lies in $ℚ[\sqrt5]$, that is, at tier 2, reachable by a single quadratic step. It is not rational (it requires $\sqrt5$), but neither is it above tier 2.[^2] The pentagon is the limiting “easy” case: the quadratic tower reaches it.

*Compass and straightedge solve quadratic equations—each step doubles the tier, and the domain is the quadratic tower ($2^k$). “Constructible” ${}={}$ the role of reachability by tier $2^k$. The pentagon ($ℚ[\sqrt5]$, tier 2) is reachable.*

## The Greek Impossibilities as Theorems about the Tier

The three famous problems break against one and the same ceiling: they require *tier 3*, while the quadratic tower gives only tiers of the form $2^k$.

**Doubling the cube (the Delian problem).** The edge of a cube of twice the volume is $\sqrt[3]{2}$—tier 3. No quadratic step reaches it: it is proved that there is no number with cube $2$ on any floor of any quadratic tower over $ℚ$.[^3] Any constructible quantity has a degree over $ℚ$ dividing some power of two $2^n$; degree $3$ cannot be such—hence $\sqrt[3]2$ lies outside any quadratic tower. The cube is not doubled.

**Trisecting the angle.** To divide $60^\circ$ into three is to construct $2\cos20^\circ$, a root of the cubic equation $q^3=3q+1$ (from $\cos60^\circ=4\cos^3 20^\circ-3\cos20^\circ$). This cubic *has no rational root*; and a cubic without a rational root is irreducible over $ℚ$, so $2\cos20^\circ$ is tier 3, outside the quadratic tower.[^4] Already $60^\circ$ cannot be trisected with compass and straightedge—hence there is no general procedure for an arbitrary angle (individual angles, say $90^\circ$, can be trisected).

**The regular heptagon.** It requires $2\cos\tfrac{2\pi}{7}$—a root of the cubic equation $q^3=-q^2+2q+1$, again *without a rational root*, again tier 3.[^5] The heptagon cannot be constructed with compass and straightedge.

A single diagnosis[^6]: all three are attempts to close a *cubic* process by *quadratic* means. Impossibility here is not “the Greeks failed to find something” but a *theorem about the tier*: tier 3 is structurally unreachable by the quadratic tower. The very polynomial rational root criterion of 11.2 (which in the monic form checks the integer divisors of the constant term, $\pm1,\pm2$) works here as a geometric exclusion.

*Doubling the cube ($\sqrt[3]2$), trisection ($2\cos20^\circ$), the heptagon
($2\cos\tfrac{2\pi}7$)—all require tier 3 (an irreducible cubic), outside the quadratic tower. Impossibility is a theorem about the tier, not a shortage of tools.*

## The Crystallographic Restriction: The Same Rule in Symmetry

The same type of rule—*an algebraic characteristic rules out a configuration*—governs the symmetries of lattices. A rotation of order $n$ preserving a plane lattice has, in the integer basis of the lattice, a matrix with *trace* $2\cos\tfrac{2\pi}{n}$; but the trace of an integer matrix is an *integer*. Hence $2\cos\tfrac{2\pi}{n}\inℤ$, which holds only for
$n\in\{1,2,3,4,6\}$.[^7] Lattice symmetry has no orders $5$ and $\geq7$—the famous exclusion of the fivefold axis.

And again the witness of the exclusion is the algebra of tier 2. For order $5$ the quantity $2\cos72^\circ=\tfrac{\sqrt5-1}{2}$ is *irrational* (golden), and therefore it cannot be the trace of an integer matrix.[^8] The same $\sqrt5$ that *permitted* the pentagon (tier 2 is reachable with compass) *rules out* the fivefold axis of a lattice (an irrational trace). One and the same algebraic fact—one geometry lets it in, the other rules it out, depending on which rule-criterion is applied (power of two versus integer trace).

*The crystallographic restriction is the same type of rule: the integrality of the trace admits only the orders $\{1,2,3,4,6\}$. Order 5 is ruled out by the irrationality of $2\cos72^\circ$ (golden). The algebraic fact about $\sqrt5$ permits the pentagon and rules out the fivefold axis.*

## E/R/R Analysis

Let us gather the structure of the chapter in the generating order.

| **Layer** | **Content** |
|---|---|
| *Rules* (L5) | the criterion of constructibility (each step is degree $2$; constructible $\Leftrightarrow$ tier $2^k$; Gauss–Wantzel); the rational root test (irreducible cubic $\Rightarrow$ tier 3, outside the tower); the rule of integrality of the trace ($2\cos\tfrac{2\pi}{n}\inℤ \Rightarrow n\in\{1,2,3,4,6\}$) |
| *Roles* (L4) | “constructible” ${}={}$ the role of reachability by tier $2^k$; Greek impossibility ${}={}$ a role requiring tier 3 (outside the tower); the order of a symmetry ${}={}$ a role under the rule of integer trace |
| *Elements* (L1${}+{}$P4) | at each stage, finite data: the constructed points/coordinates of a step, the coordinates of the pentagon in $ℚ[\sqrt5]$, the coefficients of the cubics, the integer traces of rotation matrices; “the set of all constructible numbers” as a completed object is *not* an Element |

**Well-formedness.** A construction is well-formed when each step is an extension of degree $2$ (an intersection of lines/circles); an impossibility is well-formed as a theorem about the tier (tier $3$ does not divide $2^k$); the exclusion of a symmetry is well-formed as a violation of the integrality of the trace. Each component belongs to exactly one E/R/R category.

**What it yields.** The pentagon: reachability of tier 2 ($ℚ[\sqrt5]$). Doubling the cube, trisection, the heptagon: nonconstructibility as tier 3 (irreducible cubics). The exclusion of the fivefold axis: the irrationality of $2\cos72^\circ$. A single mechanism: *the algebraic tier (or integrality) admits or rules out geometry*.

**Diagnosis.** The root error is “the Greek problems as unsolved constructions” (a lack of skill). ToS returns them to their category: these are *theorems about the tier*—a rule about the reachable degree, not a deficit of tools.

**Honest boundaries.** The full Gauss–Wantzel criterion (constructible $\Leftrightarrow$ $2^k$) and the theory of constructions in general form are not formalized here. The whole algebraic half of the criterion is formalized: not only do the three Greek cubics have no root in the tower `QuadTower` (while the pentagon equation is solved on the first floor $ℚ[\sqrt5]$), but also, through the invariance of dimension and the divisibility of degrees in `algebra/KroneckerTowerQuintic.v`, the **general obstruction of the $2^k$ tower** is proved with 0 axioms—if an irreducible polynomial $f\inℚ[x]$ has a root on a floor of height $h$ of a quadratic tower, then $\deg f \mid 2^h$ (`quad_tower_irreducible_root_deg_divides_pow2`), whence no irreducible polynomial whose degree has an odd prime divisor (degrees $3,5,6,7,\dots$, including $x^5-6x+3$) has a root in any quadratic tower (`odd_degree_irreducible_no_root_in_quad_tower`, `quintic_x5m6x3_no_root_in_quad_tower`). The geometric half—that a construction by compass and straightedge stays within such a tower, and that $2\cos20^\circ$, $2\cos\tfrac{2\pi}7$ are roots of the named equations—is a classical reduction outside the formalization. The crystallographic restriction is formalized as well—as a theorem about integer $2\times2$ matrices: the order of such a matrix is exactly one of $1,2,3,4,6$; that a symmetry of a plane lattice in its basis is an integer matrix, and that the trace of a rotation of order $n$ equals $2\cos\tfrac{2\pi}n$, is a classical reading outside the formalization. These are concrete shadows of the general criterion, not the criterion itself.

*Constructibility is the role of reachability by tier $2^k$; a Greek impossibility is a theorem about the required tier 3; the crystallographic exclusion is the same rule in symmetry. The substantive core is the algebraic tier as that which permits and rules out geometry.*

## Summary and Transition

The chapter has unfolded degree-as-tier into geometry. Compass and straightedge reach exactly the quadratic tower (tiers $2^k$); the pentagon lies in it, while doubling the cube, trisection, and the heptagon do not, since they require an irreducible cubic (tier 3). The Greek impossibilities have turned out to be not unsolved problems but *theorems about the tier*—a direct consequence of the rational root test of 11.2. The crystallographic restriction has shown the same type of rule in symmetry: the integrality of the trace admits only the orders $\{1,2,3,4,6\}$, and $\sqrt5$, by one and the same fact, permits the pentagon and rules out the fivefold axis.

Next comes Chapter 11.4: from the *exclusions* of tiers to *positive* structures of finite order. Symmetry groups over $ℚ$ (the orders $\{1,2,3,4,6\}$ as crystallographically admissible), norm forms and the Hurwitz tower ($1,2,4,8$—the dimensions with a multiplicative norm), Element-roles of finite order ($i,\omega$), and the finite fields $\mathbb{F}_p$. From “which tier is unreachable” we will pass to “which finite structure is multiplicatively stable.”

*Compass and straightedge ${}={}$ the quadratic tower; constructible ${}={}$ tier $2^k$; the Greek impossibilities ${}={}$ theorems about tier 3; the crystallographic exclusion ${}={}$ the integrality of the trace. The algebraic tier governs geometry—permitting the pentagon and ruling out doubling the cube, trisection, the heptagon, and the fivefold axis. Such is the frame before the passage to finite groups and norm forms.*

---

[^1]: The full Gauss–Wantzel criterion (constructible $\Leftrightarrow$ the degree is $2^k$, via a tower of quadratic extensions) is not formalized in the repository as a general theorem: its geometric half is not formalized—that a construction by compass and straightedge stays within such a tower. The algebraic half is formalized in full: in `algebra/QuadraticTower.v` a tower of quadratic extensions over $ℚ$ is built (`QuadTower`) together with the descent for cubics (`cubic_no_root_in_tower`), and in `algebra/KroneckerTowerQuintic.v` (217 Qed, 0 axioms) are proved a basis of size $2^h$ of every $h$-th floor (`quad_tower_has_pow2_basis`), the divisibility $\deg f \mid 2^h$ for any irreducible polynomial with a root in the tower (`quad_tower_irreducible_root_deg_divides_pow2`), and the general exclusion for any degree of the form $(2k+1)2^m$ with $k\ge 1$ (`odd_degree_irreducible_no_root_in_quad_tower`).
[^2]: `stdlib/ConstructiblePolygons.v`: $ℚ[\sqrt5]$ is modeled by pairs, `pentagon_in_Qsqrt5` places the pentagon quantity in $ℚ[\sqrt5]$, and `pentagon_no_rational` ($\lnot\exists q\inℚ,\ q^2+q-1=0$) shows that it is not reachable rationally—exactly tier 2 is needed. In terms of the tower: the equation $x^2+x=1$ has no rational root and has a root on the first floor $ℚ[\sqrt5]$ (`pentagon_root_on_first_floor`, `algebra/QuadraticTower.v`). The cyclotomic polynomials $\Phi_1,\Phi_2,\Phi_3,\Phi_4,\Phi_6$ and the quadratic Gauss periods for $\Phi_5$ are also gathered in `stdlib/qphysics/CyclotomicQ.v` (11 Qed, 0 axioms).
[^3]: `no_cbrt2_in_quadratic_tower` (`algebra/QuadraticTower.v`): on no floor of any tower of quadratic extensions over $ℚ$ is there a number with cube $2$; the first floor is `cbrt2_not_in_Qsqrt2` (`stdlib/CubicRoleLimit.v`). It is proved by the descent of a root to the floor below, without the multiplication law of degrees. Tier 3 of the number $\sqrt[3]2$ is `cbrt2_rung_three` (`algebra/FieldCbrt2.v`), the irreducibility of $x^3-2$ is `cbrt2_poly_irreducible` (`algebra/IrreducibilityQ.v`); see 11.2.
[^4]: `trisection_no_rational` (`stdlib/AngleTrisection.v`): $\lnot\exists q\inℚ,\ q^3=3q+1$ (proved by a parity analysis of the coprime numerator and denominator; the general monic/non-monic criterion and the decider are `MonicRationalRoot.v`, `H1AlgebraicElement.v`, `H1AlgebraicDecider.v`; see 11.2). A cubic without a rational root is irreducible (`cubic_irreducible_iff_no_root`; see 11.2) and has no root on any floor of a quadratic tower over $ℚ$ (`no_trisection_root_in_quadratic_tower`, `algebra/QuadraticTower.v`). That $2\cos20^\circ$ is a root of this equation is a classical reduction; it is not in the formalization.
[^5]: `heptagon_no_rational` (`stdlib/AngleTrisection.v`): $\lnot\exists q\inℚ,\ q^3=-q^2+2q+1$; there is no root on any floor of a quadratic tower over $ℚ$ either (`no_heptagon_root_in_quadratic_tower`, `algebra/QuadraticTower.v`).
[^6]: `greek_impossibilities` (`stdlib/AngleTrisection.v`)—a synthesis: the three cubics have no rational root; `greek_cubics_no_root_in_tower` (`algebra/QuadraticTower.v`): they have no root on any floor of any quadratic tower over $ℚ$.
[^7]: `stdlib/CrystallographicOrders.v`: the order of an integer $2\times2$ matrix is exactly one of $1,2,3,4,6$ (`integer_matrix_orders_exactly`); with determinant $1$ the trace sets the order—$2\mapsto1$, $-2\mapsto2$, $-1\mapsto3$, $0\mapsto4$, $1\mapsto6$ (`sl2z_order_trace`; the table stands in the place of $2\cos\tfrac{2\pi}{n}$, there is no cosine in the formalization); the trace of a power of the matrix obeys the recurrence of traces (`tau_is_trace_of_power`). `stdlib/CrystallographicRestriction.v`: `crystallographic_restriction` (a rational trace that returns to $2$ is an integer from $\{-2,-1,0,1,2\}$) and `realizable_orders` (the values $2,-2,-1,0,1$ return at steps $1,2,3,4,6$). That a symmetry of a plane lattice in its basis is an integer matrix is a classical reading: there is no lattice as an object in the formalization.
[^8]: `order5_forces_golden` and `no_rational_order5` (`stdlib/CrystallographicRestriction.v`): order $5$ forces a golden (irrational) value of the trace. In $ℚ[\sqrt5]$ this value has trace order exactly $5$ (`golden_trace_order_5`, `stdlib/CrystallographicOrders.v`); there is no integer matrix of order $5$, just as there are no orders from the seventh on (`no_integer_matrix_of_order_5`, `no_integer_matrix_of_order_ge_7`).

---

Part: [[11 Algebra Fields Galois|Part XI. Algebra, Fields, Galois]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/11 Algebra Fields Galois/02 Algebraic Number as Role Limit Minimal Polynomial|Chapter 2. Algebraic Number as Role-Limit; Minimal Polynomial]] · [[math/Volume/11 Algebra Fields Galois/04 Symmetry Groups over Q Norm Forms Finite Fields|Chapter 4. Symmetry Groups over Q; Norm Forms; Finite Fields]] →
