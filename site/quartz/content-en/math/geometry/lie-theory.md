---
title: "Lie Groups and Lie Algebras"
description: "Geometry › Lie Groups and Lie Algebras: Rational rotations SO(2, ℚ); Quaternions and the covering SU(2) → SO(3); The Lie algebra so(3) over ℚ; The isomorphism so(3) ≅ su(2); The exponential and the Cayley map."
translationOf: "math/geometry/lie-theory.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=ff19423258" data-mc-css>

A topic of the branch [[math/geometry/index|Geometry]]: 5 subtopics. The text is assembled from sections of chapters 12.3 and 12.4 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#rational-rotations-so2-ℚ" data-router-ignore data-no-popover="true">Rational rotations SO(2, ℚ)</a><a href="#quaternions-and-the-covering-su2--so3" data-router-ignore data-no-popover="true">Quaternions and the covering SU(2) → SO(3)</a><a href="#the-lie-algebra-so3-over-ℚ" data-router-ignore data-no-popover="true">The Lie algebra so(3) over ℚ</a><a href="#the-isomorphism-so3--su2" data-router-ignore data-no-popover="true">The isomorphism so(3) ≅ su(2)</a><a href="#the-exponential-and-the-cayley-map" data-router-ignore data-no-popover="true">The exponential and the Cayley map</a><a href="#err-analysis" data-router-ignore data-no-popover="true">E/R/R Analysis</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## Rational rotations SO(2, ℚ)

### Rotation as a Rational Point: The Group $\SO(2,ℚ)$

*From the volume — [chapter 12.3, this section](<math/Volume/12 Geometry Manifolds Lie Groups/03 Rotation Groups over Q So2 Quaternions Su2.md#rotation-as-a-rational-point-the-group-so2ℚ>).*

A rotation of the plane is given by a pair $(c,s)$ with $c^2+s^2=1$—the cosine and sine of the angle. ToS takes *rational* pairs of this kind: $\SO(2,ℚ)$ is the rational points of the unit circle (Chapter 12.1 has already enumerated them by the Pythagorean tree). The composition of rotations is a rule on pairs

$$
(c_1,s_1)\cdot(c_2,s_2) \;=\; (c_1c_2-s_1s_2,\; c_1s_2+s_1c_2),
$$

and it is *closed*: the product of two rational points of the circle is again on the circle. The reason is the *multiplicativity of the norm*, the two-square identity (Brahmagupta–Fibonacci)

$$
(c_1^2+s_1^2)(c_2^2+s_2^2) = (c_1c_2-s_1s_2)^2 + (c_1s_2+s_1c_2)^2 .
$$

The identity is $(1,0)$; the inverse of $(c,s)$ is the conjugate $(c,-s)$. Thus rational rotations have the group operations—closure, identity, and inverse—without recourse to $ℝ$ (the full `Record Group` for $\SO(2,ℚ)$ is assembled as a separate framework).[^1]

This structure has a subtlety important for ToS. Its points lie on the circle *densely* (the mathematical reading), but the “nice” angles are *not* rational points: neither $60^\circ$ (it needs $\tfrac{\sqrt3}{2}$) nor $45^\circ$ (it needs $\tfrac{\sqrt2}{2}$). The rotation by $60^\circ$ is not a rational point—exactly the same $\sqrt3$ barrier that in 12.1 kept the equilateral triangle off the lattice.[^2] Rational points carry symmetry *not* where the classical theory expects it—and this already foreshadows the restriction on finite orders (§12.3.4).

*$\SO(2,ℚ)$ is the group of rational points of the circle (closure under the multiplicative norm, inverse ${}=$ conjugate). It is dense, but $60^\circ/45^\circ$ are not its points ($\sqrt3,\sqrt2$): the same barrier as in 12.1.*

**Formalization of the subtopic:** [[math/db/src/stdlib/CircleRotation.v.md|CircleRotation.v]] · [[math/db/src/stdlib/RationalRotationGroup.v.md|RationalRotationGroup.v]]

## Quaternions and the covering SU(2) → SO(3)

### Quaternions and the Double Cover $\SU(2)\to\SO(3)$

*From the volume — [chapter 12.3, this section](<math/Volume/12 Geometry Manifolds Lie Groups/03 Rotation Groups over Q So2 Quaternions Su2.md#quaternions-and-the-double-cover-su2toso3>).*

In three dimensions rotations are encoded by *quaternions*—quadruples $q=(w,x,y,z)\inℚ^4$ with the Hamilton product. ToS keeps them over $ℚ$: they are *finite data*, not points of a smooth group. The norm $\norm{q}^2=w^2+x^2+y^2+z^2$ is *multiplicative*—this is *Euler’s four-square identity*, a direct analogue of the two squares of §12.3.2:

$$
\norm{q_1}^2 \norm{q_2}^2 \;=\; \norm{q_1 q_2}^2 .
$$

Therefore the unit quaternions ($\norm{q}^2=1$) are closed under multiplication—they form $\SU(2)\cong\Spin(3)$, set up in ToS as a *record* with proved group axioms.[^3]

How does a unit quaternion *rotate*? By conjugation. A pure quaternion $v=(0,a,b,c)$ is a vector of $ℚ^3$, and the map $v\mapsto q v \bar q$ takes a vector to a vector of the same length: the multiplicativity of the norm gives $\norm{q v\bar q}^2=\norm{q}^4\norm{v}^2=\norm{v}^2$ for $\norm{q}^2=1$. This is precisely a rotation—an Element proof, without matrices and without $\cos/\sin$.[^4]

And here is the key point: $q$ and $-q$ define *one and the same* rotation, since $(-q) v \overline{(-q)} =
q v \bar q$. This is the *double cover* $\SU(2)\to\SO(3)$—exactly $2{:}1$.[^5] A concrete witness is the unit quaternion $(\tfrac12,\tfrac12,\tfrac12,\tfrac12)$: its cube equals $-1$, and conjugation by it is the rotation by $120^\circ$ about the axis $(1,1,1)$—an element *of order 3* of the group $\SO(3,ℚ)$. On the matrix side this is the cyclic permutation matrix: orthogonal, with determinant $1$ and cube $=I$.[^6]

*Quaternions over $ℚ$: the norm is multiplicative (four squares), and the unit ones form $\SU(2)$; conjugation $q v\bar q$ rotates (an isometry); $q$ and $-q$ give one rotation—the double cover $\SU(2)\to\SO(3)$. $(\tfrac12,\tfrac12,\tfrac12,\tfrac12)$ is a rotation of order 3.*

**Formalization of the subtopic:** [[math/db/src/gauge/SU2Group.v.md|SU2Group.v]] · [[math/db/src/geometry/QuaternionRotation.v.md|QuaternionRotation.v]] · [[math/db/src/geometry/RationalSO3.v.md|RationalSO3.v]] · [[math/db/src/stdlib/GroupTheory.v.md|GroupTheory.v]] · [[math/db/src/stdlib/RationalQuaternions.v.md|RationalQuaternions.v]]

## The Lie algebra so(3) over ℚ

### The Bracket as an Infinitesimal Rule: $\so(3)$ over $ℚ$

*From the volume — [chapter 12.4, this section](<math/Volume/12 Geometry Manifolds Lie Groups/04 Lie Algebra and Infinitesimal Structure.md#the-bracket-as-an-infinitesimal-rule-so3-over-ℚ>).*

Classically an element of a Lie algebra is a tangent vector at the identity of the group: the derivative $\tfrac{d}{dt}\big|_{0}R(t)$ of a one-parameter family of rotations. To take the derivative in the classical form is to take a limit, relying on the layer over $ℝ$. ToS makes the reverse move: it gives the algebra *directly* as a finite operation. The algebra $\so(3)$ is simply $ℚ^3$ with the *bracket* equal to the *cross product*:

$$
[a,b] \;=\; a\times b \;=\;
  (a_2 b_3 - a_3 b_2,\; a_3 b_1 - a_1 b_3,\; a_1 b_2 - a_2 b_1).
$$

No limit at all: the bracket is a finite rational rule over triples of coordinates.[^7]

The content of the algebra lies in the *structure constants*. On the basis $e_1,e_2,e_3$ the bracket is closed and cyclic:

$$
[e_1,e_2]=e_3,\quad [e_2,e_3]=e_1,\quad [e_3,e_1]=e_2
$$

(that is, $[e_i,e_j]=\varepsilon_{ijk}e_k$ with the Levi-Civita symbol). This is the *rule* from which the whole rotation group grows; it is integer-valued and is checked by ring arithmetic.[^8]

The bracket satisfies the axioms of a Lie algebra—and all of them are proved over $ℚ$ without axioms of the theory: *antisymmetry* $[a,b]=-[b,a]$ (and $[a,a]=0$); *bilinearity* in both arguments; and, most importantly, the *Jacobi identity*

$$
[a,[b,c]] + [b,[c,a]] + [c,[a,b]] \;=\; 0,
$$

which replaces associativity in the world of brackets. The algebra is *non-abelian*: $[e_1,e_2]=e_3\neq -e_3=[e_2,e_1]$.[^9] Before us is the *full set of axioms* of a Lie algebra for this concrete rational example—the infinitesimal rule of symmetry, entirely on finite rational data.

*$\so(3)$ over $ℚ$ is $(ℚ^3,\times)$: the bracket as a finite rule, the structure constants $[e_i,e_j]=\varepsilon_{ijk}e_k$, antisymmetry, bilinearity, Jacobi, the non-abelian character—without a limit and without axioms.*

**Formalization of the subtopic:** [[math/db/src/geometry/LieAlgebraSO3.v.md|LieAlgebraSO3.v]]

## The isomorphism so(3) ≅ su(2)

### $\so(3)\cong\su(2)$: The Cover Is Invisible Infinitesimally

*From the volume — [chapter 12.4, this section](<math/Volume/12 Geometry Manifolds Lie Groups/04 Lie Algebra and Infinitesimal Structure.md#so3congsu2-the-cover-is-invisible-infinitesimally>).*

The algebra of §12.4.2 has a second name—$\su(2)$. The generators of $\su(2)$ (the anti-Hermitian matrices $T_k=-\tfrac{i}{2}\sigma_k$ on the Pauli basis) obey *the same* structure constants $[T_i,T_j]=\varepsilon_{ijk}T_k$. The cross product on $ℚ^3$ is their common rational realization: one and the same table of brackets $\varepsilon_{ijk}$ is both $\so(3)$ and $\su(2)$.[^10]

This clarifies the double cover of Chapter 12.3 from another side. At the *group* level $\SU(2)\to\SO(3)$ is a $2{:}1$ map ($q$ and $-q$ are one rotation). But at the *infinitesimal* level the cover *disappears*: $\SU(2)$ and $\SO(3)$ have *one and the same* Lie algebra. The cover is a global (topological) phenomenon; the bracket does not see it. The algebra is a local rule common to the group and its cover; what distinguishes them is only the global gluing, to which the bracket is insensitive.

*$\so(3)\cong\su(2)$ is one rational bracket $\varepsilon_{ijk}$. The double cover $\SU(2)\to\SO(3)$ is global (topological) and infinitesimally invisible: the group and its cover have one Lie algebra.*

**Formalization of the subtopic:** [[math/db/src/geometry/LieAlgebraSO3.v.md|LieAlgebraSO3.v]]

## The exponential and the Cayley map

### The Exponential as a Role-Limit; the Cayley Map

*From the volume — [chapter 12.4, this section](<math/Volume/12 Geometry Manifolds Lie Groups/04 Lie Algebra and Infinitesimal Structure.md#the-exponential-as-a-role-limit-the-cayley-map>).*

The algebra is an infinitesimal rule; the group is its *integral*. The classical bridge is the *exponential* $\exp\colon\g\to G$: for $\so(2)$ it is $\exp(\theta J)=\cos\theta\cdot I +
\sin\theta\cdot J$—the rotation by the angle $\theta$. But $\cos\theta,\sin\theta$ for rational $\theta$ are almost always irrational (§12.3): the analytic exponential *goes out into the continuum*—it is a *role-limit*, like the Cauchy process in Part IV.

ToS holds the bridge by a *rational* map—*Cayley’s*. In two dimensions this is the already familiar map $t\mapsto\bigl(\tfrac{1-t^2}{1+t^2},\tfrac{2t}{1+t^2}\bigr)$ of §12.3.2, which lands exactly on the rational points of $\SO(2,ℚ)$. In three dimensions, for a skew-symmetric matrix $K=\hat v$ (the image of a vector $v\inℚ^3$, an element of $\so(3)$), the Cayley transform

$$
R \;=\; (I-K)(I+K)^{-1}
$$

gives a *rational* rotation matrix. To stay within ring arithmetic (without inverting matrices), we work with the numerator $N=(1+\norm{v}^2) R$ and prove the *ring identity*

$$
N^{\mathsf T} N \;=\; (1+\norm{v}^2)^2  I,\quad \det N = (1+\norm{v}^2)^3,
$$

whence $R=N/(1+\norm{v}^2)\in\SO(3,ℚ)$: it is orthogonal with determinant $+1$. The normalization is the rational denominator $1+\norm{v}^2>0$; for $v=(1,0,0)$ the result is the rotation by $90^\circ$ about the $x$-axis.[^11] Thus the Lie algebra of §12.4.2 is *joined* to the rotation group of 12.3 by the rational Cayley bridge—without any exponential.[^12]

*The honest boundary.* Cayley is not the whole exponential: it misses the rotations by $\pi$ (the antipodal points, where $\norm{v}^2\to\infty$), and the analytic $\exp$ over $ℝ$ remains a role-limit. The Lie correspondence “algebra ${}\leftrightarrow{}$ group” in full smooth generality is the continuum price, to which the part will return in 12.6.

*The exponential $\exp\colon\g\to G$ needs $\cos/\sin$—a role-limit; the rational replacement is Cayley: in 2D the map of the circle, in 3D $R=(I-K)(I+K)^{-1}$ with the ring identity $N^{\mathsf T}N=(1+\norm{v}^2)^2 I$. The bridge algebra ${}\to{}$ group is rational; the full $\exp$ over $ℝ$ is a role-limit.*

**Formalization of the subtopic:** [[math/db/src/foundation/CayleyFourierMassBridge.v.md|CayleyFourierMassBridge.v]] · [[math/db/src/foundation/CayleyGeometrySpectralBridge.v.md|CayleyGeometrySpectralBridge.v]] · [[math/db/src/foundation/ThreeFifthsUnification.v.md|ThreeFifthsUnification.v]] · [[math/db/src/geometry/CayleySO3.v.md|CayleySO3.v]] · [[math/db/src/stdlib/RationalRotationGroup.v.md|RationalRotationGroup.v]]

## E/R/R Analysis

The E/R/R analysis of chapters 12.3 and 12.4: this is their home topic — its subtopics take up most of the chapter.

### E/R/R Analysis (chapter 12.3)

*From the volume — [chapter 12.3, this section](<math/Volume/12 Geometry Manifolds Lie Groups/03 Rotation Groups over Q So2 Quaternions Su2.md#err-analysis>).*

Let us assemble the structure of the chapter in the generating order.

| **Layer** | **Content** |
|---|---|
| *Rules* (L5) | the norm $c^2+s^2=1$, $\norm{q}^2=1$ and its multiplicativity (the two-/four-square identities); the group axioms (`Record Quaternion`); the rule of conjugation $v\mapsto q v\bar q$; the trace rule $2\cos\theta\inℤ$ (the crystallographic restriction) |
| *Roles* (L4) | rotation ${}={}$ role-symmetry; rotation group ${}={}$ role-symmetry ($\SO(2,ℚ)$, $\SU(2)$, quaternions); double cover ${}={}$ role-map $2{:}1$; admissible order ${}={}$ role-restriction ($1,2,3,4,6$) |
| *Elements* (L1${}+{}$P4) | finite data over $ℚ$: rational points $(c,s)$, quaternions $(w,x,y,z)$, matrices of $\SO(3,ℚ)$, elements and orders of finite groups; the continuous $\SO(2)/\SO(3)/\SU(2)$ over $ℝ$ are *not* Elements |

**Well-formedness.** The group is well-formed by the axioms (closure through the multiplicativity of the norm, identity, inverse-as-conjugate; `Record Quaternion` with associativity). The cover is well-formed as a $2{:}1$ map. The restriction on the order is well-formed: an integer trace admits only $\{-2,…,2\}$.

**What it yields.** $\SO(2,ℚ)$ is a group of rational points; $\SU(2)$/quaternions give a record and the double cover $\SU(2)\to\SO(3)$ (0 axioms in the geometric layer); the crystallographic restriction gives the orders $1,2,3,4,6$ and the exclusion of the axis $5$ ($\sqrt5$).

**Diagnosis.** The root error is the reification of *the rotation group as a smooth continuum body*. ToS returns it to its category: the group is a rational structure of symmetries (points ${}+{}$ the rule of the norm), and the smooth Lie group is a role-limit.

**Honest boundaries.** The continuous $\SO(2)/\SO(3)/\SU(2)$ as smooth manifolds, rotations by an arbitrary angle ($\cos\theta,\sin\theta$ irrational), and the analytic exponential are role-limits (the continuum price of Part X). The full map is in 12.6.

*A rotation group is a role-symmetry with a rational bearer, closed under the multiplicative norm; the $2{:}1$ cover and the orders $1,2,3,4,6$ are concrete. The smooth Lie group is a role-limit.*

### E/R/R Analysis (chapter 12.4)

*From the volume — [chapter 12.4, this section](<math/Volume/12 Geometry Manifolds Lie Groups/04 Lie Algebra and Infinitesimal Structure.md#err-analysis>).*

Let us assemble the structure of the chapter in the generating order.

| **Layer** | **Content** |
|---|---|
| *Rules* (L5) | the bracket $[a,b]=a\times b$ and the structure constants $[e_i,e_j]=\varepsilon_{ijk}e_k$; the axioms of a Lie algebra (antisymmetry, bilinearity, Jacobi); the Cayley transform $R=(I-K)(I+K)^{-1}$ as the rule of transition algebra ${}\to{}$ group |
| *Roles* (L4) | Lie algebra ${}={}$ role-infinitesimal (the tangent rule at the identity); bracket ${}={}$ the rule of infinitesimal symmetry; $\exp={}$ role-limit (the bridge to the group); Cayley ${}={}$ its rational replacement; $\so(3)\cong\su(2)={}$ the common role of the group and its cover |
| *Elements* (L1${}+{}$P4) | finite data over $ℚ$: vectors $(x,y,z)\inℚ^3$, the integer structure constants $\varepsilon_{ijk}$, the rational Cayley numerator $N$; the analytic $\exp$ and the smooth Lie correspondence over $ℝ$ are *not* Elements |

**Well-formedness.** The algebra is well-formed by the axioms: antisymmetry $[a,b]=-[b,a]$ and the Jacobi identity (which replaces associativity). The transition is well-formed: $N^{\mathsf T}N=(1+\norm{v}^2)^2 I$ and $\det N=(1+\norm{v}^2)^3$ give, after normalization, $R\in\SO(3,ℚ)$.

**What it yields.** $\so(3)\cong\su(2)$ over $ℚ$ is a full Lie algebra (structure constants, Jacobi), 0 axioms, the only one in the library. The Cayley map is a rational bridge algebra ${}\to{}$ group in 2D and 3D, 0 axioms.

**Diagnosis.** The root error is the reification of *the Lie algebra as a limit object of analysis* (the tangent space of a smooth manifold). ToS returns it to its category: the bracket is a finite infinitesimal rule; the exponential is a role-limit.

**Honest boundaries.** The analytic $\exp$ (the series, $\cos/\sin$), the rotations by $\pi$ for Cayley, and the smooth Lie correspondence “algebra ${}\leftrightarrow{}$ group” over $ℝ$ are role-limits (the continuum price of Part X). The full map is in 12.6.

*The Lie algebra is an infinitesimal rule (a bracket over $ℚ$, Jacobi); $\so(3)\cong\su(2)$ is concrete; the bridge to the group is the rational Cayley map. The analytic exponential and the smooth correspondence are role-limits.*

## Formalization of the Topic

14 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/lie-theory|formalization database]].

[[math/db/src/algebra/NormTowerUnits.v.md|NormTowerUnits.v]] · [[math/db/src/foundation/CayleyFourierMassBridge.v.md|CayleyFourierMassBridge.v]] · [[math/db/src/foundation/CayleyGeometrySpectralBridge.v.md|CayleyGeometrySpectralBridge.v]] · [[math/db/src/foundation/ThreeFifthsUnification.v.md|ThreeFifthsUnification.v]] · [[math/db/src/gauge/SU2Group.v.md|SU2Group.v]] · [[math/db/src/geometry/CayleySO3.v.md|CayleySO3.v]] · [[math/db/src/geometry/LieAlgebraSO3.v.md|LieAlgebraSO3.v]] · [[math/db/src/geometry/QuaternionRotation.v.md|QuaternionRotation.v]] · [[math/db/src/geometry/RationalSO3.v.md|RationalSO3.v]] · [[math/db/src/stdlib/CircleRotation.v.md|CircleRotation.v]] · [[math/db/src/stdlib/GroupTheory.v.md|GroupTheory.v]] · [[math/db/src/stdlib/PythagoreanTriples.v.md|PythagoreanTriples.v]] · [[math/db/src/stdlib/RationalQuaternions.v.md|RationalQuaternions.v]] · [[math/db/src/stdlib/RationalRotationGroup.v.md|RationalRotationGroup.v]]

<script src="/math/db/assets/math-cards.js?v=e361d79dfb" data-mc-boot></script>

---

[^1]: `RationalRotationGroup.v`: `rotation_compose_closed` (closure through the two squares), `rotation_identity`, `rotation_inverse`; the Cayley map $\bigl(\tfrac{1-t^2}{1+t^2},\tfrac{2t}{1+t^2}\bigr)$ gives an explicit rational family (`cayley_on_circle`—the integer subfamily $t\inℤ$ is machine-checked; the full $t\inℚ$ is a mathematical reading).
[^2]: `RationalRotationGroup.v`: `no_rational_60` ($\nexists y\inℚ:\ (\tfrac12)^2+y^2=1$). `CircleRotation.v`: `sqrt2_rotation_role_limit` ($45^\circ$ is not rational); on the other hand, `rotation_third`/`rotation_quarter`—rotations by $1/3$ and $1/4$ of a turn return after a finite number of steps.
[^3]: The scalar identity is `euler_four_square` (`RationalQuaternions.v`). The group as a record is `SU2Group.v`: `Record Quaternion`, `qmul_assoc`, `qconj_involutive`, `is_unit`, `qnorm_mul` (the norm is multiplicative), and `unit_closed` (the unit quaternions are closed under multiplication).
[^4]: `QuaternionRotation.v` (0 axioms): `rotation_scales_norm` ($\norm{q v\bar q}^2=\norm{q}^2(\norm{q}^2\norm{v}^2)$) and `rotation_preserves_norm` (an isometry for $\norm{q}^2=1$); `conjugate_action_pure` (the image of a pure quaternion is pure). The imaginary units: `qi_squared` ($i^2=-1$), `qij` ($ij=k$), and so on.
[^5]: `QuaternionRotation.v`: `double_cover` ($\mathrm{Heq} ((-q) v \overline{(-q)})  (q v \bar q)$). This is the geometric side of the same $2{:}1$ feature with which, in physics, the spinor sign is connected: a turn by $2\pi$ changes the sign of the quaternion, a turn by $4\pi$ restores it.
[^6]: `QuaternionRotation.v`: `qhalf_cube` ($q^3=-1$), `rotation_order3`. The matrix side is `RationalSO3.v` (0 axioms): `cyc` (the permutation matrix), `cyc_orthogonal`, `cyc_det`${}=1$, `cyc_order3` ($\mathrm{cyc}^3=I$); the family `rot_z` embeds $\SO(2,ℚ)\subset\SO(3,ℚ)$.
[^7]: `LieAlgebraSO3.v` (0 axioms): `Record V3` ($ℚ^3$), `bracket` (the cross product), the generators `e1`,`e2`,`e3`.
[^8]: `LieAlgebraSO3.v`: `bracket_e1_e2`, `bracket_e2_e3`, `bracket_e3_e1`—the structure constants $\varepsilon_{ijk}$.
[^9]: `LieAlgebraSO3.v`: `bracket_antisym`, `bracket_self_zero`, `bracket_add_l`/`bracket_scale_l` (and the right-hand versions), `jacobi` (the Jacobi identity), and `so3_nonabelian`. In the geometric layer of ToS this is the basic Lie algebra with a bracket and Jacobi.
[^10]: `LieAlgebraSO3.v`: the basis brackets `bracket_e1_e2` and so on are the structure constants common to $\so(3)$ and $\su(2)$ (the definition `structure_constant_123`). What is formalized is the rational $\so(3)$ model ($ℚ^3$ with the bracket); the coincidence with $\su(2)$ is a mathematical reading of the same structure constants, not a separate formalization of the Pauli matrices over $ℂ$.
[^11]: `CayleySO3.v` (0 axioms): `cay_num` (the Cayley numerator), `cay_orthogonal_scaled` ($N^{\mathsf T}N=(1+\norm{v}^2)^2 I$—the ring identity), `cay_det_scaled`, `cay_identity` ($v=0\mapsto I$), and the concrete `rot90x`. The two-dimensional map is `cayley_on_circle` (`RationalRotationGroup.v`).
[^12]: The same rational Cayley bridge on $\SO(2,ℚ)$ recurs in cross-links beyond geometry: `foundation/CayleyGeometrySpectralBridge.v` (6 Qed, 0 axioms)—the Cayley spectral point lies on $\SO(2,ℚ)$ and composes there (`spectral_composes_in_SO2Q`, `mass_4_is_rotation`); `CayleyFourierMassBridge.v` (9 Qed) links Cayley $\leftrightarrow$ Fourier $\leftrightarrow$ lattice mass (`cayley_fourier_is_mass`, `lattice_masses_pythagorean`); `ThreeFifthsUnification.v` (5 Qed) brings together the value $3/5$ in the Born/Schrödinger/Cayley readings (`three_fifths_unification`). All are 0 axioms, machine-checked; these are observational cross-bridges (some of them gravitate toward physics), not new theorems.
