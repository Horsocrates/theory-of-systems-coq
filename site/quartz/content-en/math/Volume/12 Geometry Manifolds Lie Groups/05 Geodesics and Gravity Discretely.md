---
title: "Chapter 5. Geodesics and Gravity, Discretely"
lang: en
translationOf: "math/Том Математика/12 Геометрия, многообразия, группы Ли/05 Геодезические и гравитация дискретно.md"
sourceBlob: 6a2668cc886081cd7c5798aa5e509c03d0afbb85
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

Chapters 12.3–12.4 built the symmetries of geometry—rotation groups and their Lie algebra. Now Part XII passes to *motion through geometry*: to *geodesics* (the straightest paths) and to the way curvature (12.2) manifests itself as *gravity*. The classical theory takes a geodesic as the solution of a differential equation on a smooth manifold, and gravity as the continuous Einstein equation for the curvature tensor. ToS makes a discrete move:

- a “geodesic” is a *role-extremal*—the shortest *discrete* path (the limit of discrete paths), or a rational orbital extremal;
- “gravity” is *curvature-as-defect* (12.2): the Regge angular defect *is* gravitational curvature, and the Regge action is the discrete analogue of Einstein–Hilbert;
- “tides” are *geodesic deviation*: the divergence of neighboring paths *is* curvature—the Element side of the identity “gravity ${}={}$ curvature”;
- the smooth geodesic equation, the continuous Einstein equation, and the curvature tensor over $ℝ$ are *role-limits* (the continuum price of Part X), whose map is given in 12.6.

*A reservation about the boundary of the volume.* The dynamics of gravity is the subject of physics. Here Part XII only *closes the geometric thread*: the geodesic as an extremal and the identity “curvature-defect ${}={}$ gravity,” over $ℚ$ and with reference to the already built Regge layer; the full physics is not duplicated.

*A geodesic is a role-extremal (the shortest discrete path); gravity is curvature-defect (Regge); tides are geodesic deviation. The smooth Einstein equation is a role-limit; the dynamics is the subject of physics.*

## The Geodesic as a Role-Extremal

A geodesic is an *extremal*: the shortest (or straightest) path between points. ToS holds it *discretely*, and it has two faces.

*The first is the shortest discrete path.* A path is a finite list of rational points; its length is the sum of the distances (rational, in the $\ell^1$ metric, without roots). Then it is provable that *every* path is at least as long as the straight distance between its endpoints, that the two-point path (the one-step realization of the distance) *attains* this minimum, and that inserting a point *on* a segment does not change the length. The proved finite core is precisely this *minimality* and *invariance under refinement*; “the limit of discrete paths” is a role-reading of this core (in $\ell^1$ the minimum is attained already at every finite stage).[^1] Straightness ceases to be a differential condition and becomes a *rule*: the triangle inequality rules out any shortcut by way of a detour.

*The second is the rational orbital extremal.* A geodesic in a gravitational field is an orbit, an extremal of the effective potential. ToS computes it over $ℚ$ on concrete examples: the effective potential, the radius of the innermost stable circular orbit (ISCO), Kepler’s law $T^2/r^3$—all in rational quantities.[^2] Both faces are one role: a geodesic is an *extremal*, realized over $ℚ$ as the shortest discrete path or as a rational orbit, not as the solution of a continuum equation.

*A geodesic is a role-extremal: the shortest discrete path (every path $\geq$ the straight one, invariance under refinement—the limit of discrete paths) or a rational orbit (ISCO, Kepler $T^2/r^3$). Straightness is a rule (the triangle inequality), not a differential condition.*

## Deviation and Tides: Curvature as Force

How does a geodesic “know” about curvature? From *deviation*: two neighboring geodesics in a curved space approach or diverge, and the rate of their divergence *is* curvature. This is the geometric name of the *tidal force*: gravity is felt not as an absolute acceleration (free fall removes it—the equivalence principle) but as the *relative* acceleration of neighboring paths.

ToS holds this too discretely and rationally. On a flat patch parallel paths keep their distance (zero deviation); when a vertex with an angular defect is passed on its two sides, the paths diverge linearly, and the rate of divergence is zero exactly when there is no defect; the circuit around a vertex of an equilateral triangulation is shorter than a flat one by exactly an amount proportional to its defect; a uniform field drops out of the relative motion of two falling bodies (the equivalence principle), while the gradient of the field gives a relative acceleration—a tide; the rate of the clocks on the Schwarzschild lattice grows with distance from the center, and of two shells the clocks run slower where the curvature of the shell is greater—this is the *gravitational redshift*; all in finite rational quantities.[^3] Curvature is not an independent force on top of geometry but a *rule of deviation* of paths; in this geometric P4 frame, “the force of gravity” is read first of all as a role of divergence, not as a primary Newtonian force field.

*Curvature is felt as geodesic deviation (tides): on a plane there is no divergence, curvature shortens, a fall is locally indistinguishable from inertia, the difference of curvature gives the redshift. The force of gravity is a geometric role of the divergence of paths, not an independent Newtonian force.*

## Regge Curvature as Discrete Gravity

Let us gather the thread together. Curvature in ToS (12.2) is an *angular defect*; gravity is curvature; therefore *gravity is an angular defect*. This thesis is formalized by the Regge calculus. On a triangulated space each “hinge” carries a defect $\delta$, and the gravitational *action* is the sum of the defects weighted by the areas of the hinges,

$$
S_{\text{Regge}} \;=\; \sum_{\text{hinges}} \delta \cdot (\text{area}),
$$

—the discrete analogue of the Einstein–Hilbert action $\int R \sqrt{g}$. A flat lattice has zero defect and zero action; curving gives a nonzero rational defect.[^4] Thus gravity over $ℚ$ is presented *as geometry*: a rational defect on the hinges; varying the action in the common edge length gives the stationarity condition—zero total defect—while the field equation on each hinge remains horizon.

Here the geometric thread of Part XII joins physics—and here, too, runs the boundary of the volume. The *dynamics* of gravity (evolution, solutions, observables) is developed by physics; for Part XII only the *geometric identity* matters: curvature-defect *is* gravity, and it is finite and rational at every stage. The continuous Einstein equation for a smooth tensor is a role-limit (12.6).

*Gravity ${}={}$ curvature-defect: the Regge action $\sum\delta\cdot$ area is the discrete Einstein–Hilbert, flat ${}\Rightarrow{}$ zero. The geometric identity is finite and rational; the dynamics is the subject of physics, and the continuous Einstein equation is a role-limit.*

## E/R/R Analysis

Let us assemble the structure of the chapter in the generating order.

| **Layer** | **Content** |
|---|---|
| *Rules* (L5) | geodesic ${}={}$ the rule of the extremal (the triangle inequality; the shortest path); the orbital extremal (the effective potential); the deviation of neighboring paths ${}={}$ curvature; the Regge action $\sum\delta\cdot$ area ${}={}$ the discrete Einstein–Hilbert |
| *Roles* (L4) | geodesic ${}={}$ role-extremal (the limit of discrete paths); gravity ${}={}$ the role of curvature-defect; tides ${}={}$ the role of deviation; “the force of gravity” ${}={}$ the role of the divergence of paths |
| *Elements* (L1${}+{}$P4) | finite data over $ℚ$: lists of path points and their $\ell^1$ lengths; rational ISCO/Kepler/free fall; Regge defects (in units of $\pi$) and the areas of the hinges; the smooth geodesic equation and the continuous Einstein equation over $ℝ$ are *not* Elements |

**Well-formedness.** The geodesic is well-formed as an extremal: every path $\geq$ the straight one (the triangle inequality), the straight path attains the minimum, and refinement does not change it. Gravity is well-formed as a defect: a flat lattice ${}\Rightarrow{}$ zero Regge action.

**What it yields.** The geodesic: the shortest discrete path (0 axioms) and a rational orbit (ISCO, Kepler); deviation: curvature as tides (divergence at a vertex with a defect, the tide, redshift, equivalence); Regge: gravity as a defect ($\sum\delta\cdot$ area ${}={}$ the discrete Einstein–Hilbert).

**Diagnosis.** The root error is the reification of *the geodesic as the solution of a continuum equation* and of *gravity as a continuous tensor field*. ToS returns them to their category: the geodesic is a role-extremal (the rule of the shortest path), gravity is curvature-defect (a rule).

**Honest boundaries.** The smooth geodesic equation, parallel transport and the connection, and the continuous Einstein equation over $ℝ$ are role-limits (the continuum price of Part X). The dynamics of gravity belongs to physics. The full map is in 12.6.

*The geodesic is a role-extremal (the shortest path ${}+{}$ the orbit), curvature is felt as deviation (tides), gravity ${}={}$ the Regge defect. The Element side is finite and rational; the smooth equations and the dynamics are role-limits and the subject of physics.*

## Summary and Transition

The chapter has closed the geometric thread of motion. The *geodesic* has become a role-extremal—the shortest discrete path (every path is at least as long as the straight one; refinement does not change the length—the limit of discrete paths) or a rational orbit (ISCO, Kepler $T^2/r^3$). *Curvature* has manifested itself as the *deviation* of neighboring geodesics—the geometric name of the tidal force; “gravity” has turned out to be not a field but a role of the divergence of paths. And the identity has closed: curvature-defect (12.2) *is* gravity—the Regge action $\sum\delta\cdot$ area as the discrete Einstein–Hilbert. The dynamics is developed by physics; what matters here is the geometric core, finite and rational at every stage.

Next comes the last chapter of Part XII. Chapter 12.6 assembles the synthesis and draws the *honest map of boundaries*: what geometry-in-ToS realizes over $ℚ$ (the rational/lattice structure, curvature-defect, symmetry groups, the Lie algebra, geodesics) and where its *boundary* lies—the continuum: the smooth manifold, the Lie group over $ℝ$, the continuous curvature tensor, and the Einstein equation, the same continuum price as the one named in Part X.

*The geodesic is a role-extremal, gravity is curvature-defect, tides are the deviation of paths—all finite and rational over $ℚ$. The smooth equations and the dynamics of gravity are a role-limit and the subject of physics; their map will be closed by 12.6.*

---

[^1]: `DiscreteGeodesic.v` (0 axioms): `d1_triangle` (the triangle inequality—the rule of the geodesic), `plen_ge` (every path $\geq$ the straight distance), `straight_is_shortest` (the straight path is the shortest), `geodesic_insert` (inserting a point between the endpoints of a two-point path). Refinement as a whole is in `geometry/DiscreteGeodesicsGravity.v`: a point of a segment lies between its endpoints (`on_segment_between`), and inserting such a point into any link of any path does not change the length (`refinement_by_segment_point`); every monotone “staircase” is a shortest path (`staircase_is_shortest`); “a path is no shorter than the distance between its endpoints” holds in every rational-valued metric with the triangle inequality (`glen_ge`). The $\ell^1$ metric is chosen because it is rational; in it geodesics are not unique (any monotone “staircase”)—an honest peculiarity, and the Euclidean geodesic is a continuum role-limit.
[^2]: `ProcessGeodesic.v`: `effective_potential` (a potential without the term $-ML^2/r^3$), `isco_radius` (the shell radius $30$ at $M{=}5$—a value, not a derivation), `kepler_T_sq_over_r3` and `kepler_ratio` (the constant $4\pi^2/M$ with the approximation $\pi\approx22/7$), `freefall_velocity_sq` (the free-fall velocity at different shells). The derivation itself is in `geometry/DiscreteGeodesicsGravity.v`: for the Schwarzschild potential $V(u)=(1-2Mu)(1+L^2u^2)$, $u=1/r$, a circular orbit is stable exactly for $r>6M$ (`stable_iff_outside_6M`); the last stable orbit is $r=6M$, $L^2=12M^2$ (`isco_is_6M`), and for $M=5$ this is the radius $30$ (`isco_M5`); Kepler’s third law for a circular orbit, $\Omega^2r^3=M$, is written without division (`kepler_third_law_circular`). The potential of the earlier file has no last stable orbit (`file_potential_every_circular_orbit_stable`).
[^3]: `gravity/GeodesicDeviation.v`: `metric_deviation` and `curvature_shortens`, `zero_deviation_flat`, `equivalence_principle_local`, `gravitational_redshift` are the values of the file’s model formulas at the numbers written out. The statements themselves are in `geometry/DiscreteGeodesicsGravity.v`: parallel straight paths on the plane keep their difference (`flat_no_deviation`); when a vertex with a defect is passed on its two sides, the difference of the paths grows linearly (`cone_deviation_linear`), the square of the rate of divergence equals $2(1-c)\lVert v\rVert^2$, where $(c,s)$ is the rotation by the angle of the defect, and it equals zero exactly when there is no defect (`cone_deviation_rate`, `deviation_zero_iff_no_deficit`); a uniform field drops out of the relative motion of two bodies (`uniform_field_cancels`), while the gradient of the field gives a relative acceleration proportional to the distance between them (`field_gradient_gives_tide`); the time edge of the Schwarzschild lattice grows with the number of the shell (`time_edge_redshift`). The length of the circuit around a vertex of an equilateral triangulation equals the length of the flat circuit minus $3\ell\cdot\delta/\pi$, where $\delta$ is the defect of the vertex: for a positive defect the circuit is shorter than the flat one, for a negative one it is longer (`link_length_by_defect`, `curvature_shortens_link`, `negative_curvature_lengthens_link`, `geometry/CurvatureLinkAndRedshift.v`); of two shells of the Schwarzschild lattice outside the horizon, the clocks run slower exactly on the one where the curvature of the shell (the excess of the radial edge over the flat one) is greater, and there is no shift exactly when the curvatures are equal (`redshift_iff_curvature_differs`, `no_redshift_iff_equal_curvature`).
[^4]: `ProcessRegge.v`: `deficit_angle` (the valence defect; `deficit_flat`${}=0$ at valence $6$, positive at a smaller one), `Record ReggeLattice`, `regge_action` ($\sum\delta\cdot$ area), `flat_lattice_zero_action`, and `regge_is_discrete_gr`—the weight of the flat lattice equals $1$; the analogy of the Regge action with the Einstein–Hilbert action is a reading (the dynamics is the subject of physics). The variation in the common edge length is `regge_equation_uniform` (`process/ProcessReggeVariation.v`; the summary is `process/ProcessDiscreteEinstein.v`): the action is stationary exactly when the total defect equals zero (`stationarity_iff_total_deficit_zero`, `geometry/DiscreteGeodesicsGravity.v`); for a closed triangulation this condition is $V-E+F=0$ (`closed_surface_stationary_iff_euler_zero`), and it does not mean a flat lattice (`stationary_not_flat`); the Gauss–Bonnet theorem for the lattice is `regge_gauss_bonnet` (`geometry/ReggeDeficit.v`). There is no field equation on each hinge in the formalization. The defect in `ProcessRegge.v` is written with the approximation $\pi\approx22/7$; in units of $\pi$ it equals $2-k/3$ and coincides with the defect of Chapter 12.2 (`regge_deficit_is_gauss_bonnet_defect`, `geometry/ReggeDeficit.v`); the area of a hinge is written with the approximation $\sqrt3/4\approx433/1000$.

---

Part: [[12 Geometry Manifolds Lie Groups|Part XII. Geometry, Manifolds, Lie Groups]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/12 Geometry Manifolds Lie Groups/04 Lie Algebra and Infinitesimal Structure|Chapter 4. The Lie Algebra and Infinitesimal Structure]] · [[math/Volume/12 Geometry Manifolds Lie Groups/06 Synthesis and Map of Boundaries|Chapter 6. Synthesis and the Map of Boundaries]] →
