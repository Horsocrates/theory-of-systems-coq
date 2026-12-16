---
title: "Chapter 4. Transport and Nonlinearity"
lang: en
translationOf: "math/Том Математика/09 Уравнения в частных производных/04 Перенос и нелинейность.md"
sourceBlob: 2b453f59ad71d4dfc75a81d8e4a751d1ca6729ff
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

### The Third Role: Pure Motion

The triptych of Part IX closes with the third role of the spatial operator. Heat *smoothed*, the wave *propagated* a disturbance—while the transport (advection) equation

$$
\partial_t u + a \partial_x u = 0
$$

simply *moves* the profile as a whole, with constant speed $a$, without changing its shape. This is the simplest of the partial differential equations: its exact solution is the shifted initial data, $u(x,t) = u_0(x - at)$, the profile carried to the right.

Despite its simplicity, transport matters twice over. First, it demonstrates *conservation* in pure form: in transport nothing is created and nothing disappears; the total mass is unchanged. Second, it is the gateway to *nonlinearity*: as soon as the speed $a$ itself depends on the solution, linear transport turns into Burgers’ equation, in which shock waves arise, and from there a direct road leads to Navier–Stokes (Chapter 9.5).

### What This Chapter Claims—and What It Does Not

The proved core is over ℚ and concrete. The “upwind” transport scheme is defined on grid functions; for every $\nu$ the *total mass* is conserved on the cyclic ring of nodes $\{0,\dots,N-1\}$, for a Courant number $0\le\nu\le1$ the preservation of the box and of nonnegativity are proved, and at $\nu=1$, the exact shift of the profile.[^1]

For *nonlinear* transport (Burgers’ equation) the chapter passes through the same fork between the finite process and the completed limit: on a periodic grid over $ℚ$ the full multistep conservative Riemann–Godunov process for profiles of alternating sign is built, and all of its defining shock-capturing laws are proved—conservation of mass, the invariant box under the Courant condition $\lambda M\le 1$, the nonlinear Crandall–Majda $L^1$-contraction, Harten’s non-increase of total variation (TVD), and the cellwise Kruzhkov entropy inequality, which keeps the sharp physical compression jump and spreads out the nonphysical rarefaction jump (§ “The Boundary of Nonlinearity: Burgers and Shock Waves”). What the chapter does *not* build is the *completed discontinuous function* $u(x,t)\in L^\infty$ under continuum refinement $\Delta x,\Delta t\to 0$, nor the completed continuous solution $u_0(x-at)$: both remain honest role-limits.

Three levels. The *first* is the finite scheme over ℚ: upwind, conservation of mass, the box, the shift—proved without axioms. The *second* is the process *readings*: transport as a process of moving the profile, $\nu$ as the Courant number, mass as a conserved quantity. The *third*—nonlinear transport, shock waves, the completed solution—is a boundary and role-limits.

### The E/R/R Framework of the Chapter

The framework in the generating order; the full analysis is in § “Analysis in the Generating Order.” We rely on the E/R/R header of `ProcessTransport.v`. The chapter introduces the system of *transport as a process of moving the profile with conservation of mass*.

**Rules ($\leftrightarrow$ L5).** The upwind scheme $u^{n+1}_j = (1-\nu) u_j + \nu u_{j-1}$, where $\nu = a \Delta t/\Delta x$ is the Courant number; for $0\le\nu\le1$ this is a convex combination (preservation of the box and of nonnegativity); the total mass $\sum_j u_j$ is conserved; at $\nu=1$, an exact shift by one node; the CFL condition $\nu\le1$ (in this chapter it shows itself as the nonnegativity of the weights and the preservation of the box, not as a separate spectral estimate).

**Roles ($\leftrightarrow$ L4).** The profile $u^n$ is the role-state; $\nu$ is the role-Courant-number (by what fraction of a node the profile shifts in a step); the total mass is the role-conserved quantity; the shift is the role-transport; the speed $a$ is the role-velocity of motion.

**Elements ($\leftrightarrow$ L1${}+{}$P4).** Rational values
at the nodes $u^n_j$, a finite grid, a finite step. Under P4 the completed solution $u(x-at)$ and discontinuous (shock) objects lie outside the elements.

## The Upwind Scheme: A Step as a Shift-Averaging

Transport is directed (the speed $a>0$ moves the profile to the right), so a sensible scheme looks *upwind*—at the node on the left, from which the value comes:

$$
u^{n+1}_j \;=\; u^n_j - \nu (u^n_j - u^n_{j-1})
            \;=\; (1-\nu) u^n_j + \nu u^n_{j-1},
  \quad \nu = a \frac{\Delta t}{\Delta x}.
$$

As with heat, regrouping lays bare the structure: for $0\le\nu\le1$ the new value is a *convex average* of the current node and its left neighbor (the weights $1-\nu$ and $\nu$ are fractions).[^2] The stability condition $\nu\le1$ is again the requirement that the weights be nonnegative: the profile cannot shift by more than one node in a single step (information does not outrun the grid).

Two extreme cases are instructive. At $\nu=0$ (no motion) the profile stands still. At $\nu=1$ the weights become $(0,1)$, and the step is an *exact shift*: $u^{n+1}_j = u^n_{j-1}$—the whole profile moves exactly one node to the right, without distortion.[^3] For intermediate $\nu$ the profile moves and blurs slightly (numerical diffusion), but it always remains a convex average—hence all its properties.

*The transport step is a role-displacement: it shifts the profile by the fraction $\nu$ of a node, taking a weighted average with the upwind (upstream) neighbor—the node from which the flow comes (the value from node $j-1$ moves into node $j$). The Courant number $\nu$ is the role-fraction of displacement; the condition $\nu\le1$ is the role-mode in which information does not outrun the grid. At $\nu=1$ the displacement is exactly one node.*

## Conservation of Mass and Positivity

The principal property of transport is *conservation of mass*. The total mass $\sum_j u_j$ does not change with time: transport creates nothing and destroys nothing; it only moves. On a nonempty periodic grid this is proved directly:

$$
\sum_j u^{n+1}_j = (1-\nu)\sum_j u_j + \nu\sum_j u_{j-1} = (1-\nu)\sum_j u_j + \nu\sum_j u_j = \sum_j u_j,
$$

where we have used that the sum over the shifted nodes equals the sum over the original ones (a cyclic permutation of the nodes).[^4] It is essential that conservation of mass does not even require $\nu\le1$: mass is conserved for any Courant number, because transport is a redistribution.

And the convex structure (for $0\le\nu\le1$) gives two more properties. *Nonnegativity*: if the profile is nonnegative everywhere (a density, for example), it will remain so.[^5] And *box preservation*: the values do not leave their initial bounds—over the whole process.[^6]

*The total mass is a role-conserved quantity: transport does not change it, since it only moves the profile. Nonnegativity and the box are role-invariants of the convex step. This is a conservation law in its purest form: the quantity is fixed; only the position changes.*

## A Concrete Run

Take the profile $(5, 3, 0, 0)$ on a four-node grid: the total mass is $8$. A half step ($\nu=\tfrac12$) shifts and slightly blurs it, but the mass remains $8$.[^7] And a full step ($\nu=1$) carries the profile exactly one node: the value that was at node $0$ (equal to $5$) ends up at node $1$.[^8] Transport in the flesh: the same quantity, a new position.

## The Boundary of Nonlinearity: Burgers and Shock Waves

Linear transport is transparent because the speed $a$ is constant. But what if *the speed depends on the solution*? Replacing $a$ by $u$ itself, we obtain Burgers’ equation

$$
\partial_t u + u \partial_x u = 0 ,
$$

the simplest model of nonlinear transport. Here high values move faster than low ones, and the profile *steepens*: a smooth hump topples forward over time until the front becomes vertical. At this moment a *shock wave* is born—a discontinuity, a jump.

And here the exact cut between the finite process and the completed limit shows through. In the continuum picture of ZFC a shock wave is described as a ready discontinuous function from $L^\infty$, and from the set of weak solutions with one and the same Rankine–Hugoniot jump speed $s=(u_L+u_R)/2$ the physically admissible ones are selected by the *Kruzhkov entropy condition*. It turns out that this whole physical core lives entirely on a finite rational grid already! The conservative Riemann–Godunov scheme with the numerical flux $F_{\mathrm{God}}(u_L,u_R)=\max\bigl(\tfrac12(u_L^+)^2,\tfrac12(u_R^-)^2\bigr)$ coincides on nonnegative profiles with the simple upwind step, and on arbitrary profiles of alternating sign, under the Courant condition $\lambda M\le 1$, it keeps the values in $[-M,M]$ at all steps $n$, contracts the $L^1$-distance between any two trajectories, does not increase the total variation $\sum_j|u_j-u_{j-1}|$ (Harten’s TVD law: the absence of spurious oscillations), and in each cell satisfies the discrete Kruzhkov entropy inequality for all levels $k\in[-M,M]$. On the square wave $(+1,+1,-1,-1)$, where both drops have zero Rankine–Hugoniot speed $s=0$, one Godunov step keeps the physical compression shock $(+1\to -1)$ razor-sharp but instantly melts the nonphysical rarefaction “anti-jump” $(-1\to +1)$ into a gentle fan $(-3/4,+3/4)$, with a strict drop of the Kruzhkov entropy from $4$ to $7/2$. What remains as the honest boundary (a role-limit) is only the continuum passage $\Delta x,\Delta t\to 0$ to a completed discontinuous object on $\mathbb{R}$.[^10]

But it is precisely this boundary that sets the road to the final chapter. The Navier–Stokes equations combine *all three* roles of the triptych: viscosity is diffusion (heat), pressure couples distant parts of the field through the incompressibility constraint, and the convective term $u\cdot\nabla u$ is exactly the Burgers nonlinearity carried over to three dimensions and vector form. The difficulty of Navier–Stokes is the difficulty of this nonlinear transport; and it is precisely energy methods (dissipation, as in heat) that give what is provable. Chapter 9.5 turns to them.

*Nonlinear transport separates the process mechanism from the continuum limit: on a rational grid the conservative Godunov process carries, at 0 axioms, conservation of mass, $L^1$-contraction, the TVD law, and the cellwise Kruzhkov entropy selection (keeping the compression jump and spreading out the false rarefaction jump), whereas the completed discontinuous function as $\Delta x,\Delta t\to 0$ remains a role-limit. From here there is a direct road to Navier–Stokes, where nonlinear transport meets viscous dissipation.*

## E/R/R Analysis: Transport as a Role-Motion

### Setup

Let us analyze the constructed system—transport as a process of moving the profile—in terms of E/R/R, reading the E/R/R header of `ProcessTransport.v`.[^9] This is an ontological comprehension and a reading of the header. The abbreviation sets the epistemic order (Elements $\to$ Roles $\to$ Rules); we conduct the analysis in the generating one.

### Analysis in the Generating Order

**Rules ($\leftrightarrow$ L5).** At the foundation is the upwind scheme $u^{n+1}_j = (1-\nu)u_j + \nu u_{j-1}$, convex for $0\le\nu\le1$. Above it are conservation of mass (the cyclic shift of a sum), nonnegativity, and box preservation; at $\nu=1$, the exact shift. Crowning it is the stability condition $\nu\le1$ (the nonnegativity of the weights). In the nonlinear continuation (Burgers) the layer of rules also includes the Riemann–Godunov flux, $L^1$-contraction, TVD, and the cellwise Kruzhkov entropy inequality at every finite step, whereas the completed continuum discontinuity remains beyond the boundary of the elements. The universal E/R/R layer sets roles and rules; the concrete formal layer is the formula of the step, conservation of mass, the box, and CFL.

**Roles ($\leftrightarrow$ L4).** The rules set the roles. The profile $u^n$ is the role-state. The Courant number $\nu$ is the role-fraction of displacement per step. The total mass is the role-conserved quantity. The shift is the role-transport. The speed $a$ is the role-velocity of motion. And the completed solution $u(x-at)$ and the shock wave are the role-limit (and a boundary for the nonlinear case).

**Elements ($\leftrightarrow$ L1${}+{}$P4).** The bearers are finite:
rational values at the nodes $u^n_j\inℚ$, the weights $1-\nu,\nu\inℚ$, a finite grid, a finite step. Under P4 neither the completed solution nor the discontinuity is an element: finite profiles at finite stages are actual.

| **Component** | **What it determines** | **E/R/R** |
|---|---|---|
| upwind $u^{n+1}_j=(1-\nu)u_j+\nu u_{j-1}$; conservation of mass; box; shift at $\nu=1$; CFL $\nu\le1$ | HOW the profile moves while conserving mass | Rules ($L5$) |
| profile $u^n$; Courant number $\nu$; mass; shift; speed $a$; solution $u(x-at)$ as a limit | WHAT FOR the bearers are significant: roles in motion | Roles ($L4$) |
| $u^n_j\inℚ$; weights $1-\nu,\nu$; finite grid; step | WHAT exists at each stage (finite, P4) | Elements ($L1$, P4) |

### Well-Formedness Check and What the Analysis Yields

The system is well-formed: each component falls into exactly one E/R/R category, and there is no self-reference (P1). It is essential that conservation of mass is expressed as an equality of finite sums (through a cyclic shift), not through an integral over a completed domain; that motion is the shift of a finite profile, not the evolution of a ready function $u(x-at)$; and that the completed continuum discontinuity is deliberately *not* taken as an element—at finite stages the shock wave lives as a stable, unsmeared drop of the Godunov process, selected by Kruzhkov’s rule, while the discontinuous limit itself as $\Delta x,\Delta t\to 0$ remains a role-limit.

What the analysis yields. It translates the chapter into the language of structure: *transport is a Role-motion* of the profile; *conservation of mass is a Rule* (the quantity is fixed, the position changes); *the Courant number is a Role-fraction of displacement*; and the values $u^n_j$ are *Elements*. To take the completed solution or the shock wave as an object-Element is to put the role-limit (or an extra-process discontinuity) in the place of an Element. Linear transport is a finite process of motion with conservation of mass; nonlinearity is the direction toward Navier–Stokes.

The final chapter of the Part turns to this direction: the Navier–Stokes equations, where all three roles of the triptych converge—diffusion, transport, coupling—and where energy methods give dissipation and conditional regularity, while unconditional three-dimensional regularity remains an honest “wall.”

---

[^1]: The supporting file is `ProcessTransport.v` (`process/` in the ToS Rocq repository): `transport_step`, box preservation `transport_step_box`/`transport_iter_box`, nonnegativity `transport_step_nonneg`, conservation of mass `transport_mass`, the exact shift `transport_shift`, the concrete run `transport_mass_concrete` and `transport_full_shift`. 8 proved statements, 0 axioms (`Print Assumptions`: “closed under the global context”). The laws over the whole process are `ProcessTransportProcess.v` (mass, nonnegativity, and the box over any number of steps, the exactness of the Courant condition, the shift by $n$ nodes, the balance of the sum of squares; 40 statements, 0 axioms).
[^2]: `transport_step` in `ProcessTransport.v`; linearity is `transport_step_linear`. The left neighbor on the periodic grid is the cyclic predecessor `ppred`. That the condition is exact is `transport_nonneg_iff_cfl` (`ProcessTransportProcess.v`): for $N\ge2$ nonnegativity for every nonnegative profile is equivalent to $0\le\nu\le1$; outside the condition the values of an alternating profile on a grid with an even number of nodes exceed any bound (`transport_unstable_outside_cfl`). 0 axioms.
[^3]: `transport_shift`: `transport_step 1 N u j == u (ppred N j)`. The exact shift is the maximal motion per step that CFL admits. At $\nu=0$ the profile stands still (`transport_step_zero`). Over $n$ steps at $\nu=1$ the profile shifts by $n$ nodes (`transport_iter_shift`), and on a periodic grid it returns to its place in $N$ steps (`transport_full_cycle`). The numerical diffusion is recorded by an exact balance: per step the sum of squares decreases by $\nu(1-\nu)$ times the sum of the squares of the differences of neighboring values (`transport_step_energy`); at $\nu=1$ it is preserved. All in `ProcessTransportProcess.v`, 0 axioms.
[^4]: `transport_mass` in `ProcessTransport.v`: `sum_Q_ns (transport_step nu N u) N == sum_Q_ns u N`. It relies on `sum_pred_shift_periodic` (Chapter 9.1); it requires only $N>0$ (the cyclic shift of a sum) and does not depend on $\nu$. 0 axioms. Over the whole process: `transport_iter_mass` (`ProcessTransportProcess.v`): the sum is conserved for any number of steps.
[^5]: `transport_step_nonneg`: for $0\le\nu\le1$, nonnegativity implies nonnegativity at the next step. Over the whole process: `transport_iter_nonneg`; the same for a profile given only at the nodes of the grid: `transport_iter_nonneg_grid` (`ProcessTransportProcess.v`).
[^6]: `transport_step_box` and `transport_iter_box`: a convex combination keeps the values in $[ m,M ]$, as with heat. At the nodes of the grid: `transport_iter_box_grid`. Consequences over the whole process: the comparison principle (`transport_iter_mono`) and stability with respect to the initial data (`transport_iter_stable`); the sum of absolute values does not grow per step (`transport_step_l1`). All in `ProcessTransportProcess.v`.
[^7]: `transport_mass_concrete`: `sum_Q_ns (transport_step (1#2) 4 p_prof) 4 == 8`. Exact rational arithmetic. All four nodes after the half step: $(5/2, 4, 3/2, 0)$ (`p_prof_half_step`, `ProcessTransportProcess.v`).
[^8]: `transport_full_shift`: `transport_step 1 4 p_prof 1 == 5`. All four nodes: $(0, 5, 3, 0)$ (`p_prof_full_step`); four full steps return the profile to its place (`p_prof_full_cycle`).
[^9]: The header labels directly: Rules—the upwind step, a convex combination for $\nu\le1$, conservation of mass, the shift at $\nu=1$, CFL; Roles—$u^n$ the role-profile, $\nu$ the role-Courant, mass the role-conserved, the shift the role-transport; Elements—rational $u_j$, a finite grid.
[^10]: On this side of the boundary, first the properties of one step of the upwind scheme on a nonnegative profile are proved (`burgers_step`, `ProcessBurgersStep.v`, 5 Qed, 0 axioms: `burgers_step_local_courant`, `burgers_mass`, `burgers_step_box`, the steepening of the slope from $1/4$ to $5/16$ in `burgers_steepens_concrete` against the linear `transport_no_steepening` from `ProcessTransportProcess.v`), and then in `process/ProcessBurgersGodunov.v` (48 Qed, **0 axioms**) the full multistep theory of the Riemann–Godunov scheme for profiles of alternating sign is built: the variational characterization of the flux `godunov_flux_rarefaction_min` and `godunov_flux_shock_max`, the coincidence with `burgers_step` for $u\ge 0$ (`godunov_eq_burgers_step_nonneg`), conservation of mass over the whole process (`godunov_iter_mass`), three-point monotonicity and the invariance of the box $[-M,M]$ under the exact Courant condition $\lambda M\le 1$ (`godunov_cell_monotone`, `godunov_iter_box_grid`), the Crandall–Majda $L^1$-contraction (`godunov_iter_l1_contraction`), Harten’s non-increase of total variation (`godunov_iter_tvd`), the cellwise and global Kruzhkov entropy inequalities (`kruzhkov_flux_consistent`, `godunov_kruzhkov_cell_entropy`, `godunov_iter_kruzhkov_dissipation`), the Rankine–Hugoniot identity and the Lax criterion (`rankine_hugoniot_identity`, `lax_entropy_iff_compressive`), and also the separation of the physical compression jump from the false rarefaction jump on the profile $(+1,+1,-1,-1)$ (`square_wave4_shock_selection`). The continuum limit of refinement $\Delta x,\Delta t\to 0$ to a completed solution from $L^\infty(\mathbb{R}\times\mathbb{R}_+)$ is not claimed (a role-limit).

---

Part: [[09 Partial Differential Equations|Part IX. Partial Differential Equations]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/09 Partial Differential Equations/03 Wave Equation Propagation|Chapter 3. The Wave Equation: Propagation]] · [[math/Volume/09 Partial Differential Equations/05 Navier Stokes and Synthesis|Chapter 5. Navier–Stokes and Synthesis]] →
