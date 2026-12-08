---
title: "Partial Differential Equations"
description: "Differential Equations and Mathematical Physics › Partial Differential Equations: Finite differences and the three types of equations; The heat equation; The wave equation; The transport equation; Nonlinearity: Burgers' equation and shock waves; The Navier–Stokes equations."
translationOf: "math/differential-equations/pde.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=a5c6f6c1b6" data-mc-css>

A topic of the branch [[math/differential-equations/index|Differential Equations and Mathematical Physics]]: 6 subtopics. The text is assembled from sections of chapters 9.1, 9.2, 9.3, 9.4 and 9.5 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#finite-differences-and-the-three-types-of-equations" data-router-ignore data-no-popover="true">Finite differences and the three types of equations</a><a href="#the-heat-equation" data-router-ignore data-no-popover="true">The heat equation</a><a href="#the-wave-equation" data-router-ignore data-no-popover="true">The wave equation</a><a href="#the-transport-equation" data-router-ignore data-no-popover="true">The transport equation</a><a href="#nonlinearity-burgers-equation-and-shock-waves" data-router-ignore data-no-popover="true">Nonlinearity: Burgers' equation and shock waves</a><a href="#the-navierstokes-equations" data-router-ignore data-no-popover="true">The Navier–Stokes equations</a><a href="#err-analysis" data-router-ignore data-no-popover="true">E/R/R Analysis</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## Finite differences and the three types of equations

### From ODE to PDE: The State Becomes a Function

*From the volume — [chapter 9.1, this section](<math/Volume/09 Partial Differential Equations/01 Solution as Process on a Space Time Grid.md#from-ode-to-pde-the-state-becomes-a-function>).*

An ordinary equation $y' = f(t,y)$ describes the evolution of a *number*: the state $y$ is a single quantity, and Euler’s method moves it in time, $y_{n+1} = y_n + h f(t_n,y_n)$. A partial differential equation $\partial_t u = \mathcal L u$ describes the evolution of a *function*: the state $u(\cdot,t)$ is a whole profile across space, and $\mathcal L$ is a spatial differential operator (the first derivative $\partial_x$, the Laplacian $\partial_x^2$, and so on).

The process device is the same on both levels, with one addition: not only time but also space is discretized. We divide space by a grid of nodes $x_j = j \Delta x$; the state $u^n$ becomes a grid function (values at the nodes); the operator $\mathcal L$ is replaced by a *discrete* operator $\mathcal L_h$ (a finite difference); and the scheme

$$
u^{n+1} \;=\; u^n + \Delta t\cdot \mathcal L_h  u^n
$$

is exactly Euler’s method in time, but *on the space of grid functions*. The whole apparatus of Part VIII—the Euler step, contraction, stability, Grönwall—carries over here; the only novelty is that the quantity moved by time is itself a function of space.

*The profile $u^n$ is the role-state: an instantaneous snapshot of the field in time. The solution of a partial differential equation is the role-limit of the process of such profiles $u^0, u^1, u^2,
…$, not a completed function $u(x,t)$. The stage-profile is actual; the continuous solution is a direction.*

### Finite Differences: The Derivative as a Difference

*From the volume — [chapter 9.1, this section](<math/Volume/09 Partial Differential Equations/01 Solution as Process on a Space Time Grid.md#finite-differences-the-derivative-as-a-difference>).*

On a grid the spatial derivative becomes a *finite difference*. The forward difference is the discrete gradient:

$$
(\nabla_h u)_j \;=\; u_{j+1} - u_j ,
$$

and its repeated application is the discrete Laplacian (the second difference):

$$
(\Delta_h u)_j \;=\; u_{j+2} - 2u_{j+1} + u_j \;=\; (\nabla_h\nabla_h u)_j .
$$

These are finite rational operations on a grid function, without a passage to the limit.[^1] A technical caveat: this second difference is the *repeated forward* one ($u_{j+2}-2u_{j+1}+u_j$); for the classical scheme of heat conduction (Chapter 9.2) the *centered* form $u_{j+1}-2u_j+u_{j-1}$ is more convenient, and it is introduced there locally with an explicit caveat about indexing.

The key instrument of analysis is the discrete analogue of *integration by parts*. On a finite grid the role of the integral is played by the finite sum $\sum_{j} u_j$, and *summation by parts* (Abel’s formula) holds for it: the pairing of the difference of one function with another is transferred to the second with boundary terms, and on a periodic grid the boundary terms cancel.[^2] Hence the discrete *Green’s formula*, an energy identity linking the Laplacian with the gradient:

$$
\sum_j u_{j+1} (\Delta_h u)_j \;=\; -\norm{\nabla_h u}^2
  \quad\text{(periodic grid),}
$$

and the accompanying estimate $\norm{\Delta_h u}^2 \le 4 \norm{\nabla_h u}^2$.[^3] These identities are finite sums over ℚ; the continuous Green’s formula $\int u \Delta u = -\int|\nabla u|^2$ is their role-limit.

*A finite difference is a role-derivative: the place that the derivative occupies on a discrete grid. Green’s formula is a role-instrument: a rule that translates the spatial operator into an energy quantity. They are finite and rational; the continuous derivative and integral are their role-limits.*

### Three Types of Equations—Three Roles

*From the volume — [chapter 9.1, this section](<math/Volume/09 Partial Differential Equations/01 Solution as Process on a Space Time Grid.md#three-types-of-equationsthree-roles>).*

The partial differential equations that Part IX analyzes differ in *what role* the spatial operator plays in the process. Three canonical types set a systematic triptych: the next three chapters.

**Parabolic—heat conduction** ($\partial_t u = \partial_x^2 u$, Chapter 9.2). The spatial operator is the Laplacian; the process *smooths*: each step replaces a value by a weighted average with its neighbors, and the profile spreads out. The role of the operator is *dissipation*: the energy decreases, and the maximum principle holds (values do not leave their initial bounds).

**Hyperbolic—the wave** ($\partial_t^2 u = c^2\partial_x^2 u$, Chapter 9.3). An equation of second order in time; the process *propagates*: a disturbance runs along the grid. The role of the operator is *finite speed*: causality, the front advances by at most one node per step.

**Transport—advection** ($\partial_t u + a \partial_x u = 0$, Chapter 9.4). The spatial operator is the first derivative; the process *moves* the profile without changing its shape. The role of the operator is *conservation*: the total mass does not change, and the profile only shifts.

All three are processes of grid functions on one space-time grid; the difference lies in the role of the spatial operator (smoothing, propagation, transport). The culmination is the Navier–Stokes equations (Chapter 9.5), a nonlinear system in which the same energy methods give dissipation and conditional regularity.

*The type of a partial differential equation is the role of the spatial operator in the process: the parabolic one smooths (dissipation), the hyperbolic one propagates (finite speed), the transport one carries (conservation). One process framework, three roles—and this is the structure of the whole Part.*

**Formalization of the subtopic:** [[math/db/src/navier_stokes/FiniteDifference.v.md|FiniteDifference.v]] · [[math/db/src/navier_stokes/GalerkinSystem.v.md|GalerkinSystem.v]] · [[math/db/src/navier_stokes/GridFunction.v.md|GridFunction.v]] · [[math/db/src/process/ProcessHeatEquation.v.md|ProcessHeatEquation.v]] · [[math/db/src/process/ProcessHeatProcess.v.md|ProcessHeatProcess.v]] · [[math/db/src/process/ProcessPDEGreen.v.md|ProcessPDEGreen.v]] · [[math/db/src/process/ProcessPeriodicGrid.v.md|ProcessPeriodicGrid.v]] · [[math/db/src/process/ProcessTransportProcess.v.md|ProcessTransportProcess.v]] · [[math/db/src/process/ProcessWaveEnergy.v.md|ProcessWaveEnergy.v]] · [[math/db/src/process/ProcessWaveProcess.v.md|ProcessWaveProcess.v]] · [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]]

## The heat equation

### The Explicit Scheme: A Step as a Convex Average

*From the volume — [chapter 9.2, this section](<math/Volume/09 Partial Differential Equations/02 Heat Equation Diffusion as Smoothing.md#the-explicit-scheme-a-step-as-a-convex-average>).*

We discretize heat conduction by Euler’s method in time and a centered difference in space. The Laplacian at a node is the centered second difference $u_{j+1}-2u_j+u_{j-1}$,[^4] and the step of the scheme is

$$
u^{n+1}_j \;=\; u^n_j + r \bigl(u^n_{j+1} - 2u^n_j + u^n_{j-1}\bigr),
  \quad r = \frac{\Delta t}{\Delta x^2}.
$$

Let us regroup this expression—and here is the whole essence of the chapter:

$$
u^{n+1}_j \;=\; r u^n_{j-1} \;+\; (1-2r) u^n_j \;+\; r u^n_{j+1}.
$$

For $0\le r\le\tfrac12$ the three coefficients $r,\ 1-2r,\ r$ are nonnegative and sum to one. Hence the new value is a *convex average* (weighted, with weights that are fractions) of the old value and its two neighbors.[^5] The stability condition $r\le\tfrac12$ is exactly the requirement that the weights be fractions (nonnegative): then the step *averages*.

*The heat step is a role-averaging: it replaces a value by a weighted average of its neighbors. The rate of diffusion $r$ is the role-weight of mixing. The condition $r\le\tfrac12$ is the role-mode in which the weights remain fractions and the step remains a genuine averaging. Everything further comes from this one structure.*

### The Maximum Principle

*From the volume — [chapter 9.2, this section](<math/Volume/09 Partial Differential Equations/02 Heat Equation Diffusion as Smoothing.md#the-maximum-principle>).*

The first and principal consequence of averaging is the *maximum principle*. An average of several numbers is no greater than the largest of them and no less than the smallest. Therefore, if all the values of a profile lie in the interval $[ m,M ]$, then any convex average also lies in $[ m,M ]$—and hence so does the whole next profile:

$$
m \le u^n_j \le M \ (\forall j)
  \quad\Longrightarrow\quad
  m \le u^{n+1}_j \le M \ (\forall j).
$$

This is proved directly from the convexity of the combination, for $0\le r\le\tfrac12$.[^6] By induction the principle holds *over the whole process*: however many steps have passed, the values do not leave their initial bounds.[^7]

The physical meaning is exact: heat conduction *creates no* new extrema. No value will exceed the initial upper barrier $M$ or fall below the lower one $m$; in the temperature picture this means that no point will arise hotter than the hottest initial one or colder than the coldest—heat is only redistributed. This is the discrete maximum principle, and over ℚ it is a finite fact about convex combinations, not a limit theorem.

*The interval of values $[ m,M ]$ is a role-invariant: averaging cannot carry a value beyond its bounds. The maximum principle is the role-rule of preserving this invariant; it is primary (it follows directly from convexity) and requires neither energy nor a passage to the limit.*

### The Dissipation of Energy

*From the volume — [chapter 9.2, this section](<math/Volume/09 Partial Differential Equations/02 Heat Equation Diffusion as Smoothing.md#the-dissipation-of-energy>).*

The second consequence of averaging is the *dissipation of energy*. By energy we mean here the discrete $L^2$ energy $E = \sum_j u_j^2$, a simple measure of the magnitude (concentration) of the profile; with mass preserved, its decrease corresponds to smoothing. Averaging smooths, so the energy should not grow—and it does not:

$$
E(u^{n+1}) \;\le\; E(u^n) \quad (0\le r\le\tfrac12,\ \text{periodic grid}).
$$

The mechanism is Jensen’s inequality: the square of a convex average does not exceed the same average of the squares (geometrically, this is the nonnegativity of the variance). Applying it node by node and summing, we obtain

$$
\sum_j (u^{n+1}_j)^2
  \;\le\; \sum_j \bigl[ r u_{j-1}^2 + (1-2r) u_j^2 + r u_{j+1}^2 \bigr],
$$

and on a periodic grid the sums of the shifted squares equal the unshifted one (a cyclic permutation of the nodes does not change the sum), so the right-hand side equals $[ r+(1-2r)+r ]\sum_j u_j^2 = \sum_j u_j^2$.[^8] The energy dissipates: with each step the profile becomes “smoother” in this exact rational measure. The periodic grid is used essentially here: the left and right shifts are permutations of a finite set of nodes; for other boundaries (Dirichlet, Neumann) separate boundary terms would appear.

This is a secondary layer relative to the maximum principle: it is stronger (it gives a quantitative measure of smoothing) but also more technical (it relies on convexity and shifts of sums). Both together are finite facts over ℚ.

*The $L^2$ energy $\sum u_j^2$ is a role-dissipating quantity: a measure of the concentration of the profile that averaging monotonically decreases. Dissipation is a role-rule (quantitative smoothing) built on top of the maximum principle (qualitative confinement to the box).*

### The Smoothing of an Impulse and the Boundary

*From the volume — [chapter 9.2, this section](<math/Volume/09 Partial Differential Equations/02 Heat Equation Diffusion as Smoothing.md#the-smoothing-of-an-impulse-and-the-boundary>).*

Let us make the process tangible. Take a sharp impulse on a grid of four nodes—the value $1$ at one node, $0$ at the others—and take one step with $r=\tfrac14$. The peak settles from $1$ to $\tfrac12$, and the neighbors rise to $\tfrac14$: the profile $(1,0,0,0)$ passes into $(\tfrac12,\tfrac14,0,\tfrac14)$.[^9] The energy falls from $1$ to $\tfrac38$,[^10] in agreement both with the maximum principle (the peak did not grow) and with dissipation (the energy fell). This is smoothing in the flesh: a sharp peak spreads out over its neighbors.

*Where the boundary lies.* What is proved is the finite: one grid, a finite number of steps, exact rational values. The completed continuous solution $u(x,t)$, the limit of grid refinement ($\Delta x,\Delta t\to0$), the heat kernel (the Gaussian $\tfrac1{\sqrt{4\pi t}}
e^{-x^2/4t}$) as a ready object, and convergence to equilibrium as $t\to\infty$ are all role-limits. The process of smoothing is *directed* toward them, but ToS does not actualize them as objects: a finite process with the maximum principle and dissipation is enough.

**Formalization of the subtopic:** [[math/db/src/navier_stokes/FiniteDifference.v.md|FiniteDifference.v]] · [[math/db/src/navier_stokes/GridFunction.v.md|GridFunction.v]] · [[math/db/src/process/ProcessHeatEquation.v.md|ProcessHeatEquation.v]] · [[math/db/src/process/ProcessHeatProcess.v.md|ProcessHeatProcess.v]] · [[math/db/src/process/ProcessPDEGreen.v.md|ProcessPDEGreen.v]] · [[math/db/src/process/ProcessPeriodicGrid.v.md|ProcessPeriodicGrid.v]]

## The wave equation

### Leapfrog: The Wave as a Distributed Oscillation

*From the volume — [chapter 9.3, this section](<math/Volume/09 Partial Differential Equations/03 Wave Equation Propagation.md#leapfrog-the-wave-as-a-distributed-oscillation>).*

We discretize the wave equation by centered differences in time and in space. The second difference in time, $(u^{n+1}_j - 2u^n_j + u^{n-1}_j)/\Delta t^2$, is set equal to $c^2$ times the spatial Laplacian; solving for the new level, we obtain the *leapfrog* scheme:

$$
u^{n+1}_j \;=\; 2u^n_j - u^{n-1}_j + s \bigl(u^n_{j+1} - 2u^n_j + u^n_{j-1}\bigr),
  \quad s = c^2\Bigl(\tfrac{\Delta t}{\Delta x}\Bigr)^2 .
$$

Unlike heat, here *two* previous levels are needed: the current profile $u^n$ and the past one $u^{n-1}$. This is a direct consequence of the second order in time—just as an ordinary oscillator needs both position and velocity.[^11]

The connection with Part VIII is literal here. The harmonic oscillator $y'' = -y$ (Chapter 8.5) was *one* oscillating point. The wave equation is a *chain* of such oscillators coupled by the Laplacian: each node oscillates, pushed by its neighbors, $u''_j = c^2(u_{j+1} - 2u_j + u_{j-1})$. A wave is a *distributed oscillation*, and propagation is the transmission of a disturbance along a chain of couplings. (The hierarchy “oscillation $\to$ vibration $\to$ wave” is traced in the acoustics layer of the repository.)

*The pair $(u^n, u^{n-1})$ is the role-state of the wave: the second order in time requires two levels, as an oscillator requires position and velocity. The Laplacian here plays the role-coupling between neighboring oscillators, not the role-averaging, as in heat. The wave is a role-process of propagation along this coupling.*

### Causality: A Finite Domain of Dependence

*From the volume — [chapter 9.3, this section](<math/Volume/09 Partial Differential Equations/03 Wave Equation Propagation.md#causality-a-finite-domain-of-dependence>).*

The principal process content of the wave is *causality*. Look at the scheme: the new value $u^{n+1}_j$ is expressed only through $u^n$ at the nodes $j-1, j, j+1$ and through $u^{n-1}$ at the node $j$ itself. No distant nodes enter the formula. This is a *finite domain of dependence*: the value at a node is determined only by its immediate neighborhood.

Hence, immediately, local causality: if the wave is “silent” at a node and its neighbors (and was silent there at the previous step), it will remain silent at this node further on:

$$
u^n_{j-1} = u^n_j = u^n_{j+1} = 0,\quad u^{n-1}_j = 0
  \quad\Longrightarrow\quad u^{n+1}_j = 0 .
$$

A disturbance cannot arise from nothing—it can only come from a neighbor.[^12]

*The finite domain of dependence is the role-rule of causality: the future of a node is determined only by its present neighborhood and its own past. This is the primary content of the wave—not smoothing and not dissipation, but the *locality* of propagation.*

### The Finite Speed of Propagation

*From the volume — [chapter 9.3, this section](<math/Volume/09 Partial Differential Equations/03 Wave Equation Propagation.md#the-finite-speed-of-propagation>).*

Local causality, applied across the whole quiet region, gives *finite speed*. If both levels of the wave are zero on an interval of nodes $[a,b]$, then after a step the wave is still zero on its *interior* $[a+1, b-1]$: a disturbance penetrates the quiet region by at most one node from each edge.[^13] In $n$ steps the front advances by at most $n$ nodes—this is the finite speed of propagation (no faster than one node per step), the discrete analogue of the cone of influence.

Let us make this tangible. Place a sharp impulse at node $2$ of a five-node grid (zero initial “velocity”: the past level is zero) and take a step with $s=\tfrac12$. The peak at node $2$ becomes equal to $1$; the *neighboring* nodes $1$ and $3$ receive the value $\tfrac12$—the disturbance has reached them; and nodes $0$ and $4$, which are *two* steps away, remain zero—the front has not yet reached them.[^14] This is finite speed in the flesh: in one step the disturbance spreads by exactly one node in each direction.

*The front of the disturbance is the role-boundary of propagation, and it moves with finite speed: at most one node per step. The finiteness of the speed is a role-consequence of the finite domain of dependence; unlike heat, where the local step plays the role of averaging, here the local step plays the role of transmitting the front.*

### Energy and the Boundary

*From the volume — [chapter 9.3, this section](<math/Volume/09 Partial Differential Equations/03 Wave Equation Propagation.md#energy-and-the-boundary>).*

The continuous wave conserves *energy*, the sum of kinetic and potential energy, $E = \tfrac12\int\bigl[(\partial_t u)^2 + c^2(\partial_x u)^2\bigr]$. For the leapfrog scheme there exists a discrete conserved analogue, but its form is *nonobvious*: the stable discrete energy links *two neighboring time levels* by a cross term, and its conservation is a technically delicate result, sensitive to the choice of energy. Honestly: in the present exposition it is *not* proved; causality (finite speed) serves as the proved core, and the discrete conservation of the wave’s energy is left as a boundary—the natural next increment of the formalization.

Thus the boundary of the chapter is wider than for heat. Besides the completed continuous wave $u(x,t)$, the continuum limit, and dispersion analysis (how the speed changes with the wavelength), the *conservation of energy* is here also an honestly marked frontier, not a proved fact. What is proved is the finite and the robust: causality and the finite speed of propagation over ℚ. This is enough to carry on the wave as a process with a finite cone of influence, without calling into existence either the completed wave or its energy as a ready invariant.

*Conservation of energy is an invariant classically expected for the continuous wave; for the leapfrog scheme it requires a special discrete energy and is left here as a boundary of the formalization (it can be proved without passing to the limit as well—it simply has not been done here). The robust process content of the wave is causality: the finite domain of dependence and finite speed, proved over ℚ.*

**Formalization of the subtopic:** [[math/db/src/acoustics/HierarchyTheorem.v.md|HierarchyTheorem.v]] · [[math/db/src/acoustics/WavePropagation.v.md|WavePropagation.v]] · [[math/db/src/process/ProcessWaveConservation.v.md|ProcessWaveConservation.v]] · [[math/db/src/process/ProcessWaveEnergy.v.md|ProcessWaveEnergy.v]] · [[math/db/src/process/ProcessWaveProcess.v.md|ProcessWaveProcess.v]]

## The transport equation

### The Upwind Scheme: A Step as a Shift-Averaging

*From the volume — [chapter 9.4, this section](<math/Volume/09 Partial Differential Equations/04 Transport and Nonlinearity.md#the-upwind-scheme-a-step-as-a-shift-averaging>).*

Transport is directed (the speed $a>0$ moves the profile to the right), so a sensible scheme looks *upwind*—at the node on the left, from which the value comes:

$$
u^{n+1}_j \;=\; u^n_j - \nu (u^n_j - u^n_{j-1})
            \;=\; (1-\nu) u^n_j + \nu u^n_{j-1},
  \quad \nu = a \frac{\Delta t}{\Delta x}.
$$

As with heat, regrouping lays bare the structure: for $0\le\nu\le1$ the new value is a *convex average* of the current node and its left neighbor (the weights $1-\nu$ and $\nu$ are fractions).[^15] The stability condition $\nu\le1$ is again the requirement that the weights be nonnegative: the profile cannot shift by more than one node in a single step (information does not outrun the grid).

Two extreme cases are instructive. At $\nu=0$ (no motion) the profile stands still. At $\nu=1$ the weights become $(0,1)$, and the step is an *exact shift*: $u^{n+1}_j = u^n_{j-1}$—the whole profile moves exactly one node to the right, without distortion.[^16] For intermediate $\nu$ the profile moves and blurs slightly (numerical diffusion), but it always remains a convex average—hence all its properties.

*The transport step is a role-displacement: it shifts the profile by the fraction $\nu$ of a node, taking a weighted average with the upwind (upstream) neighbor—the node from which the flow comes (the value from node $j-1$ moves into node $j$). The Courant number $\nu$ is the role-fraction of displacement; the condition $\nu\le1$ is the role-mode in which information does not outrun the grid. At $\nu=1$ the displacement is exactly one node.*

### Conservation of Mass and Positivity

*From the volume — [chapter 9.4, this section](<math/Volume/09 Partial Differential Equations/04 Transport and Nonlinearity.md#conservation-of-mass-and-positivity>).*

The principal property of transport is *conservation of mass*. The total mass $\sum_j u_j$ does not change with time: transport creates nothing and destroys nothing; it only moves. On a nonempty periodic grid this is proved directly:

$$
\sum_j u^{n+1}_j = (1-\nu)\sum_j u_j + \nu\sum_j u_{j-1} = (1-\nu)\sum_j u_j + \nu\sum_j u_j = \sum_j u_j,
$$

where we have used that the sum over the shifted nodes equals the sum over the original ones (a cyclic permutation of the nodes).[^17] It is essential that conservation of mass does not even require $\nu\le1$: mass is conserved for any Courant number, because transport is a redistribution.

And the convex structure (for $0\le\nu\le1$) gives two more properties. *Nonnegativity*: if the profile is nonnegative everywhere (a density, for example), it will remain so.[^18] And *box preservation*: the values do not leave their initial bounds—over the whole process.[^19]

*The total mass is a role-conserved quantity: transport does not change it, since it only moves the profile. Nonnegativity and the box are role-invariants of the convex step. This is a conservation law in its purest form: the quantity is fixed; only the position changes.*

### A Concrete Run

*From the volume — [chapter 9.4, this section](<math/Volume/09 Partial Differential Equations/04 Transport and Nonlinearity.md#a-concrete-run>).*

Take the profile $(5, 3, 0, 0)$ on a four-node grid: the total mass is $8$. A half step ($\nu=\tfrac12$) shifts and slightly blurs it, but the mass remains $8$.[^20] And a full step ($\nu=1$) carries the profile exactly one node: the value that was at node $0$ (equal to $5$) ends up at node $1$.[^21] Transport in the flesh: the same quantity, a new position.

**Formalization of the subtopic:** [[math/db/src/process/ProcessPDEGreen.v.md|ProcessPDEGreen.v]] · [[math/db/src/process/ProcessTransport.v.md|ProcessTransport.v]] · [[math/db/src/process/ProcessTransportProcess.v.md|ProcessTransportProcess.v]]

## Nonlinearity: Burgers' equation and shock waves

### The Boundary of Nonlinearity: Burgers and Shock Waves

*From the volume — [chapter 9.4, this section](<math/Volume/09 Partial Differential Equations/04 Transport and Nonlinearity.md#the-boundary-of-nonlinearity-burgers-and-shock-waves>).*

Linear transport is transparent because the speed $a$ is constant. But what if *the speed depends on the solution*? Replacing $a$ by $u$ itself, we obtain Burgers’ equation

$$
\partial_t u + u \partial_x u = 0 ,
$$

the simplest model of nonlinear transport. Here high values move faster than low ones, and the profile *steepens*: a smooth hump topples forward over time until the front becomes vertical. At this moment a *shock wave* is born—a discontinuity, a jump.

And here is the honest boundary. A discontinuity *is not a smooth stage* of the current linear process of transport: its correct description requires *weak* (entropy) solutions and selection conditions—a layer that ToS does not build here (process shock-capturing schemes are possible in principle, but that is a separate task). Nonlinear transport, shock waves, and entropy solutions are the boundary of the formalization of this Part.

But it is precisely this boundary that sets the road to the final chapter. The Navier–Stokes equations combine *all three* roles of the triptych: viscosity is diffusion (heat), pressure couples distant parts of the field through the incompressibility constraint, and the convective term $u\cdot\nabla u$ is exactly the Burgers nonlinearity carried over to three dimensions and vector form. The difficulty of Navier–Stokes is the difficulty of this nonlinear transport; and it is precisely energy methods (dissipation, as in heat) that give what is provable. Chapter 9.5 turns to them.

*Nonlinear transport is the boundary of the smooth process: when the speed becomes the solution itself, the profile steepens into a discontinuity, and the discontinuity is an object of the weak (entropy) limiting layer, not an element of the smooth grid scheme. Here ToS honestly stops at linear transport; nonlinearity is the direction toward Navier–Stokes, where dissipation tames it.*

**Formalization of the subtopic:** [[math/db/src/process/ProcessBurgersStep.v.md|ProcessBurgersStep.v]] · [[math/db/src/process/ProcessTransportProcess.v.md|ProcessTransportProcess.v]]

## The Navier–Stokes equations

### Navier–Stokes as the Combination of the Triptych

*From the volume — [chapter 9.5, this section](<math/Volume/09 Partial Differential Equations/05 Navier Stokes and Synthesis.md#navierstokes-as-the-combination-of-the-triptych>).*

Let us decompose the right-hand side into three familiar roles. *Viscosity* $\nu \Delta u$ is the diffusion of Chapter 9.2: the Laplacian smooths the velocity field, damping small scales; it is precisely viscosity that *dissipates* energy. *Convection* $(u\cdot\nabla)u$ is the transport of Chapter 9.4, but nonlinear: the field transports itself, and here lives the whole difficulty—the very Burgers nonlinearity that gave birth to shock waves. *Pressure* $-\nabla p$ with the condition $\nabla\cdot u = 0$ is a coupling that globally reconciles the field through the incompressibility condition (an elliptic constraint/projection, not wave transport).

ToS carries this as a process, a Galerkin (modal) one: the field is expanded over a finite number of modes, and the evolution of each amplitude is given by a system of ordinary equations with a *triadic* interaction $B(k,l,m)$ between the modes. The key property of the nonlinearity is the antisymmetry of the coefficient, $B(k,l,m) = -B(k,m,l)$; in the formalization this is a lemma: the coefficient is defined as the antisymmetrization of an abstract coupling.[^22] Antisymmetry means that the nonlinearity only *redistributes* energy, as linear transport redistributed mass (Chapter 9.4). Then the only sink of energy is viscous diffusion.

*Navier–Stokes is the role-combination of the triptych: viscosity plays the role of diffusion, convection the role of nonlinear transport, pressure the role of coupling. The triadic coefficient with its antisymmetry is the role-rule of the conservation of energy by the nonlinearity; only diffusion dissipates.*

### The Energy Method and Dissipation

*From the volume — [chapter 9.5, this section](<math/Volume/09 Partial Differential Equations/05 Navier Stokes and Synthesis.md#the-energy-method-and-dissipation>).*

From the antisymmetry of the nonlinearity follows the *energy identity*: the rate of change of energy equals minus twice the viscosity times the enstrophy,

$$
\frac{dE}{dt} = -2 \nu \Omega \le 0 .
$$

In the modal (Galerkin) layer this is written as an evolution identity for the rate of energy (`energy_rate_formula`, over rational processes); the classical notation $dE/dt$ is its continuous reading. Here $\Omega$ is the enstrophy (the norm of the gradient/vorticity). Convection does not enter this equation (antisymmetry has removed it), nor does pressure; only the viscous sink remains. Therefore the energy *decreases monotonically* and is bounded by the initial energy, $E(t)\le E(0)$—and this is an *unconditional* result.[^23] It is a direct relative of the dissipation of heat (Chapter 9.2): there the $L^2$ energy of the profile decreased, here the kinetic energy of the flow, and for the same reason—because of the Laplacian.

The energy method is the principal instrument of NS theory. It gives unconditional control over the energy; the question of regularity is the question of control over *higher* norms (the enstrophy and beyond), and here the two-dimensional and three-dimensional cases diverge.

*The energy of the flow is a role-dissipating quantity, as in heat: its only sink is viscous diffusion. The energy identity $dE/dt=-2\nu\Omega$ is a role-rule; it is unconditional and is the foundation of everything proved about NS.*

### Two Dimensions, Three Dimensions, and the “Wall”

*From the volume — [chapter 9.5, this section](<math/Volume/09 Partial Differential Equations/05 Navier Stokes and Synthesis.md#two-dimensions-three-dimensions-and-the-wall>).*

The difference between the dimensions lies in *vortex stretching*. In two dimensions vorticity is a scalar transported by the flow; there is no mechanism for its amplification, and the stretching is identically zero. Therefore the enstrophy remains under control, and in the formal Galerkin (modal) layer of the cluster two-dimensional flow is *unconditionally regular*.[^24]

In three dimensions vorticity is a vector, and the flow can *stretch* it, amplifying the enstrophy. The energy method controls the energy but not the enstrophy: a gap arises. In the same modal layer regularity is proved *conditionally*: if the field remains in an invariant region (the enstrophy is subcritical relative to $\nu$), it is regular; but that the system gets there and stays there *unconditionally* is not proved.[^25]

Here stands the honest “wall.” Unconditional three-dimensional regularity is an open Millennium Problem; in ToS it is marked precisely: between two exponents (the quadratic nonlinearity and what would be needed for unconditional control) lies a gap that no known technique closes.[^26] ToS does not claim to solve it—it formalizes *what exactly* is provable (dissipation, two-dimensional regularity, conditional three-dimensional regularity) and *where* the boundary runs.

*Regularity is a role-property of the process (whether the higher norms remain under control). In two dimensions it is unconditional; in three it is conditional, and unconditional three-dimensional regularity is an open boundary, an honest “wall.” ToS outlines the frontier rather than passing off the desired as proved.*

### The Synthesis of Part IX

*From the volume — [chapter 9.5, this section](<math/Volume/09 Partial Differential Equations/05 Navier Stokes and Synthesis.md#the-synthesis-of-part-ix>).*

Part IX carried one system—*a partial differential equation as a process of grid functions on a space-time grid*—through four roles of the spatial operator. Let us gather its E/R/R structure and the map of boundaries.

**The unified structure.** *Rules*: at all levels, the grid, the finite-difference scheme $u^{n+1}=u^n+\Delta t \mathcal L_h u^n$, and the finite laws (energy, mass, causality, maximum). *Roles*: the profile $u^n$ is the role-state; the spatial operator $\mathcal L_h$ is a role, and its form sets the type (smoothing / propagation / transport / their combination in NS); stability is the role-mode (CFL). *Elements*: rational values at the nodes, finite grids and steps; completed solutions lie outside the elements (P4).

**The map of boundaries of Part IX.** What is proved falls into three honest layers:

| **Chapter** | **Proved core** | **Status** |
|---|---|---|
| 9.2 Heat | maximum principle, dissipation of energy, CFL | 0 axioms |
| 9.3 Wave | causality, finite speed | 0 axioms |
| 9.4 Transport | conservation of mass, box, shift | 0 axioms |
| 9.5 Navier–Stokes | dissipation, 2D regular, 3D conditionally | domain axioms on the coupling constant (+ L3) |
| Boundary of the whole Part | continuum limit, weak solutions in $L^2$/Sobolev, shock waves, unconditional 3D regularity | role-limits / open |

The triptych (heat, wave, transport) is 0-axiom over ℚ; Navier–Stokes is richer in proofs but honestly carries domain axioms on the coupling constant and runs up against the open three-dimensional wall. The continuum limit, weak solutions, and completed equations are the single role-limit boundary of the whole Part.

*A partial differential equation is a role-process of grid functions; the type of the equation is a role of the spatial operator; conservation laws and estimates are finite sums; stability is CFL; the completed solution is a role-limit. Navier–Stokes combines all the roles and leads up to the honest boundary of knowledge, an open Millennium Problem.*

### Closing

*From the volume — [chapter 9.5, this section](<math/Volume/09 Partial Differential Equations/05 Navier Stokes and Synthesis.md#closing>).*

From numbers to processes, from processes to equations of change—such was the path. Part II showed number as a role-quantity; the Parts on analysis, the limit as a process rather than a completed object; Part VIII, the solution of an ordinary equation as a Cauchy process of approximations; Part IX, the solution of a partial differential equation as a process of grid functions on a space-time grid. One ontology held everything: the finite is actual, rational at every stage; infinity and continuity are role-limits toward which processes are directed, but which in many key finite layers need not be actualized as a completed foundation in order to carry on mathematics.

Partial differential equations are the ultimate test of this view, for it is precisely here that the continuum seems ineliminable. Part IX has shown that here too the substantive core is finite and rational: heat smooths, the wave propagates, transport moves, and Navier–Stokes combines them and leads up to the honest boundary of open knowledge. The completed continuum remains a direction, not a foundation.

*The solution of a partial differential equation is a process of finite rational profiles, not a completed function of the continuum; the types of equations are roles of the spatial operator; and the boundary of the provable—from the continuum limit to three-dimensional regularity—is outlined honestly. Such is the outcome of Part IX and the image of the whole volume: mathematics as a process whose limits are roles, not things.*

**Formalization of the subtopic:** [[math/db/src/analysis/FourierLaplacian.v.md|FourierLaplacian.v]] · [[math/db/src/foundation/SheafLaplacianQ.v.md|SheafLaplacianQ.v]] · [[math/db/src/navier_stokes/AdvectionEnergyConservation.v.md|AdvectionEnergyConservation.v]] · [[math/db/src/navier_stokes/AttackSynthesis.v.md|AttackSynthesis.v]] · [[math/db/src/navier_stokes/ConcentrationBound.v.md|ConcentrationBound.v]] · [[math/db/src/navier_stokes/Depletion.v.md|Depletion.v]] · [[math/db/src/navier_stokes/EnergyConstraint.v.md|EnergyConstraint.v]] · [[math/db/src/navier_stokes/EnergyEstimate.v.md|EnergyEstimate.v]] · [[math/db/src/navier_stokes/FatouRegularity.v.md|FatouRegularity.v]] · [[math/db/src/navier_stokes/GalerkinAdvection.v.md|GalerkinAdvection.v]] · [[math/db/src/navier_stokes/GalerkinConvergence.v.md|GalerkinConvergence.v]] · [[math/db/src/navier_stokes/GalerkinEnergyEstimate.v.md|GalerkinEnergyEstimate.v]] · and 13 more in the [[math/db/pde|formalization database]]

## E/R/R Analysis

The E/R/R analysis of chapters 9.1, 9.2, 9.3 and 9.4: this is their home topic — its subtopics take up most of the chapter.

### E/R/R Analysis: The Solution as a Role-Process on a Grid (chapter 9.1)

*From the volume — [chapter 9.1, this section](<math/Volume/09 Partial Differential Equations/01 Solution as Process on a Space Time Grid.md#err-analysis-the-solution-as-a-role-process-on-a-grid>).*

#### Setup

Let us analyze the constructed system—the solution of a partial differential equation as a process on a space-time grid—in terms of E/R/R. A reservation about the level: the “system of the solution” here is a substantive *interpretation* of the construction (the grid plus the finite-difference scheme plus the discrete laws), not an object literally declared in the code as `System`. The analysis is an ontological comprehension of the structure of the Part and a reading of the author’s E/R/R headers of the supporting files,[^27] not an attribution of new formal claims to the code. As before, the abbreviation sets the epistemic order (Elements $\to$ Roles $\to$ Rules); we conduct the analysis in the generating one.

#### Analysis in the Generating Order

**Rules ($\leftrightarrow$ L5).** At the foundation are the space-time grid and the finite-difference scheme $u^{n+1} = u^n + \Delta t\cdot\mathcal L_h u^n$, where $\mathcal L_h$ is the discrete spatial operator (gradient, Laplacian). Above it is the discrete calculus: summation by parts and Green’s formula, which translate the operator into energy quantities. The construction is crowned by the finite laws—dissipation of energy, conservation of mass, the maximum principle—and the stability condition (CFL). The universal layer is the laws L1–L5; the concrete layer is the formulas of the differences and the scheme.

**Roles ($\leftrightarrow$ L4).** The rules set the roles. The profile $u^n$ is the role-state (a snapshot of the field in time). The discrete operator $\mathcal L_h$ is the role-spatial-law, and its concrete form decides the type: smoothing, propagation, or transport. The Courant number is the role-condition of stability. The discrete energy and mass are role-conserved (or role-dissipating) quantities. And the completed $u(x,t)$ and the continuum limit are the role-limit.

**Elements ($\leftrightarrow$ L1${}+{}$P4).** The bearers are finite:
grid functions $u^n:\{0,…,N{-}1\}\toℚ$, the values at the nodes $u^n_j\inℚ$, finite sums $\sum_{j<N}$, a finite grid, and a finite step number. Under P4 neither the completed solution function nor the continuum limit is an element: finite profiles at finite stages are actual; what is actualized is the process of refinement, not its limit.

| **Component** | **What it determines** | **E/R/R** |
|---|---|---|
| grid $x_j,t_n$; scheme $u^{n+1}=u^n+\Delta t \mathcal L_h u^n$; Green’s formula; laws; CFL | HOW the profile evolves and is controlled | Rules ($L5$) |
| profile $u^n$; operator $\mathcal L_h$ (type); Courant number; energy/mass; $u(x,t)$ as a limit | WHAT FOR the bearers are significant: roles in the process | Roles ($L4$) |
| grid functions $u^n_j\inℚ$; finite sums; grid; step number | WHAT exists at each stage (finite, P4) | Elements ($L1$, P4) |

#### Well-Formedness Check and What the Analysis Yields

The system is well-formed: each component falls into exactly one E/R/R category, and there is no self-reference (P1). What is essential is what is *absent* here: the solution process does *not* take as its element “the function $u(x,t)$ as a completed object” or “the continuous domain.” Space is discretized by a finite grid, the derivative is a finite difference, and the laws (energy, mass, maximum) are checked as finite sums. It is precisely this finiteness of every stage that separates what is proved (the discrete calculus over ℚ, without axioms; the laws and stability of concrete schemes—in the following chapters, likewise as finite rational facts) from the boundary (the continuous solution and the limit—a role-limit).

What the analysis yields. It translates the design of the Part into the language of structure: *the solution is a Role-process* of grid functions; *the type of the equation is a Role* of the spatial operator; *a finite difference is a Role-derivative*; and the profiles $u^n_j$ and sums themselves are *Elements* (finite at every stage). To take “the solution” or a continuous function as a completed object-Element is to put the role-limit in the place of an Element—the same confusion of categories as “the solution of an ODE as a ready function” (Chapter 8.1) or “a point as an object” instead of a class (Chapter 4.3). A partial differential equation is solved not by extracting a ready function but by unfolding a process of profiles on a grid.

The next chapter presents the first and canonical process of this kind, the heat equation: diffusion as a process of smoothing, with the maximum principle and the dissipation of energy proved over ℚ.

### E/R/R Analysis: Diffusion as a Role-Averaging (chapter 9.2)

*From the volume — [chapter 9.2, this section](<math/Volume/09 Partial Differential Equations/02 Heat Equation Diffusion as Smoothing.md#err-analysis-diffusion-as-a-role-averaging>).*

#### Setup

Let us analyze the constructed system—heat conduction as a process of smoothing—in terms of E/R/R, reading the E/R/R header of `ProcessHeatEquation.v`.[^28] This is an ontological comprehension and a reading of the header. The abbreviation sets the epistemic order (Elements $\to$ Roles $\to$ Rules); we conduct the analysis in the generating one.

#### Analysis in the Generating Order

**Rules ($\leftrightarrow$ L5).** At the foundation is the explicit scheme $u^{n+1}_j = r u_{j-1} + (1-2r) u_j + r u_{j+1}$, which for $0\le r\le\tfrac12$ is a convex averaging. Above it are two consequences: the maximum principle (a convex average does not leave the interval of values) and the dissipation of energy (Jensen plus cyclic shifts of sums). Crowning it is the stability condition $r\le\tfrac12$, which is also the nonnegativity of the weights. The universal E/R/R layer sets roles and rules; the concrete formal layer is the formula of the step, CFL, and finite rational inequalities.

**Roles ($\leftrightarrow$ L4).** The rules set the roles. The profile $u^n$ is the role-state (the distribution of heat in time). The rate $r$ is the role-weights of mixing. The interval $[ m,M ]$ is the role-invariant preserved by the maximum principle. Energy is the role-dissipating quantity. The condition $r\le\tfrac12$ is the role-mode (the weights are fractions). And the uniform profile toward which diffusion tends is the role-limit, not actualized as a completed solution.

**Elements ($\leftrightarrow$ L1${}+{}$P4).** The bearers are finite:
rational values at the nodes $u^n_j\inℚ$, the weights $r,1-2r\inℚ$, a finite grid, a finite step number. Under P4 neither the completed solution nor the heat kernel is an element: finite profiles at finite stages are actual.

| **Component** | **What it determines** | **E/R/R** |
|---|---|---|
| scheme $u^{n+1}_j=r u_{j-1}+(1-2r)u_j+r u_{j+1}$; maximum principle; dissipation; CFL $r\le\tfrac12$ | HOW the averaging is arranged and what it preserves | Rules ($L5$) |
| profile $u^n$; rate $r$; box invariant; energy; uniform limit | WHAT FOR the bearers are significant: roles in smoothing | Roles ($L4$) |
| $u^n_j\inℚ$; weights $r,1-2r$; finite grid; step number | WHAT exists at each stage (finite, P4) | Elements ($L1$, P4) |

#### Well-Formedness Check and What the Analysis Yields

The system is well-formed: each component falls into exactly one E/R/R category, and there is no self-reference (P1). What is essential is that the maximum principle is expressed as the preservation of an *interval-invariant*, not through the construction of the maximum and minimum as separate objects; and dissipation, as the monotonicity of a finite sum. Neither “the completed solution” nor “the limiting profile” enters as an element: averaging acts on a finite profile and produces a finite profile. That is precisely why heat conduction here needs neither the Gaussian nor the continuum limit.

What the analysis yields. It translates the chapter into the language of structure: *diffusion is a Role-averaging*, *the maximum principle is a Rule of preserving the interval-invariant*, *dissipation is a Rule of monotone smoothing*, and the values $u^n_j$ and weights $r$ are *Elements*. To take the heat kernel or $u(x,t)$ as a completed object-Element is to put the role-limit in the place of an Element—the same confusion as “the solution of an ODE as a ready function” (Chapter 8.1). Heat conduction is a process of averaging; its limit is a direction, not a built entity.

The next chapter changes the role of the spatial operator: from smoothing diffusion to *propagation*. The wave equation does not average but transmits a disturbance with finite speed; its process core is causality.

### E/R/R Analysis: The Wave as a Role-Propagation (chapter 9.3)

*From the volume — [chapter 9.3, this section](<math/Volume/09 Partial Differential Equations/03 Wave Equation Propagation.md#err-analysis-the-wave-as-a-role-propagation>).*

#### Setup

Let us analyze the constructed system—the wave as a process of propagation—in terms of E/R/R, reading the E/R/R header of `ProcessWaveEnergy.v`.[^29] This is an ontological comprehension and a reading of the header. The abbreviation sets the epistemic order (Elements $\to$ Roles $\to$ Rules); we conduct the analysis in the generating one.

#### Analysis in the Generating Order

**Rules ($\leftrightarrow$ L5).** At the foundation is the leapfrog scheme $u^{n+1} = 2u^n - u^{n-1} + s \Delta_h u^n$ with a finite domain of dependence. Above it is causality: local (zeros in a neighborhood give zero) and global (a quiet region stays quiet in its interior), whence finite speed. The stability condition $c^2\le1$ (CFL) and the conservation of energy belong to the energy layer, left as a boundary; the proved core is causality and finite speed. The universal E/R/R layer sets roles and rules; the concrete formal layer is the leapfrog formula and causality.

**Roles ($\leftrightarrow$ L4).** The rules set the roles. The pair $(u^n, u^{n-1})$ is the role-state (the second order requires two levels). The Laplacian is the role-coupling between neighboring oscillators. The Courant number $s$ is the role-mode of stability. The front of the disturbance is the role-boundary of propagation, moving with finite speed. And the completed wave is the role-limit; the discrete conservation of energy is a boundary of the formalization.

**Elements ($\leftrightarrow$ L1${}+{}$P4).** The bearers are finite:
rational values at the nodes on two time levels, a finite grid, the Courant number $s\inℚ$. Under P4 neither the completed wave nor the dispersion limit is an element: finite profiles at finite stages are actual.

| **Component** | **What it determines** | **E/R/R** |
|---|---|---|
| leapfrog $u^{n+1}=2u^n-u^{n-1}+s\Delta_h u^n$; finite domain of dependence; finite speed (CFL/energy—a boundary) | HOW a disturbance propagates | Rules ($L5$) |
| pair $(u^n,u^{n-1})$; Laplacian-coupling; Courant number; front; energy as a limit | WHAT FOR the bearers are significant: roles in propagation | Roles ($L4$) |
| rational values on two levels; finite grid; $s\inℚ$ | WHAT exists at each stage (finite, P4) | Elements ($L1$, P4) |

#### Well-Formedness Check and What the Analysis Yields

The system is well-formed: each component falls into exactly one E/R/R category, and there is no self-reference (P1). What is essential is that the state of the wave is a *pair* of levels, not a single profile: an attempt to make do with one level would confuse the second-order role-state with the first-order one. And it is essential that causality is expressed through the finite domain of dependence—a finite fact about the formula of the step—not through a completed cone of influence as an object. That is precisely why the wave here needs neither a completed energy nor the continuum limit: propagation is a process with finite speed.

What the analysis yields. It translates the chapter into the language of structure: *the wave is a Role-propagation*; *the Laplacian is a Role-coupling* (not averaging); *finite speed is a Role-consequence* of locality; and the values on two levels are *Elements*. To take the completed wave or its energy as an object-Element is to put the role-limit in the place of an Element. The wave is a process of propagation with finite speed; its energy and the continuum limit are a direction, not built entities.

The next chapter closes the triptych with the third role of the spatial operator, *transport*: the advection equation neither smooths nor propagates an oscillation but *moves the profile* as a whole, preserving mass.

### E/R/R Analysis: Transport as a Role-Motion (chapter 9.4)

*From the volume — [chapter 9.4, this section](<math/Volume/09 Partial Differential Equations/04 Transport and Nonlinearity.md#err-analysis-transport-as-a-role-motion>).*

#### Setup

Let us analyze the constructed system—transport as a process of moving the profile—in terms of E/R/R, reading the E/R/R header of `ProcessTransport.v`.[^30] This is an ontological comprehension and a reading of the header. The abbreviation sets the epistemic order (Elements $\to$ Roles $\to$ Rules); we conduct the analysis in the generating one.

#### Analysis in the Generating Order

**Rules ($\leftrightarrow$ L5).** At the foundation is the upwind scheme $u^{n+1}_j = (1-\nu)u_j + \nu u_{j-1}$, convex for $0\le\nu\le1$. Above it are conservation of mass (the cyclic shift of a sum), nonnegativity, and box preservation; at $\nu=1$, the exact shift. Crowning it is the stability condition $\nu\le1$ (the nonnegativity of the weights). Nonlinear transport (Burgers, shock waves) is a rule that goes beyond the smooth process and is left as a boundary. The universal E/R/R layer sets roles and rules; the concrete formal layer is the formula of the step, conservation of mass, the box, and CFL.

**Roles ($\leftrightarrow$ L4).** The rules set the roles. The profile $u^n$ is the role-state. The Courant number $\nu$ is the role-fraction of displacement per step. The total mass is the role-conserved quantity. The shift is the role-transport. The speed $a$ is the role-velocity of motion. And the completed solution $u(x-at)$ and the shock wave are the role-limit (and a boundary for the nonlinear case).

**Elements ($\leftrightarrow$ L1${}+{}$P4).** The bearers are finite:
rational values at the nodes $u^n_j\inℚ$, the weights $1-\nu,\nu\inℚ$, a finite grid, a finite step. Under P4 neither the completed solution nor the discontinuity is an element: finite profiles at finite stages are actual.

| **Component** | **What it determines** | **E/R/R** |
|---|---|---|
| upwind $u^{n+1}_j=(1-\nu)u_j+\nu u_{j-1}$; conservation of mass; box; shift at $\nu=1$; CFL $\nu\le1$ | HOW the profile moves while conserving mass | Rules ($L5$) |
| profile $u^n$; Courant number $\nu$; mass; shift; speed $a$; solution $u(x-at)$ as a limit | WHAT FOR the bearers are significant: roles in motion | Roles ($L4$) |
| $u^n_j\inℚ$; weights $1-\nu,\nu$; finite grid; step | WHAT exists at each stage (finite, P4) | Elements ($L1$, P4) |

#### Well-Formedness Check and What the Analysis Yields

The system is well-formed: each component falls into exactly one E/R/R category, and there is no self-reference (P1). It is essential that conservation of mass is expressed as an equality of finite sums (through a cyclic shift), not through an integral over a completed domain; that motion is the shift of a finite profile, not the evolution of a ready function $u(x-at)$; and that the discontinuity (the shock wave) is deliberately *not* taken as an element—it goes beyond the smooth process and is marked as a boundary. That is precisely why linear transport here is fully finite and rational, while nonlinear transport is honestly deferred.

What the analysis yields. It translates the chapter into the language of structure: *transport is a Role-motion* of the profile; *conservation of mass is a Rule* (the quantity is fixed, the position changes); *the Courant number is a Role-fraction of displacement*; and the values $u^n_j$ are *Elements*. To take the completed solution or the shock wave as an object-Element is to put the role-limit (or an extra-process discontinuity) in the place of an Element. Linear transport is a finite process of motion with conservation of mass; nonlinearity is the direction toward Navier–Stokes.

The final chapter of the Part turns to this direction: the Navier–Stokes equations, where all three roles of the triptych converge—diffusion, transport, coupling—and where energy methods give dissipation and conditional regularity, while unconditional three-dimensional regularity remains an honest “wall.”

## Formalization of the Topic

36 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/pde|formalization database]].

[[math/db/src/acoustics/HierarchyTheorem.v.md|HierarchyTheorem.v]] · [[math/db/src/acoustics/WavePropagation.v.md|WavePropagation.v]] · [[math/db/src/analysis/FourierLaplacian.v.md|FourierLaplacian.v]] · [[math/db/src/foundation/SheafLaplacianQ.v.md|SheafLaplacianQ.v]] · [[math/db/src/navier_stokes/AdvectionEnergyConservation.v.md|AdvectionEnergyConservation.v]] · [[math/db/src/navier_stokes/AttackSynthesis.v.md|AttackSynthesis.v]] · [[math/db/src/navier_stokes/ConcentrationBound.v.md|ConcentrationBound.v]] · [[math/db/src/navier_stokes/Depletion.v.md|Depletion.v]] · [[math/db/src/navier_stokes/EnergyConstraint.v.md|EnergyConstraint.v]] · [[math/db/src/navier_stokes/EnergyEstimate.v.md|EnergyEstimate.v]] · [[math/db/src/navier_stokes/FatouRegularity.v.md|FatouRegularity.v]] · [[math/db/src/navier_stokes/FiniteDifference.v.md|FiniteDifference.v]] · [[math/db/src/navier_stokes/GalerkinAdvection.v.md|GalerkinAdvection.v]] · [[math/db/src/navier_stokes/GalerkinConvergence.v.md|GalerkinConvergence.v]] · [[math/db/src/navier_stokes/GalerkinEnergyEstimate.v.md|GalerkinEnergyEstimate.v]] · [[math/db/src/navier_stokes/GalerkinEnstrophyRegion.v.md|GalerkinEnstrophyRegion.v]] · [[math/db/src/navier_stokes/GalerkinFiniteRegularity.v.md|GalerkinFiniteRegularity.v]] · [[math/db/src/navier_stokes/GalerkinSystem.v.md|GalerkinSystem.v]] · [[math/db/src/navier_stokes/GridFunction.v.md|GridFunction.v]] · [[math/db/src/navier_stokes/HonestAssessment.v.md|HonestAssessment.v]] · [[math/db/src/navier_stokes/InvariantRegion.v.md|InvariantRegion.v]] · [[math/db/src/navier_stokes/PerModeBound.v.md|PerModeBound.v]] · [[math/db/src/navier_stokes/TriadicInteraction.v.md|TriadicInteraction.v]] · [[math/db/src/process/ProcessBurgersStep.v.md|ProcessBurgersStep.v]] · [[math/db/src/process/ProcessGrowthExponentGap.v.md|ProcessGrowthExponentGap.v]] · [[math/db/src/process/ProcessHeatEquation.v.md|ProcessHeatEquation.v]] · [[math/db/src/process/ProcessHeatProcess.v.md|ProcessHeatProcess.v]] · [[math/db/src/process/ProcessPDEGreen.v.md|ProcessPDEGreen.v]] · [[math/db/src/process/ProcessPeriodicGrid.v.md|ProcessPeriodicGrid.v]] · [[math/db/src/process/ProcessTransport.v.md|ProcessTransport.v]] · [[math/db/src/process/ProcessTransportProcess.v.md|ProcessTransportProcess.v]] · [[math/db/src/process/ProcessWaveConservation.v.md|ProcessWaveConservation.v]] · [[math/db/src/process/ProcessWaveEnergy.v.md|ProcessWaveEnergy.v]] · [[math/db/src/process/ProcessWaveProcess.v.md|ProcessWaveProcess.v]] · [[math/db/src/stdlib/HeatKernelLattice.v.md|HeatKernelLattice.v]] · [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]]

<script src="/math/db/assets/math-cards.js?v=4c7eb58b5b" data-mc-boot></script>

---

[^1]: `fd` (the forward difference) and `dd` (the second difference) in `FiniteDifference.v`; the identity `dd_eq_fd_fd`: the second difference is the composition of first differences. The linearity of both operators is in the same file, 0 axioms.
[^2]: `abel_summation` and `abel_periodic` in `FiniteDifference.v`: $\sum (\nabla_h f)_i  g_i + \sum f_{i+1}(\nabla_h g)_i = f_N g_N - f_0 g_0$, and for periodic functions the right-hand side is zero. 0 axioms.
[^3]: `green_dirichlet_periodic` and `lap_norm_bound` in `ProcessPDEGreen.v` (a new file of Part IX, checked with `Print Assumptions`: “closed under the global context”), 0 axioms, for the forward Laplacian. The energy estimate for heat conduction (Chapter 9.2) is given not by this identity directly but by convexity (Jensen’s inequality) together with the lemmas on the cyclic shift of a sum (`sum_ns_shift_periodic`, `sum_pred_shift_periodic`, in the same file); Green’s formula is a canonical discrete instrument in its own right.
[^4]: Here, as was cautioned in Chapter 9.1, the *centered* Laplacian is used (not the repeated forward difference `dd`); the left neighbor on the periodic grid is the cyclic predecessor `ppred`.
[^5]: `heat_step` in `ProcessHeatEquation.v`; linearity is `heat_step_linear`. The condition $0\le r\le\tfrac12$ is exactly the nonnegativity of the weights: it is *also* the CFL stability condition.
[^6]: `heat_step_box` in `ProcessHeatEquation.v`: for $0\le r$ and $2r\le1$, `in_box u lo hi` implies `in_box (heat_step r N u) lo hi`. The proof is the nonnegativity of the weights plus the fact that they sum to one; there is no need to build the maximum or the minimum as separate objects—we work with the interval invariant. 0 axioms.
[^7]: `heat_iter_box`: for any number of steps, `in_box` is preserved. 0 axioms.
[^8]: `heat_step_energy` in `ProcessHeatEquation.v`: the nodewise Jensen `jensen3` (the nonnegativity of the variance of a three-point convex combination) plus the lemmas on the cyclic shift of a sum (`sum_pred_shift_periodic`, `sum_ns_shift_periodic` from `ProcessPDEGreen.v`, Chapter 9.1). 0 axioms.
[^9]: `heat_peak_drops`: `heat_step (1#4) 4 u_imp 0 == 1#2`. Exact rational arithmetic (`vm_compute`).
[^10]: `heat_energy_value` ($E = 3/8$) and `heat_energy_decreased` ($3/8 < 1$) in `ProcessHeatEquation.v`.
[^11]: `wave_step` and its linearity `wave_step_linear` in `ProcessWaveEnergy.v`.
[^12]: `wave_step_local_zero` in `ProcessWaveEnergy.v`: if the three neighboring current values and the node’s own past are zero, the next value is zero. The proof is the substitution of zeros into the formula of the step. 0 axioms.
[^13]: `wave_step_interior_zero` in `ProcessWaveEnergy.v`: the vanishing of both levels on $[a,b]$ implies the vanishing of the next level on $[a+1,b-1]$. 0 axioms.
[^14]: `wave_reaches_neighbor`: `wave_step (1#2) 5 wzero wimp 1 == 1#2` (the neighbor is reached); `wave_finite_speed_concrete`: `wave_step (1#2) 5 wzero wimp 0 == 0` (the node at distance 2 is not reached); `wave_peak_value`: the peak $=1$. Exact rational arithmetic.
[^15]: `transport_step` in `ProcessTransport.v`; linearity is `transport_step_linear`. The left neighbor on the periodic grid is the cyclic predecessor `ppred`.
[^16]: `transport_shift`: `transport_step 1 N u j == u (ppred N j)`. The exact shift is the maximal motion per step that CFL admits.
[^17]: `transport_mass` in `ProcessTransport.v`: `sum_Q_ns (transport_step nu N u) N == sum_Q_ns u N`. It relies on `sum_pred_shift_periodic` (Chapter 9.1); it requires only $N>0$ (the cyclic shift of a sum) and does not depend on $\nu$. 0 axioms.
[^18]: `transport_step_nonneg`: for $0\le\nu\le1$, nonnegativity implies nonnegativity at the next step.
[^19]: `transport_step_box` and `transport_iter_box`: a convex combination keeps the values in $[ m,M ]$, as with heat.
[^20]: `transport_mass_concrete`: `sum_Q_ns (transport_step (1#2) 4 p_prof) 4 == 8`. Exact rational arithmetic.
[^21]: `transport_full_shift`: `transport_step 1 4 p_prof 1 == 5`.
[^22]: `B_antisym` in `GalerkinSystem.v` is a lemma: `B_coeff k l m := B_raw k l m - B_raw k m l`, with `B_raw` an abstract parameter; the file has no axioms. It formalizes that convection *conserves* energy (it only transfers it between modes), neither creating nor destroying it—the discrete analogue of $\int (u\cdot\nabla u)\cdot u = 0$.
[^23]: `energy_rate_formula` (`GalerkinSystem.v`: $dE/dt=-2\nu\Omega$; the nonlinear contribution is zero—`nonlinear_energy_zero`) and `energy_bounded_by_initial`, `energy_monotone` (`EnergyEstimate.v`): $E$ is monotone and bounded by the initial energy, unconditionally. They rely on `B_antisym`.
[^24]: `unconditional_2d`: `stretching_2d == 0` (`AttackSynthesis.v`). The absence of stretching is the reason for unconditional two-dimensional regularity.
[^25]: `conditional_regularity_theorem` and the invariant region (`ConcentrationBound.v`, `EnergyEstimate.v`): with subcritical enstrophy, regularity is preserved. There is no unconditional passage into this region—this is the gap.
[^26]: `millennium_gap_precise` (`AttackSynthesis.v`): the precise formulation of the gap, $\alpha=2$ versus $\alpha=1$; it is accompanied by an honest assessment (`HonestAssessment.v`) that the problem remains open.
[^27]: The headers label directly: `ProcessPDEGreen.v`—Elements: grid functions, finite sums; Roles: `fd` is the role-gradient, `dd` the role-Laplacian, Green’s formula the role-instrument; Rules: summation by parts, $\norm{\Delta u}^2\le4\norm{\nabla u}^2$.
[^28]: The header labels directly: Rules—`heat_step` as a convex combination for $r\le\tfrac12$, the maximum principle, dissipation; Roles—$u^n$ the role-state, $r$ the role-rate, the box the role-invariant, energy the role-dissipating quantity; Elements—rational $u_j$, a finite grid, a step.
[^29]: The header labels directly: Rules—leapfrog, the finite domain of dependence, finite speed, CFL $c^2\le1$; Roles—$(u^n,u^{n-1})$ the role-pair, $s$ the role-Courant, the front the role-boundary, finite speed the role-causality; Elements—rational values on two levels, a finite grid.
[^30]: The header labels directly: Rules—the upwind step, a convex combination for $\nu\le1$, conservation of mass, the shift at $\nu=1$, CFL; Roles—$u^n$ the role-profile, $\nu$ the role-Courant, mass the role-conserved, the shift the role-transport; Elements—rational $u_j$, a finite grid.
