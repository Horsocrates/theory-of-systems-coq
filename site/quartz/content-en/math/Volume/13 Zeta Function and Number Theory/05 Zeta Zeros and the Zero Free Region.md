---
title: "Chapter 5. The Zeros of Zeta and the Zero-Free Region"
lang: en
translationOf: "math/Том Математика/13 Дзета-функция и теория чисел/05 Нули дзеты и свободная от нулей зона.md"
sourceBlob: a3ee44e72aa1e660a6a645b26a23348387ff490e
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

Chapter 13.4 showed that the nontrivial zeros of zeta live in the critical strip $0<\Re s<1$ and are symmetric about the line $\Re s=1/2$. This chapter introduces the main technical tool of analytic number theory—the *zero-free region*—and its machine-checkable core. And here it is especially important to keep the cut: the repository proves *rational and algebraic* pieces (identities, estimates, counting processes—all with 0 axioms), while the full *complex-analytic* theorems (the de la Vallée Poussin region, the Riemann–von Mangoldt asymptotics) remain a classical reading.

**A zero as a process.**  In ToS a zero of zeta is not a point of a completed set but a *process*: a complex Cauchy sequence $\rho\colonℕ\to\mathbb{TC}$ whose value converges to zero. The formalization records the first half of this role—a Cauchy process in the critical strip (`in_strip_cauchy`)—and the predicates of position; the condition that zeta vanishes is a horizon of the formalization: it requires zeta at a complex argument (Chapter 13.4).[^1] The known small zeros—$\rho_1\approx\tfrac12+14.13 i$, $\rho_2\approx\tfrac12+21.02 i,…$—are *numerical* data (huge initial ranges have been checked, all on the critical line); they enter the repository as a landmark, not as machine-constructed objects.

## The Zero-Free Region

A *zero-free region* is a region guaranteed to contain no zeros. The classical region of de la Vallée Poussin (1899):

$$
\Re s \;>\; 1 - \frac{c}{\log|\Im s|}
$$

for some $c>0$: the zeros recede from the line $\Re s=1$ at the rate $O(1/\log|t|)$.

What is *machine-checked* is the *rational* core of the mechanism “the pole repels the zeros from $\Re s=1$”: the Mertens combination and the lower estimate through the pole, with explicit rational bounds.[^2]

## The Trigonometric Inequality: The Algebraic Core

The main tool in the proof of the classical zero-free region is the inequality

$$
3 + 4\cos\theta + \cos 2\theta \;\ge\; 0\quad\text{for all }\theta.
$$

It is proved *algebraically*, without any analysis: substituting $\cos 2\theta=2\cos^2\theta-1$,

$$
3 + 4\cos\theta + 2\cos^2\theta - 1 \;=\; 2 + 4\cos\theta + 2\cos^2\theta \;=\; 2(1+\cos\theta)^2 \;\ge\; 0.
$$

In ToS this is precisely the machine-checked core—and in the most honest form: the inequality is proved as an *algebraic identity over $ℚ$* for *any* rational $x$ playing the role of a “cosine proxy,” not as a statement about the real $\cos\theta$.[^3]

**How this locks out the zeros.**  For $s=\sigma+it$ the inequality (through the Dirichlet series for the logarithm of zeta) implies

$$
3\log|\zeta(\sigma)| + 4\log|\zeta(\sigma+it)| + \log|\zeta(\sigma+2it)| \;\ge\; 0.
$$

Were $\zeta(\sigma+it)=0$, the middle term would go off to $-\infty$; but the first term $3\log|\zeta(\sigma)|$, as $\sigma\to 1$, grows because of the pole more slowly than the middle term falls—and in a suitable region this gives a contradiction. The rational pieces of this *assembly*—the inequality and the pole estimate—are machine-checked separately. The inequality, moreover, is carried out without axioms on truncated Euler logarithmic sums (`MertensDirichletSynthesis.v`; footnote 3): for any unit phases $u(p)$ and nonnegative weights, the $3$–$4$–$1$ combination is nonnegative (`mertens_dirichlet_log_nonneg`), and the middle term is bounded from below through the other two (`mertens_repels_deep_dip`). The phases here are arbitrary: the link $u(p)=p^{-it}$, the connection with the pole estimate, and the passage to zeta at a complex argument remain a classical reading.[^4]

## The Zero-Counting Function $N(T)$

How many zeros lie in a horizontal strip of height $T$? The classical Riemann–von Mangoldt formula:

$$
N(T) \;=\; \frac{T}{2\pi}\log\frac{T}{2\pi e} + O(\log T),
$$

that is, the number of zeros grows roughly like $(T\log T)/(2\pi)$.

In ToS the counting of zeros is a *role-counter*: for each finite $T$ it is a concrete rational bound, not a property of a completed “set of all zeros.” Machine-checked is a *crude* rational control estimate $K\cdot(T+1)$—nonnegative, positive at a nonzero level, and monotone.[^5] This allows one to work with the zeros *algorithmically*: even if “the set of all zeros” is not a completed object, the control estimate gives a concrete number for each $T$.

## Properties of the Region and Progress toward the Riemann Hypothesis

The zero-free region is a ladder toward the Riemann Hypothesis:

- the classical region (de la Vallée Poussin): $\Re s>1-c/\log|t|$—proved classically;
- the Korobov–Vinogradov region (1958): wider than the classical one—proved classically;
- the hypothetical region under RH: $\Re s>1/2$—equivalent to the Riemann Hypothesis.

Progress in widening the zero-free region is progress in the direction of RH; this is an active field. In ToS the rational core is machine-checked (the trig inequality, the pole estimate, the counting process), while the regions themselves in their full complex form are a classical reading on top of this core. In addition, rational preparations are set up for a discussion of the zeros of the truncated $\zeta_N$: estimates of the real partial sums for $k\ge 2$, a crude counter, the reflection $\sigma\mapsto 1-\sigma$ with the fixed point $\tfrac12$. The zeros of the truncated sums themselves—a complex argument and the equation $\zeta_N(s)=0$—are not in the formalization; the *migration* of the zeros toward $\Re s=1/2$ is a classical reading and a horizon of the formalization.[^6]

## E/R/R Analysis: Zero-Process, Region-Rule, Counter-Role

**Rules (L5).**  The constituting rules are the *inequality* (the algebraic identity $2(1+x)^2\ge 0$ over $ℚ$, which in the classical reading locks the zeros out of the neighborhood of $\Re s=1$) and the *pole estimate*: the harmonic sum for $N\ge 4$ is greater than one (`pole_large`), and the gap between the partial sums at $k=1$ and $k=2$ exceeds any given number (`gap_unbounded`)—a rational surrogate of the analytic idea that the pole repels the zeros from $\Re s=1$. The zeros and the line $\Re s=1$ do not enter these two statements: together with the inequality they give the rational pieces of the rule of the zero-free region, while joining the pieces into an argument about zeros is a horizon of the formalization.

**Roles (L4).**  “A zero” is a *role-process* (a Cauchy sequence converging to zero); “the zero-free region” is a *role-region* (where the rule admits no zeros); “$N(T)$” is a *role-counter* (a concrete number at each finite level); “the migration of the zeros of $\zeta_N$” is a *role-squeeze* toward the critical line.

**Elements (L1${}+{}$P4).**  Concrete data: the rational values
`mertens_f`$(x)$ and `double_angle_form`$(x)$, the rational pole estimates `pole_lower_bound`, the rational counting estimates `zero_count_bound`$(K,T)$. *Not* elements: the completed set of all zeros, the full complex zero-free region, the asymptotics of $N(T)$ as a ready equality.

| **Component** | **What it determines** | **E/R/R category** |
|---|---|---|
| the algebraic inequality $2(1+x)^2\ge 0$; the pole estimate | the exclusion of zeros near $\Re s=1$ | Rule (L5) |
| zero ${}={}$ process; zone ${}={}$ region; $N(T)={}$ counter; migration ${}={}$ squeeze | the status of special points and of their distribution | Role (L4) |
| rational `mertens_f`, `pole_lower_bound`, `zero_count_bound` | the bearers at each stage | Element (L1${}+{}$P4) |

**What the analysis removes.**  The “trigonometric” inequality that locks out the zeros turns out to be *not* an analytic fact but an *algebraic identity over $ℚ$*—maximally transparent and machine-checkable. The counting of zeros is not a property of a completed infinity but a rational estimate at each finite level. ToS singles out precisely the finite rational core of the theory of zeros, honestly leaving the full complex analysis as a classical reading.

## What the Chapter Has Prepared

The zeros have been read as processes; the zero-free region as a rule. The rational core is sorted by status: `TrigInequality.v` (the algebraic $2(1+x)^2\ge 0$ over $ℚ$), `ZeroFreeRegion.v` (the pole estimate, the model width $c/(1+|t|)$), and `ZeroCountingProcess.v` (the crude counting estimate $K(T+1)$) are *0 axioms*; the synthesis `RH_Phase1_Synthesis.v` and the layer `PartialSumZeros.v` by the compiler also stand without axioms. The full complex region of de la Vallée Poussin $1-c/\log|t|$ and the Riemann–von Mangoldt asymptotics are honestly left classical.

Next:

- Chapter 13.6—the logarithmic derivative of zeta and von Mangoldt’s explicit formula, which links the zeros with the distribution of primes (where the von Mangoldt layer of our arithmetic base meshes with the analysis);
- Chapter 13.7—three equivalent forms of the Riemann Hypothesis (the “process” form directly uses the zero-process of this chapter) and the map of boundaries of the part, which gathers the continuum price, the classical reading, and the openness of RH.

---

[^1]: `src/zeta/ZetaZeros.v`: `CauchyComplex`${}={}ℕ\to{}$`TComplex`, the predicates `in_critical_strip`, `in_strip_cauchy` (until December 2026, `is_nontrivial_zero`), `on_critical_line`. The lemma `nontrivial_zero_cauchy` says that a process with the predicate `in_strip_cauchy` is a Cauchy process—this is the first half of the definition. There is no condition on the value of zeta in the predicate: it is satisfied, for example, by the constant process $\tfrac14$ (`quarter_in_strip_predicate`, `RH_Forms.v`). At the rational points $\sigma=p/q$ of the interval $(0,1)$ the value of zeta by the continuation formula $\eta(\sigma)/(1-2^{1-\sigma})$ is built as a Cauchy process without axioms in `src/zeta/DirichletEtaCriticalStrip.v` (62 `Qed`): the convergence of the eta process with a written-out modulus for all rational $p/q>0$ (`eta_real_process_cauchy_explicit`, `eta_real_process_cauchy`), agreement with the sum at integers $k\ge 2$—$\eta(k)\approx(1-2^{1-k})\zeta(k)$ (`eta_integer_eq_factor_zeta`), positivity $\eta(p/q)>0$ (`eta_strip_strictly_positive`); the value by the formula is negative and not equal to zero on $(0,1)\cap ℚ$ (`zeta_strip_strictly_negative`, `zeta_strip_real_never_zero`). That this formula gives the analytic continuation is a classical reading. In the same file is the record of a strip evaluator `StripEvaluator` consistent with these values: for every such evaluator, the zero predicate `is_zero_of_eval` excludes all constants $p/q\in(0,1)$, including $\tfrac14$ (`quarter_not_evaluator_zero`); the evaluator itself is not built—it is a premise.
[^2]: `src/zeta/ZeroFreeRegion.v` (its header says “AXIOMS: none,” 0 axioms): `pole_lower_bound`, `pole_lower_bound_nonneg`, `pole_lower_bound_monotone`, and `pole_large`—a lower estimate of the “pole” contribution, expressing the repulsion of the zeros from $\Re s=1$ at the rational/process level; also `mertens_combination`, `gap_unbounded`, `integer_zero_free`, and the *model* width $\texttt{dvp\_width}=c/(1+|t|)$ with $\texttt{dvp\_boundary}=1-\texttt{dvp\_width}\to 1$. *Important:* $c/(1+|t|)$ is a rational surrogate, *not* the classical width $c/\log|t|$. The full *complex* region of de la Vallée Poussin $\Re s>1-c/\log|t|$ is a classical result; the file formalizes its rational, estimating side.
[^3]: `src/zeta/TrigInequality.v` (its header: 0 axioms; and directly: “Over Q: we prove this for ALL rational $x$, not just $\cos\theta$”). Here `mertens_f`$(x)=2(1+x)^2$ (the Mertens combination after the substitution $\cos 2\theta\to{}$`double_angle_form`$(x)=2x^2-1$), and `mertens_f_nonneg`: $\texttt{mertens\_f}(x)\ge 0$ for all rational $x$; and `mertens_f_positive`: $\texttt{mertens\_f}(x)>0$ for $x\ne -1$ (with a zero only at $x=-1$, `mertens_f_zero_iff`); `trig_inequality_algebraic`, `trig_inequality_double_angle`. The trigonometric reading ($x=\cos\theta$) is the classical interpretation of a rational algebraic lemma. The complex-phase assembly of this inequality with the truncated Euler logarithmic series over `TComplex` is set out in `src/zeta/MertensDirichletSynthesis.v` (41 `Qed`, 0 axioms): the rational Cayley parametrization of the unit circle `cayley_unit` (`cayley_unit_norm_sq`), the double-angle formula `unit_circle_double_angle` and `tc_pow_square_double_angle`, the coincidence of the complex sum `re_log_euler` at zero phase with `log_zeta_approx` (`re_log_euler_at_zero_eq_log_zeta`), the identity and nonnegativity of the Mertens combination $3\text{–}4\text{–}1$ for any unit phases (`mertens_dirichlet_log_identity`, `mertens_dirichlet_log_nonneg`), and the finite barrier repelling dips `mertens_repels_deep_dip`. The phases here are arbitrary unit ones; the link $u(p)=p^{-it}$ is not formalized.
[^4]: `src/zeta/RH_Phase1_Synthesis.v` (13 `Qed`; by `Print Assumptions` all 15 declarations are free of assumptions): `zeta_phase1_complete` (until December 2026, `rh_phase1_complete`) gathers into one conjunction six previously proved facts—divergence at $k=1$, convergence at $k\ge 2$, the inequality $2(1+x)^2\ge 0$, the positivity of the partial sums, the fixedness of $\tfrac12$ under the reflection $\sigma\mapsto 1-\sigma$, and the inequality $\texttt{dvp\_boundary}<1$ for the model boundary; `left_wall`, `right_wall`, `squeeze` speak of the model width $\texttt{dvp\_width}=c/(1+|t|)$ (Chapter 13.7). Zeta at a complex argument and its zeros do not enter the file: there is no joining of the inequality and the pole estimate into an argument about zeros in the formalization. The full analytic form with the complex logarithm of zeta is classical.
[^5]: `src/zeta/ZeroCountingProcess.v` (its header says “AXIOMS: none,” 0 axioms): $\texttt{zero\_count\_bound} K T := K\cdot(T+1)$ is a *crude linear* estimate (with `zero_count_bound_nonneg`, `_pos`, `_mono_K`), *not* the Riemann–von Mangoldt formula. The full asymptotics $N(T)\sim(T\log T)/(2\pi)$ is a classical result. The file also has the model definition `strip_beta_is_half` (until December 2026, `rh_zero_variance`): “every rational number between $0$ and $1$ equals $1/2$.” It does not speak of the zeros of zeta and is refuted (`strip_beta_is_half_false`, `RH_ModelStatementsRefuted.v`, 0 axioms); `strip_beta_half_implies_no_deviation` (until December 2026, `rh_implies_no_deviation`) is a consequence of this false premise.
[^6]: `src/zeta/PartialSumZeros.v` (23 `Qed`; by `Print Assumptions` all 29 declarations are free of assumptions): `no_zeros_re_gt_2` is the inequality $0<2-\zeta_N(2)$; estimates of the real sums for integer $k\ge 2$: $1\le\zeta_N(k)\le 2$ (`zeta_in_interval`) and $1<\zeta_N(k)$ for $N\ge 1$ (`zeta_strict_interval`); `crude_zero_count`$(N)=N$; the decrease of the reciprocals $\tfrac1{N+3}<\tfrac1{N+2}$ (`perturbation_decreasing`); `reflect_sigma`$(\sigma)=1-\sigma$, `critical_line_fixed` ($1-\tfrac12=\tfrac12$), `zero_squeeze` (if $0<\sigma<1$, then $0<1-\sigma<1$), `reflection_distance` (a point and its reflection are equidistant from $\tfrac12$). There is no complex argument and no equation $\zeta_N(s)=0$ in the file: these are rational preparations, not statements about the zeros of $\zeta_N$.

---

Part: [[13 Zeta Function and Number Theory|Part XIII. The Zeta Function and Number Theory]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/13 Zeta Function and Number Theory/04 Functional Equation|Chapter 4. The Functional Equation]] · [[math/Volume/13 Zeta Function and Number Theory/06 Von Mangoldt Explicit Formula|Chapter 6. Von Mangoldt’s Explicit Formula]] →
