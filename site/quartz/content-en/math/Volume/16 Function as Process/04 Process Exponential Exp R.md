---
title: "Chapter 4. The Process Exponential exp_ℝ"
lang: en
translationOf: "math/Том Математика/16 Функция как процесс/04 Процессная экспонента exp_ℝ.md"
sourceBlob: 94d6a4a19f16e01d3c1796c09cba81d3eddcb7d4
translated: 2026-12-16
status: draft
---

## The Plan of the Chapter and the Change of Tier

The formal heart of Chapter 16.3—the identity $e^{-\ln(1-x)} = 1/(1-x)$—was obtained *on coefficients*: as an equality of formal series. To transfer it into an equality of *number*-processes (at every point $|x|<1$), we need a tool that we do not yet have: an exponential able to take as its argument a *whole process* rather than a rational number—the real exponential $\exp_{ℝ}\colon
\texttt{CauchySeq} \to \texttt{CauchySeq}$. This chapter builds it.

And here let us honestly note the *change of tier*. Chapters 16.1–16.3 lived on the purely formal side: everything was finite arithmetic of coefficients. Starting with this chapter we enter the *analytic* layer—the layer of Cauchy reals, where limits are at work. It too requires no axioms: convergence is everywhere proved by an explicit estimate of the tail, and the compiler shows 0 axioms for the whole real exponential. On the Law of Excluded Middle, L3, stands only a general statement that has no tail estimate: “an increasing bounded sequence is a Cauchy process.”[^8] The exponential does not need it.

The road is as follows. First, the engine: *Mertens’* theorem on the product of series, constructively over $ℚ$ (§ 16.4.2). On it, the *rational* exponential as a group homomorphism: the addition theorem, unit, invertibility (§ 16.4.3). Then the exponential *of a process*, $\exp_{ℝ}$, via a diagonal limit (§ 16.4.4). And finally its group homomorphism on the reals and *injectivity*, with two devices of our own (§ 16.4.5). The E/R/R analysis and the transition to the bridge of Chapter 16.5 complete the chapter (§ 16.4.6).

## The Engine: Mertens’ Theorem

For the exponential to be *multiplicative*—$\exp(u+v) = \exp(u)\exp(v)$—one must be able to multiply series as limits. Mertens’ general principle: the *Cauchy product* of two convergent series, at least one of which converges absolutely, converges to the product of their limits,

$$
\Bigl(\sum_i a_i\Bigr)\Bigl(\sum_j b_j\Bigr) = \sum_n \Bigl(\sum_{i+j=n} a_i b_j\Bigr).
$$

For the exponential series in the formalization a version suffices in which *both* series converge absolutely—the sums of their moduli form Cauchy processes; all the multiplicativity that follows rests on it. The general form of the principle is proved as well: one series converges absolutely, and for the second it is the partial sums themselves that form a Cauchy process.

In our system it is built *constructively over $ℚ$*—without recourse to the Rocq library type of real numbers, as an equality of processes. “Constructively over $ℚ$” here means that the estimates and the finite algebraic identities are carried out over rational thresholds and partial sums, and the equality of Cauchy processes is obtained from them by an explicit threshold—without axioms. The substantive step is a difference identity that turns the unmanageable off-diagonal part $A_n B_n - C_n$ into a block sum that can be estimated by Cauchy tails; the capstone is an $\varepsilon/2$ argument over two thresholds. Before this chapter the library *did not have* such an engine.[^1]

## The Rational Exponential: Addition and the Group Homomorphism

The first application of Mertens is the *addition theorem* of the exponential on a rational argument:

$$
\exp(u+v) \;\sim\; \exp(u)\cdot\exp(v)
$$

(here $\sim$ is the equality of number-processes). The proof reduces *all* the analysis to one coefficientwise identity: the convolution of the exponential series at the points $u$ and $v$ is the exponential series at the point $u+v$. And that identity is pure finite algebra: the *convolution recurrence* $(n+1) c_{n+1} = (u+v) c_n$, that is, the factorial form of the binomial identity *without* the binomial coefficients themselves.[^2]

With two companions the addition theorem turns the exponential into a *group homomorphism*. Unit: $\exp(0) \sim 1$. Invertibility: $\exp(-u)$ is the inverse of $\exp(u)$, since $\exp(u)\cdot\exp(-u) \sim
1$.[^3] The three process equalities together,

$$
\exp(u+v)\sim\exp(u)\cdot\exp(v),\quad \exp(0)\sim 1,\quad \exp(u)\cdot\exp(-u)\sim 1,
$$

say that the exponential behaves as a *homomorphism* from the additive group of the rationals $(ℚ,+,0,-)$ into the *multiplicative group of positive Cauchy processes* $ℝ^{+}$—addition passes into multiplication, zero into one, negation into inversion. This is the very canonical homomorphism that Part XI (algebra) knows abstractly; here it is built explicitly, over processes—as a set of proved group identities (we do not introduce a separate carrier $ℝ^{+}$ for this). Positivity is proved at once for the exponential of a process (§ 16.4.4): each of its values is positive, and each positive process is one of its values—at the point of its own logarithm. The logarithm of a positive process is built from a positivity witness—a rational lower bound holding from some step on—and does not depend on the choice of the witness; it is inverse to the exponential on both sides, turns a product into a sum, and preserves strict order.[^9]

## The Exponential of a Process: $\exp_{ℝ}$

So far the exponential takes a *rational* number as its argument. But a real number in our system is a *process* $P\colonℕ\toℚ$ (Part IV). To take the exponential of a real, we need $\exp_{ℝ}$, whose argument is a whole process.

It is built by a *diagonal*. Each rational approximation $P n$ gives a number-process $\exp(P n)$; the result is a sequence of processes, and its diagonal

$$
\exp_{ℝ}(P) \;:=\; \operatorname{diag}_n \exp(P n)
$$

is again a single Cauchy process—provided that the sequence of processes is *meta-Cauchy*.

```coq
Definition exp_R (P : CauchySeq) : CauchySeq :=
  diagonal_limit (fun n => exp_limit (P n)) (exp_meta_cauchy P).
```

Meta-Cauchy rests on two *uniform* pillars (the process $P$ is bounded by a number $B$). The first is the *uniform tail* of the exponential series: for all arguments of modulus $\le B$ the tail of the series is uniformly small. The second is *Lipschitz continuity in the argument*: close arguments give close partial sums, because $|a^{k} - b^{k}| \le k B^{k-1} |a-b|$ (telescoping of powers). The whole construction is *axiom-free*.[^4] This is the real exponential that the system did not have: the earlier $\exp$ could take only a rational argument. *The image of P4*: each $\exp(P n)$ is already a number-process, and $\exp_{ℝ}(P)$ takes the diagonal limit over these processes—that is, a role-limit of a *sequence* of role-limits (a process of processes), reduced by completeness to a single Cauchy process.

## The Homomorphism and Injectivity

The real exponential inherits the structure of the rational one—and adds injectivity to it.

The *addition theorem* holds on processes as well: $\exp_{ℝ}(P+R) \sim \exp_{ℝ}(P)\cdot \exp_{ℝ}(R)$. The proof goes directly on the diagonal—this is the *diagonal Mertens*: at stage $n$ the difference $\Sigma\exp(P_n)\cdot \Sigma\exp(R_n) - \Sigma\exp(P_n{+}R_n)$ *is* a Mertens block, bounded by uniform dominating functions. Together with unit and invertibility, this gives the full group homomorphism already on the reals.[^5]

*Injectivity*: $\exp_{ℝ}(A) \sim \exp_{ℝ}(B) \Rightarrow A \sim B$. Here there is a constructive subtlety: the partial sums of the exponential of a *negative* argument are not monotone, and the naive estimate does not go through. The device does *without a case analysis on the size of the argument*: everything reduces to the kernel $\exp_{ℝ}(D)\sim 1 \Rightarrow D\sim 0$, and the kernel is settled without a quadratic tail—from $\exp_{ℝ}(D)\sim 1$ one also derives $\exp_{ℝ}(-D)\sim 1$ (via invertibility), then a sign splitting of $D$ with the *monotone lower bound* $1+t \le \sum\exp\text{-term} t$ (for $t\ge 0$, starting from two terms), applied to $D$ and to $-D$.[^6]

Injectivity is the last lever toward Chapter 16.5: it is precisely what will allow us to conclude the equality of the arguments from the equality of the exponentials, closing the functional equation of the logarithm.

## E/R/R Analysis, the Tier, and What the Chapter Prepares

| component of the chapter | role in the system | E/R/R layer |
|---|---|---|
| terms of the $\exp$-series and their partial sums | bearers, finite at stage $n$ | Element (P4) |
| $\exp_{ℝ}$—the exponential of a process | role-function (the real $\exp$) | Role |
| addition theorem, group homomorphism | role-homomorphism $({+})\to({\cdot})$ | Role |
| Mertens, diagonal Mertens, injectivity | process estimates | Rule (0 ax.) |

**Elements.** At every stage $n$ there are finite rational partial sums of the exponential series and finite convolutions. The Element side is intact.

**Roles.** $\exp_{ℝ}$ plays the role of the *real exponential*; the addition theorem, the role of a *homomorphism* from the additive group $(ℚ,+)$ into the multiplicative group of positive Cauchy processes; Mertens, the role of the *engine* that carries the coefficientwise convolution over into a limit equality.

**Rules.** The convolution recurrence, the diagonal Mertens, and injectivity via the lower bound are the rules by which process estimates are assembled into theorems.

**P4 diagnostics and the tier.** $\exp_{ℝ}(P)$ is a role-limit of a sequence of processes, reduced by completeness to a single Cauchy process: the real = a process, the exponential of the real = a role-limit of processes. And here is the honest mark of the tier: unlike the formal calculus of Chapters 16.1–16.3, this layer works with limits. Its price is the same—0 axioms: the Lipschitz bound for powers, the uniform tail, and Mertens’ difference identity give the thresholds explicitly, and with them the real exponential is built, together with the addition theorem and injectivity.[^7]

**What is new.** Mertens’ theorem, the addition theorem of the exponential, and its injectivity are classical analysis. What is new is their *constructive-over-$ℚ$* reading as equalities of processes (without recourse to the Rocq library type of real numbers), two devices of our own (the diagonal Mertens and injectivity without a case analysis on the size of the argument), and the filling of a real gap in the system: there was previously neither a real process exponential nor a Mertens engine. The level is *new framing and methods*.

**What the chapter prepares.** We have the real exponential $\exp_{ℝ}$ with the addition theorem and injectivity—and the formal heart $e^{-\ln(1-x)}=1/(1-x)$ from Chapter 16.3. Chapter 16.5 connects them: the *evaluation* bridge transfers the coefficientwise identity into a number-process, *Tannery’s* theorem glues the diagonal of $\exp_{ℝ}$ to this evaluation, and the result is the key $\exp_{ℝ}(\text{ln-process})
\sim 1/(1-x)$—from which injectivity and the homomorphism close the functional equation of the logarithm.

---

[^1]: The basic convergence of the geometric series and the comparison test are in `src/SeriesConvergence.v` (22 `Qed`: `geometric_series_cauchy`, `comparison_test`, `absolute_convergence`; **0 axioms**). The Cauchy product is `src/CauchyProduct.v` (23 `Qed`, 0 `Admitted`): `mertens_cauchy_abs`—the product of two series whose sums of moduli are Cauchy processes (**0 axioms**; the variant `mertens_cauchy_product` asks only for the boundedness of the sums of moduli and therefore stands on `classic`). The general form of Mertens’ theorem—the sums of moduli of the first series form a Cauchy process, and for the second series the partial sums themselves form a Cauchy process—is proved without axioms in `src/analysis/RealLogarithmAndExpSurjectivity.v` (44 `Qed`: `mertens_asymmetric_conv_cauchy`, `mertens_asymmetric_0ax`).
[^2]: The convergence of the exponential series at every rational point is in `src/PowerSeries.v` (20 `Qed`, 0 `Admitted`, **0 axioms**: `exp_series_cauchy`, `exp_limit`; the parallel process line of Taylor and the Euler limit $(1+t/n)^n$, with their equivalence, are in `src/process/ProcessTaylor.v`, 13 `Qed`, `src/process/ProcessExpProcess.v`, 12 `Qed`, and `src/process/ProcessEulerCayleyUnification.v`, 62 `Qed`, **0 axioms**: `expt_eq_taylor_process`). The addition theorem is `src/ExpFunctionalEquation.v` (18 `Qed`, 0 `Admitted`, **0 axioms**): `exp_add` via `exp_conv_rec` (the recurrence $(n+1)c_{n+1} = (u+v)c_n$).
[^3]: Ibid., `src/ExpFunctionalEquation.v` (18 `Qed`): `exp_limit_zero` ($\exp 0 \sim 1$), `exp_neg` ($\exp(u)\cdot \exp(-u)\sim 1$). **0 axioms**.
[^4]: The diagonal completeness of the space of Cauchy processes is in `src/Completeness.v` (24 `Qed`, 0 `Admitted`, **0 axioms**: `meta_cauchy`, `diagonal_limit`, `diagonal_converges`). The real exponential is `src/ProcessExp.v` (21 `Qed`, 0 `Admitted`, **0 axioms**): `Qpow_diff_bound` (the Lipschitz bound for powers), `exp_partial_lipschitz`, `exp_partial_tail_bound`; the assembly `exp_meta_cauchy` and `exp_R` itself. Machine-checked.
[^5]: `src/ProcessExp.v`: `exp_R_add` (the diagonal Mertens), `exp_R_zero`, `exp_R_neg`, `exp_R_wd` (well-definedness on classes). 0 axioms.
[^6]: Ibid.: `exp_R_inj` via `exp_R_inj_kernel` ($\exp_{ℝ}(D)\sim 1\Rightarrow D\sim 0$) and the monotone bound `exp_lower_bound`. 0 axioms.
[^7]: Machine-checked: `Print Assumptions` for `mertens_cauchy_abs`, `exp_add`, `exp_R`, `exp_R_add`, `exp_R_zero`, `exp_R_neg`, `exp_R_inj` gives “Closed under the global context.”
[^8]: `q_inc_bounded_cauchy` in `src/MonotoneConvergence.v`; on it also stand `partial_sum_nonneg_bound` (`src/SeriesConvergence.v`) and `mertens_cauchy_product`. There is a single axiom: `Classical_Prop.classic` (L3).
[^9]: `src/analysis/ExponentialPositive.v` (8 `Qed`, 0 `Admitted`, **0 axioms**): `exp_R_positive`—a value is the square of the value at half the argument, and inversion keeps it away from zero; `exp_R_onto_positive_rationals`—for every rational $q>0$ there is a process $P$ with $\exp_{ℝ}(P)\sim q$. The logarithm of a positive process `ln_R_pos` is built from a positivity witness—a rational lower bound holding from some step on—and does not depend on the choice of the witness (`ln_R_pos_wd`). Every positive process is a value of $\exp_{ℝ}$, and such an argument is unique up to the equality of processes (`exp_R_ln_R_pos`, `exp_R_onto_positive_processes`, `exp_R_bijection_onto_pos`, `ln_R_pos_exp_R`); the logarithm turns a product into a sum, $\ln(P\cdot R)\sim\ln P+\ln R$ (`ln_R_pos_mul`); strict order is preserved in both directions (`exp_R_strict_mono_iff`, `ln_R_pos_strict_mono_iff`). All of this is without axioms, in `src/analysis/RealLogarithmAndExpSurjectivity.v` (44 `Qed`; the support is `ln_Q`, `ln_Q_lipschitz_compact`).

---

Part: [[16 Function as Process|Part XVI. Function as Process]] · Volume: [[math/index|“Mathematics”]]

Concepts: [[Formalization]]

Navigation: ← [[math/Volume/16 Function as Process/03 Composition Chain Rule and the Formal Heart E L|Chapter 3. Composition, the Chain Rule, and the Formal Heart E∘L]] · [[math/Volume/16 Function as Process/05 Analytic Bridge Eval and Tannery Theorem Closing the Logarithm Equation|Chapter 5. The Analytic Bridge eval and Tannery’s Theorem: Closing the Logarithm Equation]] →
