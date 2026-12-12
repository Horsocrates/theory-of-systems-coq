(** * ProcessBurgersGodunov.v — Nonlinear Shock-Capturing Process Theory for the
      Burgers Equation: Godunov Scheme, Crandall–Majda L1 Contraction, Harten TVD,
      and Kruzhkov Entropy Selection over ℚ (Part IX, Chapter 4 — Flagship P1.1)

    Elements: rational grid profiles u^n = godunov_iter lam N u n on periodic ring 0..N-1;
              mesh ratio lam = dt/dx; exact Godunov numerical flux F(u_L, u_R);
              Kruzhkov entropy levels k in [-M, M] and numerical entropy fluxes Q_k(u_L, u_R)
    Roles:    F_God(u_L, u_R) = max((u_L^+)^2/2, (u_R^-)^2/2) = exact Riemann-solver flux;
              s = (u_L + u_R)/2 = Rankine–Hugoniot shock propagation speed;
              TV_N(u) = total variation (oscillation gauge);
              |u - k| = Kruzhkov entropy family selecting physical compressive shocks
                        and rejecting unphysical expansion shocks
    Rules:    (1) Exact Riemann Consistency & Generalization of ProcessBurgersStep:
                  F_God(u, u) = u^2/2, exact min/max variational Riemann characterization,
                  and exact agreement with burgers_step on nonnegative profiles;
              (2) Conservation & Sharp CFL Monotonicity (0 <= lam, lam * M <= 1):
                  exact mass conservation at all steps n and all lam; 3-point monotonicity,
                  invariant box [-M, M] (so CFL never degrades over time!), and comparison;
              (3) Crandall–Majda L1 Contraction & Harten TVD on the Whole Process:
                  sum |u^n - v^n| <= sum |u^0 - v^0| and TV_N(u^n) <= TV_N(u^0) for ALL n;
              (4) Discrete Cell & Global Kruzhkov Entropy Inequalities:
                  |u^{n+1}_j - k| - |u^n_j - k| + lam (Q_k(u_j,u_{j+1}) - Q_k(u_{j-1},u_j)) <= 0
                  for EVERY cell j < N and EVERY k in [-M, M];
              (5) Physical Compressive Shock vs Unphysical Expansion Shock Dichotomy:
                  on square_wave4 = (+1, +1, -1, -1), both jumps have zero Rankine–Hugoniot
                  speed s = 0, yet one Godunov step keeps the compressive shock (+1 -> -1)
                  razor-sharp while dissolving the entropy-violating expansion jump (-1 -> +1)
                  into a rarefaction fan (-3/4, +3/4) with strict Kruzhkov entropy drop 7/2 < 4!

    ============ E/R/R разбор ============
      Rules (L5): консервативный поток Годунова max((u_L^+)^2/2, (u_R^-)^2/2);
                  сохранение массы при всех lam и n; при lam*M <= 1 — монотонность,
                  неубывание CFL-режима, L1-сжатие Крэндалла–Майды, закон TVD Хартена
                  и клеточное энтропийное неравенство Кружкова для всех k in [-M, M].
      Roles (L4): ударная волна — не готовый разрывный объект на R, а устойчивый неразмываемый
                  переходный фронт процесса, отбираемый энтропийным правилом Кружкова;
                  волна разрежения — расплывающийся фронт при u_L < u_R.
      Elements  : рациональные сеточные профили u^n_j in Q на каждом конечном шаге n (L1 + P4).
    ДИАГНОСТИКА P4: классическая ZFC-теория Кружкова строит единственное энтропийное решение
    в пополненном пространстве L^1(R x R_+) как предел исчезающей вязкости/сеток с компактностью
    Хелли–Колмогорова. В ToS все определяющие законы нелинейных ударных волн (сохранение массы,
    принцип максимума, L1-сжатие, TVD и клеточный отбор Кружкова против нефизических скачков
    разрежения) выполняются ТОЧНО уже на конечных рациональных сетках (0 аксиом); континуальный
    предел при dx, dt -> 0 остаётся честным role-limit.

    STATUS: 48 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs ZArith Lia Lqa.
From ToS Require Import navier_stokes.GridFunction.
From ToS Require Import process.ProcessPDEGreen.
From ToS Require Import process.ProcessTransport.
From ToS Require Import process.ProcessTransportProcess.
From ToS Require Import process.ProcessBurgersStep.

Open Scope Q_scope.

(* ===================================================================== *)
(*  Part I: Rational Lattice Operations (qmax, qmin, qpos, qneg)          *)
(* ===================================================================== *)

Definition qmax (a b : Q) : Q := if Qlt_le_dec a b then b else a.
Definition qmin (a b : Q) : Q := if Qlt_le_dec a b then a else b.
Definition qpos (a : Q) : Q := qmax a 0.
Definition qneg (a : Q) : Q := qmin a 0.

Ltac qminmax_lra :=
  unfold qpos, qneg, qmax, qmin in *;
  repeat match goal with
  | |- context [Qlt_le_dec ?a ?b] => destruct (Qlt_le_dec a b)
  | H : context [Qlt_le_dec ?a ?b] |- _ => destruct (Qlt_le_dec a b)
  end;
  lra.

Lemma qmax_wd : forall a1 a2 b1 b2 : Q,
  a1 == a2 -> b1 == b2 -> qmax a1 b1 == qmax a2 b2.
Proof. intros; qminmax_lra. Qed.

Lemma qmin_wd : forall a1 a2 b1 b2 : Q,
  a1 == a2 -> b1 == b2 -> qmin a1 b1 == qmin a2 b2.
Proof. intros; qminmax_lra. Qed.

Lemma qmax_comm : forall a b : Q, qmax a b == qmax b a.
Proof. intros; qminmax_lra. Qed.

Lemma qmin_comm : forall a b : Q, qmin a b == qmin b a.
Proof. intros; qminmax_lra. Qed.

Lemma qmax_idem : forall a : Q, qmax a a == a.
Proof. intros; qminmax_lra. Qed.

Lemma qmin_idem : forall a : Q, qmin a a == a.
Proof. intros; qminmax_lra. Qed.

Lemma qmax_mono : forall a1 a2 b1 b2 : Q,
  a1 <= a2 -> b1 <= b2 -> qmax a1 b1 <= qmax a2 b2.
Proof. intros; qminmax_lra. Qed.

Lemma qmin_mono : forall a1 a2 b1 b2 : Q,
  a1 <= a2 -> b1 <= b2 -> qmin a1 b1 <= qmin a2 b2.
Proof. intros; qminmax_lra. Qed.

Lemma qmax_lub : forall a b c : Q, a <= c -> b <= c -> qmax a b <= c.
Proof. intros; qminmax_lra. Qed.

Lemma qmin_glb : forall a b c : Q, c <= a -> c <= b -> c <= qmin a b.
Proof. intros; qminmax_lra. Qed.

Lemma qmax_diff_le_l : forall x y z : Q,
  y <= x -> qmax x z - qmax y z <= x - y.
Proof. intros; qminmax_lra. Qed.

Lemma qmax_diff_le_r : forall z x y : Q,
  y <= x -> qmax z x - qmax z y <= x - y.
Proof. intros; qminmax_lra. Qed.

Lemma qabs_as_max_min : forall x y : Q,
  Qabs (x - y) == qmax x y - qmin x y.
Proof.
  intros x y.
  destruct (Qlt_le_dec (x - y) 0);
    [ rewrite Qabs_neg by lra | rewrite Qabs_pos by lra ]; qminmax_lra.
Qed.

(* ===================================================================== *)
(*  Part II: Periodic Successor/Predecessor Duality on {0..N-1}           *)
(* ===================================================================== *)

Definition psucc (N j : nat) : nat :=
  match N with
  | O => O
  | S m => if Nat.eqb j m then O else S j
  end.

Lemma psucc_lt : forall N j : nat,
  (j < N)%nat -> (psucc N j < N)%nat.
Proof.
  intros [| m] j Hj; [ lia | ].
  cbn [psucc]. destruct (Nat.eqb_spec j m); lia.
Qed.

Lemma ppred_psucc_id : forall N j : nat,
  (j < N)%nat -> ppred N (psucc N j) = j.
Proof.
  intros [| m] j Hj; [ lia | ].
  cbn [psucc]. destruct (Nat.eqb_spec j m) as [-> | Hne]; cbn [ppred Nat.pred]; lia.
Qed.

Lemma psucc_ppred_id : forall N j : nat,
  (j < N)%nat -> psucc N (ppred N j) = j.
Proof.
  intros [| m] [| k] Hj; try lia.
  - cbn [ppred Nat.pred psucc]. rewrite Nat.eqb_refl. reflexivity.
  - cbn [ppred psucc]. destruct (Nat.eqb_spec k m); lia.
Qed.

Lemma sum_psucc_shift_periodic : forall (g : nat -> Q) (N : nat),
  (0 < N)%nat -> sum_Q_ns (fun j => g (psucc N j)) N == sum_Q_ns g N.
Proof.
  intros g N HN.
  symmetry.
  transitivity (sum_Q_ns (fun j => g (psucc N (ppred N j))) N).
  - apply sum_ns_ext. intros j Hj. rewrite (psucc_ppred_id N j Hj). reflexivity.
  - exact (sum_pred_shift_periodic (fun k => g (psucc N k)) N HN).
Qed.

(* ===================================================================== *)
(*  Part III: Exact Godunov Riemann Flux for Burgers f(u) = u^2 / 2       *)
(* ===================================================================== *)

Definition burgers_flux (u : Q) : Q := (1#2) * u * u.

(** Exact Godunov numerical flux across interface (uL | uR):
    F_God(uL, uR) = max( (uL^+)^2 / 2, (uR^-)^2 / 2 ). *)
Definition godunov_flux (uL uR : Q) : Q :=
  qmax ((1#2) * qpos uL * qpos uL) ((1#2) * qneg uR * qneg uR).

Lemma godunov_flux_wd : forall a1 a2 b1 b2 : Q,
  a1 == a2 -> b1 == b2 -> godunov_flux a1 b1 == godunov_flux a2 b2.
Proof.
  intros a1 a2 b1 b2 Ha Hb. unfold godunov_flux.
  apply qmax_wd.
  - assert (qpos a1 == qpos a2) as Hp by qminmax_lra. rewrite Hp. reflexivity.
  - assert (qneg b1 == qneg b2) as Hn by qminmax_lra. rewrite Hn. reflexivity.
Qed.

(** Consistency: F_God(u, u) == u^2 / 2 for ALL u in Q (positive or negative!). *)
Theorem godunov_flux_consistent : forall u : Q,
  godunov_flux u u == burgers_flux u.
Proof.
  intro u. unfold godunov_flux, burgers_flux, qpos, qneg, qmax, qmin.
  repeat match goal with |- context [Qlt_le_dec ?a ?b] => destruct (Qlt_le_dec a b) end;
    nra.
Qed.

(** Exact variational characterization of Godunov's Riemann solver:
    - Rarefaction (uL <= uR): F_God(uL, uR) = min_{w in [uL, uR]} (w^2 / 2)
    - Shock       (uR <= uL): F_God(uL, uR) = max_{w in [uR, uL]} (w^2 / 2). *)
Theorem godunov_flux_rarefaction_min : forall uL uR : Q,
  uL <= uR ->
  (forall w : Q, uL <= w -> w <= uR -> godunov_flux uL uR <= burgers_flux w) /\
  (exists w0 : Q, uL <= w0 /\ w0 <= uR /\ godunov_flux uL uR == burgers_flux w0).
Proof.
  intros uL uR Hle.
  unfold godunov_flux, burgers_flux, qpos, qneg, qmax, qmin.
  destruct (Qlt_le_dec uL 0) as [HuL_neg | HuL_nonneg];
  destruct (Qlt_le_dec uR 0) as [HuR_neg | HuR_nonneg]; try lra.
  - (* uL <= uR < 0: minimum of w^2/2 on [uL, uR] is at w0 = uR *)
    split.
    + intros w Hw1 Hw2.
      repeat match goal with |- context [Qlt_le_dec ?a ?b] => destruct (Qlt_le_dec a b) end; nra.
    + exists uR. split; [ exact Hle | split; [ lra | ] ].
      repeat match goal with |- context [Qlt_le_dec ?a ?b] => destruct (Qlt_le_dec a b) end; nra.
  - (* uL < 0 <= uR: sonic transonic rarefaction, minimum is 0 at w0 = 0! *)
    split.
    + intros w Hw1 Hw2.
      repeat match goal with |- context [Qlt_le_dec ?a ?b] => destruct (Qlt_le_dec a b) end; nra.
    + exists 0. split; [ lra | split; [ lra | ] ].
      repeat match goal with |- context [Qlt_le_dec ?a ?b] => destruct (Qlt_le_dec a b) end; nra.
  - (* 0 <= uL <= uR: minimum is at w0 = uL *)
    split.
    + intros w Hw1 Hw2.
      repeat match goal with |- context [Qlt_le_dec ?a ?b] => destruct (Qlt_le_dec a b) end; nra.
    + exists uL. split; [ lra | split; [ exact Hle | ] ].
      repeat match goal with |- context [Qlt_le_dec ?a ?b] => destruct (Qlt_le_dec a b) end; nra.
Qed.

Theorem godunov_flux_shock_max : forall uL uR : Q,
  uR <= uL ->
  (forall w : Q, uR <= w -> w <= uL -> burgers_flux w <= godunov_flux uL uR) /\
  (exists w0 : Q, uR <= w0 /\ w0 <= uL /\ godunov_flux uL uR == burgers_flux w0).
Proof.
  intros uL uR Hge.
  unfold godunov_flux, burgers_flux, qpos, qneg, qmax, qmin.
  destruct (Qlt_le_dec uL 0) as [HuL_neg | HuL_nonneg];
  destruct (Qlt_le_dec uR 0) as [HuR_neg | HuR_nonneg]; try lra.
  - (* uR <= uL < 0: maximum of w^2/2 on [uR, uL] is at w0 = uR *)
    split.
    + intros w Hw1 Hw2.
      repeat match goal with |- context [Qlt_le_dec ?a ?b] => destruct (Qlt_le_dec a b) end; nra.
    + exists uR. split; [ lra | split; [ exact Hge | ] ].
      repeat match goal with |- context [Qlt_le_dec ?a ?b] => destruct (Qlt_le_dec a b) end; nra.
  - (* uR < 0 <= uL: transonic shock, max is achieved at uL or uR *)
    split.
    + intros w Hw1 Hw2.
      destruct (Qlt_le_dec w 0);
      repeat match goal with |- context [Qlt_le_dec ?a ?b] => destruct (Qlt_le_dec a b) end; nra.
    + destruct (Qlt_le_dec ((1#2) * uL * uL) ((1#2) * uR * uR)).
      * exists uR. split; [ lra | split; [ exact Hge | ] ].
        repeat match goal with |- context [Qlt_le_dec ?a ?b] => destruct (Qlt_le_dec a b) end; nra.
      * exists uL. split; [ exact Hge | split; [ lra | ] ].
        repeat match goal with |- context [Qlt_le_dec ?a ?b] => destruct (Qlt_le_dec a b) end; nra.
  - (* 0 <= uR <= uL: maximum is at w0 = uL *)
    split.
    + intros w Hw1 Hw2.
      repeat match goal with |- context [Qlt_le_dec ?a ?b] => destruct (Qlt_le_dec a b) end; nra.
    + exists uL. split; [ exact Hge | split; [ lra | ] ].
      repeat match goal with |- context [Qlt_le_dec ?a ?b] => destruct (Qlt_le_dec a b) end; nra.
Qed.

Lemma godunov_flux_mono_l : forall uL1 uL2 uR : Q,
  uL1 <= uL2 -> godunov_flux uL1 uR <= godunov_flux uL2 uR.
Proof.
  intros uL1 uL2 uR Hle. unfold godunov_flux.
  apply qmax_mono; [ | lra ].
  unfold qpos, qmax.
  repeat match goal with |- context [Qlt_le_dec ?a ?b] => destruct (Qlt_le_dec a b) end; nra.
Qed.

Lemma godunov_flux_antimono_r : forall uL uR1 uR2 : Q,
  uR1 <= uR2 -> godunov_flux uL uR2 <= godunov_flux uL uR1.
Proof.
  intros uL uR1 uR2 Hle. unfold godunov_flux.
  apply qmax_mono; [ lra | ].
  unfold qneg, qmin.
  repeat match goal with |- context [Qlt_le_dec ?a ?b] => destruct (Qlt_le_dec a b) end; nra.
Qed.

Lemma godunov_flux_jump_bound : forall M a b b' c : Q,
  0 <= M -> - M <= b -> b <= b' -> b' <= M ->
  (godunov_flux b' c - godunov_flux b c) + (godunov_flux a b - godunov_flux a b')
  <= M * (b' - b).
Proof.
  intros M a b b' c HM Hb1 Hbb' Hb2.
  unfold godunov_flux.
  assert (Hpos_le : (1#2) * qpos b * qpos b <= (1#2) * qpos b' * qpos b').
  { unfold qpos, qmax.
    repeat match goal with |- context [Qlt_le_dec ?x ?y] => destruct (Qlt_le_dec x y) end; nra. }
  assert (Hneg_le : (1#2) * qneg b' * qneg b' <= (1#2) * qneg b * qneg b).
  { unfold qneg, qmin.
    repeat match goal with |- context [Qlt_le_dec ?x ?y] => destruct (Qlt_le_dec x y) end; nra. }
  pose proof (qmax_diff_le_l
    ((1#2) * qpos b' * qpos b') ((1#2) * qpos b * qpos b) ((1#2) * qneg c * qneg c) Hpos_le) as H1.
  pose proof (qmax_diff_le_r
    ((1#2) * qpos a * qpos a) ((1#2) * qneg b * qneg b) ((1#2) * qneg b' * qneg b') Hneg_le) as H2.
  assert (Hquad :
    ((1#2) * qpos b' * qpos b' - (1#2) * qpos b * qpos b) +
    ((1#2) * qneg b * qneg b - (1#2) * qneg b' * qneg b') <= M * (b' - b)).
  { unfold qpos, qneg, qmax, qmin.
    destruct (Qlt_le_dec b 0); destruct (Qlt_le_dec b' 0); nra. }
  lra.
Qed.

(* ===================================================================== *)
(*  Part IV: Godunov Process, Exact Conservation, and CFL Monotonicity    *)
(* ===================================================================== *)

Definition godunov_cell (lam a b c : Q) : Q :=
  b - lam * (godunov_flux b c - godunov_flux a b).

Definition godunov_step (lam : Q) (N : nat) (u : grid_fn) : grid_fn :=
  fun j => godunov_cell lam (u (ppred N j)) (u j) (u (psucc N j)).

Fixpoint godunov_iter (lam : Q) (N : nat) (u : grid_fn) (n : nat) : grid_fn :=
  match n with
  | O => u
  | S m => godunov_step lam N (godunov_iter lam N u m)
  end.

Lemma godunov_cell_const : forall lam k : Q,
  godunov_cell lam k k k == k.
Proof.
  intros lam k. unfold godunov_cell. ring.
Qed.

(** ★ Seamless generalization of Chapter 9.4: on any nonnegative profile,
    godunov_step coincides identically with ProcessBurgersStep.burgers_step! *)
Theorem godunov_eq_burgers_step_nonneg : forall lam N (u : grid_fn),
  (forall k, (k < N)%nat -> 0 <= u k) ->
  forall j, (j < N)%nat ->
    godunov_step lam N u j == burgers_step lam N u j.
Proof.
  intros lam N u Hpos j Hj.
  pose proof (Hpos j Hj) as Huj.
  pose proof (Hpos (ppred N j) (ppred_lt N j Hj)) as Hup.
  pose proof (Hpos (psucc N j) (psucc_lt N j Hj)) as Hus.
  unfold godunov_step, godunov_cell, godunov_flux, burgers_step, qpos, qneg, qmax, qmin.
  repeat match goal with |- context [Qlt_le_dec ?x ?y] => destruct (Qlt_le_dec x y) end;
    nra.
Qed.

(** ★ Mass Conservation on the Whole Process (for ALL lam and ALL steps n): *)
Theorem godunov_step_mass : forall lam N (u : grid_fn),
  (0 < N)%nat ->
  sum_Q_ns (godunov_step lam N u) N == sum_Q_ns u N.
Proof.
  intros lam N u HN.
  set (F_out := fun j => godunov_flux (u j) (u (psucc N j))).
  rewrite (sum_ns_ext (godunov_step lam N u)
    (fun j => (u j + (- lam) * F_out j) + lam * F_out (ppred N j)) N).
  2: { intros j Hj. unfold godunov_step, godunov_cell, F_out.
       rewrite (psucc_ppred_id N j Hj). ring. }
  rewrite (sum_ns_add (fun j => u j + (- lam) * F_out j)
                      (fun j => lam * F_out (ppred N j)) N).
  rewrite (sum_ns_add u (fun j => (- lam) * F_out j) N).
  rewrite (sum_ns_scale (- lam) F_out N).
  rewrite (sum_ns_scale lam (fun j => F_out (ppred N j)) N).
  rewrite (sum_pred_shift_periodic F_out N HN).
  ring.
Qed.

Theorem godunov_iter_mass : forall lam N (u : grid_fn) (n : nat),
  (0 < N)%nat ->
  sum_Q_ns (godunov_iter lam N u n) N == sum_Q_ns u N.
Proof.
  intros lam N u n HN.
  induction n as [| m IH]; cbn [godunov_iter].
  - reflexivity.
  - rewrite (godunov_step_mass lam N (godunov_iter lam N u m) HN). exact IH.
Qed.

(** ★ Sharp 3-Point Monotonicity of Godunov under CFL: 0 <= lam /\ lam * M <= 1! *)
Theorem godunov_cell_monotone : forall lam M a1 a2 b1 b2 c1 c2 : Q,
  0 <= lam -> 0 <= M -> lam * M <= 1 ->
  - M <= b1 -> b2 <= M ->
  a1 <= a2 -> b1 <= b2 -> c1 <= c2 ->
  godunov_cell lam a1 b1 c1 <= godunov_cell lam a2 b2 c2.
Proof.
  intros lam M a1 a2 b1 b2 c1 c2 Hlam HM Hcfl Hb1 Hb2 Ha Hb Hc.
  assert (Hstep_a : godunov_cell lam a1 b1 c1 <= godunov_cell lam a2 b1 c1).
  { unfold godunov_cell.
    pose proof (godunov_flux_mono_l a1 a2 b1 Ha). nra. }
  assert (Hstep_b : godunov_cell lam a2 b1 c1 <= godunov_cell lam a2 b2 c1).
  { unfold godunov_cell.
    pose proof (godunov_flux_jump_bound M a2 b1 b2 c1 HM Hb1 Hb Hb2) as Hjb.
    nra. }
  assert (Hstep_c : godunov_cell lam a2 b2 c1 <= godunov_cell lam a2 b2 c2).
  { unfold godunov_cell.
    pose proof (godunov_flux_antimono_r b2 c1 c2 Hc). nra. }
  lra.
Qed.

Definition le_on_grid (N : nat) (u v : grid_fn) : Prop :=
  forall j, (j < N)%nat -> u j <= v j.

Theorem godunov_step_comparison : forall lam M N (u v : grid_fn),
  0 <= lam -> 0 <= M -> lam * M <= 1 ->
  in_box_grid N u (- M) M ->
  in_box_grid N v (- M) M ->
  le_on_grid N u v ->
  le_on_grid N (godunov_step lam N u) (godunov_step lam N v).
Proof.
  intros lam M N u v Hlam HM Hcfl Hu Hv Huv j Hj.
  unfold godunov_step.
  destruct (Hu j Hj) as [Hu_lo _].
  destruct (Hv j Hj) as [_ Hv_hi].
  apply (godunov_cell_monotone lam M _ _ _ _ _ _ Hlam HM Hcfl Hu_lo Hv_hi).
  - exact (Huv (ppred N j) (ppred_lt N j Hj)).
  - exact (Huv j Hj).
  - exact (Huv (psucc N j) (psucc_lt N j Hj)).
Qed.

(** ★ Invariant Box Principle on [lo, hi] subseteq [-M, M]:
    guarantees max |u^n| <= M forever so the CFL condition NEVER breaks down! *)
Theorem godunov_step_box_grid : forall lam M N (u : grid_fn) lo hi,
  0 <= lam -> 0 <= M -> lam * M <= 1 ->
  - M <= lo -> hi <= M ->
  in_box_grid N u lo hi ->
  in_box_grid N (godunov_step lam N u) lo hi.
Proof.
  intros lam M N u lo hi Hlam HM Hcfl Hlo Hhi Hbox j Hj.
  destruct (Hbox j Hj) as [Hj_lo Hj_hi].
  destruct (Hbox (ppred N j) (ppred_lt N j Hj)) as [Hp_lo Hp_hi].
  destruct (Hbox (psucc N j) (psucc_lt N j Hj)) as [Hs_lo Hs_hi].
  unfold godunov_step.
  split.
  - rewrite <- (godunov_cell_const lam lo).
    apply (godunov_cell_monotone lam M lo (u (ppred N j)) lo (u j) lo (u (psucc N j))
             Hlam HM Hcfl Hlo ltac:(lra)); lra.
  - rewrite <- (godunov_cell_const lam hi).
    apply (godunov_cell_monotone lam M (u (ppred N j)) hi (u j) hi (u (psucc N j)) hi
             Hlam HM Hcfl ltac:(lra) Hhi); lra.
Qed.

Theorem godunov_iter_box_grid : forall lam M N lo hi,
  0 <= lam -> 0 <= M -> lam * M <= 1 ->
  - M <= lo -> hi <= M ->
  forall (n : nat) (u : grid_fn),
    in_box_grid N u lo hi ->
    in_box_grid N (godunov_iter lam N u n) lo hi.
Proof.
  intros lam M N lo hi Hlam HM Hcfl Hlo Hhi n.
  induction n as [| m IH]; intros u Hbox; cbn [godunov_iter].
  - exact Hbox.
  - apply (godunov_step_box_grid lam M N _ lo hi Hlam HM Hcfl Hlo Hhi).
    exact (IH u Hbox).
Qed.

Theorem godunov_iter_comparison : forall lam M N,
  0 <= lam -> 0 <= M -> lam * M <= 1 ->
  forall (n : nat) (u v : grid_fn),
    in_box_grid N u (- M) M ->
    in_box_grid N v (- M) M ->
    le_on_grid N u v ->
    le_on_grid N (godunov_iter lam N u n) (godunov_iter lam N v n).
Proof.
  intros lam M N Hlam HM Hcfl n.
  induction n as [| m IH]; intros u v Hu Hv Huv; cbn [godunov_iter].
  - exact Huv.
  - apply (godunov_step_comparison lam M N _ _ Hlam HM Hcfl).
    + exact (godunov_iter_box_grid lam M N (- M) M Hlam HM Hcfl ltac:(lra) ltac:(lra) m u Hu).
    + exact (godunov_iter_box_grid lam M N (- M) M Hlam HM Hcfl ltac:(lra) ltac:(lra) m v Hv).
    + exact (IH u v Hu Hv Huv).
Qed.

(* ===================================================================== *)
(*  Part V: Crandall–Majda L1 Contraction & Harten TVD on All Steps n     *)
(* ===================================================================== *)

Definition gf_max (u v : grid_fn) : grid_fn := fun j => qmax (u j) (v j).
Definition gf_min (u v : grid_fn) : grid_fn := fun j => qmin (u j) (v j).

Lemma gf_max_min_in_box : forall N M (u v : grid_fn),
  in_box_grid N u (- M) M ->
  in_box_grid N v (- M) M ->
  in_box_grid N (gf_max u v) (- M) M /\ in_box_grid N (gf_min u v) (- M) M.
Proof.
  intros N M u v Hu Hv. split; intros j Hj;
    destruct (Hu j Hj); destruct (Hv j Hj); unfold gf_max, gf_min; split; qminmax_lra.
Qed.

(** Cellwise Crandall–Majda lattice inequality:
    |(G u)_j - (G v)_j| <= G(u v v)_j - G(u ^ v)_j! *)
Lemma godunov_cellwise_l1_lattice : forall lam M N (u v : grid_fn),
  0 <= lam -> 0 <= M -> lam * M <= 1 ->
  in_box_grid N u (- M) M ->
  in_box_grid N v (- M) M ->
  forall j, (j < N)%nat ->
    Qabs (godunov_step lam N u j - godunov_step lam N v j)
    <= godunov_step lam N (gf_max u v) j - godunov_step lam N (gf_min u v) j.
Proof.
  intros lam M N u v Hlam HM Hcfl Hu Hv j Hj.
  destruct (gf_max_min_in_box N M u v Hu Hv) as [Hmax_box Hmin_box].
  assert (Hu_le_max : le_on_grid N u (gf_max u v))
    by (intros i _; unfold gf_max; qminmax_lra).
  assert (Hv_le_max : le_on_grid N v (gf_max u v))
    by (intros i _; unfold gf_max; qminmax_lra).
  assert (Hmin_le_u : le_on_grid N (gf_min u v) u)
    by (intros i _; unfold gf_min; qminmax_lra).
  assert (Hmin_le_v : le_on_grid N (gf_min u v) v)
    by (intros i _; unfold gf_min; qminmax_lra).
  pose proof (godunov_step_comparison lam M N u (gf_max u v) Hlam HM Hcfl Hu Hmax_box Hu_le_max j Hj) as H1.
  pose proof (godunov_step_comparison lam M N v (gf_max u v) Hlam HM Hcfl Hv Hmax_box Hv_le_max j Hj) as H2.
  pose proof (godunov_step_comparison lam M N (gf_min u v) u Hlam HM Hcfl Hmin_box Hu Hmin_le_u j Hj) as H3.
  pose proof (godunov_step_comparison lam M N (gf_min u v) v Hlam HM Hcfl Hmin_box Hv Hmin_le_v j Hj) as H4.
  rewrite qabs_as_max_min.
  pose proof (qmax_lub _ _ _ H1 H2).
  pose proof (qmin_glb _ _ _ H3 H4).
  lra.
Qed.

(** ★★ CRANDALL–MAJDA L1 CONTRACTION THEOREM (0 axioms, nonlinear semigroup): *)
Theorem godunov_step_l1_contraction : forall lam M N (u v : grid_fn),
  (0 < N)%nat ->
  0 <= lam -> 0 <= M -> lam * M <= 1 ->
  in_box_grid N u (- M) M ->
  in_box_grid N v (- M) M ->
  sum_Q_ns (fun j => Qabs (godunov_step lam N u j - godunov_step lam N v j)) N
  <= sum_Q_ns (fun j => Qabs (u j - v j)) N.
Proof.
  intros lam M N u v HN Hlam HM Hcfl Hu Hv.
  apply Qle_trans with
    (sum_Q_ns (fun j => godunov_step lam N (gf_max u v) j -
                        godunov_step lam N (gf_min u v) j) N).
  - apply sum_ns_le. intros j Hj.
    exact (godunov_cellwise_l1_lattice lam M N u v Hlam HM Hcfl Hu Hv j Hj).
  - rewrite (sum_ns_ext
      (fun j => godunov_step lam N (gf_max u v) j - godunov_step lam N (gf_min u v) j)
      (fun j => godunov_step lam N (gf_max u v) j + (- godunov_step lam N (gf_min u v) j)) N)
      by (intros; ring).
    rewrite sum_ns_add, sum_ns_neg.
    rewrite (godunov_step_mass lam N (gf_max u v) HN).
    rewrite (godunov_step_mass lam N (gf_min u v) HN).
    assert (Heq : sum_Q_ns (gf_max u v) N - sum_Q_ns (gf_min u v) N ==
                  sum_Q_ns (fun j => Qabs (u j - v j)) N).
    { symmetry.
      transitivity (sum_Q_ns (fun j => gf_max u v j + (- gf_min u v j)) N).
      - apply sum_ns_ext. intros j Hj. unfold gf_max, gf_min.
        rewrite qabs_as_max_min. ring.
      - rewrite sum_ns_add, sum_ns_neg. ring. }
    lra.
Qed.

Theorem godunov_iter_l1_contraction : forall lam M N,
  (0 < N)%nat ->
  0 <= lam -> 0 <= M -> lam * M <= 1 ->
  forall (n : nat) (u v : grid_fn),
    in_box_grid N u (- M) M ->
    in_box_grid N v (- M) M ->
    sum_Q_ns (fun j => Qabs (godunov_iter lam N u n j - godunov_iter lam N v n j)) N
    <= sum_Q_ns (fun j => Qabs (u j - v j)) N.
Proof.
  intros lam M N HN Hlam HM Hcfl n.
  induction n as [| m IH]; intros u v Hu Hv; cbn [godunov_iter].
  - lra.
  - eapply Qle_trans.
    + apply (godunov_step_l1_contraction lam M N _ _ HN Hlam HM Hcfl).
      * exact (godunov_iter_box_grid lam M N (- M) M Hlam HM Hcfl ltac:(lra) ltac:(lra) m u Hu).
      * exact (godunov_iter_box_grid lam M N (- M) M Hlam HM Hcfl ltac:(lra) ltac:(lra) m v Hv).
    + exact (IH u v Hu Hv).
Qed.

(** Total Variation TV_N(u) = sum_{j < N} |u_j - u_{ppred N j}|. *)
Definition shift_pred (N : nat) (u : grid_fn) : grid_fn :=
  fun j => u (ppred N j).

Definition total_variation (N : nat) (u : grid_fn) : Q :=
  sum_Q_ns (fun j => Qabs (u j - u (ppred N j))) N.

Lemma godunov_step_commutes_shift : forall lam N (u : grid_fn) j,
  (j < N)%nat ->
  godunov_step lam N (shift_pred N u) j == shift_pred N (godunov_step lam N u) j.
Proof.
  intros lam N u j Hj.
  unfold godunov_step, shift_pred, godunov_cell.
  rewrite (ppred_psucc_id N j Hj).
  rewrite (psucc_ppred_id N j Hj).
  reflexivity.
Qed.

Lemma shift_pred_in_box : forall N lo hi (u : grid_fn),
  in_box_grid N u lo hi -> in_box_grid N (shift_pred N u) lo hi.
Proof.
  intros N lo hi u Hbox j Hj. unfold shift_pred.
  exact (Hbox (ppred N j) (ppred_lt N j Hj)).
Qed.

(** ★★ HARTEN'S TOTAL VARIATION DIMINISHING (TVD) THEOREM ON THE WHOLE PROCESS: *)
Theorem godunov_step_tvd : forall lam M N (u : grid_fn),
  (0 < N)%nat ->
  0 <= lam -> 0 <= M -> lam * M <= 1 ->
  in_box_grid N u (- M) M ->
  total_variation N (godunov_step lam N u) <= total_variation N u.
Proof.
  intros lam M N u HN Hlam HM Hcfl Hu.
  unfold total_variation.
  assert (Heq :
    sum_Q_ns (fun j => Qabs (godunov_step lam N u j - godunov_step lam N u (ppred N j))) N ==
    sum_Q_ns (fun j => Qabs (godunov_step lam N u j - godunov_step lam N (shift_pred N u) j)) N).
  { apply sum_ns_ext. intros j Hj.
    apply Qabs_wd.
    rewrite (godunov_step_commutes_shift lam N u j Hj).
    unfold shift_pred. reflexivity. }
  rewrite Heq.
  exact (godunov_step_l1_contraction lam M N u (shift_pred N u)
           HN Hlam HM Hcfl Hu (shift_pred_in_box N (- M) M u Hu)).
Qed.

Theorem godunov_iter_tvd : forall lam M N,
  (0 < N)%nat ->
  0 <= lam -> 0 <= M -> lam * M <= 1 ->
  forall (n : nat) (u : grid_fn),
    in_box_grid N u (- M) M ->
    total_variation N (godunov_iter lam N u n) <= total_variation N u.
Proof.
  intros lam M N HN Hlam HM Hcfl n.
  induction n as [| m IH]; intros u Hu; cbn [godunov_iter].
  - lra.
  - eapply Qle_trans.
    + apply (godunov_step_tvd lam M N _ HN Hlam HM Hcfl).
      exact (godunov_iter_box_grid lam M N (- M) M Hlam HM Hcfl ltac:(lra) ltac:(lra) m u Hu).
    + exact (IH u Hu).
Qed.

(* ===================================================================== *)
(*  Part VI: Discrete Kruzhkov Entropy Inequality & Shock Selection       *)
(* ===================================================================== *)

(** Numerical Kruzhkov entropy flux for entropy |u - k|:
    Q_k(a, b) = F_God(max(a,k), max(b,k)) - F_God(min(a,k), min(b,k)). *)
Definition kruzhkov_num_flux (k a b : Q) : Q :=
  godunov_flux (qmax a k) (qmax b k) - godunov_flux (qmin a k) (qmin b k).

(** Consistency of Q_k(u, u) with Kruzhkov's exact continuum entropy flux
    sgn(u - k) * (u^2 - k^2)/2 = |u - k| * (u + k) / 2! *)
Theorem kruzhkov_flux_consistent : forall k u : Q,
  kruzhkov_num_flux k u u == (1#2) * Qabs (u - k) * (u + k).
Proof.
  intros k u. unfold kruzhkov_num_flux.
  rewrite !godunov_flux_consistent. unfold burgers_flux.
  destruct (Qlt_le_dec (u - k) 0);
    [ rewrite Qabs_neg by lra | rewrite Qabs_pos by lra ];
    unfold qmax, qmin;
    repeat match goal with |- context [Qlt_le_dec ?x ?y] => destruct (Qlt_le_dec x y) end;
    nra.
Qed.

(** ★★ DISCRETE CELL KRUZHKOV ENTROPY INEQUALITY (for EVERY cell j < N and EVERY k in [-M,M]):
    |(G_lam u)_j - k| - |u_j - k| + lam * (Q_k(u_j, u_{succ j}) - Q_k(u_{pred j}, u_j)) <= 0! *)
Theorem godunov_kruzhkov_cell_entropy : forall lam M N (u : grid_fn) (k : Q),
  0 <= lam -> 0 <= M -> lam * M <= 1 ->
  - M <= k -> k <= M ->
  in_box_grid N u (- M) M ->
  forall j, (j < N)%nat ->
    Qabs (godunov_step lam N u j - k) - Qabs (u j - k)
    + lam * (kruzhkov_num_flux k (u j) (u (psucc N j)) -
             kruzhkov_num_flux k (u (ppred N j)) (u j))
    <= 0.
Proof.
  intros lam M N u k Hlam HM Hcfl Hk1 Hk2 Hu j Hj.
  set (ck := gf_const k).
  assert (Hck_box : in_box_grid N ck (- M) M) by (intros i _; unfold ck, gf_const; lra).
  assert (Hstep_ck : godunov_step lam N ck j == k).
  { unfold godunov_step, ck, gf_const. apply godunov_cell_const. }
  pose proof (godunov_cellwise_l1_lattice lam M N u ck Hlam HM Hcfl Hu Hck_box j Hj) as Hcell.
  assert (Habs_eq :
    Qabs (godunov_step lam N u j - k) ==
    Qabs (godunov_step lam N u j - godunov_step lam N ck j))
    by (apply Qabs_wd; rewrite Hstep_ck; ring).
  assert (Hcell' :
    Qabs (godunov_step lam N u j - k)
    <= godunov_step lam N (gf_max u ck) j - godunov_step lam N (gf_min u ck) j)
    by lra.
  clear Hcell Habs_eq.
  unfold godunov_step, godunov_cell, gf_max, gf_min, ck, gf_const, kruzhkov_num_flux in Hcell' |- *.
  rewrite (qabs_as_max_min (u j) k).
  nra.
Qed.

(** Global Kruzhkov entropy dissipation over the entire process: *)
Theorem godunov_iter_kruzhkov_dissipation : forall lam M N (k : Q),
  (0 < N)%nat ->
  0 <= lam -> 0 <= M -> lam * M <= 1 ->
  - M <= k -> k <= M ->
  forall (n : nat) (u : grid_fn),
    in_box_grid N u (- M) M ->
    sum_Q_ns (fun j => Qabs (godunov_iter lam N u n j - k)) N
    <= sum_Q_ns (fun j => Qabs (u j - k)) N.
Proof.
  intros lam M N k HN Hlam HM Hcfl Hk1 Hk2 n u Hu.
  assert (Hck_box : in_box_grid N (gf_const k) (- M) M)
    by (intros i _; unfold gf_const; lra).
  assert (Hck_iter : forall m j, godunov_iter lam N (gf_const k) m j == k).
  { induction m as [| m' IHm]; intro j; cbn [godunov_iter].
    - reflexivity.
    - unfold godunov_step.
      transitivity (godunov_cell lam k k k).
      + unfold godunov_cell.
        rewrite (godunov_flux_wd _ k _ k (IHm j) (IHm (psucc N j))).
        rewrite (godunov_flux_wd _ k _ k (IHm (ppred N j)) (IHm j)).
        pose proof (IHm j). lra.
      + apply godunov_cell_const. }
  apply Qle_trans with
    (sum_Q_ns (fun j => Qabs (godunov_iter lam N u n j - godunov_iter lam N (gf_const k) n j)) N).
  - apply sum_ns_le. intros j Hj.
    assert (Heq_abs :
      Qabs (godunov_iter lam N u n j - k) ==
      Qabs (godunov_iter lam N u n j - godunov_iter lam N (gf_const k) n j))
      by (apply Qabs_wd; rewrite (Hck_iter n j); ring).
    lra.
  - exact (godunov_iter_l1_contraction lam M N HN Hlam HM Hcfl n u (gf_const k) Hu Hck_box).
Qed.

(* ===================================================================== *)
(*  Part VII: Rankine–Hugoniot Speed & Physical vs Fake Shock Selection   *)
(* ===================================================================== *)

(** Rankine–Hugoniot jump speed: f(uL) - f(uR) = s * (uL - uR)  with s = (uL + uR)/2. *)
Definition rh_speed (uL uR : Q) : Q := (1#2) * (uL + uR).

Lemma rankine_hugoniot_identity : forall uL uR : Q,
  burgers_flux uL - burgers_flux uR == rh_speed uL uR * (uL - uR).
Proof.
  intros uL uR. unfold burgers_flux, rh_speed. ring.
Qed.

(** Lax entropy admissibility: a shock jump (uL -> uR) is physically admissible
    iff characteristics impinge into the shock: uL > s > uR  <=>  uR < uL! *)
Lemma lax_entropy_iff_compressive : forall uL uR : Q,
  (uR < rh_speed uL uR /\ rh_speed uL uR < uL) <-> uR < uL.
Proof.
  intros uL uR. unfold rh_speed. lra.
Qed.

(** ★ THE SQUARE-WAVE SHOCK SELECTION EXPERIMENT ON N = 4:
    square_wave4 = (+1, +1, -1, -1) has TWO symmetric jumps of magnitude 2:
    - Interface 1 -> 2 (+1 -> -1): Rankine–Hugoniot speed s = 0, LAX-ADMISSIBLE SHOCK!
    - Interface 3 -> 0 (-1 -> +1): Rankine–Hugoniot speed s = 0, UNPHYSICAL EXPANSION JUMP!
    Watch what ONE Godunov step at CFL lam = 1/2 does:
    - Nodes 1, 2 stay (+1, -1): the physical shock stays RAZOR-SHARP (jump = 2)!
    - Nodes 3, 0 melt to (-3/4, +3/4): the unphysical expansion shock DISSOLVES
      immediately into a rarefaction ramp (jump drops from 2 to 3/2)!
    - Kruzhkov entropy at k = 0 strictly drops from 4 to 7/2, while mass stays 0! *)
Definition square_wave4 : grid_fn :=
  fun j => match j with
           | O => 1 | S O => 1 | S (S O) => - (1) | _ => - (1)
           end.

Theorem square_wave4_shock_selection :
  (* Both jumps have identical zero Rankine–Hugoniot speed: *)
  rh_speed 1 (- (1)) == 0 /\
  rh_speed (- (1)) 1 == 0 /\
  (* Physical compressive shock (1 -> 2) stays razor-sharp (+1, -1): *)
  godunov_step (1#2) 4 square_wave4 1%nat == 1 /\
  godunov_step (1#2) 4 square_wave4 2%nat == - (1) /\
  (* Unphysical expansion shock (3 -> 0) dissolves into rarefaction (-3/4, +3/4): *)
  godunov_step (1#2) 4 square_wave4 3%nat == - (3#4) /\
  godunov_step (1#2) 4 square_wave4 0%nat == 3#4 /\
  (* Mass stays 0 while Kruzhkov |u|-entropy strictly drops from 4 to 7/2! *)
  sum_Q_ns (godunov_step (1#2) 4 square_wave4) 4 == 0 /\
  sum_Q_ns (fun j => Qabs (square_wave4 j)) 4 == 4 /\
  sum_Q_ns (fun j => Qabs (godunov_step (1#2) 4 square_wave4 j)) 4 == 7#2.
Proof.
  split; [ | split; [ | split; [ | split; [ | split; [ | split; [ | split; [ | split ] ] ] ] ] ] ];
    vm_compute; reflexivity.
Qed.

(** Moving Rankine–Hugoniot shock propagation: a shock from uL = 2 to uR = 0 has
    Rankine–Hugoniot speed s = (2 + 0)/2 = 1; at step ratio lam = 1/2 (CFL lam * 2 = 1),
    its center of mass advances at the exact Rankine–Hugoniot speed! *)
Definition shock_step4 : grid_fn :=
  fun j => match j with
           | O => 2 | S O => 0 | S (S O) => 0 | _ => 2
           end.

Lemma moving_shock_rh_speed_1 :
  rh_speed 2 0 == 1 /\
  godunov_step (1#2) 4 shock_step4 1%nat == 1 /\
  sum_Q_ns (godunov_step (1#2) 4 shock_step4) 4 == sum_Q_ns shock_step4 4.
Proof.
  split; [ | split ]; vm_compute; reflexivity.
Qed.

