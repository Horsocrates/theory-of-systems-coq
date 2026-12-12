(** * ProcessRiemannComplete.v — Complete Constructive Riemann Integration,
      Interval Additivity, First Fundamental Theorem of Calculus, and
      Continuous 2D Fubini Theorem over Q (Part V, Directions V-В / V-Г / F-1)

    Elements: uniform rational grids grid_pt a s i; 1D Riemann sums integral_process;
              2D iterated grid sums iter_xy_rect / iter_yx_rect
    Roles:    common-refinement grid (M*N in 1D, (M*M')x(K*K') in 2D) as universal
              mediator; antiderivative F_n(x) = integral_process f a x n
    Rules:    (1) Uniform continuity => Cauchy Riemann integrability (0 axioms) +
                  sharp Lipschitz convergence rate K*(b-a)^2/2 * (1/(m+1) + 1/(n+1));
              (2) Genuine interval additivity: integral_process f a b ~~
                  process_add (integral_process f a m) (integral_process f m b);
              (3) First Fundamental Theorem of Calculus (variable upper limit):
                  |(F_n(x+h) - F_n(x)) - f(x)*h| < eps * |h| for all large n;
              (4) Continuous 2D Fubini Theorem (closing open problem F-1):
                  joint 2D Cauchy convergence and equality of both iterated integrals
                  on [a,b] x [c,d] with 0 axioms (no Lebesgue completion, no Choice).

    STATUS: 40 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Qminmax ZArith Lia Lqa PeanoNat.
From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessArithmetic.
From ToS Require Import process.ProcessDerivative.
From ToS Require Import process.ProcessIntegral.
From ToS Require Import process.ProcessMCT.
From ToS Require Import process.ProcessFubiniGeneral.
From ToS Require Import Differentiation.
From ToS Require Import MeanValueTheorem.
From ToS Require Import RiemannIntegration.

Open Scope Q_scope.

(* ===================================================================== *)
(*  Section 0: Rational & Finite-Sum Infrastructure (q_sum_blocks)       *)
(* ===================================================================== *)

Lemma qmult_le_compat_l : forall x y z : Q,
  x <= y -> 0 <= z -> z * x <= z * y.
Proof.
  intros x y z Hxy Hz.
  rewrite (Qmult_comm z x), (Qmult_comm z y).
  apply Qmult_le_compat_r; assumption.
Qed.

Lemma inject_Z_of_nat_pos : forall M : nat,
  (0 < M)%nat -> 0 < inject_Z (Z.of_nat M).
Proof.
  intros M HM.
  assert (Hz : (0 < Z.of_nat M)%Z) by lia.
  revert Hz. generalize (Z.of_nat M); intros z Hz.
  unfold Qlt, inject_Z; simpl; lia.
Qed.

Lemma inject_Z_of_nat_nonneg : forall n : nat,
  0 <= inject_Z (Z.of_nat n).
Proof.
  intro n. unfold Qle, inject_Z; simpl; lia.
Qed.

Lemma inject_Z_of_nat_le : forall a b : nat,
  (a <= b)%nat -> inject_Z (Z.of_nat a) <= inject_Z (Z.of_nat b).
Proof.
  intros a b Hab.
  assert (Hz : (Z.of_nat a <= Z.of_nat b)%Z) by lia.
  revert Hz. generalize (Z.of_nat a) (Z.of_nat b); intros x y Hxy.
  unfold Qle, inject_Z; simpl; lia.
Qed.

Lemma inject_Z_of_nat_add : forall a b : nat,
  inject_Z (Z.of_nat (a + b)) == inject_Z (Z.of_nat a) + inject_Z (Z.of_nat b).
Proof.
  intros a b. rewrite Nat2Z.inj_add, inject_Z_plus. reflexivity.
Qed.

Lemma inject_Z_of_nat_mul : forall a b : nat,
  inject_Z (Z.of_nat (a * b)) == inject_Z (Z.of_nat a) * inject_Z (Z.of_nat b).
Proof.
  intros a b. rewrite Nat2Z.inj_mul, inject_Z_mult. reflexivity.
Qed.

Lemma q_sum_ext_lt : forall (g h : nat -> Q) (M : nat),
  (forall i, (i < M)%nat -> g i == h i) ->
  q_sum g M == q_sum h M.
Proof.
  intros g h M. induction M as [| m IH]; intro Hext; cbn [q_sum].
  - reflexivity.
  - rewrite (IH (fun i Hi => Hext i ltac:(lia))).
    rewrite (Hext m ltac:(lia)).
    reflexivity.
Qed.

Lemma q_sum_minus : forall (g h : nat -> Q) (M : nat),
  q_sum (fun i => g i - h i) M == q_sum g M - q_sum h M.
Proof.
  intros g h M. induction M as [| m IH]; cbn [q_sum]; [ ring | rewrite IH; ring ].
Qed.

Lemma q_sum_const_val : forall (c : Q) (M : nat),
  q_sum (fun _ => c) M == inject_Z (Z.of_nat M) * c.
Proof.
  intros c M. induction M as [| m IH]; cbn [q_sum].
  - change (inject_Z (Z.of_nat 0)) with 0. ring.
  - replace (S m) with (m + 1)%nat by lia.
    rewrite inject_Z_of_nat_add, IH.
    change (inject_Z (Z.of_nat 1)) with 1. ring.
Qed.

Lemma q_sum_abs_bound : forall (g : nat -> Q) (M : nat) (B : Q),
  0 <= B ->
  (forall i, (i < M)%nat -> Qabs (g i) <= B) ->
  Qabs (q_sum g M) <= inject_Z (Z.of_nat M) * B.
Proof.
  intros g M B HB.
  induction M as [| m IH]; intro Hbd; cbn [q_sum].
  - change (inject_Z (Z.of_nat 0)) with 0.
    rewrite Qabs_pos; lra.
  - apply Qle_trans with (Qabs (q_sum g m) + Qabs (g m)).
    + apply Qabs_triangle.
    + specialize (IH (fun i Hi => Hbd i ltac:(lia))).
      pose proof (Hbd m ltac:(lia)) as Hm.
      replace (S m) with (m + 1)%nat by lia.
      rewrite inject_Z_of_nat_add.
      change (inject_Z (Z.of_nat 1)) with 1.
      lra.
Qed.

Lemma q_sum_le_lt : forall (g h : nat -> Q) (M : nat),
  (forall i, (i < M)%nat -> g i <= h i) ->
  q_sum g M <= q_sum h M.
Proof.
  intros g h M. induction M as [| m IH]; intro Hle; cbn [q_sum]; [ lra | ].
  specialize (IH (fun i Hi => Hle i ltac:(lia))).
  pose proof (Hle m ltac:(lia)). lra.
Qed.

Lemma q_sum_abs_le_sum_abs : forall (g : nat -> Q) (M : nat),
  Qabs (q_sum g M) <= q_sum (fun i => Qabs (g i)) M.
Proof.
  intros g M. induction M as [| m IH]; cbn [q_sum].
  - rewrite Qabs_pos; lra.
  - apply Qle_trans with (Qabs (q_sum g m) + Qabs (g m)); [ apply Qabs_triangle | lra ].
Qed.

Lemma q_sum_split_at : forall (g : nat -> Q) (A B : nat),
  q_sum g (A + B) == q_sum g A + q_sum (fun j => g (A + j)%nat) B.
Proof.
  intros g A B. induction B as [| b IH].
  - rewrite Nat.add_0_r. cbn [q_sum]. ring.
  - rewrite Nat.add_succ_r. cbn [q_sum]. rewrite IH. ring.
Qed.

(** Block decomposition: Σ_{r < A*B} g(r) == Σ_{i < A} Σ_{j < B} g(i*B + j). *)
Lemma q_sum_blocks : forall (g : nat -> Q) (A B : nat),
  q_sum g (A * B) == q_sum (fun i => q_sum (fun j => g (i * B + j)%nat) B) A.
Proof.
  intros g A B. induction A as [| a IH].
  - cbn [Nat.mul q_sum]. reflexivity.
  - replace (S a * B)%nat with (a * B + B)%nat by lia.
    rewrite q_sum_split_at, IH.
    cbn [q_sum]. reflexivity.
Qed.

(** Sharp arithmetic-series bound: 2 * Σ_{j<N} j <= N^2. *)
Lemma q_sum_indices_bound : forall N : nat,
  2 * q_sum (fun j => inject_Z (Z.of_nat j)) N <=
  inject_Z (Z.of_nat N) * inject_Z (Z.of_nat N).
Proof.
  induction N as [| m IH]; cbn [q_sum].
  - change (inject_Z (Z.of_nat 0)) with 0. lra.
  - replace (S m) with (m + 1)%nat by lia.
    rewrite inject_Z_of_nat_add.
    change (inject_Z (Z.of_nat 1)) with 1.
    pose proof (inject_Z_of_nat_nonneg m).
    lra.
Qed.

(* ===================================================================== *)
(*  Part I: Uniform Continuity & Riemann Integrability (Common Grid M*N) *)
(* ===================================================================== *)

Definition ucont_on (f : Q -> Q) (a b : Q) : Prop :=
  a <= b /\
  forall eps : Q, 0 < eps ->
  exists delta : Q, 0 < delta /\
  forall x y : Q, a <= x -> x <= b -> a <= y -> y <= b ->
    Qabs (x - y) < delta -> Qabs (f x - f y) < eps.

Definition lipschitz_on (f : Q -> Q) (K a b : Q) : Prop :=
  0 <= K /\ a <= b /\
  forall x y : Q, a <= x -> x <= b -> a <= y -> y <= b ->
    Qabs (f x - f y) <= K * Qabs (x - y).

Lemma lipschitz_implies_ucont : forall f K a b,
  lipschitz_on f K a b -> ucont_on f a b.
Proof.
  intros f K a b [HK [Hab Hlip]].
  split; [ exact Hab | ].
  intros eps Heps.
  exists (eps / (K + 1)).
  assert (Hpos : 0 < eps / (K + 1)).
  { unfold Qdiv. apply Qmult_lt_0_compat; [ lra | apply Qinv_lt_0_compat; lra ]. }
  split; [ exact Hpos | ].
  intros x y Hax Hxb Hay Hyb Hxy.
  pose proof (Hlip x y Hax Hxb Hay Hyb) as H1.
  apply Qle_lt_trans with ((K + 1) * Qabs (x - y)).
  - pose proof (Qabs_nonneg (x - y)). nra.
  - assert (Hr : (K + 1) * (eps / (K + 1)) == eps) by (field; lra).
    nra.
Qed.

Lemma ucont_subinterval : forall f a b u v,
  ucont_on f a b -> a <= u -> u <= v -> v <= b -> ucont_on f u v.
Proof.
  intros f a b u v [Hab Hu] Hau Huv Hvb.
  split; [ exact Huv | ].
  intros eps Heps.
  destruct (Hu eps Heps) as [delta [Hd Hmod]].
  exists delta. split; [ exact Hd | ].
  intros x y Hux Hxv Huy Hyv Hxy.
  apply Hmod; lra.
Qed.

(** Uniform continuity on [a,b] automatically gives Qeq-extensionality on [a,b]! *)
Lemma ucont_proper_on : forall f a b x y,
  ucont_on f a b ->
  a <= x -> x <= b -> a <= y -> y <= b ->
  x == y -> f x == f y.
Proof.
  intros f a b x y [_ Hu] Hax Hxb Hay Hyb Hxy.
  destruct (Qeq_dec (f x) (f y)) as [Heq | Hne]; [ exact Heq | ].
  exfalso.
  assert (Hpos : 0 < Qabs (f x - f y)).
  { assert (f x - f y < 0 \/ 0 < f x - f y) as [Hn | Hp] by lra.
    - rewrite Qabs_neg; lra.
    - rewrite Qabs_pos; lra. }
  assert (Hhalf_sum : Qabs (f x - f y) * (1 # 2) + Qabs (f x - f y) * (1 # 2) == Qabs (f x - f y))
    by ring.
  assert (Heps : 0 < Qabs (f x - f y) * (1 # 2)) by lra.
  destruct (Hu _ Heps) as [delta [Hd Hmod]].
  assert (Hxy0 : Qabs (x - y) < delta).
  { assert (Hz : x - y == 0) by lra.
    rewrite (Qabs_wd _ _ Hz).
    assert (Qabs 0 == 0) by (vm_compute; reflexivity).
    lra. }
  pose proof (Hmod x y Hax Hxb Hay Hyb Hxy0).
  lra.
Qed.

Definition grid_pt (a step : Q) (i : nat) : Q :=
  a + inject_Z (Z.of_nat i) * step.

Lemma grid_pt_in_interval : forall a b (M i : nat),
  a <= b -> (0 < M)%nat -> (i <= M)%nat ->
  let step := (b - a) / inject_Z (Z.of_nat M) in
  a <= grid_pt a step i /\ grid_pt a step i <= b.
Proof.
  intros a b M i Hab HM Hi step.
  unfold grid_pt, step.
  pose proof (inject_Z_of_nat_pos M HM) as HMpos.
  pose proof (inject_Z_of_nat_nonneg i) as Hinn.
  pose proof (inject_Z_of_nat_le i M Hi) as HiM.
  assert (Hstep_nn : 0 <= (b - a) / inject_Z (Z.of_nat M)).
  { unfold Qdiv. apply Qmult_le_0_compat; [ lra | ].
    apply Qlt_le_weak, Qinv_lt_0_compat; exact HMpos. }
  split.
  - assert (0 <= inject_Z (Z.of_nat i) * ((b - a) / inject_Z (Z.of_nat M)))
      by (apply Qmult_le_0_compat; lra).
    lra.
  - assert (Hle : inject_Z (Z.of_nat i) * ((b - a) / inject_Z (Z.of_nat M)) <=
                  inject_Z (Z.of_nat M) * ((b - a) / inject_Z (Z.of_nat M)))
      by (apply Qmult_le_compat_r; assumption).
    assert (Htop : inject_Z (Z.of_nat M) * ((b - a) / inject_Z (Z.of_nat M)) == b - a)
      by (field; lra).
    lra.
Qed.

Lemma riemann_sum_as_q_sum : forall (f : Q -> Q) (a step : Q) (M : nat),
  riemann_sum f a step M == step * q_sum (fun i => f (walk_point a step i)) M.
Proof.
  intros f a step M. induction M as [| m IH]; cbn [riemann_sum q_sum].
  - ring.
  - rewrite IH. ring.
Qed.

Lemma riemann_sum_grid_pt_eq : forall (f : Q -> Q) (a b : Q) (M : nat),
  ucont_on f a b -> (0 < M)%nat ->
  let step := (b - a) / inject_Z (Z.of_nat M) in
  riemann_sum f a step M == step * q_sum (fun i => f (grid_pt a step i)) M.
Proof.
  intros f a b M Hu HM step.
  destruct Hu as [Hab Hu'].
  rewrite riemann_sum_as_q_sum.
  assert (Hext : q_sum (fun i => f (walk_point a step i)) M ==
                 q_sum (fun i => f (grid_pt a step i)) M).
  { apply q_sum_ext_lt. intros i Hi.
    pose proof (walk_point_qeq a step i) as Hwq.
    fold (grid_pt a step i) in Hwq.
    destruct (grid_pt_in_interval a b M i Hab HM ltac:(lia)) as [Hg1 Hg2].
    fold step in Hg1, Hg2.
    apply (ucont_proper_on f a b (walk_point a step i) (grid_pt a step i)
             (conj Hab Hu')); lra. }
  rewrite Hext. reflexivity.
Qed.

(** Algebra of coarse vs fine grid point:
    grid_pt a s_M i - grid_pt a s_{MN} (i*N + j) == - j * s_{MN}. *)
Lemma coarse_fine_pt_diff : forall a b (M N i j : nat),
  (0 < M)%nat -> (0 < N)%nat ->
  let sM := (b - a) / inject_Z (Z.of_nat M) in
  let sMN := (b - a) / inject_Z (Z.of_nat (M * N)) in
  grid_pt a sM i - grid_pt a sMN (i * N + j)%nat ==
    - (inject_Z (Z.of_nat j) * sMN).
Proof.
  intros a b M N i j HM HN sM sMN.
  unfold grid_pt, sM, sMN.
  rewrite inject_Z_of_nat_add, !inject_Z_of_nat_mul.
  pose proof (inject_Z_of_nat_pos M HM).
  pose proof (inject_Z_of_nat_pos N HN).
  field; split; lra.
Qed.

(** Coarse grid (M cells) decomposed on fine grid (M*N cells):
    RS_M(f) - RS_{MN}(f) == s_{MN} * Σ_{i<M} Σ_{j<N} (f(x_{M,i}) - f(x_{MN, i*N+j})). *)
Lemma coarse_minus_fine_decomp : forall (f : Q -> Q) (a b : Q) (M N : nat),
  ucont_on f a b -> (0 < M)%nat -> (0 < N)%nat ->
  let sM := (b - a) / inject_Z (Z.of_nat M) in
  let sMN := (b - a) / inject_Z (Z.of_nat (M * N)) in
  riemann_sum f a sM M - riemann_sum f a sMN (M * N) ==
  sMN * q_sum (fun i => q_sum (fun j =>
    f (grid_pt a sM i) - f (grid_pt a sMN (i * N + j)%nat)) N) M.
Proof.
  intros f a b M N Hu HM HN sM sMN.
  assert (HMN : (0 < M * N)%nat) by nia.
  pose proof (riemann_sum_grid_pt_eq f a b M Hu HM) as HrsM. fold sM in HrsM.
  pose proof (riemann_sum_grid_pt_eq f a b (M * N) Hu HMN) as HrsMN. fold sMN in HrsMN.
  rewrite HrsM, HrsMN.
  rewrite (q_sum_blocks (fun r => f (grid_pt a sMN r)) M N).
  pose proof (inject_Z_of_nat_pos M HM) as HMq.
  pose proof (inject_Z_of_nat_pos N HN) as HNq.
  assert (HsM_rel : sM == sMN * inject_Z (Z.of_nat N)).
  { unfold sM, sMN. rewrite inject_Z_of_nat_mul. field; split; lra. }
  assert (Hcoarse_expand :
    sM * q_sum (fun i => f (grid_pt a sM i)) M ==
    sMN * q_sum (fun i => q_sum (fun _ : nat => f (grid_pt a sM i)) N) M).
  { transitivity (sMN * q_sum (fun i => inject_Z (Z.of_nat N) * f (grid_pt a sM i)) M).
    - rewrite q_sum_scale, HsM_rel. ring.
    - assert (H1 : q_sum (fun i => inject_Z (Z.of_nat N) * f (grid_pt a sM i)) M ==
                   q_sum (fun i => q_sum (fun _ : nat => f (grid_pt a sM i)) N) M).
      { apply q_sum_ext_lt. intros i _. symmetry. apply q_sum_const_val. }
      rewrite H1. reflexivity. }
  rewrite Hcoarse_expand.
  assert (Hinner :
    q_sum (fun i => q_sum (fun _ : nat => f (grid_pt a sM i)) N) M -
    q_sum (fun i => q_sum (fun j => f (grid_pt a sMN (i * N + j)%nat)) N) M ==
    q_sum (fun i => q_sum (fun j => f (grid_pt a sM i) - f (grid_pt a sMN (i * N + j)%nat)) N) M).
  { rewrite <- q_sum_minus.
    apply q_sum_ext_lt. intros i _.
    symmetry. apply q_sum_minus. }
  rewrite <- Hinner. ring.
Qed.

(** Coarse-vs-fine error bound under uniform continuity. *)
Lemma coarse_vs_fine_ucont_bound : forall (f : Q -> Q) (a b eps delta : Q) (M N : nat),
  a < b -> ucont_on f a b ->
  0 < eps -> 0 < delta ->
  (forall x y, a <= x -> x <= b -> a <= y -> y <= b ->
     Qabs (x - y) < delta -> Qabs (f x - f y) < eps) ->
  (0 < M)%nat -> (0 < N)%nat ->
  let sM := (b - a) / inject_Z (Z.of_nat M) in
  let sMN := (b - a) / inject_Z (Z.of_nat (M * N)) in
  sM < delta ->
  Qabs (riemann_sum f a sM M - riemann_sum f a sMN (M * N)) <= eps * (b - a).
Proof.
  intros f a b eps delta M N Hab Hu Heps Hd Hmod HM HN sM sMN HsM_lt.
  assert (HMN : (0 < M * N)%nat) by nia.
  pose proof (coarse_minus_fine_decomp f a b M N Hu HM HN) as Hdec.
  fold sM sMN in Hdec.
  rewrite (Qabs_wd _ _ Hdec), Qabs_Qmult.
  pose proof (inject_Z_of_nat_pos M HM) as HMq.
  pose proof (inject_Z_of_nat_pos N HN) as HNq.
  pose proof (inject_Z_of_nat_pos (M * N) HMN) as HMNq.
  assert (HsMN_pos : 0 < sMN).
  { unfold sMN, Qdiv. apply Qmult_lt_0_compat; [ lra | apply Qinv_lt_0_compat; lra ]. }
  rewrite (Qabs_pos sMN) by lra.
  assert (Houter :
    Qabs (q_sum (fun i => q_sum (fun j =>
      f (grid_pt a sM i) - f (grid_pt a sMN (i * N + j)%nat)) N) M) <=
    inject_Z (Z.of_nat M) * (inject_Z (Z.of_nat N) * eps)).
  { apply q_sum_abs_bound.
    - apply Qmult_le_0_compat; [ apply inject_Z_of_nat_nonneg | lra ].
    - intros i Hi.
      apply q_sum_abs_bound; [ lra | ].
      intros j Hj.
      apply Qlt_le_weak, Hmod.
      + destruct (grid_pt_in_interval a b M i ltac:(lra) HM ltac:(lia)) as [H1 _]; exact H1.
      + destruct (grid_pt_in_interval a b M i ltac:(lra) HM ltac:(lia)) as [_ H2]; exact H2.
      + destruct (grid_pt_in_interval a b (M * N) (i * N + j) ltac:(lra) HMN ltac:(nia)) as [H1 _]; exact H1.
      + destruct (grid_pt_in_interval a b (M * N) (i * N + j) ltac:(lra) HMN ltac:(nia)) as [_ H2]; exact H2.
      + pose proof (coarse_fine_pt_diff a b M N i j HM HN) as Hdiff.
        fold sM sMN in Hdiff.
        rewrite (Qabs_wd _ _ Hdiff), Qabs_opp, Qabs_Qmult.
        pose proof (inject_Z_of_nat_nonneg j) as Hjnn.
        rewrite (Qabs_pos (inject_Z (Z.of_nat j))) by lra.
        rewrite (Qabs_pos sMN) by lra.
        assert (HjN : inject_Z (Z.of_nat j) < inject_Z (Z.of_nat N)).
        { assert (Hz : (Z.of_nat j < Z.of_nat N)%Z) by lia.
          revert Hz. generalize (Z.of_nat j) (Z.of_nat N); intros x y Hxy.
          unfold Qlt, inject_Z; simpl; lia. }
        assert (Hlt_sM : inject_Z (Z.of_nat j) * sMN < inject_Z (Z.of_nat N) * sMN)
          by (apply Qmult_lt_compat_r; assumption).
        assert (HsM_eq : inject_Z (Z.of_nat N) * sMN == sM).
        { unfold sM, sMN. rewrite inject_Z_of_nat_mul. field; split; lra. }
        lra. }
  apply Qle_trans with (sMN * (inject_Z (Z.of_nat M) * (inject_Z (Z.of_nat N) * eps))).
  - apply qmult_le_compat_l; [ exact Houter | lra ].
  - assert (Heq : sMN * (inject_Z (Z.of_nat M) * (inject_Z (Z.of_nat N) * eps)) == eps * (b - a)).
    { unfold sMN. rewrite inject_Z_of_nat_mul. field; split; lra. }
    lra.
Qed.

(** ★★ THEOREM 1A: Every uniformly continuous function on [a,b] is Riemann integrable
    (integral_process f a b is a constructive Cauchy process, 0 axioms)! *)
Theorem ucont_riemann_integrable : forall (f : Q -> Q) (a b : Q),
  a < b -> ucont_on f a b -> is_Cauchy (integral_process f a b).
Proof.
  intros f a b Hab Hu eps Heps.
  assert (Hba : 0 < b - a) by lra.
  set (eps1 := eps / (3 * (b - a))).
  assert (Heps1 : 0 < eps1).
  { unfold eps1, Qdiv. apply Qmult_lt_0_compat; [ lra | apply Qinv_lt_0_compat; lra ]. }
  destruct Hu as [Hab_le Hmod_all].
  destruct (Hmod_all eps1 Heps1) as [delta [Hd Hmod]].
  destruct (integral_step_eventually_small a b delta Hab Hd) as [N0 HN0].
  exists N0. intros m n Hm Hn.
  unfold integral_process.
  pose proof (HN0 m Hm) as Hsm_lt.
  pose proof (HN0 n Hn) as Hsn_lt.
  unfold integral_step in *.
  pose proof (coarse_vs_fine_ucont_bound f a b eps1 delta (S m) (S n)
                Hab (conj Hab_le Hmod_all) Heps1 Hd Hmod ltac:(lia) ltac:(lia) Hsm_lt) as H1.
  pose proof (coarse_vs_fine_ucont_bound f a b eps1 delta (S n) (S m)
                Hab (conj Hab_le Hmod_all) Heps1 Hd Hmod ltac:(lia) ltac:(lia) Hsn_lt) as H2.
  cbn zeta in H1, H2.
  replace (S n * S m)%nat with (S m * S n)%nat in H2 by lia.
  set (rm := riemann_sum f a ((b - a) / inject_Z (Z.of_nat (S m))) (S m)) in *.
  set (rn := riemann_sum f a ((b - a) / inject_Z (Z.of_nat (S n))) (S n)) in *.
  set (rmn := riemann_sum f a ((b - a) / inject_Z (Z.of_nat (S m * S n))) (S m * S n)) in *.
  assert (Htri : Qabs (rm - rn) <= Qabs (rm - rmn) + Qabs (rn - rmn)).
  { assert (Hdecomp : rm - rn == (rm - rmn) + - (rn - rmn)) by ring.
    rewrite (Qabs_wd _ _ Hdecomp).
    apply Qle_trans with (Qabs (rm - rmn) + Qabs (- (rn - rmn))); [ apply Qabs_triangle | ].
    rewrite Qabs_opp. lra. }
  assert (Hsum : 2 * (eps1 * (b - a)) < eps).
  { unfold eps1.
    assert (Hl : 2 * ((eps / (3 * (b - a))) * (b - a)) == (2 # 3) * eps) by (field; lra).
    lra. }
  lra.
Qed.

(** ★★ THEOREM 1B: Exact Quantitative Lipschitz Rate for Riemann Sums:
    |RS_{m+1}(f) - RS_{n+1}(f)| <= (K * (b-a)^2 / 2) * (1/(m+1) + 1/(n+1)). *)
Theorem lipschitz_riemann_rate : forall (f : Q -> Q) (K a b : Q) (m n : nat),
  a < b -> lipschitz_on f K a b ->
  Qabs (integral_process f a b m - integral_process f a b n) <=
    (K * (b - a) * (b - a) * (1 # 2)) *
    (1 / inject_Z (Z.of_nat (S m)) + 1 / inject_Z (Z.of_nat (S n))).
Proof.
  intros f K a b m n Hab Hlip.
  pose proof (lipschitz_implies_ucont f K a b Hlip) as Hu.
  destruct Hlip as [HK [Hab_le Hlip_bd]].
  assert (Hcoarse_lip : forall (M N : nat), (0 < M)%nat -> (0 < N)%nat ->
    let sM := (b - a) / inject_Z (Z.of_nat M) in
    let sMN := (b - a) / inject_Z (Z.of_nat (M * N)) in
    Qabs (riemann_sum f a sM M - riemann_sum f a sMN (M * N)) <=
      (K * (b - a) * (b - a) * (1 # 2)) * (1 / inject_Z (Z.of_nat M))).
  { intros M N HM HN sM sMN.
    assert (HMN : (0 < M * N)%nat) by nia.
    pose proof (coarse_minus_fine_decomp f a b M N Hu HM HN) as Hdec.
    fold sM sMN in Hdec.
    rewrite (Qabs_wd _ _ Hdec), Qabs_Qmult.
    pose proof (inject_Z_of_nat_pos M HM) as HMq.
    pose proof (inject_Z_of_nat_pos N HN) as HNq.
    pose proof (inject_Z_of_nat_pos (M * N) HMN) as HMNq.
    assert (HsMN_pos : 0 < sMN).
    { unfold sMN, Qdiv. apply Qmult_lt_0_compat; [ lra | apply Qinv_lt_0_compat; lra ]. }
    rewrite (Qabs_pos sMN) by lra.
    assert (Houter :
      Qabs (q_sum (fun i => q_sum (fun j =>
        f (grid_pt a sM i) - f (grid_pt a sMN (i * N + j)%nat)) N) M) <=
      inject_Z (Z.of_nat M) *
      (K * sMN * (inject_Z (Z.of_nat N) * inject_Z (Z.of_nat N) * (1 # 2)))).
    { apply q_sum_abs_bound.
      - apply Qmult_le_0_compat; [ apply Qmult_le_0_compat; lra | ].
        apply Qmult_le_0_compat; [ apply Qmult_le_0_compat; apply inject_Z_of_nat_nonneg | lra ].
      - intros i Hi.
        apply Qle_trans with
          (q_sum (fun j => Qabs (f (grid_pt a sM i) - f (grid_pt a sMN (i * N + j)%nat))) N).
        + apply q_sum_abs_le_sum_abs.
        + apply Qle_trans with (q_sum (fun j => K * sMN * inject_Z (Z.of_nat j)) N).
          * apply q_sum_le_lt. intros j Hj.
            pose proof (Hlip_bd (grid_pt a sM i) (grid_pt a sMN (i * N + j)%nat)
              (proj1 (grid_pt_in_interval a b M i Hab_le HM ltac:(lia)))
              (proj2 (grid_pt_in_interval a b M i Hab_le HM ltac:(lia)))
              (proj1 (grid_pt_in_interval a b (M * N) (i * N + j) Hab_le HMN ltac:(nia)))
              (proj2 (grid_pt_in_interval a b (M * N) (i * N + j) Hab_le HMN ltac:(nia)))) as Hl1.
            fold sM sMN in Hl1.
            pose proof (coarse_fine_pt_diff a b M N i j HM HN) as Hdiff.
            fold sM sMN in Hdiff.
            setoid_rewrite (Qabs_wd _ _ Hdiff) in Hl1.
            setoid_rewrite Qabs_opp in Hl1.
            setoid_rewrite Qabs_Qmult in Hl1.
            pose proof (inject_Z_of_nat_nonneg j) as Hjnn.
            assert (Haj : Qabs (inject_Z (Z.of_nat j)) == inject_Z (Z.of_nat j))
              by (apply Qabs_pos; lra).
            assert (Has : Qabs sMN == sMN) by (apply Qabs_pos; lra).
            nra.
          * rewrite q_sum_scale.
            pose proof (q_sum_indices_bound N) as Harith.
            assert (0 <= K * sMN) by (apply Qmult_le_0_compat; lra).
            nra. }
    apply Qle_trans with
      (sMN * (inject_Z (Z.of_nat M) *
              (K * sMN * (inject_Z (Z.of_nat N) * inject_Z (Z.of_nat N) * (1 # 2))))).
    - apply qmult_le_compat_l; [ exact Houter | lra ].
    - assert (Heq :
        sMN * (inject_Z (Z.of_nat M) *
               (K * sMN * (inject_Z (Z.of_nat N) * inject_Z (Z.of_nat N) * (1 # 2)))) ==
        (K * (b - a) * (b - a) * (1 # 2)) * (1 / inject_Z (Z.of_nat M))).
      { unfold sMN. rewrite inject_Z_of_nat_mul. field; split; lra. }
      lra. }
  unfold integral_process, integral_step.
  pose proof (Hcoarse_lip (S m) (S n) ltac:(lia) ltac:(lia)) as H1.
  pose proof (Hcoarse_lip (S n) (S m) ltac:(lia) ltac:(lia)) as H2.
  cbn zeta in H1, H2.
  replace (S n * S m)%nat with (S m * S n)%nat in H2 by lia.
  set (rm := riemann_sum f a ((b - a) / inject_Z (Z.of_nat (S m))) (S m)) in *.
  set (rn := riemann_sum f a ((b - a) / inject_Z (Z.of_nat (S n))) (S n)) in *.
  set (rmn := riemann_sum f a ((b - a) / inject_Z (Z.of_nat (S m * S n))) (S m * S n)) in *.
  assert (Htri : Qabs (rm - rn) <= Qabs (rm - rmn) + Qabs (rn - rmn)).
  { assert (Hdecomp : rm - rn == (rm - rmn) + - (rn - rmn)) by ring.
    rewrite (Qabs_wd _ _ Hdecomp).
    apply Qle_trans with (Qabs (rm - rmn) + Qabs (- (rn - rmn))); [ apply Qabs_triangle | ].
    rewrite Qabs_opp. lra. }
  lra.
Qed.

(* ===================================================================== *)
(*  Part II: Genuine Interval Additivity [a,b] = [a,m] + [m,b]           *)
(* ===================================================================== *)

(** Extracting natural grid proportions P < Q0 for a < m < b in Q! *)
Lemma rational_midpoint_grid_ratio : forall a m b : Q,
  a < m -> m < b ->
  exists P Q0 : nat,
    (0 < P)%nat /\ (P < Q0)%nat /\
    (m - a) / inject_Z (Z.of_nat P) == (b - a) / inject_Z (Z.of_nat Q0) /\
    (b - m) / inject_Z (Z.of_nat (Q0 - P)) == (b - a) / inject_Z (Z.of_nat Q0).
Proof.
  intros a m b Ham Hmb.
  set (r := (m - a) / (b - a)).
  assert (Hr0 : 0 < r).
  { unfold r, Qdiv. apply Qmult_lt_0_compat; [ lra | apply Qinv_lt_0_compat; lra ]. }
  assert (Hr1 : r < 1).
  { unfold r. apply Qmult_lt_l with (z := b - a); [ lra | ].
    assert ((b - a) * ((m - a) / (b - a)) == m - a) by (field; lra). lra. }
  destruct r as [num den] eqn:Hr_form.
  assert (Hnum_pos : (0 < num)%Z).
  { unfold Qlt in Hr0; simpl in Hr0; lia. }
  assert (Hnum_lt : (num < Z.pos den)%Z).
  { unfold Qlt in Hr1; simpl in Hr1; lia. }
  set (P := Z.to_nat num).
  set (Q0 := Pos.to_nat den).
  assert (HPZ : Z.of_nat P = num) by (unfold P; apply Z2Nat.id; lia).
  assert (HQZ : Z.of_nat Q0 = Z.pos den) by (unfold Q0; apply positive_nat_Z).
  exists P, Q0.
  assert (HP_pos : (0 < P)%nat) by lia.
  assert (HP_lt : (P < Q0)%nat) by lia.
  assert (Hr_frac : (m - a) / (b - a) == inject_Z (Z.of_nat P) / inject_Z (Z.of_nat Q0)).
  { fold r. rewrite Hr_form, HPZ, HQZ.
    unfold Qeq, inject_Z, Qdiv, Qmult, Qinv; simpl; lia. }
  pose proof (inject_Z_of_nat_pos P HP_pos) as HPq.
  pose proof (inject_Z_of_nat_pos Q0 ltac:(lia)) as HQq.
  pose proof (inject_Z_of_nat_pos (Q0 - P) ltac:(lia)) as HQPq.
  assert (Hma : m - a == (inject_Z (Z.of_nat P) / inject_Z (Z.of_nat Q0)) * (b - a)).
  { apply Qmult_inj_r with (z := / (b - a)).
    - intro Hc. assert (0 < / (b - a)) by (apply Qinv_lt_0_compat; lra). lra.
    - assert ((m - a) * / (b - a) == (m - a) / (b - a)) by (unfold Qdiv; ring).
      assert (((inject_Z (Z.of_nat P) / inject_Z (Z.of_nat Q0)) * (b - a)) * / (b - a) ==
              inject_Z (Z.of_nat P) / inject_Z (Z.of_nat Q0)) by (field; split; lra).
      lra. }
  assert (HQdiff : inject_Z (Z.of_nat (Q0 - P)) == inject_Z (Z.of_nat Q0) - inject_Z (Z.of_nat P)).
  { replace Q0 with ((Q0 - P) + P)%nat at 2 by lia.
    rewrite inject_Z_of_nat_add. ring. }
  repeat split; try assumption.
  - rewrite Hma. field; split; lra.
  - assert (Hbm : b - m == (b - a) - (m - a)) by ring.
    rewrite Hbm, Hma, HQdiff. field; repeat split; lra.
Qed.

(** ★★ THEOREM 2: Genuine Interval Additivity of the Riemann Integral Process:
    integral_process f a b ~~ process_add (integral_process f a m) (integral_process f m b)! *)
Theorem riemann_interval_additivity : forall (f : Q -> Q) (a m b : Q),
  a < m -> m < b -> ucont_on f a b ->
  integral_process f a b ~~
    process_add (integral_process f a m) (integral_process f m b).
Proof.
  intros f a m b Ham Hmb Hu eps Heps.
  assert (Hab : a < b) by lra.
  pose proof (ucont_subinterval f a b a m Hu ltac:(lra) ltac:(lra) ltac:(lra)) as Hu_am.
  pose proof (ucont_subinterval f a b m b Hu ltac:(lra) ltac:(lra) ltac:(lra)) as Hu_mb.
  pose proof (ucont_riemann_integrable f a b Hab Hu) as HC_ab.
  pose proof (ucont_riemann_integrable f a m Ham Hu_am) as HC_am.
  pose proof (ucont_riemann_integrable f m b Hmb Hu_mb) as HC_mb.
  assert (Heps3 : 0 < eps / 3)
    by (unfold Qdiv; apply Qmult_lt_0_compat; [ lra | apply Qinv_lt_0_compat; lra ]).
  destruct (HC_ab (eps / 3) Heps3) as [N1 HN1].
  destruct (HC_am (eps / 3) Heps3) as [N2 HN2].
  destruct (HC_mb (eps / 3) Heps3) as [N3 HN3].
  destruct (rational_midpoint_grid_ratio a m b Ham Hmb)
    as [P [Q0 [HP [HPQ [Hstep_am Hstep_mb]]]]].
  set (N0 := Nat.max N1 (Nat.max N2 N3)).
  set (K := S N0).
  set (idx_ab := (K * Q0 - 1)%nat).
  set (idx_am := (K * P - 1)%nat).
  set (idx_mb := (K * (Q0 - P) - 1)%nat).
  assert (HSm_ab : S idx_ab = (K * Q0)%nat) by (unfold idx_ab, K; nia).
  assert (HSm_am : S idx_am = (K * P)%nat) by (unfold idx_am, K; nia).
  assert (HSm_mb : S idx_mb = (K * (Q0 - P))%nat) by (unfold idx_mb, K; nia).
  assert (Hge1 : (N1 <= idx_ab)%nat) by (unfold idx_ab, K, N0; nia).
  assert (Hge2 : (N2 <= idx_am)%nat) by (unfold idx_am, K, N0; nia).
  assert (Hge3 : (N3 <= idx_mb)%nat) by (unfold idx_mb, K, N0; nia).
  (* Exact grid identity at synchronized stage K: RS_{K*Q0}[a,b] == RS_{K*P}[a,m] + RS_{K*(Q0-P)}[m,b]! *)
  assert (Hexact :
    integral_process f a b idx_ab ==
    integral_process f a m idx_am + integral_process f m b idx_mb).
  { unfold integral_process, integral_step.
    rewrite HSm_ab, HSm_am, HSm_mb.
    set (Mab := (K * Q0)%nat).
    set (Mam := (K * P)%nat).
    set (Mmb := (K * (Q0 - P))%nat).
    assert (HMab : (0 < Mab)%nat) by (unfold Mab, K; nia).
    assert (HMam : (0 < Mam)%nat) by (unfold Mam, K; nia).
    assert (HMmb : (0 < Mmb)%nat) by (unfold Mmb, K; nia).
    pose proof (riemann_sum_grid_pt_eq f a b Mab Hu HMab) as Hab_eq.
    pose proof (riemann_sum_grid_pt_eq f a m Mam Hu_am HMam) as Ham_eq.
    pose proof (riemann_sum_grid_pt_eq f m b Mmb Hu_mb HMmb) as Hmb_eq.
    cbn zeta in Hab_eq, Ham_eq, Hmb_eq.
    rewrite Hab_eq, Ham_eq, Hmb_eq.
    set (h_ab := (b - a) / inject_Z (Z.of_nat Mab)).
    set (h_am := (m - a) / inject_Z (Z.of_nat Mam)).
    set (h_mb := (b - m) / inject_Z (Z.of_nat Mmb)).
    pose proof (inject_Z_of_nat_pos K ltac:(unfold K; lia)) as HKq.
    pose proof (inject_Z_of_nat_pos P HP) as HPq.
    pose proof (inject_Z_of_nat_pos Q0 ltac:(lia)) as HQq.
    pose proof (inject_Z_of_nat_pos (Q0 - P) ltac:(lia)) as HQPq.
    assert (Hham_eq : h_am == h_ab).
    { unfold h_am, h_ab, Mam, Mab. rewrite !inject_Z_of_nat_mul.
      transitivity (((m - a) / inject_Z (Z.of_nat P)) / inject_Z (Z.of_nat K));
        [ field; split; lra | ].
      rewrite Hstep_am. field; split; lra. }
    assert (Hhmb_eq : h_mb == h_ab).
    { unfold h_mb, h_ab, Mmb, Mab. rewrite !inject_Z_of_nat_mul.
      transitivity (((b - m) / inject_Z (Z.of_nat (Q0 - P))) / inject_Z (Z.of_nat K));
        [ field; split; lra | ].
      rewrite Hstep_mb. field; split; lra. }
    assert (Hsum_M : Mab = (Mam + Mmb)%nat) by (unfold Mab, Mam, Mmb; nia).
    rewrite Hsum_M.
    rewrite q_sum_split_at.
    assert (Hleft_sum :
      q_sum (fun i => f (grid_pt a h_ab i)) Mam ==
      q_sum (fun i => f (grid_pt a h_am i)) Mam).
    { apply q_sum_ext_lt. intros i Hi.
      destruct (grid_pt_in_interval a b Mab i ltac:(lra) HMab ltac:(nia)) as [H1 H2].
      fold h_ab in H1, H2.
      destruct (grid_pt_in_interval a m Mam i ltac:(lra) HMam ltac:(lia)) as [H3 H4].
      fold h_am in H3, H4.
      apply (ucont_proper_on f a b _ _ Hu H1 H2 H3 ltac:(lra)).
      unfold grid_pt. rewrite Hham_eq. reflexivity. }
    assert (Hright_sum :
      q_sum (fun j => f (grid_pt a h_ab (Mam + j)%nat)) Mmb ==
      q_sum (fun j => f (grid_pt m h_mb j)) Mmb).
    { apply q_sum_ext_lt. intros j Hj.
      destruct (grid_pt_in_interval a b Mab (Mam + j) ltac:(lra) HMab ltac:(nia)) as [H1 H2].
      fold h_ab in H1, H2.
      destruct (grid_pt_in_interval m b Mmb j ltac:(lra) HMmb ltac:(lia)) as [H3 H4].
      fold h_mb in H3, H4.
      apply (ucont_proper_on f a b
               (grid_pt a h_ab (Mam + j)%nat) (grid_pt m h_mb j)
               Hu H1 H2 ltac:(lra) H4).
      unfold grid_pt. rewrite inject_Z_of_nat_add, Hhmb_eq.
      assert (Hshift : a + inject_Z (Z.of_nat Mam) * h_ab == m).
      { assert (Hm1 : inject_Z (Z.of_nat Mam) * h_ab == inject_Z (Z.of_nat Mam) * h_am)
          by (rewrite Hham_eq; reflexivity).
        rewrite Hm1. unfold h_am.
        pose proof (inject_Z_of_nat_pos Mam HMam).
        field; lra. }
      lra. }
    rewrite Hleft_sum, Hright_sum, Hham_eq, Hhmb_eq.
    ring. }
  exists N0. intros n Hn.
  unfold process_add.
  pose proof (HN1 n idx_ab ltac:(unfold N0 in Hn; lia) Hge1) as Hd1.
  pose proof (HN2 n idx_am ltac:(unfold N0 in Hn; lia) Hge2) as Hd2.
  pose proof (HN3 n idx_mb ltac:(unfold N0 in Hn; lia) Hge3) as Hd3.
  assert (Hdecomp :
    integral_process f a b n - (integral_process f a m n + integral_process f m b n) ==
    (integral_process f a b n - integral_process f a b idx_ab) +
    - (integral_process f a m n - integral_process f a m idx_am) +
    - (integral_process f m b n - integral_process f m b idx_mb) +
    (integral_process f a b idx_ab -
     (integral_process f a m idx_am + integral_process f m b idx_mb))) by ring.
  assert (Hz : integral_process f a b idx_ab -
               (integral_process f a m idx_am + integral_process f m b idx_mb) == 0) by lra.
  assert (Hdecomp2 :
    integral_process f a b n - (integral_process f a m n + integral_process f m b n) ==
    (integral_process f a b n - integral_process f a b idx_ab) +
    (- (integral_process f a m n - integral_process f a m idx_am) +
     - (integral_process f m b n - integral_process f m b idx_mb))) by lra.
  rewrite (Qabs_wd _ _ Hdecomp2).
  apply Qle_lt_trans with
    (Qabs (integral_process f a b n - integral_process f a b idx_ab) +
     (Qabs (integral_process f a m n - integral_process f a m idx_am) +
      Qabs (integral_process f m b n - integral_process f m b idx_mb))).
  - apply Qle_trans with
      (Qabs (integral_process f a b n - integral_process f a b idx_ab) +
       Qabs (- (integral_process f a m n - integral_process f a m idx_am) +
             - (integral_process f m b n - integral_process f m b idx_mb))).
    + apply Qabs_triangle.
    + pose proof (Qabs_triangle
        (- (integral_process f a m n - integral_process f a m idx_am))
        (- (integral_process f m b n - integral_process f m b idx_mb))) as Ht2.
      rewrite !Qabs_opp in Ht2. lra.
  - assert (H3 : eps / 3 + (eps / 3 + eps / 3) == eps) by (field; lra).
    lra.
Qed.

(* ===================================================================== *)
(*  Part III: First Fundamental Theorem of Calculus (Variable Upper Limit) *)
(* ===================================================================== *)

Lemma short_interval_mean_approx : forall (f : Q -> Q) (a b u v x0 eta : Q) (n : nat),
  ucont_on f a b ->
  a <= u -> u < v -> v <= b ->
  0 < eta ->
  (forall t, u <= t -> t <= v -> Qabs (f t - f x0) < eta) ->
  Qabs (integral_process f u v n - f x0 * (v - u)) <= eta * (v - u).
Proof.
  intros f a b u v x0 eta n Hu Hau Huv Hvb Heta Hclose.
  pose proof (ucont_subinterval f a b u v Hu Hau ltac:(lra) Hvb) as Hu_uv.
  unfold integral_process, integral_step.
  set (step := (v - u) / inject_Z (Z.of_nat (S n))).
  pose proof (riemann_sum_grid_pt_eq f u v (S n) Hu_uv ltac:(lia)) as Hrs.
  cbn zeta in Hrs.
  assert (Hfx0 : f x0 * (v - u) == step * q_sum (fun _ : nat => f x0) (S n)).
  { rewrite q_sum_const_val. unfold step.
    pose proof (inject_Z_Sn_pos n). field; lra. }
  assert (Hdiff :
    riemann_sum f u step (S n) - f x0 * (v - u) ==
    step * q_sum (fun i => f (grid_pt u step i) - f x0) (S n)).
  { rewrite Hfx0. unfold step. rewrite Hrs, q_sum_minus. ring. }
  rewrite (Qabs_wd _ _ Hdiff), Qabs_Qmult.
  pose proof (integral_step_pos u v n Huv) as Hstep_pos.
  unfold integral_step in Hstep_pos. fold step in Hstep_pos.
  rewrite (Qabs_pos step) by lra.
  assert (Hsum_bd :
    Qabs (q_sum (fun i => f (grid_pt u step i) - f x0) (S n)) <=
    inject_Z (Z.of_nat (S n)) * eta).
  { apply q_sum_abs_bound; [ lra | ].
    intros i Hi. apply Qlt_le_weak, Hclose.
    - exact (proj1 (grid_pt_in_interval u v (S n) i ltac:(lra) ltac:(lia) ltac:(lia))).
    - exact (proj2 (grid_pt_in_interval u v (S n) i ltac:(lra) ltac:(lia) ltac:(lia))). }
  apply Qle_trans with (step * (inject_Z (Z.of_nat (S n)) * eta)).
  - apply qmult_le_compat_l; [ exact Hsum_bd | lra ].
  - assert (step * (inject_Z (Z.of_nat (S n)) * eta) == eta * (v - u)).
    { unfold step. pose proof (inject_Z_Sn_pos n). field; lra. }
    lra.
Qed.

(** ★★ THEOREM 3: FIRST FUNDAMENTAL THEOREM OF CALCULUS (Variable Upper Limit, 0 axioms):
    Let F_n(y) := integral_process f a y n. If f is uniformly continuous on [a,b]
    and a < x < b, then for every eps > 0 there exists delta > 0 such that for EVERY
    increment h with 0 < |h| < delta and a < x + h < b, eventually in n:
      |(F_n(x + h) - F_n(x)) - f(x) * h| < eps * |h|
    AND  |(F_n(x + h) - F_n(x)) / h - f(x)| < eps! *)
Theorem ftc_part1_variable_upper_limit : forall (f : Q -> Q) (a b x : Q),
  ucont_on f a b -> a < x -> x < b ->
  forall eps : Q, 0 < eps ->
  exists delta : Q, 0 < delta /\
  forall h : Q,
    a < x + h -> x + h < b ->
    0 < Qabs h -> Qabs h < delta ->
    exists N0 : nat, forall n : nat, (N0 <= n)%nat ->
      Qabs ((integral_process f a (x + h) n - integral_process f a x n) - f x * h) <
        eps * Qabs h /\
      Qabs ((integral_process f a (x + h) n - integral_process f a x n) / h - f x) < eps.
Proof.
  intros f a b x Hu Hax Hxb eps Heps.
  assert (Heps2 : 0 < eps * (1 # 2)) by lra.
  destruct Hu as [Hab_le Hmod_all].
  destruct (Hmod_all (eps * (1 # 2)) Heps2) as [delta [Hd Hmod]].
  exists delta. split; [ exact Hd | ].
  intros h Hxh_a Hxh_b Hh_pos Hh_lt.
  assert (Heps_h : 0 < (eps * (1 # 2)) * Qabs h)
    by (apply Qmult_lt_0_compat; assumption).
  assert (h < 0 \/ 0 < h) as [Hh_neg | Hh_gt0] by
    (destruct (Qlt_le_dec h 0); [ left; lra | right; destruct (Qeq_dec h 0) as [Hz | Hnz];
      [ rewrite (Qabs_wd _ _ Hz) in Hh_pos; assert (Qabs 0 == 0) by (vm_compute; reflexivity); lra | lra ] ]).
  - (* Negative step h < 0: [a, x] = [a, x+h] + [x+h, x] *)
    assert (Hxh_lt_x : x + h < x) by lra.
    pose proof (ucont_subinterval f a b a x (conj Hab_le Hmod_all)
                  ltac:(lra) ltac:(lra) ltac:(lra)) as Hu_ax.
    destruct (riemann_interval_additivity f a (x + h) x Hxh_a Hxh_lt_x Hu_ax
                ((eps * (1 # 2)) * Qabs h) Heps_h) as [N0 HN0].
    exists N0. intros n Hn.
    specialize (HN0 n Hn). unfold process_add in HN0.
    assert (Hclose : forall t, x + h <= t -> t <= x -> Qabs (f t - f x) < eps * (1 # 2)).
    { intros t Ht1 Ht2. apply Hmod; try lra.
      rewrite Qabs_neg in Hh_lt by lra.
      rewrite Qabs_neg by lra. lra. }
    pose proof (short_interval_mean_approx f a b (x + h) x x (eps * (1 # 2)) n
                  (conj Hab_le Hmod_all) ltac:(lra) Hxh_lt_x ltac:(lra) Heps2 Hclose) as Hmean.
    assert (Habs_h : Qabs h == - h) by (apply Qabs_neg; lra).
    assert (Hwidth : x - (x + h) == - h) by ring.
    assert (Hdecomp :
      (integral_process f a (x + h) n - integral_process f a x n) - f x * h ==
      - (integral_process f a x n -
         (integral_process f a (x + h) n + integral_process f (x + h) x n)) +
      - (integral_process f (x + h) x n - f x * (x - (x + h)))) by ring.
    assert (Hmain :
      Qabs ((integral_process f a (x + h) n - integral_process f a x n) - f x * h) <
        eps * Qabs h).
    { rewrite (Qabs_wd _ _ Hdecomp).
      apply Qle_lt_trans with
        (Qabs (integral_process f a x n -
               (integral_process f a (x + h) n + integral_process f (x + h) x n)) +
         Qabs (integral_process f (x + h) x n - f x * (x - (x + h)))).
      - apply Qle_trans with
          (Qabs (- (integral_process f a x n -
                    (integral_process f a (x + h) n + integral_process f (x + h) x n))) +
           Qabs (- (integral_process f (x + h) x n - f x * (x - (x + h)))));
          [ apply Qabs_triangle | rewrite !Qabs_opp; lra ].
      - nra. }
    split; [ exact Hmain | ].
    assert (Hquot :
      (integral_process f a (x + h) n - integral_process f a x n) / h - f x ==
      ((integral_process f a (x + h) n - integral_process f a x n) - f x * h) * / h)
      by (field; lra).
    rewrite (Qabs_wd _ _ Hquot), Qabs_Qmult.
    assert (Hinv : Qabs (/ h) == / Qabs h).
    { rewrite Habs_h.
      assert (/ h < 0).
      { assert (- (/ h) == / (- h)) by (field; lra).
        assert (0 < / (- h)) by (apply Qinv_lt_0_compat; lra). lra. }
      rewrite (Qabs_neg (/ h)) by lra. field; lra. }
    rewrite Hinv.
    apply Qmult_lt_l with (z := Qabs h); [ exact Hh_pos | ].
    assert (Qabs h * (Qabs ((integral_process f a (x + h) n - integral_process f a x n) - f x * h) * / Qabs h) ==
            Qabs ((integral_process f a (x + h) n - integral_process f a x n) - f x * h))
      by (field; lra).
    assert (Qabs h * eps == eps * Qabs h) by ring.
    lra.
  - (* Positive step h > 0: [a, x+h] = [a, x] + [x, x+h] *)
    assert (Hx_lt_xh : x < x + h) by lra.
    pose proof (ucont_subinterval f a b a (x + h) (conj Hab_le Hmod_all)
                  ltac:(lra) ltac:(lra) ltac:(lra)) as Hu_axh.
    destruct (riemann_interval_additivity f a x (x + h) Hax Hx_lt_xh Hu_axh
                ((eps * (1 # 2)) * Qabs h) Heps_h) as [N0 HN0].
    exists N0. intros n Hn.
    specialize (HN0 n Hn). unfold process_add in HN0.
    assert (Hclose : forall t, x <= t -> t <= x + h -> Qabs (f t - f x) < eps * (1 # 2)).
    { intros t Ht1 Ht2. apply Hmod; try lra.
      rewrite Qabs_pos in Hh_lt by lra.
      rewrite Qabs_pos by lra. lra. }
    pose proof (short_interval_mean_approx f a b x (x + h) x (eps * (1 # 2)) n
                  (conj Hab_le Hmod_all) ltac:(lra) Hx_lt_xh ltac:(lra) Heps2 Hclose) as Hmean.
    assert (Habs_h : Qabs h == h) by (apply Qabs_pos; lra).
    assert (Hwidth : (x + h) - x == h) by ring.
    assert (Hdecomp :
      (integral_process f a (x + h) n - integral_process f a x n) - f x * h ==
      (integral_process f a (x + h) n -
       (integral_process f a x n + integral_process f x (x + h) n)) +
      (integral_process f x (x + h) n - f x * ((x + h) - x))) by ring.
    assert (Hmain :
      Qabs ((integral_process f a (x + h) n - integral_process f a x n) - f x * h) <
        eps * Qabs h).
    { rewrite (Qabs_wd _ _ Hdecomp).
      apply Qle_lt_trans with
        (Qabs (integral_process f a (x + h) n -
               (integral_process f a x n + integral_process f x (x + h) n)) +
         Qabs (integral_process f x (x + h) n - f x * ((x + h) - x))).
      - apply Qabs_triangle.
      - nra. }
    split; [ exact Hmain | ].
    assert (Hquot :
      (integral_process f a (x + h) n - integral_process f a x n) / h - f x ==
      ((integral_process f a (x + h) n - integral_process f a x n) - f x * h) * / h)
      by (field; lra).
    rewrite (Qabs_wd _ _ Hquot), Qabs_Qmult.
    assert (Hinv : Qabs (/ h) == / Qabs h).
    { rewrite Habs_h. apply Qabs_pos, Qlt_le_weak, Qinv_lt_0_compat; lra. }
    rewrite Hinv.
    apply Qmult_lt_l with (z := Qabs h); [ exact Hh_pos | ].
    assert (Qabs h * (Qabs ((integral_process f a (x + h) n - integral_process f a x n) - f x * h) * / Qabs h) ==
            Qabs ((integral_process f a (x + h) n - integral_process f a x n) - f x * h))
      by (field; lra).
    assert (Qabs h * eps == eps * Qabs h) by ring.
    lra.
Qed.

(* ===================================================================== *)
(*  Part IV: Continuous 2D Fubini Theorem on [a,b] x [c,d] (Closing F-1!) *)
(* ===================================================================== *)

Definition ucont_2d_on (f : Q -> Q -> Q) (a b c d : Q) : Prop :=
  a <= b /\ c <= d /\
  forall eps : Q, 0 < eps ->
  exists delta : Q, 0 < delta /\
  forall x1 x2 y1 y2 : Q,
    a <= x1 -> x1 <= b -> a <= x2 -> x2 <= b ->
    c <= y1 -> y1 <= d -> c <= y2 -> y2 <= d ->
    Qabs (x1 - x2) < delta -> Qabs (y1 - y2) < delta ->
    Qabs (f x1 y1 - f x2 y2) < eps.

Lemma ucont_2d_proper_on : forall f a b c d x1 x2 y1 y2,
  ucont_2d_on f a b c d ->
  a <= x1 -> x1 <= b -> a <= x2 -> x2 <= b ->
  c <= y1 -> y1 <= d -> c <= y2 -> y2 <= d ->
  x1 == x2 -> y1 == y2 -> f x1 y1 == f x2 y2.
Proof.
  intros f a b c d x1 x2 y1 y2 [_ [_ Hu]]
         Hx1a Hx1b Hx2a Hx2b Hy1c Hy1d Hy2c Hy2d Hxx Hyy.
  destruct (Qeq_dec (f x1 y1) (f x2 y2)) as [Heq | Hne]; [ exact Heq | ].
  exfalso.
  assert (Hpos : 0 < Qabs (f x1 y1 - f x2 y2)).
  { assert (f x1 y1 - f x2 y2 < 0 \/ 0 < f x1 y1 - f x2 y2) as [Hn | Hp] by lra;
      [ rewrite Qabs_neg | rewrite Qabs_pos ]; lra. }
  assert (Heps : 0 < Qabs (f x1 y1 - f x2 y2) * (1 # 2)) by lra.
  destruct (Hu _ Heps) as [delta [Hd Hmod]].
  assert (Hx0 : Qabs (x1 - x2) < delta).
  { assert (x1 - x2 == 0) by lra. rewrite (Qabs_wd _ _ H).
    assert (Qabs 0 == 0) by (vm_compute; reflexivity). lra. }
  assert (Hy0 : Qabs (y1 - y2) < delta).
  { assert (y1 - y2 == 0) by lra. rewrite (Qabs_wd _ _ H).
    assert (Qabs 0 == 0) by (vm_compute; reflexivity). lra. }
  pose proof (Hmod x1 x2 y1 y2 Hx1a Hx1b Hx2a Hx2b Hy1c Hy1d Hy2c Hy2d Hx0 Hy0).
  lra.
Qed.

Lemma ucont_2d_slice_x : forall f a b c d y,
  ucont_2d_on f a b c d -> c <= y -> y <= d ->
  ucont_on (fun x => f x y) a b.
Proof.
  intros f a b c d y [Hab [Hcd Hu]] Hyc Hyd.
  split; [ exact Hab | ].
  intros eps Heps.
  destruct (Hu eps Heps) as [delta [Hd Hmod]].
  exists delta. split; [ exact Hd | ].
  intros x1 x2 Hx1a Hx1b Hx2a Hx2b Hdx.
  apply (Hmod x1 x2 y y Hx1a Hx1b Hx2a Hx2b Hyc Hyd Hyc Hyd Hdx).
  assert (y - y == 0) by ring. rewrite (Qabs_wd _ _ H).
  assert (Qabs 0 == 0) by (vm_compute; reflexivity). lra.
Qed.

Lemma ucont_2d_slice_y : forall f a b c d x,
  ucont_2d_on f a b c d -> a <= x -> x <= b ->
  ucont_on (fun y => f x y) c d.
Proof.
  intros f a b c d x [Hab [Hcd Hu]] Hxa Hxb.
  split; [ exact Hcd | ].
  intros eps Heps.
  destruct (Hu eps Heps) as [delta [Hd Hmod]].
  exists delta. split; [ exact Hd | ].
  intros y1 y2 Hy1c Hy1d Hy2c Hy2d Hdy.
  apply (Hmod x x y1 y2 Hxa Hxb Hxa Hxb Hy1c Hy1d Hy2c Hy2d); [ | exact Hdy ].
  assert (x - x == 0) by ring. rewrite (Qabs_wd _ _ H).
  assert (Qabs 0 == 0) by (vm_compute; reflexivity). lra.
Qed.

(** Asymmetric 2D Riemann / iterated integrals on (m+1) x (k+1) walk-point grids. *)
Definition grid_sample_2d (f : Q -> Q -> Q) (a b c d : Q) (m k : nat) : nat -> nat -> Q :=
  fun i j => f (walk_point a (integral_step a b m) i)
               (walk_point c (integral_step c d k) j).

Definition iter_xy_rect (f : Q -> Q -> Q) (a b c d : Q) (m k : nat) : Q :=
  iter_xy (grid_sample_2d f a b c d m k) (integral_step a b m) (integral_step c d k) (S m) (S k).

Definition iter_yx_rect (f : Q -> Q -> Q) (a b c d : Q) (m k : nat) : Q :=
  iter_yx (grid_sample_2d f a b c d m k) (integral_step a b m) (integral_step c d k) (S m) (S k).

Definition double_integral_process (f : Q -> Q -> Q) (a b c d : Q) : RealProcess :=
  fun n => iter_xy_rect f a b c d n n.

Definition iterated_yx_process (f : Q -> Q -> Q) (a b c d : Q) : RealProcess :=
  fun n => iter_yx_rect f a b c d n n.

(** iter_xy_rect IS literally the nested 1D integral_process! *)
Lemma iter_xy_rect_eq_nested_integral : forall f a b c d m k,
  iter_xy_rect f a b c d m k ==
  integral_process (fun x => integral_process (fun y => f x y) c d k) a b m.
Proof.
  intros f a b c d m k.
  unfold iter_xy_rect, iter_xy, grid_sample_2d, integral_process.
  rewrite riemann_sum_as_q_sum.
  assert (Heq :
    q_sum (fun i => integral_step c d k *
      q_sum (fun j => f (walk_point a (integral_step a b m) i)
                        (walk_point c (integral_step c d k) j)) (S k)) (S m) ==
    q_sum (fun i => riemann_sum (fun y => f (walk_point a (integral_step a b m) i) y)
                                c (integral_step c d k) (S k)) (S m)).
  { apply q_sum_ext_lt. intros i _. symmetry. apply riemann_sum_as_q_sum. }
  rewrite Heq. reflexivity.
Qed.

Lemma iter_yx_rect_eq_nested_integral : forall f a b c d m k,
  iter_yx_rect f a b c d m k ==
  integral_process (fun y => integral_process (fun x => f x y) a b m) c d k.
Proof.
  intros f a b c d m k.
  unfold iter_yx_rect, iter_yx, grid_sample_2d, integral_process.
  rewrite riemann_sum_as_q_sum.
  assert (Heq :
    q_sum (fun j => integral_step a b m *
      q_sum (fun i => f (walk_point a (integral_step a b m) i)
                        (walk_point c (integral_step c d k) j)) (S m)) (S k) ==
    q_sum (fun j => riemann_sum (fun x => f x (walk_point c (integral_step c d k) j))
                                a (integral_step a b m) (S m)) (S k)).
  { apply q_sum_ext_lt. intros j _. symmetry. apply riemann_sum_as_q_sum. }
  rewrite Heq. reflexivity.
Qed.

Lemma iter_xy_rect_swap : forall f a b c d m k,
  iter_xy_rect f a b c d m k == iter_yx_rect f a b c d m k.
Proof.
  intros f a b c d m k. apply fubini_iterated_eq.
Qed.

(** Pure grid-point 2D sum for clean algebraic refinement. *)
Definition rect_grid_sum (f : Q -> Q -> Q) (a b c d : Q) (M K : nat) : Q :=
  let sx := (b - a) / inject_Z (Z.of_nat M) in
  let sy := (d - c) / inject_Z (Z.of_nat K) in
  sx * sy * q_sum (fun i => q_sum (fun j => f (grid_pt a sx i) (grid_pt c sy j)) K) M.

Lemma iter_xy_rect_as_grid_sum : forall f a b c d m k,
  ucont_2d_on f a b c d ->
  iter_xy_rect f a b c d m k == rect_grid_sum f a b c d (S m) (S k).
Proof.
  intros f a b c d m k Hu.
  destruct Hu as [Hab [Hcd Hu']].
  unfold iter_xy_rect, iter_xy, grid_sample_2d, rect_grid_sum, integral_step.
  cbn zeta.
  set (sx := (b - a) / inject_Z (Z.of_nat (S m))).
  set (sy := (d - c) / inject_Z (Z.of_nat (S k))).
  rewrite q_sum_scale.
  assert (Hext :
    q_sum (fun i => q_sum (fun j => f (walk_point a sx i) (walk_point c sy j)) (S k)) (S m) ==
    q_sum (fun i => q_sum (fun j => f (grid_pt a sx i) (grid_pt c sy j)) (S k)) (S m)).
  { apply q_sum_ext_lt. intros i Hi.
    apply q_sum_ext_lt. intros j Hj.
    pose proof (walk_point_qeq a sx i) as Hwx. fold (grid_pt a sx i) in Hwx.
    pose proof (walk_point_qeq c sy j) as Hwy. fold (grid_pt c sy j) in Hwy.
    destruct (grid_pt_in_interval a b (S m) i Hab ltac:(lia) ltac:(lia)) as [Hx1 Hx2].
    fold sx in Hx1, Hx2.
    destruct (grid_pt_in_interval c d (S k) j Hcd ltac:(lia) ltac:(lia)) as [Hy1 Hy2].
    fold sy in Hy1, Hy2.
    apply (ucont_2d_proper_on f a b c d
             (walk_point a sx i) (grid_pt a sx i)
             (walk_point c sy j) (grid_pt c sy j)
             (conj Hab (conj Hcd Hu'))); lra. }
  unfold sx, sy in *.
  rewrite Hext. ring.
Qed.

(** 2D coarse-vs-fine error bound comparing M x K against (M*M') x (K*K')! *)
Lemma rect_grid_coarse_vs_fine : forall f a b c d eps delta (M M' K K' : nat),
  a < b -> c < d -> ucont_2d_on f a b c d ->
  0 < eps -> 0 < delta ->
  (forall x1 x2 y1 y2,
     a <= x1 -> x1 <= b -> a <= x2 -> x2 <= b ->
     c <= y1 -> y1 <= d -> c <= y2 -> y2 <= d ->
     Qabs (x1 - x2) < delta -> Qabs (y1 - y2) < delta ->
     Qabs (f x1 y1 - f x2 y2) < eps) ->
  (0 < M)%nat -> (0 < M')%nat -> (0 < K)%nat -> (0 < K')%nat ->
  (b - a) / inject_Z (Z.of_nat M) < delta ->
  (d - c) / inject_Z (Z.of_nat K) < delta ->
  Qabs (rect_grid_sum f a b c d M K - rect_grid_sum f a b c d (M * M') (K * K')) <=
    eps * ((b - a) * (d - c)).
Proof.
  intros f a b c d eps delta M M' K K' Hab Hcd Hu Heps Hd Hmod
         HM HM' HK HK' Hsx_lt Hsy_lt.
  unfold rect_grid_sum. cbn zeta.
  set (sx := (b - a) / inject_Z (Z.of_nat M)) in *.
  set (sy := (d - c) / inject_Z (Z.of_nat K)) in *.
  set (sxF := (b - a) / inject_Z (Z.of_nat (M * M'))).
  set (syF := (d - c) / inject_Z (Z.of_nat (K * K'))).
  assert (HMM' : (0 < M * M')%nat) by nia.
  assert (HKK' : (0 < K * K')%nat) by nia.
  pose proof (inject_Z_of_nat_pos M HM) as HMq.
  pose proof (inject_Z_of_nat_pos M' HM') as HM'q.
  pose proof (inject_Z_of_nat_pos K HK) as HKq.
  pose proof (inject_Z_of_nat_pos K' HK') as HK'q.
  pose proof (inject_Z_of_nat_pos (M * M') HMM') as HMM'q.
  pose proof (inject_Z_of_nat_pos (K * K') HKK') as HKK'q.
  assert (HsxF_pos : 0 < sxF)
    by (unfold sxF, Qdiv; apply Qmult_lt_0_compat; [ lra | apply Qinv_lt_0_compat; lra ]).
  assert (HsyF_pos : 0 < syF)
    by (unfold syF, Qdiv; apply Qmult_lt_0_compat; [ lra | apply Qinv_lt_0_compat; lra ]).
  assert (Hsx_rel : sx == sxF * inject_Z (Z.of_nat M'))
    by (unfold sx, sxF; rewrite inject_Z_of_nat_mul; field; split; lra).
  assert (Hsy_rel : sy == syF * inject_Z (Z.of_nat K'))
    by (unfold sy, syF; rewrite inject_Z_of_nat_mul; field; split; lra).
  (* Block-expand fine double sum into 4-fold sum over (i<M, u<M', j<K, v<K') *)
  assert (Hfine_4 :
    q_sum (fun r => q_sum (fun s => f (grid_pt a sxF r) (grid_pt c syF s)) (K * K')) (M * M') ==
    q_sum (fun i => q_sum (fun u => q_sum (fun j => q_sum (fun v =>
      f (grid_pt a sxF (i * M' + u)%nat) (grid_pt c syF (j * K' + v)%nat)) K') K) M') M).
  { rewrite (q_sum_blocks _ M M').
    apply q_sum_ext_lt. intros i _.
    apply q_sum_ext_lt. intros u _.
    apply q_sum_blocks. }
  assert (Hcoarse_4 :
    sx * sy * q_sum (fun i => q_sum (fun j => f (grid_pt a sx i) (grid_pt c sy j)) K) M ==
    sxF * syF * q_sum (fun i => q_sum (fun u : nat => q_sum (fun j => q_sum (fun v : nat =>
      f (grid_pt a sx i) (grid_pt c sy j)) K') K) M') M).
  { assert (H1 :
      q_sum (fun i => q_sum (fun u : nat => q_sum (fun j => q_sum (fun v : nat =>
        f (grid_pt a sx i) (grid_pt c sy j)) K') K) M') M ==
      inject_Z (Z.of_nat M') * (inject_Z (Z.of_nat K') *
        q_sum (fun i => q_sum (fun j => f (grid_pt a sx i) (grid_pt c sy j)) K) M)).
    { transitivity (q_sum (fun i => inject_Z (Z.of_nat M') *
        (inject_Z (Z.of_nat K') * q_sum (fun j => f (grid_pt a sx i) (grid_pt c sy j)) K)) M).
      - apply q_sum_ext_lt. intros i _.
        rewrite q_sum_const_val.
        assert (H2 : q_sum (fun j => q_sum (fun _ : nat => f (grid_pt a sx i) (grid_pt c sy j)) K') K ==
                     inject_Z (Z.of_nat K') * q_sum (fun j => f (grid_pt a sx i) (grid_pt c sy j)) K).
        { rewrite <- q_sum_scale. apply q_sum_ext_lt. intros j _. apply q_sum_const_val. }
        rewrite H2. reflexivity.
      - rewrite !q_sum_scale. ring. }
    rewrite H1, Hsx_rel, Hsy_rel. ring. }
  assert (Hdiff_4 :
    sx * sy * q_sum (fun i => q_sum (fun j => f (grid_pt a sx i) (grid_pt c sy j)) K) M -
    sxF * syF * q_sum (fun r => q_sum (fun s => f (grid_pt a sxF r) (grid_pt c syF s)) (K * K')) (M * M') ==
    (sxF * syF) * q_sum (fun i => q_sum (fun u => q_sum (fun j => q_sum (fun v =>
      f (grid_pt a sx i) (grid_pt c sy j) -
      f (grid_pt a sxF (i * M' + u)%nat) (grid_pt c syF (j * K' + v)%nat)) K') K) M') M).
  { rewrite Hcoarse_4, Hfine_4.
    assert (Hm4 :
      q_sum (fun i => q_sum (fun u => q_sum (fun j => q_sum (fun v =>
        f (grid_pt a sx i) (grid_pt c sy j)) K') K) M') M -
      q_sum (fun i => q_sum (fun u => q_sum (fun j => q_sum (fun v =>
        f (grid_pt a sxF (i * M' + u)%nat) (grid_pt c syF (j * K' + v)%nat)) K') K) M') M ==
      q_sum (fun i => q_sum (fun u => q_sum (fun j => q_sum (fun v =>
        f (grid_pt a sx i) (grid_pt c sy j) -
        f (grid_pt a sxF (i * M' + u)%nat) (grid_pt c syF (j * K' + v)%nat)) K') K) M') M).
    { rewrite <- q_sum_minus. apply q_sum_ext_lt; intros i _.
      rewrite <- q_sum_minus. apply q_sum_ext_lt; intros u _.
      rewrite <- q_sum_minus. apply q_sum_ext_lt; intros j _.
      symmetry. apply q_sum_minus. }
    rewrite <- Hm4. ring. }
  rewrite (Qabs_wd _ _ Hdiff_4), Qabs_Qmult.
  assert (0 < sxF * syF) by (apply Qmult_lt_0_compat; assumption).
  rewrite (Qabs_pos (sxF * syF)) by lra.
  assert (Hbd_4 :
    Qabs (q_sum (fun i => q_sum (fun u => q_sum (fun j => q_sum (fun v =>
      f (grid_pt a sx i) (grid_pt c sy j) -
      f (grid_pt a sxF (i * M' + u)%nat) (grid_pt c syF (j * K' + v)%nat)) K') K) M') M) <=
    inject_Z (Z.of_nat M) * (inject_Z (Z.of_nat M') *
      (inject_Z (Z.of_nat K) * (inject_Z (Z.of_nat K') * eps)))).
  { apply q_sum_abs_bound;
      [ repeat apply Qmult_le_0_compat; try apply inject_Z_of_nat_nonneg; lra | ].
    intros i Hi.
    apply q_sum_abs_bound;
      [ repeat apply Qmult_le_0_compat; try apply inject_Z_of_nat_nonneg; lra | ].
    intros u Hu_lt.
    apply q_sum_abs_bound;
      [ repeat apply Qmult_le_0_compat; try apply inject_Z_of_nat_nonneg; lra | ].
    intros j Hj.
    apply q_sum_abs_bound; [ lra | ].
    intros v Hv_lt.
    apply Qlt_le_weak, Hmod.
    - exact (proj1 (grid_pt_in_interval a b M i ltac:(lra) HM ltac:(lia))).
    - exact (proj2 (grid_pt_in_interval a b M i ltac:(lra) HM ltac:(lia))).
    - exact (proj1 (grid_pt_in_interval a b (M * M') (i * M' + u) ltac:(lra) HMM' ltac:(nia))).
    - exact (proj2 (grid_pt_in_interval a b (M * M') (i * M' + u) ltac:(lra) HMM' ltac:(nia))).
    - exact (proj1 (grid_pt_in_interval c d K j ltac:(lra) HK ltac:(lia))).
    - exact (proj2 (grid_pt_in_interval c d K j ltac:(lra) HK ltac:(lia))).
    - exact (proj1 (grid_pt_in_interval c d (K * K') (j * K' + v) ltac:(lra) HKK' ltac:(nia))).
    - exact (proj2 (grid_pt_in_interval c d (K * K') (j * K' + v) ltac:(lra) HKK' ltac:(nia))).
    - pose proof (coarse_fine_pt_diff a b M M' i u HM HM') as Hdx.
      fold sx sxF in Hdx.
      rewrite (Qabs_wd _ _ Hdx), Qabs_opp, Qabs_Qmult.
      rewrite (Qabs_pos (inject_Z (Z.of_nat u))) by apply inject_Z_of_nat_nonneg.
      rewrite (Qabs_pos sxF) by lra.
      assert (HuM' : inject_Z (Z.of_nat u) < inject_Z (Z.of_nat M')).
      { assert (Hz : (Z.of_nat u < Z.of_nat M')%Z) by lia.
        revert Hz. generalize (Z.of_nat u) (Z.of_nat M'); intros x0 y0 Hxy; unfold Qlt, inject_Z; simpl; lia. }
      assert (inject_Z (Z.of_nat u) * sxF < inject_Z (Z.of_nat M') * sxF)
        by (apply Qmult_lt_compat_r; assumption).
      lra.
    - pose proof (coarse_fine_pt_diff c d K K' j v HK HK') as Hdy.
      fold sy syF in Hdy.
      rewrite (Qabs_wd _ _ Hdy), Qabs_opp, Qabs_Qmult.
      rewrite (Qabs_pos (inject_Z (Z.of_nat v))) by apply inject_Z_of_nat_nonneg.
      rewrite (Qabs_pos syF) by lra.
      assert (HvK' : inject_Z (Z.of_nat v) < inject_Z (Z.of_nat K')).
      { assert (Hz : (Z.of_nat v < Z.of_nat K')%Z) by lia.
        revert Hz. generalize (Z.of_nat v) (Z.of_nat K'); intros x0 y0 Hxy; unfold Qlt, inject_Z; simpl; lia. }
      assert (inject_Z (Z.of_nat v) * syF < inject_Z (Z.of_nat K') * syF)
        by (apply Qmult_lt_compat_r; assumption).
      lra. }
  apply Qle_trans with
    ((sxF * syF) * (inject_Z (Z.of_nat M) * (inject_Z (Z.of_nat M') *
      (inject_Z (Z.of_nat K) * (inject_Z (Z.of_nat K') * eps))))).
  - apply qmult_le_compat_l; [ exact Hbd_4 | lra ].
  - assert (Heq :
      (sxF * syF) * (inject_Z (Z.of_nat M) * (inject_Z (Z.of_nat M') *
        (inject_Z (Z.of_nat K) * (inject_Z (Z.of_nat K') * eps)))) ==
      eps * ((b - a) * (d - c))).
    { unfold sxF, syF. rewrite !inject_Z_of_nat_mul. field; repeat split; lra. }
    lra.
Qed.

(** ★★ THEOREM 4A: Joint 2D Cauchy Convergence & Order-Swap Theorem (Decoupled Grids!):
    For ANY independent refinement stages m, m', k, k' >= N0,
      |iter_xy_rect f a b c d m k - iter_yx_rect f a b c d m' k'| < eps! *)
Theorem fubini_2d_joint_cauchy : forall (f : Q -> Q -> Q) (a b c d : Q),
  a < b -> c < d -> ucont_2d_on f a b c d ->
  forall eps : Q, 0 < eps ->
  exists N0 : nat, forall m m' k k' : nat,
    (N0 <= m)%nat -> (N0 <= m')%nat -> (N0 <= k)%nat -> (N0 <= k')%nat ->
    Qabs (iter_xy_rect f a b c d m k - iter_yx_rect f a b c d m' k') < eps.
Proof.
  intros f a b c d Hab Hcd Hu eps Heps.
  set (area := (b - a) * (d - c)).
  assert (Harea : 0 < area) by (unfold area; apply Qmult_lt_0_compat; lra).
  set (eps1 := eps / (3 * area)).
  assert (Heps1 : 0 < eps1).
  { unfold eps1, Qdiv. apply Qmult_lt_0_compat; [ lra | apply Qinv_lt_0_compat; lra ]. }
  destruct Hu as [Hab_le [Hcd_le Hmod_all]].
  destruct (Hmod_all eps1 Heps1) as [delta [Hd Hmod]].
  destruct (integral_step_eventually_small a b delta Hab Hd) as [Nx HNx].
  destruct (integral_step_eventually_small c d delta Hcd Hd) as [Ny HNy].
  exists (Nat.max Nx Ny).
  intros m m' k k' Hm Hm' Hk Hk'.
  rewrite <- (iter_xy_rect_swap f a b c d m' k').
  rewrite (iter_xy_rect_as_grid_sum f a b c d m k (conj Hab_le (conj Hcd_le Hmod_all))).
  rewrite (iter_xy_rect_as_grid_sum f a b c d m' k' (conj Hab_le (conj Hcd_le Hmod_all))).
  pose proof (HNx m ltac:(lia)) as Hxm.
  pose proof (HNx m' ltac:(lia)) as Hxm'.
  pose proof (HNy k ltac:(lia)) as Hyk.
  pose proof (HNy k' ltac:(lia)) as Hyk'.
  unfold integral_step in Hxm, Hxm', Hyk, Hyk'.
  pose proof (rect_grid_coarse_vs_fine f a b c d eps1 delta (S m) (S m') (S k) (S k')
                Hab Hcd (conj Hab_le (conj Hcd_le Hmod_all)) Heps1 Hd Hmod
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hxm Hyk) as H1.
  pose proof (rect_grid_coarse_vs_fine f a b c d eps1 delta (S m') (S m) (S k') (S k)
                Hab Hcd (conj Hab_le (conj Hcd_le Hmod_all)) Heps1 Hd Hmod
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hxm' Hyk') as H2.
  replace (S m' * S m)%nat with (S m * S m')%nat in H2 by lia.
  replace (S k' * S k)%nat with (S k * S k')%nat in H2 by lia.
  set (g1 := rect_grid_sum f a b c d (S m) (S k)) in *.
  set (g2 := rect_grid_sum f a b c d (S m') (S k')) in *.
  set (g12 := rect_grid_sum f a b c d (S m * S m') (S k * S k')) in *.
  assert (Htri : Qabs (g1 - g2) <= Qabs (g1 - g12) + Qabs (g2 - g12)).
  { assert (Hdec : g1 - g2 == (g1 - g12) + - (g2 - g12)) by ring.
    rewrite (Qabs_wd _ _ Hdec).
    apply Qle_trans with (Qabs (g1 - g12) + Qabs (- (g2 - g12)));
      [ apply Qabs_triangle | rewrite Qabs_opp; lra ]. }
  assert (H2eps : 2 * (eps1 * ((b - a) * (d - c))) == (2 # 3) * eps).
  { unfold eps1, area in *. field; lra. }
  lra.
Qed.

(** ★★ THEOREM 4B: CONTINUOUS 2D FUBINI CAPSTONE (CLOSING OPEN PROBLEM F-1, 0 axioms!):
    For every uniformly continuous f on [a,b] x [c,d] (a < b, c < d):
    (1) every 1D x-slice and y-slice is Riemann integrable (Cauchy process),
    (2) the double integral process is Cauchy,
    (3) the swapped iterated process is Cauchy, and
    (4) both iterated processes are process-equivalent (in fact pointwise equal at
        every stage AND jointly Cauchy across independent x/y refinement stages)! *)
Theorem continuous_fubini_process_theorem : forall (f : Q -> Q -> Q) (a b c d : Q),
  a < b -> c < d -> ucont_2d_on f a b c d ->
  (forall y, c <= y -> y <= d -> is_Cauchy (integral_process (fun x => f x y) a b)) /\
  (forall x, a <= x -> x <= b -> is_Cauchy (integral_process (fun y => f x y) c d)) /\
  is_Cauchy (double_integral_process f a b c d) /\
  is_Cauchy (iterated_yx_process f a b c d) /\
  double_integral_process f a b c d ~~ iterated_yx_process f a b c d.
Proof.
  intros f a b c d Hab Hcd Hu.
  split; [ | split; [ | split; [ | split ] ] ].
  - intros y Hyc Hyd.
    apply ucont_riemann_integrable; [ exact Hab | ].
    exact (ucont_2d_slice_x f a b c d y Hu Hyc Hyd).
  - intros x Hxa Hxb.
    apply ucont_riemann_integrable; [ exact Hcd | ].
    exact (ucont_2d_slice_y f a b c d x Hu Hxa Hxb).
  - intros eps Heps.
    destruct (fubini_2d_joint_cauchy f a b c d Hab Hcd Hu eps Heps) as [N0 HN0].
    exists N0. intros m n Hm Hn.
    unfold double_integral_process.
    rewrite (iter_xy_rect_swap f a b c d n n).
    apply HN0; assumption.
  - intros eps Heps.
    destruct (fubini_2d_joint_cauchy f a b c d Hab Hcd Hu eps Heps) as [N0 HN0].
    exists N0. intros m n Hm Hn.
    unfold iterated_yx_process.
    rewrite <- (iter_xy_rect_swap f a b c d m m).
    apply HN0; assumption.
  - intros eps Heps. exists 0%nat. intros n _.
    unfold double_integral_process, iterated_yx_process.
    assert (Heq : iter_xy_rect f a b c d n n - iter_yx_rect f a b c d n n == 0).
    { rewrite iter_xy_rect_swap. ring. }
    rewrite (Qabs_wd _ _ Heq).
    assert (Qabs 0 == 0) by (vm_compute; reflexivity).
    lra.
Qed.

