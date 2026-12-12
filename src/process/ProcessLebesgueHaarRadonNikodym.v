(** * ProcessLebesgueHaarRadonNikodym.v — Vector Space & Completeness of L1On,
      Embedding of Uniformly Continuous Functions (Lebesgue = Riemann),
      True Beppo Levi Monotone Convergence, Multiscale Haar Wavelet System,
      and Constructive Martingale Radon-Nikodym Theorem over Q
      (Part VI, chapters 3, 4, 5 & Part VII, chapter 4)

    Elements: finite step lists [StepIntegral.StepFun], seam-free dyadic step
              functions [dyadic_sf], stages of [L1On a b], Haar wavelets
              [haar_step_fun k], and dyadic cell masses [dm_mass mu n i].
    Roles:    [dyadic_sf] = role-exact multiscale partition engine without
              boundary double-counting; [ucont_to_l1_on] = role-canonical
              embedding C_unif([a,b]) -> L1On a b; [haar_step_fun] =
              role-multiscale orthogonal basis of L^2([0,1]) without N-rebuild;
              [rn_derivative] = role-Radon-Nikodym density d(mu)/d(lambda).
    Rules:    zero-width seam cancellation makes dyadic step functions exact
              pointwise indicators of half-open cells [l_i, r_i) (closed at b)
              with zero norm overhead; uniform continuity => L1-Cauchy dyadic
              stages whose L1 integral agrees with Riemann; nonnegativity of
              monotone increments turns ||F_m - F_k||_1 into I(F_m) - I(F_k)
              (Beppo Levi iff, 0 axioms), while countable rational point-sets
              vanish in L1On; local Haar butterfly (a^2+b^2)/2 = ((a+b)/2)^2 +
              ((a-b)/2)^2 gives exact Parseval, uniform/L2/L1 Haar convergence,
              and martingale Radon-Nikodym recovery under Cauchy Renyi energy.

    STATUS: 139 Qed (+ 6 Defined), 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Qminmax List Lqa Lia ZArith PeanoNat Bool.
Import ListNotations.
From ToS Require analysis.StepIntegral.
From ToS Require Import RiemannIntegration.
From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessArithmetic.
From ToS Require Import process.ProcessIntegral.
From ToS Require Import process.ProcessSimple.
From ToS Require Import process.ProcessMCT.
From ToS Require process.ProcessLebesgue.
From ToS Require Import process.ProcessRationalsNull.
From ToS Require Import process.ProcessL1Integrable.
From ToS Require Import process.ProcessL2CauchySchwarz.
From ToS Require Import process.ProcessRiemannComplete.

Open Scope Q_scope.

(* ===================================================================== *)
(*  PART I: VECTOR SPACE & REGULAR RIESZ-FISCHER COMPLETENESS OF L1On,   *)
(*          DYADIC SEAM-FREE PARTITION ENGINE, AND C_unif([a,b]) -> L1On *)
(* ===================================================================== *)

(* ---- Section 1A: Vector Space Operations & Congruence on L1On a b ---- *)

Lemma SI_norm_scale_any : forall (c : Q) (h : SI.StepFun),
  SI.step_fun_norm (SI.step_fun_scale c h) == Qabs c * SI.step_fun_norm h.
Proof.
  intros c h. induction h as [| s r IH].
  - rewrite !SI_norm_nil. ring.
  - change (SI.step_fun_scale c (s :: r)) with
      (SI.mkStep (c * SI.step_val s) (SI.step_left s) (SI.step_right s)
                 (SI.step_valid s) :: SI.step_fun_scale c r).
    rewrite !SI_norm_cons, IH. cbn [SI.step_val SI.step_left SI.step_right].
    rewrite Qabs_Qmult. ring.
Qed.

Lemma l1_close_add : forall a b f1 g1 f2 g2 e1 e2,
  l1_close a b f1 g1 e1 -> l1_close a b f2 g2 e2 ->
  l1_close a b (f1 ++ f2) (g1 ++ g2) (e1 + e2).
Proof.
  intros a b f1 g1 f2 g2 e1 e2 [h1 [Hi1 [He1 Hn1]]] [h2 [Hi2 [He2 Hn2]]].
  exists (h1 ++ h2). split; [apply inside_app; assumption |]. split.
  - intro x. rewrite !step_eval_app, He1, He2. ring.
  - rewrite SI_norm_app. lra.
Qed.

Lemma l1_close_scale : forall a b c f g eps,
  0 < eps ->
  l1_close a b f g (eps / (Qabs c + 1)) ->
  l1_close a b (SI.step_fun_scale c f) (SI.step_fun_scale c g) eps.
Proof.
  intros a b c f g eps Heps [h [Hi [He Hn]]].
  exists (SI.step_fun_scale c h).
  split; [apply inside_scale; exact Hi |]. split.
  - intro x. rewrite !step_eval_scale, He. ring.
  - rewrite SI_norm_scale_any.
    pose proof (Qabs_nonneg c) as Hc.
    pose proof (SI.norm_nonneg h) as Hnh.
    assert (H1 : (Qabs c + 1) * SI.step_fun_norm h <
                 (Qabs c + 1) * (eps / (Qabs c + 1))).
    { apply Qmult_lt_l; [lra | exact Hn]. }
    assert (H2 : (Qabs c + 1) * (eps / (Qabs c + 1)) == eps) by (field; lra).
    nra.
Qed.

Definition l1_on_add {a b : Q} (F G : L1On a b) : L1On a b.
Proof.
  refine (mkL1On a b (fun n => on_seq F n ++ on_seq G n)
                     (fun n => inside_app a b _ _ (on_inside F n) (on_inside G n)) _).
  intros eps Heps.
  assert (He2 : 0 < eps * (1#2)) by lra.
  destruct (on_cauchy F (eps * (1#2)) He2) as [N1 HN1].
  destruct (on_cauchy G (eps * (1#2)) He2) as [N2 HN2].
  exists (Nat.max N1 N2). intros m n Hm Hn.
  apply l1_close_le with (eps * (1#2) + eps * (1#2)); [| lra].
  apply l1_close_add; [apply HN1; lia | apply HN2; lia].
Defined.

Definition l1_on_scale {a b : Q} (c : Q) (F : L1On a b) : L1On a b.
Proof.
  refine (mkL1On a b (fun n => SI.step_fun_scale c (on_seq F n))
                     (fun n => inside_scale a b c _ (on_inside F n)) _).
  intros eps Heps.
  pose proof (Qabs_nonneg c) as Hc.
  assert (Hed : 0 < eps / (Qabs c + 1)) by (apply Qlt_shift_div_l; lra).
  destruct (on_cauchy F _ Hed) as [N HN].
  exists N. intros m n Hm Hn.
  apply l1_close_scale; [exact Heps | apply HN; assumption].
Defined.

Definition l1_on_sub {a b : Q} (F G : L1On a b) : L1On a b :=
  l1_on_add F (l1_on_scale (-(1)) G).

Theorem on_integral_add : forall a b (F G : L1On a b),
  on_integral (l1_on_add F G) ~~ process_add (on_integral F) (on_integral G).
Proof.
  intros a b F G eps Heps. exists 0%nat. intros n _.
  unfold on_integral, l1_on_add, process_add; cbn [on_seq].
  rewrite SI.integral_app.
  assert (E : SI.step_fun_integral (on_seq F n) + SI.step_fun_integral (on_seq G n) -
              (SI.step_fun_integral (on_seq F n) + SI.step_fun_integral (on_seq G n)) == 0)
    by ring.
  rewrite (Qabs_wd _ _ E). change (Qabs 0) with 0. exact Heps.
Qed.

Theorem on_integral_scale : forall a b (c : Q) (F : L1On a b),
  on_integral (l1_on_scale c F) ~~ process_scale c (on_integral F).
Proof.
  intros a b c F eps Heps. exists 0%nat. intros n _.
  unfold on_integral, l1_on_scale, process_scale; cbn [on_seq].
  rewrite step_fun_integral_scale.
  assert (E : c * SI.step_fun_integral (on_seq F n) -
              c * SI.step_fun_integral (on_seq F n) == 0) by ring.
  rewrite (Qabs_wd _ _ E). change (Qabs 0) with 0. exact Heps.
Qed.

Theorem l1_on_add_compat : forall a b (F1 F2 G1 G2 : L1On a b),
  l1_on_equiv F1 F2 -> l1_on_equiv G1 G2 ->
  l1_on_equiv (l1_on_add F1 G1) (l1_on_add F2 G2).
Proof.
  intros a b F1 F2 G1 G2 HF HG eps Heps.
  assert (He2 : 0 < eps * (1#2)) by lra.
  destruct (HF (eps * (1#2)) He2) as [N1 HN1].
  destruct (HG (eps * (1#2)) He2) as [N2 HN2].
  exists (Nat.max N1 N2). intros n Hn.
  apply l1_close_le with (eps * (1#2) + eps * (1#2)); [| lra].
  apply l1_close_add; [apply HN1; lia | apply HN2; lia].
Qed.

Theorem l1_on_scale_compat : forall a b (c : Q) (F1 F2 : L1On a b),
  l1_on_equiv F1 F2 ->
  l1_on_equiv (l1_on_scale c F1) (l1_on_scale c F2).
Proof.
  intros a b c F1 F2 HF eps Heps.
  pose proof (Qabs_nonneg c) as Hc.
  assert (Hed : 0 < eps / (Qabs c + 1)) by (apply Qlt_shift_div_l; lra).
  destruct (HF _ Hed) as [N HN].
  exists N. intros n Hn.
  apply l1_close_scale; [exact Heps | apply HN; exact Hn].
Qed.

(* Regular Riesz-Fischer completeness of L1On a b (0 axioms, diagonal construction) *)
Fixpoint qpow2_inv (n : nat) : Q :=
  match n with
  | 0%nat => 1
  | S k => (1#2) * qpow2_inv k
  end.

Lemma qpow2_inv_pos : forall n : nat, 0 < qpow2_inv n.
Proof. induction n as [|k IH]; simpl; lra. Qed.

Lemma qpow2_inv_nonneg : forall n : nat, 0 <= qpow2_inv n.
Proof. intro n. apply Qlt_le_weak, qpow2_inv_pos. Qed.

Lemma qpow2_inv_mono : forall m n : nat, (m <= n)%nat -> qpow2_inv n <= qpow2_inv m.
Proof.
  intros m n Hmn. replace n with (m + (n - m))%nat by lia.
  generalize (n - m)%nat as d; intro d; induction d as [|d IH].
  - rewrite Nat.add_0_r; lra.
  - rewrite Nat.add_succ_r; simpl; pose proof (qpow2_inv_pos (m + d)); lra.
Qed.

Lemma qpow2_inv_eq_half_pow : forall n : nat, qpow2_inv n == half_pow n.
Proof.
  induction n as [|k IH]; simpl; [reflexivity | rewrite IH; ring].
Qed.

Lemma qpow2_inv_small : forall eps : Q, 0 < eps ->
  exists N : nat, forall n : nat, (N <= n)%nat -> qpow2_inv n < eps.
Proof.
  intros eps Heps.
  destruct (half_pow_small eps Heps) as [N HN].
  exists N. intros n Hn. rewrite qpow2_inv_eq_half_pow. exact (HN n Hn).
Qed.

(** Regular L1On sequence: each F_k has internal rate 2^-m + 2^-n and mutual
    Cauchy rate ||F_j - F_k||_1 < 2^-j + 2^-k + 2^-n at stage n.
    Then the diagonal D_n := on_seq (F_n) n is in L1On a b and F_k -> D! *)
Definition reg_l1_seq_cauchy (a b : Q) (Fs : nat -> L1On a b) : Prop :=
  (forall k m n : nat,
     l1_close a b (on_seq (Fs k) m) (on_seq (Fs k) n) (qpow2_inv m + qpow2_inv n)) /\
  (forall j k n : nat,
     l1_close a b (on_seq (Fs j) n) (on_seq (Fs k) n)
                  (qpow2_inv j + qpow2_inv k + qpow2_inv n)).

Definition l1_on_diag_limit {a b : Q} (Fs : nat -> L1On a b)
  (Hreg : reg_l1_seq_cauchy a b Fs) : L1On a b.
Proof.
  refine (mkL1On a b (fun n => on_seq (Fs n) n)
                     (fun n => on_inside (Fs n) n) _).
  intros eps Heps.
  destruct Hreg as [Hin Hmut].
  destruct (qpow2_inv_small (eps * (1#5)) ltac:(lra)) as [N HN].
  exists N. intros m n Hm Hn.
  apply l1_close_le with
    ((qpow2_inv m + qpow2_inv n + qpow2_inv m) + (qpow2_inv m + qpow2_inv n)).
  - apply l1_close_trans with (on_seq (Fs n) m).
    + exact (Hmut m n m).
    + exact (Hin n m n).
  - pose proof (HN m Hm); pose proof (HN n Hn); lra.
Defined.

(** ★★ RIESZ-FISCHER COMPLETENESS OF L1On (0 AXIOMS):
       Every regular Cauchy sequence in L1On converges to its diagonal limit
       both in L1-distance and in integral! *)
Theorem l1_on_riesz_fischer_complete : forall a b (Fs : nat -> L1On a b)
  (Hreg : reg_l1_seq_cauchy a b Fs),
  a < b ->
  (forall eps : Q, 0 < eps ->
     exists K : nat, forall k : nat, (K <= k)%nat ->
       exists N : nat, forall n : nat, (N <= n)%nat ->
         l1_close a b (on_seq (Fs k) n) (on_seq (l1_on_diag_limit Fs Hreg) n) eps) /\
  (forall eps : Q, 0 < eps ->
     exists K : nat, forall k : nat, (K <= k)%nat ->
       exists N : nat, forall n : nat, (N <= n)%nat ->
         Qabs (on_integral (Fs k) n - on_integral (l1_on_diag_limit Fs Hreg) n) < eps).
Proof.
  intros a b Fs Hreg Hab.
  assert (Hlim : forall eps : Q, 0 < eps ->
     exists K : nat, forall k : nat, (K <= k)%nat ->
       exists N : nat, forall n : nat, (N <= n)%nat ->
         l1_close a b (on_seq (Fs k) n) (on_seq (l1_on_diag_limit Fs Hreg) n) eps).
  { intros eps Heps.
    destruct (qpow2_inv_small (eps * (1#3)) ltac:(lra)) as [K HK].
    exists K. intros k Hk.
    exists K. intros n Hn.
    unfold l1_on_diag_limit; cbn [on_seq].
    apply l1_close_le with (qpow2_inv k + qpow2_inv n + qpow2_inv n).
    - exact (proj2 Hreg k n n).
    - pose proof (HK k Hk); pose proof (HK n Hn); lra. }
  split; [exact Hlim |].
  intros eps Heps.
  destruct (Hlim eps Heps) as [K HK].
  exists K. intros k Hk.
  destruct (HK k Hk) as [N HN].
  exists N. intros n Hn.
  apply (l1_close_integral a b _ _ eps Hab (on_inside (Fs k) n)
           (on_inside (l1_on_diag_limit Fs Hreg) n) (HN n Hn)).
Qed.

(* ---- Section 1B: Seam-Free Dyadic Step-Function Engine on [a, b] ---- *)

Fixpoint dpow2 (n : nat) : nat :=
  match n with
  | 0%nat => 1%nat
  | S k => (2 * dpow2 k)%nat
  end.

Lemma dpow2_pos : forall n : nat, (0 < dpow2 n)%nat.
Proof. induction n as [|k IH]; simpl; lia. Qed.

Lemma dpow2_Q_inv : forall n : nat,
  inject_Z (Z.of_nat (dpow2 n)) * qpow2_inv n == 1.
Proof.
  induction n as [|k IH]; simpl.
  - change (inject_Z 1) with 1; ring.
  - replace (dpow2 k + (dpow2 k + 0))%nat with (2 * dpow2 k)%nat by lia.
    rewrite Nat2Z.inj_mul, inject_Z_mult.
    change (inject_Z (Z.of_nat 2)) with 2.
    transitivity (inject_Z (Z.of_nat (dpow2 k)) * qpow2_inv k); [ring | exact IH].
Qed.

Definition d_step_len (a b : Q) (n : nat) : Q := (b - a) * qpow2_inv n.

Definition d_pt (a b : Q) (n i : nat) : Q :=
  a + inject_Z (Z.of_nat i) * d_step_len a b n.

Lemma d_step_len_nonneg : forall a b n, a <= b -> 0 <= d_step_len a b n.
Proof.
  intros a b n Hab. unfold d_step_len.
  pose proof (qpow2_inv_pos n); nra.
Qed.

Lemma d_pt_0 : forall a b n, d_pt a b n 0 == a.
Proof. intros a b n. unfold d_pt. change (inject_Z 0) with 0. ring. Qed.

Lemma d_pt_top : forall a b n, d_pt a b n (dpow2 n) == b.
Proof.
  intros a b n. unfold d_pt, d_step_len.
  transitivity (a + (b - a) * (inject_Z (Z.of_nat (dpow2 n)) * qpow2_inv n)).
  - ring.
  - rewrite dpow2_Q_inv. ring.
Qed.

Lemma d_pt_mono : forall a b n i j,
  a <= b -> (i <= j)%nat -> d_pt a b n i <= d_pt a b n j.
Proof.
  intros a b n i j Hab Hij. unfold d_pt.
  pose proof (d_step_len_nonneg a b n Hab) as Hs.
  pose proof (inject_Z_of_nat_le i j Hij) as Hij'.
  nra.
Qed.

Lemma d_pt_succ : forall a b n i,
  d_pt a b n (S i) == d_pt a b n i + d_step_len a b n.
Proof.
  intros a b n i. unfold d_pt.
  replace (S i) with (i + 1)%nat by lia.
  rewrite inject_Z_of_nat_add. change (inject_Z (Z.of_nat 1)) with 1. ring.
Qed.

Lemma d_pt_in_seg : forall a b n i,
  a <= b -> (i <= dpow2 n)%nat -> a <= d_pt a b n i /\ d_pt a b n i <= b.
Proof.
  intros a b n i Hab Hi.
  pose proof (d_pt_0 a b n) as H0.
  pose proof (d_pt_top a b n) as Ht.
  pose proof (d_pt_mono a b n 0 i Hab ltac:(lia)) as Hlo.
  pose proof (d_pt_mono a b n i (dpow2 n) Hab Hi) as Hhi.
  split; lra.
Qed.

Lemma d_pt_double : forall a b n i,
  d_pt a b (S n) (2 * i)%nat == d_pt a b n i.
Proof.
  intros a b n i. unfold d_pt, d_step_len. cbn [qpow2_inv].
  rewrite inject_Z_of_nat_mul. change (inject_Z (Z.of_nat 2)) with 2. ring.
Qed.

(** Single seam-corrected dyadic cell:
    - for i < 2^n - 1: [v on [pt i, pt (S i)]; -v on [pt (S i), pt (S i)]]
      (exact half-open indicator v * 1_{[pt i, pt (S i))}(x)!)
    - for i = 2^n - 1: [v on [pt i, pt (S i)]]
      (exact closed indicator v * 1_{[pt (N-1), pt N]}(x)!) *)
Definition d_cell_steps (a b : Q) (Hab : a <= b) (n i : nat) (v : Q) : SI.StepFun :=
  let l := d_pt a b n i in
  let r := d_pt a b n (S i) in
  let Hlr : l <= r := d_pt_mono a b n i (S i) Hab (Nat.le_succ_diag_r i) in
  if (S i <? dpow2 n)%nat
  then [SI.mkStep v l r Hlr; SI.mkStep (- v) r r (Qle_refl r)]
  else [SI.mkStep v l r Hlr].

Fixpoint dyadic_sf_aux (a b : Q) (Hab : a <= b) (n : nat) (vals : nat -> Q) (m : nat)
  : SI.StepFun :=
  match m with
  | 0%nat => []
  | S i => dyadic_sf_aux a b Hab n vals i ++ d_cell_steps a b Hab n i (vals i)
  end.

Definition dyadic_sf (a b : Q) (Hab : a <= b) (n : nat) (vals : nat -> Q) : SI.StepFun :=
  dyadic_sf_aux a b Hab n vals (dpow2 n).

Lemma d_cell_inside : forall a b (Hab : a <= b) n i v,
  (i < dpow2 n)%nat -> inside a b (d_cell_steps a b Hab n i v).
Proof.
  intros a b Hab n i v Hi. unfold d_cell_steps; cbv zeta.
  destruct (d_pt_in_seg a b n i Hab ltac:(lia)) as [Hl1 Hl2].
  destruct (d_pt_in_seg a b n (S i) Hab ltac:(lia)) as [Hr1 Hr2].
  destruct (S i <? dpow2 n)%nat.
  - constructor; [simpl; split; lra | constructor; [simpl; split; lra | constructor]].
  - constructor; [simpl; split; lra | constructor].
Qed.

Lemma dyadic_sf_inside : forall a b (Hab : a <= b) n vals,
  inside a b (dyadic_sf a b Hab n vals).
Proof.
  intros a b Hab n vals. unfold dyadic_sf.
  assert (H : forall m, (m <= dpow2 n)%nat -> inside a b (dyadic_sf_aux a b Hab n vals m)).
  { induction m as [|i IH]; intro Hm; simpl; [constructor |].
    apply inside_app; [apply IH; lia | apply d_cell_inside; lia]. }
  apply H, Nat.le_refl.
Qed.

Lemma d_cell_integral : forall a b (Hab : a <= b) n i v,
  SI.step_fun_integral (d_cell_steps a b Hab n i v) == v * d_step_len a b n.
Proof.
  intros a b Hab n i v. unfold d_cell_steps; cbv zeta.
  pose proof (d_pt_succ a b n i) as Hs.
  destruct (S i <? dpow2 n)%nat; cbn [SI.step_fun_integral]; unfold SI.step_integral;
    cbn [SI.step_val SI.step_left SI.step_right]; rewrite Hs; ring.
Qed.

Lemma d_cell_norm : forall a b (Hab : a <= b) n i v,
  SI.step_fun_norm (d_cell_steps a b Hab n i v) == Qabs v * d_step_len a b n.
Proof.
  intros a b Hab n i v. unfold d_cell_steps; cbv zeta.
  pose proof (d_pt_succ a b n i) as Hs.
  destruct (S i <? dpow2 n)%nat.
  - rewrite !SI_norm_cons, SI_norm_nil; cbn [SI.step_val SI.step_left SI.step_right].
    rewrite Qabs_opp, Hs; ring.
  - rewrite SI_norm_cons, SI_norm_nil; cbn [SI.step_val SI.step_left SI.step_right].
    rewrite Hs; ring.
Qed.

Lemma dyadic_sf_integral : forall a b (Hab : a <= b) n vals,
  SI.step_fun_integral (dyadic_sf a b Hab n vals) ==
  d_step_len a b n * q_sum vals (dpow2 n).
Proof.
  intros a b Hab n vals. unfold dyadic_sf.
  induction (dpow2 n) as [|m IH]; cbn [dyadic_sf_aux q_sum].
  - change (SI.step_fun_integral []) with 0; ring.
  - rewrite SI.integral_app, IH, d_cell_integral. ring.
Qed.

Lemma dyadic_sf_norm : forall a b (Hab : a <= b) n vals,
  SI.step_fun_norm (dyadic_sf a b Hab n vals) ==
  d_step_len a b n * q_sum (fun i => Qabs (vals i)) (dpow2 n).
Proof.
  intros a b Hab n vals. unfold dyadic_sf.
  induction (dpow2 n) as [|m IH]; cbn [dyadic_sf_aux q_sum].
  - rewrite SI_norm_nil; ring.
  - rewrite SI_norm_app, IH, d_cell_norm. ring.
Qed.

(* Pointwise evaluation of d_cell_steps and prefix dyadic_sf_aux *)
Lemma d_cell_eval_half_open : forall a b (Hab : a <= b) n i v x,
  (S i < dpow2 n)%nat ->
  step_eval (d_cell_steps a b Hab n i v) x ==
  (if Qle_bool (d_pt a b n i) x && negb (Qle_bool (d_pt a b n (S i)) x) then v else 0).
Proof.
  intros a b Hab n i v x Hlt.
  unfold d_cell_steps; cbv zeta.
  assert (Hltb : (S i <? dpow2 n)%nat = true) by (apply Nat.ltb_lt; exact Hlt).
  rewrite Hltb. cbn [step_eval SI.step_val SI.step_left SI.step_right].
  pose proof (d_pt_mono a b n i (S i) Hab (Nat.le_succ_diag_r i)) as Hlr.
  set (l := d_pt a b n i) in *; set (r := d_pt a b n (S i)) in *.
  unfold indicator.
  destruct (Qle_bool l x) eqn:Elx; destruct (Qle_bool x r) eqn:Exr;
  destruct (Qle_bool r x) eqn:Erx; simpl; try ring.
  - (* Elx = true, Exr = false, Erx = false: ~ x <= r and ~ r <= x *)
    exfalso.
    assert (~ x <= r) by (rewrite <- Qle_bool_iff, Exr; discriminate).
    assert (~ r <= x) by (rewrite <- Qle_bool_iff, Erx; discriminate).
    lra.
  - (* Elx = false, Exr = true, Erx = true: x < l <= r <= x *)
    exfalso. apply Qle_bool_iff in Erx.
    assert (~ l <= x) by (rewrite <- Qle_bool_iff, Elx; discriminate).
    lra.
Qed.

Lemma d_cell_eval_last : forall a b (Hab : a <= b) n i v x,
  S i = dpow2 n ->
  step_eval (d_cell_steps a b Hab n i v) x ==
  v * indicator (d_pt a b n i) (d_pt a b n (S i)) x.
Proof.
  intros a b Hab n i v x Heq.
  unfold d_cell_steps; cbv zeta.
  assert (Hltb : (S i <? dpow2 n)%nat = false) by (apply Nat.ltb_ge; lia).
  rewrite Hltb; cbn [step_eval SI.step_val SI.step_left SI.step_right]; ring.
Qed.

(** Key pointwise linearity & modulus of dyadic_sf!
    Notice d_cell_eval_half_open and d_cell_eval_last show each cell is v_i * chi_i(x)
    where chi_0(x), ..., chi_{2^n - 1}(x) are PAIRWISE DISJOINT 0/1 indicators whose
    sum is indicator a b x! Let's formalize chi_cell directly — 10 lines! *)
Definition chi_dcell (a b : Q) (n i : nat) (x : Q) : Q :=
  if (S i <? dpow2 n)%nat
  then (if Qle_bool (d_pt a b n i) x && negb (Qle_bool (d_pt a b n (S i)) x) then 1 else 0)
  else indicator (d_pt a b n i) (d_pt a b n (S i)) x.

Lemma d_cell_eval_chi : forall a b (Hab : a <= b) n i v x,
  (i < dpow2 n)%nat ->
  step_eval (d_cell_steps a b Hab n i v) x == v * chi_dcell a b n i x.
Proof.
  intros a b Hab n i v x Hi. unfold chi_dcell.
  destruct (S i <? dpow2 n)%nat eqn:E.
  - apply Nat.ltb_lt in E. rewrite (d_cell_eval_half_open a b Hab n i v x E).
    destruct (Qle_bool (d_pt a b n i) x && negb (Qle_bool (d_pt a b n (S i)) x)); ring.
  - apply Nat.ltb_ge in E. assert (Heq : S i = dpow2 n) by lia.
    exact (d_cell_eval_last a b Hab n i v x Heq).
Qed.

Lemma dyadic_sf_eval_sum : forall a b (Hab : a <= b) n vals x,
  step_eval (dyadic_sf a b Hab n vals) x ==
  q_sum (fun i => vals i * chi_dcell a b n i x) (dpow2 n).
Proof.
  intros a b Hab n vals x. unfold dyadic_sf.
  assert (H : forall m, (m <= dpow2 n)%nat ->
    step_eval (dyadic_sf_aux a b Hab n vals m) x ==
    q_sum (fun i => vals i * chi_dcell a b n i x) m).
  { induction m as [|i IH]; intro Hm; cbn [dyadic_sf_aux q_sum].
    - reflexivity.
    - rewrite step_eval_app, (IH ltac:(lia)), (d_cell_eval_chi a b Hab n i (vals i) x ltac:(lia)).
      reflexivity. }
  apply H, Nat.le_refl.
Qed.

(** Algebraic Linearity of dyadic_sf (valid for ALL x : Q!) *)
Lemma dyadic_sf_eval_ext : forall a b (Hab : a <= b) n u v x,
  (forall i, (i < dpow2 n)%nat -> u i == v i) ->
  step_eval (dyadic_sf a b Hab n u) x == step_eval (dyadic_sf a b Hab n v) x.
Proof.
  intros a b Hab n u v x Huv. rewrite !dyadic_sf_eval_sum.
  apply q_sum_ext_lt. intros i Hi. rewrite (Huv i Hi). reflexivity.
Qed.

Lemma dyadic_sf_eval_add : forall a b (Hab : a <= b) n u v x,
  step_eval (dyadic_sf a b Hab n (fun i => u i + v i)) x ==
  step_eval (dyadic_sf a b Hab n u) x + step_eval (dyadic_sf a b Hab n v) x.
Proof.
  intros a b Hab n u v x. rewrite !dyadic_sf_eval_sum.
  transitivity (q_sum (fun i => u i * chi_dcell a b n i x + v i * chi_dcell a b n i x) (dpow2 n)).
  - apply q_sum_ext_lt; intros i _; ring.
  - clear; induction (dpow2 n) as [|m IH]; cbn [q_sum]; [ring | rewrite IH; ring].
Qed.

Lemma dyadic_sf_eval_sub : forall a b (Hab : a <= b) n u v x,
  step_eval (dyadic_sf a b Hab n (fun i => u i - v i)) x ==
  step_eval (dyadic_sf a b Hab n u) x - step_eval (dyadic_sf a b Hab n v) x.
Proof.
  intros a b Hab n u v x. rewrite !dyadic_sf_eval_sum, <- q_sum_minus.
  apply q_sum_ext_lt; intros i _; ring.
Qed.

(** One-scale exact prolongation: cell i at level n splits into 2*i and 2*i+1 at level S n! *)
Lemma chi_dcell_split : forall a b (Hab : a <= b) n i x,
  (i < dpow2 n)%nat ->
  chi_dcell a b n i x ==
  chi_dcell a b (S n) (2 * i)%nat x + chi_dcell a b (S n) (2 * i + 1)%nat x.
Proof.
  intros a b Hab n i x Hi.
  unfold chi_dcell.
  assert (Hfirst : (S (2 * i) <? dpow2 (S n))%nat = true)
    by (cbn [dpow2]; apply Nat.ltb_lt; lia).
  rewrite Hfirst.
  assert (Hlast_same : (S i <? dpow2 n)%nat = (S (2 * i + 1) <? dpow2 (S n))%nat).
  { cbn [dpow2]. destruct (S i <? dpow2 n)%nat eqn:E1.
    - apply Nat.ltb_lt in E1; symmetry; apply Nat.ltb_lt; lia.
    - apply Nat.ltb_ge in E1; symmetry; apply Nat.ltb_ge; lia. }
  rewrite <- Hlast_same.
  assert (Hp0 : d_pt a b (S n) (2 * i)%nat == d_pt a b n i) by apply d_pt_double.
  assert (Hp2 : d_pt a b (S n) (S (2 * i + 1))%nat == d_pt a b n (S i)).
  { replace (S (2 * i + 1))%nat with (2 * S i)%nat by lia. apply d_pt_double. }
  assert (Hm_le1 : d_pt a b (S n) (2 * i)%nat <= d_pt a b (S n) (S (2 * i))%nat)
    by (apply d_pt_mono; [exact Hab | lia]).
  assert (Hm_le2 : d_pt a b (S n) (S (2 * i))%nat <= d_pt a b (S n) (S (2 * i + 1))%nat)
    by (apply d_pt_mono; [exact Hab | lia]).
  replace (2 * i + 1)%nat with (S (2 * i))%nat in * by lia.
  assert (Hqb_wd : forall u v y, u == v -> Qle_bool u y = Qle_bool v y).
  { intros u v y Huv; apply Bool.eq_true_iff_eq; rewrite !Qle_bool_iff, Huv; reflexivity. }
  assert (Hqb_wd_r : forall y u v, u == v -> Qle_bool y u = Qle_bool y v).
  { intros y u v Huv; apply Bool.eq_true_iff_eq; rewrite !Qle_bool_iff, Huv; reflexivity. }
  rewrite (Hqb_wd _ _ x Hp0).
  set (l := d_pt a b n i) in *; set (m := d_pt a b (S n) (S (2 * i))) in *;
  set (r := d_pt a b n (S i)) in *.
  assert (Hlm : l <= m) by lra.
  assert (Hmr : m <= r) by lra.
  destruct (S i <? dpow2 n)%nat.
  - (* Both children are half-open: [l, m) + [m, r) == [l, r) *)
    rewrite (Hqb_wd _ _ x Hp2).
    destruct (Qle_bool l x) eqn:El; destruct (Qle_bool m x) eqn:Em;
    destruct (Qle_bool r x) eqn:Er; simpl; try ring.
    + (* l <= x, x < m, r <= x: impossible since m <= r *)
      exfalso; apply Qle_bool_iff in Er.
      assert (~ m <= x) by (rewrite <- Qle_bool_iff, Em; discriminate); lra.
    + (* x < l, m <= x, x < r: impossible since l <= m *)
      exfalso; apply Qle_bool_iff in Em.
      assert (~ l <= x) by (rewrite <- Qle_bool_iff, El; discriminate); lra.
  - (* Right child is closed: [l, m) + [m, r] == [l, r] *)
    unfold indicator.
    rewrite (Hqb_wd_r x _ _ Hp2).
    destruct (Qle_bool l x) eqn:El; destruct (Qle_bool m x) eqn:Em;
    destruct (Qle_bool x r) eqn:Exr; simpl; try ring.
    + (* El = true, Em = false, Exr = false: x < m <= r < x *)
      exfalso.
      assert (~ m <= x) by (rewrite <- Qle_bool_iff, Em; discriminate).
      assert (~ x <= r) by (rewrite <- Qle_bool_iff, Exr; discriminate).
      lra.
    + (* El = false, Em = true, Exr = true: x < l <= m <= x *)
      exfalso; apply Qle_bool_iff in Em.
      assert (~ l <= x) by (rewrite <- Qle_bool_iff, El; discriminate); lra.
Qed.

Lemma q_sum_pairs : forall (g : nat -> Q) (M : nat),
  q_sum g (2 * M) == q_sum (fun i => g (2 * i)%nat + g (2 * i + 1)%nat) M.
Proof.
  intros g M. induction M as [|m IH]; cbn [q_sum].
  - replace (2 * 0)%nat with 0%nat by lia; reflexivity.
  - replace (2 * S m)%nat with (S (S (2 * m))) by lia.
    cbn [q_sum]. rewrite <- IH.
    replace (2 * m + 1)%nat with (S (2 * m)) by lia. ring.
Qed.

(** Prolonging vals from scale n to S n via Nat.div2 leaves step_eval IDENTICAL! *)
Theorem dyadic_sf_prolong1 : forall a b (Hab : a <= b) n vals x,
  step_eval (dyadic_sf a b Hab n vals) x ==
  step_eval (dyadic_sf a b Hab (S n) (fun j => vals (Nat.div2 j))) x.
Proof.
  intros a b Hab n vals x.
  rewrite !dyadic_sf_eval_sum.
  change (dpow2 (S n)) with (2 * dpow2 n)%nat.
  rewrite q_sum_pairs.
  apply q_sum_ext_lt. intros i Hi.
  rewrite (chi_dcell_split a b Hab n i x Hi).
  assert (Hd0 : Nat.div2 (2 * i) = i) by apply Nat.div2_double.
  assert (Hd1 : Nat.div2 (2 * i + 1) = i)
    by (replace (2 * i + 1)%nat with (S (2 * i)) by lia; apply Nat.div2_succ_double).
  rewrite Hd0, Hd1. ring.
Qed.

Fixpoint div_pow2 (d j : nat) : nat :=
  match d with
  | 0%nat => j
  | S k => div_pow2 k (Nat.div2 j)
  end.

Theorem dyadic_sf_prolong : forall a b (Hab : a <= b) n d vals x,
  step_eval (dyadic_sf a b Hab n vals) x ==
  step_eval (dyadic_sf a b Hab (n + d) (fun j => vals (div_pow2 d j))) x.
Proof.
  intros a b Hab n d vals x.
  induction d as [|d IH].
  - rewrite Nat.add_0_r; reflexivity.
  - rewrite Nat.add_succ_r; cbn [div_pow2].
    rewrite IH. apply dyadic_sf_prolong1.
Qed.

Lemma dpow2_add : forall n d : nat, dpow2 (n + d) = (dpow2 n * dpow2 d)%nat.
Proof.
  intros n d; induction d as [|d IH].
  - rewrite Nat.add_0_r; cbn [dpow2]; lia.
  - rewrite Nat.add_succ_r; cbn [dpow2]; rewrite IH; lia.
Qed.

Lemma div_pow2_mul_bounds : forall d j : nat,
  (div_pow2 d j * dpow2 d <= j)%nat /\ (j < S (div_pow2 d j) * dpow2 d)%nat.
Proof.
  induction d as [|d IH]; intro j.
  - cbn [div_pow2 dpow2]; lia.
  - cbn [div_pow2 dpow2].
    destruct (IH (Nat.div2 j)) as [Hlo Hhi].
    pose proof (Nat.div2_odd j) as Hodd.
    destruct (Nat.odd j); simpl in Hodd; nia.
Qed.

Lemma div_pow2_bound : forall d n j,
  (j < dpow2 (n + d))%nat -> (div_pow2 d j < dpow2 n)%nat.
Proof.
  intros d n j Hj.
  rewrite dpow2_add in Hj.
  pose proof (proj1 (div_pow2_mul_bounds d j)) as Hlo.
  pose proof (dpow2_pos d) as Hp.
  nia.
Qed.

Lemma dpow2_step_len_prolong : forall a b n d,
  inject_Z (Z.of_nat (dpow2 d)) * d_step_len a b (n + d) == d_step_len a b n.
Proof.
  intros a b n d. induction d as [|d IH].
  - rewrite Nat.add_0_r; cbn [dpow2]; change (inject_Z (Z.of_nat 1)) with 1; ring.
  - rewrite Nat.add_succ_r; unfold d_step_len at 1; cbn [dpow2 qpow2_inv].
    replace (dpow2 d + (dpow2 d + 0))%nat with (2 * dpow2 d)%nat by lia.
    rewrite inject_Z_of_nat_mul; change (inject_Z (Z.of_nat 2)) with 2.
    transitivity (inject_Z (Z.of_nat (dpow2 d)) * d_step_len a b (n + d)).
    + unfold d_step_len; ring.
    + exact IH.
Qed.

Lemma d_pt_prolong_le_step : forall a b (Hab : a <= b) n d j,
  0 <= d_pt a b (n + d) j - d_pt a b n (div_pow2 d j) /\
  d_pt a b (n + d) j - d_pt a b n (div_pow2 d j) <= d_step_len a b n.
Proof.
  intros a b Hab n d j.
  destruct (div_pow2_mul_bounds d j) as [Hlo Hhi].
  assert (Hhi_le : (j <= div_pow2 d j * dpow2 d + dpow2 d)%nat) by lia.
  pose proof (inject_Z_of_nat_le _ _ Hlo) as Hqlo.
  pose proof (inject_Z_of_nat_le _ _ Hhi_le) as Hqhi.
  rewrite inject_Z_of_nat_add, inject_Z_of_nat_mul in Hqhi.
  rewrite inject_Z_of_nat_mul in Hqlo.
  pose proof (d_step_len_nonneg a b (n + d) Hab) as Hs.
  pose proof (dpow2_step_len_prolong a b n d) as Hpr.
  unfold d_pt.
  rewrite <- Hpr.
  split; nra.
Qed.

(** Disjointness & exact evaluation of chi_dcell *)
Lemma chi_dcell_01 : forall a b n i x,
  chi_dcell a b n i x == 0 \/ chi_dcell a b n i x == 1.
Proof.
  intros a b n i x. unfold chi_dcell, indicator.
  destruct (S i <? dpow2 n)%nat.
  - destruct (Qle_bool (d_pt a b n i) x && negb (Qle_bool (d_pt a b n (S i)) x));
      [right | left]; reflexivity.
  - destruct (Qle_bool (d_pt a b n i) x && Qle_bool x (d_pt a b n (S i)));
      [right | left]; reflexivity.
Qed.

Lemma chi_dcell_1_interval : forall a b n i x,
  (i < dpow2 n)%nat ->
  chi_dcell a b n i x == 1 ->
  ((S i < dpow2 n)%nat /\ d_pt a b n i <= x /\ x < d_pt a b n (S i)) \/
  (S i = dpow2 n /\ d_pt a b n i <= x /\ x <= d_pt a b n (S i)).
Proof.
  intros a b n i x Hi H1. unfold chi_dcell in H1.
  destruct (S i <? dpow2 n)%nat eqn:E.
  - apply Nat.ltb_lt in E. left; split; [exact E |].
    destruct (Qle_bool (d_pt a b n i) x) eqn:El;
    destruct (Qle_bool (d_pt a b n (S i)) x) eqn:Er; simpl in H1; try lra.
    apply Qle_bool_iff in El.
    assert (Hn : ~ d_pt a b n (S i) <= x)
      by (rewrite <- Qle_bool_iff, Er; discriminate).
    split; lra.
  - apply Nat.ltb_ge in E. right; split; [lia |].
    unfold indicator in H1.
    destruct (Qle_bool (d_pt a b n i) x) eqn:El;
    destruct (Qle_bool x (d_pt a b n (S i))) eqn:Er; simpl in H1; try lra.
    apply Qle_bool_iff in El; apply Qle_bool_iff in Er; split; assumption.
Qed.

Lemma chi_dcell_disjoint : forall a b (Hab : a <= b) n i i' x,
  (i < dpow2 n)%nat -> (i' < dpow2 n)%nat -> i <> i' ->
  chi_dcell a b n i x * chi_dcell a b n i' x == 0.
Proof.
  intros a b Hab n i i' x Hi Hi' Hne.
  destruct (chi_dcell_01 a b n i x) as [Hz | Ho]; [rewrite Hz; ring |].
  destruct (chi_dcell_01 a b n i' x) as [Hz' | Ho']; [rewrite Hz'; ring |].
  exfalso.
  destruct (chi_dcell_1_interval a b n i x Hi Ho) as [[Hsi [Hli Hri]] | [Hsi [Hli Hri]]];
  destruct (chi_dcell_1_interval a b n i' x Hi' Ho') as [[Hsi' [Hli' Hri']] | [Hsi' [Hli' Hri']]].
  - assert (i < i' \/ i' < i)%nat as [Hlt | Hlt] by lia.
    + pose proof (d_pt_mono a b n (S i) i' Hab ltac:(lia)); lra.
    + pose proof (d_pt_mono a b n (S i') i Hab ltac:(lia)); lra.
  - assert (S i <= i')%nat by lia.
    pose proof (d_pt_mono a b n (S i) i' Hab ltac:(lia)); lra.
  - assert (S i' <= i)%nat by lia.
    pose proof (d_pt_mono a b n (S i') i Hab ltac:(lia)); lra.
  - lia.
Qed.

Lemma chi_dcell_at_d_pt : forall a b n i j,
  a < b -> (i < dpow2 n)%nat -> (j < dpow2 n)%nat ->
  chi_dcell a b n i (d_pt a b n j) == (if Nat.eqb i j then 1 else 0).
Proof.
  intros a b n i j Hab Hi Hj.
  assert (Hab_le : a <= b) by lra.
  assert (Hs_pos : 0 < d_step_len a b n)
    by (unfold d_step_len; pose proof (qpow2_inv_pos n); nra).
  destruct (Nat.eqb i j) eqn:Eij.
  - apply Nat.eqb_eq in Eij; subst i.
    unfold chi_dcell.
    pose proof (d_pt_succ a b n j) as Hsucc.
    assert (Hlt : d_pt a b n j < d_pt a b n (S j)) by lra.
    assert (El : Qle_bool (d_pt a b n j) (d_pt a b n j) = true)
      by (apply Qle_bool_iff; lra).
    destruct (S j <? dpow2 n)%nat.
    + assert (Er : Qle_bool (d_pt a b n (S j)) (d_pt a b n j) = false)
        by (destruct (Qle_bool (d_pt a b n (S j)) (d_pt a b n j)) eqn:E;
            [apply Qle_bool_iff in E; lra | reflexivity]).
      rewrite El, Er; reflexivity.
    + unfold indicator.
      assert (Er : Qle_bool (d_pt a b n j) (d_pt a b n (S j)) = true)
        by (apply Qle_bool_iff; lra).
      rewrite El, Er; reflexivity.
  - apply Nat.eqb_neq in Eij.
    destruct (chi_dcell_01 a b n i (d_pt a b n j)) as [Hz | Ho]; [exact Hz | exfalso].
    destruct (chi_dcell_1_interval a b n i (d_pt a b n j) Hi Ho)
      as [[Hsi [Hli Hri]] | [Hsi [Hli Hri]]].
    + assert (i < j \/ j < i)%nat as [Hlt | Hlt] by lia.
      * pose proof (d_pt_mono a b n (S i) j Hab_le ltac:(lia)); lra.
      * pose proof (d_pt_mono a b n (S j) i Hab_le ltac:(lia)).
        pose proof (d_pt_succ a b n j); lra.
    + assert (j < i)%nat by lia.
      pose proof (d_pt_mono a b n (S j) i Hab_le ltac:(lia)).
      pose proof (d_pt_succ a b n j); lra.
Qed.

Theorem dyadic_sf_eval_at_d_pt : forall a b (Hab_le : a <= b) n vals j,
  a < b -> (j < dpow2 n)%nat ->
  step_eval (dyadic_sf a b Hab_le n vals) (d_pt a b n j) == vals j.
Proof.
  intros a b Hab_le n vals j Hab Hj.
  rewrite dyadic_sf_eval_sum.
  assert (Hext : q_sum (fun i => vals i * chi_dcell a b n i (d_pt a b n j)) (dpow2 n) ==
                 q_sum (fun i => if Nat.eqb i j then vals j else 0) (dpow2 n)).
  { apply q_sum_ext_lt. intros i Hi.
    rewrite (chi_dcell_at_d_pt a b n i j Hab Hi Hj).
    destruct (Nat.eqb i j) eqn:E; [apply Nat.eqb_eq in E; subst; ring | ring]. }
  rewrite Hext.
  assert (Hpick : forall M, (j < M)%nat ->
    q_sum (fun i => if Nat.eqb i j then vals j else 0) M == vals j).
  { induction M as [|m IHM]; intro Hjm; [lia |].
    cbn [q_sum]. destruct (Nat.eqb m j) eqn:Emj.
    - apply Nat.eqb_eq in Emj; subst m.
      assert (Hz : q_sum (fun i => if Nat.eqb i j then vals j else 0) j == 0).
      { transitivity (q_sum (fun _ => 0) j).
        - apply q_sum_ext_lt; intros i Hi.
          replace (Nat.eqb i j) with false by (symmetry; apply Nat.eqb_neq; lia); reflexivity.
        - rewrite q_sum_const_val; ring. }
      rewrite Hz; ring.
    - apply Nat.eqb_neq in Emj. rewrite (IHM ltac:(lia)); ring. }
  apply Hpick, Hj.
Qed.

Lemma dyadic_sf_eval_mono_vals : forall a b (Hab_le : a <= b) n u v,
  a < b ->
  (forall x, step_eval (dyadic_sf a b Hab_le n u) x <=
             step_eval (dyadic_sf a b Hab_le n v) x) ->
  forall j, (j < dpow2 n)%nat -> u j <= v j.
Proof.
  intros a b Hab_le n u v Hab Hle j Hj.
  pose proof (Hle (d_pt a b n j)) as Hpt.
  rewrite !(dyadic_sf_eval_at_d_pt a b Hab_le n _ j Hab Hj) in Hpt.
  exact Hpt.
Qed.

(* ---- Section 1C: Embedding C_unif([a,b]) -> L1On a b & Lebesgue = Riemann ---- *)

Definition ucont_dyadic_stage (f : Q -> Q) (a b : Q) (Hab_le : a <= b) (n : nat)
  : SI.StepFun :=
  dyadic_sf a b Hab_le n (fun i => f (d_pt a b n i)).

Lemma ucont_dyadic_stage_cauchy : forall (f : Q -> Q) (a b : Q) (Hab : a < b),
  ucont_on f a b ->
  forall eps : Q, 0 < eps ->
  exists N : nat, forall m n : nat, (N <= m)%nat -> (N <= n)%nat ->
    l1_close a b (ucont_dyadic_stage f a b (Qlt_le_weak a b Hab) m)
                 (ucont_dyadic_stage f a b (Qlt_le_weak a b Hab) n) eps.
Proof.
  intros f a b Hab [_ Hu] eps Heps.
  set (Hab_le := Qlt_le_weak a b Hab).
  assert (Hba : 0 < b - a) by lra.
  set (eps1 := eps / (2 * (b - a))).
  assert (Heps1 : 0 < eps1)
    by (unfold eps1, Qdiv; apply Qmult_lt_0_compat; [lra | apply Qinv_lt_0_compat; lra]).
  destruct (Hu eps1 Heps1) as [delta [Hdelta Hmod]].
  assert (Hdel_sc : 0 < delta / (b - a))
    by (unfold Qdiv; apply Qmult_lt_0_compat; [lra | apply Qinv_lt_0_compat; lra]).
  destruct (qpow2_inv_small (delta / (b - a)) Hdel_sc) as [N HN].
  exists N.
  assert (Hord : forall m n, (N <= n)%nat -> (n <= m)%nat ->
    l1_close a b (ucont_dyadic_stage f a b Hab_le m)
                 (ucont_dyadic_stage f a b Hab_le n) eps).
  { intros m n Hn Hnm.
    set (d := (m - n)%nat).
    assert (Hm_eq : m = (n + d)%nat) by lia.
    exists (dyadic_sf a b Hab_le (n + d)
              (fun j => f (d_pt a b (n + d) j) - f (d_pt a b n (div_pow2 d j)))).
    split; [apply dyadic_sf_inside |]. split.
    - intro x. unfold ucont_dyadic_stage. rewrite Hm_eq.
      rewrite dyadic_sf_eval_sub.
      pose proof (dyadic_sf_prolong a b Hab_le n d (fun i => f (d_pt a b n i)) x) as Hpr.
      cbv beta in Hpr. lra.
    - rewrite dyadic_sf_norm.
      assert (Hstep_lt : d_step_len a b n < delta).
      { unfold d_step_len. pose proof (HN n Hn) as Hq.
        assert (H1 : (b - a) * qpow2_inv n < (b - a) * (delta / (b - a)))
          by (apply Qmult_lt_l; [exact Hba | exact Hq]).
        assert (H2 : (b - a) * (delta / (b - a)) == delta) by (field; lra).
        lra. }
      assert (Hsum_le :
        q_sum (fun j => Qabs (f (d_pt a b (n + d) j) - f (d_pt a b n (div_pow2 d j))))
              (dpow2 (n + d)) <=
        q_sum (fun _ => eps1) (dpow2 (n + d))).
      { apply q_sum_le_lt. intros j Hj.
        apply Qlt_le_weak, Hmod.
        - exact (proj1 (d_pt_in_seg a b (n + d) j Hab_le ltac:(lia))).
        - exact (proj2 (d_pt_in_seg a b (n + d) j Hab_le ltac:(lia))).
        - pose proof (div_pow2_bound d n j Hj) as Hdb.
          exact (proj1 (d_pt_in_seg a b n (div_pow2 d j) Hab_le ltac:(lia))).
        - pose proof (div_pow2_bound d n j Hj) as Hdb.
          exact (proj2 (d_pt_in_seg a b n (div_pow2 d j) Hab_le ltac:(lia))).
        - destruct (d_pt_prolong_le_step a b Hab_le n d j) as [Hlo Hhi].
          rewrite Qabs_pos by lra. lra. }
      rewrite q_sum_const_val in Hsum_le.
      pose proof (d_step_len_nonneg a b (n + d) Hab_le) as Hs_nn.
      assert (Hprod :
        d_step_len a b (n + d) *
        q_sum (fun j => Qabs (f (d_pt a b (n + d) j) - f (d_pt a b n (div_pow2 d j))))
              (dpow2 (n + d)) <=
        d_step_len a b (n + d) * (inject_Z (Z.of_nat (dpow2 (n + d))) * eps1))
        by (apply qmult_le_compat_l; assumption).
      assert (Hsimp :
        d_step_len a b (n + d) * (inject_Z (Z.of_nat (dpow2 (n + d))) * eps1) ==
        (b - a) * eps1).
      { unfold d_step_len.
        transitivity ((b - a) * eps1 * (inject_Z (Z.of_nat (dpow2 (n + d))) * qpow2_inv (n + d)));
          [ring | rewrite dpow2_Q_inv; ring]. }
      assert (Heps_half : (b - a) * eps1 == eps * (1#2)) by (unfold eps1; field; lra).
      lra. }
  intros m n Hm Hn.
  destruct (Nat.le_ge_cases n m) as [Hle | Hge].
  - apply Hord; assumption.
  - apply l1_close_sym; apply Hord; assumption.
Qed.

(** ★★ CANONICAL EMBEDDING C_unif([a,b]) -> L1On a b (0 AXIOMS) *)
Definition ucont_to_l1_on (f : Q -> Q) (a b : Q) (Hab : a < b)
  (Hu : ucont_on f a b) : L1On a b :=
  mkL1On a b (ucont_dyadic_stage f a b (Qlt_le_weak a b Hab))
             (fun n => dyadic_sf_inside a b (Qlt_le_weak a b Hab) n _)
             (ucont_dyadic_stage_cauchy f a b Hab Hu).

Lemma n_le_pred_dpow2 : forall n : nat, (1 <= n)%nat -> (n <= pred (dpow2 n))%nat.
Proof.
  assert (H : forall n : nat, (1 <= n)%nat -> (S n <= dpow2 n)%nat).
  { induction n as [|k IH]; intro Hn; [lia |].
    destruct k as [|k']; [cbn [dpow2]; lia |].
    specialize (IH ltac:(lia)).
    change (dpow2 (S (S k'))) with (2 * dpow2 (S k'))%nat. lia. }
  intros n Hn. pose proof (H n Hn); lia.
Qed.

Lemma ucont_stage_eq_riemann_pow2 : forall (f : Q -> Q) (a b : Q) (Hab : a < b)
  (Hu : ucont_on f a b) (n : nat),
  on_integral (ucont_to_l1_on f a b Hab Hu) n ==
  integral_process f a b (pred (dpow2 n)).
Proof.
  intros f a b Hab Hu n.
  unfold on_integral, ucont_to_l1_on, ucont_dyadic_stage; cbn [on_seq].
  rewrite dyadic_sf_integral.
  unfold integral_process, integral_step.
  pose proof (dpow2_pos n) as Hpos.
  replace (S (pred (dpow2 n))) with (dpow2 n) by lia.
  pose proof (riemann_sum_grid_pt_eq f a b (dpow2 n) Hu Hpos) as Hrs.
  cbv zeta in Hrs. rewrite Hrs.
  set (step := (b - a) / inject_Z (Z.of_nat (dpow2 n))).
  pose proof (inject_Z_of_nat_pos (dpow2 n) Hpos) as Hdq.
  pose proof (dpow2_Q_inv n) as Hinv.
  assert (Hstep_eq : d_step_len a b n == step).
  { unfold d_step_len, step.
    apply Qeq_trans with (((b - a) * qpow2_inv n * inject_Z (Z.of_nat (dpow2 n))) /
                          inject_Z (Z.of_nat (dpow2 n))).
    - field; lra.
    - unfold Qdiv; apply Qmult_comp; [| reflexivity].
      transitivity ((b - a) * (inject_Z (Z.of_nat (dpow2 n)) * qpow2_inv n));
        [ring | rewrite Hinv; ring]. }
  rewrite Hstep_eq.
  apply Qmult_comp; [reflexivity |].
  apply q_sum_ext_lt. intros i Hi.
  assert (Hpt : d_pt a b n i == grid_pt a step i)
    by (unfold d_pt, grid_pt; rewrite Hstep_eq; reflexivity).
  destruct Hu as [Hab_le Hu'].
  apply (ucont_proper_on f a b _ _ (conj Hab_le Hu')).
  - exact (proj1 (d_pt_in_seg a b n i Hab_le ltac:(lia))).
  - exact (proj2 (d_pt_in_seg a b n i Hab_le ltac:(lia))).
  - exact (proj1 (grid_pt_in_interval a b (dpow2 n) i Hab_le Hpos ltac:(lia))).
  - exact (proj2 (grid_pt_in_interval a b (dpow2 n) i Hab_le Hpos ltac:(lia))).
  - exact Hpt.
Qed.

(** ★★ LEBESGUE = RIEMANN FOR UNIFORMLY CONTINUOUS FUNCTIONS (0 AXIOMS):
       The L1On integral of the embedded function agrees as a Cauchy process
       with both PL.lebesgue_process and riemann_process! *)
Theorem ucont_lebesgue_eq_riemann : forall (f : Q -> Q) (a b : Q) (Hab : a < b)
  (Hu : ucont_on f a b),
  on_integral (ucont_to_l1_on f a b Hab Hu) ~~ PL.lebesgue_process f a b /\
  on_integral (ucont_to_l1_on f a b Hab Hu) ~~ riemann_process f a b.
Proof.
  intros f a b Hab Hu.
  assert (Hmain : on_integral (ucont_to_l1_on f a b Hab Hu) ~~ integral_process f a b).
  { intros eps Heps.
    destruct (ucont_riemann_integrable f a b Hab Hu eps Heps) as [N0 HN0].
    exists (Nat.max 1 N0). intros n Hn.
    pose proof (ucont_stage_eq_riemann_pow2 f a b Hab Hu n) as Heq.
    assert (Hdiff :
      on_integral (ucont_to_l1_on f a b Hab Hu) n - integral_process f a b n ==
      integral_process f a b (pred (dpow2 n)) - integral_process f a b n)
      by lra.
    rewrite (Qabs_wd _ _ Hdiff).
    pose proof (n_le_pred_dpow2 n ltac:(lia)) as Hnp.
    apply HN0; lia. }
  split; exact Hmain.
Qed.

(** Concrete Non-Step Function in L1On 0 1: f(x) = x on [0, 1] *)
Lemma id_lipschitz_01 : lipschitz_on (fun x : Q => x) 1 0 1.
Proof.
  split; [lra | split; [lra | intros x y _ _ _ _; lra]].
Qed.

Lemma id_ucont_01 : ucont_on (fun x : Q => x) 0 1.
Proof.
  apply (lipschitz_implies_ucont _ 1 0 1 id_lipschitz_01).
Qed.

Lemma zero_lt_one_Q : 0 < 1.
Proof. lra. Qed.

Definition id_on_01 : L1On 0 1 :=
  ucont_to_l1_on (fun x : Q => x) 0 1 zero_lt_one_Q id_ucont_01.

Lemma q_sum_nat_exact : forall M : nat,
  2 * q_sum (fun i => inject_Z (Z.of_nat i)) M ==
  inject_Z (Z.of_nat M) * (inject_Z (Z.of_nat M) - 1).
Proof.
  induction M as [|m IH]; cbn [q_sum].
  - change (inject_Z (Z.of_nat 0)) with 0; ring.
  - replace (S m) with (m + 1)%nat by lia.
    rewrite inject_Z_of_nat_add; change (inject_Z (Z.of_nat 1)) with 1.
    transitivity (2 * q_sum (fun i => inject_Z (Z.of_nat i)) m + 2 * inject_Z (Z.of_nat m));
      [ring | rewrite IH; ring].
Qed.

Lemma q_sum_scale_l : forall (c : Q) (g : nat -> Q) (M : nat),
  q_sum (fun i => c * g i) M == c * q_sum g M.
Proof.
  intros c g M; induction M as [|m IH]; cbn [q_sum]; [ring | rewrite IH; ring].
Qed.

Lemma q_sum_add : forall (g h : nat -> Q) (M : nat),
  q_sum (fun i => g i + h i) M == q_sum g M + q_sum h M.
Proof.
  intros g h M; induction M as [|m IH]; cbn [q_sum]; [ring | rewrite IH; ring].
Qed.

Theorem id_on_01_integral_exact :
  (forall n : nat, on_integral id_on_01 n == (1#2) - (1#2) * qpow2_inv n) /\
  on_integral id_on_01 ~~ const_process (1#2).
Proof.
  assert (Hex : forall n : nat, on_integral id_on_01 n == (1#2) - (1#2) * qpow2_inv n).
  { intro n. unfold id_on_01, on_integral, ucont_to_l1_on, ucont_dyadic_stage; cbn [on_seq].
    rewrite dyadic_sf_integral. unfold d_pt, d_step_len.
    assert (Hs : q_sum (fun i => 0 + inject_Z (Z.of_nat i) * ((1 - 0) * qpow2_inv n)) (dpow2 n) ==
                 qpow2_inv n * q_sum (fun i => inject_Z (Z.of_nat i)) (dpow2 n)).
    { rewrite <- q_sum_scale_l. apply q_sum_ext_lt; intros i _; ring. }
    rewrite Hs.
    pose proof (q_sum_nat_exact (dpow2 n)) as Hsum.
    pose proof (dpow2_Q_inv n) as Hinv.
    set (M := inject_Z (Z.of_nat (dpow2 n))) in *.
    set (q := qpow2_inv n) in *.
    assert (Hqsum : q_sum (fun i => inject_Z (Z.of_nat i)) (dpow2 n) == (1#2) * M * (M - 1))
      by lra.
    rewrite Hqsum.
    transitivity ((1#2) * (M * q) * (M * q) - (1#2) * (M * q) * q); [ring |].
    rewrite Hinv; ring. }
  split.
  - intro n; apply Hex.
  - intros eps Heps.
    destruct (qpow2_inv_small (2 * eps) ltac:(lra)) as [N HN].
    exists N; intros n Hn. unfold const_process.
    assert (Hd : on_integral id_on_01 n - (1#2) == - ((1#2) * qpow2_inv n))
      by (pose proof (Hex n); lra).
    rewrite (Qabs_wd _ _ Hd), Qabs_opp, Qabs_pos by (pose proof (qpow2_inv_pos n); lra).
    pose proof (HN n Hn); lra.
Qed.

(** Lattice closure of uniformly continuous functions (hence in L1On a b) *)
Lemma qabs_sub_abs_le : forall x y : Q, Qabs (Qabs x - Qabs y) <= Qabs (x - y).
Proof.
  intros x y.
  assert (H1 : Qabs x <= Qabs (x - y) + Qabs y).
  { assert (Ex : x == (x - y) + y) by ring.
    rewrite (Qabs_wd _ _ Ex); apply Qabs_triangle. }
  assert (H2 : Qabs y <= Qabs (x - y) + Qabs x).
  { assert (Ey : y == - (x - y) + x) by ring.
    rewrite (Qabs_wd _ _ Ey).
    apply Qle_trans with (Qabs (- (x - y)) + Qabs x); [apply Qabs_triangle |].
    rewrite Qabs_opp; lra. }
  apply Qabs_Qle_condition; split; lra.
Qed.

Theorem ucont_lattice_closed : forall (f g : Q -> Q) (a b : Q),
  ucont_on f a b -> ucont_on g a b ->
  ucont_on (fun x => Qabs (f x)) a b /\
  ucont_on (fun x => (1#2) * (f x + g x + Qabs (f x - g x))) a b /\
  ucont_on (fun x => (1#2) * (f x + g x - Qabs (f x - g x))) a b.
Proof.
  intros f g a b [Hab Hf] [_ Hg].
  assert (Habs : ucont_on (fun x => Qabs (f x)) a b).
  { split; [exact Hab | intros eps Heps].
    destruct (Hf eps Heps) as [d [Hd Hmod]].
    exists d; split; [exact Hd | intros x y Hax Hxb Hay Hyb Hxy].
    apply Qle_lt_trans with (Qabs (f x - f y));
      [apply qabs_sub_abs_le | apply Hmod; assumption]. }
  split; [exact Habs | split].
  - split; [exact Hab | intros eps Heps].
    destruct (Hf (eps * (1#2)) ltac:(lra)) as [d1 [Hd1 Hm1]].
    destruct (Hg (eps * (1#2)) ltac:(lra)) as [d2 [Hd2 Hm2]].
    exists (Qmin d1 d2).
    split; [destruct (Q.min_spec d1 d2) as [[_ E]|[_ E]]; rewrite E; lra |].
    intros x y Hax Hxb Hay Hyb Hxy.
    assert (Hx1 : Qabs (x - y) < d1)
      by (apply Qlt_le_trans with (Qmin d1 d2); [exact Hxy | apply Q.le_min_l]).
    assert (Hx2 : Qabs (x - y) < d2)
      by (apply Qlt_le_trans with (Qmin d1 d2); [exact Hxy | apply Q.le_min_r]).
    pose proof (Hm1 x y Hax Hxb Hay Hyb Hx1) as Ef.
    pose proof (Hm2 x y Hax Hxb Hay Hyb Hx2) as Eg.
    pose proof (qabs_sub_abs_le (f x - g x) (f y - g y)) as Efg.
    assert (Efg2 : (f x - g x) - (f y - g y) == (f x - f y) + - (g x - g y)) by ring.
    rewrite (Qabs_wd _ _ Efg2) in Efg.
    assert (Etri : Qabs ((f x - f y) + - (g x - g y)) <= Qabs (f x - f y) + Qabs (g x - g y)).
    { apply Qle_trans with (Qabs (f x - f y) + Qabs (- (g x - g y)));
        [apply Qabs_triangle | rewrite Qabs_opp; lra]. }
    assert (Efg_lt : Qabs (Qabs (f x - g x) - Qabs (f y - g y)) < eps) by lra.
    assert (Ediff :
      (1#2) * (f x + g x + Qabs (f x - g x)) - (1#2) * (f y + g y + Qabs (f y - g y)) ==
      (1#2) * (f x - f y) + (1#2) * (g x - g y) +
      (1#2) * (Qabs (f x - g x) - Qabs (f y - g y))) by ring.
    rewrite (Qabs_wd _ _ Ediff).
    apply Qabs_Qlt_condition in Ef; apply Qabs_Qlt_condition in Eg;
    apply Qabs_Qlt_condition in Efg_lt; apply Qabs_Qlt_condition; split; lra.
  - split; [exact Hab | intros eps Heps].
    destruct (Hf (eps * (1#2)) ltac:(lra)) as [d1 [Hd1 Hm1]].
    destruct (Hg (eps * (1#2)) ltac:(lra)) as [d2 [Hd2 Hm2]].
    exists (Qmin d1 d2).
    split; [destruct (Q.min_spec d1 d2) as [[_ E]|[_ E]]; rewrite E; lra |].
    intros x y Hax Hxb Hay Hyb Hxy.
    assert (Hx1 : Qabs (x - y) < d1)
      by (apply Qlt_le_trans with (Qmin d1 d2); [exact Hxy | apply Q.le_min_l]).
    assert (Hx2 : Qabs (x - y) < d2)
      by (apply Qlt_le_trans with (Qmin d1 d2); [exact Hxy | apply Q.le_min_r]).
    pose proof (Hm1 x y Hax Hxb Hay Hyb Hx1) as Ef.
    pose proof (Hm2 x y Hax Hxb Hay Hyb Hx2) as Eg.
    pose proof (qabs_sub_abs_le (f x - g x) (f y - g y)) as Efg.
    assert (Efg2 : (f x - g x) - (f y - g y) == (f x - f y) + - (g x - g y)) by ring.
    rewrite (Qabs_wd _ _ Efg2) in Efg.
    assert (Etri : Qabs ((f x - f y) + - (g x - g y)) <= Qabs (f x - f y) + Qabs (g x - g y)).
    { apply Qle_trans with (Qabs (f x - f y) + Qabs (- (g x - g y)));
        [apply Qabs_triangle | rewrite Qabs_opp; lra]. }
    assert (Efg_lt : Qabs (Qabs (f x - g x) - Qabs (f y - g y)) < eps) by lra.
    assert (Ediff :
      (1#2) * (f x + g x - Qabs (f x - g x)) - (1#2) * (f y + g y - Qabs (f y - g y)) ==
      (1#2) * (f x - f y) + (1#2) * (g x - g y) -
      (1#2) * (Qabs (f x - g x) - Qabs (f y - g y))) by ring.
    rewrite (Qabs_wd _ _ Ediff).
    apply Qabs_Qlt_condition in Ef; apply Qabs_Qlt_condition in Eg;
    apply Qabs_Qlt_condition in Efg_lt; apply Qabs_Qlt_condition; split; lra.
Qed.

(* ===================================================================== *)
(*  PART II: TRUE BEPPO LEVI MONOTONE CONVERGENCE IN L1On (0 AXIOMS)     *)
(*           & RESOLUTION OF THE RATIONAL-GRID COUNTEREXAMPLE            *)
(* ===================================================================== *)

(* ---- Section 2A: Beppo Levi for Nonnegative Step Series in L1On ---- *)

Lemma nonneg_tail_norm_eq_integral_gap : forall (s : nat -> SI.Step) (n d : nat),
  (forall k, 0 <= SI.step_val (s k)) ->
  SI.step_fun_norm (tail s n d) ==
  SI.step_fun_integral (prefix s (n + d)) - SI.step_fun_integral (prefix s n).
Proof.
  intros s n d Hnn. induction d as [|d IH].
  - cbn [tail]. rewrite SI_norm_nil, Nat.add_0_r. ring.
  - cbn [tail]. rewrite SI_norm_app, SI_norm_cons, SI_norm_nil,
      Nat.add_succ_r, prefix_integral_S, IH.
    unfold SI.step_integral.
    pose proof (Hnn (n + d)%nat) as Hval.
    rewrite (Qabs_pos (SI.step_val (s (n + d)%nat))) by exact Hval.
    ring.
Qed.

(** ★★ BEPPO LEVI MONOTONE CONVERGENCE FOR NONNEGATIVE SERIES (0 AXIOMS):
       A nonnegative series of steps is L1-summable IF AND ONLY IF its
       partial-sum integrals form a Cauchy process! *)
Theorem beppo_levi_nonneg_series_iff : forall (a b : Q) (s : nat -> SI.Step),
  (forall k, a <= SI.step_left (s k) /\ SI.step_right (s k) <= b) ->
  (forall k, 0 <= SI.step_val (s k)) ->
  (summable s <-> is_Cauchy (fun n => SI.step_fun_integral (prefix s n))).
Proof.
  intros a b s Hin Hnn. split.
  - intros Hsum eps Heps.
    destruct (Hsum eps Heps) as [N HN].
    exists N. intros m n Hm Hn.
    destruct (Nat.le_ge_cases n m) as [Hnm | Hmn].
    + assert (Em : m = (n + (m - n))%nat) by lia.
      rewrite Em.
      pose proof (nonneg_tail_norm_eq_integral_gap s n (m - n)%nat Hnn) as Hgap.
      pose proof (SI.norm_nonneg (tail s n (m - n)%nat)) as Hnorm_nn.
      pose proof (HN n (m - n)%nat Hn) as Hlt.
      rewrite <- Hgap. rewrite Qabs_pos by exact Hnorm_nn. exact Hlt.
    + assert (En : n = (m + (n - m))%nat) by lia.
      rewrite En, Qabs_Qminus.
      pose proof (nonneg_tail_norm_eq_integral_gap s m (n - m)%nat Hnn) as Hgap.
      pose proof (SI.norm_nonneg (tail s m (n - m)%nat)) as Hnorm_nn.
      pose proof (HN m (n - m)%nat Hm) as Hlt.
      rewrite <- Hgap. rewrite Qabs_pos by exact Hnorm_nn. exact Hlt.
  - intros HCauchy eps Heps.
    destruct (HCauchy eps Heps) as [N HN].
    exists N. intros n d Hn.
    pose proof (nonneg_tail_norm_eq_integral_gap s n d Hnn) as Hgap.
    pose proof (SI.norm_nonneg (tail s n d)) as Hnorm_nn.
    pose proof (HN (n + d)%nat n ltac:(lia) Hn) as Hlt.
    rewrite Hgap.
    apply Qle_lt_trans with
      (Qabs (SI.step_fun_integral (prefix s (n + d)) - SI.step_fun_integral (prefix s n)));
      [rewrite Qabs_pos; lra | exact Hlt].
Qed.

Corollary beppo_levi_series_limit : forall (a b : Q) (s : nat -> SI.Step),
  (forall k, a <= SI.step_left (s k) /\ SI.step_right (s k) <= b) ->
  (forall k, 0 <= SI.step_val (s k)) ->
  is_Cauchy (fun n => SI.step_fun_integral (prefix s n)) ->
  exists F_inf : L1On a b,
    (forall n, on_seq F_inf n = prefix s n) /\
    (forall n, on_integral F_inf n = SI.step_fun_integral (prefix s n)).
Proof.
  intros a b s Hin Hnn HC.
  pose proof (proj2 (beppo_levi_nonneg_series_iff a b s Hin Hnn) HC) as Hsum.
  exists (series_l1 a b s Hin Hsum).
  split; intro n; reflexivity.
Qed.

(* ---- Section 2B: Beppo Levi for Monotone Dyadic Step Sequences ---- *)

Lemma mono_nat_le : forall (sc : nat -> nat),
  (forall k, (sc k <= sc (S k))%nat) ->
  forall k m, (k <= m)%nat -> (sc k <= sc m)%nat.
Proof.
  intros sc Hsc k m Hkm.
  replace m with (k + (m - k))%nat by lia.
  generalize (m - k)%nat as d; intro d; induction d as [|d IH];
    [rewrite Nat.add_0_r; lia |].
  rewrite Nat.add_succ_r. pose proof (Hsc (k + d)%nat); lia.
Qed.

Lemma mono_eval_le : forall (fs : nat -> SI.StepFun),
  (forall k x, step_eval (fs k) x <= step_eval (fs (S k)) x) ->
  forall k m x, (k <= m)%nat -> step_eval (fs k) x <= step_eval (fs m) x.
Proof.
  intros fs Hmono k m x Hkm.
  replace m with (k + (m - k))%nat by lia.
  generalize (m - k)%nat as d; intro d; induction d as [|d IH].
  - rewrite Nat.add_0_r; lra.
  - rewrite Nat.add_succ_r; pose proof (Hmono (k + d)%nat x); lra.
Qed.

(** Key Beppo Levi identity on refining dyadic partitions:
    when f_k <= f_m pointwise, ||f_m - f_k||_1 == I(f_m) - I(f_k)! *)
Lemma dyadic_monotone_norm_eq_integral_gap :
  forall a b (Hab : a < b) (sc : nat -> nat) (vals : nat -> nat -> Q) (k m : nat),
  let Hab_le := Qlt_le_weak a b Hab in
  (forall r, (sc r <= sc (S r))%nat) ->
  (forall r x, step_eval (dyadic_sf a b Hab_le (sc r) (vals r)) x <=
               step_eval (dyadic_sf a b Hab_le (sc (S r)) (vals (S r))) x) ->
  (k <= m)%nat ->
  let d := (sc m - sc k)%nat in
  let diff_sf := dyadic_sf a b Hab_le (sc m) (fun j => vals m j - vals k (div_pow2 d j)) in
  inside a b diff_sf /\
  (forall x, step_eval diff_sf x ==
             step_eval (dyadic_sf a b Hab_le (sc m) (vals m)) x -
             step_eval (dyadic_sf a b Hab_le (sc k) (vals k)) x) /\
  SI.step_fun_norm diff_sf ==
    SI.step_fun_integral (dyadic_sf a b Hab_le (sc m) (vals m)) -
    SI.step_fun_integral (dyadic_sf a b Hab_le (sc k) (vals k)).
Proof.
  intros a b Hab sc vals k m Hab_le Hsc Hmono Hkm d diff_sf.
  pose proof (mono_nat_le sc Hsc k m Hkm) as Hsckm.
  assert (Hsc_eq : sc m = (sc k + d)%nat) by lia.
  assert (Hev : forall x, step_eval diff_sf x ==
             step_eval (dyadic_sf a b Hab_le (sc m) (vals m)) x -
             step_eval (dyadic_sf a b Hab_le (sc k) (vals k)) x).
  { intro x. unfold diff_sf. rewrite dyadic_sf_eval_sub.
    pose proof (dyadic_sf_prolong a b Hab_le (sc k) d (vals k) x) as Hpr.
    rewrite <- Hsc_eq in Hpr. lra. }
  split; [apply dyadic_sf_inside | split; [exact Hev |]].
  assert (Hvals_le : forall j, (j < dpow2 (sc m))%nat ->
            vals k (div_pow2 d j) <= vals m j).
  { apply (dyadic_sf_eval_mono_vals a b Hab_le (sc m) _ _ Hab).
    intro x.
    pose proof (dyadic_sf_prolong a b Hab_le (sc k) d (vals k) x) as Hpr.
    rewrite <- Hsc_eq in Hpr.
    pose proof (mono_eval_le (fun r => dyadic_sf a b Hab_le (sc r) (vals r)) Hmono k m x Hkm) as Hme.
    cbv beta in Hme; lra. }
  unfold diff_sf. rewrite dyadic_sf_norm.
  assert (Hnorm_eq_int :
    d_step_len a b (sc m) *
    q_sum (fun j => Qabs (vals m j - vals k (div_pow2 d j))) (dpow2 (sc m)) ==
    SI.step_fun_integral (dyadic_sf a b Hab_le (sc m)
      (fun j => vals m j - vals k (div_pow2 d j)))).
  { rewrite dyadic_sf_integral. apply Qmult_comp; [reflexivity |].
    apply q_sum_ext_lt. intros j Hj.
    pose proof (Hvals_le j Hj); rewrite Qabs_pos by lra; reflexivity. }
  rewrite Hnorm_eq_int.
  assert (Hdep :
    SI.step_fun_integral (dyadic_sf a b Hab_le (sc m)
      (fun j => vals m j - vals k (div_pow2 d j))) ==
    SI.step_fun_integral (dyadic_sf a b Hab_le (sc m) (vals m) ++
      SI.step_fun_scale (-(1)) (dyadic_sf a b Hab_le (sc k) (vals k)))).
  { apply step_integral_depends_on_function.
    intro x. rewrite step_eval_app, step_eval_scale.
    fold diff_sf. rewrite (Hev x). ring. }
  rewrite Hdep, SI.integral_app, step_fun_integral_scale. ring.
Qed.

(** ★★ TRUE BEPPO LEVI MONOTONE CONVERGENCE FOR DYADIC STEP PROCESSES (0 AXIOMS):
       A monotone increasing sequence of dyadic step functions on [a,b] is
       L1-Cauchy (hence defines an element of L1On a b) IF AND ONLY IF its
       integrals form a Cauchy process! *)
Theorem beppo_levi_dyadic_iff :
  forall a b (Hab : a < b) (sc : nat -> nat) (vals : nat -> nat -> Q),
  let Hab_le := Qlt_le_weak a b Hab in
  let f := fun k => dyadic_sf a b Hab_le (sc k) (vals k) in
  (forall k, (sc k <= sc (S k))%nat) ->
  (forall k x, step_eval (f k) x <= step_eval (f (S k)) x) ->
  ((forall eps, 0 < eps -> exists N, forall m n,
      (N <= m)%nat -> (N <= n)%nat -> l1_close a b (f m) (f n) eps)
   <-> is_Cauchy (fun k => SI.step_fun_integral (f k))).
Proof.
  intros a b Hab sc vals Hab_le f Hsc Hmono. split.
  - intros HL1 eps Heps.
    destruct (HL1 eps Heps) as [N HN].
    exists N. intros m n Hm Hn.
    apply (l1_close_integral a b (f m) (f n) eps Hab
             (dyadic_sf_inside a b Hab_le (sc m) (vals m))
             (dyadic_sf_inside a b Hab_le (sc n) (vals n))
             (HN m n Hm Hn)).
  - intros HC eps Heps.
    destruct (HC eps Heps) as [N HN].
    exists N.
    assert (Hord : forall m k, (N <= k)%nat -> (k <= m)%nat ->
              l1_close a b (f m) (f k) eps).
    { intros m k Hk Hkm.
      destruct (dyadic_monotone_norm_eq_integral_gap a b Hab sc vals k m Hsc Hmono Hkm)
        as [Hin [Hev Hnorm]].
      set (diff_sf := dyadic_sf a b Hab_le (sc m)
                        (fun j => vals m j - vals k (div_pow2 (sc m - sc k)%nat j))) in *.
      exists diff_sf. split; [exact Hin | split; [exact Hev |]].
      pose proof (HN m k ltac:(lia) Hk) as Hlt.
      unfold f in Hlt. unfold diff_sf, Hab_le in *.
      apply Qabs_Qlt_condition in Hlt. lra. }
    intros m n Hm Hn.
    destruct (Nat.le_ge_cases n m) as [Hle | Hge].
    + apply Hord; assumption.
    + apply l1_close_sym; apply Hord; assumption.
Qed.

(* ---- Section 2C: Resolution in L1On 0 1 of the Rational-Grid Paradox ---- *)

(** In ProcessConvergenceTheorems.pointwise_dominated_not_enough, the monotone
    functions f_n = 1_{q_0, ..., q_{n-1}} converge pointwise on ALL of Q to 1,
    defeating naive rational-grid Riemann sampling.
    In L1On 0 1, every stage has norm ZERO, so the entire sequence is
    L1-equivalent to zero_on 0 1 with integral identically 0! *)
Definition q_pt_step (q_enum : nat -> Q) (k : nat) : SI.Step :=
  SI.mkStep 1 (q_enum k) (q_enum k) (Qle_refl (q_enum k)).

Lemma q_pt_prefix_norm_zero : forall q_enum n,
  SI.step_fun_norm (prefix (q_pt_step q_enum) n) == 0.
Proof.
  intros q_enum n. induction n as [|k IH]; cbn [prefix].
  - apply SI_norm_nil.
  - rewrite SI_norm_app, IH, SI_norm_cons, SI_norm_nil.
    cbn [q_pt_step SI.step_val SI.step_left SI.step_right]. ring.
Qed.

Lemma q_pt_tail_norm_zero : forall q_enum n d,
  SI.step_fun_norm (tail (q_pt_step q_enum) n d) == 0.
Proof.
  intros q_enum n d. induction d as [|d IH]; cbn [tail].
  - apply SI_norm_nil.
  - rewrite SI_norm_app, IH, SI_norm_cons, SI_norm_nil.
    cbn [q_pt_step SI.step_val SI.step_left SI.step_right]. ring.
Qed.

Lemma q_pt_summable : forall q_enum, summable (q_pt_step q_enum).
Proof.
  intros q_enum eps Heps. exists 0%nat. intros n d _.
  rewrite q_pt_tail_norm_zero. exact Heps.
Qed.

Lemma q_pt_prefix_eval_nonneg : forall q_enum n x,
  0 <= step_eval (prefix (q_pt_step q_enum) n) x.
Proof.
  intros q_enum n x. induction n as [|k IH]; cbn [prefix].
  - cbn [step_eval]; lra.
  - rewrite step_eval_app; cbn [step_eval q_pt_step SI.step_val SI.step_left SI.step_right].
    pose proof (proj1 (indicator_bounded (q_enum k) (q_enum k) x)); lra.
Qed.

Lemma q_pt_prefix_hits_enum : forall q_enum n j,
  (j < n)%nat ->
  1 <= step_eval (prefix (q_pt_step q_enum) n) (q_enum j).
Proof.
  intros q_enum n. induction n as [|k IH]; intros j Hj; [lia |].
  cbn [prefix]. rewrite step_eval_app.
  destruct (Nat.eq_dec j k) as [Heq | Hne].
  - subst j.
    pose proof (q_pt_prefix_eval_nonneg q_enum k (q_enum k)) as Hnn.
    cbn [step_eval q_pt_step SI.step_val SI.step_left SI.step_right].
    unfold indicator.
    assert (Eq : Qle_bool (q_enum k) (q_enum k) = true) by (apply Qle_bool_iff; lra).
    rewrite Eq; simpl; lra.
  - specialize (IH j ltac:(lia)).
    cbn [step_eval q_pt_step SI.step_val SI.step_left SI.step_right].
    pose proof (proj1 (indicator_bounded (q_enum k) (q_enum k) (q_enum j))); lra.
Qed.

Definition enum_Q_l1 (q_enum : nat -> Q)
  (Hq : forall k, 0 <= q_enum k /\ q_enum k <= 1) : L1On 0 1 :=
  series_l1 0 1 (q_pt_step q_enum) Hq (q_pt_summable q_enum).

Theorem enum_Q_prefix_l1_zero : forall (q_enum : nat -> Q)
  (Hq : forall k, 0 <= q_enum k /\ q_enum k <= 1),
  (forall n j, (j < n)%nat -> 1 <= step_eval (on_seq (enum_Q_l1 q_enum Hq) n) (q_enum j)) /\
  l1_on_equiv (enum_Q_l1 q_enum Hq) (zero_on 0 1) /\
  (forall n, on_integral (enum_Q_l1 q_enum Hq) n == 0).
Proof.
  intros q_enum Hq. split; [| split].
  - intros n j Hj. apply q_pt_prefix_hits_enum, Hj.
  - intros eps Heps. exists 0%nat. intros n _.
    unfold enum_Q_l1, series_l1, zero_on, step_to_l1_on; cbn [on_seq].
    exists (prefix (q_pt_step q_enum) n).
    split; [apply inside_prefix, Hq | split].
    + intro x; cbn [step_eval]; ring.
    + rewrite q_pt_prefix_norm_zero; exact Heps.
  - intro n. unfold on_integral, enum_Q_l1, series_l1; cbn [on_seq].
    pose proof (integral_abs_le_norm (prefix (q_pt_step q_enum) n)) as Hle.
    rewrite q_pt_prefix_norm_zero in Hle.
    apply Qabs_Qle_condition in Hle; lra.
Qed.


(* ===================================================================== *)
(*  PART III: MULTISCALE HAAR WAVELET SYSTEM ON [0, 1] WITHOUT N-REBUILD *)
(*            (Part VII, Chapter 4 — Direction VII-B)                    *)
(* ===================================================================== *)

(* ---- Section 3A: Exact Norm Minimality of Seam-Free Dyadic Steps ---- *)

Lemma q_sum_disjoint_01_abs : forall (w c : nat -> Q) (M : nat),
  (forall i, (i < M)%nat -> c i == 0 \/ c i == 1) ->
  (forall i j, (i < M)%nat -> (j < M)%nat -> i <> j -> c i * c j == 0) ->
  Qabs (q_sum (fun i => w i * c i) M) ==
  q_sum (fun i => Qabs (w i) * c i) M.
Proof.
  intros w c M. induction M as [|m IH]; intros H01 Hdisj; cbn [q_sum].
  - change (Qabs 0) with 0; reflexivity.
  - destruct (H01 m ltac:(lia)) as [Hz | Ho].
    + assert (E1 : q_sum (fun i => w i * c i) m + w m * c m ==
                   q_sum (fun i => w i * c i) m) by (rewrite Hz; ring).
      rewrite (Qabs_wd _ _ E1), Hz.
      rewrite (IH (fun i Hi => H01 i ltac:(lia))
                  (fun i j Hi Hj Hne => Hdisj i j ltac:(lia) ltac:(lia) Hne)).
      ring.
    + assert (Hall0 : forall i, (i < m)%nat -> c i == 0).
      { intros i Hi. pose proof (Hdisj i m ltac:(lia) ltac:(lia) ltac:(lia)) as Hd.
        rewrite Ho in Hd; lra. }
      assert (Hs1 : q_sum (fun i => w i * c i) m == 0).
      { transitivity (q_sum (fun _ => 0) m).
        - apply q_sum_ext_lt; intros i Hi; rewrite (Hall0 i Hi); ring.
        - rewrite q_sum_const_val; ring. }
      assert (Hs2 : q_sum (fun i => Qabs (w i) * c i) m == 0).
      { transitivity (q_sum (fun _ => 0) m).
        - apply q_sum_ext_lt; intros i Hi; rewrite (Hall0 i Hi); ring.
        - rewrite q_sum_const_val; ring. }
      assert (E1 : q_sum (fun i => w i * c i) m + w m * c m == w m)
        by (rewrite Hs1, Ho; ring).
      rewrite (Qabs_wd _ _ E1), Hs2, Ho; ring.
Qed.

Theorem dyadic_sf_eval_abs : forall a b (Hab : a <= b) n w x,
  Qabs (step_eval (dyadic_sf a b Hab n w) x) ==
  step_eval (dyadic_sf a b Hab n (fun i => Qabs (w i))) x.
Proof.
  intros a b Hab n w x. rewrite !dyadic_sf_eval_sum.
  apply q_sum_disjoint_01_abs.
  - intros i _; apply chi_dcell_01.
  - intros i j Hi Hj Hne; apply (chi_dcell_disjoint a b Hab n i j x Hi Hj Hne).
Qed.

Definition abs_step_fun (h : SI.StepFun) : SI.StepFun :=
  map (fun s => SI.mkStep (Qabs (SI.step_val s)) (SI.step_left s)
                          (SI.step_right s) (SI.step_valid s)) h.

Lemma abs_step_fun_integral_eq_norm : forall h : SI.StepFun,
  SI.step_fun_integral (abs_step_fun h) == SI.step_fun_norm h.
Proof.
  induction h as [|s r IH]; [rewrite SI_norm_nil; reflexivity |].
  change (abs_step_fun (s :: r)) with
    (SI.mkStep (Qabs (SI.step_val s)) (SI.step_left s)
               (SI.step_right s) (SI.step_valid s) :: abs_step_fun r).
  cbn [SI.step_fun_integral]. rewrite SI_norm_cons, IH.
  unfold SI.step_integral; cbn [SI.step_val SI.step_left SI.step_right]; ring.
Qed.

Lemma step_eval_abs_le_abs_step_fun : forall (h : SI.StepFun) (x : Q),
  Qabs (step_eval h x) <= step_eval (abs_step_fun h) x.
Proof.
  induction h as [|s r IH]; intro x.
  - cbn [abs_step_fun map step_eval]; change (Qabs 0) with 0; lra.
  - change (abs_step_fun (s :: r)) with
      (SI.mkStep (Qabs (SI.step_val s)) (SI.step_left s)
                 (SI.step_right s) (SI.step_valid s) :: abs_step_fun r).
    cbn [step_eval SI.step_val SI.step_left SI.step_right].
    apply Qle_trans with
      (Qabs (SI.step_val s * indicator (SI.step_left s) (SI.step_right s) x) +
       Qabs (step_eval r x));
      [apply Qabs_triangle |].
    rewrite Qabs_Qmult.
    pose proof (proj1 (indicator_bounded (SI.step_left s) (SI.step_right s) x)) as Hi.
    rewrite (Qabs_pos (indicator (SI.step_left s) (SI.step_right s) x)) by exact Hi.
    pose proof (IH x); lra.
Qed.

(** ★★ EXACT NORM MINIMALITY OF SEAM-FREE DYADIC STEP FUNCTIONS:
       Among ALL finite step lists representing the same pointwise function,
       dyadic_sf achieves the minimum possible step_fun_norm! *)
Theorem dyadic_sf_norm_minimal : forall a b (Hab : a <= b) n w (h : SI.StepFun),
  (forall x, step_eval h x == step_eval (dyadic_sf a b Hab n w) x) ->
  SI.step_fun_norm (dyadic_sf a b Hab n w) <= SI.step_fun_norm h.
Proof.
  intros a b Hab n w h Heq.
  pose proof (abs_step_fun_integral_eq_norm h) as Hahi.
  assert (Hn_int : SI.step_fun_norm (dyadic_sf a b Hab n w) ==
                   SI.step_fun_integral (dyadic_sf a b Hab n (fun i => Qabs (w i)))).
  { rewrite dyadic_sf_norm, dyadic_sf_integral; reflexivity. }
  pose proof (step_integral_monotone (dyadic_sf a b Hab n (fun i => Qabs (w i)))
                (abs_step_fun h)) as Hmono.
  assert (Hpt : forall x,
    step_eval (dyadic_sf a b Hab n (fun i => Qabs (w i))) x <=
    step_eval (abs_step_fun h) x).
  { intro x.
    pose proof (dyadic_sf_eval_abs a b Hab n w x) as E1.
    pose proof (Qabs_wd _ _ (Heq x)) as E2.
    pose proof (step_eval_abs_le_abs_step_fun h x) as E3.
    lra. }
  specialize (Hmono Hpt); lra.
Qed.

Lemma chi_dcell_partition_of_unity : forall a b (Hab : a <= b) n x,
  a <= x -> x <= b ->
  q_sum (fun i => chi_dcell a b n i x) (dpow2 n) == 1.
Proof.
  intros a b Hab n x Hax Hxb.
  induction n as [|k IH].
  - cbn [dpow2 q_sum]; unfold chi_dcell; cbn [Nat.ltb].
    unfold indicator.
    pose proof (d_pt_0 a b 0) as H0; pose proof (d_pt_top a b 0) as H1; cbn [dpow2] in H1.
    assert (El : Qle_bool (d_pt a b 0 0) x = true) by (apply Qle_bool_iff; lra).
    assert (Er : Qle_bool x (d_pt a b 0 1) = true) by (apply Qle_bool_iff; lra).
    rewrite El, Er; simpl; ring.
  - change (dpow2 (S k)) with (2 * dpow2 k)%nat.
    rewrite q_sum_pairs.
    transitivity (q_sum (fun i => chi_dcell a b k i x) (dpow2 k)).
    + apply q_sum_ext_lt; intros i Hi; symmetry; apply (chi_dcell_split a b Hab k i x Hi).
    + exact IH.
Qed.

(* ---- Section 3B: Bijective Dyadic Indexing & Haar Wavelets in StepFun ---- *)

Lemma Qle_0_1 : 0 <= 1.
Proof. lra. Qed.

Lemma dpow2_mono : forall m n : nat, (m <= n)%nat -> (dpow2 m <= dpow2 n)%nat.
Proof.
  intros m n Hmn. replace n with (m + (n - m))%nat by lia.
  rewrite dpow2_add. pose proof (dpow2_pos (n - m)%nat). nia.
Qed.

Fixpoint haar_jm_pred (r : nat) : nat * nat :=
  match r with
  | 0%nat => (0%nat, 0%nat)
  | S r' =>
      let '(j, m) := haar_jm_pred r' in
      if (S m <? dpow2 j)%nat then (j, S m) else (S j, 0%nat)
  end.

Lemma haar_jm_pred_spec : forall r : nat,
  let '(j, m) := haar_jm_pred r in
  S r = (dpow2 j + m)%nat /\ (m < dpow2 j)%nat.
Proof.
  induction r as [|r IH]; [cbn; split; lia |].
  cbn [haar_jm_pred].
  destruct (haar_jm_pred r) as [j m].
  destruct IH as [Heq Hlt].
  destruct (S m <? dpow2 j)%nat eqn:E.
  - apply Nat.ltb_lt in E; split; lia.
  - apply Nat.ltb_ge in E; cbn [dpow2]; pose proof (dpow2_pos j); split; lia.
Qed.

Lemma haar_jm_unique : forall j1 m1 j2 m2 : nat,
  (m1 < dpow2 j1)%nat -> (m2 < dpow2 j2)%nat ->
  (dpow2 j1 + m1 = dpow2 j2 + m2)%nat ->
  j1 = j2 /\ m1 = m2.
Proof.
  intros j1 m1 j2 m2 Hm1 Hm2 Heq.
  destruct (Nat.lt_trichotomy j1 j2) as [Hlt | [Heqj | Hgt]].
  - exfalso. pose proof (dpow2_mono (S j1) j2 ltac:(lia)) as Hle.
    cbn [dpow2] in Hle; lia.
  - subst j2; split; [reflexivity | lia].
  - exfalso. pose proof (dpow2_mono (S j2) j1 ltac:(lia)) as Hle.
    cbn [dpow2] in Hle; lia.
Qed.

Lemma haar_jm_of_index : forall j m : nat,
  (m < dpow2 j)%nat ->
  haar_jm_pred (pred (dpow2 j + m)) = (j, m).
Proof.
  intros j m Hm.
  pose proof (dpow2_pos j) as Hj.
  pose proof (haar_jm_pred_spec (pred (dpow2 j + m))) as Hspec.
  destruct (haar_jm_pred (pred (dpow2 j + m))) as [j' m'].
  destruct Hspec as [Heq Hlt].
  replace (S (pred (dpow2 j + m))) with (dpow2 j + m)%nat in Heq by lia.
  destruct (haar_jm_unique j' m' j m Hlt Hm (eq_sym Heq)) as [-> ->].
  reflexivity.
Qed.

Definition haar_scale (k : nat) : nat :=
  match k with
  | 0%nat => 0%nat
  | S r => S (fst (haar_jm_pred r))
  end.

Lemma haar_scale_le_iff : forall k n : nat,
  (haar_scale k <= n)%nat <-> (k < dpow2 n)%nat.
Proof.
  intros [|r] n; cbn [haar_scale].
  - pose proof (dpow2_pos n); lia.
  - pose proof (haar_jm_pred_spec r) as Hspec.
    destruct (haar_jm_pred r) as [j m]; cbn [fst].
    destruct Hspec as [Heq Hlt]. split; intro H.
    + pose proof (dpow2_mono (S j) n H) as Hle; cbn [dpow2] in Hle; lia.
    + destruct (Nat.le_gt_cases (S j) n) as [Hle | Hgt]; [exact Hle | exfalso].
      pose proof (dpow2_mono n j ltac:(lia)) as Hdn; lia.
Qed.

Definition haar_wavelet_vals (j m i : nat) : Q :=
  if Nat.eqb i (2 * m)%nat then 1
  else if Nat.eqb i (2 * m + 1)%nat then -(1)
  else 0.

Definition haar_base_vals (k : nat) : nat -> Q :=
  match k with
  | 0%nat => fun _ => 1
  | S r => let '(j, m) := haar_jm_pred r in haar_wavelet_vals j m
  end.

(** ★★ SINGLE N-INDEXED HAAR SYSTEM IN StepFun (ZERO N-REBUILD!):
       haar_step_fun k depends ONLY on k : nat — never on a truncation N! *)
Definition haar_step_fun (k : nat) : SI.StepFun :=
  dyadic_sf 0 1 Qle_0_1 (haar_scale k) (haar_base_vals k).

Theorem haar_no_N_rebuild_inside : forall k : nat,
  inside 0 1 (haar_step_fun k).
Proof.
  intro k. unfold haar_step_fun. apply dyadic_sf_inside.
Qed.

Definition haar_norm_sq_val (k : nat) : Q :=
  match k with
  | 0%nat => 1
  | S r => qpow2_inv (fst (haar_jm_pred r))
  end.

Lemma haar_norm_sq_pos : forall k : nat, 0 < haar_norm_sq_val k.
Proof.
  intros [|r]; cbn [haar_norm_sq_val]; [lra | apply qpow2_inv_pos].
Qed.

Definition haar_at_scale (k N i : nat) : Q :=
  haar_base_vals k (div_pow2 (N - haar_scale k) i).

Lemma haar_step_fun_eval_at_scale : forall (k N : nat) (x : Q),
  (k < dpow2 N)%nat ->
  step_eval (haar_step_fun k) x ==
  step_eval (dyadic_sf 0 1 Qle_0_1 N (haar_at_scale k N)) x.
Proof.
  intros k N x Hk.
  pose proof (proj2 (haar_scale_le_iff k N) Hk) as Hsc.
  unfold haar_step_fun, haar_at_scale.
  pose proof (dyadic_sf_prolong 0 1 Qle_0_1 (haar_scale k) (N - haar_scale k)%nat
                (haar_base_vals k) x) as Hpr.
  replace (haar_scale k + (N - haar_scale k))%nat with N in Hpr by lia.
  exact Hpr.
Qed.

(* ---- Section 3C: Scale-Invariant L2 Pairing & Haar Orthogonality ---- *)

Definition dyadic_inner_n (n : nat) (u v : nat -> Q) : Q :=
  qpow2_inv n * q_sum (fun i => u i * v i) (dpow2 n).

Definition dyadic_norm2_n (n : nat) (u : nat -> Q) : Q :=
  dyadic_inner_n n u u.

Lemma dyadic_inner_sym : forall n u v,
  dyadic_inner_n n u v == dyadic_inner_n n v u.
Proof.
  intros n u v; unfold dyadic_inner_n; apply Qmult_comp; [reflexivity |].
  apply q_sum_ext_lt; intros i _; ring.
Qed.

Lemma dyadic_inner_ext : forall n u1 u2 v1 v2,
  (forall i, (i < dpow2 n)%nat -> u1 i == u2 i) ->
  (forall i, (i < dpow2 n)%nat -> v1 i == v2 i) ->
  dyadic_inner_n n u1 v1 == dyadic_inner_n n u2 v2.
Proof.
  intros n u1 u2 v1 v2 Hu Hv; unfold dyadic_inner_n; apply Qmult_comp; [reflexivity |].
  apply q_sum_ext_lt; intros i Hi; rewrite (Hu i Hi), (Hv i Hi); reflexivity.
Qed.

Lemma dyadic_norm2_nonneg : forall n u, 0 <= dyadic_norm2_n n u.
Proof.
  intros n u; unfold dyadic_norm2_n, dyadic_inner_n.
  apply Qmult_le_0_compat; [apply qpow2_inv_nonneg |].
  apply q_sum_nonneg; intro i; apply q_sq_nonneg.
Qed.

Lemma dyadic_inner_prolong1 : forall n u v,
  dyadic_inner_n (S n) (fun j => u (Nat.div2 j)) (fun j => v (Nat.div2 j)) ==
  dyadic_inner_n n u v.
Proof.
  intros n u v; unfold dyadic_inner_n.
  change (dpow2 (S n)) with (2 * dpow2 n)%nat; cbn [qpow2_inv].
  rewrite q_sum_pairs.
  assert (Hext :
    q_sum (fun i => u (Nat.div2 (2 * i)) * v (Nat.div2 (2 * i)) +
                    u (Nat.div2 (2 * i + 1)) * v (Nat.div2 (2 * i + 1))) (dpow2 n) ==
    2 * q_sum (fun i => u i * v i) (dpow2 n)).
  { rewrite <- q_sum_scale_l; apply q_sum_ext_lt; intros i _.
    assert (Hd0 : Nat.div2 (2 * i) = i) by apply Nat.div2_double.
    assert (Hd1 : Nat.div2 (2 * i + 1) = i)
      by (replace (2 * i + 1)%nat with (S (2 * i)) by lia; apply Nat.div2_succ_double).
    rewrite Hd0, Hd1; ring. }
  rewrite Hext; ring.
Qed.

Theorem dyadic_inner_prolong : forall n d u v,
  dyadic_inner_n (n + d) (fun j => u (div_pow2 d j)) (fun j => v (div_pow2 d j)) ==
  dyadic_inner_n n u v.
Proof.
  intros n d u v; induction d as [|d IH].
  - rewrite Nat.add_0_r; reflexivity.
  - rewrite Nat.add_succ_r; cbn [div_pow2].
    transitivity (dyadic_inner_n (n + d)
                    (fun j => u (div_pow2 d j)) (fun j => v (div_pow2 d j))).
    + exact (dyadic_inner_prolong1 (n + d)
               (fun j => u (div_pow2 d j)) (fun j => v (div_pow2 d j))).
    + exact IH.
Qed.

Lemma q_sum_delta_lt : forall (a : Q) (m M : nat),
  (m < M)%nat ->
  q_sum (fun i => if Nat.eqb i m then a else 0) M == a.
Proof.
  intros a m M; induction M as [|M' IH]; intro Hm; [lia |].
  cbn [q_sum]; destruct (Nat.eqb M' m) eqn:E.
  - apply Nat.eqb_eq in E; subst M'.
    assert (Hz : q_sum (fun i => if Nat.eqb i m then a else 0) m == 0).
    { transitivity (q_sum (fun _ => 0) m).
      - apply q_sum_ext_lt; intros i Hi;
          replace (Nat.eqb i m) with false by (symmetry; apply Nat.eqb_neq; lia); reflexivity.
      - rewrite q_sum_const_val; ring. }
    rewrite Hz; ring.
  - apply Nat.eqb_neq in E; rewrite (IH ltac:(lia)); ring.
Qed.

Lemma inner_with_haar_wavelet : forall (j m : nat) (u : nat -> Q),
  (m < dpow2 j)%nat ->
  dyadic_inner_n (S j) u (haar_wavelet_vals j m) ==
  qpow2_inv (S j) * (u (2 * m)%nat - u (2 * m + 1)%nat).
Proof.
  intros j m u Hm; unfold dyadic_inner_n.
  apply Qmult_comp; [reflexivity |].
  change (dpow2 (S j)) with (2 * dpow2 j)%nat.
  rewrite q_sum_pairs.
  transitivity (q_sum (fun i => if Nat.eqb i m
                                then u (2 * m)%nat - u (2 * m + 1)%nat
                                else 0) (dpow2 j)).
  - apply q_sum_ext_lt; intros i Hi.
    unfold haar_wavelet_vals.
    destruct (Nat.eqb i m) eqn:Eim.
    + apply Nat.eqb_eq in Eim; subst i.
      replace (Nat.eqb (2 * m) (2 * m)) with true by (symmetry; apply Nat.eqb_eq; lia).
      replace (Nat.eqb (2 * m + 1) (2 * m)) with false by (symmetry; apply Nat.eqb_neq; lia).
      replace (Nat.eqb (2 * m + 1) (2 * m + 1)) with true by (symmetry; apply Nat.eqb_eq; lia).
      ring.
    + apply Nat.eqb_neq in Eim.
      replace (Nat.eqb (2 * i) (2 * m)) with false by (symmetry; apply Nat.eqb_neq; lia).
      replace (Nat.eqb (2 * i) (2 * m + 1)) with false by (symmetry; apply Nat.eqb_neq; lia).
      replace (Nat.eqb (2 * i + 1) (2 * m)) with false by (symmetry; apply Nat.eqb_neq; lia).
      replace (Nat.eqb (2 * i + 1) (2 * m + 1)) with false by (symmetry; apply Nat.eqb_neq; lia).
      ring.
  - apply q_sum_delta_lt, Hm.
Qed.

Lemma div_pow2_compose : forall d1 d2 i : nat,
  div_pow2 d1 (div_pow2 d2 i) = div_pow2 (d2 + d1) i.
Proof.
  intros d1 d2; induction d2 as [|d2 IH]; intro i.
  - reflexivity.
  - cbn [div_pow2 Nat.add]; apply IH.
Qed.

(** ★★ EXACT RATIONAL NORMS OF ALL HAAR WAVELETS (||h_0||_2^2 = 1, ||h_{j,m}||_2^2 = 2^-j) *)
Theorem haar_norm_sq : forall k N : nat,
  (k < dpow2 N)%nat ->
  dyadic_inner_n N (haar_at_scale k N) (haar_at_scale k N) == haar_norm_sq_val k.
Proof.
  intros k N Hk.
  pose proof (proj2 (haar_scale_le_iff k N) Hk) as Hsc.
  unfold haar_at_scale.
  pose proof (dyadic_inner_prolong (haar_scale k) (N - haar_scale k)%nat
                (haar_base_vals k) (haar_base_vals k)) as Hpr.
  replace (haar_scale k + (N - haar_scale k))%nat with N in Hpr by lia.
  rewrite Hpr. clear Hpr Hk Hsc.
  destruct k as [|r]; cbn [haar_scale haar_base_vals haar_norm_sq_val].
  - unfold dyadic_inner_n; cbn [dpow2 qpow2_inv q_sum]; ring.
  - pose proof (haar_jm_pred_spec r) as Hspec.
    destruct (haar_jm_pred r) as [j m]; cbn [fst].
    destruct Hspec as [_ Hm].
    rewrite (inner_with_haar_wavelet j m (haar_wavelet_vals j m) Hm).
    unfold haar_wavelet_vals; cbn [qpow2_inv].
    replace (Nat.eqb (2 * m) (2 * m)) with true by (symmetry; apply Nat.eqb_eq; lia).
    replace (Nat.eqb (2 * m + 1) (2 * m)) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (Nat.eqb (2 * m + 1) (2 * m + 1)) with true by (symmetry; apply Nat.eqb_eq; lia).
    ring.
Qed.

(** ★★ PAIRWISE ORTHOGONALITY OF THE ENTIRE HAAR WAVELET SYSTEM (<h_k1, h_k2> = 0) *)
Theorem haar_orthogonal : forall k1 k2 N : nat,
  (k1 < dpow2 N)%nat -> (k2 < dpow2 N)%nat -> k1 <> k2 ->
  dyadic_inner_n N (haar_at_scale k1 N) (haar_at_scale k2 N) == 0.
Proof.
  assert (Hlt_case : forall k1 k2 N : nat,
    (k1 < k2)%nat -> (k2 < dpow2 N)%nat ->
    dyadic_inner_n N (haar_at_scale k1 N) (haar_at_scale k2 N) == 0).
  { intros k1 k2 N Hlt Hk2.
    destruct k2 as [|r2]; [lia |].
    pose proof (proj2 (haar_scale_le_iff (S r2) N) Hk2) as Hsc2.
    pose proof (proj2 (haar_scale_le_iff k1 N) ltac:(lia)) as Hsc1.
    pose proof (haar_jm_pred_spec r2) as Hsp2.
    destruct (haar_jm_pred r2) as [j2 m2] eqn:Er2.
    destruct Hsp2 as [Heq2 Hm2].
    assert (Hsc2_val : haar_scale (S r2) = S j2)
      by (cbn [haar_scale]; rewrite Er2; reflexivity).
    assert (Hsc1_le : (haar_scale k1 <= S j2)%nat).
    { destruct k1 as [|r1]; [cbn; lia |].
      pose proof (haar_jm_pred_spec r1) as Hsp1.
      destruct (haar_jm_pred r1) as [j1 m1] eqn:Er1.
      cbn [haar_scale]; rewrite Er1; cbn [fst].
      destruct Hsp1 as [Heq1 Hm1].
      destruct (Nat.le_gt_cases j1 j2) as [Hle | Hgt]; [lia | exfalso].
      pose proof (dpow2_mono (S j2) j1 Hgt) as Hdm; cbn [dpow2] in Hdm; lia. }
    set (d2 := (N - S j2)%nat).
    assert (HN_eq : N = (S j2 + d2)%nat) by lia.
    assert (Hred :
      dyadic_inner_n N (haar_at_scale k1 N) (haar_at_scale (S r2) N) ==
      dyadic_inner_n (S j2) (haar_at_scale k1 (S j2)) (haar_wavelet_vals j2 m2)).
    { transitivity
        (dyadic_inner_n (S j2 + d2)
           (fun i => haar_at_scale k1 (S j2) (div_pow2 d2 i))
           (fun i => haar_wavelet_vals j2 m2 (div_pow2 d2 i))).
      - rewrite <- HN_eq; apply dyadic_inner_ext; intros i Hi; unfold haar_at_scale.
        + rewrite div_pow2_compose.
          replace (d2 + (S j2 - haar_scale k1))%nat with (N - haar_scale k1)%nat by lia.
          reflexivity.
        + rewrite Hsc2_val; cbn [haar_base_vals]; rewrite Er2.
          replace (N - S j2)%nat with d2 by lia; reflexivity.
      - apply dyadic_inner_prolong. }
    rewrite Hred, (inner_with_haar_wavelet j2 m2 (haar_at_scale k1 (S j2)) Hm2).
    destruct (Nat.lt_ge_cases (haar_scale k1) (S j2)) as [Hcoarse | Hsame].
    - (* Coarse scale: haar_at_scale k1 (S j2) is constant on {2*m2, 2*m2 + 1}! *)
      unfold haar_at_scale.
      replace (S j2 - haar_scale k1)%nat with (S (j2 - haar_scale k1)) by lia.
      cbn [div_pow2].
      assert (Hd0 : Nat.div2 (2 * m2) = m2) by apply Nat.div2_double.
      assert (Hd1 : Nat.div2 (2 * m2 + 1) = m2)
        by (replace (2 * m2 + 1)%nat with (S (2 * m2)) by lia; apply Nat.div2_succ_double).
      rewrite Hd0, Hd1; ring.
    - (* Same scale S j2: k1 = S r1 with j1 = j2 and m1 < m2 (disjoint support!) *)
      destruct k1 as [|r1]; [cbn [haar_scale] in Hsame; lia |].
      pose proof (haar_jm_pred_spec r1) as Hsp1.
      destruct (haar_jm_pred r1) as [j1 m1] eqn:Er1.
      assert (Hj_eq : j1 = j2)
        by (cbn [haar_scale] in Hsame, Hsc1_le; rewrite Er1 in Hsame, Hsc1_le;
            cbn [fst] in *; lia).
      subst j1.
      destruct Hsp1 as [Heq1 Hm1].
      assert (Hm_ne : m1 <> m2) by lia.
      unfold haar_at_scale; cbn [haar_scale haar_base_vals]; rewrite Er1; cbn [fst].
      replace (S j2 - S j2)%nat with 0%nat by lia; cbn [div_pow2].
      unfold haar_wavelet_vals.
      replace (Nat.eqb (2 * m2) (2 * m1)) with false by (symmetry; apply Nat.eqb_neq; lia).
      replace (Nat.eqb (2 * m2) (2 * m1 + 1)) with false by (symmetry; apply Nat.eqb_neq; lia).
      replace (Nat.eqb (2 * m2 + 1) (2 * m1)) with false by (symmetry; apply Nat.eqb_neq; lia).
      replace (Nat.eqb (2 * m2 + 1) (2 * m1 + 1)) with false by (symmetry; apply Nat.eqb_neq; lia).
      ring. }
  intros k1 k2 N Hk1 Hk2 Hne.
  destruct (Nat.lt_trichotomy k1 k2) as [Hlt | [Heq | Hgt]]; [| congruence |].
  - exact (Hlt_case k1 k2 N Hlt Hk2).
  - rewrite dyadic_inner_sym; exact (Hlt_case k2 k1 N Hgt Hk1).
Qed.

(* ---- Section 3D: Haar Partial Sums = Dyadic Conditional Expectation,  *)
(*                  Exact Rational Parseval, and Convergence on C_unif   *)

Definition avg1 (v : nat -> Q) (i : nat) : Q :=
  (1#2) * (v (2 * i)%nat + v (2 * i + 1)%nat).

Fixpoint avg_down (d : nat) (v : nat -> Q) : nat -> Q :=
  match d with
  | 0%nat => v
  | S k => avg1 (avg_down k v)
  end.

Lemma avg_down_comm : forall d (v : nat -> Q) (i : nat),
  avg_down d (avg1 v) i == avg1 (avg_down d v) i.
Proof.
  induction d as [|d IH]; intros v i; [reflexivity |].
  cbn [avg_down]; unfold avg1 at 1 3; rewrite !IH; reflexivity.
Qed.

Lemma dyadic_inner_avg_adj : forall n d (v u : nat -> Q),
  dyadic_inner_n (n + d) v (fun r => u (div_pow2 d r)) ==
  dyadic_inner_n n (avg_down d v) u.
Proof.
  intros n d; revert n; induction d as [|d IH]; intros n v u.
  - rewrite Nat.add_0_r; reflexivity.
  - rewrite Nat.add_succ_r; cbn [div_pow2 avg_down].
    transitivity (dyadic_inner_n (n + d) (avg1 v) (fun p => u (div_pow2 d p))).
    + unfold dyadic_inner_n, avg1.
      change (dpow2 (S (n + d))) with (2 * dpow2 (n + d))%nat; cbn [qpow2_inv].
      rewrite q_sum_pairs.
      assert (Hext :
        q_sum (fun i => v (2 * i)%nat * u (div_pow2 d (Nat.div2 (2 * i))) +
                        v (2 * i + 1)%nat * u (div_pow2 d (Nat.div2 (2 * i + 1))))
              (dpow2 (n + d)) ==
        2 * q_sum (fun i => (1#2) * (v (2 * i)%nat + v (2 * i + 1)%nat) * u (div_pow2 d i))
                  (dpow2 (n + d))).
      { rewrite <- q_sum_scale_l; apply q_sum_ext_lt; intros i _.
        assert (Hd0 : Nat.div2 (2 * i) = i) by apply Nat.div2_double.
        assert (Hd1 : Nat.div2 (2 * i + 1) = i)
          by (replace (2 * i + 1)%nat with (S (2 * i)) by lia; apply Nat.div2_succ_double).
        rewrite Hd0, Hd1; ring. }
      rewrite Hext; ring.
    + rewrite IH.
      apply dyadic_inner_ext; intros i _; [apply avg_down_comm | reflexivity].
Qed.

Definition haar_coeff_n (N : nat) (v : nat -> Q) (k : nat) : Q :=
  dyadic_inner_n N v (haar_at_scale k N) / haar_norm_sq_val k.

Lemma haar_coeff_0_eq_avg : forall N v,
  haar_coeff_n N v 0 == avg_down N v 0.
Proof.
  intros N v; unfold haar_coeff_n, haar_at_scale; cbn [haar_scale haar_base_vals haar_norm_sq_val].
  replace (N - 0)%nat with N by lia.
  pose proof (dyadic_inner_avg_adj 0 N v (fun _ => 1)) as Hadj.
  cbn [Nat.add] in Hadj; rewrite Hadj.
  unfold dyadic_inner_n; cbn [dpow2 qpow2_inv q_sum]; field.
Qed.

Lemma haar_coeff_detail_eq_diff : forall N v j m,
  (S j <= N)%nat -> (m < dpow2 j)%nat ->
  haar_coeff_n N v (dpow2 j + m) ==
  (1#2) * (avg_down (N - S j) v (2 * m)%nat - avg_down (N - S j) v (2 * m + 1)%nat).
Proof.
  intros N v j m HjN Hm.
  pose proof (dpow2_pos j) as Hjp.
  pose proof (haar_jm_of_index j m Hm) as Hjm.
  unfold haar_coeff_n, haar_at_scale.
  replace (dpow2 j + m)%nat with (S (pred (dpow2 j + m))) by lia.
  cbn [haar_scale haar_base_vals haar_norm_sq_val]; rewrite Hjm; cbn [fst].
  set (d := (N - S j)%nat).
  assert (HN_eq : N = (S j + d)%nat) by lia.
  rewrite HN_eq at 1.
  rewrite (dyadic_inner_avg_adj (S j) d v (haar_wavelet_vals j m)).
  rewrite (inner_with_haar_wavelet j m (avg_down d v) Hm).
  cbn [qpow2_inv].
  pose proof (qpow2_inv_pos j); field; lra.
Qed.

(** Partial sum of the single N-independent Haar basis in SI.StepFun! *)
Fixpoint haar_series_sf (c : nat -> Q) (K : nat) : SI.StepFun :=
  match K with
  | 0%nat => []
  | S k => haar_series_sf c k ++ SI.step_fun_scale (c k) (haar_step_fun k)
  end.

Lemma haar_series_sf_inside : forall c K, inside 0 1 (haar_series_sf c K).
Proof.
  intros c K; induction K as [|k IH]; cbn [haar_series_sf]; [constructor |].
  apply inside_app; [exact IH | apply inside_scale, haar_no_N_rebuild_inside].
Qed.

Lemma haar_series_sf_eval_sum : forall c K x,
  step_eval (haar_series_sf c K) x ==
  q_sum (fun k => c k * step_eval (haar_step_fun k) x) K.
Proof.
  intros c K x; induction K as [|k IH]; cbn [haar_series_sf q_sum]; [reflexivity |].
  rewrite step_eval_app, step_eval_scale, IH; reflexivity.
Qed.

Lemma haar_detail_layer_eval : forall (c_m : nat -> Q) (j : nat) (x : Q),
  q_sum (fun m => c_m m * step_eval (haar_step_fun (dpow2 j + m)) x) (dpow2 j) ==
  step_eval (dyadic_sf 0 1 Qle_0_1 (S j)
    (fun r => (if Nat.even r then 1 else -(1)) * c_m (Nat.div2 r))) x.
Proof.
  intros c_m j x.
  rewrite dyadic_sf_eval_sum.
  change (dpow2 (S j)) with (2 * dpow2 j)%nat.
  rewrite q_sum_pairs.
  apply q_sum_ext_lt; intros m Hm.
  pose proof (dpow2_pos j) as Hjp.
  pose proof (haar_jm_of_index j m Hm) as Hjm.
  unfold haar_step_fun.
  replace (dpow2 j + m)%nat with (S (pred (dpow2 j + m))) by lia.
  cbn [haar_scale haar_base_vals]; rewrite Hjm; cbn [fst].
  rewrite dyadic_sf_eval_sum.
  change (dpow2 (S j)) with (2 * dpow2 j)%nat.
  rewrite q_sum_pairs.
  assert (Hwave :
    q_sum (fun p => haar_wavelet_vals j m (2 * p)%nat * chi_dcell 0 1 (S j) (2 * p)%nat x +
                    haar_wavelet_vals j m (2 * p + 1)%nat * chi_dcell 0 1 (S j) (2 * p + 1)%nat x)
          (dpow2 j) ==
    chi_dcell 0 1 (S j) (2 * m)%nat x - chi_dcell 0 1 (S j) (2 * m + 1)%nat x).
  { transitivity (q_sum (fun p => if Nat.eqb p m
                                  then chi_dcell 0 1 (S j) (2 * m)%nat x -
                                       chi_dcell 0 1 (S j) (2 * m + 1)%nat x
                                  else 0) (dpow2 j)).
    - apply q_sum_ext_lt; intros p Hp; unfold haar_wavelet_vals.
      destruct (Nat.eqb p m) eqn:Epm.
      + apply Nat.eqb_eq in Epm; subst p.
        replace (Nat.eqb (2 * m) (2 * m)) with true by (symmetry; apply Nat.eqb_eq; lia).
        replace (Nat.eqb (2 * m + 1) (2 * m)) with false by (symmetry; apply Nat.eqb_neq; lia).
        replace (Nat.eqb (2 * m + 1) (2 * m + 1)) with true by (symmetry; apply Nat.eqb_eq; lia).
        ring.
      + apply Nat.eqb_neq in Epm.
        replace (Nat.eqb (2 * p) (2 * m)) with false by (symmetry; apply Nat.eqb_neq; lia).
        replace (Nat.eqb (2 * p) (2 * m + 1)) with false by (symmetry; apply Nat.eqb_neq; lia).
        replace (Nat.eqb (2 * p + 1) (2 * m)) with false by (symmetry; apply Nat.eqb_neq; lia).
        replace (Nat.eqb (2 * p + 1) (2 * m + 1)) with false by (symmetry; apply Nat.eqb_neq; lia).
        ring.
    - apply q_sum_delta_lt, Hm. }
  rewrite Hwave.
  assert (Hev0 : Nat.even (2 * m) = true)
    by (replace (2 * m)%nat with (0 + 2 * m)%nat by lia; apply Nat.even_add_mul_2).
  assert (Hev1 : Nat.even (2 * m + 1) = false)
    by (replace (2 * m + 1)%nat with (1 + 2 * m)%nat by lia; apply Nat.even_add_mul_2).
  assert (Hd0 : Nat.div2 (2 * m) = m) by apply Nat.div2_double.
  assert (Hd1 : Nat.div2 (2 * m + 1) = m)
    by (replace (2 * m + 1)%nat with (S (2 * m)) by lia; apply Nat.div2_succ_double).
  rewrite Hev0, Hev1, Hd0, Hd1; ring.
Qed.

(** ★★ HAAR PARTIAL SUM = DYADIC CONDITIONAL EXPECTATION AT EVERY SCALE n <= N *)
Theorem haar_partial_sum_is_dyadic_avg : forall (N n : nat) (v : nat -> Q) (x : Q),
  (n <= N)%nat ->
  step_eval (haar_series_sf (haar_coeff_n N v) (dpow2 n)) x ==
  step_eval (dyadic_sf 0 1 Qle_0_1 n (avg_down (N - n) v)) x.
Proof.
  intros N n v x; induction n as [|n IH]; intro HnN.
  - cbn [dpow2 haar_series_sf]; rewrite step_eval_app, step_eval_scale; cbn [step_eval].
    replace (N - 0)%nat with N by lia.
    rewrite haar_coeff_0_eq_avg.
    unfold haar_step_fun; cbn [haar_scale haar_base_vals].
    rewrite !dyadic_sf_eval_sum; cbn [dpow2 q_sum]; ring.
  - replace (dpow2 (S n)) with (dpow2 n + dpow2 n)%nat by (cbn [dpow2]; lia).
    rewrite haar_series_sf_eval_sum, q_sum_split_at, <- haar_series_sf_eval_sum.
    rewrite (IH ltac:(lia)).
    assert (Hdet :
      q_sum (fun m => haar_coeff_n N v (dpow2 n + m) *
                      step_eval (haar_step_fun (dpow2 n + m)) x) (dpow2 n) ==
      q_sum (fun m => ((1#2) * (avg_down (N - S n) v (2 * m)%nat -
                                avg_down (N - S n) v (2 * m + 1)%nat)) *
                      step_eval (haar_step_fun (dpow2 n + m)) x) (dpow2 n)).
    { apply q_sum_ext_lt; intros m Hm.
      rewrite (haar_coeff_detail_eq_diff N v n m HnN Hm); reflexivity. }
    rewrite Hdet, haar_detail_layer_eval.
    rewrite (dyadic_sf_prolong1 0 1 Qle_0_1 n (avg_down (N - n) v) x).
    rewrite <- dyadic_sf_eval_add.
    apply dyadic_sf_eval_ext; intros r Hr.
    replace (N - n)%nat with (S (N - S n)) by lia.
    cbn [avg_down]; unfold avg1.
    pose proof (Nat.div2_odd r) as Hr_odd.
    destruct (Nat.even r) eqn:Eev.
    + assert (Hodd_f : Nat.odd r = false)
        by (unfold Nat.odd; rewrite Eev; reflexivity).
      rewrite Hodd_f in Hr_odd; cbn [Nat.b2n] in Hr_odd.
      set (q := Nat.div2 r) in *; assert (Hr_eq : r = (2 * q)%nat) by lia.
      rewrite Hr_eq; ring.
    + assert (Hodd_t : Nat.odd r = true)
        by (unfold Nat.odd; rewrite Eev; reflexivity).
      rewrite Hodd_t in Hr_odd; cbn [Nat.b2n] in Hr_odd.
      set (q := Nat.div2 r) in *; assert (Hr_eq : r = (2 * q + 1)%nat) by lia.
      rewrite Hr_eq; ring.
Qed.

(** ★★ EXACT COMPLETENESS ON ALL DYADIC STEP FUNCTIONS (n = N) *)
Corollary haar_completeness_dyadic : forall (N : nat) (v : nat -> Q) (x : Q),
  step_eval (haar_series_sf (haar_coeff_n N v) (dpow2 N)) x ==
  step_eval (dyadic_sf 0 1 Qle_0_1 N v) x.
Proof.
  intros N v x.
  rewrite (haar_partial_sum_is_dyadic_avg N N v x (Nat.le_refl N)).
  replace (N - N)%nat with 0%nat by lia; reflexivity.
Qed.

(** Local Haar Butterfly Energy Identity:
    (L^2 + R^2)/2 == ((L + R)/2)^2 + ((L - R)/2)^2 *)
Lemma haar_butterfly_energy : forall L R : Q,
  (1#2) * (L * L + R * R) ==
  ((1#2) * (L + R)) * ((1#2) * (L + R)) +
  ((1#2) * (L - R)) * ((1#2) * (L - R)).
Proof. intros L R; ring. Qed.

(** ★★ EXACT RATIONAL PARSEVAL IDENTITY FOR THE HAAR WAVELET SYSTEM (0 AXIOMS) *)
Theorem haar_parseval_scale_n : forall (N n : nat) (v : nat -> Q),
  (n <= N)%nat ->
  q_sum (fun k => haar_coeff_n N v k * haar_coeff_n N v k * haar_norm_sq_val k) (dpow2 n) ==
  dyadic_norm2_n n (avg_down (N - n) v).
Proof.
  intros N n v; induction n as [|n IH]; intro HnN.
  - cbn [dpow2 q_sum haar_norm_sq_val].
    replace (N - 0)%nat with N by lia.
    rewrite haar_coeff_0_eq_avg.
    unfold dyadic_norm2_n, dyadic_inner_n; cbn [dpow2 qpow2_inv q_sum]; ring.
  - replace (dpow2 (S n)) with (dpow2 n + dpow2 n)%nat by (cbn [dpow2]; lia).
    rewrite q_sum_split_at, (IH ltac:(lia)).
    replace (N - n)%nat with (S (N - S n)) by lia.
    set (A := avg_down (N - S n) v).
    assert (Hdet :
      q_sum (fun m => haar_coeff_n N v (dpow2 n + m) *
                      haar_coeff_n N v (dpow2 n + m) *
                      haar_norm_sq_val (dpow2 n + m)) (dpow2 n) ==
      qpow2_inv n *
      q_sum (fun m => ((1#2) * (A (2 * m)%nat - A (2 * m + 1)%nat)) *
                      ((1#2) * (A (2 * m)%nat - A (2 * m + 1)%nat))) (dpow2 n)).
    { rewrite <- q_sum_scale_l; apply q_sum_ext_lt; intros m Hm.
      pose proof (dpow2_pos n) as Hnp.
      pose proof (haar_jm_of_index n m Hm) as Hjm.
      rewrite (haar_coeff_detail_eq_diff N v n m HnN Hm).
      unfold haar_norm_sq_val; replace (dpow2 n + m)%nat with (S (pred (dpow2 n + m))) by lia.
      rewrite Hjm; cbn [fst]; fold A; ring. }
    rewrite Hdet.
    unfold dyadic_norm2_n, dyadic_inner_n; cbn [avg_down]; fold A.
    change (dpow2 (S n)) with (2 * dpow2 n)%nat; cbn [qpow2_inv].
    rewrite q_sum_pairs.
    transitivity (qpow2_inv n *
      q_sum (fun m => avg1 A m * avg1 A m +
                      ((1#2) * (A (2 * m)%nat - A (2 * m + 1)%nat)) *
                      ((1#2) * (A (2 * m)%nat - A (2 * m + 1)%nat))) (dpow2 n)).
    + rewrite q_sum_add; ring.
    + transitivity (qpow2_inv n *
        q_sum (fun m => (1#2) * (A (2 * m)%nat * A (2 * m)%nat +
                                 A (2 * m + 1)%nat * A (2 * m + 1)%nat)) (dpow2 n)).
      * apply Qmult_comp; [reflexivity |].
        apply q_sum_ext_lt; intros m _; unfold avg1; ring.
      * rewrite q_sum_scale_l; ring.
Qed.

Corollary haar_parseval_exact : forall (N : nat) (v : nat -> Q),
  q_sum (fun k => haar_coeff_n N v k * haar_coeff_n N v k * haar_norm_sq_val k) (dpow2 N) ==
  dyadic_norm2_n N v.
Proof.
  intros N v.
  rewrite (haar_parseval_scale_n N N v (Nat.le_refl N)).
  replace (N - N)%nat with 0%nat by lia; reflexivity.
Qed.

(** Haar Projection & Uniform / L2 / L1 Convergence for C_unif([0, 1]) *)
Definition haar_ucont_stage (f : Q -> Q) (n : nat) : SI.StepFun :=
  haar_series_sf (haar_coeff_n n (fun i => f (d_pt 0 1 n i))) (dpow2 n).

Lemma l1_close_eval_compat : forall a b f1 f2 g1 g2 eps,
  (forall x, step_eval f1 x == step_eval f2 x) ->
  (forall x, step_eval g1 x == step_eval g2 x) ->
  l1_close a b f2 g2 eps ->
  l1_close a b f1 g1 eps.
Proof.
  intros a b f1 f2 g1 g2 eps Hf Hg [h [Hin [Hev Hn]]].
  exists h; split; [exact Hin | split; [| exact Hn]].
  intro x; rewrite (Hf x), (Hg x); exact (Hev x).
Qed.

Lemma haar_ucont_stage_eval : forall (f : Q -> Q) (n : nat) (x : Q),
  step_eval (haar_ucont_stage f n) x ==
  step_eval (ucont_dyadic_stage f 0 1 (Qlt_le_weak 0 1 zero_lt_one_Q) n) x.
Proof.
  intros f n x. unfold haar_ucont_stage, ucont_dyadic_stage.
  rewrite haar_completeness_dyadic.
  rewrite !dyadic_sf_eval_sum; reflexivity.
Qed.

Definition haar_ucont_l1 (f : Q -> Q) (Hu : ucont_on f 0 1) : L1On 0 1.
Proof.
  refine (mkL1On 0 1 (haar_ucont_stage f)
                     (fun n => haar_series_sf_inside _ _) _).
  intros eps Heps.
  destruct (ucont_dyadic_stage_cauchy f 0 1 zero_lt_one_Q Hu eps Heps) as [N HN].
  exists N; intros m n Hm Hn.
  apply (l1_close_eval_compat 0 1 _ _ _ _ eps
           (haar_ucont_stage_eval f m) (haar_ucont_stage_eval f n)).
  apply HN; assumption.
Defined.

(** ★★ MULTISCALE HAAR CONVERGENCE ON C_unif([0, 1]) (UNIFORM, L2, AND L1On):
       For every uniformly continuous f on [0, 1], its Haar expansion
       (in the fixed N-independent basis haar_step_fun) converges:
       (1) UNIFORMLY on [0, 1];
       (2) in L^2([0, 1]); and
       (3) in L1On 0 1 to ucont_to_l1_on f (hence integral = Lebesgue = Riemann)! *)
Theorem haar_converges_ucont : forall (f : Q -> Q) (Hu : ucont_on f 0 1),
  (* 1. Uniform convergence on [0, 1] *)
  (forall eps : Q, 0 < eps ->
     exists N : nat, forall n : nat, (N <= n)%nat ->
       forall x : Q, 0 <= x -> x <= 1 ->
         Qabs (step_eval (haar_ucont_stage f n) x - f x) < eps) /\
  (* 2. L^2 Cauchy convergence *)
  (forall eps : Q, 0 < eps ->
     exists N : nat, forall m n : nat, (N <= m)%nat -> (m <= n)%nat ->
       dyadic_norm2_n n (fun j =>
         f (d_pt 0 1 n j) - f (d_pt 0 1 m (div_pow2 (n - m) j))) < eps) /\
  (* 3. L1On equivalence & Lebesgue/Riemann integral agreement *)
  l1_on_equiv (haar_ucont_l1 f Hu) (ucont_to_l1_on f 0 1 zero_lt_one_Q Hu) /\
  on_integral (haar_ucont_l1 f Hu) ~~ PL.lebesgue_process f 0 1.
Proof.
  intros f Hu. pose proof (proj2 Hu) as Hmod_all.
  split; [| split; [| split]].
  - (* 1. Uniform convergence on [0, 1] *)
    intros eps Heps.
    destruct (Hmod_all (eps * (1#2)) ltac:(lra)) as [delta [Hdelta Hmod]].
    destruct (qpow2_inv_small delta Hdelta) as [N HN].
    exists N; intros n Hn x Hx0 Hx1.
    rewrite haar_ucont_stage_eval.
    unfold ucont_dyadic_stage; rewrite dyadic_sf_eval_sum.
    pose proof (chi_dcell_partition_of_unity 0 1 (Qlt_le_weak 0 1 zero_lt_one_Q) n x Hx0 Hx1)
      as Hpou.
    assert (Hdiff :
      q_sum (fun i => f (d_pt 0 1 n i) * chi_dcell 0 1 n i x) (dpow2 n) - f x ==
      q_sum (fun i => (f (d_pt 0 1 n i) - f x) * chi_dcell 0 1 n i x) (dpow2 n)).
    { transitivity
        (q_sum (fun i => f (d_pt 0 1 n i) * chi_dcell 0 1 n i x) (dpow2 n) -
         f x * q_sum (fun i => chi_dcell 0 1 n i x) (dpow2 n)).
      - rewrite Hpou; ring.
      - rewrite <- q_sum_scale_l, <- q_sum_minus.
        apply q_sum_ext_lt; intros i _; ring. }
    rewrite (Qabs_wd _ _ Hdiff).
    rewrite (q_sum_disjoint_01_abs
               (fun i => f (d_pt 0 1 n i) - f x) (fun i => chi_dcell 0 1 n i x) (dpow2 n)
               (fun i _ => chi_dcell_01 0 1 n i x)
               (fun i j Hi Hj Hne => chi_dcell_disjoint 0 1 Qle_0_1 n i j x Hi Hj Hne)).
    assert (Hle_sum :
      q_sum (fun i => Qabs (f (d_pt 0 1 n i) - f x) * chi_dcell 0 1 n i x) (dpow2 n) <=
      q_sum (fun i => (eps * (1#2)) * chi_dcell 0 1 n i x) (dpow2 n)).
    { apply q_sum_le_lt; intros i Hi.
      destruct (chi_dcell_01 0 1 n i x) as [Hz | Ho]; [rewrite Hz; lra |].
      rewrite Ho.
      assert (Hstep : d_step_len 0 1 n < delta)
        by (unfold d_step_len; pose proof (HN n Hn); lra).
      assert (Hx_near : Qabs (d_pt 0 1 n i - x) < delta).
      { destruct (chi_dcell_1_interval 0 1 n i x Hi Ho) as [[_ [Hl Hr]] | [_ [Hl Hr]]];
          pose proof (d_pt_succ 0 1 n i);
          apply Qabs_Qlt_condition; split; nra. }
      pose proof (d_pt_in_seg 0 1 n i Qle_0_1 ltac:(lia)) as [Hp0 Hp1].
      pose proof (Hmod (d_pt 0 1 n i) x Hp0 Hp1 Hx0 Hx1 Hx_near); lra. }
    rewrite q_sum_scale_l, Hpou in Hle_sum; lra.
  - (* 2. L^2 Cauchy convergence *)
    intros eps Heps.
    assert (He2 : 0 < eps * (1#2)) by lra.
    (* Note: we cannot take sqrt(eps), so pick eps1 <= min(1, eps/2), then eps1^2 <= eps/2 < eps! *)
    set (eps1 := Qmin 1 (eps * (1#2))).
    assert (Heps1_pos : 0 < eps1)
      by (unfold eps1; destruct (Q.min_spec 1 (eps * (1#2))) as [[_ E]|[_ E]]; rewrite E; lra).
    assert (Heps1_le1 : eps1 <= 1) by apply Q.le_min_l.
    assert (Heps1_le2 : eps1 <= eps * (1#2)) by apply Q.le_min_r.
    destruct (Hmod_all eps1 Heps1_pos) as [delta [Hdelta Hmod]].
    destruct (qpow2_inv_small delta Hdelta) as [N HN].
    exists N; intros m n Hm Hmn.
    unfold dyadic_norm2_n, dyadic_inner_n.
    set (d := (n - m)%nat).
    assert (Hn_eq : n = (m + d)%nat) by lia.
    assert (Hbd :
      q_sum (fun j => (f (d_pt 0 1 n j) - f (d_pt 0 1 m (div_pow2 d j))) *
                      (f (d_pt 0 1 n j) - f (d_pt 0 1 m (div_pow2 d j)))) (dpow2 n) <=
      q_sum (fun _ => eps1 * eps1) (dpow2 n)).
    { apply q_sum_le_lt; intros j Hj.
      assert (Hstep : d_step_len 0 1 m < delta)
        by (unfold d_step_len; pose proof (HN m Hm); lra).
      assert (Hj' : (j < dpow2 (m + d))%nat) by (rewrite <- Hn_eq; exact Hj).
      pose proof (div_pow2_bound d m j Hj') as Hdiv.
      destruct (d_pt_prolong_le_step 0 1 Qle_0_1 m d j) as [Hlo Hhi].
      rewrite <- Hn_eq in Hlo, Hhi.
      assert (Hnear : Qabs (d_pt 0 1 n j - d_pt 0 1 m (div_pow2 d j)) < delta)
        by (rewrite Qabs_pos by lra; lra).
      pose proof (d_pt_in_seg 0 1 n j Qle_0_1 ltac:(lia)) as [Ha1 Hb1].
      pose proof (d_pt_in_seg 0 1 m (div_pow2 d j) Qle_0_1 ltac:(lia)) as [Ha2 Hb2].
      pose proof (Hmod _ _ Ha1 Hb1 Ha2 Hb2 Hnear) as Hdf.
      set (df := f (d_pt 0 1 n j) - f (d_pt 0 1 m (div_pow2 d j))) in *.
      apply Qabs_Qlt_condition in Hdf. nra. }
    rewrite q_sum_const_val in Hbd.
    pose proof (qpow2_inv_pos n) as Hqp.
    pose proof (dpow2_Q_inv n) as Hinv.
    assert (Hprod :
      qpow2_inv n *
      q_sum (fun j => (f (d_pt 0 1 n j) - f (d_pt 0 1 m (div_pow2 d j))) *
                      (f (d_pt 0 1 n j) - f (d_pt 0 1 m (div_pow2 d j)))) (dpow2 n) <=
      qpow2_inv n * (inject_Z (Z.of_nat (dpow2 n)) * (eps1 * eps1)))
      by (apply qmult_le_compat_l; [exact Hbd | lra]).
    assert (Hsimp : qpow2_inv n * (inject_Z (Z.of_nat (dpow2 n)) * (eps1 * eps1)) == eps1 * eps1)
      by (transitivity ((inject_Z (Z.of_nat (dpow2 n)) * qpow2_inv n) * (eps1 * eps1));
          [ring | rewrite Hinv; ring]).
    assert (Hsq_lt : eps1 * eps1 < eps) by nra.
    lra.
  - (* 3. l1_on_equiv *)
    intros eps Heps; exists 0%nat; intros n _.
    apply l1_close_same_function; [exact Heps | apply haar_ucont_stage_eval].
  - (* 4. Integral agreement *)
    assert (Heqv : l1_on_equiv (haar_ucont_l1 f Hu)
                               (ucont_to_l1_on f 0 1 zero_lt_one_Q Hu)).
    { intros eps Heps; exists 0%nat; intros n _.
      apply l1_close_same_function; [exact Heps | apply haar_ucont_stage_eval]. }
    pose proof (l1_on_equiv_integral 0 1 _ _ zero_lt_one_Q Heqv) as Hint1.
    pose proof (proj1 (ucont_lebesgue_eq_riemann f 0 1 zero_lt_one_Q Hu)) as Hint2.
    intros eps Heps.
    destruct (Hint1 (eps * (1#2)) ltac:(lra)) as [N1 HN1].
    destruct (Hint2 (eps * (1#2)) ltac:(lra)) as [N2 HN2].
    exists (Nat.max N1 N2); intros n Hn.
    pose proof (HN1 n ltac:(lia)) as E1; pose proof (HN2 n ltac:(lia)) as E2.
    apply Qabs_Qlt_condition in E1; apply Qabs_Qlt_condition in E2;
    apply Qabs_Qlt_condition; split; nra.
Qed.

(* ===================================================================== *)
(*  PART IV: CONSTRUCTIVE MARTINGALE RADON-NIKODYM THEOREM ON            *)
(*           PROJECTIVE DYADIC MEASURE TOWERS (Part VI, Direction VI-D)  *)
(* ===================================================================== *)

(* ---- Section 4A: Projective Dyadic Measure Towers & Martingales ----- *)

Record DyadicMeasureTower := mkDyadicMeasureTower {
  dm_mass : nat -> nat -> Q;
  dm_nonneg : forall n i : nat, (i < dpow2 n)%nat -> 0 <= dm_mass n i;
  dm_compat : forall n i : nat, (i < dpow2 n)%nat ->
    dm_mass n i == dm_mass (S n) (2 * i)%nat + dm_mass (S n) (2 * i + 1)%nat
}.

Lemma dm_total_mass_const : forall (mu : DyadicMeasureTower) (n : nat),
  q_sum (dm_mass mu n) (dpow2 n) == dm_mass mu 0 0.
Proof.
  intros mu n; induction n as [|n IH].
  - cbn [dpow2 q_sum]; ring.
  - change (dpow2 (S n)) with (2 * dpow2 n)%nat.
    rewrite q_sum_pairs.
    transitivity (q_sum (dm_mass mu n) (dpow2 n)).
    + apply q_sum_ext_lt; intros i Hi; symmetry; apply (dm_compat mu n i Hi).
    + exact IH.
Qed.

(** Stagewise Radon-Nikodym density f_n(x) = 2^n * mu(I_{n,i}) on I_{n,i} *)
Definition rn_val (mu : DyadicMeasureTower) (n i : nat) : Q :=
  inject_Z (Z.of_nat (dpow2 n)) * dm_mass mu n i.

Definition rn_step_fun (mu : DyadicMeasureTower) (n : nat) : SI.StepFun :=
  dyadic_sf 0 1 Qle_0_1 n (rn_val mu n).

Lemma rn_step_fun_inside : forall mu n, inside 0 1 (rn_step_fun mu n).
Proof. intros mu n; apply dyadic_sf_inside. Qed.

Lemma rn_step_fun_total_integral : forall (mu : DyadicMeasureTower) (n : nat),
  SI.step_fun_integral (rn_step_fun mu n) == dm_mass mu 0 0.
Proof.
  intros mu n; unfold rn_step_fun; rewrite dyadic_sf_integral.
  unfold d_step_len, rn_val.
  rewrite q_sum_scale_l, dm_total_mass_const.
  pose proof (dpow2_Q_inv n) as Hinv.
  transitivity ((inject_Z (Z.of_nat (dpow2 n)) * qpow2_inv n) * dm_mass mu 0 0);
    [ring | rewrite Hinv; ring].
Qed.

(** ★★ MARTINGALE CONDITIONAL-EXPECTATION PROPERTY OF STAGE DENSITIES *)
Theorem rn_martingale_property : forall (mu : DyadicMeasureTower) (n i : nat),
  (i < dpow2 n)%nat ->
  rn_val mu n i == avg1 (rn_val mu (S n)) i.
Proof.
  intros mu n i Hi.
  unfold avg1, rn_val.
  change (dpow2 (S n)) with (2 * dpow2 n)%nat.
  rewrite inject_Z_of_nat_mul; change (inject_Z (Z.of_nat 2)) with 2.
  pose proof (dm_compat mu n i Hi) as Hc.
  transitivity (inject_Z (Z.of_nat (dpow2 n)) *
                (dm_mass mu (S n) (2 * i)%nat + dm_mass mu (S n) (2 * i + 1)%nat));
    [rewrite <- Hc; reflexivity | ring].
Qed.

Lemma rn_avg_down_martingale : forall (mu : DyadicMeasureTower) (n d i : nat),
  (i < dpow2 n)%nat ->
  avg_down d (rn_val mu (n + d)) i == rn_val mu n i.
Proof.
  intros mu n d; revert n; induction d as [|d IH]; intros n i Hi.
  - rewrite Nat.add_0_r; reflexivity.
  - rewrite Nat.add_succ_r; cbn [avg_down]; unfold avg1.
    change (S (n + d)) with (S n + d)%nat.
    assert (Hi0 : (2 * i < dpow2 (S n))%nat) by (cbn [dpow2]; lia).
    assert (Hi1 : (2 * i + 1 < dpow2 (S n))%nat) by (cbn [dpow2]; lia).
    rewrite (IH (S n) (2 * i)%nat Hi0), (IH (S n) (2 * i + 1)%nat Hi1).
    symmetry; exact (rn_martingale_property mu n i Hi).
Qed.

Theorem rn_inner_prolong : forall (mu : DyadicMeasureTower) (n d : nat) (u : nat -> Q),
  dyadic_inner_n (n + d) (rn_val mu (n + d)) (fun r => u (div_pow2 d r)) ==
  dyadic_inner_n n (rn_val mu n) u.
Proof.
  intros mu n d u.
  rewrite dyadic_inner_avg_adj.
  apply dyadic_inner_ext; intros i Hi; [apply rn_avg_down_martingale, Hi | reflexivity].
Qed.

(** Single N-independent Haar coefficients of a DyadicMeasureTower *)
Definition haar_coeff_tower (mu : DyadicMeasureTower) (k : nat) : Q :=
  match k with
  | 0%nat => dm_mass mu 0 0
  | S r =>
      let '(j, m) := haar_jm_pred r in
      inject_Z (Z.of_nat (dpow2 j)) *
      (dm_mass mu (S j) (2 * m)%nat - dm_mass mu (S j) (2 * m + 1)%nat)
  end.

Lemma haar_coeff_tower_agrees : forall (mu : DyadicMeasureTower) (N k : nat),
  (k < dpow2 N)%nat ->
  haar_coeff_n N (rn_val mu N) k == haar_coeff_tower mu k.
Proof.
  intros mu N [|r] Hk.
  - rewrite haar_coeff_0_eq_avg.
    pose proof (rn_avg_down_martingale mu 0 N 0 ltac:(cbn; lia)) as Hm.
    cbn [Nat.add] in Hm; rewrite Hm.
    unfold rn_val, haar_coeff_tower; cbn [dpow2]; change (inject_Z (Z.of_nat 1)) with 1; ring.
  - pose proof (proj2 (haar_scale_le_iff (S r) N) Hk) as Hsc.
    pose proof (haar_jm_pred_spec r) as Hsp.
    destruct (haar_jm_pred r) as [j m] eqn:Er.
    cbn [haar_scale] in Hsc; rewrite Er in Hsc; cbn [fst] in Hsc.
    destruct Hsp as [Heq Hm].
    rewrite Heq at 1.
    rewrite (haar_coeff_detail_eq_diff N (rn_val mu N) j m Hsc Hm).
    set (d := (N - S j)%nat).
    assert (HN_eq : N = (S j + d)%nat) by lia.
    assert (Hm0 : (2 * m < dpow2 (S j))%nat) by (cbn [dpow2]; lia).
    assert (Hm1 : (2 * m + 1 < dpow2 (S j))%nat) by (cbn [dpow2]; lia).
    pose proof (rn_avg_down_martingale mu (S j) d (2 * m)%nat Hm0) as Ha0.
    pose proof (rn_avg_down_martingale mu (S j) d (2 * m + 1)%nat Hm1) as Ha1.
    rewrite <- HN_eq in Ha0, Ha1.
    fold d; rewrite Ha0, Ha1.
    cbn [haar_coeff_tower]; rewrite Er.
    unfold rn_val; change (dpow2 (S j)) with (2 * dpow2 j)%nat.
    rewrite inject_Z_of_nat_mul; change (inject_Z (Z.of_nat 2)) with 2; ring.
Qed.

(** ★★ EXACT HAAR MARTINGALE REPRESENTATION OF RADON-NIKODYM STAGES:
       With ONE fixed rational sequence haar_coeff_tower mu : nat -> Q,
       the 2^n-term Haar series equals rn_step_fun mu n everywhere! *)
Theorem rn_eq_haar_partial_sum : forall (mu : DyadicMeasureTower) (n : nat) (x : Q),
  step_eval (rn_step_fun mu n) x ==
  step_eval (haar_series_sf (haar_coeff_tower mu) (dpow2 n)) x.
Proof.
  intros mu n x. unfold rn_step_fun.
  rewrite <- haar_completeness_dyadic.
  rewrite !haar_series_sf_eval_sum.
  apply q_sum_ext_lt; intros k Hk.
  rewrite (haar_coeff_tower_agrees mu n k Hk); reflexivity.
Qed.

(* ---- Section 4B: Renyi L2-Energy, Martingale Pythagoras, & CS Bridge ---- *)

Definition rn_energy (mu : DyadicMeasureTower) (n : nat) : Q :=
  dyadic_norm2_n n (rn_val mu n).

Theorem rn_energy_eq_haar_parseval : forall (mu : DyadicMeasureTower) (n : nat),
  rn_energy mu n ==
  q_sum (fun k => haar_coeff_tower mu k * haar_coeff_tower mu k * haar_norm_sq_val k) (dpow2 n).
Proof.
  intros mu n; unfold rn_energy; rewrite <- haar_parseval_exact.
  apply q_sum_ext_lt; intros k Hk.
  rewrite (haar_coeff_tower_agrees mu n k Hk); reflexivity.
Qed.

Theorem rn_energy_monotone : forall (mu : DyadicMeasureTower) (m n : nat),
  (m <= n)%nat -> rn_energy mu m <= rn_energy mu n.
Proof.
  intros mu m n Hmn.
  rewrite !rn_energy_eq_haar_parseval.
  pose proof (dpow2_mono m n Hmn) as Hd.
  replace (dpow2 n) with (dpow2 m + (dpow2 n - dpow2 m))%nat by lia.
  rewrite q_sum_split_at.
  assert (Htail_nn :
    0 <= q_sum (fun j => haar_coeff_tower mu (dpow2 m + j) *
                         haar_coeff_tower mu (dpow2 m + j) *
                         haar_norm_sq_val (dpow2 m + j))
               (dpow2 n - dpow2 m)%nat).
  { apply q_sum_nonneg; intro j.
    apply Qmult_le_0_compat; [apply q_sq_nonneg |].
    apply Qlt_le_weak, haar_norm_sq_pos. }
  lra.
Qed.

(** ★★ EXACT MARTINGALE PYTHAGOREAN IDENTITY:
       ||f_n - f_m||_2^2 == E_n(mu) - E_m(mu) for all m <= n! *)
Theorem rn_l2_diff_eq_energy_gap : forall (mu : DyadicMeasureTower) (m n : nat),
  (m <= n)%nat ->
  dyadic_norm2_n n (fun j => rn_val mu n j - rn_val mu m (div_pow2 (n - m) j)) ==
  rn_energy mu n - rn_energy mu m.
Proof.
  intros mu m n Hmn.
  set (d := (n - m)%nat).
  assert (Hn_eq : n = (m + d)%nat) by lia.
  assert (Hexpand :
    dyadic_norm2_n n (fun j => rn_val mu n j - rn_val mu m (div_pow2 d j)) ==
    dyadic_norm2_n n (rn_val mu n) -
    2 * dyadic_inner_n n (rn_val mu n) (fun j => rn_val mu m (div_pow2 d j)) +
    dyadic_inner_n n (fun j => rn_val mu m (div_pow2 d j))
                     (fun j => rn_val mu m (div_pow2 d j))).
  { unfold dyadic_norm2_n, dyadic_inner_n.
    transitivity (qpow2_inv n *
      q_sum (fun j => rn_val mu n j * rn_val mu n j +
                      (- 2 * (rn_val mu n j * rn_val mu m (div_pow2 d j)) +
                       rn_val mu m (div_pow2 d j) * rn_val mu m (div_pow2 d j))) (dpow2 n)).
    - apply Qmult_comp; [reflexivity |]; apply q_sum_ext_lt; intros j _; ring.
    - rewrite !q_sum_add, q_sum_scale_l; ring. }
  rewrite Hexpand.
  pose proof (rn_inner_prolong mu m d (rn_val mu m)) as Horth.
  pose proof (dyadic_inner_prolong m d (rn_val mu m) (rn_val mu m)) as Hpr.
  rewrite <- Hn_eq in Horth, Hpr.
  unfold rn_energy, dyadic_norm2_n in *; lra.
Qed.

(** ★★ CAUCHY-SCHWARZ L1 <= L2 BRIDGE ON [0, 1]:
       (||w||_1)^2 <= ||w||_2^2 for every dyadic step function on [0, 1]! *)
Theorem dyadic_l1_sq_le_l2_sq : forall (n : nat) (w : nat -> Q),
  SI.step_fun_norm (dyadic_sf 0 1 Qle_0_1 n w) *
  SI.step_fun_norm (dyadic_sf 0 1 Qle_0_1 n w) <=
  dyadic_norm2_n n w.
Proof.
  intros n w.
  rewrite dyadic_sf_norm.
  assert (Hslen : d_step_len 0 1 n == qpow2_inv n) by (unfold d_step_len; ring).
  pose proof (q_sum_cauchy_schwarz (fun i => Qabs (w i)) (fun _ => 1) (dpow2 n)) as Hcs.
  cbv beta in Hcs.
  assert (Hs1 : q_sum (fun i => Qabs (w i) * 1) (dpow2 n) ==
                q_sum (fun i => Qabs (w i)) (dpow2 n))
    by (apply q_sum_ext_lt; intros i _; ring).
  assert (Hs2 : q_sum (fun i => Qabs (w i) * Qabs (w i)) (dpow2 n) ==
                q_sum (fun i => w i * w i) (dpow2 n)).
  { apply q_sum_ext_lt; intros i _.
    rewrite <- Qabs_Qmult.
    pose proof (q_sq_nonneg (w i)); rewrite Qabs_pos by assumption; reflexivity. }
  assert (Hs3 : q_sum (fun _ : nat => 1 * 1) (dpow2 n) == inject_Z (Z.of_nat (dpow2 n)))
    by (rewrite q_sum_const_val; ring).
  rewrite Hs1, Hs2, Hs3 in Hcs.
  unfold dyadic_norm2_n, dyadic_inner_n.
  pose proof (dpow2_Q_inv n) as Hinv.
  pose proof (qpow2_inv_pos n) as Hqp.
  set (S1 := q_sum (fun i => Qabs (w i)) (dpow2 n)) in *.
  set (S2 := q_sum (fun i => w i * w i) (dpow2 n)) in *.
  set (M := inject_Z (Z.of_nat (dpow2 n))) in *.
  set (q := qpow2_inv n) in *.
  assert (Hmul : (q * q) * (S1 * S1) <= (q * q) * (S2 * M))
    by (apply qmult_le_compat_l; [exact Hcs | nra]).
  assert (Hlhs : (d_step_len 0 1 n * S1) * (d_step_len 0 1 n * S1) == (q * q) * (S1 * S1))
    by (rewrite Hslen; ring).
  assert (Hrhs : (q * q) * (S2 * M) == q * S2)
    by (transitivity (q * S2 * (M * q)); [ring | rewrite Hinv; ring]).
  lra.
Qed.

(* ---- Section 4C: Constructive Martingale Radon-Nikodym Theorem ------- *)

Lemma rn_stages_l1_cauchy : forall (mu : DyadicMeasureTower),
  is_Cauchy (rn_energy mu) ->
  forall eps : Q, 0 < eps ->
  exists N : nat, forall m n : nat, (N <= m)%nat -> (N <= n)%nat ->
    l1_close 0 1 (rn_step_fun mu m) (rn_step_fun mu n) eps.
Proof.
  intros mu HC eps Heps.
  assert (Heps2 : 0 < eps * eps) by nra.
  destruct (HC (eps * eps) Heps2) as [N HN].
  exists N.
  assert (Hord : forall n m, (N <= m)%nat -> (m <= n)%nat ->
    l1_close 0 1 (rn_step_fun mu n) (rn_step_fun mu m) eps).
  { intros n m Hm Hmn.
    set (d := (n - m)%nat).
    assert (Hn_eq : n = (m + d)%nat) by lia.
    set (diff_sf := dyadic_sf 0 1 Qle_0_1 n
                      (fun j => rn_val mu n j - rn_val mu m (div_pow2 d j))).
    exists diff_sf; split; [apply dyadic_sf_inside | split].
    - intro x; unfold diff_sf, rn_step_fun; rewrite dyadic_sf_eval_sub.
      pose proof (dyadic_sf_prolong 0 1 Qle_0_1 m d (rn_val mu m) x) as Hpr.
      rewrite <- Hn_eq in Hpr; lra.
    - pose proof (dyadic_l1_sq_le_l2_sq n
                    (fun j => rn_val mu n j - rn_val mu m (div_pow2 d j))) as Hcs.
      fold diff_sf in Hcs.
      pose proof (rn_l2_diff_eq_energy_gap mu m n Hmn) as Hgap.
      fold d in Hgap.
      pose proof (HN n m ltac:(lia) Hm) as Hlt.
      pose proof (rn_energy_monotone mu m n Hmn) as Hmono.
      pose proof (SI.norm_nonneg diff_sf) as Hnn.
      rewrite Qabs_pos in Hlt by lra.
      assert (Hsq_lt : SI.step_fun_norm diff_sf * SI.step_fun_norm diff_sf < eps * eps)
        by lra.
      nra. }
  intros m n Hm Hn.
  destruct (Nat.le_ge_cases m n) as [Hle | Hge].
  - apply l1_close_sym, Hord; assumption.
  - apply Hord; assumption.
Qed.

(** ★★ THE RADON-NIKODYM DERIVATIVE d(mu)/d(lambda) IN L1On 0 1 (0 AXIOMS) *)
Definition rn_derivative (mu : DyadicMeasureTower)
  (HC : is_Cauchy (rn_energy mu)) : L1On 0 1 :=
  mkL1On 0 1 (rn_step_fun mu) (rn_step_fun_inside mu) (rn_stages_l1_cauchy mu HC).

(** Cell-masked Radon-Nikodym density (rn_derivative * 1_{I_{k, i}}) *)
Definition rn_cell_stage (mu : DyadicMeasureTower) (k i n : nat) : SI.StepFun :=
  let m := Nat.max k n in
  dyadic_sf 0 1 Qle_0_1 m
    (fun j => rn_val mu m j * (if Nat.eqb (div_pow2 (m - k) j) i then 1 else 0)).

Lemma rn_cell_stage_cauchy : forall (mu : DyadicMeasureTower) (k i : nat),
  is_Cauchy (rn_energy mu) ->
  forall eps : Q, 0 < eps ->
  exists N : nat, forall m n : nat, (N <= m)%nat -> (N <= n)%nat ->
    l1_close 0 1 (rn_cell_stage mu k i m) (rn_cell_stage mu k i n) eps.
Proof.
  intros mu k i HC eps Heps.
  assert (Heps2 : 0 < eps * eps) by nra.
  destruct (HC (eps * eps) Heps2) as [N0 HN0].
  exists (Nat.max k N0).
  assert (Hord : forall n m, (Nat.max k N0 <= m)%nat -> (m <= n)%nat ->
    l1_close 0 1 (rn_cell_stage mu k i n) (rn_cell_stage mu k i m) eps).
  { intros n m Hm Hmn.
    unfold rn_cell_stage.
    replace (Nat.max k n) with n by lia.
    replace (Nat.max k m) with m by lia.
    set (d := (n - m)%nat).
    assert (Hn_eq : n = (m + d)%nat) by lia.
    set (mask_n := fun j : nat => if Nat.eqb (div_pow2 (n - k) j) i then 1 else 0).
    set (diff_sf := dyadic_sf 0 1 Qle_0_1 n
                      (fun j => (rn_val mu n j - rn_val mu m (div_pow2 d j)) * mask_n j)).
    exists diff_sf; split; [apply dyadic_sf_inside | split].
    - intro x; unfold diff_sf.
      pose proof (dyadic_sf_prolong 0 1 Qle_0_1 m d
                    (fun r => rn_val mu m r * (if Nat.eqb (div_pow2 (m - k) r) i then 1 else 0)) x)
        as Hpr.
      rewrite <- Hn_eq in Hpr; cbv beta in Hpr.
      rewrite Hpr, <- dyadic_sf_eval_sub.
      apply dyadic_sf_eval_ext; intros j Hj.
      unfold mask_n.
      rewrite div_pow2_compose.
      replace (d + (m - k))%nat with (n - k)%nat by lia.
      ring.
    - assert (Hle_unmasked :
        SI.step_fun_norm diff_sf <=
        SI.step_fun_norm (dyadic_sf 0 1 Qle_0_1 n
          (fun j => rn_val mu n j - rn_val mu m (div_pow2 d j)))).
      { unfold diff_sf; rewrite !dyadic_sf_norm.
        apply qmult_le_compat_l; [| apply d_step_len_nonneg, Qle_0_1].
        apply q_sum_le_lt; intros j _.
        unfold mask_n; destruct (Nat.eqb (div_pow2 (n - k) j) i).
        - rewrite Qmult_1_r; lra.
        - rewrite Qmult_0_r; change (Qabs 0) with 0; apply Qabs_nonneg. }
      set (unmasked := dyadic_sf 0 1 Qle_0_1 n
                         (fun j => rn_val mu n j - rn_val mu m (div_pow2 d j))) in *.
      pose proof (dyadic_l1_sq_le_l2_sq n
                    (fun j => rn_val mu n j - rn_val mu m (div_pow2 d j))) as Hcs.
      fold unmasked in Hcs.
      pose proof (rn_l2_diff_eq_energy_gap mu m n Hmn) as Hgap.
      fold d in Hgap.
      pose proof (HN0 n m ltac:(lia) ltac:(lia)) as Hlt.
      pose proof (rn_energy_monotone mu m n Hmn) as Hmono.
      pose proof (SI.norm_nonneg diff_sf) as Hnn1.
      pose proof (SI.norm_nonneg unmasked) as Hnn2.
      rewrite Qabs_pos in Hlt by lra.
      assert (Hu_lt : SI.step_fun_norm unmasked < eps) by nra.
      lra. }
  intros m n Hm Hn.
  destruct (Nat.le_ge_cases m n) as [Hle | Hge].
  - apply l1_close_sym, Hord; assumption.
  - apply Hord; assumption.
Qed.

Definition rn_cell_restriction (mu : DyadicMeasureTower)
  (HC : is_Cauchy (rn_energy mu)) (k i : nat) : L1On 0 1 :=
  mkL1On 0 1 (rn_cell_stage mu k i)
             (fun n => dyadic_sf_inside 0 1 Qle_0_1 _ _)
             (rn_cell_stage_cauchy mu k i HC).

(** ★★ CONSTRUCTIVE MARTINGALE RADON-NIKODYM THEOREM (0 AXIOMS):
       Whenever the monotone Renyi L2-energy E_n(mu) is a Cauchy process,
       rn_derivative mu HC : L1On 0 1 exists and recovers EVERY dyadic cell
       mass mu_k(i) exactly on all scales k and cells i < 2^k! *)
Theorem radon_nikodym_l2_tower : forall (mu : DyadicMeasureTower)
  (HC : is_Cauchy (rn_energy mu)),
  (* 1. Total integral equals total mass mu([0, 1]) at every stage *)
  (forall n : nat, on_integral (rn_derivative mu HC) n == dm_mass mu 0 0) /\
  on_integral (rn_derivative mu HC) ~~ const_process (dm_mass mu 0 0) /\
  (* 2. Exact cell-mass recovery on every dyadic interval I_{k, i} *)
  (forall k i : nat, (i < dpow2 k)%nat ->
     (forall n : nat, (k <= n)%nat -> forall x : Q,
        step_eval (on_seq (rn_cell_restriction mu HC k i) n) x ==
        step_eval (on_seq (rn_derivative mu HC) n) x * chi_dcell 0 1 k i x) /\
     (forall n : nat, on_integral (rn_cell_restriction mu HC k i) n == dm_mass mu k i) /\
     on_integral (rn_cell_restriction mu HC k i) ~~ const_process (dm_mass mu k i)).
Proof.
  intros mu HC. split; [| split].
  - intro n; apply rn_step_fun_total_integral.
  - intros eps Heps; exists 0%nat; intros n _; unfold const_process.
    pose proof (rn_step_fun_total_integral mu n) as Ht.
    assert (Ed : on_integral (rn_derivative mu HC) n - dm_mass mu 0 0 == 0)
      by (unfold on_integral, rn_derivative; cbn [on_seq]; lra).
    rewrite (Qabs_wd _ _ Ed); change (Qabs 0) with 0; exact Heps.
  - intros k i Hi.
    assert (Hint_cell : forall n : nat,
      on_integral (rn_cell_restriction mu HC k i) n == dm_mass mu k i).
    { intro n; unfold on_integral, rn_cell_restriction, rn_cell_stage; cbn [on_seq].
      set (m := Nat.max k n).
      set (d := (m - k)%nat).
      assert (Hm_eq : m = (k + d)%nat) by lia.
      rewrite dyadic_sf_integral.
      assert (Hslen : d_step_len 0 1 m == qpow2_inv m) by (unfold d_step_len; ring).
      rewrite Hslen.
      change (qpow2_inv m *
              q_sum (fun j => rn_val mu m j * (if Nat.eqb (div_pow2 d j) i then 1 else 0))
                    (dpow2 m))
        with (dyadic_inner_n m (rn_val mu m) (fun j => if Nat.eqb (div_pow2 d j) i then 1 else 0)).
      pose proof (rn_inner_prolong mu k d (fun r => if Nat.eqb r i then 1 else 0)) as Hpr.
      rewrite <- Hm_eq in Hpr; cbv beta in Hpr; rewrite Hpr.
      unfold dyadic_inner_n.
      transitivity (qpow2_inv k *
        q_sum (fun r => if Nat.eqb r i then rn_val mu k i else 0) (dpow2 k)).
      - apply Qmult_comp; [reflexivity |].
        apply q_sum_ext_lt; intros r Hr.
        destruct (Nat.eqb r i) eqn:Eri;
          [apply Nat.eqb_eq in Eri; subst r; ring | ring].
      - rewrite (q_sum_delta_lt (rn_val mu k i) i (dpow2 k) Hi).
        unfold rn_val.
        pose proof (dpow2_Q_inv k) as Hinv.
        transitivity ((inject_Z (Z.of_nat (dpow2 k)) * qpow2_inv k) * dm_mass mu k i);
          [ring | rewrite Hinv; ring]. }
    split; [| split; [exact Hint_cell |]].
    + (* Pointwise masking identity for n >= k *)
      intros n Hkn x.
      unfold rn_cell_restriction, rn_derivative, rn_cell_stage, rn_step_fun; cbn [on_seq].
      replace (Nat.max k n) with n by lia.
      set (d := (n - k)%nat).
      assert (Hn_eq : n = (k + d)%nat) by lia.
      assert (Hchi_pr :
        chi_dcell 0 1 k i x ==
        step_eval (dyadic_sf 0 1 Qle_0_1 n
          (fun j => if Nat.eqb (div_pow2 d j) i then 1 else 0)) x).
      { pose proof (dyadic_sf_prolong 0 1 Qle_0_1 k d
                      (fun r => if Nat.eqb r i then 1 else 0) x) as Hpr.
        rewrite <- Hn_eq in Hpr; cbv beta in Hpr; rewrite <- Hpr.
        rewrite dyadic_sf_eval_sum.
        transitivity (q_sum (fun r => if Nat.eqb r i then chi_dcell 0 1 k i x else 0) (dpow2 k)).
        - symmetry; apply (q_sum_delta_lt (chi_dcell 0 1 k i x) i (dpow2 k) Hi).
        - apply q_sum_ext_lt; intros r Hr.
          destruct (Nat.eqb r i) eqn:Eri;
            [apply Nat.eqb_eq in Eri; subst r; ring | ring]. }
      rewrite Hchi_pr, !dyadic_sf_eval_sum.
      (* Since chi_dcell 0 1 n j x are pairwise disjoint 0/1 indicators,
         (sum_j a_j chi_j) * (sum_j b_j chi_j) == sum_j (a_j * b_j) chi_j! *)
      assert (Hprod_disj : forall (M : nat) (u v c : nat -> Q),
        (forall j, (j < M)%nat -> c j == 0 \/ c j == 1) ->
        (forall j1 j2, (j1 < M)%nat -> (j2 < M)%nat -> j1 <> j2 -> c j1 * c j2 == 0) ->
        q_sum (fun j => (u j * v j) * c j) M ==
        q_sum (fun j => u j * c j) M * q_sum (fun j => v j * c j) M).
      { clear; induction M as [|m IHM]; intros u v c H01 Hdisj; cbn [q_sum]; [ring |].
        destruct (H01 m ltac:(lia)) as [Hz | Ho].
        - rewrite Hz; rewrite (IHM u v c (fun j Hj => H01 j ltac:(lia))
            (fun j1 j2 H1 H2 Hne => Hdisj j1 j2 ltac:(lia) ltac:(lia) Hne)); ring.
        - assert (Hall0 : forall j, (j < m)%nat -> c j == 0).
          { intros j Hj; pose proof (Hdisj j m ltac:(lia) ltac:(lia) ltac:(lia)) as Hd;
              rewrite Ho in Hd; lra. }
          assert (S0 : forall w : nat -> Q, q_sum (fun j => w j * c j) m == 0).
          { intro w; transitivity (q_sum (fun _ => 0) m);
              [apply q_sum_ext_lt; intros j Hj; rewrite (Hall0 j Hj); ring |
               rewrite q_sum_const_val; ring]. }
          rewrite (S0 (fun j => u j * v j)), (S0 u), (S0 v), Ho; ring. }
      apply (Hprod_disj (dpow2 n) (rn_val mu n)
               (fun j => if Nat.eqb (div_pow2 d j) i then 1 else 0)
               (fun j => chi_dcell 0 1 n j x)).
      * intros j _; apply chi_dcell_01.
      * intros j1 j2 H1 H2 Hne; apply (chi_dcell_disjoint 0 1 Qle_0_1 n j1 j2 x H1 H2 Hne).
    + intros eps Heps; exists 0%nat; intros n _; unfold const_process.
      pose proof (Hint_cell n) as Hc.
      assert (Ed : on_integral (rn_cell_restriction mu HC k i) n - dm_mass mu k i == 0) by lra.
      rewrite (Qabs_wd _ _ Ed); change (Qabs 0) with 0; exact Heps.
Qed.

(* ---- Section 4D: Concrete Witness mu(I_{n,i}) = (2i+1)/4^n <-> f(x) = 2x *)
(*                  and Singular Obstruction delta_0 (||f_{n+1} - f_n||_1 = 1) *)

Definition lin_mass (n i : nat) : Q :=
  (2 * inject_Z (Z.of_nat i) + 1) * qpow2_inv n * qpow2_inv n.

Definition linear_density_tower : DyadicMeasureTower.
Proof.
  refine (mkDyadicMeasureTower lin_mass _ _).
  - intros n i _; unfold lin_mass.
    pose proof (inject_Z_of_nat_nonneg i); pose proof (qpow2_inv_pos n); nra.
  - intros n i _; unfold lin_mass; cbn [qpow2_inv].
    replace (2 * i + 1)%nat with (2 * i + 1)%nat by lia.
    rewrite inject_Z_of_nat_add, inject_Z_of_nat_mul.
    change (inject_Z (Z.of_nat 2)) with 2; change (inject_Z (Z.of_nat 1)) with 1; ring.
Defined.

Lemma linear_density_haar_coeffs :
  haar_coeff_tower linear_density_tower 0 == 1 /\
  forall j m : nat, (m < dpow2 j)%nat ->
    haar_coeff_tower linear_density_tower (dpow2 j + m) == - (1#2) * qpow2_inv j.
Proof.
  split.
  - unfold haar_coeff_tower, linear_density_tower, lin_mass; cbn [dm_mass qpow2_inv];
      change (inject_Z (Z.of_nat 0)) with 0; ring.
  - intros j m Hm.
    pose proof (dpow2_pos j) as Hjp.
    pose proof (haar_jm_of_index j m Hm) as Hjm.
    replace (dpow2 j + m)%nat with (S (pred (dpow2 j + m))) by lia.
    cbn [haar_coeff_tower]; rewrite Hjm.
    unfold linear_density_tower, lin_mass; cbn [dm_mass qpow2_inv].
    rewrite inject_Z_of_nat_add, inject_Z_of_nat_mul.
    change (inject_Z (Z.of_nat 2)) with 2; change (inject_Z (Z.of_nat 1)) with 1.
    pose proof (dpow2_Q_inv j) as Hinv.
    set (M := inject_Z (Z.of_nat (dpow2 j))) in *.
    set (q := qpow2_inv j) in *.
    transitivity (- (1#2) * (M * q) * q); [ring | rewrite Hinv; ring].
Qed.

Theorem linear_density_energy_exact : forall n : nat,
  rn_energy linear_density_tower n == (4#3) - (1#3) * qpow2_inv n * qpow2_inv n.
Proof.
  induction n as [|n IH].
  - rewrite rn_energy_eq_haar_parseval; cbn [dpow2 q_sum haar_norm_sq_val qpow2_inv].
    rewrite (proj1 linear_density_haar_coeffs); ring.
  - rewrite rn_energy_eq_haar_parseval.
    replace (dpow2 (S n)) with (dpow2 n + dpow2 n)%nat by (cbn [dpow2]; lia).
    rewrite q_sum_split_at, <- rn_energy_eq_haar_parseval, IH.
    assert (Hdet :
      q_sum (fun m => haar_coeff_tower linear_density_tower (dpow2 n + m) *
                      haar_coeff_tower linear_density_tower (dpow2 n + m) *
                      haar_norm_sq_val (dpow2 n + m)) (dpow2 n) ==
      q_sum (fun _ => (1#4) * qpow2_inv n * qpow2_inv n * qpow2_inv n) (dpow2 n)).
    { apply q_sum_ext_lt; intros m Hm.
      pose proof (dpow2_pos n) as Hnp.
      pose proof (haar_jm_of_index n m Hm) as Hjm.
      rewrite (proj2 linear_density_haar_coeffs n m Hm).
      unfold haar_norm_sq_val.
      replace (dpow2 n + m)%nat with (S (pred (dpow2 n + m))) by lia.
      rewrite Hjm; cbn [fst]; ring. }
    rewrite Hdet, q_sum_const_val; cbn [qpow2_inv].
    pose proof (dpow2_Q_inv n) as Hinv.
    set (M := inject_Z (Z.of_nat (dpow2 n))) in *.
    set (q := qpow2_inv n) in *.
    transitivity ((4#3) - (1#3) * q * q + (1#4) * (M * q) * q * q);
      [ring | rewrite Hinv; ring].
Qed.

Lemma linear_density_energy_cauchy : is_Cauchy (rn_energy linear_density_tower).
Proof.
  intros eps Heps.
  destruct (qpow2_inv_small eps Heps) as [N HN].
  exists N; intros m n Hm Hn.
  rewrite !linear_density_energy_exact.
  pose proof (qpow2_inv_pos m); pose proof (qpow2_inv_pos n).
  pose proof (qpow2_inv_mono 0 m ltac:(lia)) as Hm1; cbn [qpow2_inv] in Hm1.
  pose proof (qpow2_inv_mono 0 n ltac:(lia)) as Hn1; cbn [qpow2_inv] in Hn1.
  pose proof (HN m Hm); pose proof (HN n Hn).
  assert (Hsqm : qpow2_inv m * qpow2_inv m <= qpow2_inv m) by nra.
  assert (Hsqn : qpow2_inv n * qpow2_inv n <= qpow2_inv n) by nra.
  apply Qabs_Qlt_condition; split; nra.
Qed.

Lemma two_x_ucont_01 : ucont_on (fun x : Q => 2 * x) 0 1.
Proof.
  apply (lipschitz_implies_ucont _ 2 0 1).
  split; [lra | split; [lra | intros x y _ _ _ _]].
  assert (Ed : 2 * x - 2 * y == 2 * (x - y)) by ring.
  rewrite (Qabs_wd _ _ Ed), Qabs_Qmult; change (Qabs 2) with 2; lra.
Qed.

(** ★★ CONCRETE RADON-NIKODYM IDENTIFICATION:
       d(linear_density_tower)/d(lambda) == 2*x in L1On 0 1! *)
Theorem linear_density_rn_is_2x :
  l1_on_equiv (rn_derivative linear_density_tower linear_density_energy_cauchy)
              (ucont_to_l1_on (fun x : Q => 2 * x) 0 1 zero_lt_one_Q two_x_ucont_01).
Proof.
  intros eps Heps.
  destruct (qpow2_inv_small eps Heps) as [N HN].
  exists N; intros n Hn.
  unfold rn_derivative, ucont_to_l1_on, rn_step_fun, ucont_dyadic_stage; cbn [on_seq].
  exists (dyadic_sf 0 1 Qle_0_1 n (fun _ => qpow2_inv n)).
  split; [apply dyadic_sf_inside | split].
  - intro x.
    assert (Hq01 : Qlt_le_weak 0 1 zero_lt_one_Q = Qle_0_1 \/ True) by tauto.
    (* Note: dyadic_sf_eval_sum does NOT depend on the proof Hab! *)
    rewrite !dyadic_sf_eval_sum, <- q_sum_minus.
    apply q_sum_ext_lt; intros i Hi.
    unfold rn_val, linear_density_tower, lin_mass, d_pt, d_step_len; cbn [dm_mass].
    pose proof (dpow2_Q_inv n) as Hinv.
    set (M := inject_Z (Z.of_nat (dpow2 n))) in *.
    set (q := qpow2_inv n) in *.
    transitivity (((M * q) * (2 * inject_Z (Z.of_nat i) + 1) * q -
                   2 * (0 + inject_Z (Z.of_nat i) * ((1 - 0) * q))) * chi_dcell 0 1 n i x);
      [| ring].
    rewrite Hinv; ring.
  - rewrite dyadic_sf_norm, q_sum_const_val.
    pose proof (qpow2_inv_pos n) as Hqp.
    rewrite (Qabs_pos (qpow2_inv n)) by lra.
    unfold d_step_len.
    pose proof (dpow2_Q_inv n) as Hinv.
    assert (Hs : (1 - 0) * qpow2_inv n * (inject_Z (Z.of_nat (dpow2 n)) * qpow2_inv n) ==
                 qpow2_inv n) by (rewrite Hinv; ring).
    rewrite Hs; apply HN, Hn.
Qed.

(** Singular Measure Obstruction: Dirac delta_0 at x = 0 *)
Definition dirac0_mass (n i : nat) : Q :=
  if Nat.eqb i 0 then 1 else 0.

Definition dirac0_tower : DyadicMeasureTower.
Proof.
  refine (mkDyadicMeasureTower dirac0_mass _ _).
  - intros n i _; unfold dirac0_mass; destruct (Nat.eqb i 0); lra.
  - intros n [|i] _; unfold dirac0_mass; cbn [Nat.mul Nat.add Nat.eqb]; ring.
Defined.

Lemma dirac0_energy_exact : forall n : nat,
  rn_energy dirac0_tower n == inject_Z (Z.of_nat (dpow2 n)).
Proof.
  intro n; unfold rn_energy, dyadic_norm2_n, dyadic_inner_n, rn_val, dirac0_tower, dirac0_mass;
    cbn [dm_mass].
  pose proof (dpow2_pos n) as Hp.
  assert (Hsum :
    q_sum (fun i => (inject_Z (Z.of_nat (dpow2 n)) * (if Nat.eqb i 0 then 1 else 0)) *
                    (inject_Z (Z.of_nat (dpow2 n)) * (if Nat.eqb i 0 then 1 else 0)))
          (dpow2 n) ==
    inject_Z (Z.of_nat (dpow2 n)) * inject_Z (Z.of_nat (dpow2 n))).
  { transitivity (q_sum (fun i => if Nat.eqb i 0
                                  then inject_Z (Z.of_nat (dpow2 n)) * inject_Z (Z.of_nat (dpow2 n))
                                  else 0) (dpow2 n)).
    - apply q_sum_ext_lt; intros i _; destruct (Nat.eqb i 0); ring.
    - apply q_sum_delta_lt, Hp. }
  rewrite Hsum.
  pose proof (dpow2_Q_inv n) as Hinv.
  transitivity ((inject_Z (Z.of_nat (dpow2 n)) * qpow2_inv n) * inject_Z (Z.of_nat (dpow2 n)));
    [ring | rewrite Hinv; ring].
Qed.

Lemma dirac0_step_l1_norm_eq_1 : forall n : nat,
  SI.step_fun_norm
    (dyadic_sf 0 1 Qle_0_1 (S n)
       (fun j => rn_val dirac0_tower (S n) j - rn_val dirac0_tower n (Nat.div2 j))) == 1.
Proof.
  intro n; rewrite dyadic_sf_norm.
  change (dpow2 (S n)) with (2 * dpow2 n)%nat.
  rewrite q_sum_pairs.
  pose proof (dpow2_pos n) as Hnp.
  set (M := inject_Z (Z.of_nat (dpow2 n))).
  assert (HM_pos : 0 < M) by (apply inject_Z_of_nat_pos, Hnp).
  assert (Hsum :
    q_sum (fun i =>
      Qabs (rn_val dirac0_tower (S n) (2 * i) - rn_val dirac0_tower n (Nat.div2 (2 * i))) +
      Qabs (rn_val dirac0_tower (S n) (2 * i + 1) - rn_val dirac0_tower n (Nat.div2 (2 * i + 1))))
      (dpow2 n) == 2 * M).
  { transitivity (q_sum (fun i => if Nat.eqb i 0 then 2 * M else 0) (dpow2 n)).
    - apply q_sum_ext_lt; intros i Hi.
      assert (Hd0 : Nat.div2 (2 * i) = i) by apply Nat.div2_double.
      assert (Hd1 : Nat.div2 (2 * i + 1) = i)
        by (replace (2 * i + 1)%nat with (S (2 * i)) by lia; apply Nat.div2_succ_double).
      rewrite Hd0, Hd1.
      unfold rn_val, dirac0_tower, dirac0_mass; cbn [dm_mass].
      change (dpow2 (S n)) with (2 * dpow2 n)%nat.
      rewrite inject_Z_of_nat_mul; change (inject_Z (Z.of_nat 2)) with 2; fold M.
      destruct i as [|i'].
      + cbn [Nat.mul Nat.add Nat.eqb].
        assert (E1 : 2 * M * 1 - M * 1 == M) by ring.
        assert (E2 : 2 * M * 0 - M * 1 == - M) by ring.
        rewrite (Qabs_wd _ _ E1), (Qabs_wd _ _ E2), Qabs_opp, (Qabs_pos M) by lra; ring.
      + replace (Nat.eqb (2 * S i') 0) with false by (symmetry; apply Nat.eqb_neq; lia).
        replace (Nat.eqb (2 * S i' + 1) 0) with false by (symmetry; apply Nat.eqb_neq; lia).
        cbn [Nat.eqb].
        assert (E0 : 2 * M * 0 - M * 0 == 0) by ring.
        rewrite !(Qabs_wd _ _ E0); change (Qabs 0) with 0; ring.
    - apply q_sum_delta_lt, Hnp. }
  rewrite Hsum; unfold d_step_len; cbn [qpow2_inv].
  pose proof (dpow2_Q_inv n) as Hinv; fold M in Hinv.
  transitivity (M * qpow2_inv n); [ring | exact Hinv].
Qed.

(** ★★ SINGULAR RADON-NIKODYM OBSTRUCTION (dirac0_tower):
       (1) Renyi L2-energy diverges as 2^n (~ is_Cauchy (rn_energy dirac0_tower));
       (2) At EVERY scale n, ||f_{n+1} - f_n||_1 >= 1 (~ l1_close ... 1),
           so the martingale densities fail to be L1On-Cauchy in L1 itself! *)
Theorem dirac0_singular_not_radon_nikodym :
  (forall n : nat, rn_energy dirac0_tower n == inject_Z (Z.of_nat (dpow2 n))) /\
  ~ is_Cauchy (rn_energy dirac0_tower) /\
  (forall n : nat, ~ l1_close 0 1 (rn_step_fun dirac0_tower (S n))
                                  (rn_step_fun dirac0_tower n) 1) /\
  ~ (forall eps : Q, 0 < eps ->
       exists N : nat, forall m n : nat, (N <= m)%nat -> (N <= n)%nat ->
         l1_close 0 1 (rn_step_fun dirac0_tower m) (rn_step_fun dirac0_tower n) eps).
Proof.
  assert (Hstep_not_close : forall n : nat,
    ~ l1_close 0 1 (rn_step_fun dirac0_tower (S n)) (rn_step_fun dirac0_tower n) 1).
  { intros n [h [_ [Hev Hnh]]].
    set (w := fun j : nat => rn_val dirac0_tower (S n) j -
                             rn_val dirac0_tower n (Nat.div2 j)).
    assert (Hev_w : forall x, step_eval h x == step_eval (dyadic_sf 0 1 Qle_0_1 (S n) w) x).
    { intro x; rewrite (Hev x); unfold rn_step_fun, w.
      rewrite dyadic_sf_eval_sub.
      pose proof (dyadic_sf_prolong1 0 1 Qle_0_1 n (rn_val dirac0_tower n) x) as Hpr; lra. }
    pose proof (dyadic_sf_norm_minimal 0 1 Qle_0_1 (S n) w h Hev_w) as Hmin.
    pose proof (dirac0_step_l1_norm_eq_1 n) as Heq1; fold w in Heq1; lra. }
  split; [exact dirac0_energy_exact | split; [| split; [exact Hstep_not_close |]]].
  - intro HC.
    destruct (HC 1 zero_lt_one_Q) as [N HN].
    pose proof (HN (S N) N ltac:(lia) ltac:(lia)) as Hlt.
    rewrite !dirac0_energy_exact in Hlt.
    change (dpow2 (S N)) with (2 * dpow2 N)%nat in Hlt.
    rewrite inject_Z_of_nat_mul in Hlt; change (inject_Z (Z.of_nat 2)) with 2 in Hlt.
    pose proof (dpow2_pos N) as Hp.
    pose proof (inject_Z_of_nat_le 1 (dpow2 N) ltac:(lia)) as Hge1.
    change (inject_Z (Z.of_nat 1)) with 1 in Hge1.
    apply Qabs_Qlt_condition in Hlt; lra.
  - intro HL1.
    destruct (HL1 1 zero_lt_one_Q) as [N HN].
    exact (Hstep_not_close N (HN (S N) N ltac:(lia) ltac:(lia))).
Qed.
