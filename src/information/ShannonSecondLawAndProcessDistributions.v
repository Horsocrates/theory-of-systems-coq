(** * ShannonSecondLawAndProcessDistributions.v — True Shannon Entropy Second Law,
      Data Processing Inequality, and Distributions with Real-Process Probabilities

    Closes two explicit open horizons of Part XVII (Report 44, lines 134-136,
    and HIGHLIGHTS H116 caveats):
      (1) Growth of TRUE Shannon entropy H(p) = - sum p_i log_2 p_i (rather than
          the rational Padé surrogate S_2 of MixingGeneral.v) under ANY doubly
          stochastic mixing step p |-> p T on ANY finite number of states N,
          from ANY start (no Past Hypothesis), together with the Markov-chain
          Data Processing Inequality I(X; Z) <= I(X; Y) for X -> Y -> Z;
      (2) Distributions whose probabilities are real Cauchy processes (CauchySeq)
          rather than bare rationals: constructive real surprisal -ln(P), real
          Shannon entropy H_R(P) in nats and bits (via Log2Process.log2_of),
          real Gibbs' inequality D_KL(P || Q) >= 0, and monotonicity of H_R
          under real-process doubly-stochastic mixing.

    ============ E/R/R decomposition ============
      Elements: integer counts a_i, integer doubly-stochastic matrices t_{ij},
                and rational stages cs_seq (pd_prob P i) n of process distributions.
      Roles:    true Shannon entropy process shannon_vec (over Q-stages) and
                real-process Shannon entropy real_shannon_ln / real_shannon_bits
                (over CauchySeq); Markov channel transition role X -> Y -> Z.
      Rules:    column-wise integer Gibbs cancellation (0^0 = 1 handles zero entries
                without case splits); universal tangent bound 1 + U <= exp_R U;
                doubly-stochastic conservation of row and column sums.
      P4:       both the rational-count process H(p) and the Cauchy-process entropy
                H_R(P) unfold stage by stage over Q with explicit error thresholds;
                0 axioms, 0 Defined, 0 True, 0 exact I.

    Scope:    the whole-number second law is stated for integer counts and integer
              matrices with equal row and column sums M (rational doubly-stochastic
              steps); the data processing inequality is stated in its whole-number
              product form.  ProcessDist carries a rational floor pd_floor > 0 and a
              stage after which every probability lies in [pd_floor, 1]: zero
              probabilities and probabilities tending to 0 are outside this record,
              and the mixed distribution must itself be given as a ProcessDist.

    STATUS: 52 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import PeanoNat ZArith QArith Qabs Lqa Lia List Bool Setoid Morphisms.
From ToS Require Import CauchyReal.
From ToS Require Import RealField.
From ToS Require Import Completeness.
From ToS Require Import SeriesConvergence.
From ToS Require Import PowerSeries.
From ToS Require Import ExpFunctionalEquation.
From ToS Require Import ProcessExp.
From ToS Require Import zeta.LogZeta.
From ToS Require Import Log2Process.
From ToS Require Import FormalPowerSeries.
From ToS Require Import FPSEval.
From ToS Require Import LnMulReduction.
From ToS Require Import LnMulClosed.
From ToS Require Import stdlib.FiniteSums.
From ToS Require Import stdlib.compression.CompressionLimit.
From ToS Require Import information.ShannonUniqueness.
From ToS Require Import information.LogarithmProcess.
From ToS Require Import information.EntropyUniqueness.
From ToS Require Import information.EntropyInequalities.
Import ListNotations.

(* ===================================================================== *)
(*  1. Whole-Number Second Law for True Shannon Entropy & Data Processing  *)
(* ===================================================================== *)

Local Open Scope nat_scope.

Lemma nsum_scale_r : forall {A : Type} (k : nat) (f : A -> nat) (l : list A),
  nsum (fun x => f x * k) l = nsum f l * k.
Proof.
  intros A k f l. induction l as [| x l IH]; [ cbn; lia | ].
  rewrite !nsum_cons, IH. lia.
Qed.

Lemma nprod_pow_base_sum : forall {A : Type} (b : nat) (e : A -> nat) (l : list A),
  nprod (fun x => b ^ e x) l = b ^ nsum e l.
Proof.
  intros A b e l. apply nprod_pow_const.
Qed.

Lemma nprod_le_mono : forall {A : Type} (f g : A -> nat) (l : list A),
  (forall x, In x l -> f x <= g x) -> nprod f l <= nprod g l.
Proof.
  intros A f g l H. induction l as [| x l IH]; [ cbn; lia | ].
  rewrite !nprod_cons. apply Nat.mul_le_mono.
  - apply H. left. reflexivity.
  - apply IH. intros y Hy. apply H. right. exact Hy.
Qed.

(** Crucial unconditional positivity: y^(x * y) > 0 for ALL x, y : nat
    (when y = 0, x * 0 = 0 and 0^0 = 1 > 0!). *)
Lemma pow_mul_right_pos : forall x y : nat, 0 < y ^ (x * y).
Proof.
  intros x [| y'].
  - rewrite Nat.mul_0_r. cbn. lia.
  - apply Nat.neq_0_lt_0, Nat.pow_nonzero. lia.
Qed.

(** Integer doubly-stochastic matrix of scale M on N states. *)
Definition int_rows_eq (N M : nat) (t : nat -> nat -> nat) : Prop :=
  forall i, i < N -> nsum (fun j => t i j) (seq 0 N) = M.

Definition int_cols_eq (N M : nat) (t : nat -> nat -> nat) : Prop :=
  forall j, j < N -> nsum (fun i => t i j) (seq 0 N) = M.

Definition int_mix (N : nat) (t : nat -> nat -> nat) (a : nat -> nat) (j : nat) : nat :=
  nsum (fun i => a i * t i j) (seq 0 N).

Fixpoint int_run (N : nat) (t : nat -> nat -> nat) (a : nat -> nat) (steps : nat) : nat -> nat :=
  match steps with
  | 0 => a
  | S m => int_mix N t (int_run N t a m)
  end.

Lemma int_mix_total : forall N M t a,
  int_rows_eq N M t ->
  nsum (int_mix N t a) (seq 0 N) = nsum a (seq 0 N) * M.
Proof.
  intros N M t a Hrows. unfold int_mix.
  rewrite nsum_swap.
  transitivity (nsum (fun i => a i * M) (seq 0 N)).
  - apply nsum_ext. intros i Hi. apply in_seq in Hi.
    rewrite nsum_scale. replace (nsum (t i) (seq 0 N)) with M by (symmetry; apply Hrows; lia).
    reflexivity.
  - apply nsum_scale_r.
Qed.

(** Column-wise Gibbs bound with exact cancellation of prod_i t_{ij}^{a_i t_{ij}} > 0. *)
Lemma column_gibbs_bound : forall N M t a j,
  int_cols_eq N M t -> j < N ->
  int_mix N t a j ^ int_mix N t a j <=
  M ^ int_mix N t a j * nprod (fun i => a i ^ (a i * t i j)) (seq 0 N).
Proof.
  intros N M t a j Hcols Hj.
  set (c := fun i : nat => a i * t i j).
  set (w := fun i : nat => t i j).
  pose proof (gibbs c w (seq 0 N)) as Hg.
  unfold w, c in Hg.
  fold (int_mix N t a j) in Hg.
  rewrite (Hcols j Hj) in Hg.
  set (Pt := nprod (fun i => (t i j) ^ (a i * t i j)) (seq 0 N)).
  assert (HPt : 0 < Pt).
  { unfold Pt. apply nprod_pos. intros i _. apply pow_mul_right_pos. }
  assert (Hsplit : nprod (fun i => (a i * t i j) ^ (a i * t i j)) (seq 0 N) =
                   nprod (fun i => a i ^ (a i * t i j)) (seq 0 N) * Pt).
  { unfold Pt. rewrite <- nprod_mult.
    apply nprod_ext. intros i _. apply Nat.pow_mul_l. }
  fold Pt in Hg. rewrite Hsplit in Hg.
  rewrite Nat.mul_assoc in Hg.
  apply (Nat.mul_le_mono_pos_r _ _ Pt HPt).
  exact Hg.
Qed.

(** ★★ EXACT WHOLE-NUMBER SHANNON SECOND LAW UNDER DOUBLY-STOCHASTIC MIXING:
    For ANY number of states N, ANY integer counts a_0..a_{N-1}, and ANY
    integer doubly-stochastic matrix t_{ij} with row and column sums M,
      prod_{j<N} (pT_j)^{pT_j}  <=  prod_{i<N} (M a_i)^{M a_i}. *)
Theorem shannon_mixing_whole_numbers : forall N M t a,
  int_rows_eq N M t -> int_cols_eq N M t ->
  nprod (fun j => int_mix N t a j ^ int_mix N t a j) (seq 0 N) <=
  nprod (fun i => (M * a i) ^ (M * a i)) (seq 0 N).
Proof.
  intros N M t a Hrows Hcols.
  apply Nat.le_trans with
    (nprod (fun j => M ^ int_mix N t a j *
                     nprod (fun i => a i ^ (a i * t i j)) (seq 0 N)) (seq 0 N)).
  - apply nprod_le_mono. intros j Hj. apply in_seq in Hj.
    apply (column_gibbs_bound N M t a j Hcols ltac:(lia)).
  - rewrite nprod_mult, nprod_pow_const, (int_mix_total N M t a Hrows).
    rewrite nprod_swap.
    assert (Hprod_a :
      nprod (fun i => nprod (fun j => a i ^ (a i * t i j)) (seq 0 N)) (seq 0 N) =
      nprod (fun i => a i ^ (M * a i)) (seq 0 N)).
    { apply nprod_ext. intros i Hi. apply in_seq in Hi.
      rewrite nprod_pow_const, nsum_scale.
      replace (nsum (t i) (seq 0 N)) with M by (symmetry; apply Hrows; lia).
      rewrite Nat.mul_comm. reflexivity. }
    rewrite Hprod_a.
    assert (Hprod_M :
      M ^ (nsum a (seq 0 N) * M) =
      nprod (fun i => M ^ (M * a i)) (seq 0 N)).
    { rewrite nprod_pow_const, nsum_scale, Nat.mul_comm. reflexivity. }
    rewrite Hprod_M, <- nprod_mult.
    apply Nat.eq_le_incl.
    apply nprod_ext. intros i _. symmetry. apply Nat.pow_mul_l.
Qed.

(** Filtering positive counts so zero-probability states contribute 0 cleanly
    to EntropyUniqueness.shannon (since 0^0 = 1 and 0 + x = x). *)
Definition pos_filter (l : list nat) : list nat :=
  filter (fun n => 0 <? n) l.

Lemma whole_pos_filter : forall l : list nat,
  whole (pos_filter l) = whole l.
Proof.
  induction l as [| x l IH]; [ reflexivity | ].
  unfold pos_filter in *. cbn [filter].
  destruct (0 <? x) eqn:Ex.
  - change (whole (x :: filter (fun n => 0 <? n) l)) with (x + whole (filter (fun n => 0 <? n) l)).
    change (whole (x :: l)) with (x + whole l). lia.
  - apply Nat.ltb_ge in Ex. assert (x = 0) by lia. subst x.
    change (whole (0 :: l)) with (0 + whole l). lia.
Qed.

Lemma self_powers_pos_filter : forall l : list nat,
  self_powers (pos_filter l) = self_powers l.
Proof.
  induction l as [| x l IH]; [ reflexivity | ].
  unfold pos_filter in *. cbn [filter].
  destruct (0 <? x) eqn:Ex.
  - change (self_powers (x :: filter (fun n => 0 <? n) l))
      with (x ^ x * self_powers (filter (fun n => 0 <? n) l)).
    change (self_powers (x :: l)) with (x ^ x * self_powers l).
    rewrite IH. reflexivity.
  - apply Nat.ltb_ge in Ex. assert (x = 0) by lia. subst x.
    change (self_powers (0 :: l)) with (1 * self_powers l).
    rewrite IH. lia.
Qed.

Lemma pos_filter_counts : forall l : list nat,
  0 < whole l -> counts (pos_filter l).
Proof.
  intros l Hw. rewrite <- whole_pos_filter in Hw.
  split.
  - intro Hnil. rewrite Hnil in Hw. cbn in Hw. lia.
  - intros n Hn. unfold pos_filter in Hn. apply filter_In in Hn.
    apply Nat.ltb_lt. exact (proj2 Hn).
Qed.

Lemma pos_filter_scale : forall (c : nat) (l : list nat),
  0 < c -> pos_filter (map (Nat.mul c) l) = map (Nat.mul c) (pos_filter l).
Proof.
  intros c l Hc. induction l as [| x l IH]; [ reflexivity | ].
  unfold pos_filter in *. cbn [map filter].
  destruct (0 <? x) eqn:Ex.
  - apply Nat.ltb_lt in Ex.
    assert (Ec : 0 <? c * x = true) by (apply Nat.ltb_lt; nia).
    rewrite Ec. cbn [map]. f_equal. exact IH.
  - apply Nat.ltb_ge in Ex. assert (x = 0) by lia. subst x.
    rewrite Nat.mul_0_r. cbn. exact IH.
Qed.

Definition vec_list (N : nat) (a : nat -> nat) : list nat :=
  map a (seq 0 N).

Lemma nsum_eq_whole_vec : forall N a,
  nsum a (seq 0 N) = whole (vec_list N a).
Proof.
  intros N a. reflexivity.
Qed.

Lemma nprod_self_eq_self_powers_vec : forall N a,
  nprod (fun i => a i ^ a i) (seq 0 N) = self_powers (vec_list N a).
Proof.
  intros N a. unfold self_powers, vec_list, nprod.
  rewrite map_map. reflexivity.
Qed.

(** True Shannon entropy process of any non-zero count vector on N states. *)
Definition shannon_vec (N : nat) (a : nat -> nat) (k : nat) : Q :=
  shannon (pos_filter (vec_list N a)) k.

(** ★★ DATA PROCESSING INEQUALITY FOR DISCRETE MARKOV CHANNELS X -> Y -> Z
    (in exact whole numbers, 0 axioms):
    Let cXY(x, y) be any joint count table on lx * ly with X-marginals rX(x),
    Y-marginals mY(y) = sum_x cXY(x, y), and let t(y, z) be any channel matrix
    to lz with constant row sum M = sum_z t(y, z).  The induced X,Z-joint table
    is cXZ(x, z) = sum_y cXY(x, y) * t(y, z) with Z-marginals
    sZ(z) = sum_y mY(y) * t(y, z).  Then I(X; Z) <= I(X; Y), expressed in exact
    whole numbers (after cancelling total^(M*total) / prod rX^(M*rX)):
      prod_{x,z} cXZ(x,z)^{cXZ(x,z)} * (prod_y mY(y)^{mY(y)})^M
        <= (prod_z sZ(z)^{sZ(z)}) * (prod_{x,y} cXY(x,y)^{cXY(x,y)})^M. *)
Theorem data_processing_inequality_whole :
  forall {X Y Z : Type} (lx : list X) (ly : list Y) (lz : list Z)
         (cXY : X -> Y -> nat) (t : Y -> Z -> nat) (M : nat),
    (forall y, In y ly -> nsum (fun z => t y z) lz = M) ->
    let mY := fun y => nsum (fun x => cXY x y) lx in
    let cXZ := fun x z => nsum (fun y => cXY x y * t y z) ly in
    let sZ := fun z => nsum (fun y => mY y * t y z) ly in
    nprod (fun x => nprod (fun z => cXZ x z ^ cXZ x z) lz) lx *
      (nprod (fun y => mY y ^ mY y) ly) ^ M
    <=
    nprod (fun z => sZ z ^ sZ z) lz *
      (nprod (fun x => nprod (fun y => cXY x y ^ cXY x y) ly) lx) ^ M.
Proof.
  intros X Y Z lx ly lz cXY t M Hchan mY cXZ sZ.
  assert (Hcell : forall x z,
    cXZ x z ^ cXZ x z * nprod (fun y => mY y ^ (cXY x y * t y z)) ly <=
    sZ z ^ cXZ x z * nprod (fun y => cXY x y ^ (cXY x y * t y z)) ly).
  { intros x z.
    pose proof (gibbs (fun y => cXY x y * t y z) (fun y => mY y * t y z) ly) as Hg.
    cbv beta in Hg.
    fold (cXZ x z) (sZ z) in Hg.
    set (Pt := nprod (fun y => (t y z) ^ (cXY x y * t y z)) ly).
    assert (HPt : 0 < Pt).
    { unfold Pt. apply nprod_pos. intros y _. apply pow_mul_right_pos. }
    assert (H1 : nprod (fun y => (mY y * t y z) ^ (cXY x y * t y z)) ly =
                 nprod (fun y => mY y ^ (cXY x y * t y z)) ly * Pt).
    { unfold Pt. rewrite <- nprod_mult. apply nprod_ext. intros y _. apply Nat.pow_mul_l. }
    assert (H2 : nprod (fun y => (cXY x y * t y z) ^ (cXY x y * t y z)) ly =
                 nprod (fun y => cXY x y ^ (cXY x y * t y z)) ly * Pt).
    { unfold Pt. rewrite <- nprod_mult. apply nprod_ext. intros y _. apply Nat.pow_mul_l. }
    rewrite H1, H2 in Hg. rewrite !Nat.mul_assoc in Hg.
    apply (Nat.mul_le_mono_pos_r _ _ Pt HPt). exact Hg. }
  assert (HrowX : forall x,
    nprod (fun z => cXZ x z ^ cXZ x z) lz *
      nprod (fun z => nprod (fun y => mY y ^ (cXY x y * t y z)) ly) lz <=
    nprod (fun z => sZ z ^ cXZ x z) lz *
      nprod (fun z => nprod (fun y => cXY x y ^ (cXY x y * t y z)) ly) lz).
  { intro x. rewrite <- !nprod_mult.
    apply nprod_le_mono. intros z _. apply Hcell. }
  assert (Hall :
    nprod (fun x => nprod (fun z => cXZ x z ^ cXZ x z) lz) lx *
      nprod (fun x => nprod (fun z => nprod (fun y => mY y ^ (cXY x y * t y z)) ly) lz) lx <=
    nprod (fun x => nprod (fun z => sZ z ^ cXZ x z) lz) lx *
      nprod (fun x => nprod (fun z => nprod (fun y => cXY x y ^ (cXY x y * t y z)) ly) lz) lx).
  { rewrite <- !nprod_mult. apply nprod_le_mono. intros x _. apply HrowX. }
  assert (EmY :
    nprod (fun x => nprod (fun z => nprod (fun y => mY y ^ (cXY x y * t y z)) ly) lz) lx =
    (nprod (fun y => mY y ^ mY y) ly) ^ M).
  { transitivity (nprod (fun x => nprod (fun y => mY y ^ (cXY x y * M)) ly) lx).
    - apply nprod_ext. intros x _. rewrite nprod_swap.
      apply nprod_ext. intros y Hy. rewrite nprod_pow_const, nsum_scale.
      replace (nsum (t y) lz) with M by (symmetry; apply Hchan; exact Hy).
      reflexivity.
    - rewrite nprod_swap.
      transitivity (nprod (fun y => (mY y ^ mY y) ^ M) ly).
      + apply nprod_ext. intros y _.
        rewrite nprod_pow_const, nsum_scale_r. fold (mY y).
        rewrite Nat.pow_mul_r. reflexivity.
      + clear. induction ly as [| y ly IH]; [ cbn; symmetry; apply Nat.pow_1_l | ].
        rewrite !nprod_cons, IH, Nat.pow_mul_l. reflexivity. }
  assert (EsZ :
    nprod (fun x => nprod (fun z => sZ z ^ cXZ x z) lz) lx =
    nprod (fun z => sZ z ^ sZ z) lz).
  { rewrite nprod_swap. apply nprod_ext. intros z _.
    rewrite nprod_pow_const. f_equal.
    unfold cXZ, sZ, mY. rewrite nsum_swap.
    apply nsum_ext. intros y _. rewrite nsum_scale_r. reflexivity. }
  assert (EcXY :
    nprod (fun x => nprod (fun z => nprod (fun y => cXY x y ^ (cXY x y * t y z)) ly) lz) lx =
    (nprod (fun x => nprod (fun y => cXY x y ^ cXY x y) ly) lx) ^ M).
  { transitivity (nprod (fun x => (nprod (fun y => cXY x y ^ cXY x y) ly) ^ M) lx).
    - apply nprod_ext. intros x _. rewrite nprod_swap.
      transitivity (nprod (fun y => (cXY x y ^ cXY x y) ^ M) ly).
      + apply nprod_ext. intros y Hy.
        rewrite nprod_pow_const, nsum_scale.
        replace (nsum (t y) lz) with M by (symmetry; apply Hchan; exact Hy).
        rewrite Nat.pow_mul_r. reflexivity.
      + clear. induction ly as [| y ly IH]; [ cbn; symmetry; apply Nat.pow_1_l | ].
        rewrite !nprod_cons, IH, Nat.pow_mul_l. reflexivity.
    - clear. induction lx as [| x lx IH]; [ cbn; symmetry; apply Nat.pow_1_l | ].
      rewrite !nprod_cons, IH, Nat.pow_mul_l. reflexivity. }
  rewrite EmY, EsZ, EcXY in Hall. exact Hall.
Qed.

Open Scope Q_scope.

(** ★★ PROCESS-LEVEL SECOND LAW FOR TRUE SHANNON ENTROPY (0 axioms):
    Under any integer doubly-stochastic step t (scale M > 0) on N states,
    for every non-zero rational count distribution a and every accuracy eps > 0,
    shannon_vec N a k <= shannon_vec N (int_mix N t a) k + eps for all large k. *)
Theorem shannon_entropy_does_not_fall : forall N M t a,
  (0 < M)%nat -> (0 < nsum a (seq 0 N))%nat ->
  int_rows_eq N M t -> int_cols_eq N M t ->
  forall eps : Q, 0 < eps ->
    exists K : nat, forall k : nat, (K <= k)%nat ->
      shannon_vec N a k <= shannon_vec N (int_mix N t a) k + eps.
Proof.
  intros N M t a HM Ha Hrows Hcols eps Heps.
  set (la := pos_filter (vec_list N a)).
  set (lb := pos_filter (vec_list N (int_mix N t a))).
  set (lma := map (Nat.mul M) la).
  assert (Hwa : whole la = nsum a (seq 0 N)).
  { unfold la. rewrite whole_pos_filter. reflexivity. }
  assert (Hwb : whole lb = (nsum a (seq 0 N) * M)%nat).
  { unfold lb. rewrite whole_pos_filter, <- nsum_eq_whole_vec.
    apply (int_mix_total N M t a Hrows). }
  assert (Hwma : whole lma = (nsum a (seq 0 N) * M)%nat).
  { unfold lma. clear -Hwa.
    assert (E : forall l, whole (map (Nat.mul M) l) = (M * whole l)%nat).
    { induction l as [| x l IH]; [ cbn; lia | ].
      change (whole (map (Nat.mul M) (x :: l))) with (M * x + whole (map (Nat.mul M) l))%nat.
      change (whole (x :: l)) with (x + whole l)%nat. lia. }
    rewrite E, Hwa. lia. }
  assert (Hca : counts la) by (apply pos_filter_counts; rewrite <- nsum_eq_whole_vec; exact Ha).
  assert (Hcb : counts lb).
  { apply pos_filter_counts. rewrite <- nsum_eq_whole_vec, (int_mix_total N M t a Hrows). nia. }
  assert (Hcma : counts lma).
  { split.
    - unfold lma. destruct la; [ destruct Hca; congruence | cbn; discriminate ].
    - intros n Hn. unfold lma in Hn. apply in_map_iff in Hn.
      destruct Hn as [x [<- Hx]]. pose proof (proj2 Hca x Hx). nia. }
  set (W := (nsum a (seq 0 N) * M)%nat).
  assert (HWpos : (0 < W)%nat) by (unfold W; nia).
  assert (HQW : 1 <= qn W) by (change 1 with (qn 1); apply qn_le; lia).
  assert (Hd : 0 < (1#3) * eps) by lra.
  destruct (shannon_by_frequencies M la HM Hca ((1#3) * eps) Hd) as [K1 H1].
  destruct (entropy_is_one_comparison lma Hcma ((1#3) * eps) Hd) as [K2 H2].
  destruct (entropy_is_one_comparison lb Hcb ((1#3) * eps) Hd) as [K3 H3].
  exists (K1 + K2 + K3)%nat. intros k Hk.
  specialize (H1 k ltac:(lia)). specialize (H2 k ltac:(lia)). specialize (H3 k ltac:(lia)).
  cbv beta in H1, H2, H3.
  fold lma in H1.
  rewrite Hwma in H2. rewrite Hwb in H3. fold W in H2, H3.
  assert (Hwhole_le : (self_powers lb <= self_powers lma)%nat).
  { unfold lb, lma, la.
    rewrite <- (pos_filter_scale M (vec_list N a) HM).
    rewrite !self_powers_pos_filter.
    assert (Emap : map (Nat.mul M) (vec_list N a) = vec_list N (fun i => (M * a i)%nat)).
    { unfold vec_list. rewrite map_map. reflexivity. }
    rewrite Emap, <- !nprod_self_eq_self_powers_vec.
    exact (shannon_mixing_whole_numbers N M t a Hrows Hcols). }
  assert (Hlg_le : lg (self_powers lb) k <= lg (self_powers lma) k)
    by (apply lg_le; exact Hwhole_le).
  apply Qabs_Qlt_condition in H1. destruct H1 as [H1a H1b].
  apply Qabs_Qlt_condition in H2. destruct H2 as [H2a H2b].
  apply Qabs_Qlt_condition in H3. destruct H3 as [H3a H3b].
  unfold shannon_vec. fold la lb lma.
  assert (Hstep1 : qn W * shannon lma k <= qn W * shannon lb k + (2#3) * eps) by lra.
  assert (Hstep2 : qn W * shannon lma k <= qn W * (shannon lb k + (2#3) * eps)).
  { assert ( (2#3) * eps <= qn W * ((2#3) * eps) ).
    { setoid_replace ((2#3) * eps) with (1 * ((2#3) * eps)) at 1 by ring.
      apply Qmult_le_compat_r; lra. }
    lra. }
  assert (Hstep3 : shannon lma k <= shannon lb k + (2#3) * eps).
  { destruct (Qlt_le_dec (shannon lb k + (2#3) * eps) (shannon lma k)) as [Hbad | Hgood]; [ | exact Hgood ].
    assert (qn W * (shannon lb k + (2#3) * eps) < qn W * shannon lma k)
      by (apply Qmult_lt_l; lra).
    lra. }
  lra.
Qed.

Lemma int_run_total_pos : forall N M t a steps,
  (0 < M)%nat -> (0 < nsum a (seq 0 N))%nat -> int_rows_eq N M t ->
  (0 < nsum (int_run N t a steps) (seq 0 N))%nat.
Proof.
  intros N M t a steps HM Ha Hrows.
  induction steps as [| s IH]; [ exact Ha | ].
  cbn [int_run]. rewrite (int_mix_total N M t _ Hrows). nia.
Qed.

(** ★★ MULTI-STEP SHANNON SECOND LAW ALONG ANY TRAJECTORY (NO PAST HYPOTHESIS):
    For any stages m <= n of the Markov chain run and any initial state a,
    true Shannon entropy never decreases from stage m to stage n. *)
Theorem shannon_entropy_along_the_run : forall N M t a m n,
  (0 < M)%nat -> (0 < nsum a (seq 0 N))%nat ->
  int_rows_eq N M t -> int_cols_eq N M t ->
  (m <= n)%nat ->
  forall eps : Q, 0 < eps ->
    exists K : nat, forall k : nat, (K <= k)%nat ->
      shannon_vec N (int_run N t a m) k <= shannon_vec N (int_run N t a n) k + eps.
Proof.
  intros N M t a m n HM Ha Hrows Hcols Hmn.
  induction Hmn as [| n' Hmn' IH].
  - intros eps Heps. exists 0%nat. intros k _. lra.
  - intros eps Heps.
    assert (He2 : 0 < (1#2) * eps) by lra.
    destruct (IH ((1#2) * eps) He2) as [K1 H1].
    pose proof (int_run_total_pos N M t a n' HM Ha Hrows) as Hpos'.
    destruct (shannon_entropy_does_not_fall N M t (int_run N t a n')
                HM Hpos' Hrows Hcols ((1#2) * eps) He2) as [K2 H2].
    exists (K1 + K2)%nat. intros k Hk.
    specialize (H1 k ltac:(lia)). specialize (H2 k ltac:(lia)).
    cbn [int_run]. lra.
Qed.

(* ===================================================================== *)
(*  2. Universal Tangent Inequality 1 + U <= exp_R U (0 axioms)          *)
(* ===================================================================== *)

Local Open Scope cauchy_scope.

Lemma cauchy_le_trans_0ax : forall A B C : CauchySeq,
  cauchy_le A B -> cauchy_le B C -> cauchy_le A C.
Proof.
  intros A B C HAB HBC eps Heps.
  assert (He2 : 0 < (1#2) * eps) by lra.
  destruct (HAB ((1#2) * eps) He2) as [N1 H1].
  destruct (HBC ((1#2) * eps) He2) as [N2 H2].
  exists (N1 + N2)%nat. intros n Hn.
  specialize (H1 n ltac:(lia)). specialize (H2 n ltac:(lia)). lra.
Qed.

Lemma cauchy_le_compat_0ax : forall A A' B B' : CauchySeq,
  A ~~ A' -> B ~~ B' -> cauchy_le A B -> cauchy_le A' B'.
Proof.
  intros A A' B B' HA HB HAB.
  eapply cauchy_le_trans_0ax; [ apply cauchy_le_of_equiv, cauchy_equiv_sym; exact HA | ].
  eapply cauchy_le_trans_0ax; [ exact HAB | apply cauchy_le_of_equiv; exact HB ].
Qed.

Lemma cauchy_le_add_0ax : forall A B C D : CauchySeq,
  cauchy_le A B -> cauchy_le C D -> cauchy_le (cauchy_add A C) (cauchy_add B D).
Proof.
  intros A B C D HAB HCD eps Heps.
  assert (He2 : 0 < (1#2) * eps) by lra.
  destruct (HAB ((1#2) * eps) He2) as [N1 H1].
  destruct (HCD ((1#2) * eps) He2) as [N2 H2].
  exists (N1 + N2)%nat. intros n Hn.
  specialize (H1 n ltac:(lia)). specialize (H2 n ltac:(lia)).
  cbn [cs_seq cauchy_add]. lra.
Qed.

Lemma cauchy_le_mul_nonneg_l : forall P A B : CauchySeq,
  (exists N0 : nat, forall n : nat, (N0 <= n)%nat -> 0 <= cs_seq P n) ->
  cauchy_le A B ->
  cauchy_le (cauchy_mul P A) (cauchy_mul P B).
Proof.
  intros P A B [N0 Hnn] HAB eps Heps.
  destruct (cauchy_bounded P) as [BP [HBP Hbound]].
  assert (Hd : 0 < eps / (BP + 1)) by (apply Qlt_shift_div_l; lra).
  destruct (HAB (eps / (BP + 1)) Hd) as [N1 H1].
  exists (N0 + N1)%nat. intros n Hn.
  pose proof (Hnn n ltac:(lia)) as Hpn.
  pose proof (Hbound n) as Hbn.
  pose proof (H1 n ltac:(lia)) as H1n.
  assert (HpB : cs_seq P n <= BP).
  { apply Qle_trans with (Qabs (cs_seq P n)); [ rewrite Qabs_pos; lra | exact Hbn ]. }
  cbn [cs_seq cauchy_mul].
  assert (Hdiff : cs_seq P n * cs_seq A n - cs_seq P n * cs_seq B n <=
                  cs_seq P n * (eps / (BP + 1))).
  { setoid_replace (cs_seq P n * cs_seq A n - cs_seq P n * cs_seq B n)
      with (cs_seq P n * (cs_seq A n - cs_seq B n)) by ring.
    rewrite !(Qmult_comm (cs_seq P n)).
    apply Qmult_le_compat_r; lra. }
  assert (Hstep : cs_seq P n * (eps / (BP + 1)) < eps).
  { apply Qle_lt_trans with (BP * (eps / (BP + 1))).
    - apply Qmult_le_compat_r; [ exact HpB | apply Qlt_le_weak; exact Hd ].
    - setoid_replace (BP * (eps / (BP + 1))) with ((BP * eps) / (BP + 1)) by (field; lra).
      apply Qlt_shift_div_r; [ lra | nra ]. }
  lra.
Qed.

Lemma Qfact_ge_1_local : forall k : nat, 1 <= Qfact k.
Proof.
  induction k as [| k IH]; [ cbn; lra | ].
  rewrite Qfact_S.
  assert (H1 : 1 <= inject_Z (Z.of_nat (S k))).
  { change 1 with (inject_Z 1). rewrite <- Zle_Qle. lia. }
  nra.
Qed.

Lemma Qmult_le_compat_l : forall x y z : Q,
  y <= z -> 0 <= x -> x * y <= x * z.
Proof.
  intros x y z Hyz Hx. rewrite !(Qmult_comm x). apply Qmult_le_compat_r; assumption.
Qed.

Lemma exp_term_le_Qpow_nonneg : forall (v : Q) (k : nat),
  0 <= v -> exp_term v k <= Qpow v k.
Proof.
  intros v k Hv. unfold exp_term.
  pose proof (Qfact_ge_1_local k) as Hf.
  pose proof (Qpow_nonneg v k Hv) as Hp.
  unfold Qdiv.
  setoid_replace (Qpow v k) with (Qpow v k * 1) at 2 by ring.
  apply Qmult_le_compat_l; [ | exact Hp ].
  apply Qmult_le_l with (z := Qfact k); [ lra | ].
  setoid_replace (Qfact k * / Qfact k) with 1 by (field; lra). lra.
Qed.

Lemma geom_partial_identity : forall (v : Q) (n : nat),
  (1 - v) * partial_sum (Qpow v) n == 1 - Qpow v (S n).
Proof.
  intros v n. exact (geometric_sum_identity v n).
Qed.

Lemma exp_limit_nonneg_stage_pos : forall (u : Q),
  exists q : Q, 0 < q /\ exists N0 : nat, forall n : nat, (N0 <= n)%nat -> q <= cs_seq (exp_limit u) n.
Proof.
  intro u.
  destruct (Qlt_le_dec 0 u) as [Hpos | Hneg].
  - exists 1. split; [ lra | ]. exists 1%nat. intros n Hn.
    cbn [cs_seq exp_limit series_limit].
    pose proof (exp_lower_bound u n (Qlt_le_weak _ _ Hpos) Hn). lra.
  - destruct (cauchy_bounded (exp_limit (- u))) as [B [HB Hbound]].
    pose proof (exp_neg u) as Hprod.
    destruct (Hprod (1#2) ltac:(lra)) as [N1 HN1].
    exists ((1#2) / B). split; [ apply Qlt_shift_div_l; lra | ].
    exists (1 + N1)%nat. intros n Hn.
    specialize (HN1 n ltac:(lia)). cbn [cs_seq cauchy_mul cauchy_one cauchy_const] in HN1.
    apply Qabs_Qlt_condition in HN1. destruct HN1 as [Hlo _].
    assert (Hpos_neg : 1 <= cs_seq (exp_limit (- u)) n).
    { cbn [cs_seq exp_limit series_limit].
      pose proof (exp_lower_bound (- u) n ltac:(lra) ltac:(lia)). lra. }
    assert (HleB : cs_seq (exp_limit (- u)) n <= B).
    { apply Qle_trans with (Qabs (cs_seq (exp_limit (- u)) n));
        [ rewrite Qabs_pos; lra | apply Hbound ]. }
    assert (Hprod_pos : (1#2) < cs_seq (exp_limit u) n * cs_seq (exp_limit (- u)) n) by lra.
    assert (Heu_pos : 0 < cs_seq (exp_limit u) n) by nra.
    apply Qle_shift_div_r; [ exact HB | ].
    apply Qle_trans with (cs_seq (exp_limit u) n * cs_seq (exp_limit (- u)) n); [ lra | ].
    apply Qmult_le_compat_l; [ exact HleB | lra ].
Qed.

(** Rational tangent bound: 1 + u <= exp(u) for ALL u : Q (positive, zero, and negative!). *)
Theorem exp_limit_ge_one_plus : forall u : Q,
  cauchy_le (cauchy_const (1 + u)) (exp_limit u).
Proof.
  intro u.
  destruct (Qlt_le_dec 0 u) as [Hpos | Hle0].
  - intros eps Heps. exists 1%nat. intros n Hn.
    cbn [cs_seq cauchy_const exp_limit series_limit].
    pose proof (exp_lower_bound u n (Qlt_le_weak _ _ Hpos) Hn). lra.
  - destruct (Qlt_le_dec (- (1)) u) as [Hgt_m1 | Hle_m1].
    + (* -1 < u <= 0: set v := -u in [0, 1); exp(v) <= 1/(1 - v), multiply by (1 - v)*exp(u) *)
      set (v := - u).
      assert (Hv0 : 0 <= v) by (unfold v; lra).
      assert (Hv1 : v < 1) by (unfold v; lra).
      assert (Hgeom : cauchy_le (cauchy_mul (cauchy_const (1 - v)) (exp_limit v)) cauchy_one).
      { intros eps Heps. exists 0%nat. intros n _.
        cbn [cs_seq cauchy_mul cauchy_const exp_limit series_limit cauchy_one].
        assert (Hsum : partial_sum (exp_term v) n <= partial_sum (Qpow v) n).
        { clear -Hv0. induction n as [| n IH]; cbn [partial_sum].
          - pose proof (exp_term_le_Qpow_nonneg v 0 Hv0). lra.
          - pose proof (exp_term_le_Qpow_nonneg v (S n) Hv0). lra. }
        assert (Hm : (1 - v) * partial_sum (exp_term v) n <= (1 - v) * partial_sum (Qpow v) n).
        { rewrite !(Qmult_comm (1 - v)). apply Qmult_le_compat_r; lra. }
        rewrite geom_partial_identity in Hm.
        pose proof (Qpow_nonneg v (S n) Hv0). lra. }
      destruct (exp_limit_nonneg_stage_pos u) as [qu [Hqu [Nu HNu]]].
      assert (Hnn_u : exists N0 : nat, forall n : nat, (N0 <= n)%nat -> 0 <= cs_seq (exp_limit u) n).
      { exists Nu. intros n Hn. pose proof (HNu n Hn). lra. }
      pose proof (cauchy_le_mul_nonneg_l (exp_limit u) _ _ Hnn_u Hgeom) as Hmul.
      assert (Hlhs : cauchy_mul (exp_limit u) (cauchy_mul (cauchy_const (1 - v)) (exp_limit v)) ~~
                     cauchy_const (1 + u)).
      { eapply cauchy_equiv_trans; [ apply cauchy_equiv_sym; apply cauchy_mul_assoc | ].
        eapply cauchy_equiv_trans.
        - apply cauchy_mul_compat; [ apply cauchy_mul_comm | apply cauchy_equiv_refl ].
        - eapply cauchy_equiv_trans; [ apply cauchy_mul_assoc | ].
          eapply cauchy_equiv_trans.
          + apply cauchy_mul_compat; [ apply cauchy_equiv_refl | exact (exp_neg u) ].
          + eapply cauchy_equiv_trans; [ apply cauchy_mul_one_r | ].
            intros eps Heps. exists 0%nat. intros n _.
            cbn [cs_seq cauchy_const].
            setoid_replace ((1 - v) - (1 + u)) with 0 by (unfold v; ring).
            rewrite Qabs_pos; lra. }
      assert (Hrhs : cauchy_mul (exp_limit u) cauchy_one ~~ exp_limit u) by apply cauchy_mul_one_r.
      exact (cauchy_le_compat_0ax _ _ _ _ Hlhs Hrhs Hmul).
    + (* u <= -1: 1 + u <= 0 < q <= exp(u) *)
      destruct (exp_limit_nonneg_stage_pos u) as [qu [Hqu [Nu HNu]]].
      intros eps Heps. exists Nu. intros n Hn.
      pose proof (HNu n Hn). cbn [cs_seq cauchy_const]. lra.
Qed.

(** ★★ UNIVERSAL REAL-PROCESS TANGENT BOUND (0 axioms):
    For EVERY Cauchy process U, 1 + U <= exp_R U. *)
Theorem exp_R_ge_one_plus : forall U : CauchySeq,
  cauchy_le (cauchy_add cauchy_one U) (exp_R U).
Proof.
  intros U eps Heps.
  assert (He3 : 0 < (1#3) * eps) by lra.
  destruct (diagonal_converges (fun k => exp_limit (cs_seq U k)) (exp_meta_cauchy U)
              ((1#3) * eps) He3) as [K1 HK1].
  destruct (cs_cauchy U ((1#3) * eps) He3) as [K2 HK2].
  set (k0 := (K1 + K2)%nat).
  destruct (HK1 k0 ltac:(unfold k0; lia)) as [N1 HN1].
  destruct (exp_limit_ge_one_plus (cs_seq U k0) ((1#3) * eps) He3) as [N2 HN2].
  exists (k0 + N1 + N2)%nat. intros n Hn.
  specialize (HN1 n ltac:(lia)).
  specialize (HN2 n ltac:(lia)).
  specialize (HK2 n k0 ltac:(lia) ltac:(unfold k0; lia)).
  apply Qabs_Qlt_condition in HN1. destruct HN1 as [HN1a HN1b].
  apply Qabs_Qlt_condition in HK2. destruct HK2 as [HK2a HK2b].
  unfold exp_R.
  cbn [cs_seq cauchy_add cauchy_one cauchy_const] in *.
  lra.
Qed.

(* ===================================================================== *)
(*  3. Constructive Surprisal -ln(P) on Probability Processes in (0, 1]   *)
(* ===================================================================== *)

Definition clamp_prob (q x : Q) : Q :=
  if Qlt_le_dec x q then q else if Qlt_le_dec 1 x then 1 else x.

Lemma clamp_prob_bounds : forall q x : Q,
  0 < q -> q <= 1 -> q <= clamp_prob q x /\ clamp_prob q x <= 1.
Proof.
  intros q x Hq0 Hq1. unfold clamp_prob.
  destruct (Qlt_le_dec x q); [ lra | ].
  destruct (Qlt_le_dec 1 x); lra.
Qed.

Lemma clamp_prob_id : forall q x : Q,
  q <= x -> x <= 1 -> clamp_prob q x == x.
Proof.
  intros q x Hlo Hhi. unfold clamp_prob.
  destruct (Qlt_le_dec x q); [ lra | ].
  destruct (Qlt_le_dec 1 x); lra.
Qed.

Lemma clamp_prob_lipschitz : forall q x y : Q,
  0 < q -> q <= 1 -> Qabs (clamp_prob q x - clamp_prob q y) <= Qabs (x - y).
Proof.
  intros q x y Hq0 Hq1. unfold clamp_prob.
  destruct (Qlt_le_dec x q); destruct (Qlt_le_dec y q);
  repeat destruct (Qlt_le_dec 1 _);
  apply Qabs_case; intros; try (apply Qabs_case; intros); lra.
Qed.

Lemma comp_in_unit_for_prob : forall q x : Q,
  0 < q -> q <= 1 -> 0 <= 1 - clamp_prob q x /\ 1 - clamp_prob q x < 1.
Proof.
  intros q x Hq0 Hq1.
  destruct (clamp_prob_bounds q x Hq0 Hq1). lra.
Qed.

Lemma log_partial_lipschitz_unit : forall (rho z1 z2 : Q) (n : nat),
  0 <= rho -> rho < 1 ->
  0 <= z1 -> z1 <= rho ->
  0 <= z2 -> z2 <= rho ->
  Qabs (log_series_partial z1 n - log_series_partial z2 n) <=
    Qabs (z1 - z2) * partial_sum (Qpow rho) n.
Proof.
  intros rho z1 z2 n Hrho0 Hrho1 Hz10 Hz1r Hz20 Hz2r.
  induction n as [| n IH].
  - cbn [log_series_partial partial_sum log_series_term Qpow].
    setoid_replace (z1 * 1 / 1 - z2 * 1 / 1) with (z1 - z2) by field.
    lra.
  - rewrite !log_series_partial_step. cbn [partial_sum].
    setoid_replace ((log_series_partial z1 n + log_series_term z1 (S (S n))) -
                    (log_series_partial z2 n + log_series_term z2 (S (S n))))
      with ((log_series_partial z1 n - log_series_partial z2 n) +
            (log_series_term z1 (S (S n)) - log_series_term z2 (S (S n)))) by ring.
    eapply Qle_trans; [ apply Qabs_triangle | ].
    assert (Hterm : Qabs (log_series_term z1 (S (S n)) - log_series_term z2 (S (S n))) <=
                    Qabs (z1 - z2) * Qpow rho (S n)).
    { cbn [log_series_term].
      set (m := S n).
      assert (Hm_pos : 0 < inject_Z (Z.of_nat (S m))).
      { change 0 with (inject_Z 0). rewrite <- Zlt_Qlt. lia. }
      setoid_replace (Qpow z1 (S m) / inject_Z (Z.of_nat (S m)) -
                      Qpow z2 (S m) / inject_Z (Z.of_nat (S m)))
        with ((Qpow z1 (S m) - Qpow z2 (S m)) * / inject_Z (Z.of_nat (S m))) by (unfold Qdiv; ring).
      rewrite Qabs_Qmult, (Qabs_pos (/ inject_Z (Z.of_nat (S m))))
        by (apply Qlt_le_weak, Qinv_lt_0_compat; exact Hm_pos).
      assert (Hz1a : Qabs z1 <= rho) by (rewrite Qabs_pos; lra).
      assert (Hz2a : Qabs z2 <= rho) by (rewrite Qabs_pos; lra).
      pose proof (Qpow_diff_bound z1 z2 rho m Hz1a Hz2a) as Hpow.
      apply Qle_trans with
        ((inject_Z (Z.of_nat (S m)) * Qpow rho m * Qabs (z1 - z2)) * / inject_Z (Z.of_nat (S m))).
      - apply Qmult_le_compat_r; [ exact Hpow | apply Qlt_le_weak, Qinv_lt_0_compat; exact Hm_pos ].
      - setoid_replace ((inject_Z (Z.of_nat (S m)) * Qpow rho m * Qabs (z1 - z2)) *
                        / inject_Z (Z.of_nat (S m)))
          with (Qabs (z1 - z2) * Qpow rho m) by (field; lra).
        unfold m. apply Qle_refl. }
    lra.
Qed.

Lemma partial_sum_geom_bound : forall (rho : Q) (n : nat),
  0 <= rho -> rho < 1 -> partial_sum (Qpow rho) n <= / (1 - rho).
Proof.
  intros rho n Hrho0 Hrho1.
  setoid_replace (/ (1 - rho)) with (1 / (1 - rho)) by (unfold Qdiv; ring).
  apply Qle_shift_div_l; [ lra | ].
  rewrite (Qmult_comm _ (1 - rho)), geom_partial_identity.
  pose proof (Qpow_nonneg rho (S n) Hrho0). lra.
Qed.

Lemma log_partial_tail_unit : forall (rho z : Q) (m n : nat),
  0 <= rho -> rho < 1 -> 0 <= z -> z <= rho -> (n <= m)%nat ->
  Qabs (log_series_partial z m - log_series_partial z n) <=
    Qabs (partial_sum (Qpow rho) m - partial_sum (Qpow rho) n).
Proof.
  intros rho z m n Hrho0 Hrho1 Hz0 Hzr Hnm.
  assert (Hstep : forall d : nat,
    0 <= log_series_partial z (n + d) - log_series_partial z n /\
    log_series_partial z (n + d) - log_series_partial z n <=
      partial_sum (Qpow rho) (n + d) - partial_sum (Qpow rho) n).
  { induction d as [| d IH].
    - replace (n + 0)%nat with n by lia. split; lra.
    - replace (n + S d)%nat with (S (n + d))%nat by lia.
      rewrite log_series_partial_step. cbn [partial_sum].
      pose proof (log_series_term_nonneg z (S (S (n + d))) Hz0) as Hnn.
      pose proof (log_series_term_le_power z (S (S (n + d))) Hz0 ltac:(lra) ltac:(lia)) as Htp.
      assert (Hpow_le : Qpow z (S (S (n + d))) <= Qpow rho (S (n + d))).
      { change (Qpow z (S (S (n + d)))) with (z * Qpow z (S (n + d))).
        apply Qle_trans with (1 * Qpow z (S (n + d))).
        - apply Qmult_le_compat_r; [ lra | apply Qpow_nonneg; exact Hz0 ].
        - rewrite Qmult_1_l. apply Qpow_le_mono_base; assumption. }
      split; lra. }
  destruct (Nat.le_exists_sub n m Hnm) as [d [Hd _]].
  replace m with (n + d)%nat by lia.
  destruct (Hstep d) as [H1 H2].
  rewrite !Qabs_pos; lra.
Qed.

Lemma surprisal_meta_cauchy : forall (P : CauchySeq) (q : Q)
  (Hq0 : 0 < q) (Hq1 : q <= 1),
  meta_cauchy (fun k =>
    ln_proc (1 - clamp_prob q (cs_seq P k))
            (proj1 (comp_in_unit_for_prob q (cs_seq P k) Hq0 Hq1))
            (proj2 (comp_in_unit_for_prob q (cs_seq P k) Hq0 Hq1))).
Proof.
  intros P q Hq0 Hq1 eps Heps.
  set (rho := 1 - q).
  assert (Hrho0 : 0 <= rho) by (unfold rho; lra).
  assert (Hrho1 : rho < 1) by (unfold rho; lra).
  destruct (geometric_series_cauchy rho Hrho0 Hrho1 eps Heps) as [N1 HN1].
  assert (Hdc : 0 < eps * q) by nra.
  destruct (cs_cauchy P (eps * q) Hdc) as [N2 HN2].
  exists (N1 + N2)%nat. split.
  - (* Equi-Cauchy *)
    intros k m n Hk Hm Hn.
    set (zk := 1 - clamp_prob q (cs_seq P k)).
    assert (Hzk0 : 0 <= zk) by (unfold zk; destruct (clamp_prob_bounds q (cs_seq P k) Hq0 Hq1); lra).
    assert (Hzkr : zk <= rho) by (unfold zk, rho; destruct (clamp_prob_bounds q (cs_seq P k) Hq0 Hq1); lra).
    cbn [cs_seq ln_proc series_limit]. fold (log_series_partial zk m) (log_series_partial zk n).
    destruct (Nat.le_ge_cases n m) as [Hnm | Hmn].
    + eapply Qle_lt_trans; [ apply (log_partial_tail_unit rho zk m n Hrho0 Hrho1 Hzk0 Hzkr Hnm) | ].
      apply HN1; lia.
    + setoid_replace (log_series_partial zk m - log_series_partial zk n)
        with (- (log_series_partial zk n - log_series_partial zk m)) by ring.
      rewrite Qabs_opp.
      eapply Qle_lt_trans; [ apply (log_partial_tail_unit rho zk n m Hrho0 Hrho1 Hzk0 Hzkr Hmn) | ].
      apply HN1; lia.
  - (* Cross-closeness *)
    intros k l n Hk Hl Hn.
    set (zk := 1 - clamp_prob q (cs_seq P k)).
    set (zl := 1 - clamp_prob q (cs_seq P l)).
    assert (Hzk0 : 0 <= zk) by (unfold zk; destruct (clamp_prob_bounds q (cs_seq P k) Hq0 Hq1); lra).
    assert (Hzkr : zk <= rho) by (unfold zk, rho; destruct (clamp_prob_bounds q (cs_seq P k) Hq0 Hq1); lra).
    assert (Hzl0 : 0 <= zl) by (unfold zl; destruct (clamp_prob_bounds q (cs_seq P l) Hq0 Hq1); lra).
    assert (Hzlr : zl <= rho) by (unfold zl, rho; destruct (clamp_prob_bounds q (cs_seq P l) Hq0 Hq1); lra).
    cbn [cs_seq ln_proc series_limit]. fold (log_series_partial zk n) (log_series_partial zl n).
    eapply Qle_lt_trans.
    + apply (log_partial_lipschitz_unit rho zk zl n Hrho0 Hrho1 Hzk0 Hzkr Hzl0 Hzlr).
    + pose proof (partial_sum_geom_bound rho n Hrho0 Hrho1) as Hgb.
      setoid_replace (1 - rho) with q in Hgb by (unfold rho; ring).
      assert (Hdiff : Qabs (zk - zl) <= Qabs (cs_seq P k - cs_seq P l)).
      { unfold zk, zl.
        setoid_replace ((1 - clamp_prob q (cs_seq P k)) - (1 - clamp_prob q (cs_seq P l)))
          with (- (clamp_prob q (cs_seq P k) - clamp_prob q (cs_seq P l))) by ring.
        rewrite Qabs_opp. apply clamp_prob_lipschitz; assumption. }
      pose proof (HN2 k l ltac:(lia) ltac:(lia)) as Hkl.
      apply Qle_lt_trans with (Qabs (cs_seq P k - cs_seq P l) * / q).
      * apply Qle_trans with (Qabs (zk - zl) * / q).
        -- apply Qmult_le_compat_l; [ exact Hgb | apply Qabs_nonneg ].
        -- apply Qmult_le_compat_r; [ exact Hdiff | apply Qlt_le_weak, Qinv_lt_0_compat; exact Hq0 ].
      * change (Qabs (cs_seq P k - cs_seq P l) * / q) with (Qabs (cs_seq P k - cs_seq P l) / q).
        apply Qlt_shift_div_r; [ exact Hq0 | exact Hkl ].
Qed.

(** Constructive real surprisal -ln(P) for any probability process P in [q, 1]. *)
Definition surprisal_R (P : CauchySeq) (q : Q) (Hq0 : 0 < q) (Hq1 : q <= 1) : CauchySeq :=
  diagonal_limit
    (fun k =>
      ln_proc (1 - clamp_prob q (cs_seq P k))
              (proj1 (comp_in_unit_for_prob q (cs_seq P k) Hq0 Hq1))
              (proj2 (comp_in_unit_for_prob q (cs_seq P k) Hq0 Hq1)))
    (surprisal_meta_cauchy P q Hq0 Hq1).

Lemma surprisal_R_nonneg : forall P q Hq0 Hq1,
  cauchy_le (cauchy_const 0) (surprisal_R P q Hq0 Hq1).
Proof.
  intros P q Hq0 Hq1 eps Heps. exists 0%nat. intros n _.
  cbn [cs_seq cauchy_const surprisal_R diagonal_limit ln_proc series_limit].
  fold (log_series_partial (1 - clamp_prob q (cs_seq P n)) n).
  destruct (comp_in_unit_for_prob q (cs_seq P n) Hq0 Hq1) as [Hz0 _].
  pose proof (log_series_partial_nonneg (1 - clamp_prob q (cs_seq P n)) n Hz0).
  lra.
Qed.

(** Fundamental exponential identity of surprisal: P * exp_R(surprisal_R P) ~~ 1! *)
Theorem mul_exp_R_surprisal : forall (P : CauchySeq) (q : Q) (N0 : nat)
  (Hq0 : 0 < q) (Hq1 : q <= 1),
  (forall n : nat, (N0 <= n)%nat -> q <= cs_seq P n /\ cs_seq P n <= 1) ->
  cauchy_mul P (exp_R (surprisal_R P q Hq0 Hq1)) ~~ cauchy_one.
Proof.
  intros P q N0 Hq0 Hq1 Hbounds eps Heps.
  set (S := surprisal_R P q Hq0 Hq1).
  destruct (cauchy_bounded (exp_R S)) as [BE [HBE HboundE]].
  assert (LB_S : exists BS : Q, 0 < BS /\ forall k m, Qabs (cs_seq (ln_proc (1 - clamp_prob q (cs_seq P k))
    (proj1 (comp_in_unit_for_prob q (cs_seq P k) Hq0 Hq1))
    (proj2 (comp_in_unit_for_prob q (cs_seq P k) Hq0 Hq1))) m) <= BS).
  { exists (/ q + 1). split; [ pose proof (Qinv_lt_0_compat q Hq0); lra | ].
    intros k m.
    destruct (s_bound (1 - clamp_prob q (cs_seq P k))
                (proj1 (comp_in_unit_for_prob q (cs_seq P k) Hq0 Hq1))
                (proj2 (comp_in_unit_for_prob q (cs_seq P k) Hq0 Hq1)) m) as [H1 H2].
    rewrite Qabs_pos by exact H1.
    destruct (clamp_prob_bounds q (cs_seq P k) Hq0 Hq1) as [Hcl _].
    assert (/ (1 - (1 - clamp_prob q (cs_seq P k))) <= / q).
    { setoid_replace (1 - (1 - clamp_prob q (cs_seq P k))) with (clamp_prob q (cs_seq P k)) by ring.
      apply Qmult_le_l with (z := clamp_prob q (cs_seq P k)); [ lra | ].
      setoid_replace (clamp_prob q (cs_seq P k) * / clamp_prob q (cs_seq P k)) with 1 by (field; lra).
      apply Qmult_le_l with (z := q); [ exact Hq0 | ].
      setoid_replace (q * (clamp_prob q (cs_seq P k) * / q)) with (clamp_prob q (cs_seq P k)) by (field; lra).
      lra. }
    lra. }
  destruct LB_S as [BS [HBS HboundS]].
  destruct (cauchy_bounded (exp_limit BS)) as [ME [HME HboundME]].
  set (Llip := exp_term BS 0 + ME + 1).
  assert (HLlip : 0 < Llip) by (unfold Llip, exp_term; cbn; lra).
  assert (Hd1 : 0 < (1#4) * eps / Llip) by (apply Qlt_shift_div_l; lra).
  destruct (diagonal_converges _ (surprisal_meta_cauchy P q Hq0 Hq1)
              ((1#4) * eps / Llip) Hd1) as [K1 HK1].
  assert (Hd2 : 0 < (1#4) * eps / (BE + 1)) by (apply Qlt_shift_div_l; lra).
  destruct (cs_cauchy P ((1#4) * eps / (BE + 1)) Hd2) as [K2 HK2].
  set (k0 := (N0 + K1 + K2)%nat).
  destruct (Hbounds k0 ltac:(unfold k0; lia)) as [Hlo0 Hhi0].
  set (rk := cs_seq P k0).
  set (zk := 1 - clamp_prob q rk).
  assert (Hzk_eq : zk == 1 - rk)
    by (unfold zk; rewrite clamp_prob_id; [ reflexivity | exact Hlo0 | exact Hhi0 ]).
  set (Lk := ln_proc zk
              (proj1 (comp_in_unit_for_prob q rk Hq0 Hq1))
              (proj2 (comp_in_unit_for_prob q rk Hq0 Hq1))).
  (* exp_R Lk * (1 - zk) ~~ 1 by exp_R_ln_proc_is_geom and geom_inv *)
  pose proof (exp_R_ln_proc_is_geom zk
                (proj1 (comp_in_unit_for_prob q rk Hq0 Hq1))
                (proj2 (comp_in_unit_for_prob q rk Hq0 Hq1))) as Hkey.
  pose proof (geom_inv zk
                (proj1 (comp_in_unit_for_prob q rk Hq0 Hq1))
                (proj2 (comp_in_unit_for_prob q rk Hq0 Hq1))) as Hginv.
  assert (Hrk_key : cauchy_mul (cauchy_const rk) (exp_R Lk) ~~ cauchy_one).
  { eapply cauchy_equiv_trans; [ | exact Hginv ].
    apply cauchy_mul_compat; [ apply cauchy_const_wd; lra | exact Hkey ]. }
  destruct (Hrk_key ((1#4) * eps) ltac:(lra)) as [M1 HM1].
  (* Also exp_R Lk is close to exp_R S within (1/4)*eps! *)
  destruct (HK1 k0 ltac:(unfold k0; lia)) as [M2 HM2].
  exists (k0 + M1 + M2)%nat. intros n Hn.
  pose proof (HM1 n ltac:(lia)) as E1.
  pose proof (HM2 n ltac:(lia)) as E2.
  pose proof (HK2 n k0 ltac:(lia) ltac:(unfold k0; lia)) as E3.
  cbn [cs_seq cauchy_mul cauchy_const cauchy_one] in E1 |- *.
  (* Bound |cs_seq (exp_R Lk) n - cs_seq (exp_R S) n| via exp_partial_lipschitz *)
  assert (HBS_Lk : Qabs (cs_seq Lk n) <= BS) by (apply HboundS).
  assert (HBS_S : Qabs (cs_seq S n) <= BS) by (unfold S, surprisal_R; cbn; apply HboundS).
  pose proof (exp_partial_lipschitz (cs_seq Lk n) (cs_seq S n) BS n HBS_Lk HBS_S) as Hlip.
  pose proof (exp_pred_sum_bound BS ME n (Qlt_le_weak _ _ HBS)
                (fun N => Qle_trans _ _ _ (Qle_Qabs _) (HboundME N))) as Hpred.
  assert (Hexp_diff : Qabs (cs_seq (exp_R Lk) n - cs_seq (exp_R S) n) < (1#4) * eps).
  { cbn [cs_seq exp_R diagonal_limit exp_limit series_limit].
    eapply Qle_lt_trans; [ exact Hlip | ].
    apply Qle_lt_trans with (Qabs (cs_seq Lk n - cs_seq S n) * Llip).
    - apply Qmult_le_compat_l; [ unfold Llip; lra | apply Qabs_nonneg ].
    - setoid_replace ((1#4) * eps) with (((1#4) * eps / Llip) * Llip) by (field; lra).
      apply Qmult_lt_compat_r; [ exact HLlip | exact E2 ]. }
  destruct (Hbounds n ltac:(lia)) as [Hpn0 Hpn1].
  assert (Hrk_abs : Qabs rk <= 1) by (unfold rk; rewrite Qabs_pos; lra).
  assert (Hdiff_split :
    cs_seq P n * cs_seq (exp_R S) n - 1 ==
    (cs_seq P n - rk) * cs_seq (exp_R S) n +
    rk * (cs_seq (exp_R S) n - cs_seq (exp_R Lk) n) +
    (rk * cs_seq (exp_R Lk) n - 1)) by ring.
  assert (Hqabs_eq : Qabs (cs_seq P n * cs_seq (exp_R S) n - 1) ==
    Qabs ((cs_seq P n - rk) * cs_seq (exp_R S) n +
          rk * (cs_seq (exp_R S) n - cs_seq (exp_R Lk) n) +
          (rk * cs_seq (exp_R Lk) n - 1)))
    by (apply Qabs_wd; exact Hdiff_split).
  rewrite Hqabs_eq.
  eapply Qle_lt_trans; [ apply Qabs_triangle | ].
  assert (Ht12 :
    Qabs ((cs_seq P n - rk) * cs_seq (exp_R S) n +
          rk * (cs_seq (exp_R S) n - cs_seq (exp_R Lk) n)) <=
    Qabs ((cs_seq P n - rk) * cs_seq (exp_R S) n) +
    Qabs (rk * (cs_seq (exp_R S) n - cs_seq (exp_R Lk) n)))
    by apply Qabs_triangle.
  assert (Hb1 : Qabs ((cs_seq P n - rk) * cs_seq (exp_R S) n) < (1#4) * eps).
  { rewrite Qabs_Qmult.
    apply Qle_lt_trans with (Qabs (cs_seq P n - rk) * (BE + 1)).
    - apply Qmult_le_compat_l; [ pose proof (HboundE n); lra | apply Qabs_nonneg ].
    - setoid_replace ((1#4) * eps) with (((1#4) * eps / (BE + 1)) * (BE + 1)) by (field; lra).
      apply Qmult_lt_compat_r; [ lra | exact E3 ]. }
  assert (Hb2 : Qabs (rk * (cs_seq (exp_R S) n - cs_seq (exp_R Lk) n)) < (1#4) * eps).
  { rewrite Qabs_Qmult.
    setoid_replace (cs_seq (exp_R S) n - cs_seq (exp_R Lk) n)
      with (- (cs_seq (exp_R Lk) n - cs_seq (exp_R S) n)) by ring.
    rewrite Qabs_opp.
    apply Qle_lt_trans with (1 * Qabs (cs_seq (exp_R Lk) n - cs_seq (exp_R S) n)).
    - apply Qmult_le_compat_r; [ exact Hrk_abs | apply Qabs_nonneg ].
    - lra. }
  lra.
Qed.

Corollary exp_R_neg_surprisal : forall (P : CauchySeq) (q : Q) (N0 : nat)
  (Hq0 : 0 < q) (Hq1 : q <= 1),
  (forall n : nat, (N0 <= n)%nat -> q <= cs_seq P n /\ cs_seq P n <= 1) ->
  exp_R (cauchy_neg (surprisal_R P q Hq0 Hq1)) ~~ P.
Proof.
  intros P q N0 Hq0 Hq1 Hbounds.
  set (S := surprisal_R P q Hq0 Hq1).
  pose proof (mul_exp_R_surprisal P q N0 Hq0 Hq1 Hbounds) as Hmul.
  pose proof (exp_R_neg S) as Hneg.
  eapply cauchy_equiv_trans; [ apply cauchy_equiv_sym; apply cauchy_mul_one_l | ].
  eapply cauchy_equiv_trans.
  - apply cauchy_mul_compat; [ apply cauchy_equiv_sym; exact Hmul | apply cauchy_equiv_refl ].
  - eapply cauchy_equiv_trans; [ apply cauchy_mul_assoc | ].
    eapply cauchy_equiv_trans.
    + apply cauchy_mul_compat; [ apply cauchy_equiv_refl | exact Hneg ].
    + apply cauchy_mul_one_r.
Qed.

(** Quotient exponential identity for two probability processes P, Q:
    P * exp_R(surprisal P - surprisal Q) ~~ Q! *)
Lemma prob_mul_exp_surprisal_diff :
  forall (P Qp : CauchySeq) (qP qQ : Q) (NP NQ : nat)
         (HqP0 : 0 < qP) (HqP1 : qP <= 1)
         (HqQ0 : 0 < qQ) (HqQ1 : qQ <= 1),
    (forall n, (NP <= n)%nat -> qP <= cs_seq P n /\ cs_seq P n <= 1) ->
    (forall n, (NQ <= n)%nat -> qQ <= cs_seq Qp n /\ cs_seq Qp n <= 1) ->
    cauchy_mul P (exp_R (cauchy_sub (surprisal_R P qP HqP0 HqP1)
                                    (surprisal_R Qp qQ HqQ0 HqQ1))) ~~ Qp.
Proof.
  intros P Qp qP qQ NP NQ HqP0 HqP1 HqQ0 HqQ1 HP HQ.
  set (SP := surprisal_R P qP HqP0 HqP1).
  set (SQ := surprisal_R Qp qQ HqQ0 HqQ1).
  eapply cauchy_equiv_trans.
  - apply cauchy_mul_compat; [ apply cauchy_equiv_refl | apply exp_R_add ].
  - eapply cauchy_equiv_trans; [ apply cauchy_equiv_sym; apply cauchy_mul_assoc | ].
    eapply cauchy_equiv_trans.
    + apply cauchy_mul_compat.
      * exact (mul_exp_R_surprisal P qP NP HqP0 HqP1 HP).
      * exact (exp_R_neg_surprisal Qp qQ NQ HqQ0 HqQ1 HQ).
    + apply cauchy_mul_one_l.
Qed.

(** Core per-state Gibbs step on probability processes:
    P * (1 + surprisal P - surprisal Q) <= Q! *)
Lemma prob_gibbs_term_le :
  forall (P Qp : CauchySeq) (qP qQ : Q) (NP NQ : nat)
         (HqP0 : 0 < qP) (HqP1 : qP <= 1)
         (HqQ0 : 0 < qQ) (HqQ1 : qQ <= 1),
    (forall n, (NP <= n)%nat -> qP <= cs_seq P n /\ cs_seq P n <= 1) ->
    (forall n, (NQ <= n)%nat -> qQ <= cs_seq Qp n /\ cs_seq Qp n <= 1) ->
    cauchy_le (cauchy_mul P (cauchy_add cauchy_one
                              (cauchy_sub (surprisal_R P qP HqP0 HqP1)
                                          (surprisal_R Qp qQ HqQ0 HqQ1))))
              Qp.
Proof.
  intros P Qp qP qQ NP NQ HqP0 HqP1 HqQ0 HqQ1 HP HQ.
  set (U := cauchy_sub (surprisal_R P qP HqP0 HqP1) (surprisal_R Qp qQ HqQ0 HqQ1)).
  assert (HnnP : exists N0 : nat, forall n : nat, (N0 <= n)%nat -> 0 <= cs_seq P n).
  { exists NP. intros n Hn. destruct (HP n Hn). lra. }
  pose proof (cauchy_le_mul_nonneg_l P _ _ HnnP (exp_R_ge_one_plus U)) as H1.
  pose proof (prob_mul_exp_surprisal_diff P Qp qP qQ NP NQ HqP0 HqP1 HqQ0 HqQ1 HP HQ) as Heq.
  exact (cauchy_le_compat_0ax _ _ _ _ (cauchy_equiv_refl _) Heq H1).
Qed.

(* ===================================================================== *)
(*  4. Finite Sums of Cauchy Processes & Process Probability Spaces      *)
(* ===================================================================== *)

Fixpoint csum (N : nat) (F : nat -> CauchySeq) : CauchySeq :=
  match N with
  | O => cauchy_const 0
  | S m => cauchy_add (csum m F) (F m)
  end.

Lemma csum_ext : forall N F G,
  (forall i, (i < N)%nat -> F i ~~ G i) -> csum N F ~~ csum N G.
Proof.
  induction N as [| m IH]; intros F G H; [ apply cauchy_equiv_refl | ].
  cbn [csum]. apply cauchy_add_compat.
  - apply IH. intros i Hi. apply H. lia.
  - apply H. lia.
Qed.

Lemma csum_add : forall N F G,
  csum N (fun i => cauchy_add (F i) (G i)) ~~ cauchy_add (csum N F) (csum N G).
Proof.
  induction N as [| m IH]; intros F G.
  - cbn [csum]. apply cauchy_equiv_sym, cauchy_add_zero_r.
  - cbn [csum].
    eapply cauchy_equiv_trans.
    + apply cauchy_add_compat; [ apply IH | apply cauchy_equiv_refl ].
    + apply cs_eq_equiv. intro n.
      cbn [cs_seq cauchy_add cauchy_sub cauchy_neg cauchy_mul cauchy_const cauchy_one]. ring.
Qed.

Lemma csum_neg : forall N F,
  csum N (fun i => cauchy_neg (F i)) ~~ cauchy_neg (csum N F).
Proof.
  induction N as [| m IH]; intro F.
  - apply cs_eq_equiv. intro n.
    cbn [csum cs_seq cauchy_add cauchy_sub cauchy_neg cauchy_mul cauchy_const cauchy_one]. ring.
  - cbn [csum].
    eapply cauchy_equiv_trans.
    + apply cauchy_add_compat; [ apply IH | apply cauchy_equiv_refl ].
    + apply cs_eq_equiv. intro n.
      cbn [cs_seq cauchy_add cauchy_sub cauchy_neg cauchy_mul cauchy_const cauchy_one]. ring.
Qed.

Lemma csum_scale_l : forall N (A : CauchySeq) F,
  csum N (fun i => cauchy_mul A (F i)) ~~ cauchy_mul A (csum N F).
Proof.
  induction N as [| m IH]; intros A F.
  - cbn [csum]. apply cauchy_equiv_sym, cauchy_mul_zero_r.
  - cbn [csum].
    eapply cauchy_equiv_trans.
    + apply cauchy_add_compat; [ apply IH | apply cauchy_equiv_refl ].
    + apply cauchy_equiv_sym, cauchy_distrib_l.
Qed.

Lemma csum_scale_r : forall N (A : CauchySeq) F,
  csum N (fun i => cauchy_mul (F i) A) ~~ cauchy_mul (csum N F) A.
Proof.
  induction N as [| m IH]; intros A F.
  - cbn [csum].
    eapply cauchy_equiv_trans; [ | apply cauchy_mul_comm ].
    apply cauchy_equiv_sym, cauchy_mul_zero_r.
  - cbn [csum].
    eapply cauchy_equiv_trans.
    + apply cauchy_add_compat; [ apply IH | apply cauchy_equiv_refl ].
    + apply cauchy_equiv_sym, cauchy_distrib_r.
Qed.

Lemma csum_le : forall N F G,
  (forall i, (i < N)%nat -> cauchy_le (F i) (G i)) ->
  cauchy_le (csum N F) (csum N G).
Proof.
  induction N as [| m IH]; intros F G H.
  - apply cauchy_le_refl.
  - cbn [csum]. apply cauchy_le_add_0ax.
    + apply IH. intros i Hi. apply H. lia.
    + apply H. lia.
Qed.

Lemma csum_swap : forall N M (F : nat -> nat -> CauchySeq),
  csum N (fun i => csum M (fun j => F i j)) ~~
  csum M (fun j => csum N (fun i => F i j)).
Proof.
  induction N as [| n IH]; intros M F.
  - apply cs_eq_equiv. intro k.
    induction M as [| m IHm]; cbn [csum cs_seq cauchy_add cauchy_const] in *; lra.
  - cbn [csum].
    eapply cauchy_equiv_trans.
    + apply cauchy_add_compat; [ apply IH | apply cauchy_equiv_refl ].
    + apply cauchy_equiv_sym, csum_add.
Qed.

(** Finite probability distribution whose probabilities are Cauchy processes bounded
    below by a rational floor pd_floor > 0 from the stage pd_stage on. *)
Record ProcessDist (N : nat) := mkProcessDist {
  pd_prob : nat -> CauchySeq;
  pd_floor : Q;
  pd_stage : nat;
  pd_floor_pos : 0 < pd_floor;
  pd_floor_le1 : pd_floor <= 1;
  pd_bounds : forall i n, (i < N)%nat -> (pd_stage <= n)%nat ->
              pd_floor <= cs_seq (pd_prob i) n /\ cs_seq (pd_prob i) n <= 1;
  pd_norm : csum N pd_prob ~~ cauchy_one
}.

Definition pd_surprisal {N : nat} (P : ProcessDist N) (i : nat) : CauchySeq :=
  surprisal_R (pd_prob N P i) (pd_floor N P) (pd_floor_pos N P) (pd_floor_le1 N P).

(** Real-process Shannon entropy in nats and in bits (via Log2Process.log2_of). *)
Definition real_shannon_ln {N : nat} (P : ProcessDist N) : CauchySeq :=
  csum N (fun i => cauchy_mul (pd_prob N P i) (pd_surprisal P i)).

Definition real_shannon_bits {N : nat} (P : ProcessDist N) : CauchySeq :=
  log2_of (real_shannon_ln P).

(** Real-process Kullback-Leibler divergence D_KL(P || Q) in nats and bits. *)
Definition real_kl_ln {N : nat} (P Q_dist : ProcessDist N) : CauchySeq :=
  csum N (fun i => cauchy_mul (pd_prob N P i)
                     (cauchy_sub (pd_surprisal Q_dist i) (pd_surprisal P i))).

Definition real_kl_bits {N : nat} (P Q_dist : ProcessDist N) : CauchySeq :=
  log2_of (real_kl_ln P Q_dist).

Theorem real_shannon_ln_nonneg : forall {N : nat} (P : ProcessDist N),
  cauchy_le (cauchy_const 0) (real_shannon_ln P).
Proof.
  intros N P. unfold real_shannon_ln.
  assert (Hz : cauchy_const 0 ~~ csum N (fun _ => cauchy_const 0)).
  { clear. induction N as [| m IH]; [ apply cauchy_equiv_refl | ].
    cbn [csum]. eapply cauchy_equiv_trans; [ exact IH | apply cauchy_equiv_sym, cauchy_add_zero_r ]. }
  eapply cauchy_le_compat_0ax; [ apply cauchy_equiv_sym; exact Hz | apply cauchy_equiv_refl | ].
  apply csum_le. intros i Hi.
  assert (Hnn : exists N0 : nat, forall n : nat, (N0 <= n)%nat -> 0 <= cs_seq (pd_prob N P i) n).
  { exists (pd_stage N P). intros n Hn.
    destruct (pd_bounds N P i n Hi Hn). pose proof (pd_floor_pos N P). lra. }
  pose proof (cauchy_le_mul_nonneg_l (pd_prob N P i) _ _ Hnn
                (surprisal_R_nonneg (pd_prob N P i) (pd_floor N P)
                   (pd_floor_pos N P) (pd_floor_le1 N P))) as Hle.
  exact (cauchy_le_compat_0ax _ _ _ _ (cauchy_mul_zero_r _) (cauchy_equiv_refl _) Hle).
Qed.

(** ★★ REAL-PROCESS GIBBS' INEQUALITY (0 axioms):
    For any two distributions P, Q with real Cauchy-process probabilities on N states,
      0 <= D_KL(P || Q)  (both in nats and in bits). *)
Theorem real_gibbs_kl_nonneg : forall {N : nat} (P Q_dist : ProcessDist N),
  cauchy_le (cauchy_const 0) (real_kl_ln P Q_dist).
Proof.
  intros N P Q_dist.
  assert (Hsum : cauchy_le
    (csum N (fun i => cauchy_mul (pd_prob N P i)
                        (cauchy_add cauchy_one (cauchy_sub (pd_surprisal P i) (pd_surprisal Q_dist i)))))
    (csum N (pd_prob N Q_dist))).
  { apply csum_le. intros i Hi.
    apply (prob_gibbs_term_le
             (pd_prob N P i) (pd_prob N Q_dist i)
             (pd_floor N P) (pd_floor N Q_dist)
             (pd_stage N P) (pd_stage N Q_dist)
             (pd_floor_pos N P) (pd_floor_le1 N P)
             (pd_floor_pos N Q_dist) (pd_floor_le1 N Q_dist)
             (fun n Hn => pd_bounds N P i n Hi Hn)
             (fun n Hn => pd_bounds N Q_dist i n Hi Hn)). }
  assert (Hlhs :
    csum N (fun i => cauchy_mul (pd_prob N P i)
                       (cauchy_add cauchy_one (cauchy_sub (pd_surprisal P i) (pd_surprisal Q_dist i))))
    ~~ cauchy_sub cauchy_one (real_kl_ln P Q_dist)).
  { eapply cauchy_equiv_trans.
    - apply csum_ext. intros i _. apply cauchy_distrib_l.
    - eapply cauchy_equiv_trans; [ apply csum_add | ].
      apply cauchy_add_compat.
      + eapply cauchy_equiv_trans; [ apply csum_ext; intros i _; apply cauchy_mul_one_r | exact (pd_norm N P) ].
      + unfold real_kl_ln.
        eapply cauchy_equiv_trans; [ | apply csum_neg ].
        apply csum_ext. intros i _.
        apply cs_eq_equiv. intro n.
        cbn [cs_seq cauchy_add cauchy_sub cauchy_neg cauchy_mul cauchy_const cauchy_one]. ring. }
  pose proof (cauchy_le_compat_0ax _ _ _ _ Hlhs (pd_norm N Q_dist) Hsum) as H1m.
  intros eps Heps.
  destruct (H1m eps Heps) as [N1 HN1].
  exists N1. intros n Hn. specialize (HN1 n Hn).
  cbn [cs_seq cauchy_sub cauchy_add cauchy_neg cauchy_one cauchy_const] in HN1 |- *.
  lra.
Qed.

Theorem real_gibbs_bits_nonneg : forall {N : nat} (P Q_dist : ProcessDist N),
  cauchy_le (cauchy_const 0) (real_kl_bits P Q_dist).
Proof.
  intros N P Q_dist. unfold real_kl_bits, log2_of.
  assert (Hnn : exists N0 : nat, forall n : nat, (N0 <= n)%nat -> 0 <= cs_seq ln2_inv n).
  { exists 0%nat. intros n _. cbn [cs_seq ln2_inv cauchy_inv_pos].
    pose proof (ln2_inv_lb (n + 0)%nat ltac:(lia)) as Hlb.
    apply Qlt_le_weak, Qinv_lt_0_compat. lra. }
  pose proof (cauchy_le_mul_nonneg_l ln2_inv _ _ Hnn (real_gibbs_kl_nonneg P Q_dist)) as Hmul.
  assert (Hl : cauchy_mul ln2_inv (cauchy_const 0) ~~ cauchy_const 0) by apply cauchy_mul_zero_r.
  assert (Hr : cauchy_mul ln2_inv (real_kl_ln P Q_dist) ~~ cauchy_mul (real_kl_ln P Q_dist) ln2_inv)
    by apply cauchy_mul_comm.
  exact (cauchy_le_compat_0ax _ _ _ _ Hl Hr Hmul).
Qed.

(** Real-process doubly-stochastic matrix T on N states (CauchySeq entries). *)
Record ProcessDoublyStochastic (N : nat) := mkProcessDS {
  pds_mat : nat -> nat -> CauchySeq;
  pds_stage : nat;
  pds_nonneg : forall i j n, (i < N)%nat -> (j < N)%nat -> (pds_stage <= n)%nat ->
               0 <= cs_seq (pds_mat i j) n;
  pds_rows : forall i, (i < N)%nat -> csum N (fun j => pds_mat i j) ~~ cauchy_one;
  pds_cols : forall j, (j < N)%nat -> csum N (fun i => pds_mat i j) ~~ cauchy_one
}.

(** ★★ REAL-PROCESS SHANNON SECOND LAW (0 axioms):
    If Q_mixed is the result of applying a real-process doubly-stochastic matrix T
    to a real-process distribution P ((Q_mixed)_j ~~ sum_i P_i * T_{ij}),
    then H_R(P) <= H_R(Q_mixed) both in nats and in bits! *)
Theorem real_shannon_mixing_nondecreasing :
  forall {N : nat} (P Q_mixed : ProcessDist N) (T : ProcessDoublyStochastic N),
    (forall j, (j < N)%nat ->
       pd_prob N Q_mixed j ~~ csum N (fun i => cauchy_mul (pd_prob N P i) (pds_mat N T i j))) ->
    cauchy_le (real_shannon_ln P) (real_shannon_ln Q_mixed) /\
    cauchy_le (real_shannon_bits P) (real_shannon_bits Q_mixed).
Proof.
  intros N P Q_mixed T Hmix.
  assert (Hln : cauchy_le (real_shannon_ln P) (real_shannon_ln Q_mixed)).
  { (* For each (i, j), T_{ij} >= 0 times P_i*(1 + s(P_i) - s(Q_j)) <= T_{ij}*Q_j *)
    assert (Hcell : forall i j, (i < N)%nat -> (j < N)%nat ->
      cauchy_le
        (cauchy_mul (pds_mat N T i j)
          (cauchy_mul (pd_prob N P i)
            (cauchy_add cauchy_one (cauchy_sub (pd_surprisal P i) (pd_surprisal Q_mixed j)))))
        (cauchy_mul (pds_mat N T i j) (pd_prob N Q_mixed j))).
    { intros i j Hi Hj.
      assert (HnnT : exists N0 : nat, forall n : nat, (N0 <= n)%nat -> 0 <= cs_seq (pds_mat N T i j) n).
      { exists (pds_stage N T). intros n Hn. apply (pds_nonneg N T i j n Hi Hj Hn). }
      apply (cauchy_le_mul_nonneg_l (pds_mat N T i j) _ _ HnnT).
      apply (prob_gibbs_term_le
               (pd_prob N P i) (pd_prob N Q_mixed j)
               (pd_floor N P) (pd_floor N Q_mixed)
               (pd_stage N P) (pd_stage N Q_mixed)
               (pd_floor_pos N P) (pd_floor_le1 N P)
               (pd_floor_pos N Q_mixed) (pd_floor_le1 N Q_mixed)
               (fun n Hn => pd_bounds N P i n Hi Hn)
               (fun n Hn => pd_bounds N Q_mixed j n Hj Hn)). }
    assert (Hdouble :
      cauchy_le
        (csum N (fun i => csum N (fun j =>
          cauchy_mul (pds_mat N T i j)
            (cauchy_mul (pd_prob N P i)
              (cauchy_add cauchy_one (cauchy_sub (pd_surprisal P i) (pd_surprisal Q_mixed j)))))))
        (csum N (fun i => csum N (fun j => cauchy_mul (pds_mat N T i j) (pd_prob N Q_mixed j))))).
    { apply csum_le. intros i Hi. apply csum_le. intros j Hj. apply (Hcell i j Hi Hj). }
    (* RHS simplifies to 1 using column sums of T and normalization of Q_mixed! *)
    assert (Hrhs :
      csum N (fun i => csum N (fun j => cauchy_mul (pds_mat N T i j) (pd_prob N Q_mixed j)))
      ~~ cauchy_one).
    { eapply cauchy_equiv_trans; [ apply csum_swap | ].
      eapply cauchy_equiv_trans.
      - apply csum_ext. intros j Hj.
        eapply cauchy_equiv_trans; [ apply csum_scale_r | ].
        eapply cauchy_equiv_trans.
        + apply cauchy_mul_compat; [ exact (pds_cols N T j Hj) | apply cauchy_equiv_refl ].
        + apply cauchy_mul_one_l.
      - exact (pd_norm N Q_mixed). }
    (* LHS simplifies to 1 + H_ln(P) - H_ln(Q_mixed)! *)
    assert (Hlhs :
      csum N (fun i => csum N (fun j =>
        cauchy_mul (pds_mat N T i j)
          (cauchy_mul (pd_prob N P i)
            (cauchy_add cauchy_one (cauchy_sub (pd_surprisal P i) (pd_surprisal Q_mixed j))))))
      ~~ cauchy_add (cauchy_add cauchy_one (real_shannon_ln P))
                    (cauchy_neg (real_shannon_ln Q_mixed))).
    { assert (Hsplit_inner :
        forall i j,
          cauchy_mul (pds_mat N T i j)
            (cauchy_mul (pd_prob N P i)
              (cauchy_add cauchy_one (cauchy_sub (pd_surprisal P i) (pd_surprisal Q_mixed j))))
          ~~
          cauchy_add
            (cauchy_mul (cauchy_add (pd_prob N P i)
                          (cauchy_mul (pd_prob N P i) (pd_surprisal P i)))
                        (pds_mat N T i j))
            (cauchy_neg (cauchy_mul (cauchy_mul (pd_prob N P i) (pds_mat N T i j))
                                    (pd_surprisal Q_mixed j)))).
      { intros i j. apply cs_eq_equiv. intro n.
        cbn [cs_seq cauchy_add cauchy_sub cauchy_neg cauchy_mul cauchy_const cauchy_one]. ring. }
      eapply cauchy_equiv_trans.
      - apply csum_ext. intros i _. apply csum_ext. intros j _. apply Hsplit_inner.
      - eapply cauchy_equiv_trans.
        + apply csum_ext. intros i _. apply csum_add.
        + eapply cauchy_equiv_trans; [ apply csum_add | ].
          apply cauchy_add_compat.
          * (* First double sum: sum_i (P_i + P_i s(P_i)) * (sum_j T_{ij}) ~~ 1 + H_ln(P) *)
            eapply cauchy_equiv_trans.
            -- apply csum_ext. intros i Hi.
               eapply cauchy_equiv_trans; [ apply csum_scale_l | ].
               eapply cauchy_equiv_trans.
               ++ apply cauchy_mul_compat; [ apply cauchy_equiv_refl | exact (pds_rows N T i Hi) ].
               ++ apply cauchy_mul_one_r.
            -- eapply cauchy_equiv_trans; [ apply csum_add | ].
               apply cauchy_add_compat; [ exact (pd_norm N P) | apply cauchy_equiv_refl ].
          * (* Second double sum: - sum_j (sum_i P_i T_{ij}) s(Q_j) ~~ - H_ln(Q_mixed) *)
            eapply cauchy_equiv_trans; [ apply csum_swap | ].
            eapply cauchy_equiv_trans.
            -- apply csum_ext. intros j _. apply csum_neg.
            -- eapply cauchy_equiv_trans; [ apply csum_neg | ].
               apply cauchy_neg_compat. unfold real_shannon_ln.
               apply csum_ext. intros j Hj.
               eapply cauchy_equiv_trans; [ apply csum_scale_r | ].
               apply cauchy_mul_compat; [ apply cauchy_equiv_sym; exact (Hmix j Hj) | apply cauchy_equiv_refl ]. }
    pose proof (cauchy_le_compat_0ax _ _ _ _ Hlhs Hrhs Hdouble) as Hfin.
    intros eps Heps.
    destruct (Hfin eps Heps) as [N1 HN1].
    exists N1. intros n Hn. specialize (HN1 n Hn).
    cbn [cs_seq cauchy_add cauchy_neg cauchy_one cauchy_const] in HN1 |- *.
    lra. }
  split; [ exact Hln | ].
  unfold real_shannon_bits, log2_of.
  assert (Hnn : exists N0 : nat, forall n : nat, (N0 <= n)%nat -> 0 <= cs_seq ln2_inv n).
  { exists 0%nat. intros n _. cbn [cs_seq ln2_inv cauchy_inv_pos].
    pose proof (ln2_inv_lb (n + 0)%nat ltac:(lia)).
    apply Qlt_le_weak, Qinv_lt_0_compat. lra. }
  pose proof (cauchy_le_mul_nonneg_l ln2_inv _ _ Hnn Hln) as Hmul.
  exact (cauchy_le_compat_0ax _ _ _ _ (cauchy_mul_comm _ _) (cauchy_mul_comm _ _) Hmul).
Qed.

