(** * ContinuedFractionTerminationAndLagrange.v — full rational termination theorem,
      modulated Cauchy convergence without cutoff, and general periodic quadratic-irrational
      Lagrange-matrix synthesis for continued fractions (Part XX, Ch. 2 and Ch. 3).

    Elements: finite integer partial-quotient lists (a0, [a1; ...; ak]); infinite positive
              continued-fraction sequences a : nat -> Z; integer 2x2 transfer matrices M2Z.
    Roles:    terminating Euclidean expansion = Element (exact rational); infinite positive
              convergent stream = role-limit CauchySeq beating every granular floor 1/Q^2;
              periodic transfer matrix = hyperbolic 2x2 operator closing both matrix gates.
    Rules:    every rational q in Q expands via Euclid into a terminating positive-tail
              continued fraction and agrees with the convergent cf_value; every infinite
              positive continued fraction converges as a CauchySeq that never equals any of
              its convergents; every non-empty positive period matrix has non-square
              discriminant >= 5 and closes both matrix gates of TwoGatesOfTheMatrix.v; every
              pure periodic continued fraction is an irrational real root of a quadratic
              equation, every eventually periodic one is irrational; every positive non-square
              D generates an SL(2, Z) Pell matrix closing both gates.
    P4:       no completed real line is assumed; convergents are finite coprime integer ratios
              h_n / k_n whose denominators grow unboundedly, leaving any fixed floor behind.

    KNOWN:    Euclid's continued-fraction algorithm; Euler-Wallis matrix recurrence; Dirichlet
              approximation error 1/(k_n k_{n+1}); Lagrange (1770) and Galois (1828) on
              periodic continued fractions and quadratic irrationals.
    NEW in this library:
      (1) general bidirectional termination theorem Q <-> finite continued fractions (closing
          the single-example [1;2]=3/2 witness of ContinuedFractions.v);
      (2) general CauchySeq construction, 1/(k_n k_{n+1}) < 1/k_n^2 sandwich, and universal
          non-termination ~ (cf_real a ~~ cauchy_const (cf_value a n)) for all positive CFs;
      (3) general period-matrix theorem for ANY period length L >= 1 (generalizing the three
          2x2 examples of LagrangeTheorem.v), proving Delta >= 5, ~ square Delta, both matrix
          gates closed, quadratic fixed-point equation, and irrationality for all pure and
          eventually periodic continued fractions — with 0 axioms.
    HONEST SCOPE: proved is the direction from a periodic expansion to a quadratic
              irrational.  Lagrange's theorem proper — every quadratic irrational has an
              eventually periodic expansion — is not proved here.

    STATUS: 47 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import ZArith Lia QArith Qabs Lqa Znumtheory List Arith Bool.
From ToS Require Import CauchyReal.
From ToS Require Import RealField.
From ToS Require Import stdlib.ContinuedFractions.
From ToS Require Import stdlib.GeneralSqrt.
From ToS Require Import stdlib.CrystallographicOrders.
From ToS Require Import stdlib.TwoGatesOfTheMatrix.
From ToS Require Import numbertheory.PellEveryNonSquare.
Import ListNotations.

Open Scope Z_scope.

(* ========================================================================= *)
(** ** Part I: 2x2 Euler-Wallis Matrix Product & Finite CF <-> Q (Element)   *)
(* ========================================================================= *)

Definition cf_mat (b : Z) : M2Z := mkM b 1 1 0.

Fixpoint cf_list_mat (l : list Z) : M2Z :=
  match l with
  | [] => M_id
  | b :: rest => M_mul (cf_mat b) (cf_list_mat rest)
  end.

Lemma cf_list_mat_app : forall l1 l2 : list Z,
  cf_list_mat (l1 ++ l2) = M_mul (cf_list_mat l1) (cf_list_mat l2).
Proof.
  induction l1 as [| b l1 IH]; intro l2; simpl.
  - symmetry. apply M_mul_id_l.
  - rewrite IH. apply M_mul_assoc.
Qed.

Lemma cf_mat_det : forall b : Z, M_det (cf_mat b) = -1.
Proof.
  intro b. unfold cf_mat, M_det. cbn [m11 m12 m21 m22]. ring.
Qed.

Lemma cf_list_mat_det : forall l : list Z,
  M_det (cf_list_mat l) = negpow (length l).
Proof.
  induction l as [| b rest IH]; simpl.
  - unfold M_id, M_det. cbn [m11 m12 m21 m22]. reflexivity.
  - rewrite M_det_mul, cf_mat_det, IH. ring.
Qed.

(** Prefix list [a 0; a 1; ...; a n] multiplies out to [[h_n, h_{n-1}], [k_n, k_{n-1}]]. *)
Lemma cf_list_mat_convergents : forall (a : nat -> Z) (n : nat),
  cf_list_mat (map a (seq 0 (S n))) = mkM (cfh a n) (cfh1 a n) (cfk a n) (cfk1 a n).
Proof.
  intros a n. induction n as [| n IH].
  - simpl. unfold M_mul, cf_mat, M_id, cfh, cfh1, cfk, cfk1. simpl.
    f_equal; ring.
  - replace (S (S n)) with (S n + 1)%nat by lia.
    rewrite seq_app, map_app, cf_list_mat_app, IH.
    simpl.
    rewrite cfh_S, cfh1_S, cfk_S, cfk1_S.
    unfold M_mul, cf_mat, M_id. cbn [m11 m12 m21 m22].
    f_equal; ring.
Qed.

(** Bezout coprimality of every convergent numerator and denominator from cf_det = +-1. *)
Theorem cf_convergents_rel_prime_0ax : forall (a : nat -> Z) (n : nat),
  rel_prime (cfh a n) (cfk a n).
Proof.
  intros a n.
  apply bezout_rel_prime.
  pose proof (cf_det a n) as Hdet.
  destruct (negpow_pm1 (S n)) as [Hp | Hn].
  - apply Bezout_intro with (u := cfk1 a n) (v := - cfh1 a n). lia.
  - apply Bezout_intro with (u := - cfk1 a n) (v := cfh1 a n). lia.
Qed.

Definition pos_cf_tail (tail : list Z) : Prop :=
  Forall (fun b : Z => 1 <= b) tail.

Open Scope Q_scope.

Fixpoint eval_finite_cf (a0 : Z) (tail : list Z) : Q :=
  match tail with
  | [] => inject_Z a0
  | b :: rest => inject_Z a0 + 1 / eval_finite_cf b rest
  end.

Lemma eval_finite_cf_ge_1 : forall (tail : list Z) (b : Z),
  (1 <= b)%Z -> pos_cf_tail tail -> 1 <= eval_finite_cf b tail.
Proof.
  induction tail as [| c rest IH]; intros b Hb Htail; cbn [eval_finite_cf].
  - change 1 with (inject_Z 1). rewrite <- Zle_Qle. exact Hb.
  - inversion Htail as [| c' rest' Hc Hrest]; subst.
    pose proof (IH c Hc Hrest) as Hge1.
    assert (Hpos_inv : 0 < 1 / eval_finite_cf c rest).
    { unfold Qdiv. apply Qmult_lt_0_compat; [ lra | apply Qinv_lt_0_compat; lra ]. }
    assert (Hb_q : 1 <= inject_Z b).
    { change 1 with (inject_Z 1). rewrite <- Zle_Qle. exact Hb. }
    lra.
Qed.

Lemma cf_list_mat_pos_col1 : forall (tail : list Z) (b : Z),
  (1 <= b)%Z -> pos_cf_tail tail ->
  (1 <= m11 (cf_list_mat (b :: tail)) /\ 1 <= m21 (cf_list_mat (b :: tail)))%Z.
Proof.
  induction tail as [| c rest IH]; intros b Hb Htail.
  - simpl. unfold M_mul, cf_mat, M_id. cbn [m11 m12 m21 m22]. split; lia.
  - inversion Htail as [| c' rest' Hc Hrest]; subst.
    destruct (IH c Hc Hrest) as [H11 H21].
    change (cf_list_mat (b :: c :: rest)) with (M_mul (cf_mat b) (cf_list_mat (c :: rest))).
    unfold M_mul, cf_mat. cbn [m11 m12 m21 m22]. split; nia.
Qed.

Lemma eval_finite_cf_matrix_ratio : forall (tail : list Z) (a0 : Z),
  pos_cf_tail tail ->
  (1 <= m21 (cf_list_mat (a0 :: tail)))%Z /\
  eval_finite_cf a0 tail ==
    inject_Z (m11 (cf_list_mat (a0 :: tail))) / inject_Z (m21 (cf_list_mat (a0 :: tail))).
Proof.
  induction tail as [| b rest IH]; intros a0 Htail.
  - cbn [cf_list_mat eval_finite_cf]. rewrite M_mul_id_r.
    unfold cf_mat. cbn [m11 m21].
    split; [ lia | change (inject_Z 1) with 1; field ].
  - inversion Htail as [| b' rest' Hb Hrest]; subst.
    destruct (IH b Hrest) as [Hm21 Heval].
    destruct (cf_list_mat_pos_col1 rest b Hb Hrest) as [Hm11 _].
    change (cf_list_mat (a0 :: b :: rest)) with (M_mul (cf_mat a0) (cf_list_mat (b :: rest))).
    set (M := cf_list_mat (b :: rest)) in *.
    unfold M_mul, cf_mat. cbn [m11 m12 m21 m22].
    clearbody M.
    split; [ lia | ].
    cbn [eval_finite_cf].
    rewrite Heval.
    assert (Hpos11 : 0 < inject_Z (m11 M)) by (change 0 with (inject_Z 0); rewrite <- Zlt_Qlt; lia).
    assert (Hpos21 : 0 < inject_Z (m21 M)) by (change 0 with (inject_Z 0); rewrite <- Zlt_Qlt; lia).
    assert (Hpos_div : 0 < inject_Z (m11 M) / inject_Z (m21 M))
      by (unfold Qdiv; apply Qmult_lt_0_compat; [ exact Hpos11 | apply Qinv_lt_0_compat; exact Hpos21 ]).
    rewrite !inject_Z_plus, !inject_Z_mult.
    change (inject_Z 1) with 1. change (inject_Z 0) with 0.
    field. repeat split; lra.
Qed.

Definition cf_seq_of_list (a0 : Z) (tail : list Z) (n : nat) : Z :=
  match n with
  | O => a0
  | S j => nth j tail 1%Z
  end.

Lemma map_cf_seq_of_list : forall (a0 : Z) (tail : list Z),
  map (cf_seq_of_list a0 tail) (seq 0 (S (length tail))) = a0 :: tail.
Proof.
  intros a0 tail.
  apply nth_ext with (d := 0%Z) (d' := 0%Z).
  - rewrite length_map, length_seq. reflexivity.
  - rewrite length_map, length_seq. intros i Hi.
    rewrite (nth_indep (map (cf_seq_of_list a0 tail) (seq 0 (S (length tail)))) 0%Z (cf_seq_of_list a0 tail 0%nat))
      by (rewrite length_map, length_seq; exact Hi).
    rewrite map_nth, seq_nth by exact Hi. simpl Nat.add.
    destruct i as [| j]; simpl; [ reflexivity | ].
    apply nth_indep. lia.
Qed.

(** Every finite continued fraction (a0, tail) equals the (length tail)-th convergent cf_value! *)
Theorem eval_finite_cf_eq_convergent_0ax : forall (a0 : Z) (tail : list Z),
  pos_cf_tail tail ->
  eval_finite_cf a0 tail == cf_value (cf_seq_of_list a0 tail) (length tail).
Proof.
  intros a0 tail Htail.
  destruct (eval_finite_cf_matrix_ratio tail a0 Htail) as [_ Hmat].
  rewrite Hmat.
  rewrite <- (map_cf_seq_of_list a0 tail).
  rewrite cf_list_mat_convergents.
  cbn [m11 m21]. reflexivity.
Qed.

(** Euclidean continued-fraction expansion of p / q (0 < q) with bounded fuel. *)
Fixpoint euclid_cf_fuel (fuel : nat) (p q : Z) : Z * list Z :=
  let a0 := (p / q)%Z in
  let r := (p mod q)%Z in
  match fuel with
  | O => (a0, [])
  | S f =>
      if Z.eq_dec r 0%Z then (a0, [])
      else
        let '(b1, rest) := euclid_cf_fuel f q r in
        (a0, b1 :: rest)
  end.

Lemma euclid_cf_fuel_correct : forall (fuel : nat) (p q : Z),
  (0 < q)%Z ->
  (Z.to_nat q <= fuel)%nat ->
  let '(a0, tail) := euclid_cf_fuel fuel p q in
  pos_cf_tail tail /\
  inject_Z p / inject_Z q == eval_finite_cf a0 tail /\
  ((q <= p)%Z -> (1 <= a0)%Z).
Proof.
  induction fuel as [| f IH]; intros p q Hq Hfuel; [ lia | ].
  cbn [euclid_cf_fuel].
  set (a0 := (p / q)%Z).
  set (r := (p mod q)%Z).
  pose proof (Z.div_mod p q ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound p q Hq) as Hr_bd.
  fold a0 r in Hdm, Hr_bd.
  assert (Ha0_ge1 : (q <= p)%Z -> (1 <= a0)%Z).
  { intro Hqp.
    destruct (Z_le_gt_dec 1 a0) as [Hle | Hgt]; [ exact Hle | exfalso; nia ]. }
  destruct (Z.eq_dec r 0%Z) as [Hr0 | Hrne].
  - repeat split.
    + constructor.
    + cbn [eval_finite_cf].
      assert (Hp : p = (q * a0)%Z) by lia.
      rewrite Hp, inject_Z_mult.
      assert (Hq_pos : 0 < inject_Z q) by (unfold Qlt; simpl; lia).
      field. lra.
    + exact Ha0_ge1.
  - assert (Hr_pos : (0 < r)%Z) by lia.
    assert (Hr_fuel : (Z.to_nat r <= f)%nat) by lia.
    pose proof (IH q r Hr_pos Hr_fuel) as Hrec.
    destruct (euclid_cf_fuel f q r) as [b1 rest].
    destruct Hrec as [Hrest [Heval Hb1_ge]].
    assert (Hb1 : (1 <= b1)%Z) by (apply Hb1_ge; lia).
    repeat split.
    + constructor; [ exact Hb1 | exact Hrest ].
    + cbn [eval_finite_cf].
      rewrite <- Heval.
      assert (Hq_pos : 0 < inject_Z q) by (unfold Qlt; simpl; lia).
      assert (Hr_pos_q : 0 < inject_Z r) by (unfold Qlt; simpl; lia).
      assert (Hqr_pos : 0 < inject_Z q / inject_Z r)
        by (unfold Qdiv; apply Qmult_lt_0_compat; [ exact Hq_pos | apply Qinv_lt_0_compat; exact Hr_pos_q ]).
      rewrite Hdm, inject_Z_plus, inject_Z_mult.
      field. repeat split; lra.
    + exact Ha0_ge1.
Qed.

(** ★ General Rational <-> Terminating Continued Fraction Theorem (0 axioms):
      every rational x in Q expands into a terminating positive-tail continued fraction
      agreeing with cf_value, and every finite continued fraction evaluates to Q! *)
Theorem rational_iff_terminating_cf_0ax :
  (forall x : Q,
    exists (a0 : Z) (tail : list Z),
      pos_cf_tail tail /\
      x == eval_finite_cf a0 tail /\
      x == cf_value (cf_seq_of_list a0 tail) (length tail)) /\
  (forall (a0 : Z) (tail : list Z),
    pos_cf_tail tail ->
    exists q : Q,
      q == eval_finite_cf a0 tail /\
      q == cf_value (cf_seq_of_list a0 tail) (length tail)).
Proof.
  split.
  - intro x. destruct x as [p qpos].
    assert (Hq : (0 < Z.pos qpos)%Z) by lia.
    pose proof (euclid_cf_fuel_correct (Z.to_nat (Z.pos qpos)) p (Z.pos qpos) Hq (Nat.le_refl _)) as Hc.
    destruct (euclid_cf_fuel (Z.to_nat (Z.pos qpos)) p (Z.pos qpos)) as [a0 tail].
    destruct Hc as [Htail [Heval _]].
    exists a0, tail.
    assert (Hfrac : (p # qpos) == inject_Z p / inject_Z (Z.pos qpos)).
    { unfold Qeq, Qdiv, Qmult, Qinv, inject_Z. simpl. ring. }
    split; [ exact Htail | split ].
    + rewrite Hfrac. exact Heval.
    + rewrite Hfrac, Heval. apply eval_finite_cf_eq_convergent_0ax. exact Htail.
  - intros a0 tail Htail.
    exists (eval_finite_cf a0 tail).
    split; [ reflexivity | apply eval_finite_cf_eq_convergent_0ax; exact Htail ].
Qed.

(* ========================================================================= *)
(** ** Part II: Infinite Positive CFs — CauchySeq Limit & No-Cutoff Sandwich *)
(* ========================================================================= *)

Definition pos_partial_quotients (a : nat -> Z) : Prop :=
  forall n : nat, (1 <= a (S n))%Z.

Lemma cfk_pos_from_tail : forall (a : nat -> Z),
  pos_partial_quotients a ->
  forall n : nat, (1 <= cfk a n /\ 0 <= cfk1 a n)%Z.
Proof.
  intros a Ha. induction n as [| n [Hk Hk1]].
  - unfold cfk, cfk1. simpl. split; lia.
  - pose proof (Ha n) as HaS.
    rewrite cfk_S, cfk1_S. split; nia.
Qed.

Lemma cfk_strict_step_from_1 : forall (a : nat -> Z),
  pos_partial_quotients a ->
  forall n : nat, (1 <= n)%nat -> (cfk a n < cfk a (S n))%Z.
Proof.
  intros a Ha [| m] Hn; [ lia | ].
  destruct (cfk_pos_from_tail a Ha (S m)) as [Hk1 _].
  destruct (cfk_pos_from_tail a Ha m) as [Hk0 _].
  pose proof (Ha (S m)) as HaS.
  rewrite (cfk_S a (S m)), (cfk1_S a m). nia.
Qed.

Lemma cfk_ge_index : forall (a : nat -> Z),
  pos_partial_quotients a ->
  forall n : nat, (Z.of_nat n <= cfk a n)%Z.
Proof.
  intros a Ha [| n].
  - destruct (cfk_pos_from_tail a Ha 0%nat) as [H _]. lia.
  - induction n as [| m IH].
    + destruct (cfk_pos_from_tail a Ha 1%nat) as [H _]. lia.
    + pose proof (cfk_strict_step_from_1 a Ha (S m) ltac:(lia)). lia.
Qed.

Lemma cf_adjacent_diff : forall (a : nat -> Z) (n : nat),
  pos_partial_quotients a ->
  cf_value a (S n) - cf_value a n ==
    inject_Z (negpow (S (S n))) / (inject_Z (cfk a n) * inject_Z (cfk a (S n))).
Proof.
  intros a n Ha.
  pose proof (cf_det a (S n)) as Hdet.
  rewrite cfh1_S, cfk1_S in Hdet.
  destruct (cfk_pos_from_tail a Ha n) as [Hkn _].
  destruct (cfk_pos_from_tail a Ha (S n)) as [Hkn1 _].
  assert (Hqn : 0 < inject_Z (cfk a n)) by (unfold Qlt; simpl; lia).
  assert (Hqn1 : 0 < inject_Z (cfk a (S n))) by (unfold Qlt; simpl; lia).
  unfold cf_value.
  rewrite <- Hdet.
  unfold Z.sub. rewrite inject_Z_plus, inject_Z_opp, !inject_Z_mult.
  field. split; lra.
Qed.

Lemma cf_two_step_diff : forall (a : nat -> Z) (n : nat),
  pos_partial_quotients a ->
  cf_value a (S (S n)) - cf_value a n ==
    inject_Z (a (S (S n)) * negpow (S (S n))) /
    (inject_Z (cfk a n) * inject_Z (cfk a (S (S n)))).
Proof.
  intros a n Ha.
  pose proof (cf_det a (S n)) as Hdet.
  rewrite cfh1_S, cfk1_S in Hdet.
  assert (Hnum : (cfh a (S (S n)) * cfk a n - cfh a n * cfk a (S (S n)) =
                  a (S (S n)) * negpow (S (S n)))%Z).
  { rewrite cfh_S, cfk_S, cfh1_S, cfk1_S, <- Hdet. ring. }
  destruct (cfk_pos_from_tail a Ha n) as [Hkn _].
  destruct (cfk_pos_from_tail a Ha (S (S n))) as [Hkn2 _].
  assert (Hqn : 0 < inject_Z (cfk a n)) by (unfold Qlt; simpl; lia).
  assert (Hqn2 : 0 < inject_Z (cfk a (S (S n)))) by (unfold Qlt; simpl; lia).
  unfold cf_value.
  rewrite <- Hnum.
  unfold Z.sub. rewrite inject_Z_plus, inject_Z_opp, !inject_Z_mult.
  field. split; lra.
Qed.

Definition ivl_lo (a : nat -> Z) (n : nat) : Q :=
  if Z.eq_dec (negpow (S (S n))) 1%Z then cf_value a n else cf_value a (S n).

Definition ivl_hi (a : nat -> Z) (n : nat) : Q :=
  if Z.eq_dec (negpow (S (S n))) 1%Z then cf_value a (S n) else cf_value a n.

Lemma ivl_width : forall (a : nat -> Z) (n : nat),
  pos_partial_quotients a ->
  0 < ivl_hi a n - ivl_lo a n /\
  ivl_hi a n - ivl_lo a n == 1 / (inject_Z (cfk a n) * inject_Z (cfk a (S n))).
Proof.
  intros a n Ha.
  pose proof (cf_adjacent_diff a n Ha) as Hdiff.
  destruct (cfk_pos_from_tail a Ha n) as [Hkn _].
  destruct (cfk_pos_from_tail a Ha (S n)) as [Hkn1 _].
  assert (Hqn : 0 < inject_Z (cfk a n)) by (unfold Qlt; simpl; lia).
  assert (Hqn1 : 0 < inject_Z (cfk a (S n))) by (unfold Qlt; simpl; lia).
  assert (Hprod_pos : 0 < inject_Z (cfk a n) * inject_Z (cfk a (S n)))
    by (apply Qmult_lt_0_compat; assumption).
  assert (Hinv_pos : 0 < 1 / (inject_Z (cfk a n) * inject_Z (cfk a (S n)))).
  { unfold Qdiv. apply Qmult_lt_0_compat; [ lra | apply Qinv_lt_0_compat; exact Hprod_pos ]. }
  unfold ivl_lo, ivl_hi.
  destruct (negpow_pm1 (S (S n))) as [Hp | Hn].
  - rewrite Hp in Hdiff |- *.
    destruct (Z.eq_dec 1 1); [ | congruence ].
    change (inject_Z 1) with 1 in Hdiff.
    split; lra.
  - rewrite Hn in Hdiff |- *.
    destruct (Z.eq_dec (-1) 1); [ congruence | ].
    assert (Heq : inject_Z (-1) / (inject_Z (cfk a n) * inject_Z (cfk a (S n))) ==
                  - (1 / (inject_Z (cfk a n) * inject_Z (cfk a (S n))))).
    { change (inject_Z (-1)) with (-(1)). field. split; lra. }
    rewrite Heq in Hdiff.
    split; lra.
Qed.

Lemma ivl_step_nested : forall (a : nat -> Z) (n : nat),
  pos_partial_quotients a ->
  ivl_lo a n <= ivl_lo a (S n) /\
  ivl_hi a (S n) <= ivl_hi a n.
Proof.
  intros a n Ha.
  pose proof (cf_two_step_diff a n Ha) as H2.
  pose proof (cf_adjacent_diff a (S n) Ha) as H1S.
  pose proof (Ha (S n)) as Ha2.
  destruct (cfk_pos_from_tail a Ha n) as [Hkn _].
  destruct (cfk_pos_from_tail a Ha (S n)) as [Hkn1 _].
  destruct (cfk_pos_from_tail a Ha (S (S n))) as [Hkn2 _].
  assert (Hqn : 0 < inject_Z (cfk a n)) by (unfold Qlt; simpl; lia).
  assert (Hqn1 : 0 < inject_Z (cfk a (S n))) by (unfold Qlt; simpl; lia).
  assert (Hqn2 : 0 < inject_Z (cfk a (S (S n)))) by (unfold Qlt; simpl; lia).
  assert (Hpos_a2 : 1 <= inject_Z (a (S (S n)))) by (change 1 with (inject_Z 1); rewrite <- Zle_Qle; exact Ha2).
  assert (Hp02 : 0 < inject_Z (cfk a n) * inject_Z (cfk a (S (S n))))
    by (apply Qmult_lt_0_compat; assumption).
  assert (Hp12 : 0 < inject_Z (cfk a (S n)) * inject_Z (cfk a (S (S n))))
    by (apply Qmult_lt_0_compat; assumption).
  unfold ivl_lo, ivl_hi.
  destruct (negpow_pm1 (S (S n))) as [Hp | Hn].
  - assert (HnS : negpow (S (S (S n))) = (-1)%Z) by (rewrite negpow_S, Hp; reflexivity).
    rewrite Hp in H2 |- *. rewrite HnS in H1S |- *.
    destruct (Z.eq_dec 1 1) as [E1 | E1]; [ | congruence ].
    destruct (Z.eq_dec (-1) 1) as [E2 | E2]; [ congruence | ].
    assert (Hpos2 : 0 < cf_value a (S (S n)) - cf_value a n).
    { rewrite H2. unfold Qdiv. apply Qmult_lt_0_compat.
      - rewrite Z.mul_1_r. lra.
      - apply Qinv_lt_0_compat. exact Hp02. }
    assert (Hneg1S : cf_value a (S (S n)) - cf_value a (S n) < 0).
    { assert (He : inject_Z (-1) / (inject_Z (cfk a (S n)) * inject_Z (cfk a (S (S n)))) ==
                   - (1 / (inject_Z (cfk a (S n)) * inject_Z (cfk a (S (S n))))))
        by (change (inject_Z (-1)) with (-(1)); field; split; lra).
      assert (Hi : 0 < 1 / (inject_Z (cfk a (S n)) * inject_Z (cfk a (S (S n)))))
        by (unfold Qdiv; apply Qmult_lt_0_compat; [ lra | apply Qinv_lt_0_compat; exact Hp12 ]).
      lra. }
    split; lra.
  - assert (HnS : negpow (S (S (S n))) = 1%Z) by (rewrite negpow_S, Hn; reflexivity).
    rewrite Hn in H2 |- *. rewrite HnS in H1S |- *.
    destruct (Z.eq_dec (-1) 1) as [E1 | E1]; [ congruence | ].
    destruct (Z.eq_dec 1 1) as [E2 | E2]; [ | congruence ].
    assert (Hneg2 : cf_value a (S (S n)) - cf_value a n < 0).
    { assert (Ha_neg : inject_Z (a (S (S n)) * -1) < 0) by (unfold Qlt; simpl; lia).
      assert (Hinv : 0 < / (inject_Z (cfk a n) * inject_Z (cfk a (S (S n)))))
        by (apply Qinv_lt_0_compat; exact Hp02).
      rewrite H2. unfold Qdiv.
      pose proof (Qmult_lt_compat_r (inject_Z (a (S (S n)) * -1)) 0
                    (/ (inject_Z (cfk a n) * inject_Z (cfk a (S (S n))))) Hinv Ha_neg) as Hlt.
      lra. }
    assert (Hpos1S : 0 < cf_value a (S (S n)) - cf_value a (S n)).
    { rewrite H1S. unfold Qdiv. apply Qmult_lt_0_compat; [ unfold Qlt; simpl; lia | apply Qinv_lt_0_compat; exact Hp12 ]. }
    split; lra.
Qed.

Lemma ivl_nested_le : forall (a : nat -> Z) (n m : nat),
  pos_partial_quotients a -> (n <= m)%nat ->
  ivl_lo a n <= ivl_lo a m /\ ivl_hi a m <= ivl_hi a n.
Proof.
  intros a n m Ha Hle.
  induction Hle as [| m Hle [IH1 IH2]].
  - split; lra.
  - destruct (ivl_step_nested a m Ha) as [S1 S2].
    split; lra.
Qed.

Lemma cf_value_in_own_ivl : forall (a : nat -> Z) (n : nat),
  pos_partial_quotients a ->
  ivl_lo a n <= cf_value a n /\ cf_value a n <= ivl_hi a n.
Proof.
  intros a n Ha.
  destruct (ivl_width a n Ha) as [Hw _].
  unfold ivl_lo, ivl_hi in *.
  destruct (Z.eq_dec (negpow (S (S n))) 1%Z); split; lra.
Qed.

Lemma cf_value_in_earlier_ivl : forall (a : nat -> Z) (n m : nat),
  pos_partial_quotients a -> (n <= m)%nat ->
  ivl_lo a n <= cf_value a m /\ cf_value a m <= ivl_hi a n.
Proof.
  intros a n m Ha Hnm.
  destruct (ivl_nested_le a n m Ha Hnm) as [H1 H2].
  destruct (cf_value_in_own_ivl a m Ha) as [H3 H4].
  split; lra.
Qed.

(** ★ Rational error sandwich on every positive continued fraction:
      for all m >= n, |r_m - r_n| <= 1/(k_n k_{n+1}), and for n >= 1 this is < 1/k_n^2! *)
Theorem cf_error_sandwich_0ax : forall (a : nat -> Z) (n m : nat),
  pos_partial_quotients a -> (n <= m)%nat ->
  Qabs (cf_value a m - cf_value a n) <=
    1 / (inject_Z (cfk a n) * inject_Z (cfk a (S n))).
Proof.
  intros a n m Ha Hnm.
  destruct (cf_value_in_earlier_ivl a n m Ha Hnm) as [Hm1 Hm2].
  destruct (cf_value_in_own_ivl a n Ha) as [Hn1 Hn2].
  destruct (ivl_width a n Ha) as [_ Hw].
  apply Qabs_Qle_condition. split; lra.
Qed.

Theorem cf_beats_square_denominator_0ax : forall (a : nat -> Z) (n : nat),
  pos_partial_quotients a -> (1 <= n)%nat ->
  1 / (inject_Z (cfk a n) * inject_Z (cfk a (S n))) <
  1 / (inject_Z (cfk a n) * inject_Z (cfk a n)).
Proof.
  intros a n Ha Hn.
  pose proof (cfk_strict_step_from_1 a Ha n Hn) as Hlt_k.
  destruct (cfk_pos_from_tail a Ha n) as [Hkn _].
  destruct (cfk_pos_from_tail a Ha (S n)) as [Hkn1 _].
  assert (Hp1 : 0 < inject_Z (cfk a n) * inject_Z (cfk a (S n)))
    by (apply Qmult_lt_0_compat; unfold Qlt; simpl; lia).
  assert (Hp2 : 0 < inject_Z (cfk a n) * inject_Z (cfk a n))
    by (apply Qmult_lt_0_compat; unfold Qlt; simpl; lia).
  rewrite <- !inject_Z_mult in *.
  apply Qlt_shift_div_r; [ exact Hp1 | ].
  assert (Heq : 1 / inject_Z (cfk a n * cfk a n) * inject_Z (cfk a n * cfk a (S n)) ==
                inject_Z (cfk a n * cfk a (S n)) / inject_Z (cfk a n * cfk a n))
    by (field; lra).
  rewrite Heq.
  apply Qlt_shift_div_l; [ exact Hp2 | ].
  rewrite Qmult_1_l. change 1 with (inject_Z 1); try reflexivity.
  rewrite <- Zlt_Qlt. nia.
Qed.

Lemma cf_is_cauchy : forall a : nat -> Z,
  pos_partial_quotients a -> is_cauchy (cf_value a).
Proof.
  intros a Ha eps Heps.
  destruct eps as [p q].
  unfold Qlt in Heps. simpl in Heps.
  set (N := S (Pos.to_nat q)).
  exists N. intros m n Hm Hn.
  destruct (cf_value_in_earlier_ivl a N m Ha Hm) as [Hm1 Hm2].
  destruct (cf_value_in_earlier_ivl a N n Ha Hn) as [Hn1 Hn2].
  destruct (ivl_width a N Ha) as [Hw_pos Hw_eq].
  pose proof (cfk_ge_index a Ha N) as HkN.
  pose proof (cfk_ge_index a Ha (S N)) as HkSN.
  assert (Hprod_gt : (Z.pos q < cfk a N * cfk a (S N))%Z).
  { assert (HzN : (Z.pos q < Z.of_nat N)%Z) by (unfold N; rewrite Nat2Z.inj_succ, positive_nat_Z; lia).
    assert (HzSN : (Z.pos q < Z.of_nat (S N))%Z) by (rewrite Nat2Z.inj_succ; lia).
    nia. }
  assert (Hinv_lt : 1 / (inject_Z (cfk a N) * inject_Z (cfk a (S N))) < (p # q)).
  { rewrite <- inject_Z_mult.
    assert (Hpos_prod : 0 < inject_Z (cfk a N * cfk a (S N))) by (unfold Qlt; simpl; lia).
    apply Qlt_shift_div_r; [ exact Hpos_prod | ].
    unfold Qlt, Qmult, inject_Z. simpl. nia. }
  apply Qabs_Qlt_condition. split; lra.
Qed.

Definition cf_real (a : nat -> Z) (Ha : pos_partial_quotients a) : CauchySeq :=
  mkCauchy (cf_value a) (cf_is_cauchy a Ha).

Lemma cf_tail_away_from_convergent : forall (a : nat -> Z) (n m : nat),
  pos_partial_quotients a ->
  (S (S n) <= m)%nat ->
  1 / (inject_Z (cfk a n) * inject_Z (cfk a (S (S n)))) <=
    Qabs (cf_value a m - cf_value a n).
Proof.
  intros a n m Ha Hm.
  destruct (cf_value_in_earlier_ivl a (S (S n)) m Ha Hm) as [Hm1 Hm2].
  destruct (ivl_nested_le a (S n) (S (S n)) Ha ltac:(lia)) as [Hlo12 Hhi12].
  pose proof (cf_two_step_diff a n Ha) as H2.
  pose proof (Ha (S n)) as Ha2.
  destruct (cfk_pos_from_tail a Ha n) as [Hkn _].
  destruct (cfk_pos_from_tail a Ha (S (S n))) as [Hkn2 _].
  assert (Hp02 : 0 < inject_Z (cfk a n) * inject_Z (cfk a (S (S n))))
    by (apply Qmult_lt_0_compat; unfold Qlt; simpl; lia).
  assert (Ha2_q : 1 <= inject_Z (a (S (S n))))
    by (change 1 with (inject_Z 1); rewrite <- Zle_Qle; exact Ha2).
  assert (Hinv_pos : 0 < / (inject_Z (cfk a n) * inject_Z (cfk a (S (S n)))))
    by (apply Qinv_lt_0_compat; exact Hp02).
  pose proof (Qmult_le_compat_r 1 (inject_Z (a (S (S n))))
                (/ (inject_Z (cfk a n) * inject_Z (cfk a (S (S n))))) Ha2_q ltac:(lra)) as Hscale.
  unfold ivl_lo, ivl_hi in Hlo12, Hhi12, Hm1, Hm2.
  destruct (negpow_pm1 (S (S n))) as [Hp | Hn].
  - assert (Hn1 : negpow (S (S (S n))) = (-1)%Z) by (rewrite negpow_S, Hp; reflexivity).
    assert (Hn2 : negpow (S (S (S (S n)))) = 1%Z) by (rewrite negpow_S, Hn1; reflexivity).
    rewrite Hn1 in Hlo12, Hhi12. rewrite Hn2 in Hlo12, Hhi12, Hm1, Hm2.
    destruct (Z.eq_dec (-1) 1); [ congruence | ].
    destruct (Z.eq_dec 1 1); [ | congruence ].
    rewrite Hp, Z.mul_1_r in H2. unfold Qdiv in H2 |- *.
    rewrite Qabs_pos; lra.
  - assert (Hn1 : negpow (S (S (S n))) = 1%Z) by (rewrite negpow_S, Hn; reflexivity).
    assert (Hn2 : negpow (S (S (S (S n)))) = (-1)%Z) by (rewrite negpow_S, Hn1; reflexivity).
    rewrite Hn1 in Hlo12, Hhi12. rewrite Hn2 in Hlo12, Hhi12, Hm1, Hm2.
    destruct (Z.eq_dec 1 1); [ | congruence ].
    destruct (Z.eq_dec (-1) 1); [ congruence | ].
    assert (Hopp : inject_Z (a (S (S n)) * -1) / (inject_Z (cfk a n) * inject_Z (cfk a (S (S n)))) ==
                   - (inject_Z (a (S (S n))) * / (inject_Z (cfk a n) * inject_Z (cfk a (S (S n))))))
      by (unfold Qdiv; rewrite inject_Z_mult; change (inject_Z (-1)) with (-(1)); ring).
    rewrite Hn, Hopp in H2. unfold Qdiv.
    rewrite Qabs_neg; lra.
Qed.

(** ★ Universal Non-Termination Theorem (generalizing cf_phi_never_reached to ALL positive CFs):
      no convergent h_n / k_n of any infinite positive continued fraction EVER equals its limit! *)
Theorem cf_never_equals_its_convergent_0ax : forall (a : nat -> Z) (Ha : pos_partial_quotients a) (n : nat),
  ~ cauchy_equiv (cf_real a Ha) (cauchy_const (cf_value a n)).
Proof.
  intros a Ha n Heq.
  destruct (cfk_pos_from_tail a Ha n) as [Hkn _].
  destruct (cfk_pos_from_tail a Ha (S (S n))) as [Hkn2 _].
  set (gap := 1 / (inject_Z (cfk a n) * inject_Z (cfk a (S (S n))))).
  assert (Hgap : 0 < gap).
  { unfold gap, Qdiv. apply Qmult_lt_0_compat; [ lra | ].
    apply Qinv_lt_0_compat. apply Qmult_lt_0_compat; unfold Qlt; simpl; lia. }
  destruct (Heq gap Hgap) as [N HN].
  set (M := Nat.max N (S (S n))).
  pose proof (HN M (Nat.le_max_l N (S (S n)))) as Hlt.
  cbn [cf_real cauchy_const cs_seq] in Hlt.
  pose proof (cf_tail_away_from_convergent a n M Ha (Nat.le_max_r N (S (S n)))) as Hge.
  fold gap in Hge. lra.
Qed.

(* ========================================================================= *)
(** ** Part III: Periodic CFs, Both Matrix Gates Closed, & Quadratic Roots   *)
(* ========================================================================= *)

Open Scope Z_scope.

Lemma cf_list_mat_len2_entries : forall (rest : list Z) (b c : Z),
  1 <= b -> 1 <= c -> pos_cf_tail rest ->
  let M := cf_list_mat (b :: c :: rest) in
  2 <= m11 M /\ 1 <= m12 M /\ 1 <= m21 M /\ 1 <= m22 M /\ 3 <= M_tr M.
Proof.
  induction rest as [| d rest IH]; intros b c Hb Hc Hrest; cbv zeta.
  - cbn [cf_list_mat]. rewrite M_mul_id_r.
    unfold M_tr, M_mul, cf_mat. cbn [m11 m12 m21 m22].
    assert (Hbc : (1 <= b * c)%Z) by nia.
    repeat split; lia.
  - inversion Hrest as [| d' rest' Hd Hrest']; subst.
    pose proof (IH c d Hc Hd Hrest') as [H11 [H12 [H21 [H22 _]]]].
    change (cf_list_mat (b :: c :: d :: rest)) with (M_mul (cf_mat b) (cf_list_mat (c :: d :: rest))).
    set (N := cf_list_mat (c :: d :: rest)) in *.
    unfold M_mul, cf_mat, M_tr. cbn [m11 m12 m21 m22].
    clearbody N.
    repeat split; nia.
Qed.

Lemma cf_period_mat_pos_entries : forall per : list Z,
  per <> [] -> pos_cf_tail per ->
  let M := cf_list_mat per in
  1 <= m11 M /\ 1 <= m12 M /\ 1 <= m21 M /\ 0 <= m22 M /\
  (M_det M = 1 \/ M_det M = -1) /\
  (M_det M = -1 -> 1 <= M_tr M) /\
  (M_det M = 1 -> 3 <= M_tr M).
Proof.
  intros [| b [| c rest]] Hne Hpos; [ congruence | cbv zeta | cbv zeta ].
  - inversion Hpos as [| b' nil' Hb _]; subst.
    cbn [cf_list_mat]. rewrite M_mul_id_r.
    unfold cf_mat, M_tr, M_det. cbn [m11 m12 m21 m22].
    repeat split; lia.
  - inversion Hpos as [| b' tail' Hb Htail]; subst.
    inversion Htail as [| c' rest' Hc Hrest]; subst.
    pose proof (cf_list_mat_len2_entries rest b c Hb Hc Hrest) as [H11 [H12 [H21 [H22 Htr]]]].
    pose proof (cf_list_mat_det (b :: c :: rest)) as Hdet.
    set (M := cf_list_mat (b :: c :: rest)) in *.
    clearbody M.
    destruct (negpow_pm1 (length (b :: c :: rest))) as [Hp | Hn].
    + rewrite Hp in Hdet. repeat split; lia.
    + rewrite Hn in Hdet. repeat split; lia.
Qed.

(** ★ Every non-empty positive period matrix closes BOTH gates of TwoGatesOfTheMatrix.v:
      its discriminant is >= 5 and NOT a square, it has NO rational eigenvalue, and its
      powers NEVER return to M_id! *)
Theorem periodic_cf_closes_both_matrix_gates_0ax : forall per : list Z,
  per <> [] -> pos_cf_tail per ->
  let M := cf_list_mat per in
  5 <= Delta M /\
  ~ square (Delta M) /\
  ~ rational_eigenvalue M /\
  ~ returns M.
Proof.
  intros per Hne Hpos M.
  destruct (cf_period_mat_pos_entries per Hne Hpos)
    as [H11 [H12 [H21 [H22 [Hdet [Htr_neg Htr_pos]]]]]].
  fold M in H11, H12, H21, H22, Hdet, Htr_neg, Htr_pos.
  assert (Hno_eig : ~ rational_eigenvalue M).
  { intro Heig.
    destruct (the_eigenvalue_gate_at_unit_determinant M) as [H1 H_1].
    destruct Hdet as [Hd1 | Hd_1].
    - pose proof (Htr_pos Hd1).
      pose proof (proj1 (H1 Hd1) Heig) as [Ht | Ht]; lia.
    - pose proof (Htr_neg Hd_1).
      pose proof (proj1 (H_1 Hd_1) Heig) as Ht; lia. }
  assert (Hno_sq : ~ square (Delta M)).
  { intro Hsq. apply Hno_eig. apply (proj1 (the_eigenvalue_gate M)). exact Hsq. }
  assert (Hdelta_ge5 : 5 <= Delta M).
  { unfold Delta.
    destruct Hdet as [Hd1 | Hd_1].
    - pose proof (Htr_pos Hd1). nia.
    - pose proof (Htr_neg Hd_1). nia. }
  assert (Hno_ret : ~ returns M).
  { intro Hret. apply the_return_gate in Hret.
    destruct Hret as [[Hd1 [Htr_bd | [Hid | Hr2]]] | [Hd_1 Htr0]].
    - pose proof (Htr_pos Hd1). lia.
    - pose proof (Htr_pos Hd1) as Htr3. rewrite Hid in Htr3.
      unfold M_id, M_tr in Htr3. cbn [m11 m22] in Htr3. lia.
    - pose proof (Htr_pos Hd1) as Htr3. rewrite Hr2 in Htr3.
      unfold R2, M_tr in Htr3. cbn [m11 m22] in Htr3. lia.
    - pose proof (Htr_neg Hd_1). lia. }
  repeat split; assumption.
Qed.

(** Pure periodic continued-fraction sequence repeating a non-empty positive period [per]. *)
Definition periodic_cf_seq (per : list Z) (n : nat) : Z :=
  nth (Nat.modulo n (length per)) per 1%Z.

Lemma periodic_cf_seq_ge_1 : forall (per : list Z) (n : nat),
  per <> [] -> pos_cf_tail per -> 1 <= periodic_cf_seq per n.
Proof.
  intros per n Hne Hpos.
  unfold periodic_cf_seq.
  assert (Hlen : (length per <> 0)%nat) by ( destruct per; [ congruence | simpl; lia ] ).
  pose proof (Nat.mod_upper_bound n (length per) Hlen) as Hmod.
  unfold pos_cf_tail in Hpos. rewrite Forall_forall in Hpos.
  apply Hpos, nth_In, Hmod.
Qed.

Lemma periodic_cf_pos_partial_quotients : forall per : list Z,
  per <> [] -> pos_cf_tail per -> pos_partial_quotients (periodic_cf_seq per).
Proof.
  intros per Hne Hpos n.
  apply periodic_cf_seq_ge_1; assumption.
Qed.

Lemma map_periodic_one_block : forall (per : list Z) (k : nat),
  per <> [] ->
  map (periodic_cf_seq per) (seq (k * length per) (length per)) = per.
Proof.
  intros per k Hne.
  assert (Hlen : (length per <> 0)%nat) by (destruct per; [ congruence | simpl; lia ]).
  apply nth_ext with (d := 1%Z) (d' := 1%Z).
  - rewrite length_map, length_seq. reflexivity.
  - rewrite length_map, length_seq. intros i Hi.
    rewrite (nth_indep (map (periodic_cf_seq per) (seq (k * length per) (length per))) 1%Z
              (periodic_cf_seq per 0%nat))
      by (rewrite length_map, length_seq; exact Hi).
    rewrite map_nth, seq_nth by exact Hi.
    unfold periodic_cf_seq.
    replace (k * length per + i)%nat with (i + k * length per)%nat by lia.
    rewrite Nat.Div0.mod_add, Nat.mod_small by exact Hi.
    reflexivity.
Qed.

Lemma cf_list_mat_periodic_blocks : forall (per : list Z) (k : nat),
  per <> [] ->
  cf_list_mat (map (periodic_cf_seq per) (seq 0 (k * length per))) =
  M_pow (cf_list_mat per) k.
Proof.
  intros per k Hne.
  induction k as [| k IH]; [ reflexivity | ].
  replace (S k * length per)%nat with (k * length per + length per)%nat by lia.
  rewrite seq_app, map_app, cf_list_mat_app, IH.
  simpl Nat.add.
  rewrite (map_periodic_one_block per k Hne).
  (* M_pow M (S k) = M_mul M (M_pow M k), and M commutes with M_pow M k! *)
  clear IH. induction k as [| k IHk]; simpl.
  - rewrite M_mul_id_l, M_mul_id_r. reflexivity.
  - rewrite <- M_mul_assoc, IHk. reflexivity.
Qed.

Open Scope Q_scope.
Local Open Scope cauchy_scope.

Lemma cauchy_subseq_is_cauchy : forall (x : CauchySeq) (idx : nat -> nat),
  (forall k : nat, (k <= idx k)%nat) ->
  is_cauchy (fun k => cs_seq x (idx k)).
Proof.
  intros x idx Hgrow eps Heps.
  destruct (cs_cauchy x eps Heps) as [N HN].
  exists N. intros m n Hm Hn.
  apply HN.
  - eapply Nat.le_trans; [ exact Hm | apply Hgrow ].
  - eapply Nat.le_trans; [ exact Hn | apply Hgrow ].
Qed.

Definition cauchy_subseq (x : CauchySeq) (idx : nat -> nat)
  (Hgrow : forall k : nat, (k <= idx k)%nat) : CauchySeq :=
  mkCauchy (fun k => cs_seq x (idx k)) (cauchy_subseq_is_cauchy x idx Hgrow).

Lemma cauchy_subseq_equiv : forall (x : CauchySeq) (idx : nat -> nat)
  (Hgrow : forall k : nat, (k <= idx k)%nat),
  cauchy_subseq x idx Hgrow ~~ x.
Proof.
  intros x idx Hgrow eps Heps.
  destruct (cs_cauchy x eps Heps) as [N HN].
  exists N. intros k Hk.
  cbn [cauchy_subseq cs_seq].
  apply HN; [ eapply Nat.le_trans; [ exact Hk | apply Hgrow ] | exact Hk ].
Qed.

Lemma cauchy_pointwise_zero_equiv : forall (u : CauchySeq),
  (forall k : nat, cs_seq u k == 0) -> u ~~ cauchy_const 0.
Proof.
  intros u Hz eps Heps.
  exists 0%nat. intros k _.
  cbn [cs_seq cauchy_const].
  assert (He : cs_seq u k - 0 == 0) by (rewrite (Hz k); ring).
  rewrite (Qabs_wd _ _ He).
  rewrite Qabs_pos; lra.
Qed.

Lemma cauchy_const_zero_only : forall q : Q,
  cauchy_const q ~~ cauchy_const 0 -> q == 0.
Proof.
  intros q Heq.
  destruct (Qeq_dec q 0) as [Hz | Hnz]; [ exact Hz | exfalso ].
  assert (Hpos : 0 < Qabs q).
  { destruct (Qlt_le_dec q 0) as [Hlt | Hge].
    - rewrite Qabs_neg by lra. lra.
    - assert (0 < q) by lra. rewrite Qabs_pos by lra. exact H. }
  destruct (Heq (Qabs q) Hpos) as [N HN].
  specialize (HN N (Nat.le_refl N)).
  cbn [cauchy_const cs_seq] in HN.
  assert (He : q - 0 == q) by ring.
  rewrite (Qabs_wd _ _ He) in HN.
  lra.
Qed.

Definition period_block_end (per : list Z) (k : nat) : nat :=
  (S k * length per - 1)%nat.

Lemma period_block_end_succ : forall (per : list Z) (k : nat),
  per <> [] -> S (period_block_end per k) = (S k * length per)%nat.
Proof.
  intros per k Hne.
  assert (Hlen : (1 <= length per)%nat) by (destruct per; [ congruence | simpl; lia ]).
  unfold period_block_end. nia.
Qed.

Lemma period_block_end_ge : forall (per : list Z) (k : nat),
  per <> [] -> (k <= period_block_end per k)%nat.
Proof.
  intros per k Hne.
  assert (Hlen : (1 <= length per)%nat) by (destruct per; [ congruence | simpl; lia ]).
  unfold period_block_end. nia.
Qed.

Lemma periodic_block_mobius_step : forall (per : list Z) (k : nat),
  per <> [] -> pos_cf_tail per ->
  let M := cf_list_mat per in
  let a := periodic_cf_seq per in
  let r_k := cf_value a (period_block_end per k) in
  let r_Sk := cf_value a (period_block_end per (S k)) in
  (inject_Z (m21 M) * r_k + inject_Z (m22 M)) * r_Sk -
  (inject_Z (m11 M) * r_k + inject_Z (m12 M)) == 0.
Proof.
  intros per k Hne Hpos M a r_k r_Sk.
  pose proof (periodic_cf_pos_partial_quotients per Hne Hpos) as Ha.
  pose proof (cf_list_mat_convergents (periodic_cf_seq per) (period_block_end per k)) as Hc1.
  rewrite (period_block_end_succ per k Hne), (cf_list_mat_periodic_blocks per (S k) Hne) in Hc1.
  pose proof (cf_list_mat_convergents (periodic_cf_seq per) (period_block_end per (S k))) as Hc2.
  rewrite (period_block_end_succ per (S k) Hne), (cf_list_mat_periodic_blocks per (S (S k)) Hne) in Hc2.
  fold M a in Hc1, Hc2.
  set (P := M_pow M (S k)) in *.
  change (M_pow M (S (S k))) with (M_mul M P) in Hc2.
  assert (Hh1 : cfh a (period_block_end per k) = m11 P)
    by (symmetry; exact (f_equal m11 Hc1)).
  assert (Hk1 : cfk a (period_block_end per k) = m21 P)
    by (symmetry; exact (f_equal m21 Hc1)).
  assert (Hh2 : cfh a (period_block_end per (S k)) = (m11 M * m11 P + m12 M * m21 P)%Z)
    by (symmetry; exact (f_equal m11 Hc2)).
  assert (Hk2 : cfk a (period_block_end per (S k)) = (m21 M * m11 P + m22 M * m21 P)%Z)
    by (symmetry; exact (f_equal m21 Hc2)).
  destruct (cfk_pos_from_tail a Ha (period_block_end per k)) as [Hden1 _].
  destruct (cfk_pos_from_tail a Ha (period_block_end per (S k))) as [Hden2 _].
  rewrite Hk1 in Hden1. rewrite Hk2 in Hden2.
  assert (Hq1 : 0 < inject_Z (m21 P)) by (change 0 with (inject_Z 0); rewrite <- Zlt_Qlt; lia).
  assert (Hq2 : 0 < inject_Z (m21 M * m11 P + m22 M * m21 P))
    by (change 0 with (inject_Z 0); rewrite <- Zlt_Qlt; lia).
  unfold r_k, r_Sk, cf_value.
  clearbody M P.
  rewrite Hh1, Hk1, Hh2, Hk2.
  rewrite !inject_Z_plus, !inject_Z_mult in *.
  field. split; lra.
Qed.

(** ★ Every pure periodic positive continued fraction satisfies its transfer-matrix quadratic
      equation C * x^2 + (D - A) * x - B ~~ 0 in CauchyReal (with C = m21 M >= 1)! *)
Theorem periodic_cf_satisfies_quadratic_0ax : forall (per : list Z)
  (Hne : per <> []) (Hpos : pos_cf_tail per),
  let M := cf_list_mat per in
  let x := cf_real (periodic_cf_seq per) (periodic_cf_pos_partial_quotients per Hne Hpos) in
  (1 <= m21 M)%Z /\
  cauchy_sub
    (cauchy_add
      (cauchy_mul (cauchy_const (inject_Z (m21 M))) (cauchy_mul x x))
      (cauchy_mul (cauchy_const (inject_Z (m22 M - m11 M))) x))
    (cauchy_const (inject_Z (m12 M))) ~~ cauchy_const 0.
Proof.
  intros per Hne Hpos M x.
  destruct (cf_period_mat_pos_entries per Hne Hpos) as [_ [_ [Hm21 _]]].
  fold M in Hm21.
  split; [ exact Hm21 | ].
  set (Ha := periodic_cf_pos_partial_quotients per Hne Hpos).
  assert (Hgrow0 : forall k : nat, (k <= period_block_end per k)%nat)
    by (intro k; apply period_block_end_ge, Hne).
  assert (Hgrow1 : forall k : nat, (k <= period_block_end per (S k))%nat)
    by (intro k; eapply Nat.le_trans; [ apply Nat.le_succ_diag_r | apply period_block_end_ge, Hne ]).
  set (x0 := cauchy_subseq x (period_block_end per) Hgrow0).
  set (x1 := cauchy_subseq x (fun k => period_block_end per (S k)) Hgrow1).
  pose proof (cauchy_subseq_equiv x (period_block_end per) Hgrow0) as Heq0.
  pose proof (cauchy_subseq_equiv x (fun k => period_block_end per (S k)) Hgrow1) as Heq1.
  fold x0 in Heq0. fold x1 in Heq1.
  set (lhs_sub :=
    cauchy_sub
      (cauchy_mul
        (cauchy_add (cauchy_mul (cauchy_const (inject_Z (m21 M))) x0)
                    (cauchy_const (inject_Z (m22 M))))
        x1)
      (cauchy_add (cauchy_mul (cauchy_const (inject_Z (m11 M))) x0)
                  (cauchy_const (inject_Z (m12 M))))).
  assert (Hsub_zero : lhs_sub ~~ cauchy_const 0).
  { apply cauchy_pointwise_zero_equiv. intro k.
    unfold lhs_sub, x0, x1, cauchy_subseq, x, cf_real.
    cbn [cauchy_sub cauchy_add cauchy_mul cauchy_neg cauchy_const cs_seq].
    exact (periodic_block_mobius_step per k Hne Hpos). }
  set (lhs_x :=
    cauchy_sub
      (cauchy_mul
        (cauchy_add (cauchy_mul (cauchy_const (inject_Z (m21 M))) x)
                    (cauchy_const (inject_Z (m22 M))))
        x)
      (cauchy_add (cauchy_mul (cauchy_const (inject_Z (m11 M))) x)
                  (cauchy_const (inject_Z (m12 M))))).
  assert (Hcompat : lhs_sub ~~ lhs_x).
  { unfold lhs_sub, lhs_x, cauchy_sub.
    apply cauchy_add_compat.
    - apply cauchy_mul_compat; [ | exact Heq1 ].
      apply cauchy_add_compat; [ | apply cauchy_equiv_refl ].
      apply cauchy_mul_compat; [ apply cauchy_equiv_refl | exact Heq0 ].
    - apply cauchy_neg_compat.
      apply cauchy_add_compat; [ | apply cauchy_equiv_refl ].
      apply cauchy_mul_compat; [ apply cauchy_equiv_refl | exact Heq0 ]. }
  assert (Halg :
    cauchy_sub
      (cauchy_add
        (cauchy_mul (cauchy_const (inject_Z (m21 M))) (cauchy_mul x x))
        (cauchy_mul (cauchy_const (inject_Z (m22 M - m11 M))) x))
      (cauchy_const (inject_Z (m12 M))) ~~ lhs_x).
  { intros eps Heps. exists 0%nat. intros n _.
    unfold lhs_x, cauchy_sub, cauchy_add, cauchy_mul, cauchy_neg, cauchy_const.
    cbn [cs_seq].
    assert (He :
      (inject_Z (m21 M) * (cs_seq x n * cs_seq x n) +
       inject_Z (m22 M - m11 M) * cs_seq x n + - inject_Z (m12 M)) -
      ((inject_Z (m21 M) * cs_seq x n + inject_Z (m22 M)) * cs_seq x n +
       - (inject_Z (m11 M) * cs_seq x n + inject_Z (m12 M))) == 0).
    { unfold Z.sub. rewrite inject_Z_plus, inject_Z_opp. ring. }
    rewrite (Qabs_wd _ _ He), Qabs_pos; lra. }
  apply cauchy_equiv_trans with lhs_x; [ exact Halg | ].
  apply cauchy_equiv_trans with lhs_sub; [ apply cauchy_equiv_sym; exact Hcompat | exact Hsub_zero ].
Qed.

(** ★ Irrationality of EVERY Pure Periodic Positive Continued Fraction (0 axioms):
      no rational q in Q can equal the limit x of any periodic positive CF, because any
      rational root of C q^2 + (D - A) q - B = 0 would make Delta(M) a perfect square! *)
Theorem periodic_cf_is_irrational_0ax : forall (per : list Z)
  (Hne : per <> []) (Hpos : pos_cf_tail per),
  ~ (exists q : Q,
      cf_real (periodic_cf_seq per) (periodic_cf_pos_partial_quotients per Hne Hpos) ~~
      cauchy_const q).
Proof.
  intros per Hne Hpos [q Hxq].
  set (M := cf_list_mat per).
  destruct (periodic_cf_satisfies_quadratic_0ax per Hne Hpos) as [Hm21 Hquad].
  fold M in Hm21, Hquad.
  set (x := cf_real (periodic_cf_seq per) (periodic_cf_pos_partial_quotients per Hne Hpos)) in *.
  assert (Hq_quad :
    cauchy_const (inject_Z (m21 M) * (q * q) + inject_Z (m22 M - m11 M) * q - inject_Z (m12 M)) ~~
    cauchy_const 0).
  { apply cauchy_equiv_trans with
      (cauchy_sub
        (cauchy_add
          (cauchy_mul (cauchy_const (inject_Z (m21 M))) (cauchy_mul x x))
          (cauchy_mul (cauchy_const (inject_Z (m22 M - m11 M))) x))
        (cauchy_const (inject_Z (m12 M)))); [ | exact Hquad ].
    apply cauchy_equiv_sym.
    unfold cauchy_sub.
    apply cauchy_equiv_trans with
      (cauchy_add
        (cauchy_add
          (cauchy_mul (cauchy_const (inject_Z (m21 M))) (cauchy_mul (cauchy_const q) (cauchy_const q)))
          (cauchy_mul (cauchy_const (inject_Z (m22 M - m11 M))) (cauchy_const q)))
        (cauchy_neg (cauchy_const (inject_Z (m12 M))))).
    - apply cauchy_add_compat; [ | apply cauchy_equiv_refl ].
      apply cauchy_add_compat.
      + apply cauchy_mul_compat; [ apply cauchy_equiv_refl | apply cauchy_mul_compat; exact Hxq ].
      + apply cauchy_mul_compat; [ apply cauchy_equiv_refl | exact Hxq ].
    - intros eps Heps. exists 0%nat. intros n _.
      cbn [cauchy_add cauchy_mul cauchy_neg cauchy_const cs_seq].
      assert (He : (inject_Z (m21 M) * (q * q) + inject_Z (m22 M - m11 M) * q + - inject_Z (m12 M)) -
                   (inject_Z (m21 M) * (q * q) + inject_Z (m22 M - m11 M) * q - inject_Z (m12 M)) == 0)
        by ring.
      rewrite (Qabs_wd _ _ He), Qabs_pos; lra. }
  apply cauchy_const_zero_only in Hq_quad.
  set (r := 2 * inject_Z (m21 M) * q + inject_Z (m22 M - m11 M)).
  assert (Hr_sq : r * r == inject_Z (Delta M)).
  { unfold r, Delta, M_tr, M_det.
    assert (Hlin :
      (2 * inject_Z (m21 M) * q + inject_Z (m22 M - m11 M)) *
      (2 * inject_Z (m21 M) * q + inject_Z (m22 M - m11 M)) ==
      4 * inject_Z (m21 M) *
        (inject_Z (m21 M) * (q * q) + inject_Z (m22 M - m11 M) * q - inject_Z (m12 M)) +
      (inject_Z (m22 M - m11 M) * inject_Z (m22 M - m11 M) +
       4 * inject_Z (m12 M) * inject_Z (m21 M))) by ring.
    rewrite Hlin, Hq_quad.
    unfold Z.sub. repeat (rewrite ?inject_Z_plus, ?inject_Z_opp, ?inject_Z_mult).
    change (inject_Z 4) with 4. ring. }
  destruct (rational_square_is_perfect r (Delta M) Hr_sq) as [s Hs].
  destruct (periodic_cf_closes_both_matrix_gates_0ax per Hne Hpos) as [_ [Hnsq _]].
  apply Hnsq. exists s. symmetry. exact Hs.
Qed.

(** Eventually periodic extension: adding ANY finite preperiod [a_0; ...; a_{K-1}]
    acts by an invertible integer Mobius matrix U (det U = +-1) and preserves irrationality! *)
Lemma preperiod_mobius_step : forall (a : nat -> Z) (per : list Z) (K m : nat),
  per <> [] -> pos_cf_tail per ->
  pos_partial_quotients a ->
  (forall n : nat, a (K + n)%nat = periodic_cf_seq per n) ->
  let U := cf_list_mat (map a (seq 0 K)) in
  let x_m := cf_value (periodic_cf_seq per) (period_block_end per m) in
  let y_m := cf_value a (K + period_block_end per m)%nat in
  (inject_Z (m21 U) * x_m + inject_Z (m22 U)) * y_m -
  (inject_Z (m11 U) * x_m + inject_Z (m12 U)) == 0.
Proof.
  intros a per K m Hne Hpos Ha Htail U x_m y_m.
  pose proof (periodic_cf_pos_partial_quotients per Hne Hpos) as Hper_pos.
  pose proof (cf_list_mat_convergents a (K + period_block_end per m)%nat) as Hy_mat.
  replace (S (K + period_block_end per m))%nat with (K + S (period_block_end per m))%nat in Hy_mat by lia.
  rewrite seq_app, map_app, cf_list_mat_app in Hy_mat.
  simpl Nat.add in Hy_mat.
  assert (Hmap_tail :
    map a (seq K (S (period_block_end per m))) =
    map (periodic_cf_seq per) (seq 0 (S (period_block_end per m)))).
  { apply nth_ext with (d := 0%Z) (d' := 0%Z).
    - rewrite !length_map, !length_seq. reflexivity.
    - rewrite !length_map, !length_seq. intros i Hi.
      rewrite (nth_indep (map a (seq K (S (period_block_end per m)))) 0%Z (a 0%nat))
        by (rewrite length_map, length_seq; exact Hi).
      rewrite (nth_indep (map (periodic_cf_seq per) (seq 0 (S (period_block_end per m)))) 0%Z
                (periodic_cf_seq per 0%nat))
        by (rewrite length_map, length_seq; exact Hi).
      rewrite !map_nth, !seq_nth by exact Hi. simpl Nat.add.
      exact (Htail i). }
  rewrite Hmap_tail, (cf_list_mat_convergents (periodic_cf_seq per) (period_block_end per m)) in Hy_mat.
  fold U in Hy_mat.
  set (h_x := cfh (periodic_cf_seq per) (period_block_end per m)) in *.
  set (k_x := cfk (periodic_cf_seq per) (period_block_end per m)) in *.
  set (h_y := cfh a (K + period_block_end per m)%nat) in *.
  set (k_y := cfk a (K + period_block_end per m)%nat) in *.
  assert (Hhy : h_y = (m11 U * h_x + m12 U * k_x)%Z) by (symmetry; exact (f_equal m11 Hy_mat)).
  assert (Hky : k_y = (m21 U * h_x + m22 U * k_x)%Z) by (symmetry; exact (f_equal m21 Hy_mat)).
  destruct (cfk_pos_from_tail (periodic_cf_seq per) Hper_pos (period_block_end per m)) as [Hkx _].
  destruct (cfk_pos_from_tail a Ha (K + period_block_end per m)%nat) as [Hky_pos _].
  fold k_x in Hkx. fold k_y in Hky_pos.
  assert (Hqkx : 0 < inject_Z k_x) by (change 0 with (inject_Z 0); rewrite <- Zlt_Qlt; lia).
  assert (Hqky : 0 < inject_Z k_y) by (change 0 with (inject_Z 0); rewrite <- Zlt_Qlt; lia).
  unfold x_m, y_m, cf_value.
  fold h_x k_x h_y k_y.
  clearbody U h_x k_x h_y k_y.
  rewrite Hky in Hqky. rewrite Hhy, Hky.
  rewrite !inject_Z_plus, !inject_Z_mult in *.
  field. split; lra.
Qed.

(** ★ Irrationality of EVERY Eventually Periodic Positive Continued Fraction (0 axioms):
      any positive CF [a_0; a_1, ..., a_{K-1}, \overline{b_0, ..., b_{L-1}}] is irrational! *)
Theorem eventually_periodic_cf_is_irrational_0ax :
  forall (a : nat -> Z) (per : list Z) (K : nat)
    (Hne : per <> []) (Hpos : pos_cf_tail per) (Ha : pos_partial_quotients a),
    (forall n : nat, a (K + n)%nat = periodic_cf_seq per n) ->
    ~ (exists r : Q, cf_real a Ha ~~ cauchy_const r).
Proof.
  intros a per K Hne Hpos Ha Htail [r Hyr].
  set (Hper := periodic_cf_pos_partial_quotients per Hne Hpos).
  set (x := cf_real (periodic_cf_seq per) Hper).
  set (y := cf_real a Ha) in *.
  set (U := cf_list_mat (map a (seq 0 K))).
  assert (Hgrow_x : forall m : nat, (m <= period_block_end per m)%nat)
    by (intro m; apply period_block_end_ge, Hne).
  assert (Hgrow_y : forall m : nat, (m <= K + period_block_end per m)%nat)
    by (intro m; pose proof (period_block_end_ge per m Hne); lia).
  set (xs := cauchy_subseq x (period_block_end per) Hgrow_x).
  set (ys := cauchy_subseq y (fun m => (K + period_block_end per m)%nat) Hgrow_y).
  pose proof (cauchy_subseq_equiv x (period_block_end per) Hgrow_x) as Hx_sub.
  pose proof (cauchy_subseq_equiv y (fun m => (K + period_block_end per m)%nat) Hgrow_y) as Hy_sub.
  fold xs in Hx_sub. fold ys in Hy_sub.
  assert (Hys_r : ys ~~ cauchy_const r) by (apply cauchy_equiv_trans with y; assumption).
  set (mob_sub :=
    cauchy_sub
      (cauchy_mul (cauchy_add (cauchy_mul (cauchy_const (inject_Z (m21 U))) xs)
                              (cauchy_const (inject_Z (m22 U))))
                  ys)
      (cauchy_add (cauchy_mul (cauchy_const (inject_Z (m11 U))) xs)
                  (cauchy_const (inject_Z (m12 U))))).
  assert (Hmob0 : mob_sub ~~ cauchy_const 0).
  { apply cauchy_pointwise_zero_equiv. intro m.
    unfold mob_sub, xs, ys, cauchy_subseq, x, y, cf_real.
    cbn [cauchy_sub cauchy_add cauchy_mul cauchy_neg cauchy_const cs_seq].
    exact (preperiod_mobius_step a per K m Hne Hpos Ha Htail). }
  set (alpha := inject_Z (m21 U) * r - inject_Z (m11 U)).
  set (beta := inject_Z (m12 U) - inject_Z (m22 U) * r).
  assert (Hlin_x :
    cauchy_sub (cauchy_mul (cauchy_const alpha) x) (cauchy_const beta) ~~ cauchy_const 0).
  { apply cauchy_equiv_trans with mob_sub; [ | exact Hmob0 ].
    apply cauchy_equiv_trans with
      (cauchy_sub
        (cauchy_mul (cauchy_add (cauchy_mul (cauchy_const (inject_Z (m21 U))) x)
                                (cauchy_const (inject_Z (m22 U))))
                    (cauchy_const r))
        (cauchy_add (cauchy_mul (cauchy_const (inject_Z (m11 U))) x)
                    (cauchy_const (inject_Z (m12 U))))).
    - intros eps Heps. exists 0%nat. intros n _.
      unfold alpha, beta, cauchy_sub, cauchy_add, cauchy_mul, cauchy_neg, cauchy_const.
      cbn [cs_seq].
      assert (He :
        ( (inject_Z (m21 U) * r - inject_Z (m11 U)) * cs_seq x n +
          - (inject_Z (m12 U) - inject_Z (m22 U) * r) ) -
        ( (inject_Z (m21 U) * cs_seq x n + inject_Z (m22 U)) * r +
          - (inject_Z (m11 U) * cs_seq x n + inject_Z (m12 U)) ) == 0) by ring.
      rewrite (Qabs_wd _ _ He), Qabs_pos; lra.
    - apply cauchy_equiv_sym. unfold mob_sub, cauchy_sub.
      apply cauchy_add_compat.
      + apply cauchy_mul_compat; [ | exact Hys_r ].
        apply cauchy_add_compat; [ | apply cauchy_equiv_refl ].
        apply cauchy_mul_compat; [ apply cauchy_equiv_refl | exact Hx_sub ].
      + apply cauchy_neg_compat.
        apply cauchy_add_compat; [ | apply cauchy_equiv_refl ].
        apply cauchy_mul_compat; [ apply cauchy_equiv_refl | exact Hx_sub ]. }
  (* Determinant elimination: alpha * m22(U) + m21(U) * beta == - det(U) == - (+-1) <> 0 *)
  pose proof (cf_list_mat_det (map a (seq 0 K))) as HdetU.
  fold U in HdetU.
  assert (Hdet_nz : ~ (inject_Z (M_det U) == 0)).
  { rewrite HdetU. destruct (negpow_pm1 (length (map a (seq 0 K)))) as [-> | ->]; intro H; discriminate H. }
  assert (Hcomb : alpha * inject_Z (m22 U) + inject_Z (m21 U) * beta == - inject_Z (M_det U)).
  { unfold alpha, beta, M_det, Z.sub.
    rewrite inject_Z_plus, inject_Z_opp, !inject_Z_mult. ring. }
  destruct (Qeq_dec alpha 0) as [Ha0 | Hanz].
  - assert (Hbeta0 : cauchy_const (- beta) ~~ cauchy_const 0).
    { apply cauchy_equiv_trans with (cauchy_sub (cauchy_mul (cauchy_const alpha) x) (cauchy_const beta));
        [ | exact Hlin_x ].
      intros eps Heps. exists 0%nat. intros n _.
      cbn [cauchy_sub cauchy_add cauchy_mul cauchy_neg cauchy_const cs_seq].
      assert (He : - beta - (alpha * cs_seq x n + - beta) == - (alpha * cs_seq x n)) by ring.
      assert (He2 : - (alpha * cs_seq x n) == 0) by (rewrite Ha0; ring).
      rewrite (Qabs_wd _ _ He), (Qabs_wd _ _ He2), Qabs_pos; lra. }
    apply cauchy_const_zero_only in Hbeta0.
    assert (Hb0 : beta == 0) by lra.
    rewrite Ha0, Hb0 in Hcomb.
    apply Hdet_nz. lra.
  - apply (periodic_cf_is_irrational_0ax per Hne Hpos).
    exists (beta / alpha).
    assert (Hscaled :
      cauchy_mul (cauchy_const (/ alpha))
        (cauchy_sub (cauchy_mul (cauchy_const alpha) x) (cauchy_const beta)) ~~
      cauchy_mul (cauchy_const (/ alpha)) (cauchy_const 0)).
    { apply cauchy_mul_compat; [ apply cauchy_equiv_refl | exact Hlin_x ]. }
    fold Hper. fold x.
    clearbody x alpha beta.
    apply cauchy_equiv_trans with
      (cauchy_add
        (cauchy_mul (cauchy_const (/ alpha))
          (cauchy_sub (cauchy_mul (cauchy_const alpha) x) (cauchy_const beta)))
        (cauchy_const (beta / alpha))).
    + intros eps Heps. exists 0%nat. intros n _.
      unfold cauchy_sub.
      cbn [cauchy_add cauchy_mul cauchy_neg cauchy_const cs_seq].
      assert (He : cs_seq x n - (/ alpha * (alpha * cs_seq x n + - beta) + beta / alpha) == 0)
        by (field; exact Hanz).
      pose proof (Qabs_wd _ _ He) as Habs.
      assert (Hz0 : Qabs 0 == 0) by reflexivity.
      lra.
    + apply cauchy_equiv_trans with
        (cauchy_add (cauchy_mul (cauchy_const (/ alpha)) (cauchy_const 0))
                    (cauchy_const (beta / alpha))).
      * apply cauchy_add_compat; [ exact Hscaled | apply cauchy_equiv_refl ].
      * intros eps Heps. exists 0%nat. intros n _.
        cbn [cauchy_add cauchy_mul cauchy_const cs_seq].
        assert (He : (/ alpha * 0 + beta / alpha) - beta / alpha == 0) by ring.
        pose proof (Qabs_wd _ _ He) as Habs.
        assert (Hz0 : Qabs 0 == 0) by reflexivity.
        lra.
Qed.

(* ========================================================================= *)
(** ** Part IV: Converse Surd -> Hyperbolic Pell Matrix Bridge & Capstone    *)
(* ========================================================================= *)

Open Scope Z_scope.

Definition pell_unit_mat (D x y : Z) : M2Z := mkM x (D * y) y x.

(** ★ Converse Pell-Surd Matrix Theorem (0 axioms):
      every positive non-square integer D produces via PellEveryNonSquare an SL(2, Z)
      matrix pell_unit_mat D x y (det = 1, trace = 2x >= 4, Delta = 4 D y^2) closing
      BOTH matrix gates!  (That its Mobius action fixes sqrt(D) is not part of the statement.) *)
Theorem nonsquare_surd_has_pell_matrix_closing_both_gates_0ax :
  forall D : Z,
    0 < D ->
    (forall m : Z, m * m <> D) ->
    exists x y : Z,
      2 <= x /\ 1 <= y /\
      x * x - D * (y * y) = 1 /\
      let M := pell_unit_mat D x y in
      M_det M = 1 /\
      4 <= M_tr M /\
      Delta M = 4 * D * (y * y) /\
      ~ rational_eigenvalue M /\
      ~ returns M.
Proof.
  intros D HD Hns.
  destruct (solutions_beyond_every_bound D HD Hns 0) as [x [y [Hx [Hy [_ Heq]]]]].
  assert (Hx2 : 2 <= x).
  { assert (Hdy : 1 <= D * (y * y)) by nia. nia. }
  exists x, y.
  split; [ exact Hx2 | split; [ lia | split; [ exact Heq | ] ] ].
  set (M := pell_unit_mat D x y).
  assert (Hdet : M_det M = 1).
  { unfold M, pell_unit_mat, M_det. cbn [m11 m12 m21 m22]. lia. }
  assert (Htr : M_tr M = 2 * x).
  { unfold M, pell_unit_mat, M_tr. cbn [m11 m22]. lia. }
  assert (Hdelta : Delta M = 4 * D * (y * y)).
  { unfold Delta. rewrite Hdet, Htr.
    replace (2 * x * (2 * x) - 4 * 1) with (4 * (x * x - 1)) by ring.
    replace (x * x - 1) with (D * (y * y)) by lia. ring. }
  assert (Hno_eig : ~ rational_eigenvalue M).
  { intro Heig.
    destruct (the_eigenvalue_gate_at_unit_determinant M) as [H1 _].
    pose proof (proj1 (H1 Hdet) Heig) as [Ht | Ht]; lia. }
  assert (Hno_ret : ~ returns M).
  { intro Hret. apply the_return_gate in Hret.
    destruct Hret as [[_ [Htr_bd | [Hid | Hr2]]] | [Hd_1 _]].
    - lia.
    - assert (Hm11 : m11 M = m11 M_id) by (rewrite Hid; reflexivity).
      cbn [M pell_unit_mat M_id m11] in Hm11. lia.
    - assert (Hm11 : m11 M = m11 R2) by (rewrite Hr2; reflexivity).
      cbn [M pell_unit_mat R2 m11] in Hm11. lia.
    - lia. }
  repeat split; try lia; assumption.
Qed.

Open Scope Q_scope.
Local Open Scope cauchy_scope.

Theorem continued_fraction_lagrange_synthesis_0ax :
  (* 1. Rational <-> terminating positive-tail continued fraction (Element side) *)
  (forall x : Q,
    exists (a0 : Z) (tail : list Z),
      pos_cf_tail tail /\
      x == eval_finite_cf a0 tail /\
      x == cf_value (cf_seq_of_list a0 tail) (length tail)) /\
  (* 2. Infinite positive CF never terminates on any convergent (role-limit side) *)
  (forall (a : nat -> Z) (Ha : pos_partial_quotients a) (n : nat),
    ~ cauchy_equiv (cf_real a Ha) (cauchy_const (cf_value a n))) /\
  (* 3. Every non-empty positive period matrix closes both matrix gates *)
  (forall per : list Z,
    per <> [] -> pos_cf_tail per ->
    ~ rational_eigenvalue (cf_list_mat per) /\ ~ returns (cf_list_mat per)) /\
  (* 4. Every eventually periodic positive CF is irrational *)
  (forall (a : nat -> Z) (per : list Z) (K : nat)
    (Hne : per <> []) (Hpos : pos_cf_tail per) (Ha : pos_partial_quotients a),
    (forall n : nat, a (K + n)%nat = periodic_cf_seq per n) ->
    ~ (exists r : Q, cf_real a Ha ~~ cauchy_const r)) /\
  (* 5. Every positive non-square D generates a Pell SL(2,Z) matrix closing both gates *)
  (forall D : Z,
    (0 < D)%Z -> (forall m : Z, (m * m <> D)%Z) ->
    exists x y : Z,
      (x * x - D * (y * y) = 1)%Z /\
      ~ rational_eigenvalue (pell_unit_mat D x y) /\
      ~ returns (pell_unit_mat D x y)).
Proof.
  split; [ exact (proj1 rational_iff_terminating_cf_0ax) | ].
  split; [ exact cf_never_equals_its_convergent_0ax | ].
  split.
  - intros per Hne Hpos.
    destruct (periodic_cf_closes_both_matrix_gates_0ax per Hne Hpos) as [_ [_ [H1 H2]]].
    split; assumption.
  - split; [ exact eventually_periodic_cf_is_irrational_0ax | ].
    intros D HD Hns.
    destruct (nonsquare_surd_has_pell_matrix_closing_both_gates_0ax D HD Hns)
      as [x [y [_ [_ [Heq [_ [_ [_ [H1 H2]]]]]]]]].
    exists x, y. repeat split; assumption.
Qed.
