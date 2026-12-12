(** * DirichletEtaCriticalStrip.v — Dirichlet Eta Process, Analytic Continuation & Absence of Real Zeros on (0,1) cap Q
    Elements: integer q-th roots [int_qroot q M]; dyadic rational root brackets
              [root_lo p q n m] and [root_hi p q n m] for n^(p/q);
              alternating Dirichlet eta processes [eta_real_process p q];
              analytically continued strip zeta values [zeta_strip_real p q Hp Hpq].
    Roles:    [root_lo p q n m] -> uniform 2^-m grid lower approximation of n^(p/q),
                                   monotone in n at every fixed precision m;
              [eta_real_process]-> constructive Cauchy continuation across Re(s) = p/q > 0;
              [StripEvaluator]  -> honest complex-strip evaluator interface for RH_Forms.
    Rules:    for all p, q >= 1, eta_real_process p q is Cauchy with explicit modulus
              and strictly positive (>= 1 / (2^q + 1) from stage q onward);
              at integer exponents q = 1, k >= 2, eta(k) ~~ (1 - 2^(1-k)) * zeta(k);
              on the rational critical strip 0 < p/q < 1, 1 - 2^(1 - p/q) < 0, so
              zeta_strip_real p q < 0 and never vanishes (no zero at a rational point);
              in particular RH_Forms.quarter (1/4) is excluded by every honest StripEvaluator.
    Status:   complete, constructive, 0 axioms, 0 Admitted.

    STATUS: 62 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith.
From Stdlib Require Import Qabs.
From Stdlib Require Import Lqa.
From Stdlib Require Import Lia.
From Stdlib Require Import ZArith.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Arith.
From Stdlib Require Import List.
From Stdlib Require Import Morphisms.
Import ListNotations.

From ToS Require Import CauchyReal.
From ToS Require Import SeriesConvergence.
From ToS Require Import stdlib.TComplex.
From ToS Require Import numbertheory.MangoldtIdentity.
From ToS Require Import zeta.ZetaProcess.
From ToS Require Import zeta.ZetaZeros.
From ToS Require Import zeta.RH_Statement.
From ToS Require Import zeta.RH_Forms.

Open Scope Q_scope.

Instance Qabs_Qeq_proper : Proper (Qeq ==> Qeq) Qabs.
Proof. intros x y Hxy. apply Qabs_wd. exact Hxy. Qed.

(* ========================================================================= *)
(*  PART I: EXACT INTEGER q-TH ROOTS & MONOTONE DYADIC RATIONAL BRACKETS     *)
(* ========================================================================= *)

Fixpoint bsearch_qroot (fuel lo hi q M : nat) : nat :=
  match fuel with
  | O => lo
  | S f =>
      if (hi <=? S lo)%nat then lo
      else
        let mid := ((lo + hi) / 2)%nat in
        if (mid ^ q <=? M)%nat
        then bsearch_qroot f mid hi q M
        else bsearch_qroot f lo mid q M
  end.

Definition int_qroot (q M : nat) : nat :=
  bsearch_qroot (S M) 0 (S M) q M.

Lemma bsearch_qroot_spec : forall fuel lo hi q M : nat,
  (lo < hi)%nat ->
  (hi - lo <= S fuel)%nat ->
  (lo ^ q <= M)%nat ->
  (M < hi ^ q)%nat ->
  (bsearch_qroot fuel lo hi q M ^ q <= M /\
   M < S (bsearch_qroot fuel lo hi q M) ^ q)%nat.
Proof.
  induction fuel as [|f IH]; intros lo hi q M Hlt Hspan Hlo Hhi.
  - simpl. assert (hi = S lo) by lia. subst hi. split; assumption.
  - cbn [bsearch_qroot].
    destruct (hi <=? S lo)%nat eqn:Eadj.
    + apply Nat.leb_le in Eadj.
      assert (hi = S lo) by lia. subst hi. split; assumption.
    + apply Nat.leb_gt in Eadj.
      set (mid := ((lo + hi) / 2)%nat).
      assert (Hmid_bounds : (lo < mid /\ mid < hi)%nat).
      { unfold mid.
        pose proof (Nat.div_mod (lo + hi) 2 ltac:(lia)) as Hdm.
        pose proof (Nat.mod_upper_bound (lo + hi) 2 ltac:(lia)) as Hr.
        lia. }
      destruct Hmid_bounds as [Hlm Hmh].
      destruct (mid ^ q <=? M)%nat eqn:Emid.
      * apply Nat.leb_le in Emid.
        apply IH; [exact Hmh | lia | exact Emid | exact Hhi].
      * apply Nat.leb_gt in Emid.
        apply IH; [exact Hlm | lia | exact Hlo | exact Emid].
Qed.

Lemma nat_le_pow_pos : forall a q : nat,
  (1 <= q)%nat -> (a <= a ^ q)%nat.
Proof.
  intros a q Hq. destruct a as [|a'].
  - destruct q; [lia | simpl; lia].
  - destruct q as [|q']; [lia|].
    cbn [Nat.pow].
    pose proof (pow_ge_1 (S a') q' ltac:(lia)) as Hp1.
    remember (S a' ^ q')%nat as p. nia.
Qed.

Theorem int_qroot_spec : forall q M : nat,
  (1 <= q)%nat ->
  (int_qroot q M ^ q <= M /\ M < S (int_qroot q M) ^ q)%nat.
Proof.
  intros q M Hq. unfold int_qroot.
  apply bsearch_qroot_spec.
  - lia.
  - lia.
  - destruct q; [lia | simpl; lia].
  - apply Nat.lt_le_trans with (S M); [lia | apply nat_le_pow_pos; exact Hq].
Qed.

Lemma nat_pow_strict_mono_l : forall a b q : nat,
  (1 <= q)%nat -> (a < b)%nat -> (a ^ q < b ^ q)%nat.
Proof.
  intros a b q Hq Hab. destruct q as [|q']; [lia|].
  induction q' as [|q' IH].
  - rewrite !Nat.pow_1_r. exact Hab.
  - change (a ^ S (S q'))%nat with (a * a ^ S q')%nat.
    change (b ^ S (S q'))%nat with (b * b ^ S q')%nat.
    assert (Hb1 : (1 <= b ^ S q')%nat) by (apply pow_ge_1; lia).
    apply Nat.le_lt_trans with (a * b ^ S q')%nat.
    + apply Nat.mul_le_mono_l. lia.
    + apply Nat.mul_lt_mono_pos_r; [lia | exact Hab].
Qed.

Theorem int_qroot_monotone : forall q M1 M2 : nat,
  (1 <= q)%nat -> (M1 <= M2)%nat ->
  (int_qroot q M1 <= int_qroot q M2)%nat.
Proof.
  intros q M1 M2 Hq HM.
  destruct (int_qroot_spec q M1 Hq) as [Hlo1 _].
  destruct (int_qroot_spec q M2 Hq) as [_ Hhi2].
  destruct (Nat.le_gt_cases (int_qroot q M1) (int_qroot q M2)) as [Hok | Hbad]; [exact Hok|].
  exfalso.
  assert (Hle : (S (int_qroot q M2) <= int_qroot q M1)%nat) by lia.
  assert (Hpow : (S (int_qroot q M2) ^ q <= int_qroot q M1 ^ q)%nat)
    by (apply Nat.pow_le_mono_l; exact Hle).
  lia.
Qed.

Lemma int_qroot_exact_pow : forall q k : nat,
  (1 <= q)%nat -> int_qroot q (k ^ q) = k.
Proof.
  intros q k Hq.
  destruct (int_qroot_spec q (k ^ q) Hq) as [Hlo Hhi].
  destruct (Nat.lt_trichotomy (int_qroot q (k ^ q)) k) as [Hlt | [Heq | Hgt]].
  - exfalso.
    assert (Hle : (S (int_qroot q (k ^ q)) <= k)%nat) by lia.
    pose proof (Nat.pow_le_mono_l (S (int_qroot q (k ^ q))) k q Hle). lia.
  - exact Heq.
  - exfalso.
    pose proof (nat_pow_strict_mono_l k (int_qroot q (k ^ q)) q Hq Hgt). lia.
Qed.

Lemma int_qroot_q1 : forall M : nat, int_qroot 1 M = M.
Proof.
  intro M.
  pose proof (int_qroot_spec 1 M (le_n 1)) as [Hlo Hhi].
  rewrite !Nat.pow_1_r in Hlo, Hhi. lia.
Qed.

(** Scaled integer numerator k(p, q, n, m) = floor(2^m * n^(p/q)). *)
Definition root_num (p q n m : nat) : nat :=
  int_qroot q (((2 ^ m) ^ q) * (n ^ p))%nat.

Definition dyadic_denom (m : nat) : Q :=
  inject_Z (Z.of_nat (2 ^ m)).

Lemma dyadic_denom_pos : forall m : nat, 0 < dyadic_denom m.
Proof.
  intro m. unfold dyadic_denom.
  assert (Hp : (1 <= 2 ^ m)%nat) by (apply pow_ge_1; lia).
  remember (2 ^ m)%nat as pm.
  unfold Qlt, inject_Z. simpl. lia.
Qed.

(** Lower and upper dyadic approximations to n^(p/q) at grid 2^-m. *)
Definition root_lo (p q n m : nat) : Q :=
  inject_Z (Z.of_nat (root_num p q n m)) / dyadic_denom m.

Definition root_hi (p q n m : nat) : Q :=
  inject_Z (Z.of_nat (S (root_num p q n m))) / dyadic_denom m.

Lemma Qpow_inject_Z_nat : forall a q : nat,
  Qpow (inject_Z (Z.of_nat a)) q == inject_Z (Z.of_nat (a ^ q)).
Proof.
  intros a q. induction q as [|q IH]; simpl.
  - reflexivity.
  - rewrite IH, Nat2Z.inj_mul, inject_Z_mult. reflexivity.
Qed.

Lemma Qpow_div_pos : forall (a b : Q) (q : nat),
  0 < b -> Qpow (a / b) q == Qpow a q / Qpow b q.
Proof.
  intros a b q Hb. induction q as [|q IH]; simpl.
  - field.
  - rewrite IH. unfold Qdiv.
    assert (Hbq : 0 < Qpow b q) by (apply Qpow_pos; exact Hb).
    field. split; lra.
Qed.

Theorem root_bracket_spec : forall p q n m : nat,
  (1 <= q)%nat ->
  root_hi p q n m - root_lo p q n m == / dyadic_denom m /\
  Qpow (root_lo p q n m) q <= nat_power n p /\
  nat_power n p < Qpow (root_hi p q n m) q.
Proof.
  intros p q n m Hq.
  pose proof (dyadic_denom_pos m) as Hden.
  pose proof (int_qroot_spec q (((2 ^ m) ^ q) * (n ^ p))%nat Hq) as [Hlo Hhi].
  unfold root_hi, root_lo.
  fold (root_num p q n m) in Hlo, Hhi.
  set (k := root_num p q n m) in *.
  assert (Hdq : Qpow (dyadic_denom m) q == inject_Z (Z.of_nat ((2 ^ m) ^ q))).
  { unfold dyadic_denom. apply Qpow_inject_Z_nat. }
  assert (Hdq_pos : 0 < Qpow (dyadic_denom m) q) by (apply Qpow_pos; exact Hden).
  assert (Hnp : nat_power n p == inject_Z (Z.of_nat (n ^ p))).
  { unfold nat_power. apply Qpow_inject_Z_nat. }
  split.
  - unfold root_hi, root_lo, Qdiv.
    rewrite Nat2Z.inj_succ.
    setoid_replace (inject_Z (Z.succ (Z.of_nat k)))
      with (inject_Z (Z.of_nat k) + 1)
      by (unfold Qeq, inject_Z, Qplus; simpl; lia).
    field. lra.
  - split.
    + unfold root_lo. rewrite Qpow_div_pos by exact Hden.
      rewrite Qpow_inject_Z_nat, Hnp.
      apply (proj1 (Qmult_le_r _ _ (Qpow (dyadic_denom m) q) Hdq_pos)).
      setoid_replace (inject_Z (Z.of_nat (k ^ q)) / Qpow (dyadic_denom m) q *
                      Qpow (dyadic_denom m) q)
        with (inject_Z (Z.of_nat (k ^ q))) by (field; lra).
      rewrite Hdq, <- inject_Z_mult, <- Nat2Z.inj_mul.
      rewrite <- Zle_Qle. apply Nat2Z.inj_le.
      rewrite Nat.mul_comm. exact Hlo.
    + unfold root_hi. rewrite Qpow_div_pos by exact Hden.
      rewrite Qpow_inject_Z_nat, Hnp.
      apply (proj1 (Qmult_lt_r _ _ (Qpow (dyadic_denom m) q) Hdq_pos)).
      setoid_replace (inject_Z (Z.of_nat (S k ^ q)) / Qpow (dyadic_denom m) q *
                      Qpow (dyadic_denom m) q)
        with (inject_Z (Z.of_nat (S k ^ q))) by (field; lra).
      rewrite Hdq, <- inject_Z_mult, <- Nat2Z.inj_mul.
      unfold Qlt, inject_Z. simpl. rewrite !Z.mul_1_r.
      apply Nat2Z.inj_lt. rewrite Nat.mul_comm. exact Hhi.
Qed.

Lemma root_num_ge_2pow : forall p q n m : nat,
  (1 <= q)%nat -> (1 <= n)%nat -> (2 ^ m <= root_num p q n m)%nat.
Proof.
  intros p q n m Hq Hn. unfold root_num.
  rewrite <- (int_qroot_exact_pow q (2 ^ m) Hq) at 1.
  apply int_qroot_monotone; [exact Hq|].
  assert (Hnp : (1 <= n ^ p)%nat) by (apply pow_ge_1; exact Hn).
  remember ((2 ^ m) ^ q)%nat as D. remember (n ^ p)%nat as np. nia.
Qed.

Lemma root_lo_ge_1 : forall p q n m : nat,
  (1 <= q)%nat -> (1 <= n)%nat -> 1 <= root_lo p q n m.
Proof.
  intros p q n m Hq Hn. unfold root_lo.
  pose proof (dyadic_denom_pos m) as Hden.
  pose proof (root_num_ge_2pow p q n m Hq Hn) as Hge.
  apply (proj1 (Qmult_le_r _ _ (dyadic_denom m) Hden)).
  setoid_replace (inject_Z (Z.of_nat (root_num p q n m)) / dyadic_denom m * dyadic_denom m)
    with (inject_Z (Z.of_nat (root_num p q n m))) by (field; lra).
  unfold dyadic_denom. rewrite Qmult_1_l, <- Zle_Qle.
  apply Nat2Z.inj_le. exact Hge.
Qed.

Lemma root_lo_at_1 : forall p q m : nat,
  (1 <= q)%nat -> root_lo p q 1 m == 1.
Proof.
  intros p q m Hq. unfold root_lo, root_num.
  rewrite Nat.pow_1_l, Nat.mul_1_r, (int_qroot_exact_pow q (2 ^ m) Hq).
  pose proof (dyadic_denom_pos m) as Hden.
  unfold dyadic_denom in *. field. lra.
Qed.

Lemma root_lo_q1_exact : forall k n m : nat,
  root_lo k 1 n m == nat_power n k.
Proof.
  intros k n m. unfold root_lo, root_num.
  rewrite int_qroot_q1, Nat.pow_1_r.
  rewrite Nat2Z.inj_mul, inject_Z_mult.
  pose proof (dyadic_denom_pos m) as Hden.
  unfold nat_power. rewrite Qpow_inject_Z_nat.
  unfold dyadic_denom in *. field. lra.
Qed.

Lemma root_lo_monotone_n : forall p q n1 n2 m : nat,
  (1 <= q)%nat -> (n1 <= n2)%nat ->
  root_lo p q n1 m <= root_lo p q n2 m.
Proof.
  intros p q n1 n2 m Hq Hn. unfold root_lo, Qdiv.
  pose proof (dyadic_denom_pos m) as Hden.
  apply Qmult_le_compat_r; [| apply Qlt_le_weak, Qinv_lt_0_compat; exact Hden].
  rewrite <- Zle_Qle. apply Nat2Z.inj_le.
  unfold root_num. apply int_qroot_monotone; [exact Hq|].
  apply Nat.mul_le_mono_l, Nat.pow_le_mono_l. exact Hn.
Qed.

Lemma nat_mul_pow_distr : forall a b q : nat,
  ((a * b) ^ q = a ^ q * b ^ q)%nat.
Proof.
  intros a b q. induction q as [|q IH]; simpl; [lia | rewrite IH; ring].
Qed.

Lemma root_lo_refine_bounds : forall p q n m1 m2 : nat,
  (1 <= q)%nat -> (m1 <= m2)%nat ->
  root_lo p q n m1 <= root_lo p q n m2 /\
  root_lo p q n m2 <= root_hi p q n m1.
Proof.
  intros p q n m1 m2 Hq Hm.
  set (d := (m2 - m1)%nat).
  assert (Hm2 : m2 = (m1 + d)%nat) by lia.
  pose proof (int_qroot_spec q (((2 ^ m1) ^ q) * (n ^ p))%nat Hq) as [Hlo1 Hhi1].
  pose proof (int_qroot_spec q (((2 ^ m2) ^ q) * (n ^ p))%nat Hq) as [Hlo2 Hhi2].
  fold (root_num p q n m1) in Hlo1, Hhi1.
  fold (root_num p q n m2) in Hlo2, Hhi2.
  set (k1 := root_num p q n m1) in *.
  set (k2 := root_num p q n m2) in *.
  assert (Hscale_pow : ((2 ^ m2) ^ q = (2 ^ d) ^ q * (2 ^ m1) ^ q)%nat).
  { rewrite Hm2, Nat.pow_add_r, Nat.mul_comm. apply nat_mul_pow_distr. }
  assert (Hk_lo : (2 ^ d * k1 <= k2)%nat).
  { destruct (Nat.le_gt_cases (2 ^ d * k1) k2) as [Hok | Hbad]; [exact Hok|].
    exfalso.
    assert (Hle : (S k2 <= 2 ^ d * k1)%nat) by lia.
    assert (Hpow : (S k2 ^ q <= (2 ^ d * k1) ^ q)%nat)
      by (apply Nat.pow_le_mono_l; exact Hle).
    rewrite nat_mul_pow_distr in Hpow.
    rewrite Hscale_pow in Hhi2.
    assert (Hmul_le : ((2 ^ d) ^ q * k1 ^ q <= (2 ^ d) ^ q * ((2 ^ m1) ^ q * n ^ p))%nat)
      by (apply Nat.mul_le_mono_l; exact Hlo1).
    rewrite Nat.mul_assoc in Hmul_le. lia. }
  assert (Hk_hi : (k2 < 2 ^ d * S k1)%nat).
  { destruct (Nat.lt_ge_cases k2 (2 ^ d * S k1)) as [Hok | Hbad]; [exact Hok|].
    exfalso.
    assert (Hpow : ((2 ^ d * S k1) ^ q <= k2 ^ q)%nat)
      by (apply Nat.pow_le_mono_l; exact Hbad).
    rewrite nat_mul_pow_distr in Hpow.
    rewrite Hscale_pow in Hlo2.
    assert (Hd_pos : (1 <= (2 ^ d) ^ q)%nat) by (apply pow_ge_1, pow_ge_1; lia).
    assert (Hmul_lt : ((2 ^ d) ^ q * ((2 ^ m1) ^ q * n ^ p) < (2 ^ d) ^ q * S k1 ^ q)%nat)
      by (apply Nat.mul_lt_mono_pos_l; [lia | exact Hhi1]).
    rewrite Nat.mul_assoc in Hmul_lt. lia. }
  pose proof (dyadic_denom_pos m1) as Hd1.
  pose proof (dyadic_denom_pos m2) as Hd2.
  assert (Hden_rel : dyadic_denom m2 == inject_Z (Z.of_nat (2 ^ d)) * dyadic_denom m1).
  { unfold dyadic_denom. rewrite Hm2, Nat.pow_add_r, Nat2Z.inj_mul, inject_Z_mult. ring. }
  assert (H2d_pos : 0 < inject_Z (Z.of_nat (2 ^ d))).
  { assert (H1 : (1 <= 2 ^ d)%nat) by (apply pow_ge_1; lia).
    remember (2 ^ d)%nat as p2d. unfold Qlt, inject_Z; simpl; lia. }
  split.
  - unfold root_lo. fold k1 k2.
    apply (proj1 (Qmult_le_r _ _ (dyadic_denom m2) Hd2)).
    setoid_replace (inject_Z (Z.of_nat k2) / dyadic_denom m2 * dyadic_denom m2)
      with (inject_Z (Z.of_nat k2)) by (field; lra).
    setoid_replace (inject_Z (Z.of_nat k1) / dyadic_denom m1 * dyadic_denom m2)
      with (inject_Z (Z.of_nat k1) / dyadic_denom m1 * (inject_Z (Z.of_nat (2 ^ d)) * dyadic_denom m1))
      by (rewrite Hden_rel; reflexivity).
    setoid_replace (inject_Z (Z.of_nat k1) / dyadic_denom m1 *
                    (inject_Z (Z.of_nat (2 ^ d)) * dyadic_denom m1))
      with (inject_Z (Z.of_nat (2 ^ d)) * inject_Z (Z.of_nat k1))
      by (field; lra).
    rewrite <- inject_Z_mult, <- Nat2Z.inj_mul, <- Zle_Qle.
    apply Nat2Z.inj_le. exact Hk_lo.
  - unfold root_lo, root_hi. fold k1 k2.
    apply (proj1 (Qmult_le_r _ _ (dyadic_denom m2) Hd2)).
    setoid_replace (inject_Z (Z.of_nat k2) / dyadic_denom m2 * dyadic_denom m2)
      with (inject_Z (Z.of_nat k2)) by (field; lra).
    setoid_replace (inject_Z (Z.of_nat (S k1)) / dyadic_denom m1 * dyadic_denom m2)
      with (inject_Z (Z.of_nat (S k1)) / dyadic_denom m1 *
            (inject_Z (Z.of_nat (2 ^ d)) * dyadic_denom m1))
      by (rewrite Hden_rel; reflexivity).
    setoid_replace (inject_Z (Z.of_nat (S k1)) / dyadic_denom m1 *
                    (inject_Z (Z.of_nat (2 ^ d)) * dyadic_denom m1))
      with (inject_Z (Z.of_nat (2 ^ d)) * inject_Z (Z.of_nat (S k1)))
      by (field; lra).
    rewrite <- inject_Z_mult, <- Nat2Z.inj_mul, <- Zle_Qle.
    apply Nat2Z.inj_le. lia.
Qed.

(* ========================================================================= *)
(*  PART II: RECIPROCAL WEIGHTS n^(-p/q) & FINITE LEIBNIZ ALTERNATING SUMS   *)
(* ========================================================================= *)

(** Precision-m approximation to n^(-p/q). *)
Definition eta_weight (p q m n : nat) : Q :=
  / root_lo p q n m.

Lemma eta_weight_at_1 : forall p q m : nat,
  (1 <= q)%nat -> eta_weight p q m 1 == 1.
Proof.
  intros p q m Hq. unfold eta_weight.
  rewrite (root_lo_at_1 p q m Hq). field.
Qed.

Lemma eta_weight_pos : forall p q m n : nat,
  (1 <= q)%nat -> (1 <= n)%nat -> 0 < eta_weight p q m n.
Proof.
  intros p q m n Hq Hn. unfold eta_weight.
  pose proof (root_lo_ge_1 p q n m Hq Hn).
  apply Qinv_lt_0_compat. lra.
Qed.

Lemma eta_weight_antitone_n : forall p q m n1 n2 : nat,
  (1 <= q)%nat -> (1 <= n1)%nat -> (n1 <= n2)%nat ->
  eta_weight p q m n2 <= eta_weight p q m n1.
Proof.
  intros p q m n1 n2 Hq Hn1 Hn12. unfold eta_weight.
  pose proof (root_lo_ge_1 p q n1 m Hq Hn1) as H1.
  pose proof (root_lo_monotone_n p q n1 n2 m Hq Hn12) as H12.
  apply Qinv_le_compat; lra.
Qed.

Lemma eta_weight_precision_diff : forall p q n m1 m2 : nat,
  (1 <= q)%nat -> (1 <= n)%nat -> (m1 <= m2)%nat ->
  0 <= eta_weight p q m1 n - eta_weight p q m2 n /\
  eta_weight p q m1 n - eta_weight p q m2 n <= / dyadic_denom m1.
Proof.
  intros p q n m1 m2 Hq Hn Hm.
  pose proof (root_lo_ge_1 p q n m1 Hq Hn) as Hr1.
  destruct (root_lo_refine_bounds p q n m1 m2 Hq Hm) as [Hle Hhi].
  destruct (root_bracket_spec p q n m1 Hq) as [Hwidth _].
  assert (Hr2 : 1 <= root_lo p q n m2) by lra.
  unfold eta_weight.
  split.
  - assert (Hinv : / root_lo p q n m2 <= / root_lo p q n m1)
      by (apply Qinv_le_compat; lra).
    lra.
  - assert (Hprod : 1 <= root_lo p q n m1 * root_lo p q n m2).
    { apply Qle_trans with (1 * root_lo p q n m2); [lra|].
      apply Qmult_le_compat_r; lra. }
    assert (Hdiff_eq : / root_lo p q n m1 - / root_lo p q n m2 ==
                       (root_lo p q n m2 - root_lo p q n m1) *
                       / (root_lo p q n m1 * root_lo p q n m2))
      by (field; split; lra).
    rewrite Hdiff_eq.
    assert (Hinv_le1 : / (root_lo p q n m1 * root_lo p q n m2) <= 1).
    { setoid_replace 1 with (/ 1) by field.
      apply Qinv_le_compat; lra. }
    apply Qle_trans with ((root_lo p q n m2 - root_lo p q n m1) * 1).
    + rewrite (Qmult_comm (root_lo p q n m2 - root_lo p q n m1)
                          (/ (root_lo p q n m1 * root_lo p q n m2))).
      rewrite (Qmult_comm (root_lo p q n m2 - root_lo p q n m1) 1).
      apply Qmult_le_compat_r; lra.
    + lra.
Qed.

(** Sign (-1)^j as Q. *)
Definition alt_sign (j : nat) : Q :=
  if Nat.even j then 1 else -1.

Lemma alt_sign_abs : forall j : nat, Qabs (alt_sign j) == 1.
Proof.
  intro j. unfold alt_sign. destruct (Nat.even j); vm_compute; reflexivity.
Qed.

Lemma alt_sign_succ : forall j : nat, alt_sign (S j) == - alt_sign j.
Proof.
  intro j. unfold alt_sign. rewrite Nat.even_succ. unfold Nat.odd.
  destruct (Nat.even j); vm_compute; reflexivity.
Qed.

(** General alternating sum sum_{j=0}^N (-1)^j * a(j). *)
Fixpoint alt_partial (a : nat -> Q) (N : nat) : Q :=
  match N with
  | O => a 0%nat
  | S N' => alt_partial a N' + alt_sign (S N') * a (S N')
  end.

(** Alternating block sum_{i=0}^d (-1)^i * b(i) for decreasing nonneg b. *)
Fixpoint alt_block (b : nat -> Q) (d : nat) : Q :=
  match d with
  | O => b 0%nat
  | S d' => alt_block b d' + alt_sign (S d') * b (S d')
  end.

Lemma alt_block_shift : forall (b : nat -> Q) (d : nat),
  alt_block b (S d) == b 0%nat - alt_block (fun i => b (S i)) d.
Proof.
  intros b d. induction d as [|d IH].
  - cbn [alt_block]. unfold alt_sign. simpl. ring.
  - change (alt_block b (S (S d)))
      with (alt_block b (S d) + alt_sign (S (S d)) * b (S (S d))).
    change (alt_block (fun i => b (S i)) (S d))
      with (alt_block (fun i => b (S i)) d + alt_sign (S d) * b (S (S d))).
    rewrite IH, (alt_sign_succ (S d)). ring.
Qed.

(** Leibniz bounds on any finite alternating block of a non-increasing nonneg sequence. *)
Theorem leibniz_alt_block_bounds : forall (b : nat -> Q) (d : nat),
  (forall i, 0 <= b i) ->
  (forall i, b (S i) <= b i) ->
  0 <= alt_block b d /\ alt_block b d <= b 0%nat.
Proof.
  intros b d. revert b.
  induction d as [|d IH]; intros b Hnn Hdec.
  - cbn [alt_block]. split; [apply Hnn | lra].
  - rewrite alt_block_shift.
    destruct (IH (fun i => b (S i))
                 (fun i => Hnn (S i))
                 (fun i => Hdec (S i))) as [Hlo Hhi].
    pose proof (Hdec 0%nat) as Hb10.
    lra.
Qed.

Lemma alt_partial_tail_eq : forall (a : nat -> Q) (N d : nat),
  alt_partial a (N + S d) - alt_partial a N ==
  alt_sign (S N) * alt_block (fun i => a (S N + i)%nat) d.
Proof.
  intros a N d. induction d as [|d IH].
  - replace (N + 1)%nat with (S N) by lia.
    cbn [alt_partial alt_block]. replace (S N + 0)%nat with (S N) by lia. ring.
  - replace (N + S (S d))%nat with (S (N + S d)) by lia.
    cbn [alt_partial].
    setoid_replace (alt_partial a (N + S d) + alt_sign (S (N + S d)) * a (S (N + S d)) -
                    alt_partial a N)
      with ((alt_partial a (N + S d) - alt_partial a N) +
            alt_sign (S (N + S d)) * a (S (N + S d))) by ring.
    rewrite IH.
    change (alt_block (fun i => a (S N + i)%nat) (S d))
      with (alt_block (fun i => a (S N + i)%nat) d +
            alt_sign (S d) * a (S N + S d)%nat).
    replace (S (N + S d)) with (S N + S d)%nat by lia.
    assert (Hsign : forall u v : nat, alt_sign (u + v) == alt_sign u * alt_sign v).
    { intros u v. induction v as [|k IHk].
      - replace (u + 0)%nat with u by lia. unfold alt_sign at 3; simpl; ring.
      - replace (u + S k)%nat with (S (u + k)) by lia.
        rewrite (alt_sign_succ (u + k)), (alt_sign_succ k), IHk. ring. }
    rewrite (Hsign (S N) (S d)). ring.
Qed.

Lemma alt_partial_tail_bound : forall (a : nat -> Q) (N d : nat),
  (forall i, 0 <= a i) ->
  (forall i, a (S i) <= a i) ->
  Qabs (alt_partial a (N + d) - alt_partial a N) <= a (S N).
Proof.
  intros a N [|d] Hnn Hdec.
  - replace (N + 0)%nat with N by lia.
    setoid_replace (alt_partial a N - alt_partial a N) with 0 by ring.
    rewrite Qabs_pos by lra. apply Hnn.
  - rewrite (Qabs_wd _ _ (alt_partial_tail_eq a N d)).
    rewrite Qabs_Qmult, alt_sign_abs, Qmult_1_l.
    assert (Hdec' : forall i, a (S N + S i)%nat <= a (S N + i)%nat)
      by (intro i; rewrite Nat.add_succ_r; apply Hdec).
    destruct (leibniz_alt_block_bounds (fun i => a (S N + i)%nat) d
                (fun i => Hnn (S N + i)%nat) Hdec')
      as [Hlo Hhi].
    rewrite Qabs_pos by exact Hlo.
    replace (S N + 0)%nat with (S N) in Hhi by lia.
    exact Hhi.
Qed.

Lemma alt_partial_first_pair_lower : forall (a : nat -> Q) (N : nat),
  (1 <= N)%nat ->
  (forall i, 0 <= a i) ->
  (forall i, a (S i) <= a i) ->
  a 0%nat - a 1%nat <= alt_partial a N.
Proof.
  intros a N HN Hnn Hdec.
  destruct N as [|N']; [lia|].
  destruct N' as [|d].
  - cbn [alt_partial]. unfold alt_sign. simpl. lra.
  - replace (S (S d)) with (1 + S d)%nat by lia.
    pose proof (alt_partial_tail_eq a 1 d) as Htail.
    change (alt_partial a 1) with (a 0%nat + (-1) * a 1%nat) in Htail.
    change (alt_sign 2) with 1 in Htail.
    assert (Hdec' : forall i, a (2 + S i)%nat <= a (2 + i)%nat)
      by (intro i; rewrite Nat.add_succ_r; apply Hdec).
    destruct (leibniz_alt_block_bounds (fun i => a (2 + i)%nat) d
                (fun i => Hnn (2 + i)%nat) Hdec')
      as [Hlo _].
    lra.
Qed.

Lemma alt_partial_pointwise_diff : forall (a b : nat -> Q) (N : nat) (err : Q),
  0 <= err ->
  (forall j, (j <= N)%nat -> Qabs (a j - b j) <= err) ->
  Qabs (alt_partial a N - alt_partial b N) <= inject_Z (Z.of_nat (S N)) * err.
Proof.
  intros a b N err Herr. induction N as [|N IH]; intro Hpt.
  - cbn [alt_partial]. change (inject_Z (Z.of_nat 1)) with 1. rewrite Qmult_1_l.
    apply Hpt. lia.
  - cbn [alt_partial].
    assert (Hdecomp : (alt_partial a N + alt_sign (S N) * a (S N)) -
                      (alt_partial b N + alt_sign (S N) * b (S N)) ==
                      (alt_partial a N - alt_partial b N) +
                      alt_sign (S N) * (a (S N) - b (S N))) by ring.
    rewrite (Qabs_wd _ _ Hdecomp).
    apply Qle_trans with (Qabs (alt_partial a N - alt_partial b N) +
                          Qabs (alt_sign (S N) * (a (S N) - b (S N)))).
    + apply Qabs_triangle.
    + rewrite Qabs_Qmult, alt_sign_abs, Qmult_1_l.
      assert (H1 : Qabs (alt_partial a N - alt_partial b N) <=
                   inject_Z (Z.of_nat (S N)) * err)
        by (apply IH; intros j Hj; apply Hpt; lia).
      assert (H2 : Qabs (a (S N) - b (S N)) <= err) by (apply Hpt; lia).
      assert (Hsn : inject_Z (Z.of_nat (S (S N))) == inject_Z (Z.of_nat (S N)) + 1)
        by (rewrite Nat2Z.inj_succ; unfold Qeq, inject_Z, Qplus; simpl; lia).
      setoid_replace (inject_Z (Z.of_nat (S (S N))) * err)
        with (inject_Z (Z.of_nat (S N)) * err + err)
        by (rewrite Hsn; ring).
      lra.
Qed.

(* ========================================================================= *)
(*  PART III: DIRICHLET ETA CAUCHY PROCESS ACROSS Re(s) = p/q > 0            *)
(* ========================================================================= *)

Definition eta_stage_prec (N : nat) : nat := (2 * N + 4)%nat.

(** Stage-m precision, stage-N truncation of eta(p/q). *)
Definition eta_approx (p q m N : nat) : Q :=
  alt_partial (fun j => eta_weight p q m (S j)) N.

(** Diagonal Dirichlet eta process over Q for rational sigma = p/q > 0. *)
Definition eta_real_process (p q : nat) (N : nat) : Q :=
  eta_approx p q (eta_stage_prec N) N.

Lemma sq_le_2pow_2N4 : forall N : nat,
  (S N * S N <= 2 ^ eta_stage_prec N)%nat.
Proof.
  induction N as [|N IH].
  - unfold eta_stage_prec. simpl. lia.
  - unfold eta_stage_prec in *.
    replace (2 * S N + 4)%nat with (2 + (2 * N + 4))%nat by lia.
    rewrite Nat.pow_add_r. simpl (2 ^ 2)%nat.
    remember (2 ^ (2 * N + 4))%nat as P.
    assert (HP1 : (1 <= P)%nat) by (subst P; apply pow_ge_1; lia).
    nia.
Qed.

Lemma prec_jump_le_inv_succ : forall p q N m' : nat,
  (1 <= q)%nat -> (eta_stage_prec N <= m')%nat ->
  Qabs (eta_approx p q m' N - eta_approx p q (eta_stage_prec N) N) <= inv_succ N.
Proof.
  intros p q N m' Hq Hm'.
  unfold eta_approx.
  pose proof (dyadic_denom_pos (eta_stage_prec N)) as Hden.
  apply Qle_trans with (inject_Z (Z.of_nat (S N)) * (/ dyadic_denom (eta_stage_prec N))).
  - apply alt_partial_pointwise_diff; [apply Qlt_le_weak, Qinv_lt_0_compat; exact Hden|].
    intros j _.
    destruct (eta_weight_precision_diff p q (S j) (eta_stage_prec N) m' Hq ltac:(lia) Hm')
      as [Hnn Hle].
    rewrite Qabs_Qminus, Qabs_pos by exact Hnn. exact Hle.
  - unfold inv_succ, dyadic_denom in *.
    pose proof (sq_le_2pow_2N4 N) as Hsq.
    assert (HSN_pos : 0 < inject_Z (Z.of_nat (S N))) by apply inject_Z_Sn_pos.
    apply (proj1 (Qmult_le_r _ _ (inject_Z (Z.of_nat (S N)) *
                                  inject_Z (Z.of_nat (2 ^ eta_stage_prec N)))
                    (Qmult_lt_0_compat _ _ HSN_pos Hden))).
    setoid_replace (inject_Z (Z.of_nat (S N)) *
                    / inject_Z (Z.of_nat (2 ^ eta_stage_prec N)) *
                    (inject_Z (Z.of_nat (S N)) *
                     inject_Z (Z.of_nat (2 ^ eta_stage_prec N))))
      with (inject_Z (Z.of_nat (S N)) * inject_Z (Z.of_nat (S N)))
      by (field; lra).
    setoid_replace (/ inject_Z (Z.of_nat (S N)) *
                    (inject_Z (Z.of_nat (S N)) *
                     inject_Z (Z.of_nat (2 ^ eta_stage_prec N))))
      with (inject_Z (Z.of_nat (2 ^ eta_stage_prec N)))
      by (field; lra).
    rewrite <- inject_Z_mult, <- Nat2Z.inj_mul, <- Zle_Qle.
    apply Nat2Z.inj_le. exact Hsq.
Qed.

Lemma root_lo_ge_of_pow_bound : forall p q n m K : nat,
  (1 <= p)%nat -> (1 <= q)%nat -> (K ^ q <= n)%nat ->
  inject_Z (Z.of_nat K) <= root_lo p q n m.
Proof.
  intros p q n m K Hp Hq HK.
  unfold root_lo.
  pose proof (dyadic_denom_pos m) as Hden.
  apply (proj1 (Qmult_le_r _ _ (dyadic_denom m) Hden)).
  setoid_replace (inject_Z (Z.of_nat (root_num p q n m)) / dyadic_denom m * dyadic_denom m)
    with (inject_Z (Z.of_nat (root_num p q n m))) by (field; lra).
  unfold dyadic_denom.
  rewrite <- inject_Z_mult, <- Nat2Z.inj_mul, <- Zle_Qle.
  apply Nat2Z.inj_le.
  unfold root_num.
  rewrite <- (int_qroot_exact_pow q (K * 2 ^ m) Hq).
  apply int_qroot_monotone; [exact Hq|].
  rewrite nat_mul_pow_distr, Nat.mul_comm.
  apply Nat.mul_le_mono_l.
  apply Nat.le_trans with n; [exact HK | apply nat_le_pow_pos; exact Hp].
Qed.

(** Explicit modulus of convergence for eta(p/q). *)
Definition eta_modulus (q : nat) (eps : Q) : nat :=
  ((2 * S (Pos.to_nat (Qden eps))) ^ q)%nat.

Theorem eta_real_process_cauchy_explicit : forall p q : nat,
  (1 <= p)%nat -> (1 <= q)%nat ->
  forall eps : Q, 0 < eps ->
    forall N1 N2 : nat,
      (eta_modulus q eps <= N1)%nat ->
      (eta_modulus q eps <= N2)%nat ->
      Qabs (eta_real_process p q N1 - eta_real_process p q N2) < eps.
Proof.
  intros p q Hp Hq eps Heps N1 N2 HN1 HN2.
  set (K := (2 * S (Pos.to_nat (Qden eps)))%nat).
  assert (HK_pos_nat : (2 <= K)%nat) by (unfold K; lia).
  assert (HK_pos : 0 < inject_Z (Z.of_nat K))
    by (unfold Qlt, inject_Z; simpl; lia).
  assert (HinvK_lt : / inject_Z (Z.of_nat K) < eps * (1 # 2)).
  { apply (proj1 (Qmult_lt_r _ _ (inject_Z (Z.of_nat K)) HK_pos)).
    setoid_replace (/ inject_Z (Z.of_nat K) * inject_Z (Z.of_nat K))
      with 1 by (field; lra).
    unfold K. clear K HK_pos_nat HK_pos HN1 HN2.
    destruct eps as [ep eq].
    assert (Hep : (1 <= ep)%Z) by (unfold Qlt in Heps; simpl in Heps; lia).
    unfold Qlt, Qmult, inject_Z. cbn [Qnum Qden].
    pose proof (positive_nat_Z eq) as HeqZ.
    nia. }
  assert (Hord : forall A B : nat,
            (eta_modulus q eps <= A)%nat -> (A <= B)%nat ->
            Qabs (eta_real_process p q B - eta_real_process p q A) < eps).
  { intros A B HA HAB.
    unfold eta_real_process.
    set (mB := eta_stage_prec B).
    assert (HmAB : (eta_stage_prec A <= mB)%nat)
      by (unfold mB, eta_stage_prec; lia).
    assert (Hdecomp : eta_approx p q mB B - eta_approx p q (eta_stage_prec A) A ==
                      (eta_approx p q mB B - eta_approx p q mB A) +
                      (eta_approx p q mB A - eta_approx p q (eta_stage_prec A) A))
      by ring.
    rewrite (Qabs_wd _ _ Hdecomp).
    apply Qle_lt_trans with (Qabs (eta_approx p q mB B - eta_approx p q mB A) +
                             Qabs (eta_approx p q mB A - eta_approx p q (eta_stage_prec A) A)).
    - apply Qabs_triangle.
    - (* Term 1: Leibniz tail at fixed precision mB *)
      assert (Htail : Qabs (eta_approx p q mB B - eta_approx p q mB A) <=
                      / inject_Z (Z.of_nat K)).
      { unfold eta_approx.
        replace B with (A + (B - A))%nat at 1 by lia.
        apply Qle_trans with (eta_weight p q mB (S (S A))).
        - apply (alt_partial_tail_bound (fun j => eta_weight p q mB (S j)) A (B - A)).
          + intro i. apply Qlt_le_weak, eta_weight_pos; [exact Hq | lia].
          + intro i. apply eta_weight_antitone_n; [exact Hq | lia | lia].
        - unfold eta_weight.
          apply Qinv_le_compat; [exact HK_pos|].
          apply root_lo_ge_of_pow_bound; [exact Hp | exact Hq |].
          unfold eta_modulus in HA. fold K in HA. lia. }
      (* Term 2: Precision jump from eta_stage_prec A to mB *)
      assert (Hjump : Qabs (eta_approx p q mB A - eta_approx p q (eta_stage_prec A) A) <=
                      / inject_Z (Z.of_nat K)).
      { apply Qle_trans with (inv_succ A).
        - apply prec_jump_le_inv_succ; [exact Hq | exact HmAB].
        - unfold inv_succ. apply Qinv_le_compat; [exact HK_pos|].
          rewrite <- Zle_Qle. apply Nat2Z.inj_le.
          unfold eta_modulus in HA. fold K in HA.
          pose proof (nat_le_pow_pos K q Hq). lia. }
      lra. }
  destruct (Nat.le_ge_cases N1 N2) as [H12 | H21].
  - rewrite Qabs_Qminus. apply Hord; assumption.
  - apply Hord; assumption.
Qed.

(** *** CONSTRUCTIVE CAUCHY CONVERGENCE OF eta(p/q) FOR ALL p/q > 0 *** *)
Theorem eta_real_process_cauchy : forall p q : nat,
  (1 <= p)%nat -> (1 <= q)%nat -> is_cauchy (eta_real_process p q).
Proof.
  intros p q Hp Hq eps Heps.
  exists (eta_modulus q eps).
  intros N1 N2 HN1 HN2.
  apply eta_real_process_cauchy_explicit; assumption.
Qed.

Definition eta_real (p q : nat) (Hp : (1 <= p)%nat) (Hq : (1 <= q)%nat) : CauchySeq :=
  mkCauchy (eta_real_process p q) (eta_real_process_cauchy p q Hp Hq).

(* ========================================================================= *)
(*  PART IV: EXACT ALGEBRAIC BRIDGE AT INTEGERS k >= 2: eta(k) ~~ (1-2^(1-k))*zeta(k) *)
(* ========================================================================= *)

Lemma Qdiv_pos : forall a b : Q, 0 < a -> 0 < b -> 0 < a / b.
Proof.
  intros a b Ha Hb. unfold Qdiv.
  apply Qmult_lt_0_compat; [exact Ha | apply Qinv_lt_0_compat; exact Hb].
Qed.

Lemma cauchy_scale_is_cauchy : forall (c : Q) (a : CauchySeq),
  is_cauchy (fun n => c * cs_seq a n).
Proof.
  intros c a eps Heps.
  destruct (cs_cauchy a (eps / (Qabs c + 1))
              ltac:(apply Qdiv_pos; [exact Heps | pose proof (Qabs_nonneg c); lra]))
    as [N HN].
  exists N. intros m n Hm Hn.
  assert (Hdiff : c * cs_seq a m - c * cs_seq a n == c * (cs_seq a m - cs_seq a n)) by ring.
  rewrite (Qabs_wd _ _ Hdiff), Qabs_Qmult.
  pose proof (HN m n Hm Hn) as Hmn.
  pose proof (Qabs_nonneg c) as Hc0.
  pose proof (Qabs_nonneg (cs_seq a m - cs_seq a n)) as Hd0.
  apply Qle_lt_trans with ((Qabs c + 1) * Qabs (cs_seq a m - cs_seq a n)).
  - apply Qmult_le_compat_r; lra.
  - assert (Hmul : (Qabs c + 1) * (eps / (Qabs c + 1)) == eps) by (field; lra).
    rewrite <- Hmul.
    rewrite (Qmult_comm (Qabs c + 1) (Qabs (cs_seq a m - cs_seq a n))).
    rewrite (Qmult_comm (Qabs c + 1) (eps / (Qabs c + 1))).
    apply Qmult_lt_compat_r; [lra | exact Hmn].
Qed.

Definition cauchy_scale (c : Q) (a : CauchySeq) : CauchySeq :=
  mkCauchy (fun n => c * cs_seq a n) (cauchy_scale_is_cauchy c a).

Lemma alt_partial_ext : forall (a b : nat -> Q) (N : nat),
  (forall j, a j == b j) -> alt_partial a N == alt_partial b N.
Proof.
  intros a b N Hext. induction N as [|N IH]; cbn [alt_partial].
  - apply Hext.
  - rewrite IH, (Hext (S N)). reflexivity.
Qed.

Lemma eta_integer_stage_exact : forall k N : nat,
  eta_real_process k 1 N == alt_partial (zeta_term k) N.
Proof.
  intros k N. unfold eta_real_process, eta_approx.
  apply alt_partial_ext. intro j.
  unfold eta_weight, zeta_term.
  rewrite root_lo_q1_exact. reflexivity.
Qed.

Lemma nat_power_even_succ : forall k i : nat,
  (1 <= k)%nat ->
  2 * / nat_power (2 * S i) k == (/ nat_power 2 (k - 1)) * (/ nat_power (S i) k).
Proof.
  intros k i Hk.
  unfold nat_power.
  replace (Z.of_nat (2 * S i)) with (2 * Z.of_nat (S i))%Z by lia.
  rewrite inject_Z_mult, Qpow_mul_distr.
  destruct k as [|k']; [lia|].
  replace (S k' - 1)%nat with k' by lia.
  change (Z.of_nat 2) with 2%Z.
  change (inject_Z 2) with 2.
  change (Qpow 2 (S k')) with (2 * Qpow 2 k').
  assert (H2 : 0 < Qpow 2 k') by (apply Qpow_pos; lra).
  assert (Hi : 0 < Qpow (inject_Z (Z.of_nat (S i))) (S k'))
    by (apply Qpow_pos, inject_Z_Sn_pos).
  field. split; lra.
Qed.

Lemma alt_zeta_odd_identity : forall k M : nat,
  (1 <= k)%nat ->
  alt_partial (zeta_term k) (2 * M + 1) ==
  zeta_partial k (2 * M + 1) - (/ nat_power 2 (k - 1)) * zeta_partial k M.
Proof.
  intros k M Hk. unfold zeta_partial.
  induction M as [|M IH].
  - simpl (2 * 0 + 1)%nat. cbn [alt_partial partial_sum].
    change (alt_sign 1) with (-1). unfold zeta_term.
    pose proof (nat_power_even_succ k 0 Hk) as Hev.
    simpl (2 * 1)%nat in Hev.
    lra.
  - replace (2 * S M + 1)%nat with (S (S (2 * M + 1))) by lia.
    cbn [alt_partial partial_sum].
    rewrite IH.
    assert (Heven_s : alt_sign (S (2 * M + 1)) == 1).
    { unfold alt_sign.
      replace (S (2 * M + 1)) with (2 * S M)%nat by lia.
      rewrite Nat.even_mul. simpl. reflexivity. }
    assert (Hodd_s : alt_sign (S (S (2 * M + 1))) == -1).
    { rewrite alt_sign_succ, Heven_s. lra. }
    rewrite Heven_s, Hodd_s.
    assert (Hev_term : 2 * zeta_term k (S (S (2 * M + 1))) ==
                       (/ nat_power 2 (k - 1)) * zeta_term k (S M)).
    { unfold zeta_term.
      replace (S (S (S (2 * M + 1)))) with (2 * S (S M))%nat by lia.
      apply nat_power_even_succ. exact Hk. }
    lra.
Qed.

(** *** EXACT INTEGER BRIDGE: eta(k) ~~ (1 - 2^(1-k)) * zeta(k) FOR ALL k >= 2 *** *)
Theorem eta_integer_eq_factor_zeta : forall (k : nat) (Hk : (2 <= k)%nat),
  cauchy_equiv (eta_real k 1 ltac:(lia) (le_n 1))
               (cauchy_scale (1 - / nat_power 2 (k - 1)) (zeta_real k Hk)).
Proof.
  intros k Hk eps Heps.
  set (N0 := (2 * S (zeta_modulus (eps * (1 # 4))))%nat).
  exists N0.
  intros n Hn. cbn [cs_seq eta_real cauchy_scale zeta_real]. unfold zeta_process.
  setoid_rewrite eta_integer_stage_exact.
  (* Compare stage n to an odd stage 2*M + 1 with M = n / 2 *)
  set (M := (n / 2)%nat).
  assert (HM_ge : (zeta_modulus (eps * (1 # 4)) <= M)%nat).
  { unfold M, N0 in *.
    pose proof (Nat.div_mod n 2 ltac:(lia)).
    pose proof (Nat.mod_upper_bound n 2 ltac:(lia)).
    lia. }
  assert (Hn_rel : (n = 2 * M \/ n = 2 * M + 1)%nat).
  { unfold M.
    pose proof (Nat.div_mod n 2 ltac:(lia)).
    pose proof (Nat.mod_upper_bound n 2 ltac:(lia)).
    lia. }
  assert (Heps4 : 0 < eps * (1 # 4)) by lra.
  pose proof (inv_succ_modulus_lt (eps * (1 # 4)) Heps4) as Hmod_lt.
  (* 1. |alt_partial n - alt_partial (2*M+1)| < eps/4 *)
  assert (Hstep1 : Qabs (alt_partial (zeta_term k) n -
                         alt_partial (zeta_term k) (2 * M + 1)) < eps * (1 # 4)).
  { destruct Hn_rel as [En | En]; rewrite En.
    - replace (2 * M + 1)%nat with (S (2 * M)) by lia.
      cbn [alt_partial].
      setoid_replace (alt_partial (zeta_term k) (2 * M) -
                      (alt_partial (zeta_term k) (2 * M) +
                       alt_sign (S (2 * M)) * zeta_term k (S (2 * M))))
        with (- (alt_sign (S (2 * M)) * zeta_term k (S (2 * M)))) by ring.
      rewrite Qabs_opp, Qabs_Qmult, alt_sign_abs, Qmult_1_l.
      rewrite Qabs_pos by apply zeta_term_nonneg.
      apply Qle_lt_trans with (inv_succ M).
      + apply Qle_trans with (zeta_term 1 (S (2 * M))).
        * apply zeta_term_k_monotone. lia.
        * rewrite harmonic_term_eq. unfold inv_succ.
          apply Qinv_le_compat; [apply inject_Z_Sn_pos | rewrite <- Zle_Qle; lia].
      + apply Qle_lt_trans with (inv_succ (zeta_modulus (eps * (1 # 4))));
          [apply inv_succ_antitone; exact HM_ge | exact Hmod_lt].
    - setoid_replace (alt_partial (zeta_term k) (2 * M + 1) -
                      alt_partial (zeta_term k) (2 * M + 1)) with 0 by ring.
      rewrite Qabs_pos; lra. }
  (* 2. Use alt_zeta_odd_identity at 2*M + 1 *)
  setoid_rewrite (alt_zeta_odd_identity k M ltac:(lia)) in Hstep1.
  (* 3. Bound |zeta_partial (2M+1) - zeta_partial n| and |zeta_partial M - zeta_partial n| *)
  assert (Hz1 : Qabs (zeta_partial k (2 * M + 1) - zeta_partial k n) < eps * (1 # 4)).
  { apply zeta_process_cauchy_explicit; [exact Hk | exact Heps4 | lia | lia]. }
  assert (Hz2 : Qabs (zeta_partial k M - zeta_partial k n) < eps * (1 # 4)).
  { apply zeta_process_cauchy_explicit; [exact Hk | exact Heps4 | exact HM_ge | lia]. }
  assert (Hc_bound : 0 <= / nat_power 2 (k - 1) /\ / nat_power 2 (k - 1) <= 1).
  { split.
    - apply Qlt_le_weak, Qinv_lt_0_compat.
      unfold nat_power. change (inject_Z (Z.of_nat 2)) with 2.
      apply Qpow_pos. lra.
    - setoid_replace 1 with (/ 1) by field.
      apply Qinv_le_compat; [lra|].
      pose proof (nat_power_Sn_ge_1 1 (k - 1)). lra. }
  assert (Hz2_scaled : Qabs ((/ nat_power 2 (k - 1)) * (zeta_partial k n - zeta_partial k M)) <=
                       Qabs (zeta_partial k M - zeta_partial k n)).
  { rewrite Qabs_Qmult, (Qabs_Qminus (zeta_partial k n) (zeta_partial k M)).
    rewrite (Qabs_pos (/ nat_power 2 (k - 1))) by apply Hc_bound.
    setoid_replace (Qabs (zeta_partial k M - zeta_partial k n))
      with (1 * Qabs (zeta_partial k M - zeta_partial k n)) at 2 by ring.
    apply Qmult_le_compat_r; [apply Hc_bound | apply Qabs_nonneg]. }
  assert (Hdecomp :
    alt_partial (zeta_term k) n - (1 - / nat_power 2 (k - 1)) * zeta_partial k n ==
    (alt_partial (zeta_term k) n -
     (zeta_partial k (2 * M + 1) - (/ nat_power 2 (k - 1)) * zeta_partial k M)) +
    ((zeta_partial k (2 * M + 1) - zeta_partial k n) +
     (/ nat_power 2 (k - 1)) * (zeta_partial k n - zeta_partial k M)))
    by ring.
  rewrite (Qabs_wd _ _ Hdecomp).
  apply Qle_lt_trans with
    (Qabs (alt_partial (zeta_term k) n -
           (zeta_partial k (2 * M + 1) - (/ nat_power 2 (k - 1)) * zeta_partial k M)) +
     Qabs ((zeta_partial k (2 * M + 1) - zeta_partial k n) +
           (/ nat_power 2 (k - 1)) * (zeta_partial k n - zeta_partial k M))).
  - apply Qabs_triangle.
  - assert (Htri2 :
      Qabs ((zeta_partial k (2 * M + 1) - zeta_partial k n) +
            (/ nat_power 2 (k - 1)) * (zeta_partial k n - zeta_partial k M)) <=
      Qabs (zeta_partial k (2 * M + 1) - zeta_partial k n) +
      Qabs ((/ nat_power 2 (k - 1)) * (zeta_partial k n - zeta_partial k M)))
      by apply Qabs_triangle.
    lra.
Qed.

(* ========================================================================= *)
(*  PART V: STRICT POSITIVITY OF eta(p/q) & ABSENCE OF REAL ZEROS ON (0,1)   *)
(* ========================================================================= *)

(** Elementary binomial upper bound: (1 + x)^q <= 1 + (2^q - 1)*x for 0 <= x <= 1. *)
Lemma one_plus_x_pow_le : forall (x : Q) (q : nat),
  0 <= x -> x <= 1 ->
  Qpow (1 + x) q <= 1 + inject_Z (Z.of_nat (2 ^ q - 1)) * x.
Proof.
  intros x q Hx0 Hx1. induction q as [|q IH].
  - simpl. change (inject_Z 0) with 0. lra.
  - simpl Qpow.
    assert (Hmul : (1 + x) * Qpow (1 + x) q <=
                   (1 + x) * (1 + inject_Z (Z.of_nat (2 ^ q - 1)) * x)).
    { rewrite (Qmult_comm (1 + x) (Qpow (1 + x) q)).
      rewrite (Qmult_comm (1 + x) (1 + inject_Z (Z.of_nat (2 ^ q - 1)) * x)).
      apply Qmult_le_compat_r; [exact IH | lra]. }
    assert (Hx2 : x * x <= x)
      by (setoid_replace x with (x * 1) at 3 by ring;
          rewrite (Qmult_comm x 1); apply Qmult_le_compat_r; lra).
    assert (Hc_nn : 0 <= inject_Z (Z.of_nat (2 ^ q - 1)))
      by (unfold Qle, inject_Z; simpl; lia).
    assert (Hcx2 : inject_Z (Z.of_nat (2 ^ q - 1)) * (x * x) <=
                   inject_Z (Z.of_nat (2 ^ q - 1)) * x).
    { rewrite (Qmult_comm (inject_Z (Z.of_nat (2 ^ q - 1))) (x * x)).
      rewrite (Qmult_comm (inject_Z (Z.of_nat (2 ^ q - 1))) x).
      apply Qmult_le_compat_r; [exact Hx2 | exact Hc_nn]. }
    assert (H2q : (1 <= 2 ^ q)%nat) by (apply pow_ge_1; lia).
    assert (Hcoeff : 1 + 2 * inject_Z (Z.of_nat (2 ^ q - 1)) ==
                     inject_Z (Z.of_nat (2 ^ S q - 1))).
    { change (2 ^ S q)%nat with (2 * 2 ^ q)%nat.
      remember (2 ^ q)%nat as P.
      replace (2 * P - 1)%nat with (1 + 2 * (P - 1))%nat by lia.
      rewrite Nat2Z.inj_add, Nat2Z.inj_mul, inject_Z_plus, inject_Z_mult.
      change (inject_Z (Z.of_nat 1)) with 1.
      change (inject_Z (Z.of_nat 2)) with 2.
      ring. }
    setoid_replace ((1 + x) * (1 + inject_Z (Z.of_nat (2 ^ q - 1)) * x))
      with (1 + x + inject_Z (Z.of_nat (2 ^ q - 1)) * x +
            inject_Z (Z.of_nat (2 ^ q - 1)) * (x * x)) in Hmul by ring.
    setoid_replace (inject_Z (Z.of_nat (2 ^ S q - 1)) * x)
      with (x + inject_Z (Z.of_nat (2 ^ q - 1)) * x +
            inject_Z (Z.of_nat (2 ^ q - 1)) * x)
      by (rewrite <- Hcoeff; ring).
    lra.
Qed.

(** Key root separation at n = 2: for p >= 1, q >= 1, m >= q, root_lo p q 2 m >= 1 + 2^-q. *)
Lemma root_lo_2_ge_one_plus_2pow : forall p q m : nat,
  (1 <= p)%nat -> (1 <= q)%nat -> (q <= m)%nat ->
  1 + / dyadic_denom q <= root_lo p q 2 m.
Proof.
  intros p q m Hp Hq Hqm.
  pose proof (dyadic_denom_pos q) as Hdq.
  pose proof (dyadic_denom_pos m) as Hdm.
  (* Candidate integer k_cand = 2^m + 2^(m - q) *)
  set (k_cand := (2 ^ m + 2 ^ (m - q))%nat).
  assert (Hcand_Q : inject_Z (Z.of_nat k_cand) / dyadic_denom m == 1 + / dyadic_denom q).
  { unfold k_cand, dyadic_denom.
    rewrite Nat2Z.inj_add, inject_Z_plus.
    assert (H2m : inject_Z (Z.of_nat (2 ^ m)) ==
                  inject_Z (Z.of_nat (2 ^ (m - q))) * inject_Z (Z.of_nat (2 ^ q))).
    { replace m with ((m - q) + q)%nat at 1 by lia.
      rewrite Nat.pow_add_r, Nat2Z.inj_mul, inject_Z_mult. reflexivity. }
    rewrite H2m.
    assert (H1 : 0 < inject_Z (Z.of_nat (2 ^ (m - q)))).
    { assert (Hp1 : (1 <= 2 ^ (m - q))%nat) by (apply pow_ge_1; lia).
      remember (2 ^ (m - q))%nat as P. unfold Qlt, inject_Z; simpl; lia. }
    unfold dyadic_denom in Hdq.
    field. split; lra. }
  assert (Hcand_pow_lt2 : Qpow (1 + / dyadic_denom q) q < 2).
  { assert (Hx0 : 0 <= / dyadic_denom q) by (apply Qlt_le_weak, Qinv_lt_0_compat; exact Hdq).
    assert (Hx1 : / dyadic_denom q <= 1).
    { setoid_replace 1 with (/ 1) by field.
      apply Qinv_le_compat; [lra|].
      unfold dyadic_denom.
      assert (H2q : (2 <= 2 ^ q)%nat) by (apply pow_ge_2; lia).
      remember (2 ^ q)%nat as P. unfold Qle, inject_Z; simpl; lia. }
    apply Qle_lt_trans with (1 + inject_Z (Z.of_nat (2 ^ q - 1)) * (/ dyadic_denom q)).
    - apply one_plus_x_pow_le; assumption.
    - unfold dyadic_denom.
      assert (H2q : (1 <= 2 ^ q)%nat) by (apply pow_ge_1; lia).
      assert (Hsub : inject_Z (Z.of_nat (2 ^ q - 1)) ==
                     inject_Z (Z.of_nat (2 ^ q)) - 1).
      { remember (2 ^ q)%nat as P.
        assert (HP : P = S (P - 1)) by lia.
        rewrite HP at 2. rewrite Nat2Z.inj_succ.
        unfold Qeq, inject_Z, Qminus, Qplus, Qopp; simpl; lia. }
      rewrite Hsub.
      setoid_replace (1 + (inject_Z (Z.of_nat (2 ^ q)) - 1) *
                          / inject_Z (Z.of_nat (2 ^ q)))
        with (2 - / inject_Z (Z.of_nat (2 ^ q)))
        by (unfold dyadic_denom in Hdq; field; lra).
      assert (Hinv_pos : 0 < / inject_Z (Z.of_nat (2 ^ q)))
        by (apply Qinv_lt_0_compat; exact Hdq).
      lra. }
  assert (Hcand_nat : (k_cand ^ q <= (2 ^ m) ^ q * 2 ^ p)%nat).
  { assert (Hpow_eq : Qpow (inject_Z (Z.of_nat k_cand) / dyadic_denom m) q ==
                      inject_Z (Z.of_nat (k_cand ^ q)) / inject_Z (Z.of_nat ((2 ^ m) ^ q))).
    { rewrite Qpow_div_pos by exact Hdm.
      unfold dyadic_denom. rewrite !Qpow_inject_Z_nat. reflexivity. }
    rewrite (Qpow_wd _ _ q Hcand_Q) in Hpow_eq.
    assert (Hlt_2p : inject_Z (Z.of_nat (k_cand ^ q)) / inject_Z (Z.of_nat ((2 ^ m) ^ q)) <
                     inject_Z (Z.of_nat (2 ^ p))).
    { rewrite <- Hpow_eq.
      apply Qlt_le_trans with 2; [exact Hcand_pow_lt2|].
      assert (H2p : (2 <= 2 ^ p)%nat) by (apply pow_ge_2; lia).
      remember (2 ^ p)%nat as P. unfold Qle, inject_Z; simpl; lia. }
    assert (Hdmq : 0 < inject_Z (Z.of_nat ((2 ^ m) ^ q))).
    { rewrite <- Qpow_inject_Z_nat. apply Qpow_pos. exact Hdm. }
    apply (proj2 (Qmult_lt_r _ _ (inject_Z (Z.of_nat ((2 ^ m) ^ q))) Hdmq)) in Hlt_2p.
    setoid_replace (inject_Z (Z.of_nat (k_cand ^ q)) /
                    inject_Z (Z.of_nat ((2 ^ m) ^ q)) *
                    inject_Z (Z.of_nat ((2 ^ m) ^ q)))
      with (inject_Z (Z.of_nat (k_cand ^ q))) in Hlt_2p by (field; lra).
    rewrite <- inject_Z_mult, <- Nat2Z.inj_mul in Hlt_2p.
    unfold Qlt, inject_Z in Hlt_2p. simpl in Hlt_2p. rewrite !Z.mul_1_r in Hlt_2p.
    apply Nat2Z.inj_lt in Hlt_2p. rewrite Nat.mul_comm. lia. }
  assert (Hk_le : (k_cand <= root_num p q 2 m)%nat).
  { unfold root_num.
    rewrite <- (int_qroot_exact_pow q k_cand Hq).
    apply int_qroot_monotone; [exact Hq | exact Hcand_nat]. }
  rewrite <- Hcand_Q.
  unfold root_lo, Qdiv.
  apply Qmult_le_compat_r; [| apply Qlt_le_weak, Qinv_lt_0_compat; exact Hdm].
  rewrite <- Zle_Qle. apply Nat2Z.inj_le. exact Hk_le.
Qed.

(** Explicit uniform stage lower bound: eta(p/q)_N >= 1 / (2^q + 1) for all N >= q. *)
Theorem eta_stage_lower_bound : forall p q N : nat,
  (1 <= p)%nat -> (1 <= q)%nat -> (q <= N)%nat ->
  / (dyadic_denom q + 1) <= eta_real_process p q N.
Proof.
  intros p q N Hp Hq HqN.
  unfold eta_real_process, eta_approx.
  apply Qle_trans with (eta_weight p q (eta_stage_prec N) 1 -
                        eta_weight p q (eta_stage_prec N) 2).
  - rewrite (eta_weight_at_1 p q (eta_stage_prec N) Hq).
    unfold eta_weight.
    pose proof (dyadic_denom_pos q) as Hdq.
    pose proof (Qinv_lt_0_compat (dyadic_denom q) Hdq) as Hinv_q.
    pose proof (root_lo_2_ge_one_plus_2pow p q (eta_stage_prec N) Hp Hq
                  ltac:(unfold eta_stage_prec; lia)) as Hr2.
    assert (Hinv : / root_lo p q 2 (eta_stage_prec N) <= / (1 + / dyadic_denom q))
      by (apply Qinv_le_compat; lra).
    assert (Halg : 1 - / (1 + / dyadic_denom q) == / (dyadic_denom q + 1))
      by (field; split; lra).
    lra.
  - apply (alt_partial_first_pair_lower (fun j => eta_weight p q (eta_stage_prec N) (S j)) N).
    + lia.
    + intro i. apply Qlt_le_weak, eta_weight_pos; [exact Hq | lia].
    + intro i. apply eta_weight_antitone_n; [exact Hq | lia | lia].
Qed.

(** *** STRICT POSITIVITY OF DIRICHLET ETA FOR ALL RATIONALS p/q > 0 *** *)
Theorem eta_strip_strictly_positive : forall (p q : nat) (Hp : (1 <= p)%nat) (Hq : (1 <= q)%nat),
  cauchy_pos (eta_real p q Hp Hq).
Proof.
  intros p q Hp Hq.
  pose proof (dyadic_denom_pos q) as Hdq.
  exists (/ (2 * (dyadic_denom q + 1))).
  split.
  - apply Qinv_lt_0_compat. lra.
  - exists q. intros N HN. cbn [cs_seq eta_real].
    pose proof (eta_stage_lower_bound p q N Hp Hq HN) as Hlo.
    assert (Hhalf : / (2 * (dyadic_denom q + 1)) < / (dyadic_denom q + 1)).
    { setoid_replace (/ (2 * (dyadic_denom q + 1)))
        with ((1 # 2) * / (dyadic_denom q + 1)) by (field; lra).
      assert (Hp1 : 0 < / (dyadic_denom q + 1)) by (apply Qinv_lt_0_compat; lra).
      lra. }
    lra.
Qed.

Corollary eta_never_zero : forall (p q : nat) (Hp : (1 <= p)%nat) (Hq : (1 <= q)%nat),
  ~ cauchy_equiv (eta_real p q Hp Hq) (cauchy_const 0).
Proof.
  intros p q Hp Hq. apply cauchy_pos_not_zero, eta_strip_strictly_positive.
Qed.

(** Continuation factor (1 - 2^(1 - p/q))^(-1) on the rational critical strip 0 < p < q. *)
Definition strip_inv_factor_seq (p q : nat) (N : nat) : Q :=
  / (1 - root_lo (q - p) q 2 (N + q)).

Lemma Qpow_le_mono_pos : forall (a b : Q) (q : nat),
  0 <= a -> a <= b -> Qpow a q <= Qpow b q.
Proof.
  intros a b q Ha Hab. induction q as [|q IH]; simpl; [lra|].
  assert (Hbq : 0 <= Qpow b q) by (apply Qpow_nonneg; lra).
  apply Qle_trans with (a * Qpow b q).
  - rewrite (Qmult_comm a (Qpow a q)), (Qmult_comm a (Qpow b q)).
    apply Qmult_le_compat_r; [exact IH | exact Ha].
  - apply Qmult_le_compat_r; [exact Hab | exact Hbq].
Qed.

Lemma strip_inv_factor_neg_bounds : forall p q N : nat,
  (1 <= p)%nat -> (p < q)%nat ->
  - dyadic_denom q <= strip_inv_factor_seq p q N /\
  strip_inv_factor_seq p q N <= - (1 # 2).
Proof.
  intros p q N Hp Hpq.
  unfold strip_inv_factor_seq.
  pose proof (dyadic_denom_pos q) as Hdq.
  set (r := root_lo (q - p) q 2 (N + q)).
  assert (Hr_lo : 1 + / dyadic_denom q <= r)
    by (unfold r; apply root_lo_2_ge_one_plus_2pow; lia).
  assert (Hr_hi : r <= 2).
  { destruct (root_bracket_spec (q - p) q 2 (N + q) ltac:(lia)) as [_ [Hpow _]].
    fold r in Hpow.
    destruct (Qlt_le_dec 2 r) as [Hbad | Hok]; [|exact Hok].
    exfalso.
    assert (Hlt_pow : nat_power 2 (q - p) < Qpow 2 q).
    { unfold nat_power.
      change (Qpow 2 q) with (Qpow (inject_Z (Z.of_nat 2)) q).
      rewrite !Qpow_inject_Z_nat.
      unfold Qlt, inject_Z; simpl; rewrite !Z.mul_1_r.
      apply Nat2Z.inj_lt, Nat.pow_lt_mono_r; lia. }
    pose proof (Qpow_le_mono_pos 2 r q ltac:(lra) (Qlt_le_weak _ _ Hbad)) as Hle_pow.
    lra. }
  assert (Hrm1 : / dyadic_denom q <= r - 1) by lra.
  assert (Hrm1_hi : r - 1 <= 1) by lra.
  assert (Hrm1_pos : 0 < r - 1)
    by (pose proof (Qinv_lt_0_compat (dyadic_denom q) Hdq); lra).
  assert (Hopp : / (1 - r) == - (/ (r - 1))) by (field; split; lra).
  rewrite Hopp.
  split.
  - assert (Hinv_hi : / (r - 1) <= dyadic_denom q).
    { setoid_replace (dyadic_denom q) with (/ (/ dyadic_denom q)) by (field; lra).
      apply Qinv_le_compat; [apply Qinv_lt_0_compat; exact Hdq | exact Hrm1]. }
    lra.
  - assert (Hinv_lo : (1 # 2) <= / (r - 1)).
    { apply Qle_trans with (/ 1); [change (/ 1) with 1; lra | apply Qinv_le_compat; lra]. }
    lra.
Qed.

Lemma strip_inv_factor_cauchy : forall p q : nat,
  (1 <= p)%nat -> (p < q)%nat -> is_cauchy (strip_inv_factor_seq p q).
Proof.
  intros p q Hp Hpq eps Heps.
  pose proof (dyadic_denom_pos q) as Hdq.
  (* |f(N2) - f(N1)| <= (dyadic_denom q)^2 * |r(N2) - r(N1)| <= dyadic_denom q * 2^(-N) *)
  set (M := (Pos.to_nat (Qden eps) * (2 ^ q) + 2)%nat).
  exists M. intros N1 N2 HN1 HN2.
  assert (Hord : forall A B : nat,
            (M <= A)%nat -> (A <= B)%nat ->
            Qabs (strip_inv_factor_seq p q B - strip_inv_factor_seq p q A) < eps).
  { intros A B HA HAB.
    unfold strip_inv_factor_seq.
    set (rA := root_lo (q - p) q 2 (A + q)).
    set (rB := root_lo (q - p) q 2 (B + q)).
    assert (HrA_lo : 1 + / dyadic_denom q <= rA)
      by (unfold rA; apply root_lo_2_ge_one_plus_2pow; lia).
    assert (HrB_lo : 1 + / dyadic_denom q <= rB)
      by (unfold rB; apply root_lo_2_ge_one_plus_2pow; lia).
    destruct (root_lo_refine_bounds (q - p) q 2 (A + q) (B + q) ltac:(lia) ltac:(lia))
      as [HrAB HrB_hi].
    destruct (root_bracket_spec (q - p) q 2 (A + q) ltac:(lia)) as [Hwidth _].
    fold rA rB in HrAB, HrB_hi. fold rA in Hwidth.
    assert (Hinv_pos : 0 < / dyadic_denom q) by (apply Qinv_lt_0_compat; exact Hdq).
    assert (Hdiff_eq : / (1 - rB) - / (1 - rA) ==
                       (rB - rA) * / ((rA - 1) * (rB - 1)))
      by (field; repeat split; lra).
    rewrite (Qabs_wd _ _ Hdiff_eq).
    assert (Hpos_num : 0 <= rB - rA) by lra.
    assert (Hpos_den : 0 < (rA - 1) * (rB - 1)) by (apply Qmult_lt_0_compat; lra).
    rewrite Qabs_Qmult, (Qabs_pos (rB - rA)) by exact Hpos_num.
    rewrite (Qabs_pos (/ ((rA - 1) * (rB - 1))))
      by (apply Qlt_le_weak, Qinv_lt_0_compat; exact Hpos_den).
    assert (Hden_lb : (/ dyadic_denom q) * (/ dyadic_denom q) <= (rA - 1) * (rB - 1)).
    { apply Qle_trans with ((/ dyadic_denom q) * (rB - 1)).
      - rewrite (Qmult_comm (/ dyadic_denom q) (rB - 1)).
        apply Qmult_le_compat_r; lra.
      - apply Qmult_le_compat_r; lra. }
    assert (Hinv_ub : / ((rA - 1) * (rB - 1)) <= dyadic_denom q * dyadic_denom q).
    { setoid_replace (dyadic_denom q * dyadic_denom q)
        with (/ ((/ dyadic_denom q) * (/ dyadic_denom q))) by (field; repeat split; lra).
      apply Qinv_le_compat; [apply Qmult_lt_0_compat; exact Hinv_pos | exact Hden_lb]. }
    assert (Hr_diff : rB - rA <= / (dyadic_denom A * dyadic_denom q)).
    { assert (Hdm_split : / dyadic_denom (A + q) == / (dyadic_denom A * dyadic_denom q))
        by (apply Qinv_comp; unfold dyadic_denom; rewrite Nat.pow_add_r, Nat2Z.inj_mul, inject_Z_mult; ring).
      rewrite Hdm_split in Hwidth. lra. }
    pose proof (dyadic_denom_pos A) as HdA.
    apply Qle_lt_trans with ((/ (dyadic_denom A * dyadic_denom q)) *
                             (dyadic_denom q * dyadic_denom q)).
    - apply Qle_trans with ((rB - rA) * (dyadic_denom q * dyadic_denom q)).
      + rewrite (Qmult_comm (rB - rA) (/ ((rA - 1) * (rB - 1)))).
        rewrite (Qmult_comm (rB - rA) (dyadic_denom q * dyadic_denom q)).
        apply Qmult_le_compat_r; [exact Hinv_ub | exact Hpos_num].
      + apply Qmult_le_compat_r; [exact Hr_diff | apply Qmult_le_0_compat; lra].
    - setoid_replace ((/ (dyadic_denom A * dyadic_denom q)) *
                      (dyadic_denom q * dyadic_denom q))
        with (dyadic_denom q / dyadic_denom A) by (field; split; lra).
      (* Show 2^q / 2^A < eps for A >= M = Qden(eps) * 2^q + 2 *)
      unfold M in HA. clear M HN1 HN2.
      destruct eps as [ep eq]. cbn [Qden] in HA.
      assert (Hep : (1 <= ep)%Z) by (unfold Qlt in Heps; simpl in Heps; lia).
      apply (proj1 (Qmult_lt_r _ _ (dyadic_denom A) HdA)).
      setoid_replace (dyadic_denom q / dyadic_denom A * dyadic_denom A)
        with (dyadic_denom q) by (field; lra).
      assert (H2u : forall u : nat, (u < 2 ^ u)%nat)
        by (induction u as [|u IHu]; simpl; [lia | remember (2 ^ u)%nat as P; lia]).
      assert (HA_gt : (Pos.to_nat eq * 2 ^ q < 2 ^ A)%nat).
      { pose proof (H2u A). lia. }
      unfold dyadic_denom, Qlt, Qmult, inject_Z. cbn [Qnum Qden].
      pose proof (positive_nat_Z eq) as HeqZ.
      remember (2 ^ q)%nat as Pq. remember (2 ^ A)%nat as PA.
      nia. }
  destruct (Nat.le_ge_cases N1 N2) as [H12 | H21].
  - rewrite Qabs_Qminus. apply Hord; assumption.
  - apply Hord; assumption.
Qed.

(** Product of two bounded Cauchy sequences. *)
Lemma cauchy_mul_bounded_is_cauchy : forall (a b : CauchySeq) (B : Q),
  0 < B ->
  (forall n, Qabs (cs_seq a n) <= B) ->
  (forall n, Qabs (cs_seq b n) <= B) ->
  is_cauchy (fun n => cs_seq a n * cs_seq b n).
Proof.
  intros a b B HB HaB HbB eps Heps.
  assert (HepsB : 0 < eps / (2 * B))
    by (apply Qdiv_pos; lra).
  destruct (cs_cauchy a (eps / (2 * B)) HepsB) as [Na HNa].
  destruct (cs_cauchy b (eps / (2 * B)) HepsB) as [Nb HNb].
  exists (Nat.max Na Nb). intros m n Hm Hn.
  assert (Hdecomp : cs_seq a m * cs_seq b m - cs_seq a n * cs_seq b n ==
                    cs_seq a m * (cs_seq b m - cs_seq b n) +
                    (cs_seq a m - cs_seq a n) * cs_seq b n) by ring.
  rewrite (Qabs_wd _ _ Hdecomp).
  apply Qle_lt_trans with (Qabs (cs_seq a m * (cs_seq b m - cs_seq b n)) +
                           Qabs ((cs_seq a m - cs_seq a n) * cs_seq b n)).
  - apply Qabs_triangle.
  - rewrite !Qabs_Qmult.
    pose proof (HNa m n ltac:(lia) ltac:(lia)) as Hda.
    pose proof (HNb m n ltac:(lia) ltac:(lia)) as Hdb.
    pose proof (HaB m) as Ham.
    pose proof (HbB n) as Hbn.
    pose proof (Qabs_nonneg (cs_seq b m - cs_seq b n)) as Hdb0.
    pose proof (Qabs_nonneg (cs_seq a m - cs_seq a n)) as Hda0.
    assert (Ht1 : Qabs (cs_seq a m) * Qabs (cs_seq b m - cs_seq b n) < B * (eps / (2 * B))).
    { apply Qle_lt_trans with (B * Qabs (cs_seq b m - cs_seq b n)).
      - apply Qmult_le_compat_r; [exact Ham | exact Hdb0].
      - rewrite (Qmult_comm B (Qabs (cs_seq b m - cs_seq b n))).
        rewrite (Qmult_comm B (eps / (2 * B))).
        apply Qmult_lt_compat_r; [exact HB | exact Hdb]. }
    assert (Ht2 : Qabs (cs_seq a m - cs_seq a n) * Qabs (cs_seq b n) < (eps / (2 * B)) * B).
    { apply Qle_lt_trans with (Qabs (cs_seq a m - cs_seq a n) * B).
      - rewrite (Qmult_comm (Qabs (cs_seq a m - cs_seq a n)) (Qabs (cs_seq b n))).
        rewrite (Qmult_comm (Qabs (cs_seq a m - cs_seq a n)) B).
        apply Qmult_le_compat_r; [exact Hbn | exact Hda0].
      - apply Qmult_lt_compat_r; [exact HB | exact Hda]. }
    assert (Hhalf1 : B * (eps / (2 * B)) == eps * (1 # 2)) by (field; lra).
    assert (Hhalf2 : (eps / (2 * B)) * B == eps * (1 # 2)) by (field; lra).
    lra.
Qed.

Lemma eta_real_abs_le_1 : forall p q N : nat,
  (1 <= q)%nat -> Qabs (eta_real_process p q N) <= 1.
Proof.
  intros p q N Hq.
  unfold eta_real_process, eta_approx.
  assert (Hblk : forall (f : nat -> Q) (M : nat), alt_partial f M == alt_block f M)
    by (intros f M; induction M as [|M IHM]; simpl; [reflexivity | rewrite IHM; reflexivity]).
  rewrite (Qabs_wd _ _ (Hblk _ N)).
  destruct (leibniz_alt_block_bounds (fun j => eta_weight p q (eta_stage_prec N) (S j)) N
              (fun i => Qlt_le_weak _ _ (eta_weight_pos p q (eta_stage_prec N) (S i) Hq ltac:(lia)))
              (fun i => eta_weight_antitone_n p q (eta_stage_prec N) (S i) (S (S i)) Hq ltac:(lia) ltac:(lia)))
    as [Hlo Hhi].
  rewrite Qabs_pos by exact Hlo.
  rewrite (eta_weight_at_1 p q (eta_stage_prec N) Hq) in Hhi.
  exact Hhi.
Qed.

Lemma zeta_strip_real_cauchy : forall p q : nat,
  (1 <= p)%nat -> (p < q)%nat ->
  is_cauchy (fun N => eta_real_process p q N * strip_inv_factor_seq p q N).
Proof.
  intros p q Hp Hpq.
  apply (cauchy_mul_bounded_is_cauchy
           (eta_real p q Hp ltac:(lia))
           (mkCauchy (strip_inv_factor_seq p q) (strip_inv_factor_cauchy p q Hp Hpq))
           (dyadic_denom q + 1)).
  - pose proof (dyadic_denom_pos q). lra.
  - intro n. cbn [cs_seq eta_real].
    pose proof (eta_real_abs_le_1 p q n ltac:(lia)).
    pose proof (dyadic_denom_pos q). lra.
  - intro n. cbn [cs_seq].
    destruct (strip_inv_factor_neg_bounds p q n Hp Hpq) as [Hlo Hhi].
    pose proof (dyadic_denom_pos q).
    rewrite Qabs_neg by lra. lra.
Qed.

(** Analytically continued real zeta(p/q) = eta(p/q) / (1 - 2^(1 - p/q)) on 0 < p/q < 1. *)
Definition zeta_strip_real (p q : nat) (Hp : (1 <= p)%nat) (Hpq : (p < q)%nat) : CauchySeq :=
  mkCauchy (fun N => eta_real_process p q N * strip_inv_factor_seq p q N)
           (zeta_strip_real_cauchy p q Hp Hpq).

(** *** STRICT NEGATIVITY OF CONTINUED ZETA ON THE RATIONAL CRITICAL STRIP (0,1) cap Q *** *)
Theorem zeta_strip_strictly_negative : forall (p q : nat) (Hp : (1 <= p)%nat) (Hpq : (p < q)%nat),
  cauchy_pos (cauchy_neg (zeta_strip_real p q Hp Hpq)).
Proof.
  intros p q Hp Hpq.
  pose proof (dyadic_denom_pos q) as Hdq.
  exists (/ (4 * (dyadic_denom q + 1))).
  split.
  - apply Qinv_lt_0_compat. lra.
  - exists q. intros N HN. cbn [cs_seq cauchy_neg zeta_strip_real].
    pose proof (eta_stage_lower_bound p q N Hp ltac:(lia) HN) as Heta.
    destruct (strip_inv_factor_neg_bounds p q N Hp Hpq) as [_ Hinv_hi].
    assert (Heta_pos : 0 < eta_real_process p q N).
    { apply Qlt_le_trans with (/ (dyadic_denom q + 1)); [|exact Heta].
      apply Qinv_lt_0_compat. lra. }
    assert (Hneg_prod : (1 # 2) * eta_real_process p q N <=
                        - (eta_real_process p q N * strip_inv_factor_seq p q N)).
    { setoid_replace (- (eta_real_process p q N * strip_inv_factor_seq p q N))
        with ((- strip_inv_factor_seq p q N) * eta_real_process p q N) by ring.
      apply Qmult_le_compat_r; lra. }
    assert (Hlb : (1 # 2) * (/ (dyadic_denom q + 1)) <= (1 # 2) * eta_real_process p q N).
    { rewrite (Qmult_comm (1 # 2) (/ (dyadic_denom q + 1))).
      rewrite (Qmult_comm (1 # 2) (eta_real_process p q N)).
      apply Qmult_le_compat_r; [exact Heta | lra]. }
    assert (Hquarter : / (4 * (dyadic_denom q + 1)) < (1 # 2) * (/ (dyadic_denom q + 1))).
    { setoid_replace (/ (4 * (dyadic_denom q + 1)))
        with ((1 # 4) * (/ (dyadic_denom q + 1))) by (field; lra).
      assert (Hp1 : 0 < / (dyadic_denom q + 1)) by (apply Qinv_lt_0_compat; lra).
      lra. }
    lra.
Qed.

(** *** NO ZERO OF THE CONTINUED VALUE AT RATIONAL POINTS OF (0,1) (0 AXIOMS) *** *)
Theorem zeta_strip_real_never_zero :
  forall (p q : nat) (Hp : (1 <= p)%nat) (Hpq : (p < q)%nat),
    ~ cauchy_equiv (zeta_strip_real p q Hp Hpq) (cauchy_const 0).
Proof.
  intros p q Hp Hpq Heq.
  apply (cauchy_pos_not_zero (cauchy_neg (zeta_strip_real p q Hp Hpq))).
  - apply zeta_strip_strictly_negative.
  - pose proof (cauchy_neg_compat _ _ Heq) as Hneg.
    apply cauchy_equiv_trans with (cauchy_neg (cauchy_const 0)); [exact Hneg|].
    intros eps Heps. exists 0%nat. intros n _. cbn [cs_seq cauchy_neg cauchy_const].
    setoid_replace (- 0 - 0) with 0 by ring.
    exact Heps.
Qed.

(* ========================================================================= *)
(*  PART VI: HONEST EVALUATOR-ZERO PREDICATE FOR RH_Forms.v                  *)
(* ========================================================================= *)

Definition rat_strip_const (p q : nat) : CauchyComplex :=
  cc_const (mkComplex (inject_Z (Z.of_nat p) / inject_Z (Z.of_nat q)) 0).

Lemma rat_strip_const_in_strip : forall p q : nat,
  (1 <= p)%nat -> (p < q)%nat -> in_strip_cauchy (rat_strip_const p q).
Proof.
  intros p q Hp Hpq. unfold rat_strip_const.
  apply strip_constant_in_predicate.
  - apply Qdiv_pos; (unfold Qlt, inject_Z; simpl; lia).
  - assert (Hq_pos : 0 < inject_Z (Z.of_nat q)) by (unfold Qlt, inject_Z; simpl; lia).
    apply (proj1 (Qmult_lt_r _ _ (inject_Z (Z.of_nat q)) Hq_pos)).
    setoid_replace (inject_Z (Z.of_nat p) / inject_Z (Z.of_nat q) * inject_Z (Z.of_nat q))
      with (inject_Z (Z.of_nat p)) by (field; lra).
    rewrite Qmult_1_l. unfold Qlt, inject_Z; simpl; rewrite !Z.mul_1_r; lia.
Qed.

(** Interface for any complex strip zeta evaluator agreeing with Dirichlet-eta
    analytic continuation along the rational real interval (0, 1) cap Q. *)
Record StripEvaluator := mkStripEvaluator {
  se_eval : CauchyComplex -> CauchyComplex;
  se_ext : forall z1 z2, cc_equiv z1 z2 -> cc_equiv (se_eval z1) (se_eval z2);
  se_agrees_on_real_rationals :
    forall (p q : nat) (Hp : (1 <= p)%nat) (Hpq : (p < q)%nat),
      cc_equiv (se_eval (rat_strip_const p q))
               (fun n => mkComplex (cs_seq (zeta_strip_real p q Hp Hpq) n) 0)
}.

(** Honest zero predicate associated with a StripEvaluator. *)
Definition is_zero_of_eval (E : StripEvaluator) (rho : CauchyComplex) : Prop :=
  in_strip_cauchy rho /\ cc_equiv (se_eval E rho) (cc_const (mkComplex 0 0)).

Theorem rh_forms_equiv_for_evaluator : forall E : StripEvaluator,
  (RH_zeros_of (is_zero_of_eval E) <-> RH_process_of (is_zero_of_eval E)) /\
  (RH_process_of (is_zero_of_eval E) <-> RH_fixed_of (is_zero_of_eval E)) /\
  (RH_zeros_of (is_zero_of_eval E) <-> RH_fixed_of (is_zero_of_eval E)).
Proof.
  intro E. apply RH_forms_equivalent.
Qed.

(** Every rational real point p/q in (0, 1) is excluded from is_zero_of_eval E. *)
Theorem rational_strip_constant_not_zero :
  forall (E : StripEvaluator) (p q : nat),
    (1 <= p)%nat -> (p < q)%nat ->
    ~ is_zero_of_eval E (rat_strip_const p q).
Proof.
  intros E p q Hp Hpq [_ Hz].
  apply (zeta_strip_real_never_zero p q Hp Hpq).
  intros eps Heps.
  pose proof (cc_equiv_trans _ _ _
                (cc_equiv_sym _ _ (se_agrees_on_real_rationals E p q Hp Hpq))
                Hz) as Hzero.
  destruct (Hzero eps Heps) as [N HN].
  exists N. intros n Hn.
  destruct (HN n Hn) as [Hre _].
  exact Hre.
Qed.

(** In particular, RH_Forms.quarter = 1/4 (which refuted RH_zeros_of in_strip_cauchy)
    is NEVER a zero of any honest StripEvaluator! *)
Theorem quarter_not_evaluator_zero : forall E : StripEvaluator,
  ~ is_zero_of_eval E quarter.
Proof.
  intros E [Hstrip Hz].
  assert (Hq_eq : cc_equiv quarter (rat_strip_const 1 4)).
  { intros eps Heps. exists 0%nat. intros n _.
    unfold quarter, rat_strip_const, cc_const. cbn [tc_re tc_im].
    split.
    - setoid_replace ((1 # 4) - inject_Z (Z.of_nat 1) / inject_Z (Z.of_nat 4))
        with 0 by (vm_compute; reflexivity).
      exact Heps.
    - setoid_replace (0 - 0) with 0 by ring.
      exact Heps. }
  apply (rational_strip_constant_not_zero E 1 4 ltac:(lia) ltac:(lia)).
  split.
  - apply rat_strip_const_in_strip; lia.
  - apply cc_equiv_trans with (se_eval E quarter); [|exact Hz].
    apply se_ext, cc_equiv_sym. exact Hq_eq.
Qed.

(** Similarly, half_const = 1/2 on the real axis is NOT a zero of zeta(1/2) < 0. *)
Corollary half_const_not_evaluator_zero : forall E : StripEvaluator,
  ~ is_zero_of_eval E half_const.
Proof.
  intros E [Hstrip Hz].
  assert (Hh_eq : cc_equiv half_const (rat_strip_const 1 2)).
  { intros eps Heps. exists 0%nat. intros n _.
    unfold half_const, rat_strip_const, cc_const. cbn [tc_re tc_im].
    split.
    - setoid_replace ((1 # 2) - inject_Z (Z.of_nat 1) / inject_Z (Z.of_nat 2))
        with 0 by (vm_compute; reflexivity).
      exact Heps.
    - setoid_replace (0 - 0) with 0 by ring.
      exact Heps. }
  apply (rational_strip_constant_not_zero E 1 2 ltac:(lia) ltac:(lia)).
  split.
  - apply rat_strip_const_in_strip; lia.
  - apply cc_equiv_trans with (se_eval E half_const); [|exact Hz].
    apply se_ext, cc_equiv_sym. exact Hh_eq.
Qed.

(** Capstone summary of DirichletEtaCriticalStrip. *)
Theorem dirichlet_eta_critical_strip_summary :
  (forall p q, (1 <= p)%nat -> (1 <= q)%nat -> is_cauchy (eta_real_process p q)) /\
  (forall k (Hk : (2 <= k)%nat),
     cauchy_equiv (eta_real k 1 ltac:(lia) (le_n 1))
                  (cauchy_scale (1 - / nat_power 2 (k - 1)) (zeta_real k Hk))) /\
  (forall p q (Hp : (1 <= p)%nat) (Hq : (1 <= q)%nat),
     cauchy_pos (eta_real p q Hp Hq)) /\
  (forall p q (Hp : (1 <= p)%nat) (Hpq : (p < q)%nat),
     cauchy_pos (cauchy_neg (zeta_strip_real p q Hp Hpq)) /\
     ~ cauchy_equiv (zeta_strip_real p q Hp Hpq) (cauchy_const 0)) /\
  (forall E : StripEvaluator, ~ is_zero_of_eval E quarter).
Proof.
  split; [exact eta_real_process_cauchy|].
  split; [exact eta_integer_eq_factor_zeta|].
  split; [exact eta_strip_strictly_positive|].
  split.
  - intros p q Hp Hpq. split; [apply zeta_strip_strictly_negative | apply zeta_strip_real_never_zero].
  - exact quarter_not_evaluator_zero.
Qed.
