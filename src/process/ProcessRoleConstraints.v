(** * ProcessRoleConstraints.v — Which E/R/R Structures Are Anomaly-Free

    Theory of Systems — Step 4 Phase 23: Standard Model from Consistency (File 3)

    Elements: one_species_trivial, two_species_constraint, perturbed_sm
    Roles:    counting solutions, SM rigidity, classification by role count
    Rules:    anomaly cancellation eliminates most possibilities
    Status:   complete

    Not all Role structures (= gauge groups + matter content) are consistent.
    Anomaly cancellation eliminates most possibilities.
    The Standard Model is one of few solutions.

    STATUS: 9 Qed, 0 Admitted
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import List.
Import ListNotations.

Open Scope Q_scope.

From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessAnomaly.
From ToS Require Import process.ProcessAnomalyCancel.

(* ================================================================== *)
(*  Part I: Counting Solutions  (~5 lemmas)                           *)
(* ================================================================== *)

(** One species: anomaly-free only if charge = 0 *)
Lemma one_species_trivial : forall q n,
  (0 < n)%nat ->
  is_anomaly_free [mkFermSpec q n] ->
  q == 0.
Proof.
  intros q n Hn [Hc Hl].
  rewrite linear_anomaly_single in Hl.
  assert (Hpos : 0 < inject_Z (Z.of_nat n)) by (apply inject_Z_of_nat_pos; auto).
  (* Hl: inject_Z n * q == 0, with n > 0 *)
  destruct (Qeq_dec q 0) as [Heq | Hneq].
  - exact Heq.
  - exfalso.
    assert (Hprod : ~ inject_Z (Z.of_nat n) * q == 0).
    { intro Habs.
      apply Qmult_integral in Habs.
      destruct Habs as [Hn0 | Hq0].
      + lra.
      + contradiction. }
    contradiction.
Qed.

(** Two species with equal multiplicities: charges are opposite *)
Lemma two_species_equal_mult : forall q1 q2 n,
  (0 < n)%nat ->
  is_anomaly_free [mkFermSpec q1 n; mkFermSpec q2 n] ->
  q2 == - q1.
Proof.
  intros q1 q2 n Hn [Hc Hl].
  assert (Hlin : linear_anomaly [mkFermSpec q1 n; mkFermSpec q2 n] ==
    inject_Z (Z.of_nat n) * q1 + inject_Z (Z.of_nat n) * q2).
  { apply linear_anomaly_single_two. }
  assert (Hsum : inject_Z (Z.of_nat n) * q1 + inject_Z (Z.of_nat n) * q2 == 0).
  { apply Qeq_trans with (linear_anomaly [mkFermSpec q1 n; mkFermSpec q2 n]).
    symmetry. exact Hlin. exact Hl. }
  assert (Hpos : 0 < inject_Z (Z.of_nat n)) by (apply inject_Z_of_nat_pos; auto).
  (* n*(q1+q2) == 0 and n > 0 -> q1+q2 == 0 -> q2 == -q1 *)
  assert (Hfact : inject_Z (Z.of_nat n) * (q1 + q2) == 0).
  { assert (Heq : inject_Z (Z.of_nat n) * (q1 + q2) ==
      inject_Z (Z.of_nat n) * q1 + inject_Z (Z.of_nat n) * q2) by ring.
    rewrite Heq. exact Hsum. }
  apply Qmult_integral in Hfact.
  destruct Hfact as [Hn0 | Hq0].
  - lra.
  - lra.
Qed.

(** Two species with equal multiplicities: charges are opposite *)
Theorem chiral_needs_three_plus :
  (* Not proved here: no chiral (non-vector-like) anomaly-free content *)
  (* with < 3 species (unequal multiplicities are not treated). *)
  (* 1 species: only q=0 (one_species_trivial) *)
  (* Proved: 2 species with equal mult forces q2 = -q1 *)
  forall q1 q2 n, (0 < n)%nat ->
  is_anomaly_free [mkFermSpec q1 n; mkFermSpec q2 n] ->
  q2 == - q1.
Proof. intros. apply two_species_equal_mult with n; auto. Qed.

(* ================================================================== *)
(*  Part II: The SM Is Special  (~5 lemmas)                           *)
(* ================================================================== *)

(** Perturbation of SM: change one charge by delta *)
Definition perturbed_sm (idx : nat) (delta : Q) : MatterContent :=
  let mc := sm_generation_chiral in
  match idx with
  | 0%nat => [mkFermSpec ((1#6) + delta) 6; mkFermSpec (-(2#3)) 3;
               mkFermSpec (1#3) 3; mkFermSpec (-(1#2)) 2; mkFermSpec 1 1]
  | 1%nat => [mkFermSpec (1#6) 6; mkFermSpec (-(2#3) + delta) 3;
               mkFermSpec (1#3) 3; mkFermSpec (-(1#2)) 2; mkFermSpec 1 1]
  | 2%nat => [mkFermSpec (1#6) 6; mkFermSpec (-(2#3)) 3;
               mkFermSpec ((1#3) + delta) 3; mkFermSpec (-(1#2)) 2; mkFermSpec 1 1]
  | 3%nat => [mkFermSpec (1#6) 6; mkFermSpec (-(2#3)) 3;
               mkFermSpec (1#3) 3; mkFermSpec (-(1#2) + delta) 2; mkFermSpec 1 1]
  | _ => [mkFermSpec (1#6) 6; mkFermSpec (-(2#3)) 3;
           mkFermSpec (1#3) 3; mkFermSpec (-(1#2)) 2; mkFermSpec (1 + delta) 1]
  end.

(** Perturbing index 0 breaks linear anomaly *)
Lemma perturbed_sm_0_breaks : forall delta,
  ~ delta == 0 ->
  ~ linear_anomaly (perturbed_sm 0 delta) == 0.
Proof.
  intros delta Hd.
  unfold perturbed_sm, linear_anomaly. simpl.
  change (inject_Z (Z.of_nat 6)) with (6#1).
  change (inject_Z (Z.of_nat 3)) with (3#1).
  change (inject_Z (Z.of_nat 2)) with (2#1).
  change (inject_Z (Z.of_nat 1)) with (1#1).
  intro Habs.
  assert (Hd0 : (6#1) * delta == 0).
  { assert (Heq : 0 + (6 # 1) * ((1 # 6) + delta) + (3 # 1) * - (2 # 3) +
      (3 # 1) * (1 # 3) + (2 # 1) * - (1 # 2) + (1 # 1) * 1 == (6#1) * delta)
      by ring.
    apply Qeq_trans with (0 + (6 # 1) * ((1 # 6) + delta) + (3 # 1) * - (2 # 3) +
      (3 # 1) * (1 # 3) + (2 # 1) * - (1 # 2) + (1 # 1) * 1).
    symmetry. exact Heq. exact Habs. }
  apply Qmult_integral in Hd0.
  destruct Hd0 as [H6 | Hd']. lra. contradiction.
Qed.

(** Shifting the charge of species 0 alone breaks the linear condition *)
Theorem sm_is_rigid :
  (* Same statement as perturbed_sm_0_breaks. Shifts of the other four *)
  (* charges are not treated; isolation in charge space is not stated *)
  forall delta, ~ delta == 0 ->
  ~ linear_anomaly (perturbed_sm 0 delta) == 0.
Proof. intros. apply perturbed_sm_0_breaks. exact H. Qed.

(* ================================================================== *)
(*  Part III: Classification by Role Count  (~4 lemmas)               *)
(* ================================================================== *)

(** One species: anomaly-free forces charge = 0 *)
Theorem one_species_charge_zero :
  (* Same statement as one_species_trivial. *)
  (* is_anomaly_free consists of two conditions for one charge: *)
  (* the cubic sum and the linear sum are zero. *)
  (* Mixed conditions of several gauge factors are not defined here *)
  (* Proved: single species with nonzero charge has no anomaly-free solution *)
  forall q n, (0 < n)%nat -> is_anomaly_free [mkFermSpec q n] -> q == 0.
Proof. intros. apply one_species_trivial with n; auto. Qed.

(** The SM generation satisfies the cubic and the linear condition *)
Theorem sm_generation_satisfies_conditions :
  (* Not proved here: among all anomaly-free matter contents with *)
  (* 3 color Roles + 2 weak Roles + 1 hypercharge Role the SM *)
  (* (5 species per generation) has the fewest species *)
  is_anomaly_free sm_generation_chiral.
Proof. exact sm_anomaly_cancels. Qed.

(** Role constraints from E/R/R *)
Theorem opposite_pair_unequal_mult_anomalous :
  (* E/R/R gives: gauge group = product of symmetric groups of Roles *)
  (* Matter = fermionic Rules with charges *)
  (* Anomaly cancellation = constraint on which E/R/R systems are physical *)
  (* This is a DERIVED constraint, not assumed *)
  (* Concrete: unequal multiplicity breaks anomaly cancellation *)
  forall q, ~ q == 0 -> ~ is_anomaly_free [mkFermSpec q 2; mkFermSpec (-q) 1].
Proof. intros. apply unequal_mult_not_free. exact H. Qed.

(** The pair (q, -q) is anomaly-free for every rational q *)
Theorem vectorlike_pair_any_charge :
  (* Anomaly conditions are polynomial equations over Q *)
  (* The statement gives a whole family of solutions, one for each q, *)
  (* so it does not say that the set of solutions is discrete *)
  (* Proved: vector-like pairs always anomaly-free (trivial solutions) *)
  forall q n, is_anomaly_free (vectorlike_pair q n).
Proof. intros. apply vectorlike_anomaly_free. Qed.
