(* OS2Closure.v — Close regularity True *)
(* June 2026 HONEST SCOPE: "Closure" = closing the repo's True-placeholder
   backlog with TOY specializations (zero-distribution temperedness, gap-ratio
   bounds, concrete Qpow decay).  The lattice-model OS2 — temperedness of
   the correlation at beta = 1, M = 0, j = 0, 1 — is gauge/FormalTempered.v
   (os2_formal_at_1), bridged in stdlib/GaugeOSClosure.v (gauge_os2_real). *)
From Stdlib Require Import QArith QArith_base QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
Open Scope Q_scope.

From ToS Require Import SeriesConvergence.
From ToS Require Import stdlib.ProcessDistribution.
From ToS Require Import gauge.CharacterTransfer.
From ToS Require Import gauge.GapRatio.

(* ================================================================== *)
(*  OS2 #1-2: three bounds on powers of 3/4 (no Schwartz class here)  *)
(* ================================================================== *)

(** Exponential decay at concrete values *)
Lemma os2_exp_decay_b1 : Qpow (3 # 4) 10 < 1 # 10.
Proof. unfold Qpow. unfold Qlt; simpl; lia. Qed.

Lemma os2_exp_decay_b1_20 : Qpow (3 # 4) 20 < 1 # 100.
Proof. unfold Qpow. unfold Qlt; simpl; lia. Qed.

(** Exponential beats polynomial: concrete instance *)
(** (3/4)^10 * 11 < 1 *)
Lemma os2_exp_beats_poly_concrete :
  Qpow (3 # 4) 10 * 11 < 1.
Proof. unfold Qpow. unfold Qlt; simpl; lia. Qed.

(* ================================================================== *)
(*  OS2 #3: the eigenvalue at j = 0 is a fraction, by its type Q       *)
(*  The partition function itself does not enter the statement        *)
(* ================================================================== *)

(** The partition eigenvalue is a finite ratio BY TYPE
    (June 2026: was the vacuous `exists z, z == transfer_eigenvalue ...`). *)
Theorem transfer_eigenvalue_0_is_fraction : forall (J T : nat) (beta : Q) (M : nat),
  exists (num : Z) (den : BinNums.positive),
    transfer_eigenvalue 0 beta M = num # den.
Proof.
  intros. destruct (transfer_eigenvalue 0 beta M) as [num den].
  exists num, den. reflexivity.
Qed.

(* ================================================================== *)
(*  OS2 #4-5: the zero functional is tempered; exp_decay (3/4) is at   *)
(*  most 1 at the points 0 and 1; no implication is proved here       *)
(* ================================================================== *)

Theorem os2_zero_tempered : is_tempered (fun _ => 0).
Proof. exact zero_dist_is_tempered. Qed.

Theorem os2_exp_bounded_0 : exp_decay (3#4) O <= 1.
Proof. apply exp_decay_le_1_0; lra. Qed.

Theorem os2_exp_bounded_1 : exp_decay (3#4) (S O) <= 1.
Proof. apply exp_decay_le_1_1; lra. Qed.

(* ================================================================== *)
(*  OS2 #6-7: powers of 3/4 stay in [0,1] for every K                  *)
(*  Correlations and the pairing do not enter the statement          *)
(* ================================================================== *)

(** The geometric correlator bound stays in [0,1] at EVERY separation K
    (June 2026: was the vacuous `exists s : Q, s == 0` with K unused). *)
Theorem Qpow_3_4_in_unit_interval : forall (K : nat),
  0 <= Qpow (3 # 4) K /\ Qpow (3 # 4) K <= 1.
Proof.
  induction K as [| k IH].
  - simpl. split; lra.
  - destruct IH as [IH0 IH1]. simpl. split; lra.
Qed.

(* ================================================================== *)
(*  OS2 #8-11: gap_ratio at beta = 1 lies between 0 and 1             *)
(* ================================================================== *)

Theorem os2_gap_ratio_bound :
  0 < gap_ratio 1 /\ gap_ratio 1 < 1.
Proof.
  split.
  - exact gap_ratio_pos_1.
  - exact gap_ratio_lt1_beta_1.
Qed.

(** ★ REPLACEMENT *)
Definition os2_toy_facts : Prop :=
  is_tempered (fun _ => 0) /\
  (0 < gap_ratio 1 /\ gap_ratio 1 < 1) /\
  Qpow (3 # 4) 10 < 1 # 10.

Theorem os2_toy_facts_hold : os2_toy_facts.
Proof.
  split; [|split].
  - exact zero_dist_is_tempered.
  - exact os2_gap_ratio_bound.
  - exact os2_exp_decay_b1.
Qed.

Definition os2_closure_count := 10%nat.
