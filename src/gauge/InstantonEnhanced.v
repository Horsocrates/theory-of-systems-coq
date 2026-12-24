(* ========================================================================= *)
(*        INSTANTON ENHANCED — Sufficient Correction for Mass Gap           *)
(*                                                                           *)
(*  A correction δ_k is ADDED to the gap by definition (corrected_gap).      *)
(*  If δ_k ≥ m > 0 for all k, the corrected gap is ≥ m.  Three choices:      *)
(*    1. a constant σ > 0                                                    *)
(*    2. w · 2^k (called instanton density; put in by definition)            *)
(*    3. string_tension at β_k, which stays above 3/32                       *)
(*                                                                           *)
(*  That the theory itself produces such a correction: horizon.              *)
(*  WallTheorem.v: no correction compatible with the step stays ≥ m > 0.     *)
(*                                                                           *)
(*  STATUS: 15 Qed, 0 Admitted                                               *)
(*  Author: Horsocrates | Date: March 2026                                  *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
Open Scope Q_scope.

From ToS Require Import CauchyReal.
From ToS Require Import SeriesConvergence.
From ToS Require Import gauge.TransferMatrix.
From ToS Require Import gauge.SU2TransferMatrix.
From ToS Require Import gauge.StrongCoupling.
From ToS Require Import gauge.GapDecayRate.
From ToS Require Import gauge.ConfinementCorrection.

(* ========================================================================= *)
(*  PART I: Sufficient correction framework                                  *)
(* ========================================================================= *)

(** Corrected gap: base gap + correction *)
Definition corrected_gap (beta : Q) (delta : nat -> Q) (k : nat) : Q :=
  su2_gap_at_k beta k + delta k.

(** Sufficient correction: uniformly bounded below *)
Definition sufficient_correction (delta : nat -> Q) (m : Q) : Prop :=
  0 < m /\ forall k : nat, m <= delta k.

(** With sufficient correction, gap ≥ m *)
Theorem corrected_gap_bounded : forall beta (delta : nat -> Q) (m : Q),
  0 < beta -> beta < 8 ->
  sufficient_correction delta m ->
  forall k : nat, m <= corrected_gap beta delta k.
Proof.
  intros beta delta m Hb1 Hb2 [Hm Hdelta] k.
  unfold corrected_gap.
  assert (Hgap := su2_gap_positive_all_k beta k Hb1 Hb2).
  assert (Hdk := Hdelta k).
  lra.
Qed.

(** Corrected gap is positive *)
Theorem corrected_gap_positive : forall beta (delta : nat -> Q) (m : Q),
  0 < beta -> beta < 8 ->
  sufficient_correction delta m ->
  forall k : nat, 0 < corrected_gap beta delta k.
Proof.
  intros beta delta m Hb1 Hb2 Hsuff k.
  assert (Hm := corrected_gap_bounded beta delta m Hb1 Hb2 Hsuff k).
  destruct Hsuff as [Hm0 _]. lra.
Qed.

(** The corrected gap is positive at each step (repeats the theorem above) *)
Theorem corrected_gap_limit :
  (* su2_gap_at_k becomes less than any eps (GapDecayRate.v), while
     delta(k) ≥ m > 0; a limit of the sum is not stated here *)
  forall beta (delta : nat -> Q) (m : Q),
  0 < beta -> beta < 8 ->
  sufficient_correction delta m ->
  forall k : nat, 0 < corrected_gap beta delta k.
Proof.
  exact corrected_gap_positive.
Qed.

(** Constant correction is sufficient *)
Theorem constant_correction_sufficient : forall (sigma : Q),
  0 < sigma ->
  sufficient_correction (fun _ : nat => sigma) sigma.
Proof.
  intros sigma Hs. split; [exact Hs | intros k; lra].
Qed.

(* ========================================================================= *)
(*  PART II: Physical corrections                                            *)
(* ========================================================================= *)

(** Choice 2: the function w · 2^k *)
(** Intended reading: the number of instantons at size 2^k is ∝ 2^k *)
(** and each contributes w; put in by definition, not derived *)
Definition instanton_correction (w : Q) (k : nat) : Q :=
  w * Qpow 2 k.

(** Instanton correction ≥ w (since 2^k ≥ 1) *)
Lemma instanton_correction_grows : forall (w : Q) (k : nat),
  0 < w ->
  w <= instanton_correction w k.
Proof.
  intros w k Hw. unfold instanton_correction.
  assert (H1 : 1 <= Qpow 2 k).
  { induction k as [| k' IH].
    - simpl. lra.
    - simpl. assert (Hp := Qpow_pos 2 k'). lra. }
  assert (Hw2 : 0 < w) by lra.
  assert (H2 : w * 1 <= w * Qpow 2 k).
  { apply Qmult_le_l; lra. }
  lra.
Qed.

(** Instanton correction is sufficient *)
Theorem instanton_correction_sufficient : forall (w : Q),
  0 < w ->
  sufficient_correction (instanton_correction w) w.
Proof.
  intros w Hw. split; [exact Hw |].
  intros k. apply instanton_correction_grows. exact Hw.
Qed.

(** Mechanism 2: String tension correction *)
(** σ(β_k) = 3/(4·β_k) → 3/32 as β_k → 8 *)
(** But σ(β_k) > 3/32 always since β_k < 8 *)
Definition tension_correction (beta : Q) (k : nat) : Q :=
  string_tension (beta_k beta k).

(** Tension correction is positive *)
Lemma tension_correction_positive : forall beta (k : nat),
  0 < beta -> beta < 8 ->
  0 < tension_correction beta k.
Proof.
  intros beta k Hb1 Hb2. unfold tension_correction.
  apply string_tension_positive.
  destruct (beta_k_range beta k Hb1 Hb2) as [Hbk _]. exact Hbk.
Qed.

(** ★ Tension correction > 3/32 always ★
    Since β_k < 8, we have 1/β_k > 1/8, so 3/(4·β_k) > 3/32 *)
Lemma tension_correction_lower : forall beta (k : nat),
  0 < beta -> beta < 8 ->
  (3#32) < tension_correction beta k.
Proof.
  intros beta k Hb1 Hb2.
  unfold tension_correction, string_tension.
  destruct (beta_k_range beta k Hb1 Hb2) as [Hbk1 Hbk2].
  (* Need: 3/32 < 3*(1/4)*(1/beta_k) *)
  (* i.e., 3/32 < (3/4)/beta_k *)
  (* i.e., 3/32 * beta_k < 3/4 *)
  (* i.e., beta_k < 8, which we know *)
  assert (Hinv : / 8 < / beta_k beta k).
  { apply (proj1 (Qinv_lt_contravar (beta_k beta k) 8 Hbk1 ltac:(lra))). exact Hbk2. }
  (* 3*(1#4) = 3/4 *)
  assert (H34 : 0 < 3 * (1#4)) by lra.
  assert (Hmul : 3 * (1#4) * / 8 < 3 * (1#4) * / beta_k beta k).
  { apply Qmult_lt_l; [exact H34 | exact Hinv]. }
  (* 3*(1#4)*/8 = 3/32 *)
  assert (Heq : 3 * (1#4) * / 8 == (3#32)).
  { unfold Qeq. simpl. lia. }
  lra.
Qed.

(** Tension correction is sufficient with m = 3/32 *)
Theorem tension_correction_sufficient : forall beta,
  0 < beta -> beta < 8 ->
  sufficient_correction (tension_correction beta) (3#32).
Proof.
  intros beta Hb1 Hb2. split.
  - lra.
  - intros k. assert (H := tension_correction_lower beta k Hb1 Hb2). lra.
Qed.

(** Tension provides positive corrected gap *)
Theorem tension_provides_gap : forall beta (k : nat),
  0 < beta -> beta < 8 ->
  0 < corrected_gap beta (tension_correction beta) k.
Proof.
  intros beta k Hb1 Hb2.
  apply (corrected_gap_positive beta (tension_correction beta) (3#32));
    [exact Hb1 | exact Hb2 | exact (tension_correction_sufficient beta Hb1 Hb2)].
Qed.

(* ========================================================================= *)
(*  PART III: All attacks converge                                           *)
(* ========================================================================= *)

(** Four facts side by side *)
Theorem attacks_converge :
  (* 1. string_tension 8 = 3/32 > 0 *)
  0 < string_tension 8 /\
  (* 2. 2×2 gap = 0 at β=8 *)
  mass_gap_2x2 8 == 0 /\
  (* 3. With tension correction: gap > 0 always *)
  (forall beta k, 0 < beta -> beta < 8 ->
    0 < corrected_gap beta (tension_correction beta) k) /\
  (* 4. The number 5/18 (from KDependence.v, K=3) is positive *)
  0 < 5#18.
Proof.
  split; [apply string_tension_positive; lra |].
  split; [exact gap_vanishes_at_8 |].
  split; [exact tension_provides_gap |].
  lra.
Qed.

(** The tension correction is ≥ 3/32 and the corrected gap is positive *)
Theorem conditional_mass_gap :
  (* The condition is hidden in corrected_gap: the correction is added *)
  (forall beta, 0 < beta -> beta < 8 ->
    sufficient_correction (tension_correction beta) (3#32)) /\
  (forall beta k, 0 < beta -> beta < 8 ->
    0 < corrected_gap beta (tension_correction beta) k).
Proof.
  split; [exact tension_correction_sufficient | exact tension_provides_gap].
Qed.

(** Two facts: the 2×2 gap at β=8 and the corrected gap *)
Theorem wall_is_artifact :
  (* That the wall comes from the truncation K=2: intended reading *)
  mass_gap_2x2 8 == 0 /\
  (forall beta k, 0 < beta -> beta < 8 ->
    0 < corrected_gap beta (tension_correction beta) k).
Proof.
  split; [exact gap_vanishes_at_8 | exact tension_provides_gap].
Qed.

(** ★ INSTANTON ENHANCED MAIN ★ *)
Theorem instanton_main :
  (* A sufficient condition: δ_k ≥ m > 0 for some m.
     The function σ(β_k) = 3/(4·β_k) satisfies it with
     m = 3/32 for all k. The minimum is not determined. *)
  (forall beta, 0 < beta -> beta < 8 ->
    sufficient_correction (tension_correction beta) (3#32)) /\
  (forall beta k, 0 < beta -> beta < 8 ->
    0 < corrected_gap beta (tension_correction beta) k).
Proof.
  split; [exact tension_correction_sufficient |].
  exact tension_provides_gap.
Qed.

(** Once more: the tension correction is ≥ 3/32 *)
Theorem what_we_need :
  (* Tension correction is sufficient: ≥ 3/32 *)
  forall beta, 0 < beta -> beta < 8 ->
  sufficient_correction (tension_correction beta) (3#32).
Proof.
  exact tension_correction_sufficient.
Qed.

(** End marker *)
(* June 2026: "total_count" tail-stamp deleted -- it was a self-equality/numerology sham or a duplicate alias; real content (if any) lives under its honest name in this file. *)

(* ========================================================================= *)
(*  SUMMARY                                                                    *)
(*  15 Qed, 0 Admitted                                                       *)
(*                                                                            *)
(*  Part I: corrected_gap_bounded, corrected_gap_positive,                   *)
(*          corrected_gap_limit, constant_correction_sufficient (4)          *)
(*  Part II: instanton_correction_grows, instanton_correction_sufficient,    *)
(*           tension_correction_positive, tension_correction_lower,          *)
(*           tension_correction_sufficient, tension_provides_gap (6)         *)
(*  Part III: attacks_converge, conditional_mass_gap, wall_is_artifact,      *)
(*            instanton_main, what_we_need                  *)
(* ========================================================================= *)
