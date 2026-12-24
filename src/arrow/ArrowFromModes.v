(** * ArrowFromModes.v — Share of untracked modes (reading: arrow of time)
    Elements: tracked_entropy, info_loss, mode lists
    Roles:    tracking all modes = reversible; partial tracking = irreversible
    Rules:    arrow of time = information loss = compression error (reading)
    STATUS:   8 Qed, 0 Admitted, 0 new axioms
    Author:   Horsocrates | Date: April 2026

    INTENDED READING, the arrow of time:
    tracking ALL modes keeps the evolution reversible; tracking only SOME
    (coarse-graining) loses information, and this loss is read as the arrow.
    In the file: the number 1 - tracked/total for a total of 4 modes.
    No evolution and no reversibility occur in the statements.
*)

From Stdlib Require Import QArith Qabs Lia ZArith List PeanoNat.
From Stdlib Require Import Lqa.
Import ListNotations.
Open Scope Q_scope.

(* ================================================================ *)
(*  MODE TRACKING                                                    *)
(* ================================================================ *)

(** Count modes above threshold *)
Fixpoint count_above (amps : list Q) (thr : Q) : nat :=
  match amps with
  | nil => O
  | a :: rest =>
    let cnt := count_above rest thr in
    if Qlt_le_dec thr (Qabs a) then (1 + cnt)%nat else cnt
  end.

(** Total number of modes *)
Definition total_modes (amps : list Q) : nat := length amps.

(** Information loss: fraction of untracked modes *)
Definition info_loss (tracked total : nat) : Q :=
  1 - inject_Z (Z.of_nat tracked) / inject_Z (Z.of_nat total).

(** Tracked entropy: number of active (above threshold) modes *)
Definition tracked_entropy (amps : list Q) (thr : Q) : nat :=
  count_above amps thr.

(* ================================================================ *)
(*  ALL FOUR MODES TRACKED                                          *)
(* ================================================================ *)

Definition full_state : list Q := ((1:Q) :: (2:Q) :: (3:Q) :: (4:Q) :: nil).

Lemma all_modes_tracked :
  count_above full_state (1#10) = 4%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma total_modes_full :
  total_modes full_state = 4%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma all_tracked_reversible :
  info_loss 4 4 == 0.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================ *)
(*  SOME MODES UNTRACKED                                            *)
(* ================================================================ *)

(** Only track 2 out of 4 modes → information loss *)
Lemma partial_tracked_irreversible :
  info_loss 2 4 == 1#2.
Proof. vm_compute. reflexivity. Qed.

(** Track 1 out of 4 → even more loss *)
Lemma minimal_tracking_loss :
  info_loss 1 4 == 3#4.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================ *)
(*  THE TWO SHARES TOGETHER                                         *)
(* ================================================================ *)

(** Reading: the share of untracked modes as an error of compression
    (keeping M of N modes); the error itself is not defined here *)
Lemma arrow_is_compression :
  (* 2 of 4 modes tracked: the share is 1/2 *)
  info_loss 2 4 == 1#2 /\
  (* 1 of 4 modes tracked: the share is 3/4 *)
  info_loss 1 4 == 3#4.
Proof. vm_compute. split; reflexivity. Qed.

(* ================================================================ *)
(*  THE SHARE DECREASES WITH THE NUMBER OF TRACKED MODES            *)
(* ================================================================ *)

(** More untracked modes → more information loss *)
Lemma entropy_monotone :
  info_loss 1 4 > info_loss 2 4 /\
  info_loss 2 4 > info_loss 3 4 /\
  info_loss 3 4 > info_loss 4 4.
Proof. vm_compute. split; [| split]; reflexivity. Qed.

(* ================================================================ *)
(*  SYNTHESIS                                                        *)
(* ================================================================ *)

Theorem arrow_from_modes_synthesis :
  (* All 4 tracked: the share is 0 *)
  info_loss 4 4 == 0 /\
  (* 2 of 4 tracked: the share is 1/2 *)
  info_loss 2 4 == 1#2 /\
  (* Fewer tracked modes, larger share *)
  info_loss 1 4 > info_loss 2 4 /\
  (* 1 of 4 tracked: the share is 3/4 *)
  info_loss 1 4 == 3#4.
Proof.
  split; [exact all_tracked_reversible |
  split; [exact partial_tracked_irreversible |
  split; [vm_compute; reflexivity |
  vm_compute; reflexivity]]].
Qed.
