(** * DecoherenceSynthesis.v — Values of initial * (1 - gamma)^n for a few gamma
    E/R/R (intended): Elements = DecoherenceFromModes results; Roles = no coupling → no
    decoherence, full → instant, partial → monotone; Rules = decoherence as damping on a
    mode graph; in the file: values of initial * (1 - gamma)^n at five gamma, n up to 3
    STATUS:   7 Qed, 0 Admitted, 0 new axioms
    Author:   Horsocrates | Date: April 2026

    READING: the number is meant as an off-diagonal entry of a state coupled to
    environment modes. The state, the environment and the comparison with thermal
    equilibration are not in the statements; the physical mechanism is a horizon.
*)

From Stdlib Require Import QArith Qabs Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.
Open Scope Q_scope.

From ToS Require Import decoherence.DecoherenceFromModes.

(* ================================================================ *)
(*  DECOHERENCE = DAMPING                                            *)
(* ================================================================ *)

(** Two values after one step: gamma = 1/10 and gamma = 1/2 *)
Lemma decoherence_rate_from_coupling :
  (* Weak coupling: slow decoherence *)
  coherence_after (1#10) 1 1 == 9#10 /\
  (* Strong coupling: fast decoherence *)
  coherence_after (1#2) 1 1 == 1#2.
Proof. vm_compute. split; reflexivity. Qed.

(** After one step the value at gamma = 1/2 is below the value at gamma = 1/10 *)
Lemma stronger_coupling_faster_decay :
  coherence_after (1#2) 1 1 < coherence_after (1#10) 1 1.
Proof. vm_compute. reflexivity. Qed.

(** diagonal_element ignores gamma, so the sum of two of them is p1 + p2 *)
Lemma decoherence_preserves_trace :
  forall p1 p2 gamma : Q,
    diagonal_element p1 gamma + diagonal_element p2 gamma == p1 + p2.
Proof. intros. unfold diagonal_element. lra. Qed.

(** At gamma = 1/4 the value decreases on steps 0, 1, 2 *)
Lemma decoherence_irreversible :
  coherence_after (1#4) 1 2 < coherence_after (1#4) 1 1 /\
  coherence_after (1#4) 1 1 < 1.
Proof. vm_compute. split; reflexivity. Qed.

(** Two values: 1/2 at gamma = 1/2 after one step, 9/16 at gamma = 1/4 after two *)
Lemma decoherence_connects_to_damping :
  (* gamma=1/2: half-life = 1 step *)
  coherence_after (1#2) 1 1 == 1#2 /\
  (* gamma=1/4: after 2 steps still > 1/2 *)
  coherence_after (1#4) 1 2 == 9#16.
Proof. vm_compute. split; reflexivity. Qed.

(* ================================================================ *)
(*  GRAND SYNTHESIS                                                  *)
(* ================================================================ *)

Theorem decoherence_grand_synthesis :
  (* 1. No coupling → no decoherence *)
  decohere_step 0 1 == 1 /\
  (* 2. Full coupling → instant decoherence *)
  decohere_step 1 1 == 0 /\
  (* 3. gamma = 1/4: step 2 is below step 1 *)
  coherence_after (1#4) 1 2 < coherence_after (1#4) 1 1 /\
  (* 4. Diagonal (probabilities) preserved *)
  diagonal_element (1#2) (1#4) == 1#2 /\
  (* 5. gamma = 1/2: 1/8 after three steps *)
  coherence_after (1#2) 1 3 == 1#8 /\
  (* 6. After one step gamma = 1/2 gives less than gamma = 1/10 *)
  coherence_after (1#2) 1 1 < coherence_after (1#10) 1 1.
Proof.
  split; [exact (no_coupling_no_decoherence 1) |
  split; [exact (full_coupling_instant 1) |
  split; [exact partial_monotone |
  split; [exact (diagonal_preserved (1#2) (1#4)) |
  split; [exact n_step_decay |
  exact stronger_coupling_faster_decay]]]]].
Qed.

Theorem decoherence_is_damping :
  (* gamma = 1/2: the values after one, two and three steps
     are 1/2, 1/4 and 1/8. *)
  coherence_after (1#2) 1 1 == 1#2 /\
  coherence_after (1#2) 1 2 == 1#4 /\
  coherence_after (1#2) 1 3 == 1#8.
Proof. vm_compute. split; [| split]; reflexivity. Qed.
