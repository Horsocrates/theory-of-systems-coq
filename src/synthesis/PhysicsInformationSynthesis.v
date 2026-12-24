(** * PhysicsInformationSynthesis.v — Numerical facts from five files side by side
    Elements: decoherence, cosmological constant, arrow of time, entanglement, information
    Roles:    all five read as modes of one structure L1-L5 (intended; not proved)
    Rules:    one root → five phenomena (intended); in the file: numerical facts
    STATUS:   7 Qed, 0 Admitted, 0 new axioms
    Author:   Horsocrates | Date: April 2026

    FIVE GROUPS OF NUMERICAL FACTS; ONE ROOT IS A READING.
    1. Decoherence = mode coupling to environment (off-diagonal decay)
    2. Cosmological constant = ratio E/N at typed-in energies 1, 2, 4
    3. Arrow of time = information loss from partial mode tracking
    4. Entanglement = irreducible mode correlation (nonzero determinant)
    5. Information = entropy from mode distribution (purity measure)
    The five imported files share no common graph and no common modes.
*)

From Stdlib Require Import QArith Qabs Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.
Open Scope Q_scope.

From ToS Require Import decoherence.DecoherenceFromModes.
From ToS Require Import cosmological.LambdaFromGraph.
From ToS Require Import arrow.ArrowFromModes.
From ToS Require Import entanglement.EntanglementFromModes.
From ToS Require Import information.InformationFromModes.

(* ================================================================ *)
(*  EXTENSION 1: DECOHERENCE                                         *)
(* ================================================================ *)

Theorem ext1_decoherence :
  (* No coupling → no decoherence *)
  decohere_step 0 1 == 1 /\
  (* Full coupling → instant decoherence *)
  decohere_step 1 1 == 0 /\
  (* Three steps with gamma = 1/2 *)
  coherence_after (1#2) 1 3 == 1#8.
Proof.
  split; [exact (no_coupling_no_decoherence 1) |
  split; [exact (full_coupling_instant 1) |
  exact n_step_decay]].
Qed.

(* ================================================================ *)
(*  EXTENSION 2: COSMOLOGICAL CONSTANT                               *)
(* ================================================================ *)

Theorem ext2_cosmological :
  (* Three ratios E/N with typed-in E, all equal to 1/2 *)
  vacuum_density 1 2 == 1#2 /\
  vacuum_density 2 4 == 1#2 /\
  vacuum_density 4 8 == 1#2.
Proof.
  split; [exact density_2 |
  split; [exact density_4 |
  exact density_8]].
Qed.

(* ================================================================ *)
(*  EXTENSION 3: ARROW OF TIME                                       *)
(* ================================================================ *)

Theorem ext3_arrow :
  (* All 4 of 4 modes tracked: loss 0 (read: reversible) *)
  info_loss 4 4 == 0 /\
  (* 2 of 4 modes tracked: loss 1/2 (read: irreversible) *)
  info_loss 2 4 == 1#2.
Proof.
  split; [exact all_tracked_reversible |
  exact partial_tracked_irreversible].
Qed.

(* ================================================================ *)
(*  EXTENSION 4: ENTANGLEMENT                                        *)
(* ================================================================ *)

Theorem ext4_entanglement :
  (* Bell state entangled *)
  det2 bell_state == 1 /\
  (* Product state separable *)
  det2 product_00 == 0 /\
  (* Schmidt rank *)
  schmidt_rank_2x2 bell_state = 2%nat.
Proof.
  split; [exact bell_det |
  split; [exact product_00_det |
  exact schmidt_rank_bell]].
Qed.

(* ================================================================ *)
(*  EXTENSION 5: INFORMATION                                         *)
(* ================================================================ *)

Theorem ext5_information :
  (* Pure state: zero entropy *)
  linear_entropy pure_state_4 == 0 /\
  (* Uniform state: 3/4 (that it is the maximum is not proved) *)
  linear_entropy uniform_state_4 == 3#4 /\
  (* Purity = 1 for pure *)
  purity pure_state_4 == 1.
Proof.
  split; [exact pure_zero_entropy |
  split; [exact uniform_entropy |
  exact pure_purity]].
Qed.

(* ================================================================ *)
(*  GRAND SYNTHESIS: FIVE FROM ONE                                   *)
(* ================================================================ *)

Theorem physics_information_grand_synthesis :
  (* 1. Decoherence: coupling → decay *)
  coherence_after (1#2) 1 3 == 1#8 /\
  (* 2. Cosmological: density finite *)
  vacuum_density 4 8 == 1#2 /\
  (* 3. Arrow: tracking loss → irreversibility *)
  info_loss 4 4 == 0 /\
  info_loss 2 4 == 1#2 /\
  (* 4. Entanglement: irreducible correlation *)
  det2 bell_state == 1 /\
  det2 product_00 == 0 /\
  (* 5. Information: mode distribution entropy *)
  linear_entropy pure_state_4 == 0 /\
  purity pure_state_4 == 1.
Proof.
  split; [exact n_step_decay |
  split; [exact density_8 |
  split; [exact all_tracked_reversible |
  split; [exact partial_tracked_irreversible |
  split; [exact bell_det |
  split; [exact product_00_det |
  split; [exact pure_zero_entropy |
  exact pure_purity]]]]]]].
Qed.

Theorem five_extensions_from_one_root :
  (* One value from each of the five files. That all five come from
     modes on one finite graph (P4, L1-L5) is a reading: the files
     have no common graph, and nothing here derives one from another. *)
  coherence_after (1#2) 1 1 == 1#2 /\
  vacuum_density 1 2 == 1#2 /\
  info_loss 4 4 == 0 /\
  schmidt_rank_2x2 bell_state = 2%nat /\
  purity pure_state_4 == 1.
Proof.
  vm_compute. split; [| split; [| split; [| split]]]; reflexivity.
Qed.
