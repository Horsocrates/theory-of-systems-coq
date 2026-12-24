(** * HeisenbergGrandSynthesis.v — Values from five Heisenberg files, side by side
    Elements: heisenberg_grand, five_discoveries, seven_domains
    Roles:    intended: uncertainty read off adjacency; in the file: concrete values
    Rules:    formulas at K = 4, 5, 8, 10, 20; bandwidth numbers are a typed-in table
    Status:   complete
    STATUS: 14 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith_base Lia.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.heisenberg.KineticCommutator.
From ToS Require Import stdlib.heisenberg.UncertaintyBand.
From ToS Require Import stdlib.heisenberg.GraphUncertainty.
From ToS Require Import stdlib.heisenberg.BandwidthUncertainty.
From ToS Require Import stdlib.heisenberg.DimensionIndependence.
Open Scope Q_scope.

(* ================================================================== *)
(*  Part I: Grand Synthesis — 10 Key Results                           *)
(* ================================================================== *)

Theorem heisenberg_grand :
  laplacian 5 0 0 == 2 /\
  laplacian 5 0 1 == -(1) /\
  tr_comm_sq 4 == 3#2 /\
  tr_comm_sq 8 == 7#2 /\
  rms_hbar_chain 10 == 9#20 /\
  rms_hbar_complete 10 == 9#4 /\
  rms_hbar_complete 10 > rms_hbar_chain 10 /\
  max_uncertainty 1 < max_uncertainty 2 /\
  max_uncertainty 2 < max_uncertainty 5 /\
  tr_comm_sq_1d 10 / 10 == 9#20.
Proof.
  split; [exact laplacian_00|].
  split; [exact laplacian_01|].
  split; [exact tr_comm_sq_4|].
  split; [exact tr_comm_sq_8|].
  split; [exact chain_rms_10|].
  split; [exact complete_rms_10|].
  split; [exact complete_larger|].
  split; [exact bandwidth_monotone_12|].
  split.
  - (* max_uncertainty 2 < max_uncertainty 5 *)
    vm_compute. reflexivity.
  - (* tr_comm_sq_1d 10 / 10 == 9#20 *)
    vm_compute. reflexivity.
Qed.

(* ================================================================== *)
(*  Part II: Five Discoveries                                          *)
(* ================================================================== *)

Theorem five_discoveries :
  (* 1: a diagonal entry of the chain Laplacian *)
  laplacian 5 0 0 == 2 /\
  (* 2: the formula (K-1)/2 at K = 20 *)
  tr_comm_sq 20 == 19#2 /\
  (* 3: the formula for the cycle *)
  rms_hbar_cycle 10 == 1#2 /\
  (* 4: two entries of the typed-in bandwidth table *)
  max_uncertainty 1 < max_uncertainty 3 /\
  (* 5: the 2d formula, defined as K times the 1d one, per site *)
  tr_comm_sq_2d 10 / 100 == 9#20.
Proof.
  split; [exact laplacian_00|].
  split; [exact tr_comm_sq_20|].
  split; [exact cycle_rms_10|].
  split.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.

(* ================================================================== *)
(*  Part III: Seven Domains Connection                                 *)
(* ================================================================== *)

(** Two definitions of chain adjacency agree at (0,1) and (0,2).
    Intended: [X,P] = (1/2)·A links adjacency with the uncertainty relation;
    transfer matrices and G_{ij} are not in this file. *)

Theorem seven_domains :
  adj_chain 5 0 1 == 1 /\
  adj_chain_entry 5 0 1 == 1 /\
  adj_chain 5 0 2 == 0 /\
  adj_chain_entry 5 0 2 == 0.
Proof.
  split; [exact adj_01|].
  split; [exact chain_01|].
  split; [exact adj_02|].
  exact chain_02.
Qed.

(* ================================================================== *)
(*  Part IV: Cross-Module Consistency                                  *)
(* ================================================================== *)

(** Chain rms from GraphUncertainty matches 1d rms from DimensionIndependence *)
Theorem chain_equals_1d :
  rms_hbar_chain 10 == rms_per_site_1d 10.
Proof. vm_compute. reflexivity. Qed.

(** The cycle formula 2K/(4K) gives 1/2 at K = 10 (and at every K > 0) *)
Theorem cycle_is_continuum : rms_hbar_cycle 10 == 1#2.
Proof. exact cycle_rms_10. Qed.

(** Of the three graphs the complete one gives the largest value at K = 10 *)
Theorem complete_maximum :
  rms_hbar_complete 10 > rms_hbar_cycle 10 /\
  rms_hbar_cycle 10 > rms_hbar_chain 10.
Proof.
  split; [exact complete_larger_than_cycle|exact cycle_larger_than_chain].
Qed.

(* ================================================================== *)
(*  Part V: Quantitative Summary                                       *)
(* ================================================================== *)

(** All concrete rms values at K=10 *)
Theorem rms_summary_K10 :
  rms_hbar_chain 10 == 9#20 /\
  rms_hbar_cycle 10 == 1#2 /\
  rms_hbar_complete 10 == 9#4 /\
  rms_per_site_1d 10 == 9#20 /\
  rms_per_site_2d 10 == 9#20 /\
  rms_per_site_3d 10 == 9#20.
Proof.
  split; [exact chain_rms_10|].
  split; [exact cycle_rms_10|].
  split; [exact complete_rms_10|].
  split; [exact rms_per_site_1d_10|].
  split; [exact rms_per_site_2d_10|].
  exact rms_per_site_3d_10.
Qed.

(** Bandwidth hierarchy *)
Theorem bandwidth_hierarchy :
  max_uncertainty 1 < max_uncertainty 2 /\
  max_uncertainty 2 < max_uncertainty 3 /\
  max_uncertainty 3 < max_uncertainty 4 /\
  max_uncertainty 4 < max_uncertainty 5.
Proof.
  split; [exact bandwidth_monotone_12|].
  split; [exact bandwidth_monotone_23|].
  split; [exact bandwidth_monotone_34|].
  exact bandwidth_monotone_45.
Qed.

(** Effective hbar hierarchy *)
Theorem hbar_eff_hierarchy :
  hbar_eff 1 < hbar_eff 2 /\
  hbar_eff 2 < hbar_eff 3.
Proof.
  split; [exact local_minimal|exact local_minimal_23].
Qed.

(** Trace scaling across dimensions *)
Theorem trace_scaling :
  tr_comm_sq_1d 10 == 9#2 /\
  tr_comm_sq_2d 10 == 45 /\
  tr_comm_sq_3d 10 == 450.
Proof.
  split; [exact dim_1d_concrete|].
  split; [exact dim_2d_concrete|].
  exact dim_3d_concrete.
Qed.

(** Grand summary: laplacian trace = 2K *)
Theorem laplacian_trace_2K :
  laplacian 5 0 0 + laplacian 5 1 1 + laplacian 5 2 2 +
  laplacian 5 3 3 + laplacian 5 4 4 == 10.
Proof. exact tr_laplacian_K5. Qed.

(** Commutator off-diagonal = 1/2 (the adjacency coefficient) *)
Theorem commutator_coefficient :
  inject_Z 3 * (-(1#2)) - (-(1#2)) * inject_Z 4 == 1#2 /\
  inject_Z 4 * (-(1#2)) - (-(1#2)) * inject_Z 5 == 1#2 /\
  inject_Z 5 * (-(1#2)) - (-(1#2)) * inject_Z 6 == 1#2.
Proof.
  split; [exact comm_offdiag_m3|].
  split; [exact comm_offdiag_m4|].
  exact comm_offdiag_m5.
Qed.

(** The three per-site formulas agree at K = 10 (2d and 3d are multiples of 1d) *)
Theorem dimension_independence_final :
  rms_per_site_1d 10 == rms_per_site_2d 10 /\
  rms_per_site_2d 10 == rms_per_site_3d 10.
Proof.
  split.
  - transitivity (9#20). exact rms_per_site_1d_10. symmetry. exact rms_per_site_2d_10.
  - transitivity (9#20). exact rms_per_site_2d_10. symmetry. exact rms_per_site_3d_10.
Qed.

(** Edge counts and the rms_hbar values have the same order at K = 10 *)
Theorem edge_determines_uncertainty :
  edge_count_chain 10 < edge_count_cycle 10 /\
  edge_count_cycle 10 < edge_count_complete 10 /\
  rms_hbar_chain 10 < rms_hbar_cycle 10 /\
  rms_hbar_cycle 10 < rms_hbar_complete 10.
Proof.
  split; [exact edge_ordering|].
  split; [exact edge_ordering_2|].
  split; [exact cycle_larger_than_chain|].
  exact complete_larger_than_cycle.
Qed.
