(** * LocalitySynthesis.v -- Local and full linking: entries at distance 2 and trace squares at K=3
    Elements: locality_grand_synthesis, bandwidth_determines_spectrum
    Roles:    Combines LocalityTridiag and NonLocalSpectrum results
    Rules:    Imports LocalityTridiag, NonLocalSpectrum. All Qed, no Admitted.
    Status:   Stdlib
    STATUS: 8 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.LocalityTridiag.
From ToS Require Import stdlib.NonLocalSpectrum.

Open Scope Q_scope.

(* ================================================================== *)
(*  LOCALITY COMPARISON                                                 *)
(* ================================================================== *)

(** Laplacian is zero at distance 2 (local) *)
Lemma laplacian_is_local : laplacian_1d 10 O (S (S O)) == 0.
Proof. vm_compute. reflexivity. Qed.

(** Mean-field is nonzero at distance 2 (non-local) *)
Lemma mean_field_is_nonlocal : mean_field O (S (S O)) == 1.
Proof. vm_compute. reflexivity. Qed.

(** Biharmonic extends to distance 2 (wider bandwidth) *)
Lemma biharmonic_wider : biharmonic_1d 10 O (S (S O)) == 10000.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  TRACES OF SQUARES FOR THREE NODES                                 *)
(* ================================================================== *)

(** At K=3 the full matrix has the larger trace_sq: 4 < 6 *)
Lemma connections_increase_trace_sq :
  trace_sq_tri_3 < trace_sq_mf_3.
Proof.
  rewrite trace_sq_tri_3_val, trace_sq_mf_3_val. lra.
Qed.

(** Mean-field has trace = 0 for K=3; the same for the tridiagonal matrix is not stated here *)
Lemma both_traceless :
  trace_mf_3 == 0.
Proof. exact trace_mf_3_val. Qed.

(** Traces of squares at K=3: 4 for bandwidth 1, 6 for the full matrix *)
Theorem bandwidth_determines_spectrum :
  (* Tridiag: bandwidth 1, trace_sq = 4 *)
  trace_sq_tri_3 == 4 /\
  (* Full: bandwidth K-1, trace_sq = 6 *)
  trace_sq_mf_3 == 6 /\
  (* The first is less than the second *)
  trace_sq_tri_3 < trace_sq_mf_3.
Proof.
  split; [| split].
  - exact trace_sq_tri_3_val.
  - exact trace_sq_mf_3_val.
  - rewrite trace_sq_tri_3_val, trace_sq_mf_3_val. lra.
Qed.

(* ================================================================== *)
(*  GRAND SYNTHESIS                                                     *)
(* ================================================================== *)

(** Three matrix entries at distance 2 and one comparison of trace squares *)
Theorem locality_grand_synthesis :
  (* Laplacian is strictly local *)
  laplacian_1d 10 O (S (S O)) == 0 /\
  (* Mean-field is fully non-local *)
  mean_field O (S (S O)) == 1 /\
  (* Biharmonic extends locality *)
  biharmonic_1d 10 O (S (S O)) == 10000 /\
  (* trace_sq at K=3: 4 < 6 *)
  trace_sq_tri_3 < trace_sq_mf_3.
Proof.
  split; [| split; [| split]].
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - rewrite trace_sq_tri_3_val, trace_sq_mf_3_val. lra.
Qed.

Theorem physics_connection :
  (* Laplacian trace for K=3 *)
  trace_lap_3 == 600 /\
  (* Mean-field traceless *)
  trace_mf_3 == 0 /\
  (* trace_sq at K=3 again: 4 < 6 *)
  trace_sq_tri_3 < trace_sq_mf_3.
Proof.
  split; [| split].
  - exact trace_lap_3_val.
  - exact trace_mf_3_val.
  - rewrite trace_sq_tri_3_val, trace_sq_mf_3_val. lra.
Qed.
