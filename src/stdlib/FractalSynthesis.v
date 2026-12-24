(** * FractalSynthesis.v -- Cantor set + trisection connection
    Elements: ifs_left, ifs_right, fractal_synthesis
    Roles:    two maps of the Cantor construction at the endpoints 0 and 1
    Rules:    2/3 in place of dim = ln2/ln3 (approx 0.631); images of the endpoints
    Status:   Stdlib
    STATUS: 7 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.HausdorffDimension.

Open Scope Q_scope.

(* ================================================================== *)
(*  ITERATED FUNCTION SYSTEM                                           *)
(* ================================================================== *)

(** Cantor as IFS: f₁(x) = x/3, f₂(x) = x/3 + 2/3 *)
Definition ifs_left (x : Q) : Q := x * (1#3).
Definition ifs_right (x : Q) : Q := x * (1#3) + (2 # 3).

Lemma ifs_left_0 : ifs_left 0 == 0.
Proof. unfold ifs_left. ring. Qed.

Lemma ifs_right_0 : ifs_right 0 == 2#3.
Proof. unfold ifs_right. ring. Qed.

Lemma ifs_left_1 : ifs_left 1 == 1#3.
Proof. unfold ifs_left. ring. Qed.

Lemma ifs_right_1 : ifs_right 1 == 1.
Proof. unfold ifs_right. ring. Qed.

(** Images of the endpoints 0 and 1 *)
Lemma ifs_left_maps_0_to_third :
  ifs_left 0 == 0 /\ ifs_left 1 == 1#3.
Proof. split; [exact ifs_left_0 | exact ifs_left_1]. Qed.

Lemma ifs_right_maps_twothirds_to_one :
  ifs_right 0 == 2#3 /\ ifs_right 1 == 1.
Proof. split; [exact ifs_right_0 | exact ifs_right_1]. Qed.

(* ================================================================== *)
(*  SYNTHESIS                                                          *)
(* ================================================================== *)

(** The trisection proof in ShrinkingIntervals_ERR.v uses the same division into
    thirds; a link with the Cantor set is an intention, not proved here.
    dim(Cantor) = ln2/ln3, approx 0.631 (numerical value); 2/3 stands in its place. *)

Theorem fractal_synthesis :
  cantor_log_ratio_approx == 2#3 /\
  0 < cantor_log_ratio_approx /\
  cantor_log_ratio_approx < 1 /\
  ifs_left 0 == 0 /\
  ifs_right 0 == 2#3.
Proof.
  split; [|split; [|split; [|split]]].
  - exact hausdorff_cantor_value.
  - apply dim_is_fractal.
  - apply dim_is_fractal.
  - exact ifs_left_0.
  - exact ifs_right_0.
Qed.
