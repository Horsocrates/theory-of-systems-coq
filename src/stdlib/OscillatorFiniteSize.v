(** * OscillatorFiniteSize.v -- Typed-in zero-point energies of short chains
    Elements: E0_K2, E0_K4_approx (ground state energy approximations)
    Roles:    Numbers meant as (least |eigenvalue|)/2 of a K-site chain
    Rules:    1/2 at K=2, 11/40 at K=4, 9/40 at K=6, 0 for odd K; comparisons only
    Status:   Stdlib
    STATUS: 11 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.
From ToS Require Import stdlib.OscillatorCharPoly.
Open Scope Q_scope.

(* ================================================================== *)
(*  MEANT AS: E0 = (least |eigenvalue|)/2 of the adjacency matrix     *)
(*  K=2: eigenvalues {-1, +1}, E0 = 1/2                               *)
(*  K=3: eigenvalues {-sqrt2, 0, +sqrt2}, E0 = 0                      *)
(*  K=4: eigenvalues +-0.618, +-1.618, E0 = 0.309 (typed in: 0.275)   *)
(* ================================================================== *)

(** K=2: E0 = 1/2 (exact, equals continuum value) *)
Definition E0_K2 : Q := 1#2.

(** K=4: typed-in number 11/40 = 0.275 *)
(** For comparison: (sqrt(6) - sqrt(2))/4 = 0.2588, sin(18 deg) = 0.3090 *)
Definition E0_K4_approx : Q := 11#40.

(** K=6: typed-in number 9/40 = 0.225 (recomputation: 0.2225) *)
Definition E0_K6_approx : Q := 9#40.

(* ================================================================== *)
(*  K=2: STANDARD RESULT                                               *)
(* ================================================================== *)

Lemma E0_K2_value : E0_K2 == 1#2.
Proof. reflexivity. Qed.

Lemma E0_K2_positive : 0 < E0_K2.
Proof. unfold E0_K2, Qlt. simpl. lia. Qed.

(* ================================================================== *)
(*  K=4: BELOW CONTINUUM VALUE                                         *)
(* ================================================================== *)

Lemma zero_point_K4 : E0_K4_approx < 1#2.
Proof. unfold E0_K4_approx, Qlt. simpl. lia. Qed.

Lemma zero_point_K4_positive : 0 < E0_K4_approx.
Proof. unfold E0_K4_approx, Qlt. simpl. lia. Qed.

(* ================================================================== *)
(*  K=6: EVEN SMALLER                                                  *)
(* ================================================================== *)

Lemma zero_point_K6 : E0_K6_approx < E0_K4_approx.
Proof. unfold E0_K6_approx, E0_K4_approx, Qlt. simpl. lia. Qed.

Lemma zero_point_K6_positive : 0 < E0_K6_approx.
Proof. unfold E0_K6_approx, Qlt. simpl. lia. Qed.

(* ================================================================== *)
(*  ODD K: E0 = 0, entered by definition                              *)
(*  Known, not proved here: the spectrum of a path is symmetric, so   *)
(*  for odd K the eigenvalues come in +/- pairs plus 0                *)
(* ================================================================== *)

Definition E0_odd : Q := 0.

Lemma E0_odd_value : E0_odd == 0.
Proof. reflexivity. Qed.

Lemma E0_odd_le_even : E0_odd < E0_K4_approx.
Proof. unfold E0_odd, E0_K4_approx, Qlt. simpl. lia. Qed.

(* ================================================================== *)
(*  THE TYPED-IN NUMBERS DECREASE: 1/2, 11/40, 9/40                   *)
(* ================================================================== *)

(** Even K, exact formula (not proved): E0 = sin(pi/(2(K+1))), role-limit 0. *)
(** One comparison: the number at K=4 is less than the number at K=2 *)
Lemma finite_size_K2_max : E0_K4_approx < E0_K2.
Proof. unfold E0_K4_approx, E0_K2, Qlt. simpl. lia. Qed.

(** The typed-in numbers at K=4 and K=6 are less than 1/2 *)
Lemma half_is_maximum : E0_K4_approx < 1#2 /\ E0_K6_approx < 1#2.
Proof.
  split.
  - exact zero_point_K4.
  - unfold E0_K6_approx, Qlt. simpl. lia.
Qed.

(* ================================================================== *)
(*  SYNTHESIS                                                           *)
(* ================================================================== *)

Theorem oscillator_finite_size_synthesis :
  (* K=2: the typed-in number is 1/2 *)
  E0_K2 == 1#2 /\
  0 < E0_K2 /\
  (* K=4: less than 1/2, positive *)
  E0_K4_approx < 1#2 /\
  0 < E0_K4_approx /\
  (* Odd K: zero by definition *)
  E0_odd == 0 /\
  (* The typed-in numbers decrease *)
  E0_K6_approx < E0_K4_approx /\
  E0_K4_approx < E0_K2.
Proof.
  split. { exact E0_K2_value. }
  split. { exact E0_K2_positive. }
  split. { exact zero_point_K4. }
  split. { exact zero_point_K4_positive. }
  split. { exact E0_odd_value. }
  split. { exact zero_point_K6. }
  exact finite_size_K2_max.
Qed.
