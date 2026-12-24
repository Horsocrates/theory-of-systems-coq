(** * LyapunovSynthesis.v -- Signs of three typed-in Lyapunov numbers
    Elements: lyapunov_classification, tent_topological_entropy, pesin_tent
    Roles:    reading of a sign as chaotic/neutral/stable (intended, not stated)
    Rules:    0 < 2/3, 0 == 0, -2/3 < 0; no property of orbits is derived from a sign
    Status:   Stdlib
    STATUS: 7 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.LyapunovProcess.

Open Scope Q_scope.

(* ================================================================== *)
(*  CLASSIFICATION                                                     *)
(* ================================================================== *)

Theorem lyapunov_classification :
  0 < tent_lyapunov /\
  id_lyapunov == 0 /\
  contraction_lyapunov < 0.
Proof.
  split; [|split].
  - exact tent_lyapunov_positive.
  - exact identity_not_chaotic.
  - exact contraction_stable.
Qed.

(* ================================================================== *)
(*  ENTROPY NAMED AS THE LYAPUNOV NUMBER                              *)
(* ================================================================== *)

(** Intended rule: h_top = max(0, λ); it is not stated or proved here. For tent the entropy
    below is DEFINED as tent_lyapunov = 2/3, a fraction for the role-limit ln(2) *)

Definition tent_topological_entropy : Q := tent_lyapunov.

Theorem pesin_tent :
  tent_topological_entropy == tent_lyapunov.
Proof. unfold tent_topological_entropy. reflexivity. Qed.

(** id_lyapunov is 0 by definition; the entropy of the identity map is not in the statement *)
Theorem pesin_identity :
  id_lyapunov == 0.
Proof. unfold id_lyapunov. reflexivity. Qed.

(** The statement is contraction_lyapunov < 0 (the number is -2/3);
    the entropy of a contraction is not defined in this file. *)
Lemma contraction_entropy_zero :
  contraction_lyapunov < 0.
Proof. exact contraction_stable. Qed.

(* ================================================================== *)
(*  THE SAME SIGNS IN PAIRS                                           *)
(* ================================================================== *)

(** Intended: the mass gap ln(λ₀/λ₁) of a transfer matrix read as a decay rate.
    No transfer matrix, correlation or gauge object occurs in this file;
    the two theorems below repeat the signs of the typed-in numbers. *)

(** -2/3 < 0 and 0 == 0; that perturbations decay is not stated *)
Theorem stable_dynamics :
  contraction_lyapunov < 0 /\
  id_lyapunov == 0.
Proof.
  split.
  - exact contraction_stable.
  - exact pesin_identity.
Qed.

(** 0 < 2/3, and the entropy equals the Lyapunov number by definition *)
Theorem chaotic_dynamics :
  0 < tent_lyapunov /\
  tent_topological_entropy == tent_lyapunov.
Proof.
  split.
  - exact tent_lyapunov_positive.
  - exact pesin_tent.
Qed.

(* ================================================================== *)
(*  SYNTHESIS                                                          *)
(* ================================================================== *)

Theorem lyapunov_synthesis :
  0 < tent_lyapunov /\
  contraction_lyapunov < 0 /\
  tent_topological_entropy == tent_lyapunov.
Proof.
  split; [|split].
  - exact tent_lyapunov_positive.
  - exact contraction_stable.
  - exact pesin_tent.
Qed.
