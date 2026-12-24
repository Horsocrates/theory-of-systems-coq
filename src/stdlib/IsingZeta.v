(** * IsingZeta.v — Ising Model as Spectral Zeta Function
    E/R/R (intended): Elements = trace powers of a transfer matrix, partial sums of a spectral zeta;
    Roles = link of the Ising sum to a spectral zeta; Rules = Z(K) = tr(T^K) = lambda1^K + lambda2^K;
    in the file: two typed-in fractions, their power sum at K = 0, 1 and the sum of their inverses
    Status:   Stdlib
    STATUS: 8 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs.
From Stdlib Require Import Lqa.
Open Scope Q_scope.

(* ================================================================== *)
(*  ISING TRANSFER MATRIX EIGENVALUES (2-state, coupling J=1)         *)
(*  T = [[e^J, e^{-J}], [e^{-J}, e^J]]                               *)
(*  Formulas: 2*cosh(J) and 2*sinh(J); at J=1 about 3.09 and 2.35     *)
(*  (numerical, not a theorem); 313/115, 137/115 below are typed in   *)
(* ================================================================== *)

Definition lambda1_ising : Q := 313#115.
Definition lambda2_ising : Q := 137#115.

Fixpoint qpow (x : Q) (n : nat) : Q :=
  match n with
  | O => 1
  | S k => x * qpow x k
  end.

(* Z_ising K = lambda1^K + lambda2^K for the two typed-in fractions; no matrix or states here *)
Definition Z_ising (K : nat) : Q :=
  qpow lambda1_ising K + qpow lambda2_ising K.

Lemma Z_ising_1 : Z_ising 1%nat == 450#115.
Proof. vm_compute. reflexivity. Qed.

Lemma Z_ising_0 : Z_ising O == 2.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  SPECTRAL ZETA ANALOGY                                              *)
(*  zeta_T(s) = sum_i lambda_i^{-s}                                   *)
(*  For Ising: zeta_T(1) = 1/lambda1 + 1/lambda2                     *)
(* ================================================================== *)

Definition spectral_zeta_1 : Q :=
  (1 / lambda1_ising) + (1 / lambda2_ising).

Lemma spectral_zeta_1_val : spectral_zeta_1 == 51750#42881.
Proof. unfold spectral_zeta_1, lambda1_ising, lambda2_ising. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  lambda2 < lambda1 for the two typed-in fractions                  *)
(* ================================================================== *)

Lemma lambda1_dominates : lambda2_ising < lambda1_ising.
Proof. unfold lambda1_ising, lambda2_ising. lra. Qed.

Lemma eigenvalue_ratio_less_1 :
  lambda2_ising < lambda1_ising.
Proof. unfold lambda1_ising, lambda2_ising. lra. Qed.

(* The fraction 137/313; its equality with lambda2/lambda1 is not stated as a lemma *)
Definition ising_correlation_rate : Q := 137#313.

Lemma correlation_rate_positive : 0 < ising_correlation_rate.
Proof. unfold ising_correlation_rate. lra. Qed.

Lemma correlation_rate_less_1 : ising_correlation_rate < 1.
Proof. unfold ising_correlation_rate. lra. Qed.

Theorem ising_zeta_synthesis :
  Z_ising O == 2 /\
  lambda2_ising < lambda1_ising /\
  0 < ising_correlation_rate /\
  ising_correlation_rate < 1.
Proof.
  split; [exact Z_ising_0|].
  split; [exact eigenvalue_ratio_less_1|].
  split; [exact correlation_rate_positive|].
  exact correlation_rate_less_1.
Qed.
