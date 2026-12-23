(* ProcessZetaConnection.v — two Casimir coefficients and their ratio *)
From Stdlib Require Import QArith QArith_base Lia.
From Stdlib Require Import Lqa.
From ToS Require Import process.ProcessCore.
From ToS Require Import experimental.CasimirProcess.
Open Scope Q_scope.

(** casimir_1d and casimir_3d are zeta_neg 1 and zeta_neg 3 by definition *)
Theorem zeta_casimir :
  casimir_1d == -(1 # 12) /\
  casimir_3d == (1 # 120).
Proof. split; [exact casimir_1d_verified | exact casimir_3d_verified]. Qed.

(** zeta_neg 1 = -1/12: the coefficient casimir_1d *)
(** zeta_neg 3 = 1/120: the coefficient casimir_3d *)
(** zeta_neg 5 = -1/252 is zeta_neg_5 in experimental/ZetaNegative.v *)

(** Zeta as P4 process: zeta_K(s) = Sum_{n=1}^K 1/n^s *)
(** Convergence of {zeta_K(s)} for Re(s) > 1 is not proved here *)
(** Reading through P4: zeta is the process, its value a role-limit *)

(** Li criterion (lambda_n > 0 for all n <-> RH) is not proved here *)
(** li_process of zeta/LiProcess.v is a finite sum over a given list of pairs *)

(** The explicit formula for psi(x) through the zeros rho is not proved here; *)
(** none of its terms is defined in this file *)

Theorem casimir_1d_value_restated :
  casimir_1d == -(1 # 12).
Proof. exact casimir_1d_verified. Qed.

(** Casimir ratio: zeta(-3)/zeta(-1) = (1/120)/(-1/12) = -1/10 *)
Lemma casimir_ratio : experimental.CasimirProcess.casimir_3d / casimir_1d == -(1 # 10).
Proof.
  rewrite casimir_1d_verified, casimir_3d_verified. field.
Qed.

Definition zeta_count := 3%nat.
