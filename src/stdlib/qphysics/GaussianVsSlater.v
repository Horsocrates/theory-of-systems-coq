(** * GaussianVsSlater.v -- Values of Slater integrals; the Gaussian side in comments only
    Elements: slater values in Q, overlap ratios; gaussian sqrt(pi) is not formalized here
    Roles:    Slater integrals n!/a^(n+1) are rational for rational a; int exp(-a*r^2) is not (textbook)
    Rules:    ten computed values and signs; sqrt(pi) is a role-limit (textbook, not a lemma here)
    Status:   complete
    STATUS: 10 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith_base Lia Lqa.
Open Scope Q_scope.

(* ================================================================== *)
(*  Part I: Local definitions (avoid stale .vo issues)                 *)
(* ================================================================== *)

(* Replicated from FundamentalIntegral.v *)
Fixpoint qfact_local (n : nat) : Q :=
  match n with
  | O => 1
  | S k => inject_Z (Z.of_nat (S k)) * qfact_local k
  end.

Fixpoint qpow_local (base : Q) (n : nat) : Q :=
  match n with
  | O => 1
  | S k => base * qpow_local base k
  end.

Definition slater_integral_local (n : nat) (alpha : Q) : Q :=
  qfact_local n / qpow_local alpha (S n).

Definition overlap_s_local (ai aj : Q) : Q :=
  2 / qpow_local (ai + aj) (S (S (S O))).

(* ================================================================== *)
(*  Part II: Slater stays in Q                                         *)
(* ================================================================== *)

(** Slater integral with rational exponent gives exact Q *)
Lemma slater_computable_2_3half :
  slater_integral_local (S (S O)) (3#2) == (16#27).
Proof. vm_compute. reflexivity. Qed.

Lemma slater_computable_3_2 :
  slater_integral_local (S (S (S O))) 2 == (3#8).
Proof. vm_compute. reflexivity. Qed.

Lemma slater_computable_2_1 :
  slater_integral_local (S (S O)) 1 == 2.
Proof. vm_compute. reflexivity. Qed.

(* NOT FORMALIZED HERE (textbook fact): the Gaussian integral needs sqrt(pi):
   int_0^inf exp(-alpha*r^2) dr = sqrt(pi)/(2*sqrt(alpha))
   For rational alpha > 0 this is not a rational number, because pi is
   transcendental; in ToS terms sqrt(pi) is a role-limit, not an Element.
   This is the reason for choosing the Slater basis (values in Q) for
   process-based quantum chemistry. *)

(* ================================================================== *)
(*  Part III: Overlap ratios are exact Q                               *)
(* ================================================================== *)

Lemma overlap_ratio_12_vs_11 :
  overlap_s_local 1 2 / overlap_s_local 1 1 == (8#27).
Proof. vm_compute. reflexivity. Qed.

Lemma overlap_ratio_11_vs_22 :
  overlap_s_local 1 1 / overlap_s_local 2 2 == 8.
Proof. vm_compute. reflexivity. Qed.

Lemma overlap_s_half_half :
  overlap_s_local (1#2) (1#2) == 2.
Proof. vm_compute. reflexivity. Qed.

Lemma overlap_s_2_3 :
  overlap_s_local 2 3 == (2#125).
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  Part IV: Positivity of Slater integrals                            *)
(* ================================================================== *)

Lemma slater_positive_2_1 : (0 < slater_integral_local (S (S O)) 1)%Q.
Proof. vm_compute. reflexivity. Qed.

Lemma slater_positive_4_1 : (0 < slater_integral_local (S (S (S (S O)))) 1)%Q.
Proof. vm_compute. reflexivity. Qed.

(** Summary: two Slater values are exact fractions; the Gaussian side is not in the lemma *)
Lemma slater_vs_gaussian_summary :
  slater_integral_local (S (S O)) 1 == 2 /\
  slater_integral_local (S (S (S O))) 2 == (3#8).
Proof. split; vm_compute; reflexivity. Qed.

