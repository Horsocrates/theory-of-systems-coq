(** * QuantumClassicalComparison.v -- Two walks compared at K = 3, 4, 5, 7
    Elements: return probability, second moment ratio, asymmetry ratio
    Roles:    typed-in numbers against the classical walk, no general K; that they
              are the moments of the Hadamard walk at K = 5, 7 is not checked here
    Rules:    All comparisons verified at specific K values via exact Q arithmetic
    Status:   complete
    STATUS: 12 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith_base Lia Lqa.
From ToS Require Import stdlib.QuantumWalkDef.
From ToS Require Import stdlib.QuantumWalkSpreading.
Open Scope Q_scope.

(* ------------------------------------------------------------------ *)
(* Difference 1: second moment (not centred) above K at K = 4, 5, 7   *)
(* ------------------------------------------------------------------ *)

Lemma spreading_quantum_faster_K4 :
  sigma2_quantum_4 > sigma2_classical 4%nat.
Proof. unfold sigma2_quantum_4, sigma2_classical, Qlt. simpl. lia. Qed.

Lemma spreading_quantum_faster_K5 :
  second_moment_const_5 > sigma2_classical 5%nat.
Proof. unfold second_moment_const_5, sigma2_classical, Qlt. simpl. lia. Qed.

Lemma spreading_quantum_faster_K7 :
  second_moment_const_7 > sigma2_classical 7%nat.
Proof. unfold second_moment_const_7, sigma2_classical, Qlt. simpl. lia. Qed.

(* The difference at K = 5 is larger than at K = 4 *)
Lemma spreading_advantage_grows :
  second_moment_const_5 - sigma2_classical 5%nat >
  sigma2_quantum_4 - sigma2_classical 4%nat.
Proof. unfold second_moment_const_5, sigma2_quantum_4, sigma2_classical, Qlt. simpl. lia. Qed.

(* ------------------------------------------------------------------ *)
(* Difference 2: ASYMMETRY — quantum P(+1) != P(-1) at K=3           *)
(* ------------------------------------------------------------------ *)

Lemma asymmetry_quantum_K3 :
  ~ (P_K3_plus1 == P_K3_minus1).
Proof. unfold Qeq. simpl. lia. Qed.

Lemma asymmetry_ratio_5_to_1 :
  P_K3_plus1 / P_K3_minus1 == 5.
Proof. vm_compute. reflexivity. Qed.

(* Classical is symmetric *)
Definition P_classical_K3_p1 : Q := 3 # 8.
Definition P_classical_K3_m1 : Q := 3 # 8.

Lemma classical_symmetric_K3 :
  P_classical_K3_p1 == P_classical_K3_m1.
Proof. vm_compute. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Difference 3: RETURN PROBABILITY — 1/8 against 3/8 at K = 4        *)
(* Classical return to origin at K=4 (even): P_c(0,4) = C(4,2)/2^4    *)
(* = 6/16 = 3/8                                                       *)
(* Quantum return to origin at K=4: P_q(0,4) = 2/16 = 1/8            *)
(* ------------------------------------------------------------------ *)

Definition P_return_classical_K4 : Q := 3 # 8.
Definition P_return_quantum_K4 : Q := 1 # 8.

Lemma return_quantum_lower_K4 :
  P_return_quantum_K4 < P_return_classical_K4.
Proof. unfold P_return_quantum_K4, P_return_classical_K4, Qlt. simpl. lia. Qed.

Lemma return_ratio_K4 :
  P_return_classical_K4 / P_return_quantum_K4 == 3.
Proof. vm_compute. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Summary: three differences all verified                             *)
(* ------------------------------------------------------------------ *)

(* The ratio at K = 5 is larger than at K = 4 *)
Lemma spreading_ratio_K5 :
  second_moment_const_5 / sigma2_classical 5%nat > sigma2_quantum_4 / sigma2_classical 4%nat.
Proof. unfold second_moment_const_5, sigma2_quantum_4, sigma2_classical, Qlt. simpl. lia. Qed.

Lemma three_differences :
  (* 1. Spreading: quantum > classical *)
  sigma2_quantum_4 > sigma2_classical 4%nat /\
  (* 2. Asymmetry: quantum breaks symmetry *)
  ~ (P_K3_plus1 == P_K3_minus1) /\
  (* 3. Return: quantum < classical *)
  P_return_quantum_K4 < P_return_classical_K4.
Proof.
  split; [| split].
  - exact spreading_quantum_faster_K4.
  - exact asymmetry_quantum_K3.
  - exact return_quantum_lower_K4.
Qed.

(* Return probability ratio exceeds 1 *)
Lemma return_ratio_exceeds_one :
  P_return_classical_K4 / P_return_quantum_K4 > 1.
Proof. unfold P_return_classical_K4, P_return_quantum_K4, Qlt. simpl. lia. Qed.
