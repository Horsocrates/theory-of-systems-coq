(** * IrrationalsClassification.v -- Labels for eleven constants (for gamma irrationality is open)
    Elements: IrrationalStatus, classification of 11 constants, e_process
    Roles:    a label Eliminated, Algebraic or ProcessQ, assigned by hand
    Rules:    the count 5 + 1 + 5 is proved; the grounds stand in comments
    Status:   complete
    STATUS: 15 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith_base Lia Lqa.
From Stdlib Require Import List.
Import ListNotations.
Open Scope Q_scope.

(* ================================================================== *)
(*  Part I: Classification types                                       *)
(* ================================================================== *)

Inductive IrrationalStatus := Eliminated | Algebraic | ProcessQ.

(** Classification of the 11 key irrationals in physics *)
Definition classify_sqrt_pi : IrrationalStatus := Eliminated.
  (* sqrt(pi) appears in Gaussian integrals; eliminated by using Slater basis *)
Definition classify_pi : IrrationalStatus := ProcessQ.
  (* pi as process: Leibniz/Machin series gives Q approximation at each step *)
Definition classify_e : IrrationalStatus := ProcessQ.
  (* e as process: partial sums of 1/k! *)
Definition classify_sqrt2 : IrrationalStatus := Algebraic.
  (* sqrt(2) is algebraic: root of x^2 - 2 *)
Definition classify_sqrt3 : IrrationalStatus := Eliminated.
  (* sqrt(3) in angular factors: eliminated when using |Y|^2 *)
Definition classify_ln2 : IrrationalStatus := ProcessQ.
  (* ln(2) as process: alternating harmonic series *)
Definition classify_phi : IrrationalStatus := ProcessQ.
  (* golden ratio: Fibonacci ratio process *)
Definition classify_euler_gamma : IrrationalStatus := ProcessQ.
  (* Euler-Mascheroni: partial sums of (H_n - ln n) *)
Definition classify_sqrt_2pi : IrrationalStatus := Eliminated.
  (* sqrt(2*pi) in Stirling: eliminated in ratios *)
Definition classify_4pi : IrrationalStatus := Eliminated.
  (* 4*pi in Coulomb: absorbed into coupling constant definition *)
Definition classify_pi_sq : IrrationalStatus := Eliminated.
  (* pi^2 in Casimir: eliminated in lattice formulation *)

(* ================================================================== *)
(*  Part II: Counting lemmas                                           *)
(* ================================================================== *)

Definition all_classifications : list IrrationalStatus :=
  [classify_sqrt_pi; classify_pi; classify_e; classify_sqrt2;
   classify_sqrt3; classify_ln2; classify_phi; classify_euler_gamma;
   classify_sqrt_2pi; classify_4pi; classify_pi_sq].

Fixpoint count_status (s : IrrationalStatus) (l : list IrrationalStatus) : nat :=
  match l with
  | [] => O
  | x :: xs =>
    match x, s with
    | Eliminated, Eliminated => S (count_status s xs)
    | Algebraic, Algebraic => S (count_status s xs)
    | ProcessQ, ProcessQ => S (count_status s xs)
    | _, _ => count_status s xs
    end
  end.

Lemma eliminated_count :
  (count_status Eliminated all_classifications = 5)%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma algebraic_count :
  (count_status Algebraic all_classifications = 1)%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma process_count :
  (count_status ProcessQ all_classifications = 5)%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma total_classified :
  (length all_classifications = 11)%nat.
Proof. vm_compute. reflexivity. Qed.

(** The three counts add up to the length, as for any list of these labels *)
Lemma no_fundamental_irrationals :
  (count_status Eliminated all_classifications +
   count_status Algebraic all_classifications +
   count_status ProcessQ all_classifications =
   length all_classifications)%nat.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  Part III: e as Q-process                                           *)
(* ================================================================== *)

(** Factorial (local, nat->Q) *)
Fixpoint local_qfact (n : nat) : Q :=
  match n with
  | O => 1
  | S k => inject_Z (Z.of_nat (S k)) * local_qfact k
  end.

(** Partial sum of e = sum_{k=0}^{K-1} 1/k! *)
Fixpoint e_partial (K : nat) : Q :=
  match K with
  | O => 0
  | S k => e_partial k + 1 / local_qfact k
  end.

(* e_partial K = sum_{k=0}^{K-1} 1/k!
   e_partial 3 = 1 + 1 + 1/2 = 5/2
   e_partial 4 = 5/2 + 1/6 = 8/3
   e_partial 5 = 8/3 + 1/24 = 65/24 *)
Definition e_4 : Q := e_partial (S (S (S (S O)))).
Definition e_5 : Q := e_partial (S (S (S (S (S O))))).

Lemma e_4_value : e_4 == (8#3).
Proof. vm_compute. reflexivity. Qed.

Lemma e_5_value : e_5 == (65#24).
Proof. vm_compute. reflexivity. Qed.

(** One comparison: the sum of 4 terms is less than the sum of 5 terms *)
Lemma e_monotone : (e_4 < e_5)%Q.
Proof. vm_compute. reflexivity. Qed.

(** The sums of 1, 2, 3 terms increase; e itself is a role-limit *)
Lemma e_process_refines :
  (e_partial (S O) < e_partial (S (S O)))%Q /\
  (e_partial (S (S O)) < e_partial (S (S (S O))))%Q.
Proof.
  split; vm_compute; reflexivity.
Qed.

(** e_partial 1 = 1/0! = 1 *)
Lemma e_1_value : e_partial (S O) == 1.
Proof. vm_compute. reflexivity. Qed.

(** e_partial 2 = 1 + 1 = 2 *)
Lemma e_2_value : e_partial (S (S O)) == 2.
Proof. vm_compute. reflexivity. Qed.

(** e_partial 3 = 2 + 1/2 = 5/2 *)
Lemma e_3_value : e_partial (S (S (S O))) == (5#2).
Proof. vm_compute. reflexivity. Qed.

(** Classification is exhaustive: every status appears *)
Lemma all_statuses_present :
  (count_status Eliminated all_classifications >= 1)%nat /\
  (count_status Algebraic all_classifications >= 1)%nat /\
  (count_status ProcessQ all_classifications >= 1)%nat.
Proof. vm_compute. repeat split; lia. Qed.

(** Eliminated has 5 labels: more than Algebraic (1), equal to ProcessQ (5) *)
Lemma eliminated_is_largest :
  (count_status Eliminated all_classifications >=
   count_status Algebraic all_classifications)%nat /\
  (count_status Eliminated all_classifications >=
   count_status ProcessQ all_classifications)%nat.
Proof. vm_compute. split; lia. Qed.

(** The sum of 3 terms is above 2 and the sum of 5 terms is below 3 *)
Lemma e_bounded :
  (2 < e_partial (S (S (S O))))%Q /\
  (e_partial (S (S (S (S (S O))))) < 3)%Q.
Proof. split; vm_compute; reflexivity. Qed.

