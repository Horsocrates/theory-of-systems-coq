(** * HydrogenCorrection.v -- Labels for convergence rates, assigned to lattice models
    Elements: SpectralClass, classify functions, comparison lemmas
    Roles:    Polynomial label (hydrogen), exponential label (Ising), typed in
    Rules:    The labels differ; convergence of the models is not proved here
    Status:   Stdlib
    STATUS: 10 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

(* ================================================================== *)
(*  SPECTRAL CLASSIFICATION                                            *)
(* ================================================================== *)

Inductive SpectralClass : Set :=
  | Polynomial : Q -> SpectralClass   (* rate = power *)
  | Exponential : Q -> SpectralClass  (* rate = base *)
  | Logarithmic : SpectralClass.

(** Hydrogen: label Polynomial 2 (error ~ 1/M² is assigned, not proved) *)
Definition hydrogen_class : SpectralClass := Polynomial 2.

(** Ising: label Exponential 28/37 (assigned, not proved) *)
Definition ising_class : SpectralClass := Exponential (28#37).

(** Harmonic oscillator: label Polynomial 2 (assigned, not proved) *)
Definition harmonic_class : SpectralClass := Polynomial 2.

(* ================================================================== *)
(*  RATE EXTRACTION                                                    *)
(* ================================================================== *)

Definition extract_rate (c : SpectralClass) : Q :=
  match c with
  | Polynomial r => r
  | Exponential r => r
  | Logarithmic => 0
  end.

Lemma hydrogen_rate : extract_rate hydrogen_class == 2.
Proof. vm_compute. reflexivity. Qed.

Lemma ising_rate : extract_rate ising_class == 28#37.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  CLASSIFICATION PREDICATES                                          *)
(* ================================================================== *)

Definition is_polynomial (c : SpectralClass) : bool :=
  match c with
  | Polynomial _ => true
  | _ => false
  end.

Definition is_exponential (c : SpectralClass) : bool :=
  match c with
  | Exponential _ => true
  | _ => false
  end.

Lemma hydrogen_is_poly : is_polynomial hydrogen_class = true.
Proof. reflexivity. Qed.

Lemma ising_is_exp : is_exponential ising_class = true.
Proof. reflexivity. Qed.

Lemma hydrogen_not_exp : is_exponential hydrogen_class = false.
Proof. reflexivity. Qed.

(* ================================================================== *)
(*  CONVERGENCE COMPARISON                                             *)
(* ================================================================== *)

(** The bound 1/M² for the polynomial label with rate 2.
    The argument rate is not used in the formula *)
Definition poly_error_bound (rate : Q) (M : nat) : Q :=
  let Mq := inject_Z (Z.of_nat M) in
  1 / (Mq * Mq).  (* for rate=2 *)

Lemma poly_error_M2 : poly_error_bound 2 2 == 1#4.
Proof. vm_compute. reflexivity. Qed.

Lemma poly_error_M4 : poly_error_bound 2 4 == 1#16.
Proof. vm_compute. reflexivity. Qed.

Lemma poly_error_improves : poly_error_bound 2 4 < poly_error_bound 2 2.
Proof. vm_compute. reflexivity. Qed.

(** The bound base^M; its comparison with 1/M² is not proved here *)
Definition exp_error_bound (base : Q) (M : nat) : Q :=
  let fix pow (n : nat) : Q :=
    match n with O => 1 | S k => base * pow k end
  in pow M.

Lemma exp_error_M2 : exp_error_bound (28#37) 2 == 784#1369.
Proof. vm_compute. reflexivity. Qed.

(** One value: at M = 1 the bound is the base 28/37, less than 1 *)
Lemma exp_base_less_one : exp_error_bound (28#37) 1 < 1.
Proof. vm_compute. reflexivity. Qed.
