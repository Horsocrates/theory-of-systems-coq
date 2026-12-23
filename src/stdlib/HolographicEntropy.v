(** * HolographicEntropy.v — The Bekenstein-Hawking Area Formula S = A / (4G) over Q
    Elements: sphere_area_coefficient, G_newton, four_G_newton, bekenstein_entropy
    Roles:    entropy is the area divided by 4G; the number 4 is set by definition
    Rules:    S = A / (4G) with the chosen value G = 1/100; computations over Q
    Status:   complete
    STATUS: 12 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith_base Lia.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.DistinctionAsBoundary.
Open Scope Q_scope.

(* ================================================================== *)
(*  Part I: Physical Constants (rationalized units)                    *)
(* ================================================================== *)

(** The number 4, set by definition. Reading it as 2 x 2 distinctions
    is an interpretation; its derivation is a horizon. *)
Definition sphere_area_coefficient : Q := 4.

(** A chosen value: G = (1/10)^2 = 1/100; the physical constant is a horizon. *)
Definition G_newton : Q := (1#10) * (1#10).

Lemma G_newton_value : G_newton == 1 # 100.
Proof. unfold G_newton. vm_compute. reflexivity. Qed.

Lemma G_newton_positive : 0 < G_newton.
Proof. unfold G_newton. reflexivity. Qed.

(** 4G, the denominator of S = A / (4G); the usual Planck area is G (hbar = c = 1). *)
Definition four_G_newton : Q := sphere_area_coefficient * G_newton.

Lemma four_G_newton_value : four_G_newton == 1 # 25.
Proof. unfold four_G_newton, sphere_area_coefficient, G_newton. vm_compute. reflexivity. Qed.

Lemma four_G_newton_positive : 0 < four_G_newton.
Proof. unfold four_G_newton, sphere_area_coefficient, G_newton. reflexivity. Qed.

(* ================================================================== *)
(*  Part II: Bekenstein-Hawking Entropy                                *)
(* ================================================================== *)

(** The area formula, set by definition: S = A / (4G) = A / four_G_newton. *)
Definition bekenstein_entropy (area : Q) : Q := area / four_G_newton.

Lemma entropy_unit_sphere : bekenstein_entropy 1 == 25.
Proof.
  unfold bekenstein_entropy, four_G_newton, sphere_area_coefficient, G_newton.
  vm_compute. reflexivity.
Qed.

Lemma entropy_zero : bekenstein_entropy 0 == 0.
Proof.
  unfold bekenstein_entropy, four_G_newton, sphere_area_coefficient, G_newton.
  vm_compute. reflexivity.
Qed.

Lemma entropy_nonneg_area : forall a : Q, 0 <= a -> 0 <= bekenstein_entropy a.
Proof.
  intros a Ha.
  unfold bekenstein_entropy.
  apply Qle_shift_div_l.
  - apply four_G_newton_positive.
  - ring_simplify. exact Ha.
Qed.

(* ================================================================== *)
(*  Part III: Scaling and Binary Origin                                *)
(* ================================================================== *)

(** One case of linearity: area 4 against area 1 (general: entropy_additive). *)
Lemma entropy_scaling : bekenstein_entropy 4 == 4 * bekenstein_entropy 1.
Proof.
  unfold bekenstein_entropy, four_G_newton, sphere_area_coefficient, G_newton.
  vm_compute. reflexivity.
Qed.

(** An equality of numbers: 4 = 2 x 2; distinctions are not in the statement. *)
Lemma area_law_factor_eq_2x2 : sphere_area_coefficient == inject_Z (Z.of_nat (2 * 2)).
Proof. unfold sphere_area_coefficient. vm_compute. reflexivity. Qed.

Lemma entropy_additive : forall a b : Q,
  bekenstein_entropy (a + b) == bekenstein_entropy a + bekenstein_entropy b.
Proof.
  intros a b. unfold bekenstein_entropy. field.
  unfold four_G_newton, sphere_area_coefficient, G_newton.
  discriminate.
Qed.

(* ================================================================== *)
(*  Part IV: Connection to DistinctionAsBoundary                       *)
(* ================================================================== *)

(** Each Planck-area cell on the boundary contributes one unit of entropy. *)
Lemma entropy_counts_cells : forall (n : nat),
  bekenstein_entropy (inject_Z (Z.of_nat n) * four_G_newton) == inject_Z (Z.of_nat n).
Proof.
  intros n. unfold bekenstein_entropy. field.
  unfold four_G_newton, sphere_area_coefficient, G_newton. discriminate.
Qed.

Theorem holographic_constants_summary :
  info_per_distinction == 1 /\
  sphere_area_coefficient == 4 /\
  0 < four_G_newton.
Proof.
  split.
  - unfold info_per_distinction. reflexivity.
  - split.
    + unfold sphere_area_coefficient. reflexivity.
    + exact four_G_newton_positive.
Qed.
