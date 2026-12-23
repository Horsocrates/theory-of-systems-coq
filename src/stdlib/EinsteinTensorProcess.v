(** * EinsteinTensorProcess.v — the function 2M/r³ on shells and checks with 22/7
    Elements: einstein_G, einstein_process, deficit_angle_at_valence_6_again
    Roles:    einstein_G and einstein_with_matter are given formulas, not derived ones
    Rules:    Values at k = 9, 14, 19; angle arithmetic at valence 6 and 5
    Status:   Stdlib (Gap C.1)
    STATUS: 16 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith.
From Stdlib Require Import Lia.
From Stdlib Require Import Lqa.
From Stdlib Require Import ZArith.

Open Scope Q_scope.

(* ================================================================== *)
(*  REPLICATED DEFINITIONS                                             *)
(* ================================================================== *)

(** Replicated from ProcessSchwarzschildRegge, ProcessRegge *)
Definition shell_radius (ell : Q) (k : nat) : Q :=
  inject_Z (Z.of_nat (S k)) * ell.

Definition schwarzschild_factor (M ell : Q) (k : nat) : Q :=
  1 - 2 * M / shell_radius ell k.

(** Replicated from ProcessRegge *)
Definition equilateral_angle : Q := 22 # 21.
Definition two_pi_approx : Q := 2 * (22 # 7).
Definition deficit_angle (valence : nat) : Q :=
  two_pi_approx - inject_Z (Z.of_nat valence) * equilateral_angle.

(** κ = 1/10 and π ≈ 22/7 are entered here as numbers *)
Definition kappa_local : Q := 1 # 10.
Definition pi_local : Q := 22 # 7.

(* ================================================================== *)
(*  EINSTEIN TENSOR AT EACH SHELL                                      *)
(* ================================================================== *)

(** ★ The function 2M/r³ at r = (k+1)*ell; the Einstein tensor itself is not defined here *)
Definition einstein_G (M ell : Q) (k : nat) : Q :=
  2 * M / (shell_radius ell k * shell_radius ell k * shell_radius ell k).

(** Concrete values *)
Lemma G_at_K9 : einstein_G 5 1 9 == 1 # 100.
Proof. unfold einstein_G, shell_radius. vm_compute. reflexivity. Qed.

Lemma G_at_K14 : einstein_G 5 1 14 == 2 # 675.
Proof. unfold einstein_G, shell_radius. vm_compute. reflexivity. Qed.

Lemma G_at_K19 : einstein_G 5 1 19 == 1 # 800.
Proof. unfold einstein_G, shell_radius. vm_compute. reflexivity. Qed.

(** G decreasing: G(k+1) < G(k) for concrete case *)
Lemma G_decreasing_9_10 : einstein_G 5 1 10 < einstein_G 5 1 9.
Proof.
  assert (H10 : einstein_G 5 1 10 == 10 # 1331) by (unfold einstein_G, shell_radius; vm_compute; reflexivity).
  assert (H9 : einstein_G 5 1 9 == 1 # 100) by exact G_at_K9.
  lra.
Qed.

Lemma G_decreasing_14_15 : einstein_G 5 1 15 < einstein_G 5 1 14.
Proof.
  assert (H15 : einstein_G 5 1 15 == 10 # 4096) by (unfold einstein_G, shell_radius; vm_compute; reflexivity).
  assert (H14 : einstein_G 5 1 14 == 2 # 675) by exact G_at_K14.
  lra.
Qed.

(** G as process *)
Definition einstein_process (M ell : Q) (k : nat) : Q :=
  einstein_G M ell k.

(* ================================================================== *)
(*  ANGLE ARITHMETIC AT VALENCE 6 AND 5                                *)
(* ================================================================== *)

(** ★ Valence 6: six angles 22/21 add up to 2 * 22/7; Ricci flatness is not modelled *)
Lemma deficit_flat : deficit_angle 6 == 0.
Proof. unfold deficit_angle, two_pi_approx, equilateral_angle. unfold Qeq. simpl. lia. Qed.

(** Curved: valence 5 → positive deficit *)
Lemma deficit_curved : deficit_angle 5 == 22 # 21.
Proof. unfold deficit_angle, two_pi_approx, equilateral_angle. unfold Qeq. simpl. lia. Qed.

Theorem deficit_angle_at_valence_6_again :
  deficit_angle 6 == 0.
Proof. exact deficit_flat. Qed.

(* ================================================================== *)
(*  A FUNCTION WITH ONE NONZERO SHELL                                   *)
(* ================================================================== *)

(** 8 * (22/7) * kappa * M at the shell k_source, 0 elsewhere; not compared with einstein_G *)
Definition einstein_with_matter (M kappa : Q) (k k_source : nat) : Q :=
  if Nat.eqb k k_source then
    8 * pi_local * kappa * M
  else 0.

Lemma vacuum_outside_source : forall M kappa k ks,
  (k <> ks)%nat -> einstein_with_matter M kappa k ks == 0.
Proof.
  intros M kappa k ks Hneq.
  unfold einstein_with_matter.
  assert (Hf : Nat.eqb k ks = false).
  { apply Nat.eqb_neq. exact Hneq. }
  rewrite Hf. reflexivity.
Qed.

Lemma matter_at_source : forall M kappa ks,
  einstein_with_matter M kappa ks ks == 8 * pi_local * kappa * M.
Proof.
  intros. unfold einstein_with_matter.
  rewrite Nat.eqb_refl. reflexivity.
Qed.

(** matter_at_source for M = 5, kappa_local = 1/10 *)
Lemma kappa_in_einstein :
  einstein_with_matter 5 kappa_local 0 0 == 8 * pi_local * kappa_local * 5.
Proof. apply matter_at_source. Qed.

(** Concrete value *)
Lemma einstein_matter_concrete :
  einstein_with_matter 5 (1#10) 0 0 == 88 # 7.
Proof.
  unfold einstein_with_matter, pi_local. simpl.
  vm_compute. reflexivity.
Qed.

(* ================================================================== *)
(*  SCHWARZSCHILD VERIFICATION                                         *)
(* ================================================================== *)

Lemma schwarz_at_K9 : schwarzschild_factor 5 1 9 == 0.
Proof. unfold schwarzschild_factor, shell_radius. vm_compute. reflexivity. Qed.

Lemma schwarz_at_K14 : schwarzschild_factor 5 1 14 == 1 # 3.
Proof. unfold schwarzschild_factor, shell_radius. vm_compute. reflexivity. Qed.

Lemma schwarz_at_K19 : schwarzschild_factor 5 1 19 == 1 # 2.
Proof. unfold schwarzschild_factor, shell_radius. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  SUMMARY                                                            *)
(* ================================================================== *)

Theorem einstein_tensor_summary :
  (* Angle arithmetic at valence 6 *)
  deficit_angle 6 == 0 /\
  (* One comparison: k = 10 against k = 9 *)
  einstein_G 5 1 10 < einstein_G 5 1 9 /\
  (* Factor 1 - 2M/r at r = 15 and r = 20 *)
  schwarzschild_factor 5 1 14 == 1 # 3 /\
  schwarzschild_factor 5 1 19 == 1 # 2 /\
  (* The number at the source shell *)
  einstein_with_matter 5 (1#10) 0 0 == 88 # 7.
Proof.
  split; [|split; [|split; [|split]]].
  - exact deficit_flat.
  - exact G_decreasing_9_10.
  - exact schwarz_at_K14.
  - exact schwarz_at_K19.
  - exact einstein_matter_concrete.
Qed.

Definition einstein_tensor_count := 16%nat.
