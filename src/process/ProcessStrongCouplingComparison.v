(** * ProcessStrongCouplingComparison.v -- Our sigma vs strong coupling

    Theory of Systems -- Process Physics (Wave 1, Phase A3)

    Elements: sigma_sc = 3/(4*beta), comparison with sigma_phys
    Roles:    comparison of two approximations of one tension
    Rules:    at order 1 sigma_phys < sigma_sc at the three points checked
    Status:   complete

    STATUS: 9 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import List.
Import ListNotations.

Open Scope Q_scope.

From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessStringTension.
From ToS Require Import process.ProcessPhysicalSigma.

(* ================================================================== *)
(*  Part I: Strong Coupling Expansion Values                          *)
(* ================================================================== *)

(** Strong coupling: sigma_SC(beta) = 3/(4*beta) *)
(** This is the standard analytical approximation *)
Definition sigma_sc (beta : Q) : Q := (3 # 4) / beta.

Lemma sigma_sc_beta1 : sigma_sc 1 == 3 # 4.
Proof. unfold sigma_sc, Qdiv, Qeq. simpl. lia. Qed.

Lemma sigma_sc_beta2 : sigma_sc 2 == 3 # 8.
Proof. unfold sigma_sc. unfold Qdiv, Qeq. simpl. lia. Qed.

Lemma sigma_sc_positive : forall beta, 0 < beta -> 0 < sigma_sc beta.
Proof.
  intros beta Hb. unfold sigma_sc.
  apply Qlt_shift_div_l; [exact Hb |]. lra.
Qed.

(* ================================================================== *)
(*  Part II: Comparison at beta=1                                     *)
(* ================================================================== *)

(** Our sigma_phys(M=1, order 1) = 11/20 = 0.55 *)
(** Strong coupling sigma_sc = 3/4 = 0.75 *)
(** Exact ~ 0.807 (numerical value, not a theorem) *)
(** Both are BELOW exact. *)
(** sigma_sc is CLOSER at order 1... *)
(** The FULL sum ln(20/9) ~ 0.799 is a numerical value; not compared here *)

Lemma sc_exceeds_phys_order1_beta1 :
  sigma_phys 1 1 1 < sigma_sc 1.
Proof.
  assert (H1 := sigma_phys_b1_M1_order1). assert (H2 := sigma_sc_beta1). lra.
Qed.

(** At M=2: sigma_phys(M=2, order 1) = 269/486 ~ 0.553 *)
(** Still below SC at order 1 (full sum ~ 0.807: numerical value, not a theorem) *)
Lemma sc_exceeds_phys_M2_order1 :
  sigma_phys 1 2 1 < sigma_sc 1.
Proof.
  assert (H1 : sigma_phys 1 2 1 == 269 # 486).
  { unfold sigma_phys, neg_ln_taylor, I0_partial, I1_partial. vm_compute. reflexivity. }
  assert (H2 := sigma_sc_beta1). lra.
Qed.

(** Convergence of the full sum to the exact value is not proved here *)
(** The exact value is the role-limit of the full sums as M grows *)
(** sigma_sc = 3/(4*beta) does not depend on M *)

(** Full sums: M=0: 14% off, M=1: 1% off (numerical values, not theorems) *)
(** SC is ~7% off at beta=1 (numerical value, not a theorem) *)

(* ================================================================== *)
(*  Part III: Comparison at beta=2                                    *)
(* ================================================================== *)

(** sigma_sc(beta=2) = 3/8 = 0.375 *)
(** sigma_phys(beta=2, M=2) order 1 = 8/27 ~ 0.296 *)
(** Exact ~ 0.360 (numerical value, not a theorem) *)

Lemma sc_exceeds_phys_beta2 :
  sigma_phys 2 2 1 < sigma_sc 2.
Proof.
  assert (H1 := sigma_phys_b2_M2_order1). assert (H2 := sigma_sc_beta2). lra.
Qed.

(** sigma_sc(beta=2) - sigma_phys(beta=2, M=2) *)
(** = 3/8 - 8/27 = (81 - 64)/216 = 17/216 *)
Lemma sc_minus_phys_beta2 :
  sigma_sc 2 - sigma_phys 2 2 1 == 17 # 216.
Proof.
  assert (H1 := sigma_phys_b2_M2_order1). assert (H2 := sigma_sc_beta2). lra.
Qed.

(* ================================================================== *)
(*  Part IV: Summary                                                  *)
(* ================================================================== *)

(** sigma_phys at beta=1, order 1 grows over M = 0, 1, 2 *)
(** sigma_sc does not depend on M *)
(** That sigma_phys is closer to the exact value is not proved here *)

Theorem sigma_phys_grows_M0_M1_M2 :
  (* M=0 -> M=1 -> M=2: sigma increases monotonically *)
  sigma_phys 1 0 1 < sigma_phys 1 1 1 /\
  sigma_phys 1 1 1 < sigma_phys 1 2 1.
Proof.
  split.
  - exact sigma_phys_b1_increases.
  - assert (H1 := sigma_phys_b1_M1_order1).
    assert (H2 : sigma_phys 1 2 1 == 269 # 486).
    { unfold sigma_phys, neg_ln_taylor, I0_partial, I1_partial. vm_compute. reflexivity. }
    lra.
Qed.

Theorem phase_A3_complete :
  (* Strong coupling: sigma_sc = 3/4 at beta=1 *)
  sigma_sc 1 == 3 # 4 /\
  (* Our sigma grows: M=0 < M=1 < M=2 *)
  sigma_phys 1 0 1 < sigma_phys 1 1 1 /\
  sigma_phys 1 1 1 < sigma_phys 1 2 1 /\
  (* At M=1, order 1, our value is below SC *)
  sigma_phys 1 1 1 < sigma_sc 1.
Proof.
  split; [| split; [| split]].
  - exact sigma_sc_beta1.
  - exact sigma_phys_b1_increases.
  - destruct sigma_phys_grows_M0_M1_M2 as [_ H]. exact H.
  - exact sc_exceeds_phys_order1_beta1.
Qed.
