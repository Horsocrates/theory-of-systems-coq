(* ProcessUniversality.v *)
(* Phase 1, File 2: Chebyshev values, quaternion laws, the numbers 3/(4β) *)

From Stdlib Require Import QArith QArith_base Lia.
From Stdlib Require Import Lqa.
From ToS Require Import process.ProcessCore.
From ToS Require Import gauge.SU2Characters.
From ToS Require Import algebra.SU2Group.
From ToS Require Import gauge.StrongCoupling.

Open Scope Q_scope.

(* ================================================================== *)
(*  Part I: SU(2) Characters — Chebyshev U_n                         *)
(* ================================================================== *)

(** Chebyshev polynomials of second kind (SU(2) characters) at the point 1 *)
(** Five values are stated: 1, 2, 3, 4, 5; the rule j+1 for every j is not *)
Theorem character_dimensions :
  chebyshev_U 0 1 == 1 /\
  chebyshev_U 1 1 == 2 /\
  chebyshev_U 2 1 == 3 /\
  chebyshev_U 3 1 == 4 /\
  chebyshev_U 4 1 == 5.
Proof.
  split; [|split; [|split; [|split]]].
  - exact U_at_1_0.
  - exact U_at_1_1.
  - exact U_at_1_2.
  - exact U_at_1_3.
  - exact U_at_1_4.
Qed.

(** Recurrence: U_{n+1}(x) = 2x·U_n(x) − U_{n-1}(x) *)
(** Explicit formulas *)
Theorem chebyshev_explicit :
  (forall c, chebyshev_U 0 c == 1) /\
  (forall c, chebyshev_U 1 c == 2 * c) /\
  (forall c, chebyshev_U 2 c == 4 * c * c - 1) /\
  (forall c, chebyshev_U 3 c == 8 * c * c * c - 4 * c).
Proof.
  split; [|split; [|split]].
  - exact U_0.
  - exact U_1.
  - exact U_2.
  - exact U_3.
Qed.

(** U_0(0) = 1 *)
Lemma U0_at_zero : chebyshev_U 0 0 == 1.
Proof. rewrite U_0. reflexivity. Qed.

(** U_1(0) = 0 *)
Lemma U1_at_zero : chebyshev_U 1 0 == 0.
Proof. rewrite U_1. ring. Qed.

(** U_2(0) = −1 *)
Lemma U2_at_zero : chebyshev_U 2 0 == -(1).
Proof. rewrite U_2. ring. Qed.

(* ================================================================== *)
(*  Part II: SU(2) Group = Quaternions                                *)
(* ================================================================== *)

(** Quaternion multiplication: the unit on both sides, associativity *)
Theorem quaternion_group :
  (forall q, qeq (qmul qid q) q) /\
  (forall q, qeq (qmul q qid) q) /\
  (forall p q r, qeq (qmul (qmul p q) r) (qmul p (qmul q r))).
Proof.
  split; [|split].
  - exact qmul_id_l.
  - exact qmul_id_r.
  - exact qmul_assoc.
Qed.

(* ================================================================== *)
(*  Part III: Strong-Coupling Values of the String Tension            *)
(* ================================================================== *)

(** Strong coupling expansion: σ_SC = 3/(4β) *)
Theorem strong_coupling_values :
  string_tension 1 == 3 * (1#4) /\
  string_tension 2 == 3 * (1#8) /\
  string_tension 4 == 3 * (1#16).
Proof.
  unfold string_tension.
  split; [|split]; field.
Qed.

(** σ_SC(1) = 3/4 = 0.750 *)
Lemma sigma_sc_1 : string_tension 1 == 3 # 4.
Proof. unfold string_tension. field. Qed.

(** σ_SC(2) = 3/8 = 0.375 *)
Lemma sigma_sc_2 : string_tension 2 == 3 # 8.
Proof. unfold string_tension. field. Qed.

(** σ_SC(4) = 3/16 = 0.1875 *)
Lemma sigma_sc_4 : string_tension 4 == 3 # 16.
Proof. unfold string_tension. field. Qed.

(** σ_SC positive for β > 0 *)
Lemma sigma_sc_pos : forall beta, 0 < beta -> 0 < string_tension beta.
Proof.
  intros beta Hb. unfold string_tension.
  apply Qmult_lt_0_compat.
  - lra.
  - apply Qinv_lt_0_compat. exact Hb.
Qed.

(** One comparison: σ_SC(2) < σ_SC(1) *)
Lemma sigma_sc_decreasing :
  string_tension 2 < string_tension 1.
Proof.
  rewrite sigma_sc_1, sigma_sc_2. unfold Qlt; simpl; lia.
Qed.

(** ★ The next theorem collects two Chebyshev values, the left unit
    of quaternion multiplication and the number string_tension 1 = 3/4.
    The Wilson expression σ = −ln(I₁/I₀) belongs to ProcessPhysicalSigma.v.
    Here 3/(4β) is positive for β > 0 (sigma_sc_pos); that both expressions
    tend to 0 as β → ∞ is not proved here; that different actions
    give the same physics is a horizon. *)

Theorem chebyshev_quaternion_tension_values :
  chebyshev_U 0 1 == 1 /\
  chebyshev_U 2 1 == 3 /\
  (forall q, qeq (qmul qid q) q) /\
  string_tension 1 == 3 # 4.
Proof.
  split; [|split; [|split]].
  - exact U_at_1_0.
  - exact U_at_1_2.
  - exact qmul_id_l.
  - exact sigma_sc_1.
Qed.

(* 24.12.2026: the counter universality_count := 18 was removed: it did not equal the number of statements proved in this file (13). *)
