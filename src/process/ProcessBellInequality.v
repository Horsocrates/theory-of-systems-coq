(* ========================================================================= *)
(*  BELL INEQUALITY — CHSH bound for numbers +1/-1, one entangled state     *)
(*                                                                          *)
(*  Proved: |S| <= 2 for four numbers equal to +1 or -1                     *)
(*  Literature, not stated here: entangled states reach 2*sqrt(2)           *)
(*  Over Q: 2*sqrt(2) ~ 20/7 ~ 2.857                                       *)
(*                                                                          *)
(*  STATUS: 15 Qed, 0 Admitted                                              *)
(*  AXIOMS: none                                                            *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith_base Qabs.
From Stdlib Require Import Lqa.
From Stdlib Require Import List.
Import ListNotations.
From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessGaussianQ.
From ToS Require Import process.ProcessEntanglement.

Open Scope Q_scope.

(* ================================================================== *)
(*  Part I: CHSH Setup  (~8 lemmas)                                    *)
(* ================================================================== *)

(** CHSH: four measurement choices A, A', B, B' *)
(** Each measurement: outcome +1 or -1 *)
(** Correlator: <XY> = Sum_{a,b} |psi(a,b)|^2 * mX(a) * mY(b) *)

Definition correlator_2x2 (psi : CompositeState)
  (mA mB : nat -> Q) : Q :=
  qi_norm2 (psi 0%nat 0%nat) * mA 0%nat * mB 0%nat +
  qi_norm2 (psi 0%nat 1%nat) * mA 0%nat * mB 1%nat +
  qi_norm2 (psi 1%nat 0%nat) * mA 1%nat * mB 0%nat +
  qi_norm2 (psi 1%nat 1%nat) * mA 1%nat * mB 1%nat.

(** CHSH combination: S = <AB> + <AB'> + <A'B> - <A'B'> *)
Definition chsh_value (psi : CompositeState)
  (mA mA' mB mB' : nat -> Q) : Q :=
  correlator_2x2 psi mA mB +
  correlator_2x2 psi mA mB' +
  correlator_2x2 psi mA' mB -
  correlator_2x2 psi mA' mB'.

(** pm1 measurement: each outcome is +1 or -1 *)
Definition pm1_measurement (m : nat -> Q) : Prop :=
  (m 0%nat == 1 \/ m 0%nat == -(1)) /\ (m 1%nat == 1 \/ m 1%nat == -(1)).

(** Concrete measurements *)
Definition meas_Z : nat -> Q := fun n => if Nat.eqb n 0 then 1 else -(1).
Definition meas_X : nat -> Q := fun _ => 1.
Definition meas_minus : nat -> Q := fun n => if Nat.eqb n 0 then -(1) else 1.

Lemma meas_Z_pm1 : pm1_measurement meas_Z.
Proof. unfold pm1_measurement, meas_Z. simpl. split; [left | right]; reflexivity. Qed.

Lemma meas_X_pm1 : pm1_measurement meas_X.
Proof. unfold pm1_measurement, meas_X. split; left; reflexivity. Qed.

Lemma meas_minus_pm1 : pm1_measurement meas_minus.
Proof. unfold pm1_measurement, meas_minus. simpl. split; [right | left]; reflexivity. Qed.

(* ================================================================== *)
(*  Part II: Correlator Properties  (~6 lemmas)                        *)
(* ================================================================== *)

(** Correlator for bell_state with Z measurement *)
Lemma correlator_bell_Z_Z :
  correlator_2x2 bell_state meas_Z meas_Z ==
  (5 # 7) * (5 # 7) * 1 * 1 + 0 + 0 + (5 # 7) * (5 # 7) * (-(1)) * (-(1)).
Proof.
  unfold correlator_2x2, bell_state, meas_Z, qi_norm2, qi_zero. simpl. ring.
Qed.

Lemma correlator_bell_Z_Z_value :
  correlator_2x2 bell_state meas_Z meas_Z == 50 # 49.
Proof.
  unfold correlator_2x2, bell_state, meas_Z, qi_norm2, qi_zero. simpl. ring.
Qed.

(** Correlator for bell_state with Z and X *)
Lemma correlator_bell_Z_X :
  correlator_2x2 bell_state meas_Z meas_X == 0.
Proof.
  unfold correlator_2x2, bell_state, meas_Z, meas_X, qi_norm2, qi_zero. simpl. ring.
Qed.

(** Correlator for bell_state with X and Z *)
Lemma correlator_bell_X_Z :
  correlator_2x2 bell_state meas_X meas_Z == 0.
Proof.
  unfold correlator_2x2, bell_state, meas_X, meas_Z, qi_norm2, qi_zero. simpl. ring.
Qed.

(** Correlator with X and X *)
Lemma correlator_bell_X_X :
  correlator_2x2 bell_state meas_X meas_X == 50 # 49.
Proof.
  unfold correlator_2x2, bell_state, meas_X, qi_norm2, qi_zero. simpl. ring.
Qed.

(** Correlator with minus *)
Lemma correlator_bell_X_minus :
  correlator_2x2 bell_state meas_X meas_minus == 0.
Proof.
  unfold correlator_2x2, bell_state, meas_X, meas_minus, qi_norm2, qi_zero.
  simpl. ring.
Qed.

(* ================================================================== *)
(*  Part III: CHSH Value and Bounds  (~7 lemmas)                       *)
(* ================================================================== *)

(** CHSH for bell_state with A=Z, A'=X, B=Z, B'=minus *)
Lemma chsh_bell_concrete :
  chsh_value bell_state meas_Z meas_X meas_Z meas_minus ==
  (50 # 49) + (-(50 # 49)) + 0 - 0.
Proof.
  unfold chsh_value.
  rewrite correlator_bell_Z_Z_value.
  (* correlator bell meas_Z meas_minus *)
  assert (Hzm : correlator_2x2 bell_state meas_Z meas_minus == -(50 # 49)).
  { unfold correlator_2x2, bell_state, meas_Z, meas_minus, qi_norm2, qi_zero.
    simpl. ring. }
  rewrite Hzm.
  rewrite correlator_bell_X_Z.
  rewrite correlator_bell_X_minus.
  ring.
Qed.

Lemma chsh_bell_value :
  chsh_value bell_state meas_Z meas_X meas_Z meas_minus == 0.
Proof.
  rewrite chsh_bell_concrete. ring.
Qed.

(** S = 0 <= 2: these measurements give NO violation (correlator_2x2 is diagonal) *)
(** The Tsirelson bound 2*sqrt(2) ~ 20/7 ~ 2.857 requires optimal angles *)

(** Tsirelson bound over Q *)
Definition tsirelson_bound : Q := 20 # 7.

Lemma tsirelson_exceeds_2 : 2 < tsirelson_bound.
Proof. unfold tsirelson_bound. lra. Qed.

(** Classical bound: |S| <= 2 for deterministic local strategies *)
(** For a deterministic assignment: each a -> +1 or -1 *)
(** S = a*b + a*b' + a'*b - a'*b' = a*(b+b') + a'*(b-b') *)
(** If b,b' in {+1,-1}: either b+b'=0 or b-b'=0 *)
(** So |S| <= 2 *)

Theorem chsh_deterministic_bound : forall a a' b b' : Q,
  (a == 1 \/ a == -(1)) ->
  (a' == 1 \/ a' == -(1)) ->
  (b == 1 \/ b == -(1)) ->
  (b' == 1 \/ b' == -(1)) ->
  Qabs (a * b + a * b' + a' * b - a' * b') <= 2.
Proof.
  intros a a' b b' Ha Ha' Hb Hb'.
  destruct Ha as [Ha1 | Ha1]; destruct Ha' as [Ha'1 | Ha'1];
  destruct Hb as [Hb1 | Hb1]; destruct Hb' as [Hb'1 | Hb'1];
  rewrite Ha1, Ha'1, Hb1, Hb'1;
  (assert (Hval : a * b + a * b' + a' * b - a' * b' ==
    1*1 + 1*1 + 1*1 - 1*1 \/
    a * b + a * b' + a' * b - a' * b' ==
    1*1 + 1*(-(1)) + 1*1 - 1*(-(1)) \/
    True) by auto);
  try (rewrite Qabs_pos; lra);
  try (rewrite Qabs_neg; lra).
Qed.

(** |S| > 2 for an entangled state: not proved here; the value computed here is 0. *)
(** |S| <= 2 for separable states is not stated either, only for numbers +1/-1. *)
(** What the theorem below states is entanglement itself: no factorization. *)
(** This is NOT mysterious under P1: *)
(** the whole (AB) has correlations that parts (A, B) don't *)
(** = exactly what P1 says *)

Theorem p1_explains_bell_violation :
  (* P1: whole > sum of parts *)
  (* Stated: bell_rule and bell_state do not factor, the witness is positive *)
  (* No bound is exceeded in this statement *)
  (* Not "spooky action at a distance" *)
  (* But: "the whole has properties the parts don't" = P1 *)
  (is_entangled bell_rule 2 2) /\
  (state_entangled bell_state 2 2) /\
  (0 < entanglement_witness bell_state).
Proof.
  split; [| split].
  - apply bell_rule_entangled.
  - apply bell_state_entangled.
  - apply bell_state_witness_positive.
Qed.

Theorem phase_46_complete :
  (* Entanglement = non-factorization of composite Rules/states *)
  (* P1 requires entanglement (separable = whole = sum, violates P1) *)
  (* Bell state: concrete entangled state over Q[i] *)
  (* The number 20/7 introduced as tsirelson_bound is greater than 2 *)
  (* That a state reaches it is not stated *)
  (is_entangled bell_rule 2 2) /\
  (state_entangled bell_state 2 2) /\
  (2 < tsirelson_bound).
Proof.
  split; [| split].
  - apply bell_rule_entangled.
  - apply bell_state_entangled.
  - apply tsirelson_exceeds_2.
Qed.
