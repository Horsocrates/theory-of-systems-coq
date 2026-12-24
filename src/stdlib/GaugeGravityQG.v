(* GaugeGravityQG.v — Z_gauge × Z_grav is positive when both factors are *)
From Stdlib Require Import QArith QArith_base Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import process.ProcessCore.
From ToS Require Import stdlib.QGPathIntegral.
Open Scope Q_scope.

(** Z_total := Z_gauge × Z_grav, a product of two arbitrary rationals *)
Definition unified_Z (Z_gauge Z_grav : Q) : Q := Z_gauge * Z_grav.

Lemma unified_positive : forall Zg Zgr,
  0 < Zg -> 0 < Zgr -> 0 < unified_Z Zg Zgr.
Proof. intros. unfold unified_Z. apply Qmult_lt_0_compat; assumption. Qed.

Lemma unified_factored : forall Zg Zgr,
  unified_Z Zg Zgr == Zg * Zgr.
Proof. intros. reflexivity. Qed.

(** The weight of valence 6 at K = 0, series order M = 0, is 1 *)
Lemma planck_gauge_grav :
  qg_boltzmann 6 0%nat 0%nat 1 == 1.
Proof. exact flat_boltzmann_0_concrete. Qed.

(** Backreaction gauge ↔ gravity is not modelled here: *)
(** a product of the two factors has no cross term *)

Theorem gauge_gravity_unified :
  (forall Zg Zgr, 0 < Zg -> 0 < Zgr -> 0 < unified_Z Zg Zgr) /\
  qg_boltzmann 6 0%nat 0%nat 1 == 1.
Proof. split; [exact unified_positive | exact planck_gauge_grav]. Qed.

(* 24.12.2026: the counter gg_qg_count := 5 was removed: it did not equal the number of statements proved in this file (4). *)
