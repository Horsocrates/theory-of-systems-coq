(* QGPathIntegral.v — The weight of a single valence; no sum is formed *)
From Stdlib Require Import QArith QArith_base Lia ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import List. Import ListNotations.
From ToS Require Import process.ProcessCore.
From ToS Require Import stdlib.ProcessWheelerDeWitt.
From ToS Require Import stdlib.I1_FormalPathIntegral.
From ToS Require Import process.ProcessRegge.
Open Scope Q_scope.

(** Below: an action for one valence and its weight exp(-beta * S), truncated. *)
(** The sum over geometries, Z_grav, is not defined here; it is a horizon. *)

Definition qg_action (valence : nat) (K : nat) : Q :=
  inject_Z (Z.of_nat (S K)) * gravity_potential valence 1.

Lemma qg_action_flat : forall K, qg_action 6 K == 0.
Proof. intros. unfold qg_action. rewrite gravity_potential_flat. ring. Qed.

Lemma qg_action_curved_0 : qg_action 5 0%nat == gravity_potential 5 1.
Proof. unfold qg_action. simpl. ring. Qed.

Definition qg_boltzmann (valence : nat) (K M : nat) (beta_grav : Q) : Q :=
  exp_approx (- beta_grav * qg_action valence K) M.

(** Valence 6 has weight 1 at series order M = 0, where every valence has weight 1 *)
Lemma flat_boltzmann_0_concrete :
  qg_boltzmann 6 0%nat 0%nat 1 == 1.
Proof. vm_compute. reflexivity. Qed.

Lemma flat_boltzmann_0_K1 :
  qg_boltzmann 6 1%nat 0%nat 1 == 1.
Proof. vm_compute. reflexivity. Qed.

(** Each weight is a fraction, by its type Q; Z_grav is not in the statement *)
Theorem qg_boltzmann_is_fraction : forall valence K M beta_grav,
  exists (num : Z) (den : BinNums.positive), qg_boltzmann valence K M beta_grav = num # den.
Proof. intros. destruct (qg_boltzmann valence K M beta_grav) as [num den]. exists num, den. reflexivity. Qed.

(** Not proved here: finiteness of a sum over geometries at each K, *)
(** absence of UV divergences, and the lattice as a UV completion. *)
(** The statements of this file speak of one weight at a time. *)
(** The sum itself and its comparison with the continuum are a horizon. *)

Theorem qg_weight_facts_summary :
  qg_action 6 0%nat == 0 /\
  qg_boltzmann 6 0%nat 0%nat 1 == 1 /\
  (forall v K M b, exists (num : Z) (den : BinNums.positive), qg_boltzmann v K M b = num # den).
Proof.
  split; [|split].
  - exact (qg_action_flat 0%nat).
  - exact flat_boltzmann_0_concrete.
  - exact qg_boltzmann_is_fraction.
Qed.

(* 24.12.2026: the counter qg_pi_count := 8 was removed: it did not equal the number of statements proved in this file (6). *)
