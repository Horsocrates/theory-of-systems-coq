(* R2_ProcessSingularity.v — finite values of one lattice configuration *)
From Stdlib Require Import QArith QArith_base Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessSchwarzschildRegge.
Open Scope Q_scope.

(** ★ FINITE VALUES at M = 5, edge ℓ = 1 *)
(** On lattice: r ≥ ℓ, so each quantity below is a number of Q *)
(** At r = 2M the factor f is 0 *)
(** At the first shell the radius is ℓ (one edge length) *)

(** f(r=2M) = 0 *)
Lemma horizon_finite : schwarzschild_factor 5 1 9 == 0.
Proof. unfold schwarzschild_factor, shell_radius. simpl. field. Qed.

(** Inside "horizon": f < 0 (roles of t,r switch) *)
Lemma inside_horizon_value : schwarzschild_factor 5 1 4 == -(1).
Proof. unfold schwarzschild_factor, shell_radius. simpl. field. Qed.

Lemma inside_horizon : schwarzschild_factor 5 1 4 < 0.
Proof. rewrite inside_horizon_value. lra. Qed.

(** At minimum radius (k=0): r = ℓ *)
Lemma minimum_radius : shell_radius 1 0 == 1.
Proof. unfold shell_radius. simpl. ring. Qed.

(** f at minimum radius: finite (not ∞) *)
Lemma f_at_minimum : schwarzschild_factor 5 1 0 == -(9).
Proof. unfold schwarzschild_factor, shell_radius. simpl. field. Qed.

(** ★ KEY: -9 is a Q number, not ∞ *)
(** In GR: r→0 gives f→-∞ (singularity) *)
(** On lattice: r=ℓ gives f=-9 (finite, just very negative) *)

(** Curvature as deficit/area is not computed in this file *)
(** As ℓ → 0 the values below grow without bound (48M²/ℓ⁶) *)

(** Kretschner scalar K = 48M²/r⁶ in GR → ∞ at r=0 *)
(** On lattice: K(r=ℓ) = 48·25/1 = 1200 (finite!) *)
Definition kretschner_lattice (M ell : Q) (k : nat) : Q :=
  48 * M * M / (shell_radius ell k * shell_radius ell k *
                 shell_radius ell k * shell_radius ell k *
                 shell_radius ell k * shell_radius ell k).

Lemma kretschner_at_min : kretschner_lattice 5 1 0 == 1200.
Proof. unfold kretschner_lattice, shell_radius. simpl. field. Qed.

Lemma kretschner_positive : 0 < kretschner_lattice 5 1 0.
Proof. rewrite kretschner_at_min. lra. Qed.

Lemma kretschner_finite : kretschner_lattice 5 1 0 < 10000.
Proof. rewrite kretschner_at_min. lra. Qed.

(** ★ Summary of the values at the first shell, M = 5, ℓ = 1 *)
Theorem no_singularity_on_lattice :
  (* All quantities finite at minimum radius *)
  schwarzschild_factor 5 1 0 == -(9) /\
  0 < kretschner_lattice 5 1 0 /\
  kretschner_lattice 5 1 0 < 10000 /\
  shell_radius 1 0 == 1.
Proof.
  split; [|split; [|split]].
  - exact f_at_minimum.
  - exact kretschner_positive.
  - exact kretschner_finite.
  - exact minimum_radius.
Qed.

(* 24.12.2026: the counter r2_sing_count := 10 was removed: it did not equal the number of statements proved in this file (9). *)
