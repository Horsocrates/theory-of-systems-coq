(* ProcessGravitonScattering.v — A rational formula read as graviton scattering *)
From Stdlib Require Import QArith QArith_base Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessRegge.
From ToS Require Import process.ProcessGravitonSelfEnergy.

Open Scope Q_scope.

(** A RATIONAL FORMULA CALLED A CROSS-SECTION: THE FLAT VERTEX *)
(**
   σ := |A|² · 1/(K+1), where A = κ · deficit · (1 + correction), all in Q.
   Scattering of gravitons in a theory of gravity remains a horizon. *)

(* ================================================================== *)
(*  Part I: Tree-level amplitude                                       *)
(* ================================================================== *)

(** Graviton on lattice = metric perturbation h *)
(** Vertex = where 4+ edges meet *)
(** Tree amplitude: A_tree = κ · deficit *)

Definition graviton_amplitude_tree (kappa : Q) (valence : nat) : Q :=
  kappa * deficit_angle valence.

Lemma amplitude_flat : graviton_amplitude_tree (1#10) 6 == 0.
Proof. unfold graviton_amplitude_tree. rewrite deficit_flat. ring. Qed.

Lemma amplitude_v4 : graviton_amplitude_tree (1#10) 4 == (1#10) * deficit_angle 4.
Proof. unfold graviton_amplitude_tree. ring. Qed.

Lemma amplitude_v5 : graviton_amplitude_tree (1#10) 5 == (1#10) * (22#21).
Proof. unfold graviton_amplitude_tree. rewrite deficit_5. ring. Qed.

(* ================================================================== *)
(*  Part II: 1-loop correction                                        *)
(* ================================================================== *)

(** From ProcessGravitonSelfEnergy: *)
(** graviton_self_energy(v) = 2·deficit_4d(v)·area_coefficient *)
(** one_loop_correction = gap · self_energy *)
(** G_effective = G_bare · (1 + correction) *)

Definition graviton_amplitude_1loop (kappa gap : Q) (valence : nat) : Q :=
  let a_tree := graviton_amplitude_tree kappa valence in
  let correction := one_loop_correction valence gap in
  a_tree * (1 + correction).

(** The corrected amplitude is rational by its type: *)
(** - Deficit is Q-valued *)
(** - Correction is a product of two rationals, gap and self-energy *)
(** - Gap is Q-valued (289/384) *)

(** At valence=6: deficit=0 → tree=0 → 1-loop=0 (flat space) *)
Lemma one_loop_flat :
  graviton_amplitude_1loop (1#10) (289#384) 6 == 0.
Proof.
  unfold graviton_amplitude_1loop, graviton_amplitude_tree.
  rewrite deficit_flat. ring.
Qed.

(* ================================================================== *)
(*  Part III: Cross-section                                           *)
(* ================================================================== *)

(** σ = |A|² × phase_space *)
(** The factor is given by the formula 1/(K+1); no sum over modes is taken *)

Definition phase_space_factor (K : nat) : Q :=
  1 / inject_Z (Z.of_nat (S K)).

Definition graviton_cross_section (kappa gap : Q) (valence K : nat) : Q :=
  let a := graviton_amplitude_1loop kappa gap valence in
  a * a * phase_space_factor K.

(** Cross-section at flat valence = 0 (no scattering in flat space) *)
Lemma cross_section_flat :
  graviton_cross_section (1#10) (289#384) 6 0 == 0.
Proof.
  unfold graviton_cross_section.
  rewrite one_loop_flat. ring.
Qed.

(** Cross-section at curved vertices: no value is computed here *)
(** Not proved: at valence=5, deficit > 0 → σ > 0 *)

(** Phase space decreases with K (more modes → smaller per-mode) *)
Lemma phase_space_0 : phase_space_factor 0 == 1.
Proof. unfold phase_space_factor. simpl. field. Qed.

Lemma phase_space_1 : phase_space_factor 1 == 1 # 2.
Proof. unfold phase_space_factor. simpl. field. Qed.

Lemma phase_space_decreases :
  phase_space_factor 1 < phase_space_factor 0.
Proof. rewrite phase_space_0, phase_space_1. lra. Qed.

(** ★ SUMMARY: σ = 0 at a flat vertex for K = 0, and the factor at K = 1 is below that at K = 0 *)
(** σ takes values in Q by its type; finiteness of a sum *)
(** or of an integral is not stated *)

Theorem cross_section_flat_and_factor_drop :
  graviton_cross_section (1#10) (289#384) 6 0 == 0 /\
  phase_space_factor 1 < phase_space_factor 0.
Proof.
  split.
  - exact cross_section_flat.
  - exact phase_space_decreases.
Qed.

(** Reflexivity: σ equals itself; that it is rational is its type *)
Lemma cross_section_refl : forall kappa gap valence K,
  graviton_cross_section kappa gap valence K ==
  graviton_cross_section kappa gap valence K.
Proof. intros. reflexivity. Qed.

(** ★ WHAT IS SHOWN AND WHAT IS NOT:
   1. σ is defined by a rational formula, so its values are rational
   2. σ = 0 at valence 6 and K = 0
   3. The factor 1/(K+1) is 1 at K = 0 and 1/2 at K = 1
   4. No value of σ at a curved vertex is computed
   5. No sum over modes and no integral enters the definition

   Finiteness here is the type Q, not a theorem.
   A comparison with other approaches to quantum gravity
   remains a horizon. *)

Theorem cross_section_flat_and_factor_one :
  graviton_cross_section (1#10) (289#384) 6 0 == 0 /\
  phase_space_factor 0 == 1.
Proof.
  split.
  - exact cross_section_flat.
  - exact phase_space_0.
Qed.

Definition graviton_scattering_count := 12%nat.
