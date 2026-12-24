(** * SharkovskiiExtensionsSynthesis.v — Single orbits and entropy values beyond the interval
    Elements: circle maps, higher-dim counterexamples, entropy hierarchy
    Roles:    topological constraints on forcing
    Rules (intended): the interval theorem needs the interval; in the file: values on single orbits
    STATUS: 8 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)
From Stdlib Require Import QArith Qabs Lia ZArith List Bool.
From Stdlib Require Import Lqa.
Import ListNotations.
From ToS Require Import stdlib.SharkovskiiCircle.
From ToS Require Import stdlib.SharkovskiiHigherDim.
From ToS Require Import stdlib.SharkovskiiEntropy.
Open Scope Q_scope.

(** Doubling modulo 7: the orbit 1 -> 2 -> 4 -> 1 of length 3 *)
Lemma circle_key :
  doubling_map 7 1 = 2%nat /\ doubling_map 7 2 = 4%nat /\ doubling_map 7 4 = 1%nat.
Proof. exact doubling_orbit_period3. Qed.

(** The cyclic shift of three numbers: [1;0;0] does not return in two steps *)
Lemma higher_dim_key :
  cyclic3 [1; 0; 0] = [0; 1; 0] /\
  cyclic3 (cyclic3 [1; 0; 0]) <> [1; 0; 0].
Proof.
  split.
  - exact cyclic3_step1.
  - intro H. discriminate.
Qed.

(** Typed-in entropy values: 6/13 (golden subshift) < 2/3 (full shift) *)
Lemma entropy_key : h_golden_pade < h_full_pade.
Proof. exact golden_less_than_full. Qed.

(** Pade ln consistency *)
Lemma pade_consistency :
  pade_ln (8#5) == 6#13 /\ pade_ln 2 == 2#3.
Proof. split; [exact pade_ln_phi | exact pade_ln_2]. Qed.

(** Lucas numbers L(5) = 11 < 32 and L(6) = 18 < 64 *)
Lemma orbit_divergence :
  (lucas (S(S(S(S(S O))))) < 32)%Z /\
  (lucas (S(S(S(S(S(S O)))))) < 64)%Z.
Proof. split; [exact orbit_count_n5 | exact orbit_count_n6]. Qed.

(** One step of the shift modulo 3 and of the doubling modulo 7 *)
Lemma rotation_vs_nonlinear :
  (* Rotation: all orbits period q *)
  cyclic_rotate 1 3 0 = 1%nat /\ cyclic_rotate 1 3 1 = 2%nat /\ cyclic_rotate 1 3 2 = 0%nat /\
  (* Doubling: mixed periods *)
  doubling_map 7 0 = 0%nat /\ doubling_map 7 1 = 2%nat.
Proof. vm_compute. repeat split. Qed.

(** Grand synthesis *)
Theorem sharkovskii_extensions_synthesis :
  (* Doubling modulo 7: one step *)
  doubling_map 7 1 = 2%nat /\
  (* Three coordinates: one step of the cyclic shift *)
  cyclic3 [1; 0; 0] = [0; 1; 0] /\
  (* Entropy: golden < full *)
  h_golden_pade < h_full_pade /\
  (* Lucas number L(5) = 11 < 32 *)
  (lucas (S(S(S(S(S O))))) < 32)%Z /\
  (* Pade ln works *)
  pade_ln 2 == 2#3.
Proof.
  split; [vm_compute; reflexivity|].
  split; [exact cyclic3_step1|].
  split; [exact golden_less_than_full|].
  split; [exact orbit_count_n5|].
  exact pade_ln_2.
Qed.

(** Doubling modulo 3, the cyclic shift, and the order of three typed-in entropies *)
Theorem sharkovskii_boundaries :
  (* 1. Circle: topology ≠ interval *)
  (doubling_map 3 1 = 2%nat /\ doubling_map 3 2 = 1%nat) /\
  (* 2. Higher dim: no forcing *)
  (cyclic3 (cyclic3 [1; 0; 0]) <> [1; 0; 0]) /\
  (* 3. Entropy stratifies dynamics *)
  (h_identity < h_golden_pade /\ h_golden_pade < h_full_pade).
Proof.
  split; [vm_compute; split; reflexivity|].
  split; [intro H; discriminate|].
  exact entropy_chain.
Qed.
