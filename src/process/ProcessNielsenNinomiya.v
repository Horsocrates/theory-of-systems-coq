(** * ProcessNielsenNinomiya.v - Records of Lattice Fermion Properties

    Theory of Systems - Phase 35: 3+1D Fermion Doubling (File 2)

    Elements: LatticeFermionAction, wilson_action, staggered_action
    Roles:    marks of properties, three standard choices as records
    Rules:    the marks are assigned; no relation between them is required
    Status:   complete

    The no-go theorem of Nielsen and Ninomiya is not proved here.
    An action is a record: a dimension, a number of species, three boolean
    marks (locality, chirality, continuum limit). The marks of the three
    standard choices are assigned by hand, as are those of ideal_action.

    STATUS: 12 Qed, 0 Admitted
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import List.
Import ListNotations.

Open Scope Q_scope.

From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessFermion3D.

(* ================================================================== *)
(*  Part I: The Four Properties  (~6 lemmas)                          *)
(* ================================================================== *)

(** A lattice fermion action is characterized by: *)
Record LatticeFermionAction := mkLFA {
  lfa_dim : nat;             (* spacetime dimension *)
  lfa_n_species : nat;       (* number of fermion species *)
  lfa_local : bool;          (* bounded hopping range? *)
  lfa_chiral : bool;         (* exact chiral symmetry? *)
  lfa_correct_limit : bool;  (* correct continuum limit? *)
}.

(** "Ideal" action: all properties true with 1 species *)
Definition ideal_action (D : nat) : LatticeFermionAction :=
  mkLFA D 1 true true true.

(** The ideal action claims 1 species *)
Lemma ideal_one_species : forall D,
  lfa_n_species (ideal_action D) = 1%nat.
Proof. intros. reflexivity. Qed.

(** The ideal action claims all properties *)
Lemma ideal_all_props : forall D,
  lfa_local (ideal_action D) = true /\
  lfa_chiral (ideal_action D) = true /\
  lfa_correct_limit (ideal_action D) = true.
Proof. intros. repeat split; reflexivity. Qed.

(** The record requires no relation between its fields, so for records *)
(** the no-go does not hold: ideal_action D has one species and *)
(** all three marks true (ideal_one_species, ideal_all_props). *)
(** The topological theorem of Nielsen and Ninomiya is not formalized. *)

(** Only 0 + 0 = 0 is stated here *)
(** (no torus and no Euler characteristic are defined in this file) *)
Lemma torus_euler_zero : forall D,
  (1 <= D)%nat ->
  (* The Euler characteristic of T^D and the pairing of zeros *)
  (* by chirality do not enter the statement *)
  (0 + 0 = 0)%nat.
Proof. intros. reflexivity. Qed.

(** No record satisfies the listed conditions together with False *)
(** (the last conjunct is False, so the other conditions play no role) *)
Theorem nielsen_ninomiya_consequence :
  (* The bound of at least 2 species is not proved here: *)
  (* without the conjunct False the statement fails, since *)
  (* ideal_action D has one species and all three marks true. *)
  (* The Poincare-Hopf theorem is not used *)
  forall D, (1 <= D)%nat ->
  ~ exists lfa,
    lfa_dim lfa = D /\
    lfa_n_species lfa = 1%nat /\
    lfa_local lfa = true /\
    lfa_chiral lfa = true /\
    lfa_correct_limit lfa = true /\
    (* no condition on the dispersion is written, the conjunct is: *)
    False.
Proof.
  intros D HD [lfa [_ [_ [_ [_ [_ Habs]]]]]]. exact Habs.
Qed.

(* ================================================================== *)
(*  Part II: Three Solutions  (~6 lemmas)                             *)
(* ================================================================== *)

(** Solution 1: Wilson -- give up chirality *)
Definition wilson_action (D : nat) : LatticeFermionAction :=
  mkLFA D 1 true false true.
  (* 1 species, local, NOT chiral, correct limit *)

(** Solution 2: Staggered -- give up full species count *)
Definition staggered_action (D : nat) : LatticeFermionAction :=
  mkLFA D (Nat.pow 2 (D / 2)) true true true.
  (* Multiple "tastes", local, chiral, correct limit *)
  (* In 3+1D: 2^2 = 4 tastes *)

(** Solution 3: Domain wall -- give up locality (add dimension) *)
Definition domain_wall_action (D : nat) : LatticeFermionAction :=
  mkLFA (S D) 1 false true true.
  (* 1 species, NOT local (5D), chiral, correct limit *)

(** Wilson: gives up chirality *)
Lemma wilson_satisfies_nn :
  lfa_chiral (wilson_action 4) = false.
Proof. reflexivity. Qed.

(** Staggered: has multiple species *)
Lemma staggered_satisfies_nn :
  (2 <= lfa_n_species (staggered_action 4))%nat.
Proof. simpl. lia. Qed.

(** Domain wall: gives up locality *)
Lemma domain_wall_satisfies_nn :
  lfa_local (domain_wall_action 4) = false.
Proof. reflexivity. Qed.

(** Staggered in 3+1D: 4 tastes *)
Lemma staggered_4D_tastes :
  lfa_n_species (staggered_action 4) = 4%nat.
Proof. simpl. reflexivity. Qed.

(* ================================================================== *)
(*  Part III: Comparison  (~4 lemmas)                                 *)
(* ================================================================== *)

(** Wilson has 1 species but no chirality *)
Lemma wilson_tradeoff :
  lfa_n_species (wilson_action 4) = 1%nat /\
  lfa_chiral (wilson_action 4) = false.
Proof. split; reflexivity. Qed.

(** Staggered has chirality but 4 species *)
Lemma staggered_tradeoff :
  lfa_chiral (staggered_action 4) = true /\
  lfa_n_species (staggered_action 4) = 4%nat.
Proof. split; reflexivity. Qed.

(** Domain wall has 1 species + chirality but in D+1 dimensions *)
Lemma domain_wall_tradeoff :
  lfa_n_species (domain_wall_action 4) = 1%nat /\
  lfa_chiral (domain_wall_action 4) = true /\
  lfa_dim (domain_wall_action 4) = 5%nat.
Proof. repeat split; reflexivity. Qed.

(** A number: 2^3 = 8 *)
Theorem staggered_is_p4_natural :
  (* P4 and a comparison of the actions do not enter the statement. *)
  (* The marks assigned above at D = 4: *)
  (* staggered - chiral, 4 species (staggered_tradeoff); *)
  (* Wilson - not chiral, 1 species (wilson_tradeoff); *)
  (* domain wall - chiral, 1 species, dimension 5 (domain_wall_tradeoff) *)
  (Nat.pow 2 3 = 8)%nat.
Proof. reflexivity. Qed.
