(* L5_PhasesSynthesis.v — four separate facts under the names of the L5 phases 3-6 *)
(* E/R/R: Elements = four small definitions; Roles = one fact per phase name; Rules = a conjunction *)
(* Standalone — only Stdlib imports; the files of the phases are not imported *)
(* STATUS: 10 Qed, 0 Admitted, 0 axioms; what the formulas hold: the closing note at the end *)
(* Author: Horsocrates | Date: March 2026 *)

From Stdlib Require Import QArith.
From Stdlib Require Import List.
From Stdlib Require Import Nat.
From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
Import ListNotations.

Open Scope Q_scope.

(** * Four facts under the names of the L5 phases 3-6 *)

(** Phase 3 (the name: Void-Logic Duality): a type with two constructors; they differ *)

Inductive SynthAspect := SContent | SForm.

Lemma synth_ph3_duality : SContent <> SForm.
Proof. discriminate. Qed.

(** Phase 4 (the name: Conservation): f is true from K0 on; the example is the constant true *)

Definition synth_conserved (f : nat -> bool) (K0 : nat) : Prop :=
  f K0 = true /\ forall K, (K0 <= K)%nat -> f K = true.

Lemma synth_ph4_conservation_concrete :
  synth_conserved (fun _ => true) 0.
Proof.
  unfold synth_conserved. split.
  - reflexivity.
  - intros. reflexivity.
Qed.

(** Phase 5 (the name: Energy from Content): rational addition commutes; a + 0 keeps a difference *)

Lemma synth_ph5_energy_commutative : forall a b : Q,
  a + b == b + a.
Proof. intros. unfold Qeq. simpl. lia. Qed.

Lemma synth_ph5_energy_distinct : forall a b : Q,
  ~ (a == b) -> ~ (a + 0 == b + 0).
Proof.
  intros a b Hne Heq. apply Hne.
  unfold Qeq in *. simpl in *. lia.
Qed.

(** Phase 6 (the name: Structure Preservation + Resolution): the head of a list *)

Definition synth_resolve (l : list nat) : option nat :=
  match l with [] => None | x :: _ => Some x end.

Lemma synth_ph6_resolution_total : forall x xs,
  synth_resolve (x :: xs) = Some x.
Proof. reflexivity. Qed.

Lemma synth_ph6_resolution_deterministic : forall l,
  synth_resolve l = synth_resolve l.
Proof. reflexivity. Qed.

(** The four facts side by side: a conjunction; no conjunct is used for another *)

Theorem L5_phases_grand_synthesis :
  SContent <> SForm /\
  synth_conserved (fun _ => true) 0 /\
  (forall a b : Q, a + b == b + a) /\
  (forall x xs, synth_resolve (x :: xs) = Some x).
Proof.
  split. discriminate.
  split. split; [reflexivity | intros; reflexivity].
  split. intros. unfold Qeq. simpl. lia.
  intros; reflexivity.
Qed.

(** * An instance of the fourth fact; the first premise is not used *)

Lemma phases_consistent :
  SContent <> SForm ->
  (forall x xs, synth_resolve (x :: xs) = Some x) ->
  synth_resolve [0%nat] = Some 0%nat.
Proof. intros. apply H0. Qed.

(** * What the formulas hold *)

(** (December 2026.)  The first conjunct of synth_conserved follows from the
    second one at K = K0. *)
Theorem synth_conserved_iff : forall (f : nat -> bool) (K0 : nat),
  synth_conserved f K0 <-> (forall K, (K0 <= K)%nat -> f K = true).
Proof.
  intros f K0. unfold synth_conserved. split.
  - intros [_ H]. exact H.
  - intro H. split; [ apply H; apply Nat.le_refl | exact H ].
Qed.

(** The conclusion of phases_consistent holds with no premise. *)
Theorem phases_consistent_needs_no_premise :
  synth_resolve [0%nat] = Some 0%nat.
Proof. reflexivity. Qed.

(** * Closing note: what the formulas of this file hold *)

(** (Audit of foundation, second reading, step 40, December 2026.)
    1. Four separate facts, one under each phase name:
       - phase 3: SynthAspect has two constructors, and they differ;
       - phase 4: synth_conserved f K0 says that f is true from K0 on;
         the example is the constant true;
       - phase 5: addition of rationals commutes; a + 0 keeps a
         difference;
       - phase 6: synth_resolve returns the head of a list.
    2. The files with these names (L5_Conservation.v,
       L5_StructurePreservation.v, L5_ResolutionGeneral.v;
       VoidLogicDuality.v and EnergyFromContent.v were removed on
       2026-12-26) are not imported: the four definitions here are local.
    3. L5_phases_grand_synthesis is the conjunction of the four facts; no
       conjunct is used for another.
    4. The first conjunct of synth_conserved is covered by the second
       one (synth_conserved_iff).
    5. synth_ph6_resolution_deterministic is of the form x = x.
    6. phases_consistent: its first premise is not used, and the
       conclusion is a computation
       (phases_consistent_needs_no_premise).
    7. That the phases cohere and that no phase contradicts another is
       the reading of the comments.
    PRICE: all 10 statements are closed under the global context. *)
