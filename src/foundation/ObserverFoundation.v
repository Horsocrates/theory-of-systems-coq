(* ObserverFoundation.v — an observer as a list of acts (the reading: witness arising from distinction)
    Elements: Observer, ObsState, observe, has, self_witness, simultaneous
    Roles:    the reading: being distinguished = being witness of own existence
    Rules:    an act puts a number in front (the reading: L1 = self-witnessing, L5 = state only grows)
    Status:   Foundation
    STATUS: 23 Qed, 0 Admitted, 0 new axioms (what the formulas hold: the closing note)
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Lia ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
Import ListNotations.

Open Scope Q_scope.

(* Observer state = list of distinction indices *)
Definition ObsState := list nat.

(* Membership check *)
Definition has (s : ObsState) (d : nat) : bool :=
  existsb (Nat.eqb d) s.

(* Observer record *)
Record Observer := mkObs { obs_state : ObsState }.

(* Initial observer: capacity exists, no distinctions yet *)
Definition initial_obs : Observer := mkObs [].

Lemma initial_empty : obs_state initial_obs = [].
Proof. reflexivity. Qed.

(* Act of observation: puts the number d in front (a repeated d is put again) *)
Definition observe (o : Observer) (d : nat) : Observer :=
  mkObs (d :: obs_state o).

(* Observation lengthens the state by one (by the definition of observe) *)
Lemma observe_grows : forall o d,
  length (obs_state (observe o d)) = S (length (obs_state o)).
Proof. intros. simpl. reflexivity. Qed.

(* Observation adds the specific distinction *)
Lemma observe_adds : forall o d,
  has (obs_state (observe o d)) d = true.
Proof.
  intros o d. unfold observe, has. simpl.
  rewrite Nat.eqb_refl. reflexivity.
Qed.

(* The same formula as observe_adds (the reading: L1 as self-witnessing) *)
Lemma self_witness : forall o d,
  has (obs_state (observe o d)) d = true.
Proof. exact observe_adds. Qed.

(* The added number stays after one more act (the reading: permanent, L5) *)
Lemma self_witness_permanent : forall o d1 d2,
  has (obs_state (observe (observe o d1) d2)) d1 = true.
Proof.
  intros o d1 d2. unfold observe, has. simpl.
  rewrite Nat.eqb_refl.
  apply orb_true_r.
Qed.

(* Previous numbers stay after an act (the reading: L5) *)
Lemma obs_preserves : forall o d d',
  has (obs_state o) d' = true ->
  has (obs_state (observe o d)) d' = true.
Proof.
  intros o d d' H. unfold observe, has. simpl.
  apply orb_true_intro. right. exact H.
Qed.

(* State only grows: length monotone *)
Lemma state_monotone : forall o d,
  (length (obs_state o) <= length (obs_state (observe o d)))%nat.
Proof. intros. simpl. lia. Qed.

(* Multiple observers *)
Definition obs_A : Observer := mkObs [1%nat; 3%nat; 5%nat].
Definition obs_B : Observer := mkObs [2%nat; 3%nat; 7%nat].

(* Different observers CAN have different states *)
Lemma observers_differ : obs_state obs_A <> obs_state obs_B.
Proof. unfold obs_A, obs_B. simpl. discriminate. Qed.

(* Shared distinctions: both have 3 *)
Lemma shared_distinction :
  has (obs_state obs_A) 3%nat = true /\
  has (obs_state obs_B) 3%nat = true.
Proof. split; vm_compute; reflexivity. Qed.

(* Private distinctions: A has 1, B doesn't *)
Lemma private_distinction :
  has (obs_state obs_A) 1%nat = true /\
  has (obs_state obs_B) 1%nat = false.
Proof. split; vm_compute; reflexivity. Qed.

(* After the first act the state is not empty (the reading: first observation creates time) *)
Lemma first_obs_nonempty : forall d,
  obs_state (observe initial_obs d) <> [].
Proof. intros d. simpl. discriminate. Qed.

(* Two observations: both preserved *)
Lemma two_obs_both : forall d1 d2,
  has (obs_state (observe (observe initial_obs d1) d2)) d1 = true /\
  has (obs_state (observe (observe initial_obs d1) d2)) d2 = true.
Proof.
  intros d1 d2. split.
  - exact (self_witness_permanent initial_obs d1 d2).
  - exact (observe_adds (observe initial_obs d1) d2).
Qed.

(* Observation is cumulative *)
Lemma cumulative_3 : forall d1 d2 d3,
  (length (obs_state (observe (observe (observe initial_obs d1) d2) d3)) = 3)%nat.
Proof. intros. simpl. reflexivity. Qed.

(* SYNTHESIS *)
Theorem observer_foundation_synthesis :
  obs_state initial_obs = [] /\
  (forall d, obs_state (observe initial_obs d) <> []) /\
  (forall o d, has (obs_state (observe o d)) d = true) /\
  (forall o d, (length (obs_state o) <= length (obs_state (observe o d)))%nat) /\
  obs_state obs_A <> obs_state obs_B.
Proof.
  split; [|split; [|split; [|split]]].
  - exact initial_empty.
  - exact first_obs_nonempty.
  - exact self_witness.
  - exact state_monotone.
  - exact observers_differ.
Qed.

(** * December 2026: the state is the history of the acts *)

(** After a list of acts the state is that list, newest first, put in front of the earlier
    state. *)
Lemma acts_put_the_history_in_front : forall (ds : list nat) (o : Observer),
  obs_state (fold_left observe ds o) = rev ds ++ obs_state o.
Proof.
  induction ds as [| d ds IH]; intro o.
  - reflexivity.
  - simpl fold_left. rewrite IH. simpl. rewrite <- app_assoc. reflexivity.
Qed.

(** With content: from the initial observer the state is the history itself. *)
Theorem the_state_is_the_history_newest_first : forall ds : list nat,
  obs_state (fold_left observe ds initial_obs) = rev ds.
Proof. intro ds. rewrite acts_put_the_history_in_front. simpl. apply app_nil_r. Qed.

(** The state holds exactly what was observed. *)
Theorem the_state_holds_exactly_what_was_observed : forall (ds : list nat) (d : nat),
  has (obs_state (fold_left observe ds initial_obs)) d = true <-> In d ds.
Proof.
  intros ds d. rewrite the_state_is_the_history_newest_first. unfold has.
  rewrite existsb_exists. split.
  - intros [x [Hin Heq]]. apply Nat.eqb_eq in Heq. subst x. apply in_rev. exact Hin.
  - intro Hin. exists d. split; [ apply in_rev in Hin; exact Hin | apply Nat.eqb_refl ].
Qed.

(** An observer carries its state and nothing else. *)
Lemma an_observer_is_determined_by_its_state : forall o1 o2 : Observer,
  obs_state o1 = obs_state o2 -> o1 = o2.
Proof. intros [a] [b]; simpl; intro E; subst; reflexivity. Qed.

(** So observers and histories correspond one to one: every observer is reached from the
    initial one by its own history, and different histories give different observers. *)
Theorem every_observer_is_reached_by_its_own_history : forall o : Observer,
  fold_left observe (rev (obs_state o)) initial_obs = o.
Proof.
  intro o. apply an_observer_is_determined_by_its_state.
  rewrite the_state_is_the_history_newest_first. apply rev_involutive.
Qed.

Theorem different_histories_give_different_observers : forall ds1 ds2 : list nat,
  fold_left observe ds1 initial_obs = fold_left observe ds2 initial_obs -> ds1 = ds2.
Proof.
  intros ds1 ds2 H. apply (f_equal obs_state) in H.
  rewrite !the_state_is_the_history_newest_first in H.
  apply (f_equal (@rev nat)) in H. rewrite !rev_involutive in H. exact H.
Qed.

(** * December 2026: simultaneity as a shared distinction *)

(** (Moved here on 2026-12-25 from RelativityFoundation.v, removed that day.)
    Two histories are called simultaneous when one distinction stands in both. *)
Definition simultaneous (s1 s2 : ObsState) : Prop :=
  exists d, has s1 d = true /\ has s2 d = true.

(** Three examples on typed lists. *)
Lemma K1_not_simultaneous : ~ simultaneous [1%nat] [2%nat].
Proof.
  intros [d [H1 H2]].
  unfold has in *. simpl in *.
  destruct d as [|[|[|n]]]; simpl in *; discriminate.
Qed.

Lemma K2_simultaneous : simultaneous [3%nat; 1%nat] [3%nat; 2%nat].
Proof. exists 3%nat. unfold has. simpl. split; reflexivity. Qed.

Lemma cross_simultaneous : simultaneous [3%nat; 1%nat] [7%nat; 3%nat; 2%nat].
Proof. exists 3%nat. unfold has. simpl. split; reflexivity. Qed.

(** * Closing note: WHAT THE FORMULAS OF THIS FILE HOLD *)

(** (Audit of foundation, second reading, step 50, December 2026.)
    1. An observer is a record with one field, a list of numbers; observe puts a number in
       front.  The growth of the length (observe_grows, state_monotone) and the keeping of the
       earlier numbers (obs_preserves) are properties of this definition.  The laws L1 and L5 are
       in no formula of the file: they are the reading of the definition.
    2. observe_adds and self_witness are one formula: the number just put in front is in the
       list.  The number is an index of a distinction, not the observer: self is in the name.
    3. self_witness_permanent: the number stays after one more act.  For any list of acts the
       same stands on a copy of these definitions, ObserverSynthesis.a_record_stays_after_any_acts;
       a repeated act adds a record and no distinction,
       ObserverSynthesis.a_repeated_act_adds_a_record_and_no_distinction.
    4. What the state is (the_state_is_the_history_newest_first): after a list of acts from the
       initial observer the state is that list, newest first.  It holds exactly what was
       observed (the_state_holds_exactly_what_was_observed).
    5. Observers and histories correspond one to one
       (every_observer_is_reached_by_its_own_history,
       different_histories_give_different_observers): an observer of this file is its history of
       acts and nothing else (an_observer_is_determined_by_its_state).
    6. first_obs_nonempty: after the first act the state is not empty.  Time is in no formula of
       this file; the moment as the number of acts is TimeFromObservation.moment_of.
    7. The reading: an observer as a witness arising from distinction.  No file of the layer is
       imported; the arising is in no formula.
    8. simultaneous (moved on 2026-12-25 from RelativityFoundation.v, removed that day): two
       lists are called simultaneous when one number stands in both.  Three examples on typed
       lists (K1_not_simultaneous, K2_simultaneous, cross_simultaneous).  Time, speed and an
       interval are in no formula of this file.
    PRICE: all 23 statements are closed under the global context. *)
