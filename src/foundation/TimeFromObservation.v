(* TimeFromObservation.v — moments and a list of acts; the reading: time as consequence of observation
    Elements: moment := nat, before_time := 0, first_obs, four written-in states
    Roles:    the reading: time does not preexist observation; time = the sequence of state changes
    Rules:    before the first act the state is empty; each act lengthens the state by one
    Status:   Foundation
    STATUS: 15 Qed, 0 Admitted, 0 new axioms; what the formulas hold: the closing note at the end
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Lia ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
Import ListNotations.

Open Scope Q_scope.

(* STANDALONE — the definitions of ObserverFoundation.v again, with T prefix *)
Definition TObsState := list nat.
Definition thas (s : TObsState) (d : nat) : bool := existsb (Nat.eqb d) s.
Record TObs := mkTObs { tstate : TObsState }.
Definition tinitial : TObs := mkTObs [].
Definition tobserve (o : TObs) (d : nat) : TObs := mkTObs (d :: tstate o).

Definition moment := nat.
Definition before_time : moment := 0%nat.

Lemma before_time_state : tstate tinitial = [].
Proof. reflexivity. Qed.

Definition first_obs (d : nat) : TObs := tobserve tinitial d.

Lemma first_moment_nonempty : forall d, tstate (first_obs d) <> [].
Proof. intros d. simpl. discriminate. Qed.

Lemma no_before_first : ~ exists m : moment, (S m = before_time)%nat.
Proof. intro H. destruct H as [m Hm]. discriminate. Qed.

Lemma moments_ordered : forall m : moment, (m < S m)%nat.
Proof. intro m. lia. Qed.

(* Four written-in states (lists); that they are the states of three acts: the last section *)
Definition state_at_0 : TObsState := [].
Definition state_at_1 : TObsState := [1%nat].
Definition state_at_2 : TObsState := [3%nat; 1%nat].
Definition state_at_3 : TObsState := [5%nat; 3%nat; 1%nat].

Lemma growth_01 : (length state_at_0 < length state_at_1)%nat.
Proof. simpl. lia. Qed.

Lemma growth_12 : (length state_at_1 < length state_at_2)%nat.
Proof. simpl. lia. Qed.

Lemma growth_23 : (length state_at_2 < length state_at_3)%nat.
Proof. simpl. lia. Qed.

Lemma preserved_1_in_2 : thas state_at_2 1%nat = true.
Proof. vm_compute. reflexivity. Qed.

Lemma preserved_1_in_3 : thas state_at_3 1%nat = true.
Proof. vm_compute. reflexivity. Qed.

(* Price Problem 1: outside time = empty -- the reading; the statement is before_time_state again *)
Lemma outside_time_empty : tstate tinitial = [].
Proof. reflexivity. Qed.

(* Price Problem 3: No highest level -- the reading; the statement: nat has no greatest number *)
Lemma no_highest_level : forall n : nat, exists m : nat, (n < m)%nat.
Proof. intro n. exists (S n). lia. Qed.

(* SYNTHESIS: six facts side by side; no conjunct is used for another *)
Theorem time_from_observation_synthesis :
  tstate tinitial = [] /\
  (forall d, tstate (first_obs d) <> []) /\
  (length state_at_0 < length state_at_1)%nat /\
  (length state_at_1 < length state_at_2)%nat /\
  thas state_at_3 1%nat = true /\
  (forall n : nat, exists m : nat, (n < m)%nat).
Proof.
  split; [|split; [|split; [|split; [|split]]]].
  - exact before_time_state.
  - exact first_moment_nonempty.
  - exact growth_01.
  - exact growth_12.
  - exact preserved_1_in_3.
  - exact no_highest_level.
Qed.

(** * What ties the moment to the acts *)

(** (December 2026.)  The moment of an observer: the number of its acts. *)
Definition moment_of (o : TObs) : moment := length (tstate o).

(** With content: before the first act the moment is before_time; each act
    advances it by one; after a list of acts it is the length of the list. *)
Theorem the_moment_is_the_number_of_acts :
  moment_of tinitial = before_time /\
  (forall (o : TObs) (d : nat), moment_of (tobserve o d) = S (moment_of o)) /\
  (forall ds : list nat,
     moment_of (fold_left tobserve ds tinitial) = length ds).
Proof.
  split; [ reflexivity | split ].
  - intros o d. reflexivity.
  - assert (G : forall (ds : list nat) (o : TObs),
      moment_of (fold_left tobserve ds o) = (length ds + moment_of o)%nat).
    { induction ds as [| d ds IH]; intro o.
      - reflexivity.
      - simpl fold_left. rewrite IH. unfold moment_of. simpl. lia. }
    intro ds. rewrite G. unfold moment_of. simpl. lia.
Qed.

(** The moment is before_time exactly when nothing is observed. *)
Theorem before_time_iff_nothing_observed : forall o : TObs,
  moment_of o = before_time <-> tstate o = [].
Proof.
  intro o. unfold moment_of, before_time. split.
  - intro H. destruct (tstate o) as [| x l]; [ reflexivity | discriminate H ].
  - intro H. rewrite H. reflexivity.
Qed.

(** A link: the four written-in states are the states of three acts. *)
Theorem the_written_states_are_the_states_of_three_acts :
  state_at_0 = tstate tinitial /\
  state_at_1 = tstate (first_obs 1%nat) /\
  state_at_2 = tstate (tobserve (first_obs 1%nat) 3%nat) /\
  state_at_3 = tstate (tobserve (tobserve (first_obs 1%nat) 3%nat) 5%nat).
Proof. repeat split. Qed.

(** * Closing note: what the formulas of this file hold *)

(** (Audit of foundation, second reading, step 42, December 2026.)
    1. The definitions are those of ObserverFoundation.v again, with T
       prefix.  moment := nat and before_time := 0 are definitions.
    2. no_before_first, moments_ordered and no_highest_level are facts
       about nat: no m with S m = 0; m < S m; n < S n.  No observer is in
       them.
    3. before_time_state and outside_time_empty are one statement under
       two names.
    4. state_at_0 ... state_at_3 are written-in lists; growth_01,
       growth_12, growth_23 and the two preserved_ lemmas are computations
       on them.
       They are the states of three acts
       (the_written_states_are_the_states_of_three_acts).
    5. What ties the moment to observation: moment_of o is the length of
       the state.  Before the first act it is before_time, each act
       advances it by one, after a list of acts it is the length of the
       list (the_moment_is_the_number_of_acts); it is before_time exactly
       when nothing is observed (before_time_iff_nothing_observed).
    6. That time does not preexist observation is the reading: moment
       is nat by definition, before any observer; moment_of reads the
       moment off the state.
    7. time_from_observation_synthesis: six facts side by side; no
       conjunct is used for another.
    PRICE: all 15 statements are closed under the global context. *)
