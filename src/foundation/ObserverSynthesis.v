(* ObserverSynthesis.v — thirteen computations on a list of acts; a re-inline of ObserverFoundation.v
    Elements: SObs (a record with a list of numbers), sobs (put a number in front), shas (membership)
    Roles:    thirteen closed computations side by side; time and L5 are in no formula
    Rules:    sobs only adds in front: a record stays, the length counts the acts
    Status:   Foundation
    STATUS: 11 Qed, 0 Admitted, 0 new axioms; what the formulas hold: the closing note at the end
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Lia ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
Import ListNotations.

Open Scope Q_scope.

(* STANDALONE — the definitions of ObserverFoundation.v again, with S prefix *)
Definition SObsState := list nat.
Definition shas (s : SObsState) (d : nat) : bool := existsb (Nat.eqb d) s.
Record SObs := mkSObs { sstate : SObsState }.
Definition sinit : SObs := mkSObs [].
Definition sobs (o : SObs) (d : nat) : SObs := mkSObs (d :: sstate o).

(* Helper lemmas *)
Lemma sobs_adds : forall o d, shas (sstate (sobs o d)) d = true.
Proof. intros. unfold sobs, shas. simpl. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma sobs_preserves : forall o d1 d2,
  shas (sstate (sobs (sobs o d1) d2)) d1 = true.
Proof.
  intros. unfold sobs, shas. simpl.
  rewrite Nat.eqb_refl. apply orb_true_r.
Qed.

(* Thirteen closed computations side by side: no conjunct is used for another *)
Theorem observer_grand_synthesis :
  sstate sinit = [] /\
  sstate (sobs sinit 1%nat) = [1%nat] /\
  shas (sstate (sobs sinit 1%nat)) 1%nat = true /\
  sstate (sobs (sobs sinit 1%nat) 3%nat) = [3%nat; 1%nat] /\
  (length (sstate (sobs (sobs sinit 1%nat) 3%nat)) = 2)%nat /\
  shas (sstate (sobs (sobs sinit 1%nat) 3%nat)) 1%nat = true /\
  (length (sstate sinit) < length (sstate (sobs sinit 1%nat)))%nat /\
  (length (sstate (sobs sinit 1%nat)) < length (sstate (sobs (sobs sinit 1%nat) 3%nat)))%nat /\
  (~ exists m : nat, S m = 0%nat) /\
  (forall n : nat, exists m : nat, (n < m)%nat) /\
  [1%nat; 3%nat; 5%nat] <> [2%nat; 3%nat; 7%nat] /\
  shas [1%nat; 3%nat; 5%nat] 3%nat = true /\
  shas [2%nat; 3%nat; 7%nat] 3%nat = true.
Proof.
  split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]]]]]].
  - reflexivity.
  - reflexivity.
  - vm_compute. reflexivity.
  - reflexivity.
  - simpl. reflexivity.
  - vm_compute. reflexivity.
  - simpl. lia.
  - simpl. lia.
  - intros [m Hm]. discriminate.
  - intro n. exists (S n). lia.
  - discriminate.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.

(* Additional lemmas: void_unchanged is x = x; logic_unchanged says the length does not drop *)
Lemma void_unchanged : sstate sinit = sstate sinit.
Proof. reflexivity. Qed.

Lemma logic_unchanged : forall o d,
  (length (sstate o) <= length (sstate (sobs o d)))%nat.
Proof. intros. simpl. lia. Qed.

Lemma witness_indestructible : forall d1 d2 d3,
  shas (sstate (sobs (sobs (sobs sinit d1) d2) d3)) d1 = true.
Proof.
  intros. unfold sobs, shas. simpl.
  rewrite Nat.eqb_refl.
  rewrite !orb_true_r. reflexivity.
Qed.

Lemma three_acts_three_moments :
  (length (sstate (sobs (sobs (sobs sinit 1%nat) 3%nat) 5%nat)) = 3)%nat.
Proof. simpl. reflexivity. Qed.

Lemma observation_is_creation :
  sstate sinit = [] /\ sstate (sobs sinit 42%nat) = [42%nat].
Proof. split; reflexivity. Qed.

(** * What the list of acts holds *)

(** (December 2026.)  A record stays after any number of further acts. *)
Theorem a_record_stays_after_any_acts :
  forall (ds : list nat) (o : SObs) (d : nat),
  shas (sstate o) d = true ->
  shas (sstate (fold_left sobs ds o)) d = true.
Proof.
  induction ds as [| d' ds IH]; intros o d H.
  - exact H.
  - simpl. apply IH. unfold sobs, shas. simpl.
    apply orb_true_intro. right. exact H.
Qed.

(** The length of the state is the number of acts. *)
Theorem the_length_is_the_number_of_acts :
  forall (ds : list nat) (o : SObs),
  length (sstate (fold_left sobs ds o)) = (length ds + length (sstate o))%nat.
Proof.
  induction ds as [| d ds IH]; intro o.
  - reflexivity.
  - simpl fold_left. rewrite IH. simpl. lia.
Qed.

(** The state is a list of acts: a repeated act adds a record and changes
    no answer of shas. *)
Theorem a_repeated_act_adds_a_record_and_no_distinction :
  forall (o : SObs) (d : nat),
  sstate (sobs (sobs o d) d) <> sstate (sobs o d) /\
  (forall d' : nat,
     shas (sstate (sobs (sobs o d) d)) d' = shas (sstate (sobs o d)) d').
Proof.
  intros o d. split.
  - simpl. intro H. apply (f_equal (@length nat)) in H. simpl in H. lia.
  - intro d'. unfold sobs, shas. simpl.
    destruct (Nat.eqb d' d); reflexivity.
Qed.

(** * Closing note: what the formulas of this file hold *)

(** (Audit of foundation, second reading, step 42, December 2026.)
    1. The definitions are those of ObserverFoundation.v again, with S
       prefix: a state is a list of numbers, sobs puts a number in front,
       shas is membership.
    2. observer_grand_synthesis: thirteen closed computations side by
       side.  Conjuncts 9 and 10 are facts about nat (no m with S m = 0;
       n < S n); conjuncts 11-13 are about two written-in lists.  No
       conjunct is used for another.
    3. void_unchanged is of the form x = x.  logic_unchanged: the length
       of the state does not drop under sobs.  witness_indestructible:
       the first of three acts stays.  observation_is_creation: the
       initial state is empty, one act gives a one-element list.  The
       words void, logic, witness, creation are in the names only.
    4. A record stays after any number of acts
       (a_record_stays_after_any_acts); the length of the state is the
       number of acts (the_length_is_the_number_of_acts).
    5. The state is a list of acts, not a set of what is distinguished: a
       repeated act adds a record and changes no answer of shas
       (a_repeated_act_adds_a_record_and_no_distinction).  So
       three_acts_three_moments counts acts.
    6. Time and L5 are in no formula of this file: that the file unites
       observer, time and L5 is the reading of the header.
    PRICE: all 11 statements are closed under the global context. *)
