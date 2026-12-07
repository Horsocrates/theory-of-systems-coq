(** * P4_Eliminates_AC.v — Axiom of Choice = L5 resolution (first element)
    Elements: Finite lists, choice functions, maximal elements
    Roles:    L5 status assignment provides canonical choice
    Rules:    Head-of-list = constructive choice, no axiom needed
    STATUS:   21 Qed, 0 Admitted, 0 new axioms
    Author:   Horsocrates | Date: March 2026

    KEY INSIGHT: The Axiom of Choice asserts that for any family of
    nonempty sets, there exists a choice function selecting one element
    from each. Under P4, all sets are finite lists (processes up to
    stage N). L5 resolution provides a canonical choice: the FIRST
    element in constitutive order. No axiom needed.

    WHAT THE FORMULAS HOLD.  For a family of non-empty LISTS a choice
    function exists without any axiom -- the head of each list: for lists
    of naturals (AC_is_L5) and for lists over any type with any index
    type (list_choice_any_type).  The order in which a list is given does
    the choosing.  The axiom of choice for families of non-empty sets
    given WITHOUT a listing is neither stated nor derived here; "every
    set is a finite list" is the P4 reading, in prose.  The price of
    choice for a family given by a relation is L4_witness:
    settheory/ChoicePriceMap.v (l4_statement_gives_functional_choice).
    One fact stands here under several names (L5_choose_in_nonempty =
    finite_choice = process_choice_valid; AC_is_L5 = P4_eliminates_AC;
    P4_eliminates_AC_finite is finite_choice point by point): the names
    are kept because the tome cites them.
*)

From Stdlib Require Import List Lia PeanoNat Bool.
Import ListNotations.

(* ================================================================= *)
(* L5 CHOICE = HEAD OF LIST                                           *)
(* ================================================================= *)

(* Under P4, a "set" at stage N is a finite list.
   L5 choice = take the first element. *)

Definition L5_choose (l : list nat) (default : nat) : nat :=
  match l with
  | nil => default
  | x :: _ => x
  end.

(* ================================================================= *)
(* FINITE CHOICE (constructive, no axiom)                             *)
(* ================================================================= *)

(* Choice function for a family of N nonempty lists *)
Definition finite_choice_fn (family : nat -> list nat) (n : nat) : nat :=
  L5_choose (family n) 0.

Lemma L5_choose_in_nonempty : forall l d,
  l <> nil -> In (L5_choose l d) l.
Proof.
  intros l d H. destruct l as [|x xs].
  - contradiction.
  - simpl. left. reflexivity.
Qed.

Lemma finite_choice : forall (family : nat -> list nat) n,
  family n <> nil ->
  In (finite_choice_fn family n) (family n).
Proof.
  intros family n Hne. unfold finite_choice_fn.
  apply L5_choose_in_nonempty. exact Hne.
Qed.

(* 2. Concrete example *)
Definition example_family (i : nat) : list nat :=
  match i with
  | O => 1 :: 2 :: nil
  | S O => 3 :: 4 :: nil
  | S (S O) => 5 :: 6 :: nil
  | _ => 7 :: nil
  end.

Lemma finite_choice_concrete :
  finite_choice_fn example_family 0 = 1 /\
  finite_choice_fn example_family 1 = 3 /\
  finite_choice_fn example_family 2 = 5.
Proof. repeat split; reflexivity. Qed.

(* 3. L5 choice is deterministic: the choice from a non-empty list is
      determined by the list alone -- the default plays no part *)
Lemma L5_choice_deterministic : forall l d d',
  l <> nil -> L5_choose l d = L5_choose l d'.
Proof.
  intros l d d' Hne. destruct l as [|x xs].
  - contradiction.
  - reflexivity.
Qed.

(* ================================================================= *)
(* PROCESS CHOICE (stage-by-stage)                                    *)
(* ================================================================= *)

(* Process choice: at each stage N, we choose from the N-th approximant.
   The same function as finite_choice_fn, read stage by stage. *)
Definition process_choice (stage : nat -> list nat) : nat -> nat :=
  fun n => L5_choose (stage n) 0.

Lemma process_choice_valid : forall stage n,
  stage n <> nil ->
  In (process_choice stage n) (stage n).
Proof.
  intros stage n Hne. unfold process_choice.
  apply L5_choose_in_nonempty. exact Hne.
Qed.

(* ================================================================= *)
(* THE GREATEST NUMBER OF A FINITE LIST (former heading: FINITE ZORN)  *)
(* ================================================================= *)

(* A non-empty list of naturals has a greatest number -- the maximum of
   the list, no axiom needed.  The name finite_zorn is kept; Zorn's lemma
   proper (a maximal element of a partial order) is finite_zorn_general
   at the end of the file. *)

Fixpoint list_max (l : list nat) : nat :=
  match l with
  | nil => 0
  | x :: xs => Nat.max x (list_max xs)
  end.

Lemma list_max_in : forall x xs,
  In (list_max (x :: xs)) (x :: xs).
Proof.
  intros x xs. revert x. induction xs as [|y ys IH]; intros x.
  - simpl. destruct (Nat.max_spec x 0) as [[_ Heq]|[_ Heq]]; rewrite Heq; left; lia.
  - simpl. destruct (Nat.max_spec x (Nat.max y (list_max ys))) as [[_ Heq]|[_ Heq]].
    + rewrite Heq. right. apply IH.
    + rewrite Heq. left. reflexivity.
Qed.

Lemma list_max_is_max : forall l n,
  In n l -> (n <= list_max l)%nat.
Proof.
  intros l. induction l as [|x xs IH]; intros n Hin.
  - inversion Hin.
  - simpl. destruct Hin as [Heq | Hin].
    + subst. lia.
    + specialize (IH n Hin). lia.
Qed.

Lemma finite_zorn : forall l,
  l <> nil ->
  exists m, In m l /\ forall n, In n l -> (n <= m)%nat.
Proof.
  intros l Hne. destruct l as [|x xs].
  - contradiction.
  - exists (list_max (x :: xs)). split.
    + apply list_max_in.
    + intros n Hn. apply list_max_is_max. exact Hn.
Qed.

(* ================================================================= *)
(* CHOICE FROM LISTS = L5 (choice function = first in the order given) *)
(* ================================================================= *)

Lemma AC_is_L5 : forall (family : nat -> list nat),
  (forall i, family i <> nil) ->
  exists f, forall i, In (f i) (family i).
Proof.
  intros family Hne.
  exists (fun i => L5_choose (family i) 0).
  intro i. apply L5_choose_in_nonempty. apply Hne.
Qed.

(* The same for lists over ANY type and ANY index type.  No default is
   needed: the head of a non-empty list is taken with the proof that the
   list is non-empty. *)
Definition head_of_nonempty {A : Type} (l : list A) : l <> nil -> A :=
  match l as l0 return l0 <> nil -> A with
  | nil => fun H => False_rect A (H eq_refl)
  | x :: _ => fun _ => x
  end.

Lemma head_of_nonempty_in : forall (A : Type) (l : list A) (H : l <> nil),
  In (head_of_nonempty l H) l.
Proof.
  intros A l H. destruct l as [|x xs].
  - exfalso. apply H. reflexivity.
  - simpl. left. reflexivity.
Qed.

Theorem list_choice_any_type : forall (I A : Type) (family : I -> list A),
  (forall i, family i <> nil) ->
  exists f : I -> A, forall i, In (f i) (family i).
Proof.
  intros I A family Hne.
  exists (fun i => head_of_nonempty (family i) (Hne i)).
  intro i. apply head_of_nonempty_in.
Qed.

(* ================================================================= *)
(* FINITE LISTS: EVERY DECIDABLE PART HAS A COUNT, COUNTS ADD UP      *)
(* (former heading: PATHOLOGICAL CONSEQUENCES BLOCKED)                *)
(* ================================================================= *)

(* On finite lists the constructions behind Banach-Tarski and Vitali
   have nothing to stand on: every decidable part of a list is a list
   with a count, the counts of a part and of its complement add up to
   the whole, and no non-empty list splits into two parts each as long
   as the whole.  This is the finite side only: measurability, the ball
   and the Vitali set are not formulas of this file. *)

(* Length is preserved under partition into sublists *)
Lemma finite_decomposition_preserves_length :
  forall (l1 l2 : list nat),
  length (l1 ++ l2) = (length l1 + length l2)%nat.
Proof.
  intros. apply List.app_length.
Qed.

(* Every decidable subset of a finite list is itself a finite list
   (just filter it) *)
Lemma decidable_subset_finite : forall (f : nat -> bool) (l : list nat),
  exists l', forall x, In x l' <-> (In x l /\ f x = true).
Proof.
  intros f l. exists (filter f l).
  intro x. rewrite filter_In. split; auto.
Qed.

(* A decidable part and its complement add up to the whole *)
Lemma part_and_complement_add_up : forall (f : nat -> bool) (l : list nat),
  (length (filter f l) + length (filter (fun x => negb (f x)) l) = length l)%nat.
Proof.
  intros f l. induction l as [|x xs IH].
  - reflexivity.
  - simpl. destruct (f x); simpl; lia.
Qed.

(* No doubling: a non-empty list does not split into two parts each as
   long as the whole *)
Theorem no_doubling_of_finite_list : forall (f : nat -> bool) (l : list nat),
  l <> nil ->
  ~ (length (filter f l) = length l /\
     length (filter (fun x => negb (f x)) l) = length l).
Proof.
  intros f l Hne [H1 H2].
  pose proof (part_and_complement_add_up f l) as Hsum.
  destruct l as [|x xs].
  - apply Hne. reflexivity.
  - simpl length in *. lia.
Qed.

(* ================================================================= *)
(* ADDITIONAL PROPERTIES                                              *)
(* ================================================================= *)

(* Choice on singleton is trivial *)
Lemma choice_singleton : forall x,
  L5_choose (x :: nil) 0 = x.
Proof. intros. reflexivity. Qed.

(* Choice respects list structure *)
Lemma choice_cons : forall x xs d,
  L5_choose (x :: xs) d = x.
Proof. intros. reflexivity. Qed.

(* ================================================================= *)
(* SYNTHESIS                                                          *)
(* ================================================================= *)

(* NOTE: P4_eliminates_AC below quantifies over ALL nat indices.
      Read as a process RULE (choice on demand for any index) it is
      P4-compatible. Read as a completed GRAPH {(i,f i)} it falls under
      P4ProhibitsAC.v. The stage-wise theorem P4_eliminates_AC_finite
      below is the unambiguous finite-front version. *)

(* THEOREM (the same formula as AC_is_L5, under the name the tome cites):
   for a family of non-empty lists of naturals a choice function exists
   -- the first element of each list.
   The P4 reading: where every "set" is given as a finite list (a process
   at stage N), L5 resolution provides the choice and no axiom is needed.
   The axiom of choice for sets given without a listing is not a formula
   of this file. *)
Theorem P4_eliminates_AC :
  forall (family : nat -> list nat),
  (forall i, family i <> nil) ->
  exists f, forall i, In (f i) (family i).
Proof. exact AC_is_L5. Qed.

(* ================================================================= *)
(* FINITE (STAGE-WISE) CHOICE — explicit bounded-front version        *)
(* ================================================================= *)
 
(* THEOREM: P4 eliminates AC for any finite front {0,...,N-1}.
   For a finite stage N, choice over nonempty lists is explicit:
   the choice function is finite_choice_fn (head of list, L5 order).
   This is the stage-wise reading of choice: a rule producing the
   choice for any requested index below the current front N.
   No axiom, no completed graph — the front N is finite.
   Point by point this is finite_choice: the bound N restricts the
   indices and adds no statement about the front as a whole. *)
Theorem P4_eliminates_AC_finite :
  forall (family : nat -> list nat) (N : nat),
    (forall i, (i < N)%nat -> family i <> nil) ->
    forall i, (i < N)%nat -> In (finite_choice_fn family i) (family i).
Proof.
  intros family N Hne i Hi.
  apply finite_choice.
  apply Hne. exact Hi.
Qed.

(* ================================================================= *)
(* Nov 2026: THE FINITE ZORN LEMMA FOR ANY TYPE AND ANY DECIDABLE     *)
(* TRANSITIVE RELATION                                                *)
(* ================================================================= *)

(* [finite_zorn] above is the greatest number of a list of naturals.  The
   lemma of Zorn speaks about a MAXIMAL element of a partial order: here it
   is, for a nonempty finite list over any type. *)

Section FiniteZorn.
  Variable A : Type.
  Variable le : A -> A -> bool.
  Hypothesis le_trans : forall x y z, le x y = true -> le y z = true -> le x z = true.

  (* m is maximal: whatever lies not below m lies not above m either *)
  Theorem finite_zorn_general : forall l : list A, l <> nil ->
    exists m, In m l /\ forall n, In n l -> le m n = true -> le n m = true.
  Proof.
    induction l as [| x xs IH]; intro Hne.
    - contradiction.
    - destruct xs as [| y ys].
      + exists x. split; [left; reflexivity |].
        intros n [Hn | []] H. subst n. exact H.
      + assert (Hne' : y :: ys <> nil) by discriminate.
        destruct (IH Hne') as [m [Hm Hmax]].
        destruct (le m x) eqn:Hmx.
        * destruct (le x m) eqn:Hxm.
          -- exists m. split; [right; exact Hm |].
             intros n [Hn | Hn] H.
             ++ subst n. exact Hxm.
             ++ apply Hmax; assumption.
          -- exists x. split; [left; reflexivity |].
             intros n [Hn | Hn] H.
             ++ subst n. exact H.
             ++ assert (Hmn : le m n = true) by (apply le_trans with x; assumption).
                apply le_trans with m; [apply Hmax; assumption | exact Hmx].
        * exists m. split; [right; exact Hm |].
          intros n [Hn | Hn] H.
          -- subst n. rewrite Hmx in H. discriminate.
          -- apply Hmax; assumption.
  Qed.
End FiniteZorn.

(* the order of naturals is one instance: a maximal element of a nonempty
   list of naturals under <= *)
Lemma finite_zorn_nat_from_general : forall l : list nat, l <> nil ->
  exists m, In m l /\ forall n, In n l -> (m <= n)%nat -> (n <= m)%nat.
Proof.
  intros l Hne.
  destruct (finite_zorn_general nat Nat.leb
              (fun x y z Hxy Hyz =>
                 proj2 (Nat.leb_le x z)
                   (Nat.le_trans x y z (proj1 (Nat.leb_le x y) Hxy) (proj1 (Nat.leb_le y z) Hyz)))
              l Hne) as [m [Hm Hmax]].
  exists m. split; [exact Hm |].
  intros n Hn Hle. apply Nat.leb_le. apply Hmax; [exact Hn |]. apply Nat.leb_le. exact Hle.
Qed.
