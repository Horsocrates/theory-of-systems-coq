(** * ERRDynamicsTransfer.v — Transfer of a trajectory under renaming as ToS System

    Small checks of what a one-to-one renaming of states carries over from one
    dynamics to another.  The trajectory is carried over step by step.  An end
    rule and a way back are carried over only with further information: the
    agreement of the end rules along the trajectory, and the keeping of
    relations by the renaming.

    Elements: states of two systems of one level; trajectories; end rules
              (conditions on a step and a state); the examples [flip],
              [collapse], the shift of integers and [guarded_shift].
    Roles:    [phi] and [psi] — to rename states and to rename them back;
              [conjugacy] — to test that the renaming agrees with the step;
              [stopA], [stopB], [done] — to mark an end; [first_stop] — to find
              the earliest marked step; [return_times] — to collect the steps at
              which the start comes back.
    Rules:    renaming and one step can be done in either order; an end rule is
              read at its step; an inverse of a dynamics has to be an operator,
              that is, to keep the relations of its system.
    Status:   small checks, not a classification of dynamics.  Proved for every
              conjugacy: the slices agree at every step ([timed_entry]), returns
              agree ([returns_iff]); under named premises: the earliest end
              ([first_stop_iff]) and reversibility ([transfer_reversible]).
              Examples show that these premises are not idle
              ([relabeling_can_change_the_first_stop],
              [inverse_function_need_not_be_an_operator]).
    STATUS: 10 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026

    ============================== E/R/R razbor ==============================
    Goal: to say which statements about a course of steps survive a change of
      names of its states.
    Rules (they stand before the roles and the elements):
      - slices and returns are stated through steps and equality of states, and a
        conjugacy carries them over;
      - an end rule may read the name of a state, and it is carried over when it
        agrees with the renamed states along the trajectory;
      - an inverse operator has to keep relations, and it is carried over when
        the renaming and its inverse keep them.
    Roles (the functions the rules call for): renaming, renaming back, testing
      the agreement, marking an end, collecting returns.
    Elements (selected for the roles): two states and [negb]; the integers with
      the total relation and with the relation 0 <= x.
    P4 diagnostic (could it be otherwise? — answered by examples):
      - the label done left untranslated moves the earliest end from step 1 to
        step 2;
      - equal sets of returns go together with different later courses
        ([same_returns_different_tails]);
      - the predecessor undoes the successor on values and does not keep the
        relation 0 <= x.
    Boundaries:
      1. Chess moves are not modelled.
      2. An end rule and the admissible steps back need further information; a
         conjugacy by itself gives neither.
      3. Agreement of the end rules is required only along the trajectory that is
         translated.
      4. The least positive return in [all_returns_from_least] is a premise; no
         procedure that decides equality of states is assumed.
*)


From ToS Require Import TheoryOfSystems_Core_ERR.
From ToS.foundation Require Import ERRComposition ERRDynamics ERRDynamicsArrow
  ERRDynamicsGroupBasin ERRDynamicsConjugacy ERRDynamicsAction.
From Stdlib Require Import ZArith PeanoNat Lia.
Open Scope nat_scope.

(** Module [DynamicsTransfer]: slices and returns, end rules, the way back, the
    set of returns. *)
Module DynamicsTransfer.

(* ================================================================== *)
(** ** 1. Slices, returns and end rules along a renamed trajectory     *)
(* ================================================================== *)

Section History.
  Context {L} {A B : FunctionalSystem L}.
  Variable f : InsideOperator A.
  Variable g : InsideOperator B.
  Variable phi : get_Elements A -> get_Elements B.
  Variable psi : get_Elements B -> get_Elements A.
  Hypothesis H : conjugacy phi psi f g.

  (** A renaming carries the trajectory over at every step: the entry of step
      [n], renamed, is the entry of step [n] of the renamed trajectory. *)
  Theorem timed_entry (x : get_Elements A) (n : nat) :
    (n, phi (evolve f x n)) = (n, evolve g (phi x) n).
  Proof. rewrite (conjugacy_evolve phi psi f g H n x). reflexivity. Qed.

  (** Returns agree.  Step zero counts as a return, as in [ERRDynamicsAction]. *)
  Theorem returns_iff (x : get_Elements A) (n : nat) :
    return_times f x n <-> return_times g (phi x) n.
  Proof.
    unfold return_times. rewrite <- (conjugacy_evolve phi psi f g H n x).
    split.
    - intro E. now rewrite E.
    - intro E. apply (f_equal psi) in E. now rewrite (proj1 H), (proj1 H) in E.
  Qed.

  (** The end rule may depend on the step.  Two end rules agree along the two
      trajectories if and only if they agree on the renamed states of the
      trajectory that is translated. *)
  Variable x : get_Elements A.
  Variable stopA : nat -> get_Elements A -> Prop.
  Variable stopB : nat -> get_Elements B -> Prop.

  Theorem stop_history_iff :
    (forall n, stopA n (evolve f x n) <-> stopB n (evolve g (phi x) n)) <->
    (forall n, stopA n (evolve f x n) <-> stopB n (phi (evolve f x n))).
  Proof.
    split; intros K n.
    - rewrite (conjugacy_evolve phi psi f g H n x). apply K.
    - rewrite <- (conjugacy_evolve phi psi f g H n x). apply K.
  Qed.
End History.

(** The earliest step at which the end rule holds. *)
Definition first_stop {L} {A : FunctionalSystem L} (f : InsideOperator A)
    (x : get_Elements A) (stop : nat -> get_Elements A -> Prop) (n : nat) :=
  stop n (evolve f x n) /\ forall k, k < n -> ~ stop k (evolve f x k).

(** With end rules that agree along the trajectory the earliest end falls on the
    same step. *)
Theorem first_stop_iff {L} {A B : FunctionalSystem L}
    (f : InsideOperator A) (g : InsideOperator B)
    (phi : get_Elements A -> get_Elements B) (psi : get_Elements B -> get_Elements A)
    (H : conjugacy phi psi f g) (x : get_Elements A)
    (P : nat -> get_Elements A -> Prop) (Q : nat -> get_Elements B -> Prop)
    (agree : forall n, P n (evolve f x n) <-> Q n (phi (evolve f x n))) (n : nat) :
  first_stop f x P n <-> first_stop g (phi x) Q n.
Proof.
  pose proof (proj2 (stop_history_iff f g phi psi H x P Q) agree) as E.
  unfold first_stop. rewrite (E n). split; intros [D earlier]; split; [exact D| |exact D|].
  - intros k K Qk. exact (earlier k K (proj2 (E k) Qk)).
  - intros k K Pk. exact (earlier k K (proj1 (E k) Pk)).
Qed.

(** Both courses use one printed label for the end.  The states are renamed by
    negation and the label is kept: the earliest end moves from step 1 to
    step 2. *)
Definition done (n : nat) (x : bool) : Prop := 0 < n /\ x = true.

Theorem relabeling_can_change_the_first_stop :
  @conjugacy L2 SB SB negb negb flip flip /\
  first_stop flip false done 1 /\
  first_stop flip (negb false) done 2 /\
  ~ first_stop flip (negb false) done 1.
Proof.
  split.
  - repeat split; intros []; reflexivity.
  - split.
    + split; [split; [lia | reflexivity] | intros k K [D _]; lia].
    + split.
      * split; [split; [lia | reflexivity] |].
        intros k K [D E]. assert (k = 1) by lia. subst k. discriminate E.
      * intros [[_ E] _]. discriminate E.
Qed.

(* ================================================================== *)
(** ** 2. What the returns and an inverse function do not settle       *)
(* ================================================================== *)

(** Equal sets of returns do not determine the later course.  The two starts
    have the same returns; one course is at [true] from some step on, the shift
    of integers never comes to rest. *)
Theorem same_returns_different_tails :
  (forall n, return_times collapse false n <->
             return_times ERRDynamicsGroupBasin.shift 0%Z n) /\
  reaches collapse false true /\
  ~ (exists z, reaches ERRDynamicsGroupBasin.shift 0%Z z).
Proof.
  split.
  - intro n. split.
    + destruct n as [|k]; [intros; reflexivity | intro E; discriminate E].
    + intro E. apply shift_return_only_zero in E. subst n. reflexivity.
  - split; [apply collapse_basin_total |].
    intros [z [n H]]. pose proof (H n (le_n n)) as H0.
    pose proof (H (S n) (le_S n n (le_n n))) as H1.
    rewrite evolve_shift_val in H0, H1. lia.
Qed.

(** The same shift on the same integers with another relation, 0 <= x: the
    successor keeps it, the predecessor does not. *)
Definition Guarded : FunctionalSystem L2.
Proof.
  refine {| fs_constitution := TrivialConstitution; fs_domain := Z;
            fs_relations := fun x _ => (0 <= x)%Z; fs_functional := I;
            fs_element_level := fun _ => L1; fs_level_valid := fun _ => L1_lt_L2 |}.
Defined.

Definition guarded_shift : InsideOperator Guarded.
Proof.
  refine (@mkERRMorphism L2 Guarded Guarded Z.succ _).
  intros x y. change ((0 <= x)%Z -> (0 <= Z.succ x)%Z). lia.
Defined.

(** An inverse on the values need not be an operator: the two shifts are
    conjugate by the identity, one is reversible, the other is not. *)
Theorem inverse_function_need_not_be_an_operator :
  @conjugacy L2 SZ Guarded (fun z => z) (fun z => z) ERRDynamicsGroupBasin.shift guarded_shift /\
  reversible ERRDynamicsGroupBasin.shift /\ ~ reversible guarded_shift.
Proof.
  split; [repeat split; intros; reflexivity |].
  split; [exact shift_reversible |].
  intros [back [undo _]].
  pose proof (undo (-1)%Z) as E.
  change (err_map back 0%Z = (-1)%Z) in E.
  assert (H : get_Roles Guarded 0%Z 0%Z) by (change (0 <= 0)%Z; lia).
  pose proof (err_pres back 0%Z 0%Z H) as K.
  change (0 <= err_map back 0%Z)%Z in K. rewrite E in K. lia.
Qed.

(** If the renaming and its inverse also keep the two relations, reversibility
    is carried over. *)
Theorem transfer_reversible {L} {A B : FunctionalSystem L}
    (f : InsideOperator A) (g : InsideOperator B)
    (p : ERRMorphism A B) (q : ERRMorphism B A)
    (H : conjugacy (err_map p) (err_map q) f g) :
  reversible f -> reversible g.
Proof.
  destruct H as [qp [pq step]]. intros [b [bf fb]].
  exists (err_comp q (err_comp b p)).
  split; intro y.
  - change (err_map p (err_map b (err_map q (err_map g y))) = y).
    assert (E : err_map q (err_map g y) = err_map f (err_map q y)).
    { rewrite <- (qp (err_map f (err_map q y))). now rewrite step, pq. }
    now rewrite E, bf, pq.
  - change (err_map g (err_map p (err_map b (err_map q y))) = y).
    now rewrite <- step, fb, pq.
Qed.

(* ================================================================== *)
(** ** 3. All returns from the least one                               *)
(* ================================================================== *)

(** A given least positive return determines all returns: they are its
    multiples.  No procedure that decides equality of states is assumed. *)
Theorem all_returns_from_least {L} {A : FunctionalSystem L}
    (f : InsideOperator A) (x : get_Elements A) (p : nat)
    (positive : 0 < p) (hit : return_times f x p)
    (least : forall k, 0 < k -> return_times f x k -> p <= k) :
  forall n, return_times f x n <-> exists k, n = k * p.
Proof.
  intro n. split.
  - intro R.
    pose proof (Nat.div_mod n p (ltac:(lia))) as D.
    pose proof (Nat.mod_upper_bound n p (ltac:(lia))) as B.
    pose proof (return_times_multiples f x p hit (n / p)) as M.
    assert (Hr : return_times f x (n mod p)).
    { unfold return_times in *.
      replace n with (n mod p + n / p * p) in R by nia.
      rewrite evolve_add, M in R. exact R. }
    assert (Z : n mod p = 0).
    { destruct (Nat.eq_dec (n mod p) 0) as [E|E]; [exact E |].
      pose proof (least (n mod p) (ltac:(lia)) Hr). lia. }
    exists (n / p). nia.
  - intros [k E]. rewrite E. exact (return_times_multiples f x p hit k).
Qed.

(** The returns of [flip] from [true] are exactly the even steps.  The same set is given by
    [flip_return_iff_even] in [ERRTierIIResidue]; here it follows from the least
    return. *)
Corollary flip_returns_exactly_even (n : nat) :
  return_times flip true n <-> exists k, n = k * 2.
Proof.
  apply all_returns_from_least.
  - lia.
  - exact (flip_period2 true).
  - intros k pos R. destruct (Nat.eq_dec k 1) as [E|E]; [|lia].
    subst k. exact (False_rect _ (flip_not_return_one R)).
Qed.

End DynamicsTransfer.
