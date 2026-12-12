(** * ArrowFromDistinction.v — the arrow of time read off the order of steps and a changing process
    Elements: step numbers (nat), a step counter (entropy t := t), the process cc_process
    Roles:    the order of nat -> direction; has_arrow: the process changes at some step
    Rules:    no_before_initial, second_law (the order of steps), vacuum_has_arrow
    Status:   Foundation File 9 of 9
    STATUS: 20 Qed, 0 Admitted, 0 new axioms; what the formulas hold: the closing note at the end
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith.
From Stdlib Require Import Qabs.
From Stdlib Require Import Lia.
From Stdlib Require Import Lqa.
From Stdlib Require Import List.
Import ListNotations.

From ToS Require Import foundation.Distinction.
From ToS Require Import foundation.AsymmetricDistinction.
From ToS Require Import foundation.VacuumNecessity.

Open Scope Q_scope.

(** ★★★ THE ARROW OF TIME: THE READING AND THE FORMULAS ★★★

  The reading of this file: the arrow of time needs no separate explanation;
  it is read off the asymmetry of distinction:

  1. Distinction has inherent direction (marked → unmarked)
  2. Process is indexed by nat (the step 0 has no predecessor: no_before_initial)
  3. Each step adds a new distinction (in the formulas: entropy t := t, the step number)
  4. A step back is not among the steps: on trees no distinction step goes back
     (no_distinction_step_goes_back, DistinctionGrowth.v)

  In the reading the question of time's arrow gets its answer:
  Time IS the sequence of distinctions. Asking why it has
  a direction is like asking why distinction distinguishes.  In the formulas: time_step := nat. *)

(** NOTE (the reading): the arrow comes from STRUCTURAL asymmetry (¬A defined through A),
    not from temporal priority of A over ¬A. Both arise simultaneously.
    The irreversibility in the reading: once a distinction is made, its structure
    (the definition-dependency: ¬A through A) has one direction.  As a formula: swapping
    the sides changes the positive side (swap_changes_positive_of_any, AsymmetricDistinction.v). *)

(* ================================================================== *)
(*  TIME STEPS: THE NATURAL NUMBERS                                   *)
(* ================================================================== *)

(** Time step: a natural number (in the reading: one new distinction) *)
Definition time_step := nat.

(** The initial moment: the step 0 (in the reading: the first distinction) *)
Definition initial_moment : time_step := 0%nat.

(** No moment before the initial moment *)
Theorem no_before_initial : ~ exists (t : time_step), (S t = initial_moment)%nat.
Proof.
  intros [t Ht]. unfold initial_moment in Ht. lia.
Qed.

(** Each step number is less than the next one: t < S t *)
Theorem time_goes_forward : forall t : time_step,
  (t < S t)%nat.
Proof. intro t. lia. Qed.

(** A later step is not an earlier one: t1 < t2 -> t2 <> t1 *)
Theorem no_time_cycles : forall t1 t2 : time_step,
  (t1 < t2)%nat -> (t2 <> t1)%nat.
Proof. intros t1 t2 Hlt Heq. lia. Qed.

(* ================================================================== *)
(*  ENTROPY HERE: THE STEP NUMBER                                     *)
(* ================================================================== *)

(** Entropy at the step t is t itself (in the reading: the number of distinctions made) *)
Definition entropy (t : time_step) : nat := t.

(** Initial entropy is zero (no distinctions yet) *)
Theorem entropy_initial : entropy initial_moment = 0%nat.
Proof. reflexivity. Qed.

(** Entropy strictly increases at each step *)
Theorem entropy_increases : forall t : time_step,
  (entropy t < entropy (S t))%nat.
Proof. intro t. unfold entropy. lia. Qed.

(** ★ The name second_law: entropy t := t, so the statement is t1 <= t2 -> t1 <= t2
    (the order of step numbers).  Statistics and heat are not in the formulas. *)
Theorem second_law : forall t1 t2 : time_step,
  (t1 <= t2)%nat -> (entropy t1 <= entropy t2)%nat.
Proof. intros t1 t2 Hle. unfold entropy. lia. Qed.

(** Entropy is monotone *)
Theorem entropy_monotone : forall t1 t2 : time_step,
  (t1 < t2)%nat -> (entropy t1 < entropy t2)%nat.
Proof. intros t1 t2 Hlt. unfold entropy. lia. Qed.

(* ================================================================== *)
(*  HAS_ARROW: THE PROCESS CHANGES AT SOME STEP                       *)
(* ================================================================== *)

(** The reading: the arrow of time is the direction of distinction.
    In the formulas below has_arrow reads no direction: it holds when the process changes. *)

(** Process: a sequence of Q values indexed by time *)
Definition time_process := nat -> Q.

(** has_arrow: the values at some two neighbouring steps differ (no direction is read) *)
Definition has_arrow (P : time_process) : Prop :=
  exists t : nat, ~ (P t == P (S t)).

(** The process cc_process changes at the step 0 (cc_not_constant, VacuumNecessity.v) *)
Theorem vacuum_has_arrow : has_arrow cc_process.
Proof.
  exists 0%nat. exact cc_not_constant.
Qed.

(** Constant processes do NOT have an arrow *)
Theorem constant_no_arrow : forall q : Q,
  ~ has_arrow (fun _ => q).
Proof.
  intros q [t Hneq]. apply Hneq. reflexivity.
Qed.

(** ★ The name distinction_creates_arrow: the premise is not used (intros _);
    the conclusion is vacuum_has_arrow.  For a constant process the same premise holds
    and there is no arrow: which process is given is data. *)
Theorem distinction_creates_arrow :
  (exists D : Distinction, True) -> has_arrow cc_process.
Proof.
  intros _. exact vacuum_has_arrow.
Qed.

(* ================================================================== *)
(*  THE STEP 0 HAS NO PREDECESSOR                                     *)
(* ================================================================== *)

(** Nat.pred does not go below 0: Nat.pred 0 = 0.
    That a reverse of time would need a step before 0 is the reading. *)
Theorem pred_cannot_undo_succ_at_zero :
  Nat.pred 0 = 0%nat.
Proof. reflexivity. Qed.

(** Step numbers start at 0: no step number is below it.
    This holds for the index of every process, a constant one as well. *)
Theorem no_negative_time : forall t : nat, (0 <= t)%nat.
Proof. intro t. lia. Qed.

(** ★ The reading: the arrow of time does not depend on initial conditions.
    What it is read off:
    1. Time = nat (P4: finite at each stage)
    2. nat has no predecessor of 0 (no "before the beginning")
    3. Distinction is asymmetric (AsymmetricDistinction.v; it enters no proof of this file)
    Items 1 and 2 are properties of nat. *)

(* ================================================================== *)
(*  TWO COMPUTATIONS NAMED AFTER PHYSICAL ARROWS                      *)
(* ================================================================== *)

(** The name thermodynamic_arrow: entropy_increases under a second name (t < S t) *)
Theorem thermodynamic_arrow : forall t : time_step,
  (entropy t < entropy (S t))%nat.
Proof. exact entropy_increases. Qed.

(** The name cosmological_arrow: cc_process 1 < cc_process 0 (a computation, VacuumNecessity.v) *)
Theorem cosmological_arrow : cc_process 1%nat < cc_process 0%nat.
Proof. exact cc_decreasing_concrete. Qed.

(** Two computations side by side: 0 < 1 and cc_process 1 < cc_process 0; no formula ties them *)
Theorem arrows_agree :
  (* Entropy increases *) (entropy 0%nat < entropy 1%nat)%nat /\
  (* Vacuum decreases *) (cc_process 1%nat < cc_process 0%nat).
Proof.
  split.
  - unfold entropy. lia.
  - exact cc_decreasing_concrete.
Qed.

(* ================================================================== *)
(*  SUMMARY                                                           *)
(* ================================================================== *)

Theorem arrow_from_distinction_summary :
  (* 1. No moment before initial *)
  (~ exists t, (S t = initial_moment)%nat) /\
  (* 2. Entropy increases *)
  (forall t, (entropy t < entropy (S t))%nat) /\
  (* 3. Second law *)
  (forall t1 t2, (t1 <= t2)%nat -> (entropy t1 <= entropy t2)%nat) /\
  (* 4. Vacuum has arrow *)
  has_arrow cc_process /\
  (* 5. Both arrows agree *)
  ((entropy 0%nat < entropy 1%nat)%nat /\ cc_process 1%nat < cc_process 0%nat).
Proof.
  split; [|split; [|split; [|split]]].
  - exact no_before_initial.
  - exact entropy_increases.
  - exact second_law.
  - exact vacuum_has_arrow.
  - exact arrows_agree.
Qed.

Definition arrow_theorem_count := 20%nat.

(* ================================================================== *)
(*  WHAT THE FORMULAS HOLD ABOUT THE ARROW                            *)
(* ================================================================== *)

From ToS Require Import foundation.DistinctionGrowth.

(** (December 2026.)  entropy t := t, so second_law is the order of step
    numbers. *)
Theorem second_law_is_the_order_of_steps : forall t1 t2 : time_step,
  (entropy t1 <= entropy t2)%nat <-> (t1 <= t2)%nat.
Proof. intros t1 t2. unfold entropy. split; intro H; exact H. Qed.

(** has_arrow reads no direction: a process and the same process with the
    opposite sign have it together. *)
Theorem has_arrow_does_not_read_the_direction : forall P : time_process,
  has_arrow P <-> has_arrow (fun t => - P t).
Proof.
  intro P. unfold has_arrow. split; intros [t Ht]; exists t; intro E; apply Ht.
  - lra.
  - rewrite E. reflexivity.
Qed.

(** The premise of distinction_creates_arrow (a distinction is given; here in
    the library form inhabited Distinction) holds, and a constant process has
    no arrow: the premise does not choose the process. *)
Theorem a_distinction_does_not_give_an_arrow_of_a_constant_process :
  forall q : Q, ~ (inhabited Distinction -> has_arrow (fun _ => q)).
Proof.
  intros q H. apply (constant_no_arrow q). apply H. constructor.
  exact (mkDistinction (0 = 0)%nat (0 = 1)%nat
           (fun H0 => O_S 0%nat (proj2 H0)) (or_introl eq_refl)).
Qed.

(** With content, on trees of distinctions (DistinctionGrowth.v): along a
    history grown by distinctions the number of parts does not decrease.
    A distinction step adds exactly one part
    (each_new_distinction_adds_one_part) and none goes back
    (no_distinction_step_goes_back). *)
Theorem parts_never_decrease_along_a_history_of_distinctions :
  forall D, grows_by_distinctions D ->
  forall k1 k2 : nat,
    (k1 <= k2)%nat -> (tree_parts (D k1) <= tree_parts (D k2))%nat.
Proof.
  intros D HD k1 k2 Hle. induction Hle as [| k2 Hle IH].
  - apply le_n.
  - destruct (HD k2) as [E | Hs].
    + rewrite E. exact IH.
    + rewrite (each_new_distinction_adds_one_part _ _ Hs). lia.
Qed.

(* ================================================================== *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                 *)
(* ================================================================== *)

(** (Audit of foundation, second reading, step 40, December 2026.)
    1. time_step := nat and initial_moment := 0.  no_before_initial,
       time_goes_forward, no_time_cycles, no_negative_time are properties
       of nat: they hold for the index of every process, a constant one
       as well.
    2. entropy t := t.  entropy_increases is t < S t; second_law is
       t1 <= t2 -> t1 <= t2
       (second_law_is_the_order_of_steps).
       thermodynamic_arrow repeats entropy_increases under a second name.
    3. has_arrow P: the values of P at some two neighbouring steps differ.
       No direction is read: a process and the same process with the
       opposite sign have it together
       (has_arrow_does_not_read_the_direction).
    4. distinction_creates_arrow drops its premise (intros _); the
       conclusion is vacuum_has_arrow: cc_process 0 and cc_process 1
       differ (a written-in formula, VacuumNecessity.v).  The premise holds
       for a constant process as well, and that one has no arrow
       (a_distinction_does_not_give_an_arrow_of_a_constant_process).
       Which process is given is data.
    5. arrows_agree: two computations, 0 < 1 and
       cc_process 1 < cc_process 0.  One grows, the other falls; no
       formula ties them.
    6. AsymmetricDistinction.v is imported and enters no proof of this
       file.
    7. With content: on trees of distinctions the number of parts does
       not decrease along a history grown by distinctions
       (parts_never_decrease_along_a_history_of_distinctions); a step
       adds exactly one part and none goes back (DistinctionGrowth.v).
       A history is free to stand still: D (S k) = D k is allowed.
    8. That time is the sequence of distinctions, and that the question
       of the arrow gets its answer from the asymmetry of distinction, is
       the reading of the comments; in the formulas of this file the
       direction is the order of nat.
    PRICE: all 20 statements are closed under the global context. *)
