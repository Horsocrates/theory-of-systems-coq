(** * ERRChessMeasure.v — Number of pieces along a recorded game as ToS System

    A small model of what a completed move does to the number of pieces on the
    board.  Along any recorded line of play the number does not grow; after a
    capture the earlier number does not return; the number alone does not bring
    the play to an end.

    Elements: kinds of completed action [Action]; numbers of pieces after each
              entry of a record; numbered entries, with [AfterEnd] filling the
              places after the end of a finite record.
    Roles:    [changes] — to say how many of the pieces involved stand on the
              board before and after an action; [accounts] — to link two
              neighbouring numbers; [recorded] — to admit a record; [tick] — to
              number the entries; [measure] — to give the quantity for the
              condition of [ERRDynamicsLyapunov].
    Rules:    pieces not involved stay; a capture removes exactly one piece; a
              promotion replaces the pawn by one piece; castling moves two
              pieces and removes none; after [AfterEnd] only [AfterEnd] follows.
    Status:   a small model of the count, not a model of chess.  Proved for every
              admitted record: [later_count], [capture_leaves_layer]; and
              [count_alone_does_not_end_play] for the inference from the count to
              an end.
    STATUS: 10 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026

    ============================== E/R/R razbor ==============================
    Goal: to check on an example that a quantity which does not grow leaves its
      earlier layers for good, and that this is not yet an end of the process.
    Rules (they stand before the roles and the elements):
      - every action has a fixed effect on the number: minus one for a capture,
        zero for the rest ([exact_effect]);
      - at most [k] pieces is kept from step to step ([at_most_invariant]);
        exactly [k] pieces need not be kept, since a capture leaves the layer.
    Roles (the functions the rules call for): giving the effect of an action,
      linking neighbouring numbers, numbering, measuring.
    Elements (selected for the roles): seven kinds of action; the numbers 32 and
      31 for the example ([layer_32_is_left]).
    P4 diagnostic (could it be otherwise? — answered by an example):
      a record of quiet actions with 32 pieces satisfies the same conditions and
      has no end ([quiet_forever]); the end needs a rule of its own.
    Boundaries:
      1. Only the effect of an action on the number of pieces is modelled.
         Legal positions are not generated.
      2. The list of kinds in [Action] is an input; that it covers every legal
         move is not proved.
      3. The rules of awarding a game and of a draw are not implemented.
      4. [quiet_forever] is not a legal infinite game: it refutes only the
         inference from the count to an end.
      5. [recorded] speaks of a given record; the choice of moves by the players
         is outside, and the theorems hold for every record.
*)


From Stdlib Require Import ZArith QArith Lia.
From ToS Require Import TheoryOfSystems_Core_ERR.
From ToS Require Import foundation.ERRComposition foundation.ERRDynamics.
From ToS Require Import foundation.ERRDynamicsInvariant foundation.ERRDynamicsLyapunov.

(** Module [ChessMeasure]: the effect of an action, the number along a record,
    and a record without an end. *)
Module ChessMeasure.
(* ================================================================== *)
(** ** 1. The effect of an action on the number of pieces              *)
(* ================================================================== *)

Open Scope nat_scope.

(** Count only occupied squares after a completed move. The ledger removes
    moving pieces from their old squares and any one victim, then places
    the moving pieces at the destination. Other pieces are unchanged.
    Castling moves king and rook together without taking a piece.
    A promotion replaces the pawn with exactly one piece, with or without
    taking one opponent. En passant removes the victim off the target square.
    There are no drops. AfterEnd pads a finite record, not a further move. *)
Inductive Action :=
  Quiet | Castle | Capture | EnPassant | Promote | PromoteCapture | AfterEnd.
Definition changes (a : Action) : nat * nat :=
  match a with
  | Quiet | Promote => (1, 1)
  | Castle => (2, 2)
  | Capture | EnPassant | PromoteCapture => (2, 1)
  | AfterEnd => (0, 0)
  end.
Definition captures (a : Action) : bool :=
  match a with Capture | EnPassant | PromoteCapture => true | _ => false end.
Definition accounts (a : Action) (before after : nat) : Prop :=
  exists untouched,
    before = untouched + fst (changes a) /\ after = untouched + snd (changes a).

(** A capture lowers the number by one, any other action keeps it. *)
Lemma exact_effect : forall a x y, accounts a x y ->
  x = y + (if captures a then 1 else 0).
Proof. intros a x y [u [Hx Hy]]. destruct a; simpl in *; lia. Qed.

(** The system clock indexes a fixed trace. Quantifying over traces keeps
    the result independent of the players' choice of moves. The clock
    continues to index padded entries without claiming more chess moves. *)
Definition Clock : FunctionalSystem L2.
Proof.
  refine {| fs_constitution := TrivialConstitution; fs_domain := nat;
            fs_relations := fun _ _ => True; fs_functional := I;
            fs_element_level := fun _ => L1; fs_level_valid := fun _ => _ |}.
  exact L1_lt_L2.
Defined.
Definition tick : InsideOperator Clock :=
  @mkERRMorphism L2 Clock Clock Datatypes.S (fun _ _ _ => I).
Lemma tick_at : forall n : nat, evolve tick 0 n = n.
Proof.
  induction n as [|n IH]; [reflexivity|].
  change (S (evolve tick 0 n) = S n). now rewrite IH.
Qed.

(* ================================================================== *)
(** ** 2. The number along a record                                    *)
(* ================================================================== *)

(** An admitted record: neighbouring numbers are linked by the action between
    them, and nothing follows the end. *)
Definition recorded (a : nat -> Action) (p : nat -> nat) : Prop :=
  (forall n, accounts (a n) (p n) (p (S n))) /\
  (forall n, a n = AfterEnd -> a (S n) = AfterEnd).
Definition measure (p : nat -> nat) (n : nat) := inject_Z (Z.of_nat (p n)).

Section Trace.
Variables (a : nat -> Action) (p : nat -> nat).
Hypothesis valid : recorded a p.

Lemma step_count : forall n, p (S n) <= p n.
Proof.
  intro n. pose proof (exact_effect _ _ _ (proj1 valid n)). lia.
Qed.

(** The number of pieces meets the condition of [ERRDynamicsLyapunov]: it does
    not grow at any step. *)
Theorem board_lyapunov : Lyapunov tick (measure p).
Proof.
  intro n. change (measure p (S n) <= measure p n)%Q.
  unfold measure. rewrite <- Zle_Qle. apply Nat2Z.inj_le. apply step_count.
Qed.

(** The number of pieces does not grow along a record. *)
Theorem later_count : forall m n, m <= n -> p n <= p m.
Proof.
  intros m n Hmn.
  pose proof (lyapunov_nonincreasing tick (measure p) board_lyapunov
    0 m n Hmn) as H.
  rewrite !tick_at in H. unfold measure in H.
  rewrite <- Zle_Qle in H. apply Nat2Z.inj_le. exact H.
Qed.

(** A sublevel set is forward invariant. A layer of exact equality
    need not be invariant, since captures can leave the layer. *)
Theorem at_most_invariant : forall k, invariant tick (fun i => p i <= k).
Proof.
  intros k i H. change (p (S i) <= k). exact (Nat.le_trans _ _ _ (step_count i) H).
Qed.

(** After a capture the earlier number does not return: every later number is
    less. *)
Theorem capture_leaves_layer : forall m, captures (a m) = true ->
  forall n, m < n -> p n < p m.
Proof.
  intros m Htake n Hmn.
  pose proof (exact_effect _ _ _ (proj1 valid m)) as E.
  rewrite Htake in E. pose proof (later_count (S m) n Hmn). lia.
Qed.

(** The example with the initial 32 pieces: after a capture there are 31, and
    never more. *)
Corollary layer_32_is_left : forall m, p m = 32 -> captures (a m) = true ->
  p (S m) = 31 /\ forall n, m < n -> p n <= 31.
Proof.
  intros m H32 Htake. pose proof (exact_effect _ _ _ (proj1 valid m)) as E.
  rewrite Htake in E. split; [lia|].
  intros n Hmn. pose proof (capture_leaves_layer m Htake n Hmn). lia.
Qed.
End Trace.

(* ================================================================== *)
(** ** 3. The count alone gives no end                                 *)
(* ================================================================== *)

(** A record that meets the conditions on the count and has no end marker.  It
    is not a legal infinite game: it refutes the inference from the count alone
    to an end. *)
Definition quiet_forever (_ : nat) := Quiet.
Definition unchanged (_ : nat) := 32.
Lemma quiet_record : recorded quiet_forever unchanged.
Proof.
  split.
  - intro n. exists 31. split; reflexivity.
  - intros n H. discriminate.
Qed.
(** The count alone does not end the play: the conditions hold, the number does
    not strictly decrease, and no entry is the end. *)
Theorem count_alone_does_not_end_play :
  recorded quiet_forever unchanged /\ Lyapunov tick (measure unchanged) /\
  ~ StrictLyapunov tick (measure unchanged) /\
  ~ (exists n, quiet_forever n = AfterEnd).
Proof.
  split; [exact quiet_record|].
  split; [exact (board_lyapunov _ _ quiet_record)|]. split.
  - intros [_ H]. assert (H0 : ~ equilibrium tick 0) by (intro E; discriminate).
    exact (Qlt_irrefl (measure unchanged 0) (H 0 H0)).
  - intros [n H]. discriminate.
Qed.
End ChessMeasure.
