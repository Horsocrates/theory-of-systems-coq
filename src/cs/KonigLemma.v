(** * KonigLemma.v — Konig's lemma with its step proved

    Elements: nodes of a finitely branching tree
    Roles:    infinite node; the first infinite child
    Rules:    Infinite x: chains of every length start at x

    DecidableKonig.v assumes the step "an infinite node has an infinite child" and takes the test of
    infiniteness as an arbitrary flag.  Here infiniteness is defined, and the step is a theorem: the only
    premise left is a boolean test of infiniteness.

    STATUS: 4 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import List PeanoNat Lia.
From ToS Require Import cs.DecidableSelection cs.DecidableKonig.
Import ListNotations.

Section Tree.
  Variable children : nat -> list nat.

  (* below x there is a chain of n edges *)
  Fixpoint reach (n : nat) (x : nat) : bool :=
    match n with O => true | S m => existsb (reach m) (children x) end.

  (* x is infinite: chains of every length start at x *)
  Definition Infinite (x : nat) : Prop := forall n, reach n x = true.

  Lemma reach_mono : forall m n x, n <= m -> reach m x = true -> reach n x = true.
  Proof.
    induction m as [| m IH]; intros [| n] x Hle H; try reflexivity; [lia |].
    simpl in *. apply existsb_exists in H. destruct H as [c [Hc H]].
    apply existsb_exists. exists c. split; [exact Hc | apply (IH n c); [lia | exact H]].
  Qed.

  (* in a finite list: if no member is infinite, one bound serves all (up to ~ ~) *)
  Lemma common_bound : forall l : list nat, (forall c, In c l -> ~ Infinite c) ->
    ~ ~ (exists N, forall c, In c l -> reach N c = false).
  Proof.
    induction l as [| c l IH]; intros H K.
    - apply K. exists 0. intros c [].
    - apply IH; [intros d Hd; apply H; right; exact Hd |]. intros [N HN].
      apply (H c (or_introl eq_refl)). intro n. destruct (reach n c) eqn:E; [reflexivity | exfalso].
      apply K. exists (n + N). intros d [<- | Hd].
      + destruct (reach (n + N) c) eqn:E2; [| reflexivity].
        rewrite (reach_mono (n + N) n c) in E; [discriminate | lia | exact E2].
      + destruct (reach (n + N) d) eqn:E2; [| reflexivity].
        pose proof (reach_mono (n + N) N d (Nat.le_add_l _ _) E2). rewrite HN in H0; [discriminate | exact Hd].
  Qed.

  (* KONIG'S STEP is a theorem: an infinite node has an infinite child, as soon as
     infiniteness is decided by a boolean test. *)
  Theorem konig_step_proved : forall inf_b : nat -> bool,
    (forall x, inf_b x = true <-> Infinite x) ->
    forall x, inf_b x = true -> exists c, In c (children x) /\ inf_b c = true.
  Proof.
    intros inf_b Hinf x Hx. apply Hinf in Hx.
    destruct (existsb inf_b (children x)) eqn:E; [apply existsb_exists; exact E | exfalso].
    assert (Hno : forall c, In c (children x) -> ~ Infinite c).
    { intros c Hc Hi. apply Hinf in Hi.
      assert (existsb inf_b (children x) = true) by (apply existsb_exists; eauto). congruence. }
    apply (common_bound _ Hno). intros [N HN].
    specialize (Hx (S N)). simpl in Hx. apply existsb_exists in Hx.
    destruct Hx as [c [Hc H]]. rewrite HN in H; [discriminate | exact Hc].
  Qed.

  Theorem konig_lemma : forall inf_b : nat -> bool,
    (forall x, inf_b x = true <-> Infinite x) ->
    forall root, Infinite root ->
      path children inf_b root 0 = root /\
      forall n, In (path children inf_b root (S n)) (children (path children inf_b root n)).
  Proof.
    intros inf_b Hinf root Hr. split; [reflexivity |].
    apply path_edge; [exact (konig_step_proved inf_b Hinf) | apply Hinf; exact Hr].
  Qed.
End Tree.
