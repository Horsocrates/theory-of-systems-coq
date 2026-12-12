(** * HigmanRule.v — Higman's lemma for histories kept as rules
    Elements: letters of an alphabet with one fixed order (an injective code
              into nat); words — finite lists of letters
    Roles:    the embedding of words [lemb R]: the earlier word is preserved
              inside the later one, letter under letter; the tail of a word as
              its proper part; the head as the letter that leads the word
    Rules:    if the letters of a domain are well-quasi-ordered by a
              transitive relation, the words over this domain are
              well-quasi-ordered by the embedding
    Status:   fourth brick of the line "Kruskal's theorem with L5 in place of
              choice" (author's decision 100-a, 2026-12-06).  Higman's lemma
              over an ARBITRARY well-quasi-ordered alphabet — what
              [settheory/KruskalFull.v] names as the missing step.
    STATUS: 5 Qed, 0 Admitted, 0 axioms beyond classic
    Author: Horsocrates | Date: December 2026

    Relation to [settheory/HigmanGeneralAlphabet.v]: there the lemma is
    proved for every FINITE alphabet with no axioms (an inductive bar).
    Here the alphabet is ARBITRARY: any domain well-quasi-ordered by a
    transitive relation — for instance the children of trees, which are
    infinitely many — and the price is [classic].  Kruskal's theorem needs
    this second form.

    The argument (Nash-Williams): take the minimal bad history of words
    ([settheory/MinimalBadRule.v]; the fixed order on words is
    [settheory/WordFixedOrder.v]).  Every word in it is non-empty.  The heads
    form a history of letters; it has an ascending sub-history
    ([settheory/RuleSubsequence.v]).  The tails along it are proper parts of
    the minimal bad history, hence have a pair ([parts_rwqo]); head under
    head and tail under tail give a pair of whole words — against badness.

    Price by [Print Assumptions]: [wsub_code], [wsub_emb], [wsub_dom] are
    closed under the global context; [higman_rule] and [higman_functions]
    rest on [classic] alone.  [L4_witness] is not used; nothing is chosen:
    the minimal bad history and the ascending sub-history are rules whose
    every step is single-valued by a fixed order (L5).
    The lemma itself is classical (Higman 1952; the minimal-bad-sequence
    proof is Nash-Williams 1963); its provability without choice is known.
*)

From Stdlib Require Import Arith Lia List.
From ToS Require Import ToS_Axioms.
From ToS Require Import settheory.MinimalBadRule.
From ToS Require Import settheory.WordFixedOrder.
From ToS Require Import settheory.RuleSubsequence.
Import ListNotations.

(** the embedding of words over a relation on letters *)
Inductive lemb {A : Type} (R : A -> A -> Prop) : list A -> list A -> Prop :=
| lemb_nil : forall m, lemb R [] m
| lemb_cons : forall a l b m, R a b -> lemb R l m -> lemb R (a :: l) (b :: m)
| lemb_skip : forall l b m, lemb R l m -> lemb R l (b :: m).

Section Higman.
  Variable A : Type.
  Variable code : A -> nat.
  Hypothesis code_inj : forall x y, code x = code y -> x = y.
  Variable Dom : A -> Prop.
  Variable R : A -> A -> Prop.
  Hypothesis R_trans : forall a b c, R a b -> R b c -> R a c.
  Hypothesis Dom_rwqo : rwqo Dom R.

  (** the proper part of a word: its tail *)
  Definition wsub (v w : list A) : Prop := exists a, w = a :: v.

  Lemma wsub_code : forall v w, wsub v w -> lcode A code v < lcode A code w.
  Proof. intros v w [a E]. subst w. apply lcode_tail_lt. Qed.

  Lemma wsub_emb : forall x v w, lemb R x v -> wsub v w -> lemb R x w.
  Proof. intros x v w H [a E]. subst w. apply lemb_skip. exact H. Qed.

  Lemma wsub_dom : forall v w, wsub v w -> Forall Dom w -> Forall Dom v.
  Proof. intros v w [a E] H. subst w. inversion H. assumption. Qed.

  Theorem higman_rule : rwqo (Forall Dom) (lemb R).
  Proof.
    intros s0 Hs0 Hd0.
    destruct (classic (rgood (lemb R) s0)) as [Hg | Hb]; [exact Hg | exfalso].
    assert (Hbad : extendable (list A) (Forall Dom) (lemb R) []).
    { apply extendable_nil. exists s0.
      split; [exact Hs0 | split; [exact Hd0 | exact Hb]]. }
    assert (lc_inj : forall v w, lcode A code v = lcode A code w -> v = w).
    { apply lcode_inj. exact code_inj. }
    pose proof (min_bad_is_rseq (list A) (lcode A code) lc_inj
                  (Forall Dom) (lemb R) Hbad) as Hmb.
    pose proof (min_bad_in_dom (list A) (lcode A code) (Forall Dom) (lemb R)) as Hmd.
    pose proof (min_bad_is_bad (list A) (lcode A code) lc_inj
                  (Forall Dom) (lemb R) Hbad) as Hmbad.
    pose proof (parts_rwqo (list A) (lcode A code) lc_inj (Forall Dom) (lemb R) Hbad
                  wsub wsub_code wsub_emb wsub_dom) as Hparts.
    remember (min_bad (list A) (lcode A code) (Forall Dom) (lemb R)) as mb eqn:Emb.
    destruct Hmb as [Hmtot Hmfun].
    (* every word of the minimal bad history is non-empty *)
    assert (Hne : forall n w, mb n w -> exists a v, w = a :: v).
    { intros n w Hw. destruct w as [|a v]; [exfalso | exists a, v; reflexivity].
      destruct (Hmtot (S n)) as [w' Hw'].
      apply Hmbad. unfold rgood. exists n, (S n), [], w'.
      split; [lia | split; [exact Hw | split; [exact Hw' | apply lemb_nil]]]. }
    (* the history of heads *)
    assert (Hhd : is_rseq (fun (n : nat) (a : A) => exists v, mb n (a :: v))).
    { split.
      - intro n. destruct (Hmtot n) as [w Hw].
        destruct (Hne n w Hw) as [a [v E]]. subst w. exists a, v. exact Hw.
      - intros n a b [v Hv] [v' Hv'].
        pose proof (Hmfun n _ _ Hv Hv') as E. injection E as E1 E2. exact E1. }
    assert (Hhd_dom : forall n a, (exists v, mb n (a :: v)) -> Dom a).
    { intros n a [v Hv]. pose proof (Hmd n _ Hv) as HF. inversion HF. assumption. }
    destruct (rwqo_ascending A Dom R R_trans Dom_rwqo
                (fun (n : nat) (a : A) => exists v, mb n (a :: v)) Hhd Hhd_dom)
      as [idx [Hidx [Hmono Hasc]]].
    (* the history of tails along the ascending sub-history of heads *)
    assert (Htl : is_rseq (fun (k : nat) (v : list A) =>
                             exists i a, idx k i /\ mb i (a :: v))).
    { split.
      - intro k. destruct (proj1 Hidx k) as [i Hi]. destruct (Hmtot i) as [w Hw].
        destruct (Hne i w Hw) as [a [v E]]. subst w. exists v, i, a. split; assumption.
      - intros k v v' [i [a [Hi Hv]]] [j [b [Hj Hv']]].
        assert (E : i = j) by (apply (proj2 Hidx k); assumption). subst j.
        pose proof (Hmfun i _ _ Hv Hv') as E. injection E as E1 E2. exact E2. }
    assert (Htl_part : forall k v, (exists i a, idx k i /\ mb i (a :: v)) ->
              part (list A) (lcode A code) (Forall Dom) (lemb R) wsub v).
    { intros k v [i [a [Hi Hv]]]. exists i, (a :: v).
      split; [rewrite <- Emb; exact Hv | exists a; reflexivity]. }
    destruct (Hparts _ Htl Htl_part) as [k [l [v [v' [Hkl [Hkv [Hlv' Hemb]]]]]]].
    destruct Hkv as [i [a [Hi Hv]]]. destruct Hlv' as [j [b [Hj Hv']]].
    apply Hmbad. unfold rgood. exists i, j, (a :: v), (b :: v').
    split; [apply (Hmono k l); assumption | split; [exact Hv | split; [exact Hv' | ]]].
    apply lemb_cons; [ | exact Hemb].
    apply (Hasc k l i j a b Hkl Hi Hj); [exists v; exact Hv | exists v'; exact Hv'].
  Qed.

  (** the usual statement, for histories given by functions *)
  Corollary higman_functions : forall f : nat -> list A,
    (forall n, Forall Dom (f n)) -> exists i j, i < j /\ lemb R (f i) (f j).
  Proof.
    intros f Hf. exact (rwqo_functions (list A) (Forall Dom) (lemb R) higman_rule f Hf).
  Qed.
End Higman.
