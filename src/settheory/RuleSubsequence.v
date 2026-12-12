(** * RuleSubsequence.v — An ascending sub-history kept as a rule
    Elements: stages of a history (natural numbers); the elements standing at
              these stages
    Roles:    a sub-history — a rule "position k — stage i" [idx : rseq nat],
              total and single-valued; "terminal" stage — one with no later
              element above it
    Rules:    a single-valued step "the least admissible next stage" unfolds
              into one sub-history (L5: the least number, nothing is chosen);
              in a well-quasi-ordered history the terminal stages are bounded,
              hence from some stage on every stage has a later one above it,
              and the least such stages form an ascending sub-history
    Status:   third brick of the line "Kruskal's theorem with L5 in place of
              choice" (author's decision 100-a, 2026-12-06).  Supplies the
              step that classically takes an infinite ascending subsequence.
    STATUS: 13 Qed, 0 Admitted, 0 axioms beyond classic
    Author: Horsocrates | Date: December 2026

    Price by [Print Assumptions]: [compose_is_rseq], [cstep_fun], [cstart_D],
    [chain_idx_zero], [chain_idx_D], [rseq_chain_trans], [asc_link_trans] are
    closed under the global context; the existence of the next stage
    ([cstep_tot]) and what stands on it rest on [classic] alone.
    [L4_witness] is not used: the sub-history is a rule over finite
    beginnings (a role-limit), no function [nat -> nat] is formed.
*)

From Stdlib Require Import Arith Lia List.
From ToS Require Import ToS_Axioms.
From ToS Require Import settheory.MinimalBadRule.
Import ListNotations.

(* ================================================================== *)
(** ** A history read along a sub-history                              *)
(* ================================================================== *)

Definition compose {A : Type} (s : rseq A) (idx : rseq nat) : rseq A :=
  fun k a => exists i, idx k i /\ s i a.

Lemma compose_is_rseq : forall (A : Type) (s : rseq A) (idx : rseq nat),
  is_rseq s -> is_rseq idx -> is_rseq (compose s idx).
Proof.
  intros A s idx [Hst Hsf] [Hit Hif]. split.
  - intro k. destruct (Hit k) as [i Hi]. destruct (Hst i) as [a Ha].
    exists a, i. split; assumption.
  - intros k a b [i [Hi Ha]] [j [Hj Hb]].
    assert (E : i = j) by (apply (Hif k); assumption). subst j.
    apply (Hsf i); assumption.
Qed.

(* ================================================================== *)
(** ** The chain of least admissible next stages                       *)
(* ================================================================== *)

Section ChainRule.
  Variable D : nat -> Prop.
  Variable E : nat -> nat -> Prop.
  Variable i0 : nat.
  Hypothesis D_start : D i0.
  Hypothesis D_next : forall i, D i -> exists j, E i j /\ D j.

  (** the step: start at [i0]; after stage [i] take the least stage linked
      to [i] and lying in [D] *)
  Definition cstep (l : list nat) (a : nat) : Prop :=
    (l = [] /\ a = i0)
    \/ (exists l' i, l = l' ++ [i]
          /\ (E i a /\ D a) /\ (forall b, E i b /\ D b -> a <= b)).

  (** the step is single-valued: no axiom *)
  Lemma cstep_fun : forall l a b, cstep l a -> cstep l b -> a = b.
  Proof.
    intros l a b Ha Hb.
    destruct Ha as [[El Ea] | [l1 [i [El [Ha Hmin]]]]];
      destruct Hb as [[El' Eb] | [l2 [j [El' [Hb Hmin']]]]].
    - subst a b. reflexivity.
    - exfalso. rewrite El in El'. destruct l2; simpl in El'; discriminate El'.
    - exfalso. rewrite El in El'. destruct l1; simpl in El'; discriminate El'.
    - rewrite El in El'. apply app_inj_tail in El'. destruct El' as [_ Eij]. subst j.
      pose proof (Hmin b Hb). pose proof (Hmin' a Ha). lia.
  Qed.

  Lemma cstart_D : forall l, Start nat cstep l -> forall x, In x l -> D x.
  Proof.
    intros l Hl. induction Hl as [|l a Hl IH Hstep]; intros x Hin.
    - destruct Hin.
    - apply in_app_or in Hin. destruct Hin as [Hin | [Ex | []]].
      + apply IH. exact Hin.
      + subst x. destruct Hstep as [[_ Ea] | [l' [i [_ [[_ Ha] _]]]]].
        * subst a. exact D_start.
        * exact Ha.
  Qed.

  (** the step exists: [classic], through the least-number principle *)
  Lemma cstep_tot : forall l, Start nat cstep l -> exists a, cstep l a.
  Proof.
    intro l. induction l as [|i l' _] using rev_ind; intro Hl.
    - exists i0. left. split; reflexivity.
    - assert (Di : D i).
      { apply (cstart_D (l' ++ [i]) Hl). apply in_or_app. right. left. reflexivity. }
      destruct (D_next i Di) as [j Hj].
      destruct (least_nat (fun b => E i b /\ D b) (ex_intro _ j Hj)) as [a [Ha Hmin]].
      exists a. right. exists l', i.
      split; [reflexivity | split; [exact Ha | exact Hmin]].
  Qed.

  Definition chain_idx : rseq nat := run nat cstep.

  Lemma chain_idx_is_rseq : is_rseq chain_idx.
  Proof.
    apply run_is_rseq.
    - intros l a b _. apply cstep_fun.
    - exact cstep_tot.
  Qed.

  Lemma chain_idx_zero : chain_idx 0 i0.
  Proof.
    exists []. split; [apply start_nil | split; [reflexivity | ]].
    left. split; reflexivity.
  Qed.

  Lemma chain_idx_D : forall k i, chain_idx k i -> D i.
  Proof.
    intros k i [l [Hl [_ Hstep]]].
    apply (cstart_D (l ++ [i])).
    - apply start_snoc; assumption.
    - apply in_or_app. right. left. reflexivity.
  Qed.

  Lemma chain_idx_step : forall k i j, chain_idx k i -> chain_idx (S k) j -> E i j.
  Proof.
    intros k i j Hi [l [Hl [Hlen Hstep]]].
    destruct Hstep as [[El _] | [l' [i' [El [[HE _] _]]]]].
    - subst l. simpl in Hlen. discriminate Hlen.
    - subst l. apply start_snoc_inv in Hl. destruct Hl as [Hl' Hstep'].
      assert (Hi' : chain_idx k i').
      { exists l'. split; [exact Hl' | split; [ | exact Hstep']].
        rewrite length_app in Hlen. simpl in Hlen. lia. }
      assert (Eq : i = i') by (apply (proj2 chain_idx_is_rseq k); assumption).
      subst i'. exact HE.
  Qed.
End ChainRule.

(** the chain as one statement *)
Theorem chain_rule : forall (D : nat -> Prop) (E : nat -> nat -> Prop) (i0 : nat),
  D i0 -> (forall i, D i -> exists j, E i j /\ D j) ->
  exists idx : rseq nat,
    is_rseq idx /\ idx 0 i0
    /\ (forall k i, idx k i -> D i)
    /\ (forall k i j, idx k i -> idx (S k) j -> E i j).
Proof.
  intros D E i0 H0 Hn. exists (chain_idx D E i0).
  split; [exact (chain_idx_is_rseq D E i0 H0 Hn) | split; [exact (chain_idx_zero D E i0) | split]].
  - exact (chain_idx_D D E i0 H0).
  - exact (chain_idx_step D E i0 H0 Hn).
Qed.

(** a transitive link between neighbouring positions holds between all *)
Lemma rseq_chain_trans : forall (idx : rseq nat) (E : nat -> nat -> Prop),
  is_rseq idx ->
  (forall a b c, E a b -> E b c -> E a c) ->
  (forall k i j, idx k i -> idx (S k) j -> E i j) ->
  forall k l i j, k < l -> idx k i -> idx l j -> E i j.
Proof.
  intros idx E [Htot Hfun] Etr Hstep k l i j Hkl Hi. revert j.
  unfold lt in Hkl. induction Hkl as [|m Hkm IH]; intros j Hj.
  - apply (Hstep k); assumption.
  - destruct (Htot m) as [x Hx].
    apply Etr with (b := x); [apply IH; exact Hx | apply (Hstep m); assumption].
Qed.

(* ================================================================== *)
(** ** The ascending sub-history of a well-quasi-ordered history       *)
(* ================================================================== *)

Section Ascending.
  Variable A : Type.
  Variable P : A -> Prop.
  Variable R : A -> A -> Prop.
  Hypothesis R_trans : forall a b c, R a b -> R b c -> R a c.
  Hypothesis PR_rwqo : rwqo P R.
  Variable s : rseq A.
  Hypothesis s_rseq : is_rseq s.
  Hypothesis s_dom : forall n a, s n a -> P a.

  (** a terminal stage: no later element stands above it *)
  Definition terminal (i : nat) : Prop :=
    forall j a b, i < j -> s i a -> s j b -> ~ R a b.

  (** the link: a later stage whose element stands above *)
  Definition asc_link (i j : nat) : Prop :=
    i < j /\ forall a b, s i a -> s j b -> R a b.

  Lemma asc_link_trans : forall i j k, asc_link i j -> asc_link j k -> asc_link i k.
  Proof.
    intros i j k [Hij Hab] [Hjk Hbc]. split; [lia | ].
    intros a c Ha Hc. destruct (proj1 s_rseq j) as [b Hb].
    apply R_trans with (b := b); [apply Hab | apply Hbc]; assumption.
  Qed.

  (** terminal stages are bounded: an unbounded supply of them would be,
      read along the chain of the least ones, a history without a pair *)
  Lemma terminals_bounded : exists N, forall i, N <= i -> ~ terminal i.
  Proof.
    destruct (classic (exists N, forall i, N <= i -> ~ terminal i)) as [H | H];
      [exact H | exfalso].
    assert (Hunb : forall N, exists i, N <= i /\ terminal i).
    { intro N. destruct (classic (exists i, N <= i /\ terminal i)) as [Hy | Hn];
        [exact Hy | exfalso].
      apply H. exists N. intros i HN Ht. apply Hn. exists i. split; assumption. }
    destruct (Hunb 0) as [i0 [_ Ht0]].
    assert (Hnext : forall i, terminal i -> exists j, i < j /\ terminal j).
    { intros i _. destruct (Hunb (S i)) as [j [Hj Htj]].
      exists j. split; [lia | exact Htj]. }
    destruct (chain_rule terminal (fun i j => i < j) i0 Ht0 Hnext)
      as [idx [Hidx [_ [HD Hstep]]]].
    assert (Hmono : forall k l i j, k < l -> idx k i -> idx l j -> i < j).
    { apply (rseq_chain_trans idx (fun i j => i < j) Hidx); [ | exact Hstep].
      intros a b c Hab Hbc. cbv beta in Hab, Hbc |- *. lia. }
    destruct (PR_rwqo (compose s idx)) as [k [l [a [b [Hkl [Hka [Hlb Hab]]]]]]].
    - apply compose_is_rseq; assumption.
    - intros n a Hna. destruct Hna as [i [_ Ha]]. apply (s_dom i). exact Ha.
    - destruct Hka as [i [Hi Ha]]. destruct Hlb as [j [Hj Hb]].
      apply (HD k i Hi j a b); [apply (Hmono k l); assumption | exact Ha | exact Hb | exact Hab].
  Qed.

  (** the ascending sub-history, as a rule *)
  Theorem rwqo_ascending :
    exists idx : rseq nat,
      is_rseq idx
      /\ (forall k l i j, k < l -> idx k i -> idx l j -> i < j)
      /\ (forall k l i j a b,
            k < l -> idx k i -> idx l j -> s i a -> s j b -> R a b).
  Proof.
    destruct terminals_bounded as [N HN].
    assert (Hnext : forall i, N <= i -> exists j, asc_link i j /\ N <= j).
    { intros i Hi. destruct (classic (exists j, asc_link i j)) as [[j Hj] | Hno].
      - exists j. split; [exact Hj | destruct Hj; lia].
      - exfalso. apply (HN i Hi). intros j a b Hij Ha Hb Hab.
        apply Hno. exists j. split; [exact Hij | ].
        intros a' b' Ha' Hb'.
        rewrite (proj2 s_rseq i a' a Ha' Ha).
        rewrite (proj2 s_rseq j b' b Hb' Hb). exact Hab. }
    destruct (chain_rule (fun i => N <= i) asc_link N (le_n N) Hnext)
      as [idx [Hidx [_ [_ Hstep]]]].
    assert (Hall : forall k l i j, k < l -> idx k i -> idx l j -> asc_link i j).
    { exact (rseq_chain_trans idx asc_link Hidx asc_link_trans Hstep). }
    exists idx. split; [exact Hidx | split].
    - intros k l i j Hkl Hi Hj. exact (proj1 (Hall k l i j Hkl Hi Hj)).
    - intros k l i j a b Hkl Hi Hj Ha Hb.
      exact (proj2 (Hall k l i j Hkl Hi Hj) a b Ha Hb).
  Qed.
End Ascending.
