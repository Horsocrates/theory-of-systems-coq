(** * L5_Indivisible.v — two histories with common ends and a different middle: path-dependence
    Elements: DSet, History, State, Transition
    Roles:    monotonicity, inclusion, path-dependence
    Rules:    a differing step + a sensitive transition -> indivisible; D(K) ⊆ D(K+1) is not used there
    Status:   Standalone — only Stdlib imports
    STATUS: 24 Qed, 0 Admitted, 0 axioms; what the formulas hold: the closing note at the end
    Author: Horsocrates | Date: March 2026

    NOTE: L5_monotone (D(K) ⊆ D(K+1)) is a premise of the theorems of this
    file.  What is derived (settheory/KruskalTheorem.v, 2026-12-06): in
    every history of finite trees an earlier tree embeds into a later one,
    and an ascending sub-history exists (Kruskal's theorem; price: classic).
    Preservation at EVERY step is not derived from it; L5_as_Theorem.v
    states what is proved.
*)

From Stdlib Require Import QArith Lia ZArith List Bool.
From Stdlib Require Import Lqa.
Import ListNotations.
Open Scope Q_scope.

(** * Core Definitions *)

(** Distinction set *)
Definition DSet := list nat.

(** Subset inclusion for distinction sets *)
Definition dset_included (D1 D2 : DSet) : Prop :=
  forall d, In d D1 -> In d D2.

(** History: sequence of distinction sets indexed by time *)
Definition History := nat -> DSet.

(** L5 monotonicity (a premise about a history): each record is included in the next one *)
Definition L5_monotone (H : History) : Prop :=
  forall K, dset_included (H K) (H (S K)).

(** * Basic Properties *)

Lemma dset_included_refl : forall D, dset_included D D.
Proof.
  intros D d Hd. exact Hd.
Qed.

Lemma dset_included_trans : forall D1 D2 D3,
  dset_included D1 D2 -> dset_included D2 D3 -> dset_included D1 D3.
Proof.
  intros D1 D2 D3 H12 H23 d Hd.
  apply H23. apply H12. exact Hd.
Qed.

(** Key lemma: monotonicity extends to any future step *)
Lemma history_in_current : forall H K K',
  L5_monotone H -> (K' <= K)%nat -> dset_included (H K') (H K).
Proof.
  intros H K K' Hmono Hle.
  induction K as [|K IH].
  - assert (K' = 0)%nat by lia. subst. intros d Hd. exact Hd.
  - destruct (Nat.eq_dec K' (S K)).
    + subst. intros d Hd. exact Hd.
    + assert (K' <= K)%nat by lia.
      intros d Hd. apply Hmono. apply IH. exact H0. exact Hd.
Qed.

(** * State and Configuration *)

Definition State := (nat * DSet)%type.

Definition same_config_diff_D (s1 s2 : State) : Prop :=
  fst s1 = fst s2 /\ snd s1 <> snd s2.

(** * Concrete Example: Two Histories *)

Definition H1 (K : nat) : DSet :=
  match K with
  | O => [1%nat]
  | S O => [1%nat; 2%nat]
  | _ => [1%nat; 2%nat; 3%nat]
  end.

Definition H2 (K : nat) : DSet :=
  match K with
  | O => [1%nat]
  | S O => [1%nat; 3%nat]
  | _ => [1%nat; 2%nat; 3%nat]
  end.

Lemma H1_monotone : L5_monotone H1.
Proof.
  intros K d Hd. destruct K as [|[|[|K']]]; simpl in *; intuition.
Qed.

Lemma H2_monotone : L5_monotone H2.
Proof.
  intros K d Hd. destruct K as [|[|[|K']]]; simpl in *; intuition.
Qed.

Lemma same_initial : H1 0%nat = H2 0%nat.
Proof. reflexivity. Qed.

Lemma same_final : H1 2%nat = H2 2%nat.
Proof. reflexivity. Qed.

Lemma diff_intermediate : H1 1%nat <> H2 1%nat.
Proof.
  simpl. intro Heq. congruence.
Qed.

(** * Transition Functions and Path Dependence *)

(** A transition function maps a distinction set and two time indices to a Q value *)
Definition Transition := DSet -> nat -> nat -> Q.

(** T is distinction-sensitive at (D1, D2, t1, t2): if D1 and D2 differ, the two values differ *)
Definition distinction_sensitive (T : Transition) (D1 D2 : DSet) (t1 t2 : nat) : Prop :=
  D1 <> D2 -> T D1 t1 t2 <> T D2 t1 t2.

(** Path through a history at time K *)
Definition path_value (T : Transition) (H : History) (K : nat) : Q :=
  T (H K) K (S K).

(** Two histories give different intermediate transitions *)
Lemma path_dependent_example : forall T,
  distinction_sensitive T (H1 1%nat) (H2 1%nat) 1%nat 2%nat ->
  path_value T H1 1%nat <> path_value T H2 1%nat.
Proof.
  intros T Hsens.
  unfold path_value.
  apply Hsens.
  exact diff_intermediate.
Qed.

(** * Indivisibility Theorem *)

(** A process is indivisible if knowing only start and end states
    is insufficient to determine intermediate transitions —
    the full path (history) matters *)
Definition indivisible (T : Transition) (Ha Hb : History) : Prop :=
  Ha 0%nat = Hb 0%nat ->
  (exists N, Ha N = Hb N /\ (N >= 2)%nat) ->
  (exists K, (0 < K)%nat /\ path_value T Ha K <> path_value T Hb K).

(** The two premises of monotonicity are not used in the proof: sensitivity gives the conclusion *)
Lemma L5_implies_indivisible : forall T,
  L5_monotone H1 ->
  L5_monotone H2 ->
  distinction_sensitive T (H1 1%nat) (H2 1%nat) 1%nat 2%nat ->
  indivisible T H1 H2.
Proof.
  intros T Hm1 Hm2 Hsens _ _.
  exists 1%nat. split.
  - lia.
  - apply path_dependent_example. exact Hsens.
Qed.

(** * Additional Properties *)

(** Monotone history: initial distinctions persist forever *)
Lemma initial_persists : forall H K d,
  L5_monotone H -> In d (H 0%nat) -> In d (H K).
Proof.
  intros H K d Hmono Hd.
  apply (history_in_current H K 0%nat Hmono).
  - lia.
  - exact Hd.
Qed.

(** Inclusion along K1 <= K2 <= K3 (the middle K2 is not needed: history_in_current) *)
Lemma monotone_compose : forall H K1 K2 K3,
  L5_monotone H -> (K1 <= K2)%nat -> (K2 <= K3)%nat ->
  dset_included (H K1) (H K3).
Proof.
  intros H K1 K2 K3 Hmono H12 H23.
  apply (dset_included_trans (H K1) (H K2) (H K3)).
  - apply history_in_current; assumption.
  - apply history_in_current; assumption.
Qed.

(** States from same time but different histories can differ *)
Lemma states_at_intermediate :
  same_config_diff_D (1%nat, H1 1%nat) (1%nat, H2 1%nat).
Proof.
  split.
  - reflexivity.
  - exact diff_intermediate.
Qed.

(** H1 includes 2 at step 1 but H2 does not *)
Lemma H1_has_2_at_1 : In 2%nat (H1 1%nat).
Proof. simpl. right. left. reflexivity. Qed.

Lemma H2_lacks_2_at_1 : ~ In 2%nat (H2 1%nat).
Proof.
  simpl. intros [H | [H | H]]; lia.
Qed.

(** H2 includes 3 at step 1 but H1 does not *)
Lemma H2_has_3_at_1 : In 3%nat (H2 1%nat).
Proof. simpl. right. left. reflexivity. Qed.

Lemma H1_lacks_3_at_1 : ~ In 3%nat (H1 1%nat).
Proof.
  simpl. intros [H | [H | H]]; lia.
Qed.

(** The empty history is monotone *)
Lemma empty_history_monotone : L5_monotone (fun _ => @nil nat).
Proof.
  intros K d Hd. exact Hd.
Qed.

(** Constant history is monotone *)
Lemma const_history_monotone : forall D, L5_monotone (fun _ => D).
Proof.
  intros D K d Hd. exact Hd.
Qed.

(** * Synthesis *)

(** The results side by side: the differing middle and a sensitive transition give path-dependence *)
Lemma L5_indivisible_synthesis :
  (* Both histories are L5-monotone *)
  L5_monotone H1 /\
  L5_monotone H2 /\
  (* They share endpoints *)
  H1 0%nat = H2 0%nat /\
  H1 2%nat = H2 2%nat /\
  (* But differ in the middle *)
  H1 1%nat <> H2 1%nat /\
  (* A transition sensitive at the middle step gives different path values there *)
  (forall T,
    distinction_sensitive T (H1 1%nat) (H2 1%nat) 1%nat 2%nat ->
    indivisible T H1 H2).
Proof.
  split. { exact H1_monotone. }
  split. { exact H2_monotone. }
  split. { exact same_initial. }
  split. { exact same_final. }
  split. { exact diff_intermediate. }
  intros T Hsens.
  exact (L5_implies_indivisible T H1_monotone H2_monotone Hsens).
Qed.

(** * What gives the path-dependence *)

(** (December 2026.)  The general form: a step at which two histories
    differ and a transition sensitive there.  Monotonicity is not among the
    premises. *)
Theorem indivisible_from_a_differing_step :
  forall (T : Transition) (Ha Hb : History) (K : nat),
  (0 < K)%nat -> Ha K <> Hb K ->
  distinction_sensitive T (Ha K) (Hb K) K (S K) ->
  indivisible T Ha Hb.
Proof.
  intros T Ha Hb K HK Hne Hsens _ _. exists K. split.
  - exact HK.
  - unfold path_value. apply Hsens. exact Hne.
Qed.

(** The premise of sensitivity is met by some transition ... *)
Theorem a_sensitive_transition_exists :
  exists T : Transition,
    distinction_sensitive T (H1 1%nat) (H2 1%nat) 1%nat 2%nat.
Proof.
  exists (fun D _ _ => match D with [_; 2%nat] => 1 | _ => 0 end).
  intros _ H. simpl in H. discriminate H.
Qed.

(** ... and it is a premise: for a constant transition the same two
    histories are not indivisible. *)
Theorem a_constant_transition_is_not_indivisible : forall q : Q,
  ~ indivisible (fun _ _ _ => q) H1 H2.
Proof.
  intros q H.
  destruct (H same_initial (ex_intro _ 2%nat (conj same_final (le_n 2))))
    as [K [_ HK]].
  apply HK. reflexivity.
Qed.

(** A history that is not L5-monotone (it drops its member at the step 1),
    paired with H1: the same conclusion. *)
Definition H_drop (K : nat) : DSet :=
  match K with
  | O => [1%nat]
  | S O => []
  | _ => [1%nat; 2%nat; 3%nat]
  end.

Theorem indivisible_with_a_non_monotone_history :
  ~ L5_monotone H_drop /\
  H1 0%nat = H_drop 0%nat /\ H1 2%nat = H_drop 2%nat /\
  (forall T,
     distinction_sensitive T (H1 1%nat) (H_drop 1%nat) 1%nat 2%nat ->
     indivisible T H1 H_drop).
Proof.
  split; [ | split; [ | split ] ].
  - intro H. exact (H 0%nat 1%nat (or_introl eq_refl)).
  - reflexivity.
  - reflexivity.
  - intros T Hs. apply (indivisible_from_a_differing_step T H1 H_drop 1%nat).
    + lia.
    + simpl. discriminate.
    + exact Hs.
Qed.

(** * Closing note: what the formulas of this file hold *)

(** (Audit of foundation, second reading, step 40, December 2026.)
    1. L5_monotone is a premise about a history (the NOTE of the header).
       What it gives here: an earlier record is included in a later one
       (history_in_current, initial_persists, monotone_compose).
    2. indivisible T Ha Hb: if the two histories agree at 0 and at some
       N >= 2, then at some step K > 0 the path values differ.  K is not
       bounded by N in the formula.
    3. L5_implies_indivisible does not use its two premises of
       monotonicity: the conclusion follows from the sensitivity of T at
       the step 1, where H1 and H2 differ (diff_intermediate).
       The general form: indivisible_from_a_differing_step.
    4. The same conclusion holds for a pair with a history that is not
       monotone (indivisible_with_a_non_monotone_history).  In the
       formulas path-dependence does not come from L5 monotonicity.
    5. Sensitivity is a premise about the transition
       (a_sensitive_transition_exists: it is met by some transition;
       a_constant_transition_is_not_indivisible: for a constant
       transition H1 and H2 are not indivisible).
    6. H1 and H2 are written in: they are monotone, share the records at
       0 and 2 and differ at 1 (L5_indivisible_synthesis).
    7. That L5 monotonicity creates path-dependent processes is the
       reading of the title and of the comments.
    PRICE: all 24 statements are closed under the global context. *)
