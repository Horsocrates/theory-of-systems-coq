(* L5_Conservation.v *)
(* E/R/R: Elements = CDistSets, Roles = a member that stays (reading: conservation), Rules = L5_pres *)
(* Standalone — only Stdlib imports *)
(* STATUS: 30 Qed, 0 Admitted, 0 axioms (what the formulas hold: the closing note at the end) *)
(* Author: Horsocrates | Date: March 2026 *)

From Stdlib Require Import List.
From Stdlib Require Import Nat.
From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
Import ListNotations.

(** * Core Definitions *)

Definition CDistSet := list nat.

Definition chas (s : CDistSet) (d : nat) : bool := existsb (Nat.eqb d) s.

Definition c_subset (D1 D2 : CDistSet) : Prop :=
  forall d, chas D1 d = true -> chas D2 d = true.

Definition L5_pres (D : nat -> CDistSet) : Prop :=
  forall K, c_subset (D K) (D (S K)).

Definition conserved (D : nat -> CDistSet) (q : nat) (K0 : nat) : Prop :=
  chas (D K0) q = true /\
  forall K, (K0 <= K)%nat -> chas (D K) q = true.

(** * The Conservation Theorem *)

Theorem L5_conservation :
  forall (D : nat -> CDistSet) (q : nat) (K0 : nat),
  L5_pres D ->
  chas (D K0) q = true ->
  conserved D q K0.
Proof.
  intros D q K0 HL5 H0. split.
  - exact H0.
  - intros K HK. induction K as [|K' IH].
    + assert (K0 = 0)%nat as Heq by lia. rewrite Heq in H0. exact H0.
    + destruct (Nat.le_gt_cases K0 K') as [Hle | Hgt].
      * apply (HL5 K'). apply IH. exact Hle.
      * assert (K0 = S K') as Heq by lia. rewrite <- Heq. exact H0.
Qed.

(** * A concrete chain D_energy (the name is a label: the lists hold the numbers 10, 20, 30, 40) *)

Definition D_energy (K : nat) : CDistSet :=
  match K with
  | O => [10%nat]
  | S O => [10%nat; 20%nat]
  | S (S O) => [10%nat; 20%nat; 30%nat]
  | S (S (S _)) => [10%nat; 20%nat; 30%nat; 40%nat]
  end.

Lemma energy_has_10_at_0 : chas (D_energy 0) 10 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma energy_has_10_at_1 : chas (D_energy 1) 10 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma energy_has_10_at_2 : chas (D_energy 2) 10 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma energy_has_20_at_1 : chas (D_energy 1) 20 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma energy_pres_0_1 : c_subset (D_energy 0) (D_energy 1).
Proof.
  intros d H. unfold chas in *. simpl in *.
  rewrite Bool.orb_true_iff in H. rewrite Bool.orb_true_iff.
  destruct H as [H|H].
  - left. exact H.
  - simpl in H. discriminate.
Qed.

Lemma energy_pres_1_2 : c_subset (D_energy 1) (D_energy 2).
Proof.
  intros d H. unfold chas in *. simpl in *.
  rewrite Bool.orb_true_iff in H. rewrite Bool.orb_true_iff.
  destruct H as [H|H].
  - left. exact H.
  - rewrite Bool.orb_true_iff in H. destruct H as [H|H].
    + right. rewrite Bool.orb_true_iff. left. exact H.
    + simpl in H. discriminate.
Qed.

(** * The lengths of the D_energy lists do not decrease (the reading: information never lost) *)

Lemma D_energy_grows : forall K,
  (length (D_energy K) <= length (D_energy (S K)))%nat.
Proof.
  intro K. destruct K as [|[|[|K']]]; simpl; lia.
Qed.

Lemma info_never_lost : forall K,
  (length (D_energy 0) <= length (D_energy K))%nat.
Proof.
  intro K. destruct K as [|[|[|K']]]; simpl; lia.
Qed.

(** * Conservation as analogy: charge *)

Definition D_charge (K : nat) : CDistSet :=
  match K with
  | O => [1%nat]
  | S _ => [1%nat; 2%nat]
  end.

Lemma charge_pres : L5_pres D_charge.
Proof.
  intros K d H. unfold chas, D_charge in *.
  destruct K as [|K']; simpl in *;
  destruct (d =? 1)%nat eqn:E1; simpl in *; try exact H; try discriminate.
Qed.

Lemma charge_conserved : conserved D_charge 1 0.
Proof.
  apply L5_conservation.
  - exact charge_pres.
  - vm_compute. reflexivity.
Qed.

(** * Conservation as analogy: momentum *)

Definition D_momentum (K : nat) : CDistSet :=
  match K with
  | O => [5%nat; 3%nat]
  | S _ => [5%nat; 3%nat; 7%nat]
  end.

Lemma momentum_pres : L5_pres D_momentum.
Proof.
  intros K d H. unfold chas, D_momentum in *.
  destruct K as [|K']; simpl in *;
  destruct (d =? 5)%nat eqn:E1; simpl in *; try exact H; try discriminate;
  destruct (d =? 3)%nat eqn:E2; simpl in *; try exact H; try discriminate.
Qed.

Lemma momentum_conserved_5 : conserved D_momentum 5 0.
Proof. apply L5_conservation. exact momentum_pres. vm_compute. reflexivity. Qed.

Lemma momentum_conserved_3 : conserved D_momentum 3 0.
Proof. apply L5_conservation. exact momentum_pres. vm_compute. reflexivity. Qed.

(** * A conserved number stays conserved from any later stage (the premise L5_pres is not read) *)

Lemma conservation_monotone :
  forall (D : nat -> CDistSet) (q : nat) (K0 K1 : nat),
  L5_pres D -> conserved D q K0 -> (K0 <= K1)%nat ->
  conserved D q K1.
Proof.
  intros D q K0 K1 HL5 [H0 Hforall] HK.
  split.
  - apply Hforall. exact HK.
  - intros K HK'. apply Hforall. lia.
Qed.

(** * c_subset is reflexive and transitive *)

Lemma c_subset_refl : forall D, c_subset D D.
Proof. unfold c_subset. intros. exact H. Qed.

Lemma c_subset_trans : forall D1 D2 D3,
  c_subset D1 D2 -> c_subset D2 D3 -> c_subset D1 D3.
Proof. unfold c_subset. intros. auto. Qed.

(** * Adding preserves membership *)

Lemma chas_cons : forall s d d',
  chas s d = true -> chas (d' :: s) d = true.
Proof.
  unfold chas. intros s d d' H. simpl. destruct (Nat.eqb d d'); simpl; auto.
Qed.

Lemma chas_head : forall s d, chas (d :: s) d = true.
Proof.
  unfold chas. intros. simpl. rewrite Nat.eqb_refl. simpl. reflexivity.
Qed.

(** * Empty set has nothing *)

Lemma chas_nil : forall d, chas [] d = false.
Proof. intros. vm_compute. reflexivity. Qed.

(** * L5_pres implies multi-step subset (the content of L5_conservation, for all members at once) *)

Lemma L5_pres_multi : forall (D : nat -> CDistSet) (K1 K2 : nat),
  L5_pres D -> (K1 <= K2)%nat -> c_subset (D K1) (D K2).
Proof.
  intros D K1 K2 HL5 HK. induction K2 as [|K2' IH].
  - assert (K1 = 0)%nat by lia. subst. apply c_subset_refl.
  - destruct (Nat.le_gt_cases K1 K2') as [Hle | Hgt].
    + apply (c_subset_trans _ (D K2')). apply IH. exact Hle. apply HL5.
    + assert (K1 = S K2') by lia. subst. apply c_subset_refl.
Qed.

(** * D_energy at stage 3 has the number 10 of stage 0 *)

Lemma energy_has_10_at_3 : chas (D_energy 3) 10 = true.
Proof. vm_compute. reflexivity. Qed.

(** * The second part of the definition conserved, as a lemma *)

Lemma conserved_weaken :
  forall (D : nat -> CDistSet) (q : nat) (K0 K1 : nat),
  conserved D q K0 -> (K0 <= K1)%nat -> chas (D K1) q = true.
Proof.
  intros D q K0 K1 [_ Hf] HK. apply Hf. exact HK.
Qed.

(** * Concrete: the third inclusion step of D_energy (the whole chain: energy_pres below) *)

Lemma energy_pres_2_3 : c_subset (D_energy 2) (D_energy 3).
Proof.
  intros d H. unfold chas, D_energy in *.
  simpl in *.
  destruct (d =? 10)%nat eqn:E1; simpl in *; try exact H; try discriminate.
  destruct (d =? 20)%nat eqn:E2; simpl in *; try exact H; try discriminate.
  destruct (d =? 30)%nat eqn:E3; simpl in *; try exact H; try discriminate.
Qed.

(** * December 2026: the whole chain, the converse, and what the premise does *)

(** From stage 3 on the D_energy list is one and the same. *)
Lemma energy_pres_from_3 : forall K,
  c_subset (D_energy (S (S (S K)))) (D_energy (S (S (S (S K))))).
Proof. intros K d H. exact H. Qed.

(** The whole chain D_energy is monotone: the premise of the theorem holds for it. *)
Theorem energy_pres : L5_pres D_energy.
Proof.
  intro K. destruct K as [| [| [| K]]].
  - exact energy_pres_0_1.
  - exact energy_pres_1_2.
  - exact energy_pres_2_3.
  - exact (energy_pres_from_3 K).
Qed.

(** So the theorem applies to D_energy, as it does to D_charge and D_momentum. *)
Theorem energy_conserved_10 : conserved D_energy 10 0.
Proof. apply L5_conservation; [ exact energy_pres | vm_compute; reflexivity ]. Qed.

(** The converse: that every present number is conserved is the premise L5_pres itself. *)
Theorem conservation_of_all_that_is_present_is_the_premise : forall D : nat -> CDistSet,
  L5_pres D <-> (forall (q K0 : nat), chas (D K0) q = true -> conserved D q K0).
Proof.
  intro D. split.
  - intros H q K0 Hq. exact (L5_conservation D q K0 H Hq).
  - intros H K d Hd. destruct (H d K Hd) as [_ Hall]. apply Hall. lia.
Qed.

(** Growing lengths (as in D_energy_grows and info_never_lost) do not keep the members: here is
    a chain whose lengths grow and which is not L5-preserving. *)
Theorem growing_length_does_not_keep_the_members :
  exists D : nat -> CDistSet,
    (forall K, length (D K) <= length (D (S K))) /\ ~ L5_pres D.
Proof.
  exists (fun K => match K with O => [1] | S _ => [2; 3] end).
  split.
  - intro K. destruct K as [| K]; simpl; lia.
  - intro H. specialize (H 0 1 eq_refl). discriminate H.
Qed.

(** The statement of conservation_monotone without the premise it does not read. *)
Lemma a_conserved_number_stays_conserved_from_a_later_stage :
  forall (D : nat -> CDistSet) (q : nat) (K0 K1 : nat),
    conserved D q K0 -> K0 <= K1 -> conserved D q K1.
Proof.
  intros D q K0 K1 [_ Hall] HK. split.
  - apply Hall. exact HK.
  - intros K HK'. apply Hall. lia.
Qed.

(** * Closing note: WHAT THE FORMULAS OF THIS FILE HOLD *)

(** (Audit of foundation, second reading, step 48, December 2026.)
    1. CDistSet is a list of numbers; chas is membership; L5_pres says: each list of the chain is
       contained in the next one.  L5_conservation: under this premise a number present at stage K0
       is present at every later stage.  L5_pres_multi is the same content for all members at once.
       The same fact on their own copies of the definitions: L5_Preservation.distinction_permanent,
       L5_Arrow.cannot_unmake_distinction, perm' of L5_CoreSynthesis.v (removed on 2027-01-01), history_in_current of
       L5_Indivisible.v.
    2. The converse holds (conservation_of_all_that_is_present_is_the_premise): conservation of
       every present number is the premise L5_pres in another form.  A chain that drops a member
       does not satisfy the premise: growing_length_does_not_keep_the_members here, and, on its
       copy of the definitions, L5_CoreSynthesis.a_history_that_drops_a_member_is_not_L5_preserving.
    3. D_energy, D_charge, D_momentum are chains of lists of numbers; the names are labels.  For
       all three the premise is proved (energy_pres, charge_pres, momentum_pres) and the theorem
       is applied (energy_conserved_10, charge_conserved, momentum_conserved_5 and _3).
    4. D_energy_grows and info_never_lost compare lengths of the lists.  Growing lengths do not
       keep the members (growing_length_does_not_keep_the_members).
    5. conservation_monotone does not read its premise L5_pres
       (a_conserved_number_stays_conserved_from_a_later_stage is the statement without it);
       conserved_weaken is the second part of the definition conserved.
    6. The reading: L5 preservation implies conservation laws; energy, charge and momentum are
       conserved; unitarity.  The formulas hold: a monotone chain of lists keeps its members.  A
       quantity that stays the same under a dynamics, and unitarity, are in no formula of this
       file; the law L5 enters as the premise L5_pres.
    PRICE: all 30 statements are closed under the global context. *)
