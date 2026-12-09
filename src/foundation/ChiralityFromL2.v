(** * ChiralityFromL2.v — the SM charge table has an unpaired charge; L2 is in no proof
    Elements: has_unpaired_charge, sm_is_chiral_strong, vectorlike_not_chiral
    Roles:    has_unpaired_charge: a test on a list of charges; the tie to L2 is the reading
    Rules:    a vector-like pair has no unpaired charge; the SM table has one
    Status:   Foundation File 19 of 22
    STATUS: 21 Qed, 0 Admitted, 0 new axioms; what the formulas hold: the closing note at the end
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith.
From Stdlib Require Import Qabs.
From Stdlib Require Import Lia.
From Stdlib Require Import Lqa.
From Stdlib Require Import List.
Import ListNotations.

From ToS Require Import foundation.Distinction.
From ToS Require Import foundation.LawsFromDistinction.
From ToS Require Import process.ProcessAnomaly.
From ToS Require Import process.ProcessAnomalyCancel.

Open Scope Q_scope.

(* ================================================================== *)
(*  CHIRALITY: A TEST ON A LIST OF CHARGES                             *)
(* ================================================================== *)

(** ★ The reading of this file: L2 (A and ¬A don't overlap) is read as left ≠ right

    A vector-like theory treats particle and antiparticle symmetrically
    (every charge has a partner); the reading takes this as A and ¬A interchangeable.

    In the formulas: a test on a list of (charge, multiplicity); left, right and L2 are not there. *)

(** Chirality here: some species has no partner with the opposite charge and the same multiplicity *)
Definition has_unpaired_charge (mc : MatterContent) : Prop :=
  exists f, In f mc /\ forall g, In g mc ->
    fs_charge g == - fs_charge f -> fs_multiplicity g <> fs_multiplicity f.

(* ================================================================== *)
(*  SM IS CHIRAL                                                       *)
(* ================================================================== *)

(** ★ SM is chiral: charges DON'T pair up *)
(** SM: {1/6(×6), −2/3(×3), 1/3(×3), −1/2(×2), 1(×1)}
    1/6 with mult 6: no corresponding −1/6 with mult 6 *)
Theorem sm_is_chiral_strong :
  has_unpaired_charge sm_generation_chiral.
Proof.
  unfold has_unpaired_charge.
  exists (mkFermSpec (1#6) 6). split.
  - unfold sm_generation_chiral. simpl. left. reflexivity.
  - intros g Hin Hcharge Hmult.
    unfold sm_generation_chiral in Hin. simpl in Hin.
    destruct Hin as [H|[H|[H|[H|[H|H]]]]].
    + subst. unfold Qeq in Hcharge. simpl in Hcharge. lia.
    + subst. simpl in Hmult. lia.
    + subst. simpl in Hmult. lia.
    + subst. simpl in Hmult. lia.
    + subst. simpl in Hmult. lia.
    + contradiction.
Qed.

(* ================================================================== *)
(*  VECTOR-LIKE IS NOT CHIRAL                                          *)
(* ================================================================== *)

(** ★ Vector-like is NOT chiral: every charge pairs up *)
Theorem vectorlike_not_chiral : forall q n,
  ~ has_unpaired_charge (vectorlike_pair q n).
Proof.
  intros q n H.
  destruct H as [f [Hin Hunpaired]].
  unfold vectorlike_pair in Hin. simpl in Hin.
  destruct Hin as [H|[H|H]].
  - subst. apply (Hunpaired (mkFermSpec (-q) n)).
    + simpl. right. left. reflexivity.
    + simpl. ring.
    + reflexivity.
  - subst. apply (Hunpaired (mkFermSpec q n)).
    + simpl. left. reflexivity.
    + simpl. ring.
    + reflexivity.
  - contradiction.
Qed.

(* ================================================================== *)
(*  L2 AND CHIRALITY: THE PREMISE IS NOT USED                          *)
(* ================================================================== *)

(** ★ WHY chirality: the reading of this file (it is in no formula):
    L2: ¬(A ∧ ¬A) → distinction is GENUINE
    Vector-like: particle = antiparticle in structure → A ≈ ¬A
    The reading takes this as a blurred distinction; L2 itself holds for every list
    Chirality: particle ≠ antiparticle → A genuinely ≠ ¬A ✓ *)

(** The statement below is sm_is_chiral_strong under a premise that the proof drops (intros _).
    The premise ~(A /\ ~A) holds outright (the_premise_of_L2_implies_chirality_holds, the end).
    For a vector-like pair the same implication fails
    (L2_does_not_give_chirality_of_a_vectorlike_pair, the end): the law does not choose the list. *)
Theorem L2_implies_chirality :
  (forall A : Prop, ~ (A /\ ~ A)) ->
  has_unpaired_charge sm_generation_chiral.
Proof. intros _. exact sm_is_chiral_strong. Qed.

(** chirality_is_L2 is has_unpaired_charge written out; L2 is not in it, the name is a label.
    The statement below is of the form A -> A
    (chirality_is_L2_unfolds, the end). *)
Definition chirality_is_L2 : Prop :=
  forall mc : MatterContent,
    has_unpaired_charge mc ->
    exists f, In f mc /\ forall g, In g mc ->
      fs_charge g == - fs_charge f -> fs_multiplicity g <> fs_multiplicity f.

Theorem chirality_respects_L2 : chirality_is_L2.
Proof. intros mc H. exact H. Qed.

(** The same statement as vectorlike_not_chiral, under a second name *)
Theorem vectorlike_rejected : forall q n,
  ~ has_unpaired_charge (vectorlike_pair q n).
Proof. exact vectorlike_not_chiral. Qed.

(** The same statement as sm_is_chiral_strong, under a second name *)
Theorem sm_passes_chirality : has_unpaired_charge sm_generation_chiral.
Proof. exact sm_is_chiral_strong. Qed.

(* ================================================================== *)
(*  CHIRALITY PROPERTIES                                               *)
(* ================================================================== *)

(** Empty content is trivially NOT chiral *)
Theorem empty_not_chiral : ~ has_unpaired_charge [].
Proof.
  intro H. destruct H as [f [Hin _]].
  simpl in Hin. contradiction.
Qed.

(** Nonzero-charge single species IS chiral (no anti-partner) *)
Theorem nonzero_single_chiral : forall q n,
  ~ (q == 0) ->
  has_unpaired_charge [mkFermSpec q n].
Proof.
  intros q n Hq0.
  exists (mkFermSpec q n). split.
  - simpl. left. reflexivity.
  - intros g Hin Hcharge Hmult.
    simpl in Hin. destruct Hin as [H|H].
    + subst. simpl in Hcharge.
      apply Hq0. lra.
    + contradiction.
Qed.

(** Two species with different multiplicities and non-self-negating charges are chiral *)
Theorem different_mult_chiral : forall q n1 n2,
  ~ (q == 0) -> (n1 <> n2)%nat ->
  has_unpaired_charge [mkFermSpec q n1; mkFermSpec (-q) n2].
Proof.
  intros q n1 n2 Hq0 Hneq.
  exists (mkFermSpec q n1). split.
  - simpl. left. reflexivity.
  - intros g Hin Hcharge Hmult.
    simpl in Hin. destruct Hin as [H|[H|H]].
    + subst. simpl in Hcharge. simpl in Hmult.
      apply Hq0. lra.
    + subst. simpl in Hmult. apply Hneq. lia.
    + contradiction.
Qed.

(* ================================================================== *)
(*  SM CHIRALITY DETAILED                                              *)
(* ================================================================== *)

(** The 1/6 charge has no anti-partner at multiplicity 6 *)
Lemma charge_1_6_unpaired :
  forall g, In g sm_generation_chiral ->
    fs_charge g == - (1#6) -> fs_multiplicity g <> 6%nat.
Proof.
  intros g Hin Hcharge Hmult.
  unfold sm_generation_chiral in Hin. simpl in Hin.
  destruct Hin as [H|[H|[H|[H|[H|H]]]]]; subst; simpl in *.
  - unfold Qeq in Hcharge. simpl in Hcharge. lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - contradiction.
Qed.

(** The 1 charge has no anti-partner at multiplicity 1 *)
Lemma charge_1_unpaired :
  forall g, In g sm_generation_chiral ->
    fs_charge g == - 1 -> fs_multiplicity g <> 1%nat.
Proof.
  intros g Hin Hcharge Hmult.
  unfold sm_generation_chiral in Hin. simpl in Hin.
  destruct Hin as [H|[H|[H|[H|[H|H]]]]]; subst; simpl in *.
  - lia.
  - lia.
  - lia.
  - lia.
  - unfold Qeq in Hcharge. simpl in Hcharge. lia.
  - contradiction.
Qed.

(** The -2/3 charge has no anti-partner at multiplicity 3 *)
Lemma charge_neg23_unpaired :
  forall g, In g sm_generation_chiral ->
    fs_charge g == - (-(2#3)) -> fs_multiplicity g <> 3%nat.
Proof.
  intros g Hin Hcharge Hmult.
  unfold sm_generation_chiral in Hin. simpl in Hin.
  destruct Hin as [H|[H|[H|[H|[H|H]]]]]; subst; simpl in *.
  - lia.
  - unfold Qeq in Hcharge. simpl in Hcharge. lia.
  - unfold Qeq in Hcharge. simpl in Hcharge. lia.
  - lia.
  - lia.
  - contradiction.
Qed.

(** For each SM species SOME species is not its anti-partner (itself); the strong form: the end *)
Lemma sm_all_unpaired :
  forall f, In f sm_generation_chiral ->
    exists g, In g sm_generation_chiral /\
      ~ (fs_charge g == - fs_charge f /\ fs_multiplicity g = fs_multiplicity f).
Proof.
  intros f Hin.
  unfold sm_generation_chiral in Hin. simpl in Hin.
  destruct Hin as [H|[H|[H|[H|[H|H]]]]]; subst; simpl.
  - exists (mkFermSpec (1#6) 6). split.
    + unfold sm_generation_chiral. simpl. left. reflexivity.
    + intros [Hc Hm]. unfold Qeq in Hc. simpl in Hc. lia.
  - exists (mkFermSpec (-(2#3)) 3). split.
    + unfold sm_generation_chiral. simpl. right. left. reflexivity.
    + intros [Hc Hm]. unfold Qeq in Hc. simpl in Hc. lia.
  - exists (mkFermSpec (1#3) 3). split.
    + unfold sm_generation_chiral. simpl. right. right. left. reflexivity.
    + intros [Hc Hm]. unfold Qeq in Hc. simpl in Hc. lia.
  - exists (mkFermSpec (-(1#2)) 2). split.
    + unfold sm_generation_chiral. simpl. right. right. right. left. reflexivity.
    + intros [Hc Hm]. unfold Qeq in Hc. simpl in Hc. lia.
  - exists (mkFermSpec 1 1). split.
    + unfold sm_generation_chiral. simpl.
      right. right. right. right. left. reflexivity.
    + intros [Hc Hm]. unfold Qeq in Hc. simpl in Hc. lia.
  - contradiction.
Qed.

(* ================================================================== *)
(*  CHIRAL VS VECTOR-LIKE: EXAMPLES                                    *)
(* ================================================================== *)

(** Vector-like pair for charge 1/3 *)
Lemma vectorlike_1_3_not_chiral :
  ~ has_unpaired_charge (vectorlike_pair (1#3) 3).
Proof. apply vectorlike_not_chiral. Qed.

(** Vector-like pair for charge 1 *)
Lemma vectorlike_1_not_chiral :
  ~ has_unpaired_charge (vectorlike_pair 1 1).
Proof. apply vectorlike_not_chiral. Qed.

(** Vector-like for zero charge: also not chiral *)
Lemma vectorlike_0_not_chiral :
  ~ has_unpaired_charge (vectorlike_pair 0 5).
Proof. apply vectorlike_not_chiral. Qed.

(* ================================================================== *)
(*  SUMMARY                                                            *)
(* ================================================================== *)

Theorem chirality_summary :
  has_unpaired_charge sm_generation_chiral /\
  (forall q n, ~ has_unpaired_charge (vectorlike_pair q n)) /\
  ~ has_unpaired_charge [] /\
  chirality_is_L2.
Proof.
  split; [|split; [|split]].
  - exact sm_is_chiral_strong.
  - exact vectorlike_not_chiral.
  - exact empty_not_chiral.
  - exact chirality_respects_L2.
Qed.

Definition chirality_theorem_count := 21%nat.

(* ================================================================== *)
(*  WHAT THE FORMULAS HOLD ABOUT L2 AND CHIRALITY                     *)
(* ================================================================== *)

(** (December 2026.)  The premise of L2_implies_chirality holds outright:
    a link to L2_canonical (LawsFromDistinction.v). *)
Theorem the_premise_of_L2_implies_chirality_holds :
  forall A : Prop, ~ (A /\ ~ A).
Proof. exact L2_canonical. Qed.

(** For a vector-like pair the same implication fails: the law holds, and
    the pair has no unpaired charge.  The law does not choose the list. *)
Theorem L2_does_not_give_chirality_of_a_vectorlike_pair : forall q n,
  ~ ((forall A : Prop, ~ (A /\ ~ A)) ->
     has_unpaired_charge (vectorlike_pair q n)).
Proof.
  intros q n H. apply (vectorlike_not_chiral q n). apply H.
  exact the_premise_of_L2_implies_chirality_holds.
Qed.

(** chirality_is_L2 is the statement A -> A for A := has_unpaired_charge mc. *)
Theorem chirality_is_L2_unfolds :
  chirality_is_L2 <->
  (forall mc : MatterContent, has_unpaired_charge mc -> has_unpaired_charge mc).
Proof. unfold chirality_is_L2, has_unpaired_charge. split; intro H; exact H. Qed.

(** The strong form of the words above sm_all_unpaired: no SM species has a
    partner of the opposite charge, at any multiplicity. *)
Theorem sm_no_species_has_an_antipartner : forall f g,
  In f sm_generation_chiral -> In g sm_generation_chiral ->
  ~ (fs_charge g == - fs_charge f).
Proof.
  intros f g Hf Hg Hc.
  unfold sm_generation_chiral in Hf, Hg. simpl in Hf, Hg.
  destruct Hf as [Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]; [ subst f .. | contradiction ];
  (destruct Hg as [Hg|[Hg|[Hg|[Hg|[Hg|Hg]]]]]; [ subst g .. | contradiction ]);
  unfold Qeq in Hc; simpl in Hc; lia.
Qed.

(* ================================================================== *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                 *)
(* ================================================================== *)

(** (Audit of foundation, second reading, step 39, December 2026.)
    1. has_unpaired_charge is a test on a list of pairs (charge,
       multiplicity): some species has no partner with the opposite charge
       and the same multiplicity.  Left and right are not in the type; a
       single species with a nonzero charge passes the test
       (nonzero_single_chiral).
    2. The SM table passes the test (sm_is_chiral_strong); a vector-like
       pair does not (vectorlike_not_chiral).  Both are computations on
       written-in lists (ProcessAnomalyCancel.v).
    3. L2 is in no proof.  L2_implies_chirality drops its premise
       (intros _), and the premise holds outright
       (the_premise_of_L2_implies_chirality_holds, a link to L2_canonical).
       For a vector-like pair the same implication fails
       (L2_does_not_give_chirality_of_a_vectorlike_pair).
       So the law holds for both kinds of lists; which list is given is
       data: the SM table.
    4. chirality_is_L2 is has_unpaired_charge written out;
       chirality_respects_L2 is of the form A -> A
       (chirality_is_L2_unfolds).
       vectorlike_rejected and sm_passes_chirality repeat
       vectorlike_not_chiral and sm_is_chiral_strong under second names.
    5. sm_all_unpaired: for each species SOME species is not its partner
       (the witness in the proof is the species itself).
       The strong form: no SM species has a partner of the opposite charge
       at any multiplicity (sm_no_species_has_an_antipartner).
    6. That a vector-like theory treats A and not-A as interchangeable, and
       that chirality is L2 made physical, is the reading of the comments;
       it is in no formula.  The names with L2 are labels.
    PRICE: all 21 statements are closed under the global context. *)
