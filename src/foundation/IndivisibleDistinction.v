(** * IndivisibleDistinction.v — A distinction cannot be halved
    Elements: a Distinction (two sides, two fields); a list of Distinctions and its length
    Roles:    the two fields give exactly one side; the length is the count (reading: indivisibility)
    Rules:    the count is additive and natural (the reading: the P4 domain is discrete — atoms)
    Status:   Foundation
    STATUS: 22 Qed, 0 Admitted, 0 new axioms (uses classic via distinction_of; see the closing note)
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.
From ToS Require Import foundation.Distinction.
From ToS Require Import foundation.LawsFromDistinction.

Open Scope Q_scope.

(* ================================================================== *)
(*  PART I: THE TWO FIELDS (the reading: all four necessary)           *)
(* ================================================================== *)

Definition pseudo_distinction_no_excl (P : Prop) :=
  (P, ~P, P \/ ~P).

Definition pseudo_distinction_no_exh (P : Prop) :=
  (P, ~P, ~(P /\ ~P)).

Theorem all_four_necessary :
  forall P : Prop,
    exists D : Distinction, positive D = P.
Proof.
  intro P. exists (distinction_of P). reflexivity.
Qed.

Lemma exclusive_essential : forall D : Distinction,
  ~(positive D /\ negative D).
Proof. intro D. exact (exclusive D). Qed.

Lemma exhaustive_essential : forall D : Distinction,
  positive D \/ negative D.
Proof. intro D. exact (exhaustive D). Qed.

Lemma positive_determines_negative :
  forall P : Prop,
  negative (distinction_of P) = ~P.
Proof. reflexivity. Qed.

Theorem exactly_one_side : forall D : Distinction,
  (positive D /\ ~negative D) \/ (~positive D /\ negative D).
Proof.
  intro D.
  destruct (exhaustive D) as [Hp|Hn].
  - left. split; [exact Hp | intro Hn; exact (exclusive D (conj Hp Hn))].
  - right. split; [intro Hp; exact (exclusive D (conj Hp Hn)) | exact Hn].
Qed.

(* ================================================================== *)
(*  PART II: THE FIELDS TOGETHER (the reading: indivisibility)         *)
(* ================================================================== *)

Theorem pair_without_rules_contradictory :
  forall P : Prop, ~(P /\ ~P).
Proof.
  intros P [H1 H2]. exact (H2 H1).
Qed.

Theorem distinction_indivisible :
  forall D : Distinction,
  (positive D \/ negative D) /\
  (~(positive D /\ negative D)) /\
  ((positive D /\ ~negative D) \/ (~positive D /\ negative D)).
Proof.
  intro D. repeat split.
  - exact (exhaustive D).
  - exact (exclusive D).
  - destruct (exhaustive D) as [Hp|Hn].
    + left. split; [exact Hp | intro Hn; exact (exclusive D (conj Hp Hn))].
    + right. split; [intro Hp; exact (exclusive D (conj Hp Hn)) | exact Hn].
Qed.

Lemma without_exclusive_anything :
  forall P : Prop, P -> ~P -> False.
Proof. intros P HP HNP. exact (HNP HP). Qed.

Lemma without_exhaustive_gap :
  forall P : Prop, P \/ ~P.
Proof. intro P. exact (exhaustive (distinction_of P)). Qed.

(* ================================================================== *)
(*  PART III: THE COUNT IS THE LENGTH OF A LIST                        *)
(* ================================================================== *)

Definition distinction_count_nat (Ds : list Distinction) : nat :=
  length Ds.

(** June 2026 honesty rollback: was `exists n, count Ds = n` — vacuous.  The real
    counting structure: the count is ADDITIVE over concatenation. *)
Theorem count_is_natural : forall Ds1 Ds2 : list Distinction,
  distinction_count_nat (Ds1 ++ Ds2)
  = (distinction_count_nat Ds1 + distinction_count_nat Ds2)%nat.
Proof. intros Ds1 Ds2. unfold distinction_count_nat. apply length_app. Qed.

Theorem count_always_nonneg : forall Ds : list Distinction,
  (0 <= distinction_count_nat Ds)%nat.
Proof. intro. unfold distinction_count_nat. lia. Qed.

Theorem no_fractional_distinctions :
  forall n : nat, (0 < n)%nat -> (1 <= n)%nat.
Proof. lia. Qed.

Theorem distinction_increment : forall Ds (D : Distinction),
  distinction_count_nat (D :: Ds) = S (distinction_count_nat Ds).
Proof. reflexivity. Qed.

Lemma zero_distinctions : distinction_count_nat nil = 0%nat.
Proof. reflexivity. Qed.

Lemma one_distinction : forall D : Distinction,
  distinction_count_nat (D :: nil) = 1%nat.
Proof. reflexivity. Qed.

(* ================================================================== *)
(*  PART IV: FACTS ABOUT nat AND Q (the reading: quantization)         *)
(* ================================================================== *)

Theorem quantization_from_distinction :
  (forall n : nat, (0 < n)%nat -> (1 <= n)%nat) /\
  (* values are finite ratios BY TYPE (June 2026: was the vacuous exists q, R n = q) *)
  (forall (R : nat -> Q) n,
     exists (num : Z) (den : BinNums.positive), R n = num # den) /\
  (forall n : nat, (0 <= n)%nat).
Proof.
  repeat split; [lia | | lia].
  intros R n. destruct (R n) as [num den]. exists num, den. reflexivity.
Qed.

(** June 2026 honesty rollback: was `exists q, f (S n) = q` — vacuous.  The real
    domain structure: the process domain is DISCRETE — every stage is the origin
    or a successor. *)
Theorem process_domain_forced :
  forall n : nat, n = 0%nat \/ exists m : nat, n = S m.
Proof.
  intro n. destruct n as [| m]; [left; reflexivity | right; exists m; reflexivity].
Qed.

(* ================================================================== *)
(*  SUMMARY OF THE READING (what the formulas hold: closing note)      *)
(* ================================================================== *)

Theorem indivisible_distinction_summary :
  (forall P, exists D : Distinction, positive D = P) /\
  (forall D : Distinction, (positive D \/ negative D) /\ ~(positive D /\ negative D)) /\
  (forall n : nat, (0 < n)%nat -> (1 <= n)%nat) /\
  (forall D : Distinction, distinction_count_nat (D :: nil) = 1%nat).
Proof.
  split; [|split; [|split]].
  - exact all_four_necessary.
  - intro D. split; [exact (exhaustive D) | exact (exclusive D)].
  - lia.
  - reflexivity.
Qed.

(* ================================================================== *)
(*  PART V: THE UNIT OF THE COUNT                                     *)
(* ================================================================== *)

(** (December 2026.)  An additive count is zero on the empty list. *)
Lemma additive_count_of_nil : forall c : list Distinction -> Q,
  (forall a b, c (a ++ b) == c a + c b) -> c [] == 0.
Proof.
  intros c Hadd. pose proof (Hadd [] []) as H. simpl in H. lra.
Qed.

(** Forced, on a condition: an additive count with values in Q whose unit is one distinction is
    the count by naturals.  (For counts with values in nat and the two rules of counting:
    CountingStages.length_is_the_count.) *)
Theorem an_additive_count_with_unit_one_is_the_count_by_naturals :
  forall c : list Distinction -> Q,
    (forall a b, c (a ++ b) == c a + c b) ->
    (forall D, c [D] == 1) ->
    forall Ds, c Ds == inject_Z (Z.of_nat (distinction_count_nat Ds)).
Proof.
  intros c Hadd Hone Ds. unfold distinction_count_nat.
  induction Ds as [| D Ds IH].
  - simpl. exact (additive_count_of_nil c Hadd).
  - change (c (D :: Ds)) with (c ([D] ++ Ds)).
    rewrite Hadd, Hone, IH.
    change (length (D :: Ds)) with (S (length Ds)).
    rewrite Nat2Z.inj_succ. unfold Z.succ. rewrite inject_Z_plus. ring.
Qed.

(** Not forced: additivity does not choose the unit — an additive count with the unit one half. *)
Theorem additivity_does_not_choose_the_unit :
  exists c : list Distinction -> Q,
    (forall a b, c (a ++ b) == c a + c b) /\ (forall D, c [D] == 1 # 2).
Proof.
  exists (fun Ds => inject_Z (Z.of_nat (length Ds)) * (1 # 2)).
  split.
  - intros a b. rewrite length_app, Nat2Z.inj_add, inject_Z_plus. ring.
  - intro D. reflexivity.
Qed.

(** With the unit one, no list of distinctions counts to one half. *)
Theorem no_list_of_distinctions_counts_to_one_half :
  forall Ds : list Distinction,
    ~ inject_Z (Z.of_nat (distinction_count_nat Ds)) == 1 # 2.
Proof.
  intros Ds H. unfold Qeq in H. cbn [Qnum Qden inject_Z] in H. lia.
Qed.

(* ================================================================== *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                 *)
(* ================================================================== *)

(** (Audit of foundation, second reading, step 47, December 2026.)
    1. all_four_necessary says: every proposition is the positive side of some Distinction.
       This is excluded middle in another form
       (DistinctionCoDefinition.every_prop_distinguishes_iff_EM); it rests on classic through
       distinction_of.  That a part of the record is no distinction is proved in
       DistinctionCoDefinition.v: part_of_structure_is_no_distinction,
       exclusive_alone_is_no_distinction, exhaustive_alone_is_no_distinction.
    2. exclusive_essential and exhaustive_essential are the two fields of the record;
       exactly_one_side and distinction_indivisible are their consequence (the same content:
       DistinctionSideRole.exactly_one_side_holds).  pair_without_rules_contradictory and
       without_exclusive_anything hold for every proposition and read no Distinction;
       without_exhaustive_gap is classic, taken through distinction_of.  The two definitions
       pseudo_distinction_no_excl and pseudo_distinction_no_exh are used by no statement.
    3. distinction_count_nat is the length of a list.  count_is_natural, distinction_increment,
       zero_distinctions and one_distinction read no field of a Distinction: they hold for a
       list of any type.  no_fractional_distinctions and process_domain_forced are facts
       about nat.
    4. quantization_from_distinction joins two facts about nat and one about Q (a value of
       type Q is a ratio by its type).  No Distinction is in its statement.
    5. Part V: the count is natural when the unit is one distinction
       (an_additive_count_with_unit_one_is_the_count_by_naturals); additivity does not choose
       the unit (additivity_does_not_choose_the_unit); with the unit one no list counts to one
       half (no_list_of_distinctions_counts_to_one_half).  That a list of distinctions has
       exactly one binary record: BitStringCount.every_list_has_exactly_one_record.
    6. The reading: a distinction cannot be halved; the P4 domain is discrete because
       distinctions are atomic; quantization from logic.  The formulas hold: the two fields
       give exactly one side, and the count of a list is a natural number once the unit is one
       distinction.  That discreteness does not fix the spacing:
       QuantizationSynthesis.spacing_underdetermined_by_discreteness (removed on 2027-01-01).
    PRICE: all_four_necessary, without_exhaustive_gap and indivisible_distinction_summary rest
       on classic (through distinction_of); the other 19 statements are closed under the global
       context.  One of them, positive_determines_negative, names distinction_of in its
       statement: the proof is closed, the canonical distinction it speaks of is built with
       classic. *)
