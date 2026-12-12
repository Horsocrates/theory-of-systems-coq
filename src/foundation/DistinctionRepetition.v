(** * DistinctionRepetition.v — No repetition across levels
    Elements: repeats_at, no_repetition, is_minimal_nd, forced_321_given_total6
    Roles:    no repetition of the role count (a posit about numbers); is_minimal_nd: a lower bound
    Rules:    [2,3,1] is the minimal non-repeating 3-depth GIVEN total=6 (a POSIT) — NOT forced;
              [2,4,1] passes the same role-count constraints (total_6_is_the_deciding_posit; root
              NestedDistinction.constraints_do_not_force_231)
    Status:   Foundation File (Gap A.1)
    STATUS: 26 Qed, 0 Admitted, 0 new axioms; what the formulas hold: the closing note at the end
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith.
From Stdlib Require Import Lia.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import List.
Import ListNotations.

From ToS Require Import foundation.Distinction.
From ToS Require Import foundation.NestedDistinction.
From ToS Require Import foundation.LawsFromDistinction.
From ToS Require Import foundation.ERRFromDistinction.

(* ================================================================== *)
(*  REPETITION                                                         *)
(* ================================================================== *)

(** ★ FORMAL DEFINITION: repetition across levels *)
(** A nested distinction REPEATS if same role count at two depths *)
Definition repeats_at (nd : NestedDistinction) (d1 d2 : nat) : Prop :=
  d1 <> d2 /\ nd_roles_at nd d1 = nd_roles_at nd d2.

(** ★ NO REPETITION OF THE ROLE COUNT: A POSIT OF THIS FILE *)
(** L1 (Identity): A = A. Each level must be ITSELF.
    The reading of this file: two levels with the SAME role count would be one level twice.
    This is a posit about numbers: L1 is not in the formulas of this file.  By the two variants
    of a new distinction (NestedDistinction.v, the end) two levels may both have two sides. *)

Definition no_repetition (nd : NestedDistinction) : Prop :=
  forall d1 d2, (d1 < nd_depth nd)%nat -> (d2 < nd_depth nd)%nat ->
  d1 <> d2 -> nd_roles_at nd d1 <> nd_roles_at nd d2.

(** SM distinction has no repetition: [2, 3, 1] — all different *)
Lemma sm_no_repetition : no_repetition sm_distinction.
Proof.
  unfold no_repetition. intros d1 d2 Hd1 Hd2 Hneq.
  simpl in Hd1, Hd2. (* nd_depth sm = 3 *)
  (* d1, d2 ∈ {0, 1, 2} and d1 ≠ d2 *)
  destruct d1 as [|[|[|d1']]]; try lia;
  destruct d2 as [|[|[|d2']]]; try lia;
  simpl; intro H; discriminate.
Qed.

(** A constant nd always repeats (if depth >= 2) *)
Lemma constant_repeats : forall n r,
  (2 <= n)%nat ->
  repeats_at (mkND n (fun _ => r)) 0 1.
Proof.
  intros n r Hn. unfold repeats_at. split.
  - lia.
  - reflexivity.
Qed.

(** Primary (depth 1) trivially non-repeating *)
Lemma primary_no_repetition : no_repetition primary_nd.
Proof.
  unfold no_repetition. intros d1 d2 Hd1 Hd2 Hneq.
  simpl in *. lia.
Qed.

(* ================================================================== *)
(*  MINIMALITY                                                         *)
(* ================================================================== *)

(** ★ THE CONSTRAINTS NAMED is_minimal_nd (the least is not in the definition)
    Depth 1 = 2 (two sides of the primary distinction: a constraint)
    Depth 2 ≥ 3 (no repeat of 2, nontrivial: no_repetition_gives_the_bound; a lower bound)
    Depth 3 = 1 (terminal self-distinction: a posit) *)

Definition is_minimal_nd (nd : NestedDistinction) : Prop :=
  (* Depth 1 = 2 (primary distinction) *)
  nd_roles_at nd 0 = 2%nat /\
  (* No repetition *)
  no_repetition nd /\
  (* Depth 2: at least 3 -- a lower bound; [2,4,1] passes as well *)
  (3 <= nd_roles_at nd 1)%nat /\
  (* Depth 3: exactly 1 *)
  nd_roles_at nd 2 = 1%nat.

Theorem sm_is_minimal : is_minimal_nd sm_distinction.
Proof.
  unfold is_minimal_nd. split; [|split; [|split]].
  - reflexivity.
  - exact sm_no_repetition.
  - simpl. lia.
  - reflexivity.
Qed.

(* ================================================================== *)
(*  NONTRIVIALITY                                                      *)
(* ================================================================== *)

(** ★ NONTRIVIALITY: depth 2 can't be 1
    SU(1) = trivial group = {identity} = no structure
    A distinction that adds NO structure is no distinction (the reading of L4: a posit) *)

Definition nontrivial_at (nd : NestedDistinction) (d : nat) : Prop :=
  (1 < nd_roles_at nd d)%nat.

Lemma depth2_nontrivial :
  forall nd, is_minimal_nd nd -> nontrivial_at nd 1.
Proof.
  intros nd [_ [_ [H3 _]]].
  unfold nontrivial_at. lia.
Qed.

Lemma depth1_nontrivial :
  forall nd, is_minimal_nd nd -> nontrivial_at nd 0.
Proof.
  intros nd [H2 _].
  unfold nontrivial_at. lia.
Qed.

(** Depth 3 is terminal (not nontrivial) *)
Lemma depth3_terminal :
  forall nd, is_minimal_nd nd -> nd_roles_at nd 2 = 1%nat.
Proof.
  intros nd [_ [_ [_ H1]]]. exact H1.
Qed.

(* ================================================================== *)
(*  UNIQUENESS OF [2,3,1]                                              *)
(* ================================================================== *)

(** ★ Depth 2 cannot be 2 (would repeat depth 1) *)
Lemma depth2_not_2 : forall nd,
  is_minimal_nd nd -> nd_roles_at nd 1 <> 2%nat.
Proof.
  intros nd [H0 [Hnr [H3 _]]]. lia.
Qed.

(** Depth 3 cannot be 2 (would repeat depth 1) *)
Lemma depth3_not_2 : forall nd,
  is_minimal_nd nd -> nd_roles_at nd 2 <> 2%nat.
Proof.
  intros nd [_ [_ [_ H1]]]. rewrite H1. lia.
Qed.

(** Depth 3 cannot equal depth 2 *)
Lemma depth3_ne_depth2 : forall nd,
  is_minimal_nd nd -> nd_roles_at nd 2 <> nd_roles_at nd 1.
Proof.
  intros nd [_ [_ [H3 H1]]]. rewrite H1. lia.
Qed.

(** If depth 2 is exactly 3 (a PREMISE of this lemma) then roles are [2,3,1]: premises regrouped *)
Lemma minimal_depth2_is_3 : forall nd,
  nd_depth nd = 3%nat ->
  is_minimal_nd nd ->
  nd_roles_at nd 1 = 3%nat ->
  nd_roles_at nd 0 = 2%nat /\
  nd_roles_at nd 1 = 3%nat /\
  nd_roles_at nd 2 = 1%nat.
Proof.
  intros nd _ [H0 [_ [_ H2]]] H1.
  auto.
Qed.

(** Depth 2 is at least 3 under is_minimal_nd: the third conjunct of the definition *)
(** Exactly 3 needs one more premise: the least is taken (the reading of L4), or the total is 6.
    A value > 3 passes is_minimal_nd as well: [2,4,1] (alt_passes_is_minimal_nd, the end).
    Under is_minimal_nd at depth three the two premises are one condition
    (total6_iff_the_least_is_taken, the end). *)
Lemma depth2_minimum_is_3 : forall nd,
  is_minimal_nd nd ->
  (3 <= nd_roles_at nd 1)%nat.
Proof.
  intros nd [_ [_ [H _]]]. exact H.
Qed.

(** ★ [2,3,1] role-counts GIVEN depth=3 ∧ minimal — WEAK form (depth2 ≥ 3 only): NOT uniqueness,
    [2,4,1] satisfies it too (total_6_is_the_deciding_posit). *)
Theorem roles_given_minimal_weak :
  forall nd, nd_depth nd = 3%nat ->
  is_minimal_nd nd ->
  nd_roles_at nd 0 = 2%nat /\
  (3 <= nd_roles_at nd 1)%nat /\
  nd_roles_at nd 2 = 1%nat.
Proof.
  intros nd Hdepth [H0 [Hnr [H3 H1]]].
  split; [exact H0|split; [lia|exact H1]].
Qed.

(** ★ depth 2 = exactly 3 ONLY GIVEN the total-roles = 6 POSIT (total=6 is posited, not derived;
    total_6_is_the_deciding_posit shows [2,4,1] passes everything except total=6). *)
Theorem forced_321_given_total6 :
  forall nd, nd_depth nd = 3%nat ->
  is_minimal_nd nd ->
  nd_total_roles nd = 6%nat ->
  nd_roles_at nd 0 = 2%nat /\
  nd_roles_at nd 1 = 3%nat /\
  nd_roles_at nd 2 = 1%nat.
Proof.
  intros nd Hdepth [H0 [Hnr [H3 H1]]] Htotal.
  split; [exact H0|split; [|exact H1]].
  (* total = fold_left (+) [roles_at 0; roles_at 1; roles_at 2] 0 *)
  unfold nd_total_roles in Htotal.
  unfold nd_decomposition in Htotal.
  rewrite Hdepth in Htotal. simpl in Htotal.
  rewrite H0 in Htotal. rewrite H1 in Htotal.
  lia.
Qed.

(** SM has total roles = 6 *)
Lemma sm_total_is_6 : nd_total_roles sm_distinction = 6%nat.
Proof. reflexivity. Qed.

(** SM role-counts recovered GIVEN the (depth=3, minimal, total=6) posits — CONDITIONAL, not unique. *)
Corollary sm_roles_given_total6 :
  forall nd, nd_depth nd = 3%nat ->
  is_minimal_nd nd ->
  nd_total_roles nd = 6%nat ->
  nd_roles_at nd 0 = nd_roles_at sm_distinction 0 /\
  nd_roles_at nd 1 = nd_roles_at sm_distinction 1 /\
  nd_roles_at nd 2 = nd_roles_at sm_distinction 2.
Proof.
  intros nd Hd Hm Ht.
  destruct (forced_321_given_total6 nd Hd Hm Ht) as [H0 [H1 H2]].
  simpl. auto.
Qed.

(* ================================================================== *)
(*  NON-UNIQUENESS — total=6 is the deciding POSIT, not derived         *)
(* ================================================================== *)

(** ★ The role-count constraints (depth=3, roles_0=2, depth2 ≥ 3, roles_2=1) do NOT force [2,3,1]:
    the alternative [2,4,1] (alt_distinction, NestedDistinction.v) satisfies ALL of them, with
    roles_1 = 4 ≠ 3 and total = 7 ≠ 6.  So forced_321_given_total6 holds ONLY because of the EXTRA
    total=6 posit — posited, not derived.  (Root: NestedDistinction.constraints_do_not_force_231.) *)
Theorem total_6_is_the_deciding_posit :
  nd_roles_at alt_distinction 0 = 2%nat
  /\ (3 <= nd_roles_at alt_distinction 1)%nat
  /\ nd_roles_at alt_distinction 2 = 1%nat
  /\ nd_roles_at alt_distinction 1 <> 3%nat
  /\ nd_total_roles alt_distinction <> 6%nat.
Proof.
  assert (H0 : nd_roles_at alt_distinction 0 = 2%nat) by (vm_compute; reflexivity).
  assert (H1 : nd_roles_at alt_distinction 1 = 4%nat) by (vm_compute; reflexivity).
  assert (H2 : nd_roles_at alt_distinction 2 = 1%nat) by (vm_compute; reflexivity).
  assert (Ht : nd_total_roles alt_distinction = 7%nat) by (vm_compute; reflexivity).
  rewrite H0, H1, H2, Ht. repeat split; lia.
Qed.

(* ================================================================== *)
(*  ALL DIFFERENT                                                      *)
(* ================================================================== *)

(** All three role counts are distinct *)
Lemma sm_all_different :
  nd_roles_at sm_distinction 0 <> nd_roles_at sm_distinction 1 /\
  nd_roles_at sm_distinction 0 <> nd_roles_at sm_distinction 2 /\
  nd_roles_at sm_distinction 1 <> nd_roles_at sm_distinction 2.
Proof. simpl. repeat split; discriminate. Qed.

(** The order of the role counts: depth 3 < depth 1 < depth 2 (1 < 2 < 3) *)
Lemma sm_depth_order :
  (nd_roles_at sm_distinction 2 < nd_roles_at sm_distinction 0)%nat /\
  (nd_roles_at sm_distinction 0 < nd_roles_at sm_distinction 1)%nat.
Proof. simpl. lia. Qed.

(* ================================================================== *)
(*  GENERATORS FROM ROLES                                              *)
(* ================================================================== *)

(** The count 12 GIVEN depth three, is_minimal_nd and the total 6 (a posit) *)
Lemma uniqueness_gives_generators :
  forall nd, nd_depth nd = 3%nat ->
  is_minimal_nd nd ->
  nd_total_roles nd = 6%nat ->
  (gauge_generators (nd_roles_at nd 1) +
   gauge_generators (nd_roles_at nd 0) +
   u1_generators = 12)%nat.
Proof.
  intros nd Hd Hm Ht.
  destruct (forced_321_given_total6 nd Hd Hm Ht) as [H0 [H1 H2]].
  rewrite H0, H1. reflexivity.
Qed.

(* ================================================================== *)
(*  SUMMARY                                                            *)
(* ================================================================== *)

Theorem distinction_repetition_summary :
  (* SM has no repetition *)
  no_repetition sm_distinction /\
  (* SM passes the constraints named is_minimal_nd *)
  is_minimal_nd sm_distinction /\
  (* SM total = 6 *)
  nd_total_roles sm_distinction = 6%nat /\
  (* All different *)
  nd_roles_at sm_distinction 0 <> nd_roles_at sm_distinction 1 /\
  (* 12 generators *)
  (gauge_generators 3 + gauge_generators 2 + u1_generators = 12)%nat.
Proof.
  split; [|split; [|split; [|split]]].
  - exact sm_no_repetition.
  - exact sm_is_minimal.
  - reflexivity.
  - simpl. discriminate.
  - reflexivity.
Qed.

Definition distinction_repetition_count := 26%nat.

(* ================================================================== *)
(*  WHAT is_minimal_nd HOLDS, AND WHAT DECIDES THE NUMBER THREE       *)
(* ================================================================== *)

From ToS Require Import foundation.GaugePositReduction.

(** (December 2026.)  At depth three is_minimal_nd is exactly three numeric
    constraints: 2 at the first level, at least 3 at the second, 1 at the
    third.  The conjunct no_repetition follows from them. *)
Theorem is_minimal_nd_at_depth3 : forall nd, nd_depth nd = 3%nat ->
  (is_minimal_nd nd <->
   (nd_roles_at nd 0 = 2%nat /\ (3 <= nd_roles_at nd 1)%nat /\
    nd_roles_at nd 2 = 1%nat)).
Proof.
  intros nd Hd. unfold is_minimal_nd. split.
  - intros [H0 [_ [H1 H2]]]. split; [ exact H0 | split; [ exact H1 | exact H2 ] ].
  - intros [H0 [H1 H2]].
    split; [ exact H0 | split; [ | split; [ exact H1 | exact H2 ] ] ].
    unfold no_repetition. rewrite Hd. intros d1 d2 Hd1 Hd2 Hne.
    destruct d1 as [|[|[|d1]]]; destruct d2 as [|[|[|d2]]]; lia.
Qed.

(** [2,4,1] has depth three and passes is_minimal_nd, the conjunct
    no_repetition included: the name holds a lower bound, not the least. *)
Theorem alt_passes_is_minimal_nd :
  nd_depth alt_distinction = 3%nat /\ is_minimal_nd alt_distinction /\
  nd_roles_at alt_distinction 1 = 4%nat.
Proof.
  split; [ reflexivity | split; [ | reflexivity ] ].
  apply is_minimal_nd_at_depth3; [ reflexivity | ].
  split; [ reflexivity | split; [ simpl; lia | reflexivity ] ].
Qed.

(** Where the bound of the third conjunct comes from: no repetition, a
    binary first level and a nontrivial second level give at least 3.
    (The same arithmetic as depth2_no_repeat_is_two_premises of
    NestedDistinction.v, for the notions of this file.) *)
Theorem no_repetition_gives_the_bound : forall nd,
  (1 < nd_depth nd)%nat -> nd_roles_at nd 0 = 2%nat -> no_repetition nd ->
  nontrivial_at nd 1 -> (3 <= nd_roles_at nd 1)%nat.
Proof.
  intros nd Hd H0 Hnr Hnt. unfold nontrivial_at in Hnt.
  assert (Hne : nd_roles_at nd 0 <> nd_roles_at nd 1) by (apply Hnr; lia).
  lia.
Qed.

(** The posit of this file (the total is 6) and the premise of
    GaugePositReduction.v (the least is taken: L4_minimal_level1) are one
    condition under is_minimal_nd at depth three. *)
Theorem total6_iff_the_least_is_taken : forall nd,
  nd_depth nd = 3%nat -> is_minimal_nd nd ->
  (nd_total_roles nd = 6%nat <-> L4_minimal_level1 (nd_roles_at nd)).
Proof.
  intros nd Hd Hm. split.
  - intro Ht. destruct (forced_321_given_total6 nd Hd Hm Ht) as [_ [H1 _]].
    unfold L4_minimal_level1, is_minimal. rewrite H1. split.
    + split; [ unfold genuine_distinction; lia | unfold no_repeat_binary; lia ].
    + intros m [Hg Hn]. unfold genuine_distinction in Hg.
      unfold no_repeat_binary in Hn. lia.
  - intro HL. pose proof (min_level1_is_3 _ HL) as H1.
    destruct Hm as [H0 [_ [_ H2]]].
    unfold nd_total_roles, nd_decomposition. rewrite Hd. simpl.
    rewrite H0, H1, H2. reflexivity.
Qed.

(** repeats_at does not read the depth: primary_nd (one level) has no
    repetition, and repeats_at holds for it at the numbers 0 and 1. *)
Theorem repeats_at_does_not_read_the_depth :
  no_repetition primary_nd /\ repeats_at primary_nd 0 1.
Proof.
  split; [ exact primary_no_repetition | ].
  unfold repeats_at. split; [ lia | reflexivity ].
Qed.

(* ================================================================== *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                 *)
(* ================================================================== *)

(** (Audit of foundation, step 38, December 2026.)
    1. repeats_at and no_repetition are definitions about role counts.
       The laws L1 and L4 are not in the formulas of this file, and no
       proof calls a lemma of the imported LawsFromDistinction.v or
       ERRFromDistinction.v.  «No repetition of the role count» is a posit
       about numbers.  By the two variants of a new distinction
       (NestedDistinction.v, the end) a distinction inside the already
       distinguished opens a new level, and two levels may both have two
       sides.
    2. is_minimal_nd holds no minimality.  At depth three it is exactly
       three numeric constraints -- 2, at least 3, 1
       (is_minimal_nd_at_depth3); the conjunct no_repetition follows from
       them, and [2,4,1] passes (alt_passes_is_minimal_nd).
       sm_is_minimal says: sm_distinction passes these constraints.
    3. The bound «at least 3» is written into the definition as a
       separate conjunct.  It follows from no repetition, a binary first
       level and a nontrivial second level
       (no_repetition_gives_the_bound).
    4. depth2_minimum_is_3 is the third conjunct of its premise (at least
       3).  minimal_depth2_is_3 has «= 3» among its premises and regroups
       them.  depth1_nontrivial, depth2_nontrivial, depth3_terminal,
       depth2_not_2, depth3_not_2, depth3_ne_depth2 read the conjuncts of
       the premise.
    5. Exactly 3 is proved under one more premise: the total is 6
       (forced_321_given_total6); [2,4,1] has the total 7
       (total_6_is_the_deciding_posit).
       Under is_minimal_nd at depth three this premise is the same
       condition as «the least is taken» of GaugePositReduction.v
       (total6_iff_the_least_is_taken).
    6. repeats_at does not read the depth
       (repeats_at_does_not_read_the_depth); the premise 2 <= n of
       constant_repeats is not used.
    7. uniqueness_gives_generators and the last line of the summary count
       12 = 8 + 3 + 1 with the separate constant for U(1).  The groups
       are not in the file: N roles -> SU(N) is a posit.
    PRICE: all 26 statements are closed under the global context. *)
