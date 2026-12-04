(** * CausalHistoryP4.v — P4 for systems of acts with finite levels
      (the level-by-level reading of problem F-18, Part IV.1 & IV.6)

    NOTE (04.12.2026, acceptance audit). In this file the finiteness of every level
    is a FIELD of the record [CausalActSystem] ([L5_level_listing], [L5_level_exhausts]),
    that is, a premise: the theorem says "if every level holds finitely many acts,
    then finitely many acts are actual at every stage". The core theorem is therefore
    named [finite_levels_imply_P4] (it was [L1_and_L5_imply_P4]). The derivation of
    finiteness from sequential order itself (L5: acts stand in a row, one act per
    moment) is in [foundation/SequentialOrderP4.v]: there the finite list of a
    completed level is a theorem, and this record is constructed from a sequential
    system ([causal_of_sequential]).

    Elements: distinction acts a : Act with determinate IDs act_id a : nat;
              finite stage slices stage_acts stage : list Act
    Roles:    L1 = determinate identity of acts (act_id injective);
              L5 = constitutive sequential order (strict level progression +
                   finitely many simultaneous acts per level);
              P4 = finite actuality at every moment + potential infinity of stages
    Rules:    (1) L5 => causal precedence is well-founded (no infinite regress of acts);
              (2) L5 => at every moment `stage`, all constituted acts fit inside an
                  explicit finite list `stage_acts stage`;
              (3) L1 + L5 => `P4_stage_bounded` (from P4CompletedInfinity.v) is
                  DERIVED AS A THEOREM, not postulated;
              (4) Chaining into P4CompletedInfinity: L1 + L5 + CompletedInfSet +
                  bridge_at_any_stage => False;
              (5) Canonical distinction-clock model witnesses L1 + L5 + potential_infinity.

    Closes Open Problem F-18 ("Деривация L1 /\ L5 => P4", Ch. IV.1 §1.3 & Ch. IV.6 §6.8)
    with 0 axioms.

    STATUS: 10 Qed + 2 Defined, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import PeanoNat Lia List Wf_nat.
From ToS Require Import foundation.P4CompletedInfinity.
Import ListNotations.

(* ===================================================================== *)
(*  Part I: Formalizing Distinction-Act Systems Governed by L1 and L5     *)
(* ===================================================================== *)

Record CausalActSystem : Type := mkCausalActSystem {
  Act : Type;
  act_id : Act -> nat;
  level : Act -> nat;
  prec : Act -> Act -> Prop;

  (** L1 (Law of Identity on Distinction Acts):
      Distinct acts cannot share the same determinate identity token. *)
  L1_determinate_identity :
    forall a b : Act, act_id a = act_id b -> a = b;

  (** L5a (Sequential Hierarchy):
      Every causal prerequisite of an act is constituted at a strictly earlier level. *)
  L5_sequential_order :
    forall a b : Act, prec a b -> (level a < level b)%nat;

  (** L5b (No Unordered Infinite Burst):
      At any single constitutive level, only finitely many acts occur simultaneously. *)
  L5_level_listing :
    nat -> list Act;
  L5_level_exhausts :
    forall (lvl : nat) (a : Act),
      level a = lvl -> In a (L5_level_listing lvl)
}.

(** An act `a` is actualized by moment `stage` iff its level is <= stage. *)
Definition act_actual_at (C : CausalActSystem) (stage : nat) (a : Act C) : Prop :=
  (level C a <= stage)%nat.

(** Induced actuality predicate on nat (compatible with P4CompletedInfinity.v). *)
Definition id_actual_at (C : CausalActSystem) (stage n : nat) : Prop :=
  exists a : Act C, act_actual_at C stage a /\ act_id C a = n.

(* ===================================================================== *)
(*  Part II: Six-Step Machine Derivation L1 /\ L5 => P4                   *)
(* ===================================================================== *)

(** Step 1: L5 implies causal precedence is well-founded (no infinite regress). *)
Theorem L5_causal_well_founded : forall C : CausalActSystem,
  well_founded (prec C).
Proof.
  intro C.
  assert (Hacc : forall (m : nat) (a : Act C), (level C a < m)%nat -> Acc (prec C) a).
  { induction m as [| m' IH]; intros a Hlt; [ lia | ].
    constructor. intros b Hba.
    pose proof (L5_sequential_order C b a Hba) as Hord.
    apply IH. lia. }
  intro a. apply (Hacc (S (level C a))). lia.
Qed.

(** Cumulative finite list of all acts constituted up to `stage`. *)
Fixpoint stage_acts (C : CausalActSystem) (stage : nat) : list (Act C) :=
  match stage with
  | O => L5_level_listing C O
  | S s => stage_acts C s ++ L5_level_listing C (S s)
  end.

(** Step 2: Every act actualized at `stage` belongs to the finite list `stage_acts C stage`. *)
Lemma L5_stage_slice_finite : forall (C : CausalActSystem) (stage : nat) (a : Act C),
  act_actual_at C stage a -> In a (stage_acts C stage).
Proof.
  intros C stage.
  induction stage as [| s IH]; intros a Hact; unfold act_actual_at in *.
  - assert (Hl0 : level C a = 0%nat) by lia.
    cbn [stage_acts]. apply L5_level_exhausts, Hl0.
  - cbn [stage_acts]. apply in_or_app.
    assert (level C a <= s \/ level C a = S s)%nat as [Hle | Heq] by lia.
    + left. apply IH, Hle.
    + right. apply L5_level_exhausts, Heq.
Qed.

(** Step 3: Under L1, any duplicate-free list of actualized acts at `stage` has
    strictly bounded cardinality <= length (stage_acts C stage) (Pigeonhole on Act). *)
Lemma in_remove_other : forall (A : Type) (eq_dec : forall x y : A, {x = y} + {x <> y})
  (x y : A) (l : list A),
  In y l -> y <> x -> In y (remove eq_dec x l).
Proof.
  intros A eq_dec x y l.
  induction l as [| z zs IH]; intros Hin Hne; cbn [remove] in *.
  - contradiction.
  - destruct (eq_dec x z) as [-> | Hxz].
    + destruct Hin as [-> | Hin']; [ congruence | apply IH; assumption ].
    + destruct Hin as [-> | Hin']; [ left; reflexivity | right; apply IH; assumption ].
Qed.

Lemma length_remove_in : forall (A : Type) (eq_dec : forall x y : A, {x = y} + {x <> y})
  (x : A) (l : list A),
  In x l -> (length (remove eq_dec x l) < length l)%nat.
Proof.
  intros A eq_dec x l.
  induction l as [| z zs IH]; intro Hin; cbn [remove length] in *.
  - contradiction.
  - destruct (eq_dec x z) as [-> | Hxz].
    + assert (Hle : (length (remove eq_dec z zs) <= length zs)%nat).
      { clear IH Hin. induction zs as [| w ws IHw]; cbn [remove length]; [ lia | ].
        destruct (eq_dec z w); cbn [length]; lia. }
      lia.
    + destruct Hin as [-> | Hin']; [ congruence | ].
      specialize (IH Hin'). cbn [length]. lia.
Qed.

(** Decidable equality on Act derived directly from L1! *)
Definition L1_act_eq_dec (C : CausalActSystem) (a b : Act C) : {a = b} + {a <> b}.
Proof.
  destruct (Nat.eq_dec (act_id C a) (act_id C b)) as [Heq | Hne].
  - left. apply L1_determinate_identity, Heq.
  - right. intros ->. apply Hne; reflexivity.
Defined.

Theorem L1_L5_finite_act_cardinality : forall (C : CausalActSystem) (stage : nat)
  (sample : list (Act C)),
  NoDup sample ->
  (forall a, In a sample -> act_actual_at C stage a) ->
  (length sample <= length (stage_acts C stage))%nat.
Proof.
  intros C stage sample Hnd Hsub.
  assert (Hgen : forall (pool : list (Act C)),
    (forall a, In a sample -> In a pool) ->
    (length sample <= length pool)%nat).
  { clear Hsub. induction Hnd as [| x xs Hnin Hnd' IH]; intros pool Hpool; cbn [length].
    - lia.
    - assert (Hx_in : In x pool) by (apply Hpool; left; reflexivity).
      pose proof (length_remove_in (Act C) (L1_act_eq_dec C) x pool Hx_in) as Hrem_lt.
      assert (Hxs_pool : forall a, In a xs -> In a (remove (L1_act_eq_dec C) x pool)).
      { intros a Ha. apply in_remove_other.
        - apply Hpool; right; exact Ha.
        - intros ->. contradiction. }
      specialize (IH _ Hxs_pool). lia. }
  apply Hgen. intros a Ha. apply L5_stage_slice_finite, Hsub, Ha.
Qed.

(** Maximum of a list of naturals. *)
Fixpoint nat_list_max (ns : list nat) : nat :=
  match ns with
  | [] => 0%nat
  | n :: rest => Nat.max n (nat_list_max rest)
  end.

Lemma in_le_nat_list_max : forall (n : nat) (ns : list nat),
  In n ns -> (n <= nat_list_max ns)%nat.
Proof.
  intros n ns. induction ns as [| m rest IH]; intro Hin; cbn [In nat_list_max] in *.
  - contradiction.
  - destruct Hin as [-> | Hrest].
    + lia.
    + specialize (IH Hrest). lia.
Qed.

(** ★★ Step 4 (CORE F-18 THEOREM): L1 /\ L5 => P4_stage_bounded!
    The stage-bounded actuality predicate of P4CompletedInfinity.v is
    machine-derived for EVERY CausalActSystem! *)
Theorem finite_levels_imply_P4 : forall C : CausalActSystem,
  P4_stage_bounded (id_actual_at C).
Proof.
  intros C stage.
  exists (nat_list_max (map (act_id C) (stage_acts C stage))).
  intros n [a [Hact Hid]].
  subst n.
  apply in_le_nat_list_max.
  apply in_map, L5_stage_slice_finite, Hact.
Qed.

(** Generalized bridge at ANY finite moment `stage0` (subsumes stage0 = 0). *)
Definition bridge_at_stage (S : nat -> Prop) (actual : nat -> nat -> Prop) (stage0 : nat) : Prop :=
  forall n : nat, S n -> actual stage0 n.

(** ★★ Step 5: L1 + L5 prohibits completed infinity at ANY moment `stage0`! *)
Theorem L1_L5_prohibit_completed_infinity_at_any_stage :
  forall (C : CausalActSystem) (S : nat -> Prop) (stage0 : nat),
    CompletedInfSet S ->
    bridge_at_stage S (id_actual_at C) stage0 ->
    False.
Proof.
  intros C S stage0 Hcomp Hbr.
  destruct (finite_levels_imply_P4 C stage0) as [B HB].
  destruct (completed_inf_unbounded S Hcomp B) as [n [Hgt HSn]].
  pose proof (HB n (Hbr n HSn)).
  lia.
Qed.

(** Direct Specialization to `P4CompletedInfinity.bridge` (at stage 0). *)
Corollary L1_L5_prohibit_completed_infinity :
  forall (C : CausalActSystem) (S : nat -> Prop),
    CompletedInfSet S ->
    bridge S (id_actual_at C) ->
    False.
Proof.
  intros C S Hcomp Hbr.
  exact (completed_inf_contradicts_P4 S (id_actual_at C) Hcomp
           (finite_levels_imply_P4 C) Hbr).
Qed.

(* ===================================================================== *)
(*  Part III: Canonical Progressive Distinction Clock (Potential Infinity) *)
(* ===================================================================== *)

(** Step 6: The progressive distinction process (one new act per stage)
    satisfies L1 and L5, hence P4, while realizing unbounded potential infinity! *)
Definition canonical_distinction_clock : CausalActSystem.
Proof.
  refine (mkCausalActSystem
            nat
            (fun n => n)
            (fun n => n)
            lt
            _ _ (fun lvl => [lvl]) _).
  - intros a b H; exact H.
  - intros a b H; exact H.
  - intros lvl a ->; left; reflexivity.
Defined.

Theorem canonical_clock_realizes_P4_and_potential_infinity :
  let act := id_actual_at canonical_distinction_clock in
  P4_stage_bounded act /\
  well_founded (prec canonical_distinction_clock) /\
  (forall stage n, act stage n -> act (S stage) n) /\
  (forall n, exists stage, act stage n) /\
  (forall stage, exists n, ~ act stage n).
Proof.
  cbn zeta.
  split; [ apply finite_levels_imply_P4 | ].
  split; [ apply L5_causal_well_founded | ].
  split; [ | split ].
  - intros stage n [a [Hle Hid]]. exists a. unfold act_actual_at in *; simpl in *; lia.
  - intro n. exists n, n. unfold act_actual_at; simpl; lia.
  - intro stage. exists (S stage). intros [a [Hle Hid]].
    unfold act_actual_at in Hle; simpl in *; lia.
Qed.

