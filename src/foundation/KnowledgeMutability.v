(** * KnowledgeMutability.v — T-core: the knowable system A = invariant (+) variant,
      and the split under the premise of constancy (fixed essence = one value / moving variant = none)

    Closes fork (3b) of the Theory-of-Knowledge development: "what governs A's change, and what does
    that imply for knowing A?"  The answer is read straight off Theory of Systems + E/R/R, with NO
    imported foreign theory (project rule: everything is derived ontologically).

    By A=A (L1) a system is itself THROUGH its critical-and-fixed core (the essence / invariant);
    in the formulas it stands as the PREMISE invariant_fixed (constancy across stages).  Change lives in the
    NON-fixed part (elements within roles, non-critical roles) and is FIRED by external interaction
    (gate 3).  This file decomposes the observed system into two component-processes —
      inv_of : the invariant (essence-bearer),
      var_of : the variant (changeable manifestation)
    — and states the split under that premise:

      * ESSENCE is knowledge-THAT: a fixed essence is a COMPLETED OBJECT (exists v, forall t) — one
        value at every stage; it transfers as a value (KnowledgeProcess.knowledge_that_transfers);
        the Species I statement of KnowledgeGap is repeated under a name of this file (Part IV).
      * VARIANT is knowledge-HOW: once it moves it is NOT a completed object (exists v, forall t
        FAILS); no finite record pins ANY boolean process, a fixed one included (the diagonal,
        KnowledgeProcess); the Species II statement of KnowledgeGap is repeated (Part IV).
      * The STABILITY WINDOW: for a GIVEN W without an essence-change, A=A holds across the whole
        window; the first essence-change is a moment determined by the process (the section at the end).
      * ISOLATED A (fork a): no interaction => the variant is frozen => both components are constant;
        and interaction is NECESSARY for the variant to move.  That the same interaction grows the
        knowable field (gate 3) is the reading of the text: the field is not in these formulas.

    ============================== E/R/R разбор ==============================
    Rules (L5, the generative rule first):
      R-identity (L1, A=A): A is itself through its critical-fixed core => invariant_fixed
                 (inv_of constant); A=A across stages = same_system.
      R-change:  the non-fixed part changes by two rules — (i) element-within-role (essence-
                 PRESERVING: the local copy rule => essence_transfers) and (ii) role-change
                 (ANOTHER essence). Change is fired by interaction (variant_driven): no interaction
                 => frozen variant.
      R-order (L5 arrow): the witnessed variant record only appends (cited, KnowledgeProcess R5).
    Roles (L4):
      invariant = the essence-bearer (critical (^) fixed): carries knowledge-THAT (a completed value,
                 transfers). variant = the changeable manifestation (elements-in-roles + non-critical
                 roles): carries knowledge-HOW (a process, does not transfer). interaction = the
                 change-driver (= the growing-field driver of gate 3). window W = "how long the
                 essence holds" — sets the presence-deadline.
    Elements (L1+P4):
      two component-processes inv_of, var_of : GenProcess; the interaction signal iota : nat->bool; a
      stage t : nat.
    P4 diagnostic (could it be otherwise under the same rules?):
      The reading of the text: NO — A=A gives the essence a SINGLE value at every stage.  In the
      formulas the constancy is a PREMISE (invariant_fixed): under it the essence is a completed
      object (exists v, forall t HOLDS).  A moving variant has NO single value (exists v, forall t
      FAILS).  The split of the formulas is between a constant and a moving process; Species I / II
      are statements of KnowledgeGap repeated here.  The window is the no-essence-change span of a
      given W.  Isolated A collapses the variant to a constant (fork a); de-isolation (interaction)
      is necessary for the variant to move (gate 3 = engine of 3b).
    Honesty wall:
      "essence / identity / destruction" is the INTERPRETATION; the formal shadow is "the invariant
      component is constant under A=A" — machine-checked, no claim to the true суть. The anti-
      omniscience / Species I-II / transfer machinery is CITED (imported from KnowledgeProcess.v and
      KnowledgeGap.v), NOT re-proved. What the formulas of this file hold, statement by statement:
      the closing note at the end of the file (the split, the window, interaction; what is read back
      from the definitions).

    STATUS: 26 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: June 2026
*)

From Stdlib Require Import List PeanoNat Lia Bool.
Import ListNotations.
From ToS Require Import foundation.KnowledgeProcess.   (* GenProcess, observe, knowledge_how, knowledge_that_transfers, record_underdetermines_bool *)
From ToS Require Import foundation.KnowledgeGap.        (* knowledge_completes_when_bounded (Species I), deficit_diverges (Species II) *)

(* ===================================================================== *)
(*  PART I — the system A = invariant (+) variant; A=A as essence constancy *)
(* ===================================================================== *)

(** A=A (L1): the essence (critical (^) fixed core) is CONSTANT across stages — what makes every
    stage "still A". *)
Definition invariant_fixed {Inv : Type} (inv_of : GenProcess Inv) : Prop :=
  forall t, observe inv_of t = observe inv_of 0.

(** Identity preserved between two stages = same essence = the SAME system A. *)
Definition same_system {Inv : Type} (inv_of : GenProcess Inv) (t1 t2 : nat) : Prop :=
  observe inv_of t1 = observe inv_of t2.

Lemma same_system_refl : forall {Inv} (inv_of : GenProcess Inv) t, same_system inv_of t t.
Proof. intros. reflexivity. Qed.

(** ★ A=A throughout: a fixed essence makes every pair of stages the SAME system A. *)
Theorem invariant_fixed_is_one_system :
  forall {Inv} (inv_of : GenProcess Inv),
    invariant_fixed inv_of -> forall t1 t2, same_system inv_of t1 t2.
Proof.
  intros Inv inv_of H t1 t2. unfold same_system. rewrite (H t1), (H t2). reflexivity.
Qed.

(* ===================================================================== *)
(*  PART II — the two change-kinds: A1->A2 (variant) vs A->not-A (essence)  *)
(* ===================================================================== *)

(** A1 -> A2: the essence is unchanged, the variant differs — A PERSISTS (same A, new state). *)
Definition variant_change {Inv Var : Type}
  (inv_of : GenProcess Inv) (var_of : GenProcess Var) (t : nat) : Prop :=
  observe inv_of t = observe inv_of (S t) /\ observe var_of t <> observe var_of (S t).

(** A -> not-A: the essence at the next stage is another one — no longer the system that was at the start. *)
Definition essence_change {Inv : Type} (inv_of : GenProcess Inv) (t : nat) : Prop :=
  observe inv_of t <> observe inv_of (S t).

(** ★ Variant change keeps identity: A1->A2 is still A=A (the first half of variant_change, read back). *)
Theorem variant_change_keeps_identity :
  forall {Inv Var} (inv_of : GenProcess Inv) (var_of : GenProcess Var) t,
    variant_change inv_of var_of t -> same_system inv_of t (S t).
Proof. intros Inv Var inv_of var_of t [Hinv _]. exact Hinv. Qed.

(** ★ Another essence at the next stage: not the same system (A->not-A); the law of identity is not broken. *)
Theorem essence_change_is_not_same_system :
  forall {Inv} (inv_of : GenProcess Inv) t,
    essence_change inv_of t -> ~ same_system inv_of t (S t).
Proof. intros Inv inv_of t H. exact H. Qed.

(** The two change-kinds are mutually exclusive: a step cannot both keep A and give not-A. *)
Theorem change_kinds_exclusive :
  forall {Inv Var} (inv_of : GenProcess Inv) (var_of : GenProcess Var) t,
    variant_change inv_of var_of t -> ~ essence_change inv_of t.
Proof. intros Inv Var inv_of var_of t [Hinv _] Hess. exact (Hess Hinv). Qed.

(* ===================================================================== *)
(*  PART III — the learnability split: essence = object, variant = process  *)
(* ===================================================================== *)

(** ★★ ESSENCE = knowledge-THAT: a fixed essence IS a completed object — a SINGLE value holds at
    every stage.  (exists v, forall t) HOLDS: the premise invariant_fixed in another form. *)
Theorem essence_known_as_object :
  forall {Inv} (inv_of : GenProcess Inv),
    invariant_fixed inv_of -> exists v, forall t, observe inv_of t = v.
Proof. intros Inv inv_of H. exists (observe inv_of 0). exact H. Qed.

(** ★★ VARIANT = knowledge-HOW: once it MOVES it is NOT a completed object — no single value fits
    every stage.  (exists v, forall t) FAILS. *)
Theorem variant_not_an_object :
  forall {Var} (var_of : GenProcess Var),
    (exists t, observe var_of (S t) <> observe var_of t) ->
    ~ exists v, forall t, observe var_of t = v.
Proof.
  intros Var var_of [t Ht] [v Hv]. apply Ht. rewrite (Hv (S t)), (Hv t). reflexivity.
Qed.

(** GENUINE BRIDGE (that): the change-rule "element-within-role" PRESERVES the essence — if each
    step keeps the invariant (the local copy rule), the essence value is the SAME at every stage.
    This is knowledge-THAT transferring, an instance of KnowledgeProcess.knowledge_that_transfers. *)
Theorem essence_transfers :
  forall {Inv} (inv_of : GenProcess Inv),
    (forall n, observe inv_of (S n) = observe inv_of n) ->
    forall t, observe inv_of t = observe inv_of 0.
Proof.
  intros Inv inv_of Hstep.
  apply (knowledge_that_transfers Inv inv_of (observe inv_of 0)).
  - exact Hstep.
  - reflexivity.
Qed.

(** BRIDGE (how): any finite record of a boolean process is underdetermined (the project's diagonal
    negb b <> b), an instance of KnowledgeProcess.record_underdetermines_bool.  The formula holds
    for EVERY boolean process, a fixed one included: "variant" is the name of the variable. *)
Theorem variant_underdetermined :
  forall (var_of : GenProcess bool) (N : nat),
    exists var', knowledge_how var_of N = knowledge_how var' N
              /\ observe var_of N <> observe var' N.
Proof. intros var_of N. apply record_underdetermines_bool. Qed.

(** ★★ The two statements side by side: a fixed essence is one value at every stage; a finite record
    of a boolean process is underdetermined.  That this is the that / how split: the reading of the text. *)
Theorem essence_variant_is_that_how :
  (forall {Inv} (inv_of : GenProcess Inv), invariant_fixed inv_of ->
     exists v, forall t, observe inv_of t = v)
  /\ (forall (var_of : GenProcess bool) (N : nat),
        exists var', knowledge_how var_of N = knowledge_how var' N
                  /\ observe var_of N <> observe var' N).
Proof.
  split.
  - intros Inv inv_of H. exact (essence_known_as_object inv_of H).
  - exact variant_underdetermined.
Qed.

(* ===================================================================== *)
(*  PART IV — Species I / II inherited (KnowledgeGap): essence completes,   *)
(*            an open variant diverges                                      *)
(* ===================================================================== *)

(** Species I under a name of this file: for a constant field c steady acquisition reaches c —
    KnowledgeGap.knowledge_completes_when_bounded.  inv_of does not stand in the formula: that the
    field is the essence (a single fixed fact of size c) is the reading of the text. *)
Theorem constant_essence_completes :
  forall (c : nat) (eknown : nat -> nat),
    (forall n, n <= eknown n) -> exists N, c <= eknown N.
Proof.
  intros c eknown Hs.
  assert (Hb : forall n, (fun _ : nat => c) n <= c) by (intro n; simpl; lia).
  destruct (knowledge_completes_when_bounded (fun _ : nat => c) eknown c Hb Hs) as [N HN].
  exists N. simpl in HN. exact HN.
Qed.

(** Species II under a name of this file: an outrunning field (acquisition r < growth g) DIVERGES —
    KnowledgeGap.deficit_diverges, word for word.  var_of does not stand in the formula. *)
Theorem variant_diverges :
  forall (vfield vknown : nat -> nat) (r g : nat),
    (forall n, vknown (S n) <= vknown n + r) ->
    (forall n, vfield n + g <= vfield (S n)) ->
    r < g -> vknown 0 <= vfield 0 ->
    forall B, exists n, vknown n + B < vfield n.
Proof. exact deficit_diverges. Qed.

(* ===================================================================== *)
(*  PART V — the DERIVED stability window W(A)                              *)
(* ===================================================================== *)

(** While no essence-change fires before W, the essence holds. *)
Definition stable_window {Inv : Type} (inv_of : GenProcess Inv) (W : nat) : Prop :=
  forall t, t < W -> observe inv_of t = observe inv_of (S t).

(** ★★ Identity inside a GIVEN window: if no essence-change fires in [0,W], then A=A holds
    throughout — A stays the SAME system across the whole window.  W is a variable under the premise;
    the moment of the first essence-change as a derived one: window_ends_at_first_essence_change and
    first_essence_change_unique (the section at the end). *)
Theorem stable_window_keeps_identity :
  forall {Inv} (inv_of : GenProcess Inv) (W : nat),
    stable_window inv_of W -> forall t, t <= W -> same_system inv_of 0 t.
Proof.
  intros Inv inv_of W Hwin t. induction t as [|t IH]; intro Ht.
  - apply same_system_refl.
  - assert (Hprev : same_system inv_of 0 t) by (apply IH; lia).
    unfold same_system in *. rewrite Hprev. apply Hwin. lia.
Qed.

(* ===================================================================== *)
(*  PART VI — isolated A is fully learnable (a); interaction opens A (3b)   *)
(* ===================================================================== *)

(** The variant changes ONLY when an external interaction fires (the change-rule is triggered by
    interaction — gate 3).  iota t = true: a significant interaction at stage t. *)
Definition variant_driven {Var : Type} (iota : nat -> bool) (var_of : GenProcess Var) : Prop :=
  forall t, iota t = false -> observe var_of (S t) = observe var_of t.

Definition isolated (iota : nat -> bool) : Prop := forall t, iota t = false.

(** ISOLATED A: with no interaction the variant is FROZEN — it never moves. *)
Theorem isolated_keeps_variant_fixed :
  forall {Var} (iota : nat -> bool) (var_of : GenProcess Var),
    variant_driven iota var_of -> isolated iota ->
    forall t, observe var_of t = observe var_of 0.
Proof.
  intros Var iota var_of Hdr Hiso t. induction t as [|t IH].
  - reflexivity.
  - rewrite (Hdr t (Hiso t)). exact IH.
Qed.

(** ★★ ISOLATED A (fork a): if A is isolated and its essence is fixed, BOTH components are constant.
    "Fully learnable" is the reading of the text: acquisition of knowledge is not in the formula. *)
Theorem isolated_system_fully_learnable :
  forall {Inv Var} (iota : nat -> bool) (inv_of : GenProcess Inv) (var_of : GenProcess Var),
    invariant_fixed inv_of -> variant_driven iota var_of -> isolated iota ->
    (exists vi, forall t, observe inv_of t = vi) /\ (exists vv, forall t, observe var_of t = vv).
Proof.
  intros Inv Var iota inv_of var_of Hinv Hdr Hiso. split.
  - exists (observe inv_of 0). exact Hinv.
  - exists (observe var_of 0). exact (isolated_keeps_variant_fixed iota var_of Hdr Hiso).
Qed.

(** ★★ INTERACTION OPENS THE VARIANT (gate 3 = the engine of mutability 3b): if the variant ever
    moves, an external interaction MUST have fired (the contrapositive of variant_driven at one
    step).  De-isolation is NECESSARY for A to have variants.  That the same interaction grows the
    knowable field (gate 3) is the reading of the text: the field is not in the formulas here. *)
Theorem interaction_opens_the_variant :
  forall {Var} (iota : nat -> bool) (var_of : GenProcess Var),
    variant_driven iota var_of ->
    (exists t, observe var_of (S t) <> observe var_of t) ->
    exists t, iota t = true.
Proof.
  intros Var iota var_of Hdr [t Ht]. destruct (iota t) eqn:E.
  - exists t. exact E.
  - exfalso. apply Ht. exact (Hdr t E).
Qed.

(* ===================================================================== *)
(*  CAPSTONE                                                               *)
(* ===================================================================== *)

(** ★★★ T-core: the knowable system A = invariant (+) variant.
    (1) A=A — a fixed essence makes every stage the same system;
    (2) essence = knowledge-THAT — a completed object (exists v, forall t);
    (3) variant = knowledge-HOW — never a completed object once it moves;
    (4) no finite record pins a boolean process (the diagonal);
    (5) interaction is necessary for the variant to move (gate 3 = engine of 3b). *)
Theorem knowledge_mutability_capstone :
  (forall (Inv : Type) (inv_of : GenProcess Inv), invariant_fixed inv_of ->
     forall t1 t2, same_system inv_of t1 t2)
  /\ (forall (Inv : Type) (inv_of : GenProcess Inv), invariant_fixed inv_of ->
        exists v, forall t, observe inv_of t = v)
  /\ (forall (var_of : GenProcess bool),
        (exists t, observe var_of (S t) <> observe var_of t) ->
        ~ exists v, forall t, observe var_of t = v)
  /\ (forall (var_of : GenProcess bool) (N : nat),
        exists var', knowledge_how var_of N = knowledge_how var' N
                  /\ observe var_of N <> observe var' N)
  /\ (forall (Var : Type) (iota : nat -> bool) (var_of : GenProcess Var),
        variant_driven iota var_of ->
        (exists t, observe var_of (S t) <> observe var_of t) ->
        exists t, iota t = true).
Proof.
  split; [ | split; [ | split; [ | split ] ] ].
  - intros Inv inv_of H t1 t2. exact (invariant_fixed_is_one_system inv_of H t1 t2).
  - intros Inv inv_of H. exact (essence_known_as_object inv_of H).
  - intros var_of H. exact (variant_not_an_object var_of H).
  - exact variant_underdetermined.
  - intros Var iota var_of Hdr H. exact (interaction_opens_the_variant iota var_of Hdr H).
Qed.

Print Assumptions knowledge_mutability_capstone.
Print Assumptions essence_variant_is_that_how.
Print Assumptions stable_window_keeps_identity.
Print Assumptions isolated_system_fully_learnable.

(* ========================================================================= *)
(*  SUMMARY                                                                    *)
(*  26 Qed, 0 Admitted, 0 axioms.                                            *)
(*  The knowable system A = invariant (+) variant.  Under the premise of      *)
(*  constancy every two stages are one system (invariant_fixed_is_one_system) *)
(*  and the essence is one value at every stage (essence_known_as_object; it  *)
(*  transfers: essence_transfers = knowledge_that_transfers).  A process that *)
(*  moves is not one value (variant_not_an_object).  No finite record pins a  *)
(*  boolean process (variant_underdetermined = the diagonal).  Species I / II *)
(*  of KnowledgeGap.v are repeated under names of this file.  Identity inside *)
(*  a given window (stable_window_keeps_identity).  Isolated A: both          *)
(*  components constant (isolated_system_fully_learnable, fork a);            *)
(*  interaction is necessary for the variant to move                          *)
(*  (interaction_opens_the_variant, gate 3 = engine of 3b).  What the formulas*)
(*  hold, statement by statement: the closing note at the end of the file.    *)
(* ========================================================================= *)

(* ===================================================================== *)
(*  WHAT THE WORDS PROMISE, AS FORMULAS (added 08.12.2026)                 *)
(* ===================================================================== *)

(** Constancy of the essence: one statement in four forms.  invariant_fixed, "one value at every
    stage", "every two stages are the same system" and "the window never ends" are equivalent. *)
Theorem essence_constancy_forms :
  forall {Inv} (inv_of : GenProcess Inv),
    (invariant_fixed inv_of <-> exists v, forall t, observe inv_of t = v)
    /\ (invariant_fixed inv_of <-> forall t1 t2, same_system inv_of t1 t2)
    /\ (invariant_fixed inv_of <-> forall W, stable_window inv_of W).
Proof.
  intros Inv inv_of. split; [ | split ].
  - split.
    + apply essence_known_as_object.
    + intros [v Hv] t. rewrite (Hv t), (Hv 0). reflexivity.
  - split.
    + apply invariant_fixed_is_one_system.
    + intros H t. exact (H t 0).
  - split.
    + intros H W t _. rewrite (H t), (H (S t)). reflexivity.
    + intros H t. induction t as [|t IH].
      * reflexivity.
      * rewrite <- IH. symmetry. apply (H (S t)). lia.
Qed.

(** For ANY process: it is a completed object (one value at every stage) exactly when it never
    moves.  "Essence" and "variant" name the two cases; the formula does not tell them apart. *)
Theorem object_iff_never_moves :
  forall {A} (p : GenProcess A),
    (exists v, forall t, observe p t = v) <-> (forall t, observe p (S t) = observe p t).
Proof.
  intros A p. split.
  - intros [v Hv] t. rewrite (Hv (S t)), (Hv t). reflexivity.
  - intros H. exists (observe p 0). intro t. induction t as [|t IH].
    + reflexivity.
    + rewrite (H t). exact IH.
Qed.

(** What the premise of constancy buys: ONE observation determines a fixed essence at every stage. *)
Theorem fixed_essence_determined_by_one_observation :
  forall {Inv} (p q : GenProcess Inv),
    invariant_fixed p -> invariant_fixed q -> observe p 0 = observe q 0 ->
    forall t, observe p t = observe q t.
Proof. intros Inv p q Hp Hq H0 t. rewrite (Hp t), (Hq t). exact H0. Qed.

(** What no record gives: constancy itself.  Every finite record of a boolean process -- of a fixed
    essence in particular -- is also the record of a process that is not fixed. *)
Theorem fixedness_not_read_from_record :
  forall (inv_of : GenProcess bool) (N : nat),
    exists q : GenProcess bool,
      knowledge_how inv_of N = knowledge_how q N /\ ~ invariant_fixed q.
Proof.
  intros inv_of N.
  exists (fun m => if Nat.leb m N then inv_of m else negb (inv_of 0)). split.
  - unfold knowledge_how. apply prefix_ext. intros k Hk. simpl.
    destruct (Nat.leb k N) eqn:E; [ reflexivity | apply Nat.leb_gt in E; lia ].
  - intros Hq. specialize (Hq (S N)). unfold observe in Hq. cbv beta in Hq.
    assert (E : Nat.leb (S N) N = false) by (apply Nat.leb_gt; lia).
    rewrite E in Hq. simpl in Hq. destruct (inv_of 0); discriminate.
Qed.

(** same_system compares the essence at two stages; the history between them does not enter.
    A window is sufficient for it and is not necessary. *)
Theorem same_system_needs_no_window :
  exists inv_of : GenProcess bool,
    essence_change inv_of 0 /\ same_system inv_of 0 2.
Proof.
  exists (fun t => Nat.even t). split.
  - unfold essence_change, observe. simpl. discriminate.
  - unfold same_system, observe. reflexivity.
Qed.

(** The window as a derived moment: if the first essence-change fires at T, then A is the same
    system at every stage up to T and is not the same system at stage T + 1. *)
Theorem window_ends_at_first_essence_change :
  forall {Inv} (inv_of : GenProcess Inv) (T : nat),
    stable_window inv_of T -> essence_change inv_of T ->
    (forall t, t <= T -> same_system inv_of 0 t) /\ ~ same_system inv_of 0 (S T).
Proof.
  intros Inv inv_of T Hwin Hess. split.
  - apply stable_window_keeps_identity. exact Hwin.
  - intros Hsame. apply Hess.
    pose proof (stable_window_keeps_identity inv_of T Hwin T (le_n T)) as H0.
    unfold same_system in *. rewrite <- H0. exact Hsame.
Qed.

(** That moment is determined by the process: the first essence-change is unique. *)
Theorem first_essence_change_unique :
  forall {Inv} (inv_of : GenProcess Inv) (T T' : nat),
    stable_window inv_of T -> essence_change inv_of T ->
    stable_window inv_of T' -> essence_change inv_of T' -> T = T'.
Proof.
  intros Inv inv_of T T' Hw He Hw' He'.
  destruct (Nat.lt_trichotomy T T') as [Hlt | [Heq | Hgt]].
  - exfalso. apply He. apply Hw'. exact Hlt.
  - exact Heq.
  - exfalso. apply He'. apply Hw. exact Hgt.
Qed.

(** Every step is one of three: rest, variant change, essence change (for decidable equality). *)
Theorem step_is_one_of_three :
  forall {Inv Var} (inv_of : GenProcess Inv) (var_of : GenProcess Var) (t : nat),
    (forall a b : Inv, {a = b} + {a <> b}) -> (forall a b : Var, {a = b} + {a <> b}) ->
    (observe inv_of t = observe inv_of (S t) /\ observe var_of t = observe var_of (S t))
    \/ variant_change inv_of var_of t \/ essence_change inv_of t.
Proof.
  intros Inv Var inv_of var_of t dI dV.
  destruct (dI (observe inv_of t) (observe inv_of (S t))) as [Ei | Ni].
  - destruct (dV (observe var_of t) (observe var_of (S t))) as [Ev | Nv].
    + left. split; assumption.
    + right. left. split; assumption.
  - right. right. exact Ni.
Qed.

(** Interaction is necessary for the variant to move and is not sufficient: it may fire at every
    stage while the variant stands. *)
Theorem interaction_need_not_move_the_variant :
  exists (iota : nat -> bool) (var_of : GenProcess bool),
    variant_driven iota var_of /\ (forall t, iota t = true)
    /\ (forall t, observe var_of (S t) = observe var_of t).
Proof.
  exists (fun _ : nat => true), (fun _ : nat => true).
  split; [ | split ].
  - intros t H. discriminate H.
  - intro t. reflexivity.
  - intro t. reflexivity.
Qed.

(* ===================================================================== *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                      *)
(* ===================================================================== *)

(** 1. THE PREMISE.  Constancy of the essence stands in the formulas as the premise invariant_fixed.
       The law of identity is not a formal object of this file and takes part in no proof: that A=A
       gives the constancy is the reading of the text.  invariant_fixed, "one value at every stage",
       "every two stages are the same system" and "the window never ends" are one statement in four
       forms (essence_constancy_forms); essence_known_as_object is one of the four arrows.

    2. READ BACK FROM THE DEFINITIONS.  variant_change_keeps_identity is the first half of the
       definition variant_change; in essence_change_is_not_same_system the premise and the conclusion
       are one formula; change_kinds_exclusive follows from the same half.  Every step is rest,
       variant change or essence change (step_is_one_of_three, for decidable equality).

    3. ANOTHER ESSENCE AND THE LAW OF IDENTITY (the word of the author, 08.12.2026).  Identity is a
       law of Logic and cannot be broken: such an act is impossible by construction.  essence_change says
       that the essence at the next stage is another one, and then the next stage is not the same
       system.  For a natural system a change of essence is impossible; for a created system the
       essence (its goal) comes from the construction (goal -> rules -> roles -> elements) and may be
       re-decided: then it is no longer the system that was at the start.  The statement of
       this file about that step: essence_change_is_not_same_system.

    4. ESSENCE AND VARIANT IN THE FORMULAS.  A process is one value at every stage exactly when it
       never moves (object_iff_never_moves): "essence" and "variant" name the two cases.
       variant_underdetermined holds for every boolean process, a fixed one included.  What the
       premise of constancy buys: one observation determines a fixed essence at every stage
       (fixed_essence_determined_by_one_observation).  What no record gives is constancy itself:
       every finite record of a boolean process, of a fixed essence too, is also the record of a
       process that is not fixed (fixedness_not_read_from_record).

    5. SPECIES I / II.  constant_essence_completes and variant_diverges are statements of
       KnowledgeGap.v under names of this file; inv_of and var_of do not stand in them.

    6. THE WINDOW.  stable_window_keeps_identity: identity inside a given window W.  The window as
       a derived moment: if the first essence-change fires at T, A is the same system at every stage
       up to T and is not at T + 1, and such T is unique (window_ends_at_first_essence_change,
       first_essence_change_unique).  same_system compares the essence at two stages: a window is
       sufficient for it and is not necessary (same_system_needs_no_window).

    7. INTERACTION.  interaction_opens_the_variant is the contrapositive of the premise
       variant_driven at one step: interaction is necessary for the variant to move and is not
       sufficient (interaction_need_not_move_the_variant).  The knowable field of gate 3 does not
       stand in the formulas of this file.  isolated_system_fully_learnable states that both
       components are constant; acquisition of knowledge does not stand in it.

    PRICE (Print Assumptions): every statement of the file is closed (no axioms). *)
