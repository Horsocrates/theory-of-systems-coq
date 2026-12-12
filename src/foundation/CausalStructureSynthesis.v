(** * CausalStructureSynthesis.v — a partial order on lattice events and a written-in list of signs
    Elements: events (site, stage), causally_precedes; the signs -1 and 1; a list of signs
    Roles:    the order with a light-cone bound; the signs are written in (cedge_sign)
    Rules:    seven facts side by side; what ties the order to the signs: the closing note
    STATUS:    11 Qed, 0 Admitted, 0 new axioms
    Author:   Horsocrates | Date: April 2026

    THE CHAIN AS THE READING OF THIS FILE:
    L5 (order) → stages are nat → causal precedence (stage + propagation bound)
    → partial order (reflexive, antisymmetric, transitive)
    → spacelike = incomparable → NOT total order
    → space reversible (+1), time irreversible (-1): the signs are written in (cedge_sign)
    → one negative entry: the list lorentzian_signature_d is written with one -1 in front

    WHAT THE FORMULAS HOLD:
    The order is a partial order (a theorem); the signs and the list are definitions.
*)

From Stdlib Require Import QArith Lia ZArith PeanoNat List.
From Stdlib Require Import Lqa.
Import ListNotations.

From ToS Require Import foundation.L5CausalOrder.
From ToS Require Import foundation.CausalSignature.

Open Scope Q_scope.

(* ================================================================ *)
(*  STEP 1: THE RELATION IS A PARTIAL ORDER                         *)
(* ================================================================ *)

Theorem step1_L5_to_partial_order :
  (* Reflexive *)
  (forall e, causally_precedes e e) /\
  (* Antisymmetric *)
  (forall e1 e2, causally_precedes e1 e2 -> causally_precedes e2 e1 ->
    ce_stage e1 = ce_stage e2 /\ ce_site e1 = ce_site e2) /\
  (* Transitive *)
  (forall e1 e2 e3, causally_precedes e1 e2 -> causally_precedes e2 e3 ->
    causally_precedes e1 e3).
Proof.
  exact causal_is_partial_order.
Qed.

(* ================================================================ *)
(*  STEP 2: THE ORDER IS NOT TOTAL                                   *)
(* ================================================================ *)

Theorem step2_not_total_order :
  exists e1 e2 : CausalEvent,
    ~ causally_precedes e1 e2 /\ ~ causally_precedes e2 e1.
Proof.
  exists origin, far_event.
  exact spacelike_incomparable.
Qed.

(* ================================================================ *)
(*  STEP 3: TWO FACTS ABOUT STAGES AND TWO WRITTEN-IN SIGNS          *)
(* ================================================================ *)

Theorem step3_causal_to_signature :
  (* Time irreversible *)
  (forall s1 s2, time_forward s1 s2 -> ~ time_forward s2 s1) /\
  (* Space reversible *)
  (forall s, space_same_stage s s) /\
  (* Time sign = -1 *)
  cedge_sign CTimeEdge == -(1) /\
  (* Space sign = +1 *)
  cedge_sign CSpaceEdge == 1.
Proof.
  split; [exact time_irreversible |
  split; [exact space_reversible_by_definition |
  split; [exact time_negative |
  exact space_positive]]].
Qed.

(* ================================================================ *)
(*  STEP 4: ONE NEGATIVE ENTRY IN THE WRITTEN-IN LIST                *)
(* ================================================================ *)

(** The reading: nat has exactly one successor constructor S, therefore
    exactly one irreversible direction and exactly one time dimension.
    In the formulas: the list (-1) :: repeat 1 d has one negative entry. *)
Theorem step4_one_time_dimension :
  count_negative (lorentzian_signature_d 3) = 1%nat.
Proof. exact one_time_dimension. Qed.

(** Of the form x = x; the value of the list: signature_3plus1 (CausalSignature.v) *)
Theorem step4_signature_3plus1 :
  lorentzian_signature_d 3 = lorentzian_signature_d 3.
Proof. reflexivity. Qed.

(* ================================================================ *)
(*  THE SEVEN FACTS SIDE BY SIDE                                     *)
(* ================================================================ *)

Theorem L5_to_causal_to_lorentzian :
  (* (1) Causal order is a partial order *)
  (forall e, causally_precedes e e) /\
  (forall e1 e2, causally_precedes e1 e2 -> causally_precedes e2 e1 ->
    ce_stage e1 = ce_stage e2 /\ ce_site e1 = ce_site e2) /\
  (forall e1 e2 e3, causally_precedes e1 e2 -> causally_precedes e2 e3 ->
    causally_precedes e1 e3) /\
  (* (2) Not total: spacelike events exist *)
  (~ causally_precedes origin far_event /\
   ~ causally_precedes far_event origin) /\
  (* (3) Space positive, time negative *)
  (forall l, 0 < l -> 0 < interval_sq (cedge_sign CSpaceEdge) l) /\
  (forall l, 0 < l -> interval_sq (cedge_sign CTimeEdge) l < 0) /\
  (* (4) Exactly 1 time dimension *)
  count_negative (lorentzian_signature_d 3) = 1%nat.
Proof.
  split; [exact causal_reflexive |
  split; [exact causal_antisymmetric |
  split; [exact causal_transitive |
  split; [exact spacelike_incomparable |
  split; [exact space_interval_positive |
  split; [exact time_interval_negative |
  exact one_time_dimension]]]]]].
Qed.

(* ================================================================ *)
(*  NO BACKWARD CAUSATION                                            *)
(* ================================================================ *)

Theorem no_backward_causation :
  forall e1 e2,
    (ce_stage e2 < ce_stage e1)%nat ->
    ~ causally_precedes e1 e2.
Proof. exact no_backward. Qed.

(* ================================================================ *)
(*  THE INTERVAL OF A TIME EDGE IS NEGATIVE                          *)
(* ================================================================ *)

(** The reading: Euclidean signature = all directions positive = all reversible;
    P4 gives one irreversible direction (stages), so the signature is not Euclidean.
    The statement below is time_interval_negative: -1 * l * l < 0. *)
Theorem not_euclidean :
  (* The interval of a time edge is negative: the sign -1 is written in *)
  forall l, 0 < l -> interval_sq (cedge_sign CTimeEdge) l < 0.
Proof. exact time_interval_negative. Qed.

(* ================================================================ *)
(*  HONEST NOTE                                                      *)
(* ================================================================ *)

(**
  WHAT THE FORMULAS HOLD:
  — causally_precedes is a partial order (reflexive, antisymmetric, transitive)
  — Spacelike separation exists (partial, not total order)
  — The signs -1 and +1 are written in (cedge_sign); irreversibility is the reading of them
  — The written-in list of signs has one negative entry (for every d)

  WHAT THIS DOES NOT PROVE:
  — d = 3 spatial dimensions (DimensionFromSpin.v pins d=3 only as the INTERSECTION of two
    posited bounds — the stability model gives d<=3, the spin-1 lower bound is a posit;
    see its June-2026 honest header)
  — Continuous spacetime (only lattice causal structure shown here)
  — Diffeomorphism invariance (requires process limit framework)

  WHAT CHANGED:
  Before: L5_Arrow.v had time as nat stages, with no partial-order proof.
  Now: the order with its partial-order properties (L5CausalOrder.v), the signs (CausalSignature.v).
*)

(* ================================================================ *)
(*  WHAT TIES THE ORDER TO THE SIGNS                                *)
(* ================================================================ *)

(** (December 2026.)  The two steps of a pair of events as rationals. *)
Definition site_step (e1 e2 : CausalEvent) : Q :=
  inject_Z (Z.of_nat (ce_site e2) - Z.of_nat (ce_site e1)).

Definition stage_step (e1 e2 : CausalEvent) : Q :=
  inject_Z (Z.of_nat (ce_stage e2 - ce_stage e1)).

(** With content: for a pair with ordered stages, causal precedence is the
    same as a non-positive interval, where the site step enters under the
    sign of a space edge and the stage step under the sign of a time edge.
    The light-cone bound of causally_precedes is this inequality. *)
Theorem causal_precedence_is_the_sign_of_the_interval :
  forall e1 e2 : CausalEvent,
  (ce_stage e1 <= ce_stage e2)%nat ->
  (causally_precedes e1 e2 <->
   interval_sq (cedge_sign CSpaceEdge) (site_step e1 e2) +
   interval_sq (cedge_sign CTimeEdge) (stage_step e1 e2) <= 0).
Proof.
  intros e1 e2 Hst.
  unfold causally_precedes, interval_sq, cedge_sign, site_step, stage_step.
  set (a := (Z.of_nat (ce_site e2) - Z.of_nat (ce_site e1))%Z).
  set (b := Z.of_nat (ce_stage e2 - ce_stage e1)).
  assert (Hb : (0 <= b)%Z) by (unfold b; lia).
  assert (E : 1 * inject_Z a * inject_Z a + - (1) * inject_Z b * inject_Z b
              == inject_Z (a * a - b * b)).
  { unfold Z.sub. rewrite inject_Z_plus, inject_Z_opp, !inject_Z_mult. ring. }
  rewrite E. change 0 with (inject_Z 0). rewrite <- Zle_Qle.
  split.
  - intros [_ H].
    destruct (Z.abs_spec a) as [[Ha Ea] | [Ha Ea]]; rewrite Ea in H; nia.
  - intro H. split; [ exact Hst | ].
    destruct (Z.abs_spec a) as [[Ha Ea] | [Ha Ea]]; rewrite Ea; nia.
Qed.

(** With equal signs the form does not give the order: the origin precedes
    the next event, and the form with two signs +1 is positive there. *)
Theorem the_form_with_equal_signs_does_not_give_the_causal_order :
  causally_precedes origin next_event /\
  ~ (interval_sq 1 (site_step origin next_event) +
     interval_sq 1 (stage_step origin next_event) <= 0).
Proof.
  split.
  - exact timelike_causal.
  - unfold interval_sq, site_step, stage_step, origin, next_event. simpl.
    intro H. unfold Qle in H. simpl in H. lia.
Qed.

(** The list is written with one -1 in front: one negative entry for
    every d. *)
Theorem one_negative_entry_for_every_d : forall d : nat,
  count_negative (lorentzian_signature_d d) = 1%nat.
Proof.
  intro d. unfold count_negative, lorentzian_signature_d.
  change (filter is_neg (- (1) :: repeat 1 d))
    with (- (1) :: filter is_neg (repeat 1 d)).
  simpl. f_equal. induction d as [| d IH]; [ reflexivity | exact IH ].
Qed.

(* ================================================================ *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD               *)
(* ================================================================ *)

(** (Audit of foundation, second reading, step 41, December 2026.)
    1. Events are pairs (site, stage) with one site coordinate: the order
       is on a 1+1 lattice.  causally_precedes: the stage does not decrease
       and the site step is at most the stage step (the light-cone bound
       is in the definition, L5CausalOrder.v).  That it is a partial order
       and is not total are theorems.
    2. The signs: cedge_sign CSpaceEdge := 1 and cedge_sign CTimeEdge := -1
       are definitions (CausalSignature.v).  step3_causal_to_signature puts
       side by side two facts about stage numbers (s2 = S s1 excludes
       s1 = S s2; s = s) and the two written-in signs.
    3. lorentzian_signature_d d := (-1) :: repeat 1 d is a definition.
       It has one negative entry for every d
       (one_negative_entry_for_every_d); d = 3 is the argument given.
       The order of item 1 has one site coordinate: the 3 is not tied to
       it.  step4_signature_3plus1 is of the form x = x.
    4. L5_to_causal_to_lorentzian: seven facts side by side; in its proof
       no fact is used for another.
    5. What ties the order to the signs: for a pair with ordered stages
       causal precedence is the same as a non-positive interval with the
       site step under the space sign and the stage step under the time
       sign (causal_precedence_is_the_sign_of_the_interval).  With equal
       signs the form does not give the order
       (the_form_with_equal_signs_does_not_give_the_causal_order).  The
       bound itself is in the definition of causally_precedes.
    6. step1_L5_to_partial_order, step4_one_time_dimension,
       no_backward_causation and not_euclidean repeat
       causal_is_partial_order, one_time_dimension, no_backward and
       time_interval_negative under second names.
    7. That the Minkowski signature is forced by L5 and P4 is the reading
       of the header: L5 and P4 are in no formula of this file.
    PRICE: all 11 statements are closed under the global context. *)
