(** * GaugeFromDistinctionSynthesis.v — [2,3,1]: read off; not forced; unique under four premises
    Elements: sm_gauge_from_distinction, valid_nd, alt_distinction [2,4,1], deep_distinction [2,3,1,5]
    Roles:    synthesis of nested distinction → SM gauge group
    Rules:    [2,3,1] passes valid_nd, and so does [2,4,1]; unique given the least and depth three
    Status:   Foundation File 11 of 14
    STATUS: 14 Qed, 0 Admitted, 0 new axioms; what the formulas hold: the closing note at the end
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.
From Stdlib Require Import PeanoNat.

From ToS Require Import foundation.NestedDistinction.
From ToS Require Import foundation.ERRFromDistinction.

(** SM GAUGE GROUP FROM NESTED DISTINCTION — honest reduction (L4 + JustificationRegress.v)
  A = exists → Distinction (A|¬A) → role-counts [2,3,1] → (POSITED) SU(2)×SU(3)×U(1).

  What is a CONSTRAINT and what is a POSIT in this chain (what is proved: the closing note):
    depth-1 = 2 roles ........ CONSTRAINT of valid_nd (depth1_is_binary); reading: binary distinction.
    depth-2 ≥ 3 .............. CONSTRAINT of valid_nd (depth2_no_repeat); sm_minimal_depth2 unpacks it.
    termination (depth≥3 →1) . POSIT: valid_nd admits a 4th level (depth_three_premise_is_needed).
    depth-2 = 3 EXACTLY ...... POSIT (minimality / "take the least ≥3"; not in L1–L5).
    depth-3 = 1 (reflexive) .. POSIT (interpretive).
    N roles → SU(N) .......... THE irreducible PHYSICS POSIT — n roles ↦ the special-unitary group
                               SU(n).  In code it is ONLY the arithmetic n²−1 (gauge_generators), with
                               U(1) SPECIAL-CASED (n²−1 = 0 at n=1) — gauge_map_is_arithmetic_not_derivation.
                               The leap to the Lie group is NOT derived (it imports continuous unitary
                               symmetry, absent from bare distinction).

  ⚠ NOT "ZERO free parameters", NOT "the ONLY solution": [2,4,1] is also valid_nd
  (valid_nd_does_not_force_231) — uniqueness needs the minimality posit (closing note).  By L4 these are
  POSITS (self-grounding), not free choices; by JustificationRegress ≥1 posit is mandatory and "derived
  from nothing / zero parameters" is the role-limit.  Honest status: the gauge group is REDUCED to one
  irreducible physics posit (role→SU(N)) + minimality + reflexivity + termination, atop the constraints
  depth-1 / depth-2-bound — and that ≥1 floor is exactly the theory's own footing (it
  stands on 2 named axioms, classic + L4_witness; an SM "derivation" cannot use fewer).

  ============ E/R/R разбор ============
    Elements : счёты ролей [2,3,1]; карта n↦n²−1; группа SU(N) (вне файла, в прозе).
    Roles    : depth1=2, depth2≥3 — УСЛОВИЯ; =3, =1, терминация, role→SU(N), U(1)-спецкейс — ПОСТУЛАТЫ.
    Rules    : valid_nd допускает [2,4,1] ⟹ не уникально; карта = арифметика n²−1, не вывод группы.
    ДИАГНОСТИКА (P4+L4): «★ ВЫВЕДЕНО / ЕДИНСТВЕННОЕ / 0 параметров ★» ложно. Свели к ОДНОМУ неустранимому
    физ-постулату role→SU(N) + минимальность/рефлексивность; ноль недостижим (FromNothing = role-limit;
    теория сама на 2 аксиомах). Уровень: `новое-обрамление`. Убрали иллюзию уникальности; терминация — постулат. *)

(* ================================================================== *)
(*  SM ROLE COUNTS AND GENERATOR COUNT — READ OFF sm_distinction       *)
(* ================================================================== *)

Theorem sm_gauge_from_distinction :
  (* Depth 1: binary → 2 roles *)
  nd_roles_at sm_distinction 0 = 2%nat /\
  (* Depth 2: non-repetitive minimum → 3 roles *)
  nd_roles_at sm_distinction 1 = 3%nat /\
  (* Depth 3: reflexive → 1 role *)
  nd_roles_at sm_distinction 2 = 1%nat /\
  (* Total: 6 roles *)
  nd_total_roles sm_distinction = 6%nat /\
  (* Generators: 8 + 3 + 1 = 12 *)
  (gauge_generators 3 + gauge_generators 2 + u1_generators = 12)%nat.
Proof. repeat split; reflexivity. Qed.

(* ================================================================== *)
(*  UNIQUENESS ARGUMENT                                                *)
(* ================================================================== *)

(** WHY [2,3,1] IS *SELECTED* (not forced — see valid_nd_does_not_force_231):
    Depth 1: 2 — a constraint of valid_nd (the reading: binary distinction).
    Depth 2: ≥ 3 — a constraint of valid_nd (posit: no repeat of the count 2; sm_minimal_depth2).
             = 3 exactly — POSIT (minimality "L4: minimal sufficient"; [2,4,1] is valid too).
    Depth 3: 1 — POSIT (reflexive, interpretive).
    Depth 4+: 1 for sm_distinction by its function (sm_beyond_depth3); else a POSIT (deep_distinction).
    → [2,3,1] is the MINIMAL valid nesting, selected by the minimality posit — not the only one. *)

(** Any valid nested distinction must have depth1 = 2 *)
Definition valid_nd (nd : NestedDistinction) : Prop :=
  depth1_is_binary nd /\
  depth2_no_repeat nd /\
  depth3_is_reflexive nd /\
  (3 <= nd_depth nd)%nat.

Theorem sm_is_valid : valid_nd sm_distinction.
Proof.
  unfold valid_nd.
  split; [|split; [|split]].
  - unfold depth1_is_binary. reflexivity.
  - unfold depth2_no_repeat. intros _. simpl. lia.
  - unfold depth3_is_reflexive. intros _. reflexivity.
  - simpl. lia.
Qed.

(** SM has 3 roles at depth 2; the bound 3 <= ... is the constraint depth2_no_repeat inside valid_nd *)
Theorem sm_minimal_depth2 :
  nd_roles_at sm_distinction 1 = 3%nat /\
  (forall nd, valid_nd nd -> (3 <= nd_roles_at nd 1)%nat).
Proof.
  split.
  - reflexivity.
  - intros nd [_ [H2 [_ Hd]]]. unfold depth2_no_repeat in H2.
    apply H2. lia.
Qed.

(** The decomposition [2,3,1] matches SM convention [3,2,1] *)
(** Physics lists largest group first: SU(3) x SU(2) x U(1) *)
Theorem decomposition_is_sm :
  nd_decomposition sm_distinction = [2; 3; 1]%nat.
Proof. reflexivity. Qed.

(* ================================================================== *)
(*  HONEST: NON-UNIQUENESS + the role→SU(N) leap is a POSIT            *)
(* ================================================================== *)

(** ★ valid_nd does NOT force [2,3,1]: the alternative [2,4,1] (alt_distinction, NestedDistinction.v)
    is also valid_nd, yet its decomposition ≠ [2,3,1].  So "the ONLY solution" is an overclaim —
    [2,3,1] is the MINIMAL valid nesting, selected by the minimality posit (four_premises_give_231). *)
Theorem valid_nd_does_not_force_231 :
  valid_nd alt_distinction /\ nd_decomposition alt_distinction <> [2; 3; 1]%nat.
Proof.
  split.
  - unfold valid_nd. split; [|split; [|split]].
    + unfold depth1_is_binary. reflexivity.
    + unfold depth2_no_repeat. intros _. simpl. lia.
    + unfold depth3_is_reflexive. intros _. reflexivity.
    + simpl. lia.
  - intro H. vm_compute in H. discriminate H.
Qed.

(** ★ The role→group content of this file is EXACTLY the arithmetic n²−1 (gauge_generators); the
    identification "n roles ↔ the Lie group SU(n)" is a POSIT, not proved here.  Witness that even
    the FORMULA does not uniformly yield the gauge groups: gauge_generators 1 = 0, but U(1) needs 1
    generator (u1_generators), so U(1) must be SPECIAL-CASED.  The leap to the continuous unitary
    group is the one irreducible physics posit. *)
Theorem gauge_map_is_arithmetic_not_derivation :
  gauge_generators 2 = 3%nat /\ gauge_generators 3 = 8%nat
  /\ gauge_generators 1 = 0%nat /\ u1_generators = 1%nat
  /\ gauge_generators 1 <> u1_generators.
Proof.
  repeat split; try reflexivity.
  intro H. vm_compute in H. discriminate H.
Qed.

(* ================================================================== *)
(*  WHAT THIS MEANS                                                    *)
(* ================================================================== *)

(** BEFORE: "Why SU(3)xSU(2)xU(1) and not SU(5) or SO(10)?" — "empirical."
    AFTER (honest): nested distinction REDUCES the question to one physics posit (role→SU(N)) +
      minimality + reflexivity; the role-counts [2,3,1] are the minimal valid nesting (selected, not
      unique — [2,4,1] is valid too).  Progress = fewer/named posits, NOT "zero" or "only option." *)

(** Extended roles match ERRFromDistinction *)
Theorem roles_match_err :
  extended_roles [3; 2; 1] = 6%nat /\
  nd_total_roles sm_distinction = 6%nat.
Proof. split; reflexivity. Qed.

(** Depth 1 has 2 roles; SU(2) has 3 generators -- two separate computations *)
Theorem su2_from_primary :
  nd_roles_at sm_distinction 0 = 2%nat /\
  gauge_generators 2 = 3%nat.
Proof. split; reflexivity. Qed.

(** Depth 2 has 3 roles; SU(3) has 8 generators -- two separate computations *)
Theorem su3_from_nested :
  nd_roles_at sm_distinction 1 = 3%nat /\
  gauge_generators 3 = 8%nat.
Proof. split; reflexivity. Qed.

(** Depth 3 has 1 role; U(1) has 1 generator (the separate constant) -- two separate computations *)
Theorem u1_from_reflexive :
  nd_roles_at sm_distinction 2 = 1%nat /\
  u1_generators = 1%nat.
Proof. split; reflexivity. Qed.

(** COMPARISON: the SM takes the gauge group as input; here it is reduced to the role→SU(N) posit +
    minimality/reflexivity/termination (a SMALL named posit set), on constraints depth-1/depth-2-bound.
    NOT "0 free parameters" — zero is the role-limit (JustificationRegress.from_nothing_ungrounded).
    The theorem below COMPUTES properties of the (posited) [2,3,1] structure; it does not prove zero. *)

Theorem zero_free_parameters_in_gauge :
  (* Group determined *) nd_decomposition sm_distinction = [2; 3; 1]%nat /\
  (* Generators determined *) (gauge_generators 3 + gauge_generators 2 + u1_generators = 12)%nat /\
  (* Total roles determined *) nd_total_roles sm_distinction = 6%nat.
Proof. repeat split; reflexivity. Qed.

(* ================================================================== *)
(*  SUMMARY                                                            *)
(* ================================================================== *)

Theorem gauge_from_distinction_summary :
  (* SM satisfies constraints *)
  valid_nd sm_distinction /\
  (* Decomposition = [2,3,1] *)
  nd_decomposition sm_distinction = [2; 3; 1]%nat /\
  (* Total generators = 12 *)
  (gauge_generators 3 + gauge_generators 2 + u1_generators = 12)%nat.
Proof.
  split; [|split].
  - exact sm_is_valid.
  - reflexivity.
  - reflexivity.
Qed.

Definition gauge_synthesis_theorem_count := 14%nat.

(* ================================================================== *)
(*  UNIQUENESS UNDER FOUR PREMISES; THE DEPTH PREMISE IS NEEDED       *)
(* ================================================================== *)

From ToS Require Import foundation.GaugePositReduction.

(** (December 2026.)  The bridge to GaugePositReduction.v for the record of
    NestedDistinction.v.  Four premises: the first number is 2; the second
    is the least that is at least 2 and is not 2 (L4_minimal_level1); the
    third is 1; the depth is 3.  Then the decomposition is [2;3;1].  The
    first and the third numbers of the conclusion are premises; the proved
    part is the second number. *)
Theorem four_premises_give_231 : forall nd,
  depth1_is_binary nd -> L4_minimal_level1 (nd_roles_at nd) ->
  depth3_is_reflexive nd -> nd_depth nd = 3%nat ->
  nd_decomposition nd = [2; 3; 1]%nat.
Proof.
  intros nd H1 Hmin H3 Hd.
  assert (E : decomp3 (nd_roles_at nd) = [2; 3; 1]%nat).
  { apply gauge_unique.
    - exact H1.
    - exact Hmin.
    - unfold depth3_is_reflexive in H3. unfold reflexive_terminal.
      apply H3. rewrite Hd. lia. }
  unfold nd_decomposition. rewrite Hd. exact E.
Qed.

(** A four-level nesting [2,3,1,5]. *)
Definition deep_distinction : NestedDistinction := mkND 4
  (fun d => match d with 0 => 2 | 1 => 3 | 2 => 1 | _ => 5 end).

(** The depth premise is needed: [2,3,1,5] is valid_nd, its second number is
    the least, its third number is 1 -- and a fourth level of 5 roles follows. *)
Theorem depth_three_premise_is_needed :
  valid_nd deep_distinction /\
  L4_minimal_level1 (nd_roles_at deep_distinction) /\
  nd_roles_at deep_distinction 3 = 5%nat /\
  nd_decomposition deep_distinction <> [2; 3; 1]%nat.
Proof.
  split; [ | split; [ | split ] ].
  - unfold valid_nd. split; [|split; [|split]].
    + unfold depth1_is_binary. reflexivity.
    + unfold depth2_no_repeat. intros _. simpl. lia.
    + unfold depth3_is_reflexive. intros _. reflexivity.
    + simpl. lia.
  - unfold L4_minimal_level1, is_minimal. split.
    + simpl. split; [ unfold genuine_distinction; lia | unfold no_repeat_binary; lia ].
    + intros m H. destruct H as [Hg Hn].
      unfold genuine_distinction in Hg. unfold no_repeat_binary in Hn. simpl. lia.
  - reflexivity.
  - intro H. vm_compute in H. discriminate H.
Qed.

(* ================================================================== *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                 *)
(* ================================================================== *)

(** (Audit of foundation, step 37, December 2026.)
    1. sm_gauge_from_distinction, decomposition_is_sm, su2_from_primary,
       su3_from_nested, u1_from_reflexive, zero_free_parameters_in_gauge and
       gauge_from_distinction_summary read off the numbers written into
       sm_distinction and compute n*n - 1 (reflexivity); the first repeats
       nested_distinction_summary of NestedDistinction.v.  The name
       zero_free_parameters_in_gauge is a label: the comment above the
       theorem says what the formula holds.
    2. valid_nd is the three constraints of NestedDistinction.v and a depth
       of at least 3.  sm_minimal_depth2 unpacks the constraint
       depth2_no_repeat: the bound 3 is in the premise.  The laws L1 and L4
       are the reading of the comments, not a part of the formulas.
    3. valid_nd does not force [2,3,1]: [2,4,1] is valid too
       (valid_nd_does_not_force_231), and so is the four-level [2,3,1,5]
       (depth_three_premise_is_needed).
    4. [2,3,1] is proved under four premises (four_premises_give_231): the
       first number is 2, the second is the least that is at least 2 and
       is not 2, the third is 1, the depth is 3.  The first and the third
       numbers are premises; the proved part is the second number.  The
       minimality premise and the depth premise are both needed (item 3).
    5. gauge_map_is_arithmetic_not_derivation: the map to groups is the
       count n*n - 1 with a separate constant for U(1).  N roles -> SU(N)
       is a posit.
    PRICE: all 14 statements are closed under the global context. *)
