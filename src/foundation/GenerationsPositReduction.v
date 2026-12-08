(** * GenerationsPositReduction.v — closing weakness #1 for "exactly 3 generations": the genuine
      COUNT (>=3 for CP) is free, and the "exactly" is reduced to ONE named posit (L4-minimality),
      which is recorded in a ledger and shown to be needed.

    Companion to GaugePositReduction.v.  The Part-C audit found: GenerationsFromL4.v proves the
    LOWER bound >=3 (a genuine count: CP violation needs >=3 generations) but the UPPER bound
    "exactly 3" lives in a COMMENT ("L4: no sufficient reason for a 4th generation") — `L4_stops_at_3`
    only proves the FACTS (n_cp_phases 3 < n_cp_phases 4), not the inference.  Honest subtlety: a 4th
    generation is NOT forbidden by the count (n_cp_phases 4 = 3 > 0 still has CP); stopping at 3 rests
    on L4-minimality + observation.

    This file CLOSES it the same way as the gauge group (closing ≠ zeroing; grounded_needs_posit):
      (1) >=3 for CP is a GENUINE COUNT (`generations_lower_bound`) — no posit beyond the framework;
      (2) L4-minimality is made an EXPLICIT NAMED principle: the generation count is the MINIMUM
          achieving the qualitative feature (CP violation);
      (3) ★ "exactly 3" becomes a UNIQUENESS theorem (`generations_unique`): the minimum achieving CP
          is uniquely 3 — proved from the named L4-minimality posit, not asserted in a comment;
      (4) the posit is RECORDED: a ledger written by hand, whose leaves `exactly_costs_one_more_posit`
          counts (2 = 1 + 1); that the premise cannot be dropped: `minimality_premise_is_needed`.

    Net: ">=3 for CP" is genuine and free; "exactly 3" is the unique minimum-achieving-CP, riding on
    exactly one explicit named posit (L4-minimality) over the framework floor — counted, not hidden.

    Elements: n_cp_phases / has_cp_violation; the unique generation count 3; the counted posit cost
    Roles:    L4-minimality = the one named posit "exactly 3" rides on; >=3 = genuine count; LEP = Indep
    Rules:    >=3 is forced by the CP-phase count (no posit); exactly 3 = the unique minimum achieving
              CP, given L4-minimality; the upper bound costs exactly +1 named posit

    ============ E/R/R разбор ============
      Rules (L5): ≥3 — генуинный счёт (без постулата); «ровно 3» = уникальный минимум, достигающий CP,
                  при названном L4-min; верхняя граница стоит ровно +1 названный постулат.
      Roles (L4): L4-минимальность = один названный постулат «ровно»; ≥3 = счёт; LEP = Indep.
      Elements  : n_cp_phases/has_cp_violation; `generations_unique`; счёт постулата (+1).
    ДИАГНОСТИКА (P4): 4-е поколение НЕ запрещено счётом; «ровно» = только L4-минимальность (+набл.).
    Закрытие ≠ обнуление: нижняя граница бесплатна, «ровно» стоит ТОЧНО один названный постулат —
    явный и записанный в ведомость. Что без него «ровно» не держится — minimality_premise_is_needed.

    STATUS: 12 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: June 2026
*)

From Stdlib Require Import Arith Lia.
From ToS Require Import foundation.GaugePositReduction.  (* reuse is_minimal, Just, grounded, n_posits *)

(* Replicated from foundation/GenerationsFromL4.v to avoid the core-chain stale .vo. *)
Definition n_cp_phases (n_gen : nat) : nat := (n_gen - 1) * (n_gen - 2) / 2.
Definition has_cp_violation (n_gen : nat) : bool := Nat.ltb 0 (n_cp_phases n_gen).

(* ===================================================================== *)
(*  The genuine COUNT: >= 3 generations for CP (no posit)                  *)
(* ===================================================================== *)

Lemma cp_2_false : has_cp_violation 2 = false.
Proof. reflexivity. Qed.

Lemma cp_3_true : has_cp_violation 3 = true.
Proof. reflexivity. Qed.

Lemma no_cp_below_3 : forall n, n <= 2 -> has_cp_violation n = false.
Proof. intros n Hn. destruct n as [|[|[|n']]]; try reflexivity; lia. Qed.

(** ★ The genuine count: CP violation forces >= 3 generations.  This is a forced combinatorial fact
    (no posit beyond the framework) — the honest first-principles part. *)
Lemma generations_lower_bound : forall n, has_cp_violation n = true -> 3 <= n.
Proof.
  intros n Hn. destruct (le_lt_dec n 2) as [Hc|Hc].
  - rewrite (no_cp_below_3 n Hc) in Hn. discriminate.
  - lia.
Qed.

(* ===================================================================== *)
(*  L4-minimality named; "exactly 3" as a UNIQUENESS theorem               *)
(* ===================================================================== *)

(** L4-minimality (named): the generation count is the MINIMUM achieving the qualitative feature
    (CP violation).  (This is the "stop at the minimum sufficient" step, now a precise principle.) *)
Definition L4_minimal_generations (gen : nat) : Prop :=
  is_minimal gen (fun m => has_cp_violation m = true).

(** ★ "exactly 3": the minimum generation count achieving CP violation is UNIQUELY 3 — proved from
    the named L4-minimality posit (was a comment in GenerationsFromL4.v). *)
Theorem generations_unique (gen : nat) :
  L4_minimal_generations gen -> gen = 3.
Proof.
  intros H. unfold L4_minimal_generations, is_minimal in H. destruct H as [HP Hmin].
  assert (Hle : gen <= 3) by (apply Hmin; exact cp_3_true).
  assert (Hge : 3 <= gen).
  { destruct (le_lt_dec gen 2) as [Hc|Hc].
    - rewrite (no_cp_below_3 gen Hc) in HP. discriminate.
    - lia. }
  lia.
Qed.

(** The actual generation count 3 IS the L4-minimal one (witness). *)
Lemma three_is_L4_minimal : L4_minimal_generations 3.
Proof.
  unfold L4_minimal_generations, is_minimal. split.
  - exact cp_3_true.
  - intros m Hm. destruct (le_lt_dec m 2) as [Hc|Hc].
    + rewrite (no_cp_below_3 m Hc) in Hm. discriminate.
    + lia.
Qed.

(* ===================================================================== *)
(*  The posit ledger of "exactly" (written by hand; its leaves counted)    *)
(* ===================================================================== *)

(* The bare count ">=3" grounds on the framework alone; "exactly 3" adds the L4-minimality posit. *)
Definition framework_posit : Just := Posit.
Definition L4min_posit : Just := Posit.

Definition count_just    : Just := framework_posit.                  (* >=3 : a pure count *)
Definition exactly3_just : Just := Derived framework_posit L4min_posit. (* exactly 3 : + L4-min *)

Lemma count_one_posit : n_posits count_just = 1.
Proof. reflexivity. Qed.

Lemma exactly3_two_posits : n_posits exactly3_just = 2.
Proof. reflexivity. Qed.

(** ★ The ledger of "exactly 3" has one leaf more than the ledger of the bare count ">=3": both
    trees are written by hand above, and the lemma counts their leaves (2 = 1 + 1). *)
Lemma exactly_costs_one_more_posit :
  n_posits exactly3_just = S (n_posits count_just).
Proof. reflexivity. Qed.

(* ===================================================================== *)
(*  Capstone: weakness #1 closed for the generation count                  *)
(* ===================================================================== *)

(** The posit reduction for "exactly 3 generations":
      (count)     CP violation forces >= 3 generations — genuine, no posit (generations_lower_bound);
      (unique)    the minimum achieving CP is uniquely 3 — proved from L4-minimality (was a comment);
      (witness)   3 is the L4-minimal generation count;
      (cost)      the hand-written ledger of "exactly 3" has one leaf more than that of the count.
    ">=3" is genuine and free; "exactly 3" rides on exactly one explicit, counted named posit. *)
Theorem generations_posit_reduction :
  (forall n, has_cp_violation n = true -> 3 <= n)
  /\ (forall gen, L4_minimal_generations gen -> gen = 3)
  /\ L4_minimal_generations 3
  /\ (n_posits exactly3_just = S (n_posits count_just)).
Proof.
  split; [ exact generations_lower_bound | ].
  split; [ exact generations_unique | ].
  split; [ exact three_is_L4_minimal | ].
  exact exactly_costs_one_more_posit.
Qed.

(* ===================================================================== *)
(*  The premise of minimality cannot be dropped                          *)
(* ===================================================================== *)

Lemma cp_4_true : has_cp_violation 4 = true.
Proof. reflexivity. Qed.

(** (December 2026.)  With the premise the number is 3 (generations_unique); without it the
    conclusion fails: four generations have CP violation too.  This is a statement about the
    theorem itself, whereas the ledger above is a record written by hand. *)
Theorem minimality_premise_is_needed :
  (forall gen, L4_minimal_generations gen -> gen = 3) /\
  ~ (forall gen, has_cp_violation gen = true -> gen = 3).
Proof.
  split.
  - exact generations_unique.
  - intro H. pose proof (H 4 cp_4_true) as H4. discriminate H4.
Qed.

(* ===================================================================== *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                    *)
(* ===================================================================== *)

(** (The notes stand at the end so that the lines above keep their numbers.)

    1. The statements of content: generations_lower_bound (CP violation needs at least 3
       generations), generations_unique (the least number with CP violation is 3) and
       three_is_L4_minimal (3 is that least number).  L4-minimality enters as a premise, defined
       as the least element of a set (is_minimal, GaugePositReduction.v).  That the law L4 says
       this is the reading of the header; no formula derives the premise from the law.

    2. count_just and exactly3_just are two trees written by hand; count_one_posit,
       exactly3_two_posits and exactly_costs_one_more_posit count their leaves (1, 2,
       2 = 1 + 1).  No relation ties a tree to the statement it stands for, and framework_posit
       and L4min_posit are one and the same term Posit.  So the ledger records the count of
       premises; it does not prove it.

    3. What is proved about the premise itself: minimality_premise_is_needed -- with it the
       number is 3, without it the conclusion fails (cp_4_true).

    4. The observed number of generations (LEP in the header) enters no formula.

    PRICE: all 12 statements are closed (no axioms). *)
