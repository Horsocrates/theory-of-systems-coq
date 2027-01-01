(** * AsymptoticFreedomBound.v — AF: generations bounded from above, N_c from below
    Elements: af_condition, N_strong_is_3, af generation bounds
    Roles:    β₀ > 0 exactly when 11·N_c > 2·N_f (beta_0_pos_iff_af) → bounds N_c from below
    Rules:    at 3 generations AF holds exactly for N_c ≥ 2 (af_three_gen_iff); N = 3: the closing note
    Status:   Foundation File 20 of 22; what the formulas hold: the closing note at the end of the file
    STATUS: 19 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith.
From Stdlib Require Import Lia.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

(** Replicated from ProcessDimTransmutation (removed on 2027-01-01) to avoid stale .vo dependency *)
Definition pi_approx : Q := 22 # 7.

Definition beta_0 (N_c N_f : nat) : Q :=
  (11 * inject_Z (Z.of_nat N_c) - 2 * inject_Z (Z.of_nat N_f))
  / (12 * pi_approx).

Lemma beta_0_su3 : beta_0 3%nat 6%nat == 49 # 88.
Proof. unfold beta_0, pi_approx. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  ASYMPTOTIC FREEDOM CONDITION                                       *)
(* ================================================================== *)

(** ★ β₀(N_c, N_f) = (11·N_c − 2·N_f) / (12π) > 0
    AF requires β₀ > 0 → 11·N_c > 2·N_f

    For [N, 2, 1] gauge group with n_gen generations:
    Each generation has 2 quark flavors (up-type + down-type)
    n_f = 2 × n_gen (Dirac fermions in fundamental of SU(N))
    AF condition: 11·N_c > 2·n_f = 4·n_gen *)

Definition af_condition (N_c n_gen : nat) : Prop :=
  (4 * n_gen < 11 * N_c)%nat.

(* ================================================================== *)
(*  SU(3) WITH 3 GENERATIONS: AF ✓                                     *)
(* ================================================================== *)

Lemma af_su3_3gen : af_condition 3 3.
Proof. unfold af_condition. lia. Qed.

Lemma af_su2_3gen : af_condition 2 3.
Proof. unfold af_condition. lia. Qed.

(** Any N_c ≥ 2 with 3 generations is AF *)
Lemma af_any_N_3gen : forall N_c,
  (2 <= N_c)%nat -> af_condition N_c 3.
Proof. unfold af_condition. intros. lia. Qed.

(** Larger N_c → AF easier (more room) *)
Lemma af_monotone_Nc : forall N_c1 N_c2 n_gen,
  (N_c1 <= N_c2)%nat -> af_condition N_c1 n_gen -> af_condition N_c2 n_gen.
Proof. unfold af_condition. intros. lia. Qed.

(* ================================================================== *)
(*  GENERATION BOUNDS                                                   *)
(* ================================================================== *)

(** ★ AF FAILS at large n_gen for small N_c *)
Lemma af_su3_bound : af_condition 3 8.
Proof. unfold af_condition. lia. Qed.

Lemma af_su3_fails_9 : ~ af_condition 3 9.
Proof. unfold af_condition. lia. Qed.
(* SU(3) loses AF at 9 generations *)

(** SU(2) generation bound *)
Lemma af_su2_bound : af_condition 2 5.
Proof. unfold af_condition. lia. Qed.

Lemma af_su2_fails_6 : ~ af_condition 2 6.
Proof. unfold af_condition. lia. Qed.
(* SU(2) loses AF at 6 generations *)

(** Maximum generations for N_c = 3: 8 *)
Theorem max_gen_su3 :
  af_condition 3 8 /\ ~ af_condition 3 9.
Proof.
  split.
  - exact af_su3_bound.
  - exact af_su3_fails_9.
Qed.

(** Maximum generations for N_c = 2: 5 *)
Theorem max_gen_su2 :
  af_condition 2 5 /\ ~ af_condition 2 6.
Proof.
  split.
  - exact af_su2_bound.
  - exact af_su2_fails_6.
Qed.

(* ================================================================== *)
(*  WHY N = 3 (MINIMALITY)                                             *)
(* ================================================================== *)

(** ★ N = 3: minimum non-binary (from nested distinction: the threshold > 2 is a premise here)
    N = 4: also AF, but L4 says no reason for larger
    N = 3: sufficient for confinement + AF
    L4 stops at 3 = minimum sufficient (the reading; AF itself admits 2, 4, 5: above and below) *)

(** N_c = 3 is the minimum value > 2 *)
Lemma three_is_min_nonbinary :
  (3 > 2)%nat /\ forall N, (N > 2)%nat -> (3 <= N)%nat.
Proof.
  split.
  - lia.
  - intros. lia.
Qed.

(** N_c = 3 with 3 gen satisfies AF *)
Theorem N_strong_is_3 :
  af_condition 3 3 /\
  (3 > 2)%nat /\
  0 < beta_0 3%nat 6%nat.
Proof.
  split; [|split].
  - exact af_su3_3gen.
  - lia.
  - rewrite beta_0_su3. unfold Qlt. simpl. lia.
Qed.

(* ================================================================== *)
(*  AF FOR LARGER N_c                                                   *)
(* ================================================================== *)

(** N_c = 4 also works (but is not minimal) *)
Lemma af_su4_3gen : af_condition 4 3.
Proof. unfold af_condition. lia. Qed.

(** N_c = 5 also works *)
Lemma af_su5_3gen : af_condition 5 3.
Proof. unfold af_condition. lia. Qed.

(** ★ All N_c ≥ 3 with 3 gen are AF — but L4 picks minimum (the reading; not in the formula) *)
Theorem af_all_above_3 : forall N_c,
  (3 <= N_c)%nat -> af_condition N_c 3.
Proof.
  unfold af_condition. intros. lia.
Qed.

(* ================================================================== *)
(*  SUMMARY                                                            *)
(* ================================================================== *)

Theorem af_summary :
  (* SU(3) with 3 gen is AF *)
  af_condition 3 3 /\
  (* β₀ > 0 *)
  0 < beta_0 3%nat 6%nat /\
  (* 3 is greater than 2 *)
  (3 > 2)%nat /\
  (* SU(3) can have up to 8 gen *)
  af_condition 3 8 /\
  ~ af_condition 3 9.
Proof.
  split; [|split; [|split; [|split]]].
  - exact af_su3_3gen.
  - rewrite beta_0_su3. unfold Qlt. simpl. lia.
  - lia.
  - exact af_su3_bound.
  - exact af_su3_fails_9.
Qed.

Definition af_theorem_count := 19%nat.

(* ================================================================== *)
(*  THE LINK TO BETA_0; WHAT THE CONDITION HOLDS AT THREE GENERATIONS *)
(* ================================================================== *)

(** (December 2026.)  beta_0 and af_condition are defined separately
    above.  This statement links them: with two quark flavours per
    generation, beta_0 is positive exactly when the condition
    holds. *)
Theorem beta_0_pos_iff_af : forall N_c n_gen : nat,
  0 < beta_0 N_c (2 * n_gen)%nat <-> af_condition N_c n_gen.
Proof.
  intros N_c n_gen. unfold beta_0, af_condition, pi_approx.
  set (a := 11 * inject_Z (Z.of_nat N_c) - 2 * inject_Z (Z.of_nat (2 * n_gen))).
  assert (Hden : 0 < 12 * (22 # 7)) by (rewrite Qlt_alt; reflexivity).
  assert (Ha : 0 < a <-> (4 * n_gen < 11 * N_c)%nat).
  { assert (E : a == inject_Z (11 * Z.of_nat N_c - 2 * Z.of_nat (2 * n_gen))).
    { unfold a, Qeq, inject_Z, Qminus, Qplus, Qopp, Qmult. simpl. lia. }
    rewrite E. rewrite <- (Zlt_Qlt 0). lia. }
  rewrite <- Ha. split.
  - intro H.
    assert (Hm : a == (a / (12 * (22 # 7))) * (12 * (22 # 7))) by field.
    rewrite Hm. apply Qmult_lt_0_compat; assumption.
  - intro H. unfold Qdiv. apply Qmult_lt_0_compat; [ exact H | ].
    apply Qinv_lt_0_compat. exact Hden.
Qed.

(** At three generations the condition holds exactly for N_c >= 2:
    it excludes 0 and 1 and selects no number among 2, 3, 4, ... *)
Theorem af_three_gen_iff : forall N_c : nat,
  af_condition N_c 3 <-> (2 <= N_c)%nat.
Proof. unfold af_condition. intro N_c. split; intro H; lia. Qed.

(* ================================================================== *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                 *)
(* ================================================================== *)

(** (The notes stand at the end so that the lines above keep their
    numbers.)

    1. af_condition N_c n_gen is the inequality 4 * n_gen < 11 * N_c.
       What it bounds: for a fixed N_c, the number of generations from
       above (max_gen_su3: 8 for N_c = 3; max_gen_su2: 5 for
       N_c = 2); for three generations, N_c from below
       (af_three_gen_iff: N_c >= 2).

    2. The condition does not select N_c = 3: af_su2_3gen,
       af_su4_3gen, af_su5_3gen, af_any_N_3gen.  N_strong_is_3 is a
       name; its formula holds three facts about the number 3 (the
       condition at (3, 3), 3 > 2, beta_0 3 6 > 0).

    3. three_is_min_nonbinary is a fact about natural numbers: 3 is
       the least number greater than 2.  The threshold (greater than
       2: the binary is not repeated) and the choice of the least (L4
       read as minimality) are premises.  As named premises they stand
       in GaugePositReduction.v (no_repeat_binary, L4_minimal_level1),
       and under them the number is 3 (min_level1_is_3).  Nested
       distinction, confinement and L4 enter no formula of this file.

    4. beta_0 uses pi = 22/7 (pi_approx); the sign of beta_0 does not
       depend on this value.
       The link between beta_0 and the condition: beta_0_pos_iff_af.

    PRICE: all 19 statements are closed (no axioms). *)
