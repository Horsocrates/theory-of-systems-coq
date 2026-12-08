(** * NontrivialDepth.v -- SU(1) is trivial, therefore N₁ > 1 required
    Elements: su_generators, nontrivial_group, depth constraints
    Roles:    Formalize why [3,2,1] needs N₁ ≥ 2 (SU(1) = trivial)
    Rules:    SU(N) has N²-1 generators; N=1 gives 0 = trivial
    Status:   Foundation
    STATUS: 16 Qed, 0 Admitted, 0 new axioms; what the formulas hold: the closing note at the end
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Lia ZArith.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

(* ================================================================== *)
(*  SU(N) GENERATOR COUNT                                              *)
(* ================================================================== *)

(** SU(N) has N²-1 generators.
    SU(1): 0 generators = trivial group = {identity}.
    A distinction producing 0 generators adds NO structure.
    The reading of L4 (a posit): a distinction without sufficient reason = no distinction. *)

Definition su_generators (N : nat) : nat := (N * N - 1)%nat.

Lemma su1_trivial : su_generators 1 = 0%nat.
Proof. reflexivity. Qed.

Lemma su2_nontrivial : su_generators 2 = 3%nat.
Proof. reflexivity. Qed.

Lemma su3_nontrivial : su_generators 3 = 8%nat.
Proof. reflexivity. Qed.

Lemma su4_generators : su_generators 4 = 15%nat.
Proof. reflexivity. Qed.

Lemma su5_generators : su_generators 5 = 24%nat.
Proof. reflexivity. Qed.

(* ================================================================== *)
(*  NONTRIVIALITY                                                      *)
(* ================================================================== *)

(** A gauge group is nontrivial iff it has at least 1 generator *)
Definition nontrivial_group (N : nat) : Prop :=
  (1 <= su_generators N)%nat.

Theorem su1_not_nontrivial : ~ nontrivial_group 1.
Proof. unfold nontrivial_group, su_generators. simpl. lia. Qed.

Theorem su2_is_nontrivial : nontrivial_group 2.
Proof. unfold nontrivial_group, su_generators. simpl. lia. Qed.

Theorem su3_is_nontrivial : nontrivial_group 3.
Proof. unfold nontrivial_group, su_generators. simpl. lia. Qed.

(** Nontrivial requires N ≥ 2 *)
Theorem nontrivial_at_least_2 : forall N,
  nontrivial_group N -> (2 <= N)%nat.
Proof.
  intros N H. unfold nontrivial_group, su_generators in H.
  destruct N as [|[|N']]; simpl in H; lia.
Qed.

(* ================================================================== *)
(*  DEPTH CONSTRAINTS FROM NONTRIVIALITY                               *)
(* ================================================================== *)

(** Depth 1: N₀ = 2 (binary distinction: two sides; here the constant depth1_N0)
    Depth 2: N₁ must be nontrivial → N₁ ≥ 2
             N₁ ≠ N₀ = 2 (no repetition of the count: a posit) → N₁ ≥ 3
             the least is taken (the reading of L4: a posit): N₁ = 3
    Depth 3: N₂ ∈ {1, 4, 5, ...} (not 2 or 3, already used)
             the least is taken: N₂ = 1 (terminal; nontriviality is not asked here: a posit)
    Depth 4: Would need N₃ ∉ {1,2,3} → N₃ ≥ 4
             The stop at depth 3 is a posit (the anomaly argument has no formula in this file) *)

Definition depth1_N0 : nat := 2%nat.
Definition depth2_min_N1 : nat := 3%nat.
Definition depth3_min_N2 : nat := 1%nat.
Definition depth4_minimum_N3 : nat := 4%nat.

Theorem depth2_forced :
  (* N₁ ≥ 2 from nontriviality *)
  nontrivial_group depth2_min_N1 /\
  (* N₁ ≠ 2 because N₀ = 2 already *)
  depth2_min_N1 <> depth1_N0 /\
  (* the constant is 3 (3 = 3); the least: three_is_the_least_nontrivial_other_than_two *)
  depth2_min_N1 = 3%nat.
Proof.
  unfold depth2_min_N1, depth1_N0.
  split; [|split].
  - unfold nontrivial_group, su_generators. simpl. lia.
  - lia.
  - reflexivity.
Qed.

Theorem depth3_terminal :
  (* N₂ = 1 is terminal (SU(1) = trivial) *)
  ~ nontrivial_group depth3_min_N2 /\
  (* N₂ ∉ {2, 3} (already used) *)
  depth3_min_N2 <> depth1_N0 /\
  depth3_min_N2 <> depth2_min_N1.
Proof.
  unfold depth3_min_N2, depth1_N0, depth2_min_N1.
  split; [|split].
  - unfold nontrivial_group, su_generators. simpl. lia.
  - lia.
  - lia.
Qed.

Theorem depth4_wasteful :
  (* the constant is 4 (4 = 4), other than 1, 2, 3; the word wasteful has no formula *)
  depth4_minimum_N3 = 4%nat /\
  depth4_minimum_N3 <> depth3_min_N2 /\
  depth4_minimum_N3 <> depth1_N0 /\
  depth4_minimum_N3 <> depth2_min_N1 /\
  (* Total from [3,2,1] with SU(1) = 0: 8+3+0 = 11 (the neighbour files take 1 for U(1): 12) *)
  (su_generators 3 + su_generators 2 + su_generators 1 = 11)%nat.
Proof.
  unfold depth4_minimum_N3, depth3_min_N2, depth1_N0, depth2_min_N1.
  repeat split; try reflexivity; try lia.
Qed.

(* ================================================================== *)
(*  SYNTHESIS                                                          *)
(* ================================================================== *)

(** The argument in words (the posits are marked):
    Depth 1: N₀ = 2 (binary: two sides of a distinction)
    Depth 2: N₁ ≥ 2 (nontrivial), N₁ ≠ 2 (no repeat: a posit) → N₁ ≥ 3; the least (a posit): N₁ = 3
    Depth 3: N₂ ∈ {1, 4, 5, ...}; the least: N₂ = 1 (terminal)
    Depth 4: would need N₃ ≥ 4; the stop at depth 3 is a posit.

    FORMALIZED: nontrivial is exactly N ≥ 2; 3 is the least nontrivial count other than 2 (the end) *)

Theorem nontrivial_forces_321 :
  su_generators 1 = 0%nat /\
  nontrivial_group 2 /\
  nontrivial_group 3 /\
  ~ nontrivial_group 1 /\
  (su_generators 3 + su_generators 2 + su_generators 1 = 11)%nat.
Proof.
  split; [|split; [|split; [|split]]].
  - exact su1_trivial.
  - exact su2_is_nontrivial.
  - exact su3_is_nontrivial.
  - exact su1_not_nontrivial.
  - reflexivity.
Qed.

(* ================================================================== *)
(*  WHAT NONTRIVIALITY GIVES, AND WHERE THE LEAST IS A PREMISE        *)
(* ================================================================== *)

(** (December 2026.)  Nontrivial is exactly: at least two. *)
Theorem nontrivial_iff_at_least_2 : forall N,
  nontrivial_group N <-> (2 <= N)%nat.
Proof.
  intro N. split; [ apply nontrivial_at_least_2 | ].
  intro H. unfold nontrivial_group, su_generators.
  destruct N as [|[|N']]; [ lia | lia | simpl; lia ].
Qed.

(** Three is the least nontrivial count other than the count of the first
    level: the minimality that the words above depth2_forced name. *)
Theorem three_is_the_least_nontrivial_other_than_two :
  nontrivial_group 3 /\ 3%nat <> depth1_N0 /\
  (forall N, nontrivial_group N -> N <> depth1_N0 -> (3 <= N)%nat).
Proof.
  split; [ exact su3_is_nontrivial | split; [ unfold depth1_N0; lia | ] ].
  intros N HN Hne. apply nontrivial_at_least_2 in HN.
  unfold depth1_N0 in Hne. lia.
Qed.

(** Four passes the same two conditions.  Exactly three needs one more
    premise: the least is taken. *)
Theorem four_passes_the_same_two_conditions :
  nontrivial_group 4 /\ 4%nat <> depth1_N0 /\ 4%nat <> depth2_min_N1.
Proof.
  unfold depth1_N0, depth2_min_N1.
  split; [ apply nontrivial_iff_at_least_2; lia | split; lia ].
Qed.

(* ================================================================== *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                 *)
(* ================================================================== *)

(** (Audit of foundation, step 38, December 2026.)
    1. su_generators N is the count N*N - 1; the groups are not in the
       file.  nontrivial_group N is: at least one generator.
       It is exactly N >= 2 (nontrivial_iff_at_least_2).
    2. depth1_N0, depth2_min_N1, depth3_min_N2, depth4_minimum_N3 are the
       constants 2, 3, 1, 4.  depth2_forced, depth3_terminal and
       depth4_wasteful check these constants (3 = 3 and 4 = 4 are among
       the conjuncts).
       The minimality named there is
       three_is_the_least_nontrivial_other_than_two.
    3. Exactly three at the second level stands on three premises: a
       nontrivial count; a count other than that of the first level (a
       posit about counts); the least is taken (the reading of L4: a
       posit).
       Without the third, four passes
       (four_passes_the_same_two_conditions).
       The laws L1 and L4 are not in the formulas: the file imports the
       standard library only.
    4. At the third level the count 1 is taken, and 1 is not nontrivial
       (depth3_terminal).  Why nontriviality is asked at the second level
       and not at the third has no formula here: a posit (the reflexive
       terminal level).  The stop at depth three is a posit as well.
    5. The total here is 11 = 8 + 3 + 0 (SU(1) gives 0).
       NestedDistinction.v, DistinctionRepetition.v and
       GaugePositReduction.v take the separate count 1 for U(1) and get 12.
    6. nontrivial_forces_321 is five closed computations; its name is a
       label.
    PRICE: all 16 statements are closed under the global context. *)
