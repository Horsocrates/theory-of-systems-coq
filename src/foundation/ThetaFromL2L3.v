(** * ThetaFromL2L3.v — θ=1 from two premises: the exact round trip (L2+L3 as read) and θ>0
    Elements: connection strength θ, round trip, binary partition
    Roles:    L2 (exclusive) + L3 (exhaustive) → partition complete
              → round trip exact → θ²=1 → θ=1   (up to exactness: the reading; from it on: proved)
    Rules:    If connection = θ·i, then (θi)² = -θ²I.
              L2+L3 are read as requiring (θi)² = -I (exact negation): a premise of the theorems.
              Therefore θ² = 1. With θ>0: θ = 1.
    STATUS:   15 Qed, 0 Admitted, 0 new axioms; what the formulas hold: the closing note at the end
    Author:   Horsocrates | Date: March 2026

    ★★★★★ THIS IS THE MISSING LINK ★★★★★

    Previously: θ=1 was treated as a postulate ("binary distinction
    has unit strength"). Critics correctly noted this was philosophical.

    NOW: θ=1 follows by a theorem from two premises: the round trip is exact, and θ>0.

    CHAIN:
      L2: ¬(A ∧ ¬A)  — sides don't overlap
      L3: A ∨ ¬A      — no gap between sides
      TOGETHER: distinction = COMPLETE BINARY PARTITION

      Connection i: maps A-side to ¬A-side and back.
      Round trip: A → ¬A → A = negation² = identity (up to sign).

      L2+L3 REQUIRE: round trip is EXACT.  (The reading; in the formulas it is a premise.)
      Not "almost returned." Not "returned to 90%."
      EXACT. Because partition is COMPLETE (L3) and EXCLUSIVE (L2).

      If connection has strength θ: c = θ·i.
      Round trip: c² = (θi)² = θ²·i² = -θ²·I.
      For EXACT return: c² = -I.
      Therefore: -θ²·I = -I → θ² = 1 → θ = 1.

      If θ ≠ 1: round trip INCOMPLETE.
      θ < 1: "didn't fully cross" → a gap between A and ¬A → excluded by L3: not a distinction.
      θ > 1: "overshot" → A and ¬A overlap → excluded by L2: not a distinction.

    CONSEQUENCE (as read): sin²θ_W = 3/13 given the bridge r = 3/10, which is an identification.
    It follows from:
      L2+L3 → θ=1 → κ=1/10 → r=3/10 → sin²θ_W = 3/13.
    In this file: the algebra of θ and the arithmetic; the status: SinThetaWDerivationStatus.v (removed on 2027-01-01).
*)

From Stdlib Require Import QArith Qabs Lia ZArith.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

(* ================================================================== *)
(*  i² = -I (arithmetic of the matrix; read: complete partition)       *)
(* ================================================================== *)

(** i_block as 2×2 real matrix [[0,-1],[1,0]] *)
Definition i_00 : Q := 0.
Definition i_01 : Q := -(1).
Definition i_10 : Q := 1.
Definition i_11 : Q := 0.

(** i² componentwise *)
Lemma i_sq_00 : i_00 * i_00 + i_01 * i_10 == -(1).
Proof. unfold i_00, i_01, i_10. ring. Qed.

Lemma i_sq_01 : i_00 * i_01 + i_01 * i_11 == 0.
Proof. unfold i_00, i_01, i_11. ring. Qed.

Lemma i_sq_10 : i_10 * i_00 + i_11 * i_10 == 0.
Proof. unfold i_10, i_00, i_11. ring. Qed.

Lemma i_sq_11 : i_10 * i_01 + i_11 * i_11 == -(1).
Proof. unfold i_10, i_01, i_11. ring. Qed.

(** i² = -I: round trip = exact negation *)
Theorem i_squared_is_neg_identity :
  i_00 * i_00 + i_01 * i_10 == -(1) /\
  i_00 * i_01 + i_01 * i_11 == 0 /\
  i_10 * i_00 + i_11 * i_10 == 0 /\
  i_10 * i_01 + i_11 * i_11 == -(1).
Proof.
  split; [exact i_sq_00 |
  split; [exact i_sq_01 |
  split; [exact i_sq_10 |
  exact i_sq_11]]].
Qed.

(* ================================================================== *)
(*  θ·i: scaled connection                                             *)
(* ================================================================== *)

(** (θi)² = θ²·i² = -θ²·I *)
(** Diagonal entry: (θi)²_{00} = θ²·(i²_{00}) = -θ² *)

Lemma scaled_sq_00 : forall theta,
  (theta * i_00) * (theta * i_00) + (theta * i_01) * (theta * i_10)
  == -(theta * theta).
Proof. intros. unfold i_00, i_01, i_10. ring. Qed.

Lemma scaled_sq_11 : forall theta,
  (theta * i_10) * (theta * i_01) + (theta * i_11) * (theta * i_11)
  == -(theta * theta).
Proof. intros. unfold i_10, i_01, i_11. ring. Qed.

(* ================================================================== *)
(*  ★★★★★ THE THEOREM: exact round trip and θ>0 → θ=1                 *)
(* ================================================================== *)

(** L2+L3 are read as requiring: round trip = exact negation (the premise below).
    (θi)² = -I means -θ²·I = -I, so θ² = 1. *)

Theorem theta_squared_is_one : forall theta : Q,
  (* Round trip condition: (θi)²_{00} = -1 *)
  -(theta * theta) == -(1) ->
  theta * theta == 1.
Proof. intros theta H. lra. Qed.

(** With positive orientation: θ = 1.
    Proof: θ>0, θ²=1. Assume θ≠1. Then θ²≠1. Contradiction. *)
Theorem theta_is_one : forall theta : Q,
  theta > 0 ->
  theta * theta == 1 ->
  theta == 1.
Proof.
  intros theta Hpos Hsq.
  (* We use: θ² = 1 and θ > 0 *)
  (* Key: (θ-1)² = θ² - 2θ + 1 = 1 - 2θ + 1 = 2 - 2θ = 2(1-θ) *)
  (* Also: (θ-1)² ≥ 0. So 2(1-θ) ≥ 0 → θ ≤ 1. *)
  (* And:  θ² = 1 with θ > 0 → θ ≥ 1 (if θ < 1 then θ² < θ·1 = θ < 1). *)
  (* Wait — that requires Qmult again. *)
  (* SIMPLEST: θ² = 1 → (θ-1)² = 2-2θ. Also (θ-1)² ≥ 0. So θ ≤ 1. *)
  (* Similarly: 1/θ > 0 and (1/θ)·θ² = θ. So θ = 1/θ · 1 = 1/θ. *)
  (* Hmm. Let me just use the algebraic identity directly. *)
  (* (θ-1)² = θ²-2θ+1 = 1-2θ+1 = 2(1-θ). Since (θ-1)²≥0: 1-θ≥0 → θ≤1. *)
  assert (H1 : (theta - 1) * (theta - 1) == 2 * (1 - theta)).
  { setoid_replace ((theta-1)*(theta-1)) with (theta*theta - 2*theta + 1) by ring.
    lra. }
  (* (θ-1)² ≥ 0 always *)
  assert (H2 : 0 <= 2 * (1 - theta)).
  { rewrite <- H1.
    setoid_replace 0 with (0 * 0) by ring.
    (* 0*0 ≤ (θ-1)*(θ-1): need squares nonneg *)
    (* For Q: a*a ≥ 0. Standard but needs case split. *)
    destruct (Qlt_le_dec (theta - 1) 0).
    - setoid_replace ((theta-1)*(theta-1)) with ((-(theta-1))*(-(theta-1))) by ring.
      apply Qmult_le_0_compat; lra.
    - apply Qmult_le_0_compat; lra. }
  (* From H2: 1 - θ ≥ 0, so θ ≤ 1 *)
  assert (Hle1 : theta <= 1) by lra.
  (* Now symmetry: (1-θ)² = 1-2θ+θ² = 1-2θ+1 = 2(1-θ). Same! *)
  (* And (1/θ-1)²... no, simpler: from θ²=1 and θ≤1 and θ>0: *)
  (* θ·(1-θ) = θ-θ² = θ-1. But θ-1 ≤ 0 and θ > 0, so 1-θ ≤ 0... *)
  (* Wait: θ ≤ 1 means 1-θ ≥ 0. And θ > 0. So θ·(1-θ) ≥ 0. *)
  (* But θ·(1-θ) = θ - θ² = θ - 1 (by Hsq). And θ-1 ≤ 0. *)
  (* So: θ - 1 ≥ 0 (from θ(1-θ)≥0 = θ-1) AND θ-1 ≤ 0. *)
  (* Therefore θ - 1 = 0, i.e., θ = 1. *)
  assert (H3 : theta - 1 >= 0).
  { (* θ(1-θ) ≥ 0 because θ>0 and 1-θ≥0. And θ(1-θ) = θ-θ² = θ-1. *)
    assert (Hprod : 0 <= theta * (1 - theta)).
    { apply Qmult_le_0_compat; lra. }
    setoid_replace (theta * (1 - theta)) with (theta - theta * theta) in Hprod by ring.
    lra. }
  lra.
Qed.

(** Combined: exact round trip and θ>0 give θ=1 (L2+L3 enter as the reading of the premise) *)
Theorem L2_L3_force_theta_one : forall theta : Q,
  theta > 0 ->
  (* premise (L2+L3 as read): round trip is exact negation *)
  -(theta * theta) == -(1) ->
  theta == 1.
Proof.
  intros theta Hpos Hround.
  apply theta_is_one.
  - exact Hpos.
  - exact (theta_squared_is_one theta Hround).
Qed.

(* ================================================================== *)
(*  WHAT θ ≠ 1 WOULD MEAN                                             *)
(* ================================================================== *)

(** θ < 1: the diagonal of the square stays above -1 (read: round trip incomplete, a gap) *)
Lemma theta_less_than_one_gap : forall theta,
  0 < theta -> theta < 1 ->
  -(theta * theta) > -(1).
Proof.
  intros theta Hpos Hlt.
  (* θ < 1 → θ(1-θ) > 0 → θ > θ² → θ² < θ < 1 *)
  assert (Hprod : 0 < theta * (1 - theta)).
  { apply Qmult_lt_0_compat; lra. }
  assert (Hsq : theta * theta < 1).
  { setoid_replace (theta * (1 - theta)) with (theta - theta * theta) in Hprod by ring. lra. }
  lra.
Qed.

(** θ > 1: the diagonal of the square falls below -1 (read: round trip overshoots, an overlap) *)
Lemma theta_greater_than_one_overlap : forall theta,
  theta > 1 ->
  -(theta * theta) < -(1).
Proof.
  intros theta Hgt.
  (* θ > 1 → θ(θ-1) > 0 → θ² > θ > 1 *)
  assert (Hprod : 0 < theta * (theta - 1)).
  { apply Qmult_lt_0_compat; lra. }
  assert (Hsq : theta * theta > 1).
  { setoid_replace (theta * (theta - 1)) with (theta * theta - theta) in Hprod by ring. lra. }
  lra.
Qed.

(* ================================================================== *)
(*  CONSEQUENCE: THE ARITHMETIC OF sin²θ_W GIVEN r = 3/10              *)
(* ================================================================== *)

(** The chain as read (the formula below: the θ-theorem and three numeric identities):
    L2+L3 → θ=1 → connection = i (unit strength)
    → κ = 1/D(D+1)/2 = 1/10 (unit normalization)
    → r = dim(SU(2))/n_metric = 3/10
    → sin²θ_W = r/(1+r) = 3/13 = 0.2308
    → matches observation 0.2312 to 0.2% *)

Theorem sin2_is_deductive :
  (* θ=1 from the exact round trip and θ>0 *)
  (forall theta, theta > 0 -> -(theta*theta) == -(1) -> theta == 1) /\
  (* 1/10 as a number (κ and D are not defined in this file) *)
  1 / 10 == 1 # 10 /\
  (* 3/10 as a number (r is not defined in this file) *)
  3 / 10 == 3 # 10 /\
  (* 0.3 / 1.3 = 3/13 *)
  (3#10) / (1 + (3#10)) == 3 # 13.
Proof.
  split; [| split; [| split]].
  - exact L2_L3_force_theta_one.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.

(* ================================================================== *)
(*  THE PREMISE TIED TO THE MATRIX; BOTH PREMISES ARE NEEDED          *)
(* ================================================================== *)

(** (December 2026.)  The premise of the theorems above, -(θ²) = -1,
    is here stated for the matrix itself: for positive θ the square of
    θ·i is exactly -I if and only if θ = 1.  (The lemmas scaled_sq_00
    and scaled_sq_11 enter a proof here for the first time.) *)
Theorem scaled_square_is_neg_identity_iff : forall theta : Q,
  theta > 0 ->
  ((theta * i_00) * (theta * i_00) + (theta * i_01) * (theta * i_10) == -(1) /\
   (theta * i_00) * (theta * i_01) + (theta * i_01) * (theta * i_11) == 0 /\
   (theta * i_10) * (theta * i_00) + (theta * i_11) * (theta * i_10) == 0 /\
   (theta * i_10) * (theta * i_01) + (theta * i_11) * (theta * i_11) == -(1))
  <-> theta == 1.
Proof.
  intros theta Hpos. split.
  - intros [H00 _]. apply L2_L3_force_theta_one; [ exact Hpos | ].
    rewrite <- (scaled_sq_00 theta). exact H00.
  - intro H1.
    assert (Hsq : theta * theta == 1).
    { setoid_replace (theta * theta) with (1 * 1) by (rewrite H1; reflexivity). ring. }
    split; [ rewrite (scaled_sq_00 theta); lra | ].
    split; [ unfold i_00, i_01, i_11; ring | ].
    split; [ unfold i_10, i_00, i_11; ring | ].
    rewrite (scaled_sq_11 theta). lra.
Qed.

(** The second premise, θ>0 (positive orientation), cannot be dropped:
    θ = -1 has the same exact round trip. *)
Theorem positive_orientation_is_needed :
  ~ (forall theta : Q, -(theta * theta) == -(1) -> theta == 1).
Proof.
  intro H. specialize (H (-(1))).
  assert (E : -(-(1) * -(1)) == -(1)) by ring.
  specialize (H E). discriminate H.
Qed.

(* ================================================================== *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                 *)
(* ================================================================== *)

(** (The notes stand at the end so that the lines above keep their
    numbers.)

    1. The file imports no file of the project.  The laws L2 and L3
       are objects of no formula here; they stand in the header as the
       reading of one premise: the round trip is exact, -(θ²) = -1.

    2. What is proved: θ>0 and θ² = 1 give θ = 1 (theta_is_one,
       L2_L3_force_theta_one).  L2_L3_force_theta_one is a name: its
       formula has two premises, the exact round trip and θ>0.  So the
       former postulate θ = 1 now stands as the premise θ² = 1 together
       with θ>0.
       For the matrix itself:
       scaled_square_is_neg_identity_iff.  That θ>0 cannot be
       dropped: positive_orientation_is_needed.

    3. i_squared_is_neg_identity is the arithmetic of one matrix
       written by hand, [[0,-1],[1,0]].  That it is the passage
       between the two sides of a distinction is the reading.

    4. theta_less_than_one_gap and theta_greater_than_one_overlap are
       inequalities about the square of a number.  Gap, overlap and
       the sides A and not-A are objects of no formula.

    5. sin2_is_deductive is a name.  Its formula has four independent
       conjuncts: the theorem about θ and three numeric identities
       (1/10, 3/10, 0.3/1.3 = 3/13).  θ does not enter the last
       three; κ, D, r and the angle are not defined in this file, and
       no conjunct is derived from another.  The status of the number
       3/13 (derived modulo one identification, the bridge r = 3/10):
       SinThetaWDerivationStatus.v (removed on 2027-01-01), WeinbergAngleDerivation.v.

    PRICE: all 15 statements are closed (no axioms). *)
