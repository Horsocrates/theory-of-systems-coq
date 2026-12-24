(** * PiFromDistinction.v — The two sides of a Distinction and the number 2
    Elements: distinction_sides, natural_exponent, binary_implies_quadratic
    Roles:    (intended) Distinction → 2 → L₂ norm → SO(2) → π; in the file: the 2
    Rules:    both numbers are 2 by definition; no geometry is derived (horizon)
    Status:   Stdlib
    STATUS: 8 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith ZArith Lia.
From ToS Require Import foundation.Distinction.

(* ================================================================== *)
(*  DISTINCTION IS BINARY                                              *)
(* ================================================================== *)

(** The number of sides, typed in as 2 (the record has positive and negative) *)
Definition distinction_sides : nat := 2.

(** The exponent, set equal to the number of sides by definition *)
Definition natural_exponent : nat := distinction_sides.

Lemma distinction_is_binary : distinction_sides = 2%nat.
Proof. reflexivity. Qed.

(** Binary → quadratic is an intended step: no distance is defined here,
    neither x² + y² = r² nor the L₂ norm is derived (horizon);
    the lemma says that the exponent is 2 *)
Lemma binary_implies_quadratic : natural_exponent = 2%nat.
Proof. reflexivity. Qed.

(* ================================================================== *)
(*  THE INTENDED CHAIN: BINARY → QUADRATIC → L₂ → SO(2) → π           *)
(* ================================================================== *)

(** Step 1: one of the two sides holds (field exhaustive) *)
Lemma step1_distinction_binary :
  forall D : Distinction, positive D \/ negative D.
Proof. intros D. exact (exhaustive D). Qed.

(** Step 2: the two definitions give the same number *)
Lemma step2_two_is_fundamental :
  distinction_sides = natural_exponent.
Proof. reflexivity. Qed.

(** Step 3 (known, not proved here): up to a factor, L₂ is the only norm on the
    plane preserved by all rotations. The rotation group in 2D is SO(2),
    parametrized by angle θ ∈ [0, 2π), and π is half of its period.
    The step from Distinction to rotations is open (horizon). *)

(** The intended chain: Distinction → 2 → x² + y² → SO(2) → π *)
Definition pi_from_distinction_chain : Prop :=
  distinction_sides = 2%nat /\
  natural_exponent = 2%nat /\
  (* intended, not stated: L₂ as the metric for two sides *)
  (* intended, not stated: SO(2) preserves L₂ *)
  (* intended, not stated: the period 2π *)
  (forall D : Distinction, ~ (positive D /\ negative D)).

Lemma chain_holds : pi_from_distinction_chain.
Proof.
  unfold pi_from_distinction_chain. repeat split.
  intro D. exact (exclusive D).
Qed.

(** The two sides do not hold together (field exclusive); no orthogonality here *)
Lemma exclusivity_gives_orthogonality :
  forall D : Distinction, ~ (positive D /\ negative D).
Proof. intros D. exact (exclusive D). Qed.

(** The same conjunction once more; the two premises are not used *)
Lemma orthogonal_l2_gives_circle :
  distinction_sides = 2%nat ->
  natural_exponent = 2%nat ->
  pi_from_distinction_chain.
Proof.
  intros H1 H2.
  unfold pi_from_distinction_chain.
  split; [exact H1 | split; [exact H2 | intro D; exact (exclusive D)]].
Qed.

(** SYNTHESIS *)
Theorem pi_from_distinction_synthesis :
  distinction_sides = 2%nat /\
  natural_exponent = 2%nat /\
  pi_from_distinction_chain /\
  (forall D : Distinction, positive D \/ negative D) /\
  (forall D : Distinction, ~ (positive D /\ negative D)).
Proof.
  split; [|split; [|split; [|split]]].
  - exact distinction_is_binary.
  - exact binary_implies_quadratic.
  - exact chain_holds.
  - exact step1_distinction_binary.
  - exact exclusivity_gives_orthogonality.
Qed.
