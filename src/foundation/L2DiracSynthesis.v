(** * L2DiracSynthesis.v — five computations read as the chain chirality → spin-1/2 → Dirac → lattice
    Elements: all chain links
    Roles:    each step is a computation of its own; no step is proved from the previous one
    Rules:    by the formulas: spin 1/2 iff dimension 2; four components iff d = 2 or d = 3
    STATUS:    12 Qed, 0 Admitted, 0 new axioms; what the formulas hold: the closing note at the end
    Author:   Horsocrates | Date: April 2026

    THE CHAIN AS A READING (the formulas: five computations):
    Step 1: L2 (non-contradiction) → chirality (unpaired charges)
            [ChiralityFromL2.v is not imported here; in this file step 1 is 1 < min_chiral_dim]
    Step 2: Chirality → doublet (minimum 2-component rep)
            [SpinFromChirality.v: chiral_needs_two; min_chiral_dim := 2 is written in]
    Step 3: Doublet → spin-1/2
            [SpinFromChirality.v: spin_2_is_half]
    Step 4: Spin-1/2 in d=3 → 4-component Dirac
            [DiracFromSpin.v: dirac_d3_is_4; dirac_dim does not read the spin]
    Step 5: a 2x2 lattice matrix → zero determinant at m=0 (and at m=-2: doubler_at_m_neg2)
            [DiracOnLattice.v: zero_mode_at_m0, kernel_check_0/1]

    WHAT THE ALTERNATIVES GIVE BY THE FORMULAS (that each step is necessary is the reading):
    — Without L2: not in the formulas of this file (L2 is in none of them)
    — With the constant 1 in place of 2 (min_vectorlike_dim): spin_quantum 1 = 0
    — Without spin-1/2: not in the formulas (dirac_dim does not read the spin)
    — Other d: clifford_min_dim is 1 at d=1 and 4 at d=5; dirac_dim is 2 and 8; at d=2 it is 4
    — Without lattice: no concrete zero mode verification
*)

From Stdlib Require Import QArith Lia.
From Stdlib Require Import Lqa.

From ToS Require Import foundation.SpinFromChirality.
From ToS Require Import foundation.DiracFromSpin.
From ToS Require Import foundation.DiracOnLattice.

Open Scope Q_scope.

(* ================================================================ *)
(*  STEP 1: THE CONSTANT min_chiral_dim                             *)
(* ================================================================ *)

(** The statement below is 1 < 2: min_chiral_dim := 2 is written in (SpinFromChirality.v).
    L2 and ChiralityFromL2.v are not in it; the name of the theorem is a label. *)
Theorem chain_step1_L2_to_chirality :
  (* Chiral minimum = 2 components *)
  (1 < min_chiral_dim)%nat.
Proof. exact chiral_needs_two. Qed.

(* ================================================================ *)
(*  STEP 2: CHIRALITY → SPIN-1/2                                    *)
(* ================================================================ *)

Theorem chain_step2_chirality_to_spin :
  spin_quantum min_chiral_dim == 1 # 2.
Proof. exact chiral_spin_is_half. Qed.

(* ================================================================ *)
(*  STEP 3: SPIN-1/2 → DIRAC 4-COMPONENT                           *)
(* ================================================================ *)

Theorem chain_step3_spin_to_dirac :
  dirac_dim 3 = 4%nat.
Proof. exact dirac_d3_is_4. Qed.

(* ================================================================ *)
(*  STEP 4: DIRAC → LATTICE ZERO MODE                               *)
(* ================================================================ *)

Theorem chain_step4_lattice_zero_mode :
  (* det = 0 at m=0 *)
  DiracOnLattice.mat2_det (wd_2 0) == 0.
Proof. exact zero_mode_at_m0. Qed.

(* ================================================================ *)
(*  WHAT THE ALTERNATIVES GIVE                                       *)
(* ================================================================ *)

(** With the constant min_vectorlike_dim := 1 (written in): spin_quantum 1 = 0 *)
Theorem no_chirality_no_dirac :
  spin_quantum min_vectorlike_dim == 0.
Proof. exact vectorlike_spin_is_zero. Qed.

(** d=1: clifford_min_dim 1 = 1 and dirac_dim 1 = 2 *)
Theorem wrong_dimension :
  clifford_min_dim 1 = 1%nat /\
  dirac_dim 1 = 2%nat.
Proof. split; reflexivity. Qed.

(** Spin-0 is integer, not half-integer *)
Theorem integer_vs_half :
  is_integer 0 /\ is_half_integer (1 # 2).
Proof.
  split; [exact zero_is_integer | exact half_is_half_integer].
Qed.

(* ================================================================ *)
(*  THE FIVE COMPUTATIONS TOGETHER                                   *)
(* ================================================================ *)

Theorem L2_to_dirac_chain :
  (* Step 1: 1 < min_chiral_dim (the constant 2) *)
  (1 < min_chiral_dim)%nat /\
  (* Step 2: 2-component → spin 1/2 *)
  spin_quantum min_chiral_dim == 1 # 2 /\
  (* Step 3: dirac_dim 3 = 4 *)
  dirac_dim 3 = 4%nat /\
  (* Step 4: Lattice zero mode exists at m=0 *)
  DiracOnLattice.mat2_det (wd_2 0) == 0 /\
  (* Step 5: Anticommutation verified *)
  (forall i j, (i < 2)%nat -> (j < 2)%nat -> anticomm i j == 0).
Proof.
  split; [exact chiral_needs_two |
  split; [exact chiral_spin_is_half |
  split; [exact dirac_d3_is_4 |
  split; [exact zero_mode_at_m0 |
  exact pauli_anticommute]]]].
Qed.

(** Three computations about other constants (what is necessary: spin_half_iff_dim_two, the end) *)
Theorem chain_each_step_necessary :
  (* With the constant 1: spin = 0 *)
  spin_quantum min_vectorlike_dim == 0 /\
  (* d=1: clifford_min_dim 1 = 1 *)
  clifford_min_dim 1 = 1%nat /\
  (* 0 is an integer; 1/2 is a half-integer *)
  is_integer 0 /\ is_half_integer (1 # 2).
Proof.
  split; [exact vectorlike_spin_is_zero |
  split; [reflexivity |
  split; [exact zero_is_integer |
  exact half_is_half_integer]]].
Qed.

(**
  WHAT THIS PROVES:
  Five computations: 1 < 2; spin_quantum 2 = 1/2; dirac_dim 3 = 4; det = 0 at m = 0; anticommutation.
  Each is verified in Coq. The arrows between them are the reading (the closing note at the end).

  WHAT THIS DOES NOT PROVE:
  — Full Dirac equation in continuous spacetime (only lattice K=2)
  — Mass generation (needs Higgs mechanism, covered in lattice/ files)
  — Specific fermion masses (future work)
  — Anomaly cancellation (covered in ChiralAnomalyUniqueness.v)
*)

(* ================================================================ *)
(*  WHAT IS NECESSARY BY THE FORMULAS                               *)
(* ================================================================ *)

From Stdlib Require Import PeanoNat.

(** (December 2026.)  Spin 1/2 holds at the dimension 2 and only there. *)
Theorem spin_half_iff_dim_two : forall dim : nat,
  spin_quantum dim == 1 # 2 <-> dim = 2%nat.
Proof.
  intro dim. split.
  - unfold spin_quantum, Qdiv. change (/ 2) with (1 # 2). intro H.
    assert (E : inject_Z (Z.of_nat dim) == 2) by lra.
    unfold Qeq in E. simpl in E. lia.
  - intro E. subst dim. exact spin_2_is_half.
Qed.

(** Four components hold at d = 2 and at d = 3: the number four does not
    select d = 3. *)
Theorem dirac_dim_four_iff : forall d : nat,
  dirac_dim d = 4%nat <-> (d = 2%nat \/ d = 3%nat).
Proof.
  intro d. unfold dirac_dim, clifford_min_dim. split.
  - intro H.
    destruct d as [| [| [| [| d]]]];
      [ cbv in H; discriminate H | cbv in H; discriminate H
      | left; reflexivity | right; reflexivity | ].
    exfalso.
    assert (H2 : (2 <= S (S (S (S d))) / 2)%nat)
      by (apply Nat.div_le_lower_bound; lia).
    assert (H4 : (2 ^ 2 <= 2 ^ (S (S (S (S d))) / 2))%nat)
      by (apply Nat.pow_le_mono_r; [ lia | exact H2 ]).
    change (2 ^ 2)%nat with 4%nat in H4. lia.
  - intros [E | E]; subst d; reflexivity.
Qed.

(** The numbers of the header at d = 1 and d = 5: 1 and 4 are values of
    clifford_min_dim; dirac_dim gives 2 and 8. *)
Theorem dimensions_at_d1_and_d5 :
  clifford_min_dim 1 = 1%nat /\ clifford_min_dim 5 = 4%nat /\
  dirac_dim 1 = 2%nat /\ dirac_dim 5 = 8%nat.
Proof. split; [ | split; [ | split ] ]; reflexivity. Qed.

(* ================================================================ *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD               *)
(* ================================================================ *)

(** (Audit of foundation, second reading, step 39, December 2026.)
    1. L2_to_dirac_chain is a conjunction of five computations.  No one
       of them is proved from another: the proof is five references.
    2. Step 1 is 1 < 2: min_chiral_dim := 2 is written in
       (SpinFromChirality.v).  L2 and ChiralityFromL2.v are not imported
       and are in no formula of this file.
    3. What is necessary by the formulas: spin 1/2 holds at the dimension
       2 and only there (spin_half_iff_dim_two).  That chirality needs
       the dimension 2 is the written-in constant.
    4. dirac_dim does not read the spin.
       dirac_dim d = 4 holds exactly at d = 2 and d = 3
       (dirac_dim_four_iff): four components do not select d = 3.
    5. The numbers 1 and 4 of the header at d = 1 and d = 5 are values of
       clifford_min_dim; dirac_dim gives 2 and 8 there
       (dimensions_at_d1_and_d5).
    6. The lattice step: the determinant of a 2x2 matrix is zero at m = 0;
       it is zero at m = -2 as well (doubler_at_m_neg2, only_two_zeros in
       DiracOnLattice.v).  The word chiral for this zero is the reading.
    7. chain_each_step_necessary is three computations about other
       constants.  That each step is necessary is the reading.
    PRICE: all 12 statements are closed under the global context. *)
