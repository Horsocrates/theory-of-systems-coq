(** * MassSpectrumSynthesis.v — Grand synthesis of mass predictions
    Elements: all mass ratios, predictions, honest comparison
    Roles:    collect results → scorecard → future directions
    Rules:    confirmed/predicted/failed classifications
    STATUS:   7 Qed, 0 Admitted, 0 new axioms
    Author:   Horsocrates | Date: March 2026

    TWO MASS RATIOS NEXT TO OBSERVED NUMBERS (numerical values, not theorems):

    CLOSE:
      m_W/m_Z = √(10/13) ≈ 0.877          (obs: 0.881, difference 0.5%)
      ρ: only the equality 1 == 1 is stated here (obs: 1.0004)

    TYPED-IN COEFFICIENTS:
      λ₄ = 1/8, λ₃ = 1/4, λ₄/λ₃ = 1/2   (see InteractionFromGraph.v)

    FAR:
      m_H/m_W = 1/√2 ≈ 0.707              (obs: 1.556, that is 2.2 times more)
      The reason for the gap is a horizon.

    WHAT IS IN THE FILE:
    — W/Z: 10/13 is within 1/100 of the typed-in 0.7771; it follows from 3/13.
    — Higgs: 1/2 is more than 1 away from the typed-in 2.4144.
    — Fermion masses: NOT YET COMPUTED (need fermion fields on graph).
    — The disagreement is recorded next to the agreement,
      with no fit to remove it.
*)

From Stdlib Require Import QArith Qabs Lia ZArith.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

(* ================================================================ *)
(*  MASS PREDICTIONS COLLECTED                                       *)
(* ================================================================ *)

Record MassPrediction := mkMP {
  pred_id : nat;
  predicted_sq : Q;
  observed_sq : Q;
}.

Definition WZ_prediction := mkMP 0 (10 # 13) (7771 # 10000).
Definition HW_prediction := mkMP 1 (1 # 2) (24144 # 10000).
Definition rho_prediction := mkMP 2 1 1.

(* ================================================================ *)
(*  VERIFIED RESULTS                                                  *)
(* ================================================================ *)

(** W/Z ratio: within 1% *)
Lemma WZ_good : Qabs ((10 # 13) - (7771 # 10000)) < 1 # 100.
Proof. vm_compute. reflexivity. Qed.

(** H/W ratio: way off *)
Lemma HW_bad : Qabs ((1 # 2) - (24144 # 10000)) > 1.
Proof. vm_compute. reflexivity. Qed.

(** The equality 1 == 1; ρ is not defined in this file *)
Lemma rho_exact : (1 : Q) == 1.
Proof. reflexivity. Qed.

(* ================================================================ *)
(*  SYNTHESIS THEOREM                                                 *)
(* ================================================================ *)

Theorem mass_spectrum_synthesis :
  (* W/Z mass ratio: 1% agreement *)
  Qabs ((10 # 13) - (7771 # 10000)) < 1 # 100 /\
  (* H/W mass ratio: >100% disagreement *)
  Qabs ((1 # 2) - (24144 # 10000)) > 1 /\
  (* The equality 1 == 1 (ρ is not defined here) *)
  (1 : Q) == 1 /\
  (* cos²θ + sin²θ = 1 consistency *)
  (10 # 13) + (3 # 13) == 1.
Proof.
  split; [exact WZ_good |
  split; [exact HW_bad |
  split; [reflexivity |
  vm_compute; reflexivity]]].
Qed.

(** The W/Z ratio is NOT an independent prediction —
    it follows from gauge structure (same in SM and here).
    The VALUE is slightly different: our cos²θ = 10/13,
    SM uses measured couplings. Both give ~0.88. *)
Lemma WZ_not_independent :
  (10 # 13) == 1 - (3 # 13).

Proof. vm_compute. reflexivity. Qed.

(** A comparison of two numbers: the tree-level value 1/2 and the typed-in 2.4144.
    Our λ₄ = 1/8 is a typed-in constant; in SM λ₄ is a free parameter.
    The two numbers disagree. *)
Lemma HW_is_prediction :
  (1 # 2) < (24144 # 10000).

Proof. lra. Qed.

(** Gap between tree and observed Higgs mass ratio:
    observed/predicted = 24144/5000 ≈ 4.83 in mass². *)
Lemma higgs_gap_factor :
  (24144 # 10000) / (1 # 2) == 24144 # 5000.
Proof. vm_compute. reflexivity. Qed.

(**
    THE LATTICE FILES, PHASES 1-6 (list of topics, not theorems):

    Phase 1: a scalar field on a small lattice (values)
    Phase 2: quadratic action and propagator (values)
    Phase 3: typed-in Cayley coefficients as vertices
    Phase 4: two typed-in points of a coupling
    Phase 5: a sin²θ correction; its sign differs between OneLoop3D.v and LoopNormalization.v
    Phase 6: mass ratios (W/Z close, Higgs far)

    Typed-in constants: 1/8, 1/4, -1/48, 1/3, 13/8.
    The derivation of these constants is a horizon.

    FUTURE WORK:
    — Radiative corrections to m_H
    — Fermion masses from graph eigenvalues
    — Full mass spectrum from transfer matrix sectors
    — Larger lattice (N=4,6,8) for convergence
*)
