(** * HiggsMechanism.v — Tree-level mass formulas at typed-in constants
    Elements: λ₃, λ₄, VEV, m_H², m_W², m_Z²
    Roles:    Cayley couplings → potential → breaking → masses (intended)
    Rules:    in the file: ready formulas for v², m_H², m_W², m_Z² are evaluated
    STATUS:   9 Qed, 0 Admitted, 0 new axioms
    Author:   Horsocrates | Date: March 2026

    INTENDED READING: symmetry breaking on a graph
      Typed-in couplings: λ₃ = 1/4, λ₄ = 1/8 (see InteractionFromGraph.v).
      Potential V(φ) = (m²/2)φ² + (λ₄/24)φ⁴; the cubic term is not used here.

      The minimum of V, the breaking SU(2)×U(1) → U(1)_EM and
      the massless photon are not stated in the file.

      TREE-LEVEL VALUES:
        m_H²/m_W² = 1/2.  → m_H/m_W = 1/√2 ≈ 0.707.
        Observed: 125.1/80.4 = 1.556 (numerical value, not a theorem).
        DISAGREEMENT: factor 2.2×.

      The ratio 1/2 does not depend on m²: it is 4·(λ₄/3)/g².
      In SM: λ₄ is a FREE parameter, tuned to m_H = 125 GeV.
      Here: λ₄ = 1/8 and g² = 1/3 are typed-in constants.
      What closes the gap is a horizon: no correction is computed here.
*)

From Stdlib Require Import QArith Qabs Lia ZArith.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

(* ================================================================ *)
(*  CAYLEY COUPLINGS                                                  *)
(* ================================================================ *)

(** Cubic and quartic couplings from Cayley nonlinearity *)
Definition lambda_3 : Q := 1 # 4.
Definition lambda_4 : Q := 1 # 8.

(** m² chosen so VEV² = 1 in lattice units *)
Definition m_sq_breaking : Q := -(1 # 48).

(** VEV: v² = -6m²/λ₄ = -6·(-1/48)/(1/8) = (6/48)·8 = 1 *)
Definition v_squared : Q := -(6) * m_sq_breaking / lambda_4.

(* ================================================================ *)
(*  MASS FORMULAE                                                     *)
(* ================================================================ *)

(** Higgs mass²: V''(v) = m² + λ₄·v²/2 *)
Definition mH_squared : Q := m_sq_breaking + lambda_4 * v_squared / 2.

(** W mass²: g²·v²/4 where g² = 1/3 (SU(2) normalization) *)
Definition g_sq_SU2 : Q := 1 # 3.
Definition mW_squared : Q := g_sq_SU2 * v_squared / 4.

(** Z mass²: m_W²/cos²θ *)
Definition mZ_squared : Q := mW_squared / (10 # 13).

(** Mass ratios *)
Definition mH_over_mW_sq : Q := mH_squared / mW_squared.
Definition mW_over_mZ_sq : Q := mW_squared / mZ_squared.

(* ================================================================ *)
(*  PROOFS                                                            *)
(* ================================================================ *)

Lemma v_sq_is_1 : v_squared == 1.
Proof.
  unfold v_squared, m_sq_breaking, lambda_4.
  vm_compute. reflexivity.
Qed.

Lemma mH_sq_value : mH_squared == 1 # 24.
Proof.
  unfold mH_squared, m_sq_breaking, lambda_4, v_squared.
  vm_compute. reflexivity.
Qed.

Lemma mW_sq_value : mW_squared == 1 # 12.
Proof.
  unfold mW_squared, g_sq_SU2, v_squared, m_sq_breaking, lambda_4.
  vm_compute. reflexivity.
Qed.

Lemma mZ_sq_value : mZ_squared == 13 # 120.
Proof.
  unfold mZ_squared, mW_squared, g_sq_SU2, v_squared,
    m_sq_breaking, lambda_4.
  vm_compute. reflexivity.
Qed.

Lemma mH_mW_ratio : mH_over_mW_sq == 1 # 2.
Proof.
  unfold mH_over_mW_sq, mH_squared, mW_squared, m_sq_breaking,
    lambda_4, g_sq_SU2, v_squared.
  vm_compute. reflexivity.
Qed.

Lemma mW_mZ_ratio : mW_over_mZ_sq == 10 # 13.
Proof.
  unfold mW_over_mZ_sq, mW_squared, mZ_squared, g_sq_SU2,
    v_squared, m_sq_breaking, lambda_4.
  vm_compute. reflexivity.
Qed.

(** The tree-level ratio is below 1: here the Higgs is LIGHTER than W.
    Observed: Higgs is HEAVIER than W.
    The two disagree. *)
Lemma mH_lighter_than_mW : mH_over_mW_sq < 1.
Proof.
  unfold mH_over_mW_sq, mH_squared, mW_squared, m_sq_breaking,
    lambda_4, g_sq_SU2, v_squared. vm_compute. reflexivity.
Qed.

(** Observed: m_H²/m_W² = 125.1²/80.4² ≈ 2.42.
    Our prediction: 1/2 = 0.5.
    Disagreement: factor ~4.8× in mass², ~2.2× in mass. *)
Lemma higgs_disagreement : mH_over_mW_sq < 1 /\ (24144 # 10000) > 2.
Proof.
  split.
  - exact mH_lighter_than_mW.
  - vm_compute. reflexivity.
Qed.

(** Coupling ratio: λ₄/λ₃ = (1/8)/(1/4) = 1/2,
    the ratio of two typed-in coefficients. *)
Lemma coupling_ratio : lambda_4 / lambda_3 == 1 # 2.
Proof.
  unfold lambda_4, lambda_3. vm_compute. reflexivity.
Qed.

(**
   ASSESSMENT (numerical comparison, not theorems):
   — m_W/m_Z = √(10/13) ≈ 0.877: 0.5% from observed; 10/13 is put in by definition.
   — ρ is not defined in the file.
   — m_H/m_W = 1/√2: factor 2.2× off.
   — λ₄ = 1/8 is a typed-in constant.
   — Radiative corrections to m_H = future work.
*)
