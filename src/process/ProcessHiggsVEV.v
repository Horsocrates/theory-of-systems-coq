(** * ProcessHiggsVEV.v - Tree-Level Mass Ratios Set by Definition

    Theory of Systems - Phase 33: Higgs Potential from E/R/R (File 2)

    Elements: mW2_derived, mZ2_derived, mH2_derived, DerivedSpectrum
    Roles:    mass ratios from derived potential, spectrum table
    Rules:    m_W^2=1/(1+r), m_Z^2=1, m_H^2=(g2+g'2)/4, radiative corrections
    Status:   complete

    With mu^2, lambda, v all determined by g, g':
    m_W^2 = g^2 v^2 / 4, m_Z^2 = (g^2+g'^2) v^2 / 4, m_H^2 = 2 mu^2.
    All masses are functions of ONE parameter: g^2 (with r=3/10 fixed).

    STATUS: 15 Qed, 0 Admitted
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessHiggsPotentialERR.
From ToS Require Import process.ProcessWeinbergAngle.
From ToS Require Import process.ProcessElectroweakMasses.

(* ================================================================== *)
(*  Part I: Mass Ratios from Derived Potential  (~8 lemmas)           *)
(* ================================================================== *)

(** All masses in terms of g^2 and r: *)

(** Set by definition: 1/(1+r); the expression g^2 v^2/4 is not formalized here *)
Definition mW2_derived (r : Q) : Q := 1 / (1 + r).

(** m_Z^2 = (g^2+g'^2) v^2/4 = g^2(1+r) * 4/(g^2(1+r)) / 4 = 1 *)
Definition mZ2_derived (r : Q) : Q := 1.

(** m_Z^2 = 1 in natural units: m_Z sets the natural scale *)
Lemma mZ2_is_one : forall r, mZ2_derived r == 1.
Proof. intros. unfold mZ2_derived. reflexivity. Qed.

(** m_W^2/m_Z^2 = 1/(1+r) = cos^2 theta_W *)
Lemma mW_mZ_ratio_derived : forall r,
  ~(1 + r == 0) ->
  mW2_derived r / mZ2_derived r == cos2_weinberg r.
Proof.
  intros r Hne. unfold mW2_derived, mZ2_derived, cos2_weinberg.
  field. exact Hne.
Qed.

(** Physical W mass ratio *)
Lemma mW2_derived_physical : mW2_derived r_physical == 10 # 13.
Proof. unfold mW2_derived, r_physical. vm_compute. reflexivity. Qed.

(** Consistency with Phase 28 *)
Lemma mW_mZ_consistent :
  mW2_derived r_physical == cos2_weinberg r_physical.
Proof.
  unfold mW2_derived, cos2_weinberg, r_physical. vm_compute. reflexivity.
Qed.

(** m_H^2 = 2*mu^2 = (g^2+g'^2)/4 *)
Definition mH2_derived (g2 gprime2 : Q) : Q :=
  (g2 + gprime2) / 4.

(** Ratio m_H^2/m_Z^2 = (g^2+g'^2)/4 *)
(** For physical values: (26/45)/4 = 26/180 = 13/90 *)
Lemma mH_mZ_ratio :
  mH2_derived g2_value (g2_value * r_physical) == 13 # 90.
Proof.
  unfold mH2_derived, g2_value, r_physical. vm_compute. reflexivity.
Qed.

(** m_H^2 positive when couplings positive *)
Lemma mH2_positive : forall g2 gprime2,
  0 < g2 + gprime2 -> 0 < mH2_derived g2 gprime2.
Proof.
  intros g2 gprime2 Hpos. unfold mH2_derived.
  apply Qlt_shift_div_l; lra.
Qed.

(* ================================================================== *)
(*  Part II: Mass Spectrum Table  (~6 lemmas)                         *)
(* ================================================================== *)

(** Complete spectrum in units of m_Z: *)
Record DerivedSpectrum := mkDerSpec {
  ds_mW2 : Q;    (* m_W^2/m_Z^2 *)
  ds_mH2 : Q;    (* m_H^2/m_Z^2 *)
  ds_mA2 : Q;    (* m_gamma^2 = 0 *)
}.

Definition physical_derived_spectrum : DerivedSpectrum :=
  mkDerSpec
    (cos2_weinberg r_physical)     (* 10/13 *)
    (13 # 90)                      (* from mH2_derived *)
    0.                             (* photon massless *)

(** Summary of tree-level predictions:
    m_W/m_Z = sqrt(10/13) ~ 0.877    observed: 0.882 (0.6% off)
    m_H/m_Z = sqrt(13/90) ~ 0.380    observed: 1.37 (way off!)
    m_gamma = 0                       observed: 0
    rho = 1                           observed: 1.0004 *)

Lemma spectrum_mW2 : ds_mW2 physical_derived_spectrum == 10 # 13.
Proof.
  simpl. unfold cos2_weinberg, r_physical. vm_compute. reflexivity.
Qed.

Lemma spectrum_mH2 : ds_mH2 physical_derived_spectrum == 13 # 90.
Proof. simpl. reflexivity. Qed.

Lemma spectrum_photon_massless : ds_mA2 physical_derived_spectrum == 0.
Proof. simpl. reflexivity. Qed.

(** W mass is less than Z mass *)
Lemma mW_less_than_mZ : mW2_derived r_physical < 1.
Proof. unfold mW2_derived, r_physical. vm_compute. reflexivity. Qed.

(** Higgs tree-level mass squared is less than Z mass squared *)
Lemma mH_tree_less_than_mZ :
  mH2_derived g2_value (g2_value * r_physical) < 1.
Proof. unfold mH2_derived, g2_value, r_physical. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  Part III: Radiative Correction Structure  (~6 lemmas)             *)
(* ================================================================== *)

(** Tree-level m_H is too low because of radiative corrections *)
(** Leading correction: delta_mH^2 proportional to N_c * y_t^2 * m_t^2 *)
(** where N_c = 3 (colors), y_t ~ 1 (top Yukawa), m_t ~ 173 GeV *)

(** Below a correction is a number added to the tree value (a definition). *)
(** Its relation to the Bessel cut-off M or to loops is not stated here. *)

Definition higgs_mass_corrected (tree : Q) (correction : Q) : Q :=
  tree + correction.

(** Correction is positive (fermion loops increase m_H) *)
Lemma correction_increases_mass : forall tree corr,
  0 < corr -> tree < higgs_mass_corrected tree corr.
Proof.
  intros tree corr Hpos. unfold higgs_mass_corrected. lra.
Qed.

(** Corrected mass is positive when tree level and correction are *)
Lemma corrected_mass_positive : forall tree corr,
  0 < tree -> 0 <= corr -> 0 < higgs_mass_corrected tree corr.
Proof.
  intros. unfold higgs_mass_corrected. lra.
Qed.

(** A numeric check; the comments inside list the context *)
Theorem higgs_potential_derived :
  (* The statement below is only 0 < 3/13. *)
  (* Context formulas, not proved by this theorem: *)
  (* mu^2 = (g^2+g'^2)/8 *)
  (* lambda = (g^2+g'^2)^2/64 *)
  (* v^2 = 4/(g^2+g'^2) *)
  (* m_W/m_Z = cos(theta_W): see mW_mZ_ratio_derived above *)
  (* m_H at tree level: see mH2_derived above *)
  (* rho = 1: not stated in this file *)
  (*                                            *)
  (* m_H with loop corrections: horizon, not derived *)
  (* g^2 = 4/9 and r = 3/10: chosen values, horizon *)
  0 < 3#13.
Proof. vm_compute. reflexivity. Qed.

Theorem phase_33_complete :
  (* Three equalities at the chosen values r = 3/10, g^2 = 4/9: *)
  (* m_W^2/m_Z^2 = 10/13, m_H^2/m_Z^2 = 13/90, *)
  (* m_gamma^2 = 0 (set by definition in the table) *)
  (* mu^2, lambda, v and the E/R/R structure do not enter the statement *)
  mW2_derived r_physical == 10 # 13 /\
  mH2_derived g2_value (g2_value * r_physical) == 13 # 90 /\
  ds_mA2 physical_derived_spectrum == 0.
Proof.
  split; [apply mW2_derived_physical |].
  split; [apply mH_mZ_ratio |].
  apply spectrum_photon_massless.
Qed.
