(** * ProcessFermionDet.v -- Fermion Determinant Physical Interpretation
    Theory of Systems - Phase 56: Fermion Determinant

    Elements: det_process, wilson_dirac_2_gauge, chiral_limit
    Roles:    fermion path integral = det(D_W), gauge dependence
    Rules:    det (K=2) and the K=4 polynomial vanish at m=0; det (K=2) depends on u
    Status:   complete

    Reading: det(D_W) = fermion path integral = product over eigenvalue modes.
    Over Q: exact polynomial in m.
    Gauge-dependent version: D_W with a link variable u in one entry.
    For K=2: det = (m+1)^2 - u, it changes with u (det_gauge_2, det_gauge_nontrivial).

    STATUS: ~18 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessBounds.
From ToS Require Import process.ProcessNonAbelianERR.
From ToS Require Import process.ProcessWilsonDirac.

(* ================================================================== *)
(*  Part I: Determinant Factorization (~8 lemmas)                    *)
(* ================================================================== *)

(** K=2: det = m(m+2) *)
Lemma det_2_factored : forall m,
  det_2 (wilson_dirac_2 m) == m * (m + 2).
Proof.
  intros m. assert (H := det_wilson_2 m).
  assert (Hfact : m * m + 2 * m == m * (m + 2)) by ring. lra.
Qed.

(** K=4: det = m(m+2)((m+1)^2 + 1) *)
Lemma det_4_factored : forall m,
  det_wilson_4 m == m * (m + 2) * ((m+1)*(m+1) + 1).
Proof.
  intros m. unfold det_wilson_4. ring.
Qed.

(** Common factor m: physical fermion at m=0 *)
Lemma physical_mode : forall m,
  det_2 (wilson_dirac_2 m) == m * (m + 2).
Proof. exact det_2_factored. Qed.

(** Common factor (m+2): doubler at mass 2 *)
Lemma doubler_mass :
  det_2 (wilson_dirac_2 (-(2))) == 0.
Proof.
  assert (H := det_2_factored (-(2))).
  assert (Hval : -(2) * (-(2) + 2) == 0) by ring. lra.
Qed.

(** det grows with K at m=1 *)
Lemma det_grows : det_2 (wilson_dirac_2 1) < det_wilson_4 1.
Proof.
  rewrite det_wilson_2_m1. rewrite det_w4_m1. lra.
Qed.

(** det process: 1, then m + 1, then the K=4 polynomial at every step K >= 2 *)
Definition det_process (m : Q) : RealProcess :=
  fun K => match K with
    | 0%nat => 1
    | 1%nat => m + 1
    | _ => det_wilson_4 m
  end.

(** det process at K=0 *)
Lemma det_process_0 : forall m, det_process m 0%nat == 1.
Proof. intros. unfold det_process. ring. Qed.

(** det process at K=1 *)
Lemma det_process_1 : forall m, det_process m 1%nat == m + 1.
Proof. intros. unfold det_process. ring. Qed.

(* ================================================================== *)
(*  Part II: Chiral Limit (~5 lemmas)                                *)
(* ================================================================== *)

(** Chiral limit: det = 0 at m=0 for both K=2 and K=4 *)
Theorem chiral_limit :
  det_2 (wilson_dirac_2 0) == 0 /\
  det_wilson_4 0 == 0.
Proof.
  split; [exact det_wilson_2_massless | exact det_w4_m0].
Qed.

(** Reading: m=0 zero mode = massless fermion; the statement itself is 0 * 1 = 0 *)
Theorem zero_mode_interpretation :
  (* det vanishes at m=0: proved in chiral_limit above *)
  (* Reading: this zero = massless fermion mode *)
  (* Reading, QCD: up and down quarks are approximately massless *)
  (* The behaviour of det as m -> 0 is not stated *)
  0 * 1 == 0.
Proof. ring. Qed.

(** Doubler interpretation: (m+2) factor *)
Theorem doubler_interpretation :
  (* Wilson fermion with r=1: hopping lifts doubler mass to 2 *)
  (* Factor (m+2) = zero at m=-2 (unphysical) *)
  (* In continuum limit: doubler decouples (mass -> infinity) *)
  (* Nielsen-Ninomiya: doublers are inevitable on the lattice *)
  det_2 (wilson_dirac_2 (-(2))) == 0.
Proof. exact doubler_mass. Qed.

(** Ratio of consecutive determinants *)
Lemma det_ratio_m1 :
  det_wilson_4 1 / det_2 (wilson_dirac_2 1) == 5.
Proof.
  rewrite det_w4_m1. rewrite det_wilson_2_m1.
  unfold Qeq, Qdiv. simpl. lia.
Qed.

(* ================================================================== *)
(*  Part III: Gauge-Dependent Determinant (~5 lemmas)                *)
(* ================================================================== *)

(** D_W with gauge field: H(i,j) -> u * H(i,j) *)
Definition wilson_dirac_2_gauge (m u : Q) : QMatrix 2 :=
  fun i j => match i, j with
  | 0%nat, 0%nat => m + 1
  | 0%nat, 1%nat => -(u)
  | 1%nat, 0%nat => -(1)
  | 1%nat, 1%nat => m + 1
  | _, _ => 0
  end.

(** det with gauge field *)
Lemma det_gauge_2 : forall m u,
  det_2 (wilson_dirac_2_gauge m u) == (m+1)*(m+1) - u.
Proof.
  intros m u. unfold det_2, wilson_dirac_2_gauge. simpl. ring.
Qed.

(** At u=1: recovers the free determinant *)
Lemma det_gauge_free : forall m,
  det_2 (wilson_dirac_2_gauge m 1) == det_2 (wilson_dirac_2 m).
Proof.
  intros m.
  rewrite det_gauge_2. rewrite det_wilson_2.
  ring.
Qed.

(** Gauge field modifies the determinant for u != 1 *)
Lemma det_gauge_nontrivial :
  det_2 (wilson_dirac_2_gauge 1 (1#2)) == 7 # 2.
Proof.
  unfold det_2, wilson_dirac_2_gauge. vm_compute. reflexivity.
Qed.

(** det with gauge field is positive for large enough m *)
Lemma det_gauge_positive : forall m u,
  0 < u -> u <= 1 -> 0 < m ->
  0 < det_2 (wilson_dirac_2_gauge m u).
Proof.
  intros m u Hu Hu1 Hm.
  rewrite det_gauge_2.
  (* (m+1)^2 - u >= (m+1)^2 - 1 = m^2 + 2m > 0 for m > 0 *)
  assert (Hmm : 0 < m * m) by (apply Qmult_lt_0_compat; lra).
  assert (H1 : 0 < (m+1)*(m+1) - 1).
  { assert ((m+1)*(m+1) - 1 == m * m + 2 * m) by ring. lra. }
  lra.
Qed.

(* ================================================================== *)
(*  Part IV: Phase 56 Summary                                        *)
(* ================================================================== *)

Theorem phase_56_complete :
  (* Wilson-Dirac operator: a matrix for K=2, only the polynomial for K=4 *)
  (* det(D_W): exact Q polynomial in m *)
  (* K=2: det = m(m+2). K=4: det = m(m+2)(m^2+2m+2) *)
  (* Zero mode at m=0 (chiral fermion) *)
  (* Doubler at m+2 factor (Wilson mass) *)
  (* Gauge-dependent det: u modifies determinant *)
  det_wilson_4 1 == 15 /\
  det_2 (wilson_dirac_2 0) == 0.
Proof.
  split; [exact det_w4_m1 | exact det_wilson_2_massless].
Qed.
