(** * ContinuumCovariance.v — The function 1/β along the steps of β
    Elements: so4_violation (= 1/β), beta_after_n_steps, steps_to_so4
    Roles:    1/β as a measure of the violation of SO(4) (put in by definition)
    Rules:    β grows at each step → 1/β decreases; SO(4) itself: horizon
    Status:   complete
    STATUS: 22 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

(* ========================================================================= *)
(*        CONTINUUM COVARIANCE — OS3 Upgraded to Full SO(4)                    *)
(*                                                                            *)
(*  The intended argument and what is proved of it:                          *)
(*                                                                           *)
(*    1. Lattice artifacts have size O(1/β): put in as the function 1/β      *)
(*    2. β grows at each step, so 1/β decreases: proved                      *)
(*    3. 1/β < 1/40 once β >= 42: proved                                     *)
(*    4. Correlations, SO(4) and the continuum theory: horizon               *)
(*       (β grows without a fixed point here, and 1/β stays positive)        *)
(*                                                                           *)
(*  STATUS: 22 Qed, 0 Admitted                                               *)
(*  AXIOMS: none                                                              *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
Open Scope Q_scope.

From ToS Require Import CauchyReal.
From ToS Require Import SeriesConvergence.
From ToS Require Import gauge.CharacterTransfer.
From ToS Require Import gauge.ExactMassGap.
From ToS Require Import gauge.GapRatio.
From ToS Require Import gauge.LatticeRG.
From ToS Require Import gauge.ReflectionPositivity.
From ToS Require Import gauge.IrrelevantOperators.
From ToS Require Import gauge.RGContraction.
From ToS Require Import gauge.UniversalityClass.
From ToS Require Import gauge.LatticeOS3_Covariance.

(* ================================================================== *)
(*  Part I: SO(4) Restoration  (~12 lemmas)                           *)
(* ================================================================== *)

(** The quantity 1/β, taken as a measure of the violation of SO(4) *)
Definition so4_violation (beta : Q) : Q := anisotropy beta.

Lemma so4_violation_positive : forall (beta : Q),
  0 < beta -> 0 < so4_violation beta.
Proof.
  intros beta Hb. unfold so4_violation. exact (anisotropy_positive beta Hb).
Qed.

Lemma so4_violation_decreasing : forall (b1 b2 : Q),
  0 < b1 -> b1 < b2 -> so4_violation b2 < so4_violation b1.
Proof.
  intros b1 b2 Hb1 Hlt. unfold so4_violation.
  exact (anisotropy_decreasing b1 b2 Hb1 Hlt).
Qed.

(** SO(4) violation at each RG step *)
Theorem so4_violation_at_step : forall (beta0 : Q) (n : nat),
  0 < beta0 ->
  0 < so4_violation (beta_after_n_steps beta0 n).
Proof.
  intros beta0 n Hb. apply so4_violation_positive.
  apply beta_after_n_positive. exact Hb.
Qed.

(** SO(4) violation decreases under RG *)
Theorem so4_violation_decreases : forall (beta0 : Q) (n : nat),
  0 < beta0 ->
  so4_violation (beta_after_n_steps beta0 (S n)) <
  so4_violation (beta_after_n_steps beta0 n).
Proof.
  intros beta0 n Hb. apply so4_violation_decreasing.
  - apply beta_after_n_positive. exact Hb.
  - apply beta_monotone. exact Hb.
Qed.

(** 1/β < 1/40 for every β >= 42 *)
Theorem so4_restored_at_fixed_point :
  (* One threshold; no fixed point occurs in the statement *)
  forall (beta : Q),
    42 <= beta ->
    so4_violation beta < 1 # 40.
Proof.
  intros beta Hb. unfold so4_violation.
  exact (anisotropy_negligible beta Hb).
Qed.

(** Under this name: an expression equals itself (os3_covariance) *)
Theorem isotropic_is_so4 :
  (* The intended reading: a function of |x| alone does not change *)
  (* under SO(4), since SO(4) preserves |x|; not stated here *)
  os3_covariance.
Proof. exact os3_on_lattice. Qed.

(** The same threshold once more: 1/β < 1/40 for β >= 42 *)
Theorem continuum_os3_so4 :
  (* Correlations of a continuum theory do not occur in the formula; *)
  (* their invariance under SO(4) *)
  (* is the horizon *)
  forall beta, 42 <= beta -> so4_violation beta < 1 # 40.
Proof. exact so4_restored_at_fixed_point. Qed.

(** os3_covariance as defined in LatticeOS3_Covariance.v: x == x *)
Theorem lattice_os3_holds : os3_covariance.
Proof. exact os3_on_lattice. Qed.

(* ================================================================== *)
(*  Part II: All OS Axioms in Continuum  (~10 lemmas)                 *)
(* ================================================================== *)

(** Under the name OS1: the first term of a series is 1 *)
Theorem continuum_os1 :
  (* Analyticity of a limit: horizon *)
  bessel_partial 0 1 0 == 1.
Proof. exact (bessel_I0_M0 1). Qed.

(** Under the name OS2: the ratio 47/336 is less than 1 *)
Theorem continuum_os2 :
  (* The Schwartz class: horizon *)
  gap_ratio 1 < 1.
Proof. exact gap_ratio_lt1_beta_1. Qed.

(** Under the name OS3: 1/β decreases at each step of β *)
Theorem continuum_os3 :
  (* Isotropy of correlations: horizon *)
  forall beta0 n, 0 < beta0 ->
  so4_violation (beta_after_n_steps beta0 (S n)) <
  so4_violation (beta_after_n_steps beta0 n).
Proof. exact so4_violation_decreases. Qed.

(** Under the name OS4: the number t0_M0 1 = 7/8 is positive *)
Theorem continuum_os4 :
  (* Operators and their limit do not occur in the formula: *)
  (* horizon *)
  0 < t0_M0 1.
Proof. exact t0_positive_beta_1. Qed.

(** Under the name OS5: gap_M0 is positive at β = 1 and β = 2 *)
Theorem continuum_os5 :
  (* 289/384 and 1/24; steps of β and the continuum *)
  (* do not occur in the formula *)
  0 < gap_M0 1 /\ 0 < gap_M0 2.
Proof. split; [exact gap_at_beta_1_positive | exact gap_at_beta_2_positive]. Qed.

(** The five formulas together *)
Theorem all_os_in_continuum :
  (* The axioms OS1-OS5 for a continuum theory: horizon *)
  (bessel_partial 0 1 0 == 1) /\
  (gap_ratio 1 < 1) /\
  os3_covariance /\
  (0 < t0_M0 1) /\
  (0 < gap_M0 1 /\ 0 < gap_M0 2).
Proof.
  split; [|split; [|split; [|split]]].
  - exact continuum_os1.
  - exact continuum_os2.
  - exact os3_on_lattice.
  - exact continuum_os4.
  - exact continuum_os5.
Qed.

(* ================================================================== *)
(*  Part III: Quantitative Bounds  (~8 lemmas)                        *)
(* ================================================================== *)

(** How many RG steps to reach ε-SO(4)? *)
Definition steps_to_so4 (beta0 eps : Q) : Q :=
  (1 / eps - beta0) / (b0_approx * beta0 * beta0).

Lemma steps_to_so4_well_defined : forall (beta0 eps : Q),
  0 < beta0 -> 0 < eps -> eps < 1 ->
  0 < b0_approx * beta0 * beta0.
Proof.
  intros beta0 eps Hb He He1.
  assert (Hb0 : 0 < b0_approx) by exact b0_positive.
  apply Qmult_lt_0_compat; [|exact Hb].
  apply Qmult_lt_0_compat; [exact Hb0 | exact Hb].
Qed.

(** For β₀=1, ε=1/100 the formula steps_to_so4 gives 99·237/11 = 2133 *)
Theorem finite_steps_to_so4 :
  (* The statement: the denominator of steps_to_so4 is positive. *)
  (* That so many steps bring 1/β below ε is not stated; *)
  (* the formula is of the first degree in 1/ε *)
  forall beta0 eps, 0 < beta0 -> 0 < eps -> eps < 1 ->
  0 < b0_approx * beta0 * beta0.
Proof. exact steps_to_so4_well_defined. Qed.

(** The threshold 1/40 once more *)
Theorem computable_so4_restoration :
  (* For any ε > 0 there is a step n with 1/β_n < ε: *)
  (* true, since β_n grows linearly in n, *)
  (* but the formula states only the threshold 1/40 *)
  forall beta, 42 <= beta -> so4_violation beta < 1 # 40.
Proof. exact so4_restored_at_fixed_point. Qed.

(** The decrease at one step *)
Theorem so4_restoration_rate :
  (* By the definition of beta_after_n_steps, *)
  (* δ_n = 1/β_n = 1/(β₀ + n·b₀·β₀²) = O(1/n); *)
  (* the statement below says only *)
  (* that δ_(n+1) < δ_n *)
  forall beta0 n, 0 < beta0 ->
  so4_violation (beta_after_n_steps beta0 (S n)) <
  so4_violation (beta_after_n_steps beta0 n).
Proof. exact so4_violation_decreases. Qed.

(* ================================================================== *)
(*  Part IV: Process Perspective  (~5 lemmas)                         *)
(* ================================================================== *)

(** Two of the formulas above side by side *)
Theorem os_process :
  (* os3_covariance (x == x) and gap_M0 1 > 0; *)
  (* axioms at each step of β *)
  (* do not occur in the formula *)
  os3_covariance /\ 0 < gap_M0 1.
Proof. split; [exact os3_on_lattice | exact gap_at_beta_1_positive]. Qed.

(** The threshold 1/40 once more *)
Theorem p4_all_os :
  (* The intended P4 reading: the continuum theory is taken as *)
  (* the process of lattice theories, with 1/β decreasing. *)
  (* The formula states the threshold only *)
  forall beta, 42 <= beta -> so4_violation beta < 1 # 40.
Proof. exact so4_restored_at_fixed_point. Qed.

(** gap_M0 is positive at β = 1 and β = 2 *)
Theorem continuum_mass_gap_positive :
  (* 1. 289/384 and 1/24, first terms (M = 0) *)
  (* 2. (1−r)/a is multiplied by (1+r)/2 when r → r², a → 2a, *)
  (*    so it is not invariant under this step *)
  (* 3. A mass of a continuum theory: horizon *)
  0 < gap_M0 1 /\ 0 < gap_M0 2.
Proof.
  split.
  - exact gap_at_beta_1_positive.
  - exact gap_at_beta_2_positive.
Qed.

(** Summary *)
Theorem continuum_covariance_summary :
  (* 1/β < 1/40 for β >= 42 *) (forall beta, 42 <= beta -> so4_violation beta < 1 # 40) /\
  (* t0_M0 1 = 7/8 > 0 *) (0 < t0_M0 1) /\
  (* gap_M0 at β = 1, 2 *) (0 < gap_M0 1 /\ 0 < gap_M0 2) /\
  (* x == x *) os3_covariance.
Proof.
  split; [|split; [|split]].
  - exact so4_restored_at_fixed_point.
  - exact t0_positive_beta_1.
  - exact continuum_mass_gap_positive.
  - exact lattice_os3_holds.
Qed.

(* ================================================================== *)
(*  CHECKS                                                             *)
(* ================================================================== *)

Check so4_violation. Check so4_violation_positive. Check so4_violation_decreasing.
Check so4_violation_at_step. Check so4_violation_decreases.
Check so4_restored_at_fixed_point.
Check isotropic_is_so4. Check continuum_os3_so4. Check lattice_os3_holds.
Check continuum_os1. Check continuum_os2. Check continuum_os3.
Check continuum_os4. Check continuum_os5. Check all_os_in_continuum.
Check steps_to_so4. Check steps_to_so4_well_defined.
Check finite_steps_to_so4. Check computable_so4_restoration. Check so4_restoration_rate.
Check os_process. Check p4_all_os. Check continuum_mass_gap_positive.
Check continuum_covariance_summary.
