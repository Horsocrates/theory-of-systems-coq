(** * ProcessMeasureUnified.v — Measure Theory = Process Theory
    Elements: unified pattern instances (IVT, EVT, ODE, Measure, etc.)
    Roles:    each instance follows process + Cauchy + bounded = existence
    Rules:    under P4, all are the same construction
    Status:   complete
    STATUS: 9 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

(* ========================================================================= *)
(*        PROCESS MEASURE UNIFIED — Measure Theory = Process Theory           *)
(*                                                                            *)
(*  Sums over a grid read as one process pattern:                            *)
(*    Measure     = indicator process (step sums of an indicator)            *)
(*    Integral    = Riemann sum process (= Lebesgue for bounded)             *)
(*    Convergence = not treated in this file                                  *)
(*    Fatou/DCT   = bounds, proved in ProcessFatou.v                         *)
(*                                                                            *)
(*  STATUS: 9 Qed, 0 Admitted                                               *)
(*  AXIOMS: none                                                              *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith.Qabs.
From Stdlib Require Import Lia ZArith.
From Stdlib Require Import Lqa.
Open Scope Q_scope.

From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessArithmetic.
From ToS Require Import process.ProcessIntegral.
From ToS Require Import process.ProcessBounds.
From ToS Require Import process.ProcessSimple.
From ToS Require Import process.ProcessMeasureTheory.
From ToS Require Import process.ProcessLebesgue.
From ToS Require Import process.ProcessFatou.

(* ================================================================== *)
(*  Part I: Process Pattern Instances                                    *)
(* ================================================================== *)

(** The process pattern: a RealProcess with a bound (no rate; not used below) *)
Record ProcessPattern := mkProcessPattern {
  pp_process : RealProcess;
  pp_bound : Q;
  pp_bound_nonneg : 0 <= pp_bound;
  pp_bounded : forall n, Qabs (pp_process n) <= pp_bound
}.

(** A bounded process exists; the witness is the integral of a constant *)
Lemma constant_integral_pattern : forall (c a b : Q),
  a < b ->
  exists (proc : RealProcess) (bound : Q),
    0 <= bound /\
    (forall n, Qabs (proc n) <= bound).
Proof.
  intros c a b Hab.
  exists (riemann_process (fun _ => c) a b), (Qabs c * (b - a)).
  split.
  - apply Qmult_le_0_compat; [apply Qabs_nonneg | lra].
  - intro n. apply bounded_riemann_bounded; auto.
    + intro x. lra.
    + apply Qabs_nonneg.
Qed.

(** A nonnegative bounded process exists; the witness is indicator_process *)
Lemma indicator_pattern_exists : forall (a b c d : Q),
  a < b ->
  exists (proc : RealProcess) (bound : Q),
    0 <= bound /\
    (forall n, 0 <= proc n) /\
    (forall n, proc n <= bound).
Proof.
  intros a b c d Hab.
  exists (indicator_process a b c d), (b - a).
  split; [lra |].
  split.
  - intro n. apply indicator_process_nonneg. auto.
  - intro n. apply indicator_process_bounded. auto.
Qed.

(** A bounded process exists; the witness is lebesgue_process f a b *)
Lemma lebesgue_pattern_exists : forall (f : Q -> Q) (a b M : Q),
  a < b -> (forall x, Qabs (f x) <= M) -> 0 <= M ->
  exists (proc : RealProcess) (bound : Q),
    0 <= bound /\
    (forall n, Qabs (proc n) <= bound).
Proof.
  intros f a b M Hab Hbnd HM.
  exists (lebesgue_process f a b), (M * (b - a)).
  split.
  - apply Qmult_le_0_compat; lra.
  - intro n. apply lebesgue_bounded; auto.
Qed.

(** A nonnegative bounded process exists; the witness is measure_process *)
Lemma measure_pattern_exists : forall (a b c d : Q),
  a < b ->
  exists (proc : RealProcess) (bound : Q),
    0 <= bound /\
    (forall n, 0 <= proc n) /\
    (forall n, proc n <= bound).
Proof.
  intros a b c d Hab.
  exists (measure_process a b c d), (b - a).
  split; [lra |].
  split.
  - intro n. apply measure_process_nonneg. auto.
  - intro n. apply measure_process_bounded. auto.
Qed.

(* ================================================================== *)
(*  Part II: Unified Pattern Table                                       *)
(* ================================================================== *)

(** The process pattern now includes 8+ instances:
   Theorem         | Elements          | Rule               | Rate
   IVT             | bisection midpts  | sign test          | 1/2^n
   EVT             | grid maximizers   | grid refinement    | 1/2^n
   BW              | nested intervals  | pigeonhole (L3)    | 1/2^n
   HB              | grid points       | Lebesgue number    | finite
   Diagonal        | nested thirds     | avoid E(n)         | 1/3^n
   PMG (YM)        | spectral gap      | Bessel monotone    | (1/4)^n
   ODE (Picard)    | iterate y_n       | Lipschitz contr.   | (Lt)^n/n!
   Measure/Lebesgue| step integrals    | mono. convergence  | 1/n
*)

(** All eight use RealProcess = nat -> Q *)
(** The rates of the table and the Cauchy property are not stated in this file *)
(** Stated below: a process with |proc n| <= M*(b-a) exists *)
(** Under P4: all eight ARE the mathematical objects they approximate *)

Theorem process_bounded_by_M_exists :
  (* Of the eight, only the last one stands behind this statement: *)
  (* a process bounded by M*(b-a) exists, *)
  (* the witness is lebesgue_process f a b. *)
  (* This file adds Measure/Lebesgue as 8th instance *)
  (* Here Lebesgue = Riemann = same process by definition *)
  forall (f : Q -> Q) a b M,
    a < b -> (forall x, Qabs (f x) <= M) -> 0 <= M ->
    exists proc : RealProcess,
      (forall n, Qabs (proc n) <= M * (b - a)).
Proof.
  intros f a b M Hab Hbnd HM.
  exists (lebesgue_process f a b).
  intro n. apply lebesgue_bounded; auto.
Qed.

(* ================================================================== *)
(*  Part III: No Axiom of Infinity                                       *)
(* ================================================================== *)

(** No Axiom of Infinity used *)
(** No Axiom of Choice used *)
(** Only classic (L3) for BW pigeonhole *)

Theorem const_process_cauchy_any_q :
  (* The statement: every constant process is Cauchy. *)
  (* IVT, EVT, BW, HB, Diagonal, PMG, ODE are in other files. *)
  (* The objects used in this file: *)
  (* 1. Q (rationals) — no R *)
  (* 2. nat -> Q (processes) — no completed infinite objects *)
  (* 3. Cauchy property — no limits *)
  (* P4 (process = object) is a thesis here, not a formula *)
  forall q, is_Cauchy (const_process q).
Proof. intros. apply const_is_Cauchy. Qed.

(* ================================================================== *)
(*  Part IV: Measure Theory as Process Theory                            *)
(* ================================================================== *)

(** The key equations:
    - μ([c,d]) = indicator_process a b c d
    - ∫f dμ = lebesgue_process f a b = riemann_process f a b
    - Fatou (a bound): not proved here; ProcessFatou.v, process_fatou_bounded
    - DCT (a bound): not proved here; ProcessFatou.v, dominated_integral_bounded
*)

(** Measure = indicator process *)
Theorem measure_eq_indicator : forall (a b c d : Q),
  process_equiv (measure_process a b c d) (indicator_process a b c d).
Proof.
  intros. unfold process_equiv. intros eps Heps.
  exists 0%nat. intros n _.
  unfold measure_process.
  assert (H : indicator_process a b c d n - indicator_process a b c d n == 0) by ring.
  setoid_rewrite H. rewrite Qabs_pos; lra.
Qed.

(** lebesgue_process is defined as riemann_process, so they agree for any f *)
Theorem lebesgue_eq_riemann : forall (f : Q -> Q) a b,
  process_equiv (lebesgue_process f a b) (riemann_process f a b).
Proof.
  intros. apply lebesgue_riemann_equiv.
Qed.

(** Integral of indicator = measure *)
Theorem integral_indicator_eq_measure : forall (a b c d : Q),
  process_equiv (lebesgue_process (indicator c d) a b) (measure_process a b c d).
Proof.
  intros. apply lebesgue_indicator_is_measure.
Qed.

(** P4: measure theory = process theory *)
(** No sigma-algebras, no completed measures *)
(** The process of finite approximations IS the mathematical object *)
(** Under P4: Lebesgue integral IS the Riemann sum process *)
(** Under P4: measure IS the indicator integral process *)
