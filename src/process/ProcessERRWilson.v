(** * ProcessERRWilson.v — Gauge-Invariant Observables from Rule Compositions

    Theory of Systems — Step 3 Phase 18: E/R/R → Gauge Invariance (File 3)

    Elements: paths (edge sequences), Wilson loops, area/perimeter observables
    Roles:    open vs closed paths, gauge-variant vs invariant
    Rules:    triangle, square loops → invariant; one edge changes by g(src) - g(tgt)
    Status:   complete

    Wilson loops = sums of Rules along closed paths (compositions of Rules).
    Invariance is proved for closed loops of three and four edges; that there are
    no other local gauge-invariant observables is not stated.

    STATUS: 12 Qed, 0 Admitted
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import List.
Import ListNotations.

Open Scope Q_scope.

From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessERRSymmetry.
From ToS Require Import process.ProcessERRGauge.

(* ================================================================== *)
(*  Part I: Path Observables  (~8 lemmas)                             *)
(* ================================================================== *)

(** A path is a list of edge indices *)
Definition ERRPath := list nat.

(** Is a path valid in the lattice? *)
Definition is_valid_path (L : LatticeERR) (p : ERRPath) : Prop :=
  forall k, In k p -> (k < lerr_nedges L)%nat.

(** Is a path closed (first src = last tgt)? *)
Definition is_closed_path (L : LatticeERR) (p : ERRPath) : Prop :=
  match p with
  | nil => True
  | e0 :: _ => lerr_edge_tgt L (last p e0) = lerr_edge_src L e0
  end.

(** Is a path connected (each tgt = next src)? *)
Fixpoint is_connected_path (L : LatticeERR) (p : ERRPath) : Prop :=
  match p with
  | nil => True
  | _ :: nil => True
  | e0 :: ((e1 :: _) as rest) =>
    lerr_edge_tgt L e0 = lerr_edge_src L e1 /\ is_connected_path L rest
  end.

(** Wilson loop value = path rule sum for closed paths *)
Definition wilson_loop_value (L : LatticeERR) (p : ERRPath) : Q :=
  path_rule_sum L p.

(** Wilson loop is gauge-invariant for triangle *)
Theorem wilson_triangle_invariant : forall L (g : LocalGaugeTransform) e0 e1 e2,
  lerr_edge_tgt L e0 = lerr_edge_src L e1 ->
  lerr_edge_tgt L e1 = lerr_edge_src L e2 ->
  lerr_edge_tgt L e2 = lerr_edge_src L e0 ->
  path_gauged_sum L g (e0 :: e1 :: e2 :: nil) ==
  wilson_loop_value L (e0 :: e1 :: e2 :: nil).
Proof.
  intros. unfold wilson_loop_value. apply triangle_loop_invariant; auto.
Qed.

(** Wilson loop is gauge-invariant for square *)
Theorem wilson_square_invariant : forall L (g : LocalGaugeTransform) e0 e1 e2 e3,
  lerr_edge_tgt L e0 = lerr_edge_src L e1 ->
  lerr_edge_tgt L e1 = lerr_edge_src L e2 ->
  lerr_edge_tgt L e2 = lerr_edge_src L e3 ->
  lerr_edge_tgt L e3 = lerr_edge_src L e0 ->
  path_gauged_sum L g (e0 :: e1 :: e2 :: e3 :: nil) ==
  wilson_loop_value L (e0 :: e1 :: e2 :: e3 :: nil).
Proof.
  intros. unfold wilson_loop_value. apply square_loop_invariant; auto.
Qed.

(** Open path is NOT gauge invariant: changes by endpoint difference *)
Lemma open_path_gauge_variant : forall L (g : LocalGaugeTransform) e,
  apply_gauge L g e - lerr_edge_rule L e ==
  g (lerr_edge_src L e) - g (lerr_edge_tgt L e).
Proof. intros. apply gauge_edge_difference. Qed.

(** ★ One edge changes by g(src) - g(tgt) under a gauge transform *)
Theorem single_edge_gauge_change :
  (* Proved here: the change of a single open edge *)
  (* Closed loops: wilson_triangle_invariant, wilson_square_invariant *)
  (* Reading: Wilson loops are the natural E/R/R observables *)
  (* That only closed paths are invariant is not stated *)
  forall L g k,
  apply_gauge L g k - lerr_edge_rule L k == g (lerr_edge_src L k) - g (lerr_edge_tgt L k).
Proof. intros. apply gauge_edge_difference. Qed.

(* ================================================================== *)
(*  Part II: Wilson Loops from E/R/R  (~5 lemmas)                     *)
(* ================================================================== *)

(** In E/R/R: a Rule R(i,j) describes how element at i interacts with j *)
(** A path i→j→k→...→i composes Rules: R(i,j), R(j,k), ..., R(z,i) *)
(** The composition (sum) = Wilson loop *)

(** Wilson loop of empty path is 0 *)
Lemma wilson_empty : forall L, wilson_loop_value L nil == 0.
Proof. intros. unfold wilson_loop_value, path_rule_sum. simpl. reflexivity. Qed.

(** Wilson loop of single edge *)
Lemma wilson_single : forall L e,
  wilson_loop_value L (e :: nil) == lerr_edge_rule L e.
Proof.
  intros. unfold wilson_loop_value, path_rule_sum. simpl. ring.
Qed.

(** Wilson loop of concatenated paths *)
(* wilson_concat_sum: tried, not proved; the unfinished attempt is removed. *)

(** Wilson loop composition principle (statement) *)
Theorem wilson_is_rule_composition :
  (* loop_sum L loop_edges = composition of Rules along the loop *)
  (* = the natural E/R/R observable for closed paths *)
  (* Concrete: empty loop is zero, single edge = edge rule *)
  (forall L, wilson_loop_value L nil == 0) /\
  (forall L e, wilson_loop_value L (e :: nil) == lerr_edge_rule L e).
Proof. split; [exact wilson_empty | exact wilson_single]. Qed.

(* ================================================================== *)
(*  Part III: Confinement from E/R/R  (~5 lemmas)                     *)
(* ================================================================== *)

(** Large Wilson loops probe long-distance physics *)

(** Named after the area law |Wilson(a×b)| ~ σ·a·b; the definition asks only: *)
Definition positive_sigma_nonempty_lattice (L : LatticeERR) (sigma : Q) : Prop :=
  0 < sigma /\
  (* sigma is positive and the lattice has an edge; *)
  (* area and loop value do not enter the definition *)
  (0 < lerr_nedges L)%nat.

(** Named after the perimeter law |Wilson(a×b)| ~ μ·2(a+b); the definition asks only: *)
Definition positive_mu_nonempty_lattice (L : LatticeERR) (mu : Q) : Prop :=
  0 < mu /\
  (* mu is positive and the lattice has an edge; *)
  (* perimeter and loop value do not enter the definition *)
  (0 < lerr_nedges L)%nat.

(** Returns the two premises of positive_sigma_nonempty_lattice; confinement is not stated *)
Theorem positive_sigma_nonempty_unfold : forall L sigma,
  positive_sigma_nonempty_lattice L sigma ->
  (* Reading, not proved here: loop decays exponentially with area *)
  (* → linear potential between charges → confinement *)
  0 < sigma /\ (0 < lerr_nedges L)%nat.
Proof. intros L sigma [Hs Hn]. split; auto. Qed.

(** Returns the two premises of positive_mu_nonempty_lattice; deconfinement is not stated *)
Theorem positive_mu_nonempty_unfold : forall L mu,
  positive_mu_nonempty_lattice L mu ->
  (* Reading, not proved here: loop decays with perimeter only *)
  (* → constant potential at large distance → deconfinement *)
  0 < mu /\ (0 < lerr_nedges L)%nat.
Proof. intros L mu [Hm Hn]. split; auto. Qed.

(** ★ Triangle loops are gauge-invariant (the mass gap is not in the statement) *)
Theorem triangle_loop_gauge_invariant :
  (* Reading (horizon, not proved here): *)
  (* PMG > 0 → exponential decay of correlations → area law → confinement, *)
  (* PMG = 0 → power-law decay → perimeter law → deconfinement *)
  (* Proved: the gauged sum over a closed triangle equals the loop value *)
  forall L g e0 e1 e2,
  lerr_edge_tgt L e0 = lerr_edge_src L e1 ->
  lerr_edge_tgt L e1 = lerr_edge_src L e2 ->
  lerr_edge_tgt L e2 = lerr_edge_src L e0 ->
  path_gauged_sum L g (e0 :: e1 :: e2 :: nil) ==
  wilson_loop_value L (e0 :: e1 :: e2 :: nil).
Proof. intros. apply wilson_triangle_invariant; auto. Qed.

(** ★ Square loops are gauge-invariant (completeness of the set is not stated) *)
Theorem square_loop_gauge_invariant :
  (* Not proved here: any local gauge-invariant observable can be expressed *)
  (* in terms of Wilson loops (Mandelstam variables) *)
  (* Reading: the natural observable set from E/R/R: *)
  (* compose Rules along closed paths = probe system structure *)
  (* Proved: the gauged sum over a closed square equals the loop value *)
  forall L g e0 e1 e2 e3,
  lerr_edge_tgt L e0 = lerr_edge_src L e1 ->
  lerr_edge_tgt L e1 = lerr_edge_src L e2 ->
  lerr_edge_tgt L e2 = lerr_edge_src L e3 ->
  lerr_edge_tgt L e3 = lerr_edge_src L e0 ->
  path_gauged_sum L g (e0 :: e1 :: e2 :: e3 :: nil) ==
  wilson_loop_value L (e0 :: e1 :: e2 :: e3 :: nil).
Proof. intros. apply wilson_square_invariant; auto. Qed.

(** A zero gauge shift keeps every edge Rule (gap and area law are not in the statement) *)
Theorem zero_shift_keeps_edge_rule :
  (* Reading (horizon, not proved here): spectral_gap 1 1 0 = 289/384 > 0 *)
  (* → exponential cluster property *)
  (* → area law for Wilson loops *)
  (* → SU(2) confines *)
  (* Proved: the gauge transform with zero shift is identity on edge Rules *)
  forall L k, apply_gauge L (fun _ => 0) k == lerr_edge_rule L k.
Proof. intros. apply gauge_zero_identity. Qed.
