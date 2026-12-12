(** * LineReflection.v — Central symmetry s -> 1 - s and line reflection s -> 1 - conj s, as ToS System
    Elements: points s = (re, im) of the rational complex plane; processes rho : nat -> TComplex;
              the constant process (1/2, 1) as a witness
    Roles:    reflect (s -> 1 - s) is the CENTRAL SYMMETRY about the point 1/2 — the symmetry
              of the functional equation; reflect_line (s -> 1 - conj s) is the MIRROR about the
              line Re = 1/2; the critical line is the fixed set of the mirror and an invariant,
              not pointwise fixed, set of the central symmetry; the point 1/2 is the only fixed
              point of the central symmetry
    Rules:    mirror = conjugation after central symmetry; both maps are involutions and
              isometries of the coordinate-sum distance, hence neither is a contraction;
              the mirror fixes exactly the line, the central symmetry fixes exactly 1/2 and on
              the line acts as conjugation; distance to the mirror image is |2 re - 1|, distance
              to the centrally symmetric image is |2 re - 1| + |2 im|; a process lies on the
              critical line exactly when its distance to its mirror image tends to 0
    Status:   complete. The statement "zeta vanishes" is not used anywhere: the file is about
              the two symmetries of the plane, for an arbitrary predicate of zero.
    STATUS: 45 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

(* ========================================================================= *)
(*  WHY THIS FILE (audit of Part XIII, step 2, 2026-12-05)                   *)
(*                                                                           *)
(*  FunctionalEquation.v defines reflect s := (1 - re s, - im s), that is    *)
(*  s -> 1 - s: the central symmetry about the point 1/2. The pages spoke of *)
(*  it as of the reflection about the line Re = 1/2 and called the line its  *)
(*  set of fixed points. The reflection about the line is another map,       *)
(*  s -> 1 - conj s = (1 - re s, im s); it was not written down.             *)
(*  reflect_fixed_iff compares real parts only.                              *)
(*                                                                           *)
(*  Here (decision of the author 42-a):                                      *)
(*   1. the mirror reflect_line is defined and tied to reflect by            *)
(*      conjugation;                                                         *)
(*   2. fixed points of each map are found: the whole line for the mirror,   *)
(*      the single point 1/2 for the central symmetry;                       *)
(*   3. distance to the image is computed for each map, with the exact       *)
(*      conditions of vanishing;                                             *)
(*   4. the isometry and the absence of contraction are proved for the       *)
(*      mirror as well (for reflect they are in ContractionZeros.v);         *)
(*   5. on processes: lying on the critical line is the same as being fixed  *)
(*      by the mirror in the limit; the same wording with the central        *)
(*      symmetry is strictly stronger: it asks the height to tend to 0;      *)
(*   6. a fourth form of the hypothesis for an arbitrary predicate of zero   *)
(*      (every zero is fixed by the mirror in the limit) is added to the     *)
(*      three forms of RH_Forms.v and proved equivalent to the line form.    *)
(*                                                                           *)
(*  P4 diagnostic "could it be otherwise?": the functional equation forces   *)
(*  the central symmetry. The mirror appears only together with a second     *)
(*  symmetry, conjugation. The line as a fixed set is forced for the mirror  *)
(*  and impossible for the central symmetry. "On the line" for a process is  *)
(*  a role-limit: the distance to the mirror image tends to 0; no completed  *)
(*  object is needed.                                                        *)
(* ========================================================================= *)

From Stdlib Require Import QArith.
From Stdlib Require Import Qabs.
From Stdlib Require Import Lqa.
From Stdlib Require Import Lia.
From Stdlib Require Import ZArith.

From ToS Require Import CauchyReal.
From ToS Require Import stdlib.TComplex.
From ToS Require Import zeta.ZetaZeros.
From ToS Require Import zeta.FunctionalEquation.
From ToS Require Import zeta.RH_Statement.
From ToS Require Import zeta.ContractionZeros.
From ToS Require Import zeta.RH_Forms.

Open Scope Q_scope.

(* ========================================================================= *)
(* SECTION 1: THE MIRROR AND ITS TIE TO THE CENTRAL SYMMETRY                 *)
(* ========================================================================= *)

(** Reflection about the line Re = 1/2: s -> 1 - conj s *)
Definition reflect_line (s : TComplex) : TComplex :=
  mkComplex (1 - tc_re s) (tc_im s).

Lemma reflect_line_re : forall s, tc_re (reflect_line s) == 1 - tc_re s.
Proof. intro s. unfold reflect_line. cbn [tc_re]. reflexivity. Qed.

Lemma reflect_line_im : forall s, tc_im (reflect_line s) == tc_im s.
Proof. intro s. unfold reflect_line. cbn [tc_im]. reflexivity. Qed.

(** The mirror is conjugation after the central symmetry *)
Lemma reflect_line_is_conj_reflect : forall s,
  tc_eq (reflect_line s) (tc_conj (reflect s)).
Proof.
  intro s. unfold tc_eq, reflect_line, tc_conj, reflect. cbn [tc_re tc_im].
  split; ring.
Qed.

(** ... and the central symmetry after conjugation: the two commute *)
Lemma reflect_line_is_reflect_conj : forall s,
  tc_eq (reflect_line s) (reflect (tc_conj s)).
Proof.
  intro s. unfold tc_eq, reflect_line, tc_conj, reflect. cbn [tc_re tc_im].
  split; ring.
Qed.

(** The central symmetry is conjugation after the mirror *)
Lemma reflect_is_conj_reflect_line : forall s,
  tc_eq (reflect s) (tc_conj (reflect_line s)).
Proof.
  intro s. unfold tc_eq, reflect_line, tc_conj, reflect. cbn [tc_re tc_im].
  split; ring.
Qed.

(** The mirror is an involution *)
Lemma reflect_line_involutive : forall s,
  tc_eq (reflect_line (reflect_line s)) s.
Proof.
  intro s. unfold tc_eq, reflect_line. cbn [tc_re tc_im]. split; ring.
Qed.

(* ========================================================================= *)
(* SECTION 2: FIXED POINTS OF EACH MAP                                       *)
(* ========================================================================= *)

(** The mirror fixes exactly the critical line *)
Theorem reflect_line_fixed_iff : forall s,
  tc_eq (reflect_line s) s <-> tc_re s == (1#2).
Proof.
  intro s. unfold tc_eq, reflect_line. cbn [tc_re tc_im]. split.
  - intros [H _]. lra.
  - intro H. split; [lra | reflexivity].
Qed.

(** The central symmetry fixes exactly one point, 1/2 *)
Theorem reflect_fixed_point_unique : forall s,
  tc_eq (reflect s) s <-> (tc_re s == (1#2) /\ tc_im s == 0).
Proof.
  intro s. unfold tc_eq, reflect. cbn [tc_re tc_im]. split.
  - intros [H1 H2]. split; lra.
  - intros [H1 H2]. split; lra.
Qed.

(** The point 1/2 is fixed by the central symmetry *)
Lemma reflect_fixes_half : tc_eq (reflect (mkComplex (1#2) 0)) (mkComplex (1#2) 0).
Proof.
  apply reflect_fixed_point_unique. cbn [tc_re tc_im]. split; reflexivity.
Qed.

(** A point of the line of nonzero height is moved by the central symmetry *)
Theorem reflect_moves_line_points : forall s,
  tc_re s == (1#2) -> ~ tc_im s == 0 -> ~ tc_eq (reflect s) s.
Proof.
  intros s H1 H2 H. apply reflect_fixed_point_unique in H. tauto.
Qed.

(** On the line the central symmetry acts as conjugation *)
Lemma reflect_on_line_is_conj : forall s,
  tc_re s == (1#2) -> tc_eq (reflect s) (tc_conj s).
Proof.
  intros s H. unfold tc_eq, reflect, tc_conj. cbn [tc_re tc_im].
  split; [lra | reflexivity].
Qed.

(** The mirror keeps the line as a set (and every point of it in place) *)
Lemma reflect_line_preserves_line : forall s,
  tc_re s == (1#2) -> tc_re (reflect_line s) == (1#2).
Proof.
  intros s H. unfold reflect_line. cbn [tc_re]. lra.
Qed.

(** The line is not the fixed set of the central symmetry: a witness *)
Theorem line_point_moved_by_central_symmetry :
  exists s, tc_re s == (1#2) /\ ~ tc_eq (reflect s) s.
Proof.
  exists (mkComplex (1#2) 1). cbn [tc_re]. split; [reflexivity|].
  intro H. apply reflect_fixed_point_unique in H. cbn [tc_im] in H.
  destruct H as [_ H]. discriminate H.
Qed.

(* ========================================================================= *)
(* SECTION 3: DISTANCE TO THE IMAGE                                          *)
(* ========================================================================= *)

Lemma qabs_zero_iff : forall a : Q, Qabs a == 0 <-> a == 0.
Proof.
  intro a. split.
  - intro H. assert (Hle : Qabs a <= 0) by (rewrite H; apply Qle_refl).
    apply Qabs_Qle_condition in Hle. lra.
  - intro H. rewrite H. reflexivity.
Qed.

Lemma sum_nonneg_zero : forall a b : Q,
  0 <= a -> 0 <= b -> a + b == 0 -> a == 0 /\ b == 0.
Proof. intros a b Ha Hb H. split; lra. Qed.

Lemma sum_zero : forall a b : Q, a == 0 -> b == 0 -> a + b == 0.
Proof. intros a b Ha Hb. lra. Qed.

Lemma sum_lt_parts : forall a b e : Q,
  0 <= a -> 0 <= b -> a + b < e -> a < e /\ b < e.
Proof. intros a b e Ha Hb H. split; lra. Qed.

Lemma sum_of_halves_lt : forall a b e : Q,
  a < e * (1#2) -> b < e * (1#2) -> a + b < e.
Proof. intros a b e Ha Hb. lra. Qed.

(** Distance from a point to its mirror image *)
Lemma dist_to_reflect_line : forall s,
  euclidean_dist s (reflect_line s) == Qabs (2 * tc_re s - 1).
Proof.
  intro s. unfold euclidean_dist, reflect_line. cbn [tc_re tc_im].
  assert (H1 : tc_re s - (1 - tc_re s) == 2 * tc_re s - 1) by ring.
  assert (H2 : tc_im s - tc_im s == 0) by ring.
  rewrite H1, H2.
  assert (H0 : Qabs 0 == 0) by reflexivity.
  rewrite H0. ring.
Qed.

(** The distance to the mirror image is zero exactly on the line *)
Theorem reflect_line_dist_zero_iff : forall s,
  euclidean_dist s (reflect_line s) == 0 <-> tc_re s == (1#2).
Proof.
  intro s. rewrite dist_to_reflect_line. split.
  - intro H. apply (proj1 (qabs_zero_iff _)) in H. lra.
  - intro H. apply (proj2 (qabs_zero_iff _)). lra.
Qed.

(** The distance to the centrally symmetric image is zero only at 1/2 *)
Theorem reflect_dist_zero_iff : forall s,
  euclidean_dist s (reflect s) == 0 <-> (tc_re s == (1#2) /\ tc_im s == 0).
Proof.
  intro s. rewrite dist_to_reflect. split.
  - intro H. apply sum_nonneg_zero in H; [ | apply Qabs_nonneg | apply Qabs_nonneg ].
    destruct H as [H1 H2].
    apply (proj1 (qabs_zero_iff _)) in H1. apply (proj1 (qabs_zero_iff _)) in H2.
    split; lra.
  - intros [H1 H2]. apply sum_zero; apply (proj2 (qabs_zero_iff _)); lra.
Qed.

(** On the line the distance to the centrally symmetric image is twice the height *)
Lemma reflect_dist_on_line : forall s,
  tc_re s == (1#2) -> euclidean_dist s (reflect s) == 2 * Qabs (tc_im s).
Proof.
  intros s H. rewrite dist_to_reflect.
  assert (H1 : 2 * tc_re s - 1 == 0) by lra.
  rewrite H1. rewrite Qabs_Qmult.
  assert (H0 : Qabs 0 == 0) by reflexivity.
  assert (H2 : Qabs 2 == 2) by reflexivity.
  rewrite H0, H2. ring.
Qed.

(** The mirror image is never farther than the centrally symmetric one *)
Lemma reflect_line_dist_le_reflect_dist : forall s,
  euclidean_dist s (reflect_line s) <= euclidean_dist s (reflect s).
Proof.
  intro s. rewrite dist_to_reflect_line, dist_to_reflect.
  assert (H := Qabs_nonneg (2 * tc_im s)). lra.
Qed.

(* ========================================================================= *)
(* SECTION 4: ISOMETRY, NO CONTRACTION                                       *)
(* ========================================================================= *)

(** The mirror preserves the distance *)
Theorem reflect_line_isometry : forall s t,
  euclidean_dist (reflect_line s) (reflect_line t) == euclidean_dist s t.
Proof.
  intros s t. unfold euclidean_dist, reflect_line. cbn [tc_re tc_im].
  assert (H : 1 - tc_re s - (1 - tc_re t) == - (tc_re s - tc_re t)) by ring.
  rewrite H. rewrite Qabs_opp. reflexivity.
Qed.

(** No isometry of a metric with two points apart is a contraction:
    the statement does not look at which map it is *)
Theorem isometry_is_not_contraction :
  forall (d : CriticalMetric) (f : TComplex -> TComplex),
    (exists s t, 0 < cm_dist d s t) ->
    (forall s t, cm_dist d (f s) (f t) == cm_dist d s t) ->
    ~ exists c, c < 1 /\
        forall s t, cm_dist d (f s) (f t) <= c * cm_dist d s t.
Proof.
  intros d f [s0 [t0 Hpos]] Hiso [c [Hlt1 Hcontr]].
  assert (H1 := Hcontr s0 t0). rewrite Hiso in H1.
  assert (Hstrict : 0 < cm_dist d s0 t0 * (1 - c)).
  { apply Qmult_lt_0_compat; lra. }
  assert (Hnle : cm_dist d s0 t0 * (1 - c) <= 0).
  { setoid_replace (cm_dist d s0 t0 * (1 - c))
      with (cm_dist d s0 t0 - c * cm_dist d s0 t0) by ring.
    lra. }
  lra.
Qed.

(** The mirror is not a contraction *)
Theorem reflect_line_not_contraction_euclidean :
  ~ exists c, c < 1 /\
      forall s t, euclidean_dist (reflect_line s) (reflect_line t) <= c * euclidean_dist s t.
Proof.
  apply (isometry_is_not_contraction euclidean_metric reflect_line).
  - exists (mkComplex 0 0), (mkComplex 1 0). exact euclidean_dist_pos_witness.
  - exact reflect_line_isometry.
Qed.

(** The central symmetry is not a contraction (the bound 0 <= c is not needed) *)
Theorem reflect_not_contraction_any_factor :
  ~ exists c, c < 1 /\
      forall s t, euclidean_dist (reflect s) (reflect t) <= c * euclidean_dist s t.
Proof.
  apply (isometry_is_not_contraction euclidean_metric reflect).
  - exists (mkComplex 0 0), (mkComplex 1 0). exact euclidean_dist_pos_witness.
  - exact reflect_isometry.
Qed.

(* ========================================================================= *)
(* SECTION 5: PROCESSES                                                      *)
(* ========================================================================= *)

(** The mirror applied to a process, stage by stage *)
Definition reflect_line_zero (rho : CauchyComplex) : CauchyComplex :=
  fun n => reflect_line (rho n).

Lemma reflect_line_zero_cauchy : forall rho : CauchyComplex,
  is_cauchy_complex rho -> is_cauchy_complex (reflect_line_zero rho).
Proof.
  intros rho [Hre Him]. split.
  - unfold is_cauchy, cc_re, reflect_line_zero, reflect_line.
    intros eps Heps. destruct (Hre eps Heps) as [N HN].
    exists N. intros m n Hm Hn. specialize (HN m n Hm Hn).
    cbn [tc_re].
    setoid_replace (1 - tc_re (rho m) - (1 - tc_re (rho n)))
      with (-(tc_re (rho m) - tc_re (rho n))) by ring.
    rewrite Qabs_opp. exact HN.
  - unfold is_cauchy, cc_im, reflect_line_zero, reflect_line.
    intros eps Heps. destruct (Him eps Heps) as [N HN].
    exists N. intros m n Hm Hn. specialize (HN m n Hm Hn).
    cbn [tc_im]. exact HN.
Qed.

Lemma reflect_line_zero_critical_strip : forall rho : CauchyComplex,
  in_critical_strip rho -> in_critical_strip (reflect_line_zero rho).
Proof.
  intros rho Hstrip n. unfold reflect_line_zero, reflect_line. cbn [tc_re].
  destruct (Hstrip n) as [Hpos Hlt1]. lra.
Qed.

(** The mirror keeps Cauchy processes of the strip among themselves *)
Lemma reflect_line_zero_in_strip_cauchy : forall rho : CauchyComplex,
  in_strip_cauchy rho -> in_strip_cauchy (reflect_line_zero rho).
Proof.
  intros rho [Hc Hs]. split.
  - apply reflect_line_zero_cauchy. exact Hc.
  - apply reflect_line_zero_critical_strip. exact Hs.
Qed.

(** The mirror keeps processes of the line on the line *)
Lemma reflect_line_zero_on_line : forall rho : CauchyComplex,
  on_critical_line rho -> on_critical_line (reflect_line_zero rho).
Proof.
  intros rho H eps Heps. destruct (H eps Heps) as [N HN].
  exists N. intros n Hn. specialize (HN n Hn).
  unfold reflect_line_zero, reflect_line. cbn [tc_re].
  apply Qabs_Qlt_condition in HN. apply Qabs_Qlt_condition. lra.
Qed.

(** A process is fixed by the mirror in the limit: the distance from a stage
    to its mirror image tends to 0 *)
Definition line_reflection_fixes (rho : CauchyComplex) : Prop :=
  forall eps : Q, 0 < eps ->
    exists N : nat, forall n : nat, (N <= n)%nat ->
      euclidean_dist (rho n) (reflect_line (rho n)) < eps.

(** The same for the central symmetry *)
Definition central_symmetry_fixes (rho : CauchyComplex) : Prop :=
  forall eps : Q, 0 < eps ->
    exists N : nat, forall n : nat, (N <= n)%nat ->
      euclidean_dist (rho n) (reflect (rho n)) < eps.

(** The height of a process tends to 0 *)
Definition height_to_zero (rho : CauchyComplex) : Prop :=
  forall eps : Q, 0 < eps ->
    exists N : nat, forall n : nat, (N <= n)%nat ->
      Qabs (tc_im (rho n)) < eps.

(** "On the critical line" is "fixed by the mirror in the limit" *)
Theorem on_line_iff_line_reflection_fixes : forall rho : CauchyComplex,
  on_critical_line rho <-> line_reflection_fixes rho.
Proof.
  intro rho. unfold on_critical_line, line_reflection_fixes. split.
  - intros H eps Heps.
    assert (Hh : 0 < eps * (1#2)) by lra.
    destruct (H (eps * (1#2)) Hh) as [N HN].
    exists N. intros n Hn. specialize (HN n Hn).
    rewrite dist_to_reflect_line.
    apply Qabs_Qlt_condition in HN. apply Qabs_Qlt_condition. lra.
  - intros H eps Heps.
    destruct (H eps Heps) as [N HN].
    exists N. intros n Hn. specialize (HN n Hn).
    rewrite dist_to_reflect_line in HN.
    apply Qabs_Qlt_condition in HN. apply Qabs_Qlt_condition. lra.
Qed.

(** "Fixed by the central symmetry in the limit" is strictly more:
    on the line AND the height tends to 0 *)
Theorem central_symmetry_fixes_iff : forall rho : CauchyComplex,
  central_symmetry_fixes rho <-> (on_critical_line rho /\ height_to_zero rho).
Proof.
  intro rho. unfold central_symmetry_fixes, on_critical_line, height_to_zero. split.
  - intro H. split; intros eps Heps;
      destruct (H eps Heps) as [N HN]; exists N; intros n Hn;
      specialize (HN n Hn); rewrite dist_to_reflect in HN;
      apply sum_lt_parts in HN; try apply Qabs_nonneg;
      destruct HN as [H1 H2].
    + apply Qabs_Qlt_condition in H1. apply Qabs_Qlt_condition. lra.
    + apply Qabs_Qlt_condition in H2. apply Qabs_Qlt_condition. lra.
  - intros [Hre Him] eps Heps.
    assert (Hq : 0 < eps * (1#4)) by lra.
    destruct (Hre (eps * (1#4)) Hq) as [N1 HN1].
    destruct (Him (eps * (1#4)) Hq) as [N2 HN2].
    exists (Nat.max N1 N2). intros n Hn.
    assert (Hn1 : (N1 <= n)%nat) by lia.
    assert (Hn2 : (N2 <= n)%nat) by lia.
    specialize (HN1 n Hn1). specialize (HN2 n Hn2).
    rewrite dist_to_reflect.
    apply sum_of_halves_lt.
    + apply Qabs_Qlt_condition in HN1. apply Qabs_Qlt_condition. lra.
    + apply Qabs_Qlt_condition in HN2. apply Qabs_Qlt_condition. lra.
Qed.

(** Fixed by the central symmetry in the limit gives fixed by the mirror *)
Corollary central_symmetry_fixes_implies_line_fixes : forall rho : CauchyComplex,
  central_symmetry_fixes rho -> line_reflection_fixes rho.
Proof.
  intros rho H. apply on_line_iff_line_reflection_fixes.
  apply central_symmetry_fixes_iff in H. exact (proj1 H).
Qed.

(** Witness: the constant process (1/2, 1) — on the line, of height 1 *)
Definition half_plus_i : CauchyComplex := cc_const (mkComplex (1#2) 1).

Lemma half_plus_i_in_strip_cauchy : in_strip_cauchy half_plus_i.
Proof.
  apply strip_constant_in_predicate; reflexivity.
Qed.

Lemma half_plus_i_on_line : on_critical_line half_plus_i.
Proof.
  apply constant_on_line_iff. reflexivity.
Qed.

Lemma half_plus_i_line_fixed : line_reflection_fixes half_plus_i.
Proof.
  apply on_line_iff_line_reflection_fixes. exact half_plus_i_on_line.
Qed.

(** The distance from every stage to its centrally symmetric image is 2 *)
Lemma half_plus_i_reflect_dist : forall n : nat,
  euclidean_dist (half_plus_i n) (reflect (half_plus_i n)) == 2.
Proof.
  intro n. unfold half_plus_i, cc_const. reflexivity.
Qed.

Theorem half_plus_i_not_center_fixed : ~ central_symmetry_fixes half_plus_i.
Proof.
  intro H.
  assert (H1 : 0 < 1) by reflexivity.
  destruct (H 1 H1) as [N HN]. specialize (HN N (Nat.le_refl N)).
  rewrite half_plus_i_reflect_dist in HN. discriminate HN.
Qed.

(** The two notions differ on a Cauchy process of the strip that lies on the line *)
Theorem mirror_and_central_symmetry_differ :
  exists rho : CauchyComplex,
    in_strip_cauchy rho /\ on_critical_line rho /\
    line_reflection_fixes rho /\ ~ central_symmetry_fixes rho.
Proof.
  exists half_plus_i.
  split; [exact half_plus_i_in_strip_cauchy|].
  split; [exact half_plus_i_on_line|].
  split; [exact half_plus_i_line_fixed | exact half_plus_i_not_center_fixed].
Qed.

(* ========================================================================= *)
(* SECTION 6: THE FOURTH FORM FOR AN ARBITRARY PREDICATE OF ZERO             *)
(* ========================================================================= *)

Section MirrorForm.

  (** What counts as a zero. Nothing is assumed about it. *)
  Variable is_zero : CauchyComplex -> Prop.

  (** Mirror form: every zero is fixed by the mirror in the limit *)
  Definition RH_mirror_fixed_of : Prop :=
    forall rho : CauchyComplex, is_zero rho -> line_reflection_fixes rho.

  (** The same wording with the central symmetry in place of the mirror *)
  Definition center_fixed_of : Prop :=
    forall rho : CauchyComplex, is_zero rho -> central_symmetry_fixes rho.

  (** The line form and the mirror form say the same thing *)
  Theorem RH_zeros_of_iff_mirror_fixed_of :
    RH_zeros_of is_zero <-> RH_mirror_fixed_of.
  Proof.
    unfold RH_zeros_of, RH_mirror_fixed_of. split; intros H rho Hz.
    - apply on_line_iff_line_reflection_fixes. exact (H rho Hz).
    - apply on_line_iff_line_reflection_fixes. exact (H rho Hz).
  Qed.

  (** The wording with the central symmetry gives the line form ... *)
  Theorem center_fixed_of_implies_zeros_of :
    center_fixed_of -> RH_zeros_of is_zero.
  Proof.
    intros H rho Hz. exact (proj1 (proj1 (central_symmetry_fixes_iff rho) (H rho Hz))).
  Qed.

  (** ... and is refuted by one zero whose height does not tend to 0 *)
  Theorem zero_of_height_refutes_center_fixed : forall rho : CauchyComplex,
    is_zero rho -> ~ height_to_zero rho -> ~ center_fixed_of.
  Proof.
    intros rho Hz Hh H.
    exact (Hh (proj2 (proj1 (central_symmetry_fixes_iff rho) (H rho Hz)))).
  Qed.

End MirrorForm.

(** The four forms together: line, convergence to 1/2, self-reflection of the
    real part, fixed by the mirror — equivalent for every predicate of zero *)
Theorem RH_four_forms_equivalent : forall is_zero : CauchyComplex -> Prop,
  (RH_zeros_of is_zero <-> RH_process_of is_zero) /\
  (RH_zeros_of is_zero <-> RH_fixed_of is_zero) /\
  (RH_zeros_of is_zero <-> RH_mirror_fixed_of is_zero).
Proof.
  intro is_zero.
  destruct (RH_forms_equivalent is_zero) as [H1 [_ H3]].
  split; [exact H1|]. split; [exact H3|].
  exact (RH_zeros_of_iff_mirror_fixed_of is_zero).
Qed.

(** The wording with the central symmetry is strictly stronger than the line
    form: for the strip predicate restricted to the line the line form holds
    and the central wording fails *)
Theorem center_fixed_form_strictly_stronger :
  RH_zeros_of strip_and_on_line /\ ~ center_fixed_of strip_and_on_line.
Proof.
  split; [exact line_restricted_form_holds|].
  intro H. apply half_plus_i_not_center_fixed. apply H.
  split; [exact half_plus_i_in_strip_cauchy | exact half_plus_i_on_line].
Qed.
