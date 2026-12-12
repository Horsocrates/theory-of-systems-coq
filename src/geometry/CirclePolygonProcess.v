(** * CirclePolygonProcess.v — The circle as a PROCESS of inscribed rational
      polygons: nested vertices, shrinking sides, strictly growing areas, an
      explicit Cauchy modulus, and the Archimedes bounds of the limit
      (Part XII, chapters 1, 2 and 6: "Manifold as a process")

    Elements: rational points of the unit circle cpt t = ((1 - t^2)/(1 + t^2),
              2t/(1 + t^2)); a stage — a finite list of such points (a
              polygon); its area by the shoelace formula of
              [ManifoldAsLimit.v] — a rational number.
    Roles:    the parameter t = role-address of a point of the circle; the
              stage number n = role-resolution (parameter step 2^(-n));
              the area of a stage = role-approximation of the area of the
              disc; the limit of the areas = role-limit (no stage attains it).
    Rules:    refinement — the midpoint parameter is inserted into every gap;
              the left half of a polygon is the antipode of the right half.

    ============ E/R/R разбор ============
      Rules (L5): правило измельчения — в каждый промежуток между соседними
                  параметрами вставляется середина; левая половина
                  многоугольника — антиподы правой; площадь — по шнуровке.
      Roles (L4): параметр — роль-адрес точки окружности; номер стадии —
                  роль-разрешение; площадь стадии — роль-приближение площади
                  круга; предел площадей — роль-предел.
      Elements  : конечные рациональные данные (L1 + P4): списки параметров,
                  списки вершин, рациональные площади.
    ДИАГНОСТИКА P4: в прежнем файле [ManifoldAsLimit.v] стояли два
    многоугольника и не связанная с ними схема approx n = 4 − 2·2^(−n) с
    пределом 4. Здесь процесс составлен из самих многоугольников: стадия n —
    список 4·2^n рациональных точек окружности, вершины стадии входят в
    следующую, сторона убывает, площадь строго растёт, ограничена и образует
    процесс Коши с явным модулем (8/3)·4^(−n) — без classic. Ни одна стадия
    не достигает предела; сам предел остаётся роль-пределом: в файле о нём
    доказано, что с шестой стадии площади лежат в границах Архимеда
    223/71 и 22/7.

    PROVED (all closed under the global context):
      - inserting a vertex changes the area by the inserted triangle
        ([shoelace_insert], [shoelace_snoc]); for points of the circle in the
        order of the parameter the triangle is positive, so ★ ANY refinement
        of an inscribed polygon strictly increases the area
        ([inscribed_refinement_grows], [inscribed_refinement_grows_closing]);
      - the process: [circle_polygon n] has 4 * 2^n vertices, all on the
        circle, the vertices of a stage are vertices of the next one
        ([circle_polygon_on_circle], [circle_polygon_length],
        [circle_polygon_nested]); its shoelace area is [poly_area n]
        ([circle_polygon_area]);
      - ★ the areas strictly increase, stay below 4, and later stages differ
        from stage n by at most (8/3) * 4^(-n) ([poly_area_strictly_increasing],
        [poly_area_below_4], [poly_area_modulus]); the area process is Cauchy
        in the sense of [CauchyReal.v] ([poly_area_is_cauchy]);
      - no stage attains any upper bound of the process
        ([strictly_increasing_never_attains], [poly_area_never_attains]);
      - the sides shrink: the squared side of stage n is at most 4 * 4^(-n)
        ([stage_sides_shrink]);
      - ★ the Archimedes bounds: every stage is below 22/7, and from stage 6
        on the areas are above 223/71 ([poly_area_below_22_7],
        [poly_area_archimedes_bounds]);
      - the capstone [circle_is_a_polygon_process];
      - what the scheme [approx] of the earlier file is: its limit is 4, the
        12-gon is none of its stages, its stage 2 exceeds 22/7
        ([approx_tends_to_4], [dodeca_is_no_stage], [approx_2_above_22_7]); the
        12-gon is not a stage of the polygon process either: its area lies
        between those of stages 1 and 2 ([dodeca_is_no_polygon_stage]).

    NOT claimed: that the limit of the areas is the number pi of any other
    file (the formalization has several processes named pi — Leibniz, Machin,
    Archimedes with Newton steps — and no theorem that their limits coincide);
    the perimeter (it needs square roots); a manifold of dimension above one.

    STATUS: 93 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith ZArith Lia List Lqa PeanoNat Qabs Bool.
Import ListNotations.
From ToS Require Import geometry.ManifoldAsLimit.
From ToS Require SeriesConvergence CauchyReal.
From ToS Require stdlib.PythagoreanTriples.
Open Scope Q_scope.

(* ===================================================================== *)
(*  1. Что такое схема approx прежнего файла                                *)
(* ===================================================================== *)

(* ---- 1. the schematic `approx` is not a sequence of circle_polygon areas ---- *)
Lemma approx_closed_form : forall n, 4 - approx n == 2 * half_pow n.
Proof. intro n. unfold approx. ring. Qed.

Lemma approx_1_is_3 : approx 1 == 3.
Proof. vm_compute. reflexivity. Qed.

(* the 12-gon of the file is NOT stage_params 1 of `approx` *)
Lemma dodeca_is_not_stage_1 : ~ approx 1 == shoelace dodeca_pts.
Proof. rewrite approx_1_is_3, dodeca_area. intro H. vm_compute in H. discriminate H. Qed.

(* ... and it is no stage_params at all: approx 0 = 2 < 74/25 < 3 = approx 1 <= approx n *)
Lemma approx_mono : forall n m, (n <= m)%nat -> approx n <= approx m.
Proof.
  intros n m H. induction H as [ | m H IH ].
  - apply Qle_refl.
  - apply Qle_trans with (approx m); [ exact IH | apply Qlt_le_weak, approx_strict_incr ].
Qed.

Theorem dodeca_is_no_stage : forall n, ~ approx n == shoelace dodeca_pts.
Proof.
  intros n H. rewrite dodeca_area in H. destruct n as [ | n ].
  - vm_compute in H. discriminate H.
  - pose proof (approx_mono 1 (S n) ltac:(lia)) as Hm.
    rewrite approx_1_is_3, H in Hm. vm_compute in Hm. apply Hm. reflexivity.
Qed.

(* stage_params 2 of `approx` is 7/2 > 22/7 > pi: it exceeds the area of the disc,
   so it is the area of no inscribed circle_polygon *)
Lemma approx_2_is_7_2 : approx 2 == 7 # 2.
Proof. vm_compute. reflexivity. Qed.
Lemma approx_2_above_22_7 : 22 # 7 < approx 2.
Proof. rewrite approx_2_is_7_2. reflexivity. Qed.

(* the limit of `approx` is 4 (the circumscribed square), not the area of the disc *)
Lemma half_pow_is_Qpow : forall n, half_pow n == SeriesConvergence.Qpow (1 # 2) n.
Proof. induction n as [ | n IH ]; simpl; [ reflexivity | rewrite IH; reflexivity ]. Qed.

Lemma half_pow_decr : forall n m, (n <= m)%nat -> half_pow m <= half_pow n.
Proof.
  intros n m H. induction H as [ | m H IH ].
  - apply Qle_refl.
  - simpl. pose proof (half_pow_pos m). lra.
Qed.

Theorem approx_tends_to_4 : forall eps, 0 < eps ->
  exists N, forall n, (N <= n)%nat -> 0 < 4 - approx n /\ 4 - approx n < eps.
Proof.
  intros eps Heps.
  destruct (SeriesConvergence.Qpow_vanish (1 # 2) (eps * (1 # 2))) as [N HN]; try lra.
  exists N. intros n Hn. rewrite approx_closed_form.
  pose proof (half_pow_pos n) as Hp. pose proof (half_pow_decr N n Hn) as Hd.
  rewrite (half_pow_is_Qpow N) in Hd. split; lra.
Qed.

(* every bound below 4 is eventually exceeded: in particular 22/7 *)
Corollary approx_exceeds_any_bound_below_4 : forall B, B < 4 -> exists n, B < approx n.
Proof.
  intros B HB. destruct (approx_tends_to_4 (4 - B) ltac:(lra)) as [N HN].
  exists N. destruct (HN N (Nat.le_refl N)) as [_ H]. lra.
Qed.

(* the fourth conjunct of the capstone follows from the second for ANY sequence *)
Lemma capstone_conjunct_4_from_2 : forall a : nat -> Q,
  StrictlyIncreasing a -> forall n, exists m, a n < a m.
Proof. exact no_maximal_stage. Qed.

(* the vertices of the square are vertices of the 12-gon (it IS a refinement) *)
Theorem square_vertices_in_dodeca : incl square_pts dodeca_pts.
Proof.
  intros p Hp. unfold square_pts in Hp. unfold dodeca_pts. simpl in Hp. simpl.
  destruct Hp as [ H | [ H | [ H | [ H | [] ] ] ] ]; subst p; tauto.
Qed.

(* ---- 2. inserting a vertex: the area changes by the inserted triangle ---- *)
(* twice the signed area of the triangle a b c *)
Definition tri2 (a b c : Pt) : Q := cross a b + cross b c - cross a c.

Lemma sl_insert : forall hd l1 cur a p b l2,
  sl hd cur (l1 ++ a :: p :: b :: l2) == sl hd cur (l1 ++ a :: b :: l2) + tri2 a p b.
Proof.
  intros hd l1. induction l1 as [ | x l1 IH ]; intros cur a p b l2.
  - simpl. unfold tri2. ring.
  - simpl. rewrite IH. ring.
Qed.

(* general: a vertex p inserted between consecutive vertices a, b *)
Theorem shoelace_insert : forall l1 a p b l2,
  shoelace (l1 ++ a :: p :: b :: l2)
  == shoelace (l1 ++ a :: b :: l2) + (1 # 2) * tri2 a p b.
Proof.
  intros l1 a p b l2. destruct l1 as [ | x l1 ].
  - simpl. unfold tri2. ring.
  - simpl. rewrite sl_insert. ring.
Qed.

Lemma cpp_last_cons : forall (X : Type) (l : list X) (x d : X), last (x :: l) d = last l x.
Proof.
  intros X l. induction l as [ | y l IH ]; intros x d.
  - reflexivity.
  - change (last (x :: y :: l) d) with (last (y :: l) d). rewrite (IH y d), (IH y x).
    reflexivity.
Qed.

Lemma sl_snoc : forall hd l cur p,
  sl hd cur (l ++ [p]) == sl hd cur l + tri2 (last l cur) p hd.
Proof.
  intros hd l. induction l as [ | x l IH ]; intros cur p.
  - simpl. unfold tri2. ring.
  - change (sl hd cur ((x :: l) ++ [p])) with (cross cur x + sl hd x (l ++ [p])).
    rewrite IH. rewrite cpp_last_cons. simpl. ring.
Qed.

(* general: a vertex p inserted on the closing edge (after the last vertex) *)
Theorem shoelace_snoc : forall hd l p,
  shoelace (hd :: l ++ [p]) == shoelace (hd :: l) + (1 # 2) * tri2 (last l hd) p hd.
Proof. intros hd l p. simpl. rewrite sl_snoc. ring. Qed.

(* ---- 3. rational points of the circle and the inserted triangle ---- *)
Definition cpt (t : Q) : Pt := ((1 - t * t) / (1 + t * t), (2 * t) / (1 + t * t)).

Lemma cpp_sq_nonneg : forall t : Q, 0 <= t * t.
Proof.
  intro t. destruct (Qlt_le_dec t 0) as [ H | H ].
  - setoid_replace (t * t) with ((- t) * (- t)) by ring.
    apply Qmult_le_0_compat; lra.
  - apply Qmult_le_0_compat; exact H.
Qed.

Lemma cpt_den_pos : forall t : Q, 0 < 1 + t * t.
Proof. intro t. pose proof (cpp_sq_nonneg t) as H. lra. Qed.

Lemma cpt_den_nz : forall t : Q, ~ 1 + t * t == 0.
Proof. intros t H. pose proof (cpt_den_pos t). lra. Qed.

Theorem cpt_on_circle : forall t, on_circle (cpt t).
Proof. intro t. unfold on_circle, cpt. simpl. field. apply cpt_den_nz. Qed.

Lemma cross_cpt : forall s t,
  cross (cpt s) (cpt t) == 2 * (t - s) * (1 + s * t) / ((1 + s * s) * (1 + t * t)).
Proof.
  intros s t. unfold cross, cpt. simpl. field. split; apply cpt_den_nz.
Qed.

Lemma tri2_cpt : forall s m t,
  tri2 (cpt s) (cpt m) (cpt t)
  == 4 * (m - s) * (t - m) * (t - s) / ((1 + s * s) * (1 + m * m) * (1 + t * t)).
Proof.
  intros s m t. unfold tri2, cross, cpt. simpl. field.
  split; [ | split ]; apply cpt_den_nz.
Qed.

Lemma cpp_Qdiv_pos : forall a b, 0 < a -> 0 < b -> 0 < a / b.
Proof.
  intros a b Ha Hb. unfold Qdiv. apply Qmult_lt_0_compat; [ exact Ha | ].
  apply Qinv_lt_0_compat. exact Hb.
Qed.

(* three points of the circle in the order of the parameter: positive triangle *)
Theorem tri2_cpt_pos : forall s m t, s < m -> m < t -> 0 < tri2 (cpt s) (cpt m) (cpt t).
Proof.
  intros s m t H1 H2. rewrite tri2_cpt. apply cpp_Qdiv_pos.
  - apply Qmult_lt_0_compat; [ apply Qmult_lt_0_compat; [ | lra ] | lra ].
    apply Qmult_lt_0_compat; lra.
  - apply Qmult_lt_0_compat; [ apply Qmult_lt_0_compat | ]; apply cpt_den_pos.
Qed.

(* the same on the closing arc: the new parameter lies beyond the last one *)
Theorem tri2_cpt_pos_closing : forall s m t, t < s -> s < m -> 0 < tri2 (cpt s) (cpt m) (cpt t).
Proof.
  intros s m t H1 H2. rewrite tri2_cpt. apply cpp_Qdiv_pos.
  - setoid_replace (4 * (m - s) * (t - m) * (t - s))
      with (4 * (m - s) * ((m - t) * (s - t))) by ring.
    apply Qmult_lt_0_compat; [ apply Qmult_lt_0_compat; lra | ].
    apply Qmult_lt_0_compat; lra.
  - apply Qmult_lt_0_compat; [ apply Qmult_lt_0_compat | ]; apply cpt_den_pos.
Qed.

(* ★ refinement strictly increases the area — for ANY circle_polygon having two consecutive
   vertices cpt s, cpt t on the circle and any rational parameter m between them *)
Theorem inscribed_refinement_grows : forall l1 s m t l2, s < m -> m < t ->
  shoelace (l1 ++ cpt s :: cpt t :: l2) < shoelace (l1 ++ cpt s :: cpt m :: cpt t :: l2).
Proof.
  intros l1 s m t l2 H1 H2. rewrite shoelace_insert.
  pose proof (tri2_cpt_pos s m t H1 H2). lra.
Qed.

Theorem inscribed_refinement_grows_closing : forall s0 l s m, s0 < s -> s < m ->
  last l (cpt s0) = cpt s ->
  shoelace (cpt s0 :: l) < shoelace (cpt s0 :: l ++ [cpt m]).
Proof.
  intros s0 l s m H1 H2 Hl. rewrite shoelace_snoc. rewrite Hl.
  pose proof (tri2_cpt_pos_closing s m s0 H1 H2). lra.
Qed.

(* the 12-gon of the file is obtained from the square by such insertions; e.g. the
   first step: (4/5, 3/5) = cpt (1/3) between (1,0) = cpt 0 and (0,1) = cpt 1 *)
Lemma cpt_values :
  fst (cpt 0) == 1 /\ snd (cpt 0) == 0 /\ fst (cpt 1) == 0 /\ snd (cpt 1) == 1 /\
  fst (cpt (1 # 3)) == 4 # 5 /\ snd (cpt (1 # 3)) == 3 # 5 /\
  fst (cpt (1 # 2)) == 3 # 5 /\ snd (cpt (1 # 2)) == 4 # 5.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ---- 4. a real process of inscribed rational polygons ---- *)
(* cfan s l: sum of cross (cpt s_i) (cpt s_{i+1}) along the parameters s :: l *)
Fixpoint cfan (s : Q) (l : list Q) : Q :=
  match l with [] => 0 | t :: tl => cross (cpt s) (cpt t) + cfan t tl end.

(* insert the midpoint parameter into every gap *)
Fixpoint refine_params (s : Q) (l : list Q) : list Q :=
  match l with [] => [] | t :: tl => ((s + t) / 2) :: t :: refine_params t tl end.

Fixpoint incr_params (s : Q) (l : list Q) : Prop :=
  match l with [] => True | t :: tl => s < t /\ incr_params t tl end.

(* parameters of stage_params n, after the first parameter -1 *)
Fixpoint stage_params (n : nat) : list Q :=
  match n with O => [0; 1] | S k => refine_params (-1) (stage_params k) end.

(* the area of the stage_params-n circle_polygon (see circle_polygon_area below) *)
Definition poly_area (n : nat) : Q := cfan (-1) (stage_params n).

Fixpoint refine_gains (s : Q) (l : list Q) : Q :=
  match l with [] => 0 | t :: tl => tri2 (cpt s) (cpt ((s + t) / 2)) (cpt t) + refine_gains t tl end.

Lemma cfan_refine : forall l s, cfan s (refine_params s l) == cfan s l + refine_gains s l.
Proof.
  induction l as [ | t tl IH ]; intro s; simpl.
  - ring.
  - rewrite IH. unfold tri2. ring.
Qed.

Lemma cpp_mid_between : forall s t, s < t -> s < (s + t) / 2 /\ (s + t) / 2 < t.
Proof.
  intros s t H.
  assert (E : (s + t) / 2 == (s + t) * (1 # 2)) by (field).
  rewrite E. split; lra.
Qed.

Lemma refine_gains_pos : forall l s, l <> [] -> incr_params s l -> 0 < refine_gains s l.
Proof.
  induction l as [ | t tl IH ]; intros s Hne Hi.
  - contradiction.
  - destruct Hi as [Hst Hi]. simpl.
    destruct (cpp_mid_between s t Hst) as [M1 M2].
    pose proof (tri2_cpt_pos s ((s + t) / 2) t M1 M2) as Hpos.
    destruct tl as [ | u tl' ].
    + simpl. lra.
    + assert (0 < refine_gains t (u :: tl')) by (apply IH; [ discriminate | exact Hi ]). lra.
Qed.

Lemma incr_params_refine : forall l s, incr_params s l -> incr_params s (refine_params s l).
Proof.
  induction l as [ | t tl IH ]; intros s Hi; simpl.
  - exact I.
  - destruct Hi as [Hst Hi]. destruct (cpp_mid_between s t Hst) as [M1 M2].
    split; [ exact M1 | split; [ exact M2 | apply IH; exact Hi ] ].
Qed.

Lemma stage_params_incr : forall n, incr_params (-1) (stage_params n).
Proof.
  induction n as [ | n IH ].
  - simpl. repeat split; reflexivity.
  - simpl. apply incr_params_refine. exact IH.
Qed.

Lemma refine_params_nonempty : forall l s, l <> [] -> refine_params s l <> [].
Proof. intros l s H. destruct l; [ contradiction | simpl; discriminate ]. Qed.

Lemma stage_params_nonempty : forall n, stage_params n <> [].
Proof.
  induction n as [ | n IH ]; simpl; [ discriminate | apply refine_params_nonempty; exact IH ].
Qed.

(* ★ the area strictly grows at every refinement step *)
Theorem poly_area_strictly_increasing : StrictlyIncreasing poly_area.
Proof.
  intro n. unfold poly_area. simpl stage_params. rewrite cfan_refine.
  pose proof (refine_gains_pos (stage_params n) (-1) (stage_params_nonempty n) (stage_params_incr n)). lra.
Qed.

(* every vertex of a stage_params is a vertex of the next one *)
Lemma refine_params_incl : forall l s x, In x l -> In x (refine_params s l).
Proof.
  induction l as [ | t tl IH ]; intros s x H; simpl in *.
  - contradiction.
  - destruct H as [ H | H ]; [ right; left; exact H | right; right; apply IH; exact H ].
Qed.

Theorem stage_params_nested : forall n, incl (stage_params n) (stage_params (S n)).
Proof. intros n x H. simpl. apply refine_params_incl. exact H. Qed.

(* the last parameter is always 1 *)
Lemma last_refine_params : forall l s, last (refine_params s l) s = last l s.
Proof.
  induction l as [ | t tl IH ]; intro s.
  - reflexivity.
  - simpl refine_params. rewrite cpp_last_cons. rewrite cpp_last_cons.
    rewrite IH. rewrite cpp_last_cons. reflexivity.
Qed.

Lemma stage_params_last : forall n, last (stage_params n) (-1) = 1.
Proof.
  induction n as [ | n IH ].
  - reflexivity.
  - simpl stage_params. rewrite last_refine_params. exact IH.
Qed.

(* one side: cross (cpt s) (cpt t) <= 2 (t - s) *)
Lemma cross_cpt_le : forall s t, s <= t -> cross (cpt s) (cpt t) <= 2 * (t - s).
Proof.
  intros s t Hst. rewrite cross_cpt.
  assert (Hd : 0 < (1 + s * s) * (1 + t * t))
    by (apply Qmult_lt_0_compat; apply cpt_den_pos).
  apply Qle_shift_div_r; [ exact Hd | ].
  assert (K : 0 <= (1 + s * s) * (1 + t * t) - (1 + s * t)).
  { setoid_replace ((1 + s * s) * (1 + t * t) - (1 + s * t))
      with ((s - t * (1 # 2)) * (s - t * (1 # 2)) + (3 # 4) * (t * t) + (s * t) * (s * t))
      by ring.
    pose proof (cpp_sq_nonneg (s - t * (1 # 2))) as H1.
    pose proof (cpp_sq_nonneg t) as H2. pose proof (cpp_sq_nonneg (s * t)) as H3.
    lra. }
  assert (G : 0 <= 2 * (t - s) * ((1 + s * s) * (1 + t * t) - (1 + s * t))).
  { apply Qmult_le_0_compat; [ lra | exact K ]. }
  setoid_replace (2 * (t - s) * ((1 + s * s) * (1 + t * t) - (1 + s * t)))
    with (2 * (t - s) * ((1 + s * s) * (1 + t * t)) - 2 * (t - s) * (1 + s * t)) in G by ring.
  lra.
Qed.

Lemma cfan_le : forall l s, incr_params s l -> cfan s l <= 2 * (last l s - s).
Proof.
  induction l as [ | t tl IH ]; intros s Hi.
  - simpl. lra.
  - destruct Hi as [Hst Hi]. simpl cfan. rewrite cpp_last_cons.
    pose proof (IH t Hi) as H1.
    pose proof (cross_cpt_le s t (Qlt_le_weak _ _ Hst)) as H2. lra.
Qed.

(* ★ bounded by 4, the area of the circumscribed square *)
Theorem poly_area_bounded : BoundedBy poly_area 4.
Proof.
  intro n. unfold poly_area. pose proof (cfan_le (stage_params n) (-1) (stage_params_incr n)) as H.
  rewrite stage_params_last in H. lra.
Qed.

Theorem poly_area_below_4 : forall n, poly_area n < 4.
Proof.
  intro n. apply Qlt_le_trans with (poly_area (S n)); [ apply poly_area_strictly_increasing | apply poly_area_bounded ].
Qed.

(* the first stages *)
Theorem poly_area_values : poly_area 0 == 2 /\ poly_area 1 == 14 # 5 /\ poly_area 2 == 6486 # 2125.
Proof. repeat split; vm_compute; reflexivity. Qed.

Theorem poly_area_0_is_the_square : poly_area 0 == shoelace square_pts.
Proof. rewrite square_area. vm_compute. reflexivity. Qed.

(* no stage_params attains any upper bound of the process: whatever bounds all the stages
   (in particular the area of the disc) is strictly above each of them *)
Theorem strictly_increasing_never_attains : forall (a : nat -> Q) (L : Q),
  StrictlyIncreasing a -> (forall n, a n <= L) -> forall n, a n < L.
Proof.
  intros a L Hinc Hb n. apply Qlt_le_trans with (a (S n)); [ apply Hinc | apply Hb ].
Qed.

(* ---- 5. the stages as actual vertex lists; their shoelace area is poly_area n ---- *)
Definition antipode (p : Pt) : Pt := (- fst p, - snd p).

Fixpoint cpath (cur : Pt) (rest : list Pt) : Q :=
  match rest with [] => 0 | q :: tl => cross cur q + cpath q tl end.

Lemma sl_cpath : forall hd rest cur,
  sl hd cur rest == cpath cur rest + cross (last rest cur) hd.
Proof.
  intros hd rest. induction rest as [ | q tl IH ]; intro cur.
  - simpl. ring.
  - change (sl hd cur (q :: tl)) with (cross cur q + sl hd q tl).
    rewrite IH. rewrite cpp_last_cons. simpl. ring.
Qed.

Lemma cpath_app : forall l1 l2 cur,
  cpath cur (l1 ++ l2) == cpath cur l1 + cpath (last l1 cur) l2.
Proof.
  induction l1 as [ | q l1 IH ]; intros l2 cur.
  - simpl. ring.
  - change (cpath cur ((q :: l1) ++ l2)) with (cross cur q + cpath q (l1 ++ l2)).
    rewrite IH. rewrite cpp_last_cons. simpl. ring.
Qed.

Lemma cross_antipode : forall p q, cross (antipode p) (antipode q) == cross p q.
Proof. intros p q. unfold cross, antipode. simpl. ring. Qed.

Lemma cross_antipode_swap : forall p q, cross (antipode p) q == cross p (antipode q).
Proof. intros p q. unfold cross, antipode. simpl. ring. Qed.

Lemma cpath_antipode : forall l c, cpath (antipode c) (map antipode l) == cpath c l.
Proof.
  induction l as [ | q l IH ]; intro c; simpl.
  - reflexivity.
  - rewrite IH, cross_antipode. reflexivity.
Qed.

Lemma cpp_last_map : forall (X Y : Type) (f : X -> Y) (l : list X) (d : X),
  last (map f l) (f d) = f (last l d).
Proof.
  intros X Y f l. induction l as [ | x l IH ]; intro d.
  - reflexivity.
  - change (map f (x :: l)) with (f x :: map f l).
    rewrite !cpp_last_cons. apply IH.
Qed.

Lemma cpp_last_app_cons : forall (X : Type) (l1 l2 : list X) (x d : X),
  last (l1 ++ x :: l2) d = last l2 x.
Proof.
  intros X l1. induction l1 as [ | y l1 IH ]; intros l2 x d.
  - simpl app. apply cpp_last_cons.
  - change ((y :: l1) ++ x :: l2) with (y :: (l1 ++ x :: l2)).
    rewrite cpp_last_cons. apply IH.
Qed.

Lemma cfan_cpath : forall l s, cfan s l = cpath (cpt s) (map cpt l).
Proof.
  induction l as [ | t tl IH ]; intro s; simpl; [ reflexivity | rewrite IH; reflexivity ].
Qed.

(* the points of the right half_pts-circle, between (0,-1) and (0,1) exclusive *)
Definition half_pts (n : nat) : list Pt := map cpt (removelast (stage_params n)).

(* stage_params n as a circle_polygon: (0,-1), right half_pts, (0,1), left half_pts (the antipodes) *)
Definition circle_polygon (n : nat) : list Pt :=
  cpt (-1) :: half_pts n ++ antipode (cpt (-1)) :: map antipode (half_pts n).

Lemma cross_to_top : forall a, cross a (antipode (cpt (-1))) == cross a (cpt 1).
Proof.
  intro a. unfold cross.
  assert (E1 : fst (antipode (cpt (-1))) == fst (cpt 1)) by (vm_compute; reflexivity).
  assert (E2 : snd (antipode (cpt (-1))) == snd (cpt 1)) by (vm_compute; reflexivity).
  rewrite E1, E2. reflexivity.
Qed.

Lemma cfan_split_last : forall l s, l <> [] ->
  cfan s l == cpath (cpt s) (map cpt (removelast l))
             + cross (last (map cpt (removelast l)) (cpt s)) (cpt (last l s)).
Proof.
  intros l s H. pose proof (app_removelast_last s H) as E.
  remember (removelast l) as r eqn:Hr. remember (last l s) as z eqn:Hz.
  rewrite E. rewrite cfan_cpath. rewrite map_app. rewrite cpath_app. simpl. ring.
Qed.

(* ★ the shoelace area (the formula of ManifoldAsLimit.v) of the stage_params-n circle_polygon *)
Theorem circle_polygon_area : forall n, shoelace (circle_polygon n) == poly_area n.
Proof.
  intro n. unfold poly_area. rewrite (cfan_split_last (stage_params n) (-1) (stage_params_nonempty n)).
  rewrite stage_params_last. fold (half_pts n).
  unfold circle_polygon, shoelace. rewrite sl_cpath. rewrite cpath_app.
  rewrite cpp_last_app_cons.
  change (cpath (last (half_pts n) (cpt (-1))) (antipode (cpt (-1)) :: map antipode (half_pts n)))
    with (cross (last (half_pts n) (cpt (-1))) (antipode (cpt (-1))) + cpath (antipode (cpt (-1))) (map antipode (half_pts n))).
  rewrite cpath_antipode. rewrite (cpp_last_map Pt Pt antipode (half_pts n) (cpt (-1))).
  rewrite cross_antipode_swap. rewrite cross_to_top. ring.
Qed.

Lemma antipode_on_circle : forall p, on_circle p -> on_circle (antipode p).
Proof.
  intros p H. unfold on_circle, antipode in *. simpl.
  setoid_replace (- fst p * - fst p + - snd p * - snd p)
    with (fst p * fst p + snd p * snd p) by ring. exact H.
Qed.

(* every vertex of every stage_params is a rational point of the unit circle *)
Theorem circle_polygon_on_circle : forall n, Forall on_circle (circle_polygon n).
Proof.
  intro n. unfold circle_polygon, half_pts. apply Forall_cons; [ apply cpt_on_circle | ].
  apply Forall_app. split.
  - apply Forall_forall. intros p Hp. apply in_map_iff in Hp.
    destruct Hp as [t [E _]]. subst p. apply cpt_on_circle.
  - apply Forall_cons; [ apply antipode_on_circle, cpt_on_circle | ].
    apply Forall_forall. intros p Hp. apply in_map_iff in Hp.
    destruct Hp as [q [E Hq]]. subst p. apply antipode_on_circle.
    apply in_map_iff in Hq. destruct Hq as [t [E _]]. subst q. apply cpt_on_circle.
Qed.

Lemma stage_params_length : forall n, length (stage_params n) = Nat.pow 2 (S n).
Proof.
  assert (R : forall l s, length (refine_params s l) = (2 * length l)%nat).
  { induction l as [ | t tl IH ]; intro s; simpl; [ reflexivity | rewrite IH; lia ]. }
  induction n as [ | n IH ].
  - reflexivity.
  - simpl stage_params. rewrite R, IH. simpl. lia.
Qed.

Lemma cpp_removelast_len : forall (X : Type) (l : list X) (d : X), l <> [] ->
  length l = S (length (removelast l)).
Proof.
  intros X l d H. pose proof (app_removelast_last d H) as E.
  remember (removelast l) as r eqn:Hr. rewrite E. rewrite length_app. simpl. lia.
Qed.

(* stage_params n has 4 * 2^n vertices: square, octagon, 16-gon, ... *)
Theorem circle_polygon_length : forall n, length (circle_polygon n) = (4 * Nat.pow 2 n)%nat.
Proof.
  intro n. unfold circle_polygon, half_pts. simpl length. rewrite length_app. simpl length.
  rewrite !length_map.
  pose proof (cpp_removelast_len Q (stage_params n) (-1) (stage_params_nonempty n)) as E.
  rewrite stage_params_length in E. rewrite Nat.pow_succ_r' in E. lia.
Qed.

Example circle_polygon_1_area : shoelace (circle_polygon 1) == 14 # 5.
Proof. vm_compute. reflexivity. Qed.

(* ---- 6. the areas form a Cauchy process with an explicit modulus ---- *)
Fixpoint gaps_le (h s : Q) (l : list Q) : Prop :=
  match l with [] => True | t :: tl => t - s <= h /\ gaps_le h t tl end.

Lemma gaps_refine_params : forall l h s,
  incr_params s l -> gaps_le h s l -> gaps_le ((1 # 2) * h) s (refine_params s l).
Proof.
  induction l as [ | t tl IH ]; intros h s Hi Hg; simpl.
  - exact I.
  - destruct Hi as [Hst Hi]. destruct Hg as [Hts Hg].
    assert (E : (s + t) / 2 == (s + t) * (1 # 2)) by field.
    split; [ rewrite E; lra | split; [ rewrite E; lra | apply IH; assumption ] ].
Qed.

Lemma stage_params_gaps : forall n, gaps_le (half_pow n) (-1) (stage_params n).
Proof.
  induction n as [ | n IH ].
  - simpl. repeat split; vm_compute; discriminate.
  - simpl stage_params. simpl half_pow. apply gaps_refine_params; [ apply stage_params_incr | exact IH ].
Qed.

Lemma cpp_one_le_mult : forall a b : Q, 1 <= a -> 1 <= b -> 1 <= a * b.
Proof.
  intros a b Ha Hb.
  assert (H : 0 <= (a - 1) * b) by (apply Qmult_le_0_compat; lra).
  setoid_replace ((a - 1) * b) with (a * b - b) in H by ring. lra.
Qed.

(* the triangle inserted at the midpoint parameter: at most h^2 (t - s) *)
Lemma tri2_mid_le : forall s t h, s < t -> t - s <= h ->
  tri2 (cpt s) (cpt ((s + t) / 2)) (cpt t) <= h * h * (t - s).
Proof.
  intros s t h Hst Hh. rewrite tri2_cpt.
  set (m := (s + t) / 2).
  set (D := (1 + s * s) * (1 + m * m) * (1 + t * t)).
  assert (HD : 1 <= D).
  { unfold D. apply cpp_one_le_mult; [ apply cpp_one_le_mult | ];
      match goal with |- 1 <= 1 + ?x * ?x => pose proof (cpp_sq_nonneg x); lra end. }
  apply Qle_shift_div_r; [ lra | ].
  assert (EN : 4 * (m - s) * (t - m) * (t - s) == (t - s) * (t - s) * (t - s))
    by (unfold m; field).
  rewrite EN.
  assert (H1 : (t - s) * (t - s) <= h * h).
  { assert (G : 0 <= (h - (t - s)) * (h + (t - s))) by (apply Qmult_le_0_compat; lra).
    setoid_replace ((h - (t - s)) * (h + (t - s))) with (h * h - (t - s) * (t - s)) in G by ring.
    lra. }
  assert (H2 : (t - s) * (t - s) * (t - s) <= h * h * (t - s)).
  { apply Qmult_le_compat_r; [ exact H1 | lra ]. }
  assert (H3 : 0 <= h * h * (t - s) * (D - 1)).
  { apply Qmult_le_0_compat; [ | lra ].
    apply Qmult_le_0_compat; [ apply cpp_sq_nonneg | lra ]. }
  setoid_replace (h * h * (t - s) * (D - 1)) with (h * h * (t - s) * D - h * h * (t - s)) in H3
    by ring.
  lra.
Qed.

Lemma refine_gains_le : forall l s h, incr_params s l -> gaps_le h s l ->
  refine_gains s l <= h * h * (last l s - s).
Proof.
  induction l as [ | t tl IH ]; intros s h Hi Hg.
  - simpl. lra.
  - destruct Hi as [Hst Hi]. destruct Hg as [Hts Hg]. simpl refine_gains.
    rewrite cpp_last_cons.
    pose proof (IH t h Hi Hg) as H1. pose proof (tri2_mid_le s t h Hst Hts) as H2.
    setoid_replace (h * h * (last tl t - s))
      with (h * h * (t - s) + h * h * (last tl t - t)) by ring.
    lra.
Qed.

(* one refinement step adds at most 2 * 4^(-n) *)
Theorem poly_area_step_le : forall n, poly_area (S n) - poly_area n <= 2 * (half_pow n * half_pow n).
Proof.
  intro n. unfold poly_area. simpl stage_params. rewrite cfan_refine.
  pose proof (refine_gains_le (stage_params n) (-1) (half_pow n) (stage_params_incr n) (stage_params_gaps n)) as H.
  rewrite stage_params_last in H.
  setoid_replace (half_pow n * half_pow n * (1 - -1)) with (2 * (half_pow n * half_pow n)) in H
    by ring.
  lra.
Qed.

Lemma poly_area_diff_le : forall k n,
  poly_area (n + k) - poly_area n
  <= (8 # 3) * (half_pow n * half_pow n - half_pow (n + k) * half_pow (n + k)).
Proof.
  induction k as [ | k IH ]; intro n.
  - rewrite Nat.add_0_r. lra.
  - rewrite Nat.add_succ_r. pose proof (IH n) as H1. pose proof (poly_area_step_le (n + k)) as H2.
    simpl half_pow.
    setoid_replace ((1 # 2) * half_pow (n + k) * ((1 # 2) * half_pow (n + k)))
      with ((1 # 4) * (half_pow (n + k) * half_pow (n + k))) by ring.
    lra.
Qed.

Lemma poly_area_mono : forall n m, (n <= m)%nat -> poly_area n <= poly_area m.
Proof.
  intros n m H. induction H as [ | m H IH ].
  - apply Qle_refl.
  - apply Qle_trans with (poly_area m); [ exact IH | apply Qlt_le_weak, poly_area_strictly_increasing ].
Qed.

(* ★ explicit modulus: later stages differ from stage_params n by at most (8/3) * 4^(-n) *)
Theorem poly_area_modulus : forall n m, (n <= m)%nat ->
  0 <= poly_area m - poly_area n /\ poly_area m - poly_area n <= (8 # 3) * (half_pow n * half_pow n).
Proof.
  intros n m H. split.
  - pose proof (poly_area_mono n m H). lra.
  - replace m with (n + (m - n))%nat by lia.
    pose proof (poly_area_diff_le (m - n) n) as H1.
    pose proof (cpp_sq_nonneg (half_pow (n + (m - n)))) as H2. lra.
Qed.

Lemma half_pow_le_1 : forall n, half_pow n <= 1.
Proof. intro n. pose proof (half_pow_decr 0 n ltac:(lia)) as H. simpl in H. exact H. Qed.

(* ★ the area process is Cauchy (definition of CauchyReal.v), without classic *)
Theorem poly_area_is_cauchy : CauchyReal.is_cauchy poly_area.
Proof.
  intros eps Heps.
  destruct (SeriesConvergence.Qpow_vanish (1 # 2) (eps * (3 # 8))) as [N HN]; try lra.
  rewrite <- half_pow_is_Qpow in HN.
  assert (B : forall n m, (N <= n)%nat -> (n <= m)%nat -> Qabs (poly_area m - poly_area n) < eps).
  { intros n m Hn Hm. destruct (poly_area_modulus n m Hm) as [M1 M2].
    rewrite Qabs_pos by exact M1.
    pose proof (half_pow_decr N n Hn) as Hd. pose proof (half_pow_pos n) as Hp.
    pose proof (half_pow_le_1 n) as H1.
    assert (Hsq : half_pow n * half_pow n <= half_pow n).
    { assert (G : 0 <= half_pow n * (1 - half_pow n)) by (apply Qmult_le_0_compat; lra).
      setoid_replace (half_pow n * (1 - half_pow n))
        with (half_pow n - half_pow n * half_pow n) in G by ring. lra. }
    lra. }
  exists N. intros m n Hm Hn.
  destruct (Nat.le_ge_cases n m) as [ H | H ].
  - apply B; assumption.
  - setoid_replace (poly_area m - poly_area n) with (- (poly_area n - poly_area m)) by ring. rewrite Qabs_opp.
    apply B; assumption.
Qed.


(* ---- 7. the vertices of a stage_params are vertices of the next stage_params ---- *)
Lemma removelast_refine_params_incl : forall l s x,
  In x (removelast l) -> In x (removelast (refine_params s l)).
Proof.
  induction l as [ | t tl IH ]; intros s x H.
  - simpl in H. contradiction.
  - destruct tl as [ | u tl' ].
    + simpl in H. contradiction.
    + change (In x (t :: removelast (u :: tl'))) in H.
      change (In x (((s + t) / 2) :: t :: removelast (refine_params t (u :: tl')))).
      destruct H as [ H | H ].
      * right. left. exact H.
      * right. right. apply IH. exact H.
Qed.

Theorem circle_polygon_nested : forall n, incl (circle_polygon n) (circle_polygon (S n)).
Proof.
  intros n p Hp. unfold circle_polygon in *.
  assert (Hh : forall q, In q (half_pts n) -> In q (half_pts (S n))).
  { intros q Hq. unfold half_pts in *. apply in_map_iff in Hq. destruct Hq as [t [E Ht]].
    apply in_map_iff. exists t. split; [ exact E | ].
    simpl stage_params. apply removelast_refine_params_incl. exact Ht. }
  destruct Hp as [ Hp | Hp ]; [ left; exact Hp | right ].
  apply in_app_or in Hp. apply in_or_app.
  destruct Hp as [ Hp | [ Hp | Hp ] ].
  - left. apply Hh. exact Hp.
  - right. left. exact Hp.
  - right. right. apply in_map_iff in Hp. destruct Hp as [q [E Hq]].
    apply in_map_iff. exists q. split; [ exact E | apply Hh; exact Hq ].
Qed.


(* ---- 8. the capstone that the page describes ---- *)
Theorem circle_is_a_polygon_process :
  (forall n, Forall on_circle (circle_polygon n)) /\
  (forall n, length (circle_polygon n) = (4 * Nat.pow 2 n)%nat) /\
  (forall n, incl (circle_polygon n) (circle_polygon (S n))) /\
  shoelace (circle_polygon 0) == 2 /\
  (forall n, shoelace (circle_polygon n) < shoelace (circle_polygon (S n))) /\
  (forall n, shoelace (circle_polygon n) < 4) /\
  (forall n m, (n <= m)%nat ->
     shoelace (circle_polygon m) - shoelace (circle_polygon n) <= (8 # 3) * (half_pow n * half_pow n)).
Proof.
  split; [ exact circle_polygon_on_circle | ].
  split; [ exact circle_polygon_length | ].
  split; [ exact circle_polygon_nested | ].
  split; [ rewrite circle_polygon_area; apply poly_area_values | ].
  split; [ intro n; rewrite !circle_polygon_area; apply poly_area_strictly_increasing | ].
  split; [ intro n; rewrite circle_polygon_area; apply poly_area_below_4 | ].
  intros n m H. rewrite !circle_polygon_area. apply poly_area_modulus. exact H.
Qed.

(* ===================================================================== *)
(*  9. Сторона убывает                                                      *)
(* ===================================================================== *)

(* squared length of the chord p q *)
Definition chord_sq (p q : Pt) : Q :=
  (fst p - fst q) * (fst p - fst q) + (snd p - snd q) * (snd p - snd q).

Lemma chord_sq_cpt : forall s t,
  chord_sq (cpt s) (cpt t) == 4 * ((t - s) * (t - s)) / ((1 + s * s) * (1 + t * t)).
Proof. intros s t. unfold chord_sq, cpt. simpl. field. split; apply cpt_den_nz. Qed.

Lemma chord_sq_cpt_le : forall s t, chord_sq (cpt s) (cpt t) <= 4 * ((t - s) * (t - s)).
Proof.
  intros s t. rewrite chord_sq_cpt.
  apply Qle_shift_div_r; [ apply Qmult_lt_0_compat; apply cpt_den_pos | ].
  assert (HD : 1 <= (1 + s * s) * (1 + t * t)).
  { apply cpp_one_le_mult; [ pose proof (cpp_sq_nonneg s) | pose proof (cpp_sq_nonneg t) ]; lra. }
  assert (H0 : 0 <= 4 * ((t - s) * (t - s))) by (pose proof (cpp_sq_nonneg (t - s)); lra).
  assert (G : 0 <= 4 * ((t - s) * (t - s)) * ((1 + s * s) * (1 + t * t) - 1))
    by (apply Qmult_le_0_compat; lra).
  setoid_replace (4 * ((t - s) * (t - s)) * ((1 + s * s) * (1 + t * t) - 1))
    with (4 * ((t - s) * (t - s)) * ((1 + s * s) * (1 + t * t)) - 4 * ((t - s) * (t - s)))
    in G by ring.
  lra.
Qed.

Lemma chord_sq_antipode : forall p q, chord_sq (antipode p) (antipode q) == chord_sq p q.
Proof. intros p q. unfold chord_sq, antipode. simpl. ring. Qed.

(* all sides of the path cpt s, cpt t1, cpt t2, ... have squared length <= B *)
Fixpoint sides_le (B s : Q) (l : list Q) : Prop :=
  match l with [] => True | t :: tl => chord_sq (cpt s) (cpt t) <= B /\ sides_le B t tl end.

Lemma gaps_sides : forall l h s, 0 <= h -> incr_params s l -> gaps_le h s l ->
  sides_le (4 * (h * h)) s l.
Proof.
  induction l as [ | t tl IH ]; intros h s Hh Hi Hg; simpl.
  - exact I.
  - destruct Hi as [Hst Hi]. destruct Hg as [Hts Hg]. split; [ | apply IH; assumption ].
    apply Qle_trans with (4 * ((t - s) * (t - s))); [ apply chord_sq_cpt_le | ].
    assert (H1 : (t - s) * (t - s) <= h * h).
    { assert (G : 0 <= (h - (t - s)) * (h + (t - s))) by (apply Qmult_le_0_compat; lra).
      setoid_replace ((h - (t - s)) * (h + (t - s))) with (h * h - (t - s) * (t - s)) in G by ring.
      lra. }
    lra.
Qed.

(* ★ the sides of the right half of stage n: squared length at most 4 * 4^(-n);
   the left half consists of the antipodes (chord_sq_antipode) *)
Theorem stage_sides_shrink : forall n,
  sides_le (4 * (half_pow n * half_pow n)) (-1) (stage_params n).
Proof.
  intro n. apply gaps_sides;
    [ pose proof (half_pow_pos n); lra | apply stage_params_incr | apply stage_params_gaps ].
Qed.

(* ===================================================================== *)
(*  10. Границы предела: границы Архимеда                                   *)
(* ===================================================================== *)

Lemma poly_area_6_above : 223 # 71 < poly_area 6.
Proof. vm_compute. reflexivity. Qed.

Lemma poly_area_6_tail_below : poly_area 6 + (8 # 3) * (half_pow 6 * half_pow 6) < 22 # 7.
Proof. vm_compute. reflexivity. Qed.

(* ★ every stage is below 22/7 *)
Theorem poly_area_below_22_7 : forall m, poly_area m < 22 # 7.
Proof.
  intro m. pose proof poly_area_6_tail_below as T.
  destruct (Nat.le_ge_cases 6 m) as [ H | H ].
  - destruct (poly_area_modulus 6 m H) as [_ M]. lra.
  - pose proof (poly_area_mono m 6 H) as M.
    assert (P0 : 0 < (8 # 3) * (half_pow 6 * half_pow 6)) by (vm_compute; reflexivity).
    lra.
Qed.

(* ★ from stage 6 on the areas lie between the bounds of Archimedes *)
Theorem poly_area_archimedes_bounds : forall m, (6 <= m)%nat ->
  223 # 71 < poly_area m /\ poly_area m < 22 # 7.
Proof.
  intros m H. split; [ | apply poly_area_below_22_7 ].
  apply Qlt_le_trans with (poly_area 6);
    [ exact poly_area_6_above | apply poly_area_mono; exact H ].
Qed.

(* no stage attains a bound of the process *)
Corollary poly_area_never_attains : forall L : Q,
  (forall n, poly_area n <= L) -> forall n, poly_area n < L.
Proof.
  intros L HL. apply strictly_increasing_never_attains;
    [ exact poly_area_strictly_increasing | exact HL ].
Qed.

(* the points of the process are the points of the rational parametrisation of
   stdlib/PythagoreanTriples.v (and of geometry/RationalLoci.v) *)
Lemma cpt_is_px_py : forall t, cpt t = (PythagoreanTriples.px t, PythagoreanTriples.py t).
Proof. intro t. reflexivity. Qed.

(* the 12-gon of ManifoldAsLimit.v is not a stage of the process: its area 74/25
   lies strictly between the areas of stages 1 and 2 *)
Theorem dodeca_between_stages :
  poly_area 1 < shoelace dodeca_pts /\ shoelace dodeca_pts < poly_area 2.
Proof.
  rewrite dodeca_area. destruct poly_area_values as [_ [E1 E2]]. rewrite E1, E2.
  split; reflexivity.
Qed.

Theorem dodeca_is_no_polygon_stage : forall n, ~ poly_area n == shoelace dodeca_pts.
Proof.
  intros n H. destruct dodeca_between_stages as [D1 D2]. rewrite <- H in D1, D2.
  destruct (Nat.le_gt_cases n 1) as [ L | G ].
  - pose proof (poly_area_mono n 1 L). lra.
  - pose proof (poly_area_mono 2 n G). lra.
Qed.
