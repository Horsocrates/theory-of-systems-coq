(** * DiscreteGeodesicsGravity.v — Geodesics and gravity as finite rational rules:
      refinement of a path, the stability boundary of circular orbits and
      Kepler's third law, the deviation of straight paths at a vertex with a
      deficit, the equivalence principle and the tide, the redshift, and the
      stationarity of the Regge action
      (Part XII, chapters 1, 5 and 6: "Geodesics and gravity, discretely")

    Elements: a path — a finite list of rational points; a circular orbit —
              the rational numbers M, L, u = 1/r; a straight path p + t v in
              the plane; a trajectory — a sequence nat -> Q; a Regge lattice.
    Roles:    the length of a path = role-cost of the motion; a point of a
              segment = role-refinement that costs nothing; the second
              derivative of the potential = role-stability of the orbit; the
              rotation (c, s) of the direction = role-deficit of the vertex;
              the second difference = role-acceleration; the difference of
              two trajectories = role-relative motion.
    Rules:    the triangle inequality; the effective potential of
              Schwarzschild V(u) = (1 - 2Mu)(1 + L^2 u^2); a path that goes
              round a vertex with a deficit turns by the deficit angle; the
              Regge action is the total deficit times the area.

    ============ E/R/R разбор ============
      Rules (L5): неравенство треугольника; эффективный потенциал Шварцшильда
                  V(u) = (1 − 2Mu)(1 + L²u²); путь, обходящий вершину с
                  дефектом, поворачивается на угол дефекта; действие Редже —
                  суммарный дефект, умноженный на площадь.
      Roles (L4): длина пути — роль-цена движения; точка отрезка —
                  роль-уточнение без цены; вторая производная потенциала —
                  роль-устойчивость орбиты; поворот направления (c, s) —
                  роль-дефект вершины; вторая разность — роль-ускорение;
                  разность двух траекторий — роль-относительное движение.
      Elements  : конечные рациональные данные (L1 + P4): списки точек,
                  числа M, L, u, рациональные точки окружности, значения
                  траектории в целые моменты.
    ДИАГНОСТИКА P4: в прежних файлах слова «измельчение не меняет длины»,
    «последняя устойчивая орбита», «закон Кеплера», «девиация», «принцип
    эквивалентности», «красное смещение» стояли над равенствами выписанных
    чисел (30 = 30; 3 − 4 < 0). Здесь каждое из них — теорема о самом
    предмете: о всяком пути и всякой точке отрезка; о всякой круговой орбите
    потенциала Шварцшильда; о всяких двух прямых путях у вершины с дефектом; о
    всяких двух телах в поле. Всё — конечные рациональные тождества и
    неравенства; производные потенциала выписаны многочленами, предела нет.

    PROVED (all closed under the global context):
      - a path is not shorter than the distance between its ends in ANY
        rational-valued metric with the triangle inequality ([glen_ge]); the
        squared Euclidean distance is not such a metric ([d2sq_no_triangle]);
      - ★ refinement: a point of a segment lies between its ends
        ([on_segment_between]); inserting such a point into any link of any
        path does not change the length ([refinement_by_segment_point]);
        every monotone staircase is a shortest path ([staircase_is_shortest]);
      - ★ orbits: a circular orbit of the Schwarzschild potential is stable
        exactly outside r = 6M ([stable_iff_outside_6M]); the last stable
        orbit is r = 6M with L^2 = 12 M^2 ([isco_is_6M]), for M = 5 the
        radius 30 of the earlier file ([isco_M5]); Kepler's third law for a
        circular orbit ([kepler_third_law_circular]); the potential of the
        earlier file has no last stable orbit
        ([file_potential_every_circular_orbit_stable]);
      - ★ deviation: parallel straight paths in the plane keep their
        difference ([flat_no_deviation]); at a vertex with a deficit the
        difference grows linearly ([cone_deviation_linear]), its squared rate
        is 2 (1 - c) |v|^2 and vanishes exactly when there is no deficit
        ([cone_deviation_rate], [deviation_zero_iff_no_deficit]);
      - ★ the equivalence principle and the tide: a uniform field drops out
        of the relative motion of two bodies ([uniform_field_cancels],
        [zero_second_diff_is_inertial]); a gradient of the field gives a
        relative acceleration proportional to the separation
        ([field_gradient_gives_tide]);
      - the redshift: the time edge of the Schwarzschild lattice grows with
        the shell number ([time_edge_redshift]);
      - ★ the Regge action is stationary under the variation of the common
        edge length exactly when the total deficit vanishes
        ([stationarity_iff_total_deficit_zero]); for a closed triangulation
        this is V - E + F = 0 ([closed_surface_stationary_iff_euler_zero]); a
        stationary lattice need not be flat ([stationary_not_flat]).

    NOT claimed: the Euclidean length of a path (it needs square roots); the
    geodesic equation and its solutions; orbits that are not circular; the
    deviation equation with the curvature tensor; that "curvature shortens"
    in general; the field equation on every hinge (the variation here is the
    variation of one common edge length); the analogy of the Regge action
    with the Einstein–Hilbert action.

    STATUS: 48 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Lqa Lia ZArith List PeanoNat.
Import ListNotations.
From ToS Require geometry.DiscreteGeodesic.
From ToS Require gravity.GeodesicDeviation.
From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessSchwarzschildRegge.
From ToS Require process.ProcessGeodesic.
From ToS Require Import process.ProcessRegge.
From ToS Require Import process.ProcessReggeVariation.
From ToS Require process.ProcessDiscreteEinstein.
From ToS Require Import geometry.ReggeDeficit.
From ToS Require process.ProcessEffectivePotential.
Open Scope Q_scope.

Module DG := DiscreteGeodesic.
Module PG := ProcessGeodesic.
Module GD := GeodesicDeviation.
Module PEP := ProcessEffectivePotential.

(* ====================================================================== *)
(* 0. Длина пути в ЛЮБОЙ рациональнозначной метрике                        *)
(* ====================================================================== *)



Fixpoint glen {P : Type} (d : P -> P -> Q) (a : P) (l : list P) : Q :=
  match l with
  | [] => 0
  | p :: l' => d a p + glen d p l'
  end.

Fixpoint gend {P : Type} (a : P) (l : list P) : P :=
  match l with [] => a | p :: l' => gend p l' end.

(* Для всякой функции расстояния с d(a,a) = 0 и неравенством треугольника
   длина конечного пути не меньше расстояния между его концами. *)
Theorem glen_ge : forall (P : Type) (d : P -> P -> Q),
  (forall a, d a a == 0) ->
  (forall a b c, d a c <= d a b + d b c) ->
  forall (l : list P) (a : P), d a (gend a l) <= glen d a l.
Proof.
  intros P d Hr Ht. induction l as [ | p l IH ]; intro a; cbn.
  - rewrite Hr. apply Qle_refl.
  - eapply Qle_trans; [ apply (Ht a p (gend p l)) | ].
    apply Qplus_le_compat; [ apply Qle_refl | apply IH ].
Qed.

(* plen и pend файла DiscreteGeodesic.v — частный случай при d = d1. *)
Lemma plen_is_glen : forall (l : list DG.Point) (a : DG.Point),
  DG.plen a l = glen DG.d1 a l /\ DG.pend a l = gend a l.
Proof.
  induction l as [ | p l IH ]; intro a; cbn.
  - split; reflexivity.
  - destruct (IH p) as [E1 E2]. rewrite E1, E2. split; reflexivity.
Qed.

(* Квадрат евклидова расстояния рационален, но неравенству треугольника не
   подчиняется: (0,0), (1,0), (2,0). *)
Definition d2sq (p q : Q * Q) : Q :=
  (fst p - fst q) * (fst p - fst q) + (snd p - snd q) * (snd p - snd q).

Lemma d2sq_no_triangle : ~ (forall a b c : Q * Q, d2sq a c <= d2sq a b + d2sq b c).
Proof.
  intro H. specialize (H (0, 0) (1, 0) (2, 0)). vm_compute in H. apply H. reflexivity.
Qed.


(* ====================================================================== *)
(* 1. Сноска 1: кратчайший дискретный путь, «вставка точки на отрезке»     *)
(* ====================================================================== *)

(* 1.1 Заключение geodesic_insert после развёртывания plen есть её посылка. *)
Lemma geodesic_insert_concl_is_premise : forall a m b : DG.Point,
  DG.plen a [m; b] == DG.plen a [b] <-> DG.d1 a m + DG.d1 m b == DG.d1 a b.
Proof. intros a m b. simpl. split; intro H; lra. Qed.

(* 1.2 Посылка geodesic_insert — «m между a и b в метрике l1», а не «m на отрезке»:
       точка (1,0) удовлетворяет ей для a=(0,0), b=(1,1), но на отрезке не лежит. *)
Definition pa : DG.Point := (0, 0).
Definition pm : DG.Point := (1, 0).
Definition pb : DG.Point := (1, 1).

Lemma between_but_off_segment :
  DG.d1 pa pm + DG.d1 pm pb == DG.d1 pa pb /\
  ~ (fst pm - fst pa) * (snd pb - snd pa) == (snd pm - snd pa) * (fst pb - fst pa).
Proof. split; [ vm_compute; reflexivity | vm_compute; discriminate ]. Qed.

(* 1.3 Точка отрезка (аффинная комбинация с рациональным t из [0,1]) посылке
       удовлетворяет: этого в DiscreteGeodesic.v нет. *)
Lemma qabs_between : forall x m y : Q,
  (x <= m /\ m <= y) \/ (y <= m /\ m <= x) ->
  Qabs (x - m) + Qabs (m - y) == Qabs (x - y).
Proof.
  intros x m y [[H1 H2] | [H1 H2]].
  - rewrite (Qabs_neg (x - m)) by lra. rewrite (Qabs_neg (m - y)) by lra.
    rewrite (Qabs_neg (x - y)) by lra. ring.
  - rewrite (Qabs_pos (x - m)) by lra. rewrite (Qabs_pos (m - y)) by lra.
    rewrite (Qabs_pos (x - y)) by lra. ring.
Qed.

Lemma affine_between : forall x y t : Q, 0 <= t -> t <= 1 ->
  (x <= x + t * (y - x) /\ x + t * (y - x) <= y) \/
  (y <= x + t * (y - x) /\ x + t * (y - x) <= x).
Proof.
  intros x y t H0 H1.
  destruct (Qlt_le_dec x y) as [Hxy | Hyx].
  - left.
    assert (P1 : 0 <= t * (y - x)) by (apply Qmult_le_0_compat; lra).
    assert (P2 : 0 <= (1 - t) * (y - x)) by (apply Qmult_le_0_compat; lra).
    assert (E : (1 - t) * (y - x) == (y - x) - t * (y - x)) by ring.
    split; lra.
  - right.
    assert (P1 : 0 <= t * (x - y)) by (apply Qmult_le_0_compat; lra).
    assert (P2 : 0 <= (1 - t) * (x - y)) by (apply Qmult_le_0_compat; lra).
    assert (E1 : t * (x - y) == - (t * (y - x))) by ring.
    assert (E2 : (1 - t) * (x - y) == (x - y) + t * (y - x)) by ring.
    split; lra.
Qed.

Definition seg_point (a b : DG.Point) (t : Q) : DG.Point :=
  (fst a + t * (fst b - fst a), snd a + t * (snd b - snd a)).

Theorem on_segment_between : forall (a b : DG.Point) (t : Q), 0 <= t -> t <= 1 ->
  DG.d1 a (seg_point a b t) + DG.d1 (seg_point a b t) b == DG.d1 a b.
Proof.
  intros a b t H0 H1. unfold DG.d1, seg_point. cbn [fst snd].
  pose proof (qabs_between _ _ _ (affine_between (fst a) (fst b) t H0 H1)) as Hx.
  pose proof (qabs_between _ _ _ (affine_between (snd a) (snd b) t H0 H1)) as Hy.
  lra.
Qed.

(* 1.4 Вставка в ЛЮБОЕ звено ЛЮБОГО пути (в файле — только в двухточечный путь). *)
Theorem plen_insert_anywhere : forall (l1 l2 : list DG.Point) (a m q : DG.Point),
  DG.d1 (DG.pend a l1) m + DG.d1 m q == DG.d1 (DG.pend a l1) q ->
  DG.plen a (l1 ++ m :: q :: l2) == DG.plen a (l1 ++ q :: l2).
Proof.
  intros l1 l2 a m q H. rewrite !DG.plen_app. simpl. lra.
Qed.

(* Измельчение точкой отрезка: звено (p -> q) любого пути делится точкой отрезка pq. *)
Corollary refinement_by_segment_point :
  forall (l1 l2 : list DG.Point) (a q : DG.Point) (t : Q), 0 <= t -> t <= 1 ->
  DG.plen a (l1 ++ seg_point (DG.pend a l1) q t :: q :: l2) == DG.plen a (l1 ++ q :: l2).
Proof.
  intros l1 l2 a q t H0 H1. apply plen_insert_anywhere.
  apply on_segment_between; assumption.
Qed.

(* 1.5 «Геодезические не единственны (любая монотонная лесенка)»: теорема,
       которой в файле нет. Лесенка, неубывающая по обеим координатам, имеет
       длину, равную прямому расстоянию между концами. *)
Fixpoint staircase_up (a : DG.Point) (l : list DG.Point) : Prop :=
  match l with
  | [] => True
  | p :: l' => fst a <= fst p /\ snd a <= snd p /\ staircase_up p l'
  end.

Lemma up_pend : forall l a, staircase_up a l ->
  fst a <= fst (DG.pend a l) /\ snd a <= snd (DG.pend a l).
Proof.
  induction l as [|p l' IH]; intros a H; simpl in *.
  - split; apply Qle_refl.
  - destruct H as [H1 [H2 H3]]. destruct (IH p H3) as [I1 I2]. split; lra.
Qed.

Theorem staircase_is_shortest : forall l a, staircase_up a l ->
  DG.plen a l == DG.d1 a (DG.pend a l).
Proof.
  induction l as [|p l' IH]; intros a H; simpl in *.
  - symmetry. apply DG.d1_self_zero.
  - destruct H as [H1 [H2 H3]]. rewrite (IH p H3).
    destruct (up_pend l' p H3) as [I1 I2].
    unfold DG.d1.
    pose proof (qabs_between (fst a) (fst p) (fst (DG.pend p l'))
                  (or_introl (conj H1 I1))) as Hx.
    pose proof (qabs_between (snd a) (snd p) (snd (DG.pend p l'))
                  (or_introl (conj H2 I2))) as Hy.
    lra.
Qed.

(* Две разные кратчайшие лесенки из (0,0) в (1,1). *)
Definition pm' : DG.Point := (0, 1).
Lemma two_different_geodesics :
  DG.plen pa [pm; pb] == DG.d1 pa pb /\
  DG.plen pa [pm'; pb] == DG.d1 pa pb /\
  [pm; pb] <> [pm'; pb].
Proof.
  split; [ vm_compute; reflexivity | ].
  split; [ vm_compute; reflexivity | ].
  unfold pm, pm'. intro H. inversion H.
Qed.

(* ====================================================================== *)
(* 2. Сноска 2: эффективный потенциал, ISCO, закон Кеплера                 *)
(* ====================================================================== *)

Lemma sq_pos_Q : forall x : Q, ~ x == 0 -> 0 < x * x.
Proof.
  intros x Hx. destruct (Qlt_le_dec 0 x) as [H|H].
  - apply Qmult_lt_0_compat; assumption.
  - assert (Hn : x < 0).
    { apply Qle_lt_or_eq in H. destruct H as [H|H]; [ exact H | exfalso; apply Hx; exact H ]. }
    assert (E : x * x == (- x) * (- x)) by ring.
    rewrite E. apply Qmult_lt_0_compat; lra.
Qed.

(* 2.1 Потенциал файла — квадратный трёхчлен от u = 1/r (без члена -M L^2 u^3). *)
Definition Vnewt (M L u : Q) : Q := (1 # 2) * (L * L) * u * u - M * u + (1 # 2).

Lemma file_potential_is_Vnewt : forall M ell L k, 0 < ell ->
  PG.effective_potential M ell L k == Vnewt M L (/ shell_radius ell k).
Proof.
  intros M ell L k Hell.
  unfold PG.effective_potential, schwarzschild_factor, Vnewt. cbv zeta.
  pose proof (shell_radius_pos ell k Hell) as Hr.
  set (r := shell_radius ell k) in *. field. lra.
Qed.

Lemma Vnewt_expand : forall M L u h,
  Vnewt M L (u + h) - Vnewt M L u == (L * L * u - M) * h + (1 # 2) * (L * L) * (h * h).
Proof. intros. unfold Vnewt. ring. Qed.

(* У потенциала файла всякая круговая орбита (точка, где линейный член нулевой)
   есть строгий минимум: «последней устойчивой орбиты» у него нет. *)
Theorem file_potential_every_circular_orbit_stable : forall M L u h,
  ~ L == 0 -> ~ h == 0 -> L * L * u - M == 0 ->
  Vnewt M L u < Vnewt M L (u + h).
Proof.
  intros M L u h HL Hh Hc.
  pose proof (Vnewt_expand M L u h) as E. rewrite Hc in E.
  assert (P : 0 < (1 # 2) * (L * L) * (h * h)).
  { apply Qmult_lt_0_compat; [ | apply sq_pos_Q; exact Hh ].
    pose proof (sq_pos_Q L HL) as HLL. lra. }
  lra.
Qed.

(* 2.2 Потенциал Шварцшильда V(u) = (1 - 2Mu)(1 + L^2 u^2), u = 1/r.
       Точное разложение по приращению h (многочлен степени 3). *)
Definition Vs (M L u : Q) : Q := (1 - 2 * M * u) * (1 + L * L * u * u).
Definition Vs1 (M L u : Q) : Q := 2 * L * L * u - 2 * M - 6 * M * L * L * u * u.
Definition Vs2 (M L u : Q) : Q := L * L - 6 * M * L * L * u.
Definition Vs3 (M L : Q) : Q := - (2 * M * L * L).

Lemma Vs_expand : forall M L u h,
  Vs M L (u + h) - Vs M L u ==
  Vs1 M L u * h + Vs2 M L u * (h * h) + Vs3 M L * (h * h * h).
Proof. intros. unfold Vs, Vs1, Vs2, Vs3. ring. Qed.

(* Устойчивость круговой орбиты: коэффициент при h^2 положителен <=> r > 6M. *)
Theorem stable_iff_outside_6M : forall M L u, ~ L == 0 ->
  (0 < Vs2 M L u <-> 6 * M * u < 1).
Proof.
  intros M L u HL. pose proof (sq_pos_Q L HL) as HLL.
  assert (E : Vs2 M L u == (L * L) * (1 - 6 * M * u)) by (unfold Vs2; ring).
  split; intro H.
  - destruct (Qlt_le_dec (6 * M * u) 1) as [Hlt | Hge]; [ exact Hlt | exfalso ].
    assert (P : 0 <= (L * L) * (6 * M * u - 1)) by (apply Qmult_le_0_compat; lra).
    assert (E2 : (L * L) * (6 * M * u - 1) == - ((L * L) * (1 - 6 * M * u))) by ring.
    lra.
  - assert (P : 0 < (L * L) * (1 - 6 * M * u)) by (apply Qmult_lt_0_compat; lra).
    lra.
Qed.

(* ISCO: круговая орбита (линейный член нулевой), у которой и квадратичный член
   нулевой, одна: r = 6M, при L^2 = 12 M^2. *)
Theorem isco_is_6M : forall M L u, 0 < M -> ~ L == 0 ->
  (Vs1 M L u == 0 /\ Vs2 M L u == 0) <-> (u == 1 / (6 * M) /\ L * L == 12 * M * M).
Proof.
  intros M L u HM HL. pose proof (sq_pos_Q L HL) as HLL.
  assert (Aux : forall v, v == 1 / (6 * M) ->
            Vs1 M L v == (L * L - 12 * M * M) / (6 * M)).
  { intros v Hv. unfold Vs1. rewrite Hv. field. lra. }
  split.
  - intros [H1 H2].
    assert (E : Vs2 M L u == (L * L) * (1 - 6 * M * u)) by (unfold Vs2; ring).
    rewrite E in H2. apply Qmult_integral in H2. destruct H2 as [H2 | H2]; [ lra | ].
    assert (Hu : u == 1 / (6 * M)).
    { assert (E3 : u == (1 - (1 - 6 * M * u)) / (6 * M)) by (field; lra).
      rewrite H2 in E3. rewrite E3. field. lra. }
    split; [ exact Hu | ].
    rewrite (Aux u Hu) in H1.
    assert (E4 : L * L - 12 * M * M == ((L * L - 12 * M * M) / (6 * M)) * (6 * M))
      by (field; lra).
    rewrite H1 in E4. lra.
  - intros [Hu HLM]. split.
    + rewrite (Aux u Hu). rewrite HLM. field. lra.
    + unfold Vs2. rewrite Hu. field. lra.
Qed.

(* При M = 5 это радиус 30 = shell_radius 1 29: число леммы isco_radius
   получает здесь связь с потенциалом и с массой. *)
Corollary isco_M5 : forall L u, ~ L == 0 ->
  (Vs1 5 L u == 0 /\ Vs2 5 L u == 0) <->
  (u == 1 / shell_radius 1 29 /\ L * L == 300).
Proof.
  intros L u HL.
  assert (H5 : 0 < 5) by lra.
  pose proof (isco_is_6M 5 L u H5 HL) as I.
  assert (E1 : 1 / shell_radius 1 29 == 1 / (6 * 5)).
  { rewrite PG.isco_radius. reflexivity. }
  assert (E2 : 12 * 5 * 5 == 300) by reflexivity.
  rewrite E1. rewrite <- E2. exact I.
Qed.

(* 2.3 Третий закон Кеплера для круговой орбиты того же потенциала:
       Omega^2 = M u^3, то есть Omega^2 r^3 = M (без числа pi).
       Omega = (L u^2)(1 - 2Mu)/E, E^2 = Vs (круговая орбита). Запись без деления:
       Omega^2 * E^2 = M u^3 * E^2. *)
Theorem kepler_third_law_circular : forall M L u,
  Vs1 M L u == 0 ->
  (L * u * u) * (L * u * u) * ((1 - 2 * M * u) * (1 - 2 * M * u)) ==
  (M * u * u * u) * Vs M L u.
Proof.
  intros M L u H.
  assert (E : (L * u * u) * (L * u * u) * ((1 - 2 * M * u) * (1 - 2 * M * u))
              - (M * u * u * u) * Vs M L u
              == (1 - 2 * M * u) * (u * u * u) * (Vs1 M L u / 2)).
  { unfold Vs, Vs1. field. }
  assert (Z : (1 - 2 * M * u) * (u * u * u) * (Vs1 M L u / 2) == 0).
  { rewrite H. field. }
  rewrite Z in E.
  apply Qplus_inj_r with (z := - ((M * u * u * u) * Vs M L u)).
  assert (E0 : M * u * u * u * Vs M L u + - (M * u * u * u * Vs M L u) == 0) by ring.
  rewrite E0. exact E.
Qed.

(* Связь с process/ProcessEffectivePotential.v (глава его не называет): тамошний
   V_eff (M = 1, L = 5) есть (Vs - 1)/2 — потенциал с релятивистским членом. *)
Lemma V_eff_is_Vs : forall r : Q, ~ r == 0 ->
  PEP.V_eff r == (Vs 1 5 (/ r) - 1) / 2.
Proof. intros r Hr. unfold PEP.V_eff, Vs. field. exact Hr. Qed.

(* 2.4 Постоянная файла kepler_T_sq_over_r3 есть 4 * (22/7)^2 / M: число pi
       заменено приближением 22/7; радиус и период в определение не входят. *)
Lemma kepler_constant_uses_22_7 : forall M,
  PG.kepler_T_sq_over_r3 M == 4 * pi_approx * pi_approx / M.
Proof. intro M. unfold PG.kepler_T_sq_over_r3, pi_approx. reflexivity. Qed.

(* ====================================================================== *)
(* 3. Сноска 3: девиация, принцип эквивалентности, красное смещение        *)
(* ====================================================================== *)

(* 3.1 Что утверждают теоремы файла: арифметика двух чисел. *)
Lemma zero_deviation_any_number : forall a : nat, GD.metric_deviation a a = 0%Z.
Proof. intro a. unfold GD.metric_deviation. lia. Qed.

(* То же определение даёт и противоположный знак: «кривизна удлиняет». *)
Lemma deviation_opposite_sign : (0 < GD.metric_deviation 3%nat 4%nat)%Z.
Proof. unfold GD.metric_deviation. simpl. lia. Qed.

(* equivalence_principle_local: расстояние от вершины до неё самой равно нулю —
   на любом из двух графов, для любой вершины и любого N. *)
Lemma self_distance_zero_any : forall s N : nat,
  GD.geodesic_length_path s s = 0%nat /\ GD.geodesic_length_cycle s s N = 0%nat.
Proof.
  intros s N. unfold GD.geodesic_length_path, GD.geodesic_length_cycle.
  rewrite Nat.sub_diag. split; [ reflexivity | apply Nat.min_0_l ].
Qed.

(* geodesic_length_path — усечённая разность, а не |e - s|: от 4 до 0 «длина» 0. *)
Lemma path_length_truncated : GD.geodesic_length_path 4%nat 0%nat = 0%nat.
Proof. reflexivity. Qed.

(* freq_ratio — линейная функция разности с постоянной 1/10, вписанной в определение;
   при обратном порядке аргументов получается «синее» смещение. *)
Lemma freq_ratio_is_linear : forall a b, GD.freq_ratio a b == 1 + (a - b) * (1 # 10).
Proof. intros. unfold GD.freq_ratio. field. Qed.

Lemma freq_ratio_reverse : GD.freq_ratio (- (1 # 4)) 1 < 1.
Proof. unfold GD.freq_ratio. vm_compute. reflexivity. Qed.

(* 3.2 Предложение (а): девиация прямых путей при обходе вершины с дефектом.
       Поворот задан рациональной точкой окружности (c, s), c^2 + s^2 = 1
       (ср. SO(2,Q), algebra/NormTowerUnits.v). *)
Definition plane_vec : Set := (Q * Q)%type.
Definition line (p v : plane_vec) (t : Q) : plane_vec := (fst p + t * fst v, snd p + t * snd v).
Definition vsub (p q : plane_vec) : plane_vec := (fst p - fst q, snd p - snd q).
Definition veq (p q : plane_vec) : Prop := fst p == fst q /\ snd p == snd q.
Definition rotv (c s : Q) (v : plane_vec) : plane_vec :=
  (c * fst v - s * snd v, s * fst v + c * snd v).
Definition nrm2 (v : plane_vec) : Q := fst v * fst v + snd v * snd v.
Definition vec_cross (v w : plane_vec) : Q := fst v * snd w - snd v * fst w.
Definition vec_dot (v w : plane_vec) : Q := fst v * fst w + snd v * snd w.

(* Плоский участок: два пути с одним направлением сохраняют расхождение при всех t. *)
Theorem flat_no_deviation : forall (p q v : plane_vec) (t : Q),
  veq (vsub (line q v t) (line p v t)) (vsub q p).
Proof. intros. unfold veq, vsub, line; cbn [fst snd]. split; ring. Qed.

(* Вершина с дефектом: один из двух путей выходит повёрнутым; расхождение растёт
   линейно по t со скоростью (R v - v). *)
Theorem cone_deviation_linear : forall (c s : Q) (p q v : plane_vec) (t : Q),
  veq (vsub (line q (rotv c s v) t) (line p v t))
      (line (vsub q p) (vsub (rotv c s v) v) t).
Proof. intros. unfold veq, vsub, line, rotv; cbn [fst snd]. split; ring. Qed.

(* Скорость расхождения: |R v - v|^2 = 2 (1 - c) |v|^2. *)
Theorem cone_deviation_rate : forall (c s : Q) (v : plane_vec), c * c + s * s == 1 ->
  nrm2 (vsub (rotv c s v) v) == 2 * (1 - c) * nrm2 v.
Proof.
  intros c s v H. unfold nrm2, vsub, rotv; cbn [fst snd].
  assert (E : (c * fst v - s * snd v - fst v) * (c * fst v - s * snd v - fst v)
            + (s * fst v + c * snd v - snd v) * (s * fst v + c * snd v - snd v)
            == ((c * c + s * s) + 1 - 2 * c) * (fst v * fst v + snd v * snd v)) by ring.
  rewrite E, H. ring.
Qed.

(* Синус и косинус угла между исходящими направлениями — s и c поворота. *)
Theorem cone_outgoing_angle : forall (c s : Q) (v : plane_vec),
  vec_cross v (rotv c s v) == s * nrm2 v /\ vec_dot v (rotv c s v) == c * nrm2 v.
Proof. intros. unfold vec_cross, vec_dot, nrm2, rotv; cbn [fst snd]. split; ring. Qed.

(* Девиация нулевая <=> дефект нулевой (обе стороны). *)
Theorem deviation_zero_iff_no_deficit : forall (c s : Q) (v : plane_vec),
  c * c + s * s == 1 -> 0 < nrm2 v ->
  (nrm2 (vsub (rotv c s v) v) == 0 <-> (c == 1 /\ s == 0)).
Proof.
  intros c s v H Hv. rewrite (cone_deviation_rate c s v H). split.
  - intro Hz. apply Qmult_integral in Hz. destruct Hz as [Hz | Hz]; [ | lra ].
    assert (Hc : c == 1) by lra. split; [ exact Hc | ].
    rewrite Hc in H. assert (Hs : s * s == 0) by lra.
    apply Qmult_integral in Hs. destruct Hs; assumption.
  - intros [Hc _]. rewrite Hc. ring.
Qed.

(* Пример: поворот (3/5, 4/5): |R v - v|^2 = (4/5)|v|^2. *)
Lemma cone_345 : forall v : plane_vec,
  nrm2 (vsub (rotv (3 # 5) (4 # 5) v) v) == (4 # 5) * nrm2 v.
Proof.
  intro v. rewrite cone_deviation_rate by reflexivity. ring.
Qed.

(* 3.3 Предложение (а): принцип эквивалентности и прилив в дискретном времени. *)
Definition second_difference (x : nat -> Q) (n : nat) : Q := x (S (S n)) - 2 * x (S n) + x n.

(* Однородное поле g выпадает из относительного движения двух падающих тел. *)
Theorem uniform_field_cancels : forall (x y : nat -> Q) (g : Q),
  (forall n, second_difference x n == g) -> (forall n, second_difference y n == g) ->
  forall n, second_difference (fun j => y j - x j) n == 0.
Proof.
  intros x y g Hx Hy n. unfold second_difference in *.
  specialize (Hx n). specialize (Hy n). lra.
Qed.

(* Нулевая вторая разность = равномерное (инерциальное) относительное движение. *)
Theorem zero_second_diff_is_inertial : forall d : nat -> Q,
  (forall n, second_difference d n == 0) ->
  forall n, d n == d 0%nat + inject_Z (Z.of_nat n) * (d 1%nat - d 0%nat).
Proof.
  intros d H.
  assert (K : forall n,
            d n == d 0%nat + inject_Z (Z.of_nat n) * (d 1%nat - d 0%nat) /\
            d (S n) == d 0%nat + inject_Z (Z.of_nat (S n)) * (d 1%nat - d 0%nat)).
  { induction n as [|n [IH1 IH2]].
    - split.
      + change (inject_Z (Z.of_nat 0)) with 0. ring.
      + change (inject_Z (Z.of_nat 1)) with 1. ring.
    - split; [ exact IH2 | ].
      specialize (H n). unfold second_difference in H.
      rewrite (Nat2Z.inj_succ (S n)). unfold Z.succ. rewrite inject_Z_plus.
      rewrite (Nat2Z.inj_succ n) in IH2 |- *. unfold Z.succ in IH2 |- *.
      rewrite inject_Z_plus in IH2 |- *.
      change (inject_Z 1) with 1 in IH2 |- *.
      set (c := inject_Z (Z.of_nat n)) in *.
      set (w := d 1%nat - d 0%nat) in *.
      assert (E1 : (c + 1 + 1) * w == c * w + 2 * w) by ring.
      assert (E2 : (c + 1) * w == c * w + w) by ring.
      rewrite E1. rewrite E2 in IH2. lra. }
  intro n. apply (K n).
Qed.

(* Поле с градиентом k: относительное ускорение пропорционально расхождению. *)
Theorem field_gradient_gives_tide : forall (x y : nat -> Q) (g k : Q),
  (forall n, second_difference x n == g - k * x (S n)) ->
  (forall n, second_difference y n == g - k * y (S n)) ->
  forall n, second_difference (fun j => y j - x j) n == - (k * (y (S n) - x (S n))).
Proof.
  intros x y g k Hx Hy n. unfold second_difference in *.
  specialize (Hx n). specialize (Hy n).
  assert (E : k * (y (S n) - x (S n)) == k * y (S n) - k * x (S n)) by ring.
  rewrite E. lra.
Qed.

(* 3.4 Предложение (а): красное смещение из метрики решётки Шварцшильда.
       Множитель f = 1 - 2M/r строго растёт с номером оболочки. *)
Lemma shell_radius_lt : forall ell k1 k2, 0 < ell -> (k1 < k2)%nat ->
  shell_radius ell k1 < shell_radius ell k2.
Proof.
  intros ell k1 k2 Hell Hk. unfold shell_radius.
  apply Qmult_lt_compat_r; [ exact Hell | ].
  rewrite <- Zlt_Qlt. lia.
Qed.

Theorem schwarzschild_factor_increasing : forall M ell k1 k2,
  0 < M -> 0 < ell -> (k1 < k2)%nat ->
  schwarzschild_factor M ell k1 < schwarzschild_factor M ell k2.
Proof.
  intros M ell k1 k2 HM Hell Hk. unfold schwarzschild_factor.
  pose proof (shell_radius_pos ell k1 Hell) as H1.
  pose proof (shell_radius_pos ell k2 Hell) as H2.
  pose proof (shell_radius_lt ell k1 k2 Hell Hk) as H12.
  set (r1 := shell_radius ell k1) in *. set (r2 := shell_radius ell k2) in *.
  assert (E : (1 - 2 * M / r2) - (1 - 2 * M / r1) == 2 * M * (r2 - r1) * (/ r1 * / r2))
    by (field; split; lra).
  assert (P : 0 < 2 * M * (r2 - r1) * (/ r1 * / r2)).
  { apply Qmult_lt_0_compat.
    - apply Qmult_lt_0_compat; lra.
    - apply Qmult_lt_0_compat; apply Qinv_lt_0_compat; assumption. }
  lra.
Qed.

(* Временное ребро глубже в поле короче: сигнал снизу приходит «покрасневшим». *)
Corollary time_edge_redshift : forall M ell tau0 k1 k2,
  0 < M -> 0 < ell -> 0 < tau0 -> (k1 < k2)%nat ->
  schwarz_time_edge M ell tau0 k1 < schwarz_time_edge M ell tau0 k2.
Proof.
  intros M ell tau0 k1 k2 HM Hell Ht Hk. unfold schwarz_time_edge.
  pose proof (schwarzschild_factor_increasing M ell k1 k2 HM Hell Hk) as Hf.
  assert (E : tau0 * schwarzschild_factor M ell k2 - tau0 * schwarzschild_factor M ell k1
              == tau0 * (schwarzschild_factor M ell k2 - schwarzschild_factor M ell k1)) by ring.
  assert (P : 0 < tau0 * (schwarzschild_factor M ell k2 - schwarzschild_factor M ell k1))
    by (apply Qmult_lt_0_compat; lra).
  lra.
Qed.

(* 4. Сноска 4: дефект, действие Редже, «капстоун», вариация               *)
(* ====================================================================== *)

(* 4.1 Утверждение regge_is_discrete_gr есть утверждение flat_weight_one. *)
Lemma capstone_is_flat_weight_one :
  forall K ell Hpos, regge_weight (mkRegge K (fun _ => 6%nat) ell Hpos) == 1.
Proof. exact flat_weight_one. Qed.
(* 4.5 Вариация: стационарность по общей длине ребра <=> суммарный дефект нулевой. *)
Theorem stationarity_iff_total_deficit_zero : forall K val ell, 0 < ell ->
  (regge_true_derivative K val ell == 0 <-> total_deficit_sum K val == 0).
Proof.
  intros K val ell H. split.
  - apply regge_equation_uniform. exact H.
  - intro Hz. unfold regge_true_derivative. rewrite Hz. ring.
Qed.

(* Стационарная, но не плоская решётка. *)
Lemma stationary_not_flat : forall ell, 0 < ell ->
  regge_true_derivative 2 val57 ell == 0.
Proof.
  intros ell H. apply stationarity_iff_total_deficit_zero; [ exact H | ].
  vm_compute. reflexivity.
Qed.

(* Для замкнутой триангуляции уравнение «суммарный дефект нулевой» есть условие
   на эйлерову характеристику: V - E + F = 0. *)
Corollary closed_surface_stationary_iff_euler_zero :
  forall (K E F : nat) (val : nat -> nat) (ell : Q),
  0 < ell -> (2 * E = 3 * F)%nat -> valence_sum K val = (3 * F)%nat ->
  (regge_true_derivative K val ell == 0 <->
   inject_Z (Z.of_nat K) - inject_Z (Z.of_nat E) + inject_Z (Z.of_nat F) == 0).
Proof.
  intros K E F val ell Hell HE HV.
  rewrite (stationarity_iff_total_deficit_zero K val ell Hell).
  rewrite (regge_gauss_bonnet K E F val HE HV).
  set (chi := inject_Z (Z.of_nat K) - inject_Z (Z.of_nat E) + inject_Z (Z.of_nat F)).
  unfold two_pi_approx. split; intro H.
  - apply Qmult_integral in H. destruct H as [H | H]; [ discriminate H | exact H ].
  - rewrite H. ring.
Qed.

(* 4.6 Действие двух файлов — одно и то же по определению. *)
Lemma regge_action_is_uniform_action : forall R : ReggeLattice,
  regge_action R =
  uniform_regge_action (regge_K R) (regge_valences R) (regge_edge_length R).
Proof. intro R. reflexivity. Qed.

(* 4.7 «Материя»: производная действия материи — постоянная 0 при любом аргументе. *)
Lemma matter_derivative_ignores_argument : forall b1 b2 : Q,
  matter_action_derivative b1 = matter_action_derivative b2.
Proof. intros. reflexivity. Qed.
