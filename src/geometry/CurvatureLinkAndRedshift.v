(** * CurvatureLinkAndRedshift.v — Curvature shortens the loop around a vertex;
      the difference of curvature at two shells gives the redshift
      (Part XII, chapter 5: "Geodesics and gravity, discretely" — the two
      remaining clauses of the summary line on tides)

    Elements: the fan of k equilateral triangles around a vertex — a list of
              faces with corners (vertex, angle in units of pi); its link —
              the list of the k edges opposite to the vertex; the shells of
              the Schwarzschild lattice with the rational numbers M, ell, tau0.
    Roles:    the defect of the hub = role-curvature at the vertex; the length
              of the link = role-measure of the closed path around the vertex;
              the excess of the radial edge over the flat one = role-curvature
              of a shell; the time edge = role-clock rate of a shell.
    Rules:    the angle at the hub is summed from the incidence data; the link
              edge of a face is its side opposite to the hub; the time edge is
              tau0 * f and the radial edge is ell / f, f = 1 - 2M/r.

    ============ E/R/R разбор ============
      Rules (L5): угол при вершине суммируется по инцидентности граней;
                  звено обхода — сторона грани, противолежащая вершине;
                  временное ребро оболочки — tau0·f, радиальное — ell/f,
                  f = 1 − 2M/r.
      Roles (L4): дефект вершины — роль-кривизна в вершине; длина обхода —
                  роль-мера замкнутого пути вокруг вершины; избыток
                  радиального ребра над плоским — роль-кривизна оболочки;
                  временное ребро — роль-ход часов оболочки.
      Elements  : конечные рациональные данные (L1 + P4): веер из k
                  равносторонних треугольников — список граней; обход — список
                  k рёбер; числа M, ell, tau0 и номера оболочек.
    ДИАГНОСТИКА P4: в прежнем файле слова «кривизна укорачивает» и «разность
    кривизны даёт красное смещение» стояли над неравенством 3 − 4 < 0 и над
    одним значением формулы, вписанной в определение. Здесь первое — теорема о
    всякой вершине равносторонней триангуляции: обход вокруг вершины короче
    плоского ровно на 3·ell·(дефект в единицах pi). Второе — теорема о всяких
    двух оболочках решётки Шварцшильда вне горизонта: ход часов и кривизна
    оболочки связаны точным равенством, и смещение есть ровно тогда, когда
    кривизны различны. Всё — конечные рациональные тождества и неравенства.

    PROVED (all closed under the global context):
      - the defect of the hub of the fan of k equilateral triangles, summed
        from the incidence data, is 2 - k/3 in units of pi ([fan_hub_defect]);
      - the link is a closed path of k edges, each the side of a face
        opposite to the hub ([link_is_opposite_edges], [link_is_closed_path]);
      - ★ curvature shortens: the link around a vertex is shorter than the
        flat link (six edges) by exactly 3 * ell * defect
        ([link_length_by_defect]); a positive defect — a shorter loop, no
        defect — the same loop, a negative defect — a longer loop
        ([curvature_shortens_link], [no_curvature_same_link],
        [negative_curvature_lengthens_link]); the same with the deficit of
        process/ProcessRegge.v ([link_length_by_regge_deficit]);
      - ★ the clock rate of a shell is determined by its curvature:
        time_edge * (ell + curvature) = tau0 * ell
        ([time_edge_from_curvature]), hence the same product at the source
        and at the receiver ([redshift_ratio_is_curvature_ratio]);
      - ★ the difference of curvature gives the redshift: of two shells
        outside the horizon the clock is slower exactly on the more curved
        one ([redshift_iff_curvature_differs]); there is no shift exactly
        when the curvatures are equal ([no_redshift_iff_equal_curvature]);
        the shell closer to the centre is more curved and its clock is
        slower ([closer_shell_more_curved_and_slower]).

    NOT claimed: the length of a geodesic circle on a smooth surface (the
    Bertrand–Diguet–Puiseux theorem); closed paths other than the link of a
    vertex; triangulations that are not equilateral; for k < 3 the fan is not
    a triangulated disk and the statements about it are formal. The time edge
    is the quantity tau0 * f of process/ProcessSchwarzschildRegge.v (the
    metric clock rate is tau0 * sqrt f; the square root is not rational);
    there is no signal and no frequency in the formalization; the curvature
    of a shell is the quantity [radial_curvature] of that file, not a
    curvature tensor.

    STATUS: 23 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Lqa Lia ZArith List PeanoNat.
Import ListNotations.
From ToS Require Import geometry.DiscreteGaussBonnet.
From ToS Require Import geometry.DescartesGaussBonnet.
From ToS Require process.ProcessCore.
From ToS Require process.ProcessSchwarzschildRegge.
From ToS Require process.ProcessRegge.
From ToS Require geometry.ReggeDeficit.
From ToS Require geometry.DiscreteGeodesicsGravity.
Open Scope Q_scope.

Module SR := ProcessSchwarzschildRegge.
Module PRg := ProcessRegge.
Module RD := ReggeDeficit.
Module DGG := DiscreteGeodesicsGravity.

(* ====================================================================== *)
(* 1. Веер вокруг вершины и её дефект                                      *)
(* ====================================================================== *)

(* Вершина-центр имеет номер 0; вершины обода — 1 .. k. *)
Definition rim (k i : nat) : nat := S (i mod k).

(* i-я грань веера: равносторонний треугольник (центр, i-я и (i+1)-я вершины обода). *)
Definition fan_face (k i : nat) : PFace :=
  reg_face tri_angle [0%nat; rim k i; rim k (S i)].

Definition fan (k : nat) : list PFace := map (fan_face k) (seq 0 k).

Lemma cl_angle_at_app : forall (c1 c2 : list Corner) (v : nat),
  angle_at (c1 ++ c2) v == angle_at c1 v + angle_at c2 v.
Proof. intros c1 c2 v. unfold angle_at. rewrite filter_app. apply angle_sum_app. Qed.

(* У каждой грани веера ровно один угол при центре. *)
Lemma fan_face_hub : forall k i, angle_at (fan_face k i) 0%nat == tri_angle.
Proof.
  intros k i. unfold angle_at, fan_face, reg_face, rim, angle_sum.
  cbn [map filter fst snd Nat.eqb dgb_qsum]. ring.
Qed.

Lemma fan_hub_angle_list : forall (k : nat) (l : list nat),
  angle_at (concat (map (fan_face k) l)) 0%nat == inject_Z (Z.of_nat (length l)) * tri_angle.
Proof.
  intros k l. induction l as [ | i l IH ].
  - vm_compute. reflexivity.
  - cbn [map concat length]. rewrite cl_angle_at_app, fan_face_hub, IH.
    rewrite Nat2Z.inj_succ. unfold Z.succ. rewrite inject_Z_plus. ring.
Qed.

(* Дефект центра, сосчитанный по инцидентности, есть 2 - k/3 (в единицах pi). *)
Theorem fan_hub_defect : forall k : nat,
  defect_at (concat (fan k)) 0%nat == vertex_defect_pi k tri_angle.
Proof.
  intro k. unfold defect_at, fan, vertex_defect_pi.
  rewrite fan_hub_angle_list, length_seq. reflexivity.
Qed.

(* ====================================================================== *)
(* 2. Обход вокруг вершины: замкнутый путь из k рёбер                      *)
(* ====================================================================== *)

(* Сторона грани, противолежащая её первой вершине. *)
Definition opposite_edge (f : PFace) : nat * nat :=
  match f with
  | [_; b; c] => (fst b, fst c)
  | _ => (0%nat, 0%nat)
  end.

Definition vertex_link (k : nat) : list (nat * nat) :=
  map (fun i => (rim k i, rim k (S i))) (seq 0 k).

Theorem link_is_opposite_edges : forall k : nat, vertex_link k = map opposite_edge (fan k).
Proof.
  intro k. unfold vertex_link, fan. rewrite map_map. apply map_ext. intro i. reflexivity.
Qed.

Lemma link_count : forall k : nat, length (vertex_link k) = k.
Proof. intro k. unfold vertex_link. rewrite length_map, length_seq. reflexivity. Qed.

Lemma link_nth : forall k i : nat, (i < k)%nat ->
  nth i (vertex_link k) (0%nat, 0%nat) = (rim k i, rim k (S i)).
Proof.
  intros k i H. unfold vertex_link.
  rewrite (nth_indep _ (0%nat, 0%nat) ((fun j => (rim k j, rim k (S j))) 0%nat))
    by (rewrite length_map, length_seq; exact H).
  rewrite (map_nth (fun j => (rim k j, rim k (S j))) (seq 0 k) 0%nat i).
  rewrite seq_nth by exact H. reflexivity.
Qed.

(* Конец каждого ребра обхода — начало следующего; последнее возвращается в первое. *)
Theorem link_is_closed_path : forall k i : nat, (i < k)%nat ->
  snd (nth i (vertex_link k) (0%nat, 0%nat)) = fst (nth (S i mod k) (vertex_link k) (0%nat, 0%nat)).
Proof.
  intros k i H.
  assert (Hk : (S i mod k < k)%nat) by (apply Nat.mod_upper_bound; lia).
  rewrite (link_nth k i H), (link_nth k (S i mod k) Hk). cbn [fst snd]. unfold rim.
  rewrite Nat.Div0.mod_mod. reflexivity.
Qed.

(* Вершины обхода — вершины обода, центр в него не входит. *)
Lemma link_avoids_hub : forall k i : nat, (i < k)%nat ->
  fst (nth i (vertex_link k) (0%nat, 0%nat)) <> 0%nat /\ snd (nth i (vertex_link k) (0%nat, 0%nat)) <> 0%nat.
Proof.
  intros k i H. rewrite (link_nth k i H). cbn [fst snd]. unfold rim. split; discriminate.
Qed.

(* ====================================================================== *)
(* 3. Кривизна укорачивает: длина обхода и дефект                          *)
(* ====================================================================== *)

(* Все рёбра равносторонней триангуляции имеют длину ell. *)
Definition link_length (k : nat) (ell : Q) : Q :=
  inject_Z (Z.of_nat (length (vertex_link k))) * ell.

(* ★ Обход вокруг вершины короче плоского (шесть рёбер) ровно на 3·ell·дефект. *)
Theorem link_length_by_defect : forall (k : nat) (ell : Q),
  link_length k ell == link_length 6 ell - 3 * ell * defect_at (concat (fan k)) 0%nat.
Proof.
  intros k ell. unfold link_length. rewrite !link_count, fan_hub_defect.
  unfold vertex_defect_pi, tri_angle.
  change (inject_Z (Z.of_nat 6)) with 6.
  set (q := inject_Z (Z.of_nat k)). field.
Qed.

Corollary curvature_shortens_link : forall (k : nat) (ell : Q), 0 < ell ->
  (0 < defect_at (concat (fan k)) 0%nat <-> link_length k ell < link_length 6 ell).
Proof.
  intros k ell Hell. pose proof (link_length_by_defect k ell) as E.
  set (d := defect_at (concat (fan k)) 0%nat) in *.
  set (a := link_length k ell) in *. set (b := link_length 6 ell) in *.
  split; intro H.
  - assert (P : 0 < ell * d) by (apply Qmult_lt_0_compat; assumption). lra.
  - destruct (Qlt_le_dec 0 d) as [ L | L ]; [ exact L | exfalso ].
    assert (P : 0 <= ell * (- d)) by (apply Qmult_le_0_compat; lra). lra.
Qed.

Corollary negative_curvature_lengthens_link : forall (k : nat) (ell : Q), 0 < ell ->
  (defect_at (concat (fan k)) 0%nat < 0 <-> link_length 6 ell < link_length k ell).
Proof.
  intros k ell Hell. pose proof (link_length_by_defect k ell) as E.
  set (d := defect_at (concat (fan k)) 0%nat) in *.
  set (a := link_length k ell) in *. set (b := link_length 6 ell) in *.
  split; intro H.
  - assert (P : 0 < ell * (- d)) by (apply Qmult_lt_0_compat; lra). lra.
  - destruct (Qlt_le_dec d 0) as [ L | L ]; [ exact L | exfalso ].
    assert (P : 0 <= ell * d) by (apply Qmult_le_0_compat; lra). lra.
Qed.

Corollary no_curvature_same_link : forall (k : nat) (ell : Q), 0 < ell ->
  (defect_at (concat (fan k)) 0%nat == 0 <-> link_length k ell == link_length 6 ell).
Proof.
  intros k ell Hell.
  pose proof (curvature_shortens_link k ell Hell) as A.
  pose proof (negative_curvature_lengthens_link k ell Hell) as B.
  set (d := defect_at (concat (fan k)) 0%nat) in *.
  set (a := link_length k ell) in *. set (b := link_length 6 ell) in *.
  split; intro E.
  - destruct (Q_dec a b) as [ [ L | L ] | Eq ]; [ | | exact Eq ].
    + apply A in L. lra.
    + apply B in L. lra.
  - destruct (Q_dec d 0) as [ [ L | L ] | Eq ]; [ | | exact Eq ].
    + apply B in L. lra.
    + apply A in L. lra.
Qed.

(* Плоская вершина — валентность 6; вершины икосаэдра и валентности 7. *)
Lemma link_examples :
  defect_at (concat (fan 6)) 0%nat == 0 /\
  link_length 5 1 == 5 /\ link_length 6 1 == 6 /\ link_length 7 1 == 7 /\
  0 < defect_at (concat (fan 5)) 0%nat /\ defect_at (concat (fan 7)) 0%nat < 0.
Proof.
  split; [ rewrite fan_hub_defect; vm_compute; reflexivity | ].
  split; [ vm_compute; reflexivity | ].
  split; [ vm_compute; reflexivity | ].
  split; [ vm_compute; reflexivity | ].
  split; rewrite fan_hub_defect; vm_compute; reflexivity.
Qed.

(* То же с дефектом файла process/ProcessRegge.v (pi заменено на 22/7). *)
Corollary link_length_by_regge_deficit : forall (k : nat) (ell : Q),
  PRg.pi_approx * link_length k ell ==
  PRg.pi_approx * link_length 6 ell - 3 * ell * PRg.deficit_angle k.
Proof.
  intros k ell. rewrite (RD.regge_deficit_is_gauss_bonnet_defect k).
  rewrite (link_length_by_defect k ell), fan_hub_defect. ring.
Qed.

(* ====================================================================== *)
(* 4. Разность кривизны и красное смещение на решётке Шварцшильда          *)
(* ====================================================================== *)

Lemma radial_edge_outside : forall (M ell : Q) (k : nat),
  0 < SR.schwarzschild_factor M ell k ->
  SR.schwarz_radial_edge M ell k == ell / SR.schwarzschild_factor M ell k.
Proof.
  intros M ell k H. unfold SR.schwarz_radial_edge. cbv zeta.
  destruct (Qlt_le_dec 0 (SR.schwarzschild_factor M ell k)) as [ _ | Hle ].
  - reflexivity.
  - exfalso. lra.
Qed.

(* ★ Ход часов оболочки определяется её кривизной. *)
Theorem time_edge_from_curvature : forall (M ell tau0 : Q) (k : nat),
  0 < SR.schwarzschild_factor M ell k ->
  SR.schwarz_time_edge M ell tau0 k * (ell + SR.radial_curvature M ell k) == tau0 * ell.
Proof.
  intros M ell tau0 k Hf. unfold SR.schwarz_time_edge, SR.radial_curvature.
  rewrite (radial_edge_outside M ell k Hf).
  set (f := SR.schwarzschild_factor M ell k) in *. field. lra.
Qed.

(* У источника и у приёмника произведение «ход часов × (ell + кривизна)» одно и то же. *)
Theorem redshift_ratio_is_curvature_ratio : forall (M ell tau0 : Q) (k1 k2 : nat),
  0 < SR.schwarzschild_factor M ell k1 -> 0 < SR.schwarzschild_factor M ell k2 ->
  SR.schwarz_time_edge M ell tau0 k1 * (ell + SR.radial_curvature M ell k1) ==
  SR.schwarz_time_edge M ell tau0 k2 * (ell + SR.radial_curvature M ell k2).
Proof.
  intros M ell tau0 k1 k2 H1 H2. transitivity (tau0 * ell).
  - apply time_edge_from_curvature. exact H1.
  - symmetry. apply time_edge_from_curvature. exact H2.
Qed.

Lemma inv_lt_iff : forall a b : Q, 0 < a -> 0 < b -> (/ b < / a <-> a < b).
Proof.
  intros a b Ha Hb.
  assert (Ia : 0 < / a) by (apply Qinv_lt_0_compat; exact Ha).
  assert (Ib : 0 < / b) by (apply Qinv_lt_0_compat; exact Hb).
  assert (Ea : a * / a == 1) by (apply Qmult_inv_r; lra).
  assert (Eb : b * / b == 1) by (apply Qmult_inv_r; lra).
  set (x := / a) in *. set (y := / b) in *.
  split; intro H.
  - destruct (Qlt_le_dec a b) as [ L | L ]; [ exact L | exfalso ].
    assert (P1 : 0 <= (a - b) * y) by (apply Qmult_le_0_compat; lra).
    assert (P2 : 0 < a * (x - y)) by (apply Qmult_lt_0_compat; lra).
    assert (E : (a - b) * y + a * (x - y) == a * x - b * y) by ring. lra.
  - destruct (Qlt_le_dec y x) as [ L | L ]; [ exact L | exfalso ].
    assert (P1 : 0 < (b - a) * x) by (apply Qmult_lt_0_compat; lra).
    assert (P2 : 0 <= b * (y - x)) by (apply Qmult_le_0_compat; lra).
    assert (E : (b - a) * x + b * (y - x) == b * y - a * x) by ring. lra.
Qed.

(* ★ Разность кривизны даёт красное смещение: из двух оболочек вне горизонта часы
     идут медленнее ровно на той, где кривизна больше. *)
Theorem redshift_iff_curvature_differs : forall (M ell tau0 : Q) (k1 k2 : nat),
  0 < ell -> 0 < tau0 ->
  0 < SR.schwarzschild_factor M ell k1 -> 0 < SR.schwarzschild_factor M ell k2 ->
  (SR.schwarz_time_edge M ell tau0 k1 < SR.schwarz_time_edge M ell tau0 k2
   <-> SR.radial_curvature M ell k2 < SR.radial_curvature M ell k1).
Proof.
  intros M ell tau0 k1 k2 Hell Htau H1 H2.
  unfold SR.schwarz_time_edge, SR.radial_curvature.
  rewrite (radial_edge_outside M ell k1 H1), (radial_edge_outside M ell k2 H2).
  set (f1 := SR.schwarzschild_factor M ell k1) in *.
  set (f2 := SR.schwarzschild_factor M ell k2) in *.
  pose proof (inv_lt_iff f1 f2 H1 H2) as HI. unfold Qdiv.
  set (x := / f1) in *. set (y := / f2) in *.
  split; intro H.
  - assert (L : f1 < f2).
    { destruct (Qlt_le_dec f1 f2) as [ L | L ]; [ exact L | exfalso ].
      assert (P : 0 <= tau0 * (f1 - f2)) by (apply Qmult_le_0_compat; lra).
      assert (E : tau0 * (f1 - f2) == tau0 * f1 - tau0 * f2) by ring. lra. }
    apply HI in L.
    assert (P : 0 < ell * (x - y)) by (apply Qmult_lt_0_compat; lra).
    assert (E : ell * (x - y) == ell * x - ell * y) by ring. lra.
  - assert (L : y < x).
    { destruct (Qlt_le_dec y x) as [ L | L ]; [ exact L | exfalso ].
      assert (P : 0 <= ell * (y - x)) by (apply Qmult_le_0_compat; lra).
      assert (E : ell * (y - x) == ell * y - ell * x) by ring. lra. }
    apply HI in L.
    assert (P : 0 < tau0 * (f2 - f1)) by (apply Qmult_lt_0_compat; lra).
    assert (E : tau0 * (f2 - f1) == tau0 * f2 - tau0 * f1) by ring. lra.
Qed.

(* Смещения нет ровно тогда, когда кривизны у источника и у приёмника равны. *)
Theorem no_redshift_iff_equal_curvature : forall (M ell tau0 : Q) (k1 k2 : nat),
  0 < ell -> 0 < tau0 ->
  0 < SR.schwarzschild_factor M ell k1 -> 0 < SR.schwarzschild_factor M ell k2 ->
  (SR.schwarz_time_edge M ell tau0 k1 == SR.schwarz_time_edge M ell tau0 k2
   <-> SR.radial_curvature M ell k1 == SR.radial_curvature M ell k2).
Proof.
  intros M ell tau0 k1 k2 Hell Htau H1 H2.
  pose proof (redshift_iff_curvature_differs M ell tau0 k1 k2 Hell Htau H1 H2) as A.
  pose proof (redshift_iff_curvature_differs M ell tau0 k2 k1 Hell Htau H2 H1) as B.
  set (t1 := SR.schwarz_time_edge M ell tau0 k1) in *.
  set (t2 := SR.schwarz_time_edge M ell tau0 k2) in *.
  set (c1 := SR.radial_curvature M ell k1) in *.
  set (c2 := SR.radial_curvature M ell k2) in *.
  split; intro E.
  - destruct (Q_dec c1 c2) as [ [ L | L ] | Eq ]; [ | | exact Eq ].
    + apply B in L. lra.
    + apply A in L. lra.
  - destruct (Q_dec t1 t2) as [ [ L | L ] | Eq ]; [ | | exact Eq ].
    + apply A in L. lra.
    + apply B in L. lra.
Qed.

(* Оболочка ближе к центру искривлена сильнее, и часы на ней идут медленнее. *)
Corollary closer_shell_more_curved_and_slower : forall (M ell tau0 : Q) (k1 k2 : nat),
  0 < M -> 0 < ell -> 0 < tau0 -> (k1 < k2)%nat ->
  0 < SR.schwarzschild_factor M ell k1 ->
  SR.radial_curvature M ell k2 < SR.radial_curvature M ell k1 /\
  SR.schwarz_time_edge M ell tau0 k1 < SR.schwarz_time_edge M ell tau0 k2.
Proof.
  intros M ell tau0 k1 k2 HM Hell Htau Hk H1.
  pose proof (DGG.schwarzschild_factor_increasing M ell k1 k2 HM Hell Hk) as Hf.
  assert (H2 : 0 < SR.schwarzschild_factor M ell k2) by lra.
  pose proof (DGG.time_edge_redshift M ell tau0 k1 k2 HM Hell Htau Hk) as Ht.
  split; [ | exact Ht ].
  apply (redshift_iff_curvature_differs M ell tau0 k1 k2 Hell Htau H1 H2). exact Ht.
Qed.

(* Пример: M = 5, ell = 1 — оболочки 19 (r = 20) и 29 (r = 30). *)
Lemma redshift_example_M5 :
  SR.radial_curvature 5 1 19 == 1 /\ SR.radial_curvature 5 1 29 == 1 # 2 /\
  SR.schwarz_time_edge 5 1 1 19 == 1 # 2 /\ SR.schwarz_time_edge 5 1 1 29 == 2 # 3.
Proof. repeat split; vm_compute; reflexivity. Qed.
