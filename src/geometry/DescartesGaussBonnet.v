(** * DescartesGaussBonnet.v — The discrete Gauss–Bonnet theorem (Descartes) for
      ANY closed polyhedral surface given by its faces: the total angular
      defect, in units of pi, equals 2 (V - E + F)
      (Part XII, chapter 2: "Gauss–Bonnet: the defect equals the topology")

    Elements: vertices 0 .. V-1; corners (vertex, interior angle in units of
              pi — a rational number); a face = the list of its corners; a
              surface = the list of its faces.
    Roles:    the angle at a corner = role-share of a full turn; the defect at
              a vertex, 2 minus the sum of the angles there = role-curvature
              concentrated at the point; V - E + F = role-topological count.
    Rules:    the angles of a Euclidean k-gon sum to k - 2 (in units of pi);
              every corner sits at one of the V vertices; the faces have 2E
              sides in all (every edge borders two faces).

    ============ E/R/R разбор ============
      Rules (L5): сумма углов евклидова k-угольника равна k − 2 (в единицах
                  π); каждое ребро принадлежит двум граням (в счётной форме:
                  у граней всего 2E сторон); дефект вершины — 2 минус сумма
                  углов при ней.
      Roles (L4): угол — роль-доля полного оборота; дефект — роль-кривизна,
                  сосредоточенная в вершине; V − E + F — роль-счёт топологии.
      Elements  : конечные данные (L1 + P4): номера вершин, рациональные углы
                  в единицах π, списки граней.
    ДИАГНОСТИКА P4: кривизна и топология связаны теоремой о самой поверхности —
    конечном списке граней, — а не вычислением на трёх отдельно набранных
    числах. В прежнем файле `DiscreteGaussBonnet.v` число вершин, число граней
    при вершине и угол задавались независимо от V, E, F; здесь дефект каждой
    вершины ВЫЧИСЛЯЕТСЯ из углов граней, сходящихся в ней, и сумма дефектов
    выводится равной 2(V − E + F) для всякого списка граней и всяких углов.
    Число π в утверждение не входит: всё записано в его единицах.

    PROVED (all closed under the global context):
      - ★ [descartes_gauss_bonnet]: for any list of faces with Euclidean
        angle sums, corners at the vertices 0 .. V-1 and 2E sides in all, the
        total defect is 2 (V - E + F);
      - the value does not depend on the angles
        ([total_defect_independent_of_angles]); for a sphere it is 4
        ([sphere_total_defect_4]);
      - the five Platonic solids as incidence data ([tetra_gauss_bonnet],
        [cube_gauss_bonnet], [octa_gauss_bonnet], [icosa_gauss_bonnet],
        [dodeca_gauss_bonnet]); the vertex defects computed from the incidence
        are the numbers of the earlier file
        ([platonic_vertex_defects_from_incidence]);
      - non-regular surfaces: a square pyramid with different defects at the
        apex and at the base ([pyramid_gauss_bonnet], [pyramid_defects_differ]),
        a prism, a tetrahedron with unequal angles ([skew_tetra_gauss_bonnet]);
      - a torus: the total defect is 0 ([torus_gauss_bonnet]);
      - the interior angle of a regular n-gon is (n - 2)/n ([reg_angle_values]);
        for all five solids the defect sum of the earlier file equals 2 chi
        with chi = 2 ([all_platonic_defect_is_2chi]);
      - V - E + F does not change under the elementary subdivisions
        ([euler_subdivision_invariant]);
      - the formula 2 * (22/7) * chi of [SimplicialHomology.v] is the total
        defect multiplied by that approximation of pi
        ([gb_predict_is_total_defect]); the constant deficit of the sphere
        process of [ProcessManifold.v] is its value at chi = 2
        ([sphere_manifold_deficit_is_gb_predict]).

    NOT claimed: that the list of faces is a closed surface in the
    combinatorial sense (each edge in exactly two faces) — the theorem takes
    the count 2E as a premise, and for the examples the count is computed, not
    derived from an edge list; invariance of V - E + F under an arbitrary
    change of triangulation; the smooth Gauss–Bonnet theorem (there is no
    smooth curvature and no integral in the formalization); the value of pi.

    STATUS: 28 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith ZArith Lia List Lqa PeanoNat.
Import ListNotations.
From ToS Require Import geometry.DiscreteGaussBonnet.
From ToS Require stdlib.SimplicialHomology stdlib.ProcessManifold.
Module SH := SimplicialHomology.
Module PM := ProcessManifold.
Open Scope Q_scope.

(* ===================================================================== *)
(*  1. Дефекты вершин и углы правильных граней                             *)
(* ===================================================================== *)

Theorem platonic_vertex_defects :
  vertex_defect_pi 3 tri_angle == 1 /\ vertex_defect_pi 3 sq_angle == 1 # 2 /\
  vertex_defect_pi 4 tri_angle == 2 # 3 /\ vertex_defect_pi 3 pent_angle == 1 # 5 /\
  vertex_defect_pi 5 tri_angle == 1 # 3.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* interior angle of the regular n-gon in units of pi: (n - 2) / n *)
Definition reg_angle (n : nat) : Q := inject_Z (Z.of_nat n - 2) / inject_Z (Z.of_nat n).
Lemma reg_angle_values :
  reg_angle 3 == tri_angle /\ reg_angle 4 == sq_angle /\ reg_angle 5 == pent_angle.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ===================================================================== *)
(*  2. Теорема Декарта — Гаусса — Бонне для всякого списка граней            *)
(* ===================================================================== *)

(* a corner of a face: (vertex id, interior angle in units of pi) *)
Definition Corner : Type := (nat * Q)%type.
Definition PFace : Type := list Corner.

Fixpoint dgb_qsum (l : list Q) : Q :=
  match l with [] => 0 | x :: t => x + dgb_qsum t end.

Fixpoint nsum (f : nat -> Q) (V : nat) : Q :=
  match V with O => 0 | S k => nsum f k + f k end.

Definition angle_sum (cs : list Corner) : Q := dgb_qsum (map snd cs).

(* sum of the angles of all corners sitting at vertex v *)
Definition angle_at (cs : list Corner) (v : nat) : Q :=
  angle_sum (filter (fun c => Nat.eqb (fst c) v) cs).

(* angular defect at v, in units of pi *)
Definition defect_at (cs : list Corner) (v : nat) : Q := 2 - angle_at cs v.

(* total defect over the vertices 0 .. V-1 *)
Definition total_defect (cs : list Corner) (V : nat) : Q := nsum (defect_at cs) V.

(* a Euclidean k-gon: the interior angles sum to (k - 2) pi *)
Definition face_euclid (f : PFace) : Prop :=
  angle_sum f == inject_Z (Z.of_nat (length f)) - 2.

Lemma dgb_qsum_app : forall l1 l2, dgb_qsum (l1 ++ l2) == dgb_qsum l1 + dgb_qsum l2.
Proof.
  induction l1 as [ | x l1 IH ]; intro l2; simpl.
  - ring.
  - rewrite IH. ring.
Qed.

Lemma angle_sum_app : forall c1 c2, angle_sum (c1 ++ c2) == angle_sum c1 + angle_sum c2.
Proof. intros. unfold angle_sum. rewrite map_app. apply dgb_qsum_app. Qed.

Lemma nsum_ext : forall f g V, (forall v, f v == g v) -> nsum f V == nsum g V.
Proof.
  intros f g V H. induction V as [ | k IH ]; simpl.
  - reflexivity.
  - rewrite IH, (H k). reflexivity.
Qed.

Lemma nsum_plus : forall f g V, nsum (fun v => f v + g v) V == nsum f V + nsum g V.
Proof.
  intros f g V. induction V as [ | k IH ]; simpl.
  - ring.
  - rewrite IH. ring.
Qed.

Lemma nsum_const_minus : forall c f V,
  nsum (fun v => c - f v) V == inject_Z (Z.of_nat V) * c - nsum f V.
Proof.
  intros c f V. induction V as [ | k IH ].
  - simpl. ring.
  - change (nsum (fun v => c - f v) (S k)) with (nsum (fun v => c - f v) k + (c - f k)).
    change (nsum f (S k)) with (nsum f k + f k).
    rewrite IH. rewrite Nat2Z.inj_succ. unfold Z.succ. rewrite inject_Z_plus. ring.
Qed.

Lemma nsum_delta : forall (i : nat) (x : Q) V, (i < V)%nat ->
  nsum (fun v => if Nat.eqb i v then x else 0) V == x.
Proof.
  intros i x V. induction V as [ | k IH ]; intro Hi.
  - lia.
  - simpl. destruct (Nat.eqb_spec i k) as [ E | NE ].
    + subst k.
      assert (Z0 : nsum (fun v => if Nat.eqb i v then x else 0) i == 0).
      { clear IH Hi. assert (G : forall W, (W <= i)%nat ->
                 nsum (fun v => if Nat.eqb i v then x else 0) W == 0).
        { induction W as [ | w IHw ]; intro Hw; simpl.
          - reflexivity.
          - rewrite IHw by lia. destruct (Nat.eqb_spec i w); [ lia | ring ]. }
        apply G. lia. }
      rewrite Z0. ring.
    + rewrite IH by lia. ring.
Qed.

(* regrouping: summing the angles vertex by vertex = summing over all corners *)
Lemma angles_regroup : forall (cs : list Corner) V,
  Forall (fun c => (fst c < V)%nat) cs ->
  nsum (angle_at cs) V == angle_sum cs.
Proof.
  induction cs as [ | c cs IH ]; intros V HV.
  - unfold angle_at, angle_sum. simpl.
    clear HV. induction V as [ | k IHk ]; simpl; [ reflexivity | rewrite IHk; ring ].
  - inversion HV as [ | c' cs' Hc Hcs ]; subst.
    assert (E : forall v, angle_at (c :: cs) v
                          == (if Nat.eqb (fst c) v then snd c else 0) + angle_at cs v).
    { intro v. unfold angle_at, angle_sum. simpl.
      destruct (Nat.eqb (fst c) v); simpl; ring. }
    rewrite (nsum_ext _ _ V E). rewrite nsum_plus.
    rewrite (nsum_delta (fst c) (snd c) V Hc). rewrite (IH V Hcs).
    unfold angle_sum. simpl. ring.
Qed.

(* summing the angles face by face *)
Lemma faces_angle_sum : forall fs : list PFace,
  Forall face_euclid fs ->
  angle_sum (concat fs)
  == inject_Z (Z.of_nat (length (concat fs))) - 2 * inject_Z (Z.of_nat (length fs)).
Proof.
  induction fs as [ | f fs IH ]; intro H.
  - simpl. unfold angle_sum. simpl. ring.
  - inversion H as [ | f' fs' Hf Hfs ]; subst.
    unfold face_euclid in Hf.
    simpl concat. rewrite angle_sum_app. rewrite (IH Hfs). rewrite Hf.
    rewrite length_app. simpl length.
    rewrite Nat2Z.inj_add, Nat2Z.inj_succ. unfold Z.succ.
    rewrite !inject_Z_plus. ring.
Qed.

(* ★ Descartes / discrete Gauss–Bonnet, in units of pi:
     for ANY list of faces (each a list of corners (vertex, angle)) such that
       - every face is a Euclidean polygon (angles sum to k - 2),
       - every corner sits at one of the vertices 0 .. V-1,
       - the faces have 2E sides in total (every edge borders two faces),
     the total angular defect equals 2 (V - E + F). *)
Theorem descartes_gauss_bonnet : forall (fs : list PFace) (V E : nat),
  Forall face_euclid fs ->
  Forall (fun c => (fst c < V)%nat) (concat fs) ->
  length (concat fs) = (2 * E)%nat ->
  total_defect (concat fs) V
  == 2 * inject_Z (euler (Z.of_nat V) (Z.of_nat E) (Z.of_nat (length fs))).
Proof.
  intros fs V E Hf Hv HE. unfold total_defect, defect_at.
  rewrite nsum_const_minus. rewrite (angles_regroup _ V Hv).
  rewrite (faces_angle_sum fs Hf). rewrite HE.
  unfold euler, Z.sub. rewrite Nat2Z.inj_mul.
  rewrite !inject_Z_plus, inject_Z_mult, inject_Z_opp.
  change (inject_Z (Z.of_nat 2)) with 2. ring.
Qed.

(* the value does not depend on the angles: two angle assignments on the same
   combinatorics give the same total defect *)
Corollary total_defect_independent_of_angles : forall (fs fs' : list PFace) (V E : nat),
  Forall face_euclid fs -> Forall face_euclid fs' ->
  Forall (fun c => (fst c < V)%nat) (concat fs) ->
  Forall (fun c => (fst c < V)%nat) (concat fs') ->
  length (concat fs) = (2 * E)%nat -> length (concat fs') = (2 * E)%nat ->
  length fs = length fs' ->
  total_defect (concat fs) V == total_defect (concat fs') V.
Proof.
  intros fs fs' V E H1 H2 H3 H4 H5 H6 H7.
  rewrite (descartes_gauss_bonnet fs V E H1 H3 H5).
  rewrite (descartes_gauss_bonnet fs' V E H2 H4 H6). rewrite H7. reflexivity.
Qed.

(* sphere: chi = 2  ->  total defect 4 *)
Corollary sphere_total_defect_4 : forall (fs : list PFace) (V E : nat),
  Forall face_euclid fs ->
  Forall (fun c => (fst c < V)%nat) (concat fs) ->
  length (concat fs) = (2 * E)%nat ->
  (euler (Z.of_nat V) (Z.of_nat E) (Z.of_nat (length fs)) = 2)%Z ->
  total_defect (concat fs) V == 4.
Proof.
  intros fs V E H1 H2 H3 H4. rewrite (descartes_gauss_bonnet fs V E H1 H2 H3), H4.
  reflexivity.
Qed.

(* ===================================================================== *)
(*  3. Пять платоновых тел как списки граней; пирамида, призма, тор          *)
(* ===================================================================== *)

(* ---------- the five Platonic solids as actual incidence data ---------- *)
Definition reg_face (a : Q) (vs : list nat) : PFace := map (fun v => (v, a)) vs.

Definition tetra_faces : list PFace :=
  map (reg_face tri_angle) [ [0;1;2]; [0;1;3]; [0;2;3]; [1;2;3] ]%nat.
Definition cube_faces : list PFace :=
  map (reg_face sq_angle)
    [ [0;1;2;3]; [4;5;6;7]; [0;1;5;4]; [1;2;6;5]; [2;3;7;6]; [3;0;4;7] ]%nat.
Definition octa_faces : list PFace :=
  map (reg_face tri_angle)
    [ [0;1;2]; [0;2;3]; [0;3;4]; [0;4;1]; [5;1;2]; [5;2;3]; [5;3;4]; [5;4;1] ]%nat.
Definition icosa_faces : list PFace :=
  map (reg_face tri_angle)
    [ [0;1;2]; [0;2;3]; [0;3;4]; [0;4;5]; [0;5;1];
      [1;2;6]; [2;3;7]; [3;4;8]; [4;5;9]; [5;1;10];
      [2;6;7]; [3;7;8]; [4;8;9]; [5;9;10]; [1;10;6];
      [11;6;7]; [11;7;8]; [11;8;9]; [11;9;10]; [11;10;6] ]%nat.
Definition dodeca_faces : list PFace :=
  map (reg_face pent_angle)
    [ [0;1;2;3;4];
      [0;1;6;10;5]; [1;2;7;11;6]; [2;3;8;12;7]; [3;4;9;13;8]; [4;0;5;14;9];
      [10;6;11;16;15]; [11;7;12;17;16]; [12;8;13;18;17]; [13;9;14;19;18]; [14;5;10;15;19];
      [15;16;17;18;19] ]%nat.

Local Ltac forall_list :=
  repeat (apply Forall_cons; [ vm_compute; first [ reflexivity | lia ] | ]); apply Forall_nil.

Local Ltac solid V E :=
  apply (sphere_total_defect_4 _ V E);
  [ forall_list
  | vm_compute; forall_list
  | vm_compute; reflexivity
  | vm_compute; reflexivity ].

Theorem tetra_gauss_bonnet : total_defect (concat tetra_faces) 4 == 4.
Proof. solid 4%nat 6%nat. Qed.
Theorem cube_gauss_bonnet : total_defect (concat cube_faces) 8 == 4.
Proof. solid 8%nat 12%nat. Qed.
Theorem octa_gauss_bonnet : total_defect (concat octa_faces) 6 == 4.
Proof. solid 6%nat 12%nat. Qed.
Theorem icosa_gauss_bonnet : total_defect (concat icosa_faces) 12 == 4.
Proof. solid 12%nat 30%nat. Qed.
Theorem dodeca_gauss_bonnet : total_defect (concat dodeca_faces) 20 == 4.
Proof. solid 20%nat 30%nat. Qed.

(* the vertex defects computed from the incidence data are the numbers of the file *)
Theorem platonic_vertex_defects_from_incidence :
  (forall v, (v < 4)%nat  -> defect_at (concat tetra_faces) v  == vertex_defect_pi 3 tri_angle) /\
  (forall v, (v < 8)%nat  -> defect_at (concat cube_faces) v   == vertex_defect_pi 3 sq_angle) /\
  (forall v, (v < 6)%nat  -> defect_at (concat octa_faces) v   == vertex_defect_pi 4 tri_angle) /\
  (forall v, (v < 12)%nat -> defect_at (concat icosa_faces) v  == vertex_defect_pi 5 tri_angle) /\
  (forall v, (v < 20)%nat -> defect_at (concat dodeca_faces) v == vertex_defect_pi 3 pent_angle).
Proof.
  split; [ | split; [ | split; [ | split ] ] ]; intros v Hv;
    do 20 (destruct v as [ | v ];
           [ first [ exfalso; lia | vm_compute; reflexivity ] | ]); exfalso; lia.
Qed.

(* ---------- non-regular solids and a torus ---------- *)
(* square pyramid with equilateral sides: apex 0, base 1..4 *)
Definition pyramid_faces : list PFace :=
  reg_face sq_angle [1;2;3;4]%nat ::
  map (reg_face tri_angle) [ [0;1;2]; [0;2;3]; [0;3;4]; [0;4;1] ]%nat.
Theorem pyramid_gauss_bonnet : total_defect (concat pyramid_faces) 5 == 4.
Proof. solid 5%nat 8%nat. Qed.
Theorem pyramid_defects_differ :
  defect_at (concat pyramid_faces) 0 == 2 # 3 /\ defect_at (concat pyramid_faces) 1 == 5 # 6.
Proof. split; vm_compute; reflexivity. Qed.

(* triangular prism *)
Definition prism_faces : list PFace :=
  map (reg_face tri_angle) [ [0;1;2]; [3;4;5] ]%nat ++
  map (reg_face sq_angle) [ [0;1;4;3]; [1;2;5;4]; [2;0;3;5] ]%nat.
Theorem prism_gauss_bonnet : total_defect (concat prism_faces) 6 == 4.
Proof. solid 6%nat 9%nat. Qed.

(* a tetrahedron with unequal (rational, in units of pi) face angles *)
Definition skew_tetra_faces : list PFace :=
  [ [ (0, 1#2); (1, 1#4); (2, 1#4) ];
    [ (0, 1#3); (1, 1#3); (3, 1#3) ];
    [ (0, 1#6); (2, 1#2); (3, 1#3) ];
    [ (1, 1#5); (2, 2#5); (3, 2#5) ] ]%nat.
Theorem skew_tetra_gauss_bonnet : total_defect (concat skew_tetra_faces) 4 == 4.
Proof. solid 4%nat 6%nat. Qed.

(* the 3 x 3 square torus: 9 vertices, 18 edges, 9 square faces; chi = 0 *)
Definition torus_faces : list PFace :=
  map (reg_face sq_angle)
    [ [0;1;4;3]; [1;2;5;4]; [2;0;3;5];
      [3;4;7;6]; [4;5;8;7]; [5;3;6;8];
      [6;7;1;0]; [7;8;2;1]; [8;6;0;2] ]%nat.
Theorem torus_gauss_bonnet : total_defect (concat torus_faces) 9 == 0.
Proof.
  rewrite (descartes_gauss_bonnet torus_faces 9 18).
  - vm_compute. reflexivity.
  - forall_list.
  - vm_compute. forall_list.
  - vm_compute. reflexivity.
Qed.

(* ===================================================================== *)
(*  4. Прежние числа и эйлерова характеристика                               *)
(* ===================================================================== *)

(* for all five solids the defect sum of DiscreteGaussBonnet.v is 2 chi, chi = 2 *)
Theorem all_platonic_defect_is_2chi :
  (total_defect_pi 4 3 tri_angle   == 2 * inject_Z (euler 4 6 4)    /\ (euler 4 6 4 = 2)%Z) /\
  (total_defect_pi 8 3 sq_angle    == 2 * inject_Z (euler 8 12 6)   /\ (euler 8 12 6 = 2)%Z) /\
  (total_defect_pi 6 4 tri_angle   == 2 * inject_Z (euler 6 12 8)   /\ (euler 6 12 8 = 2)%Z) /\
  (total_defect_pi 20 3 pent_angle == 2 * inject_Z (euler 20 30 12) /\ (euler 20 30 12 = 2)%Z) /\
  (total_defect_pi 12 5 tri_angle  == 2 * inject_Z (euler 12 30 20) /\ (euler 12 30 20 = 2)%Z).
Proof. repeat split; vm_compute; reflexivity. Qed.

(* V - E + F does not change under the elementary subdivisions of a triangulation *)
Theorem euler_subdivision_invariant : forall V E F : Z,
  euler (V + 1) (E + 3) (F + 2) = euler V E F      (* a new vertex inside a triangle, or on an edge *)
  /\ euler V (E + 1) (F + 1) = euler V E F.        (* a new diagonal splitting a face *)
Proof. intros V E F. unfold euler. split; lia. Qed.

(* ===================================================================== *)
(*  5. Формула Гаусса — Бонне прежних файлов есть сумма дефектов             *)
(* ===================================================================== *)

(* the formula 2 * (22/7) * chi of SimplicialHomology.v (pi ~ 22/7) is the total
   defect of the surface multiplied by that approximation of pi *)
Theorem gb_predict_is_total_defect : forall (fs : list PFace) (V E : nat),
  Forall face_euclid fs ->
  Forall (fun c => (fst c < V)%nat) (concat fs) ->
  length (concat fs) = (2 * E)%nat ->
  SH.gauss_bonnet_predict (euler (Z.of_nat V) (Z.of_nat E) (Z.of_nat (length fs)))
  == (22 # 7) * total_defect (concat fs) V.
Proof.
  intros fs V E H1 H2 H3. rewrite (descartes_gauss_bonnet fs V E H1 H2 H3).
  unfold SH.gauss_bonnet_predict. ring.
Qed.

(* the constant deficit of the sphere process of ProcessManifold.v is the value of
   that formula at chi = 2, at every step of the process *)
Theorem sphere_manifold_deficit_is_gb_predict : forall K : nat,
  PM.pm_total_deficit PM.sphere_manifold K == SH.gauss_bonnet_predict 2.
Proof. intro K. vm_compute. reflexivity. Qed.
