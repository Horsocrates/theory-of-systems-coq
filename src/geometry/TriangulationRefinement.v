(** * TriangulationRefinement.v — A manifold as a PROCESS of nested triangulations:
      subdividing a face keeps the curvature of every old vertex, the new vertex
      is flat, and the total defect is the same at every stage
      (Part XII, chapters 2 and 6: "Manifold as a process")

    Elements: a triangulated surface — a list of triangles, a triangle — three
              corners (vertex, angle in units of pi); a stage of the process —
              such a list; the number of the new vertex.
    Roles:    the subdivided triangle = role-place of the refinement; the new
              vertex = role-new resolution; the defect of a vertex =
              role-curvature at the point; the total defect = role-global
              invariant of the process.
    Rules:    stellar subdivision — a triangle (a, b, c) is replaced by the
              three triangles (a, b, v), (b, c, v), (c, a, v), every old angle
              is halved between the two pieces that share its vertex, and the
              angles at v complete each piece to a Euclidean triangle.

    ============ E/R/R разбор ============
      Rules (L5): звёздное разбиение треугольника: (a, b, c) заменяется на
                  (a, b, v), (b, c, v), (c, a, v); прежний угол делится пополам
                  между двумя кусками при той же вершине; углы при v дополняют
                  каждый кусок до евклидова треугольника.
      Roles (L4): разбиваемый треугольник — роль-место уточнения; новая вершина
                  — роль-новое разрешение; дефект вершины — роль-кривизна в
                  точке; суммарный дефект — роль-инвариант процесса.
      Elements  : конечные данные (L1 + P4): списки треугольников с
                  рациональными углами, номера вершин.
    ДИАГНОСТИКА P4: в прежнем файле [ProcessManifold.v] стадия была четвёркой
    чисел (число вершин, число рёбер, длина ребра, суммарный дефект), а
    «стабилизация кривизны» — постоянством набранного числа. Здесь стадия —
    сама триангуляция, следующая стадия получена из неё разбиением грани, и
    доказано о самих списках граней: прежние грани, кроме разбитой, остаются;
    прежние вершины остаются и сохраняют дефект; новая вершина плоская;
    суммарный дефект не меняется. Сферический и плоский примеры прежнего
    файла суть счётные тени двух таких процессов — от икосаэдра и от тора.

    PROVED (all closed under the global context):
      - one step: the old faces other than the subdivided one stay, the
        vertices stay ([stellar_keeps_faces], [stellar_vertices_nested]);
        ★ the defect of every old vertex is unchanged and the new vertex is
        flat ([stellar_defect_old], [stellar_defect_new]); the total defect is
        unchanged ([stellar_total_defect]); V, E, F grow by 1, 3, 2
        ([stellar_counts]);
      - the process [refine_surface]: at every stage the old vertices keep
        their defect, the new ones are flat, the total defect is that of the
        initial surface ([refine_defect_old], [refine_defect_new],
        [refine_total_defect]); the stages are nested
        ([refine_vertices_nested], [refine_surface_add]);
      - ★ the sphere: the refinements of the icosahedron have total defect 4
        at every stage, and the record [sphere_manifold] of the earlier file
        carries exactly their counts and their defect
        ([sphere_stage_total_defect], [sphere_manifold_is_icosahedron_refinement]);
      - ★ the flat case: the refinements of a triangulated torus are flat at
        every vertex of every stage, and the record [flat_manifold] carries
        their counts ([flat_stage_flat_everywhere],
        [flat_manifold_is_torus_refinement]);
      - for ANY sequence of closed surfaces with one Euler characteristic the
        total defect is the same at all stages ([total_defect_stable],
        [pm_of_surfaces_stable]); an infinite family where the defect moves
        between the vertices and the total stays 4 ([bipyr_total_defect]);
      - the properties of the earlier record that were stated and not proved
        ([sphere_refining], [flat_finer], [sphere_finer]); what the record
        does not fix ([pm_properties_do_not_tie_fields],
        [curvature_stable_is_constant]).

    NOT claimed: a shrinking step of the refined surfaces (the surfaces here
    are combinatorial, with angles and without edge lengths; the field
    pm_edge_length of the earlier record is a sequence of numbers not tied to
    a triangulation); that every triangle is eventually subdivided into
    arbitrarily small pieces; that a list of faces is a closed surface in the
    combinatorial sense; smooth manifolds and charts.

    STATUS: 61 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith ZArith Lia List Lqa PeanoNat Bool.
Import ListNotations.
From ToS Require Import geometry.DiscreteGaussBonnet.
From ToS Require Import geometry.DescartesGaussBonnet.
From ToS Require Import stdlib.ProcessManifold.
Open Scope Q_scope.

(* ===================================================================== *)
(*  1. Звёздное разбиение треугольника                                      *)
(* ===================================================================== *)

Lemma angle_at_app : forall c1 c2 v, angle_at (c1 ++ c2) v == angle_at c1 v + angle_at c2 v.
Proof. intros c1 c2 v. unfold angle_at. rewrite filter_app. apply angle_sum_app. Qed.

Lemma angle_at_cons : forall c cs v,
  angle_at (c :: cs) v == (if Nat.eqb (fst c) v then snd c else 0) + angle_at cs v.
Proof.
  intros c cs v. unfold angle_at, angle_sum. simpl.
  destruct (Nat.eqb (fst c) v); simpl; ring.
Qed.

Lemma angle_at_nil : forall v, angle_at [] v == 0.
Proof. intro v. reflexivity. Qed.

(* no corner at v: the angle there is 0 *)
Lemma angle_at_none : forall cs v, Forall (fun c => fst c <> v) cs -> angle_at cs v == 0.
Proof.
  induction cs as [ | c cs IH ]; intros v H.
  - reflexivity.
  - inversion H as [ | c' cs' Hc Hcs ]; subst. rewrite angle_at_cons, (IH v Hcs).
    destruct (Nat.eqb_spec (fst c) v) as [ E | NE ]; [ contradiction | ring ].
Qed.

(* the three pieces of the triangle f around the new vertex v *)
Definition stellar_pieces (v : nat) (f : PFace) : list PFace :=
  match f with
  | [ (a, al); (b, be); (c, ga) ] =>
      [ [ (a, (1 # 2) * al); (b, (1 # 2) * be); (v, 1 - (1 # 2) * al - (1 # 2) * be) ];
        [ (b, (1 # 2) * be); (c, (1 # 2) * ga); (v, 1 - (1 # 2) * be - (1 # 2) * ga) ];
        [ (c, (1 # 2) * ga); (a, (1 # 2) * al); (v, 1 - (1 # 2) * ga - (1 # 2) * al) ] ]
  | _ => [ f ]
  end.

(* subdivide the first face of the list; the pieces go to the end of the list *)
Definition stellar (v : nat) (fs : list PFace) : list PFace :=
  match fs with
  | [] => []
  | f :: rest => rest ++ stellar_pieces v f
  end.

Definition is_tri (f : PFace) : Prop := length f = 3%nat.

Lemma is_tri_inv : forall f, is_tri f ->
  exists a al b be c ga, f = [ (a, al); (b, be); (c, ga) ].
Proof.
  intros f H. unfold is_tri in H.
  destruct f as [ | [a al] [ | [b be] [ | [c ga] [ | x f ] ] ] ]; simpl in H; try discriminate H.
  exists a, al, b, be, c, ga. reflexivity.
Qed.

(* the angles of the pieces at an OLD vertex add up to the old angle *)
Lemma pieces_angle_old : forall v f w, is_tri f -> w <> v ->
  angle_at (concat (stellar_pieces v f)) w == angle_at f w.
Proof.
  intros v f w Hf Hw. destruct (is_tri_inv f Hf) as [a [al [b [be [c [ga E]]]]]]. subst f.
  assert (Hv : Nat.eqb v w = false) by (apply Nat.eqb_neq; intro; subst; contradiction).
  cbn [stellar_pieces concat app].
  rewrite !angle_at_cons. change (angle_at [] w) with 0. cbn [fst snd]. rewrite Hv.
  destruct (Nat.eqb a w), (Nat.eqb b w), (Nat.eqb c w); ring.
Qed.

(* the angles of the pieces at the NEW vertex add up to a full turn *)
Lemma pieces_angle_new : forall v f, is_tri f -> face_euclid f ->
  Forall (fun c => fst c <> v) f ->
  angle_at (concat (stellar_pieces v f)) v == 2.
Proof.
  intros v f Hf He Hn. destruct (is_tri_inv f Hf) as [a [al [b [be [c [ga E]]]]]]. subst f.
  unfold face_euclid, angle_sum in He. cbn [map snd dgb_qsum length] in He.
  change (inject_Z (Z.of_nat 3)) with 3 in He.
  inversion Hn as [ | x1 l1 Ha H1 ]; subst. inversion H1 as [ | x2 l2 Hb H2 ]; subst.
  inversion H2 as [ | x3 l3 Hc H3 ]; subst. cbn [fst] in Ha, Hb, Hc.
  apply Nat.eqb_neq in Ha. apply Nat.eqb_neq in Hb. apply Nat.eqb_neq in Hc.
  cbn [stellar_pieces concat app].
  rewrite !angle_at_cons. change (angle_at [] v) with 0. cbn [fst snd].
  rewrite Ha, Hb, Hc, Nat.eqb_refl. lra.
Qed.

(* every piece is a Euclidean triangle *)
Lemma pieces_euclid : forall v f, face_euclid f -> Forall face_euclid (stellar_pieces v f).
Proof.
  intros v f He.
  destruct f as [ | [a al] [ | [b be] [ | [c ga] [ | x f ] ] ] ];
    try (cbn [stellar_pieces]; apply Forall_cons; [ exact He | apply Forall_nil ]).
  cbn [stellar_pieces].
  repeat (apply Forall_cons;
          [ unfold face_euclid, angle_sum; cbn [map snd dgb_qsum length];
            change (inject_Z (Z.of_nat 3)) with 3; ring | ]).
  apply Forall_nil.
Qed.

Lemma pieces_tri : forall v f, is_tri f -> Forall is_tri (stellar_pieces v f).
Proof.
  intros v f Hf. destruct (is_tri_inv f Hf) as [a [al [b [be [c [ga E]]]]]]. subst f.
  cbn [stellar_pieces]. repeat (apply Forall_cons; [ reflexivity | ]). apply Forall_nil.
Qed.

Lemma pieces_counts : forall v f, is_tri f ->
  length (stellar_pieces v f) = 3%nat /\ length (concat (stellar_pieces v f)) = 9%nat.
Proof.
  intros v f Hf. destruct (is_tri_inv f Hf) as [a [al [b [be [c [ga E]]]]]]. subst f.
  split; reflexivity.
Qed.

Lemma pieces_bound : forall v f, is_tri f -> Forall (fun c => (fst c < v)%nat) f ->
  Forall (fun c => (fst c < S v)%nat) (concat (stellar_pieces v f)).
Proof.
  intros v f Hf Hb. destruct (is_tri_inv f Hf) as [a [al [b [be [c [ga E]]]]]]. subst f.
  inversion Hb as [ | x1 l1 Ha H1 ]; subst. inversion H1 as [ | x2 l2 Hb' H2 ]; subst.
  inversion H2 as [ | x3 l3 Hc H3 ]; subst. cbn [fst] in Ha, Hb', Hc.
  cbn [stellar_pieces concat app].
  repeat (apply Forall_cons; [ cbn [fst]; lia | ]). apply Forall_nil.
Qed.

(* the vertices of a piece are the new vertex and vertices of the subdivided triangle *)
Lemma pieces_inside : forall v f g, is_tri f -> In g (stellar_pieces v f) ->
  incl (map fst g) (v :: map fst f).
Proof.
  intros v f g Hf Hg. destruct (is_tri_inv f Hf) as [a [al [b [be [c [ga E]]]]]]. subst f.
  cbn [stellar_pieces] in Hg. cbn [map fst].
  destruct Hg as [ Hg | [ Hg | [ Hg | [] ] ] ]; subst g; cbn [map fst];
    intros x Hx; simpl in Hx; simpl; tauto.
Qed.

(* every vertex of the subdivided triangle is a vertex of some piece *)
Lemma pieces_keep_vertices : forall v f, is_tri f ->
  incl (map fst f) (map fst (concat (stellar_pieces v f))).
Proof.
  intros v f Hf. destruct (is_tri_inv f Hf) as [a [al [b [be [c [ga E]]]]]]. subst f.
  cbn [stellar_pieces concat app map fst]. intros x Hx. simpl in Hx. simpl. tauto.
Qed.

(* ===================================================================== *)
(*  2. Один шаг уточнения: что сохраняется                                  *)
(* ===================================================================== *)

(* the other faces stay *)
Theorem stellar_keeps_faces : forall v f rest g, In g rest -> In g (stellar v (f :: rest)).
Proof. intros v f rest g H. unfold stellar. apply in_or_app. left. exact H. Qed.

(* the vertices stay *)
Theorem stellar_vertices_nested : forall v f rest, is_tri f ->
  incl (map fst (concat (f :: rest))) (map fst (concat (stellar v (f :: rest)))).
Proof.
  intros v f rest Hf x Hx. unfold stellar. rewrite concat_app, map_app. apply in_or_app.
  cbn [concat] in Hx. rewrite map_app in Hx. apply in_app_or in Hx.
  destruct Hx as [ Hx | Hx ]; [ right; apply (pieces_keep_vertices v f Hf); exact Hx | left; exact Hx ].
Qed.

Lemma angle_at_stellar_old : forall v f rest w, is_tri f -> w <> v ->
  angle_at (concat (stellar v (f :: rest))) w == angle_at (concat (f :: rest)) w.
Proof.
  intros v f rest w Hf Hw. unfold stellar. rewrite concat_app, angle_at_app.
  cbn [concat]. rewrite angle_at_app. rewrite (pieces_angle_old v f w Hf Hw). ring.
Qed.

(* ★ the defect of every old vertex is unchanged *)
Theorem stellar_defect_old : forall v f rest w, is_tri f -> w <> v ->
  defect_at (concat (stellar v (f :: rest))) w == defect_at (concat (f :: rest)) w.
Proof.
  intros v f rest w Hf Hw. unfold defect_at. rewrite (angle_at_stellar_old v f rest w Hf Hw).
  reflexivity.
Qed.

Lemma lt_neq_Forall : forall (cs : list Corner) v,
  Forall (fun c => (fst c < v)%nat) cs -> Forall (fun c => fst c <> v) cs.
Proof.
  intros cs v H. apply Forall_forall. intros c Hc.
  rewrite Forall_forall in H. specialize (H c Hc). lia.
Qed.

(* ★ the new vertex is flat *)
Theorem stellar_defect_new : forall v f rest, is_tri f -> face_euclid f ->
  Forall (fun c => (fst c < v)%nat) (concat (f :: rest)) ->
  defect_at (concat (stellar v (f :: rest))) v == 0.
Proof.
  intros v f rest Hf He Hb. cbn [concat] in Hb. apply Forall_app in Hb. destruct Hb as [Hbf Hbr].
  unfold defect_at, stellar. rewrite concat_app, angle_at_app.
  rewrite (angle_at_none (concat rest) v (lt_neq_Forall _ _ Hbr)).
  rewrite (pieces_angle_new v f Hf He (lt_neq_Forall _ _ Hbf)). ring.
Qed.

Lemma nsum_ext_lt : forall f g V, (forall v, (v < V)%nat -> f v == g v) -> nsum f V == nsum g V.
Proof.
  intros f g V. induction V as [ | k IH ]; intro H; simpl.
  - reflexivity.
  - rewrite IH by (intros v Hv; apply H; lia). rewrite (H k) by lia. reflexivity.
Qed.

(* ★ the total defect is unchanged: V grows by one, the new vertex adds 0 *)
Theorem stellar_total_defect : forall V f rest, is_tri f -> face_euclid f ->
  Forall (fun c => (fst c < V)%nat) (concat (f :: rest)) ->
  total_defect (concat (stellar V (f :: rest))) (S V) == total_defect (concat (f :: rest)) V.
Proof.
  intros V f rest Hf He Hb. unfold total_defect. cbn [nsum].
  rewrite (stellar_defect_new V f rest Hf He Hb).
  rewrite (nsum_ext_lt (defect_at (concat (stellar V (f :: rest)))) (defect_at (concat (f :: rest))) V).
  - ring.
  - intros v Hv. apply stellar_defect_old; [ exact Hf | lia ].
Qed.

(* F grows by 2, the number of sides by 6 (E by 3) *)
Theorem stellar_counts : forall v f rest, is_tri f ->
  length (stellar v (f :: rest)) = (length (f :: rest) + 2)%nat /\
  length (concat (stellar v (f :: rest))) = (length (concat (f :: rest)) + 6)%nat.
Proof.
  intros v f rest Hf. destruct (pieces_counts v f Hf) as [P1 P2]. unfold stellar. split.
  - rewrite length_app, P1. simpl. lia.
  - rewrite concat_app, length_app, P2. cbn [concat]. rewrite length_app.
    unfold is_tri in Hf. lia.
Qed.

(* ===================================================================== *)
(*  3. Процесс уточнения                                                    *)
(* ===================================================================== *)

(* a triangulated surface with vertices 0 .. V-1 *)
Definition tri_surface (V : nat) (fs : list PFace) : Prop :=
  fs <> [] /\ Forall is_tri fs /\ Forall face_euclid fs /\
  Forall (fun c => (fst c < V)%nat) (concat fs).

Lemma stellar_tri_surface : forall V fs, tri_surface V fs -> tri_surface (S V) (stellar V fs).
Proof.
  intros V fs [Hne [Ht [He Hb]]]. destruct fs as [ | f rest ]; [ contradiction | ].
  inversion Ht as [ | f' r' Htf Htr ]; subst. inversion He as [ | f' r' Hef Her ]; subst.
  cbn [concat] in Hb. apply Forall_app in Hb. destruct Hb as [Hbf Hbr].
  unfold stellar. split; [ | split; [ | split ] ].
  - destruct (pieces_counts V f Htf) as [P1 _]. intro E.
    apply (f_equal (@length PFace)) in E. rewrite length_app, P1 in E. simpl in E. lia.
  - apply Forall_app. split; [ exact Htr | apply pieces_tri; exact Htf ].
  - apply Forall_app. split; [ exact Her | apply pieces_euclid; exact Hef ].
  - rewrite concat_app. apply Forall_app. split.
    + apply Forall_forall. intros c Hc. rewrite Forall_forall in Hbr. specialize (Hbr c Hc). lia.
    + apply pieces_bound; assumption.
Qed.

(* n steps of refinement; step k adds the vertex V0 + k *)
Fixpoint refine_surface (n V0 : nat) (fs : list PFace) : list PFace :=
  match n with
  | O => fs
  | S k => stellar (V0 + k) (refine_surface k V0 fs)
  end.

Lemma refine_tri_surface : forall n V0 fs, tri_surface V0 fs ->
  tri_surface (V0 + n) (refine_surface n V0 fs).
Proof.
  induction n as [ | n IH ]; intros V0 fs H.
  - rewrite Nat.add_0_r. exact H.
  - cbn [refine_surface]. rewrite Nat.add_succ_r. apply stellar_tri_surface. apply IH. exact H.
Qed.

(* the process can be continued from any stage *)
Theorem refine_surface_add : forall m n V0 fs,
  refine_surface (n + m) V0 fs = refine_surface m (V0 + n) (refine_surface n V0 fs).
Proof.
  induction m as [ | m IH ]; intros n V0 fs.
  - rewrite Nat.add_0_r. reflexivity.
  - rewrite Nat.add_succ_r. cbn [refine_surface]. rewrite IH. rewrite Nat.add_assoc. reflexivity.
Qed.

Lemma stellar_total_defect_surface : forall V fs, tri_surface V fs ->
  total_defect (concat (stellar V fs)) (S V) == total_defect (concat fs) V.
Proof.
  intros V fs [Hne [Ht [He Hb]]]. destruct fs as [ | f rest ]; [ contradiction | ].
  inversion Ht; subst. inversion He; subst. apply stellar_total_defect; assumption.
Qed.

(* ★ the total defect of every stage is that of the initial surface *)
Theorem refine_total_defect : forall n V0 fs, tri_surface V0 fs ->
  total_defect (concat (refine_surface n V0 fs)) (V0 + n) == total_defect (concat fs) V0.
Proof.
  induction n as [ | n IH ]; intros V0 fs H.
  - rewrite Nat.add_0_r. reflexivity.
  - cbn [refine_surface]. rewrite Nat.add_succ_r.
    rewrite (stellar_total_defect_surface (V0 + n) _ (refine_tri_surface n V0 fs H)).
    apply IH. exact H.
Qed.

Lemma stellar_defect_old_surface : forall V fs w, tri_surface V fs -> w <> V ->
  defect_at (concat (stellar V fs)) w == defect_at (concat fs) w.
Proof.
  intros V fs w [Hne [Ht [He Hb]]] Hw. destruct fs as [ | f rest ]; [ contradiction | ].
  inversion Ht; subst. apply stellar_defect_old; assumption.
Qed.

Lemma stellar_defect_new_surface : forall V fs, tri_surface V fs ->
  defect_at (concat (stellar V fs)) V == 0.
Proof.
  intros V fs [Hne [Ht [He Hb]]]. destruct fs as [ | f rest ]; [ contradiction | ].
  inversion Ht; subst. inversion He; subst. apply stellar_defect_new; assumption.
Qed.

(* ★ every vertex of the initial surface keeps its defect at all stages *)
Theorem refine_defect_old : forall n V0 fs w, tri_surface V0 fs -> (w < V0)%nat ->
  defect_at (concat (refine_surface n V0 fs)) w == defect_at (concat fs) w.
Proof.
  induction n as [ | n IH ]; intros V0 fs w H Hw.
  - reflexivity.
  - cbn [refine_surface].
    rewrite (stellar_defect_old_surface (V0 + n) _ w (refine_tri_surface n V0 fs H)) by lia.
    apply IH; assumption.
Qed.

(* ★ every vertex added by the process is flat at all later stages *)
Theorem refine_defect_new : forall n V0 fs w, tri_surface V0 fs ->
  (V0 <= w)%nat -> (w < V0 + n)%nat ->
  defect_at (concat (refine_surface n V0 fs)) w == 0.
Proof.
  induction n as [ | n IH ]; intros V0 fs w H H1 H2.
  - lia.
  - cbn [refine_surface]. destruct (Nat.eq_dec w (V0 + n)) as [ E | NE ].
    + subst w. apply stellar_defect_new_surface. apply refine_tri_surface. exact H.
    + rewrite (stellar_defect_old_surface (V0 + n) _ w (refine_tri_surface n V0 fs H) NE).
      apply IH; [ exact H | exact H1 | lia ].
Qed.

Lemma stellar_counts_surface : forall V fs, tri_surface V fs ->
  length (stellar V fs) = (length fs + 2)%nat /\
  length (concat (stellar V fs)) = (length (concat fs) + 6)%nat.
Proof.
  intros V fs [Hne [Ht [He Hb]]]. destruct fs as [ | f rest ]; [ contradiction | ].
  inversion Ht; subst. apply stellar_counts. assumption.
Qed.

(* the counts: F grows by 2 and the number of sides by 6 at every step *)
Theorem refine_counts : forall n V0 fs, tri_surface V0 fs ->
  length (refine_surface n V0 fs) = (length fs + 2 * n)%nat /\
  length (concat (refine_surface n V0 fs)) = (length (concat fs) + 6 * n)%nat.
Proof.
  induction n as [ | n IH ]; intros V0 fs H.
  - split; simpl; lia.
  - cbn [refine_surface]. destruct (IH V0 fs H) as [I1 I2].
    destruct (stellar_counts_surface (V0 + n) _ (refine_tri_surface n V0 fs H)) as [S1 S2].
    split; lia.
Qed.

Lemma stellar_vertices_nested_surface : forall V fs, tri_surface V fs ->
  incl (map fst (concat fs)) (map fst (concat (stellar V fs))).
Proof.
  intros V fs [Hne [Ht [He Hb]]]. destruct fs as [ | f rest ]; [ contradiction | ].
  inversion Ht; subst. apply stellar_vertices_nested. assumption.
Qed.

(* the stages are nested: the vertices of a stage are vertices of every later stage *)
Theorem refine_vertices_nested : forall n V0 fs, tri_surface V0 fs ->
  incl (map fst (concat fs)) (map fst (concat (refine_surface n V0 fs))).
Proof.
  induction n as [ | n IH ]; intros V0 fs H.
  - apply incl_refl.
  - cbn [refine_surface]. eapply incl_tran; [ apply IH; exact H | ].
    apply (stellar_vertices_nested_surface (V0 + n)). apply refine_tri_surface. exact H.
Qed.

(* ===================================================================== *)
(*  4. Сфера: уточнения икосаэдра                                           *)
(* ===================================================================== *)

Local Ltac forall_list :=
  repeat (apply Forall_cons; [ vm_compute; first [ reflexivity | lia ] | ]); apply Forall_nil.

Lemma icosa_tri_surface : tri_surface 12 icosa_faces.
Proof.
  split; [ discriminate | split; [ | split ] ].
  - forall_list.
  - forall_list.
  - vm_compute. forall_list.
Qed.

(* stage K: the icosahedron after 10 K subdivisions *)
Definition sphere_stage (K : nat) : list PFace := refine_surface (10 * K) 12 icosa_faces.

(* ★ the total defect is 4 at every stage — by theorem, not by a typed-in constant *)
Theorem sphere_stage_total_defect : forall K,
  total_defect (concat (sphere_stage K)) (12 + 10 * K) == 4.
Proof.
  intro K. unfold sphere_stage. rewrite (refine_total_defect (10 * K) 12 icosa_faces icosa_tri_surface).
  exact icosa_gauss_bonnet.
Qed.

(* the twelve vertices of the icosahedron keep the defect 1/3; all the others are flat *)
Theorem sphere_stage_defects : forall K w,
  ((w < 12)%nat -> defect_at (concat (sphere_stage K)) w == 1 # 3) /\
  ((12 <= w)%nat -> (w < 12 + 10 * K)%nat -> defect_at (concat (sphere_stage K)) w == 0).
Proof.
  intros K w. unfold sphere_stage. split.
  - intro Hw. rewrite (refine_defect_old (10 * K) 12 icosa_faces w icosa_tri_surface Hw).
    do 12 (destruct w as [ | w ]; [ vm_compute; reflexivity | ]). lia.
  - intros H1 H2. apply refine_defect_new; [ exact icosa_tri_surface | exact H1 | exact H2 ].
Qed.

Theorem sphere_stage_counts : forall K,
  length (sphere_stage K) = (20 + 20 * K)%nat /\
  length (concat (sphere_stage K)) = (2 * (30 + 30 * K))%nat.
Proof.
  intro K. unfold sphere_stage.
  destruct (refine_counts (10 * K) 12 icosa_faces icosa_tri_surface) as [C1 C2].
  assert (L1 : length icosa_faces = 20%nat) by reflexivity.
  assert (L2 : length (concat icosa_faces) = 60%nat) by reflexivity.
  split; lia.
Qed.

(* the stages are nested: stage K+1 is stage K after ten more subdivisions *)
Theorem sphere_stage_nested : forall K,
  sphere_stage (S K) = refine_surface 10 (12 + 10 * K) (sphere_stage K) /\
  incl (map fst (concat (sphere_stage K))) (map fst (concat (sphere_stage (S K)))).
Proof.
  intro K. assert (E : sphere_stage (S K) = refine_surface 10 (12 + 10 * K) (sphere_stage K)).
  { unfold sphere_stage. replace (10 * S K)%nat with (10 * K + 10)%nat by lia.
    apply refine_surface_add. }
  split; [ exact E | ]. rewrite E. apply refine_vertices_nested.
  unfold sphere_stage. apply refine_tri_surface. exact icosa_tri_surface.
Qed.

(* ★ the record sphere_manifold of ProcessManifold.v carries the counts and the
   defect of these stages: V, E, and the deficit (22/7) * (total defect) *)
Theorem sphere_manifold_is_icosahedron_refinement : forall K,
  pm_vertices sphere_manifold K = (12 + 10 * K)%nat /\
  length (concat (sphere_stage K)) = (2 * pm_edges sphere_manifold K)%nat /\
  pm_total_deficit sphere_manifold K
  == (22 # 7) * total_defect (concat (sphere_stage K)) (pm_vertices sphere_manifold K).
Proof.
  intro K. destruct (sphere_stage_counts K) as [_ C2].
  split; [ reflexivity | split; [ exact C2 | ] ].
  change (pm_vertices sphere_manifold K) with (12 + 10 * K)%nat.
  rewrite sphere_stage_total_defect. reflexivity.
Qed.

(* ===================================================================== *)
(*  5. Плоский случай: уточнения триангулированного тора                    *)
(* ===================================================================== *)

(* the 2 x 2 square torus, each square cut by a diagonal: 4 vertices, 12 edges,
   8 right isosceles triangles (angles 1/2, 1/4, 1/4 in units of pi) *)
Definition torus2_faces : list PFace :=
  [ [ (0, 1 # 4); (2, 1 # 2); (3, 1 # 4) ]; [ (0, 1 # 4); (3, 1 # 4); (1, 1 # 2) ];
    [ (1, 1 # 4); (3, 1 # 2); (2, 1 # 4) ]; [ (1, 1 # 4); (2, 1 # 4); (0, 1 # 2) ];
    [ (2, 1 # 4); (0, 1 # 2); (1, 1 # 4) ]; [ (2, 1 # 4); (1, 1 # 4); (3, 1 # 2) ];
    [ (3, 1 # 4); (1, 1 # 2); (0, 1 # 4) ]; [ (3, 1 # 4); (0, 1 # 4); (2, 1 # 2) ] ]%nat.

Lemma torus2_tri_surface : tri_surface 4 torus2_faces.
Proof.
  split; [ discriminate | split; [ | split ] ].
  - forall_list.
  - forall_list.
  - vm_compute. forall_list.
Qed.

Lemma torus2_flat : forall w, (w < 4)%nat -> defect_at (concat torus2_faces) w == 0.
Proof. intros w Hw. do 4 (destruct w as [ | w ]; [ vm_compute; reflexivity | ]). lia. Qed.

(* the number of subdivisions up to stage K: 4 (K+1)^2 - 4 *)
Definition flat_steps (K : nat) : nat := (4 * (K * K + 2 * K))%nat.

Lemma flat_steps_vertices : forall K, (4 + flat_steps K = 4 * S K * S K)%nat.
Proof. intro K. unfold flat_steps. lia. Qed.

Definition flat_stage (K : nat) : list PFace := refine_surface (flat_steps K) 4 torus2_faces.

(* ★ flat at EVERY vertex of EVERY stage *)
Theorem flat_stage_flat_everywhere : forall K w, (w < 4 * S K * S K)%nat ->
  defect_at (concat (flat_stage K)) w == 0.
Proof.
  intros K w Hw. unfold flat_stage. rewrite <- flat_steps_vertices in Hw.
  destruct (Nat.lt_ge_cases w 4) as [ H | H ].
  - rewrite (refine_defect_old (flat_steps K) 4 torus2_faces w torus2_tri_surface H).
    apply torus2_flat. exact H.
  - apply refine_defect_new; [ exact torus2_tri_surface | exact H | exact Hw ].
Qed.

Theorem flat_stage_total_defect : forall K,
  total_defect (concat (flat_stage K)) (4 * S K * S K) == 0.
Proof.
  intro K. rewrite <- flat_steps_vertices. unfold flat_stage.
  rewrite (refine_total_defect (flat_steps K) 4 torus2_faces torus2_tri_surface).
  vm_compute. reflexivity.
Qed.

Theorem flat_stage_nested : forall K,
  incl (map fst (concat (flat_stage K))) (map fst (concat (flat_stage (S K)))).
Proof.
  intro K. assert (E : flat_stage (S K)
      = refine_surface (4 * (2 * K + 3)) (4 + flat_steps K) (flat_stage K)).
  { unfold flat_stage. replace (flat_steps (S K)) with (flat_steps K + 4 * (2 * K + 3))%nat
      by (unfold flat_steps; lia).
    apply refine_surface_add. }
  rewrite E. apply refine_vertices_nested.
  unfold flat_stage. apply refine_tri_surface. exact torus2_tri_surface.
Qed.

(* ★ the record flat_manifold of ProcessManifold.v carries the counts and the
   (zero) defect of these stages *)
Theorem flat_manifold_is_torus_refinement : forall K,
  pm_vertices flat_manifold K = (4 + flat_steps K)%nat /\
  length (concat (flat_stage K)) = (2 * pm_edges flat_manifold K)%nat /\
  pm_total_deficit flat_manifold K
  == (22 # 7) * total_defect (concat (flat_stage K)) (pm_vertices flat_manifold K).
Proof.
  intro K. unfold flat_stage.
  destruct (refine_counts (flat_steps K) 4 torus2_faces torus2_tri_surface) as [_ C2].
  assert (L2 : length (concat torus2_faces) = 24%nat) by reflexivity.
  split; [ | split ].
  - cbn [pm_vertices flat_manifold]. rewrite flat_steps_vertices. reflexivity.
  - cbn [pm_edges flat_manifold]. rewrite C2, L2. unfold flat_steps. lia.
  - cbn [pm_vertices pm_total_deficit flat_manifold].
    fold (flat_stage K). rewrite flat_stage_total_defect. reflexivity.
Qed.

(* ===================================================================== *)
(*  6. Всякая последовательность поверхностей одной характеристики          *)
(* ===================================================================== *)

(* a sequence of closed polyhedral surfaces with one Euler characteristic chi:
   the total defect is 2 chi at every stage *)
Theorem total_defect_stable : forall (fs : nat -> list PFace) (V E : nat -> nat) (chi : Z),
  (forall K, Forall face_euclid (fs K)) ->
  (forall K, Forall (fun c => (fst c < V K)%nat) (concat (fs K))) ->
  (forall K, length (concat (fs K)) = (2 * E K)%nat) ->
  (forall K, euler (Z.of_nat (V K)) (Z.of_nat (E K)) (Z.of_nat (length (fs K))) = chi) ->
  forall K, total_defect (concat (fs K)) (V K) == 2 * inject_Z chi.
Proof.
  intros fs V E chi H1 H2 H3 H4 K.
  rewrite (descartes_gauss_bonnet (fs K) (V K) (E K) (H1 K) (H2 K) (H3 K)), (H4 K).
  reflexivity.
Qed.

(* the process-manifold of such a sequence: the deficit field is COMPUTED from the faces *)
Definition pm_of_surfaces (fs : nat -> list PFace) (V E : nat -> nat) (len : nat -> Q)
  : ProcessManifold :=
  mkPM 2 V E len (fun K => total_defect (concat (fs K)) (V K)).

Theorem pm_of_surfaces_stable : forall fs V E len chi,
  (forall K, Forall face_euclid (fs K)) ->
  (forall K, Forall (fun c => (fst c < V K)%nat) (concat (fs K))) ->
  (forall K, length (concat (fs K)) = (2 * E K)%nat) ->
  (forall K, euler (Z.of_nat (V K)) (Z.of_nat (E K)) (Z.of_nat (length (fs K))) = chi) ->
  pm_curvature_stable (pm_of_surfaces fs V E len).
Proof.
  intros fs V E len chi H1 H2 H3 H4 K. unfold pm_of_surfaces. simpl.
  rewrite (total_defect_stable fs V E chi H1 H2 H3 H4 (S K)).
  rewrite (total_defect_stable fs V E chi H1 H2 H3 H4 K). reflexivity.
Qed.

(* an infinite family: the bipyramid over an n-gon, glued from 2n equilateral triangles;
   vertices: 0, 1 (the two apexes) and 2 .. n+1 (the equator). The defect of an apex is
   2 - n/3 and changes with n; the total stays 4 *)
Definition bipyr_pair (n i : nat) : list PFace :=
  [ reg_face tri_angle [0%nat; (2 + i)%nat; (2 + (S i) mod n)%nat];
    reg_face tri_angle [1%nat; (2 + i)%nat; (2 + (S i) mod n)%nat] ].
Definition bipyr (n : nat) : list PFace := flat_map (bipyr_pair n) (seq 0 n).

Lemma bipyr_lengths : forall (n : nat) (l : list nat),
  length (flat_map (bipyr_pair n) l) = (2 * length l)%nat /\
  length (concat (flat_map (bipyr_pair n) l)) = (6 * length l)%nat.
Proof.
  intros n l. induction l as [ | i l [IH1 IH2] ].
  - split; reflexivity.
  - split.
    + simpl. simpl in IH1. rewrite IH1. lia.
    + simpl. simpl in IH2. rewrite IH2. lia.
Qed.

Lemma bipyr_euclid : forall n, Forall face_euclid (bipyr n).
Proof.
  intro n. unfold bipyr. apply Forall_flat_map. apply Forall_forall. intros i _.
  unfold bipyr_pair. repeat (apply Forall_cons; [ vm_compute; reflexivity | ]). apply Forall_nil.
Qed.

Lemma bipyr_vertices : forall n, (1 <= n)%nat ->
  Forall (fun c => (fst c < n + 2)%nat) (concat (bipyr n)).
Proof.
  intros n Hn. apply Forall_concat. unfold bipyr. apply Forall_flat_map.
  apply Forall_forall. intros i Hi. apply in_seq in Hi.
  pose proof (Nat.mod_upper_bound (S i) n ltac:(lia)) as Hm.
  unfold bipyr_pair, reg_face.
  repeat (apply Forall_cons; [ repeat (apply Forall_cons; [ simpl; lia | ]); apply Forall_nil | ]).
  apply Forall_nil.
Qed.

(* ★ for every n the total defect of the bipyramid is 4 *)
Theorem bipyr_total_defect : forall n, (1 <= n)%nat ->
  total_defect (concat (bipyr n)) (n + 2) == 4.
Proof.
  intros n Hn. destruct (bipyr_lengths n (seq 0 n)) as [L1 L2]. rewrite length_seq in L1, L2.
  apply (sphere_total_defect_4 (bipyr n) (n + 2) (3 * n)).
  - apply bipyr_euclid.
  - apply bipyr_vertices. exact Hn.
  - unfold bipyr. rewrite L2. lia.
  - unfold bipyr. rewrite L1. unfold euler. lia.
Qed.

(* ===================================================================== *)
(*  7. Запись прежнего файла: что доказано и чего она не закрепляет         *)
(* ===================================================================== *)

Lemma sphere_refining : pm_refining sphere_manifold.
Proof. intro K. unfold sphere_manifold, pm_vertices. lia. Qed.

Lemma inv_succ_le : forall K : nat,
  1 / inject_Z (Z.of_nat (S (S K))) <= 1 / inject_Z (Z.of_nat (S K)).
Proof.
  intro K.
  assert (Hx : 0 < inject_Z (Z.of_nat (S K))).
  { change 0 with (inject_Z 0). rewrite <- Zlt_Qlt. lia. }
  assert (Hy : inject_Z (Z.of_nat (S (S K))) == inject_Z (Z.of_nat (S K)) + 1).
  { rewrite (Nat2Z.inj_succ (S K)). unfold Z.succ. rewrite inject_Z_plus. reflexivity. }
  rewrite Hy. set (x := inject_Z (Z.of_nat (S K))) in *.
  apply Qle_shift_div_l; [ exact Hx | ].
  setoid_replace (1 / (x + 1) * x) with (x / (x + 1)) by (field; lra).
  apply Qle_shift_div_r; lra.
Qed.

Lemma flat_finer : pm_finer flat_manifold.
Proof. intro K. unfold flat_manifold, pm_edge_length. apply inv_succ_le. Qed.

Lemma sphere_finer : pm_finer sphere_manifold.
Proof. intro K. unfold sphere_manifold, pm_edge_length. apply inv_succ_le. Qed.

(* pm_curvature_stable = the deficit is the same at ALL stages *)
Lemma curvature_stable_is_constant : forall M, pm_curvature_stable M ->
  forall K, pm_total_deficit M K == pm_total_deficit M 0.
Proof.
  intros M H K. induction K as [ | K IH ]; [ reflexivity | rewrite (H K); exact IH ].
Qed.

(* the three properties of the record do not tie its fields together: a record
   without vertices and edges, with total deficit 5, satisfies all of them *)
Definition empty_curved : ProcessManifold :=
  mkPM 2 (fun _ => 0%nat) (fun _ => 0%nat) (fun _ => 0) (fun _ => 5).

Lemma pm_properties_do_not_tie_fields :
  pm_refining empty_curved /\ pm_finer empty_curved /\ pm_curvature_stable empty_curved.
Proof.
  split; [ | split ]; intro K; unfold empty_curved; simpl; [ lia | lra | reflexivity ].
Qed.

(* ★ the two examples of the record, with everything the chapter says of them *)
Theorem process_manifolds_of_the_record :
  (pm_refining flat_manifold /\ pm_finer flat_manifold /\ pm_curvature_stable flat_manifold) /\
  (pm_refining sphere_manifold /\ pm_finer sphere_manifold /\ pm_curvature_stable sphere_manifold).
Proof.
  split; split; [ exact flat_refining | split; [ exact flat_finer | exact flat_curvature_stable ]
                | exact sphere_refining | split; [ exact sphere_finer | exact sphere_curvature_stable ] ].
Qed.
