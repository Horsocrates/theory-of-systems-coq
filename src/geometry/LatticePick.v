(** * LatticePick.v — Pick's formula with the lattice points actually COUNTED:
      the rectangle and the unimodular triangle
      (Part XII, chapter 1: "Lattice and integer measure: Pick's area")

    Elements: lattice points (x, y) of Z^2; a rectangle [0,w] x [0,h]; a
              triangle with vertices (0,0), (a,b), (c,d); the finite list of
              the lattice points of the rectangle.
    Roles:    I = role-count of the interior points; B = role-count of the
              boundary points; the doubled area 2A = role-measure given by
              the shoelace determinant ([PickTheorem.tarea]).
    Rules:    Pick's formula A = I + B/2 - 1, here in the doubled integer form
              2A = 2I + B - 2; a point belongs to the closed triangle iff it
              lies on the left of each of the three sides.

    ============ E/R/R разбор ============
      Rules (L5): формула Пика 2A = 2I + B − 2; принадлежность узла фигуре —
                  три неравенства (треугольник) или два двойных неравенства
                  (прямоугольник); площадь — определитель (шнуровка).
      Roles (L4): I — роль-счёт внутренних узлов; B — роль-счёт граничных;
                  2A — роль-мера, целое число.
      Elements  : узлы решётки — пары целых чисел; узлы прямоугольника —
                  конечный список, узлы треугольника — три вершины.
    ДИАГНОСТИКА P4: площадь получена СЧЁТОМ конечного числа узлов, а не
    исчерпанием бесконечно мелких частей. В прежнем файле `PickTheorem.v` числа
    I и B были подставлены формулами; здесь узлы предъявлены (списком для
    прямоугольника, перечнем вершин для треугольника), сосчитаны, и счёт
    сведён с площадью по шнуровке.

    PROVED (all closed under the global context):
      - the unimodular triangle (a d - b c = 1): its lattice points are
        exactly the three vertices ([unimodular_triangle_only_vertices],
        [unimodular_triangle_vertices_in]); it has no interior lattice point
        ([unimodular_triangle_no_interior]); Pick's formula with I = 0, B = 3
        ([pick_unimodular_triangle]); the unit triangle is an instance
        ([pick_formula_unit_triangle]);
      - the rectangle [0, w+1] x [0, h+1]: its lattice points are a list
        without repetitions ([rect_grid_nodup], [rect_grid_spec]); the interior points
        number w * h, the boundary points 2 (w + h + 2)
        ([pick_rectangle_counted]); the doubled shoelace area of the
        rectangle, cut into two triangles, is 2 (w+1) (h+1)
        ([rectangle_shoelace]); Pick's formula with the counted I and B
        ([pick_formula_rectangle]).

    NOT claimed: Pick's theorem for an arbitrary lattice polygon (it needs a
    decomposition into unimodular triangles and additivity of I + B/2 - 1);
    a triangle of determinant other than 1; a rectangle not parallel to the
    axes. The orientation a d - b c = -1 is the same triangle with the two
    vertices listed in the other order.

    STATUS: 18 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import ZArith Lia List Bool Arith.
Import ListNotations.
From ToS Require stdlib.PickTheorem.

Module PK := PickTheorem.

(* ===================================================================== *)
(*  1. Унимодулярный треугольник: узлы — ровно три вершины                 *)
(* ===================================================================== *)

Section Triangle.
Open Scope Z_scope.

(* Замкнутый треугольник O = (0,0), P = (a,b), Q = (c,d) положительной
   ориентации: точка (x,y) лежит по левую сторону от каждой из трёх сторон
   OP, PQ, QO. *)
Definition in_tri (a b c d x y : Z) : Prop :=
  0 <= a*y - b*x
  /\ 0 <= (c - a)*(y - b) - (d - b)*(x - a)
  /\ 0 <= x*d - y*c.

(* Внутренность: все три неравенства строгие. *)
Definition in_tri_strict (a b c d x y : Z) : Prop :=
  0 < a*y - b*x
  /\ 0 < (c - a)*(y - b) - (d - b)*(x - a)
  /\ 0 < x*d - y*c.

(* ★ В унимодулярном треугольнике (ad − bc = 1) узлов решётки, кроме трёх
     вершин, нет. *)
Theorem unimodular_triangle_only_vertices : forall a b c d x y : Z,
  a*d - b*c = 1 -> in_tri a b c d x y ->
  (x = 0 /\ y = 0) \/ (x = a /\ y = b) \/ (x = c /\ y = d).
Proof.
  intros a b c d x y Hdet (H1 & H3 & H2).
  assert (E3 : (c - a)*(y - b) - (d - b)*(x - a)
               = (a*d - b*c) - (x*d - y*c) - (a*y - b*x)) by ring.
  assert (Ex : (x*d - y*c)*a + (a*y - b*x)*c = x*(a*d - b*c)) by ring.
  assert (Ey : (x*d - y*c)*b + (a*y - b*x)*d = y*(a*d - b*c)) by ring.
  rewrite Hdet in E3, Ex, Ey. rewrite E3 in H3. clear E3.
  remember (x*d - y*c) as s eqn:Hs. remember (a*y - b*x) as t eqn:Ht.
  clear Hs Ht.
  assert (Hc : (s = 0 /\ t = 0) \/ (s = 1 /\ t = 0) \/ (s = 0 /\ t = 1)) by lia.
  destruct Hc as [[S T] | [[S T] | [S T]]]; rewrite S, T in Ex, Ey;
    [ left | right; left | right; right ]; split; lia.
Qed.

(* Три вершины в треугольнике лежат. *)
Lemma unimodular_triangle_vertices_in : forall a b c d : Z,
  a*d - b*c = 1 ->
  in_tri a b c d 0 0 /\ in_tri a b c d a b /\ in_tri a b c d c d.
Proof.
  intros a b c d Hdet. unfold in_tri.
  assert (E1 : (c - a)*(0 - b) - (d - b)*(0 - a) = a*d - b*c) by ring.
  assert (E2 : (c - a)*(b - b) - (d - b)*(a - a) = 0) by ring.
  assert (E3 : (c - a)*(d - b) - (d - b)*(c - a) = 0) by ring.
  assert (E4 : a*b - b*a = 0) by ring.
  assert (E5 : c*d - d*c = 0) by ring.
  repeat split; lia.
Qed.

(* Внутренних узлов нет: I = 0. *)
Corollary unimodular_triangle_no_interior : forall a b c d x y : Z,
  a*d - b*c = 1 -> ~ in_tri_strict a b c d x y.
Proof.
  intros a b c d x y Hdet (H1 & H3 & H2).
  assert (Hin : in_tri a b c d x y) by (unfold in_tri; repeat split; lia).
  destruct (unimodular_triangle_only_vertices a b c d x y Hdet Hin)
    as [[-> ->] | [[-> ->] | [-> ->]]]; lia.
Qed.

(* ★ ФОРМУЛА ПИКА для унимодулярного треугольника в удвоенном виде
     2A = 2I + B − 2 при I = 0, B = 3: узлы треугольника — ровно три вершины,
     они попарно различны, внутренних узлов нет, удвоенная площадь по шнуровке
     равна 1. *)
Theorem pick_unimodular_triangle : forall a b c d : Z,
  a*d - b*c = 1 ->
  (forall x y : Z, in_tri a b c d x y <->
     ((x = 0 /\ y = 0) \/ (x = a /\ y = b) \/ (x = c /\ y = d)))
  /\ ((a, b) <> (0, 0) /\ (c, d) <> (0, 0) /\ (a, b) <> (c, d))
  /\ (forall x y : Z, ~ in_tri_strict a b c d x y)
  /\ PK.tarea 0 0 a b c d = 2 * 0 + 3 - 2.
Proof.
  intros a b c d Hdet.
  destruct (unimodular_triangle_vertices_in a b c d Hdet) as (V0 & V1 & V2).
  split; [ | split; [ | split ] ].
  - intros x y. split.
    + apply unimodular_triangle_only_vertices. exact Hdet.
    + intros [[-> ->] | [[-> ->] | [-> ->]]]; assumption.
  - repeat split; intro E; injection E as E1 E2; subst; lia.
  - intros x y. apply unimodular_triangle_no_interior. exact Hdet.
  - rewrite PK.tarea_det. lia.
Qed.

(* Единичный треугольник (0,0), (1,0), (0,1) — частный случай. *)
Corollary pick_formula_unit_triangle :
  (forall x y : Z, in_tri 1 0 0 1 x y <->
     ((x = 0 /\ y = 0) \/ (x = 1 /\ y = 0) \/ (x = 0 /\ y = 1)))
  /\ (forall x y : Z, ~ in_tri_strict 1 0 0 1 x y)
  /\ PK.tarea 0 0 1 0 0 1 = 2 * 0 + 3 - 2.
Proof.
  destruct (pick_unimodular_triangle 1 0 0 1 ltac:(lia)) as (A & _ & B & C).
  split; [ exact A | split; [ exact B | exact C ] ].
Qed.

End Triangle.

(* ===================================================================== *)
(*  2. Прямоугольник: узлы перечислены списком и сосчитаны                 *)
(* ===================================================================== *)

Section Rectangle.
Open Scope nat_scope.

(* Все узлы замкнутого прямоугольника [0,w] x [0,h]. *)
Definition rect_grid (w h : nat) : list (nat * nat) :=
  list_prod (seq 0 (S w)) (seq 0 (S h)).

(* Узел лежит в списке тогда и только тогда, когда он в прямоугольнике. *)
Lemma rect_grid_spec : forall w h x y : nat,
  In (x, y) (rect_grid w h) <-> x <= w /\ y <= h.
Proof.
  intros w h x y. unfold rect_grid. rewrite in_prod_iff, !in_seq. lia.
Qed.

(* Три вспомогательные леммы о списках без повторений. *)
Lemma nodup_app_disjoint : forall (A : Type) (l1 l2 : list A),
  NoDup l1 -> NoDup l2 -> (forall a, In a l1 -> ~ In a l2) -> NoDup (l1 ++ l2).
Proof.
  intros A l1 l2 H1 H2 Hd. induction H1 as [ | a l1 Ha H1 IH ]; cbn.
  - exact H2.
  - constructor.
    + intro Hin. apply in_app_or in Hin. destruct Hin as [Hin | Hin].
      * exact (Ha Hin).
      * exact (Hd a (or_introl eq_refl) Hin).
    + apply IH. intros b Hb. apply Hd. right. exact Hb.
Qed.

Lemma nodup_map_pair : forall (A B : Type) (a : A) (l : list B),
  NoDup l -> NoDup (map (fun y => (a, y)) l).
Proof.
  intros A B a l H. induction H as [ | b l Hb H IH ]; cbn.
  - constructor.
  - constructor; [ | exact IH ].
    intro Hin. apply in_map_iff in Hin. destruct Hin as (y & E & Hy).
    injection E as E. subst y. exact (Hb Hy).
Qed.

Lemma nodup_list_prod : forall (A B : Type) (l1 : list A) (l2 : list B),
  NoDup l1 -> NoDup l2 -> NoDup (list_prod l1 l2).
Proof.
  intros A B l1 l2 H1 H2. induction H1 as [ | a l1 Ha H1 IH ]; cbn.
  - constructor.
  - apply nodup_app_disjoint.
    + apply nodup_map_pair. exact H2.
    + exact IH.
    + intros p Hp Hq. apply in_map_iff in Hp. destruct Hp as (y & E & Hy). subst p.
      apply in_prod_iff in Hq. destruct Hq as [Hq _]. exact (Ha Hq).
Qed.

(* Список без повторений: каждый узел сосчитан один раз. *)
Lemma rect_grid_nodup : forall w h : nat, NoDup (rect_grid w h).
Proof.
  intros w h. unfold rect_grid. apply nodup_list_prod; apply seq_NoDup.
Qed.

(* Внутренний узел: 0 < x < w и 0 < y < h. *)
Definition is_interior (w h : nat) (p : nat * nat) : bool :=
  ((0 <? fst p) && (fst p <? w)) && ((0 <? snd p) && (snd p <? h)).

(* I — число внутренних узлов, B — число граничных (узлы прямоугольника, не
   являющиеся внутренними). *)
Definition I_rect (w h : nat) : nat := length (filter (is_interior w h) (rect_grid w h)).
Definition B_rect (w h : nat) : nat :=
  length (filter (fun p => negb (is_interior w h p)) (rect_grid w h)).

Lemma filter_all_true : forall (A : Type) (f : A -> bool) (l : list A),
  (forall x, In x l -> f x = true) -> filter f l = l.
Proof.
  intros A f l. induction l as [ | a l IH ]; intro H; cbn.
  - reflexivity.
  - rewrite (H a (or_introl eq_refl)). f_equal. apply IH.
    intros x Hx. apply H. right. exact Hx.
Qed.

Lemma filter_complement_length : forall (A : Type) (f : A -> bool) (l : list A),
  length (filter f l) + length (filter (fun x => negb (f x)) l) = length l.
Proof.
  intros A f l. induction l as [ | a l IH ]; cbn.
  - reflexivity.
  - destruct (f a); cbn; lia.
Qed.

(* Чисел x с 0 < x < S w среди 0..S w ровно w. *)
Lemma count_strict_between : forall w : nat,
  length (filter (fun x => (0 <? x) && (x <? S w)) (seq 0 (S (S w)))) = w.
Proof.
  intro w.
  change (seq 0 (S (S w))) with (0 :: seq 1 (S w)).
  rewrite seq_S. cbn [filter]. change (0 <? 0) with false. cbn [andb].
  rewrite filter_app, length_app.
  rewrite filter_all_true.
  - rewrite length_seq. cbn [filter].
    replace (1 + w <? S w) with false.
    + rewrite andb_false_r. cbn. lia.
    + symmetry. apply Nat.ltb_ge. lia.
  - intros x Hx. apply in_seq in Hx.
    apply andb_true_iff. split; apply Nat.ltb_lt; lia.
Qed.

Lemma prod_count_row : forall (f g : nat -> bool) (a : nat) (l2 : list nat),
  length (filter (fun p => f (fst p) && g (snd p)) (map (fun y => (a, y)) l2))
  = if f a then length (filter g l2) else 0.
Proof.
  intros f g a l2. induction l2 as [ | b l2 IH ]; cbn.
  - destruct (f a); reflexivity.
  - destruct (f a) eqn:Fa; cbn.
    + destruct (g b); cbn; rewrite IH; reflexivity.
    + rewrite IH. reflexivity.
Qed.

Lemma prod_count : forall (f g : nat -> bool) (l1 l2 : list nat),
  length (filter (fun p => f (fst p) && g (snd p)) (list_prod l1 l2))
  = length (filter f l1) * length (filter g l2).
Proof.
  intros f g l1 l2. induction l1 as [ | a l1 IH ]; cbn.
  - reflexivity.
  - rewrite filter_app, length_app, IH, prod_count_row.
    destruct (f a); cbn; lia.
Qed.

(* ★ СЧЁТ УЗЛОВ прямоугольника (w+1) x (h+1): внутренних w·h, граничных
     2(w + h + 2), и 2I + B = 2A + 2 при A = (w+1)(h+1). *)
Theorem pick_rectangle_counted : forall w h : nat,
  I_rect (S w) (S h) = w * h
  /\ B_rect (S w) (S h) = 2 * (S w + S h)
  /\ 2 * I_rect (S w) (S h) + B_rect (S w) (S h) = 2 * (S w * S h) + 2.
Proof.
  intros w h.
  assert (HI : I_rect (S w) (S h) = w * h).
  { unfold I_rect, rect_grid.
    pose proof (prod_count (fun x => (0 <? x) && (x <? S w))
                           (fun y => (0 <? y) && (y <? S h))
                           (seq 0 (S (S w))) (seq 0 (S (S h)))) as E.
    cbv beta in E. unfold is_interior. rewrite E.
    rewrite !count_strict_between. reflexivity. }
  assert (HB : I_rect (S w) (S h) + B_rect (S w) (S h) = S (S w) * S (S h)).
  { unfold I_rect, B_rect.
    rewrite filter_complement_length. unfold rect_grid.
    rewrite length_prod, !length_seq. reflexivity. }
  rewrite HI in *. repeat split; nia.
Qed.

End Rectangle.

(* ===================================================================== *)
(*  3. Формула Пика для прямоугольника: счёт узлов и площадь по шнуровке   *)
(* ===================================================================== *)

Section RectanglePick.
Open Scope Z_scope.

(* Удвоенная площадь прямоугольника [0,W] x [0,H] по шнуровке: он разрезан
   диагональю на два треугольника. *)
Lemma rectangle_shoelace : forall W H : Z,
  PK.tarea 0 0 W 0 W H + PK.tarea 0 0 W H 0 H = 2 * (W * H).
Proof. intros W H. rewrite !PK.tarea_det. ring. Qed.

(* ★ ФОРМУЛА ПИКА для прямоугольника (w+1) x (h+1) в удвоенном виде
     2A = 2I + B − 2: слева — площадь по шнуровке, справа — сосчитанные узлы. *)
Theorem pick_formula_rectangle : forall w h : nat,
  PK.tarea 0 0 (Z.of_nat (S w)) 0 (Z.of_nat (S w)) (Z.of_nat (S h))
  + PK.tarea 0 0 (Z.of_nat (S w)) (Z.of_nat (S h)) 0 (Z.of_nat (S h))
  = 2 * Z.of_nat (I_rect (S w) (S h)) + Z.of_nat (B_rect (S w) (S h)) - 2.
Proof.
  intros w h. rewrite rectangle_shoelace.
  destruct (pick_rectangle_counted w h) as (_ & _ & E).
  apply (f_equal Z.of_nat) in E. lia.
Qed.

End RectanglePick.
