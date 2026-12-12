(** * LatticeRegularPolygons.v — Regular polygons on the square lattice as SETS
      OF POINTS: no equilateral triangle, no regular pentagon, no regular
      hexagon; the equilateral triangle lives on the Eisenstein lattice
      (Part XII, chapter 1: "Where the rational stops: the square-root obstructions")

    Elements: lattice points (x, y) of Z^2; polygons as tuples of their
              vertices; integer squared distances.
    Roles:    S = role-squared side; D = role-squared diagonal; a polygon is
              regular when all sides share one S and all (shortest) diagonals
              share one D.
    Rules:    the Gram determinant of three vectors of the plane vanishes;
              for the pentagon it forces (D + S)(D^2 - 3 D S + S^2) = 0, and
              D^2 - 3 D S + S^2 = 0 has no integer solution with S <> 0
              (irrationality of sqrt 5); the Lagrange identity forces 3 to be
              a rational square for the equilateral triangle
              (irrationality of sqrt 3).

    ============ E/R/R разбор ============
      Rules (L5): три вектора плоскости линейно зависимы (определитель Грама
                  равен нулю); равенства квадратов расстояний, задающие
                  правильную фигуру.
      Roles (L4): S — роль-квадрат стороны, D — роль-квадрат диагонали;
                  вершины через одну — роль-вписанный треугольник
                  шестиугольника.
      Elements  : узлы решётки — пары целых чисел; фигура — конечный набор
                  своих вершин.
    ДИАГНОСТИКА P4: край рациональной геометрии выражен теоремой о самих
    фигурах — конечных наборах узлов, — а не о двух числах. В прежнем файле
    `LatticePolygons.v` запрет пятиугольника был утверждением об уравнении
    D² − 3DS + S² = 0; связь уравнения с пятью точками стояла в комментарии.
    Здесь уравнение ВЫВЕДЕНО из расстояний между четырьмя последовательными
    вершинами, и запрет сформулирован для пяти узлов.

    PROVED (all closed under the global context):
      - no equilateral triangle with three lattice vertices
        ([no_lattice_equilateral_vertices]; the vertex form of
        [LatticeEquilateral.no_lattice_equilateral]);
      - the Gram determinant of three plane vectors is zero ([gram3_planar]);
        four consecutive vertices of a regular pentagon force
        (D + S)(D^2 - 3 D S + S^2) = 0 ([pentagon_relation]); no such four
        lattice points exist ([no_lattice_pentagon_points]);
      - ★ no regular pentagon with five lattice vertices
        ([no_regular_lattice_pentagon]); the statement covers the star
        pentagon as well (its sides are the diagonals of the convex one);
      - ★ no regular hexagon with six lattice vertices
        ([no_regular_lattice_hexagon]): the alternate vertices would form an
        equilateral lattice triangle;
      - the square is realized ([unit_square_is_square]);
      - on the Eisenstein lattice the equilateral triangle exists with every
        lattice vector as a side ([eisenstein_lattice_equilateral]).

    NOT claimed: that the square is the ONLY regular lattice polygon (regular
    n-gons for n = 7 and all n >= 8 are not treated; the classical proof uses
    the crystallographic restriction); polygons with rational, non-integer
    vertices (they reduce to integer ones by scaling, which is not written
    here); the converse for the Eisenstein lattice (no square on it).

    STATUS: 8 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import ZArith Lia.
From ToS Require stdlib.LatticeEquilateral stdlib.LatticePolygons stdlib.EisensteinTriples.

Module LE := LatticeEquilateral.
Module LP := LatticePolygons.
Module ET := EisensteinTriples.

Open Scope Z_scope.

(* ===================================================================== *)
(*  1. Равносторонний треугольник в вершинах                               *)
(* ===================================================================== *)

(* Трёх узлов решётки с попарно равными ненулевыми расстояниями нет. *)
Theorem no_lattice_equilateral_vertices : forall x1 y1 x2 y2 x3 y3 : Z,
  LP.sqdist x1 y1 x2 y2 = LP.sqdist x1 y1 x3 y3 ->
  LP.sqdist x1 y1 x2 y2 = LP.sqdist x2 y2 x3 y3 ->
  0 < LP.sqdist x1 y1 x2 y2 -> False.
Proof.
  intros x1 y1 x2 y2 x3 y3 H1 H2 H3. unfold LP.sqdist in *.
  apply (LE.no_lattice_equilateral (x2 - x1) (y2 - y1) (x3 - x1) (y3 - y1)); lia.
Qed.

(* ===================================================================== *)
(*  2. Правильный пятиугольник как пять узлов                              *)
(* ===================================================================== *)

(* Три вектора плоскости линейно зависимы: определитель Грама равен нулю. *)
Lemma gram3_planar : forall a b c d e f : Z,
  (a*a + b*b) * ((c*c + d*d)*(e*e + f*f) - (c*e + d*f)*(c*e + d*f))
  - (a*c + b*d) * ((a*c + b*d)*(e*e + f*f) - (c*e + d*f)*(a*e + b*f))
  + (a*e + b*f) * ((a*c + b*d)*(c*e + d*f) - (c*c + d*d)*(a*e + b*f)) = 0.
Proof. intros. ring. Qed.

(* Четыре точки P0 = (0,0), P1 = (a,b), P2 = (c,d), P3 = (e,f) с
   |P0P1|² = |P1P2|² = |P2P3|² = S и |P0P2|² = |P1P3|² = |P0P3|² = D:
   соотношение (D + S)(D² − 3DS + S²) = 0 ВЫВОДИТСЯ из расстояний. *)
Lemma pentagon_relation : forall a b c d e f S D : Z,
  a*a + b*b = S ->
  (c - a)*(c - a) + (d - b)*(d - b) = S ->
  (e - c)*(e - c) + (f - d)*(f - d) = S ->
  c*c + d*d = D ->
  (e - a)*(e - a) + (f - b)*(f - b) = D ->
  e*e + f*f = D ->
  (D + S) * (D*D - 3*D*S + S*S) = 0.
Proof.
  intros a b c d e f S D H1 H2 H3 H4 H5 H6.
  assert (Huv : 2*(a*c + b*d) = D) by lia.
  assert (Hvw : 2*(c*e + d*f) = 2*D - S) by lia.
  assert (Huw : 2*(a*e + b*f) = S) by lia.
  pose proof (gram3_planar a b c d e f) as G.
  rewrite H1, H4, H6 in G. clear H1 H2 H3 H4 H5 H6.
  remember (a*c + b*d) as U eqn:EU. remember (c*e + d*f) as V eqn:EV.
  remember (a*e + b*f) as W eqn:EW. clear EU EV EW.
  subst D. subst S. assert (HV : V = 2*U - W) by lia. subst V.
  assert (E : (2*U + 2*W) * (2*U*(2*U) - 3*(2*U)*(2*W) + 2*W*(2*W))
              = -4 * (2*W * (2*U*(2*U) - (2*U - W)*(2*U - W))
                      - U * (U*(2*U) - (2*U - W)*W)
                      + W * (U*(2*U - W) - 2*U*W))) by ring.
  rewrite E, G. reflexivity.
Qed.

(* На решётке таких четырёх точек нет (S > 0). *)
Theorem no_lattice_pentagon_points : forall a b c d e f S D : Z,
  0 < S ->
  a*a + b*b = S ->
  (c - a)*(c - a) + (d - b)*(d - b) = S ->
  (e - c)*(e - c) + (f - d)*(f - d) = S ->
  c*c + d*d = D ->
  (e - a)*(e - a) + (f - b)*(f - b) = D ->
  e*e + f*f = D ->
  False.
Proof.
  intros a b c d e f S D HS H1 H2 H3 H4 H5 H6.
  pose proof (pentagon_relation a b c d e f S D H1 H2 H3 H4 H5 H6) as R.
  apply Z.mul_eq_0 in R. destruct R as [R | R].
  - assert (0 <= D) by nia. lia.
  - exact (LP.no_lattice_pentagon D S ltac:(lia) R).
Qed.

(* ПРАВИЛЬНЫЙ ПЯТИУГОЛЬНИК как пять точек: пять равных сторон (квадрат длины
   S > 0) и пять равных диагоналей (квадрат длины D). *)
Definition regular_pentagon (x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 : Z) : Prop :=
  exists S D : Z, 0 < S
  /\ LP.sqdist x0 y0 x1 y1 = S /\ LP.sqdist x1 y1 x2 y2 = S
  /\ LP.sqdist x2 y2 x3 y3 = S /\ LP.sqdist x3 y3 x4 y4 = S
  /\ LP.sqdist x4 y4 x0 y0 = S
  /\ LP.sqdist x0 y0 x2 y2 = D /\ LP.sqdist x1 y1 x3 y3 = D
  /\ LP.sqdist x2 y2 x4 y4 = D /\ LP.sqdist x3 y3 x0 y0 = D
  /\ LP.sqdist x4 y4 x1 y1 = D.

(* ★ Пяти узлов решётки, образующих правильный пятиугольник, нет. *)
Theorem no_regular_lattice_pentagon : forall x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 : Z,
  ~ regular_pentagon x0 y0 x1 y1 x2 y2 x3 y3 x4 y4.
Proof.
  intros x0 y0 x1 y1 x2 y2 x3 y3 x4 y4
    (S & D & HS & A1 & A2 & A3 & A4 & A5 & D1 & D2 & D3 & D4 & D5).
  unfold LP.sqdist in *.
  apply (no_lattice_pentagon_points
           (x1 - x0) (y1 - y0) (x2 - x0) (y2 - y0) (x3 - x0) (y3 - y0) S D HS); lia.
Qed.

(* ===================================================================== *)
(*  3. Правильный шестиугольник как шесть узлов                            *)
(* ===================================================================== *)

(* ПРАВИЛЬНЫЙ ШЕСТИУГОЛЬНИК как шесть точек: равные стороны и равные короткие
   диагонали (квадрат длины D > 0). Вершины через одну дают равносторонний
   треугольник. *)
Definition regular_hexagon (x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 : Z) : Prop :=
  exists S D : Z, 0 < S /\ 0 < D
  /\ LP.sqdist x0 y0 x1 y1 = S /\ LP.sqdist x1 y1 x2 y2 = S
  /\ LP.sqdist x2 y2 x3 y3 = S /\ LP.sqdist x3 y3 x4 y4 = S
  /\ LP.sqdist x4 y4 x5 y5 = S /\ LP.sqdist x5 y5 x0 y0 = S
  /\ LP.sqdist x0 y0 x2 y2 = D /\ LP.sqdist x2 y2 x4 y4 = D
  /\ LP.sqdist x4 y4 x0 y0 = D
  /\ LP.sqdist x1 y1 x3 y3 = D /\ LP.sqdist x3 y3 x5 y5 = D
  /\ LP.sqdist x5 y5 x1 y1 = D.

(* ★ Шести узлов решётки, образующих правильный шестиугольник, нет. *)
Theorem no_regular_lattice_hexagon :
  forall x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 : Z,
  ~ regular_hexagon x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5.
Proof.
  intros x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5
    (S & D & HS & HD & _ & _ & _ & _ & _ & _ & E1 & E2 & E3 & _).
  apply (no_lattice_equilateral_vertices x0 y0 x2 y2 x4 y4).
  - unfold LP.sqdist in *. lia.
  - lia.
  - lia.
Qed.

(* ===================================================================== *)
(*  4. Что на решётках есть: квадрат и треугольник Эйзенштейна             *)
(* ===================================================================== *)

(* Квадрат как четыре точки: стороны и диагонали единичного квадрата. *)
Lemma unit_square_is_square :
  LP.sqdist 0 0 1 0 = 1 /\ LP.sqdist 1 0 1 1 = 1 /\ LP.sqdist 1 1 0 1 = 1
  /\ LP.sqdist 0 1 0 0 = 1 /\ LP.sqdist 0 0 1 1 = 2 /\ LP.sqdist 1 0 0 1 = 2.
Proof. exact LP.square_on_lattice. Qed.

(* На решётке Эйзенштейна точки 0, (a,b) и (a−b, a) [= (a + bω)(1 + ω)]
   попарно на одном расстоянии: квадрат расстояния в координатах Эйзенштейна
   есть enorm разности. Всякий вектор решётки — сторона равностороннего
   треугольника. *)
Theorem eisenstein_lattice_equilateral : forall a b : Z,
  ET.enorm (a - b) a = ET.enorm a b
  /\ ET.enorm (a - (a - b)) (b - a) = ET.enorm a b.
Proof. intros a b. unfold ET.enorm. split; ring. Qed.
