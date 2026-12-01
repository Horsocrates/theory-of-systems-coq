(** * NormTowerUnits.v — The unit elements of the norm tower 1, 2, 4, 8 over Q:
      a two-element group, the matrix group SO(2,Q), the group of unit quaternions,
      the Moufang loop of unit octonions
      (Part XI, chapter 4: "symmetry groups over Q; norm forms")

    Elements: rational coordinates — one number, a pair, a quadruple, an octuple;
              2x2 matrices of four rational numbers; all finite data.
    Roles:    the norm (sum of squares) = role-measure; a unit element = an element
              of norm 1; the product of a floor = role-composition; conjugation =
              role-inverse on units; a 2x2 matrix with orthonormal columns and
              determinant 1 = role-rotation of the rational plane.
    Rules:    the norm is multiplicative on every floor (the identities of
              stdlib/HurwitzTower.v), hence units are closed; each doubling of the
              dimension loses one law: commutativity at 4, associativity at 8.

    ============ E/R/R разбор ============
      Rules (L5): мультипликативность нормы на каждом этаже (тождества одного,
                  двух, четырёх, восьми квадратов); поэтому единичные элементы
                  замкнуты умножением; сопряжение даёт обратный. Каждое удвоение
                  размерности снимает один закон: на этаже 4 — коммутативность,
                  на этаже 8 — ассоциативность (остаётся тождество Муфанг).
      Roles (L4): норма — роль-мера; единичный элемент — роль-симметрия;
                  матрица поворота — роль-симметрия рациональной плоскости;
                  собственное значение матрицы — роль, которая либо занята
                  рациональным числом (Элемент), либо нет («вентиль»).
      Elements  : рациональные координаты и матрицы 2×2 из рациональных чисел —
                  конечные данные (L1 + P4).
    ДИАГНОСТИКА P4: ни один этаж не взят как завершённая бесконечная группа:
    утверждения — законы о всяком единичном элементе с рациональными
    координатами; свидетели (3/5, 4/5), (1/2, 1/2, 1/2, 1/2), e2, e3, e5
    предъявлены. Иррациональное (золотая величина порядка 5) стоит как запрет:
    рационального кватерниона с поворотом порядка 5 нет.

    PROVED (all closed under the global context):
      - dimension 1: units are closed ([unit_one_closed]) and are exactly 1 and -1
        ([unit_one_is_pm1]);
      - dimension 2: SO(2,Q) as 2x2 matrices with orthonormal columns and
        determinant 1 ([SO2Q]); a matrix lies in SO(2,Q) iff it is the matrix of
        multiplication by a unit element of the floor ([SO2Q_iff_unit_of_rung2]);
        the product of the floor is the product of matrices ([rot_mul]); SO(2,Q)
        is a commutative group ([SO2Q_group]);
      - the gate: a number is an eigenvalue of a 2x2 matrix (there is a non-zero
        vector) iff it is a root of the characteristic polynomial
        ([eigenvalue_iff_charpoly_root]); the traceless symmetric matrix
        [[eps, del], [del, -eps]] has a rational eigenvalue iff the direction
        (eps, del) normalises to a rational point of the circle, i.e. to a matrix
        of SO(2,Q) ([gap_matrix_gate]); for integer eps, del this is decidable
        ([gap_matrix_eigenvalue_decidable_Z], via [gap_eig_iff_elementZ]);
      - dimension 4: unit quaternions form a group ([unit_quaternions_form_group]);
        conjugation by (1/2,1/2,1/2,1/2) permutes the coordinates cyclically and
        is a rotation of order exactly 3 ([qhalf_action_formula],
        [qhalf_rotation_has_order_3]); a rational quaternion whose fifth power is
        a scalar is itself a scalar: a rotation of order 5 would give a rational
        root of x^2 = x + 1 ([order5_quaternion_forces_golden],
        [no_rational_quaternion_of_order5], [rational_quaternion_pow5_one]);
      - dimension 8: the product of [eight_square] as a multiplication on octuples
        ([Omul]); two-sided unit, multiplicative norm, inverse by conjugation,
        alternativity, the Moufang identity, NON-associativity on unit elements
        ([unit_octonions_moufang_loop]);
      - the ladder: commutative at 2, non-commutative and associative at 4,
        non-associative and Moufang at 8 ([norm_tower_units_ladder]).

    NOT claimed: Hurwitz's theorem (that 1, 2, 4, 8 are the only dimensions with a
    multiplicative norm); that the multiplication [Omul] coincides with a
    particular standard octonion table (its properties are proved, not its
    identification); the list of all finite orders realised by rational
    quaternions; the reading of unit quaternions as the double cover of SO(3)
    beyond the conjugation action used here; real numbers.

    STATUS: 62 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Lia Lqa ZArith.
From ToS Require Import stdlib.HurwitzTower.
From ToS Require Import stdlib.RationalQuaternions.
From ToS Require Import geometry.QuaternionRotation.
From ToS Require Import stdlib.RationalRotationGroup.
From ToS Require Import foundation.H1ConstructivityDecidable.
From ToS Require Import foundation.DiscriminantCompleteEigenvalue.
From ToS Require Import foundation.GapPythagoreanBoundary.

Local Open Scope Q_scope.

(* явные расщепления: `repeat split` на больших равенствах Qeq пытается
   свести обе части и исчерпывает память *)
Local Ltac split3 := split; [ | split ].
Local Ltac split4 := split; [ | split; [ | split ] ].
Local Ltac split8 :=
  split; [ | split; [ | split; [ | split; [ | split; [ | split; [ | split ] ] ] ] ] ].

Lemma ntu_sq_nonneg : forall x : Q, 0 <= x * x.
Proof.
  intro x. destruct (Qlt_le_dec x 0) as [Hlt | Hge].
  - assert (Hr : x * x == (- x) * (- x)) by ring.
    rewrite Hr. apply Qmult_le_0_compat; lra.
  - apply Qmult_le_0_compat; lra.
Qed.

Lemma ntu_sq_pos : forall x : Q, ~ x == 0 -> 0 < x * x.
Proof.
  intros x Hx. destruct (Qlt_le_dec x 0) as [Hlt | Hge].
  - assert (Hr : x * x == (- x) * (- x)) by ring.
    rewrite Hr. apply Qmult_lt_0_compat; lra.
  - assert (Hp : 0 < x).
    { destruct (Qle_lt_or_eq _ _ Hge) as [L | E];
        [ exact L | exfalso; apply Hx; symmetry; exact E ]. }
    apply Qmult_lt_0_compat; assumption.
Qed.

(* ===================================================================== *)
(*  1. Размерность 1: единичные — это 1 и −1                              *)
(* ===================================================================== *)

Lemma unit_one_closed : forall a b : Q, a*a == 1 -> b*b == 1 -> (a*b)*(a*b) == 1.
Proof. intros a b Ha Hb. rewrite (one_square a b), Ha, Hb. ring. Qed.

Lemma unit_one_is_pm1 : forall a : Q, a*a == 1 <-> (a == 1 \/ a == - (1)).
Proof.
  intro a. split.
  - intro Ha.
    assert (E : (a - 1) * (a + 1) == 0).
    { apply Qeq_trans with (a*a - 1); [ ring | rewrite Ha; ring ]. }
    destruct (Qmult_integral _ _ E) as [Z | Z]; [ left | right ]; lra.
  - intros [E | E]; rewrite E; ring.
Qed.

(* ===================================================================== *)
(*  2. Размерность 2: SO(2,ℚ) как группа матриц                           *)
(* ===================================================================== *)

Record Mat2 : Set := mkMat2 { e11 : Q; e12 : Q; e21 : Q; e22 : Q }.

Definition Mat2_eq (A B : Mat2) : Prop :=
  e11 A == e11 B /\ e12 A == e12 B /\ e21 A == e21 B /\ e22 A == e22 B.

Definition Mat2_mul (A B : Mat2) : Mat2 :=
  mkMat2 (e11 A * e11 B + e12 A * e21 B) (e11 A * e12 B + e12 A * e22 B)
         (e21 A * e11 B + e22 A * e21 B) (e21 A * e12 B + e22 A * e22 B).

Definition Mat2_id : Mat2 := mkMat2 1 0 0 1.
Definition Mat2_transpose (A : Mat2) : Mat2 := mkMat2 (e11 A) (e21 A) (e12 A) (e22 A).
Definition Mat2_tr (A : Mat2) : Q := e11 A + e22 A.
Definition Mat2_det (A : Mat2) : Q := e11 A * e22 A - e12 A * e21 A.

(* SO(2,ℚ): ортогональная матрица (AᵀA = I) с определителем 1 *)
Definition SO2Q (A : Mat2) : Prop :=
  Mat2_eq (Mat2_mul (Mat2_transpose A) A) Mat2_id /\ Mat2_det A == 1.

(* матрица умножения на элемент (x, y) этажа 2 и единичность этого элемента *)
Definition rot (z : Q * Q) : Mat2 := mkMat2 (fst z) (- snd z) (snd z) (fst z).
Definition unit2 (z : Q * Q) : Prop := fst z * fst z + snd z * snd z == 1.

Lemma SO2Q_char : forall a b c d : Q,
  SO2Q (mkMat2 a b c d) <-> (a*a + c*c == 1 /\ d == a /\ b == - c).
Proof.
  intros a b c d.
  unfold SO2Q, Mat2_eq, Mat2_mul, Mat2_transpose, Mat2_id, Mat2_det; cbn [e11 e12 e21 e22].
  split.
  - intros [[H1 [H2 [H3 H4]]] H5].
    assert (Ed : a - d == d * ((a*a + c*c) - 1) - a * ((a*d - b*c) - 1) - c * (a*b + c*d))
      by ring.
    rewrite H1, H2, H5 in Ed.
    assert (Eb : b + c == a * (a*b + c*d) - c * ((a*d - b*c) - 1) - b * ((a*a + c*c) - 1))
      by ring.
    rewrite H1, H2, H5 in Eb.
    split; [ exact H1 | ]. split.
    + assert (Z1 : d * (1 - 1) - a * (1 - 1) - c * 0 == 0) by ring. lra.
    + assert (Z2 : a * 0 - c * (1 - 1) - b * (1 - 1) == 0) by ring. lra.
  - intros [H1 [Hd Hb]].
    split; [ split4 | ].
    + exact H1.
    + rewrite Hb, Hd. ring.
    + rewrite Hb, Hd. ring.
    + rewrite Hb, Hd. apply Qeq_trans with (a*a + c*c); [ ring | exact H1 ].
    + rewrite Hb, Hd. apply Qeq_trans with (a*a + c*c); [ ring | exact H1 ].
Qed.

(* ★ матрица лежит в SO(2,ℚ) тогда и только тогда, когда она есть матрица
     умножения на единичный элемент этажа 2 *)
Theorem SO2Q_iff_unit_of_rung2 : forall A : Mat2,
  SO2Q A <-> (unit2 (e11 A, e21 A) /\ Mat2_eq A (rot (e11 A, e21 A))).
Proof.
  intros [a b c d]. unfold unit2, Mat2_eq, rot; cbn [e11 e12 e21 e22 fst snd]. split.
  - intro HS. apply SO2Q_char in HS. destruct HS as [H1 [Hd Hb]].
    split; [ exact H1 | ].
    split4; [ reflexivity | exact Hb | reflexivity | exact Hd ].
  - intros [H1 [_ [Hb [_ Hd]]]]. apply SO2Q_char.
    split; [ exact H1 | split; assumption ].
Qed.

Lemma SO2Q_rot_iff : forall z : Q * Q, SO2Q (rot z) <-> unit2 z.
Proof.
  intros [x y]. unfold rot, unit2; cbn [fst snd]. split.
  - intro HS. apply SO2Q_char in HS. exact (proj1 HS).
  - intro Hu. apply SO2Q_char. split; [ exact Hu | split; reflexivity ].
Qed.

Corollary SO2Q_is_rot : forall A : Mat2,
  SO2Q A -> exists z : Q * Q, unit2 z /\ Mat2_eq A (rot z).
Proof.
  intros A HS. exists (e11 A, e21 A). apply SO2Q_iff_unit_of_rung2. exact HS.
Qed.

(* ★ произведение этажа 2 (rcompose) есть произведение матриц *)
Theorem rot_mul : forall z w : Q * Q,
  Mat2_eq (Mat2_mul (rot z) (rot w)) (rot (rcompose z w)).
Proof.
  intros [x1 y1] [x2 y2]. unfold Mat2_eq, Mat2_mul, rot, rcompose; cbn [e11 e12 e21 e22 fst snd].
  split4; ring.
Qed.

Lemma Mat2_mul_assoc : forall A B C : Mat2,
  Mat2_eq (Mat2_mul (Mat2_mul A B) C) (Mat2_mul A (Mat2_mul B C)).
Proof.
  intros [a b c d] [a' b' c' d'] [a'' b'' c'' d''].
  unfold Mat2_eq, Mat2_mul; cbn [e11 e12 e21 e22]. split4; ring.
Qed.

Lemma Mat2_mul_id_l : forall A : Mat2, Mat2_eq (Mat2_mul Mat2_id A) A.
Proof.
  intros [a b c d]. unfold Mat2_eq, Mat2_mul, Mat2_id; cbn [e11 e12 e21 e22]. split4; ring.
Qed.

Lemma Mat2_mul_id_r : forall A : Mat2, Mat2_eq (Mat2_mul A Mat2_id) A.
Proof.
  intros [a b c d]. unfold Mat2_eq, Mat2_mul, Mat2_id; cbn [e11 e12 e21 e22]. split4; ring.
Qed.

Theorem SO2Q_mul_closed : forall A B : Mat2, SO2Q A -> SO2Q B -> SO2Q (Mat2_mul A B).
Proof.
  intros [a b c d] [a' b' c' d'] HA HB.
  apply SO2Q_char in HA. apply SO2Q_char in HB.
  destruct HA as [H1 [Hd Hb]]. destruct HB as [H1' [Hd' Hb']].
  unfold Mat2_mul; cbn [e11 e12 e21 e22]. apply SO2Q_char.
  split3.
  - rewrite Hb, Hd.
    apply Qeq_trans with ((a*a + c*c) * (a'*a' + c'*c')); [ ring | rewrite H1, H1'; ring ].
  - rewrite Hb, Hd, Hb', Hd'. ring.
  - rewrite Hb, Hd, Hb', Hd'. ring.
Qed.

Lemma SO2Q_id : SO2Q Mat2_id.
Proof. unfold Mat2_id. apply SO2Q_char. split3; [ ring | reflexivity | ring ]. Qed.

Theorem SO2Q_transpose_inverse : forall A : Mat2, SO2Q A ->
  SO2Q (Mat2_transpose A)
  /\ Mat2_eq (Mat2_mul A (Mat2_transpose A)) Mat2_id
  /\ Mat2_eq (Mat2_mul (Mat2_transpose A) A) Mat2_id.
Proof.
  intros [a b c d] HA. pose proof HA as HS. apply SO2Q_char in HS.
  destruct HS as [H1 [Hd Hb]].
  split3.
  - unfold Mat2_transpose; cbn [e11 e12 e21 e22]. apply SO2Q_char.
    split3.
    + rewrite Hb. apply Qeq_trans with (a*a + c*c); [ ring | exact H1 ].
    + exact Hd.
    + rewrite Hb. ring.
  - unfold Mat2_eq, Mat2_mul, Mat2_transpose, Mat2_id; cbn [e11 e12 e21 e22].
    split4.
    + rewrite Hb. apply Qeq_trans with (a*a + c*c); [ ring | exact H1 ].
    + rewrite Hb, Hd. ring.
    + rewrite Hb, Hd. ring.
    + rewrite Hd. apply Qeq_trans with (a*a + c*c); [ ring | exact H1 ].
  - exact (proj1 HA).
Qed.

Theorem SO2Q_commutative : forall A B : Mat2,
  SO2Q A -> SO2Q B -> Mat2_eq (Mat2_mul A B) (Mat2_mul B A).
Proof.
  intros [a b c d] [a' b' c' d'] HA HB.
  apply SO2Q_char in HA. apply SO2Q_char in HB.
  destruct HA as [H1 [Hd Hb]]. destruct HB as [H1' [Hd' Hb']].
  unfold Mat2_eq, Mat2_mul; cbn [e11 e12 e21 e22].
  split4; rewrite ?Hb, ?Hd, ?Hb', ?Hd'; ring.
Qed.

(* ★ SO(2,ℚ) — коммутативная группа *)
Theorem SO2Q_group :
  (forall A B, SO2Q A -> SO2Q B -> SO2Q (Mat2_mul A B))
  /\ SO2Q Mat2_id
  /\ (forall A, Mat2_eq (Mat2_mul Mat2_id A) A)
  /\ (forall A, Mat2_eq (Mat2_mul A Mat2_id) A)
  /\ (forall A B C, Mat2_eq (Mat2_mul (Mat2_mul A B) C) (Mat2_mul A (Mat2_mul B C)))
  /\ (forall A, SO2Q A ->
        SO2Q (Mat2_transpose A)
        /\ Mat2_eq (Mat2_mul A (Mat2_transpose A)) Mat2_id
        /\ Mat2_eq (Mat2_mul (Mat2_transpose A) A) Mat2_id)
  /\ (forall A B, SO2Q A -> SO2Q B -> Mat2_eq (Mat2_mul A B) (Mat2_mul B A)).
Proof.
  split; [ exact SO2Q_mul_closed | ].
  split; [ exact SO2Q_id | ].
  split; [ exact Mat2_mul_id_l | ].
  split; [ exact Mat2_mul_id_r | ].
  split; [ exact Mat2_mul_assoc | ].
  split; [ exact SO2Q_transpose_inverse | exact SO2Q_commutative ].
Qed.

(* точка 3 : 4 : 5 как матрица поворота *)
Lemma rot_345_SO2Q : SO2Q (rot (3#5, 4#5)).
Proof. apply SO2Q_rot_iff. unfold unit2; cbn [fst snd]. vm_compute. reflexivity. Qed.

(* ===================================================================== *)
(*  2a. «Вентиль»: собственное значение матрицы и попадание на окружность  *)
(* ===================================================================== *)

(* lam — собственное значение матрицы A: есть ненулевой вектор (x, y) с A v = lam v *)
Definition Mat2_eigen (A : Mat2) (lam : Q) : Prop :=
  exists x y : Q, ~ (x == 0 /\ y == 0)
    /\ e11 A * x + e12 A * y == lam * x /\ e21 A * x + e22 A * y == lam * y.

Lemma eig_vec1 : forall a b c d lam : Q,
  lam * lam - (a + d) * lam + (a * d - b * c) == 0 ->
  a * b + b * (lam - a) == lam * b /\ c * b + d * (lam - a) == lam * (lam - a).
Proof.
  intros a b c d lam HP. split; [ ring | ].
  assert (E : c * b + d * (lam - a) - lam * (lam - a)
              == - (lam * lam - (a + d) * lam + (a * d - b * c))) by ring.
  rewrite HP in E. lra.
Qed.

Lemma eig_vec2 : forall a b c d lam : Q,
  b == 0 -> lam - a == 0 ->
  a * (lam - d) + b * c == lam * (lam - d) /\ c * (lam - d) + d * c == lam * c.
Proof.
  intros a b c d lam Hb Ha. split; [ | ring ].
  apply Qeq_trans with (lam * (lam - d) + (b * c - (lam - a) * (lam - d))); [ ring | ].
  rewrite Hb, Ha. ring.
Qed.

(* ★ собственное значение (ненулевой вектор) ⇔ корень характеристического
     многочлена x² − (tr A) x + det A *)
Theorem eigenvalue_iff_charpoly_root : forall (A : Mat2) (lam : Q),
  Mat2_eigen A lam <-> charval (Mat2_tr A) (Mat2_det A) lam == 0.
Proof.
  intros [a b c d] lam.
  unfold Mat2_eigen, charval, Mat2_tr, Mat2_det; cbn [e11 e12 e21 e22]. split.
  - intros [x [y [Hne [E1 E2]]]].
    pose (P := lam * lam - (a + d) * lam + (a * d - b * c)).
    change (P == 0).
    destruct (Qeq_dec P 0) as [HP | HP]; [ exact HP | exfalso ].
    apply Hne.
    assert (Hx : P * x == 0).
    { unfold P.
      apply Qeq_trans with
        ((d - lam) * ((a * x + b * y) - lam * x) - b * ((c * x + d * y) - lam * y)); [ ring | ].
      rewrite E1, E2. ring. }
    assert (Hy : P * y == 0).
    { unfold P.
      apply Qeq_trans with
        ((a - lam) * ((c * x + d * y) - lam * y) - c * ((a * x + b * y) - lam * x)); [ ring | ].
      rewrite E1, E2. ring. }
    split.
    + destruct (Qmult_integral _ _ Hx) as [Z | Z]; [ contradiction | exact Z ].
    + destruct (Qmult_integral _ _ Hy) as [Z | Z]; [ contradiction | exact Z ].
  - intro HP.
    destruct (Qeq_dec b 0) as [Hb | Hb].
    + destruct (Qeq_dec (lam - a) 0) as [Ha | Ha].
      * destruct (Qeq_dec c 0) as [Hc | Hc].
        -- destruct (Qeq_dec (lam - d) 0) as [Hd | Hd].
           ++ exists 1, 0. split.
              ** intros [E _]. exact (Q_apart_0_1 E).
              ** split.
                 --- apply Qeq_trans with (a + (lam - a)); [ rewrite Ha; ring | ring ].
                 --- rewrite Hc. ring.
           ++ exists (lam - d), c. split.
              ** intros [E _]. contradiction.
              ** exact (eig_vec2 a b c d lam Hb Ha).
        -- exists (lam - d), c. split.
           ++ intros [_ E]. contradiction.
           ++ exact (eig_vec2 a b c d lam Hb Ha).
      * exists b, (lam - a). split.
        -- intros [_ E]. contradiction.
        -- exact (eig_vec1 a b c d lam HP).
    + exists b, (lam - a). split.
      * intros [E _]. contradiction.
      * exact (eig_vec1 a b c d lam HP).
Qed.

(* бесследовая симметричная матрица [[eps, del], [del, −eps]] *)
Definition gap_matrix (eps del : Q) : Mat2 := mkMat2 eps del del (- eps).

Lemma gap_matrix_tr_det : forall eps del : Q,
  Mat2_tr (gap_matrix eps del) = gap_tr eps del
  /\ Mat2_det (gap_matrix eps del) = gap_det eps del.
Proof. intros eps del. split; reflexivity. Qed.

(* у матрицы есть рациональное собственное значение ⇔ has_rat_eig её следа и определителя *)
Theorem gap_matrix_eigenvalue_iff : forall eps del : Q,
  (exists lam : Q, Mat2_eigen (gap_matrix eps del) lam)
  <-> has_rat_eig (gap_tr eps del) (gap_det eps del).
Proof.
  intros eps del. unfold has_rat_eig. split.
  - intros [lam Hl]. exists lam.
    exact (proj1 (eigenvalue_iff_charpoly_root (gap_matrix eps del) lam) Hl).
  - intros [lam Hl]. exists lam.
    exact (proj2 (eigenvalue_iff_charpoly_root (gap_matrix eps del) lam) Hl).
Qed.

Lemma gap_disc_Z_bridge : forall eps del : Z,
  discQ (gap_tr (inject_Z eps) (inject_Z del)) (gap_det (inject_Z eps) (inject_Z del))
  == inject_Z (gap_disc_Z eps del).
Proof.
  intros eps del. rewrite gap_disc_value. unfold gap_normsq, gap_disc_Z.
  rewrite inject_Z_mult, inject_Z_plus, !inject_Z_mult. reflexivity.
Qed.

(* ★ для целых (eps, del): рациональное собственное значение есть
     ⇔ ElementZ (4(eps² + del²)) — связь, стоявшая в комментарии *)
Theorem gap_eig_iff_elementZ : forall eps del : Z,
  has_rat_eig (gap_tr (inject_Z eps) (inject_Z del)) (gap_det (inject_Z eps) (inject_Z del))
  <-> ElementZ (gap_disc_Z eps del).
Proof.
  intros eps del. rewrite rational_eigenvalue_iff_disc_square.
  unfold disc_is_square_Q, ElementZ. split.
  - intros [s Hs]. exists s. rewrite Hs. apply gap_disc_Z_bridge.
  - intros [r Hr]. exists r. rewrite Hr. symmetry. apply gap_disc_Z_bridge.
Qed.

(* ★ разрешимость самого вопроса о собственном значении *)
Corollary gap_eig_decidable_Z : forall eps del : Z,
  { has_rat_eig (gap_tr (inject_Z eps) (inject_Z del)) (gap_det (inject_Z eps) (inject_Z del)) }
  + { ~ has_rat_eig (gap_tr (inject_Z eps) (inject_Z del)) (gap_det (inject_Z eps) (inject_Z del)) }.
Proof.
  intros eps del. destruct (gap_element_decidable_Z eps del) as [HE | HN].
  - left. apply (proj2 (gap_eig_iff_elementZ eps del)). exact HE.
  - right. intro Heig. apply HN. apply (proj1 (gap_eig_iff_elementZ eps del)). exact Heig.
Qed.

(* то же о матрице *)
Corollary gap_matrix_eigenvalue_decidable_Z : forall eps del : Z,
  { exists lam : Q, Mat2_eigen (gap_matrix (inject_Z eps) (inject_Z del)) lam }
  + { ~ exists lam : Q, Mat2_eigen (gap_matrix (inject_Z eps) (inject_Z del)) lam }.
Proof.
  intros eps del. destruct (gap_eig_decidable_Z eps del) as [HE | HN].
  - left. apply (proj2 (gap_matrix_eigenvalue_iff (inject_Z eps) (inject_Z del))). exact HE.
  - right. intro Heig. apply HN.
    apply (proj1 (gap_matrix_eigenvalue_iff (inject_Z eps) (inject_Z del))). exact Heig.
Qed.

(* ★ «вентиль попадания на окружность»: при (eps, del) ≠ (0, 0) рациональное
     собственное значение есть ⇔ направление (eps, del) нормируется в
     рациональную точку окружности x² + y² = 1 *)
Theorem gap_eig_iff_rational_circle_point : forall eps del : Q,
  ~ (eps == 0 /\ del == 0) ->
  (has_rat_eig (gap_tr eps del) (gap_det eps del)
   <-> exists g : Q, ~ g == 0 /\ (eps / g) * (eps / g) + (del / g) * (del / g) == 1).
Proof.
  intros eps del Hne. rewrite gap_element_iff_pythagorean. unfold gap_normsq. split.
  - intros [g Hg]. exists g.
    assert (Hg0 : ~ g == 0).
    { intro E. assert (Z : eps*eps + del*del == 0) by (rewrite <- Hg, E; ring).
      pose proof (ntu_sq_nonneg eps) as Ne. pose proof (ntu_sq_nonneg del) as Nd.
      apply Hne. split.
      - destruct (Qeq_dec eps 0) as [E0 | E0]; [ exact E0 | ].
        pose proof (ntu_sq_pos eps E0). lra.
      - destruct (Qeq_dec del 0) as [E0 | E0]; [ exact E0 | ].
        pose proof (ntu_sq_pos del E0). lra. }
    split; [ exact Hg0 | ].
    assert (E : (eps / g) * (eps / g) + (del / g) * (del / g)
                == (eps*eps + del*del) / (g*g)) by (field; exact Hg0).
    rewrite E, <- Hg. field. exact Hg0.
  - intros [g [Hg0 Hg]]. exists g.
    assert (E : eps*eps + del*del
                == g*g * ((eps / g) * (eps / g) + (del / g) * (del / g))) by (field; exact Hg0).
    rewrite E, Hg. ring.
Qed.

(* ★ то же на языке матриц: у [[eps, del], [del, −eps]] есть рациональное
     собственное значение ⇔ направление нормируется в матрицу из SO(2,ℚ) *)
Theorem gap_matrix_gate : forall eps del : Q,
  ~ (eps == 0 /\ del == 0) ->
  ((exists lam : Q, Mat2_eigen (gap_matrix eps del) lam)
   <-> exists g : Q, ~ g == 0 /\ SO2Q (rot (eps / g, del / g))).
Proof.
  intros eps del Hne. rewrite gap_matrix_eigenvalue_iff.
  rewrite (gap_eig_iff_rational_circle_point eps del Hne). split.
  - intros [g [Hg0 Hg]]. exists g. split; [ exact Hg0 | ].
    apply SO2Q_rot_iff. exact Hg.
  - intros [g [Hg0 Hg]]. exists g. split; [ exact Hg0 | ].
    apply SO2Q_rot_iff in Hg. exact Hg.
Qed.

(* ===================================================================== *)
(*  3. Размерность 4: единичные кватернионы — группа; порядки 3 и 5        *)
(* ===================================================================== *)

(* норма страницы (qnorm4) и норма записи H — одно и то же число *)
Lemma qnorm4_is_Hnorm2 : forall a b c d : Q, qnorm4 a b c d == Hnorm2 (mkH a b c d).
Proof. intros. unfold qnorm4, Hnorm2; cbn [hw hx hy hz]. ring. Qed.

Definition Hunit (q : H) : Prop := Hnorm2 q == 1.

Lemma Hconj_mul_left : forall a : H, Heq (Hmul (Hconj a) a) (mkH (Hnorm2 a) 0 0 0).
Proof.
  intros [w x y z]. unfold Heq, Hmul, Hconj, Hnorm2; cbn [hw hx hy hz]. split4; ring.
Qed.

(* ★ единичные кватернионы образуют группу *)
Theorem unit_quaternions_form_group :
  (forall a b : H, Hunit a -> Hunit b -> Hunit (Hmul a b))
  /\ (forall a b c : H, Heq (Hmul (Hmul a b) c) (Hmul a (Hmul b c)))
  /\ Hunit Hone
  /\ (forall a : H, Heq (Hmul Hone a) a)
  /\ (forall a : H, Heq (Hmul a Hone) a)
  /\ (forall a : H, Hunit a ->
        Hunit (Hconj a) /\ Heq (Hmul a (Hconj a)) Hone /\ Heq (Hmul (Hconj a) a) Hone).
Proof.
  split.
  { intros a b Ha Hb. unfold Hunit in *. rewrite Hnorm2_mult, Ha, Hb. ring. }
  split; [ exact Hmul_assoc | ].
  split; [ unfold Hunit; vm_compute; reflexivity | ].
  split; [ exact Hmul_one_l | ].
  split; [ exact Hmul_one_r | ].
  intros a Ha. unfold Hunit in *. split.
  - rewrite Hnorm2_conj. exact Ha.
  - split.
    + apply (Heq_trans _ (mkH (Hnorm2 a) 0 0 0)); [ apply Hmul_conj_eq_norm | ].
      unfold Heq, Hone; cbn [hw hx hy hz]. split4; [ exact Ha | reflexivity .. ].
    + apply (Heq_trans _ (mkH (Hnorm2 a) 0 0 0)); [ apply Hconj_mul_left | ].
      unfold Heq, Hone; cbn [hw hx hy hz]. split4; [ exact Ha | reflexivity .. ].
Qed.

(* --- порядок 3: кватернион (1/2, 1/2, 1/2, 1/2) --- *)

Lemma qhalf_sq : Heq (Hmul qhalf qhalf) (mkH (-(1#2)) (1#2) (1#2) (1#2)).
Proof. unfold Heq. split4; vm_compute; reflexivity. Qed.

Lemma qhalf_pow6 :
  Heq (Hmul (Hmul (Hmul qhalf qhalf) qhalf) (Hmul (Hmul qhalf qhalf) qhalf)) Hone.
Proof. unfold Heq. split4; vm_compute; reflexivity. Qed.

(* сам кватернион не есть элемент порядка 3: q³ = −1, а не 1 *)
Lemma qhalf_cube_not_one : ~ Heq (Hmul (Hmul qhalf qhalf) qhalf) Hone.
Proof. unfold Heq. intros [E _]. vm_compute in E. discriminate E. Qed.

(* ★ действие сопряжением: (w, x, y, z) ↦ (w, z, x, y) — циклическая
     перестановка координат *)
Theorem qhalf_action_formula : forall w x y z : Q,
  Heq (conjugate_action qhalf (mkH w x y z)) (mkH w z x y).
Proof.
  intros w x y z. unfold Heq, conjugate_action, Hmul, Hconj, qhalf; cbn [hw hx hy hz].
  split4; ring.
Qed.

Lemma conjugate_action_Heq : forall q v v' : H,
  Heq v v' -> Heq (conjugate_action q v) (conjugate_action q v').
Proof.
  intros [a b c d] [w x y z] [w' x' y' z'] [E1 [E2 [E3 E4]]].
  cbn [hw hx hy hz] in E1, E2, E3, E4.
  unfold Heq, conjugate_action, Hmul, Hconj; cbn [hw hx hy hz].
  split4; rewrite E1, E2, E3, E4; reflexivity.
Qed.

Lemma qhalf_action_not_id : ~ Heq (conjugate_action qhalf qi) qi.
Proof. unfold Heq. intros [_ [E _]]. vm_compute in E. discriminate E. Qed.

(* три поворота подряд возвращают ВСЯКИЙ кватернион *)
Theorem qhalf_action_order3_all : forall v : H,
  Heq (conjugate_action qhalf (conjugate_action qhalf (conjugate_action qhalf v))) v.
Proof.
  intros [w x y z].
  apply (Heq_trans _ (conjugate_action qhalf (conjugate_action qhalf (mkH w z x y)))).
  { apply conjugate_action_Heq. apply conjugate_action_Heq. apply qhalf_action_formula. }
  apply (Heq_trans _ (conjugate_action qhalf (mkH w y z x))).
  { apply conjugate_action_Heq. apply qhalf_action_formula. }
  apply qhalf_action_formula.
Qed.

(* ★ единичный рациональный кватернион, поворот которого имеет порядок ровно 3 *)
Theorem qhalf_rotation_has_order_3 :
  Hunit qhalf
  /\ (forall v : H,
        Heq (conjugate_action qhalf (conjugate_action qhalf (conjugate_action qhalf v))) v)
  /\ ~ Heq (conjugate_action qhalf qi) qi.
Proof.
  split; [ exact qhalf_unit | ].
  split; [ exact qhalf_action_order3_all | exact qhalf_action_not_id ].
Qed.

(* --- порядок 5: вынуждает золотую величину --- *)

Definition Hpow5 (q : H) : H := Hmul (Hmul (Hmul (Hmul q q) q) q) q.

Definition P5 (a n : Q) : Q := 5*(a*a)*(a*a) - 10*(a*a)*n + n*n.

(* векторная часть q⁵ есть P5(a, |v|²) · v *)
Lemma pow5_vector_part : forall a b c d : Q,
  hx (Hpow5 (mkH a b c d)) == P5 a (b*b + c*c + d*d) * b /\
  hy (Hpow5 (mkH a b c d)) == P5 a (b*b + c*c + d*d) * c /\
  hz (Hpow5 (mkH a b c d)) == P5 a (b*b + c*c + d*d) * d.
Proof.
  intros a b c d. unfold Hpow5, Hmul, P5; cbn [hw hx hy hz]. split3; ring.
Qed.

(* P5(a, n) = 0 при n > 0 даёт рациональный корень x² = x + 1 *)
Lemma P5_zero_gives_golden : forall a n : Q,
  0 < n -> P5 a n == 0 -> exists g : Q, g * g == g + 1.
Proof.
  intros a n Hn HP. unfold P5 in HP.
  destruct (Qeq_dec a 0) as [Ha | Ha].
  - exfalso.
    assert (Hnn : n * n == 0).
    { assert (E : 5*(a*a)*(a*a) - 10*(a*a)*n + n*n == n*n) by (rewrite Ha; ring).
      rewrite E in HP. exact HP. }
    apply Qmult_integral in Hnn. destruct Hnn; lra.
  - set (t := 2 * (a * a)).
    set (s := n - 5 * (a * a)).
    assert (Ht : ~ t == 0).
    { unfold t. intro E. pose proof (ntu_sq_pos a Ha) as Hp. lra. }
    assert (Hs : s * s - 5 * (t * t) == 0).
    { unfold s, t.
      assert (E : (n - 5*(a*a)) * (n - 5*(a*a)) - 5 * (2*(a*a) * (2*(a*a)))
                  == 5*(a*a)*(a*a) - 10*(a*a)*n + n*n) by ring.
      rewrite E. exact HP. }
    exists ((1 + s / t) / 2).
    assert (E : (1 + s / t) / 2 * ((1 + s / t) / 2) - ((1 + s / t) / 2 + 1)
                == (s * s - 5 * (t * t)) / (4 * (t * t))) by (field; exact Ht).
    rewrite Hs in E.
    assert (Z0 : 0 / (4 * (t * t)) == 0) by (unfold Qdiv; ring).
    rewrite Z0 in E. lra.
Qed.

(* ★ рациональный кватернион, пятая степень которого — скаляр (поворот порядка,
     делящего 5), но который сам не скаляр (поворот нетождествен), даёт
     рациональный корень x² = x + 1 *)
Theorem order5_quaternion_forces_golden : forall q : H,
  hx (Hpow5 q) == 0 -> hy (Hpow5 q) == 0 -> hz (Hpow5 q) == 0 ->
  ~ (hx q == 0 /\ hy q == 0 /\ hz q == 0) ->
  exists g : Q, g * g == g + 1.
Proof.
  intros [a b c d] Hx Hy Hz Hne. cbn [hx hy hz] in Hne.
  destruct (pow5_vector_part a b c d) as [Ex [Ey Ez]].
  rewrite Ex in Hx. rewrite Ey in Hy. rewrite Ez in Hz.
  destruct (Qeq_dec (P5 a (b*b + c*c + d*d)) 0) as [HP | HP].
  - apply (P5_zero_gives_golden a (b*b + c*c + d*d)); [ | exact HP ].
    pose proof (ntu_sq_nonneg b) as Nb. pose proof (ntu_sq_nonneg c) as Nc.
    pose proof (ntu_sq_nonneg d) as Nd.
    destruct (Qeq_dec b 0) as [Hb | Hb].
    + destruct (Qeq_dec c 0) as [Hc | Hc].
      * destruct (Qeq_dec d 0) as [Hd | Hd].
        -- exfalso. apply Hne. split3; assumption.
        -- pose proof (ntu_sq_pos d Hd). lra.
      * pose proof (ntu_sq_pos c Hc). lra.
    + pose proof (ntu_sq_pos b Hb). lra.
  - exfalso. apply Hne.
    apply Qmult_integral in Hx. apply Qmult_integral in Hy. apply Qmult_integral in Hz.
    destruct Hx as [Hx | Hx]; [ contradiction | ].
    destruct Hy as [Hy | Hy]; [ contradiction | ].
    destruct Hz as [Hz | Hz]; [ contradiction | ].
    split3; assumption.
Qed.

(* ★ рационального кватерниона, дающего поворот порядка 5, нет: если q⁵ —
     скаляр, то и q — скаляр (его поворот тождествен) *)
Theorem no_rational_quaternion_of_order5 : forall q : H,
  hx (Hpow5 q) == 0 -> hy (Hpow5 q) == 0 -> hz (Hpow5 q) == 0 ->
  hx q == 0 /\ hy q == 0 /\ hz q == 0.
Proof.
  intros q Hx Hy Hz.
  destruct (Qeq_dec (hx q) 0) as [Ex | Ex];
  destruct (Qeq_dec (hy q) 0) as [Ey | Ey];
  destruct (Qeq_dec (hz q) 0) as [Ez | Ez];
  try (split3; assumption);
  exfalso; apply order5_rotation_role_limit;
  apply (order5_quaternion_forces_golden q Hx Hy Hz);
  intros [A [B C]]; contradiction.
Qed.

(* скалярная часть q⁵ *)
Lemma pow5_scalar_part : forall a b c d : Q,
  hw (Hpow5 (mkH a b c d))
  == a*(a*a)*(a*a) - 10*(a*(a*a))*(b*b + c*c + d*d)
     + 5*a*((b*b + c*c + d*d)*(b*b + c*c + d*d)).
Proof.
  intros a b c d. unfold Hpow5, Hmul; cbn [hw hx hy hz]. ring.
Qed.

Lemma q_pow5_one : forall a : Q, a*(a*a)*(a*a) == 1 -> a == 1.
Proof.
  intros a Ha.
  set (u := a*a + a*(1#2)). set (v := a + (2#3)).
  assert (Hf : (a*a)*(a*a) + a*(a*a) + a*a + a + 1 == u*u + (3#4)*(v*v) + (2#3))
    by (unfold u, v; ring).
  assert (Hpos : 0 < (a*a)*(a*a) + a*(a*a) + a*a + a + 1).
  { rewrite Hf. pose proof (ntu_sq_nonneg u). pose proof (ntu_sq_nonneg v). lra. }
  assert (Hprod : (a - 1) * ((a*a)*(a*a) + a*(a*a) + a*a + a + 1) == 0).
  { assert (E : (a - 1) * ((a*a)*(a*a) + a*(a*a) + a*a + a + 1) == a*(a*a)*(a*a) - 1) by ring.
    rewrite E, Ha. ring. }
  apply Qmult_integral in Hprod. destruct Hprod as [E | E]; lra.
Qed.

(* ★ элемента порядка 5 среди рациональных кватернионов нет: q⁵ = 1 ⇒ q = 1 *)
Theorem rational_quaternion_pow5_one : forall q : H, Heq (Hpow5 q) Hone -> Heq q Hone.
Proof.
  intros q [Ew [Ex [Ey Ez]]]. unfold Hone in Ew, Ex, Ey, Ez. cbn [hw hx hy hz] in Ew, Ex, Ey, Ez.
  destruct (no_rational_quaternion_of_order5 q Ex Ey Ez) as [B [C D]].
  destruct q as [a b c d]. cbn [hw hx hy hz] in B, C, D.
  rewrite pow5_scalar_part in Ew. rewrite B, C, D in Ew.
  assert (Ha : a*(a*a)*(a*a) == 1).
  { assert (E : a*(a*a)*(a*a) - 10*(a*(a*a))*(0*0 + 0*0 + 0*0)
                + 5*a*((0*0 + 0*0 + 0*0)*(0*0 + 0*0 + 0*0)) == a*(a*a)*(a*a)) by ring.
    rewrite E in Ew. exact Ew. }
  unfold Heq, Hone; cbn [hw hx hy hz]. split4; [ apply q_pow5_one; exact Ha | assumption .. ].
Qed.

(* ===================================================================== *)
(*  4. Размерность 8: произведение из eight_square как умножение;          *)
(*     единичные элементы — петля Муфанг, не группа                        *)
(* ===================================================================== *)

Record O8 : Set := mkO { o1 : Q; o2 : Q; o3 : Q; o4 : Q; o5 : Q; o6 : Q; o7 : Q; o8 : Q }.

Definition Oeq (a b : O8) : Prop :=
  o1 a == o1 b /\ o2 a == o2 b /\ o3 a == o3 b /\ o4 a == o4 b /\
  o5 a == o5 b /\ o6 a == o6 b /\ o7 a == o7 b /\ o8 a == o8 b.

(* умножение — дословно восемь билинейных форм c1..c8 теоремы eight_square *)
Definition Omul (a b : O8) : O8 :=
  let '(mkO a1 a2 a3 a4 a5 a6 a7 a8) := a in
  let '(mkO b1 b2 b3 b4 b5 b6 b7 b8) := b in
  mkO (a1*b1 - a2*b2 - a3*b3 - a4*b4 - a5*b5 - a6*b6 - a7*b7 - a8*b8)
      (a1*b2 + a2*b1 + a3*b4 - a4*b3 + a5*b6 - a6*b5 - a7*b8 + a8*b7)
      (a1*b3 - a2*b4 + a3*b1 + a4*b2 + a5*b7 + a6*b8 - a7*b5 - a8*b6)
      (a1*b4 + a2*b3 - a3*b2 + a4*b1 + a5*b8 - a6*b7 + a7*b6 - a8*b5)
      (a1*b5 - a2*b6 - a3*b7 - a4*b8 + a5*b1 + a6*b2 + a7*b3 + a8*b4)
      (a1*b6 + a2*b5 - a3*b8 + a4*b7 - a5*b2 + a6*b1 - a7*b4 + a8*b3)
      (a1*b7 + a2*b8 + a3*b5 - a4*b6 - a5*b3 + a6*b4 + a7*b1 - a8*b2)
      (a1*b8 - a2*b7 + a3*b6 + a4*b5 - a5*b4 - a6*b3 + a7*b2 + a8*b1).

Definition Onorm (a : O8) : Q :=
  o1 a*o1 a + o2 a*o2 a + o3 a*o3 a + o4 a*o4 a + o5 a*o5 a + o6 a*o6 a + o7 a*o7 a + o8 a*o8 a.

Definition Oconj (a : O8) : O8 :=
  mkO (o1 a) (- o2 a) (- o3 a) (- o4 a) (- o5 a) (- o6 a) (- o7 a) (- o8 a).

Definition Oscale (t : Q) (a : O8) : O8 :=
  mkO (t*o1 a) (t*o2 a) (t*o3 a) (t*o4 a) (t*o5 a) (t*o6 a) (t*o7 a) (t*o8 a).

Definition Oone : O8 := mkO 1 0 0 0 0 0 0 0.
Definition oe2 : O8 := mkO 0 1 0 0 0 0 0 0.
Definition oe3 : O8 := mkO 0 0 1 0 0 0 0 0.
Definition oe5 : O8 := mkO 0 0 0 0 1 0 0 0.

Definition Ounit (a : O8) : Prop := Onorm a == 1.

(* норма мультипликативна — это и есть eight_square *)
Theorem Onorm_mult : forall a b : O8, Onorm (Omul a b) == Onorm a * Onorm b.
Proof.
  intros [a1 a2 a3 a4 a5 a6 a7 a8] [b1 b2 b3 b4 b5 b6 b7 b8].
  unfold Onorm, Omul; cbn [o1 o2 o3 o4 o5 o6 o7 o8].
  exact (eight_square a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8).
Qed.

Lemma Omul_one_l : forall a : O8, Oeq (Omul Oone a) a.
Proof.
  intros [a1 a2 a3 a4 a5 a6 a7 a8]. unfold Oeq, Omul, Oone; cbn [o1 o2 o3 o4 o5 o6 o7 o8].
  split8; ring.
Qed.

Lemma Omul_one_r : forall a : O8, Oeq (Omul a Oone) a.
Proof.
  intros [a1 a2 a3 a4 a5 a6 a7 a8]. unfold Oeq, Omul, Oone; cbn [o1 o2 o3 o4 o5 o6 o7 o8].
  split8; ring.
Qed.

Lemma oe_units : Ounit oe2 /\ Ounit oe3 /\ Ounit oe5.
Proof. unfold Ounit. split3; vm_compute; reflexivity. Qed.

(* ★ неассоциативность на единичных элементах: (e2 e3) e5 = e8, e2 (e3 e5) = −e8 *)
Theorem octonion_not_associative :
  ~ Oeq (Omul (Omul oe2 oe3) oe5) (Omul oe2 (Omul oe3 oe5)).
Proof.
  unfold Oeq. intros [_ [_ [_ [_ [_ [_ [_ E]]]]]]]. vm_compute in E. discriminate E.
Qed.

(* обратный через сопряжение: conj(a) (a b) = N(a) b и (b a) conj(a) = N(a) b *)
Theorem Oconj_cancel_l : forall a b : O8, Oeq (Omul (Oconj a) (Omul a b)) (Oscale (Onorm a) b).
Proof.
  intros [a1 a2 a3 a4 a5 a6 a7 a8] [b1 b2 b3 b4 b5 b6 b7 b8].
  unfold Oeq, Omul, Oconj, Oscale, Onorm; cbn [o1 o2 o3 o4 o5 o6 o7 o8].
  split8; ring.
Qed.

Theorem Oconj_cancel_r : forall a b : O8, Oeq (Omul (Omul b a) (Oconj a)) (Oscale (Onorm a) b).
Proof.
  intros [a1 a2 a3 a4 a5 a6 a7 a8] [b1 b2 b3 b4 b5 b6 b7 b8].
  unfold Oeq, Omul, Oconj, Oscale, Onorm; cbn [o1 o2 o3 o4 o5 o6 o7 o8].
  split8; ring.
Qed.

(* альтернативность *)
Theorem O_alt_l : forall a b : O8, Oeq (Omul (Omul a a) b) (Omul a (Omul a b)).
Proof.
  intros [a1 a2 a3 a4 a5 a6 a7 a8] [b1 b2 b3 b4 b5 b6 b7 b8].
  unfold Oeq, Omul; cbn [o1 o2 o3 o4 o5 o6 o7 o8].
  split8; ring.
Qed.

Theorem O_alt_r : forall a b : O8, Oeq (Omul (Omul b a) a) (Omul b (Omul a a)).
Proof.
  intros [a1 a2 a3 a4 a5 a6 a7 a8] [b1 b2 b3 b4 b5 b6 b7 b8].
  unfold Oeq, Omul; cbn [o1 o2 o3 o4 o5 o6 o7 o8].
  split8; ring.
Qed.

(* ★ тождество Муфанг: z (x (z y)) = ((z x) z) y *)
Theorem O_moufang : forall x y z : O8,
  Oeq (Omul z (Omul x (Omul z y))) (Omul (Omul (Omul z x) z) y).
Proof.
  intros [x1 x2 x3 x4 x5 x6 x7 x8] [y1 y2 y3 y4 y5 y6 y7 y8] [z1 z2 z3 z4 z5 z6 z7 z8].
  unfold Oeq, Omul; cbn [o1 o2 o3 o4 o5 o6 o7 o8].
  split8; ring.
Qed.

Lemma Onorm_conj : forall a : O8, Onorm (Oconj a) == Onorm a.
Proof.
  intros [a1 a2 a3 a4 a5 a6 a7 a8]. unfold Onorm, Oconj; cbn [o1 o2 o3 o4 o5 o6 o7 o8]. ring.
Qed.

Lemma Oscale_unit : forall a b c : O8,
  Oeq c (Oscale (Onorm a) b) -> Onorm a == 1 -> Oeq c b.
Proof.
  intros a b c [E1 [E2 [E3 [E4 [E5 [E6 [E7 E8]]]]]]] Ha.
  unfold Oscale in *; cbn [o1 o2 o3 o4 o5 o6 o7 o8] in *.
  rewrite Ha in E1, E2, E3, E4, E5, E6, E7, E8.
  unfold Oeq. split8.
  - rewrite E1; ring.
  - rewrite E2; ring.
  - rewrite E3; ring.
  - rewrite E4; ring.
  - rewrite E5; ring.
  - rewrite E6; ring.
  - rewrite E7; ring.
  - rewrite E8; ring.
Qed.

(* ★ единичные элементы восьмимерной нормы — петля Муфанг, не группа *)
Theorem unit_octonions_moufang_loop :
  (forall a b : O8, Ounit a -> Ounit b -> Ounit (Omul a b))
  /\ Ounit Oone
  /\ (forall a : O8, Oeq (Omul Oone a) a)
  /\ (forall a : O8, Oeq (Omul a Oone) a)
  /\ (forall a : O8, Ounit a -> Ounit (Oconj a))
  /\ (forall a b : O8, Ounit a ->
        Oeq (Omul (Oconj a) (Omul a b)) b /\ Oeq (Omul (Omul b a) (Oconj a)) b)
  /\ (forall x y z : O8, Oeq (Omul z (Omul x (Omul z y))) (Omul (Omul (Omul z x) z) y))
  /\ ~ (forall a b c : O8, Ounit a -> Ounit b -> Ounit c ->
          Oeq (Omul (Omul a b) c) (Omul a (Omul b c))).
Proof.
  split.
  { intros a b Ha Hb. unfold Ounit in *. rewrite Onorm_mult, Ha, Hb. ring. }
  split; [ unfold Ounit; vm_compute; reflexivity | ].
  split; [ exact Omul_one_l | ].
  split; [ exact Omul_one_r | ].
  split.
  { intros a Ha. unfold Ounit in *. rewrite Onorm_conj. exact Ha. }
  split.
  { intros a b Ha. split.
    - apply (Oscale_unit a b _ (Oconj_cancel_l a b) Ha).
    - apply (Oscale_unit a b _ (Oconj_cancel_r a b) Ha). }
  split; [ exact O_moufang | ].
  intro Hassoc. apply octonion_not_associative.
  destruct oe_units as [U2 [U3 U5]]. apply Hassoc; assumption.
Qed.

(* ===================================================================== *)
(*  5. Лестница: каждое удвоение размерности снимает один закон            *)
(* ===================================================================== *)

Lemma qi_qj_units : Hunit qi /\ Hunit qj.
Proof. unfold Hunit. split; vm_compute; reflexivity. Qed.

Theorem norm_tower_units_ladder :
  (* размерность 1: единичные — 1 и −1 *)
  (forall a : Q, a*a == 1 <-> (a == 1 \/ a == - (1)))
  (* размерность 2: коммутативная группа SO(2,ℚ) *)
  /\ (forall A B : Mat2, SO2Q A -> SO2Q B ->
        SO2Q (Mat2_mul A B) /\ Mat2_eq (Mat2_mul A B) (Mat2_mul B A))
  (* размерность 4: группа, уже не коммутативная *)
  /\ (forall a b : H, Hunit a -> Hunit b -> Hunit (Hmul a b))
  /\ (forall a b c : H, Heq (Hmul (Hmul a b) c) (Hmul a (Hmul b c)))
  /\ ~ (forall a b : H, Hunit a -> Hunit b -> Heq (Hmul a b) (Hmul b a))
  (* размерность 8: замкнуто, тождество Муфанг, ассоциативности нет *)
  /\ (forall a b : O8, Ounit a -> Ounit b -> Ounit (Omul a b))
  /\ (forall x y z : O8, Oeq (Omul z (Omul x (Omul z y))) (Omul (Omul (Omul z x) z) y))
  /\ ~ (forall a b c : O8, Ounit a -> Ounit b -> Ounit c ->
          Oeq (Omul (Omul a b) c) (Omul a (Omul b c))).
Proof.
  split; [ exact unit_one_is_pm1 | ].
  split.
  { intros A B HA HB. split; [ apply SO2Q_mul_closed | apply SO2Q_commutative ]; assumption. }
  destruct unit_quaternions_form_group as [Hcl [Has _]].
  split; [ exact Hcl | ].
  split; [ exact Has | ].
  split.
  { intro Hcomm. apply quaternion_not_commutative.
    destruct qi_qj_units as [Ui Uj]. apply Hcomm; assumption. }
  destruct unit_octonions_moufang_loop as [Ocl [_ [_ [_ [_ [_ [Omf Onas]]]]]]].
  split; [ exact Ocl | ].
  split; [ exact Omf | exact Onas ].
Qed.
