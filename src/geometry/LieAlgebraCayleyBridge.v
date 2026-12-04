(** * LieAlgebraCayleyBridge.v — The Lie algebra so(3) over Q tied to the groups of
      chapter 12.3: so(3) as skew matrices with the commutator, the isomorphism
      so(3) = su(2), and the Cayley map as a rational bridge algebra -> group
      with its composition law, its image and its sign
      (Part XII, chapters 4 and 6: "Lie algebra and infinitesimal structure")

    Elements: a vector of Q^3; a skew 3 x 3 matrix hat v; a pure quaternion;
              the Cayley matrix cay v = cay_num v / (1 + |v|^2).
    Roles:    the bracket (the cross product) = role-infinitesimal composition;
              hat v = role-generator of a rotation about the axis v; the map
              v -> cay v = role-passage from the algebra to the group; the
              vector (a + b + [a, b]) / (1 - a.b) = role-coordinate of a
              product of two rotations.
    Rules:    the bracket is bilinear, antisymmetric and satisfies Jacobi;
              cay v = (I + K)(I - K)^-1 with K = hat v; the product of two
              Cayley matrices is computed by a rational formula in which the
              bracket enters.

    ============ E/R/R разбор ============
      Rules (L5): скобка билинейна, антисимметрична, удовлетворяет тождеству
                  Якоби; cay v = (I + K)(I − K)⁻¹ при K = hat v; произведение
                  двух матриц Кэли вычисляется рациональной формулой, в которую
                  входит скобка.
      Roles (L4): скобка — роль-инфинитезимальная композиция; hat v —
                  роль-образующая поворота вокруг оси v; отображение v ↦ cay v
                  — роль-переход от алгебры к группе; вектор
                  (a + b + [a, b]) / (1 − a·b) — роль-координата произведения
                  двух поворотов.
      Elements  : конечные рациональные данные (L1 + P4): тройки, четвёрки и
                  девятки рациональных чисел.
    ДИАГНОСТИКА P4: в прежних файлах алгебра (ℚ³ со скобкой), кватернионы и
    таблица Кэли стояли порознь: о таблице были доказаны два тождества, скобка
    в них не участвовала, а «so(3) ≅ su(2)» было чтением. Здесь мост предъявлен
    теоремами: таблица есть числитель (I + K)(I − K)⁻¹; нормированная матрица
    лежит в SO(3,ℚ); закон композиции в координатах Кэли содержит скобку —
    группа действительно читается из алгебры, рационально и без экспоненты.
    Видна и граница: образ Кэли — в точности повороты со следом, отличным
    от −1; поворотов на пол-оборота в нём нет, и он не замкнут относительно
    умножения, — но всякий рациональный поворот есть произведение двух
    матриц Кэли.

    PROVED (all closed under the global context):
      - the operations of Q^3 respect the equality, Q^3 is a vector space
        ([bracket_compat], [V3_vector_space]); the full table of structure
        constants with the Levi-Civita symbol ([structure_constants_full]);
      - so(3) as skew matrices: every skew matrix is hat v, hat is linear and
        injective, and ★ hat [a, b] = hat a hat b - hat b hat a
        ([skew_is_hat], [hat_inj], [hat_bracket]);
      - ★ so(3) = su(2): the commutator of quaternions is a Lie bracket
        ([Hcomm_lie]); T v = v / 2 is a linear bijection of Q^3 onto the pure
        quaternions that carries the cross product to the commutator
        ([so3_iso_su2]);
      - the covering at first order: conjugation by 1 + t T(v) is
        w + t [v, w] + t^2 (...) — an exact identity ([cover_first_order]);
      - the two-dimensional chart for every rational t ([cayley2_in_SO2Q]);
      - ★ the sign: the table cay_num is the numerator of (I + K)(I - K)^-1
        ([cay_num_is_numerator], [cay_is_cayley_transform]); the formula
        (I - K)(I + K)^-1 gives the transposed matrix
        ([cayley_minus_plus_is_transpose]);
      - ★ cay v lies in SO(3,Q) for every v ([cay_in_SO3]); at first order it
        is the bracket ([cay_first_order_is_bracket]); the numerator is the
        conjugation by the quaternion (1, v) ([cay_num_is_quaternion_action]);
      - ★ the composition law: cay a cay b = cay ((a + b + [a, b]) / (1 - a.b))
        when a.b <> 1 ([cayley_composition_law]);
      - ★ the image: cay is a bijection of Q^3 onto the rotations with trace
        different from -1 ([cayley_bijection_onto_SO3_without_half_turns]);
        the image is not closed under the product ([cayley_image_not_closed]);
        every element of SO(3,Q) is a product of two Cayley matrices
        ([SO3Q_generated_by_cayley]).

    NOT claimed: the analytic exponential and the logarithm; the
    Baker–Campbell–Hausdorff series; Lie algebras over R and smooth groups;
    the Pauli matrices over C (su(2) stands here as the pure quaternions with
    the commutator).

    STATUS: 93 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Lqa Lia ZArith.
From Stdlib Require Import NsatzTactic.   (* nsatz over Q; the library Reals is not loaded *)
From ToS Require Import geometry.LieAlgebraSO3 geometry.CayleySO3 geometry.QuaternionRotation.
From ToS Require stdlib.PythagoreanTriples stdlib.RationalRotationGroup algebra.NormTowerUnits.
From ToS Require geometry.RationalSO3.
Open Scope Q_scope.

Module PT := ToS.stdlib.PythagoreanTriples.
Module NTU := ToS.algebra.NormTowerUnits.
Module RS3 := ToS.geometry.RationalSO3.

Local Ltac split3 := split; [ | split ].
Local Ltac split4 := split; [ | split; [ | split ] ].
Local Ltac split9 :=
  split; [ | split; [ | split; [ | split; [ | split; [ | split; [ | split; [ | split ] ] ] ] ] ] ].

(* ===================================================================== *)
(*  0. Определения и вспомогательное                                      *)
(* ===================================================================== *)

Definition vdot (a b : V3) : Q := vx a * vx b + vy a * vy b + vz a * vz b.

(* знаменатель Кэли 1 + |v|^2 *)
Definition den (v : V3) : Q := 1 + (vx v * vx v + vy v * vy v + vz v * vz v).

(* матричные операции, которых нет в CayleySO3.v *)
Definition Madd (A B : M3) : M3 :=
  mkM3 (a11 A + a11 B) (a12 A + a12 B) (a13 A + a13 B)
       (a21 A + a21 B) (a22 A + a22 B) (a23 A + a23 B)
       (a31 A + a31 B) (a32 A + a32 B) (a33 A + a33 B).
Definition Msub (A B : M3) : M3 :=
  mkM3 (a11 A - a11 B) (a12 A - a12 B) (a13 A - a13 B)
       (a21 A - a21 B) (a22 A - a22 B) (a23 A - a23 B)
       (a31 A - a31 B) (a32 A - a32 B) (a33 A - a33 B).
Definition Mcomm (A B : M3) : M3 := Msub (Mmul A B) (Mmul B A).
Definition CMtr (A : M3) : Q := a11 A + a22 A + a33 A.
Definition Mapply (A : M3) (v : V3) : V3 :=
  mkV3 (a11 A * vx v + a12 A * vy v + a13 A * vz v)
       (a21 A * vx v + a22 A * vy v + a23 A * vz v)
       (a31 A * vx v + a32 A * vy v + a33 A * vz v).

(* «крышка»: вектор -> кососимметрическая матрица, (hat a) b = a x b *)
Definition hat (v : V3) : M3 :=
  mkM3 0 (- vz v) (vy v)
       (vz v) 0 (- vx v)
       (- vy v) (vx v) 0.
Definition skew (A : M3) : Prop := Meq (Mtrans A) (Mscale (-(1)) A).
Definition outer (v : V3) : M3 :=
  mkM3 (vx v * vx v) (vx v * vy v) (vx v * vz v)
       (vy v * vx v) (vy v * vy v) (vy v * vz v)
       (vz v * vx v) (vz v * vy v) (vz v * vz v).
Definition IpK (v : V3) : M3 := Madd Mid (hat v).      (* I + K *)
Definition ImK (v : V3) : M3 := Msub Mid (hat v).      (* I - K *)
Definition ImK_inv (v : V3) : M3 := Mscale (/ den v) (Madd (IpK v) (outer v)).
Definition cayN (v : V3) : M3 := cay_num (vx v) (vy v) (vz v).
Definition cay (v : V3) : M3 := Mscale (/ den v) (cayN v).     (* нормированная матрица *)
(* однородный числитель: матрица сопряжения кватернионом (w, v) *)
Definition Nh (w : Q) (v : V3) : M3 :=
  Madd (Mscale (w * w - vdot v v) Mid) (Madd (Mscale 2 (outer v)) (Mscale (2 * w) (hat v))).
Definition half_turn_x : M3 := mkM3 1 0 0  0 (-(1)) 0  0 0 (-(1)).
Definition toRS3 (A : M3) : RS3.M3 :=
  RS3.mkM3 (a11 A) (a12 A) (a13 A) (a21 A) (a22 A) (a23 A) (a31 A) (a32 A) (a33 A).

(* кватернионы *)
Definition Hsub (a b : H) : H := Hadd a (Hneg b).
Definition Hscale (k : Q) (a : H) : H := mkH (k * hw a) (k * hx a) (k * hy a) (k * hz a).
Definition Hcomm (p q : H) : H := Hsub (Hmul p q) (Hmul q p).
Definition pure (p : H) : Prop := hw p == 0.
Definition pv (v : V3) : H := mkH 0 (vx v) (vy v) (vz v).
(* образующие su(2): T v = v/2 как чистый кватернион; T e_k = (1/2) i, j, k *)
Definition T (v : V3) : H := mkH 0 ((1#2) * vx v) ((1#2) * vy v) ((1#2) * vz v).

(* таблица структурных констант *)
Definition basis (i : nat) : V3 :=
  match i with O => e1 | S O => e2 | _ => e3 end.
Definition eps (i j k : nat) : Q :=
  match i, j, k with
  | O, S O, S (S O) => 1
  | S O, S (S O), O => 1
  | S (S O), O, S O => 1
  | O, S (S O), S O => -(1)
  | S (S O), S O, O => -(1)
  | S O, O, S (S O) => -(1)
  | _, _, _ => 0
  end.

(* полное раскрытие: применять после разбора всех переменных-записей на координаты.
   cbv, а не cbn: cbn на вложенных произведениях кватернионов не завершается *)
Ltac allred :=
  cbv [ Veq Vadd Vscale Vneg Vzero bracket e1 e2 e3 vx vy vz
        Meq Mtrans Mmul Mscale Mid Mdet orthogonal cay_num rot90x
        a11 a12 a13 a21 a22 a23 a31 a32 a33
        Heq Hadd Hneg Hzero Hone Hmul Hconj Hnorm2 pureH qi qj qk conjugate_action
        hw hx hy hz
        vdot den Madd Msub Mcomm CMtr Mapply hat skew outer IpK ImK ImK_inv cayN cay Nh
        half_turn_x Hsub Hscale Hcomm pure pv T basis eps ].

Lemma lcb_sq_nonneg : forall t : Q, 0 <= t * t.
Proof.
  intro t. destruct (Qlt_le_dec t 0) as [Hlt | Hge].
  - assert (Hnn : 0 <= (-t) * (-t)) by (apply Qmult_le_0_compat; lra).
    assert (E : (-t) * (-t) == t * t) by ring. rewrite E in Hnn. exact Hnn.
  - apply Qmult_le_0_compat; lra.
Qed.

Lemma lcb_sq_zero : forall t : Q, t * t == 0 -> t == 0.
Proof. intros t H. destruct (Qmult_integral _ _ H); assumption. Qed.

Lemma sum_sq_zero : forall a b : Q, a * a + b * b == 0 -> a == 0 /\ b == 0.
Proof.
  intros a b H. pose proof (lcb_sq_nonneg a). pose proof (lcb_sq_nonneg b).
  split; apply lcb_sq_zero; lra.
Qed.

Lemma den_pos : forall v, 0 < den v.
Proof.
  intros [x y z]. unfold den; cbn [vx vy vz].
  pose proof (lcb_sq_nonneg x). pose proof (lcb_sq_nonneg y). pose proof (lcb_sq_nonneg z). lra.
Qed.

Lemma den_nz : forall v, ~ den v == 0.
Proof. intros v H. pose proof (den_pos v). lra. Qed.

Lemma den_inv : forall v, / den v * den v == 1.
Proof. intro v. rewrite Qmult_comm. apply Qmult_inv_r. apply den_nz. Qed.

Lemma cancel_inv : forall i d a b : Q, i * d == 1 -> i * a == i * b -> a == b.
Proof.
  intros i d a b Hid Hab.
  assert (Ea : a == d * (i * a)) by (transitivity ((i * d) * a); [ rewrite Hid; ring | ring ]).
  assert (Eb : b == d * (i * b)) by (transitivity ((i * d) * b); [ rewrite Hid; ring | ring ]).
  rewrite Ea, Eb, Hab. reflexivity.
Qed.

Lemma CMeq_refl : forall A, Meq A A.
Proof. intro A. unfold Meq. split9; reflexivity. Qed.

Lemma CMeq_sym : forall A B, Meq A B -> Meq B A.
Proof.
  intros A B [H1 [H2 [H3 [H4 [H5 [H6 [H7 [H8 H9]]]]]]]]. unfold Meq.
  split9; symmetry; assumption.
Qed.

Lemma CMeq_trans : forall A B C, Meq A B -> Meq B C -> Meq A C.
Proof.
  intros A B C [H1 [H2 [H3 [H4 [H5 [H6 [H7 [H8 H9]]]]]]]]
               [G1 [G2 [G3 [G4 [G5 [G6 [G7 [G8 G9]]]]]]]]. unfold Meq.
  split9; eapply Qeq_trans; eassumption.
Qed.

Lemma Mscale_compat : forall c c' A A', c == c' -> Meq A A' -> Meq (Mscale c A) (Mscale c' A').
Proof.
  intros c c' A A' Hc [H1 [H2 [H3 [H4 [H5 [H6 [H7 [H8 H9]]]]]]]].
  unfold Meq, Mscale; cbn [a11 a12 a13 a21 a22 a23 a31 a32 a33].
  split9; [ rewrite Hc, H1 | rewrite Hc, H2 | rewrite Hc, H3 | rewrite Hc, H4 | rewrite Hc, H5
          | rewrite Hc, H6 | rewrite Hc, H7 | rewrite Hc, H8 | rewrite Hc, H9 ]; reflexivity.
Qed.

Lemma CMtr_compat : forall A B, Meq A B -> CMtr A == CMtr B.
Proof.
  intros A B [H1 [_ [_ [_ [H5 [_ [_ [_ H9]]]]]]]]. unfold CMtr. rewrite H1, H5, H9. reflexivity.
Qed.

Lemma Mscale_scale : forall c d A, Meq (Mscale c (Mscale d A)) (Mscale (c * d) A).
Proof. intros c d [m1 m2 m3 m4 m5 m6 m7 m8 m9]. allred. split9; ring. Qed.

Lemma Mmul_scale : forall c d A B,
  Meq (Mmul (Mscale c A) (Mscale d B)) (Mscale (c * d) (Mmul A B)).
Proof.
  intros c d [m1 m2 m3 m4 m5 m6 m7 m8 m9] [n1 n2 n3 n4 n5 n6 n7 n8 n9]. allred. split9; ring.
Qed.

(* ===================================================================== *)
(*  1. § 12.4.2 — алгебра Ли (Q^3, x)                                     *)
(* ===================================================================== *)

Ltac vunfold :=
  unfold Veq, Vadd, Vscale, Vneg, Vzero, bracket; cbn [vx vy vz].

(* 1.1. Операции согласованы с равенством Veq: в LieAlgebraSO3.v этого нет *)
Lemma Vadd_compat : forall a a' b b', Veq a a' -> Veq b b' -> Veq (Vadd a b) (Vadd a' b').
Proof.
  intros a a' b b' [H1 [H2 H3]] [G1 [G2 G3]]. vunfold.
  split3; [ rewrite H1, G1 | rewrite H2, G2 | rewrite H3, G3 ]; reflexivity.
Qed.

Lemma Vscale_compat : forall k k' a a', k == k' -> Veq a a' -> Veq (Vscale k a) (Vscale k' a').
Proof.
  intros k k' a a' Hk [H1 [H2 H3]]. vunfold.
  split3; [ rewrite Hk, H1 | rewrite Hk, H2 | rewrite Hk, H3 ]; reflexivity.
Qed.

Lemma Vneg_compat : forall a a', Veq a a' -> Veq (Vneg a) (Vneg a').
Proof.
  intros a a' [H1 [H2 H3]]. vunfold.
  split3; [ rewrite H1 | rewrite H2 | rewrite H3 ]; reflexivity.
Qed.

Theorem bracket_compat : forall a a' b b',
  Veq a a' -> Veq b b' -> Veq (bracket a b) (bracket a' b').
Proof.
  intros a a' b b' [H1 [H2 H3]] [G1 [G2 G3]]. vunfold.
  split3; [ rewrite H2, H3, G2, G3 | rewrite H1, H3, G1, G3 | rewrite H1, H2, G1, G2 ];
    reflexivity.
Qed.

(* 1.2. Q^3 — векторное пространство над Q: в LieAlgebraSO3.v этих законов нет *)
Theorem V3_vector_space :
  (forall a b, Veq (Vadd a b) (Vadd b a)) /\
  (forall a b c, Veq (Vadd (Vadd a b) c) (Vadd a (Vadd b c))) /\
  (forall a, Veq (Vadd Vzero a) a) /\
  (forall a, Veq (Vadd a (Vneg a)) Vzero) /\
  (forall a, Veq (Vscale 1 a) a) /\
  (forall k l a, Veq (Vscale k (Vscale l a)) (Vscale (k * l) a)) /\
  (forall k a b, Veq (Vscale k (Vadd a b)) (Vadd (Vscale k a) (Vscale k b))) /\
  (forall k l a, Veq (Vscale (k + l) a) (Vadd (Vscale k a) (Vscale l a))).
Proof.
  split; [ | split; [ | split; [ | split; [ | split; [ | split; [ | split ] ] ] ] ] ];
    intros; vunfold; split3; ring.
Qed.

(* 1.3. Полная таблица структурных констант: все девять скобок базиса
        через символ Леви-Чивиты (в файле доказаны три циклические) *)
Theorem structure_constants_full : forall i j : nat, (i < 3)%nat -> (j < 3)%nat ->
  Veq (bracket (basis i) (basis j))
      (Vadd (Vscale (eps i j 0%nat) e1)
            (Vadd (Vscale (eps i j 1%nat) e2) (Vscale (eps i j 2%nat) e3))).
Proof.
  intros i j Hi Hj.
  destruct i as [ | [ | [ | i ] ] ]; [ | | | exfalso; lia ];
  (destruct j as [ | [ | [ | j ] ] ]; [ | | | exfalso; lia ]);
  allred; split3; ring.
Qed.

(* скобка восстанавливается из таблицы на базисе по билинейности *)
Theorem bracket_from_structure_constants : forall a b,
  Veq (bracket a b)
      (Vadd (Vscale (vx a * vy b - vy a * vx b) (bracket e1 e2))
            (Vadd (Vscale (vy a * vz b - vz a * vy b) (bracket e2 e3))
                  (Vscale (vz a * vx b - vx a * vz b) (bracket e3 e1)))).
Proof. intros [x y z] [x' y' z']. allred. split3; ring. Qed.

(* 1.4. so(3) как кососимметрические матрицы с коммутатором:
        «крышка» v |-> hat v переводит скобку в коммутатор *)
Lemma hat_skew : forall v, skew (hat v).
Proof. intros [x y z]. allred. split9; ring. Qed.

Lemma skew_is_hat : forall A, skew A -> Meq A (hat (mkV3 (a32 A) (a13 A) (a21 A))).
Proof.
  intros [m1 m2 m3 m4 m5 m6 m7 m8 m9]. allred.
  intros [H1 [H2 [H3 [H4 [H5 [H6 [H7 [H8 H9]]]]]]]].
  split9; lra.
Qed.

Lemma hat_inj : forall a b, Meq (hat a) (hat b) -> Veq a b.
Proof.
  intros [x y z] [x' y' z']. allred.
  intros [H1 [H2 [H3 [H4 [H5 [H6 [H7 [H8 H9]]]]]]]].
  split3; assumption.
Qed.

Lemma hat_linear :
  (forall a b, Meq (hat (Vadd a b)) (Madd (hat a) (hat b))) /\
  (forall k a, Meq (hat (Vscale k a)) (Mscale k (hat a))).
Proof.
  split.
  - intros [x y z] [x' y' z']. allred. split9; ring.
  - intros k [x y z]. allred. split9; ring.
Qed.

(* действие hat a на вектор есть скобка *)
Lemma hat_apply : forall a b, Veq (Mapply (hat a) b) (bracket a b).
Proof. intros [x y z] [x' y' z']. allred. split3; ring. Qed.

(* ★ hat [a,b] = hat a * hat b - hat b * hat a *)
Theorem hat_bracket : forall a b, Meq (hat (bracket a b)) (Mcomm (hat a) (hat b)).
Proof. intros [x y z] [x' y' z']. allred. split9; ring. Qed.

(* кососимметричность есть условие ортогональности в первом порядке:
   (I + tK)^T (I + tK) = I + t (K^T + K) + t^2 K^T K — точное тождество, без предела *)
Lemma first_order_orthogonal : forall (t : Q) (K : M3),
  Meq (Mmul (Mtrans (Madd Mid (Mscale t K))) (Madd Mid (Mscale t K)))
      (Madd Mid (Madd (Mscale t (Madd (Mtrans K) K)) (Mscale (t * t) (Mmul (Mtrans K) K)))).
Proof. intros t [m1 m2 m3 m4 m5 m6 m7 m8 m9]. allred. split9; ring. Qed.

(* ===================================================================== *)
(*  2. § 12.4.3 — su(2) как чистые кватернионы                            *)
(* ===================================================================== *)

(* 2.1. коммутатор кватернионов — скобка Ли (антисимметрия, билинейность, Якоби) *)
Theorem Hcomm_lie :
  (forall p q, Heq (Hcomm p q) (Hneg (Hcomm q p))) /\
  (forall p q r, Heq (Hcomm (Hadd p q) r) (Hadd (Hcomm p r) (Hcomm q r))) /\
  (forall k p q, Heq (Hcomm (Hscale k p) q) (Hscale k (Hcomm p q))) /\
  (forall p q r, Heq (Hadd (Hcomm p (Hcomm q r)) (Hadd (Hcomm q (Hcomm r p)) (Hcomm r (Hcomm p q))))
                     Hzero).
Proof.
  split; [ | split; [ | split ] ].
  - intros [a b c d] [a' b' c' d']. allred. split4; ring.
  - intros [a b c d] [a' b' c' d'] [a'' b'' c'' d'']. allred. split4; ring.
  - intros k [a b c d] [a' b' c' d']. allred. split4; ring.
  - intros [a b c d] [a' b' c' d'] [a'' b'' c'' d'']. allred. split4; ring.
Qed.

(* коммутатор любых двух кватернионов чист: чистые кватернионы — подалгебра *)
Lemma Hcomm_pure : forall p q, pure (Hcomm p q).
Proof. intros [a b c d] [a' b' c' d']. allred. ring. Qed.

(* единичность в первом порядке есть чистота:
   |1 + t p|^2 = 1 + t (2 Re p) + t^2 |p|^2 — точное тождество *)
Lemma first_order_unit : forall (t : Q) (p : H),
  Hnorm2 (Hadd Hone (Hscale t p)) == 1 + t * (2 * hw p) + t * t * Hnorm2 p.
Proof. intros t [a b c d]. allred. ring. Qed.

(* 2.2. ★ so(3) = su(2): T — линейная биекция Q^3 на чистые кватернионы,
        переводящая векторное произведение в коммутатор *)
Lemma T_pure : forall v, pure (T v).
Proof. intros [x y z]. allred. reflexivity. Qed.

Lemma T_linear :
  (forall a b, Heq (T (Vadd a b)) (Hadd (T a) (T b))) /\
  (forall k a, Heq (T (Vscale k a)) (Hscale k (T a))).
Proof.
  split.
  - intros [x y z] [x' y' z']. allred. split4; ring.
  - intros k [x y z]. allred. split4; ring.
Qed.

Lemma T_inj : forall a b, Heq (T a) (T b) -> Veq a b.
Proof.
  intros [x y z] [x' y' z']. allred. intros [_ [H1 [H2 H3]]]. split3; lra.
Qed.

Lemma T_surj : forall p, pure p -> Heq p (T (mkV3 (2 * hx p) (2 * hy p) (2 * hz p))).
Proof.
  intros [a b c d]. allred. intro Hp.
  split4; [ exact Hp | ring | ring | ring ].
Qed.

Theorem T_bracket : forall a b, Heq (Hcomm (T a) (T b)) (T (bracket a b)).
Proof. intros [x y z] [x' y' z']. allred. split4; ring. Qed.

Theorem so3_iso_su2 :
  (forall v, pure (T v)) /\
  (forall p, pure p -> exists v, Heq p (T v)) /\
  (forall a b, Heq (T a) (T b) -> Veq a b) /\
  (forall a b, Heq (T (Vadd a b)) (Hadd (T a) (T b))) /\
  (forall k a, Heq (T (Vscale k a)) (Hscale k (T a))) /\
  (forall a b, Heq (Hcomm (T a) (T b)) (T (bracket a b))).
Proof.
  split; [ exact T_pure | ].
  split; [ intros p Hp; eexists; apply T_surj; exact Hp | ].
  split; [ exact T_inj | ].
  split; [ exact (proj1 T_linear) | ].
  split; [ exact (proj2 T_linear) | exact T_bracket ].
Qed.

(* таблица скобок su(2) на образующих T_k = (1/2) i, j, k: та же, что у so(3) *)
Corollary su2_structure_constants :
  Heq (T e1) (Hscale (1#2) qi) /\ Heq (T e2) (Hscale (1#2) qj) /\ Heq (T e3) (Hscale (1#2) qk) /\
  Heq (Hcomm (T e1) (T e2)) (T e3) /\
  Heq (Hcomm (T e2) (T e3)) (T e1) /\
  Heq (Hcomm (T e3) (T e1)) (T e2).
Proof.
  split; [ | split; [ | split; [ | split; [ | split ] ] ] ]; allred; split4; ring.
Qed.

(* 2.3. Накрытие в первом порядке: сопряжение кватернионом 1 + t T(v) действует
        на чистый кватернион w как  w + t [v,w] + t^2 (...)  — точное тождество.
        Линейная часть накрытия переводит T(v) из su(2) в hat v из so(3). *)
Theorem cover_first_order : forall (t : Q) (v w : V3),
  Heq (conjugate_action (Hadd Hone (Hscale t (T v))) (pv w))
      (pv (Vadd w (Vadd (Vscale t (bracket v w))
                        (Vscale (t * t) (Vadd (Vscale ((1#2) * vdot v w) v)
                                              (Vscale (- ((1#4) * vdot v v)) w)))))).
Proof. intros t [x y z] [x' y' z']. allred. split4; ring. Qed.

(* гомоморфизм: действие произведения есть композиция действий *)
Lemma conjugate_action_mul : forall p q v,
  Heq (conjugate_action (Hmul p q) v) (conjugate_action p (conjugate_action q v)).
Proof.
  intros [a b c d] [a' b' c' d'] [a'' b'' c'' d'']. allred. split4; ring.
Qed.

(* 2.4. Ядро накрытия: единичный кватернион, действующий тождественно на i и j,
        есть 1 или -1 (обратное к double_cover) *)
Theorem cover_kernel : forall q : H, Hnorm2 q == 1 ->
  Heq (conjugate_action q qi) qi -> Heq (conjugate_action q qj) qj ->
  Heq q Hone \/ Heq q (Hneg Hone).
Proof.
  intros [w x y z]. allred.
  intros Hn [_ [Ei _]] [_ [_ [Ej _]]].
  assert (Ei' : w*w + x*x - y*y - z*z == 1) by (etransitivity; [ | exact Ei ]; ring).
  assert (Ej' : w*w - x*x + y*y - z*z == 1) by (etransitivity; [ | exact Ej ]; ring).
  assert (Hyz : y*y + z*z == 0) by lra.
  assert (Hxz : x*x + z*z == 0) by lra.
  destruct (sum_sq_zero _ _ Hyz) as [Hy Hz].
  destruct (sum_sq_zero _ _ Hxz) as [Hx _].
  assert (Hw : (w - 1) * (w + 1) == 0).
  { assert (E : (w - 1) * (w + 1) == (w*w + x*x + y*y + z*z) - 1 - x*x - y*y - z*z) by ring.
    rewrite E, Hn, Hx, Hy, Hz. ring. }
  destruct (Qmult_integral _ _ Hw) as [H1 | H1].
  - left. split4; [ lra | exact Hx | exact Hy | exact Hz ].
  - right. split4; [ lra | rewrite Hx; ring | rewrite Hy; ring | rewrite Hz; ring ].
Qed.


(* ===================================================================== *)
(*  3. § 12.4.4 — отображение Кэли                                        *)
(* ===================================================================== *)

(* 3.1. Двумерная карта при всяком РАЦИОНАЛЬНОМ t.
        Названная главой cayley_on_circle — тождество над Z для целого t;
        рациональная карта доказана в stdlib/PythagoreanTriples.v (param_on_circle). *)
Theorem cayley2_in_SO2Q : forall t : Q, NTU.SO2Q (NTU.rot (PT.px t, PT.py t)).
Proof.
  intro t. apply (proj2 (NTU.SO2Q_rot_iff (PT.px t, PT.py t))).
  unfold NTU.unit2; cbn [fst snd]. exact (PT.param_on_circle t).
Qed.

(* матричная запись: при K = [[0,-t],[t,0]]  rot(px t, py t) * (I - K) = I + K,
   то есть rot(px t, py t) = (I + K)(I - K)^{-1} *)
Theorem cayley2_matrix_form : forall t : Q,
  NTU.Mat2_eq (NTU.Mat2_mul (NTU.rot (PT.px t, PT.py t)) (NTU.mkMat2 1 t (- t) 1))
              (NTU.mkMat2 1 (- t) t 1).
Proof.
  intro t.
  cbv [NTU.Mat2_eq NTU.Mat2_mul NTU.rot NTU.e11 NTU.e12 NTU.e21 NTU.e22 fst snd PT.px PT.py].
  split4; field; apply PT.one_plus_sq_nz.
Qed.

(* поворот на пи (матрица -I) двумерной картой не достигается *)
Theorem cayley2_misses_half_turn : forall t : Q,
  ~ NTU.Mat2_eq (NTU.rot (PT.px t, PT.py t)) (NTU.mkMat2 (-(1)) 0 0 (-(1))).
Proof.
  intro t. cbv [NTU.Mat2_eq NTU.rot NTU.e11 NTU.e12 NTU.e21 NTU.e22 fst snd]. intros [Hx _].
  exact (PT.px_ne_neg1 t Hx).
Qed.

(* 3.2. Знак формулы. При K = hat v (как в комментарии CayleySO3.v:73)
        таблица cay_num есть числитель (I + K)(I - K)^{-1}:  N (I - K) = d (I + K) *)
Theorem cay_num_is_numerator : forall v,
  Meq (Mmul (cayN v) (ImK v)) (Mscale (den v) (IpK v)) /\
  Meq (Mmul (ImK v) (cayN v)) (Mscale (den v) (IpK v)).
Proof. intros [x y z]. split; allred; split9; ring. Qed.

(* формуле (I - K)(I + K)^{-1} отвечает транспонированная таблица *)
Theorem cayley_minus_plus_is_transpose : forall v,
  Meq (Mmul (Mtrans (cayN v)) (IpK v)) (Mscale (den v) (ImK v)).
Proof. intros [x y z]. allred. split9; ring. Qed.

Lemma cayN_neg : forall v, Meq (cayN (Vneg v)) (Mtrans (cayN v)).
Proof. intros [x y z]. allred. split9; ring. Qed.

(* для самой таблицы cay_num формула (I - K)(I + K)^{-1} неверна: v = e3 *)
Lemma cayley_minus_plus_is_not_cay_num :
  ~ Meq (Mmul (cayN e3) (IpK e3)) (Mscale (den e3) (ImK e3)).
Proof. allred. intros [E _]. vm_compute in E. discriminate E. Qed.

(* I - K и I + K обратимы: определитель равен 1 + |v|^2 > 0; обратная выписана *)
Lemma ImK_det : forall v, Mdet (ImK v) == den v.
Proof. intros [x y z]. allred. ring. Qed.

Lemma IpK_det : forall v, Mdet (IpK v) == den v.
Proof. intros [x y z]. allred. ring. Qed.

Lemma ImK_inv_r : forall v, Meq (Mmul (ImK v) (ImK_inv v)) Mid.
Proof.
  intros [x y z]. allred. split9; field; exact (den_nz (mkV3 x y z)).
Qed.

Lemma ImK_inv_l : forall v, Meq (Mmul (ImK_inv v) (ImK v)) Mid.
Proof.
  intros [x y z]. allred. split9; field; exact (den_nz (mkV3 x y z)).
Qed.

(* ★ нормированная матрица есть преобразование Кэли буквально: cay v = (I + K)(I - K)^{-1} *)
Theorem cay_is_cayley_transform : forall v, Meq (cay v) (Mmul (IpK v) (ImK_inv v)).
Proof.
  intros [x y z]. allred. split9; field; exact (den_nz (mkV3 x y z)).
Qed.

(* 3.3. ★ нормированная матрица лежит в SO(3,Q): ортогональна, определитель 1.
        В CayleySO3.v доказаны тождества для числителя; самой R и этого утверждения нет *)
Theorem cay_in_SO3 : forall v, orthogonal (cay v) /\ Mdet (cay v) == 1.
Proof.
  intros [x y z]. split.
  - allred. split9; field; exact (den_nz (mkV3 x y z)).
  - allred. field. exact (den_nz (mkV3 x y z)).
Qed.

Lemma cay_zero : Meq (cay Vzero) Mid.
Proof. allred. split9; vm_compute; reflexivity. Qed.

Lemma cay_e1 : Meq (cay e1) rot90x.
Proof. allred. split9; vm_compute; reflexivity. Qed.

(* 3.4. Связь с главой 12.3 (RationalSO3.v): cay(1,1,1) есть cyc;
        cay(0,0,t) есть rot_z в точке двумерной карты *)
Lemma cay_111_is_cyc : RS3.Meq (toRS3 (cay (mkV3 1 1 1))) RS3.cyc.
Proof.
  cbv [RS3.Meq toRS3 RS3.cyc RS3.a11 RS3.a12 RS3.a13 RS3.a21 RS3.a22 RS3.a23
       RS3.a31 RS3.a32 RS3.a33]. allred. split9; vm_compute; reflexivity.
Qed.

Theorem cay_z_is_rot_z : forall t : Q,
  RS3.Meq (toRS3 (cay (mkV3 0 0 t))) (RS3.rot_z (PT.px t) (PT.py t)).
Proof.
  intro t.
  cbv [RS3.Meq toRS3 RS3.rot_z RS3.a11 RS3.a12 RS3.a13 RS3.a21 RS3.a22 RS3.a23
       RS3.a31 RS3.a32 RS3.a33 PT.px PT.py]. allred.
  split9; field; repeat split;
    try (apply PT.one_plus_sq_nz); try (intro Hc; pose proof (lcb_sq_nonneg t); lra).
Qed.

(* 3.5. Связь со скобкой. Числитель Кэли в точке t v — многочлен по t:
        N(t v) = I + 2t hat v + t^2 (2 v v^T - |v|^2 I); линейный член — 2 hat v,
        и на векторе w он даёт 2 [v, w] *)
Theorem cayN_expansion : forall (t : Q) (v : V3),
  Meq (cayN (Vscale t v))
      (Madd Mid (Madd (Mscale (2 * t) (hat v))
                      (Mscale (t * t) (Msub (Mscale 2 (outer v)) (Mscale (vdot v v) Mid))))).
Proof. intros t [x y z]. allred. split9; ring. Qed.

Corollary cay_first_order_is_bracket : forall (t : Q) (v w : V3),
  Veq (Mapply (cayN (Vscale t v)) w)
      (Vadd w (Vadd (Vscale (2 * t) (bracket v w))
                    (Vscale (t * t) (Vadd (Vscale (2 * vdot v w) v) (Vscale (- vdot v v) w))))).
Proof. intros t [x y z] [x' y' z']. allred. split3; ring. Qed.

(* 3.6. Связь с кватернионами главы 12.3: числитель Кэли есть матрица сопряжения
        кватернионом 1 + v, то есть отображение Кэли проходит через накрытие *)
Theorem cay_num_is_quaternion_action : forall v w : V3,
  Heq (conjugate_action (mkH 1 (vx v) (vy v) (vz v)) (pv w)) (pv (Mapply (cayN v) w)).
Proof. intros [x y z] [x' y' z']. allred. split4; ring. Qed.

(* 3.7. ★ Закон композиции: в координатах Кэли умножение матриц выражается через скобку.
        N(a) N(b) = Nh (1 - a.b) (a + b + [a,b]);  Nh 1 v = N(v);  Nh однородна *)
Lemma Nh_one : forall v, Meq (Nh 1 v) (cayN v).
Proof. intros [x y z]. allred. split9; ring. Qed.

Lemma Nh_homog : forall k w v, Meq (Nh (k * w) (Vscale k v)) (Mscale (k * k) (Nh w v)).
Proof. intros k w [x y z]. allred. split9; ring. Qed.

Theorem cayley_composition_numerators : forall a b,
  Meq (Mmul (cayN a) (cayN b)) (Nh (1 - vdot a b) (Vadd (Vadd a b) (bracket a b))).
Proof. intros [x y z] [x' y' z']. allred. split9; ring. Qed.

Lemma den_mult : forall a b,
  den a * den b ==
  (1 - vdot a b) * (1 - vdot a b)
  + vdot (Vadd (Vadd a b) (bracket a b)) (Vadd (Vadd a b) (bracket a b)).
Proof. intros [x y z] [x' y' z']. allred. ring. Qed.

Lemma cayN_scaled : forall (k w : Q) (s : V3), k * w == 1 ->
  Meq (cayN (Vscale k s)) (Mscale (k * k) (Nh w s)).
Proof.
  intros k w [x y z] Hk. allred.
  assert (U : forall c L R : Q, L == R + (1 - k * w) * c -> L == R).
  { intros c L R E. rewrite E, Hk. ring. }
  split9.
  - apply (U (1 + k * w)). ring.
  - apply (U (- (2 * k * z))). ring.
  - apply (U (2 * k * y)). ring.
  - apply (U (2 * k * z)). ring.
  - apply (U (1 + k * w)). ring.
  - apply (U (- (2 * k * x))). ring.
  - apply (U (- (2 * k * y))). ring.
  - apply (U (2 * k * x)). ring.
  - apply (U (1 + k * w)). ring.
Qed.

Lemma den_scaled : forall (k w : Q) (s : V3), k * w == 1 ->
  den (Vscale k s) == (k * k) * (w * w + vdot s s).
Proof.
  intros k w [x y z] Hk. allred.
  transitivity ((k * w) * (k * w) + (k * k) * (x * x + y * y + z * z)); [ | ring ].
  rewrite Hk. ring.
Qed.

Lemma inv_chain : forall ia ib iu da db du kk : Q,
  ia * da == 1 -> ib * db == 1 -> iu * du == 1 -> du == kk * (da * db) -> ia * ib == iu * kk.
Proof.
  intros ia ib iu da db du kk Ha Hb Hu Hdu.
  assert (E : iu * kk * ((ia * da) * (ib * db)) == (iu * (kk * (da * db))) * (ia * ib)) by ring.
  rewrite Ha, Hb, <- Hdu, Hu in E.
  transitivity (1 * (ia * ib)); [ ring | ]. rewrite <- E. ring.
Qed.

(* c(a) c(b) = c( (a + b + [a,b]) / (1 - a.b) )  при a.b <> 1 *)
Theorem cayley_composition_law : forall a b, ~ (vdot a b == 1) ->
  Meq (Mmul (cay a) (cay b))
      (cay (Vscale (/ (1 - vdot a b)) (Vadd (Vadd a b) (bracket a b)))).
Proof.
  intros a b Hab.
  set (s := Vadd (Vadd a b) (bracket a b)).
  set (w := 1 - vdot a b).
  assert (Hw : ~ w == 0) by (unfold w; intro Hc; apply Hab; lra).
  set (k := / w).
  assert (Hk : k * w == 1) by (unfold k; rewrite Qmult_comm; apply Qmult_inv_r; exact Hw).
  (* числители *)
  assert (HN : Meq (cayN (Vscale k s)) (Mscale (k * k) (Mmul (cayN a) (cayN b)))).
  { apply CMeq_trans with (Mscale (k * k) (Nh w s)).
    - apply cayN_scaled. exact Hk.
    - apply Mscale_compat; [ reflexivity | ].
      apply CMeq_sym. unfold w, s. apply cayley_composition_numerators. }
  (* знаменатели *)
  assert (HD : den (Vscale k s) == (k * k) * (den a * den b)).
  { rewrite (den_scaled k w s Hk). rewrite (den_mult a b). fold s. fold w. reflexivity. }
  pose proof (inv_chain (/ den a) (/ den b) (/ den (Vscale k s)) (den a) (den b)
                        (den (Vscale k s)) (k * k)
                        (den_inv a) (den_inv b) (den_inv (Vscale k s)) HD) as HI.
  unfold cay.
  apply CMeq_trans with (Mscale (/ den a * / den b) (Mmul (cayN a) (cayN b))).
  - apply Mmul_scale.
  - apply CMeq_trans with (Mscale (/ den (Vscale k s)) (Mscale (k * k) (Mmul (cayN a) (cayN b)))).
    + apply CMeq_trans with (Mscale (/ den (Vscale k s) * (k * k)) (Mmul (cayN a) (cayN b))).
      * apply Mscale_compat; [ exact HI | apply CMeq_refl ].
      * apply CMeq_sym. apply Mscale_scale.
    + apply Mscale_compat; [ reflexivity | apply CMeq_sym; exact HN ].
Qed.

(* 3.8. Повороты на пи. След образа Кэли строго больше -1; у поворота на пи след -1.
        Образ Кэли не замкнут относительно умножения: c(e1) c(e1) — поворот на пи. *)
Lemma cay_trace : forall v, CMtr (cay v) == 4 * / den v - 1.
Proof. intros [x y z]. allred. field. exact (den_nz (mkV3 x y z)). Qed.

Theorem cay_trace_gt_minus1 : forall v, - (1) < CMtr (cay v).
Proof.
  intro v. rewrite cay_trace.
  assert (Hp : 0 < / den v) by (apply Qinv_lt_0_compat; apply den_pos).
  lra.
Qed.

Theorem cay_misses_trace_minus1 : forall (v : V3) (R : M3), CMtr R == - (1) -> ~ Meq (cay v) R.
Proof.
  intros v R HR HM. pose proof (cay_trace_gt_minus1 v) as Hgt.
  rewrite (CMtr_compat _ _ HM), HR in Hgt. lra.
Qed.

Lemma half_turn_x_SO3 :
  orthogonal half_turn_x /\ Mdet half_turn_x == 1 /\ CMtr half_turn_x == - (1).
Proof.
  split; [ | split ].
  - allred. split9; ring.
  - allred. ring.
  - allred. ring.
Qed.

Theorem cayley_image_not_closed :
  Meq (Mmul (cay e1) (cay e1)) half_turn_x /\ (forall v, ~ Meq (cay v) half_turn_x).
Proof.
  split.
  - allred. split9; vm_compute; reflexivity.
  - intro v. apply cay_misses_trace_minus1. exact (proj2 (proj2 half_turn_x_SO3)).
Qed.

(* 3.9. Инъективность: вектор восстанавливается по матрице *)
Theorem cay_injective : forall v v', Meq (cay v) (cay v') -> Veq v v'.
Proof.
  intros [x y z] [x' y' z'] HM.
  pose proof (den_inv (mkV3 x y z)) as Hi. pose proof (den_inv (mkV3 x' y' z')) as Hi'.
  unfold cay in HM.
  set (d := den (mkV3 x y z)) in *. set (d' := den (mkV3 x' y' z')) in *.
  set (i := / d) in *. set (i' := / d') in *.
  cbv [Meq Mscale cayN cay_num a11 a12 a13 a21 a22 a23 a31 a32 a33 vx vy vz] in HM.
  destruct HM as [H11 [H12 [H13 [H21 [H22 [H23 [H31 [H32 H33]]]]]]]].
  assert (Etr : i * (4 - d) == i' * (4 - d')).
  { transitivity (i * (1 + x*x - y*y - z*z) + i * (1 - x*x + y*y - z*z) + i * (1 - x*x - y*y + z*z)).
    - unfold d. cbv [den vx vy vz]. ring.
    - rewrite H11, H22, H33. unfold d'. cbv [den vx vy vz]. ring. }
  assert (Eii : i == i').
  { assert (E1 : i * (4 - d) == 4 * i - i * d) by ring.
    assert (E2 : i' * (4 - d') == 4 * i' - i' * d') by ring.
    rewrite E1, E2, Hi, Hi' in Etr. lra. }
  assert (Ex : i * (4 * x) == i * (4 * x')).
  { transitivity (i * (2 * (y * z + x)) - i * (2 * (y * z - x))); [ ring | ].
    rewrite H32, H23, Eii. ring. }
  assert (Ey : i * (4 * y) == i * (4 * y')).
  { transitivity (i * (2 * (x * z + y)) - i * (2 * (x * z - y))); [ ring | ].
    rewrite H13, H31, Eii. ring. }
  assert (Ez : i * (4 * z) == i * (4 * z')).
  { transitivity (i * (2 * (x * y + z)) - i * (2 * (x * y - z))); [ ring | ].
    rewrite H21, H12, Eii. ring. }
  pose proof (cancel_inv i d _ _ Hi Ex) as Fx.
  pose proof (cancel_inv i d _ _ Hi Ey) as Fy.
  pose proof (cancel_inv i d _ _ Hi Ez) as Fz.
  cbv [Veq vx vy vz]. split3; lra.
Qed.

(* 3.10. ★ Сюръективность: всякая матрица из SO(3,Q) со следом, отличным от -1,
         есть образ Кэли; вектор выписан: v = (r32-r23, r13-r31, r21-r12) / (1 + tr R) *)
Definition cayley_vec (R : M3) : V3 := mkV3 (a32 R - a23 R) (a13 R - a31 R) (a21 R - a12 R).
Definition rot90y : M3 := mkM3 0 0 1  0 1 0  (-(1)) 0 0.
Definition rot90z : M3 := mkM3 0 (-(1)) 0  1 0 0  0 0 1.
Ltac allred2 := cbv [cayley_vec rot90y rot90z]; allred.

Lemma CMmul_id_l : forall A, Meq (Mmul Mid A) A.
Proof. intros [m1 m2 m3 m4 m5 m6 m7 m8 m9]. allred. split9; ring. Qed.

Lemma CMmul_id_r : forall A, Meq (Mmul A Mid) A.
Proof. intros [m1 m2 m3 m4 m5 m6 m7 m8 m9]. allred. split9; ring. Qed.

Lemma CMmul_assoc : forall A B C, Meq (Mmul (Mmul A B) C) (Mmul A (Mmul B C)).
Proof.
  intros [m1 m2 m3 m4 m5 m6 m7 m8 m9] [n1 n2 n3 n4 n5 n6 n7 n8 n9] [p1 p2 p3 p4 p5 p6 p7 p8 p9].
  allred. split9; ring.
Qed.

Lemma CMmul_compat : forall A A' B B', Meq A A' -> Meq B B' -> Meq (Mmul A B) (Mmul A' B').
Proof.
  intros [m1 m2 m3 m4 m5 m6 m7 m8 m9] [m1' m2' m3' m4' m5' m6' m7' m8' m9']
         [n1 n2 n3 n4 n5 n6 n7 n8 n9] [n1' n2' n3' n4' n5' n6' n7' n8' n9'].
  allred.
  intros [H1 [H2 [H3 [H4 [H5 [H6 [H7 [H8 H9]]]]]]]] [G1 [G2 [G3 [G4 [G5 [G6 [G7 [G8 G9]]]]]]]].
  split9; rewrite ?H1, ?H2, ?H3, ?H4, ?H5, ?H6, ?H7, ?H8, ?H9,
                  ?G1, ?G2, ?G3, ?G4, ?G5, ?G6, ?G7, ?G8, ?G9; reflexivity.
Qed.

(* многочленное ядро: при t = 1 + tr R и K' = R - R^T = hat (cayley_vec R)
   на SO(3,Q) выполнено  R (t I - K') = t I + K' *)
Lemma inverse_cayley_poly : forall R, orthogonal R -> Mdet R == 1 ->
  Meq (Mmul R (Msub (Mscale (1 + CMtr R) Mid) (hat (cayley_vec R))))
      (Madd (Mscale (1 + CMtr R) Mid) (hat (cayley_vec R))).
Proof.
  intros [r11 r12 r13 r21 r22 r23 r31 r32 r33]. allred2.
  intros [O1 [O2 [O3 [O4 [O5 [O6 [O7 [O8 O9]]]]]]]] HD.
  clear O4 O7 O8.
  split9; nsatz.
Qed.

Lemma scal : forall i t PL PR GL GR r d : Q,
  i * t == 1 -> PL == PR -> GL == i * PL + (1 - i * t) * r -> GR == i * PR + (1 - i * t) * d ->
  GL == GR.
Proof. intros i t PL PR GL GR r d Hi HP HL HR. rewrite HL, HR, HP, Hi. ring. Qed.

Lemma solve_ImK : forall (i t : Q) (R : M3) (V : V3), i * t == 1 ->
  Meq (Mmul R (Msub (Mscale t Mid) (hat V))) (Madd (Mscale t Mid) (hat V)) ->
  Meq (Mmul R (ImK (Vscale i V))) (IpK (Vscale i V)).
Proof.
  intros i t [r11 r12 r13 r21 r22 r23 r31 r32 r33] [x y z] Hi. allred.
  intros [H1 [H2 [H3 [H4 [H5 [H6 [H7 [H8 H9]]]]]]]].
  split9.
  - apply (scal i t _ _ _ _ r11 1 Hi H1); ring.
  - apply (scal i t _ _ _ _ r12 0 Hi H2); ring.
  - apply (scal i t _ _ _ _ r13 0 Hi H3); ring.
  - apply (scal i t _ _ _ _ r21 0 Hi H4); ring.
  - apply (scal i t _ _ _ _ r22 1 Hi H5); ring.
  - apply (scal i t _ _ _ _ r23 0 Hi H6); ring.
  - apply (scal i t _ _ _ _ r31 0 Hi H7); ring.
  - apply (scal i t _ _ _ _ r32 0 Hi H8); ring.
  - apply (scal i t _ _ _ _ r33 1 Hi H9); ring.
Qed.

Theorem cayley_surjective : forall R, orthogonal R -> Mdet R == 1 -> ~ (1 + CMtr R == 0) ->
  Meq (cay (Vscale (/ (1 + CMtr R)) (cayley_vec R))) R.
Proof.
  intros R HO HD Ht.
  pose proof (inverse_cayley_poly R HO HD) as HP.
  set (t := 1 + CMtr R) in *. set (V := cayley_vec R) in *. set (i := / t).
  assert (Hi : i * t == 1) by (unfold i; rewrite Qmult_comm; apply Qmult_inv_r; exact Ht).
  pose proof (solve_ImK i t R V Hi HP) as HS.
  set (u := Vscale i V) in *.
  apply CMeq_trans with (Mmul (IpK u) (ImK_inv u)); [ apply cay_is_cayley_transform | ].
  apply CMeq_trans with (Mmul (Mmul R (ImK u)) (ImK_inv u)).
  - apply CMmul_compat; [ apply CMeq_sym; exact HS | apply CMeq_refl ].
  - apply CMeq_trans with (Mmul R (Mmul (ImK u) (ImK_inv u))); [ apply CMmul_assoc | ].
    apply CMeq_trans with (Mmul R Mid); [ | apply CMmul_id_r ].
    apply CMmul_compat; [ apply CMeq_refl | apply ImK_inv_r ].
Qed.

(* свод: c — биекция Q^3 на { R из SO(3,Q) : tr R <> -1 } *)
Theorem cayley_bijection_onto_SO3_without_half_turns :
  (forall v, orthogonal (cay v) /\ Mdet (cay v) == 1 /\ ~ (1 + CMtr (cay v) == 0)) /\
  (forall v v', Meq (cay v) (cay v') -> Veq v v') /\
  (forall R, orthogonal R -> Mdet R == 1 -> ~ (1 + CMtr R == 0) -> exists v, Meq (cay v) R).
Proof.
  split; [ | split ].
  - intro v. destruct (cay_in_SO3 v) as [HO HD].
    split; [ exact HO | split; [ exact HD | ] ].
    intro Hc. pose proof (cay_trace_gt_minus1 v). lra.
  - exact cay_injective.
  - intros R HO HD Ht. eexists. apply cayley_surjective; assumption.
Qed.

(* 3.11. ★ Группа порождается образом Кэли: всякая матрица из SO(3,Q) есть
         произведение не более двух образов Кэли *)
Lemma cay_e2 : Meq (cay e2) rot90y.
Proof. allred2. split9; vm_compute; reflexivity. Qed.

Lemma cay_e3 : Meq (cay e3) rot90z.
Proof. allred2. split9; vm_compute; reflexivity. Qed.

Lemma sum3_sq_zero : forall a b c : Q, a * a + b * b + c * c == 0 -> a == 0 /\ b == 0 /\ c == 0.
Proof.
  intros a b c Hs. pose proof (lcb_sq_nonneg a). pose proof (lcb_sq_nonneg b). pose proof (lcb_sq_nonneg c).
  split; [ | split ]; apply lcb_sq_zero; lra.
Qed.

(* у поворота на пи (след -1) матрица симметрична *)
Lemma half_turn_symmetric : forall R, orthogonal R -> Mdet R == 1 -> 1 + CMtr R == 0 ->
  a32 R == a23 R /\ a13 R == a31 R /\ a21 R == a12 R.
Proof.
  intros [r11 r12 r13 r21 r22 r23 r31 r32 r33]. allred.
  intros [O1 [O2 [O3 [O4 [O5 [O6 [O7 [O8 O9]]]]]]]] HD HT.
  clear O4 O7 O8.
  assert (E : (r32 - r23) * (r32 - r23) + (r13 - r31) * (r13 - r31) + (r21 - r12) * (r21 - r12) == 0)
    by nsatz.
  destruct (sum3_sq_zero _ _ _ E) as [E1 [E2 E3]].
  split; [ | split ]; lra.
Qed.

Ltac orth9 O1 O2 O3 O4 O5 O6 O7 O8 O9 :=
  first [ (etransitivity; [ | exact O1 ]; ring) | (etransitivity; [ | exact O2 ]; ring)
        | (etransitivity; [ | exact O3 ]; ring) | (etransitivity; [ | exact O4 ]; ring)
        | (etransitivity; [ | exact O5 ]; ring) | (etransitivity; [ | exact O6 ]; ring)
        | (etransitivity; [ | exact O7 ]; ring) | (etransitivity; [ | exact O8 ]; ring)
        | (etransitivity; [ | exact O9 ]; ring) ].

Lemma peel_x : forall R, orthogonal R ->
  orthogonal (Mmul (Mtrans rot90x) R) /\
  Mdet (Mmul (Mtrans rot90x) R) == Mdet R /\
  CMtr (Mmul (Mtrans rot90x) R) == a11 R + (a32 R - a23 R) /\
  Meq (Mmul rot90x (Mmul (Mtrans rot90x) R)) R.
Proof.
  intros [r11 r12 r13 r21 r22 r23 r31 r32 r33]. allred2.
  intros [O1 [O2 [O3 [O4 [O5 [O6 [O7 [O8 O9]]]]]]]].
  split; [ split9; orth9 O1 O2 O3 O4 O5 O6 O7 O8 O9 | split; [ ring | split; [ ring | split9; ring ] ] ].
Qed.

Lemma peel_y : forall R, orthogonal R ->
  orthogonal (Mmul (Mtrans rot90y) R) /\
  Mdet (Mmul (Mtrans rot90y) R) == Mdet R /\
  CMtr (Mmul (Mtrans rot90y) R) == a22 R + (a13 R - a31 R) /\
  Meq (Mmul rot90y (Mmul (Mtrans rot90y) R)) R.
Proof.
  intros [r11 r12 r13 r21 r22 r23 r31 r32 r33]. allred2.
  intros [O1 [O2 [O3 [O4 [O5 [O6 [O7 [O8 O9]]]]]]]].
  split; [ split9; orth9 O1 O2 O3 O4 O5 O6 O7 O8 O9 | split; [ ring | split; [ ring | split9; ring ] ] ].
Qed.

Lemma peel_z : forall R, orthogonal R ->
  orthogonal (Mmul (Mtrans rot90z) R) /\
  Mdet (Mmul (Mtrans rot90z) R) == Mdet R /\
  CMtr (Mmul (Mtrans rot90z) R) == a33 R + (a21 R - a12 R) /\
  Meq (Mmul rot90z (Mmul (Mtrans rot90z) R)) R.
Proof.
  intros [r11 r12 r13 r21 r22 r23 r31 r32 r33]. allred2.
  intros [O1 [O2 [O3 [O4 [O5 [O6 [O7 [O8 O9]]]]]]]].
  split; [ split9; orth9 O1 O2 O3 O4 O5 O6 O7 O8 O9 | split; [ ring | split; [ ring | split9; ring ] ] ].
Qed.

Lemma peel : forall (C R : M3) (c : V3),
  Meq (cay c) C ->
  orthogonal (Mmul (Mtrans C) R) -> Mdet (Mmul (Mtrans C) R) == 1 ->
  ~ (1 + CMtr (Mmul (Mtrans C) R) == 0) ->
  Meq (Mmul C (Mmul (Mtrans C) R)) R ->
  exists a b : V3, Meq (Mmul (cay a) (cay b)) R.
Proof.
  intros C R c Hc HO HD Ht Hback.
  exists c. eexists.
  apply CMeq_trans with (Mmul C (Mmul (Mtrans C) R)); [ | exact Hback ].
  apply CMmul_compat; [ exact Hc | ].
  apply cayley_surjective; assumption.
Qed.

Theorem SO3Q_generated_by_cayley : forall R, orthogonal R -> Mdet R == 1 ->
  exists a b : V3, Meq (Mmul (cay a) (cay b)) R.
Proof.
  intros R HO HD.
  destruct (Qeq_dec (1 + CMtr R) 0) as [Hz | Hnz].
  2: { exists Vzero. eexists.
       apply CMeq_trans with (Mmul Mid (cay (Vscale (/ (1 + CMtr R)) (cayley_vec R)))).
       - apply CMmul_compat; [ exact cay_zero | apply CMeq_refl ].
       - apply CMeq_trans with (cay (Vscale (/ (1 + CMtr R)) (cayley_vec R))); [ apply CMmul_id_l | ].
         apply cayley_surjective; assumption. }
  destruct (half_turn_symmetric R HO HD Hz) as [S1 [S2 S3]].
  unfold CMtr in Hz.
  destruct (Qeq_dec (a11 R) (-(1))) as [K1 | K1].
  - destruct (Qeq_dec (a22 R) (-(1))) as [K2 | K2].
    + (* a11 = a22 = -1 при следе -1: a33 = 1, отщепляем четверть оборота вокруг оси z *)
      destruct (peel_z R HO) as [PO [PD [TR PB]]].
      apply (peel rot90z R e3 cay_e3 PO).
      * rewrite PD. exact HD.
      * rewrite TR. intro Hc. lra.
      * exact PB.
    + destruct (peel_y R HO) as [PO [PD [TR PB]]].
      apply (peel rot90y R e2 cay_e2 PO).
      * rewrite PD. exact HD.
      * rewrite TR. intro Hc. apply K2. lra.
      * exact PB.
  - destruct (peel_x R HO) as [PO [PD [TR PB]]].
    apply (peel rot90x R e1 cay_e1 PO).
    + rewrite PD. exact HD.
    + rewrite TR. intro Hc. apply K1. lra.
    + exact PB.
Qed.

