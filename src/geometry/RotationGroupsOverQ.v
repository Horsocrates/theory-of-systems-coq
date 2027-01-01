(** * RotationGroupsOverQ.v — The rotation groups over Q as GROUPS: SO(2,Q), the
      unit quaternions, SO(3,Q); conjugation as a matrix; the two-to-one map
      onto its image with the kernel {1, -1}; the orders of rational rotations
      (Part XII, chapters 1, 3 and 6: "Rotation groups over Q")

    Elements: a rational point (c, s) of the unit circle; a rational quaternion
              (w, x, y, z); a rational 3 x 3 matrix.
    Roles:    a point of the circle = role-plane rotation (its matrix);
              a unit quaternion q = role-space rotation (the matrix Rq q of
              the conjugation v -> q v q^-); the trace of a rotation =
              role-witness of its order.
    Rules:    the multiplication of points of the circle (complex
              multiplication), of quaternions, of matrices; a rotation is an
              orthogonal matrix of determinant 1; the order of an element is
              the first number of its return to the identity.

    ============ E/R/R разбор ============
      Rules (L5): умножение точек окружности, кватернионов и матриц; поворот —
                  ортогональная матрица с определителем 1; порядок элемента —
                  первый номер возврата к единице; сопряжение v ↦ q v q̄.
      Roles (L4): точка окружности — роль-поворот плоскости; единичный
                  кватернион — роль-поворот пространства (матрица Rq q); след
                  поворота — роль-свидетель его порядка; пара {q, −q} —
                  роль-слой над одним поворотом.
      Elements  : конечные рациональные данные (L1 + P4): пары, четвёрки и
                  девятки рациональных чисел.
    ДИАГНОСТИКА P4: в прежних файлах группы были названы, а собраны не были:
    законы умножения стояли отдельными леммами, действие кватерниона не было
    матрицей, о «двойном накрытии» было доказано только, что q и −q действуют
    одинаково. Здесь три группы суть экземпляры записи Group, сопряжение есть
    матрица из SO(3,Q), отображение q ↦ Rq q — гомоморфизм с ядром ровно
    {1, −1}. Над Q оно НЕ на всю SO(3,Q): четверть оборота вокруг оси
    потребовала бы w² = 1/2. Это не изъян формализации, а граница самого Q —
    Element-сторона того, что накрытие «на» требует корней.

    PROVED (all closed under the global context):
      - SO(2,Q) is a group — an instance of the record Group ([SO2Q_Group]),
        commutative; its carrier is the matrix group of the earlier file
        ([SO2Q_Group_is_matrix_group]);
      - the Cayley map is complete: every rational point of the circle except
        (-1, 0) is cayley2 t ([cayley_complete]); there is no rational point
        at 45 or at 120 degrees ([no_rational_point_at_45], [no_rational_point_at_120]);
      - ★ the elements of finite order of SO(2,Q) are exactly the four points
        (1,0), (-1,0), (0,1), (0,-1); the orders are exactly 1, 2, 4
        ([SO2Q_finite_order_points], [SO2Q_orders_exactly]); the point
        (3/5, 4/5) has infinite order ([rot_345_infinite_order]);
      - the unit quaternions of algebra/SU2Group.v are a group — an instance of
        Group ([SU2_Group]), not commutative; the three records of
        quaternions of the library carry one multiplication and one norm
        ([quaternion_records_agree]);
      - SO(3,Q) is a group ([SO3Q_Group]);
      - ★ conjugation by q is the matrix Rq q ([conjugation_is_matrix]); for a
        unit q it lies in SO(3,Q) ([Rq_SO3Q]); q -> Rq q is a homomorphism
        ([Rq_mul], [Rq_one]); Rq (-q) = Rq q ([Rq_neg]); the kernel is exactly
        {1, -1} ([Rq_kernel]) and the fibre exactly {q, -q} ([Rq_fibre]);
      - ★ the image is NOT all of SO(3,Q): the quarter turn about the z axis
        is Rq q for no rational unit q ([quarter_turn_not_covered]); it comes
        from the non-unit quaternion (1, 0, 0, 1) ([quarter_turn_from_nonunit]);
      - Rq qhalf is the cyclic matrix cyc of RationalSO3.v ([Rq_qhalf_is_cyc]);
        the numerator of the Cayley table of chapter 12.4 is Rq (1, x, y, z)
        ([cayley_numerator_is_Rq]); rot_z embeds SO(2,Q) into SO(3,Q)
        ([rot_z_mul], [rot_z_injective]);
      - ★ the order of a rational rotation of space is the order of its trace
        ([SO3Q_order_is_trace_order]); it is exactly 1, 2, 3, 4 or 6
        ([SO3Q_orders_exactly]); there is no rational rotation of order 5
        ([SO3Q_no_order_5]).

    NOT claimed: complex 2 x 2 matrices and the group SU(2) as a matrix group
    (the unit quaternions stand for it); that the map onto SO(3,Q) is
    surjective (it is not); the description of the image; the classification
    of the finite subgroups; angles, cosines and the number pi.

    STATUS: 114 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith ZArith Lia Lqa Setoid Compare_dec.
From ToS Require Import stdlib.GroupTheory.
From ToS Require Import stdlib.RationalRotationGroup.
From ToS Require Import geometry.QuaternionRotation.
From ToS Require Import geometry.RationalSO3.
From ToS Require Import algebra.NormTowerUnits.
From ToS Require Import analysis.Sqrt2Irrational analysis.Sqrt3Irrational.
From ToS Require stdlib.NivenRationalCosine.
From ToS Require algebra.SU2Group.
From ToS Require stdlib.RationalQuaternions.
From ToS Require stdlib.CrystallographicRestriction.
From ToS Require stdlib.CrystallographicOrders.
From ToS Require geometry.CayleySO3.

Local Open Scope Q_scope.

Local Ltac split3 := split; [ | split ].
Local Ltac split4 := split; [ | split; [ | split ] ].
Local Ltac split9 :=
  split; [ | split; [ | split; [ | split; [ | split; [ | split; [ | split; [ | split ] ] ] ] ] ] ].

Lemma sq_zero : forall x : Q, x * x == 0 -> x == 0.
Proof. intros x H. destruct (Qmult_integral _ _ H); assumption. Qed.

Lemma sq_sum2_zero : forall x y : Q, x * x + y * y == 0 -> x == 0 /\ y == 0.
Proof.
  intros x y H. pose proof (ntu_sq_nonneg x) as Nx. pose proof (ntu_sq_nonneg y) as Ny.
  split; apply sq_zero; lra.
Qed.

(* ===================================================================== *)
(*  1. SO(2,Q)  (стр. 28–58 главы; сноски 1, 2, 7)                         *)
(* ===================================================================== *)

(* --- 1.1. равенство точек и законы умножения rcompose --- *)

Definition peq (z w : Q * Q) : Prop := fst z == fst w /\ snd z == snd w.

Lemma peq_refl : forall z, peq z z.
Proof. intro z. split; reflexivity. Qed.

Lemma peq_sym : forall z w, peq z w -> peq w z.
Proof. intros z w [A B]. split; symmetry; assumption. Qed.

Lemma peq_trans : forall z w u, peq z w -> peq w u -> peq z u.
Proof. intros z w u [A B] [C D]. split; [ rewrite A; exact C | rewrite B; exact D ]. Qed.

Lemma rcompose_fst : forall z w, fst (rcompose z w) = fst z * fst w - snd z * snd w.
Proof. intros [x1 y1] [x2 y2]. reflexivity. Qed.

Lemma rcompose_snd : forall z w, snd (rcompose z w) = fst z * snd w + snd z * fst w.
Proof. intros [x1 y1] [x2 y2]. reflexivity. Qed.

Local Ltac rc_simp := repeat (rewrite rcompose_fst || rewrite rcompose_snd).

Lemma rcompose_compat : forall z z' w w',
  peq z z' -> peq w w' -> peq (rcompose z w) (rcompose z' w').
Proof.
  intros z z' w w' [A B] [C D]. unfold peq.
  rc_simp. rewrite A, B, C, D. split; reflexivity.
Qed.

Lemma rcompose_unit : forall z w, unit2 z -> unit2 w -> unit2 (rcompose z w).
Proof.
  intros z w H1 H2. unfold unit2 in *. rc_simp.
  apply rotation_compose_closed; assumption.
Qed.

Definition rinv (z : Q * Q) : Q * Q := (fst z, - snd z).

Lemma rinv_unit : forall z, unit2 z -> unit2 (rinv z).
Proof.
  intros z H. unfold unit2, rinv in *; cbn [fst snd].
  apply Qeq_trans with (fst z * fst z + snd z * snd z); [ ring | exact H ].
Qed.

Lemma unit2_one : unit2 (1, 0).
Proof. unfold unit2; cbn [fst snd]. ring. Qed.

Lemma rinv_compat : forall z z', peq z z' -> peq (rinv z) (rinv z').
Proof.
  intros z z' [A B]. unfold peq, rinv; cbn [fst snd]. rewrite A, B. split; reflexivity.
Qed.

Lemma rcompose_assoc : forall a b c,
  peq (rcompose (rcompose a b) c) (rcompose a (rcompose b c)).
Proof. intros a b c. unfold peq. rc_simp. split; ring. Qed.

Lemma rcompose_one_l : forall z, peq (rcompose (1, 0) z) z.
Proof. intro z. unfold peq. rc_simp; cbn [fst snd]. split; ring. Qed.

Lemma rcompose_one_r : forall z, peq (rcompose z (1, 0)) z.
Proof. intro z. unfold peq. rc_simp; cbn [fst snd]. split; ring. Qed.

Lemma rcompose_inv_l : forall z, unit2 z -> peq (rcompose (rinv z) z) (1, 0).
Proof.
  intros z H. unfold peq, unit2 in *. rc_simp.
  unfold rinv; cbn [fst snd]. split; [ | ring ].
  apply Qeq_trans with (fst z * fst z + snd z * snd z); [ ring | exact H ].
Qed.

Lemma rcompose_comm : forall z w, peq (rcompose z w) (rcompose w z).
Proof. intros z w. unfold peq. rc_simp. split; ring. Qed.

(* --- 1.2. SO(2,Q) как экземпляр записи Group (stdlib/GroupTheory.v) --- *)

Definition SO2pt : Type := { z : Q * Q | unit2 z }.

Definition so2_eq (a b : SO2pt) : Prop := peq (proj1_sig a) (proj1_sig b).

Definition so2_op (a b : SO2pt) : SO2pt :=
  exist _ (rcompose (proj1_sig a) (proj1_sig b))
          (rcompose_unit _ _ (proj2_sig a) (proj2_sig b)).

Definition so2_id : SO2pt := exist _ (1, 0) unit2_one.

Definition so2_inv (a : SO2pt) : SO2pt :=
  exist _ (rinv (proj1_sig a)) (rinv_unit _ (proj2_sig a)).

(* ★ полная запись Group для SO(2,Q): носитель — рациональные точки окружности *)
Definition SO2Q_Group : Group :=
  mkGroup SO2pt so2_eq so2_op so2_id so2_inv
    (fun a => peq_refl _)
    (fun a b => peq_sym _ _)
    (fun a b c => peq_trans _ _ _)
    (fun a a' b b' => rcompose_compat _ _ _ _)
    (fun a a' => rinv_compat _ _)
    (fun a b c => rcompose_assoc _ _ _)
    (fun a => rcompose_one_l _)
    (fun a => rcompose_inv_l _ (proj2_sig a)).

Theorem SO2Q_Group_commutative : forall a b : g_carrier SO2Q_Group,
  g_eq SO2Q_Group (g_op SO2Q_Group a b) (g_op SO2Q_Group b a).
Proof. intros a b. apply rcompose_comm. Qed.

(* носитель записи — те же матрицы, что SO2Q в NormTowerUnits.v *)
Theorem SO2Q_Group_is_matrix_group : forall a b : g_carrier SO2Q_Group,
  SO2Q (rot (proj1_sig a))
  /\ Mat2_eq (rot (proj1_sig (g_op SO2Q_Group a b)))
             (Mat2_mul (rot (proj1_sig a)) (rot (proj1_sig b))).
Proof.
  intros a b. split.
  - apply SO2Q_rot_iff. exact (proj2_sig a).
  - destruct (rot_mul (proj1_sig a) (proj1_sig b)) as [E1 [E2 [E3 E4]]].
    unfold Mat2_eq. split4; symmetry; assumption.
Qed.

(* --- 1.3. карта Кэли при рациональном t и её полнота --- *)

Lemma rgq_one_plus_sq_nz : forall t : Q, ~ 1 + t * t == 0.
Proof. intros t E. pose proof (ntu_sq_nonneg t) as N. lra. Qed.

Definition cayley2 (t : Q) : Q * Q := ((1 - t*t) / (1 + t*t), 2*t / (1 + t*t)).

Theorem cayley_on_circle_Q : forall t : Q, unit2 (cayley2 t).
Proof. intro t. unfold unit2, cayley2; cbn [fst snd]. field. apply rgq_one_plus_sq_nz. Qed.

(* ★ полнота: всякая рациональная точка окружности, кроме (-1, 0), есть cayley2 t *)
Theorem cayley_complete : forall x y : Q, x*x + y*y == 1 -> ~ x == - (1) ->
  exists t : Q, peq (x, y) (cayley2 t).
Proof.
  intros x y H Hx. exists (y / (1 + x)).
  assert (Hd : ~ 1 + x == 0) by (intro E; apply Hx; lra).
  unfold peq, cayley2; cbn [fst snd].
  set (t := y / (1 + x)).
  assert (Ht : ~ 1 + t*t == 0) by apply rgq_one_plus_sq_nz.
  assert (E1 : x * (1 + t*t) - (1 - t*t)
               == (x + 1) * ((x*x + y*y) - 1) / ((1 + x) * (1 + x))).
  { unfold t. field. exact Hd. }
  assert (E2 : y * (1 + t*t) - 2*t == y * ((x*x + y*y) - 1) / ((1 + x) * (1 + x))).
  { unfold t. field. exact Hd. }
  rewrite H in E1, E2.
  assert (Z1 : (x + 1) * (1 - 1) / ((1 + x) * (1 + x)) == 0) by (unfold Qdiv; ring).
  assert (Z2 : y * (1 - 1) / ((1 + x) * (1 + x)) == 0) by (unfold Qdiv; ring).
  rewrite Z1 in E1. rewrite Z2 in E2.
  split.
  - assert (Z : x * (1 + t*t) == 1 - t*t) by lra.
    rewrite <- Z. field. exact Ht.
  - assert (Z : y * (1 + t*t) == 2*t) by lra.
    rewrite <- Z. field. exact Ht.
Qed.

(* точка (-1, 0) картой не достигается *)
Theorem cayley_misses_minus_one : forall t : Q, ~ fst (cayley2 t) == - (1).
Proof.
  intros t E. unfold cayley2 in E; cbn [fst] in E.
  assert (Hm : 1 - t*t == - (1) * (1 + t*t)).
  { rewrite <- E. field. apply rgq_one_plus_sq_nz. }
  lra.
Qed.

(* --- 1.4. точки 45 и 120 градусов рациональными не являются --- *)

Theorem no_rational_point_at_45 : ~ (exists c : Q, c*c + c*c == 1).
Proof.
  intros [c H]. apply sqrt2_not_in_Q. exists (2 * c).
  assert (E : (2*c) * (2*c) == 2 * (c*c + c*c)) by ring.
  rewrite E, H. ring.
Qed.

(* поворот на 1/3 оборота: точка (-1/2, y) — та же преграда, что у 60 градусов *)
Theorem no_rational_point_at_120 : ~ (exists y : Q, (- (1#2)) * (- (1#2)) + y*y == 1).
Proof. intros [y H]. apply no_rational_60. exists y. rewrite <- H. ring. Qed.

(* --- 1.5. степени точки; орбита 3-4-5 в самой группе --- *)

Fixpoint circ_pow (z : Q * Q) (n : nat) : Q * Q :=
  match n with O => (1, 0) | S k => rcompose z (circ_pow z k) end.

Lemma circ_pow_unit : forall z n, unit2 z -> unit2 (circ_pow z n).
Proof.
  intros z n Hz. induction n as [ | n IH ]; cbn [circ_pow].
  - exact unit2_one.
  - apply rcompose_unit; assumption.
Qed.

Lemma circ_pow_compat : forall z z' n, peq z z' -> peq (circ_pow z n) (circ_pow z' n).
Proof.
  intros z z' n E. induction n as [ | n IH ]; cbn [circ_pow].
  - apply peq_refl.
  - apply rcompose_compat; assumption.
Qed.

(* целые числители из NivenRationalCosine.v суть числители степеней точки (3/5, 4/5) *)
Lemma circ_pow_345_numerators : forall n : nat,
  fst (circ_pow (3#5, 4#5) n) * inject_Z (NivenRationalCosine.pow5 n)
    == inject_Z (NivenRationalCosine.Xc n)
  /\ snd (circ_pow (3#5, 4#5) n) * inject_Z (NivenRationalCosine.pow5 n)
    == inject_Z (NivenRationalCosine.Yc n).
Proof.
  induction n as [ | n [IH1 IH2] ].
  - split; vm_compute; reflexivity.
  - cbn [circ_pow]. rc_simp; cbn [fst snd].
    rewrite NivenRationalCosine.Xc_S, NivenRationalCosine.Yc_S.
    change (NivenRationalCosine.pow5 (S n)) with (5 * NivenRationalCosine.pow5 n)%Z.
    rewrite inject_Z_mult.
    unfold Zminus. rewrite !inject_Z_plus, inject_Z_opp, !inject_Z_mult.
    rewrite <- IH1, <- IH2.
    change (inject_Z 5) with 5. change (inject_Z 3) with 3. change (inject_Z 4) with 4.
    set (a := fst (circ_pow (3 # 5, 4 # 5) n)). set (b := snd (circ_pow (3 # 5, 4 # 5) n)).
    set (p := inject_Z (NivenRationalCosine.pow5 n)).
    split; field.
Qed.

(* ★ точка (3/5, 4/5) имеет бесконечный порядок в группе SO(2,Q) *)
Theorem rot_345_infinite_order : forall n : nat, (1 <= n)%nat ->
  ~ peq (circ_pow (3#5, 4#5) n) (1, 0).
Proof.
  intros n Hn [E _]. cbn [fst] in E.
  destruct (circ_pow_345_numerators n) as [H1 _]. rewrite E in H1.
  apply (NivenRationalCosine.infinite_order_345 n Hn).
  assert (E2 : inject_Z (NivenRationalCosine.pow5 n) == inject_Z (NivenRationalCosine.Xc n)).
  { rewrite <- H1. ring. }
  unfold Qeq, inject_Z in E2. cbn in E2. lia.
Qed.

(* --- 1.6. элементы конечного порядка группы SO(2,Q) --- *)

Local Notation tau := CrystallographicRestriction.tau.

Lemma rcompose_twice_fst : forall z p, unit2 z ->
  fst (rcompose z (rcompose z p)) == 2 * fst z * fst (rcompose z p) - fst p.
Proof.
  intros [x y] [a b] H. unfold unit2 in H; cbn [fst snd] in H.
  rc_simp; cbn [fst snd].
  assert (E : x * (x*a - y*b) - y * (x*b + y*a) - (2 * x * (x*a - y*b) - a)
              == a * (1 - (x*x + y*y))) by ring.
  rewrite H in E.
  assert (Z : a * (1 - 1) == 0) by ring. rewrite Z in E. lra.
Qed.

(* удвоенная первая координата степени есть последовательность следов tau *)
Lemma circ_pow_tau : forall z, unit2 z -> forall n : nat,
  2 * fst (circ_pow z n) == tau (2 * fst z) n.
Proof.
  intros z Hz.
  assert (H : forall n, 2 * fst (circ_pow z n) == tau (2 * fst z) n
                     /\ 2 * fst (circ_pow z (S n)) == tau (2 * fst z) (S n)).
  { induction n as [ | n [IH1 IH2] ].
    - split.
      + cbn [circ_pow fst]. reflexivity.
      + cbn [circ_pow]. rewrite rcompose_fst; cbn [fst snd].
        change (tau (2 * fst z) 1) with (2 * fst z). ring.
    - split; [ exact IH2 | ].
      rewrite CrystallographicRestriction.tau_rec. rewrite <- IH1, <- IH2.
      change (circ_pow z (S (S n))) with (rcompose z (rcompose z (circ_pow z n))).
      rewrite (rcompose_twice_fst z (circ_pow z n) Hz).
      change (rcompose z (circ_pow z n)) with (circ_pow z (S n)). ring. }
  intro n. exact (proj1 (H n)).
Qed.

(* ★ элемент конечного порядка в SO(2,Q) — одна из четырёх точек *)
Theorem SO2Q_finite_order_points : forall z : Q * Q, unit2 z ->
  (exists n : nat, (1 <= n)%nat /\ peq (circ_pow z n) (1, 0)) ->
  peq z (1, 0) \/ peq z (- (1), 0) \/ peq z (0, 1) \/ peq z (0, - (1)).
Proof.
  intros [x y] Hz [n [Hn [E _]]]. cbn [fst] in E.
  pose proof (circ_pow_tau (x, y) Hz n) as HT. rewrite E in HT. cbn [fst] in HT.
  assert (HC : exists m : nat, (1 <= m)%nat /\ tau (2 * x) m == 2).
  { exists n. split; [ exact Hn | rewrite <- HT; ring ]. }
  pose proof (CrystallographicOrders.closing_trace_values (2 * x) HC) as HV.
  unfold unit2 in Hz; cbn [fst snd] in Hz. unfold peq; cbn [fst snd].
  destruct HV as [V | [V | [V | [V | V]]]].
  - (* 2x = -2 *)
    right; left. assert (Ex : x == - (1)) by lra. split; [ exact Ex | ].
    apply sq_zero. rewrite Ex in Hz. lra.
  - (* 2x = -1: y^2 = 3/4 *)
    exfalso. assert (Ex : x == - (1#2)) by lra. rewrite Ex in Hz.
    apply (no_rational_sqrt3 (2 * y)).
    assert (E3 : (2*y) * (2*y) == 4 * (- (1#2) * - (1#2) + y*y) - 1) by ring.
    rewrite E3, Hz. ring.
  - (* 2x = 0 *)
    assert (Ex : x == 0) by lra. rewrite Ex in Hz.
    assert (Hy : y * y == 1) by lra.
    destruct (proj1 (unit_one_is_pm1 y) Hy) as [Y | Y].
    + right; right; left. split; assumption.
    + right; right; right. split; assumption.
  - (* 2x = 1 *)
    exfalso. assert (Ex : x == 1#2) by lra. rewrite Ex in Hz.
    apply (no_rational_sqrt3 (2 * y)).
    assert (E3 : (2*y) * (2*y) == 4 * ((1#2) * (1#2) + y*y) - 1) by ring.
    rewrite E3, Hz. ring.
  - (* 2x = 2 *)
    left. assert (Ex : x == 1) by lra. split; [ exact Ex | ].
    apply sq_zero. rewrite Ex in Hz. lra.
Qed.

(* порядок точки: первый номер возврата к единице *)
Definition rorder (z : Q * Q) (n : nat) : Prop :=
  (1 <= n)%nat /\ peq (circ_pow z n) (1, 0)
  /\ forall k : nat, (1 <= k)%nat -> (k < n)%nat -> ~ peq (circ_pow z k) (1, 0).

Lemma rorder_compat : forall z z' n, peq z z' -> rorder z n -> rorder z' n.
Proof.
  intros z z' n E (Hn & Hc & Hmin). split; [ exact Hn | split ].
  - apply (peq_trans _ (circ_pow z n)); [ apply circ_pow_compat; apply peq_sym; exact E | exact Hc ].
  - intros k H1 H2 Hk. apply (Hmin k H1 H2).
    apply (peq_trans _ (circ_pow z' k)); [ apply circ_pow_compat; exact E | exact Hk ].
Qed.

Local Ltac not_one :=
  let HH := fresh "HH" in
  intros [HH _] || intros [_ HH]; vm_compute in HH; discriminate HH.

Lemma rorder_one : rorder (1, 0) 1.
Proof. split; [ lia | split; [ split; vm_compute; reflexivity | intros k H1 H2; lia ] ]. Qed.

Lemma rorder_minus_one : rorder (- (1), 0) 2.
Proof.
  split; [ lia | split; [ split; vm_compute; reflexivity | ] ].
  intros k H1 H2. assert (k = 1%nat) by lia. subst k.
  intros [HH _]. vm_compute in HH. discriminate HH.
Qed.

Lemma rorder_i : rorder (0, 1) 4.
Proof.
  split; [ lia | split; [ split; vm_compute; reflexivity | ] ].
  intros k H1 H2.
  assert (Hk : (k = 1 \/ k = 2 \/ k = 3)%nat) by lia.
  destruct Hk as [-> | [-> | ->]]; intros [HH _]; vm_compute in HH; discriminate HH.
Qed.

Lemma rorder_minus_i : rorder (0, - (1)) 4.
Proof.
  split; [ lia | split; [ split; vm_compute; reflexivity | ] ].
  intros k H1 H2.
  assert (Hk : (k = 1 \/ k = 2 \/ k = 3)%nat) by lia.
  destruct Hk as [-> | [-> | ->]]; intros [HH _]; vm_compute in HH; discriminate HH.
Qed.

Lemma rorder_unique : forall z n m, rorder z n -> rorder z m -> n = m.
Proof.
  intros z n m (Hn & Hc & Hmin) (Hm & Hc' & Hmin').
  destruct (lt_eq_lt_dec n m) as [[L | E] | L]; [ | exact E | ].
  - exfalso. exact (Hmin' n Hn L Hc).
  - exfalso. exact (Hmin m Hm L Hc').
Qed.

(* ★ ПОРЯДОК ЭЛЕМЕНТА ГРУППЫ SO(2,Q) — РОВНО 1, 2 ИЛИ 4 *)
Theorem SO2Q_orders_exactly : forall n : nat,
  (exists z : Q * Q, unit2 z /\ rorder z n) <-> (n = 1 \/ n = 2 \/ n = 4)%nat.
Proof.
  intro n. split.
  - intros [z [Hz Ho]]. pose proof Ho as (Hn & Hc & _).
    destruct (SO2Q_finite_order_points z Hz (ex_intro _ n (conj Hn Hc)))
      as [E | [E | [E | E]]].
    + left. apply (rorder_unique (1, 0)); [ | exact rorder_one ].
      apply (rorder_compat z); assumption.
    + right; left. apply (rorder_unique (- (1), 0)); [ | exact rorder_minus_one ].
      apply (rorder_compat z); assumption.
    + right; right. apply (rorder_unique (0, 1)); [ | exact rorder_i ].
      apply (rorder_compat z); assumption.
    + right; right. apply (rorder_unique (0, - (1))); [ | exact rorder_minus_i ].
      apply (rorder_compat z); assumption.
  - intros [-> | [-> | ->]].
    + exists (1, 0). split; [ exact unit2_one | exact rorder_one ].
    + exists (- (1), 0). split; [ unfold unit2; vm_compute; reflexivity | exact rorder_minus_one ].
    + exists (0, 1). split; [ unfold unit2; vm_compute; reflexivity | exact rorder_i ].
Qed.

(* порядков 3 и 6 в SO(2,Q) нет — при том, что в SO(3,Q) они есть (раздел 4) *)
Corollary SO2Q_no_order_3_6 :
  ~ (exists z : Q * Q, unit2 z /\ rorder z 3) /\ ~ (exists z : Q * Q, unit2 z /\ rorder z 6).
Proof.
  split; intro H; apply (proj1 (SO2Q_orders_exactly _)) in H; lia.
Qed.


(* --- 1.7. угловая модель CircleRotation.v (removed on 2027-01-01): поворот на p/q оборота --- *)

(* общий вид лемм rotation_third и rotation_quarter: q шагов по p/q оборота дают
   целое число p оборотов. Это равенство чисел; точки окружности в нём нет. *)
Lemma rational_angle_returns : forall (p : Z) (q : positive),
  inject_Z (Zpos q) * (p # q) == inject_Z p.
Proof.
  intros p q. unfold Qeq, Qmult, inject_Z; cbn [Qnum Qden].
  rewrite Pos.mul_1_l. ring.
Qed.

(* в группе точек четверть оборота есть: (0, 1) порядка 4 (rorder_i);
   трети оборота нет: порядка 3 в SO(2,Q) нет (SO2Q_no_order_3_6). *)
Theorem turn_fractions_in_SO2Q :
  rorder (0, 1) 4
  /\ ~ (exists z : Q * Q, unit2 z /\ rorder z 3)
  /\ ~ (exists y : Q, (- (1#2)) * (- (1#2)) + y*y == 1).
Proof.
  split; [ exact rorder_i | ].
  split; [ exact (proj1 SO2Q_no_order_3_6) | exact no_rational_point_at_120 ].
Qed.

(* ===================================================================== *)
(*  2. Единичные кватернионы как группа (стр. 60–73 главы; сноска 3)       *)
(* ===================================================================== *)

(* --- 2.1. запись Group для единичных элементов записи SU2Group.Quaternion --- *)

Lemma su2_qmul_compat : forall p p' q q' : SU2Group.Quaternion,
  SU2Group.qeq p p' -> SU2Group.qeq q q' ->
  SU2Group.qeq (SU2Group.qmul p q) (SU2Group.qmul p' q').
Proof.
  intros p p' q q' [E0 [E1 [E2 E3]]] [F0 [F1 [F2 F3]]].
  unfold SU2Group.qeq, SU2Group.qmul;
    cbn [SU2Group.q0 SU2Group.q1 SU2Group.q2 SU2Group.q3].
  split4; rewrite E0, E1, E2, E3, F0, F1, F2, F3; reflexivity.
Qed.

Lemma su2_qconj_compat : forall q q' : SU2Group.Quaternion,
  SU2Group.qeq q q' -> SU2Group.qeq (SU2Group.qconj q) (SU2Group.qconj q').
Proof.
  intros q q' [E0 [E1 [E2 E3]]].
  unfold SU2Group.qeq, SU2Group.qconj;
    cbn [SU2Group.q0 SU2Group.q1 SU2Group.q2 SU2Group.q3].
  split4; rewrite ?E0, ?E1, ?E2, ?E3; reflexivity.
Qed.

(* обратный единичного кватерниона — сопряжённый: этой леммы в SU2Group.v нет *)
Lemma su2_inv_l : forall q : SU2Group.Quaternion, SU2Group.is_unit q ->
  SU2Group.qeq (SU2Group.qmul (SU2Group.qconj q) q) SU2Group.qid.
Proof.
  intros q Hq.
  apply (SU2Group.qeq_trans _ (SU2Group.mkQ4 (SU2Group.qnorm_sq q) 0 0 0)).
  - apply SU2Group.qmul_conj_l.
  - unfold SU2Group.is_unit in Hq. unfold SU2Group.qeq, SU2Group.qid;
      cbn [SU2Group.q0 SU2Group.q1 SU2Group.q2 SU2Group.q3].
    split4; [ exact Hq | reflexivity | reflexivity | reflexivity ].
Qed.

Definition SU2pt : Type := { q : SU2Group.Quaternion | SU2Group.is_unit q }.

Definition su2_eq (a b : SU2pt) : Prop := SU2Group.qeq (proj1_sig a) (proj1_sig b).

Definition su2_op (a b : SU2pt) : SU2pt :=
  exist _ (SU2Group.qmul (proj1_sig a) (proj1_sig b))
          (SU2Group.unit_closed _ _ (proj2_sig a) (proj2_sig b)).

Definition su2_id : SU2pt := exist _ SU2Group.qid SU2Group.qid_is_unit.

Definition su2_inv (a : SU2pt) : SU2pt :=
  exist _ (SU2Group.qconj (proj1_sig a)) (SU2Group.qconj_is_unit _ (proj2_sig a)).

(* ★ «запись с аксиомами группы»: единичные кватернионы — экземпляр записи Group *)
Definition SU2_Group : Group :=
  mkGroup SU2pt su2_eq su2_op su2_id su2_inv
    (fun a => SU2Group.qeq_refl _)
    (fun a b => SU2Group.qeq_sym _ _)
    (fun a b c => SU2Group.qeq_trans _ _ _)
    (fun a a' b b' => su2_qmul_compat _ _ _ _)
    (fun a a' => su2_qconj_compat _ _)
    (fun a b c => SU2Group.qmul_assoc _ _ _)
    (fun a => SU2Group.qmul_id_l _)
    (fun a => su2_inv_l _ (proj2_sig a)).

Lemma su2_qi_unit : SU2Group.is_unit SU2Group.qi.
Proof. unfold SU2Group.is_unit. vm_compute. reflexivity. Qed.

Lemma su2_qj_unit : SU2Group.is_unit SU2Group.qj.
Proof. unfold SU2Group.is_unit. vm_compute. reflexivity. Qed.

Theorem SU2_Group_not_commutative :
  exists a b : g_carrier SU2_Group,
    ~ g_eq SU2_Group (g_op SU2_Group a b) (g_op SU2_Group b a).
Proof.
  exists (exist _ SU2Group.qi su2_qi_unit), (exist _ SU2Group.qj su2_qj_unit).
  intros [_ [_ [_ E]]]. vm_compute in E. discriminate E.
Qed.

(* --- 2.2. три записи кватернионов — одно и то же умножение и одна норма --- *)

Definition toH (q : SU2Group.Quaternion) : H :=
  mkH (SU2Group.q0 q) (SU2Group.q1 q) (SU2Group.q2 q) (SU2Group.q3 q).

Theorem quaternion_records_agree : forall p q : SU2Group.Quaternion,
  Heq (toH (SU2Group.qmul p q)) (Hmul (toH p) (toH q))
  /\ Heq (toH (SU2Group.qconj q)) (Hconj (toH q))
  /\ Hnorm2 (toH q) == SU2Group.qnorm_sq q
  /\ RationalQuaternions.qnorm4 (SU2Group.q0 q) (SU2Group.q1 q) (SU2Group.q2 q) (SU2Group.q3 q)
     == SU2Group.qnorm_sq q
  /\ (SU2Group.is_unit q <-> Hunit (toH q)).
Proof.
  intros [a0 a1 a2 a3] [b0 b1 b2 b3].
  unfold toH, Heq, Hmul, Hconj, Hnorm2, Hunit, SU2Group.qmul, SU2Group.qconj, SU2Group.qnorm_sq,
    SU2Group.is_unit, RationalQuaternions.qnorm4;
    cbn [hw hx hy hz SU2Group.q0 SU2Group.q1 SU2Group.q2 SU2Group.q3].
  split; [ split4; reflexivity | ].
  split; [ split4; reflexivity | ].
  split; [ reflexivity | ].
  split; [ reflexivity | ].
  split; intro E; exact E.
Qed.

(* ===================================================================== *)
(*  3. Сопряжение как матрица; двойное накрытие (стр. 75–89; сноски 4–6)   *)
(* ===================================================================== *)

(* --- 3.1. матрицы 3×3: равенство Meq как отношение, согласованность --- *)

Lemma Meq_refl : forall A : M3, Meq A A.
Proof. intro A. unfold Meq. split9; reflexivity. Qed.

Lemma Meq_sym : forall A B : M3, Meq A B -> Meq B A.
Proof.
  intros A B (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9). unfold Meq.
  split9; symmetry; assumption.
Qed.

Lemma Meq_trans : forall A B C : M3, Meq A B -> Meq B C -> Meq A C.
Proof.
  intros A B C (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9)
               (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9). unfold Meq.
  split9; (eapply Qeq_trans; eassumption).
Qed.

#[local] Instance Meq_Equiv : Equivalence Meq.
Proof. split; [ exact Meq_refl | exact Meq_sym | exact Meq_trans ]. Qed.

Local Ltac mcbn := cbn [a11 a12 a13 a21 a22 a23 a31 a32 a33].

Lemma Mmul_compat : forall A A' B B' : M3,
  Meq A A' -> Meq B B' -> Meq (Mmul A B) (Mmul A' B').
Proof.
  intros A A' B B' (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9)
                   (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
  unfold Meq, Mmul; mcbn.
  split9;
    rewrite ?E1, ?E2, ?E3, ?E4, ?E5, ?E6, ?E7, ?E8, ?E9,
            ?F1, ?F2, ?F3, ?F4, ?F5, ?F6, ?F7, ?F8, ?F9; reflexivity.
Qed.

#[local] Instance Mmul_Proper : Proper (Meq ==> Meq ==> Meq) Mmul.
Proof. intros A A' HA B B' HB. apply Mmul_compat; assumption. Qed.

Lemma Mtrans_compat : forall A A' : M3, Meq A A' -> Meq (Mtrans A) (Mtrans A').
Proof.
  intros A A' (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9). unfold Meq, Mtrans; mcbn.
  split9; assumption.
Qed.

#[local] Instance Mtrans_Proper : Proper (Meq ==> Meq) Mtrans.
Proof. intros A A' HA. apply Mtrans_compat; assumption. Qed.

Lemma Mdet_compat : forall A A' : M3, Meq A A' -> Mdet A == Mdet A'.
Proof.
  intros A A' (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9). unfold Mdet.
  rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9. reflexivity.
Qed.

Definition Mtr (A : M3) : Q := a11 A + a22 A + a33 A.

Lemma Mtr_compat : forall A A' : M3, Meq A A' -> Mtr A == Mtr A'.
Proof.
  intros A A' (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9). unfold Mtr.
  rewrite E1, E5, E9. reflexivity.
Qed.

Lemma Mmul_assoc : forall A B C : M3, Meq (Mmul (Mmul A B) C) (Mmul A (Mmul B C)).
Proof. intros A B C. unfold Meq, Mmul; mcbn. split9; ring. Qed.

Lemma Mmul_id_l : forall A : M3, Meq (Mmul Mid A) A.
Proof. intro A. unfold Meq, Mmul, Mid; mcbn. split9; ring. Qed.

Lemma Mmul_id_r : forall A : M3, Meq (Mmul A Mid) A.
Proof. intro A. unfold Meq, Mmul, Mid; mcbn. split9; ring. Qed.

Lemma Mtrans_mul : forall A B : M3, Meq (Mtrans (Mmul A B)) (Mmul (Mtrans B) (Mtrans A)).
Proof. intros A B. unfold Meq, Mmul, Mtrans; mcbn. split9; ring. Qed.

Lemma Mtrans_invol : forall A : M3, Meq (Mtrans (Mtrans A)) A.
Proof. intro A. unfold Meq, Mtrans; mcbn. split9; reflexivity. Qed.

Lemma Mdet_mul : forall A B : M3, Mdet (Mmul A B) == Mdet A * Mdet B.
Proof. intros A B. unfold Mdet, Mmul; mcbn. ring. Qed.

Lemma Mdet_trans : forall A : M3, Mdet (Mtrans A) == Mdet A.
Proof. intro A. unfold Mdet, Mtrans; mcbn. ring. Qed.

Definition M3scale (c : Q) (A : M3) : M3 :=
  mkM3 (c * a11 A) (c * a12 A) (c * a13 A)
       (c * a21 A) (c * a22 A) (c * a23 A)
       (c * a31 A) (c * a32 A) (c * a33 A).

Lemma M3scale_one : forall (c : Q) (A : M3), c == 1 -> Meq (M3scale c A) A.
Proof. intros c A Hc. unfold Meq, M3scale; mcbn. split9; rewrite Hc; ring. Qed.

(* присоединённая матрица: A · adj A = det A · I *)
Definition Madj (A : M3) : M3 :=
  mkM3 (a22 A*a33 A - a23 A*a32 A) (a13 A*a32 A - a12 A*a33 A) (a12 A*a23 A - a13 A*a22 A)
       (a23 A*a31 A - a21 A*a33 A) (a11 A*a33 A - a13 A*a31 A) (a13 A*a21 A - a11 A*a23 A)
       (a21 A*a32 A - a22 A*a31 A) (a12 A*a31 A - a11 A*a32 A) (a11 A*a22 A - a12 A*a21 A).

Lemma Mmul_adj_r : forall A : M3, Meq (Mmul A (Madj A)) (M3scale (Mdet A) Mid).
Proof. intro A. unfold Meq, Mmul, Madj, M3scale, Mdet, Mid; mcbn. split9; ring. Qed.

(* --- 3.2. SO(3,Q) как группа --- *)

Definition SO3Q (A : M3) : Prop := orthogonal A /\ Mdet A == 1.

Lemma SO3Q_id : SO3Q Mid.
Proof.
  split; [ unfold orthogonal, Meq; split9; vm_compute; reflexivity | vm_compute; reflexivity ].
Qed.

Lemma SO3Q_mul_closed : forall A B : M3, SO3Q A -> SO3Q B -> SO3Q (Mmul A B).
Proof.
  intros A B [HA DA] [HB DB]. unfold orthogonal in HA, HB. split.
  - unfold orthogonal. rewrite Mtrans_mul. rewrite Mmul_assoc. rewrite <- (Mmul_assoc (Mtrans A) A B).
    rewrite HA. rewrite Mmul_id_l. exact HB.
  - rewrite Mdet_mul, DA, DB. ring.
Qed.

(* для матрицы из SO(3,Q) транспонированная есть присоединённая и двусторонний обратный *)
Lemma SO3Q_adj : forall A : M3, SO3Q A ->
  Meq (Mtrans A) (Madj A) /\ Meq (Mmul A (Mtrans A)) Mid.
Proof.
  intros A [HO HD]. unfold orthogonal in HO.
  assert (E : Meq (Mmul A (Madj A)) Mid).
  { apply (Meq_trans _ (M3scale (Mdet A) Mid)); [ apply Mmul_adj_r | apply M3scale_one; exact HD ]. }
  assert (T : Meq (Mtrans A) (Madj A)).
  { apply (Meq_trans _ (Mmul (Mtrans A) (Mmul A (Madj A)))).
    - rewrite E. apply Meq_sym. apply Mmul_id_r.
    - rewrite <- Mmul_assoc. rewrite HO. apply Mmul_id_l. }
  split; [ exact T | ]. rewrite T. exact E.
Qed.

Lemma SO3Q_transpose : forall A : M3, SO3Q A -> SO3Q (Mtrans A).
Proof.
  intros A HA. destruct (SO3Q_adj A HA) as [_ HR]. destruct HA as [HO HD]. split.
  - unfold orthogonal. rewrite Mtrans_invol. exact HR.
  - rewrite Mdet_trans. exact HD.
Qed.

Definition SO3pt : Type := { A : M3 | SO3Q A }.

(* ★ SO(3,Q) — группа: экземпляр записи Group *)
Definition SO3Q_Group : Group :=
  mkGroup SO3pt
    (fun a b => Meq (proj1_sig a) (proj1_sig b))
    (fun a b => exist _ (Mmul (proj1_sig a) (proj1_sig b))
                        (SO3Q_mul_closed _ _ (proj2_sig a) (proj2_sig b)))
    (exist _ Mid SO3Q_id)
    (fun a => exist _ (Mtrans (proj1_sig a)) (SO3Q_transpose _ (proj2_sig a)))
    (fun a => Meq_refl _)
    (fun a b => Meq_sym _ _)
    (fun a b c => Meq_trans _ _ _)
    (fun a a' b b' => Mmul_compat _ _ _ _)
    (fun a a' => Mtrans_compat _ _)
    (fun a b c => Mmul_assoc _ _ _)
    (fun a => Mmul_id_l _)
    (fun a => proj1 (proj2_sig a)).

(* --- 3.3. отображение Rq: кватернион -> матрица его сопряжения --- *)

Definition Rq (q : H) : M3 :=
  mkM3 (hw q*hw q + hx q*hx q - hy q*hy q - hz q*hz q)
       (2 * (hx q*hy q - hw q*hz q))
       (2 * (hx q*hz q + hw q*hy q))
       (2 * (hx q*hy q + hw q*hz q))
       (hw q*hw q - hx q*hx q + hy q*hy q - hz q*hz q)
       (2 * (hy q*hz q - hw q*hx q))
       (2 * (hx q*hz q - hw q*hy q))
       (2 * (hy q*hz q + hw q*hx q))
       (hw q*hw q - hx q*hx q - hy q*hy q + hz q*hz q).

(* вектор A·(x, y, z) как чистый кватернион *)
Definition Mvec (A : M3) (x y z : Q) : H :=
  pureH (a11 A*x + a12 A*y + a13 A*z) (a21 A*x + a22 A*y + a23 A*z)
        (a31 A*x + a32 A*y + a33 A*z).

Local Ltac hcbn := cbn [hw hx hy hz a11 a12 a13 a21 a22 a23 a31 a32 a33].

(* ★ сопряжение q v q̄ на векторах есть умножение на матрицу Rq q (для всякого q) *)
Theorem conjugation_is_matrix : forall (q : H) (x y z : Q),
  Heq (conjugate_action q (pureH x y z)) (Mvec (Rq q) x y z).
Proof.
  intros [w a b c] x y z.
  unfold Heq, conjugate_action, Mvec, Rq, pureH, Hmul, Hconj; hcbn. split4; ring.
Qed.

(* Rq(q)ᵀ · Rq(q) = |q|⁴ · I  и  det Rq(q) = |q|⁶ — для всякого q *)
Theorem Rq_gram : forall q : H,
  Meq (Mmul (Mtrans (Rq q)) (Rq q)) (M3scale (Hnorm2 q * Hnorm2 q) Mid).
Proof.
  intros [w a b c]. unfold Meq, Mmul, Mtrans, Rq, M3scale, Mid, Hnorm2; hcbn. split9; ring.
Qed.

Theorem Rq_det : forall q : H, Mdet (Rq q) == Hnorm2 q * Hnorm2 q * Hnorm2 q.
Proof. intros [w a b c]. unfold Mdet, Rq, Hnorm2; hcbn. ring. Qed.

(* ★ при единичном q матрица Rq q лежит в SO(3,Q): ортогональна И с определителем 1 *)
Theorem Rq_SO3Q : forall q : H, Hunit q -> SO3Q (Rq q).
Proof.
  intros q Hq. unfold Hunit in Hq. split.
  - unfold orthogonal. apply (Meq_trans _ (M3scale (Hnorm2 q * Hnorm2 q) Mid)).
    + apply Rq_gram.
    + apply M3scale_one. rewrite Hq. ring.
  - rewrite Rq_det, Hq. ring.
Qed.

(* ★ гомоморфизм: Rq (p q) = Rq p · Rq q *)
Theorem Rq_mul : forall p q : H, Meq (Rq (Hmul p q)) (Mmul (Rq p) (Rq q)).
Proof.
  intros [w a b c] [w' a' b' c']. unfold Meq, Mmul, Rq, Hmul; hcbn. split9; ring.
Qed.

Theorem Rq_one : Meq (Rq Hone) Mid.
Proof. unfold Meq. split9; vm_compute; reflexivity. Qed.

(* q и -q дают одну матрицу *)
Theorem Rq_neg : forall q : H, Meq (Rq (Hneg q)) (Rq q).
Proof. intros [w a b c]. unfold Meq, Rq, Hneg; hcbn. split9; ring. Qed.

Theorem Rq_conj : forall q : H, Meq (Rq (Hconj q)) (Mtrans (Rq q)).
Proof. intros [w a b c]. unfold Meq, Rq, Hconj, Mtrans; hcbn. split9; ring. Qed.

Lemma Rq_compat : forall p q : H, Heq p q -> Meq (Rq p) (Rq q).
Proof.
  intros p q [E1 [E2 [E3 E4]]]. unfold Meq, Rq; mcbn.
  split9; rewrite ?E1, ?E2, ?E3, ?E4; reflexivity.
Qed.

Lemma Hmul_compat : forall a a' b b' : H, Heq a a' -> Heq b b' -> Heq (Hmul a b) (Hmul a' b').
Proof.
  intros a a' b b' [E1 [E2 [E3 E4]]] [F1 [F2 [F3 F4]]]. unfold Heq, Hmul; cbn [hw hx hy hz].
  split4; rewrite E1, E2, E3, E4, F1, F2, F3, F4; reflexivity.
Qed.

(* ★ ядро: единичный q с тождественным поворотом есть 1 или -1 *)
Theorem Rq_kernel : forall q : H, Hunit q -> Meq (Rq q) Mid ->
  Heq q Hone \/ Heq q (Hneg Hone).
Proof.
  intros [w a b c] Hq (E11 & _ & _ & _ & E22 & _ & _ & _ & E33).
  unfold Hunit, Hnorm2 in Hq. unfold Rq, Mid in *. cbn [hw hx hy hz a11 a12 a13 a21 a22 a23 a31 a32 a33] in *.
  pose proof (ntu_sq_nonneg a) as Na. pose proof (ntu_sq_nonneg b) as Nb.
  pose proof (ntu_sq_nonneg c) as Nc.
  assert (Ha : a == 0) by (apply sq_zero; lra).
  assert (Hb : b == 0) by (apply sq_zero; lra).
  assert (Hc : c == 0) by (apply sq_zero; lra).
  assert (Hw : w * w == 1) by lra.
  destruct (proj1 (unit_one_is_pm1 w) Hw) as [W | W]; [ left | right ];
    unfold Heq, Hone, Hneg; cbn [hw hx hy hz]; split4; lra.
Qed.

(* ★ слой: два единичных кватерниона дают одну матрицу только при p = q или p = -q *)
Theorem Rq_fibre : forall p q : H, Hunit p -> Hunit q -> Meq (Rq p) (Rq q) ->
  Heq p q \/ Heq p (Hneg q).
Proof.
  intros p q Hp Hq HM.
  destruct unit_quaternions_form_group as (Hcl & Has & _ & H1l & H1r & Hinv).
  destruct (Hinv q Hq) as (Hcq & Hr & Hl).
  set (r := Hmul (Hconj q) p).
  assert (Hru : Hunit r) by (apply Hcl; assumption).
  assert (HR : Meq (Rq r) Mid).
  { apply (Meq_trans _ (Mmul (Rq (Hconj q)) (Rq p))); [ apply Rq_mul | ].
    rewrite HM.
    apply (Meq_trans _ (Rq (Hmul (Hconj q) q))); [ apply Meq_sym; apply Rq_mul | ].
    apply (Meq_trans _ (Rq Hone)); [ apply Rq_compat; exact Hl | apply Rq_one ]. }
  (* p = q · r *)
  assert (Hpr : Heq p (Hmul q r)).
  { unfold r. apply Heq_sym.
    apply (Heq_trans _ (Hmul (Hmul q (Hconj q)) p)); [ apply Heq_sym; apply Has | ].
    apply (Heq_trans _ (Hmul Hone p)); [ apply Hmul_compat; [ exact Hr | apply Heq_refl ] | ].
    apply H1l. }
  destruct (Rq_kernel r Hru HR) as [E | E].
  - left. apply (Heq_trans _ (Hmul q r)); [ exact Hpr | ].
    apply (Heq_trans _ (Hmul q Hone)); [ apply Hmul_compat; [ apply Heq_refl | exact E ] | ].
    apply H1r.
  - right. apply (Heq_trans _ (Hmul q r)); [ exact Hpr | ].
    apply (Heq_trans _ (Hmul q (Hneg Hone)));
      [ apply Hmul_compat; [ apply Heq_refl | exact E ] | ].
    destruct q as [w a b c]. unfold Heq, Hmul, Hneg, Hone; cbn [hw hx hy hz]. split4; ring.
Qed.

(* --- 3.4. свидетель порядка 3: Rq qhalf есть матрица cyc --- *)

Theorem Rq_qhalf_is_cyc : Meq (Rq qhalf) cyc.
Proof. unfold Meq. split9; vm_compute; reflexivity. Qed.

(* ось (1, 1, 1) неподвижна *)
Theorem qhalf_fixes_axis : Heq (conjugate_action qhalf (pureH 1 1 1)) (pureH 1 1 1).
Proof. unfold Heq. split4; vm_compute; reflexivity. Qed.

(* сопряжение кватернионом qhalf на векторах есть умножение на cyc *)
Theorem qhalf_action_is_cyc : forall x y z : Q,
  Heq (conjugate_action qhalf (pureH x y z)) (Mvec cyc x y z).
Proof.
  intros x y z. apply (Heq_trans _ (mkH 0 z x y)).
  - apply qhalf_action_formula.
  - unfold Heq, Mvec, cyc, pureH; hcbn. split4; ring.
Qed.

(* --- 3.5. образ единичных рациональных кватернионов не есть вся SO(3,Q) --- *)

Lemma on_circle_0_1 : on_circle 0 1.
Proof. unfold on_circle. ring. Qed.

Theorem quarter_turn_in_SO3Q : SO3Q (rot_z 0 1).
Proof. split; [ apply rot_z_orthogonal | apply rot_z_det ]; exact on_circle_0_1. Qed.

(* ★ поворот на четверть оборота вокруг оси z не есть Rq q ни для какого единичного
     рационального q: потребовалось бы w² = 1/2 *)
Theorem quarter_turn_not_covered :
  ~ (exists q : H, Hunit q /\ Meq (Rq q) (rot_z 0 1)).
Proof.
  intros [[w a b c] [Hq (E11 & _ & _ & _ & _ & _ & _ & _ & E33)]].
  unfold Hunit, Hnorm2 in Hq. unfold Rq, rot_z in *. cbn [hw hx hy hz a11 a12 a13 a21 a22 a23 a31 a32 a33] in *.
  pose proof (ntu_sq_nonneg a) as Na. pose proof (ntu_sq_nonneg b) as Nb.
  apply sqrt2_not_in_Q. exists (2 * w).
  assert (E : (2*w) * (2*w) == 4 * (w*w)) by ring. rewrite E. lra.
Qed.

(* он получается из неединичного кватерниона (1, 0, 0, 1) нормы 2 *)
Theorem quarter_turn_from_nonunit :
  Hnorm2 (mkH 1 0 0 1) == 2 /\ Meq (Rq (mkH 1 0 0 1)) (M3scale 2 (rot_z 0 1)).
Proof. split; [ vm_compute; reflexivity | unfold Meq; split9; vm_compute; reflexivity ]. Qed.

(* кватернион оси z поворачивает на УДВОЕННЫЙ угол: Rq (w, 0, 0, z) = rot_z ((w, z)²) *)
Theorem Rq_axis_z_is_square : forall w z : Q, unit2 (w, z) ->
  Meq (Rq (mkH w 0 0 z))
      (rot_z (fst (rcompose (w, z) (w, z))) (snd (rcompose (w, z) (w, z)))).
Proof.
  intros w z Hu. unfold unit2 in Hu; cbn [fst snd] in Hu.
  unfold Meq, Rq, rot_z, rcompose; hcbn; cbn [fst snd].
  split9; try ring.
  apply Qeq_trans with (w*w + z*z); [ ring | exact Hu ].
Qed.

(* --- 3.6. rot_z — инъективный гомоморфизм SO(2,Q) -> SO(3,Q) --- *)

Theorem rot_z_SO3Q : forall z : Q * Q, unit2 z -> SO3Q (rot_z (fst z) (snd z)).
Proof.
  intros z Hz. split; [ apply rot_z_orthogonal | apply rot_z_det ]; exact Hz.
Qed.

Theorem rot_z_mul : forall z w : Q * Q,
  Meq (Mmul (rot_z (fst z) (snd z)) (rot_z (fst w) (snd w)))
      (rot_z (fst (rcompose z w)) (snd (rcompose z w))).
Proof.
  intros z w. rc_simp. unfold Meq, Mmul, rot_z; mcbn. split9; ring.
Qed.

Theorem rot_z_injective : forall c s c' s' : Q,
  Meq (rot_z c s) (rot_z c' s') -> c == c' /\ s == s'.
Proof.
  intros c s c' s' (E11 & _ & _ & E21 & _). unfold rot_z in *; cbn [a11 a12 a13 a21 a22 a23 a31 a32 a33] in *.
  split; assumption.
Qed.

(* --- 3.7. связь с главой 12.4: числитель Кэли есть матрица сопряжения
       неединичным кватернионом (1, x, y, z) --- *)

(* geometry/CayleySO3.v объявляет свою запись матриц, поэтому сравнение поэлементное *)
Theorem cayley_numerator_is_Rq : forall x y z : Q,
  CayleySO3.a11 (CayleySO3.cay_num x y z) == a11 (Rq (mkH 1 x y z))
  /\ CayleySO3.a12 (CayleySO3.cay_num x y z) == a12 (Rq (mkH 1 x y z))
  /\ CayleySO3.a13 (CayleySO3.cay_num x y z) == a13 (Rq (mkH 1 x y z))
  /\ CayleySO3.a21 (CayleySO3.cay_num x y z) == a21 (Rq (mkH 1 x y z))
  /\ CayleySO3.a22 (CayleySO3.cay_num x y z) == a22 (Rq (mkH 1 x y z))
  /\ CayleySO3.a23 (CayleySO3.cay_num x y z) == a23 (Rq (mkH 1 x y z))
  /\ CayleySO3.a31 (CayleySO3.cay_num x y z) == a31 (Rq (mkH 1 x y z))
  /\ CayleySO3.a32 (CayleySO3.cay_num x y z) == a32 (Rq (mkH 1 x y z))
  /\ CayleySO3.a33 (CayleySO3.cay_num x y z) == a33 (Rq (mkH 1 x y z)).
Proof.
  intros x y z. unfold CayleySO3.cay_num, Rq.
  cbn [CayleySO3.a11 CayleySO3.a12 CayleySO3.a13 CayleySO3.a21 CayleySO3.a22 CayleySO3.a23
       CayleySO3.a31 CayleySO3.a32 CayleySO3.a33
       a11 a12 a13 a21 a22 a23 a31 a32 a33 hw hx hy hz].
  split9; ring.
Qed.

(* ===================================================================== *)
(*  4. Порядок рационального поворота в SO(3,Q) (стр. 91–119; сноска 8)    *)
(* ===================================================================== *)

Fixpoint Mpow (A : M3) (n : nat) : M3 :=
  match n with O => Mid | S k => Mmul A (Mpow A k) end.

Lemma SO3Q_pow : forall A : M3, SO3Q A -> forall k : nat, SO3Q (Mpow A k).
Proof.
  intros A HA k. induction k as [ | k IH ]; cbn [Mpow].
  - exact SO3Q_id.
  - apply SO3Q_mul_closed; assumption.
Qed.

(* второй коэффициент характеристического многочлена: сумма главных миноров *)
Definition Mc2 (A : M3) : Q :=
  (a11 A*a22 A - a12 A*a21 A) + (a11 A*a33 A - a13 A*a31 A) + (a22 A*a33 A - a23 A*a32 A).

(* Кэли–Гамильтон под следом: tr(A³P) = tr A · tr(A²P) − c2 · tr(AP) + det A · tr P *)
Lemma tr_cayley_hamilton : forall A P : M3,
  Mtr (Mmul A (Mmul A (Mmul A P)))
  == Mtr A * Mtr (Mmul A (Mmul A P)) - Mc2 A * Mtr (Mmul A P) + Mdet A * Mtr P.
Proof. intros A P. unfold Mtr, Mc2, Mdet, Mmul; mcbn. ring. Qed.

Lemma tr_square : forall A : M3,
  Mtr (Mmul A (Mmul A Mid)) == Mtr A * Mtr A - 2 * Mc2 A.
Proof. intro A. unfold Mtr, Mc2, Mmul, Mid; mcbn. ring. Qed.

Lemma Mc2_is_tr_adj : forall A : M3, Mc2 A == Mtr (Madj A).
Proof. intro A. unfold Mc2, Mtr, Madj; mcbn. ring. Qed.

(* в SO(3,Q) второй коэффициент равен следу *)
Lemma SO3Q_c2 : forall A : M3, SO3Q A -> Mc2 A == Mtr A.
Proof.
  intros A HA. destruct (SO3Q_adj A HA) as [T _].
  rewrite Mc2_is_tr_adj. rewrite <- (Mtr_compat _ _ T). unfold Mtr, Mtrans; mcbn. reflexivity.
Qed.

Lemma SO3Q_trace_rec : forall A : M3, SO3Q A -> forall k : nat,
  Mtr (Mpow A (S (S (S k))))
  == Mtr A * Mtr (Mpow A (S (S k))) - Mtr A * Mtr (Mpow A (S k)) + Mtr (Mpow A k).
Proof.
  intros A HA k. cbn [Mpow]. rewrite tr_cayley_hamilton.
  rewrite (SO3Q_c2 A HA). rewrite (proj2 HA). ring.
Qed.

(* ★ след степени рационального поворота: tr(A^k) − 1 = tau (tr A − 1) k *)
Theorem SO3Q_trace_tau : forall A : M3, SO3Q A -> forall k : nat,
  Mtr (Mpow A k) - 1 == tau (Mtr A - 1) k.
Proof.
  intros A HA.
  assert (H : forall k,
    Mtr (Mpow A k) - 1 == tau (Mtr A - 1) k
    /\ Mtr (Mpow A (S k)) - 1 == tau (Mtr A - 1) (S k)
    /\ Mtr (Mpow A (S (S k))) - 1 == tau (Mtr A - 1) (S (S k))).
  { induction k as [ | k (IH1 & IH2 & IH3) ].
    - split3.
      + cbn [Mpow]. change (tau (Mtr A - 1) 0) with 2. unfold Mtr, Mid; mcbn. ring.
      + cbn [Mpow]. change (tau (Mtr A - 1) 1) with (Mtr A - 1).
        rewrite (Mtr_compat _ _ (Mmul_id_r A)). reflexivity.
      + cbn [Mpow]. rewrite CrystallographicRestriction.tau_rec.
        change (tau (Mtr A - 1) 1) with (Mtr A - 1). change (tau (Mtr A - 1) 0) with 2.
        rewrite tr_square, (SO3Q_c2 A HA). ring.
    - split3; [ exact IH2 | exact IH3 | ].
      assert (R : Mtr (Mpow A (S (S k))) - 1
                  == (Mtr A - 1) * (Mtr (Mpow A (S k)) - 1) - (Mtr (Mpow A k) - 1)).
      { rewrite IH3, IH2, IH1. rewrite CrystallographicRestriction.tau_rec. reflexivity. }
      rewrite (CrystallographicRestriction.tau_rec (Mtr A - 1) (S k)).
      rewrite <- IH3, <- IH2.
      rewrite (SO3Q_trace_rec A HA k).
      set (t := Mtr A) in *. set (p0 := Mtr (Mpow A k)) in *.
      set (p1 := Mtr (Mpow A (S k))) in *. set (p2 := Mtr (Mpow A (S (S k)))) in *.
      assert (R' : p0 == (t - 1) * (p1 - 1) - (p2 - 1) + 1) by lra.
      rewrite R'. ring. }
  intro k. exact (proj1 (H k)).
Qed.

(* ортогональная матрица со следом 3 есть единичная *)
Lemma SO3Q_trace3_id : forall B : M3, SO3Q B -> Mtr B == 3 -> Meq B Mid.
Proof.
  intros [b11 b12 b13 b21 b22 b23 b31 b32 b33] [HO _] HT.
  unfold orthogonal, Meq, Mmul, Mtrans, Mid in HO. unfold Mtr in HT. cbn [a11 a12 a13 a21 a22 a23 a31 a32 a33] in *.
  destruct HO as (C1 & _ & _ & _ & C2 & _ & _ & _ & C3).
  pose proof (ntu_sq_nonneg b11). pose proof (ntu_sq_nonneg b12). pose proof (ntu_sq_nonneg b13).
  pose proof (ntu_sq_nonneg b21). pose proof (ntu_sq_nonneg b22). pose proof (ntu_sq_nonneg b23).
  pose proof (ntu_sq_nonneg b31). pose proof (ntu_sq_nonneg b32). pose proof (ntu_sq_nonneg b33).
  pose proof (ntu_sq_nonneg (b11 - 1)) as S1. pose proof (ntu_sq_nonneg (b22 - 1)) as S2.
  pose proof (ntu_sq_nonneg (b33 - 1)) as S3.
  assert (S1' : (b11 - 1) * (b11 - 1) == b11*b11 - 2*b11 + 1) by ring.
  assert (S2' : (b22 - 1) * (b22 - 1) == b22*b22 - 2*b22 + 1) by ring.
  assert (S3' : (b33 - 1) * (b33 - 1) == b33*b33 - 2*b33 + 1) by ring.
  rewrite S1' in S1. rewrite S2' in S2. rewrite S3' in S3.
  assert (L1 : b11 <= 1) by lra. assert (L2 : b22 <= 1) by lra. assert (L3 : b33 <= 1) by lra.
  assert (E1 : b11 == 1) by lra. assert (E2 : b22 == 1) by lra. assert (E3 : b33 == 1) by lra.
  assert (Z1 : b21*b21 + b31*b31 == 0) by lra.
  assert (Z2 : b12*b12 + b32*b32 == 0) by lra.
  assert (Z3 : b13*b13 + b23*b23 == 0) by lra.
  destruct (sq_sum2_zero _ _ Z1) as [A21 A31].
  destruct (sq_sum2_zero _ _ Z2) as [A12 A32].
  destruct (sq_sum2_zero _ _ Z3) as [A13 A23].
  unfold Meq, Mid; mcbn. split9; assumption.
Qed.

(* порядок матрицы: первый номер возврата к единичной *)
Definition Morder (A : M3) (n : nat) : Prop :=
  (1 <= n)%nat /\ Meq (Mpow A n) Mid
  /\ forall k : nat, (1 <= k)%nat -> (k < n)%nat -> ~ Meq (Mpow A k) Mid.

Lemma SO3Q_pow_id_iff : forall A : M3, SO3Q A -> forall k : nat,
  Meq (Mpow A k) Mid <-> tau (Mtr A - 1) k == 2.
Proof.
  intros A HA k. pose proof (SO3Q_trace_tau A HA k) as E. split.
  - intro HM. rewrite <- E. rewrite (Mtr_compat _ _ HM). vm_compute. reflexivity.
  - intro HT. apply SO3Q_trace3_id; [ apply SO3Q_pow; exact HA | ]. lra.
Qed.

(* ★ порядок рационального поворота есть порядок его следа *)
Theorem SO3Q_order_is_trace_order : forall A : M3, SO3Q A -> forall n : nat,
  Morder A n <-> CrystallographicOrders.trace_order (Mtr A - 1) n.
Proof.
  intros A HA n. unfold Morder, CrystallographicOrders.trace_order. split.
  - intros (Hn & Hc & Hmin). split; [ exact Hn | split ].
    + apply (SO3Q_pow_id_iff A HA n); exact Hc.
    + intros k H1 H2 Hk. apply (Hmin k H1 H2). apply (SO3Q_pow_id_iff A HA k); exact Hk.
  - intros (Hn & Hc & Hmin). split; [ exact Hn | split ].
    + apply (SO3Q_pow_id_iff A HA n); exact Hc.
    + intros k H1 H2 Hk. apply (Hmin k H1 H2). apply (SO3Q_pow_id_iff A HA k); exact Hk.
Qed.

(* свидетели порядков 2 и 6 *)
Definition half_turn_z : M3 := mkM3 (- (1)) 0 0  0 (- (1)) 0  0 0 1.
Definition sixth_turn_111 : M3 :=
  mkM3 (2#3) (- (1#3)) (2#3)  (2#3) (2#3) (- (1#3))  (- (1#3)) (2#3) (2#3).

Local Ltac so3q_by_computation :=
  split; [ unfold orthogonal, Meq; split9; vm_compute; reflexivity | vm_compute; reflexivity ].

Lemma half_turn_z_SO3Q : SO3Q half_turn_z.
Proof. so3q_by_computation. Qed.

Lemma sixth_turn_111_SO3Q : SO3Q sixth_turn_111.
Proof. so3q_by_computation. Qed.

Lemma cyc_SO3Q : SO3Q cyc.
Proof. split; [ exact cyc_orthogonal | exact cyc_det ]. Qed.

Theorem SO3Q_orders_realized :
  Morder Mid 1 /\ Morder half_turn_z 2 /\ Morder cyc 3
  /\ Morder (rot_z 0 1) 4 /\ Morder sixth_turn_111 6.
Proof.
  destruct CrystallographicOrders.trace_order_realized as (H1 & H2 & H3 & H4 & H6).
  split; [ | split; [ | split; [ | split ] ] ].
  - apply (SO3Q_order_is_trace_order Mid SO3Q_id).
    refine (CrystallographicOrders.trace_order_compat _ _ _ _ H1). vm_compute. reflexivity.
  - apply (SO3Q_order_is_trace_order half_turn_z half_turn_z_SO3Q).
    refine (CrystallographicOrders.trace_order_compat _ _ _ _ H2). vm_compute. reflexivity.
  - apply (SO3Q_order_is_trace_order cyc cyc_SO3Q).
    refine (CrystallographicOrders.trace_order_compat _ _ _ _ H3). vm_compute. reflexivity.
  - apply (SO3Q_order_is_trace_order (rot_z 0 1) quarter_turn_in_SO3Q).
    refine (CrystallographicOrders.trace_order_compat _ _ _ _ H4). vm_compute. reflexivity.
  - apply (SO3Q_order_is_trace_order sixth_turn_111 sixth_turn_111_SO3Q).
    refine (CrystallographicOrders.trace_order_compat _ _ _ _ H6). vm_compute. reflexivity.
Qed.

(* ★ ПОРЯДОК РАЦИОНАЛЬНОГО ПОВОРОТА В SO(3,Q) — РОВНО 1, 2, 3, 4 ИЛИ 6 *)
Theorem SO3Q_orders_exactly : forall n : nat,
  (exists A : M3, SO3Q A /\ Morder A n) <-> (n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 6)%nat.
Proof.
  intro n. split.
  - intros [A [HA Ho]]. apply (SO3Q_order_is_trace_order A HA) in Ho.
    exact (CrystallographicOrders.trace_order_only _ n Ho).
  - destruct SO3Q_orders_realized as (H1 & H2 & H3 & H4 & H6).
    intros [-> | [-> | [-> | [-> | ->]]]].
    + exists Mid. split; [ exact SO3Q_id | exact H1 ].
    + exists half_turn_z. split; [ exact half_turn_z_SO3Q | exact H2 ].
    + exists cyc. split; [ exact cyc_SO3Q | exact H3 ].
    + exists (rot_z 0 1). split; [ exact quarter_turn_in_SO3Q | exact H4 ].
    + exists sixth_turn_111. split; [ exact sixth_turn_111_SO3Q | exact H6 ].
Qed.

(* пятой оси нет: рационального поворота порядка 5 в SO(3,Q) нет *)
Corollary SO3Q_no_order_5 : ~ (exists A : M3, SO3Q A /\ Morder A 5).
Proof. intro H. apply (proj1 (SO3Q_orders_exactly 5)) in H. lia. Qed.

(* поворот кватерниона qhalf имеет порядок ровно 3 как матрица *)
Corollary Rq_qhalf_order_3 : SO3Q (Rq qhalf) /\ Morder cyc 3 /\ Meq (Rq qhalf) cyc.
Proof.
  split; [ apply Rq_SO3Q; exact qhalf_unit | ].
  split; [ exact (proj1 (proj2 (proj2 SO3Q_orders_realized))) | exact Rq_qhalf_is_cyc ].
Qed.

(* свидетель порядка 6: ось (1, 1, 1) неподвижна, квадрат есть cyc;
   он получается из неединичного кватерниона (3, 1, 1, 1) нормы 12 *)
Theorem sixth_turn_111_facts :
  Heq (Mvec sixth_turn_111 1 1 1) (pureH 1 1 1)
  /\ Meq (Mmul sixth_turn_111 sixth_turn_111) cyc
  /\ Hnorm2 (mkH 3 1 1 1) == 12
  /\ Meq (Rq (mkH 3 1 1 1)) (M3scale 12 sixth_turn_111).
Proof.
  split; [ unfold Heq; split4; vm_compute; reflexivity | ].
  split; [ unfold Meq; split9; vm_compute; reflexivity | ].
  split; [ vm_compute; reflexivity | unfold Meq; split9; vm_compute; reflexivity ].
Qed.
