(** * QuadraticFieldsQ.v — The fields Q[sqrt d]: instances of the record [Field]
      for every rational non-square d (Part XI, chapter 1: "the framework is
      instantiated by concrete extensions")

    Elements: pairs (a, b) of rationals — finite data; concrete radicands
              2, 3, 6, -1 and every integer that is not a perfect square.
    Roles:    Q = role-base; d = role-radicand; (0, 1) = role-adjoined root;
              a^2 - d b^2 = role-norm; the record [Field] = role-framework that
              certifies the concrete extension.
    Rules:    (a,b)(c,e) = (ac + d be, ae + bc); the inverse of a non-zero pair
              is (a, -b) / (a^2 - d b^2); over Q equality is decidable, so the
              statements about zero hold in the positive form.

    ============ E/R/R разбор ============
      Rules (L5): правила действий над парами рациональных чисел; обратный —
                  сопряжённая пара, делённая на норму a² − d b²; норма не нуль
                  на ненулевой паре, потому что d — не квадрат рационального.
      Roles (L4): ℚ — роль-база; d — роль-подкоренное; (0, 1) — роль-корень;
                  запись [Field] — роль-каркас, удостоверяющий расширение.
      Elements  : пары рациональных чисел (L1 + P4) — конечные данные.
    ДИАГНОСТИКА P4: поле ℚ[√d] здесь не берётся готовым: оно получено
    применением общей теоремы (algebra/QuadraticExtension.v) к базе ℚ и числу d;
    всё вычислимо — обратный элемент есть явная пара рациональных чисел.

    PROVED (all closed under the global context):
      - for every rational d that is not a square, the pairs form a field:
        [QD_field d Hd : Field]; the operations and the inverse are the explicit
        formulas ([QD_formulas]);
      - every non-zero pair is invertible, in plain rational terms
        ([QD_invertible]); there are no zero divisors, in the positive form
        ([QD_integral]); the norm vanishes only at zero ([QD_norm_zero]);
      - {1, sqrt d} is a basis over Q: degree 2 ([QD_basis]); x^2 = d has no
        rational solution and has one in the extension ([QD_proper]);
      - instances: Q[sqrt 2], Q[sqrt 3], Q[sqrt 6], Q[i] ([Qsqrt2_field],
        [Qsqrt3_field], [Qsqrt6_field], [Qi_field]) and Q[sqrt n] for every
        integer n that is not a perfect square ([QsqrtZ_field]);
      - [Qsqrt2_field] is the pair model of stdlib/CliffordField.v
        ([Qsqrt2_field_is_RQ]); [Qi_field] is its Gaussian model
        ([Qi_field_is_GQ]);
      - in every built instance 0 <> 1 ([QD_nontrivial]); the record [Field]
        itself does not demand it ([Field_record_allows_one_eq_zero]).

    NOT claimed: extensions of degree other than 2 over Q; that these pair
    models are embedded in the real or complex numbers; uniqueness of the
    extension up to isomorphism.

    STATUS: 17 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: November 2026
*)

From Stdlib Require Import QArith Lqa.
From ToS Require Import stdlib.GroupTheory stdlib.RingField.
From ToS Require Import algebra.QuadraticExtension.
From ToS Require Import analysis.Sqrt2Irrational analysis.Sqrt3Irrational.
From ToS Require algebra.IndependenceQ23.
From ToS Require stdlib.GeneralSqrt.
From ToS Require stdlib.CliffordField.
Open Scope Q_scope.

(* ===================================================================== *)
(*  1. ℚ[√d] для всякого рационального неквадрата d                        *)
(* ===================================================================== *)

(* d не есть квадрат рационального числа *)
Definition Qnonsquare (d : Q) : Prop := forall r : Q, ~ r * r == d.

(* Это в точности «d — не квадрат в поле ℚ» общей теоремы. *)
Lemma Qnonsquare_fld : forall d : Q, Qnonsquare d <-> fld_nonsquare Q_field d.
Proof. intro d. split; intro H; exact H. Qed.

(* Поле ℚ[√d]: общая теорема о квадратичном расширении, применённая к ℚ. *)
Definition QD_field (d : Q) (Hd : Qnonsquare d) : Field := QuadExt Q_field d Hd.

(* Действия и обратный в ℚ[√d] — явные формулы над рациональными числами. *)
Lemma QD_formulas : forall (d : Q) (Hd : Qnonsquare d) (a b c e : Q),
  fld_add (QD_field d Hd) (a, b) (c, e) = (a + c, b + e) /\
  fld_mul (QD_field d Hd) (a, b) (c, e) = (a * c + d * (b * e), a * e + b * c) /\
  f_inv (QD_field d Hd) (a, b)
    = (a * / (a * a - d * (b * b)), - b * / (a * a - d * (b * b))).
Proof. intros. split; [ reflexivity | split; reflexivity ]. Qed.

(* Норма a² − d b² обращается в нуль только на нуле. *)
Lemma QD_norm_zero : forall d : Q, Qnonsquare d ->
  forall a b : Q, a * a - d * (b * b) == 0 -> a == 0 /\ b == 0.
Proof.
  intros d Hd a b H.
  assert (Hnn : ~ ~ (a == 0 /\ b == 0)).
  { apply (qx_form_zero Q_field d Hd a b). cbn. lra. }
  destruct (Qeq_dec a 0) as [Ha | Ha]; destruct (Qeq_dec b 0) as [Hb | Hb].
  - split; assumption.
  - exfalso. apply Hnn. intros [_ Hb']. exact (Hb Hb').
  - exfalso. apply Hnn. intros [Ha' _]. exact (Ha Ha').
  - exfalso. apply Hnn. intros [Ha' _]. exact (Ha Ha').
Qed.

(* Всякая ненулевая пара обратима — в терминах одних рациональных чисел. *)
Theorem QD_invertible : forall d : Q, Qnonsquare d ->
  forall a b : Q, ~ (a == 0 /\ b == 0) ->
  exists c e : Q, a * c + d * (b * e) == 1 /\ a * e + b * c == 0.
Proof.
  intros d Hd a b Hab.
  pose proof (f_inv_r (QD_field d Hd) (a, b) Hab) as H.
  destruct (f_inv (QD_field d Hd) (a, b)) as [c e] eqn:Ei.
  exists c, e. exact H.
Qed.

(* В ℚ[√d] нет делителей нуля (равенство рациональных чисел разрешимо). *)
Theorem QD_integral : forall (d : Q) (Hd : Qnonsquare d) (z w : Q * Q),
  qx_eq Q_field (qx_mul Q_field d z w) (qx_0 Q_field) ->
  qx_eq Q_field z (qx_0 Q_field) \/ qx_eq Q_field w (qx_0 Q_field).
Proof.
  intros d Hd [a b] w H.
  destruct (Qeq_dec a 0) as [Ha | Ha]; destruct (Qeq_dec b 0) as [Hb | Hb].
  - left. split; assumption.
  - right. apply (fld_no_zero_div (QD_field d Hd) (a, b) w H).
    intros [_ Hb']. exact (Hb Hb').
  - right. apply (fld_no_zero_div (QD_field d Hd) (a, b) w H).
    intros [Ha' _]. exact (Ha Ha').
  - right. apply (fld_no_zero_div (QD_field d Hd) (a, b) w H).
    intros [Ha' _]. exact (Ha Ha').
Qed.

(* {1, √d} — базис ℚ[√d] над ℚ: всякая пара есть a + b√d единственным образом. *)
Theorem QD_basis : forall d : Q,
  (forall z : Q * Q, qx_eq Q_field z (qx_lin Q_field d (fst z) (snd z))) /\
  (forall a b a' b' : Q,
     qx_eq Q_field (qx_lin Q_field d a b) (qx_lin Q_field d a' b') ->
     a == a' /\ b == b').
Proof. intro d. exact (qx_basis Q_field d). Qed.

(* Расширение собственное: x² = d не имеет рационального решения и имеет
   решение в ℚ[√d] — пару (0, 1). *)
Theorem QD_proper : forall d : Q, Qnonsquare d ->
  (forall r : Q, ~ r * r == d) /\
  qx_eq Q_field (qx_mul Q_field d (0, 1) (0, 1)) (d, 0).
Proof. intros d Hd. split; [ exact Hd | exact (qx_root_sq Q_field d) ]. Qed.

(* В каждом построенном поле 0 ≠ 1. *)
Lemma QD_nontrivial : forall (d : Q) (Hd : Qnonsquare d),
  ~ fld_eq (QD_field d Hd) (fld_1 (QD_field d Hd)) (fld_0 (QD_field d Hd)).
Proof. intros d Hd. exact (QuadExt_nontrivial Q_field d Hd). Qed.

(* ===================================================================== *)
(*  2. Конкретные поля                                                     *)
(* ===================================================================== *)

Definition Qsqrt2_field : Field := QD_field 2 no_rational_sqrt2.
Definition Qsqrt3_field : Field := QD_field 3 no_rational_sqrt3.
Definition Qsqrt6_field : Field := QD_field 6 IndependenceQ23.no_sq_6.

Lemma no_sq_neg1 : Qnonsquare (-(1)).
Proof. intros r H. pose proof (CliffordField.qsq_nonneg r). lra. Qed.

(* ℚ[i] — гауссовы рациональные числа *)
Definition Qi_field : Field := QD_field (-(1)) no_sq_neg1.

(* ℚ[√n] для всякого целого n, не являющегося квадратом целого числа. *)
Lemma Z_nonsquare_Q : forall n : Z,
  (forall m : Z, (m * m)%Z <> n) -> Qnonsquare (inject_Z n).
Proof.
  intros n Hn r Hr.
  apply (GeneralSqrt.not_perfect_square_irrational n Hn). exists r. exact Hr.
Qed.

Definition QsqrtZ_field (n : Z) (Hn : forall m : Z, (m * m)%Z <> n) : Field :=
  QD_field (inject_Z n) (Z_nonsquare_Q n Hn).

(* Qsqrt2_field есть та самая модель пар ℚ[√2] из stdlib/CliffordField.v. *)
Lemma Qsqrt2_field_is_RQ :
  (forall x y, fld_mul Qsqrt2_field x y = CliffordField.rmul x y) /\
  (forall x y, fld_add Qsqrt2_field x y = CliffordField.radd x y) /\
  (forall x y, fld_eq Qsqrt2_field x y <-> CliffordField.req x y).
Proof.
  split; [ intros; reflexivity | ]. split; [ intros; reflexivity | ].
  intros x y. split; intro H; exact H.
Qed.

(* Qi_field есть модель гауссовых чисел из stdlib/CliffordField.v. *)
Lemma Qi_field_is_GQ : forall x y : Q * Q,
  CliffordField.geq (fld_mul Qi_field x y) (CliffordField.gmul x y).
Proof.
  intros [a b] [c e]. unfold CliffordField.geq, CliffordField.gmul. cbn.
  split; ring.
Qed.

(* Примеры обратных: 1/√2 = √2/2;  1/(1 + √2) = −1 + √2;  1/i = −i. *)
Example inv_sqrt2 :
  fld_eq Qsqrt2_field (f_inv Qsqrt2_field (0, 1)) (0, 1 # 2).
Proof. vm_compute. split; reflexivity. Qed.

Example inv_one_plus_sqrt2 :
  fld_eq Qsqrt2_field (f_inv Qsqrt2_field (1, 1)) (- (1), 1).
Proof. vm_compute. split; reflexivity. Qed.

Example inv_i : fld_eq Qi_field (f_inv Qi_field (0, 1)) (0, - (1)).
Proof. vm_compute. split; reflexivity. Qed.

(* ===================================================================== *)
(*  3. Запись Field и условие 0 ≠ 1                                        *)
(* ===================================================================== *)

(* В записи Field условия 0 ≠ 1 нет: одноэлементная структура — её экземпляр.
   Для построенных полей оно доказано (QD_nontrivial). *)
Definition unit_group : Group :=
  mkGroup unit (fun _ _ => True) (fun _ _ => tt) tt (fun _ => tt)
          (fun _ => I) (fun _ _ _ => I) (fun _ _ _ _ _ => I)
          (fun _ _ _ _ _ _ => I) (fun _ _ _ => I)
          (fun _ _ _ => I) (fun _ => I) (fun _ => I).

Definition unit_ring : Ring :=
  mkRing unit_group (fun _ _ => tt) tt
         (fun _ _ _ _ _ _ => I) (fun _ _ _ => I) (fun _ _ => I) (fun _ => I)
         (fun _ _ _ => I).

Definition unit_field : Field :=
  mkField unit_ring (fun _ => tt) (fun _ _ _ => I) (fun _ _ => I).

Lemma Field_record_allows_one_eq_zero :
  exists F : Field, fld_eq F (fld_1 F) (fld_0 F).
Proof. exists unit_field. exact I. Qed.

(* Сводно: каркас [Field] удостоверяет конкретные квадратичные расширения. *)
Theorem quadratic_fields_over_Q :
  (forall (d : Q) (Hd : Qnonsquare d),
     (* всякий ненулевой элемент обратим *)
     (forall z : Q * Q, ~ qx_eq Q_field z (qx_0 Q_field) ->
        qx_eq Q_field (qx_mul Q_field d z (f_inv (QD_field d Hd) z)) (qx_1 Q_field)) /\
     (* 0 ≠ 1 *)
     ~ qx_eq Q_field (qx_1 Q_field) (qx_0 Q_field) /\
     (* корень из d присоединён *)
     qx_eq Q_field (qx_mul Q_field d (0, 1) (0, 1)) (d, 0)) /\
  Qnonsquare 2 /\ Qnonsquare 3 /\ Qnonsquare 6 /\ Qnonsquare (-(1)).
Proof.
  split.
  - intros d Hd. split; [ | split ].
    + intros z Hz. exact (f_inv_r (QD_field d Hd) z Hz).
    + exact (QuadExt_nontrivial Q_field d Hd).
    + exact (qx_root_sq Q_field d).
  - split; [ exact no_rational_sqrt2 | ].
    split; [ exact no_rational_sqrt3 | ].
    split; [ exact IndependenceQ23.no_sq_6 | exact no_sq_neg1 ].
Qed.
