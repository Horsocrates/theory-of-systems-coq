(** * QuadraticTower.v — A cubic equation without a rational root has no root on
      ANY floor of ANY tower of quadratic extensions of Q: the algebraic half of
      the Greek impossibilities (Part XI, chapters 2, 3 and 6)

    Elements: the floors of a tower — fields built from Q by finitely many steps
              "adjoin a square root of a non-square of the previous floor";
              elements of a floor (nested pairs of rationals); rational
              coefficients of a cubic equation.
    Roles:    Q = role-ground floor; a non-square d of a floor = role-radicand of
              the next step; the embedding of Q into a floor = role-way the
              rational coefficients are read upstairs; a cubic equation with
              rational coefficients = role-rule of rung 3; "no root on any
              floor" = role-obstruction.
    Rules:    if a + b sqrt(d) is a root of a cubic with coefficients downstairs,
              then either b = 0 and a is a root downstairs, or the third root
              -(c2 + 2 a c3) / c3 lies downstairs; hence a root upstairs gives a
              root downstairs; by induction on the height, a root on any floor
              gives a rational root.

    ============ E/R/R разбор ============
      Rules (L5): если a + b√d — корень кубического уравнения с коэффициентами
                  этажом ниже, то либо b = 0 и a — корень этажом ниже, либо там
                  лежит третий корень −(c₂ + 2a·c₃)/c₃. Значит корень на этаже
                  даёт корень этажом ниже; по высоте башни — рациональный корень.
      Roles (L4): ℚ — роль-нулевой этаж; неквадрат этажа — роль-подкоренное
                  следующего шага; вложение ℚ в этаж — роль-чтение рациональных
                  коэффициентов наверху; кубическое уравнение — роль-правило
                  яруса 3; «нет корня ни на одном этаже» — роль-препятствие.
      Elements  : этажи — конечные данные: вложенные пары рациональных чисел
                  (L1 + P4); башня конечной высоты.
    ДИАГНОСТИКА P4: «все квадратичные башни» не собраны в завершённый объект:
    башня — конечное построение, заданное индуктивно, и теорема доказана
    индукцией по её высоте. Геометрии здесь нет: что построение циркулем и
    линейкой не выводит из такой башни — классическое сведение вне формализации.

    PROVED (all closed under the global context):
      - one step, over ANY field F and any d: a cubic with coefficients in F and
        non-zero leading coefficient that has no root in F has no root among
        the pairs over F with the rule root^2 = d ([cubic_root_descends]);
      - a tower of quadratic extensions over Q, each floor a [Field], with the
        embedding of Q ([QuadTower]); the embedding is additive, sends 0 to 0,
        1 to 1, and only 0 to 0 ([tower_iota_hom]);
      - a cubic equation with rational coefficients without a rational root has
        no root on any floor of any such tower ([cubic_no_root_in_tower]);
      - no floor contains a number whose cube is 2
        ([no_cbrt2_in_quadratic_tower]); no floor contains a root of
        y^3 = 3y + 1 or of y^3 + y^2 = 2y + 1
        ([greek_cubics_no_root_in_tower]);
      - floors exist: Q[sqrt2]; Q[sqrt2][sqrt3]; Q[sqrt2][sqrt(sqrt2)] — a floor
        whose radicand is not rational ([Qsqrt2_in_tower],
        [Qsqrt2_sqrt3_in_tower], [Q4rt2_in_tower]); the positive side: the
        pentagon equation x^2 + x = 1 has no rational root and has a root on the
        first floor Q[sqrt5] ([pentagon_root_on_first_floor]);
      - in terms of the record E of GaloisQ23.v: no element of Q[sqrt2, sqrt3]
        has cube 2 ([no_cbrt2_in_E]); the theorem [cbrt2_not_in_Qsqrt2] of
        stdlib/CubicRoleLimit.v is the first floor ([cbrt2_first_floor]).

    NOT claimed: that a number constructible by ruler and compass lies in such
    a tower; that 2 cos 20 degrees and 2 cos (2 pi / 7) are roots of the two
    named equations (no trigonometry here); the multiplicativity of degrees;
    equations of degree other than 3.

    STATUS: 23 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: November 2026
*)

From Stdlib Require Import QArith Lqa Setoid Morphisms Ring Ring_theory.
From ToS Require Import stdlib.GroupTheory stdlib.RingField.
From ToS Require Import algebra.QuadraticExtension algebra.QuadraticFieldsQ.
From ToS Require Import analysis.Sqrt2Irrational.
From ToS Require Import algebra.GaloisQ23 algebra.FieldQ23.
From ToS Require algebra.IrreducibilityQ.
From ToS Require stdlib.AngleTrisection stdlib.CubicRoleLimit stdlib.CliffordField.
Open Scope Q_scope.

(* значение кубического многочлена c0 + c1·x + c2·x² + c3·x³ в поле F *)
Definition fld_cubic (F : Field) (c0 c1 c2 c3 x : fld_car F) : fld_car F :=
  fld_add F c0 (fld_mul F x (fld_add F c1 (fld_mul F x (fld_add F c2 (fld_mul F x c3))))).

(* ===================================================================== *)
(*  1. Один шаг: корень на этаже даёт корень этажом ниже                   *)
(* ===================================================================== *)

Section CubicDescent.
  Variable F : Field.

  Local Notation K := (fld_car F).
  Local Notation "x =f y" := (fld_eq F x y) (at level 70, no associativity).
  Local Notation "x +f y" := (fld_add F x y) (at level 50, left associativity).
  Local Notation "x *f y" := (fld_mul F x y) (at level 40, left associativity).
  Local Notation "-f x" := (fld_opp F x) (at level 35, right associativity).
  Local Notation zero := (fld_0 F).
  Local Notation one := (fld_1 F).

  #[local] Instance cd_eq_equiv : Equivalence (fld_eq F) := fld_sth F.
  #[local] Instance cd_add_proper :
    Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_add F) := Radd_ext (fld_ext F).
  #[local] Instance cd_mul_proper :
    Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_mul F) := Rmul_ext (fld_ext F).
  #[local] Instance cd_opp_proper :
    Proper (fld_eq F ==> fld_eq F) (fld_opp F) := Ropp_ext (fld_ext F).
  Add Ring cd_ring : (fld_rth F) (setoid (fld_sth F) (fld_ext F)).

  Variable d : K.

  (* тот же кубический многочлен на парах над F (коэффициенты — из F) *)
  Definition qx_cubic (c0 c1 c2 c3 : K) (z : K * K) : K * K :=
    qx_add F (qx_of F c0)
      (qx_mul F d z (qx_add F (qx_of F c1)
         (qx_mul F d z (qx_add F (qx_of F c2) (qx_mul F d z (qx_of F c3)))))).

  (* ШАГ БАШНИ. Кубическое уравнение с коэффициентами в поле F и ненулевым
     старшим коэффициентом, не имеющее корня в F, не имеет корня и среди пар
     a + b√d над F. Довод: если b = 0, корень a лежит в F; иначе в F лежит
     третий корень −(c₂ + 2a·c₃)/c₃. Неквадратность d не нужна. *)
  Theorem cubic_root_descends : forall c0 c1 c2 c3 : K,
    ~ c3 =f zero ->
    (forall x : K, ~ fld_cubic F c0 c1 c2 c3 x =f zero) ->
    forall z : K * K, ~ qx_eq F (qx_cubic c0 c1 c2 c3 z) (qx_0 F).
  Proof.
    intros c0 c1 c2 c3 Hc3 Hno [a b] [HP HQ].
    unfold qx_cubic, qx_add, qx_mul, qx_of, qx_0 in HP, HQ. cbn [fst snd] in HP, HQ.
    (* b не нуль: иначе a — корень в F *)
    assert (Hb : ~ b =f zero).
    { intro Hb0. apply (Hno a). unfold fld_cubic.
      rewrite Hb0 in HP. rewrite <- HP. ring. }
    (* мнимая часть: b · G = 0, значит G = 0 *)
    set (w := d *f (b *f b)).
    set (G := c1 +f (a +f a) *f c2 +f (a *f a +f a *f a +f a *f a +f w) *f c3).
    set (P := c0 +f a *f c1 +f (a *f a +f w) *f c2
              +f (a *f a *f a +f (a +f a +f a) *f w) *f c3).
    assert (HP' : P =f zero).
    { match type of HP with (?L =f _) => transitivity L end;
        [ unfold P, w; ring | exact HP ]. }
    assert (HbG : b *f G =f zero).
    { match type of HQ with (?L =f _) => transitivity L end;
        [ unfold G, w; ring | exact HQ ]. }
    pose proof (fld_no_zero_div F b G HbG Hb) as HG.
    (* третий корень r = s / c3, где s = −(c2 + 2a·c3) *)
    set (s := -f (c2 +f (a +f a) *f c3)).
    set (i := f_inv F c3).
    assert (Hinv : c3 *f i =f one) by (apply (f_inv_r F c3 Hc3)).
    apply (Hno (s *f i)).
    apply (fld_no_zero_div F c3 _); [ | exact Hc3 ].
    apply (fld_no_zero_div F c3 _); [ | exact Hc3 ].
    unfold fld_cubic.
    transitivity (c3 *f c3 *f c0 +f c3 *f (c3 *f i) *f s *f c1
                  +f (c3 *f i) *f (c3 *f i) *f s *f s *f c2
                  +f (c3 *f i) *f (c3 *f i) *f (c3 *f i) *f s *f s *f s); [ ring | ].
    rewrite Hinv.
    transitivity (c3 *f c3 *f P +f -f (c3 *f (c2 +f (a +f a +f a) *f c3) *f G));
      [ unfold P, G, s, w; ring | ].
    rewrite HP', HG. ring.
  Qed.

  (* мосты: уравнение в привычной записи даёт нуль кубического многочлена *)
  Lemma fld_cubic_rel : forall c0 c1 c2 c3 k t1 t0 x : K,
    c3 =f one -> c2 =f k -> c1 +f t1 =f zero -> c0 +f t0 =f zero ->
    x *f (x *f x) +f k *f (x *f x) =f t1 *f x +f t0 ->
    fld_cubic F c0 c1 c2 c3 x =f zero.
  Proof.
    intros c0 c1 c2 c3 k t1 t0 x H3 H2 H1 H0 H. unfold fld_cubic. rewrite H3, H2.
    transitivity ((x *f (x *f x) +f k *f (x *f x)) +f (c1 *f x +f c0)); [ ring | ].
    rewrite H.
    transitivity ((c1 +f t1) *f x +f (c0 +f t0)); [ ring | ].
    rewrite H1, H0. ring.
  Qed.

  (* x³ = t1·x + t0 (без квадратичного члена) *)
  Lemma fld_cubic_rel0 : forall c0 c1 c2 c3 t1 t0 x : K,
    c3 =f one -> c2 =f zero -> c1 +f t1 =f zero -> c0 +f t0 =f zero ->
    x *f (x *f x) =f t1 *f x +f t0 ->
    fld_cubic F c0 c1 c2 c3 x =f zero.
  Proof.
    intros c0 c1 c2 c3 t1 t0 x H3 H2 H1 H0 H.
    apply (fld_cubic_rel c0 c1 c2 c3 zero t1 t0 x H3 H2 H1 H0).
    rewrite <- H. ring.
  Qed.

  (* x³ = t0 *)
  Lemma fld_cubic_cube : forall c0 c1 c2 c3 t0 x : K,
    c3 =f one -> c2 =f zero -> c1 =f zero -> c0 +f t0 =f zero ->
    x *f (x *f x) =f t0 ->
    fld_cubic F c0 c1 c2 c3 x =f zero.
  Proof.
    intros c0 c1 c2 c3 t0 x H3 H2 H1 H0 H.
    apply (fld_cubic_rel0 c0 c1 c2 c3 zero t0 x H3 H2); [ | exact H0 | ].
    - rewrite H1. ring.
    - rewrite H. ring.
  Qed.

  (* x³ + x² = t1·x + t0 *)
  Lemma fld_cubic_rel1 : forall c0 c1 c2 c3 t1 t0 x : K,
    c3 =f one -> c2 =f one -> c1 +f t1 =f zero -> c0 +f t0 =f zero ->
    x *f (x *f x) +f x *f x =f t1 *f x +f t0 ->
    fld_cubic F c0 c1 c2 c3 x =f zero.
  Proof.
    intros c0 c1 c2 c3 t1 t0 x H3 H2 H1 H0 H.
    apply (fld_cubic_rel c0 c1 c2 c3 one t1 t0 x H3 H2 H1 H0).
    rewrite <- H. ring.
  Qed.

End CubicDescent.

(* ===================================================================== *)
(*  2. Башня квадратичных расширений над ℚ                                 *)
(* ===================================================================== *)

(* Этаж башни вместе с вложением ℚ в него. Нулевой этаж — ℚ; следующий этаж —
   квадратичное расширение предыдущего по ЛЮБОМУ его элементу d, не являющемуся
   в нём квадратом. Каждый этаж — поле (запись Field). *)
Inductive QuadTower : forall F : Field, (Q -> fld_car F) -> Prop :=
| qt_base : QuadTower Q_field (fun q => q)
| qt_step : forall (F : Field) (iota : Q -> fld_car F) (d : fld_car F)
                   (Hd : fld_nonsquare F d),
    QuadTower F iota -> QuadTower (QuadExt F d Hd) (fun q => qx_of F (iota q)).

(* Вложение ℚ в этаж аддитивно, переводит 0 в 0, 1 в 1, и в нуль — только нуль. *)
Lemma tower_iota_hom : forall (F : Field) (iota : Q -> fld_car F), QuadTower F iota ->
  (forall a b : Q, fld_eq F (iota (a + b)) (fld_add F (iota a) (iota b))) /\
  fld_eq F (iota 0) (fld_0 F) /\ fld_eq F (iota 1) (fld_1 F) /\
  (forall q : Q, fld_eq F (iota q) (fld_0 F) -> q == 0).
Proof.
  intros F iota HT.
  induction HT as [ | F iota d Hd HT [IHadd [IH0 [IH1 IHinj]]] ].
  - split; [ intros a b; apply Qeq_refl | ].
    split; [ apply Qeq_refl | ]. split; [ apply Qeq_refl | ].
    intros q H. exact H.
  - split; [ | split; [ | split ] ].
    + intros a b. split.
      * exact (IHadd a b).
      * apply (g_eq_sym (r_add_group (f_ring F))).
        apply (g_id_l (r_add_group (f_ring F))).
    + split; [ exact IH0 | apply (g_eq_refl (r_add_group (f_ring F))) ].
    + split; [ exact IH1 | apply (g_eq_refl (r_add_group (f_ring F))) ].
    + intros q [H _]. exact (IHinj q H).
Qed.

(* КУБИЧЕСКОЕ УРАВНЕНИЕ С РАЦИОНАЛЬНЫМИ КОЭФФИЦИЕНТАМИ БЕЗ РАЦИОНАЛЬНОГО КОРНЯ
   НЕ ИМЕЕТ КОРНЯ НИ НА ОДНОМ ЭТАЖЕ НИКАКОЙ КВАДРАТИЧНОЙ БАШНИ НАД ℚ. *)
Theorem cubic_no_root_in_tower :
  forall (F : Field) (iota : Q -> fld_car F), QuadTower F iota ->
  forall c0 c1 c2 c3 : Q, ~ c3 == 0 ->
  (forall r : Q, ~ c0 + r * (c1 + r * (c2 + r * c3)) == 0) ->
  forall x : fld_car F,
    ~ fld_eq F (fld_cubic F (iota c0) (iota c1) (iota c2) (iota c3) x) (fld_0 F).
Proof.
  intros F iota HT. induction HT as [ | F iota d Hd HT IH ]; intros c0 c1 c2 c3 Hc3 Hno.
  - intro x. exact (Hno x).
  - intro z.
    apply (cubic_root_descends F d (iota c0) (iota c1) (iota c2) (iota c3)).
    + intro H. apply Hc3.
      exact (proj2 (proj2 (proj2 (tower_iota_hom F iota HT))) c3 H).
    + exact (IH c0 c1 c2 c3 Hc3 Hno).
Qed.

(* ===================================================================== *)
(*  3. Три уравнения греческих задач                                       *)
(* ===================================================================== *)

Lemma Qone_nz : ~ (1 == 0).
Proof. unfold Qeq. simpl. discriminate. Qed.

(* Удвоение куба: ни на одном этаже нет числа, куб которого равен 2. *)
Theorem no_cbrt2_in_quadratic_tower :
  forall (F : Field) (iota : Q -> fld_car F), QuadTower F iota ->
  forall x : fld_car F, ~ fld_eq F (fld_mul F x (fld_mul F x x)) (iota 2).
Proof.
  intros F iota HT x H.
  destruct (tower_iota_hom F iota HT) as [Hadd [H0 [H1 _]]].
  apply (cubic_no_root_in_tower F iota HT (-(2)) 0 0 1 Qone_nz) with (x := x).
  - intros r Hr. apply (IrreducibilityQ.cbrt2_from_test r).
    assert (E : r * r * r == (-(2) + r * (0 + r * (0 + r * 1))) + 2) by ring.
    rewrite E, Hr. ring.
  - apply (fld_cubic_cube F (iota (-(2))) (iota 0) (iota 0) (iota 1) (iota 2) x H1 H0 H0).
    + apply (g_eq_trans (r_add_group (f_ring F))) with (iota (-(2) + 2)).
      * apply (g_eq_sym (r_add_group (f_ring F))). apply Hadd.
      * exact H0.
    + exact H.
Qed.

(* Трисекция угла в 60°: ни на одном этаже нет корня уравнения y³ = 3y + 1. *)
Theorem no_trisection_root_in_quadratic_tower :
  forall (F : Field) (iota : Q -> fld_car F), QuadTower F iota ->
  forall x : fld_car F,
    ~ fld_eq F (fld_mul F x (fld_mul F x x))
               (fld_add F (fld_mul F (iota 3) x) (iota 1)).
Proof.
  intros F iota HT x H.
  destruct (tower_iota_hom F iota HT) as [Hadd [H0 [H1 _]]].
  apply (cubic_no_root_in_tower F iota HT (-(1)) (-(3)) 0 1 Qone_nz) with (x := x).
  - intros r Hr. apply AngleTrisection.trisection_no_rational. exists r.
    assert (E : r * r * r == (-(1) + r * (-(3) + r * (0 + r * 1))) + (3 * r + 1)) by ring.
    rewrite E, Hr. ring.
  - apply (fld_cubic_rel0 F (iota (-(1))) (iota (-(3))) (iota 0) (iota 1) (iota 3) (iota 1) x
             H1 H0).
    + apply (g_eq_trans (r_add_group (f_ring F))) with (iota (-(3) + 3)).
      * apply (g_eq_sym (r_add_group (f_ring F))). apply Hadd.
      * exact H0.
    + apply (g_eq_trans (r_add_group (f_ring F))) with (iota (-(1) + 1)).
      * apply (g_eq_sym (r_add_group (f_ring F))). apply Hadd.
      * exact H0.
    + exact H.
Qed.

(* Правильный семиугольник: ни на одном этаже нет корня уравнения
   y³ + y² = 2y + 1. *)
Theorem no_heptagon_root_in_quadratic_tower :
  forall (F : Field) (iota : Q -> fld_car F), QuadTower F iota ->
  forall x : fld_car F,
    ~ fld_eq F (fld_add F (fld_mul F x (fld_mul F x x)) (fld_mul F x x))
               (fld_add F (fld_mul F (iota 2) x) (iota 1)).
Proof.
  intros F iota HT x H.
  destruct (tower_iota_hom F iota HT) as [Hadd [H0 [H1 _]]].
  apply (cubic_no_root_in_tower F iota HT (-(1)) (-(2)) 1 1 Qone_nz) with (x := x).
  - intros r Hr. apply AngleTrisection.heptagon_no_rational. exists r.
    assert (E : r * r * r == (-(1) + r * (-(2) + r * (1 + r * 1))) + (- (r * r) + 2 * r + 1))
      by ring.
    rewrite E, Hr. ring.
  - apply (fld_cubic_rel1 F (iota (-(1))) (iota (-(2))) (iota 1) (iota 1) (iota 2) (iota 1) x
             H1 H1).
    + apply (g_eq_trans (r_add_group (f_ring F))) with (iota (-(2) + 2)).
      * apply (g_eq_sym (r_add_group (f_ring F))). apply Hadd.
      * exact H0.
    + apply (g_eq_trans (r_add_group (f_ring F))) with (iota (-(1) + 1)).
      * apply (g_eq_sym (r_add_group (f_ring F))). apply Hadd.
      * exact H0.
    + exact H.
Qed.

(* Сводно: три кубических уравнения греческих задач не имеют корня ни на одном
   этаже никакой квадратичной башни над ℚ. *)
Theorem greek_cubics_no_root_in_tower :
  forall (F : Field) (iota : Q -> fld_car F), QuadTower F iota ->
  (forall x : fld_car F, ~ fld_eq F (fld_mul F x (fld_mul F x x)) (iota 2)) /\
  (forall x : fld_car F,
     ~ fld_eq F (fld_mul F x (fld_mul F x x))
                (fld_add F (fld_mul F (iota 3) x) (iota 1))) /\
  (forall x : fld_car F,
     ~ fld_eq F (fld_add F (fld_mul F x (fld_mul F x x)) (fld_mul F x x))
                (fld_add F (fld_mul F (iota 2) x) (iota 1))).
Proof.
  intros F iota HT. split; [ | split ].
  - exact (no_cbrt2_in_quadratic_tower F iota HT).
  - exact (no_trisection_root_in_quadratic_tower F iota HT).
  - exact (no_heptagon_root_in_quadratic_tower F iota HT).
Qed.

(* ===================================================================== *)
(*  4. Этажи существуют                                                    *)
(* ===================================================================== *)

(* первый этаж: ℚ[√2] *)
Lemma Qsqrt2_in_tower : QuadTower Qsqrt2_field (fun q => (q, 0)).
Proof. exact (qt_step Q_field (fun q => q) 2 no_rational_sqrt2 qt_base). Qed.

(* второй этаж с рациональным подкоренным: ℚ[√2][√3] *)
Lemma Qsqrt2_sqrt3_in_tower :
  QuadTower Qsqrt2_sqrt3_field (fun q => ((q, 0), (0, 0))).
Proof.
  exact (qt_step Qsqrt2_field (fun q => (q, 0)) three_in_Qsqrt2
                 three_nonsquare_in_Qsqrt2 Qsqrt2_in_tower).
Qed.

(* √2 — не квадрат в ℚ[√2]: (a + b√2)² = √2 даёт a² + 2b² = 0 и 2ab = 1. *)
Lemma sqrt2_nonsquare_in_Qsqrt2 : fld_nonsquare Qsqrt2_field (0, 1).
Proof.
  intros [a b] [H1 H2]. cbn in H1, H2.
  pose proof (CliffordField.qsq_nonneg a) as Ha.
  pose proof (CliffordField.qsq_nonneg b) as Hb.
  assert (Haa : a * a == 0) by lra.
  destruct (Qmult_integral _ _ Haa) as [Ha0 | Ha0]; rewrite Ha0 in H2; lra.
Qed.

(* второй этаж с подкоренным НЕ из ℚ: ℚ[√2][√(√2)] — поле корня четвёртой
   степени из двух *)
Definition Q4rt2_field : Field := QuadExt Qsqrt2_field (0, 1) sqrt2_nonsquare_in_Qsqrt2.

Lemma Q4rt2_in_tower : QuadTower Q4rt2_field (fun q => ((q, 0), (0, 0))).
Proof.
  exact (qt_step Qsqrt2_field (fun q => (q, 0)) (0, 1)
                 sqrt2_nonsquare_in_Qsqrt2 Qsqrt2_in_tower).
Qed.

(* Присоединённый элемент в четвёртой степени равен 2. *)
Lemma Q4rt2_root_fourth_power :
  fld_eq Q4rt2_field
    (fld_mul Q4rt2_field (fld_mul Q4rt2_field ((0, 0), (1, 0)) ((0, 0), (1, 0)))
                         (fld_mul Q4rt2_field ((0, 0), (1, 0)) ((0, 0), (1, 0))))
    ((2, 0), (0, 0)).
Proof. vm_compute. split; split; reflexivity. Qed.

(* Положительная сторона: ℚ[√5] — первый этаж, и на нём лежит корень уравнения
   правильного пятиугольника x² + x = 1 — число (√5 − 1)/2 = 2cos 72°. *)
Definition Qsqrt5_field : Field := QD_field 5 IrreducibilityQ.sqrt5_from_test.

Lemma Qsqrt5_in_tower : QuadTower Qsqrt5_field (fun q => (q, 0)).
Proof. exact (qt_step Q_field (fun q => q) 5 IrreducibilityQ.sqrt5_from_test qt_base). Qed.

Theorem pentagon_root_on_first_floor :
  exists (F : Field) (iota : Q -> fld_car F), QuadTower F iota /\
    exists x : fld_car F, fld_eq F (fld_add F (fld_mul F x x) x) (iota 1).
Proof.
  exists Qsqrt5_field, (fun q => (q, 0)). split; [ exact Qsqrt5_in_tower | ].
  exists (- (1 # 2), 1 # 2). vm_compute. split; reflexivity.
Qed.

(* А в ℚ такого корня нет: пятиугольнику нужен ровно один квадратичный шаг. *)
Lemma pentagon_no_rational_root : forall q : Q, ~ q * q + q == 1.
Proof.
  intros q H. apply (IrreducibilityQ.sqrt5_from_test (2 * q + 1)).
  assert (E : (2 * q + 1) * (2 * q + 1) == 4 * (q * q + q) + 1) by ring.
  rewrite E, H. ring.
Qed.

(* Теорема cbrt2_not_in_Qsqrt2 (stdlib/CubicRoleLimit.v) — первый этаж. *)
Theorem cbrt2_first_floor :
  ~ (exists x : Q * Q, CubicRoleLimit.req (CubicRoleLimit.rcube x) (2, 0)).
Proof.
  intros [x H].
  exact (no_cbrt2_in_quadratic_tower Qsqrt2_field (fun q => (q, 0)) Qsqrt2_in_tower x H).
Qed.

(* В ℚ[√2, √3] (запись E из GaloisQ23.v) нет элемента, куб которого равен 2. *)
Theorem no_cbrt2_in_E : forall u : E, ~ Eeq (Emul u (Emul u u)) (Eofq 2).
Proof.
  intros u H.
  apply (no_cbrt2_in_quadratic_tower Qsqrt2_sqrt3_field (fun q => ((q, 0), (0, 0)))
           Qsqrt2_sqrt3_in_tower (to_pairs u)).
  pose (MG := r_add_group (f_ring Qsqrt2_sqrt3_field)).
  apply (g_eq_trans MG) with (to_pairs (Emul u (Emul u u))).
  - apply (g_eq_sym MG).
    apply (g_eq_trans MG)
      with (fld_mul Qsqrt2_sqrt3_field (to_pairs u) (to_pairs (Emul u u))).
    + apply to_pairs_mul.
    + apply (r_mul_compat (f_ring Qsqrt2_sqrt3_field)).
      * apply (g_eq_refl MG).
      * apply to_pairs_mul.
  - exact (proj1 (to_pairs_eq _ _) H).
Qed.

(* В ℚ[√2, √3] нет и корней двух других уравнений. *)
Theorem no_greek_roots_in_E :
  (forall u : E, ~ Eeq (Emul u (Emul u u)) (Eofq 2)) /\
  (forall u : E, ~ Eeq (Emul u (Emul u u)) (Eadd (Emul (Eofq 3) u) (Eofq 1))) /\
  (forall u : E,
     ~ Eeq (Eadd (Emul u (Emul u u)) (Emul u u)) (Eadd (Emul (Eofq 2) u) (Eofq 1))).
Proof.
  pose (M := Qsqrt2_sqrt3_field).
  pose (MG := r_add_group (f_ring M)).
  assert (Hcube : forall u : E,
    fld_eq M (to_pairs (Emul u (Emul u u)))
             (fld_mul M (to_pairs u) (fld_mul M (to_pairs u) (to_pairs u)))).
  { intro u.
    apply (g_eq_trans MG) with (fld_mul M (to_pairs u) (to_pairs (Emul u u))).
    - apply to_pairs_mul.
    - apply (r_mul_compat (f_ring M)); [ apply (g_eq_refl MG) | apply to_pairs_mul ]. }
  split; [ exact no_cbrt2_in_E | split ].
  - intros u H.
    apply (no_trisection_root_in_quadratic_tower M (fun q => ((q, 0), (0, 0)))
             Qsqrt2_sqrt3_in_tower (to_pairs u)).
    apply (g_eq_trans MG) with (to_pairs (Emul u (Emul u u))).
    + apply (g_eq_sym MG). apply Hcube.
    + apply (g_eq_trans MG) with (to_pairs (Eadd (Emul (Eofq 3) u) (Eofq 1))).
      * exact (proj1 (to_pairs_eq _ _) H).
      * apply (g_eq_trans MG)
          with (fld_add M (to_pairs (Emul (Eofq 3) u)) (to_pairs (Eofq 1))).
        -- apply to_pairs_add.
        -- apply (g_op_compat MG); [ apply to_pairs_mul | apply (g_eq_refl MG) ].
  - intros u H.
    apply (no_heptagon_root_in_quadratic_tower M (fun q => ((q, 0), (0, 0)))
             Qsqrt2_sqrt3_in_tower (to_pairs u)).
    apply (g_eq_trans MG) with (to_pairs (Eadd (Emul u (Emul u u)) (Emul u u))).
    + apply (g_eq_sym MG).
      apply (g_eq_trans MG)
        with (fld_add M (to_pairs (Emul u (Emul u u))) (to_pairs (Emul u u))).
      * apply to_pairs_add.
      * apply (g_op_compat MG); [ apply Hcube | apply to_pairs_mul ].
    + apply (g_eq_trans MG) with (to_pairs (Eadd (Emul (Eofq 2) u) (Eofq 1))).
      * exact (proj1 (to_pairs_eq _ _) H).
      * apply (g_eq_trans MG)
          with (fld_add M (to_pairs (Emul (Eofq 2) u)) (to_pairs (Eofq 1))).
        -- apply to_pairs_add.
        -- apply (g_op_compat MG); [ apply to_pairs_mul | apply (g_eq_refl MG) ].
Qed.
