(** * IrreducibilityQ.v — Irreducibility over Q and the degree of a rule:
      x^2 - 2, x^3 - 2 and x^2 - x - 1 are irreducible; for degrees 2 and 3
      "irreducible" is the same as "no rational root"; for degree 4 it is not
      (Part XI, chapter 2: "the minimal polynomial as a rule")

    Elements: lists of rational coefficients [a0; a1; ...; an] (finite data);
              their products as lists; rational numbers as candidate roots;
              integers and natural exponents in the root test.
    Roles:    a list with non-zero leading coefficient = role-polynomial of a
              definite degree; a factorisation into two factors of degree >= 1 =
              role-reducibility; "no rational root" = role-test; the rational
              root test (one rule for every exponent) = role-single criterion.
    Rules:    the value of a product is the product of the values and the degrees
              add; a factor of degree 1 has a rational root; hence a polynomial of
              degree 2 or 3 without a rational root has no factorisation; a
              rational number whose (k+1)-th power is an integer is an integer.

    ============ E/R/R разбор ============
      Rules (L5): значение произведения есть произведение значений, степени
                  складываются; множитель степени 1 имеет рациональный корень;
                  поэтому многочлен степени 2 или 3 без рационального корня не
                  разлагается. Рациональное число, чья степень есть целое, само
                  целое (одно правило на всякий показатель).
      Roles (L4): список с ненулевым старшим коэффициентом — роль-многочлен
                  определённой степени; разложение на два множителя степени не
                  ниже первой — роль-приводимость; «нет рационального корня» —
                  роль-тест; степень неприводимого правила — роль-ярус.
      Elements  : списки рациональных коэффициентов; рациональные числа; целые.
    ДИАГНОСТИКА P4: «минимальный многочлен» здесь не объект, выбранный из
    завершённого множества всех многочленов: доказано, что данный конечный список
    не разлагается. Степень списка сама по себе яруса не задаёт (длина списка
    есть у всякого списка); ярус задаёт неприводимость.

    PROVED (all closed under the global context):
      - multiplication of coefficient lists agrees with evaluation
        ([eval_poly_mul]); the degrees of factors add ([factor_degrees]);
      - a polynomial of degree 2 or 3 without a rational root is irreducible
        ([no_root_irreducible_deg23]); for degrees 2 and 3 irreducibility is
        EQUIVALENT to the absence of a rational root
        ([quadratic_irreducible_iff_no_root], [cubic_irreducible_iff_no_root]);
      - the rational root test at the level of rational numbers, for every
        exponent: if r^(k+1) is an integer m, then r is an integer and m is an
        exact power ([Q_nth_root_integer], from [nth_root_integer_or_irrational]);
        the irrationality of sqrt 2, sqrt 3, sqrt 5 and of the cube root of 2
        from this ONE rule ([sqrt2_from_test], [sqrt3_from_test],
        [sqrt5_from_test], [cbrt2_from_test]);
      - x^2 - 2, x^3 - 2 and x^2 - x - 1 are irreducible over Q, of degrees
        2, 3, 2 ([sqrt2_poly_irreducible], [cbrt2_poly_irreducible],
        [golden_poly_irreducible]);
      - for degree 4 the criterion fails: x^4 - 4 has no rational root and is
        reducible ([quartic_no_root_but_reducible],
        [no_root_criterion_fails_at_degree_4]);
      - what [poly_degree] alone says: every list of four coefficients has
        "degree 3" ([poly_degree_any_four], [degree3_list_with_rational_root],
        [poly_degree_trailing_zero]).

    NOT claimed: a general irreducibility criterion for degree >= 4; unique
    factorisation of polynomials; that an irreducible polynomial is the minimal
    polynomial of a real number (no real numbers here); transcendence.

    STATUS: 33 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: November 2026
*)

From Stdlib Require Import QArith Lia ZArith Znumtheory List Lqa Setoid Morphisms.
From Stdlib Require Qcanon.
From ToS Require Import algebra.FieldExtension algebra.RationalRootTest.
From ToS Require Import analysis.Sqrt2Irrational.
From ToS Require stdlib.CubicRoleLimit stdlib.GoldenFibonacci.
Import ListNotations.
Open Scope Q_scope.

(* ===================================================================== *)
(*  1. Что говорит одна степень списка                                     *)
(* ===================================================================== *)

(* poly_degree есть длина списка без единицы: «степень 3» у всякого списка из
   четырёх коэффициентов — и у многочлена x^3 с рациональным корнем. *)
Lemma poly_degree_any_four : forall a b c d : Q, poly_degree [a; b; c; d] = 3%nat.
Proof. reflexivity. Qed.

Lemma degree3_list_with_rational_root :
  poly_degree [0; 0; 0; 1] = 3%nat /\ is_root [0; 0; 0; 1] 0.
Proof. split; [ reflexivity | unfold is_root; simpl; ring ]. Qed.

(* Тот же многочлен x^2 - 2, записанный с нулевым старшим коэффициентом,
   получает «степень» 3. *)
Lemma poly_degree_trailing_zero :
  poly_degree [-(2); 0; 1; 0] = 3%nat /\
  forall x : Q, eval_poly [-(2); 0; 1; 0] x == eval_poly sqrt2_poly x.
Proof. split; [ reflexivity | intro x; unfold sqrt2_poly; simpl; ring ]. Qed.

(* ===================================================================== *)
(*  2. Произведение списков коэффициентов; приводимость и неприводимость   *)
(* ===================================================================== *)

Fixpoint poly_mul (p q : list Q) : list Q :=
  match p with
  | [] => []
  | a :: p' => poly_add (poly_scale a q) (0 :: poly_mul p' q)
  end.

(* Значение произведения есть произведение значений. *)
Lemma eval_poly_mul : forall (p q : list Q) (x : Q),
  eval_poly (poly_mul p q) x == eval_poly p x * eval_poly q x.
Proof.
  induction p as [ | a p' IH ]; intros q x.
  - simpl. ring.
  - cbn [poly_mul]. rewrite eval_poly_add, eval_poly_scale.
    cbn [eval_poly]. rewrite IH. ring.
Qed.

Lemma length_poly_add : forall p q : list Q,
  length (poly_add p q) = Nat.max (length p) (length q).
Proof.
  induction p as [ | a p' IH ]; intros [ | b q' ]; simpl; try reflexivity.
  rewrite IH. reflexivity.
Qed.

Lemma length_poly_scale : forall (c : Q) (p : list Q),
  length (poly_scale c p) = length p.
Proof. induction p; simpl; congruence. Qed.

Lemma length_poly_mul : forall p q : list Q, p <> [] -> q <> [] ->
  length (poly_mul p q) = (length p + length q - 1)%nat.
Proof.
  induction p as [ | a p' IH ]; intros q Hp Hq; [ congruence | ].
  cbn [poly_mul]. rewrite length_poly_add, length_poly_scale. cbn [length].
  destruct p' as [ | a' p'' ].
  - cbn [poly_mul length]. destruct q; [ congruence | cbn [length]; lia ].
  - rewrite (IH q); [ | discriminate | exact Hq ].
    destruct q; [ congruence | cbn [length]; lia ].
Qed.

(* Покоэффициентно равные списки задают одну функцию. *)
Lemma eval_Forall2 : forall p q : list Q, Forall2 Qeq p q ->
  forall x : Q, eval_poly p x == eval_poly q x.
Proof.
  induction 1 as [ | a b p q Hab _ IH ]; intro x; cbn [eval_poly].
  - reflexivity.
  - apply Qplus_comp; [ exact Hab | apply Qmult_comp; [ reflexivity | apply IH ] ].
Qed.

(* Старший коэффициент не нуль: тогда poly_degree есть степень многочлена. *)
Definition lead_nz (p : list Q) : Prop := ~ (last p 0 == 0).

(* p = f · g как списки коэффициентов, оба множителя степени не ниже первой. *)
Definition reducible_Q (p : list Q) : Prop :=
  exists f g : list Q,
    lead_nz f /\ lead_nz g /\ (1 <= poly_degree f)%nat /\ (1 <= poly_degree g)%nat /\
    Forall2 Qeq p (poly_mul f g).

Definition irreducible_Q (p : list Q) : Prop :=
  lead_nz p /\ (1 <= poly_degree p)%nat /\ ~ reducible_Q p.

(* Степени множителей складываются; значения перемножаются. *)
Lemma factor_degrees : forall p f g : list Q,
  (1 <= poly_degree f)%nat -> (1 <= poly_degree g)%nat -> Forall2 Qeq p (poly_mul f g) ->
  (poly_degree f + poly_degree g = poly_degree p)%nat /\
  forall x : Q, eval_poly p x == eval_poly f x * eval_poly g x.
Proof.
  intros p f g Hf Hg H. split.
  - unfold poly_degree in *. rewrite (Forall2_length H), length_poly_mul.
    + lia.
    + intro E. subst f. simpl in Hf. lia.
    + intro E. subst g. simpl in Hg. lia.
  - intro x. rewrite (eval_Forall2 _ _ H x). apply eval_poly_mul.
Qed.

(* Множитель степени 1 имеет рациональный корень. *)
Lemma linear_has_root : forall b a : Q, ~ a == 0 -> eval_poly [b; a] (- b / a) == 0.
Proof. intros b a Ha. simpl. field. exact Ha. Qed.

Lemma one_nz : ~ (1 == 0).
Proof. unfold Qeq. simpl. lia. Qed.

(* ===================================================================== *)
(*  3. Степени 2 и 3: «неприводим» равносильно «нет рационального корня»   *)
(* ===================================================================== *)

(* Многочлен степени 2 или 3 без рационального корня неприводим. *)
Theorem no_root_irreducible_deg23 : forall p : list Q,
  (poly_degree p = 2 \/ poly_degree p = 3)%nat -> lead_nz p ->
  (forall x : Q, ~ is_root p x) -> irreducible_Q p.
Proof.
  intros p Hdeg Hlead Hnr. split; [ exact Hlead | ]. split; [ lia | ].
  intros [f [g [Hf [Hg [Hdf [Hdg HF]]]]]].
  destruct (factor_degrees p f g Hdf Hdg HF) as [Hsum Hfac].
  assert (Hlin : (poly_degree f = 1 \/ poly_degree g = 1)%nat) by lia.
  destruct Hlin as [H1 | H1].
  - destruct f as [ | b [ | a [ | c f' ] ] ]; unfold poly_degree in H1; simpl in H1; try lia.
    unfold lead_nz in Hf. simpl in Hf.
    apply (Hnr (- b / a)). unfold is_root. rewrite Hfac.
    rewrite (linear_has_root b a Hf). ring.
  - destruct g as [ | b [ | a [ | c g' ] ] ]; unfold poly_degree in H1; simpl in H1; try lia.
    unfold lead_nz in Hg. simpl in Hg.
    apply (Hnr (- b / a)). unfold is_root. rewrite Hfac.
    rewrite (linear_has_root b a Hg). ring.
Qed.

(* Для степени 2: неприводимость равносильна отсутствию рационального корня. *)
Theorem quadratic_irreducible_iff_no_root : forall c0 c1 c2 : Q, ~ c2 == 0 ->
  (irreducible_Q [c0; c1; c2] <-> forall x : Q, ~ is_root [c0; c1; c2] x).
Proof.
  intros c0 c1 c2 Hc2. split.
  - intros [_ [_ Hns]] r Hr. apply Hns.
    exists [- r; 1], [c1 + c2 * r; c2].
    split; [ unfold lead_nz; simpl; exact one_nz | ].
    split; [ unfold lead_nz; simpl; exact Hc2 | ].
    split; [ unfold poly_degree; simpl; lia | ].
    split; [ unfold poly_degree; simpl; lia | ].
    unfold is_root in Hr. cbn [eval_poly] in Hr.
    cbn [poly_mul poly_add poly_scale].
    apply Forall2_cons; [ | repeat (apply Forall2_cons; [ ring | ]); apply Forall2_nil ].
    transitivity (c0 - (c0 + r * (c1 + r * (c2 + r * 0)))); [ rewrite Hr; ring | ring ].
  - intro Hnr. apply no_root_irreducible_deg23.
    + left. reflexivity.
    + unfold lead_nz. simpl. exact Hc2.
    + exact Hnr.
Qed.

(* Для степени 3: «для кубика отсутствие рационального корня равносильно
   неприводимости». *)
Theorem cubic_irreducible_iff_no_root : forall c0 c1 c2 c3 : Q, ~ c3 == 0 ->
  (irreducible_Q [c0; c1; c2; c3] <-> forall x : Q, ~ is_root [c0; c1; c2; c3] x).
Proof.
  intros c0 c1 c2 c3 Hc3. split.
  - intros [_ [_ Hns]] r Hr. apply Hns.
    exists [- r; 1], [c1 + c2 * r + c3 * r * r; c2 + c3 * r; c3].
    split; [ unfold lead_nz; simpl; exact one_nz | ].
    split; [ unfold lead_nz; simpl; exact Hc3 | ].
    split; [ unfold poly_degree; simpl; lia | ].
    split; [ unfold poly_degree; simpl; lia | ].
    unfold is_root in Hr. cbn [eval_poly] in Hr.
    cbn [poly_mul poly_add poly_scale].
    apply Forall2_cons; [ | repeat (apply Forall2_cons; [ ring | ]); apply Forall2_nil ].
    transitivity (c0 - (c0 + r * (c1 + r * (c2 + r * (c3 + r * 0))))); [ rewrite Hr; ring | ring ].
  - intro Hnr. apply no_root_irreducible_deg23.
    + right. reflexivity.
    + unfold lead_nz. simpl. exact Hc3.
    + exact Hnr.
Qed.

(* ===================================================================== *)
(*  4. Рациональный корневой тест на уровне рациональных чисел:            *)
(*     одно правило на всякий показатель                                   *)
(* ===================================================================== *)

Fixpoint qpow (r : Q) (n : nat) : Q :=
  match n with O => 1 | S k => r * qpow r k end.

Lemma qpow_comp : forall (r s : Q) (n : nat), r == s -> qpow r n == qpow s n.
Proof.
  intros r s n H. induction n.
  - reflexivity.
  - cbn [qpow]. apply Qmult_comp; [ exact H | exact IHn ].
Qed.

Lemma frac_times_den : forall (p : Z) (d : positive),
  (p # d) * inject_Z (Z.pos d) == inject_Z p.
Proof. intros p d. unfold Qeq, Qmult, inject_Z. simpl. lia. Qed.

Lemma qpow_frac : forall (p : Z) (d : positive) (n : nat),
  qpow (p # d) n * inject_Z (zpow (Z.pos d) n) == inject_Z (zpow p n).
Proof.
  intros p d n. induction n.
  - simpl. reflexivity.
  - change (qpow (p # d) (S n)) with ((p # d) * qpow (p # d) n).
    change (zpow (Z.pos d) (S n)) with (Z.pos d * zpow (Z.pos d) n)%Z.
    change (zpow p (S n)) with (p * zpow p n)%Z.
    rewrite !inject_Z_mult, <- IHn, <- (frac_times_den p d). ring.
Qed.

Lemma zpow_1 : forall n : nat, zpow 1 n = 1%Z.
Proof. induction n; simpl; [ reflexivity | rewrite IHn; reflexivity ]. Qed.

(* РАЦИОНАЛЬНЫЙ КОРНЕВОЙ ТЕСТ. Если степень k+1 рационального числа r есть
   целое m, то r — целое число и m — его точная степень: корень из целого
   либо целый, либо иррационален. *)
Theorem Q_nth_root_integer : forall (r : Q) (m : Z) (k : nat),
  qpow r (S k) == inject_Z m -> exists z : Z, r == inject_Z z /\ zpow z (S k) = m.
Proof.
  intros r m k H.
  assert (Hr : qpow (Qred r) (S k) == inject_Z m).
  { rewrite (qpow_comp (Qred r) r (S k) (Qred_correct r)). exact H. }
  pose proof (Qcanon.Qred_identity2 _ (Qcanon.Qred_involutive r)) as Hcop.
  pose proof (Qred_correct r) as Hred.
  destruct (Qred r) as [p d] eqn:E. simpl in Hcop.
  pose proof (qpow_frac p d (S k)) as Hf.
  rewrite Hr, <- inject_Z_mult in Hf.
  assert (Hz : (m * zpow (Z.pos d) (S k) = zpow p (S k))%Z).
  { unfold Qeq, inject_Z in Hf. cbn [Qnum Qden] in Hf. lia. }
  assert (Hd1 : Z.pos d = 1%Z).
  { apply (nth_root_integer_or_irrational p (Z.pos d) k m).
    - lia.
    - apply Zgcd_1_rel_prime. exact Hcop.
    - symmetry. exact Hz. }
  exists p. split.
  - rewrite <- Hred. injection Hd1 as Hd1. subst d. reflexivity.
  - rewrite Hd1, zpow_1 in Hz. lia.
Qed.

Lemma no_int_square : forall m z : Z,
  (1 < m)%Z -> (m < 4 \/ (4 < m < 9))%Z -> (z * (z * 1) <> m)%Z.
Proof.
  intros m z Hm Hr H.
  assert (Hb : (-3 < z < 3)%Z) by nia.
  assert (Hc : (z = -2 \/ z = -1 \/ z = 0 \/ z = 1 \/ z = 2)%Z) by lia.
  destruct Hc as [Hc | [Hc | [Hc | [Hc | Hc]]]]; subst z; lia.
Qed.

(* √2, √3, √5 и ∛2 иррациональны — из ОДНОГО правила, без отдельных спусков. *)
Theorem sqrt2_from_test : forall r : Q, ~ (r * r == 2).
Proof.
  intros r H. destruct (Q_nth_root_integer r 2 1) as [z [_ Hz]].
  - transitivity (r * r); [ simpl; ring | exact H ].
  - simpl in Hz. revert Hz. apply no_int_square; lia.
Qed.

Theorem sqrt3_from_test : forall r : Q, ~ (r * r == 3).
Proof.
  intros r H. destruct (Q_nth_root_integer r 3 1) as [z [_ Hz]].
  - transitivity (r * r); [ simpl; ring | exact H ].
  - simpl in Hz. revert Hz. apply no_int_square; lia.
Qed.

Theorem sqrt5_from_test : forall r : Q, ~ (r * r == 5).
Proof.
  intros r H. destruct (Q_nth_root_integer r 5 1) as [z [_ Hz]].
  - transitivity (r * r); [ simpl; ring | exact H ].
  - simpl in Hz. revert Hz. apply no_int_square; lia.
Qed.

Theorem cbrt2_from_test : forall r : Q, ~ (r * r * r == 2).
Proof.
  intros r H. destruct (Q_nth_root_integer r 2 2) as [z [_ Hz]].
  - transitivity (r * r * r); [ simpl; ring | exact H ].
  - simpl in Hz.
    assert (Hb : (-2 < z < 2)%Z) by nia.
    assert (Hc : (z = -1 \/ z = 0 \/ z = 1)%Z) by lia.
    destruct Hc as [Hc | [Hc | Hc]]; subst z; lia.
Qed.

(* Прежний кубический тест (stdlib/AngleTrisection.v) — частный случай общего. *)
Lemma cube_test_from_general : forall x y : Z,
  Z.gcd x y = 1%Z -> (x | y * y * y)%Z -> x = 1%Z \/ x = (-1)%Z.
Proof.
  intros x y Hg Hd. apply (gauss_cube x y).
  - apply Zgcd_1_rel_prime. exact Hg.
  - replace (zpow y 3) with (y * y * y)%Z by (simpl; ring). exact Hd.
Qed.

(* ===================================================================== *)
(*  5. Три правила страницы неприводимы: x² − 2, x³ − 2, x² − x − 1        *)
(* ===================================================================== *)

(* У опорных многочленов нет рационального корня — из теста. *)
Theorem sqrt2_poly_no_root : forall x : Q, ~ is_root sqrt2_poly x.
Proof.
  intros x H. unfold is_root in H. rewrite sqrt2_poly_at_x in H.
  apply (sqrt2_from_test x).
  assert (E : x * x == (x * x - 2) + 2) by ring. rewrite E, H. ring.
Qed.

Theorem cbrt2_poly_no_root : forall x : Q, ~ is_root cbrt2_poly x.
Proof.
  intros x H. unfold is_root in H. rewrite cbrt2_poly_at_x in H.
  apply (cbrt2_from_test x).
  assert (E : x * x * x == (x * x * x - 2) + 2) by ring. rewrite E, H. ring.
Qed.

(* x² − 2 неприводим над ℚ; степень 2. *)
Theorem sqrt2_poly_irreducible :
  irreducible_Q sqrt2_poly /\ poly_degree sqrt2_poly = 2%nat.
Proof.
  split; [ | reflexivity ].
  apply no_root_irreducible_deg23.
  - left. reflexivity.
  - unfold lead_nz, sqrt2_poly. simpl. exact one_nz.
  - exact sqrt2_poly_no_root.
Qed.

(* x³ − 2 НЕПРИВОДИМ НАД ℚ; степень 3. Цепочка: тест ⟹ нет рационального
   корня ⟹ (степень 3) неприводим. *)
Theorem cbrt2_poly_irreducible :
  irreducible_Q cbrt2_poly /\ poly_degree cbrt2_poly = 3%nat.
Proof.
  split; [ | reflexivity ].
  apply no_root_irreducible_deg23.
  - right. reflexivity.
  - unfold lead_nz, cbrt2_poly. simpl. exact one_nz.
  - exact cbrt2_poly_no_root.
Qed.

(* правило золотого сечения: x² − x − 1 *)
Definition golden_poly : list Q := [-(1); -(1); 1].

Lemma golden_poly_at_x : forall x : Q, eval_poly golden_poly x == x * x - x - 1.
Proof. intro x. unfold golden_poly. simpl. ring. Qed.

Theorem golden_poly_irreducible :
  irreducible_Q golden_poly /\ poly_degree golden_poly = 2%nat.
Proof.
  split; [ | reflexivity ].
  apply no_root_irreducible_deg23.
  - left. reflexivity.
  - unfold lead_nz, golden_poly. simpl. exact one_nz.
  - intros x H. unfold is_root in H. rewrite golden_poly_at_x in H.
    apply GoldenFibonacci.no_rational_golden. exists x.
    assert (E : x * x == (x * x - x - 1) + (x + 1)) by ring. rewrite E, H. ring.
Qed.

(* ===================================================================== *)
(*  6. Степень 4: отсутствие рационального корня неприводимости не даёт    *)
(* ===================================================================== *)

(* x⁴ − 4 = (x² − 2)(x² + 2): рационального корня нет, а многочлен приводим.
   Число «корень четвёртой степени из 4» есть √2 — ярус 2, а не 4. *)
Theorem quartic_no_root_but_reducible :
  (forall x : Q, ~ is_root [-(4); 0; 0; 0; 1] x) /\ reducible_Q [-(4); 0; 0; 0; 1].
Proof.
  split.
  - intros x H. unfold is_root in H.
    assert (E : (x * x - 2) * (x * x + 2) == eval_poly [-(4); 0; 0; 0; 1] x) by (simpl; ring).
    rewrite H in E. apply Qmult_integral in E. destruct E as [E | E].
    + apply (sqrt2_from_test x).
      assert (E2 : x * x == (x * x - 2) + 2) by ring. rewrite E2, E. ring.
    + pose proof (CubicRoleLimit.qsq_nonneg x) as Hnn.
      assert (E2 : x * x == (x * x + 2) - 2) by ring. rewrite E2, E in Hnn. lra.
  - exists [-(2); 0; 1], [2; 0; 1].
    split; [ unfold lead_nz; simpl; exact one_nz | ].
    split; [ unfold lead_nz; simpl; exact one_nz | ].
    split; [ unfold poly_degree; simpl; lia | ].
    split; [ unfold poly_degree; simpl; lia | ].
    cbn [poly_mul poly_add poly_scale].
    repeat (apply Forall2_cons; [ ring | ]). apply Forall2_nil.
Qed.

(* Итог: критерий «нет рационального корня ⟹ неприводим» при степени 4 неверен. *)
Theorem no_root_criterion_fails_at_degree_4 :
  exists p : list Q,
    poly_degree p = 4%nat /\ lead_nz p /\
    (forall x : Q, ~ is_root p x) /\ ~ irreducible_Q p.
Proof.
  exists [-(4); 0; 0; 0; 1].
  destruct quartic_no_root_but_reducible as [Hnr Hred].
  split; [ reflexivity | ].
  split; [ unfold lead_nz; simpl; exact one_nz | ].
  split; [ exact Hnr | ].
  intros [_ [_ Hirr]]. exact (Hirr Hred).
Qed.
