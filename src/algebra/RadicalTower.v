(** * RadicalTower.v — An infinite tower of FIELDS over Q with no maximal rung as a
      theorem: Q in Q[2^(1/2)] in Q[2^(1/4)] in ...; and the third floor
      Q[sqrt2, sqrt3, sqrt5] of the multiquadratic tower
      (Part XI, chapters 1 and 6: "the algebraic closure of Q as a process")

    Elements: nested pairs of rationals — the rung n is the type of pairs of
              elements of the rung n-1; one element t_n per rung (the 2^n-th
              root of 2); the embedding a |-> (a, 0).
    Roles:    rung = role-finite extension, a field; t_n = role-radicand of the
              next step, an element with no square root in its own rung;
              embedding = role-inclusion of a rung into the next;
              the tower = role-process: a rule producing the next rung from
              the present one.
    Rules:    a quadratic extension of a field by a non-square is a field
              (algebra/QuadraticExtension.v); if neither t nor -t is a square
              in F, then neither the adjoined root w nor -w is a square in
              F[w] — so the step can ALWAYS be repeated.

    ============ E/R/R разбор ============
      Rules (L5): квадратичное расширение поля по неквадрату есть поле; если
                  ни t, ни −t не квадраты в F, то присоединённый корень w и −w
                  не квадраты в F[w]. Поэтому шаг «присоединить корень»
                  применим на каждой ступени снова.
      Roles (L4): ступень — роль-конечное расширение (поле); t_n —
                  роль-подкоренное следующего шага; вложение — роль-включение
                  ступени в следующую; башня — роль-процесс: правило, по
                  которому из ступени получается следующая.
      Elements  : вложенные пары рациональных чисел (L1 + P4): всякий элемент
                  башни — элемент конечной ступени, конечные данные.
    ДИАГНОСТИКА P4: башня не взята как завершённый объект «объединение всех
    ступеней»: есть правило шага и теорема о том, что оно применимо на каждой
    ступени и каждый раз даёт строго большее поле. «Нет максимальной ступени»
    здесь утверждение о полях (на ступени есть элемент без квадратного корня,
    на следующей корень есть и в образ прежней не попадает), а не о числовой
    пометке.

    PROVED (all closed under the global context):
      - the step: if t and -t are not squares in F, then the adjoined root and
        its opposite are not squares in F[root t] ([root_nonsquare],
        [root_opp_nonsquare]);
      - the tower [rung n]: every rung is a field (an instance of the record
        [Field]) together with an element having no square root in it;
      - NO MAXIMAL RUNG as a theorem about fields
        ([radical_tower_no_maximal_rung]): the embedding of rung n into rung
        n + 1 is an injective homomorphism; t_n has no square root at rung n,
        has one at rung n + 1 (t_{n+1}^2 = t_n), and it is not in the image;
      - {1, t_{n+1}} is a basis of rung n + 1 over rung n ([radical_rung_basis]);
      - the embedding of a rung into ANY later rung is an injective
        homomorphism ([raise_embedding]): an element does not change when lifted;
      - every rung lies in the tower of quadratic extensions of
        algebra/QuadraticTower.v ([rung_in_tower]); hence none of the three
        Greek cubic equations has a root at any rung ([no_greek_roots_in_radical_tower]);
      - the tower is an instance of the record [AlgTower] of
        algebra/AlgebraicClosureProcess.v whose rungs are fields
        ([radical_tower]);
      - the tower of the page: 5 is not a square in Q[sqrt2, sqrt3]
        ([five_nonsquare_in_E]), so Q[sqrt2, sqrt3, sqrt5] is a field — a third
        floor ([Qsqrt235_field], [page_tower_three_floors]).

    NOT claimed: the algebraic closure of Q (that the roots of every rational
    polynomial lie in some rung — this tower contains only 2-power radicals of
    2); the multiquadratic tower beyond the third floor (independence of the
    square roots of all primes); the direct limit of the tower as a single
    field with an equality identifying an element with its images; polynomials
    over a field and adjunction of a root of an arbitrary polynomial.

    STATUS: 23 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Lqa ZArith Lia Setoid Morphisms Ring Ring_theory.
From ToS Require Import stdlib.GroupTheory stdlib.RingField.
From ToS Require Import algebra.QuadraticExtension algebra.QuadraticFieldsQ.
From ToS Require Import analysis.Sqrt2Irrational.
From ToS Require Import algebra.GaloisQ23 algebra.FieldQ23 algebra.QuadraticTower.
From ToS Require algebra.IrreducibilityQ algebra.AlgebraicClosureProcess.
From ToS Require stdlib.CliffordField.
Local Open Scope Q_scope.

(* ===================================================================== *)
(*  1. Шаг: присоединённый корень снова не квадрат                         *)
(* ===================================================================== *)

Section RootStep.
  Variable F : Field.

  Local Notation K := (fld_car F).
  Local Notation "x =f y" := (fld_eq F x y) (at level 70, no associativity).
  Local Notation "x +f y" := (fld_add F x y) (at level 50, left associativity).
  Local Notation "x *f y" := (fld_mul F x y) (at level 40, left associativity).
  Local Notation "-f x" := (fld_opp F x) (at level 35, right associativity).
  Local Notation zero := (fld_0 F).
  Local Notation one := (fld_1 F).

  #[local] Instance rs_eq_equiv : Equivalence (fld_eq F) := fld_sth F.
  #[local] Instance rs_add_proper :
    Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_add F) := Radd_ext (fld_ext F).
  #[local] Instance rs_mul_proper :
    Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_mul F) := Rmul_ext (fld_ext F).
  #[local] Instance rs_opp_proper :
    Proper (fld_eq F ==> fld_eq F) (fld_opp F) := Ropp_ext (fld_ext F).
  Add Ring rs_ring : (fld_rth F) (setoid (fld_sth F) (fld_ext F)).

  Variable t : K.
  Hypothesis Ht : fld_nonsquare F t.
  Hypothesis Ht' : fld_nonsquare F (fld_opp F t).

  Lemma rs_nontrivial : ~ one =f zero.
  Proof. exact (fld_nonsquare_nontrivial F t Ht). Qed.

  (* (a + b w)² = s·w при s ≠ 0 невозможно: иначе −t = (a/b)² — квадрат в F *)
  Lemma root_square_impossible : forall a b s : K, ~ s =f zero ->
    a *f a +f t *f (b *f b) =f zero -> a *f b +f b *f a =f s -> False.
  Proof.
    intros a b s Hs H1 H2.
    assert (Hb : ~ b =f zero).
    { intro Hb0. apply Hs. rewrite <- H2, Hb0. ring. }
    apply (Ht' (a *f f_inv F b)).
    transitivity ((a *f a) *f (f_inv F b *f f_inv F b)); [ ring | ].
    assert (Haa : a *f a =f -f (t *f (b *f b))).
    { transitivity ((a *f a +f t *f (b *f b)) +f -f (t *f (b *f b))); [ ring | ].
      rewrite H1. ring. }
    rewrite Haa.
    transitivity ((-f t) *f ((b *f f_inv F b) *f (b *f f_inv F b))); [ ring | ].
    rewrite (f_inv_r F b Hb). ring.
  Qed.

  (* ★ присоединённый корень w — не квадрат в F[w] *)
  Lemma root_nonsquare : forall z : K * K, ~ qx_eq F (qx_mul F t z z) (qx_root F).
  Proof.
    intros [a b] [H1 H2]. unfold qx_mul, qx_root in H1, H2; cbn [fst snd] in H1, H2.
    exact (root_square_impossible a b one rs_nontrivial H1 H2).
  Qed.

  (* ★ и −w — не квадрат в F[w] *)
  Lemma root_opp_nonsquare :
    forall z : K * K, ~ qx_eq F (qx_mul F t z z) (qx_opp F (qx_root F)).
  Proof.
    intros [a b] [H1 H2]. unfold qx_mul, qx_opp, qx_root in H1, H2; cbn [fst snd] in H1, H2.
    apply (root_square_impossible a b (-f one)).
    - intro HE. apply rs_nontrivial. transitivity (-f (-f one)); [ ring | ].
      rewrite HE. ring.
    - rewrite H1. ring.
    - exact H2.
  Qed.

End RootStep.

(* ===================================================================== *)
(*  2. Башня: ступень — поле с элементом, у которого в нём нет корня       *)
(* ===================================================================== *)

Record Rung : Type := mkRung {
  rF : Field;
  rt : fld_car rF;
  r_ns  : fld_nonsquare rF rt;
  r_ns' : fld_nonsquare rF (fld_opp rF rt) }.

(* −2 — не квадрат в ℚ *)
Lemma neg2_nonsquare : fld_nonsquare Q_field (fld_opp Q_field 2).
Proof.
  intros r H. cbn in H. pose proof (CliffordField.qsq_nonneg r) as Hr. lra.
Qed.

(* нулевая ступень: ℚ с элементом 2 *)
Definition rung0 : Rung := mkRung Q_field 2 no_rational_sqrt2 neg2_nonsquare.

(* шаг: присоединить корень из выделенного элемента; новый выделенный
   элемент — сам этот корень *)
Definition rung_step (R : Rung) : Rung :=
  mkRung (QuadExt (rF R) (rt R) (r_ns R)) (qx_root (rF R))
         (root_nonsquare (rF R) (rt R) (r_ns R) (r_ns' R))
         (root_opp_nonsquare (rF R) (rt R) (r_ns R) (r_ns' R)).

Fixpoint rung (n : nat) : Rung :=
  match n with O => rung0 | S k => rung_step (rung k) end.

(* вложение ℚ в ступень n *)
Fixpoint rung_iota (n : nat) : Q -> fld_car (rF (rung n)) :=
  match n return Q -> fld_car (rF (rung n)) with
  | O => fun q => q
  | S k => fun q => qx_of (rF (rung k)) (rung_iota k q)
  end.

(* первая ступень — поле ℚ[√2] шага 1 *)
Lemma rung1_is_Qsqrt2 : rF (rung 1) = Qsqrt2_field.
Proof. reflexivity. Qed.

(* один шаг: вложение ступени в следующую — инъективный гомоморфизм *)
Lemma step_embedding : forall R : Rung,
  (forall a b, fld_eq (rF (rung_step R)) (qx_of (rF R) a) (qx_of (rF R) b) -> fld_eq (rF R) a b)
  /\ (forall a b, fld_eq (rF R) a b -> fld_eq (rF (rung_step R)) (qx_of (rF R) a) (qx_of (rF R) b))
  /\ (forall a b, fld_eq (rF (rung_step R)) (qx_of (rF R) (fld_add (rF R) a b))
                         (fld_add (rF (rung_step R)) (qx_of (rF R) a) (qx_of (rF R) b)))
  /\ (forall a b, fld_eq (rF (rung_step R)) (qx_of (rF R) (fld_mul (rF R) a b))
                         (fld_mul (rF (rung_step R)) (qx_of (rF R) a) (qx_of (rF R) b)))
  /\ fld_eq (rF (rung_step R)) (qx_of (rF R) (fld_1 (rF R))) (fld_1 (rF (rung_step R))).
Proof.
  intro R. destruct (qx_of_hom (rF R) (rt R)) as [Ha [Hm [H1 _]]].
  split; [ exact (qx_of_inj (rF R)) | ].
  split.
  { intros a b H. split; [ exact H | apply (g_eq_refl (r_add_group (f_ring (rF R)))) ]. }
  split; [ exact Ha | split; [ exact Hm | exact H1 ] ].
Qed.

(* ★ НЕТ МАКСИМАЛЬНОЙ СТУПЕНИ — как теорема о полях *)
Theorem radical_tower_no_maximal_rung : forall n : nat,
  (* вложение ступени n в ступень n + 1 инъективно и сохраняет действия *)
  (forall a b, fld_eq (rF (rung (S n))) (qx_of (rF (rung n)) a) (qx_of (rF (rung n)) b)
               -> fld_eq (rF (rung n)) a b)
  /\ (forall a b, fld_eq (rF (rung (S n)))
                    (qx_of (rF (rung n)) (fld_add (rF (rung n)) a b))
                    (fld_add (rF (rung (S n))) (qx_of (rF (rung n)) a) (qx_of (rF (rung n)) b)))
  /\ (forall a b, fld_eq (rF (rung (S n)))
                    (qx_of (rF (rung n)) (fld_mul (rF (rung n)) a b))
                    (fld_mul (rF (rung (S n))) (qx_of (rF (rung n)) a) (qx_of (rF (rung n)) b)))
  /\ fld_eq (rF (rung (S n))) (qx_of (rF (rung n)) (fld_1 (rF (rung n)))) (fld_1 (rF (rung (S n))))
  (* на ступени n у элемента t_n нет квадратного корня *)
  /\ (forall z, ~ fld_eq (rF (rung n)) (fld_mul (rF (rung n)) z z) (rt (rung n)))
  (* на ступени n + 1 корень есть: t_{n+1}² = t_n *)
  /\ fld_eq (rF (rung (S n)))
            (fld_mul (rF (rung (S n))) (rt (rung (S n))) (rt (rung (S n))))
            (qx_of (rF (rung n)) (rt (rung n)))
  (* и он не лежит в образе ступени n *)
  /\ (forall a, ~ fld_eq (rF (rung (S n))) (rt (rung (S n))) (qx_of (rF (rung n)) a)).
Proof.
  intro n. destruct (step_embedding (rung n)) as [Hi [_ [Ha [Hm H1]]]].
  split; [ exact Hi | ]. split; [ exact Ha | ]. split; [ exact Hm | ]. split; [ exact H1 | ].
  split; [ exact (r_ns (rung n)) | ].
  split; [ exact (qx_root_sq (rF (rung n)) (rt (rung n))) | ].
  exact (qx_root_not_in_base (rF (rung n)) (rt (rung n)) (r_ns (rung n))).
Qed.

(* {1, t_{n+1}} — базис ступени n + 1 над ступенью n: каждый шаг удваивает *)
Theorem radical_rung_basis : forall n : nat,
  (forall z, qx_eq (rF (rung n)) z (qx_lin (rF (rung n)) (rt (rung n)) (fst z) (snd z)))
  /\ (forall a b a' b',
        qx_eq (rF (rung n)) (qx_lin (rF (rung n)) (rt (rung n)) a b)
                            (qx_lin (rF (rung n)) (rt (rung n)) a' b')
        -> fld_eq (rF (rung n)) a a' /\ fld_eq (rF (rung n)) b b').
Proof. intro n. exact (qx_basis (rF (rung n)) (rt (rung n))). Qed.

(* ===================================================================== *)
(*  3. Подъём на любое число ступеней                                      *)
(* ===================================================================== *)

Fixpoint raise (n d : nat) : fld_car (rF (rung n)) -> fld_car (rF (rung (d + n))) :=
  match d return fld_car (rF (rung n)) -> fld_car (rF (rung (d + n))) with
  | O => fun x => x
  | S d' => fun x => qx_of (rF (rung (d' + n))) (raise n d' x)
  end.

(* ★ вложение ступени в любую следующую — инъективный гомоморфизм: элемент
     при подъёме не меняется *)
Theorem raise_embedding : forall n d : nat,
  (forall a b, fld_eq (rF (rung (d + n))) (raise n d a) (raise n d b) -> fld_eq (rF (rung n)) a b)
  /\ (forall a b, fld_eq (rF (rung n)) a b -> fld_eq (rF (rung (d + n))) (raise n d a) (raise n d b))
  /\ (forall a b, fld_eq (rF (rung (d + n))) (raise n d (fld_add (rF (rung n)) a b))
                         (fld_add (rF (rung (d + n))) (raise n d a) (raise n d b)))
  /\ (forall a b, fld_eq (rF (rung (d + n))) (raise n d (fld_mul (rF (rung n)) a b))
                         (fld_mul (rF (rung (d + n))) (raise n d a) (raise n d b)))
  /\ fld_eq (rF (rung (d + n))) (raise n d (fld_1 (rF (rung n)))) (fld_1 (rF (rung (d + n)))).
Proof.
  intros n d. induction d as [ | d [IHi [IHc [IHa [IHm IH1]]]] ].
  - pose proof (g_eq_refl (r_add_group (f_ring (rF (rung n))))) as Hrefl.
    split; [ intros a b H; exact H | ]. split; [ intros a b H; exact H | ].
    split; [ intros a b; apply Hrefl | ]. split; [ intros a b; apply Hrefl | apply Hrefl ].
  - destruct (step_embedding (rung (d + n))) as [Si [Sc [Sa [Sm S1]]]].
    pose proof (g_eq_trans (r_add_group (f_ring (rF (rung_step (rung (d + n))))))) as Htr.
    split; [ | split; [ | split; [ | split ] ] ].
    + intros a b H. apply IHi. apply Si. exact H.
    + intros a b H. apply Sc. apply IHc. exact H.
    + intros a b.
      apply Htr with (qx_of (rF (rung (d + n)))
                        (fld_add (rF (rung (d + n))) (raise n d a) (raise n d b))).
      * apply Sc. apply IHa.
      * apply Sa.
    + intros a b.
      apply Htr with (qx_of (rF (rung (d + n)))
                        (fld_mul (rF (rung (d + n))) (raise n d a) (raise n d b))).
      * apply Sc. apply IHm.
      * apply Sm.
    + apply Htr with (qx_of (rF (rung (d + n))) (fld_1 (rF (rung (d + n))))).
      * apply Sc. exact IH1.
      * exact S1.
Qed.

(* ===================================================================== *)
(*  4. Башня лежит в башне квадратичных расширений; греческих корней нет   *)
(* ===================================================================== *)

Lemma rung_in_tower : forall n : nat, QuadTower (rF (rung n)) (rung_iota n).
Proof.
  induction n as [ | n IH ].
  - exact qt_base.
  - exact (qt_step (rF (rung n)) (rung_iota n) (rt (rung n)) (r_ns (rung n)) IH).
Qed.

(* ни на одной ступени бесконечной башни нет корня ни одного из трёх
   кубических уравнений греческих задач *)
Theorem no_greek_roots_in_radical_tower : forall n : nat,
  (forall x : fld_car (rF (rung n)),
     ~ fld_eq (rF (rung n)) (fld_mul (rF (rung n)) x (fld_mul (rF (rung n)) x x))
              (rung_iota n 2)) /\
  (forall x : fld_car (rF (rung n)),
     ~ fld_eq (rF (rung n)) (fld_mul (rF (rung n)) x (fld_mul (rF (rung n)) x x))
              (fld_add (rF (rung n)) (fld_mul (rF (rung n)) (rung_iota n 3) x) (rung_iota n 1))) /\
  (forall x : fld_car (rF (rung n)),
     ~ fld_eq (rF (rung n))
              (fld_add (rF (rung n)) (fld_mul (rF (rung n)) x (fld_mul (rF (rung n)) x x))
                       (fld_mul (rF (rung n)) x x))
              (fld_add (rF (rung n)) (fld_mul (rF (rung n)) (rung_iota n 2) x) (rung_iota n 1))).
Proof.
  intro n. exact (greek_cubics_no_root_in_tower (rF (rung n)) (rung_iota n) (rung_in_tower n)).
Qed.

(* ===================================================================== *)
(*  5. Экземпляр записи AlgTower, ступени которого — поля                  *)
(* ===================================================================== *)

Lemma radical_cemb_inj : forall (n : nat) (x y : fld_car (rF (rung n))),
  qx_of (rF (rung n)) x = qx_of (rF (rung n)) y -> x = y.
Proof. intros n x y H. unfold qx_of in H. injection H as E. exact E. Qed.

Definition radical_tower : AlgebraicClosureProcess.AlgTower :=
  AlgebraicClosureProcess.Build_AlgTower
    (fun n => fld_car (rF (rung n))) (fun n => (2 ^ n)%nat)
    (fun n => qx_of (rF (rung n)))
    radical_cemb_inj AlgebraicClosureProcess.two_pow_grows.

(* прежние теоремы файла AlgebraicClosureProcess.v — на башне настоящих полей *)
Lemma radical_tower_is_process :
  (forall n, exists m, (AlgebraicClosureProcess.cdim radical_tower n
                        < AlgebraicClosureProcess.cdim radical_tower m)%nat)
  /\ (forall b, exists n, (b < AlgebraicClosureProcess.cdim radical_tower n)%nat)
  /\ (forall g : AlgebraicClosureProcess.Germ radical_tower,
        exists n (x : AlgebraicClosureProcess.carrier radical_tower n),
          g = AlgebraicClosureProcess.germ_of radical_tower n x).
Proof. exact (AlgebraicClosureProcess.closure_is_a_process radical_tower). Qed.

(* ===================================================================== *)
(*  6. Башня страницы: ℚ ⊂ ℚ[√2] ⊂ ℚ[√2, √3] ⊂ ℚ[√2, √3, √5]               *)
(* ===================================================================== *)

(* целое число строго между соседними квадратами — не квадрат *)
Lemma Z_not_square_between : forall n s m : Z,
  (0 <= s)%Z -> (s * s < n)%Z -> (n < (s + 1) * (s + 1))%Z -> (m * m)%Z <> n.
Proof.
  intros n s m Hs H1 H2 HE.
  assert (Habs : forall k : Z, (0 <= k)%Z -> (k * k)%Z = n -> False).
  { intros k Hk Ek. destruct (Z_le_gt_dec k s) as [Hle | Hgt].
    - assert ((k * k <= s * s)%Z) by (apply Z.mul_le_mono_nonneg; lia). lia.
    - assert (((s + 1) * (s + 1) <= k * k)%Z) by (apply Z.mul_le_mono_nonneg; lia). lia. }
  destruct (Z_le_gt_dec 0 m) as [P | N].
  - exact (Habs m P HE).
  - apply (Habs (- m)%Z); [ lia | rewrite Z.mul_opp_opp; exact HE ].
Qed.

Lemma no_sq_10 : forall r : Q, ~ r * r == 10.
Proof.
  intros r H.
  apply (Z_nonsquare_Q 10 (fun m => Z_not_square_between 10 3 m ltac:(lia) ltac:(lia) ltac:(lia)) r).
  exact H.
Qed.

Lemma no_sq_15 : forall r : Q, ~ r * r == 15.
Proof.
  intros r H.
  apply (Z_nonsquare_Q 15 (fun m => Z_not_square_between 15 3 m ltac:(lia) ltac:(lia) ltac:(lia)) r).
  exact H.
Qed.

Lemma no_sq_30 : forall r : Q, ~ r * r == 30.
Proof.
  intros r H.
  apply (Z_nonsquare_Q 30 (fun m => Z_not_square_between 30 5 m ltac:(lia) ltac:(lia) ltac:(lia)) r).
  exact H.
Qed.

(* ★ 5 — не квадрат в ℚ[√2, √3]: элемент с квадратом 5 каждая симметрия либо
     оставляет на месте, либо переводит в противоположный; остаётся один из
     случаев a, c√3, b√2, k√6, и каждый требует рационального корня из 5, 15,
     10 или 30 *)
Theorem five_nonsquare_in_E : forall u : E, ~ Eeq (Emul u u) (Eofq 5).
Proof.
  intros u H.
  assert (Hs : Eeq (Emul (a_sig u) (a_sig u)) (Emul u u)).
  { rewrite <- sig_mul. transitivity (a_sig (Eofq 5)); [ apply sig_compat; exact H | ].
    transitivity (Eofq 5); [ apply sig_fixes_base | symmetry; exact H ]. }
  assert (Hta : Eeq (Emul (a_tau u) (a_tau u)) (Emul u u)).
  { rewrite <- tau_mul. transitivity (a_tau (Eofq 5)); [ apply tau_compat; exact H | ].
    transitivity (Eofq 5); [ apply tau_fixes_base | symmetry; exact H ]. }
  destruct u as [a b c k].
  destruct H as [H0 _]. unfold Emul, Eofq in H0; simpl in H0.
  destruct (sqrt_in_E_pm _ _ Hs) as [Xs | Xs];
  destruct (sqrt_in_E_pm _ _ Hta) as [Xt | Xt];
    unfold Eeq, a_sig, a_tau, Eneg in Xs, Xt; simpl in Xs, Xt;
    destruct Xs as [S0 [S1 [S2 S3]]]; destruct Xt as [T0 [T1 [T2 T3]]].
  - (* b = k = 0, c = k = 0: a² = 5 *)
    assert (Hb : b == 0) by lra. assert (Hc : c == 0) by lra. assert (Hk : k == 0) by lra.
    rewrite Hb, Hc, Hk in H0. apply (IrreducibilityQ.sqrt5_from_test a).
    apply Qeq_trans with (a * a + 2 * (0 * 0) + 3 * (0 * 0) + 6 * (0 * 0)); [ ring | exact H0 ].
  - (* b = k = 0, a = b = 0: 3c² = 5 *)
    assert (Ha : a == 0) by lra. assert (Hb : b == 0) by lra. assert (Hk : k == 0) by lra.
    rewrite Ha, Hb, Hk in H0. apply (no_sq_15 (3 * c)).
    apply Qeq_trans with (3 * (0 * 0 + 2 * (0 * 0) + 3 * (c * c) + 6 * (0 * 0))); [ ring | ].
    rewrite H0. ring.
  - (* a = c = 0, c = k = 0: 2b² = 5 *)
    assert (Ha : a == 0) by lra. assert (Hc : c == 0) by lra. assert (Hk : k == 0) by lra.
    rewrite Ha, Hc, Hk in H0. apply (no_sq_10 (2 * b)).
    apply Qeq_trans with (2 * (0 * 0 + 2 * (b * b) + 3 * (0 * 0) + 6 * (0 * 0))); [ ring | ].
    rewrite H0. ring.
  - (* a = c = 0, a = b = 0: 6k² = 5 *)
    assert (Ha : a == 0) by lra. assert (Hb : b == 0) by lra. assert (Hc : c == 0) by lra.
    rewrite Ha, Hb, Hc in H0. apply (no_sq_30 (6 * k)).
    apply Qeq_trans with (6 * (0 * 0 + 2 * (0 * 0) + 3 * (0 * 0) + 6 * (k * k))); [ ring | ].
    rewrite H0. ring.
Qed.

(* число 5 как элемент поля ℚ[√2][√3] и то же утверждение о нём *)
Definition five_in_Q23 : fld_car Qsqrt2_sqrt3_field := ((5, 0), (0, 0)).

Theorem five_nonsquare_in_Q23 : fld_nonsquare Qsqrt2_sqrt3_field five_in_Q23.
Proof.
  intros z H. apply (five_nonsquare_in_E (of_pairs z)).
  apply (proj2 (to_pairs_eq _ _)).
  apply (g_eq_trans (r_add_group (f_ring Qsqrt2_sqrt3_field)))
    with (fld_mul Qsqrt2_sqrt3_field (to_pairs (of_pairs z)) (to_pairs (of_pairs z))).
  - apply to_pairs_mul.
  - rewrite to_of_pairs. exact H.
Qed.

(* третий этаж башни страницы: ℚ[√2, √3, √5] — поле *)
Definition Qsqrt235_field : Field :=
  QuadExt Qsqrt2_sqrt3_field five_in_Q23 five_nonsquare_in_Q23.

Lemma Qsqrt235_in_tower :
  QuadTower Qsqrt235_field (fun q => (((q, 0), (0, 0)), ((0, 0), (0, 0)))).
Proof.
  exact (qt_step Qsqrt2_sqrt3_field (fun q => ((q, 0), (0, 0))) five_in_Q23
                 five_nonsquare_in_Q23 Qsqrt2_sqrt3_in_tower).
Qed.

(* ★ три этажа башни страницы — поля, и каждый шаг собственный *)
Theorem page_tower_three_floors :
  QuadTower Qsqrt2_field (fun q => (q, 0))
  /\ QuadTower Qsqrt2_sqrt3_field (fun q => ((q, 0), (0, 0)))
  /\ QuadTower Qsqrt235_field (fun q => (((q, 0), (0, 0)), ((0, 0), (0, 0))))
  /\ (forall r : Q, ~ r * r == 2)
  /\ fld_nonsquare Qsqrt2_field three_in_Qsqrt2
  /\ fld_nonsquare Qsqrt2_sqrt3_field five_in_Q23.
Proof.
  split; [ exact Qsqrt2_in_tower | ].
  split; [ exact Qsqrt2_sqrt3_in_tower | ].
  split; [ exact Qsqrt235_in_tower | ].
  split; [ exact no_rational_sqrt2 | ].
  split; [ exact three_nonsquare_in_Qsqrt2 | exact five_nonsquare_in_Q23 ].
Qed.

(* ===================================================================== *)
(*  7. Свод                                                               *)
(* ===================================================================== *)

Theorem closure_process_tower : forall n : nat,
  (* ступень n лежит в башне квадратичных расширений над ℚ: она — поле *)
  QuadTower (rF (rung n)) (rung_iota n)
  (* на ней есть элемент без квадратного корня *)
  /\ (forall z, ~ fld_eq (rF (rung n)) (fld_mul (rF (rung n)) z z) (rt (rung n)))
  (* на следующей ступени корень есть, и в образ ступени n он не попадает *)
  /\ fld_eq (rF (rung (S n)))
            (fld_mul (rF (rung (S n))) (rt (rung (S n))) (rt (rung (S n))))
            (qx_of (rF (rung n)) (rt (rung n)))
  /\ (forall a, ~ fld_eq (rF (rung (S n))) (rt (rung (S n))) (qx_of (rF (rung n)) a))
  (* вложение в следующую ступень инъективно *)
  /\ (forall a b, fld_eq (rF (rung (S n))) (qx_of (rF (rung n)) a) (qx_of (rF (rung n)) b)
                  -> fld_eq (rF (rung n)) a b).
Proof.
  intro n. destruct (radical_tower_no_maximal_rung n) as [Hi [_ [_ [_ [Hns [Hsq Hni]]]]]].
  split; [ exact (rung_in_tower n) | ].
  split; [ exact Hns | ]. split; [ exact Hsq | ]. split; [ exact Hni | exact Hi ].
Qed.
