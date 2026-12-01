(** * QuadraticExtension.v — A quadratic extension of ANY field by a non-square is
      a field: the record [Field] of stdlib/RingField.v used as a working framework
      (Part XI, chapter 1: "field as a role-extension; degree as a rung")

    Elements: pairs (a, b) over the carrier of an arbitrary field F — finite data
              over the base; the adjoined symbol is the pair (0, 1).
    Roles:    F = role-base; d = role-radicand (an element of F that is not a
              square in F); (0, 1) = role-adjoined root, with the rule root^2 = d;
              a^2 - d b^2 = role-norm, by which the inverse is built;
              (a, b) |-> (a, -b) = role-conjugation.
    Rules:    (a,b) + (c,e) = (a+c, b+e); (a,b) (c,e) = (ac + d be, ae + bc);
              the norm is multiplicative; it vanishes only at zero EXACTLY because
              d is not a square in F; hence every non-zero pair is invertible.

    ============ E/R/R разбор ============
      Rules (L5): правила действий над парами; норма N(a + b√d) = a² − d b²
                  мультипликативна и обращается в нуль только на нуле — ровно
                  потому, что d не квадрат в базе; обратный строится по норме.
      Roles (L4): база F — роль-основание; d — роль-подкоренное; пара (0, 1) —
                  роль-присоединённый корень с правилом «в квадрате равен d»;
                  сопряжение — роль-симметрия расширения над базой.
      Elements  : пары элементов базы — конечные данные (L1 + P4).
    ДИАГНОСТИКА P4: «расширение» здесь не завершённый объект, взятый извне, а
    конструкция над уже имеющимся полем: тип пар и три правила. Над ℚ всё
    вычислимо; над произвольной записью [Field] равенство есть отношение без
    разрешающей процедуры, поэтому утверждения о нуле даны в отрицательной форме
    («ненулевой обратим», «норма ненулевого не нуль»).

    PROVED (all closed under the global context):
      - the laws of a commutative ring follow from the fields of the records
        [Group], [Ring] (commutativity of addition included: [fld_add_comm]);
        this registers the tactic [ring] for an arbitrary [Field] ([fld_rth]);
      - pairs over F with the rule root^2 = d form a commutative ring for EVERY d
        ([QuadExt_ring]); the norm is multiplicative ([qx_norm_mul]);
      - if d is not a square in F, the norm of a non-zero pair is non-zero
        ([qx_norm_nonzero]) and the pairs form a field: [QuadExt F d Hd : Field];
      - the base embeds injectively ([qx_of_hom], [qx_of_inj]) and is closed under
        inverse — a subfield ([qx_inv_in_base]); the adjoined pair
        squares to d ([qx_root_sq]) and is not in the base ([qx_root_not_in_base]);
      - {1, root} is a basis over the base: every pair is a + b root in exactly
        one way ([qx_basis]) — the extension has degree 2;
      - conjugation is an automorphism fixing the base, an involution, and sends
        the root to its opposite ([qx_conj_automorphism]);
      - the extension is non-trivial, 0 <> 1 ([QuadExt_nontrivial]);
      - two quadratic floors over ANY field: for d not a square in F and e not a
        square in F[root d], the four products {1, root d} x {1, root e} form a
        basis of F[root d][root e] over F ([tower2_basis]) — the tower law
        2 * 2 = 4 as a statement about bases.

    NOT claimed: the tower law for arbitrary extensions; invariance of dimension
    (that every basis has the same number of elements); extensions of degree
    other than 2; decidability of equality in an abstract [Field]; uniqueness of
    the quadratic extension up to isomorphism.

    STATUS: 43 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: November 2026
*)

From Stdlib Require Import Setoid Morphisms Ring Ring_theory.
From ToS Require Import stdlib.GroupTheory stdlib.RingField.

(* ===================================================================== *)
(*  Сокращения для записи Field (чистые обозначения, не новые объекты)     *)
(* ===================================================================== *)

Notation fld_car F := (g_carrier (r_add_group (f_ring F))).
Notation fld_eq F  := (g_eq (r_add_group (f_ring F))).
Notation fld_add F := (g_op (r_add_group (f_ring F))).
Notation fld_mul F := (r_mul (f_ring F)).
Notation fld_opp F := (g_inv (r_add_group (f_ring F))).
Notation fld_0 F   := (g_id (r_add_group (f_ring F))).
Notation fld_1 F   := (r_one (f_ring F)).

Definition fld_sub (F : Field) (x y : fld_car F) : fld_car F :=
  fld_add F x (fld_opp F y).

(* d не есть квадрат в поле F *)
Definition fld_nonsquare (F : Field) (d : fld_car F) : Prop :=
  forall r : fld_car F, ~ fld_eq F (fld_mul F r r) d.

Section QuadraticExtension.
  Variable F : Field.

  Local Notation K := (fld_car F).
  Local Notation G := (r_add_group (f_ring F)).
  Local Notation R := (f_ring F).
  Local Notation "x =f y" := (fld_eq F x y) (at level 70, no associativity).
  Local Notation "x +f y" := (fld_add F x y) (at level 50, left associativity).
  Local Notation "x *f y" := (fld_mul F x y) (at level 40, left associativity).
  Local Notation "-f x" := (fld_opp F x) (at level 35, right associativity).
  Local Notation zero := (fld_0 F).
  Local Notation one := (fld_1 F).
  Local Notation inv := (f_inv F).

  (* =================================================================== *)
  (*  1. Запись Field даёт коммутативное кольцо: тактика ring             *)
  (* =================================================================== *)

  Lemma fld_sth : Equivalence (fld_eq F).
  Proof.
    split.
    - exact (g_eq_refl G).
    - exact (g_eq_sym G).
    - exact (g_eq_trans G).
  Qed.

  Lemma fld_ext : ring_eq_ext (fld_add F) (fld_mul F) (fld_opp F) (fld_eq F).
  Proof.
    constructor.
    - intros x x' Hx y y' Hy. apply (g_op_compat G); assumption.
    - intros x x' Hx y y' Hy. apply (r_mul_compat R); assumption.
    - intros x x' Hx. apply (g_inv_compat G); assumption.
  Qed.

  #[local] Instance fld_eq_equiv : Equivalence (fld_eq F) := fld_sth.
  #[local] Instance fld_add_proper :
    Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_add F) := Radd_ext fld_ext.
  #[local] Instance fld_mul_proper :
    Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_mul F) := Rmul_ext fld_ext.
  #[local] Instance fld_opp_proper :
    Proper (fld_eq F ==> fld_eq F) (fld_opp F) := Ropp_ext fld_ext.

  Lemma fld_inv_proper : Proper (fld_eq F ==> fld_eq F) (f_inv F).
  Proof. intros x x' H. apply (f_inv_compat F). exact H. Qed.
  #[local] Existing Instance fld_inv_proper.

  Lemma fld_double : forall x : K, (one +f one) *f x =f x +f x.
  Proof.
    intro x. rewrite (r_distrib_r R one one x).
    rewrite (r_mul_one_l R x). reflexivity.
  Qed.

  (* Коммутативность сложения в записи Group не требуется; она следует из
     дистрибутивности и единицы: (1 + 1)(x + y), раскрытое двумя способами. *)
  Lemma fld_add_comm : forall x y : K, x +f y =f y +f x.
  Proof.
    intros x y.
    assert (H1 : (one +f one) *f (x +f y) =f (x +f y) +f (x +f y)) by apply fld_double.
    assert (H2 : (one +f one) *f (x +f y) =f (x +f x) +f (y +f y)).
    { rewrite (r_distrib_l R (one +f one) x y).
      rewrite (fld_double x), (fld_double y). reflexivity. }
    rewrite H1 in H2.
    rewrite (g_assoc G x y (x +f y)), (g_assoc G x x (y +f y)) in H2.
    apply (g_cancel_l G) in H2.
    rewrite <- (g_assoc G y x y), <- (g_assoc G x y y) in H2.
    apply (g_cancel_r G) in H2.
    symmetry. exact H2.
  Qed.

  Lemma fld_rth :
    ring_theory zero one (fld_add F) (fld_mul F) (fld_sub F) (fld_opp F) (fld_eq F).
  Proof.
    constructor.
    - exact (g_id_l G).
    - exact fld_add_comm.
    - intros x y z. symmetry. apply (g_assoc G).
    - exact (r_mul_one_l R).
    - exact (r_mul_comm R).
    - intros x y z. symmetry. apply (r_mul_assoc R).
    - exact (r_distrib_r R).
    - intros x y. reflexivity.
    - exact (g_inv_r G).
  Qed.

  Add Ring fld_ring : fld_rth (setoid fld_sth fld_ext).

  (* В поле нет делителей нуля — в отрицательной форме (равенство в записи
     Field есть отношение без разрешающей процедуры). *)
  Lemma fld_no_zero_div : forall x y : K, x *f y =f zero -> ~ x =f zero -> y =f zero.
  Proof.
    intros x y H Hx.
    transitivity ((x *f inv x) *f y).
    { rewrite (f_inv_r F x Hx). ring. }
    transitivity (inv x *f (x *f y)); [ ring | ].
    rewrite H. ring.
  Qed.

  Lemma fld_sq_zero : forall x : K, x *f x =f zero -> ~ ~ x =f zero.
  Proof. intros x H Hn. apply Hn. exact (fld_no_zero_div x x H Hn). Qed.

  (* Если 1 = 0, то все элементы равны нулю. *)
  Lemma fld_trivial_all_zero : one =f zero -> forall x : K, x =f zero.
  Proof.
    intros H x. transitivity (one *f x); [ ring | ]. rewrite H. ring.
  Qed.

  (* =================================================================== *)
  (*  2. Пары над F с правилом «корень в квадрате равен d»                *)
  (* =================================================================== *)

  Variable d : K.

  Definition qx_eq (z w : K * K) : Prop := fst z =f fst w /\ snd z =f snd w.
  Definition qx_add (z w : K * K) : K * K := (fst z +f fst w, snd z +f snd w).
  Definition qx_opp (z : K * K) : K * K := (-f fst z, -f snd z).
  Definition qx_mul (z w : K * K) : K * K :=
    (fst z *f fst w +f d *f (snd z *f snd w), fst z *f snd w +f snd z *f fst w).
  Definition qx_0 : K * K := (zero, zero).
  Definition qx_1 : K * K := (one, zero).

  (* норма N(a + b√d) = a² − d b² и сопряжение a + b√d ↦ a − b√d *)
  Definition qx_norm (z : K * K) : K :=
    fld_sub F (fst z *f fst z) (d *f (snd z *f snd z)).
  Definition qx_conj (z : K * K) : K * K := (fst z, -f snd z).
  (* обратный: сопряжённый, делённый на норму *)
  Definition qx_inv (z : K * K) : K * K :=
    (fst z *f inv (qx_norm z), (-f snd z) *f inv (qx_norm z)).

  (* вложение базы и присоединённый корень *)
  Definition qx_of (a : K) : K * K := (a, zero).
  Definition qx_root : K * K := (zero, one).

  Lemma qx_eq_refl : forall z, qx_eq z z.
  Proof. intros [a b]. split; reflexivity. Qed.

  Lemma qx_eq_sym : forall z w, qx_eq z w -> qx_eq w z.
  Proof. intros z w [H1 H2]. split; symmetry; assumption. Qed.

  Lemma qx_eq_trans : forall z w v, qx_eq z w -> qx_eq w v -> qx_eq z v.
  Proof.
    intros z w v [H1 H2] [K1 K2].
    split; [ rewrite H1; exact K1 | rewrite H2; exact K2 ].
  Qed.

  Lemma qx_add_compat : forall z z' w w',
    qx_eq z z' -> qx_eq w w' -> qx_eq (qx_add z w) (qx_add z' w').
  Proof.
    intros z z' w w' [H1 H2] [K1 K2]. unfold qx_eq, qx_add; cbn [fst snd].
    rewrite H1, H2, K1, K2. split; reflexivity.
  Qed.

  Lemma qx_opp_compat : forall z z', qx_eq z z' -> qx_eq (qx_opp z) (qx_opp z').
  Proof.
    intros z z' [H1 H2]. unfold qx_eq, qx_opp; cbn [fst snd].
    rewrite H1, H2. split; reflexivity.
  Qed.

  Lemma qx_mul_compat : forall z z' w w',
    qx_eq z z' -> qx_eq w w' -> qx_eq (qx_mul z w) (qx_mul z' w').
  Proof.
    intros z z' w w' [H1 H2] [K1 K2]. unfold qx_eq, qx_mul; cbn [fst snd].
    rewrite H1, H2, K1, K2. split; reflexivity.
  Qed.

  Lemma qx_add_assoc : forall z w v,
    qx_eq (qx_add (qx_add z w) v) (qx_add z (qx_add w v)).
  Proof.
    intros [a b] [c e] [g h]. unfold qx_eq, qx_add; cbn [fst snd]. split; ring.
  Qed.

  Lemma qx_add_0_l : forall z, qx_eq (qx_add qx_0 z) z.
  Proof. intros [a b]. unfold qx_eq, qx_add, qx_0; cbn [fst snd]. split; ring. Qed.

  Lemma qx_opp_l : forall z, qx_eq (qx_add (qx_opp z) z) qx_0.
  Proof.
    intros [a b]. unfold qx_eq, qx_add, qx_opp, qx_0; cbn [fst snd]. split; ring.
  Qed.

  Lemma qx_mul_assoc : forall z w v,
    qx_eq (qx_mul (qx_mul z w) v) (qx_mul z (qx_mul w v)).
  Proof.
    intros [a b] [c e] [g h]. unfold qx_eq, qx_mul; cbn [fst snd]. split; ring.
  Qed.

  Lemma qx_mul_comm : forall z w, qx_eq (qx_mul z w) (qx_mul w z).
  Proof. intros [a b] [c e]. unfold qx_eq, qx_mul; cbn [fst snd]. split; ring. Qed.

  Lemma qx_mul_1_l : forall z, qx_eq (qx_mul qx_1 z) z.
  Proof. intros [a b]. unfold qx_eq, qx_mul, qx_1; cbn [fst snd]. split; ring. Qed.

  Lemma qx_distrib_l : forall z w v,
    qx_eq (qx_mul z (qx_add w v)) (qx_add (qx_mul z w) (qx_mul z v)).
  Proof.
    intros [a b] [c e] [g h]. unfold qx_eq, qx_mul, qx_add; cbn [fst snd].
    split; ring.
  Qed.

  (* Пары — коммутативное кольцо при ВСЯКОМ d. *)
  Definition QuadExt_group : Group :=
    mkGroup (K * K) qx_eq qx_add qx_0 qx_opp
            qx_eq_refl qx_eq_sym qx_eq_trans qx_add_compat qx_opp_compat
            qx_add_assoc qx_add_0_l qx_opp_l.

  Definition QuadExt_ring : Ring :=
    mkRing QuadExt_group qx_mul qx_1
           qx_mul_compat qx_mul_assoc qx_mul_comm qx_mul_1_l qx_distrib_l.

  (* =================================================================== *)
  (*  3. Норма и сопряжение                                               *)
  (* =================================================================== *)

  Lemma qx_norm_compat : forall z z', qx_eq z z' -> qx_norm z =f qx_norm z'.
  Proof.
    intros z z' [H1 H2]. unfold qx_norm, fld_sub. rewrite H1, H2. reflexivity.
  Qed.

  (* Норма мультипликативна. *)
  Lemma qx_norm_mul : forall z w, qx_norm (qx_mul z w) =f qx_norm z *f qx_norm w.
  Proof. intros [a b] [c e]. unfold qx_norm, qx_mul; cbn [fst snd]. ring. Qed.

  (* z · сопряжённое(z) = норма(z), вложенная из базы. *)
  Lemma qx_mul_conj : forall z, qx_eq (qx_mul z (qx_conj z)) (qx_of (qx_norm z)).
  Proof.
    intros [a b]. unfold qx_eq, qx_mul, qx_conj, qx_of, qx_norm; cbn [fst snd].
    split; ring.
  Qed.

  (* Сопряжение — автоморфизм над базой, инволюция; корень переходит в
     противоположный. *)
  Theorem qx_conj_automorphism :
    (forall z w, qx_eq z w -> qx_eq (qx_conj z) (qx_conj w)) /\
    (forall z w, qx_eq (qx_conj (qx_add z w)) (qx_add (qx_conj z) (qx_conj w))) /\
    (forall z w, qx_eq (qx_conj (qx_mul z w)) (qx_mul (qx_conj z) (qx_conj w))) /\
    (forall a, qx_eq (qx_conj (qx_of a)) (qx_of a)) /\
    (forall z, qx_eq (qx_conj (qx_conj z)) z) /\
    qx_eq (qx_conj qx_root) (qx_opp qx_root).
  Proof.
    split; [ | split; [ | split; [ | split; [ | split ] ] ] ].
    - intros z w [H1 H2]. unfold qx_eq, qx_conj; cbn [fst snd].
      rewrite H1, H2. split; reflexivity.
    - intros [a b] [c e]. unfold qx_eq, qx_conj, qx_add; cbn [fst snd]. split; ring.
    - intros [a b] [c e]. unfold qx_eq, qx_conj, qx_mul; cbn [fst snd]. split; ring.
    - intro a. unfold qx_eq, qx_conj, qx_of; cbn [fst snd]. split; ring.
    - intros [a b]. unfold qx_eq, qx_conj; cbn [fst snd]. split; ring.
    - unfold qx_eq, qx_conj, qx_opp, qx_root; cbn [fst snd]. split; ring.
  Qed.

  (* =================================================================== *)
  (*  4. Вложение базы, присоединённый корень, базис {1, корень}          *)
  (* =================================================================== *)

  (* Вложение базы сохраняет действия и единицу. *)
  Lemma qx_of_hom :
    (forall a b, qx_eq (qx_of (a +f b)) (qx_add (qx_of a) (qx_of b))) /\
    (forall a b, qx_eq (qx_of (a *f b)) (qx_mul (qx_of a) (qx_of b))) /\
    qx_eq (qx_of one) qx_1 /\ qx_eq (qx_of zero) qx_0.
  Proof.
    split; [ | split; [ | split ] ].
    - intros a b. unfold qx_eq, qx_of, qx_add; cbn [fst snd]. split; ring.
    - intros a b. unfold qx_eq, qx_of, qx_mul; cbn [fst snd]. split; ring.
    - apply qx_eq_refl.
    - apply qx_eq_refl.
  Qed.

  (* Вложение базы инъективно. *)
  Lemma qx_of_inj : forall a b, qx_eq (qx_of a) (qx_of b) -> a =f b.
  Proof. intros a b [H _]. exact H. Qed.

  (* Присоединённый корень в квадрате равен d. *)
  Lemma qx_root_sq : qx_eq (qx_mul qx_root qx_root) (qx_of d).
  Proof. unfold qx_eq, qx_mul, qx_root, qx_of; cbn [fst snd]. split; ring. Qed.

  (* a + b·корень, a и b из базы *)
  Definition qx_lin (a b : K) : K * K := qx_add (qx_of a) (qx_mul (qx_of b) qx_root).

  Lemma qx_lin_coords : forall a b, qx_eq (qx_lin a b) (a, b).
  Proof.
    intros a b. unfold qx_eq, qx_lin, qx_add, qx_mul, qx_of, qx_root; cbn [fst snd].
    split; ring.
  Qed.

  (* {1, корень} — базис расширения над базой: всякая пара есть a + b·корень,
     и притом единственным образом. Степень расширения равна 2. *)
  Theorem qx_basis :
    (forall z, qx_eq z (qx_lin (fst z) (snd z))) /\
    (forall a b a' b', qx_eq (qx_lin a b) (qx_lin a' b') -> a =f a' /\ b =f b').
  Proof.
    split.
    - intros [a b]. cbn [fst snd]. apply qx_eq_sym. apply qx_lin_coords.
    - intros a b a' b' H.
      assert (H' : qx_eq (a, b) (a', b')).
      { apply qx_eq_trans with (qx_lin a b); [ apply qx_eq_sym, qx_lin_coords | ].
        apply qx_eq_trans with (qx_lin a' b'); [ exact H | apply qx_lin_coords ]. }
      exact H'.
  Qed.

  (* =================================================================== *)
  (*  5. Если d — не квадрат в F, пары образуют поле                      *)
  (* =================================================================== *)

  Hypothesis Hd : fld_nonsquare F d.

  (* Неквадрат есть только в нетривиальном поле: 0 ≠ 1. *)
  Lemma fld_nonsquare_nontrivial : ~ one =f zero.
  Proof.
    intro H. apply (Hd zero).
    transitivity (fld_0 F); [ ring | ]. symmetry. apply (fld_trivial_all_zero H).
  Qed.

  (* x² = d y² возможно только при x = y = 0 (в отрицательной форме). *)
  Lemma qx_form_zero : forall x y : K,
    x *f x =f d *f (y *f y) -> ~ ~ (x =f zero /\ y =f zero).
  Proof.
    intros x y H Hn.
    assert (Hy : ~ ~ y =f zero).
    { intro Hy. apply (Hd (x *f inv y)).
      transitivity ((x *f x) *f (inv y *f inv y)); [ ring | ].
      rewrite H.
      transitivity (d *f ((y *f inv y) *f (y *f inv y))); [ ring | ].
      rewrite (f_inv_r F y Hy). ring. }
    apply Hy. intro Hy0.
    assert (Hx : ~ ~ x =f zero).
    { apply fld_sq_zero. rewrite H, Hy0. ring. }
    apply Hx. intro Hx0. apply Hn. split; assumption.
  Qed.

  (* Норма ненулевой пары не равна нулю — здесь и работает неквадратность d. *)
  Lemma qx_norm_nonzero : forall z, ~ qx_eq z qx_0 -> ~ qx_norm z =f zero.
  Proof.
    intros [a b] Hz HN. unfold qx_norm in HN; cbn [fst snd] in HN.
    apply (qx_form_zero a b).
    - transitivity (fld_sub F (a *f a) (d *f (b *f b)) +f d *f (b *f b)); [ ring | ].
      rewrite HN. ring.
    - exact Hz.
  Qed.

  Lemma qx_inv_compat : forall z z', qx_eq z z' -> qx_eq (qx_inv z) (qx_inv z').
  Proof.
    intros z z' Hz. pose proof (qx_norm_compat z z' Hz) as HN.
    destruct Hz as [H1 H2]. unfold qx_eq, qx_inv; cbn [fst snd].
    rewrite HN, H1, H2. split; reflexivity.
  Qed.

  (* Всякая ненулевая пара обратима. *)
  Lemma qx_inv_r : forall z, ~ qx_eq z qx_0 -> qx_eq (qx_mul z (qx_inv z)) qx_1.
  Proof.
    intros z Hz. pose proof (qx_norm_nonzero z Hz) as HN.
    pose proof (f_inv_r F (qx_norm z) HN) as Hinv.
    destruct z as [a b]. unfold qx_eq, qx_mul, qx_inv, qx_1; cbn [fst snd].
    set (n := qx_norm (a, b)) in *.
    split.
    - transitivity (fld_sub F (a *f a) (d *f (b *f b)) *f inv n); [ ring | ].
      exact Hinv.
    - ring.
  Qed.

  (* Обратный к элементу базы лежит в базе: база — подполе расширения. *)
  Lemma qx_inv_in_base : forall z, snd z =f zero -> snd (qx_inv z) =f zero.
  Proof.
    intros [a b] H. cbn [fst snd] in H. unfold qx_inv; cbn [fst snd].
    set (n := inv (qx_norm (a, b))). rewrite H. ring.
  Qed.

  (* КВАДРАТИЧНОЕ РАСШИРЕНИЕ ПОЛЯ ПО НЕКВАДРАТУ ЕСТЬ ПОЛЕ. *)
  Definition QuadExt : Field := mkField QuadExt_ring qx_inv qx_inv_compat qx_inv_r.

  (* Расширение нетривиально: 0 ≠ 1. *)
  Lemma QuadExt_nontrivial : ~ qx_eq qx_1 qx_0.
  Proof. intros [H _]. exact (fld_nonsquare_nontrivial H). Qed.

  (* Присоединённый корень не лежит в базе. *)
  Lemma qx_root_not_in_base : forall a : K, ~ qx_eq qx_root (qx_of a).
  Proof. intros a [_ H]. exact (fld_nonsquare_nontrivial H). Qed.

  (* Расширение собственное: в базе d не квадрат, в расширении — квадрат. *)
  Theorem qx_proper :
    (forall a : K, ~ a *f a =f d) /\ (exists z, qx_eq (qx_mul z z) (qx_of d)).
  Proof. split; [ exact Hd | exists qx_root; exact qx_root_sq ]. Qed.

End QuadraticExtension.

(* ===================================================================== *)
(*  6. Два квадратичных этажа над любым полем: закон башни 2 · 2 = 4       *)
(*     как утверждение о базисах                                           *)
(* ===================================================================== *)

Section Tower2.
  Variable F : Field.
  Variable d : fld_car F.
  Hypothesis Hd : fld_nonsquare F d.

  (* нижний этаж L = F[√d] *)
  Definition tower2_low : Field := QuadExt F d Hd.

  Variable e : fld_car tower2_low.
  Hypothesis He : fld_nonsquare tower2_low e.

  (* верхний этаж M = L[√e] *)
  Definition tower2_top : Field := QuadExt tower2_low e He.

  Local Notation K := (fld_car F).
  Local Notation L := tower2_low.
  Local Notation M := tower2_top.

  #[local] Instance t2_eq_equiv : Equivalence (fld_eq F) := fld_sth F.
  #[local] Instance t2_add_proper :
    Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_add F) := Radd_ext (fld_ext F).
  #[local] Instance t2_mul_proper :
    Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_mul F) := Rmul_ext (fld_ext F).
  #[local] Instance t2_opp_proper :
    Proper (fld_eq F ==> fld_eq F) (fld_opp F) := Ropp_ext (fld_ext F).
  Add Ring t2_ring : (fld_rth F) (setoid (fld_sth F) (fld_ext F)).

  (* элементы верхнего этажа: вложение базы, √d, √e *)
  Definition t2_of (a : K) : fld_car M := qx_of L (qx_of F a).
  Definition t2_rd : fld_car M := qx_of L (qx_root F).
  Definition t2_re : fld_car M := qx_root L.

  (* a·1·1 + b·√d·1 + c·1·√e + k·√d·√e, коэффициенты из базы F *)
  Definition t2_comb (a b c k : K) : fld_car M :=
    fld_add M (fld_add M (t2_of a) (fld_mul M (t2_of b) t2_rd))
              (fld_add M (fld_mul M (t2_of c) t2_re)
                         (fld_mul M (t2_of k) (fld_mul M t2_rd t2_re))).

  Lemma t2_comb_coords : forall a b c k : K,
    fld_eq M (t2_comb a b c k) ((a, b), (c, k)).
  Proof.
    intros a b c k.
    unfold t2_comb, t2_of, t2_rd, t2_re.
    cbn. unfold qx_eq, qx_add, qx_mul, qx_of, qx_root, qx_0, qx_1.
    cbn. unfold qx_eq, qx_add, qx_mul, qx_of, qx_root, qx_0, qx_1. cbn [fst snd].
    repeat split; ring.
  Qed.

  (* √d и √e в верхнем этаже — корни из d и из e. *)
  Lemma t2_roots :
    fld_eq M (fld_mul M t2_rd t2_rd) (t2_of d) /\
    fld_eq M (fld_mul M t2_re t2_re) (qx_of L e).
  Proof.
    unfold t2_rd, t2_re, t2_of.
    cbn. unfold qx_eq, qx_add, qx_mul, qx_of, qx_root, qx_0, qx_1.
    cbn. unfold qx_eq, qx_add, qx_mul, qx_of, qx_root, qx_0, qx_1. cbn [fst snd].
    repeat split; ring.
  Qed.

  (* ЗАКОН БАШНИ ДЛЯ ДВУХ КВАДРАТИЧНЫХ ЭТАЖЕЙ. Базис нижнего этажа над F —
     {1, √d}, базис верхнего над нижним — {1, √e} (qx_basis); четыре их
     попарных произведения {1, √d, √e, √d·√e} — базис верхнего этажа над F:
     всякий элемент есть их комбинация с коэффициентами из F, и притом
     единственным образом. *)
  Theorem tower2_basis :
    (forall z : fld_car M,
       fld_eq M z (t2_comb (fst (fst z)) (snd (fst z)) (fst (snd z)) (snd (snd z)))) /\
    (forall a b c k a' b' c' k' : K,
       fld_eq M (t2_comb a b c k) (t2_comb a' b' c' k') ->
       fld_eq F a a' /\ fld_eq F b b' /\ fld_eq F c c' /\ fld_eq F k k').
  Proof.
    split.
    - intros [[a b] [c k]]. cbn [fst snd].
      apply (g_eq_sym (r_add_group (f_ring M))). apply t2_comb_coords.
    - intros a b c k a' b' c' k' H.
      assert (H' : fld_eq M ((a, b), (c, k)) ((a', b'), (c', k'))).
      { apply (g_eq_trans (r_add_group (f_ring M))) with (t2_comb a b c k).
        - apply (g_eq_sym (r_add_group (f_ring M))). apply t2_comb_coords.
        - apply (g_eq_trans (r_add_group (f_ring M))) with (t2_comb a' b' c' k').
          + exact H.
          + apply t2_comb_coords. }
      destruct H' as [[H1 H2] [H3 H4]]. cbn [fst snd] in *.
      split; [ exact H1 | split; [ exact H2 | split; [ exact H3 | exact H4 ] ] ].
  Qed.

End Tower2.
