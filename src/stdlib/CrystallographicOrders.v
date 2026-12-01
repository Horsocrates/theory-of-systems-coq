(** * CrystallographicOrders.v — The crystallographic restriction as a theorem about
      the ORDER of an integer 2x2 matrix: it is exactly 1, 2, 3, 4 or 6
      (Part XI, chapter 3)

    Elements: integer 2x2 matrices (four integers), their powers, trace and
              determinant; a rational trace value x with the trace sequence
              tau_0 = 2, tau_1 = x, tau_(k+2) = x tau_(k+1) - tau_k; five
              matrices of orders 1, 2, 3, 4, 6; the golden value in Q[sqrt5].
    Roles:    the order of a matrix = role-first return to the identity; the
              trace = role-invariant that decides the order; determinant +-1 =
              role-invertibility over Z, forced by finite order; orders 5 and
              >= 7 = role-forbidden; trace 2 with A <> I = role-process that
              never returns.
    Rules:    Cayley-Hamilton A^2 = (tr A) A - (det A) I; hence the trace of the
              k-th power obeys the recurrence of tau; A^n = I with det 1 forces
              -2 <= tr A <= 2; each of the five traces fixes the order;
              det -1 with finite order forces A^2 = I.

    ============ E/R/R разбор ============
      Rules (L5): Кэли–Гамильтон A² = (tr A)·A − (det A)·I; поэтому след k-й
                  степени подчиняется рекурренте τ; из Aⁿ = I при определителе 1
                  следует −2 ≤ tr A ≤ 2; каждое из пяти значений следа задаёт
                  порядок (2 ↦ 1, −2 ↦ 2, −1 ↦ 3, 0 ↦ 4, 1 ↦ 6); при
                  определителе −1 конечный порядок даёт A² = I.
      Roles (L4): порядок матрицы — роль-первый возврат к единичной; след —
                  роль-инвариант, решающий порядок; определитель ±1 —
                  роль-обратимость над ℤ, вынужденная конечным порядком; порядки
                  5 и ≥ 7 — роль-запрещённое; след 2 при A ≠ I — роль-процесс,
                  который не возвращается (Aᵏ = k·A − (k−1)·I).
      Elements  : матрица — четыре целых числа (L1 + P4); степень — конечное
                  произведение; пять матриц-свидетелей.
    ДИАГНОСТИКА P4: «все целочисленные матрицы конечного порядка» не собраны в
    завершённый объект: теорема — утверждение о всякой матрице с конечным
    списком из пяти порядков в ответе. Решётки как объекта здесь нет: что
    симметрия плоской решётки в её базисе есть целочисленная матрица — чтение
    вне формализации; косинуса нет — вместо «след равен 2cos(2π/n)» доказана
    таблица «след — порядок».

    PROVED (all closed under the global context):
      - over Q: a return of the trace sequence to 2 forces -2 <= x <= 2
        ([tau_closing_bound]); the theorem [crystallographic_restriction] of
        CrystallographicRestriction.v without its premises on the fraction and
        on the bounds ([closing_trace_values]); the trace order — the first
        return — is 1, 2, 3, 4 or 6, and each occurs ([trace_orders_exactly]);
        a return at step n is not the order ([closing_is_not_order]);
      - in Q[sqrt5] the golden value (sqrt5 - 1)/2 has trace order 5
        ([golden_trace_order_5]);
      - integer matrices: Cayley-Hamilton ([cayley_hamilton]); the trace of the
        k-th power obeys the recurrence ([tr_pow_rec]) and, for determinant 1,
        equals the sequence cheb of CrystallographicTrace.v ([tr_pow_cheb]) and
        the sequence tau ([tau_is_trace_of_power]) — the link that the two
        earlier files keep in comments;
      - determinant 1: finite order forces -2 <= tr A <= 2
        ([sl2z_finite_order_trace]); the table trace - order
        ([sl2z_order_trace]); the order is exactly one of 1, 2, 3, 4, 6
        ([sl2z_orders_exactly]); the matrix order is the trace order
        ([sl2z_order_is_trace_order]);
      - no premise on the determinant: finite order forces determinant +-1
        ([finite_order_det]); determinant -1 with finite order forces trace 0
        and A^2 = I ([det_minus_one_finite_order]); the order of ANY integer
        2x2 matrix of finite order is exactly one of 1, 2, 3, 4, 6
        ([integer_matrix_orders_exactly]); orders 5 and >= 7 do not occur
        ([no_integer_matrix_of_order_5], [no_integer_matrix_of_order_ge_7]).

    NOT claimed: a lattice as an object and the statement that a symmetry of a
    plane lattice is an integer matrix in a basis of the lattice; that the
    trace of a rotation of order n is 2 cos (2 pi / n) (no trigonometry here);
    matrices of size 3x3; real numbers.

    STATUS: 49 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: November 2026
*)

From Stdlib Require Import QArith ZArith Lia Lqa Compare_dec.
From Stdlib Require Qcanon.
From ToS Require stdlib.CrystallographicRestriction.
From ToS Require stdlib.CrystallographicTrace.
From ToS Require stdlib.ConstructiblePolygons.

Local Notation tau := CrystallographicRestriction.tau.
Local Notation cheb := CrystallographicTrace.cheb.
Local Notation altsign := CrystallographicTrace.altsign.

(* ===================================================================== *)
(*  1. Порядок следа над ℚ                                                 *)
(* ===================================================================== *)

Local Open Scope Q_scope.

Lemma tau_compat : forall x y : Q, x == y -> forall k, tau x k == tau y k.
Proof.
  intros x y Hxy.
  assert (H : forall k, tau x k == tau y k /\ tau x (S k) == tau y (S k)).
  { induction k as [ | k [IH1 IH2] ].
    - split; [ reflexivity | exact Hxy ].
    - split; [ exact IH2 | ].
      rewrite !CrystallographicRestriction.tau_rec. rewrite IH1, IH2, Hxy. reflexivity. }
  intro k. exact (proj1 (H k)).
Qed.

(* При x > 2 последовательность следов растёт и к 2 не возвращается. *)
Lemma tau_grow : forall x : Q, 2 < x ->
  forall k, 2 <= tau x k /\ tau x k < tau x (S k).
Proof.
  intros x Hx. induction k as [ | k [IH1 IH2] ].
  - change (tau x 1) with x. change (tau x 0) with 2. split; lra.
  - split; [ lra | ]. rewrite CrystallographicRestriction.tau_rec.
    set (T := tau x (S k)) in *. set (t := tau x k) in *.
    assert (Hp : 0 < (x - 2) * T) by (apply Qmult_lt_0_compat; lra).
    assert (E : x * T - t == (x - 2) * T + T + (T - t)) by ring.
    rewrite E. lra.
Qed.

(* знак (−1)^k *)
Definition tsgn (k : nat) : Q := if Nat.even k then 1 else - (1).

Lemma tsgn_S : forall k, tsgn (S k) == - tsgn k.
Proof.
  intro k. unfold tsgn. rewrite Nat.even_succ, <- Nat.negb_even.
  destruct (Nat.even k); cbn; ring.
Qed.

Lemma tsgn_cases : forall k, tsgn k == 1 \/ tsgn k == - (1).
Proof. intro k. unfold tsgn. destruct (Nat.even k); [ left | right ]; reflexivity. Qed.

Lemma tau_neg : forall (x : Q) (k : nat), tau (- x) k == tsgn k * tau x k.
Proof.
  intro x.
  assert (H : forall k, tau (- x) k == tsgn k * tau x k
                     /\ tau (- x) (S k) == tsgn (S k) * tau x (S k)).
  { induction k as [ | k [IH1 IH2] ].
    - split.
      + change (tau (- x) 0) with 2. change (tau x 0) with 2. unfold tsgn. cbn. ring.
      + change (tau (- x) 1) with (- x). change (tau x 1) with x. unfold tsgn. cbn. ring.
    - split; [ exact IH2 | ].
      rewrite !CrystallographicRestriction.tau_rec. rewrite IH1, IH2.
      rewrite (tsgn_S (S k)), (tsgn_S k). ring. }
  intro k. exact (proj1 (H k)).
Qed.

(* Возврат к 2 возможен только при −2 <= x <= 2: посылка теоремы
   crystallographic_restriction о границах следует из самого возврата. *)
Lemma tau_closing_bound : forall (x : Q) (n : nat),
  (1 <= n)%nat -> tau x n == 2 -> - (2) <= x /\ x <= 2.
Proof.
  intros x n Hn H. destruct n as [ | m ]; [ lia | ]. split.
  - destruct (Qlt_le_dec x (- (2))) as [Hlt | Hle]; [ exfalso | exact Hle ].
    assert (Hy : 2 < - x) by lra.
    destruct (tau_grow (- x) Hy m) as [G1 G2].
    pose proof (tau_neg x (S m)) as E. rewrite H in E.
    destruct (tsgn_cases (S m)) as [S1 | S1]; rewrite S1 in E; lra.
  - destruct (Qlt_le_dec 2 x) as [Hlt | Hle]; [ exfalso | exact Hle ].
    destruct (tau_grow x Hlt m) as [G1 G2]. lra.
Qed.

(* Теорема crystallographic_restriction без посылок о дроби s/t и о границах:
   рациональное значение следа, возвращающееся к 2, есть −2, −1, 0, 1 или 2. *)
Theorem closing_trace_values : forall x : Q,
  (exists n, (1 <= n)%nat /\ tau x n == 2) ->
  x == -2 \/ x == -1 \/ x == 0 \/ x == 1 \/ x == 2.
Proof.
  intros x [n [Hn H]].
  destruct (tau_closing_bound x n Hn H) as [Hlo Hhi].
  apply (CrystallographicRestriction.crystallographic_restriction
           x (Qnum (Qred x)) (Zpos (Qden (Qred x)))).
  - assert (E : x == Qred x) by (symmetry; apply Qred_correct).
    remember (Qred x) as y eqn:Ey. rewrite E. clear.
    destruct y as [s t]. unfold Qeq, Qmult, inject_Z. cbn. lia.
  - exact (Qcanon.Qred_identity2 _ (Qcanon.Qred_involutive x)).
  - reflexivity.
  - exact Hlo.
  - exact Hhi.
  - exists n. split; assumption.
Qed.

(* ПОРЯДОК СЛЕДА: первый номер n >= 1, на котором τ возвращается к 2. *)
Definition trace_order (x : Q) (n : nat) : Prop :=
  (1 <= n)%nat /\ tau x n == 2
  /\ forall k : nat, (1 <= k)%nat -> (k < n)%nat -> ~ tau x k == 2.

Lemma trace_order_compat : forall (x y : Q) (n : nat),
  x == y -> trace_order x n -> trace_order y n.
Proof.
  intros x y n Hxy (Hn & Hc & Hmin). split; [ exact Hn | split ].
  - rewrite <- (tau_compat x y Hxy n). exact Hc.
  - intros k H1 H2 Hk. apply (Hmin k H1 H2). rewrite (tau_compat x y Hxy k). exact Hk.
Qed.

Local Ltac bad_tau Hne E :=
  let HH := fresh "HH" in exfalso; apply (Hne _ E); intro HH; vm_compute in HH; discriminate.

(* Рациональный след конечного порядка имеет порядок 1, 2, 3, 4 или 6. *)
Theorem trace_order_only : forall (x : Q) (n : nat), trace_order x n ->
  (n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 6)%nat.
Proof.
  intros x n (Hn & Hc & Hmin).
  pose proof (closing_trace_values x (ex_intro _ n (conj Hn Hc))) as Hv.
  assert (Hle : forall (v : Q) (N : nat), x == v -> (1 <= N)%nat -> tau v N == 2 -> (n <= N)%nat).
  { intros v N Hxv HN HvN. destruct (le_lt_dec n N) as [L | L]; [ exact L | exfalso ].
    apply (Hmin N HN L). rewrite (tau_compat x v Hxv N). exact HvN. }
  assert (Hne : forall v : Q, x == v -> ~ tau v n == 2 -> False).
  { intros v Hxv Hv'. apply Hv'. rewrite <- (tau_compat x v Hxv n). exact Hc. }
  destruct Hv as [E | [E | [E | [E | E]]]].
  - assert (L : (n <= 2)%nat) by (apply (Hle _ 2%nat E); [ lia | vm_compute; reflexivity ]).
    assert (Hn' : (n = 1 \/ n = 2)%nat) by lia.
    destruct Hn' as [-> | ->]; [ bad_tau Hne E | tauto ].
  - assert (L : (n <= 3)%nat) by (apply (Hle _ 3%nat E); [ lia | vm_compute; reflexivity ]).
    assert (Hn' : (n = 1 \/ n = 2 \/ n = 3)%nat) by lia.
    destruct Hn' as [-> | [-> | ->]]; [ bad_tau Hne E | bad_tau Hne E | tauto ].
  - assert (L : (n <= 4)%nat) by (apply (Hle _ 4%nat E); [ lia | vm_compute; reflexivity ]).
    assert (Hn' : (n = 1 \/ n = 2 \/ n = 3 \/ n = 4)%nat) by lia.
    destruct Hn' as [-> | [-> | [-> | ->]]];
      [ bad_tau Hne E | bad_tau Hne E | bad_tau Hne E | tauto ].
  - assert (L : (n <= 6)%nat) by (apply (Hle _ 6%nat E); [ lia | vm_compute; reflexivity ]).
    assert (Hn' : (n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 5 \/ n = 6)%nat) by lia.
    destruct Hn' as [-> | [-> | [-> | [-> | [-> | ->]]]]];
      [ bad_tau Hne E | bad_tau Hne E | bad_tau Hne E | bad_tau Hne E | bad_tau Hne E | tauto ].
  - assert (L : (n <= 1)%nat) by (apply (Hle _ 1%nat E); [ lia | vm_compute; reflexivity ]).
    left. lia.
Qed.

Local Ltac small_k :=
  let k := fresh "k" in let H1 := fresh in let H2 := fresh in let HH := fresh in
  intros k H1 H2;
  do 6 (destruct k as [ | k ];
        [ first [ lia | intro HH; vm_compute in HH; discriminate ] | ]);
  lia.

(* Каждый из пяти порядков достигается — с проверкой, что раньше возврата нет. *)
Theorem trace_order_realized :
  trace_order 2 1 /\ trace_order (-2) 2 /\ trace_order (-1) 3
  /\ trace_order 0 4 /\ trace_order 1 6.
Proof.
  split; [ | split; [ | split; [ | split ] ] ];
    (split; [ lia | split; [ vm_compute; reflexivity | small_k ] ]).
Qed.

(* ПОРЯДОК РАЦИОНАЛЬНОГО СЛЕДА — РОВНО 1, 2, 3, 4 ИЛИ 6. *)
Theorem trace_orders_exactly : forall n : nat,
  (exists x : Q, trace_order x n) <-> (n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 6)%nat.
Proof.
  intro n. split.
  - intros [x H]. exact (trace_order_only x n H).
  - destruct trace_order_realized as (H1 & H2 & H3 & H4 & H6).
    intros [-> | [-> | [-> | [-> | ->]]]]; eexists; eassumption.
Qed.

Corollary no_trace_order_5 : ~ (exists x : Q, trace_order x 5).
Proof. intros [x H]. pose proof (trace_order_only x 5 H). lia. Qed.

(* Возврат к 2 на шаге n сам порядка не даёт: x = 2 возвращается на каждом шаге,
   x = −1 — и на шестом, x = −2 — и на четвёртом. *)
Lemma closing_is_not_order :
  (forall n : nat, tau 2 n == 2) /\ tau (-1) 6 == 2 /\ tau (-2) 4 == 2.
Proof.
  split; [ | split; vm_compute; reflexivity ].
  assert (H : forall n, tau 2 n == 2 /\ tau 2 (S n) == 2).
  { induction n as [ | n [IH1 IH2] ].
    - split; reflexivity.
    - split; [ exact IH2 | ]. rewrite CrystallographicRestriction.tau_rec, IH1, IH2. ring. }
  intro n. exact (proj1 (H n)).
Qed.

(* ---------------------------------------------------------------------- *)
(*  Порядок 5: нужное значение следа есть в ℚ[√5] и только там             *)
(* ---------------------------------------------------------------------- *)

(* Та же последовательность следов над парами ℚ[√5] (ConstructiblePolygons.v). *)
Fixpoint tau_sqrt5 (x : ConstructiblePolygons.RQ) (k : nat) : ConstructiblePolygons.RQ :=
  match k with
  | O => (2, 0)
  | S k' =>
    match k' with
    | O => x
    | S j => ConstructiblePolygons.radd
               (ConstructiblePolygons.rmul x (tau_sqrt5 x k'))
               (ConstructiblePolygons.rneg (tau_sqrt5 x j))
    end
  end.

(* Золотая величина g5 = (√5 − 1)/2 имеет порядок следа 5: τ₅(g5) = 2, а раньше
   возврата нет. Над ℚ порядка 5 нет (no_trace_order_5). *)
Theorem golden_trace_order_5 :
  ConstructiblePolygons.req (tau_sqrt5 ConstructiblePolygons.g5 5) (2, 0)
  /\ forall k : nat, (1 <= k)%nat -> (k < 5)%nat ->
       ~ ConstructiblePolygons.req (tau_sqrt5 ConstructiblePolygons.g5 k) (2, 0).
Proof.
  split; [ vm_compute; split; reflexivity | ].
  intros k H1 H2.
  do 5 (destruct k as [ | k ];
        [ first [ lia | intros [H _]; vm_compute in H; discriminate ] | ]).
  lia.
Qed.

(* ===================================================================== *)
(*  2. Целочисленные матрицы 2×2                                           *)
(* ===================================================================== *)

Local Open Scope Z_scope.

Record M2Z : Type := mkM { m11 : Z; m12 : Z; m21 : Z; m22 : Z }.

Definition M_id : M2Z := mkM 1 0 0 1.
Definition M_mul (A B : M2Z) : M2Z :=
  mkM (m11 A * m11 B + m12 A * m21 B) (m11 A * m12 B + m12 A * m22 B)
      (m21 A * m11 B + m22 A * m21 B) (m21 A * m12 B + m22 A * m22 B).
Fixpoint M_pow (A : M2Z) (k : nat) : M2Z :=
  match k with O => M_id | S j => M_mul A (M_pow A j) end.
Definition M_tr (A : M2Z) : Z := m11 A + m22 A.
Definition M_det (A : M2Z) : Z := m11 A * m22 A - m12 A * m21 A.

Lemma M_mul_id_r : forall A : M2Z, M_mul A M_id = A.
Proof. intros [a b c d]. unfold M_mul, M_id. cbn [m11 m12 m21 m22]. f_equal; ring. Qed.

Lemma M_mul_id_l : forall A : M2Z, M_mul M_id A = A.
Proof. intros [a b c d]. unfold M_mul, M_id. cbn [m11 m12 m21 m22]. f_equal; ring. Qed.

Lemma M_mul_assoc : forall A B C : M2Z, M_mul A (M_mul B C) = M_mul (M_mul A B) C.
Proof.
  intros [a b c d] [a' b' c' d'] [a'' b'' c'' d'']. unfold M_mul. cbn [m11 m12 m21 m22].
  f_equal; ring.
Qed.

Lemma M_det_mul : forall A B : M2Z, M_det (M_mul A B) = M_det A * M_det B.
Proof. intros [a b c d] [a' b' c' d']. unfold M_det, M_mul. cbn [m11 m12 m21 m22]. ring. Qed.

Lemma M_pow_add : forall (A : M2Z) (n m : nat),
  M_pow A (n + m) = M_mul (M_pow A n) (M_pow A m).
Proof.
  intros A n m. induction n as [ | n IH ].
  - cbn [M_pow Nat.add]. symmetry. apply M_mul_id_l.
  - cbn [M_pow Nat.add]. rewrite IH. apply M_mul_assoc.
Qed.

Lemma M_pow_sq : forall (A : M2Z) (n : nat), M_pow (M_mul A A) n = M_pow A (n + n).
Proof.
  intros A n. induction n as [ | n IH ]; [ reflexivity | ].
  replace (S n + S n)%nat with (S (S (n + n))) by lia.
  cbn [M_pow]. rewrite IH. symmetry. apply M_mul_assoc.
Qed.

(* Кэли–Гамильтон в рабочей форме: A·(A·P) = tr A · (A·P) − det A · P. *)
Lemma cayley_hamilton_left : forall A P : M2Z,
  M_mul A (M_mul A P) =
  mkM (M_tr A * m11 (M_mul A P) - M_det A * m11 P) (M_tr A * m12 (M_mul A P) - M_det A * m12 P)
      (M_tr A * m21 (M_mul A P) - M_det A * m21 P) (M_tr A * m22 (M_mul A P) - M_det A * m22 P).
Proof. intros [a b c d] [p q r s]. unfold M_mul, M_tr, M_det. cbn [m11 m12 m21 m22]. f_equal; ring. Qed.

(* КЭЛИ–ГАМИЛЬТОН: A² = (tr A)·A − (det A)·I. *)
Theorem cayley_hamilton : forall A : M2Z,
  M_mul A A = mkM (M_tr A * m11 A - M_det A) (M_tr A * m12 A)
                  (M_tr A * m21 A) (M_tr A * m22 A - M_det A).
Proof. intros [a b c d]. unfold M_mul, M_tr, M_det. cbn [m11 m12 m21 m22]. f_equal; ring. Qed.

(* След степени подчиняется рекурренте (при любом определителе). *)
Lemma tr_pow_rec : forall (A : M2Z) (k : nat),
  M_tr (M_pow A (S (S k))) = M_tr A * M_tr (M_pow A (S k)) - M_det A * M_tr (M_pow A k).
Proof.
  intros A k.
  change (M_pow A (S (S k))) with (M_mul A (M_mul A (M_pow A k))).
  rewrite cayley_hamilton_left.
  change (M_pow A (S k)) with (M_mul A (M_pow A k)).
  unfold M_tr. cbn [m11 m22]. ring.
Qed.

(* СЛЕД k-Й СТЕПЕНИ МАТРИЦЫ С ОПРЕДЕЛИТЕЛЕМ 1 ЕСТЬ cheb (tr A) k:
   связь, которая в CrystallographicTrace.v стоит комментарием. *)
Theorem tr_pow_cheb : forall A : M2Z, M_det A = 1 ->
  forall k : nat, M_tr (M_pow A k) = cheb (M_tr A) k.
Proof.
  intros A Hd.
  assert (H : forall k, M_tr (M_pow A k) = cheb (M_tr A) k
                     /\ M_tr (M_pow A (S k)) = cheb (M_tr A) (S k)).
  { induction k as [ | k [IH1 IH2] ].
    - split; [ reflexivity | ]. cbn [M_pow]. rewrite M_mul_id_r. reflexivity.
    - split; [ exact IH2 | ].
      rewrite tr_pow_rec, CrystallographicTrace.cheb_SS, IH1, IH2, Hd. ring. }
  intro k. exact (proj1 (H k)).
Qed.

(* Целочисленная матрица конечного порядка с определителем 1 имеет след из {−2,…,2}. *)
Theorem sl2z_finite_order_trace : forall (A : M2Z) (n : nat),
  M_det A = 1 -> (1 <= n)%nat -> M_pow A n = M_id -> -2 <= M_tr A <= 2.
Proof.
  intros A n Hd Hn Hp.
  pose proof (tr_pow_cheb A Hd n) as E. rewrite Hp in E. change (M_tr M_id) with 2 in E.
  destruct (Z_le_gt_dec 3 (M_tr A)) as [H3 | H3].
  - exfalso. apply (CrystallographicTrace.cheb_ne2 (M_tr A) (or_introl H3) n Hn).
    symmetry. exact E.
  - destruct (Z_le_gt_dec (M_tr A) (-3)) as [H4 | H4]; [ exfalso | lia ].
    apply (CrystallographicTrace.cheb_ne2 (M_tr A) (or_intror H4) n Hn). symmetry. exact E.
Qed.

(* Третья, четвёртая и шестая степени через след и определитель. *)
Lemma M_pow3 : forall A : M2Z,
  M_pow A 3 = mkM ((M_tr A * M_tr A - M_det A) * m11 A - M_tr A * M_det A)
                  ((M_tr A * M_tr A - M_det A) * m12 A)
                  ((M_tr A * M_tr A - M_det A) * m21 A)
                  ((M_tr A * M_tr A - M_det A) * m22 A - M_tr A * M_det A).
Proof. intros [a b c d]. cbv [M_pow M_mul M_id M_tr M_det m11 m12 m21 m22]. f_equal; ring. Qed.

Lemma M_pow4 : forall A : M2Z,
  M_pow A 4 =
  mkM ((M_tr A * M_tr A * M_tr A - 2 * M_tr A * M_det A) * m11 A
         - (M_tr A * M_tr A - M_det A) * M_det A)
      ((M_tr A * M_tr A * M_tr A - 2 * M_tr A * M_det A) * m12 A)
      ((M_tr A * M_tr A * M_tr A - 2 * M_tr A * M_det A) * m21 A)
      ((M_tr A * M_tr A * M_tr A - 2 * M_tr A * M_det A) * m22 A
         - (M_tr A * M_tr A - M_det A) * M_det A).
Proof. intros [a b c d]. cbv [M_pow M_mul M_id M_tr M_det m11 m12 m21 m22]. f_equal; ring. Qed.

Lemma M_pow6_sq : forall A : M2Z, M_pow A 6 = M_mul (M_pow A 3) (M_pow A 3).
Proof. intros [a b c d]. cbv [M_pow M_mul M_id M_tr M_det m11 m12 m21 m22]. f_equal; ring. Qed.

(* След 2: A^k = k·A − (k−1)·I — процесс, который не возвращается, если A ≠ I. *)
Lemma unip_pow : forall A : M2Z, M_tr A = 2 -> M_det A = 1 -> forall k : nat,
  M_pow A k = mkM (Z.of_nat k * m11 A - (Z.of_nat k - 1)) (Z.of_nat k * m12 A)
                  (Z.of_nat k * m21 A) (Z.of_nat k * m22 A - (Z.of_nat k - 1)).
Proof.
  intros A Ht Hd.
  assert (H : forall k,
    M_pow A k = mkM (Z.of_nat k * m11 A - (Z.of_nat k - 1)) (Z.of_nat k * m12 A)
                    (Z.of_nat k * m21 A) (Z.of_nat k * m22 A - (Z.of_nat k - 1))
    /\ M_pow A (S k) = mkM (Z.of_nat (S k) * m11 A - (Z.of_nat (S k) - 1))
                           (Z.of_nat (S k) * m12 A)
                           (Z.of_nat (S k) * m21 A)
                           (Z.of_nat (S k) * m22 A - (Z.of_nat (S k) - 1))).
  { induction k as [ | k [IH1 IH2] ].
    - split.
      + destruct A as [a b c d]. cbn [M_pow]. unfold M_id. cbn [m11 m12 m21 m22].
        change (Z.of_nat 0) with 0. f_equal; ring.
      + cbn [M_pow]. rewrite M_mul_id_r. destruct A as [a b c d]. cbn [m11 m12 m21 m22].
        change (Z.of_nat 1) with 1. f_equal; ring.
    - split; [ exact IH2 | ].
      change (M_pow A (S (S k))) with (M_mul A (M_mul A (M_pow A k))).
      rewrite cayley_hamilton_left, Ht, Hd.
      change (M_mul A (M_pow A k)) with (M_pow A (S k)).
      rewrite IH2, IH1. cbn [m11 m12 m21 m22].
      rewrite !Nat2Z.inj_succ. unfold Z.succ. f_equal; ring. }
  intro k. exact (proj1 (H k)).
Qed.

Lemma unip_finite_order_id : forall (A : M2Z) (n : nat),
  M_tr A = 2 -> M_det A = 1 -> (1 <= n)%nat -> M_pow A n = M_id -> A = M_id.
Proof.
  intros A n Ht Hd Hn Hp. rewrite (unip_pow A Ht Hd n) in Hp.
  destruct A as [a b c d]. cbn [m11 m12 m21 m22] in Hp. unfold M_id in Hp.
  injection Hp as E1 E2 E3 E4.
  assert (HN : 1 <= Z.of_nat n) by lia.
  set (N := Z.of_nat n) in *.
  assert (Ha : N * (a - 1) = 0) by lia.
  assert (Hdd : N * (d - 1) = 0) by lia.
  apply Z.mul_eq_0 in Ha. apply Z.mul_eq_0 in Hdd.
  apply Z.mul_eq_0 in E2. apply Z.mul_eq_0 in E3.
  unfold M_id. f_equal; lia.
Qed.

(* След −2: A^k = −(−1)^k·(k·A + (k−1)·I). *)
Lemma nunip_pow : forall A : M2Z, M_tr A = -2 -> M_det A = 1 -> forall k : nat,
  M_pow A k = mkM (- altsign k * (Z.of_nat k * m11 A + (Z.of_nat k - 1)))
                  (- altsign k * (Z.of_nat k * m12 A))
                  (- altsign k * (Z.of_nat k * m21 A))
                  (- altsign k * (Z.of_nat k * m22 A + (Z.of_nat k - 1))).
Proof.
  intros A Ht Hd.
  assert (H : forall k,
    M_pow A k = mkM (- altsign k * (Z.of_nat k * m11 A + (Z.of_nat k - 1)))
                    (- altsign k * (Z.of_nat k * m12 A))
                    (- altsign k * (Z.of_nat k * m21 A))
                    (- altsign k * (Z.of_nat k * m22 A + (Z.of_nat k - 1)))
    /\ M_pow A (S k) = mkM (- altsign (S k) * (Z.of_nat (S k) * m11 A + (Z.of_nat (S k) - 1)))
                           (- altsign (S k) * (Z.of_nat (S k) * m12 A))
                           (- altsign (S k) * (Z.of_nat (S k) * m21 A))
                           (- altsign (S k) * (Z.of_nat (S k) * m22 A + (Z.of_nat (S k) - 1)))).
  { induction k as [ | k [IH1 IH2] ].
    - split.
      + destruct A as [a b c d]. cbn [M_pow]. unfold M_id. cbn [m11 m12 m21 m22].
        change (Z.of_nat 0) with 0. change (altsign 0) with 1. f_equal; ring.
      + cbn [M_pow]. rewrite M_mul_id_r. destruct A as [a b c d]. cbn [m11 m12 m21 m22].
        change (Z.of_nat 1) with 1. change (altsign 1) with (-1). f_equal; ring.
    - split; [ exact IH2 | ].
      change (M_pow A (S (S k))) with (M_mul A (M_mul A (M_pow A k))).
      rewrite cayley_hamilton_left, Ht, Hd.
      change (M_mul A (M_pow A k)) with (M_pow A (S k)).
      rewrite IH2, IH1. cbn [m11 m12 m21 m22].
      rewrite !CrystallographicTrace.altsign_SS. rewrite !Nat2Z.inj_succ. unfold Z.succ.
      f_equal; ring. }
  intro k. exact (proj1 (H k)).
Qed.

Lemma nunip_finite_order : forall (A : M2Z) (n : nat),
  M_tr A = -2 -> M_det A = 1 -> (1 <= n)%nat -> M_pow A n = M_id -> A = mkM (-1) 0 0 (-1).
Proof.
  intros A n Ht Hd Hn Hp. rewrite (nunip_pow A Ht Hd n) in Hp.
  destruct A as [a b c d]. cbn [m11 m12 m21 m22] in Hp. unfold M_id in Hp.
  unfold M_tr in Ht. cbn [m11 m22] in Ht.
  injection Hp as E1 E2 E3 E4.
  assert (HN : 1 <= Z.of_nat n) by lia.
  set (N := Z.of_nat n) in *.
  assert (Hdv : d = -2 - a) by lia. subst d.
  destruct (CrystallographicTrace.altsign_pm1 n) as [Hs | Hs]; rewrite Hs in E1, E2, E3, E4.
  - assert (Ha : N * (a + 1) = 0) by lia.
    assert (Hb : N * b = 0) by lia.
    assert (Hc : N * c = 0) by lia.
    apply Z.mul_eq_0 in Ha. apply Z.mul_eq_0 in Hb. apply Z.mul_eq_0 in Hc.
    f_equal; lia.
  - exfalso. lia.
Qed.

(* ПОРЯДОК МАТРИЦЫ: первый номер n >= 1 с A^n = I. *)
Definition M_order (A : M2Z) (n : nat) : Prop :=
  (1 <= n)%nat /\ M_pow A n = M_id
  /\ forall k : nat, (1 <= k)%nat -> (k < n)%nat -> M_pow A k <> M_id.

(* ===================================================================== *)
(*  3. Определитель 1: таблица «след — порядок»                            *)
(* ===================================================================== *)

(* ТАБЛИЦА: у матрицы с определителем 1 и конечным порядком n пара (след, n)
   есть одна из (2, 1), (−2, 2), (−1, 3), (0, 4), (1, 6). *)
Theorem sl2z_order_trace : forall (A : M2Z) (n : nat), M_det A = 1 -> M_order A n ->
  (M_tr A = 2 /\ n = 1%nat) \/ (M_tr A = -2 /\ n = 2%nat) \/ (M_tr A = -1 /\ n = 3%nat)
  \/ (M_tr A = 0 /\ n = 4%nat) \/ (M_tr A = 1 /\ n = 6%nat).
Proof.
  intros A n Hd (Hn & Hp & Hmin).
  pose proof (sl2z_finite_order_trace A n Hd Hn Hp) as Ht.
  pose proof (tr_pow_cheb A Hd n) as Hc. rewrite Hp in Hc. change (M_tr M_id) with 2 in Hc.
  assert (Hle : forall N : nat, (1 <= N)%nat -> M_pow A N = M_id -> (n <= N)%nat).
  { intros N HN HpN. destruct (le_lt_dec n N) as [L | L]; [ exact L | exfalso ].
    exact (Hmin N HN L HpN). }
  assert (T : M_tr A = -2 \/ M_tr A = -1 \/ M_tr A = 0 \/ M_tr A = 1 \/ M_tr A = 2) by lia.
  destruct T as [T | [T | [T | [T | T]]]]; rewrite T in Hc.
  - right; left. split; [ exact T | ].
    pose proof (nunip_finite_order A n T Hd Hn Hp) as HA.
    assert (L : (n <= 2)%nat) by (apply Hle; [ lia | rewrite HA; reflexivity ]).
    assert (Hn' : (n = 1 \/ n = 2)%nat) by lia.
    destruct Hn' as [-> | ->]; [ vm_compute in Hc; discriminate | reflexivity ].
  - right; right; left. split; [ exact T | ].
    assert (L : (n <= 3)%nat).
    { apply Hle; [ lia | ]. rewrite M_pow3, T, Hd. unfold M_id. f_equal; ring. }
    assert (Hn' : (n = 1 \/ n = 2 \/ n = 3)%nat) by lia.
    destruct Hn' as [-> | [-> | ->]];
      [ vm_compute in Hc; discriminate | vm_compute in Hc; discriminate | reflexivity ].
  - right; right; right; left. split; [ exact T | ].
    assert (L : (n <= 4)%nat).
    { apply Hle; [ lia | ]. rewrite M_pow4, T, Hd. unfold M_id. f_equal; ring. }
    assert (Hn' : (n = 1 \/ n = 2 \/ n = 3 \/ n = 4)%nat) by lia.
    destruct Hn' as [-> | [-> | [-> | ->]]];
      [ vm_compute in Hc; discriminate | vm_compute in Hc; discriminate
      | vm_compute in Hc; discriminate | reflexivity ].
  - right; right; right; right. split; [ exact T | ].
    assert (L : (n <= 6)%nat).
    { apply Hle; [ lia | ]. rewrite M_pow6_sq, M_pow3, T, Hd. unfold M_mul, M_id. cbn.
      f_equal; ring. }
    assert (Hn' : (n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 5 \/ n = 6)%nat) by lia.
    destruct Hn' as [-> | [-> | [-> | [-> | [-> | ->]]]]];
      [ vm_compute in Hc; discriminate | vm_compute in Hc; discriminate
      | vm_compute in Hc; discriminate | vm_compute in Hc; discriminate
      | vm_compute in Hc; discriminate | reflexivity ].
  - left. split; [ exact T | ].
    pose proof (unip_finite_order_id A n T Hd Hn Hp) as HA.
    assert (L : (n <= 1)%nat) by (apply Hle; [ lia | rewrite HA; reflexivity ]).
    lia.
Qed.

Theorem sl2z_order : forall (A : M2Z) (n : nat), M_det A = 1 -> M_order A n ->
  (n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 6)%nat.
Proof.
  intros A n Hd Ho.
  destruct (sl2z_order_trace A n Hd Ho) as [[_ E] | [[_ E] | [[_ E] | [[_ E] | [_ E]]]]]; lia.
Qed.

(* Пять матриц с порядками 1, 2, 3, 4, 6 (все — с определителем 1). *)
Definition R2 : M2Z := mkM (-1) 0 0 (-1).
Definition R3 : M2Z := mkM 0 (-1) 1 (-1).
Definition R4 : M2Z := mkM 0 (-1) 1 0.
Definition R6 : M2Z := mkM 0 (-1) 1 1.

Local Ltac small_k_mat :=
  let k := fresh "k" in let H1 := fresh in let H2 := fresh in
  intros k H1 H2;
  do 6 (destruct k as [ | k ]; [ first [ lia | vm_compute; discriminate ] | ]);
  lia.

Theorem sl2z_orders_realized :
  (M_det M_id = 1 /\ M_order M_id 1) /\ (M_det R2 = 1 /\ M_order R2 2)
  /\ (M_det R3 = 1 /\ M_order R3 3) /\ (M_det R4 = 1 /\ M_order R4 4)
  /\ (M_det R6 = 1 /\ M_order R6 6).
Proof.
  split; [ | split; [ | split; [ | split ] ] ];
    (split; [ reflexivity | split; [ lia | split; [ reflexivity | small_k_mat ] ] ]).
Qed.

(* ПОРЯДОК МАТРИЦЫ С ОПРЕДЕЛИТЕЛЕМ 1 — РОВНО 1, 2, 3, 4 ИЛИ 6. *)
Theorem sl2z_orders_exactly : forall n : nat,
  (exists A : M2Z, M_det A = 1 /\ M_order A n)
  <-> (n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 6)%nat.
Proof.
  intro n. split.
  - intros [A [Hd Ho]]. exact (sl2z_order A n Hd Ho).
  - destruct sl2z_orders_realized as (H1 & H2 & H3 & H4 & H6).
    intros [-> | [-> | [-> | [-> | ->]]]]; eexists; eassumption.
Qed.

(* ===================================================================== *)
(*  4. Без посылки об определителе                                         *)
(* ===================================================================== *)

(* Конечный порядок вынуждает определитель ±1. *)
Lemma finite_order_det : forall (A : M2Z) (n : nat),
  (1 <= n)%nat -> M_pow A n = M_id -> M_det A = 1 \/ M_det A = -1.
Proof.
  intros A n Hn Hp. destruct n as [ | m ]; [ lia | ].
  cbn [M_pow] in Hp. apply (f_equal M_det) in Hp. rewrite M_det_mul in Hp.
  change (M_det M_id) with 1 in Hp.
  exact (Z.mul_eq_1 _ _ Hp).
Qed.

Lemma M_tr_square : forall A : M2Z, M_tr (M_mul A A) = M_tr A * M_tr A - 2 * M_det A.
Proof. intros [a b c d]. unfold M_tr, M_det, M_mul. cbn [m11 m12 m21 m22]. ring. Qed.

(* Определитель −1 и конечный порядок: след 0 и A² = I. *)
Theorem det_minus_one_finite_order : forall (A : M2Z) (n : nat),
  M_det A = -1 -> (1 <= n)%nat -> M_pow A n = M_id ->
  M_tr A = 0 /\ M_mul A A = M_id.
Proof.
  intros A n Hd Hn Hp.
  assert (Hd2 : M_det (M_mul A A) = 1) by (rewrite M_det_mul, Hd; reflexivity).
  assert (Hp2 : M_pow (M_mul A A) n = M_id).
  { rewrite M_pow_sq, M_pow_add, Hp. reflexivity. }
  pose proof (sl2z_finite_order_trace (M_mul A A) n Hd2 Hn Hp2) as Ht.
  rewrite M_tr_square, Hd in Ht.
  pose proof (Z.square_nonneg (M_tr A)) as Hsq.
  assert (H0 : M_tr A * M_tr A = 0) by lia.
  apply Z.mul_eq_0 in H0.
  assert (T : M_tr A = 0) by (destruct H0; assumption).
  split; [ exact T | ].
  destruct A as [a b c d]. unfold M_tr, M_det in *. cbn [m11 m12 m21 m22] in *.
  unfold M_mul, M_id. cbn [m11 m12 m21 m22].
  assert (Hdd : d = - a) by lia. subst d. f_equal; lia.
Qed.

(* КРИСТАЛЛОГРАФИЧЕСКОЕ ОГРАНИЧЕНИЕ В РАЗМЕРНОСТИ 2: целочисленная матрица
   конечного порядка имеет порядок 1, 2, 3, 4 или 6. Посылки об определителе нет. *)
Theorem integer_matrix_order : forall (A : M2Z) (n : nat), M_order A n ->
  (n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 6)%nat.
Proof.
  intros A n Ho. pose proof Ho as (Hn & Hp & Hmin).
  destruct (finite_order_det A n Hn Hp) as [Hd | Hd].
  - exact (sl2z_order A n Hd Ho).
  - destruct (det_minus_one_finite_order A n Hd Hn Hp) as [_ H2].
    assert (L : (n <= 2)%nat).
    { destruct (le_lt_dec n 2) as [L | L]; [ exact L | exfalso ].
      apply (Hmin 2%nat); [ lia | exact L | ]. cbn [M_pow]. rewrite M_mul_id_r. exact H2. }
    lia.
Qed.

(* При определителе −1 порядок равен 2 (отражение). *)
Theorem det_minus_one_order : forall (A : M2Z) (n : nat),
  M_det A = -1 -> M_order A n -> n = 2%nat /\ M_tr A = 0.
Proof.
  intros A n Hd (Hn & Hp & Hmin).
  destruct (det_minus_one_finite_order A n Hd Hn Hp) as [T H2].
  split; [ | exact T ].
  assert (L : (n <= 2)%nat).
  { destruct (le_lt_dec n 2) as [L | L]; [ exact L | exfalso ].
    apply (Hmin 2%nat); [ lia | exact L | ]. cbn [M_pow]. rewrite M_mul_id_r. exact H2. }
  assert (Hn' : (n = 1 \/ n = 2)%nat) by lia.
  destruct Hn' as [-> | ->]; [ exfalso | reflexivity ].
  cbn [M_pow] in Hp. rewrite M_mul_id_r in Hp. rewrite Hp in Hd. vm_compute in Hd.
  discriminate Hd.
Qed.

Example reflection_order_2 :
  M_det (mkM 1 0 0 (-1)) = -1 /\ M_order (mkM 1 0 0 (-1)) 2.
Proof. split; [ reflexivity | split; [ lia | split; [ reflexivity | small_k_mat ] ] ]. Qed.

(* ПОРЯДОК ЦЕЛОЧИСЛЕННОЙ МАТРИЦЫ 2×2 — РОВНО 1, 2, 3, 4 ИЛИ 6. *)
Theorem integer_matrix_orders_exactly : forall n : nat,
  (exists A : M2Z, M_order A n) <-> (n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 6)%nat.
Proof.
  intro n. split.
  - intros [A Ho]. exact (integer_matrix_order A n Ho).
  - destruct sl2z_orders_realized as ((_ & H1) & (_ & H2) & (_ & H3) & (_ & H4) & (_ & H6)).
    intros [-> | [-> | [-> | [-> | ->]]]]; eexists; eassumption.
Qed.

(* Пятой оси нет; нет и порядков, начиная с седьмого. *)
Corollary no_integer_matrix_of_order_5 : ~ (exists A : M2Z, M_order A 5).
Proof. intros [A Ho]. pose proof (integer_matrix_order A 5 Ho). lia. Qed.

Corollary no_integer_matrix_of_order_ge_7 : forall n : nat, (7 <= n)%nat ->
  ~ (exists A : M2Z, M_order A n).
Proof. intros n Hn [A Ho]. pose proof (integer_matrix_order A n Ho). lia. Qed.

(* ===================================================================== *)
(*  5. Мост: матрица — последовательность следов над ℚ                     *)
(* ===================================================================== *)

Lemma tau_inject_cheb : forall (t : Z) (k : nat),
  (tau (inject_Z t) k == inject_Z (cheb t k))%Q.
Proof.
  intro t.
  assert (H : forall k, (tau (inject_Z t) k == inject_Z (cheb t k))%Q
                     /\ (tau (inject_Z t) (S k) == inject_Z (cheb t (S k)))%Q).
  { induction k as [ | k [IH1 IH2] ].
    - split; reflexivity.
    - split; [ exact IH2 | ].
      rewrite CrystallographicRestriction.tau_rec, CrystallographicTrace.cheb_SS.
      rewrite CrystallographicRestriction.injZ_sub, CrystallographicRestriction.injZ_mult.
      rewrite IH1, IH2. reflexivity. }
  intro k. exact (proj1 (H k)).
Qed.

(* ПОСЛЕДОВАТЕЛЬНОСТЬ τ ОТ СЛЕДА МАТРИЦЫ ЕСТЬ СЛЕД ЕЁ СТЕПЕНЕЙ:
   связь, которая в CrystallographicRestriction.v стоит комментарием. *)
Theorem tau_is_trace_of_power : forall A : M2Z, M_det A = 1 ->
  forall k : nat, (tau (inject_Z (M_tr A)) k == inject_Z (M_tr (M_pow A k)))%Q.
Proof. intros A Hd k. rewrite (tr_pow_cheb A Hd k). apply tau_inject_cheb. Qed.

(* Порядок матрицы с определителем 1 есть порядок её следа. *)
Theorem sl2z_order_is_trace_order : forall (A : M2Z) (n : nat),
  M_det A = 1 -> M_order A n -> trace_order (inject_Z (M_tr A)) n.
Proof.
  intros A n Hd Ho.
  destruct trace_order_realized as (H1 & H2 & H3 & H4 & H6).
  destruct (sl2z_order_trace A n Hd Ho)
    as [[T ->] | [[T ->] | [[T ->] | [[T ->] | [T ->]]]]]; rewrite T;
    [ exact H1 | exact H2 | exact H3 | exact H4 | exact H6 ].
Qed.

(* ===================================================================== *)
(*  6. Свод                                                                *)
(* ===================================================================== *)

Theorem crystallographic_orders_synthesis :
  (* (1) порядок целочисленной матрицы 2×2 — ровно 1, 2, 3, 4 или 6 *)
  (forall n : nat,
     (exists A : M2Z, M_order A n) <-> (n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 6)%nat) /\
  (* (2) при определителе 1 след задаёт порядок *)
  (forall (A : M2Z) (n : nat), M_det A = 1 -> M_order A n ->
     (M_tr A = 2 /\ n = 1%nat) \/ (M_tr A = -2 /\ n = 2%nat) \/ (M_tr A = -1 /\ n = 3%nat)
     \/ (M_tr A = 0 /\ n = 4%nat) \/ (M_tr A = 1 /\ n = 6%nat)) /\
  (* (3) след степени — последовательность τ от следа *)
  (forall A : M2Z, M_det A = 1 ->
     forall k : nat, (tau (inject_Z (M_tr A)) k == inject_Z (M_tr (M_pow A k)))%Q) /\
  (* (4) порядок рационального следа — ровно 1, 2, 3, 4 или 6 *)
  (forall n : nat,
     (exists x : Q, trace_order x n) <-> (n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 6)%nat).
Proof.
  split; [ exact integer_matrix_orders_exactly | ].
  split; [ exact sl2z_order_trace | ].
  split; [ exact tau_is_trace_of_power | exact trace_orders_exactly ].
Qed.
