(** * FieldCbrt2.v — Q[cbrt 2] IS a field of degree 3: the rung of the rule
      x^3 - 2 as a statement about triples of rationals
      (Part XI, chapter 2: "the degree of the rule is the rung")

    Elements: triples (a, b, c) of rationals, read as a + b t + c t^2 with the
              symbol t under the rule t^3 = 2 — finite data; integers in the
              descent.
    Roles:    Q = role-base; t = (0, 1, 0) = role-adjoined cube root;
              a^3 + 2 b^3 + 4 c^3 - 6 a b c = role-norm, by which the inverse is
              built; {1, t, t^2} = role-basis; 3 = role-rung of the rule x^3 - 2.
    Rules:    the product of triples by t^3 = 2; u * adj(u) = N(u); the norm
              vanishes only at zero (a descent by the prime 2: in a solution all
              three numbers are even, hence the halves are a solution again);
              hence every non-zero triple is invertible.

    ============ E/R/R разбор ============
      Rules (L5): умножение троек по правилу t³ = 2; u · adj(u) = N(u); норма
                  a³ + 2b³ + 4c³ − 6abc обращается в нуль только на нуле — спуск
                  по двойке: в целом решении все три числа чётны, значит их
                  половины снова решение. Отсюда обратимость ненулевых.
      Roles (L4): ℚ — роль-база; t — роль-присоединённый кубический корень;
                  норма — роль-мера обратимости; {1, t, t²} — роль-базис;
                  число 3 — роль-ярус правила x³ − 2.
      Elements  : тройки рациональных чисел (L1 + P4) — конечные данные.
    ДИАГНОСТИКА P4: ∛2 здесь не точка континуума и не предел: это конечный
    символ с правилом «в кубе равен 2». Ярус 3 — не длина списка коэффициентов,
    а утверждение о поле: три координаты, обратимость, отсутствие соотношения
    степени ниже третьей. Спуск конечен на каждом шаге: мера строго убывает.

    PROVED (all closed under the global context):
      - over the integers a^3 + 2 b^3 + 4 c^3 = 6 a b c has only the zero
        solution ([norm3_descent]); the same over the rationals
        ([norm3_zero_Q]);
      - triples with the rule t^3 = 2 form a commutative ring ([Cb_ring]);
        u * adj(u) = N(u) ([Cbmul_adj]); the norm is multiplicative
        ([Cbnorm_mul]) and vanishes only at zero ([Cbnorm_zero]);
      - every non-zero triple is invertible ([Cb_is_field]); the triples are an
        instance of the record [Field] ([Qcbrt2_field]); 0 <> 1; no zero
        divisors ([Cb_integral]);
      - t^3 = 2 ([cbt_cubed]) and t is not rational ([cbt_not_rational]);
        {1, t, t^2} is a basis over Q: degree 3 ([Cb_basis]);
      - x^3 - 2 vanishes at t, and no polynomial of degree <= 2 with rational
        coefficients, other than zero, does ([cbrt2_poly_is_minimal]);
      - summary: field; degree 3; the rule x^3 - 2 is irreducible over Q and is
        the rule of least degree for t ([cbrt2_rung_three]).

    NOT claimed: the same for the cube root of an arbitrary non-cube (the descent
    here is by the prime 2); invariance of dimension; that this model is embedded
    in the real numbers; the general link "irreducible rule <=> quotient is a
    field".

    STATUS: 36 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: November 2026
*)

From Stdlib Require Import QArith Lia ZArith Lqa List Setoid Morphisms.
From ToS Require Import stdlib.GroupTheory stdlib.RingField.
From ToS Require Import algebra.QuadraticExtension.
From ToS Require Import algebra.FieldExtension algebra.IrreducibilityQ.
Import ListNotations.
Open Scope Q_scope.

(* ===================================================================== *)
(*  1. Спуск: a³ + 2b³ + 4c³ = 6abc только при a = b = c = 0               *)
(* ===================================================================== *)

Lemma cube_even : forall x : Z, Z.Even (x * x * x) -> Z.Even x.
Proof.
  intros x H. apply Z.even_spec. apply Z.even_spec in H.
  rewrite !Z.even_mul in H. destruct (Z.even x); [ reflexivity | discriminate H ].
Qed.

(* В целом решении все три числа чётны, и половины — снова решение. *)
Lemma norm3_descent : forall (n : nat) (a b c : Z),
  (Z.abs a + Z.abs b + Z.abs c <= Z.of_nat n)%Z ->
  (a * a * a + 2 * (b * b * b) + 4 * (c * c * c) = 6 * (a * b * c))%Z ->
  a = 0%Z /\ b = 0%Z /\ c = 0%Z.
Proof.
  induction n as [ | n IH ]; intros a b c Hle H.
  - lia.
  - assert (Ha : Z.Even a).
    { apply cube_even. exists (3 * (a * b * c) - b * b * b - 2 * (c * c * c))%Z. lia. }
    destruct Ha as [a1 Ea]. subst a.
    assert (Hb : Z.Even b).
    { apply cube_even. exists (3 * (a1 * b * c) - 2 * (a1 * a1 * a1) - c * c * c)%Z. lia. }
    destruct Hb as [b1 Eb]. subst b.
    assert (Hc : Z.Even c).
    { apply cube_even. exists (3 * (a1 * b1 * c) - a1 * a1 * a1 - 2 * (b1 * b1 * b1))%Z. lia. }
    destruct Hc as [c1 Ec]. subst c.
    destruct (IH a1 b1 c1) as [Ha1 [Hb1 Hc1]].
    + lia.
    + lia.
    + subst. split; [ reflexivity | split; reflexivity ].
Qed.

Lemma frac_scaled : forall (p : Z) (q r s : positive),
  (p # q) * inject_Z (Z.pos q * Z.pos r * Z.pos s) == inject_Z (p * Z.pos r * Z.pos s).
Proof.
  intros p q r s. rewrite !inject_Z_mult, <- (frac_times_den p q). ring.
Qed.

(* То же над рациональными числами. *)
Theorem norm3_zero_Q : forall a b c : Q,
  a * a * a + 2 * (b * b * b) + 4 * (c * c * c) == 6 * (a * b * c) ->
  a == 0 /\ b == 0 /\ c == 0.
Proof.
  intros [pa qa] [pb qb] [pc qc] H.
  set (A := (pa * Z.pos qb * Z.pos qc)%Z).
  set (B := (pb * Z.pos qa * Z.pos qc)%Z).
  set (C := (pc * Z.pos qa * Z.pos qb)%Z).
  set (dq := inject_Z (Z.pos qa * Z.pos qb * Z.pos qc)).
  assert (Hx : (pa # qa) * dq == inject_Z A) by apply frac_scaled.
  assert (Hy : (pb # qb) * dq == inject_Z B).
  { unfold dq, B.
    assert (E : (Z.pos qa * Z.pos qb * Z.pos qc = Z.pos qb * Z.pos qa * Z.pos qc)%Z) by lia.
    rewrite E. apply frac_scaled. }
  assert (Hz : (pc # qc) * dq == inject_Z C).
  { unfold dq, C.
    assert (E : (Z.pos qa * Z.pos qb * Z.pos qc = Z.pos qc * Z.pos qa * Z.pos qb)%Z) by lia.
    rewrite E. apply frac_scaled. }
  assert (HQ : inject_Z A * inject_Z A * inject_Z A
               + 2 * (inject_Z B * inject_Z B * inject_Z B)
               + 4 * (inject_Z C * inject_Z C * inject_Z C)
               == 6 * (inject_Z A * inject_Z B * inject_Z C)).
  { rewrite <- Hx, <- Hy, <- Hz.
    transitivity (((pa # qa) * (pa # qa) * (pa # qa) + 2 * ((pb # qb) * (pb # qb) * (pb # qb))
                   + 4 * ((pc # qc) * (pc # qc) * (pc # qc))) * (dq * dq * dq)); [ ring | ].
    rewrite H. ring. }
  assert (HZ : (A * A * A + 2 * (B * B * B) + 4 * (C * C * C) = 6 * (A * B * C))%Z).
  { apply inject_Z_injective. rewrite !inject_Z_plus, !inject_Z_mult. exact HQ. }
  destruct (norm3_descent (Z.to_nat (Z.abs A + Z.abs B + Z.abs C)) A B C) as [HA [HB HC]];
    [ lia | exact HZ | ].
  assert (Hnum : forall (p : Z) (r s : positive), (p * Z.pos r * Z.pos s = 0)%Z -> p = 0%Z).
  { intros p r s E. apply Z.mul_eq_0 in E. destruct E as [E | E]; [ | lia ].
    apply Z.mul_eq_0 in E. destruct E as [E | E]; [ exact E | lia ]. }
  apply Hnum in HA. apply Hnum in HB. apply Hnum in HC. subst pa pb pc.
  split; [ | split ]; unfold Qeq; simpl; reflexivity.
Qed.

(* ===================================================================== *)
(*  2. Тройки с правилом t³ = 2                                            *)
(* ===================================================================== *)

(* элемент = cb0 + cb1·t + cb2·t², где t³ = 2 *)
Record Cbrt := mkCbrt { cb0 : Q; cb1 : Q; cb2 : Q }.

Definition Cbeq (u v : Cbrt) : Prop :=
  cb0 u == cb0 v /\ cb1 u == cb1 v /\ cb2 u == cb2 v.

Definition Cbadd (u v : Cbrt) : Cbrt :=
  mkCbrt (cb0 u + cb0 v) (cb1 u + cb1 v) (cb2 u + cb2 v).

Definition Cbneg (u : Cbrt) : Cbrt := mkCbrt (- cb0 u) (- cb1 u) (- cb2 u).

(* умножение: t·t² = 2, t²·t² = 2t *)
Definition Cbmul (u v : Cbrt) : Cbrt :=
  mkCbrt (cb0 u * cb0 v + 2 * (cb1 u * cb2 v + cb2 u * cb1 v))
         (cb0 u * cb1 v + cb1 u * cb0 v + 2 * (cb2 u * cb2 v))
         (cb0 u * cb2 v + cb1 u * cb1 v + cb2 u * cb0 v).

Definition Cbofq (a : Q) : Cbrt := mkCbrt a 0 0.
Definition Cbzero : Cbrt := Cbofq 0.
Definition Cbone : Cbrt := Cbofq 1.
Definition cbt : Cbrt := mkCbrt 0 1 0.          (* ∛2 *)

(* норма и присоединённый элемент *)
Definition Cbnorm (u : Cbrt) : Q :=
  cb0 u * cb0 u * cb0 u + 2 * (cb1 u * cb1 u * cb1 u) + 4 * (cb2 u * cb2 u * cb2 u)
  - 6 * (cb0 u * cb1 u * cb2 u).

Definition Cbadj (u : Cbrt) : Cbrt :=
  mkCbrt (cb0 u * cb0 u - 2 * (cb1 u * cb2 u))
         (2 * (cb2 u * cb2 u) - cb0 u * cb1 u)
         (cb1 u * cb1 u - cb0 u * cb2 u).

Definition Cbinv (u : Cbrt) : Cbrt :=
  mkCbrt (cb0 (Cbadj u) / Cbnorm u) (cb1 (Cbadj u) / Cbnorm u) (cb2 (Cbadj u) / Cbnorm u).

Ltac cb_ring := split; [ | split ]; ring.

Lemma Cbeq_refl : forall u, Cbeq u u.
Proof. intro u. split; [ | split ]; reflexivity. Qed.

Lemma Cbeq_sym : forall u v, Cbeq u v -> Cbeq v u.
Proof. intros u v [H0 [H1 H2]]. split; [ | split ]; symmetry; assumption. Qed.

Lemma Cbeq_trans : forall u v w, Cbeq u v -> Cbeq v w -> Cbeq u w.
Proof.
  intros u v w [H0 [H1 H2]] [K0 [K1 K2]].
  split; [ rewrite H0; exact K0 | split; [ rewrite H1; exact K1 | rewrite H2; exact K2 ] ].
Qed.

#[export] Instance Cbeq_Equivalence : Equivalence Cbeq.
Proof. split; [ exact Cbeq_refl | exact Cbeq_sym | exact Cbeq_trans ]. Qed.

#[export] Instance Cbadd_Proper : Proper (Cbeq ==> Cbeq ==> Cbeq) Cbadd.
Proof.
  intros u u' [H0 [H1 H2]] v v' [K0 [K1 K2]]. unfold Cbeq, Cbadd; simpl.
  rewrite H0, H1, H2, K0, K1, K2. split; [ | split ]; reflexivity.
Qed.

#[export] Instance Cbmul_Proper : Proper (Cbeq ==> Cbeq ==> Cbeq) Cbmul.
Proof.
  intros u u' [H0 [H1 H2]] v v' [K0 [K1 K2]]. unfold Cbeq, Cbmul; simpl.
  rewrite H0, H1, H2, K0, K1, K2. split; [ | split ]; reflexivity.
Qed.

#[export] Instance Cbneg_Proper : Proper (Cbeq ==> Cbeq) Cbneg.
Proof.
  intros u u' [H0 [H1 H2]]. unfold Cbeq, Cbneg; simpl.
  rewrite H0, H1, H2. split; [ | split ]; reflexivity.
Qed.

Lemma Cbadd_assoc : forall u v w, Cbeq (Cbadd (Cbadd u v) w) (Cbadd u (Cbadd v w)).
Proof. intros [a b c] [a' b' c'] [a'' b'' c'']. unfold Cbeq, Cbadd; simpl. cb_ring. Qed.

Lemma Cbadd_0_l : forall u, Cbeq (Cbadd Cbzero u) u.
Proof. intros [a b c]. unfold Cbeq, Cbadd, Cbzero, Cbofq; simpl. cb_ring. Qed.

Lemma Cbneg_l : forall u, Cbeq (Cbadd (Cbneg u) u) Cbzero.
Proof. intros [a b c]. unfold Cbeq, Cbadd, Cbneg, Cbzero, Cbofq; simpl. cb_ring. Qed.

Lemma Cbmul_assoc : forall u v w, Cbeq (Cbmul (Cbmul u v) w) (Cbmul u (Cbmul v w)).
Proof. intros [a b c] [a' b' c'] [a'' b'' c'']. unfold Cbeq, Cbmul; simpl. cb_ring. Qed.

Lemma Cbmul_comm : forall u v, Cbeq (Cbmul u v) (Cbmul v u).
Proof. intros [a b c] [a' b' c']. unfold Cbeq, Cbmul; simpl. cb_ring. Qed.

Lemma Cbmul_1_l : forall u, Cbeq (Cbmul Cbone u) u.
Proof. intros [a b c]. unfold Cbeq, Cbmul, Cbone, Cbofq; simpl. cb_ring. Qed.

Lemma Cbmul_distr_l : forall u v w,
  Cbeq (Cbmul u (Cbadd v w)) (Cbadd (Cbmul u v) (Cbmul u w)).
Proof.
  intros [a b c] [a' b' c'] [a'' b'' c'']. unfold Cbeq, Cbmul, Cbadd; simpl. cb_ring.
Qed.

Definition Cb_group : Group :=
  mkGroup Cbrt Cbeq Cbadd Cbzero Cbneg Cbeq_refl Cbeq_sym Cbeq_trans
          (fun x x' y y' H1 H2 => Cbadd_Proper x x' H1 y y' H2)
          (fun x x' H => Cbneg_Proper x x' H)
          Cbadd_assoc Cbadd_0_l Cbneg_l.

(* Тройки — коммутативное кольцо. *)
Definition Cb_ring : Ring :=
  mkRing Cb_group Cbmul Cbone
         (fun x x' y y' H1 H2 => Cbmul_Proper x x' H1 y y' H2)
         Cbmul_assoc Cbmul_comm Cbmul_1_l Cbmul_distr_l.

(* ===================================================================== *)
(*  3. Норма; тройки — поле                                                *)
(* ===================================================================== *)

Lemma Cbnorm_compat : forall u v, Cbeq u v -> Cbnorm u == Cbnorm v.
Proof. intros u v [H0 [H1 H2]]. unfold Cbnorm. rewrite H0, H1, H2. reflexivity. Qed.

(* u · adj(u) = N(u) *)
Lemma Cbmul_adj : forall u, Cbeq (Cbmul u (Cbadj u)) (Cbofq (Cbnorm u)).
Proof. intros [a b c]. unfold Cbeq, Cbmul, Cbadj, Cbofq, Cbnorm; simpl. cb_ring. Qed.

(* Норма мультипликативна. *)
Lemma Cbnorm_mul : forall u v, Cbnorm (Cbmul u v) == Cbnorm u * Cbnorm v.
Proof. intros [a b c] [a' b' c']. unfold Cbnorm, Cbmul; simpl. ring. Qed.

(* Норма обращается в нуль только на нуле. *)
Theorem Cbnorm_zero : forall u, Cbnorm u == 0 -> Cbeq u Cbzero.
Proof.
  intros [a b c] H. unfold Cbnorm in H; simpl in H.
  unfold Cbeq, Cbzero, Cbofq; simpl. apply norm3_zero_Q. lra.
Qed.

Lemma Cbinv_compat : forall u v, Cbeq u v -> Cbeq (Cbinv u) (Cbinv v).
Proof.
  intros u v H. pose proof (Cbnorm_compat u v H) as HN.
  destruct H as [H0 [H1 H2]]. unfold Cbeq, Cbinv, Cbadj; simpl.
  rewrite HN, H0, H1, H2. split; [ | split ]; reflexivity.
Qed.

Theorem Cbinv_r : forall u, ~ Cbeq u Cbzero -> Cbeq (Cbmul u (Cbinv u)) Cbone.
Proof.
  intros u Hu.
  assert (HN : ~ Cbnorm u == 0) by (intro H; apply Hu, Cbnorm_zero, H).
  destruct u as [a b c].
  unfold Cbeq, Cbmul, Cbinv, Cbadj, Cbone, Cbofq, Cbnorm in *; simpl in *.
  split; [ | split ]; field; exact HN.
Qed.

(* ВСЯКИЙ НЕНУЛЕВОЙ ЭЛЕМЕНТ ОБРАТИМ: ℚ[∛2] — поле. *)
Theorem Cb_is_field : forall u, ~ Cbeq u Cbzero -> exists v, Cbeq (Cbmul u v) Cbone.
Proof. intros u Hu. exists (Cbinv u). apply Cbinv_r. exact Hu. Qed.

Definition Qcbrt2_field : Field := mkField Cb_ring Cbinv Cbinv_compat Cbinv_r.

Lemma Cb_nontrivial : ~ Cbeq Cbone Cbzero.
Proof. unfold Cbeq, Cbone, Cbzero, Cbofq; simpl. intros [H _]. lra. Qed.

Lemma Cbeq_dec : forall u v : Cbrt, {Cbeq u v} + {~ Cbeq u v}.
Proof.
  intros [a b c] [a' b' c']. unfold Cbeq; simpl.
  destruct (Qeq_dec a a') as [H0 | H0]; [ | right; intros [H _]; exact (H0 H) ].
  destruct (Qeq_dec b b') as [H1 | H1]; [ | right; intros [_ [H _]]; exact (H1 H) ].
  destruct (Qeq_dec c c') as [H2 | H2]; [ | right; intros [_ [_ H]]; exact (H2 H) ].
  left. split; [ exact H0 | split; [ exact H1 | exact H2 ] ].
Qed.

(* В ℚ[∛2] нет делителей нуля. *)
Theorem Cb_integral : forall u v : Cbrt,
  Cbeq (Cbmul u v) Cbzero -> Cbeq u Cbzero \/ Cbeq v Cbzero.
Proof.
  intros u v H. destruct (Cbeq_dec u Cbzero) as [Hu | Hu]; [ left; exact Hu | right ].
  exact (fld_no_zero_div Qcbrt2_field u v H Hu).
Qed.

(* Пример: 1/∛2 = ∛4/2 — обратный вычислен по общей формуле. *)
Example inv_cbrt2 : Cbeq (Cbinv cbt) (mkCbrt 0 0 (1 # 2)).
Proof. vm_compute. split; [ | split ]; reflexivity. Qed.

(* ===================================================================== *)
(*  4. Ярус 3: базис {1, t, t²}; правило x³ − 2 — наименьшей степени       *)
(* ===================================================================== *)

(* t³ = 2 *)
Lemma cbt_cubed : Cbeq (Cbmul cbt (Cbmul cbt cbt)) (Cbofq 2).
Proof. unfold Cbeq, Cbmul, cbt, Cbofq; simpl. cb_ring. Qed.

(* t не рационально. *)
Lemma cbt_not_rational : forall a : Q, ~ Cbeq cbt (Cbofq a).
Proof. intros a [_ [H _]]. unfold cbt, Cbofq in H; simpl in H. lra. Qed.

(* a + b·t + c·t² с рациональными a, b, c *)
Definition Cbcomb (a b c : Q) : Cbrt :=
  Cbadd (Cbofq a) (Cbadd (Cbmul (Cbofq b) cbt) (Cbmul (Cbofq c) (Cbmul cbt cbt))).

Lemma Cbcomb_coords : forall a b c : Q, Cbeq (Cbcomb a b c) (mkCbrt a b c).
Proof.
  intros a b c. unfold Cbeq, Cbcomb, Cbadd, Cbmul, Cbofq, cbt; simpl. cb_ring.
Qed.

(* {1, t, t²} — базис ℚ[∛2] над ℚ: порождает и линейно независим. Степень 3. *)
Theorem Cb_basis :
  (forall u : Cbrt, Cbeq u (Cbcomb (cb0 u) (cb1 u) (cb2 u))) /\
  (forall a b c a' b' c' : Q,
     Cbeq (Cbcomb a b c) (Cbcomb a' b' c') -> a == a' /\ b == b' /\ c == c').
Proof.
  split.
  - intros [a b c]. symmetry. apply Cbcomb_coords.
  - intros a b c a' b' c' H.
    assert (H' : Cbeq (mkCbrt a b c) (mkCbrt a' b' c')).
    { rewrite <- (Cbcomb_coords a b c), <- (Cbcomb_coords a' b' c'). exact H. }
    exact H'.
Qed.

(* значение многочлена с рациональными коэффициентами в точке поля (схема Горнера) *)
Fixpoint Cb_eval (p : list Q) (u : Cbrt) : Cbrt :=
  match p with
  | [] => Cbzero
  | a :: rest => Cbadd (Cbofq a) (Cbmul u (Cb_eval rest u))
  end.

(* ПРАВИЛО x³ − 2 — НАИМЕНЬШЕЙ СТЕПЕНИ ДЛЯ t: оно обращается в нуль в t, а
   многочлен степени не выше второй с рациональными коэффициентами обращается
   в нуль в t, только если все его коэффициенты нулевые. *)
Theorem cbrt2_poly_is_minimal :
  Cbeq (Cb_eval cbrt2_poly cbt) Cbzero /\
  (forall a b c : Q, Cbeq (Cb_eval [a; b; c] cbt) Cbzero -> a == 0 /\ b == 0 /\ c == 0).
Proof.
  split.
  - unfold Cbeq, cbrt2_poly, Cb_eval, Cbadd, Cbmul, Cbofq, Cbzero, cbt; simpl. cb_ring.
  - intros a b c [H0 [H1 H2]].
    unfold Cb_eval, Cbadd, Cbmul, Cbofq, Cbzero, cbt in H0, H1, H2; simpl in H0, H1, H2.
    split; [ lra | split; lra ].
Qed.

(* Вложение ℚ сохраняет действия и инъективно. *)
Lemma Cbofq_hom :
  (forall a b : Q, Cbeq (Cbofq (a + b)) (Cbadd (Cbofq a) (Cbofq b))) /\
  (forall a b : Q, Cbeq (Cbofq (a * b)) (Cbmul (Cbofq a) (Cbofq b))) /\
  (forall a b : Q, Cbeq (Cbofq a) (Cbofq b) -> a == b).
Proof.
  split; [ | split ].
  - intros a b. unfold Cbeq, Cbofq, Cbadd; simpl. cb_ring.
  - intros a b. unfold Cbeq, Cbofq, Cbmul; simpl. cb_ring.
  - intros a b [H _]. exact H.
Qed.

(* ===================================================================== *)
(*  5. Сводно: ∛2 — ярус 3                                                 *)
(* ===================================================================== *)

Theorem cbrt2_rung_three :
  (* (1) ℚ[∛2] — поле *)
  (forall u : Cbrt, ~ Cbeq u Cbzero -> exists v : Cbrt, Cbeq (Cbmul u v) Cbone) /\
  (* (2) t³ = 2, и в ℚ такого числа нет *)
  Cbeq (Cbmul cbt (Cbmul cbt cbt)) (Cbofq 2) /\ (forall r : Q, ~ r * r * r == 2) /\
  (* (3) три элемента 1, t, t² порождают поле над ℚ и линейно независимы *)
  (forall u : Cbrt, Cbeq u (Cbcomb (cb0 u) (cb1 u) (cb2 u))) /\
  (forall a b c a' b' c' : Q,
     Cbeq (Cbcomb a b c) (Cbcomb a' b' c') -> a == a' /\ b == b' /\ c == c') /\
  (* (4) правило x³ − 2 неприводимо над ℚ, степени 3 *)
  irreducible_Q cbrt2_poly /\ poly_degree cbrt2_poly = 3%nat /\
  (* (5) и у t нет правила меньшей степени *)
  (forall a b c : Q, Cbeq (Cb_eval [a; b; c] cbt) Cbzero -> a == 0 /\ b == 0 /\ c == 0).
Proof.
  split; [ exact Cb_is_field | ].
  split; [ exact cbt_cubed | ].
  split; [ exact cbrt2_from_test | ].
  split; [ exact (proj1 Cb_basis) | ].
  split; [ exact (proj2 Cb_basis) | ].
  split; [ exact (proj1 cbrt2_poly_irreducible) | ].
  split; [ exact (proj2 cbrt2_poly_irreducible) | exact (proj2 cbrt2_poly_is_minimal) ].
Qed.
