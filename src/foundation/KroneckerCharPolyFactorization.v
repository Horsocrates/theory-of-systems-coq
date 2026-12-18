(** * KroneckerCharPolyFactorization.v — Gauss's lemma, Kronecker factorization over Q[x],
      and full irreducible factorization of the characteristic polynomial of n x n integer matrices

    Elements: integer coefficient lists (ZPoly = list Z); divisor spans; Newton falling-factorial basis;
              n x n integer matrices and polynomial matrices
    Roles:    monic polynomial of degree d; primitive / prime-content reduction; Newton interpolant;
              characteristic polynomial det(xI - A)
    Rules:    Gauss's lemma for monic Z[x] <-> Q[x] reducibility; Kronecker's finite divisor + Newton
              interpolation decision procedure; full recursive factorization into Q-irreducible factors

    Proves (0 axioms):
    1. monic_reducible_Q_iff_Z (Gauss's lemma for monic integer polynomials):
       for any monic f in Z[x] of degree n >= 2, reducible_Q (zpoly_to_qpoly f) holds if and only if
       f factors in Z[x] into two monic integer polynomials of degrees d1 >= 1, d2 >= 1 with d1 + d2 = n;
    2. kronecker_reducible_b_iff, kronecker_irreducible_b_iff, and monic_irreducibility_Q_element_drawn:
       constructive Kronecker decision procedure (integer-root span check + divisor tuples at 0..k-1 +
       Newton falling-factorial reconstruction + exact monic division) deciding reducible_Q and
       irreducible_Q (ElementDrawn) for monic integer polynomials of arbitrary degree;
    3. kronecker_factorize_spec:
       every monic f in Z[x] of degree n >= 1 factors constructively into a finite list of monic
       Q-irreducible polynomials whose product equals f;
    4. char_zpoly_eval, char_zpoly_monic, char_poly_full_Q_factorization, and degree-4 witnesses
       (x^4 - 4 = (x^2 - 2)(x^2 + 2) without rational roots, x^4 + 1 irreducible over Q, and 4x4
       companion-matrix characteristic-polynomial factorization), closing the n >= 4 horizon of
       Chapters 15.4 and 15.7.

    STATUS: 114 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import ZArith Znumtheory QArith List Bool Lia Lqa.
From ToS Require Import algebra.FieldExtension algebra.RationalRootTest algebra.IrreducibilityQ.
From ToS Require Import foundation.DeterminantModB foundation.RationalSpectrumDecidable.
From ToS Require Import cs.BoundaryDecidability.
Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Integer Polynomials (ZPoly = list Z), Monic Degree, and Q[x] Bridge    *)
(* ========================================================================= *)

Fixpoint zpoly_eval (p : list Z) (x : Z) : Z :=
  match p with
  | [] => 0
  | a :: rest => a + x * zpoly_eval rest x
  end.

Fixpoint zpoly_add (p q : list Z) : list Z :=
  match p, q with
  | [], _ => q
  | _, [] => p
  | a :: p', b :: q' => (a + b) :: zpoly_add p' q'
  end.

Definition zpoly_opp (p : list Z) : list Z := map Z.opp p.

Definition zpoly_sub (p q : list Z) : list Z := zpoly_add p (zpoly_opp q).

Definition zpoly_scale (c : Z) (p : list Z) : list Z := map (Z.mul c) p.

Fixpoint zpoly_mul (p q : list Z) : list Z :=
  match p with
  | [] => []
  | a :: p' => zpoly_add (zpoly_scale a q) (0 :: zpoly_mul p' q)
  end.

Lemma zpoly_eval_add : forall p q x,
  zpoly_eval (zpoly_add p q) x = zpoly_eval p x + zpoly_eval q x.
Proof.
  induction p as [| a p IH]; intros [| b q] x; simpl; try ring.
  rewrite IH; ring.
Qed.

Lemma zpoly_eval_opp : forall p x,
  zpoly_eval (zpoly_opp p) x = - zpoly_eval p x.
Proof.
  induction p as [| a p IH]; intro x; simpl; [ring | rewrite IH; ring].
Qed.

Lemma zpoly_eval_sub : forall p q x,
  zpoly_eval (zpoly_sub p q) x = zpoly_eval p x - zpoly_eval q x.
Proof.
  intros p q x; unfold zpoly_sub; rewrite zpoly_eval_add, zpoly_eval_opp; ring.
Qed.

Lemma zpoly_eval_scale : forall c p x,
  zpoly_eval (zpoly_scale c p) x = c * zpoly_eval p x.
Proof.
  intros c p; induction p as [| a p IH]; intro x; simpl; [ring | rewrite IH; ring].
Qed.

Lemma zpoly_eval_mul : forall p q x,
  zpoly_eval (zpoly_mul p q) x = zpoly_eval p x * zpoly_eval q x.
Proof.
  induction p as [| a p IH]; intros q x; simpl; [ring |].
  rewrite zpoly_eval_add, zpoly_eval_scale; simpl; rewrite IH; ring.
Qed.

Lemma zpoly_add_nil_r : forall p, zpoly_add p [] = p.
Proof. destruct p; reflexivity. Qed.

Lemma zpoly_add_comm : forall p q, zpoly_add p q = zpoly_add q p.
Proof.
  induction p as [| a p IH]; intros [| b q]; simpl; try reflexivity.
  rewrite Z.add_comm, IH; reflexivity.
Qed.

Lemma zpoly_add_assoc : forall p q r,
  zpoly_add (zpoly_add p q) r = zpoly_add p (zpoly_add q r).
Proof.
  induction p as [| a p IH]; intros [| b q] [| c r]; simpl; try reflexivity.
  rewrite Z.add_assoc, IH; reflexivity.
Qed.

Lemma length_zpoly_add : forall p q,
  length (zpoly_add p q) = Nat.max (length p) (length q).
Proof.
  induction p as [| a p IH]; intros [| b q]; simpl; try reflexivity.
  rewrite IH; reflexivity.
Qed.

Lemma length_zpoly_opp : forall p, length (zpoly_opp p) = length p.
Proof. intro p; unfold zpoly_opp; apply length_map. Qed.

Lemma length_zpoly_sub : forall p q,
  length (zpoly_sub p q) = Nat.max (length p) (length q).
Proof.
  intros p q; unfold zpoly_sub; rewrite length_zpoly_add, length_zpoly_opp; reflexivity.
Qed.

Lemma length_zpoly_scale : forall c p, length (zpoly_scale c p) = length p.
Proof. intros c p; unfold zpoly_scale; apply length_map. Qed.

Lemma length_zpoly_mul : forall p q,
  p <> [] -> q <> [] ->
  length (zpoly_mul p q) = (length p + length q - 1)%nat.
Proof.
  induction p as [| a p IH]; intros q Hp Hq; [congruence |].
  cbn [zpoly_mul]; rewrite length_zpoly_add, length_zpoly_scale; cbn [length].
  destruct p as [| a' p'].
  - cbn [zpoly_mul length]; destruct q; [congruence | cbn [length]; lia].
  - rewrite (IH q); [| discriminate | exact Hq].
    destruct q; [congruence | cbn [length]; lia].
Qed.

Lemma last_cons_ne : forall (A : Type) (x : A) (l : list A) (d : A),
  l <> [] -> last (x :: l) d = last l d.
Proof. intros A x [| y l] d Hne; [congruence | reflexivity]. Qed.

Lemma last_app : forall (A : Type) (l1 l2 : list A) (d : A),
  l2 <> [] -> last (l1 ++ l2) d = last l2 d.
Proof.
  intros A; induction l1 as [| x l1 IH]; intros l2 d Hne; [reflexivity |].
  change ((x :: l1) ++ l2) with (x :: (l1 ++ l2)).
  rewrite last_cons_ne by (destruct l1; [exact Hne | discriminate]).
  exact (IH l2 d Hne).
Qed.

Lemma last_map_ne : forall (A B : Type) (f : A -> B) (l : list A) (da : A) (db : B),
  l <> [] -> last (map f l) db = f (last l da).
Proof.
  intros A B f; induction l as [| x [| y l] IH]; intros da db Hne; [congruence | reflexivity |].
  simpl; apply IH; discriminate.
Qed.

Lemma last_zpoly_scale : forall c p,
  p <> [] -> last (zpoly_scale c p) 0 = c * last p 0.
Proof.
  intros c p Hp; unfold zpoly_scale; apply (last_map_ne Z Z (Z.mul c) p 0 0 Hp).
Qed.

Lemma last_zpoly_opp : forall p,
  p <> [] -> last (zpoly_opp p) 0 = - last p 0.
Proof.
  intros p Hp; unfold zpoly_opp; apply (last_map_ne Z Z Z.opp p 0 0 Hp).
Qed.

Lemma last_zpoly_add_lt_r : forall p q,
  (length p < length q)%nat -> last (zpoly_add p q) 0 = last q 0.
Proof.
  induction p as [| a p IH]; intros [| b q] Hlt; cbn [length zpoly_add] in *; try lia.
  destruct q as [| b' q']; [simpl in Hlt; lia |].
  rewrite !last_cons_ne by (destruct p; discriminate).
  apply IH; simpl in *; lia.
Qed.

Lemma last_zpoly_add_lt_l : forall p q,
  (length q < length p)%nat -> last (zpoly_add p q) 0 = last p 0.
Proof.
  intros p q Hlt; rewrite zpoly_add_comm; apply last_zpoly_add_lt_r; exact Hlt.
Qed.

Lemma zpoly_mul_singleton_l : forall c g,
  g <> [] -> zpoly_mul [c] g = zpoly_scale c g.
Proof.
  intros c [| b g'] Hg; [congruence |].
  simpl; rewrite Z.add_0_r, zpoly_add_nil_r; reflexivity.
Qed.

Lemma last_zpoly_mul : forall p q,
  p <> [] -> q <> [] ->
  last (zpoly_mul p q) 0 = last p 0 * last q 0.
Proof.
  induction p as [| a [| a' p'] IH]; intros q Hp Hq; [congruence | |].
  - rewrite zpoly_mul_singleton_l by exact Hq.
    apply last_zpoly_scale; exact Hq.
  - remember (a' :: p') as p1 eqn:Ep1.
    assert (Hp1 : p1 <> []) by (subst p1; discriminate).
    cbn [zpoly_mul].
    assert (Hne_mul : zpoly_mul p1 q <> [])
      by (intro E; pose proof (length_zpoly_mul p1 q Hp1 Hq) as Hl;
          rewrite E in Hl; destruct q; [congruence | subst p1; simpl in Hl; lia]).
    rewrite last_zpoly_add_lt_r.
    + rewrite last_cons_ne by exact Hne_mul.
      rewrite (IH q Hp1 Hq); subst p1; reflexivity.
    + rewrite length_zpoly_scale; cbn [length].
      rewrite length_zpoly_mul by assumption.
      destruct q; [congruence | subst p1; cbn [length]; lia].
Qed.

(** Commutativity and scale laws on nonempty ZPolys: *)
Lemma zpoly_scale_add : forall c p q,
  zpoly_scale c (zpoly_add p q) = zpoly_add (zpoly_scale c p) (zpoly_scale c q).
Proof.
  intros c; induction p as [| a p IH]; intros [| b q]; simpl; try reflexivity.
  rewrite Z.mul_add_distr_l, IH; reflexivity.
Qed.

Lemma zpoly_scale_comp : forall c1 c2 p,
  zpoly_scale c1 (zpoly_scale c2 p) = zpoly_scale (c1 * c2) p.
Proof.
  intros c1 c2; induction p as [| a p IH]; simpl; [reflexivity |].
  rewrite Z.mul_assoc, IH; reflexivity.
Qed.

Lemma zpoly_scale_1 : forall p, zpoly_scale 1 p = p.
Proof.
  induction p as [| a p IH]; cbn [zpoly_scale map]; [reflexivity | f_equal; [ring | exact IH]].
Qed.

Lemma zpoly_scale_inj : forall c p q,
  c <> 0 -> zpoly_scale c p = zpoly_scale c q -> p = q.
Proof.
  intros c; induction p as [| a p IH]; intros [| b q] Hc Heq; simpl in Heq; try discriminate; [reflexivity |].
  injection Heq as Hab Hpq.
  assert (a = b) by nia; subst b.
  f_equal; exact (IH q Hc Hpq).
Qed.

Lemma zpoly_mul_scale_l : forall c p q,
  zpoly_mul (zpoly_scale c p) q = zpoly_scale c (zpoly_mul p q).
Proof.
  intros c; induction p as [| a p IH]; intro q; simpl; [reflexivity |].
  rewrite zpoly_scale_add, zpoly_scale_comp; simpl; rewrite Z.mul_0_r, IH; reflexivity.
Qed.

Lemma zpoly_mul_scale_r : forall c p q,
  zpoly_mul p (zpoly_scale c q) = zpoly_scale c (zpoly_mul p q).
Proof.
  intros c; induction p as [| a p IH]; intro q; simpl; [reflexivity |].
  rewrite zpoly_scale_add, !zpoly_scale_comp, (Z.mul_comm a c); simpl; rewrite Z.mul_0_r, IH; reflexivity.
Qed.

Lemma zpoly_mul_opp_both : forall p q,
  zpoly_mul (zpoly_opp p) (zpoly_opp q) = zpoly_mul p q.
Proof.
  intros p q.
  assert (Eopp : forall u, zpoly_opp u = zpoly_scale (-1) u)
    by (intro u; induction u as [| a u IHu]; simpl; [reflexivity | rewrite IHu; f_equal; ring]).
  rewrite (Eopp p), (Eopp q), zpoly_mul_scale_l, zpoly_mul_scale_r, zpoly_scale_comp.
  change ((-1) * (-1)) with 1; apply zpoly_scale_1.
Qed.

Lemma zpoly_mul_singleton_r : forall p c,
  p <> [] -> zpoly_mul p [c] = zpoly_scale c p.
Proof.
  induction p as [| a [| a' p'] IH]; intros c Hp; [congruence | |].
  - simpl; f_equal; ring.
  - remember (a' :: p') as p1 eqn:Ep1.
    assert (Hp1 : p1 <> []) by (subst p1; discriminate).
    cbn [zpoly_mul]; rewrite (IH c Hp1); subst p1; simpl.
    f_equal; ring.
Qed.

Lemma zpoly_mul_cons_r : forall p b q,
  p <> [] -> q <> [] ->
  zpoly_mul p (b :: q) = zpoly_add (zpoly_scale b p) (0 :: zpoly_mul p q).
Proof.
  induction p as [| a [| a' p'] IH]; intros b q Hp Hq; [congruence | |].
  - rewrite !zpoly_mul_singleton_l by (discriminate || exact Hq).
    simpl; f_equal; ring.
  - remember (a' :: p') as p1 eqn:Ep1.
    assert (Hp1 : p1 <> []) by (subst p1; discriminate).
    clear a' p' Ep1.
    cbn [zpoly_mul]; rewrite (IH b q Hp1 Hq).
    cbn [zpoly_scale map zpoly_add]; fold (zpoly_scale a q) (zpoly_scale b p1).
    f_equal; [ring |].
    rewrite <- !zpoly_add_assoc, (zpoly_add_comm (zpoly_scale a q) (zpoly_scale b p1)).
    reflexivity.
Qed.

Lemma zpoly_mul_comm : forall p q,
  p <> [] -> q <> [] -> zpoly_mul p q = zpoly_mul q p.
Proof.
  intros p; induction q as [| b [| b' q'] IH]; intros Hp Hq; [congruence | |].
  - rewrite zpoly_mul_singleton_r, zpoly_mul_singleton_l by exact Hp; reflexivity.
  - remember (b' :: q') as q1 eqn:Eq1.
    assert (Hq1 : q1 <> []) by (subst q1; discriminate).
    rewrite zpoly_mul_cons_r by assumption.
    cbn [zpoly_mul]; rewrite (IH Hp Hq1); reflexivity.
Qed.

(** Monic integer polynomials of degree d: *)
Definition zpoly_monic_deg (p : list Z) (d : nat) : Prop :=
  length p = S d /\ last p 0 = 1.

Lemma zpoly_monic_nonempty : forall p d, zpoly_monic_deg p d -> p <> [].
Proof. intros p d [Hl _] E; subst p; simpl in Hl; discriminate. Qed.

Lemma zpoly_mul_monic : forall p q d1 d2,
  zpoly_monic_deg p d1 -> zpoly_monic_deg q d2 ->
  zpoly_monic_deg (zpoly_mul p q) (d1 + d2).
Proof.
  intros p q d1 d2 [Hlp Hmp] [Hlq Hmq].
  assert (Hp : p <> []) by (intro E; subst p; discriminate).
  assert (Hq : q <> []) by (intro E; subst q; discriminate).
  split.
  - rewrite length_zpoly_mul by assumption; lia.
  - rewrite last_zpoly_mul by assumption; rewrite Hmp, Hmq; ring.
Qed.

(** Bridge to list Q (FieldExtension / IrreducibilityQ): *)
Definition zpoly_to_qpoly (p : list Z) : list Q := map inject_Z p.

Lemma length_zpoly_to_qpoly : forall p,
  length (zpoly_to_qpoly p) = length p.
Proof. intro p; unfold zpoly_to_qpoly; apply length_map. Qed.

Lemma eval_zpoly_to_qpoly : forall p x,
  (eval_poly (zpoly_to_qpoly p) (inject_Z x) == inject_Z (zpoly_eval p x))%Q.
Proof.
  induction p as [| a p IH]; intro x; simpl; [reflexivity |].
  rewrite IH, <- inject_Z_mult, <- inject_Z_plus; reflexivity.
Qed.

Lemma zpoly_monic_lead_nz : forall p d,
  zpoly_monic_deg p d ->
  lead_nz (zpoly_to_qpoly p) /\ poly_degree (zpoly_to_qpoly p) = d.
Proof.
  intros p d [Hl Hlast].
  assert (Hp : p <> []) by (intro E; subst p; discriminate).
  split.
  - unfold lead_nz, zpoly_to_qpoly.
    rewrite (last_map_ne Z Q inject_Z p 0 0%Q Hp), Hlast.
    exact one_nz.
  - unfold poly_degree; rewrite length_zpoly_to_qpoly, Hl; reflexivity.
Qed.

Lemma Forall2_Qeq_refl : forall l, Forall2 Qeq l l.
Proof. induction l as [| x l IH]; constructor; [reflexivity | exact IH]. Qed.

Lemma Forall2_Qeq_sym : forall l1 l2, Forall2 Qeq l1 l2 -> Forall2 Qeq l2 l1.
Proof. induction 1; constructor; [symmetry; assumption | assumption]. Qed.

Lemma Forall2_Qeq_trans : forall l1 l2 l3,
  Forall2 Qeq l1 l2 -> Forall2 Qeq l2 l3 -> Forall2 Qeq l1 l3.
Proof.
  intros l1 l2 l3 H12; revert l3.
  induction H12 as [| x y l1 l2 Hxy _ IH]; intros l3 H23; inversion H23; subst; constructor.
  - transitivity y; assumption.
  - apply IH; assumption.
Qed.

Lemma zpoly_to_qpoly_add : forall p q,
  Forall2 Qeq (zpoly_to_qpoly (zpoly_add p q))
              (poly_add (zpoly_to_qpoly p) (zpoly_to_qpoly q)).
Proof.
  induction p as [| a p IH]; intros [| b q]; simpl.
  - constructor.
  - apply Forall2_Qeq_refl.
  - apply Forall2_Qeq_refl.
  - constructor; [rewrite inject_Z_plus; reflexivity | apply IH].
Qed.

Lemma zpoly_to_qpoly_scale : forall c p,
  Forall2 Qeq (zpoly_to_qpoly (zpoly_scale c p))
              (poly_scale (inject_Z c) (zpoly_to_qpoly p)).
Proof.
  intros c; induction p as [| a p IH]; simpl; [constructor |].
  constructor; [rewrite inject_Z_mult; reflexivity | exact IH].
Qed.

Lemma Forall2_poly_add_comp : forall a1 a2 b1 b2,
  Forall2 Qeq a1 a2 -> Forall2 Qeq b1 b2 ->
  Forall2 Qeq (poly_add a1 b1) (poly_add a2 b2).
Proof.
  intros a1 a2 b1 b2 Ha; revert b1 b2.
  induction Ha as [| x1 x2 a1 a2 Hx Ha IH]; intros b1 b2 Hb.
  - exact Hb.
  - destruct Hb as [| y1 y2 b1 b2 Hy Hb]; simpl.
    + constructor; [exact Hx | exact Ha].
    + constructor; [rewrite Hx, Hy; reflexivity | exact (IH _ _ Hb)].
Qed.

Lemma Forall2_poly_scale_comp : forall (c1 c2 : Q) p1 p2,
  (c1 == c2)%Q -> Forall2 Qeq p1 p2 ->
  Forall2 Qeq (poly_scale c1 p1) (poly_scale c2 p2).
Proof.
  intros c1 c2 p1 p2 Hc Hp; induction Hp as [| x1 x2 p1 p2 Hx Hp IH]; simpl; [constructor |].
  constructor; [rewrite Hc, Hx; reflexivity | exact IH].
Qed.

Lemma zpoly_to_qpoly_mul : forall p q,
  Forall2 Qeq (zpoly_to_qpoly (zpoly_mul p q))
              (poly_mul (zpoly_to_qpoly p) (zpoly_to_qpoly q)).
Proof.
  induction p as [| a p IH]; intro q; simpl; [constructor |].
  eapply Forall2_Qeq_trans; [apply zpoly_to_qpoly_add |].
  apply Forall2_poly_add_comp.
  - apply zpoly_to_qpoly_scale.
  - simpl; constructor; [reflexivity | apply IH].
Qed.

Lemma zpoly_to_qpoly_inj : forall p q,
  Forall2 Qeq (zpoly_to_qpoly p) (zpoly_to_qpoly q) -> p = q.
Proof.
  induction p as [| a p IH]; intros [| b q] H; inversion H as [| ? ? ? ? Hhd Htl]; subst; [reflexivity |].
  unfold Qeq, inject_Z in Hhd; simpl in Hhd; assert (a = b) by lia; subst b; f_equal; exact (IH q Htl).
Qed.

(** Constructive exact monic division in Z[x]: *)
Fixpoint zpoly_quot_monic (m : nat) (f g : list Z) : list Z :=
  let c := last f 0 in
  match m with
  | O => [c]
  | S m' =>
      let V := repeat 0 (S m') ++ zpoly_scale c g in
      zpoly_quot_monic m' (removelast (zpoly_sub f V)) g ++ [c]
  end.

Definition zpoly_div_monic (f g : list Z) : option (list Z) :=
  if (length g <=? length f)%nat && (1 <=? length g)%nat then
    let q := zpoly_quot_monic (length f - length g) f g in
    if list_eq_dec Z.eq_dec f (zpoly_mul q g) then Some q else None
  else None.

Lemma length_zpoly_quot_monic : forall m f g,
  length (zpoly_quot_monic m f g) = S m.
Proof.
  induction m as [| m IH]; intros f g; simpl; [reflexivity |].
  rewrite length_app, IH; simpl; lia.
Qed.

Lemma list_snoc_decomp : forall (A : Type) (l : list A) (d : A),
  l <> [] -> l = removelast l ++ [last l d] /\ S (length (removelast l)) = length l.
Proof.
  intros A; induction l as [| x [| y l] IH]; intros d Hne; [congruence | |].
  - simpl; split; reflexivity.
  - destruct (IH d ltac:(discriminate)) as [Eq El].
    cbn [removelast last length app] in *.
    split; [f_equal; exact Eq | lia].
Qed.

Lemma zpoly_mul_snoc : forall q' c g,
  q' <> [] -> g <> [] ->
  zpoly_mul (q' ++ [c]) g = zpoly_add (zpoly_mul q' g) (repeat 0 (length q') ++ zpoly_scale c g).
Proof.
  induction q' as [| a [| a' q''] IH]; intros c g Hq Hg; [congruence | |].
  - cbn [app length repeat].
    change (zpoly_mul [a; c] g) with (zpoly_add (zpoly_scale a g) (0 :: zpoly_mul [c] g)).
    rewrite !zpoly_mul_singleton_l by exact Hg; reflexivity.
  - remember (a' :: q'') as q1 eqn:Eq1.
    assert (Hq1 : q1 <> []) by (subst q1; discriminate).
    clear a' q'' Eq1.
    change ((a :: q1) ++ [c]) with (a :: (q1 ++ [c])).
    cbn [zpoly_mul length repeat app].
    rewrite (IH c g Hq1 Hg).
    assert (E0 : forall u v, 0 :: zpoly_add u v = zpoly_add (0 :: u) (0 :: v))
      by (intros; reflexivity).
    rewrite E0, <- zpoly_add_assoc; reflexivity.
Qed.

Lemma removelast_zpoly_sub_cancel : forall u v,
  length v = S (length u) ->
  removelast (zpoly_sub (zpoly_add u v) v) = u.
Proof.
  induction u as [| a u IH]; intros [| b v] Hlen; simpl in Hlen; try lia.
  - destruct v; simpl in Hlen; [| lia]; reflexivity.
  - assert (Hne : zpoly_sub (zpoly_add u v) v <> []).
    { intro E; pose proof (length_zpoly_sub (zpoly_add u v) v) as Hl.
      rewrite E, length_zpoly_add in Hl; simpl in Hl; lia. }
    unfold zpoly_sub; simpl; fold (zpoly_sub (zpoly_add u v) v).
    destruct (zpoly_sub (zpoly_add u v) v) eqn:Es; [congruence |].
    rewrite <- Es; replace (a + b + - b) with a by ring.
    f_equal; apply IH; lia.
Qed.

Lemma zpoly_quot_monic_complete : forall m q g k,
  zpoly_monic_deg g k ->
  length q = S m ->
  zpoly_quot_monic m (zpoly_mul q g) g = q.
Proof.
  induction m as [| m IH]; intros q g k [Hlg Hmg] Hlq.
  - destruct q as [| c [| ? ?]]; simpl in Hlq; try lia.
    assert (Hg : g <> []) by (intro E; subst g; discriminate).
    cbn [zpoly_quot_monic]; rewrite zpoly_mul_singleton_l, last_zpoly_scale by exact Hg.
    rewrite Hmg, Z.mul_1_r; reflexivity.
  - assert (Hq_ne : q <> []) by (intro E; subst q; discriminate).
    assert (Hg_ne : g <> []) by (intro E; subst g; discriminate).
    destruct (list_snoc_decomp Z q 0 Hq_ne) as [Eq Elq].
    set (q' := removelast q) in *; set (c := last q 0) in *.
    assert (Hlq' : length q' = S m) by lia.
    assert (Hq'_ne : q' <> []) by (intro E; rewrite E in Hlq'; discriminate).
    rewrite Eq.
    rewrite zpoly_mul_snoc by assumption.
    set (U := zpoly_mul q' g).
    set (V := repeat 0 (length q') ++ zpoly_scale c g).
    assert (HlU : length U = (m + S k)%nat)
      by (unfold U; rewrite length_zpoly_mul by assumption; lia).
    assert (HlV : length V = S (length U))
      by (unfold V; rewrite length_app, repeat_length, length_zpoly_scale; lia).
    assert (Hlast_add : last (zpoly_add U V) 0 = c).
    { rewrite last_zpoly_add_lt_r by lia.
      unfold V; rewrite last_app by (intro E; pose proof (f_equal (@length Z) E) as Hl;
                                     rewrite length_zpoly_scale in Hl; simpl in Hl; lia).
      rewrite last_zpoly_scale by exact Hg_ne; rewrite Hmg; ring. }
    cbn [zpoly_quot_monic]; cbv zeta.
    rewrite Hlast_add, <- Hlq'.
    fold V.
    rewrite removelast_zpoly_sub_cancel by exact HlV.
    unfold U; rewrite (IH q' g k (conj Hlg Hmg) Hlq'); reflexivity.
Qed.

Theorem zpoly_div_monic_exact_iff : forall f g q n k,
  zpoly_monic_deg f n ->
  zpoly_monic_deg g k ->
  (k <= n)%nat ->
  (zpoly_div_monic f g = Some q <->
   zpoly_monic_deg q (n - k) /\ f = zpoly_mul q g).
Proof.
  intros f g q n k [Hlf Hmf] [Hlg Hmg] Hkn.
  assert (Hg_ne : g <> []) by (intro E; subst g; discriminate).
  unfold zpoly_div_monic.
  replace (length g <=? length f)%nat with true by (symmetry; apply Nat.leb_le; lia).
  replace (1 <=? length g)%nat with true by (symmetry; apply Nat.leb_le; lia).
  cbn [andb]; replace (length f - length g)%nat with (n - k)%nat by lia.
  split.
  - intro H; destruct (list_eq_dec Z.eq_dec f (zpoly_mul (zpoly_quot_monic (n - k) f g) g)) as [Heq | _];
      [injection H as <- | discriminate].
    assert (Hlq : length (zpoly_quot_monic (n - k) f g) = S (n - k))
      by apply length_zpoly_quot_monic.
    assert (Hq_ne : zpoly_quot_monic (n - k) f g <> [])
      by (intro E; rewrite E in Hlq; discriminate).
    split; [split; [exact Hlq |] | exact Heq].
    pose proof (f_equal (fun u => last u 0) Heq) as Hlast.
    simpl in Hlast; rewrite Hmf, last_zpoly_mul in Hlast by assumption.
    rewrite Hmg, Z.mul_1_r in Hlast; symmetry; exact Hlast.
  - intros [[Hlq _] ->].
    rewrite (zpoly_quot_monic_complete (n - k) q g k (conj Hlg Hmg) Hlq).
    destruct (list_eq_dec Z.eq_dec (zpoly_mul q g) (zpoly_mul q g)) as [_ | Hne];
      [reflexivity | exfalso; exact (Hne eq_refl)].
Qed.

(* ========================================================================= *)
(* 2. Smallest Prime Divisor and Gauss's Lemma for Monic Z[x] Polynomials    *)
(* ========================================================================= *)

Lemma smallest_prime_div : forall c : Z,
  1 < c -> exists p : Z, prime p /\ (p | c).
Proof.
  intro c.
  remember (Z.to_nat c) as m eqn:Em.
  revert c Em.
  induction m as [m IH] using lt_wf_ind.
  intros c Em Hc.
  set (cands := filter (fun d => Z.rem c (Z.of_nat d) =? 0) (seq 2 (Z.to_nat c))).
  destruct cands as [| d0 rest] eqn:Ecands.
  - exfalso.
    assert (Hin : In (Z.to_nat c) cands).
    { unfold cands; apply filter_In; split.
      - apply in_seq; lia.
      - rewrite Z2Nat.id by lia; apply Z.eqb_eq, Z.rem_same; lia. }
    rewrite Ecands in Hin; exact Hin.
  - assert (Hd0_in : In d0 (filter (fun d => Z.rem c (Z.of_nat d) =? 0) (seq 2 (Z.to_nat c))))
      by (fold cands; rewrite Ecands; left; reflexivity).
    apply filter_In in Hd0_in as [Hd0_seq Hd0_rem].
    apply in_seq in Hd0_seq; apply Z.eqb_eq in Hd0_rem.
    set (p := Z.of_nat d0).
    assert (Hp2 : 2 <= p) by (unfold p; lia).
    assert (Hp_div : (p | c))
      by (apply Z.rem_divide; [lia | exact Hd0_rem]).
    destruct (Z_lt_ge_dec p c) as [Hpc | Hpc].
    + (* p < c: by IH on p, p has a prime divisor q, which also divides c! *)
      destruct (IH (Z.to_nat p) ltac:(lia) p eq_refl ltac:(lia)) as [q [Hq_pr Hqp]].
      exists q; split; [exact Hq_pr | exact (Z.divide_trans q p c Hqp Hp_div)].
    + (* p >= c and p <= c + 1; actually since p | c and c > 1, p <= c, so p = c and no smaller d >= 2 divides c *)
      assert (Hpc_le : p <= c) by (apply Z.divide_pos_le; [lia | exact Hp_div]).
      assert (Hp_eq : p = c) by lia.
      exists p; split; [| exact Hp_div].
      apply prime_intro; [lia |].
      intros n Hn.
      apply Zgcd_1_rel_prime.
      set (g := Z.gcd n p).
      assert (Hg_nn : 0 <= g) by apply Z.gcd_nonneg.
      assert (Hg_div_n : (g | n)) by apply Z.gcd_divide_l.
      assert (Hg_div_p : (g | p)) by apply Z.gcd_divide_r.
      assert (Hg_pos : 1 <= g).
      { destruct (Z.eq_dec g 0) as [Eg0 |]; [| lia].
        unfold g in Eg0; apply Z.gcd_eq_0_r in Eg0; lia. }
      assert (Hg_le_n : g <= n) by (apply Z.divide_pos_le; [lia | exact Hg_div_n]).
      destruct (Z_lt_ge_dec g 2) as [Hg1 | Hg2]; [lia | exfalso].
      (* g >= 2 divides c, so Z.to_nat g appears in seq 2 (Z.to_nat c) BEFORE d0! *)
      assert (Hg_div_c : (g | c)) by (rewrite <- Hp_eq; exact Hg_div_p).
      assert (Hg_rem : Z.rem c g = 0) by (apply Z.rem_divide; [lia | exact Hg_div_c]).
      (* Every element of seq 2 k before d0 fails the filter! Prove general head-of-filter minimum property: *)
      assert (Hmin : forall start len pred x y rs,
        filter pred (seq start len) = x :: rs ->
        In y (seq start len) -> pred y = true -> (x <= y)%nat).
      { clear; intros start len; revert start; induction len as [| len IHl]; intros start pred x y rs Ef Hy Hpy;
          [inversion Hy |].
        cbn [seq filter] in Ef, Hy.
        destruct Hy as [<- | Hy].
        - rewrite Hpy in Ef; injection Ef as <- _; lia.
        - destruct (pred start).
          + injection Ef as <- _; apply in_seq in Hy; lia.
          + exact (IHl (S start) pred x y rs Ef Hy Hpy). }
      pose proof (Hmin 2%nat (Z.to_nat c) (fun d => Z.rem c (Z.of_nat d) =? 0) d0 (Z.to_nat g) rest Ecands) as Hle.
      assert (Hgin : In (Z.to_nat g) (seq 2 (Z.to_nat c))) by (apply in_seq; lia).
      assert (Hgpred : (Z.rem c (Z.of_nat (Z.to_nat g)) =? 0) = true)
        by (rewrite Z2Nat.id by lia; apply Z.eqb_eq; exact Hg_rem).
      specialize (Hle Hgin Hgpred); unfold p in *; lia.
Qed.

(** Divisibility of all coefficients of a ZPoly by p: *)
Definition zpoly_all_div (p : Z) (P : list Z) : Prop :=
  Forall (fun a => (p | a)) P.

Lemma zpoly_all_div_scale : forall p c P,
  (p | c) -> zpoly_all_div p (zpoly_scale c P).
Proof.
  intros p c; induction P as [| a P IH]; intro Hc; simpl; constructor.
  - apply Z.divide_mul_l; exact Hc.
  - exact (IH Hc).
Qed.

Lemma zpoly_all_div_add_inv_r : forall p A B,
  zpoly_all_div p A -> zpoly_all_div p (zpoly_add A B) -> zpoly_all_div p B.
Proof.
  intros p; induction A as [| a A IH]; intros [| b B] HA HAB; [constructor | exact HAB | constructor |].
  inversion HA; subst; inversion HAB; subst.
  constructor.
  - replace b with ((a + b) - a) by ring.
    apply Z.divide_sub_r; assumption.
  - exact (IH B H2 H4).
Qed.

Lemma zpoly_all_div_add : forall p A B,
  zpoly_all_div p A -> zpoly_all_div p B -> zpoly_all_div p (zpoly_add A B).
Proof.
  intros p; induction A as [| a A IH]; intros [| b B] HA HB;
    [exact HB | exact HB | exact HA |].
  inversion HA as [| ? ? Ha HA']; subst; inversion HB as [| ? ? Hb HB']; subst.
  simpl; constructor; [apply Z.divide_add_r; assumption | exact (IH B HA' HB')].
Qed.

Lemma zpoly_all_div_sub_cancel_l : forall p U V W,
  zpoly_all_div p (zpoly_sub V W) ->
  zpoly_all_div p (zpoly_sub (zpoly_add U V) (zpoly_add U W)).
Proof.
  intros p; induction U as [| u U IHu]; intros V W Hvw; [exact Hvw |].
  destruct V as [| v V], W as [| w W].
  - rewrite !zpoly_add_nil_r.
    clear -u U; revert u; induction U as [| u2 U IHU]; intro u; unfold zpoly_sub; simpl;
      [constructor; [replace (u + - u) with 0 by ring; apply Z.divide_0_r | constructor]
      | constructor; [replace (u + - u) with 0 by ring; apply Z.divide_0_r | apply IHU]].
  - rewrite zpoly_add_nil_r in *.
    unfold zpoly_sub in Hvw |- *; simpl in Hvw |- *.
    inversion Hvw as [| ? ? Hw Htl]; subst.
    constructor; [replace (u + - (u + w)) with (- w) by ring; exact Hw |].
    pose proof (IHu [] W Htl) as H; simpl in H; rewrite zpoly_add_nil_r in H; exact H.
  - rewrite zpoly_add_nil_r in *.
    unfold zpoly_sub in Hvw |- *; simpl in Hvw |- *.
    inversion Hvw as [| ? ? Hv Htl]; subst.
    constructor; [replace (u + v + - u) with v by ring; exact Hv |].
    assert (Htl' : zpoly_all_div p (zpoly_sub V []))
      by (unfold zpoly_sub; simpl; rewrite zpoly_add_nil_r; exact Htl).
    pose proof (IHu V [] Htl') as H; unfold zpoly_sub in H; simpl in H; rewrite !zpoly_add_nil_r in H; exact H.
  - unfold zpoly_sub in Hvw |- *; simpl in Hvw |- *.
    inversion Hvw as [| ? ? Hvw0 Htl]; subst.
    constructor; [replace (u + v + - (u + w)) with (v + - w) by ring; exact Hvw0 | exact (IHu V W Htl)].
Qed.

Lemma zpoly_mul_0_cons_congr : forall p G H',
  zpoly_all_div p (zpoly_sub (zpoly_mul G (0 :: H')) (0 :: zpoly_mul G H')).
Proof.
  intros p; induction G as [| c G IH]; intro H'.
  - simpl; constructor; [apply Z.divide_0_r | constructor].
  - unfold zpoly_sub at 1; cbn [zpoly_mul zpoly_opp map zpoly_add].
    constructor; [ring_simplify; apply Z.divide_0_r |].
    change (zpoly_add (zpoly_add (zpoly_scale c H') (zpoly_mul G (0 :: H')))
                      (zpoly_opp (zpoly_add (zpoly_scale c H') (0 :: zpoly_mul G H'))))
      with (zpoly_sub (zpoly_add (zpoly_scale c H') (zpoly_mul G (0 :: H')))
                      (zpoly_add (zpoly_scale c H') (0 :: zpoly_mul G H'))).
    apply zpoly_all_div_sub_cancel_l; exact (IH H').
Qed.

Lemma zpoly_all_div_sub_inv_r : forall p X Y,
  zpoly_all_div p X -> zpoly_all_div p (zpoly_sub X Y) -> zpoly_all_div p Y.
Proof.
  intros p; induction X as [| x X IH]; intros [| y Y] HX HXY; [constructor | | constructor |].
  - clear HX; unfold zpoly_sub in HXY; simpl in HXY.
    inversion HXY as [| ? ? Hy Htl]; subst.
    constructor; [replace y with (- (- y)) by ring; apply Z.divide_opp_r; exact Hy |].
    clear -Htl; induction Y as [| z Y IHY]; [constructor |].
    simpl in Htl; inversion Htl as [| ? ? Hz Htl']; subst.
    constructor; [replace z with (- (- z)) by ring; apply Z.divide_opp_r; exact Hz | exact (IHY Htl')].
  - inversion HX as [| ? ? Hx HX']; subst.
    unfold zpoly_sub in HXY; simpl in HXY; inversion HXY as [| ? ? Hxy Htl]; subst.
    constructor; [replace y with (x - (x + - y)) by ring; apply Z.divide_sub_r; assumption |].
    exact (IH Y HX' Htl).
Qed.

Lemma zpoly_mul_cons_r_div_step : forall p G b H',
  (p | b) ->
  zpoly_all_div p (zpoly_mul G (b :: H')) ->
  zpoly_all_div p (zpoly_mul G H').
Proof.
  intros p G b H' Hb Hmul.
  assert (Hdiff : zpoly_all_div p (zpoly_sub (zpoly_mul G (b :: H')) (zpoly_mul G (0 :: H')))).
  { clear Hmul; revert b H' Hb; induction G as [| c G IH]; intros b H' Hb; simpl; [constructor |].
    unfold zpoly_sub at 1; cbn [zpoly_scale map zpoly_add zpoly_opp].
    constructor; [replace (c * b + 0 + - (c * 0 + 0)) with (c * b) by ring; apply Z.divide_mul_r; exact Hb |].
    fold (zpoly_scale c H').
    change (zpoly_add (zpoly_add (zpoly_scale c H') (zpoly_mul G (b :: H')))
                      (zpoly_opp (zpoly_add (zpoly_scale c H') (zpoly_mul G (0 :: H')))))
      with (zpoly_sub (zpoly_add (zpoly_scale c H') (zpoly_mul G (b :: H')))
                      (zpoly_add (zpoly_scale c H') (zpoly_mul G (0 :: H')))).
    apply zpoly_all_div_sub_cancel_l; exact (IH b H' Hb). }
  pose proof (zpoly_all_div_sub_inv_r p _ _ Hmul Hdiff) as H0.
  pose proof (zpoly_all_div_sub_inv_r p _ _ H0 (zpoly_mul_0_cons_congr p G H')) as Hcons.
  inversion Hcons; assumption.
Qed.

(** Gauss's prime-content lemma by pure structural induction on G, then H: *)
Theorem zpoly_mul_prime_div : forall p G H,
  prime p ->
  zpoly_all_div p (zpoly_mul G H) ->
  zpoly_all_div p G \/ zpoly_all_div p H.
Proof.
  intros p G H Hpr.
  pose proof (prime_ge_2 p Hpr) as Hp2.
  revert H; induction G as [| a G IHG]; intros H Hmul.
  - left; constructor.
  - destruct (Z.eq_dec (Z.rem a p) 0) as [Erem | Hnrem].
    + assert (Ha : (p | a)) by (apply Z.rem_divide; [lia | exact Erem]).
      cbn [zpoly_mul] in Hmul.
      pose proof (zpoly_all_div_add_inv_r p _ _ (zpoly_all_div_scale p a H Ha) Hmul) as H0mul.
      inversion H0mul as [| ? ? _ Hmul']; subst.
      destruct (IHG H Hmul') as [HG | HH].
      * left; constructor; [exact Ha | exact HG].
      * right; exact HH.
    + assert (Hna : ~ (p | a))
        by (intro Ha; apply Hnrem; apply Z.rem_divide; [lia | exact Ha]).
      right.
      induction H as [| b H' IHH]; [constructor |].
      assert (Hab : (p | a * b)).
      { cbn [zpoly_mul zpoly_scale zpoly_add] in Hmul.
        inversion Hmul as [| ? ? Hhd _]; subst.
        replace (a * b) with (a * b + 0) by ring; exact Hhd. }
      destruct (prime_mult p Hpr a b Hab) as [Ha | Hb]; [contradiction |].
      constructor; [exact Hb |].
      apply IHH.
      exact (zpoly_mul_cons_r_div_step p (a :: G) b H' Hb Hmul).
Qed.

Lemma zpoly_unscale_prime : forall p P,
  2 <= p ->
  zpoly_all_div p P ->
  exists P', length P' = length P /\ P = zpoly_scale p P'.
Proof.
  intros p; induction P as [| a P IH]; intros Hp Hdiv.
  - exists []; split; reflexivity.
  - inversion Hdiv as [| ? ? [k ->] HP]; subst.
    destruct (IH Hp HP) as [P' [Hlen ->]].
    exists (k :: P'); simpl; split; [lia | f_equal; ring].
Qed.

(** Clearing denominators of a Q-polynomial: *)
Fixpoint clear_qpoly (qs : list Q) : Z * list Z :=
  match qs with
  | [] => (1, [])
  | q :: rest =>
      let (D, R) := clear_qpoly rest in
      let b := Z.pos (Qden q) in
      (b * D, (Qnum q * D) :: zpoly_scale b R)
  end.

Lemma clear_qpoly_spec : forall qs,
  let (D, R) := clear_qpoly qs in
  0 < D /\
  length R = length qs /\
  Forall2 Qeq (poly_scale (inject_Z D) qs) (zpoly_to_qpoly R).
Proof.
  induction qs as [| q rest IH]; cbn [clear_qpoly]; [split; [lia | split; [reflexivity | constructor]] |].
  destruct (clear_qpoly rest) as [D R].
  destruct IH as [HD [Hlen Hfa]].
  set (b := Z.pos (Qden q)).
  assert (Hb : 0 < b) by (unfold b; lia).
  split; [nia | split; [cbn [length]; rewrite length_zpoly_scale; lia |]].
  cbn [poly_scale zpoly_to_qpoly map]; constructor.
  - destruct q as [qn qd]; unfold b, Qeq, inject_Z, Qmult; cbn [Qnum Qden Pos.mul]; ring.
  - assert (Hscale_comp : forall (c1 c2 : Q) u,
              Forall2 Qeq (poly_scale (c1 * c2) u) (poly_scale c1 (poly_scale c2 u))).
    { clear; intros c1 c2; induction u as [| x u IHu]; simpl; [constructor |].
      constructor; [ring | exact IHu]. }
    eapply Forall2_Qeq_trans; [rewrite inject_Z_mult; apply Hscale_comp |].
    eapply Forall2_Qeq_trans; [apply Forall2_poly_scale_comp; [reflexivity | exact Hfa] |].
    apply Forall2_Qeq_sym, zpoly_to_qpoly_scale.
Qed.

Lemma poly_scale_mul_both : forall (c1 c2 : Q) f g,
  Forall2 Qeq (poly_scale (c1 * c2) (poly_mul f g))
              (poly_mul (poly_scale c1 f) (poly_scale c2 g)).
Proof.
  intros c1 c2; induction f as [| a f IH]; intro g; simpl; [constructor |].
  assert (Hadd : forall k u v,
            Forall2 Qeq (poly_scale k (poly_add u v)) (poly_add (poly_scale k u) (poly_scale k v))).
  { clear; intro k; induction u as [| x u IHu]; intros [| y v]; simpl;
      try apply Forall2_Qeq_refl.
    constructor; [ring | apply IHu]. }
  eapply Forall2_Qeq_trans; [apply Hadd |].
  apply Forall2_poly_add_comp.
  - clear; induction g as [| b g IHg]; simpl; [constructor | constructor; [ring | exact IHg]].
  - simpl; constructor; [ring | apply IH].
Qed.

(** Gauss cancellation of positive integer scalar C from C * f = G * H: *)
Lemma gauss_cancel_scalar : forall C f G H,
  0 < C ->
  zpoly_scale C f = zpoly_mul G H ->
  exists G1 H1,
    length G1 = length G /\
    length H1 = length H /\
    f = zpoly_mul G1 H1.
Proof.
  intro C.
  remember (Z.to_nat C) as m eqn:Em.
  revert C Em.
  induction m as [m IH] using lt_wf_ind.
  intros C Em f G H HC Heq.
  destruct (Z_lt_ge_dec 1 C) as [HC1 | HC1].
  - destruct (smallest_prime_div C HC1) as [p [Hpr [C' EC]]].
    pose proof (prime_ge_2 p Hpr) as Hp2.
    assert (HC' : 0 < C' /\ C' < C) by nia.
    assert (Hm' : (Z.to_nat C' < m)%nat) by lia.
    destruct HC' as [HC' _].
    assert (Hall : zpoly_all_div p (zpoly_mul G H)).
    { rewrite <- Heq, EC, Z.mul_comm, <- zpoly_scale_comp.
      apply zpoly_all_div_scale, Z.divide_refl. }
    destruct (zpoly_mul_prime_div p G H Hpr Hall) as [HG | HH].
    + destruct (zpoly_unscale_prime p G Hp2 HG) as [G' [HlenG ->]].
      rewrite zpoly_mul_scale_l in Heq.
      rewrite EC, Z.mul_comm, <- zpoly_scale_comp in Heq.
      apply zpoly_scale_inj in Heq; [| lia].
      destruct (IH (Z.to_nat C') Hm' C' eq_refl f G' H HC' Heq) as [G1 [H1 [Hl1 [Hl2 Ef]]]].
      exists G1, H1; repeat split; [lia | exact Hl2 | exact Ef].
    + destruct (zpoly_unscale_prime p H Hp2 HH) as [H' [HlenH ->]].
      rewrite zpoly_mul_scale_r in Heq.
      rewrite EC, Z.mul_comm, <- zpoly_scale_comp in Heq.
      apply zpoly_scale_inj in Heq; [| lia].
      destruct (IH (Z.to_nat C') Hm' C' eq_refl f G H' HC' Heq) as [G1 [H1 [Hl1 [Hl2 Ef]]]].
      exists G1, H1; repeat split; [exact Hl1 | lia | exact Ef].
  - assert (C = 1) by lia; subst C.
    rewrite zpoly_scale_1 in Heq.
    exists G, H; repeat split; exact Heq.
Qed.

(** ** Theorem 1: Gauss's Lemma for Monic Integer Polynomials *)
Theorem monic_reducible_Q_iff_Z : forall f n,
  zpoly_monic_deg f n ->
  (2 <= n)%nat ->
  (reducible_Q (zpoly_to_qpoly f) <->
   exists g h d1 d2,
     (1 <= d1)%nat /\ (1 <= d2)%nat /\ (d1 + d2 = n)%nat /\
     zpoly_monic_deg g d1 /\ zpoly_monic_deg h d2 /\
     f = zpoly_mul g h).
Proof.
  intros f n [Hlf Hmf] Hn2.
  split.
  - intros [gQ [hQ [Hlg_nz [Hlh_nz [Hdg [Hdh HF]]]]]].
    destruct (factor_degrees (zpoly_to_qpoly f) gQ hQ Hdg Hdh HF) as [Hdeg_sum _].
    unfold poly_degree in Hdg, Hdh, Hdeg_sum.
    rewrite length_zpoly_to_qpoly, Hlf in Hdeg_sum; simpl in Hdeg_sum.
    pose proof (clear_qpoly_spec gQ) as Hg_cl.
    destruct (clear_qpoly gQ) as [Dg G0].
    destruct Hg_cl as [HDg [HlenG0 HfaG]].
    pose proof (clear_qpoly_spec hQ) as Hh_cl.
    destruct (clear_qpoly hQ) as [Dh H0].
    destruct Hh_cl as [HDh [HlenH0 HfaH]].
    assert (HF_scaled : Forall2 Qeq (zpoly_to_qpoly (zpoly_scale (Dg * Dh) f))
                                    (zpoly_to_qpoly (zpoly_mul G0 H0))).
    { eapply Forall2_Qeq_trans; [apply zpoly_to_qpoly_scale |].
      eapply Forall2_Qeq_trans; [apply (Forall2_poly_scale_comp _ _ _ _ (Qeq_refl _) HF) |].
      rewrite inject_Z_mult.
      eapply Forall2_Qeq_trans; [apply poly_scale_mul_both |].
      assert (Hmul_comp : forall a1 a2 b1 b2,
                Forall2 Qeq a1 a2 -> Forall2 Qeq b1 b2 ->
                Forall2 Qeq (poly_mul a1 b1) (poly_mul a2 b2)).
      { clear; intros a1 a2 b1 b2 Ha; induction Ha as [| x1 x2 a1 a2 Hx Ha IH]; intro Hb; simpl; [constructor |].
        apply Forall2_poly_add_comp;
          [apply Forall2_poly_scale_comp; assumption
          | constructor; [reflexivity | exact (IH Hb)]]. }
      eapply Forall2_Qeq_trans; [apply (Hmul_comp _ _ _ _ HfaG HfaH) |].
      apply Forall2_Qeq_sym, zpoly_to_qpoly_mul. }
    apply zpoly_to_qpoly_inj in HF_scaled.
    destruct (gauss_cancel_scalar (Dg * Dh) f G0 H0 ltac:(nia) HF_scaled)
      as [G1 [H1 [HlG1 [HlH1 Ef1]]]].
    assert (HG1_ne : G1 <> []) by (intro E; rewrite E in HlG1; simpl in HlG1; lia).
    assert (HH1_ne : H1 <> []) by (intro E; rewrite E in HlH1; simpl in HlH1; lia).
    pose proof (f_equal (fun u => last u 0) Ef1) as Hlast1.
    simpl in Hlast1; rewrite Hmf, last_zpoly_mul in Hlast1 by assumption.
    assert (Hunit : (last G1 0 = 1 /\ last H1 0 = 1) \/ (last G1 0 = -1 /\ last H1 0 = -1)).
    { assert (Ha1 : (last G1 0 | 1)) by (exists (last H1 0); rewrite Z.mul_comm; exact Hlast1).
      destruct (Zdivide_1 _ Ha1) as [HmG | HmG]; rewrite HmG in Hlast1;
        [left; split; [exact HmG | lia] | right; split; [exact HmG | lia]]. }
    set (d1 := pred (length gQ)); set (d2 := pred (length hQ)).
    destruct Hunit as [[HmG HmH] | [HmG HmH]].
    + exists G1, H1, d1, d2.
      unfold zpoly_monic_deg, d1, d2 in *; repeat split; try lia; assumption.
    + exists (zpoly_opp G1), (zpoly_opp H1), d1, d2.
      unfold zpoly_monic_deg, d1, d2 in *; repeat split; try lia.
      * rewrite length_zpoly_opp; lia.
      * rewrite last_zpoly_opp by exact HG1_ne; lia.
      * rewrite length_zpoly_opp; lia.
      * rewrite last_zpoly_opp by exact HH1_ne; lia.
      * rewrite zpoly_mul_opp_both; exact Ef1.
  - intros [g [h [d1 [d2 [Hd1 [Hd2 [Hsum [Hmg [Hmh ->]]]]]]]]].
    destruct (zpoly_monic_lead_nz g d1 Hmg) as [Hlg_nz Hdg].
    destruct (zpoly_monic_lead_nz h d2 Hmh) as [Hlh_nz Hdh].
    exists (zpoly_to_qpoly g), (zpoly_to_qpoly h).
    repeat split; try assumption; [lia | lia | apply zpoly_to_qpoly_mul].
Qed.

(* ========================================================================= *)
(* 3. Newton Falling-Factorial Interpolation and Kronecker's Algorithm       *)
(* ========================================================================= *)

(** 3A. Integer root search via span (List.hd 0 f) and the Z[x] Factor Theorem: *)
Definition zpoly_find_int_root (f : list Z) : option Z :=
  find (fun r => zpoly_eval f r =? 0) (span (List.hd 0 f)).

Lemma zpoly_find_int_root_iff : forall f,
  f <> [] ->
  ((exists o, o = zpoly_find_int_root f /\ exists r, o = Some r) <->
   exists r : Z, zpoly_eval f r = 0).
Proof.
  intros [| a0 rest] Hf; [congruence |].
  split.
  - intros [o [Eo [r Er]]]; rewrite Er in Eo; symmetry in Eo.
    apply find_some in Eo as [_ Hr]; apply Z.eqb_eq in Hr; exists r; exact Hr.
  - intros [r Hr].
    assert (Hin_r : exists r0, In r0 (span a0) /\ (zpoly_eval (a0 :: rest) r0 =? 0) = true).
    { destruct (Z.eq_dec a0 0) as [-> | Ha0].
      - exists 0; split; [apply in_span; lia | simpl; reflexivity].
      - assert (Hdiv : (r | a0))
          by (exists (- zpoly_eval rest r); simpl in Hr; lia).
        exists r; split.
        + apply in_span; apply Z.divide_pos_le; [lia | apply Z.divide_abs_l, Z.divide_abs_r; exact Hdiv].
        + apply Z.eqb_eq; exact Hr. }
    destruct (zpoly_find_int_root (a0 :: rest)) as [r_found |] eqn:Ef.
    + exists (Some r_found); split; [reflexivity | exists r_found; reflexivity].
    + exfalso; destruct Hin_r as [r0 [Hin0 Hev0]].
      pose proof (find_none _ _ Ef r0 Hin0) as Hnone; congruence.
Qed.

Lemma last_zpoly_sub_eq_len : forall u v,
  length u = length v -> u <> [] ->
  last (zpoly_sub u v) 0 = last u 0 - last v 0.
Proof.
  induction u as [| a [| a' u'] IHu]; intros [| b [| b' v']] Hlen Hne;
    try congruence; try (cbn [length] in Hlen; lia).
  - unfold zpoly_sub; simpl; ring.
  - remember (a' :: u') as u1 eqn:Eu1; remember (b' :: v') as v1 eqn:Ev1.
    assert (Hu1 : u1 <> []) by (subst u1; discriminate).
    assert (Hv1 : v1 <> []) by (subst v1; discriminate).
    assert (Hlu1 : length u1 = length v1) by (cbn [length] in Hlen; lia).
    unfold zpoly_sub at 1; cbn [zpoly_opp map zpoly_add]; fold (zpoly_opp v1); fold (zpoly_sub u1 v1).
    rewrite !last_cons_ne by (subst u1 v1; discriminate).
    exact (IHu v1 Hlu1 Hu1).
Qed.

Lemma zpoly_sub_removelast_reconstruct : forall r u v,
  length u = S (length r) -> length v = S (length r) ->
  zpoly_sub u v = r ++ [0] -> u = zpoly_add r v.
Proof.
  induction r as [| w r IHr]; intros [| a u] [| b v] Hlu Hlv Es;
    cbn [length] in Hlu, Hlv; try lia.
  - destruct u, v; cbn [length] in Hlu, Hlv; try lia.
    unfold zpoly_sub in Es; simpl in Es; injection Es as Hab; simpl; f_equal; lia.
  - unfold zpoly_sub in Es; cbn [zpoly_opp map zpoly_add] in Es; fold (zpoly_opp v) in Es; fold (zpoly_sub u v) in Es.
    injection Es as Hab Etail.
    cbn [zpoly_add]; f_equal; [lia | exact (IHr u v ltac:(lia) ltac:(lia) Etail)].
Qed.

Lemma zpoly_root_factor : forall f n r,
  zpoly_monic_deg f n ->
  (1 <= n)%nat ->
  zpoly_eval f r = 0 ->
  exists q, zpoly_monic_deg q (n - 1) /\ f = zpoly_mul q [- r; 1].
Proof.
  assert (Hgen : forall m (f : list Z) r,
    length f = S (S m) ->
    zpoly_eval f r = 0 ->
    exists q, length q = S m /\ last q 0 = last f 0 /\ f = zpoly_mul q [- r; 1]).
  { induction m as [| m IH]; intros f r Hlf Hev.
    - destruct f as [| a0 [| a1 [| ? ?]]]; simpl in Hlf; try lia.
      cbn [zpoly_eval] in Hev.
      exists [a1]; cbn [length last zpoly_mul zpoly_scale map zpoly_add].
      split; [reflexivity | split; [reflexivity | f_equal; [nia | f_equal; ring]]].
    - assert (Hf_ne : f <> []) by (intro E; subst f; discriminate).
      set (c := last f 0).
      set (V := repeat 0 (S m) ++ zpoly_scale c [- r; 1]).
      assert (HlV : length V = S (S (S m)))
        by (unfold V; rewrite length_app, repeat_length, length_zpoly_scale; simpl; lia).
      assert (HlastV : last V 0 = c)
        by (unfold V; rewrite last_app by discriminate; cbn [zpoly_scale map last]; ring).
      assert (HevV : zpoly_eval V r = 0).
      { unfold V; clear -r c; induction (S m) as [| k IHk]; cbn [repeat app zpoly_eval];
          [cbn [zpoly_scale map zpoly_eval]; ring | rewrite IHk; ring]. }
      set (diff := zpoly_sub f V).
      assert (Hldiff : length diff = S (S (S m)))
        by (unfold diff; rewrite length_zpoly_sub; lia).
      assert (Hlast_diff : last diff 0 = 0)
        by (unfold diff; rewrite last_zpoly_sub_eq_len by (lia || exact Hf_ne);
            rewrite HlastV; unfold c; ring).
      assert (Hdiff_ne : diff <> []) by (intro E; rewrite E in Hldiff; discriminate).
      destruct (list_snoc_decomp Z diff 0 Hdiff_ne) as [Ediff Eldiff].
      rewrite Hlast_diff in Ediff.
      set (f1 := removelast diff) in *.
      assert (Hlf1 : length f1 = S (S m)) by lia.
      assert (Hevf1 : zpoly_eval f1 r = 0).
      { assert (Hev_app0 : forall u x, zpoly_eval (u ++ [0]) x = zpoly_eval u x)
          by (clear; induction u as [| a u IHu]; intro x; simpl; [ring | rewrite IHu; ring]).
        rewrite <- (Hev_app0 f1 r), <- Ediff; unfold diff.
        rewrite zpoly_eval_sub, Hev, HevV; ring. }
      destruct (IH f1 r Hlf1 Hevf1) as [q' [Hlq' [Hmq' Ef1]]].
      assert (Hq'_ne : q' <> []) by (intro E; rewrite E in Hlq'; discriminate).
      exists (q' ++ [c]).
      split; [rewrite length_app, Hlq'; simpl; lia |].
      split; [rewrite last_app by discriminate; reflexivity |].
      rewrite zpoly_mul_snoc by (exact Hq'_ne || discriminate).
      rewrite Hlq'; fold V; rewrite <- Ef1.
      apply zpoly_sub_removelast_reconstruct; [lia | lia | exact Ediff]. }
  intros f n r [Hlf Hmf] Hn1 Hev.
  replace (S n) with (S (S (n - 1))) in Hlf by lia.
  destruct (Hgen (n - 1)%nat f r Hlf Hev) as [q [Hlq [Hmq Ef]]].
  exists q; split; [split; [exact Hlq | rewrite Hmq; exact Hmf] | exact Ef].
Qed.

(** 3B. Nonzero integer divisors and Cartesian divisor tuples: *)
Definition z_divisors (d : Z) : list Z :=
  filter (fun x => negb (x =? 0) && (Z.rem d x =? 0)) (span d).

Lemma in_z_divisors : forall d x,
  d <> 0 -> (x | d) -> In x (z_divisors d).
Proof.
  intros d x Hd Hdiv.
  assert (Hx0 : x <> 0) by ( intros ->; destruct Hdiv as [k Hk]; lia ).
  unfold z_divisors; apply filter_In; split.
  - apply in_span, Z.divide_pos_le; [lia | apply Z.divide_abs_l, Z.divide_abs_r; exact Hdiv].
  - apply andb_true_intro; split.
    + apply negb_true_iff, Z.eqb_neq; exact Hx0.
    + apply Z.eqb_eq, Z.rem_divide; [exact Hx0 | exact Hdiv].
Qed.

Fixpoint list_tuple_prod {A : Type} (ls : list (list A)) : list (list A) :=
  match ls with
  | [] => [[]]
  | l :: rest =>
      let tails := list_tuple_prod rest in
      flat_map (fun x => map (cons x) tails) l
  end.

Lemma in_list_tuple_prod : forall (A : Type) (ls : list (list A)) (xs : list A),
  Forall2 (@In A) xs ls -> In xs (list_tuple_prod ls).
Proof.
  intros A ls xs Hfa; induction Hfa as [| x l xs rest Hx Hrest IH]; simpl; [left; reflexivity |].
  apply in_flat_map; exists x; split; [exact Hx | apply in_map; exact IH].
Qed.

(** 3C. Newton falling-factorial basis and exact Z[x] reconstruction: *)
Fixpoint falling_zpoly (j : nat) : list Z :=
  match j with
  | O => [1]
  | S j' => zpoly_mul (falling_zpoly j') [- Z.of_nat j'; 1]
  end.

Lemma falling_zpoly_monic : forall j,
  zpoly_monic_deg (falling_zpoly j) j.
Proof.
  induction j as [| j IH]; simpl.
  - split; reflexivity.
  - replace (S j) with (j + 1)%nat by lia.
    apply zpoly_mul_monic; [exact IH | split; reflexivity].
Qed.

Lemma falling_zpoly_eval_lt : forall j m,
  (m < j)%nat -> zpoly_eval (falling_zpoly j) (Z.of_nat m) = 0.
Proof.
  induction j as [| j IH]; intros m Hlt; [lia |].
  cbn [falling_zpoly]; rewrite zpoly_eval_mul.
  destruct (Nat.eq_dec m j) as [-> | Hne].
  - cbn [zpoly_eval]; ring.
  - rewrite IH by lia; ring.
Qed.

Lemma falling_zpoly_eval_ge_pos : forall j m,
  (j <= m)%nat -> 0 < zpoly_eval (falling_zpoly j) (Z.of_nat m).
Proof.
  induction j as [| j IH]; intros m Hle; [cbn [falling_zpoly zpoly_eval]; lia |].
  cbn [falling_zpoly]; rewrite zpoly_eval_mul; cbn [zpoly_eval].
  assert (H1 : 0 < zpoly_eval (falling_zpoly j) (Z.of_nat m)) by (apply IH; lia).
  assert (H2 : 0 < - Z.of_nat j + Z.of_nat m * (1 + Z.of_nat m * 0)) by lia.
  nia.
Qed.

Definition falling_diag (j : nat) : Z :=
  zpoly_eval (falling_zpoly j) (Z.of_nat j).

Lemma falling_diag_pos : forall j, 0 < falling_diag j.
Proof. intro j; unfold falling_diag; apply falling_zpoly_eval_ge_pos; lia. Qed.

Fixpoint newton_lincomb (j : nat) (cs : list Z) : list Z :=
  match cs with
  | [] => []
  | c :: cs' => zpoly_add (zpoly_scale c (falling_zpoly j)) (newton_lincomb (S j) cs')
  end.

Definition newton_monic (k : nat) (cs : list Z) : list Z :=
  zpoly_add (newton_lincomb 0 cs) (falling_zpoly k).

Lemma length_newton_lincomb : forall cs j,
  (length (newton_lincomb j cs) <= j + length cs)%nat.
Proof.
  induction cs as [| c cs IH]; intro j; simpl; [lia |].
  rewrite length_zpoly_add, length_zpoly_scale.
  destruct (falling_zpoly_monic j) as [Hlf _]; rewrite Hlf.
  pose proof (IH (S j)); lia.
Qed.

Lemma newton_monic_is_monic : forall k cs,
  length cs = k -> zpoly_monic_deg (newton_monic k cs) k.
Proof.
  intros k cs Hlen; unfold newton_monic.
  destruct (falling_zpoly_monic k) as [Hlf Hmf].
  pose proof (length_newton_lincomb cs 0) as Hll; simpl in Hll.
  split.
  - rewrite length_zpoly_add, Hlf; lia.
  - rewrite last_zpoly_add_lt_r by lia; exact Hmf.
Qed.

(** Every ZPoly of length k decomposes exactly as newton_lincomb 0 cs with length cs = k: *)
Lemma newton_lincomb_snoc : forall cs j c,
  newton_lincomb j (cs ++ [c]) =
  zpoly_add (newton_lincomb j cs) (zpoly_scale c (falling_zpoly (j + length cs))).
Proof.
  induction cs as [| a cs IH]; intros j c; simpl.
  - rewrite Nat.add_0_r, zpoly_add_nil_r; reflexivity.
  - rewrite IH, zpoly_add_assoc; replace (S j + length cs)%nat with (j + S (length cs))%nat by lia; reflexivity.
Qed.

Lemma zpoly_decompose_falling : forall k P,
  length P = k ->
  exists cs, length cs = k /\ P = newton_lincomb 0 cs.
Proof.
  induction k as [| k IH]; intros P Hlen.
  - destruct P; [exists []; split; reflexivity | discriminate].
  - assert (HP_ne : P <> []) by (intro E; subst P; discriminate).
    set (c := last P 0).
    destruct (falling_zpoly_monic k) as [Hlf Hmf].
    set (V := zpoly_scale c (falling_zpoly k)).
    assert (HlV : length V = S k) by (unfold V; rewrite length_zpoly_scale; exact Hlf).
    assert (HlastV : last V 0 = c)
      by (unfold V; rewrite last_zpoly_scale by (intro E; rewrite E in Hlf; discriminate);
          rewrite Hmf; ring).
    set (diff := zpoly_sub P V).
    assert (Hldiff : length diff = S k) by (unfold diff; rewrite length_zpoly_sub; lia).
    assert (Hdiff_ne : diff <> []) by (intro E; rewrite E in Hldiff; discriminate).
    assert (Hlast_diff : last diff 0 = 0)
      by (unfold diff; rewrite last_zpoly_sub_eq_len by (lia || exact HP_ne); rewrite HlastV; unfold c; ring).
    destruct (list_snoc_decomp Z diff 0 Hdiff_ne) as [Ediff Eldiff].
    rewrite Hlast_diff in Ediff.
    set (P1 := removelast diff) in *.
    assert (HlP1 : length P1 = k) by lia.
    destruct (IH P1 HlP1) as [cs' [Hlcs' EP1]].
    exists (cs' ++ [c]).
    split; [rewrite length_app, Hlcs'; simpl; lia |].
    rewrite newton_lincomb_snoc; simpl; rewrite Hlcs'; fold V; rewrite <- EP1.
    apply zpoly_sub_removelast_reconstruct; [lia | lia | exact Ediff].
Qed.

Lemma monic_decompose_newton : forall k g,
  zpoly_monic_deg g k ->
  exists cs, length cs = k /\ g = newton_monic k cs.
Proof.
  intros k g [Hlg Hmg].
  destruct (falling_zpoly_monic k) as [Hlf Hmf].
  assert (Hg_ne : g <> []) by (intro E; subst g; discriminate).
  set (diff := zpoly_sub g (falling_zpoly k)).
  assert (Hldiff : length diff = S k) by (unfold diff; rewrite length_zpoly_sub; lia).
  assert (Hdiff_ne : diff <> []) by (intro E; rewrite E in Hldiff; discriminate).
  assert (Hlast_diff : last diff 0 = 0)
    by (unfold diff; rewrite last_zpoly_sub_eq_len by (lia || exact Hg_ne); rewrite Hmg, Hmf; ring).
  destruct (list_snoc_decomp Z diff 0 Hdiff_ne) as [Ediff Eldiff].
  rewrite Hlast_diff in Ediff.
  set (rem := removelast diff) in *.
  assert (Hlrem : length rem = k) by lia.
  destruct (zpoly_decompose_falling k rem Hlrem) as [cs [Hlcs Erem]].
  exists cs; split; [exact Hlcs |].
  unfold newton_monic; rewrite <- Erem.
  apply zpoly_sub_removelast_reconstruct; [lia | lia | exact Ediff].
Qed.

(** Sequential Newton coefficient recovery from values at 0..k-1: *)
Fixpoint newton_coeffs_step (rem : nat) (vals acc : list Z) : list Z :=
  match rem with
  | O => acc
  | S rem' =>
      let m := length acc in
      let v_m := nth m vals 0 in
      let p_m := zpoly_eval (newton_lincomb 0 acc) (Z.of_nat m) in
      let c_m := Z.quot (v_m - p_m) (falling_diag m) in
      newton_coeffs_step rem' vals (acc ++ [c_m])
  end.

Definition newton_interp_monic (k : nat) (vals : list Z) : list Z :=
  newton_monic k (newton_coeffs_step k vals []).

Lemma length_newton_coeffs_step : forall rem vals acc,
  length (newton_coeffs_step rem vals acc) = (length acc + rem)%nat.
Proof.
  induction rem as [| rem IH]; intros vals acc; simpl; [lia |].
  rewrite IH, length_app; simpl; lia.
Qed.

Lemma newton_interp_monic_deg : forall k vals,
  zpoly_monic_deg (newton_interp_monic k vals) k.
Proof.
  intros k vals; unfold newton_interp_monic; apply newton_monic_is_monic.
  rewrite length_newton_coeffs_step; simpl; reflexivity.
Qed.

Lemma newton_lincomb_eval_zero_above : forall cs j m,
  (m < j)%nat -> zpoly_eval (newton_lincomb j cs) (Z.of_nat m) = 0.
Proof.
  induction cs as [| c cs IH]; intros j m Hlt; simpl; [reflexivity |].
  rewrite zpoly_eval_add, zpoly_eval_scale, falling_zpoly_eval_lt by exact Hlt.
  rewrite IH by lia; ring.
Qed.

Lemma newton_lincomb_split_eval : forall pre c suf m,
  length pre = m ->
  zpoly_eval (newton_lincomb 0 (pre ++ c :: suf)) (Z.of_nat m) =
  zpoly_eval (newton_lincomb 0 pre) (Z.of_nat m) + c * falling_diag m.
Proof.
  intros pre c suf m <-.
  assert (Hsplit : forall u j v,
            newton_lincomb j (u ++ v) = zpoly_add (newton_lincomb j u) (newton_lincomb (j + length u) v)).
  { clear; induction u as [| a u IHu]; intros j v; simpl; [rewrite Nat.add_0_r; reflexivity |].
    rewrite IHu, zpoly_add_assoc; replace (S j + length u)%nat with (j + S (length u))%nat by lia; reflexivity. }
  rewrite Hsplit; cbn [Nat.add newton_lincomb]; rewrite zpoly_eval_add.
  rewrite zpoly_eval_add, zpoly_eval_scale,
          (newton_lincomb_eval_zero_above suf (S (length pre)) (length pre)) by lia.
  unfold falling_diag; ring.
Qed.

Theorem newton_interp_monic_complete : forall k g,
  zpoly_monic_deg g k ->
  newton_interp_monic k (map (fun m => zpoly_eval g (Z.of_nat m)) (seq 0 k)) = g.
Proof.
  intros k g Hmg.
  destruct (monic_decompose_newton k g Hmg) as [cs [Hlcs Eg]].
  unfold newton_interp_monic.
  set (vals := map (fun m => zpoly_eval g (Z.of_nat m)) (seq 0 k)).
  assert (Hstep : forall rem pre suf,
            cs = pre ++ suf ->
            length suf = rem ->
            newton_coeffs_step rem vals pre = cs).
  { induction rem as [| rem IH]; intros pre [| c suf] Ecs Hls; simpl in Hls; try discriminate.
    - rewrite app_nil_r in Ecs; symmetry; exact Ecs.
    - cbn [newton_coeffs_step]; cbv zeta.
      set (m := length pre).
      assert (Hm_lt : (m < k)%nat)
        by (rewrite <- Hlcs, Ecs, length_app; simpl; unfold m; lia).
      assert (Ev_m : nth m vals 0 = zpoly_eval g (Z.of_nat m)).
      { unfold vals.
        rewrite (nth_indep _ 0 (zpoly_eval g (Z.of_nat 0%nat)))
          by (rewrite length_map, length_seq; exact Hm_lt).
        rewrite (map_nth (fun n => zpoly_eval g (Z.of_nat n)) (seq 0 k) 0%nat m), seq_nth by exact Hm_lt.
        simpl; reflexivity. }
      rewrite Ev_m, Eg; unfold newton_monic.
      rewrite zpoly_eval_add, falling_zpoly_eval_lt by exact Hm_lt.
      rewrite Z.add_0_r, Ecs, (newton_lincomb_split_eval pre c suf m eq_refl).
      replace (zpoly_eval (newton_lincomb 0 pre) (Z.of_nat m) + c * falling_diag m -
               zpoly_eval (newton_lincomb 0 pre) (Z.of_nat m))
        with (c * falling_diag m) by ring.
      pose proof (falling_diag_pos m) as Hfd.
      rewrite Z.quot_mul by lia.
      rewrite <- Ecs; apply (IH (pre ++ [c]) suf).
      + rewrite <- app_assoc; simpl; exact Ecs.
      + lia. }
  rewrite (Hstep k [] cs eq_refl Hlcs); symmetry; exact Eg.
Qed.

(** 3D. Kronecker factor finder, Boolean reducibility / irreducibility, and full factorization: *)
Fixpoint find_map {A B : Type} (f : A -> option B) (l : list A) : option B :=
  match l with
  | [] => None
  | x :: xs =>
      match f x with
      | Some y => Some y
      | None => find_map f xs
      end
  end.

Lemma find_map_some : forall (A B : Type) (f : A -> option B) (l : list A) (y : B),
  find_map f l = Some y -> exists x, In x l /\ f x = Some y.
Proof.
  intros A B f; induction l as [| x xs IH]; intros y H; simpl in H; [discriminate |].
  destruct (f x) as [y0 |] eqn:Efx.
  - injection H as <-; exists x; split; [left; reflexivity | exact Efx].
  - destruct (IH y H) as [x' [Hx' Efx']]; exists x'; split; [right; exact Hx' | exact Efx'].
Qed.

Lemma find_map_complete : forall (A B : Type) (f : A -> option B) (l : list A) (x : A) (y : B),
  In x l -> f x = Some y -> exists y', find_map f l = Some y'.
Proof.
  intros A B f; induction l as [| a xs IH]; intros x y Hin Efx; [inversion Hin |].
  simpl; destruct (f a) as [y0 |] eqn:Efa.
  - exists y0; reflexivity.
  - destruct Hin as [-> | Hin]; [congruence | exact (IH x y Hin Efx)].
Qed.

Definition kronecker_try_deg (f : list Z) (k : nat) : option (list Z * list Z) :=
  let div_lists := map (fun m => z_divisors (zpoly_eval f (Z.of_nat m))) (seq 0 k) in
  find_map (fun vals =>
              let g := newton_interp_monic k vals in
              match zpoly_div_monic f g with
              | Some q => Some (g, q)
              | None => None
              end)
           (list_tuple_prod div_lists).

Definition kronecker_find_factor (f : list Z) : option (list Z * list Z) :=
  let n := (length f - 1)%nat in
  if (2 <=? n)%nat then
    match zpoly_find_int_root f with
    | Some r =>
        match zpoly_div_monic f [- r; 1] with
        | Some q => Some ([- r; 1], q)
        | None => None
        end
    | None =>
        find_map (kronecker_try_deg f) (seq 2 (Nat.div2 n - 1))
    end
  else None.

Definition kronecker_reducible_b (f : list Z) : bool :=
  match kronecker_find_factor f with
  | Some _ => true
  | None => false
  end.

Definition kronecker_irreducible_b (f : list Z) : bool :=
  (2 <=? length f)%nat && (last f 0 =? 1) && negb (kronecker_reducible_b f).

Lemma kronecker_find_factor_sound : forall f n g q,
  zpoly_monic_deg f n ->
  kronecker_find_factor f = Some (g, q) ->
  exists d1 d2,
    (1 <= d1)%nat /\ (1 <= d2)%nat /\ (d1 + d2 = n)%nat /\
    zpoly_monic_deg g d1 /\ zpoly_monic_deg q d2 /\
    f = zpoly_mul g q.
Proof.
  intros f n g q Hmf Hfind.
  destruct Hmf as [Hlf Hlastf].
  unfold kronecker_find_factor in Hfind.
  replace (length f - 1)%nat with n in Hfind by lia.
  destruct (2 <=? n)%nat eqn:En2; [| discriminate].
  apply Nat.leb_le in En2.
  destruct (zpoly_find_int_root f) as [r |] eqn:Eroot.
  - destruct (zpoly_div_monic f [- r; 1]) as [q0 |] eqn:Ediv; [| discriminate].
    injection Hfind as <- <-.
    assert (Hm1 : zpoly_monic_deg [- r; 1] 1) by (split; reflexivity).
    apply (proj1 (zpoly_div_monic_exact_iff f [- r; 1] q0 n 1 (conj Hlf Hlastf) Hm1 ltac:(lia))) in Ediv
      as [Hmq0 Ef].
    exists 1%nat, (n - 1)%nat.
    split; [lia | split; [lia | split; [lia | split; [exact Hm1 | split; [exact Hmq0 |]]]]].
    rewrite zpoly_mul_comm in Ef
      by (discriminate || exact (zpoly_monic_nonempty _ _ Hmq0)); exact Ef.
  - apply find_map_some in Hfind as [k [Hk_in Htry]].
    apply in_seq in Hk_in.
    assert (H2d : forall m, (2 * Nat.div2 m <= m /\ 2 * Nat.div2 (S m) <= S m)%nat).
    { clear; induction m as [| m [IH0 IH1]]; [simpl; lia | split; [exact IH1 | simpl; lia]]. }
    pose proof (proj1 (H2d n)) as Hdn.
    assert (Hkn : (2 <= k /\ k < n)%nat) by (set (d := Nat.div2 n) in *; lia).
    unfold kronecker_try_deg in Htry.
    apply find_map_some in Htry as [vals [_ Hdiv]].
    destruct (zpoly_div_monic f (newton_interp_monic k vals)) as [q0 |] eqn:Ediv; [| discriminate].
    injection Hdiv as <- <-.
    pose proof (newton_interp_monic_deg k vals) as Hmg.
    apply (proj1 (zpoly_div_monic_exact_iff f (newton_interp_monic k vals) q0 n k
                    (conj Hlf Hlastf) Hmg ltac:(lia))) in Ediv as [Hmq0 Ef].
    exists k, (n - k)%nat.
    split; [lia | split; [lia | split; [lia | split; [exact Hmg | split; [exact Hmq0 |]]]]].
    rewrite zpoly_mul_comm in Ef
      by (exact (zpoly_monic_nonempty _ _ Hmg) || exact (zpoly_monic_nonempty _ _ Hmq0)); exact Ef.
Qed.

Lemma kronecker_find_factor_complete : forall f n g h d1 d2,
  zpoly_monic_deg f n ->
  (1 <= d1)%nat -> (1 <= d2)%nat -> (d1 + d2 = n)%nat ->
  zpoly_monic_deg g d1 -> zpoly_monic_deg h d2 ->
  f = zpoly_mul g h ->
  exists g' q', kronecker_find_factor f = Some (g', q').
Proof.
  intros f n g h d1 d2 Hmf Hd1 Hd2 Hsum Hmg Hmh Ef.
  assert (Hn2 : (2 <= n)%nat) by lia.
  destruct Hmf as [Hlf Hlastf].
  assert (Hf_ne : f <> []) by exact (zpoly_monic_nonempty f n (conj Hlf Hlastf)).
  unfold kronecker_find_factor.
  replace (length f - 1)%nat with n by lia.
  replace (2 <=? n)%nat with true by (symmetry; apply Nat.leb_le; exact Hn2).
  destruct (zpoly_find_int_root f) as [r |] eqn:Eroot.
  - assert (Hr0 : zpoly_eval f r = 0)
      by (apply find_some in Eroot as [_ Hr]; apply Z.eqb_eq in Hr; exact Hr).
    destruct (zpoly_root_factor f n r (conj Hlf Hlastf) ltac:(lia) Hr0) as [q [Hmq Efq]].
    assert (Hm1 : zpoly_monic_deg [- r; 1] 1) by (split; reflexivity).
    pose proof (proj2 (zpoly_div_monic_exact_iff f [- r; 1] q n 1 (conj Hlf Hlastf) Hm1 ltac:(lia))
                      (conj Hmq Efq)) as Ediv.
    rewrite Ediv; exists [- r; 1], q; reflexivity.
  - (* No integer root: zpoly_eval f x <> 0 for ALL x : Z! *)
    assert (Hnoroot : forall x : Z, zpoly_eval f x <> 0).
    { intros x Hx.
      pose proof (proj2 (zpoly_find_int_root_iff f Hf_ne) (ex_intro _ x Hx)) as [o [Eo [r0 Er0]]].
      rewrite Eroot, Er0 in Eo; discriminate. }
    (* Pick the factor of smaller degree k <= n / 2: *)
    assert (Hsmall : exists gs qs k,
              (1 <= k)%nat /\ (2 * k <= n)%nat /\
              zpoly_monic_deg gs k /\ zpoly_monic_deg qs (n - k) /\
              f = zpoly_mul qs gs).
    { destruct (Nat.leb d1 d2) eqn:E12.
      - apply Nat.leb_le in E12.
        exists g, h, d1; split; [lia | split; [lia | split; [exact Hmg | split]]].
        + replace (n - d1)%nat with d2 by lia; exact Hmh.
        + rewrite zpoly_mul_comm in Ef
            by (exact (zpoly_monic_nonempty _ _ Hmg) || exact (zpoly_monic_nonempty _ _ Hmh)); exact Ef.
      - apply Nat.leb_gt in E12.
        exists h, g, d2; split; [lia | split; [lia | split; [exact Hmh | split]]].
        + replace (n - d2)%nat with d1 by lia; exact Hmg.
        + exact Ef. }
    destruct Hsmall as [gs [qs [k [Hk1 [H2k [Hmgs [Hmqs Ef_qs]]]]]]].
    (* k cannot be 1 because a monic degree-1 factor [c0; 1] gives root -c0! *)
    assert (Hk2 : (2 <= k)%nat).
    { destruct (Nat.eq_dec k 1) as [Ek1 |]; [exfalso | lia].
      subst k; destruct Hmgs as [Hlgs Hmgs_l].
      destruct gs as [| c0 [| c1 [| ? ?]]]; simpl in Hlgs, Hmgs_l; try lia; subst c1.
      apply (Hnoroot (- c0)).
      rewrite Ef_qs, zpoly_eval_mul; cbn [zpoly_eval]; ring. }
    assert (Hk_div2 : (k <= Nat.div2 n)%nat).
    { assert (H2d : forall m, (m <= 2 * Nat.div2 m + 1 /\ S m <= 2 * Nat.div2 (S m) + 1)%nat).
      { clear; induction m as [| m [IH0 IH1]]; [simpl; lia | split; [exact IH1 | simpl; lia]]. }
      pose proof (proj1 (H2d n)); set (d := Nat.div2 n) in *; lia. }
    assert (Hk_in : In k (seq 2 (Nat.div2 n - 1)))
      by (apply in_seq; set (d := Nat.div2 n) in *; lia).
    set (vals := map (fun m => zpoly_eval gs (Z.of_nat m)) (seq 0 k)).
    assert (Hvals_in : In vals (list_tuple_prod (map (fun m => z_divisors (zpoly_eval f (Z.of_nat m))) (seq 0 k)))).
    { apply in_list_tuple_prod; unfold vals.
      clear -Ef_qs Hnoroot; induction (seq 0 k) as [| m ms IH]; simpl; [constructor |].
      constructor; [| exact IH].
      apply in_z_divisors; [apply Hnoroot |].
      exists (zpoly_eval qs (Z.of_nat m)); rewrite Ef_qs, zpoly_eval_mul; ring. }
    assert (Einterp : newton_interp_monic k vals = gs)
      by (unfold vals; exact (newton_interp_monic_complete k gs Hmgs)).
    assert (Ediv : zpoly_div_monic f gs = Some qs)
      by (apply (proj2 (zpoly_div_monic_exact_iff f gs qs n k (conj Hlf Hlastf) Hmgs ltac:(lia)));
           exact (conj Hmqs Ef_qs)).
    assert (Htry_some : exists p_kq, kronecker_try_deg f k = Some p_kq).
    { unfold kronecker_try_deg.
      eapply find_map_complete; [exact Hvals_in |].
      cbv zeta; rewrite Einterp, Ediv; reflexivity. }
    destruct Htry_some as [[g' q'] Htry].
    destruct (find_map_complete _ _ (kronecker_try_deg f) (seq 2 (Nat.div2 n - 1)) k (g', q') Hk_in Htry)
      as [[g'' q''] Hfm].
    exists g'', q''; exact Hfm.
Qed.

Theorem kronecker_reducible_b_iff : forall f n,
  zpoly_monic_deg f n ->
  (2 <= n)%nat ->
  (kronecker_reducible_b f = true <-> reducible_Q (zpoly_to_qpoly f)).
Proof.
  intros f n Hmf Hn2.
  rewrite (monic_reducible_Q_iff_Z f n Hmf Hn2).
  unfold kronecker_reducible_b; split.
  - intro H; destruct (kronecker_find_factor f) as [[g q] |] eqn:Ef; [| discriminate].
    exists g, q; exact (kronecker_find_factor_sound f n g q Hmf Ef).
  - intros [g [h [d1 [d2 [Hd1 [Hd2 [Hsum [Hmg [Hmh Ef]]]]]]]]].
    destruct (kronecker_find_factor_complete f n g h d1 d2 Hmf Hd1 Hd2 Hsum Hmg Hmh Ef)
      as [g' [q' ->]]; reflexivity.
Qed.

Theorem kronecker_irreducible_b_iff : forall f n,
  zpoly_monic_deg f n ->
  (1 <= n)%nat ->
  (kronecker_irreducible_b f = true <-> irreducible_Q (zpoly_to_qpoly f)).
Proof.
  intros f n Hmf Hn1.
  destruct (zpoly_monic_lead_nz f n Hmf) as [Hlnz Hdeg].
  destruct Hmf as [Hlf Hlast].
  unfold kronecker_irreducible_b, irreducible_Q.
  replace (2 <=? length f)%nat with true by (symmetry; apply Nat.leb_le; lia).
  replace (last f 0 =? 1) with true by (symmetry; apply Z.eqb_eq; exact Hlast).
  cbn [andb].
  destruct (Nat.eq_dec n 1) as [-> | Hn_ne1].
  - assert (Hkf : kronecker_reducible_b f = false)
      by (unfold kronecker_reducible_b, kronecker_find_factor; rewrite Hlf; simpl; reflexivity).
    rewrite Hkf; simpl; split; [| reflexivity].
    intros _; repeat split; [exact Hlnz | lia |].
    intros [gQ [hQ [_ [_ [Hdg [Hdh HF]]]]]].
    destruct (factor_degrees (zpoly_to_qpoly f) gQ hQ Hdg Hdh HF) as [Hsum _]; lia.
  - rewrite negb_true_iff, <- not_true_iff_false.
    rewrite (kronecker_reducible_b_iff f n (conj Hlf Hlast) ltac:(lia)).
    split; [intro Hnr; repeat split; [exact Hlnz | lia | exact Hnr] | intros [_ [_ Hnr]]; exact Hnr].
Qed.

(** ElementDrawn packaging for monic integer polynomials of degree >= 1: *)
Record MonicZPoly := mkMonicZPoly {
  mzp_coeffs : list Z;
  mzp_deg : nat;
  mzp_deg_pos : (1 <= mzp_deg)%nat;
  mzp_monic : zpoly_monic_deg mzp_coeffs mzp_deg
}.

Theorem monic_irreducibility_Q_element_drawn :
  ElementDrawn (fun p : MonicZPoly => irreducible_Q (zpoly_to_qpoly (mzp_coeffs p))).
Proof.
  exists (fun p => kronecker_irreducible_b (mzp_coeffs p)).
  intro p; apply (kronecker_irreducible_b_iff (mzp_coeffs p) (mzp_deg p) (mzp_monic p) (mzp_deg_pos p)).
Qed.

(** Full recursive factorization into monic Q-irreducible factors: *)
Fixpoint zpoly_mul_list (fs : list (list Z)) : list Z :=
  match fs with
  | [] => [1]
  | [p] => p
  | p :: rest => zpoly_mul p (zpoly_mul_list rest)
  end.

Fixpoint kronecker_factorize_fuel (fuel : nat) (f : list Z) : list (list Z) :=
  match fuel with
  | O => [f]
  | S fuel' =>
      match kronecker_find_factor f with
      | None => [f]
      | Some (g, q) => kronecker_factorize_fuel fuel' g ++ kronecker_factorize_fuel fuel' q
      end
  end.

Definition kronecker_factorize (f : list Z) : list (list Z) :=
  kronecker_factorize_fuel (length f) f.

Lemma zpoly_mul_assoc : forall p q r,
  p <> [] -> q <> [] -> r <> [] ->
  zpoly_mul (zpoly_mul p q) r = zpoly_mul p (zpoly_mul q r).
Proof.
  assert (Hsc_plus : forall c1 c2 w,
            zpoly_scale (c1 + c2) w = zpoly_add (zpoly_scale c1 w) (zpoly_scale c2 w)).
  { clear; intros c1 c2; induction w as [| x w IHw]; cbn [zpoly_scale map zpoly_add];
      [reflexivity | f_equal; [ring | exact IHw]]. }
  assert (Hadd_mul_l : forall u v w,
            u <> [] -> v <> [] -> w <> [] ->
            zpoly_mul (zpoly_add u v) w = zpoly_add (zpoly_mul u w) (zpoly_mul v w)).
  { clear -Hsc_plus; induction u as [| a [| a' u'] IHu]; intros [| b [| b' v']] w Hu Hv Hw;
      try congruence.
    - cbn [zpoly_add]; rewrite !zpoly_mul_singleton_l by exact Hw; apply Hsc_plus.
    - remember (b' :: v') as v1 eqn:Ev1.
      change (zpoly_add [a] (b :: v1)) with ((a + b) :: v1).
      change (zpoly_mul ((a + b) :: v1) w) with (zpoly_add (zpoly_scale (a + b) w) (0 :: zpoly_mul v1 w)).
      change (zpoly_mul (b :: v1) w) with (zpoly_add (zpoly_scale b w) (0 :: zpoly_mul v1 w)).
      rewrite zpoly_mul_singleton_l by exact Hw.
      rewrite Hsc_plus, zpoly_add_assoc; reflexivity.
    - remember (a' :: u') as u1 eqn:Eu1.
      change (zpoly_add (a :: u1) [b]) with ((a + b) :: zpoly_add u1 []).
      rewrite zpoly_add_nil_r.
      change (zpoly_mul ((a + b) :: u1) w) with (zpoly_add (zpoly_scale (a + b) w) (0 :: zpoly_mul u1 w)).
      change (zpoly_mul (a :: u1) w) with (zpoly_add (zpoly_scale a w) (0 :: zpoly_mul u1 w)).
      rewrite zpoly_mul_singleton_l by exact Hw.
      rewrite Hsc_plus, !zpoly_add_assoc; f_equal; apply zpoly_add_comm.
    - remember (a' :: u') as u1 eqn:Eu1; remember (b' :: v') as v1 eqn:Ev1.
      assert (Hu1 : u1 <> []) by (subst u1; discriminate).
      assert (Hv1 : v1 <> []) by (subst v1; discriminate).
      clear a' u' b' v' Eu1 Ev1.
      change (zpoly_add (a :: u1) (b :: v1)) with ((a + b) :: zpoly_add u1 v1).
      change (zpoly_mul ((a + b) :: zpoly_add u1 v1) w)
        with (zpoly_add (zpoly_scale (a + b) w) (0 :: zpoly_mul (zpoly_add u1 v1) w)).
      change (zpoly_mul (a :: u1) w) with (zpoly_add (zpoly_scale a w) (0 :: zpoly_mul u1 w)).
      change (zpoly_mul (b :: v1) w) with (zpoly_add (zpoly_scale b w) (0 :: zpoly_mul v1 w)).
      rewrite (IHu v1 w Hu1 Hv1 Hw), Hsc_plus.
      assert (E0 : forall x y, 0 :: zpoly_add x y = zpoly_add (0 :: x) (0 :: y)) by reflexivity.
      rewrite E0, !zpoly_add_assoc; f_equal.
      rewrite <- !zpoly_add_assoc, (zpoly_add_comm (zpoly_scale b w) (0 :: zpoly_mul u1 w)); reflexivity. }
  induction p as [| a [| a' p'] IH]; intros q r Hp Hq Hr; [congruence | |].
  - assert (Hqr_ne : zpoly_mul q r <> [])
      by (intro E; pose proof (length_zpoly_mul q r Hq Hr) as Hl; rewrite E in Hl; destruct q, r; simpl in *; congruence || lia).
    rewrite !zpoly_mul_singleton_l by assumption; apply zpoly_mul_scale_l.
  - remember (a' :: p') as p1 eqn:Ep1.
    assert (Hp1 : p1 <> []) by (subst p1; discriminate).
    clear a' p' Ep1.
    assert (Hqr_ne : zpoly_mul q r <> [])
      by (intro E; pose proof (length_zpoly_mul q r Hq Hr) as Hl; rewrite E in Hl; destruct q, r; simpl in *; congruence || lia).
    assert (Hp1q_ne : zpoly_mul p1 q <> [])
      by (intro E; pose proof (length_zpoly_mul p1 q Hp1 Hq) as Hl; rewrite E in Hl; destruct p1, q; simpl in *; congruence || lia).
    assert (Hsc_ne : zpoly_scale a q <> [])
      by (destruct q; [congruence | discriminate]).
    cbn [zpoly_mul].
    rewrite Hadd_mul_l by (exact Hsc_ne || discriminate || exact Hr).
    rewrite zpoly_mul_scale_l; cbn [zpoly_mul].
    assert (Ez0 : forall w, w <> [] -> zpoly_add (zpoly_scale 0 w) (0 :: zpoly_mul (zpoly_mul p1 q) w) = 0 :: zpoly_mul (zpoly_mul p1 q) w).
    { intros w Hw.
      assert (Hlen_le : (length (zpoly_scale 0 w) <= length (0%Z :: zpoly_mul (zpoly_mul p1 q) w))%nat).
      { rewrite length_zpoly_scale; cbn [length].
        rewrite length_zpoly_mul by assumption.
        pose proof (length_zpoly_mul p1 q Hp1 Hq).
        destruct p1, q, w; try congruence; cbn [length] in *; lia. }
      rewrite length_zpoly_scale in Hlen_le.
      clear -Hlen_le; generalize (0%Z :: zpoly_mul (zpoly_mul p1 q) w) Hlen_le; clear Hlen_le.
      induction w as [| x w IHw]; intros [| y ys] Hle; cbn [zpoly_scale map zpoly_add length] in *;
        [reflexivity | reflexivity | lia |].
      f_equal; apply IHw; lia. }
    rewrite Ez0 by exact Hr.
    rewrite (IH q r Hp1 Hq Hr); reflexivity.
Qed.

Lemma zpoly_mul_list_nonempty_item : forall fs,
  fs <> [] -> Forall (fun p => p <> []) fs -> zpoly_mul_list fs <> [].
Proof.
  induction fs as [| p [| p2 rest] IH]; intros Hne Hfa; [congruence | |].
  - inversion Hfa; assumption.
  - inversion Hfa as [| ? ? Hp Hrest]; subst.
    pose proof (IH ltac:(discriminate) Hrest) as Hmr.
    change (zpoly_mul_list (p :: p2 :: rest)) with (zpoly_mul p (zpoly_mul_list (p2 :: rest))).
    intro E.
    pose proof (length_zpoly_mul p (zpoly_mul_list (p2 :: rest)) Hp Hmr) as Hl.
    rewrite E in Hl; destruct p, (zpoly_mul_list (p2 :: rest)); simpl in *; congruence || lia.
Qed.

Lemma zpoly_mul_list_app : forall fs1 fs2,
  fs1 <> [] -> fs2 <> [] ->
  Forall (fun p => p <> []) fs1 ->
  Forall (fun p => p <> []) fs2 ->
  zpoly_mul_list (fs1 ++ fs2) = zpoly_mul (zpoly_mul_list fs1) (zpoly_mul_list fs2).
Proof.
  induction fs1 as [| p [| p2 rest] IH]; intros fs2 Hne1 Hne2 Hfa1 Hfa2; [congruence | |].
  - simpl; destruct fs2; [congruence | reflexivity].
  - inversion Hfa1 as [| ? ? Hp Hrest]; subst.
    change ((p :: p2 :: rest) ++ fs2) with (p :: p2 :: (rest ++ fs2)).
    change (zpoly_mul_list (p :: p2 :: (rest ++ fs2))) with (zpoly_mul p (zpoly_mul_list (p2 :: (rest ++ fs2)))).
    change (zpoly_mul_list (p :: p2 :: rest)) with (zpoly_mul p (zpoly_mul_list (p2 :: rest))).
    change (p2 :: (rest ++ fs2)) with ((p2 :: rest) ++ fs2).
    rewrite (IH fs2 ltac:(discriminate) Hne2 Hrest Hfa2).
    symmetry; apply zpoly_mul_assoc;
      [exact Hp
      | apply zpoly_mul_list_nonempty_item; [discriminate | exact Hrest]
      | apply zpoly_mul_list_nonempty_item; [exact Hne2 | exact Hfa2]].
Qed.

Lemma zpoly_eval_mul_list : forall fs x,
  zpoly_eval (zpoly_mul_list fs) x = fold_right Z.mul 1 (map (fun p => zpoly_eval p x) fs).
Proof.
  induction fs as [| p [| p2 rest] IH]; intro x.
  - cbn [zpoly_mul_list zpoly_eval map fold_right]; ring.
  - cbn [zpoly_mul_list map fold_right]; ring.
  - change (zpoly_mul_list (p :: p2 :: rest)) with (zpoly_mul p (zpoly_mul_list (p2 :: rest))).
    cbn [map fold_right]; rewrite zpoly_eval_mul, IH; reflexivity.
Qed.

Theorem kronecker_factorize_spec : forall f n,
  zpoly_monic_deg f n ->
  (1 <= n)%nat ->
  let fs := kronecker_factorize f in
  fs <> [] /\
  zpoly_mul_list fs = f /\
  Forall (fun p => exists d, (1 <= d)%nat /\ zpoly_monic_deg p d /\ irreducible_Q (zpoly_to_qpoly p)) fs.
Proof.
  assert (Hfuel : forall fuel f n,
            zpoly_monic_deg f n ->
            (1 <= n)%nat ->
            (n <= fuel)%nat ->
            let fs := kronecker_factorize_fuel fuel f in
            fs <> [] /\
            zpoly_mul_list fs = f /\
            Forall (fun p => exists d, (1 <= d)%nat /\ zpoly_monic_deg p d /\ irreducible_Q (zpoly_to_qpoly p)) fs).
  { induction fuel as [| fuel IH]; intros f n Hmf Hn1 Hnf; [lia |].
    cbn [kronecker_factorize_fuel].
    destruct (kronecker_find_factor f) as [[g q] |] eqn:Efind.
    - destruct (kronecker_find_factor_sound f n g q Hmf Efind)
        as [d1 [d2 [Hd1 [Hd2 [Hsum [Hmg [Hmq Ef]]]]]]].
      destruct (IH g d1 Hmg Hd1 ltac:(lia)) as [Hne1 [Emul1 Hfa1]].
      destruct (IH q d2 Hmq Hd2 ltac:(lia)) as [Hne2 [Emul2 Hfa2]].
      assert (Hne_items : forall u,
                Forall (fun p => exists d, (1 <= d)%nat /\ zpoly_monic_deg p d /\ irreducible_Q (zpoly_to_qpoly p)) u ->
                Forall (fun p => p <> []) u).
      { clear; intros u Hfa; induction Hfa; constructor; [| assumption].
        destruct H as [d [_ [Hm _]]]; exact (zpoly_monic_nonempty _ _ Hm). }
      split; [| split].
      + intro E; apply app_eq_nil in E as [E1 _]; congruence.
      + rewrite zpoly_mul_list_app by (assumption || apply Hne_items; assumption).
        rewrite Emul1, Emul2; symmetry; exact Ef.
      + apply Forall_app; split; assumption.
    - split; [discriminate | split; [reflexivity |]].
      constructor; [| constructor].
      exists n; split; [exact Hn1 | split; [exact Hmf |]].
      apply (proj1 (kronecker_irreducible_b_iff f n Hmf Hn1)).
      destruct Hmf as [Hlf Hlast].
      unfold kronecker_irreducible_b, kronecker_reducible_b.
      rewrite Efind.
      replace (2 <=? length f)%nat with true by (symmetry; apply Nat.leb_le; lia).
      replace (last f 0 =? 1) with true by (symmetry; apply Z.eqb_eq; exact Hlast).
      reflexivity. }
  intros f n Hmf Hn1; unfold kronecker_factorize.
  destruct Hmf as [Hlf Hlast].
  apply (Hfuel (length f) f n (conj Hlf Hlast) Hn1); lia.
Qed.

(* ========================================================================= *)
(* 4. Characteristic Polynomial of Arbitrary n x n Integer Matrices          *)
(* ========================================================================= *)

Definition minor_zpoly (M : nat -> nat -> list Z) (j0 : nat) : nat -> nat -> list Z :=
  fun i j => M (S i) (if Nat.ltb j j0 then j else S j).

Definition cof_zpoly (p : list Z) (j : nat) : list Z :=
  if Nat.even j then p else zpoly_opp p.

Fixpoint zpoly_sum_list (ps : list (list Z)) : list Z :=
  match ps with
  | [] => [0]
  | [p] => p
  | p :: rest => zpoly_add p (zpoly_sum_list rest)
  end.

Fixpoint det_zpoly (n : nat) (M : nat -> nat -> list Z) : list Z :=
  match n with
  | O => [1]
  | S k =>
      zpoly_sum_list
        (map (fun j => zpoly_mul (cof_zpoly (M O j) j) (det_zpoly k (minor_zpoly M j)))
             (seq 0 (S k)))
  end.

Definition charmat_zpoly (A : nat -> nat -> Z) (i j : nat) : list Z :=
  if Nat.eqb i j then [- A i j; 1] else [- A i j].

Definition char_zpoly (n : nat) (A : nat -> nat -> Z) : list Z :=
  det_zpoly n (charmat_zpoly A).

Lemma zpoly_eval_sum_list : forall ps x,
  zpoly_eval (zpoly_sum_list ps) x = fold_right Z.add 0 (map (fun p => zpoly_eval p x) ps).
Proof.
  induction ps as [| p [| p2 rest] IH]; intro x.
  - cbn [zpoly_sum_list zpoly_eval map fold_right]; ring.
  - cbn [zpoly_sum_list map fold_right]; ring.
  - change (zpoly_sum_list (p :: p2 :: rest)) with (zpoly_add p (zpoly_sum_list (p2 :: rest))).
    cbn [map fold_right]; rewrite zpoly_eval_add, IH; reflexivity.
Qed.

Lemma det_zpoly_ext : forall n M M',
  (forall i j, (i < n)%nat -> (j < n)%nat -> M i j = M' i j) ->
  det_zpoly n M = det_zpoly n M'.
Proof.
  induction n as [| k IH]; intros M M' Hext; [reflexivity |].
  cbn [det_zpoly]; f_equal; apply map_ext_in; intros j Hj; apply in_seq in Hj.
  rewrite (Hext O j ltac:(lia) ltac:(lia)); f_equal.
  apply IH; intros i jj Hi Hjj; unfold minor_zpoly.
  apply Hext; [lia | destruct (Nat.ltb jj j); lia].
Qed.

Lemma det_zpoly_eval : forall n M x,
  zpoly_eval (det_zpoly n M) x = detf n (fun i j => zpoly_eval (M i j) x).
Proof.
  induction n as [| k IH]; intros M x.
  - cbn [det_zpoly detf zpoly_eval]; ring.
  - cbn [det_zpoly detf].
    rewrite zpoly_eval_sum_list, map_map.
    f_equal; apply map_ext_in; intros j _.
    rewrite zpoly_eval_mul; f_equal.
    + unfold cof_zpoly, cof; destruct (Nat.even j); [reflexivity | apply zpoly_eval_opp].
    + rewrite IH; apply detf_ext; intros i jj _ _; reflexivity.
Qed.

Theorem char_zpoly_eval : forall n A x,
  zpoly_eval (char_zpoly n A) x = detf n (charmat x 1 A).
Proof.
  intros n A x; unfold char_zpoly; rewrite det_zpoly_eval.
  apply detf_ext; intros i j _ _.
  unfold charmat_zpoly, charmat, scalar.
  destruct (Nat.eqb i j); cbn [zpoly_eval]; ring.
Qed.

Lemma length_zpoly_sum_list_bound : forall ps B,
  (1 <= B)%nat ->
  (forall p, In p ps -> (1 <= length p /\ length p <= B)%nat) ->
  (1 <= length (zpoly_sum_list ps) /\ length (zpoly_sum_list ps) <= B)%nat.
Proof.
  induction ps as [| p [| p2 rest] IH]; intros B HB Hps.
  - simpl; lia.
  - exact (Hps p (or_introl eq_refl)).
  - change (zpoly_sum_list (p :: p2 :: rest)) with (zpoly_add p (zpoly_sum_list (p2 :: rest))).
    rewrite length_zpoly_add.
    destruct (Hps p (or_introl eq_refl)) as [Hp1 HpB].
    destruct (IH B HB (fun q Hq => Hps q (or_intror Hq))) as [Hr1 HrB].
    lia.
Qed.

Lemma length_det_zpoly_deg1 : forall n M,
  (forall i j, (i < n)%nat -> (j < n)%nat -> (1 <= length (M i j) /\ length (M i j) <= 2)%nat) ->
  (1 <= length (det_zpoly n M) /\ length (det_zpoly n M) <= S n)%nat.
Proof.
  induction n as [| k IH]; intros M HM; [simpl; lia |].
  cbn [det_zpoly].
  apply length_zpoly_sum_list_bound; [lia |].
  intros p Hp; apply in_map_iff in Hp as [j [<- Hj]]; apply in_seq in Hj.
  assert (Hlen_cof : (1 <= length (cof_zpoly (M O j) j) /\ length (cof_zpoly (M O j) j) <= 2)%nat).
  { unfold cof_zpoly; destruct (Nat.even j); [| rewrite length_zpoly_opp]; apply HM; lia. }
  assert (Hlen_min : (1 <= length (det_zpoly k (minor_zpoly M j)) /\
                      length (det_zpoly k (minor_zpoly M j)) <= S k)%nat).
  { apply IH; intros i jj Hi Hjj; unfold minor_zpoly; apply HM; [lia | destruct (Nat.ltb jj j); lia]. }
  rewrite length_zpoly_mul
    by ((intro E; rewrite E in Hlen_cof; simpl in Hlen_cof; lia) ||
        (intro E; rewrite E in Hlen_min; simpl in Hlen_min; lia)).
  lia.
Qed.

Theorem char_zpoly_monic : forall n A,
  zpoly_monic_deg (char_zpoly n A) n.
Proof.
  induction n as [| k IH]; intro A.
  - split; reflexivity.
  - unfold char_zpoly; cbn [det_zpoly].
    replace (seq 0 (S k)) with (0%nat :: seq 1 k) by reflexivity.
    cbn [map].
    set (t0 := zpoly_mul (cof_zpoly (charmat_zpoly A O O) O)
                         (det_zpoly k (minor_zpoly (charmat_zpoly A) O))).
    assert (Hmin0 : det_zpoly k (minor_zpoly (charmat_zpoly A) O) = char_zpoly k (minor A O)).
    { unfold char_zpoly; apply det_zpoly_ext; intros i j _ _.
      unfold minor_zpoly, minor, charmat_zpoly.
      replace (Nat.ltb j O) with false by (symmetry; apply Nat.ltb_ge; lia).
      reflexivity. }
    assert (Hmt0 : zpoly_monic_deg t0 (S k)).
    { unfold t0; rewrite Hmin0.
      replace (S k) with (1 + k)%nat by reflexivity.
      apply zpoly_mul_monic; [split; reflexivity | apply IH]. }
    destruct k as [| k'].
    + simpl; exact Hmt0.
    + set (rest_terms := map (fun j => zpoly_mul (cof_zpoly (charmat_zpoly A O j) j)
                                                 (det_zpoly (S k') (minor_zpoly (charmat_zpoly A) j)))
                             (seq 1 (S k'))).
      assert (Hrest_ne : exists r0 rs, rest_terms = r0 :: rs)
        by (unfold rest_terms; simpl; eexists; eexists; reflexivity).
      destruct Hrest_ne as [r0 [rs Erest]].
      change (zpoly_sum_list (t0 :: rest_terms))
        with (match rest_terms with [] => t0 | _ :: _ => zpoly_add t0 (zpoly_sum_list rest_terms) end).
      rewrite Erest, <- Erest.
      assert (Hrest_len : (1 <= length (zpoly_sum_list rest_terms) /\
                           length (zpoly_sum_list rest_terms) <= S (S k'))%nat).
      { apply length_zpoly_sum_list_bound; [lia |].
        intros p Hp; unfold rest_terms in Hp; apply in_map_iff in Hp as [j [<- Hj]]; apply in_seq in Hj.
        assert (Hcof1 : length (cof_zpoly (charmat_zpoly A O j) j) = 1%nat).
        { unfold cof_zpoly, charmat_zpoly.
          replace (Nat.eqb O j) with false by (symmetry; apply Nat.eqb_neq; lia).
          destruct (Nat.even j); reflexivity. }
        assert (Hdet_len : (1 <= length (det_zpoly (S k') (minor_zpoly (charmat_zpoly A) j)) /\
                            length (det_zpoly (S k') (minor_zpoly (charmat_zpoly A) j)) <= S (S k'))%nat).
        { apply length_det_zpoly_deg1; intros u v _ _; unfold minor_zpoly, charmat_zpoly.
          destruct (Nat.eqb (S u) (if Nat.ltb v j then v else S v)); simpl; lia. }
        rewrite length_zpoly_mul
          by ((intro E; rewrite E in Hcof1; simpl in Hcof1; lia) ||
              (intro E; rewrite E in Hdet_len; simpl in Hdet_len; lia)).
        lia. }
      destruct Hmt0 as [Hlt0 Hlast0].
      split.
      * rewrite length_zpoly_add; lia.
      * rewrite last_zpoly_add_lt_l by lia; exact Hlast0.
Qed.

Theorem char_poly_full_Q_factorization : forall n A,
  (1 <= n)%nat ->
  let fs := kronecker_factorize (char_zpoly n A) in
  fs <> [] /\
  zpoly_mul_list fs = char_zpoly n A /\
  Forall (fun p => exists d, (1 <= d)%nat /\ zpoly_monic_deg p d /\ irreducible_Q (zpoly_to_qpoly p)) fs /\
  (forall x : Z, detf n (charmat x 1 A) = fold_right Z.mul 1 (map (fun p => zpoly_eval p x) fs)).
Proof.
  intros n A Hn1 fs.
  destruct (kronecker_factorize_spec (char_zpoly n A) n (char_zpoly_monic n A) Hn1)
    as [Hne [Emul Hfa]].
  fold fs in Hne, Emul, Hfa.
  split; [exact Hne | split; [exact Emul | split; [exact Hfa |]]].
  intro x; rewrite <- char_zpoly_eval, <- Emul, zpoly_eval_mul_list; reflexivity.
Qed.

(* ========================================================================= *)
(* 5. Concrete Degree-4 Witnesses (x^4 - 4 and x^4 + 1) and 4x4 Matrices     *)
(* ========================================================================= *)

Definition quartic_x4_minus_4 : list Z := [-4; 0; 0; 0; 1].
Definition quartic_x4_plus_1 : list Z := [1; 0; 0; 0; 1].

Example quartic_x4_minus_4_no_int_root :
  zpoly_find_int_root quartic_x4_minus_4 = None.
Proof. vm_compute; reflexivity. Qed.

Example quartic_x4_minus_4_reducible_b :
  kronecker_reducible_b quartic_x4_minus_4 = true.
Proof. vm_compute; reflexivity. Qed.

Example quartic_x4_minus_4_factors :
  kronecker_factorize quartic_x4_minus_4 = [[-2; 0; 1]; [2; 0; 1]].
Proof. vm_compute; reflexivity. Qed.

Example quartic_x4_plus_1_irreducible_b :
  kronecker_irreducible_b quartic_x4_plus_1 = true.
Proof. vm_compute; reflexivity. Qed.

Theorem quartic_x4_plus_1_irreducible_Q :
  irreducible_Q (zpoly_to_qpoly quartic_x4_plus_1).
Proof.
  apply (proj1 (kronecker_irreducible_b_iff quartic_x4_plus_1 4 (conj eq_refl eq_refl) ltac:(lia))).
  exact quartic_x4_plus_1_irreducible_b.
Qed.

(** 4x4 companion matrix of x^4 - 4: no rational eigenvalue, yet char_zpoly factors into (x^2 - 2)(x^2 + 2): *)
Definition companion_x4_minus_4 : nat -> nat -> Z :=
  of_rows [[0; 0; 0; 4]; [1; 0; 0; 0]; [0; 1; 0; 0]; [0; 0; 1; 0]].

Example companion_x4_minus_4_no_rational_eigenvalue :
  spectrum_dec (4%nat, companion_x4_minus_4) = false.
Proof. vm_compute; reflexivity. Qed.

Example companion_x4_minus_4_char_poly :
  char_zpoly 4 companion_x4_minus_4 = quartic_x4_minus_4.
Proof. vm_compute; reflexivity. Qed.

Example companion_x4_minus_4_factorization :
  kronecker_factorize (char_zpoly 4 companion_x4_minus_4) = [[-2; 0; 1]; [2; 0; 1]].
Proof. vm_compute; reflexivity. Qed.
