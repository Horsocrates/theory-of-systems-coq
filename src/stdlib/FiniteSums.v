(** * FiniteSums.v — sums over a finite list, the common tool of Part XVII

    Elements: a finite list of places and the rational value of a function at each of them
    Roles:    "sum over the list" — the role of a measure of a finite carrier
    Rules:    the recursion of the sum; change of the order of two finite sums
    Status:   everything is computed at a finite stage

    The file gathers what the modules on graphs, probability, mixing and information need: the sum
    respects pointwise equality, addition, a common factor, order; two sums may be exchanged; the sum
    of squares is zero only when every term is zero.

    STATUS: 22 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates (audit of the tome, Part XVII) | Date: December 2026 *)

From Stdlib Require Import QArith Qabs Lqa Lia ZArith List Setoid Morphisms.
Import ListNotations.
Open Scope Q_scope.

Fixpoint lsum {A : Type} (f : A -> Q) (l : list A) : Q :=
  match l with [] => 0 | x :: r => f x + lsum f r end.

Section Sums.

Variable A : Type.
Implicit Types (f g : A -> Q) (l : list A).

Lemma lsum_app : forall f l1 l2, lsum f (l1 ++ l2) == lsum f l1 + lsum f l2.
Proof. intros f l1 l2. induction l1 as [| x l1 IH]; simpl; [ ring | rewrite IH; ring ]. Qed.

Lemma lsum_ext : forall f g l, (forall x, In x l -> f x == g x) -> lsum f l == lsum g l.
Proof.
  intros f g l H. induction l as [| x l IH]; simpl; [ reflexivity | ].
  rewrite (H x (or_introl eq_refl)), IH; [ reflexivity | intros y Hy; apply H; right; exact Hy ].
Qed.

Lemma lsum_zero : forall l, lsum (fun _ : A => 0) l == 0.
Proof. induction l as [| x l IH]; simpl; [ reflexivity | rewrite IH; ring ]. Qed.

Lemma lsum_plus : forall f g l, lsum (fun x => f x + g x) l == lsum f l + lsum g l.
Proof. intros f g l. induction l as [| x l IH]; simpl; [ ring | rewrite IH; ring ]. Qed.

Lemma lsum_minus : forall f g l, lsum (fun x => f x - g x) l == lsum f l - lsum g l.
Proof. intros f g l. induction l as [| x l IH]; simpl; [ ring | rewrite IH; ring ]. Qed.

Lemma lsum_scale : forall k f l, lsum (fun x => k * f x) l == k * lsum f l.
Proof. intros k f l. induction l as [| x l IH]; simpl; [ ring | rewrite IH; ring ]. Qed.

Lemma lsum_scale_r : forall k f l, lsum (fun x => f x * k) l == lsum f l * k.
Proof. intros k f l. induction l as [| x l IH]; simpl; [ ring | rewrite IH; ring ]. Qed.

Lemma lsum_const : forall k l, lsum (fun _ : A => k) l == inject_Z (Z.of_nat (length l)) * k.
Proof.
  intros k l. induction l as [| x l IH]; [ simpl; ring | ].
  change (length (x :: l)) with (S (length l)). rewrite Nat2Z.inj_succ, <- Z.add_1_l, inject_Z_plus.
  simpl. rewrite IH. ring.
Qed.

Lemma lsum_nonneg : forall f l, (forall x, In x l -> 0 <= f x) -> 0 <= lsum f l.
Proof.
  intros f l H. induction l as [| x l IH]; simpl; [ apply Qle_refl | ].
  pose proof (H x (or_introl eq_refl)). assert (0 <= lsum f l) by (apply IH; intros; apply H; right; assumption).
  lra.
Qed.

Lemma lsum_le : forall f g l, (forall x, In x l -> f x <= g x) -> lsum f l <= lsum g l.
Proof.
  intros f g l H. induction l as [| x l IH]; simpl; [ apply Qle_refl | ].
  pose proof (H x (or_introl eq_refl)). assert (lsum f l <= lsum g l) by (apply IH; intros; apply H; right; assumption).
  lra.
Qed.

(** A sum of non-negative terms is zero only when each of them is zero. *)
Lemma lsum_zero_terms : forall f l, (forall x, In x l -> 0 <= f x) -> lsum f l == 0 ->
  forall x, In x l -> f x == 0.
Proof.
  intros f l H E. induction l as [| y l IH]; intros x Hx; [ destruct Hx | ].
  simpl in E. pose proof (H y (or_introl eq_refl)) as Hy.
  assert (Hl : 0 <= lsum f l) by (apply lsum_nonneg; intros; apply H; right; assumption).
  destruct Hx as [<- | Hx]; [ lra | ]. apply IH; [ intros; apply H; right; assumption | lra | exact Hx ].
Qed.

Lemma lsum_term_le : forall f l, (forall x, In x l -> 0 <= f x) -> forall x, In x l -> f x <= lsum f l.
Proof.
  intros f l H. induction l as [| y l IH]; intros x Hx; [ destruct Hx | ]. simpl.
  pose proof (H y (or_introl eq_refl)) as Hy.
  assert (Hl : 0 <= lsum f l) by (apply lsum_nonneg; intros; apply H; right; assumption).
  destruct Hx as [<- | Hx]; [ lra | ].
  assert (f x <= lsum f l) by (apply IH; [ intros; apply H; right; assumption | exact Hx ]). lra.
Qed.

Lemma lsum_filter_split : forall f (b : A -> bool) l,
  lsum f (filter b l) + lsum f (filter (fun x => negb (b x)) l) == lsum f l.
Proof. intros f b l. induction l as [| x l IH]; simpl; [ ring | destruct (b x); simpl; rewrite <- IH; ring ]. Qed.

Lemma lsum_filter : forall f (b : A -> bool) l,
  lsum f (filter b l) == lsum (fun x => if b x then f x else 0) l.
Proof. intros f b l. induction l as [| x l IH]; simpl; [ ring | destruct (b x); simpl; rewrite IH; ring ]. Qed.

End Sums.

Lemma lsum_map : forall (A B : Type) (h : A -> B) (f : B -> Q) l, lsum f (map h l) == lsum (fun x => f (h x)) l.
Proof. intros A B h f l. induction l as [| x l IH]; simpl; [ reflexivity | rewrite IH; reflexivity ]. Qed.

(** THE ORDER OF TWO FINITE SUMS DOES NOT MATTER. *)
Lemma lsum_swap : forall (A B : Type) (f : A -> B -> Q) l m,
  lsum (fun x => lsum (fun y => f x y) m) l == lsum (fun y => lsum (fun x => f x y) l) m.
Proof.
  intros A B f l m. induction l as [| x l IH]; simpl.
  - rewrite lsum_zero. reflexivity.
  - rewrite IH, <- lsum_plus. reflexivity.
Qed.

(** The sum over the pairs of a product list. *)
Lemma lsum_prod : forall (A B : Type) (f : A * B -> Q) l m,
  lsum f (list_prod l m) == lsum (fun x => lsum (fun y => f (x, y)) m) l.
Proof.
  intros A B f l m. induction l as [| x l IH]; [ reflexivity | ].
  change (list_prod (x :: l) m) with (map (fun y => (x, y)) m ++ list_prod l m).
  rewrite lsum_app, lsum_map, IH. reflexivity.
Qed.

Lemma lsum_flat_map : forall (A B : Type) (h : A -> list B) (f : B -> Q) l,
  lsum f (flat_map h l) == lsum (fun x => lsum f (h x)) l.
Proof.
  intros A B h f l. induction l as [| x l IH]; simpl; [ reflexivity | rewrite lsum_app, IH; reflexivity ].
Qed.

(** One place of a list without repetitions is picked out by an indicator. *)
Lemma lsum_indicator : forall (f : nat -> Q) l i, NoDup l -> In i l ->
  lsum (fun x => if Nat.eqb x i then f x else 0) l == f i.
Proof.
  intros f l i Hn. induction Hn as [| x l Hx Hn IH]; intro Hi; [ destruct Hi | ].
  simpl. destruct Hi as [-> | Hi].
  - rewrite Nat.eqb_refl. rewrite (lsum_ext _ _ (fun _ => 0)); [ rewrite lsum_zero; ring | ].
    intros y Hy. destruct (Nat.eqb_spec y i) as [-> | _]; [ contradiction | reflexivity ].
  - rewrite (IH Hi). destruct (Nat.eqb_spec x i) as [-> | _]; [ contradiction | ring ].
Qed.

Lemma Qsq_nonneg_l : forall x : Q, 0 <= x * x.
Proof.
  intro x. destruct (Qlt_le_dec x 0) as [H | H].
  - setoid_replace (x * x) with ((- x) * (- x)) by ring. apply Qmult_le_0_compat; lra.
  - apply Qmult_le_0_compat; exact H.
Qed.

Lemma Qsq_zero : forall x : Q, x * x == 0 -> x == 0.
Proof. intros x H. destruct (Qmult_integral _ _ H); assumption. Qed.

Lemma lsum_squares_zero : forall (A : Type) (f : A -> Q) l, lsum (fun x => f x * f x) l == 0 ->
  forall x, In x l -> f x == 0.
Proof.
  intros A f l H x Hx. apply Qsq_zero.
  exact (lsum_zero_terms A (fun y => f y * f y) l (fun y _ => Qsq_nonneg_l (f y)) H x Hx).
Qed.
