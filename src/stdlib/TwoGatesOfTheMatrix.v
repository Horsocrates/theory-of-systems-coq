(** * TwoGatesOfTheMatrix.v -- an integer 2x2 matrix answers TWO questions of the boundary, and
      the discriminant answers only one of them.

    Part XX, Chapter 3 reads the status of an object off its matrix by one question, "is the
    discriminant a square?", and identifies it with "is the object finitely given?".  The
    discriminant answers the question about a rational eigenvalue, and it answers it completely: a
    rational eigenvalue exists exactly when the discriminant is a square, and then the eigenvalue is
    an integer.  The question whether the powers of the matrix return to the unit is another one.
    The two are independent: all four combinations occur among matrices with determinant +-1.
    Both are decided by the integers of the matrix.

    ============ E/R/R ============
      Rules (L5): the discriminant is a square <-> there is a rational eigenvalue;
                  determinant and trace (and, at trace +-2, the matrix itself) <-> the powers return.
      Roles (L4): the eigenvalue gate -- where the process of roots ends; the return gate -- where the
                  process of powers ends.  Two roles of one matrix.
      Elements  : four integers.
    P4: both processes are read from a finite given; neither is run to the end.

    KNOWN: the rational root theorem for a quadratic; orders of elements of SL(2,Z) and GL(2,Z).
    NEW in this library: the two gates side by side, their independence, one decision for each.
    Uses CrystallographicOrders.v (orders) and BoundaryDecidability.v (ElementDrawn).

    STATUS: 19 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import ZArith Lia QArith Lqa Bool.
From ToS Require Import stdlib.GeneralSqrt.
From ToS Require Import stdlib.CrystallographicOrders.
From ToS Require Import cs.BoundaryDecidability.

Open Scope Z_scope.

(* ===================================================================== *)
(** ** Part I: the eigenvalue gate                                        *)
(* ===================================================================== *)

Definition Delta (A : M2Z) : Z := M_tr A * M_tr A - 4 * M_det A.

Definition rational_eigenvalue (A : M2Z) : Prop :=
  exists x : Q, (x * x - inject_Z (M_tr A) * x + inject_Z (M_det A) == 0)%Q.

Definition integer_eigenvalue (A : M2Z) : Prop :=
  exists x : Z, x * x - M_tr A * x + M_det A = 0.

Definition square (d : Z) : Prop := exists s : Z, s * s = d.

Lemma integer_is_rational : forall A, integer_eigenvalue A -> rational_eigenvalue A.
Proof.
  intros A [x Hx]. exists (inject_Z x).
  assert (E : (inject_Z x * inject_Z x - inject_Z (M_tr A) * inject_Z x + inject_Z (M_det A)
               == inject_Z (x * x - M_tr A * x + M_det A))%Q).
  { unfold Z.sub. rewrite !inject_Z_plus, inject_Z_opp, !inject_Z_mult. ring. }
  rewrite E, Hx. reflexivity.
Qed.

Lemma rational_gives_square : forall A, rational_eigenvalue A -> square (Delta A).
Proof.
  intros A [x Hx].
  set (r := (2 * x - inject_Z (M_tr A))%Q).
  assert (Hr : (r * r == inject_Z (Delta A))%Q).
  { unfold r, Delta, Z.sub. rewrite inject_Z_plus, inject_Z_opp, !inject_Z_mult.
    change (inject_Z 4) with (4 # 1)%Q. change (4 # 1)%Q with 4%Q. 
    assert (E : ((2 * x - inject_Z (M_tr A)) * (2 * x - inject_Z (M_tr A))
                 == 4 * (x * x - inject_Z (M_tr A) * x + inject_Z (M_det A))
                    + (inject_Z (M_tr A) * inject_Z (M_tr A) - 4 * inject_Z (M_det A)))%Q) by ring.
    rewrite E, Hx. ring. }
  destruct (rational_square_is_perfect r _ Hr) as [m Hm]. exists m. symmetry. exact Hm.
Qed.

(** The parity needed for a whole root holds by itself: Delta and the trace have one parity. *)
Lemma square_gives_integer : forall A, square (Delta A) -> integer_eigenvalue A.
Proof.
  intros A [s Hs]. unfold Delta in Hs. set (t := M_tr A) in *. set (e := M_det A) in *.
  assert (Hpar : exists c, t + s = 2 * c).
  { destruct (Z.Even_or_Odd (t + s)) as [[c Hc] | [c Hc]]; [ exists c; exact Hc | exfalso ].
    assert (E : (t + s) * (t - s) = 4 * e) by lia.
    replace (t - s) with (2 * (c - s) + 1) in E by lia. rewrite Hc in E. lia. }
  destruct Hpar as [c Hc]. exists c. fold t e.
  assert (Hs' : s = 2 * c - t) by lia. rewrite Hs' in Hs. nia.
Qed.

(** The discriminant answers the question about a rational eigenvalue completely. *)
Theorem the_eigenvalue_gate : forall A,
  (rational_eigenvalue A <-> square (Delta A)) /\
  (rational_eigenvalue A <-> integer_eigenvalue A).
Proof.
  intros A. split; split; intros H.
  - exact (rational_gives_square A H).
  - exact (integer_is_rational A (square_gives_integer A H)).
  - exact (square_gives_integer A (rational_gives_square A H)).
  - exact (integer_is_rational A H).
Qed.

Definition squareb (d : Z) : bool := Z.sqrt d * Z.sqrt d =? d.

Lemma squareb_spec : forall d, squareb d = true <-> square d.
Proof.
  intros d. unfold squareb. rewrite Z.eqb_eq. split.
  - intros H. exists (Z.sqrt d). exact H.
  - intros [s <-]. rewrite <- (Z.abs_square s). rewrite (Z.sqrt_square (Z.abs s) (Z.abs_nonneg s)). reflexivity.
Qed.

Theorem the_eigenvalue_gate_is_decided : ElementDrawn rational_eigenvalue.
Proof.
  exists (fun A => squareb (Delta A)). intros A. rewrite squareb_spec.
  symmetry. exact (proj1 (the_eigenvalue_gate A)).
Qed.

(* ===================================================================== *)
(** ** Part II: the return gate                                           *)
(* ===================================================================== *)

Definition returns (A : M2Z) : Prop := exists n : nat, (1 <= n)%nat /\ M_pow A n = M_id.

Lemma matrix_eq : forall A B : M2Z,
  m11 A = m11 B -> m12 A = m12 B -> m21 A = m21 B -> m22 A = m22 B -> A = B.
Proof. intros [a b c d] [a' b' c' d']; simpl; intros -> -> -> ->; reflexivity. Qed.

Lemma trace_zero_returns : forall A, M_det A = 1 -> M_tr A = 0 -> M_pow A 4 = M_id.
Proof.
  intros A Hd Ht. rewrite M_pow4, Hd, Ht. unfold M_tr in Ht.
  apply matrix_eq; unfold M_id; cbn [m11 m12 m21 m22]; ring_simplify; reflexivity.
Qed.

Lemma trace_minus_one_returns : forall A, M_det A = 1 -> M_tr A = -1 -> M_pow A 3 = M_id.
Proof.
  intros A Hd Ht. rewrite M_pow3, Hd, Ht.
  apply matrix_eq; unfold M_id; cbn [m11 m12 m21 m22]; ring_simplify; reflexivity.
Qed.

Lemma trace_one_returns : forall A, M_det A = 1 -> M_tr A = 1 -> M_pow A 6 = M_id.
Proof.
  intros A Hd Ht. rewrite M_pow6_sq.
  assert (E : M_pow A 3 = R2).
  { rewrite M_pow3, Hd, Ht. apply matrix_eq; unfold R2; cbn [m11 m12 m21 m22]; ring_simplify; reflexivity. }
  rewrite E. reflexivity.
Qed.

(** When the powers of an integer matrix return to the unit. *)
Theorem the_return_gate : forall A, returns A <->
  (M_det A = 1 /\ (-1 <= M_tr A <= 1 \/ A = M_id \/ A = R2)) \/ (M_det A = -1 /\ M_tr A = 0).
Proof.
  intros A. split.
  - intros [n [Hn E]]. destruct (finite_order_det A n Hn E) as [Hd | Hd].
    + left. split; [ exact Hd | ].
      pose proof (sl2z_finite_order_trace A n Hd Hn E) as Ht.
      destruct (Z.eq_dec (M_tr A) 2) as [H2 | H2].
      * right. left. exact (unip_finite_order_id A n H2 Hd Hn E).
      * destruct (Z.eq_dec (M_tr A) (-2)) as [H3 | H3].
        -- right. right. exact (nunip_finite_order A n H3 Hd Hn E).
        -- left. lia.
    + right. split; [ exact Hd | ]. exact (proj1 (det_minus_one_finite_order A n Hd Hn E)).
  - intros [[Hd [Ht | [-> | ->]]] | [Hd Ht]].
    + assert (H : M_tr A = -1 \/ M_tr A = 0 \/ M_tr A = 1) by lia.
      destruct H as [H | [H | H]].
      * exists 3%nat. split; [ lia | exact (trace_minus_one_returns A Hd H) ].
      * exists 4%nat. split; [ lia | exact (trace_zero_returns A Hd H) ].
      * exists 6%nat. split; [ lia | exact (trace_one_returns A Hd H) ].
    + exists 1%nat. split; [ lia | reflexivity ].
    + exists 2%nat. split; [ lia | reflexivity ].
    + exists 2%nat. split; [ lia | ].
      change (M_pow A 2) with (M_mul A (M_mul A M_id)). rewrite M_mul_id_r, cayley_hamilton, Hd, Ht.
      apply matrix_eq; unfold M_id; cbn [m11 m12 m21 m22]; ring_simplify; reflexivity.
Qed.

Definition same_matrix (A B : M2Z) : bool :=
  (m11 A =? m11 B) && (m12 A =? m12 B) && (m21 A =? m21 B) && (m22 A =? m22 B).

Lemma same_matrix_spec : forall A B, same_matrix A B = true <-> A = B.
Proof.
  intros A B. unfold same_matrix. rewrite !andb_true_iff, !Z.eqb_eq. split.
  - intros [[[H1 H2] H3] H4]. apply matrix_eq; assumption.
  - intros ->. repeat split; reflexivity.
Qed.

Definition returnsb (A : M2Z) : bool :=
  ((M_det A =? 1) && (((-1 <=? M_tr A) && (M_tr A <=? 1)) || same_matrix A M_id || same_matrix A R2))
  || ((M_det A =? -1) && (M_tr A =? 0)).

Theorem the_return_gate_is_decided : ElementDrawn returns.
Proof.
  exists returnsb. intros A. rewrite the_return_gate. unfold returnsb.
  rewrite !orb_true_iff, !andb_true_iff, !orb_true_iff, !andb_true_iff, !Z.eqb_eq, !Z.leb_le, !same_matrix_spec.
  tauto.
Qed.

(* ===================================================================== *)
(** ** Part III: the gates are independent                                *)
(* ===================================================================== *)

(** Among matrices with determinant +-1 a rational eigenvalue is rare. *)
Theorem the_eigenvalue_gate_at_unit_determinant : forall A,
  (M_det A = 1 -> (rational_eigenvalue A <-> M_tr A = 2 \/ M_tr A = -2)) /\
  (M_det A = -1 -> (rational_eigenvalue A <-> M_tr A = 0)).
Proof.
  intros A. split; intros Hd; rewrite (proj1 (the_eigenvalue_gate A)); unfold square, Delta; rewrite Hd.
  - split.
    + intros [s Hs]. set (t := M_tr A) in *. clearbody t.
      rewrite <- (Z.abs_square s), <- (Z.abs_square t) in Hs.
      pose proof (Z.abs_nonneg s). pose proof (Z.abs_nonneg t).
      assert (Z.abs t = 2); [ | lia ].
      set (u := Z.abs t) in *. set (v := Z.abs s) in *. clearbody u v.
      assert (Hf : (u - v) * (u + v) = 4) by lia.
      assert (H1 : 0 < u - v) by nia. assert (H2 : u - v = 1 \/ u - v = 2 \/ 3 <= u - v) by lia.
      destruct H2 as [H2 | [H2 | H2]]; [ rewrite H2 in Hf; lia | rewrite H2 in Hf; lia | nia ].
    + intros [-> | ->]; exists 0; reflexivity.
  - split.
    + intros [s Hs]. set (t := M_tr A) in *. clearbody t.
      rewrite <- (Z.abs_square s), <- (Z.abs_square t) in Hs.
      pose proof (Z.abs_nonneg s). pose proof (Z.abs_nonneg t).
      assert (Z.abs t = 0); [ | lia ].
      set (u := Z.abs t) in *. set (v := Z.abs s) in *. clearbody u v.
      assert (Hf : (v - u) * (v + u) = 4) by lia.
      assert (H1 : 0 < v - u) by nia. assert (H2 : v - u = 1 \/ v - u = 2 \/ 3 <= v - u) by lia.
      destruct H2 as [H2 | [H2 | H2]]; [ rewrite H2 in Hf; lia | rewrite H2 in Hf; lia | nia ].
    + intros ->. exists 2. reflexivity.
Qed.

Definition shear : M2Z := mkM 1 1 0 1.
Definition sixth : M2Z := mkM 1 (-1) 1 0.
Definition fibonacci : M2Z := mkM 1 1 1 0.

(** All four combinations occur. *)
Theorem the_two_gates_are_independent :
  (rational_eigenvalue M_id /\ returns M_id) /\
  (rational_eigenvalue shear /\ ~ returns shear) /\
  (~ rational_eigenvalue sixth /\ returns sixth) /\
  (~ rational_eigenvalue fibonacci /\ ~ returns fibonacci).
Proof.
  assert (E : forall A, squareb (Delta A) = false -> ~ rational_eigenvalue A).
  { intros A H Hr. apply (proj1 (the_eigenvalue_gate A)) in Hr. apply squareb_spec in Hr. congruence. }
  assert (F : forall A, squareb (Delta A) = true -> rational_eigenvalue A).
  { intros A H. apply (proj1 (the_eigenvalue_gate A)). apply squareb_spec. exact H. }
  split; [ | split; [ | split ] ]; split.
  - apply F. reflexivity.
  - apply the_return_gate. left. split; [ reflexivity | right; left; reflexivity ].
  - apply F. reflexivity.
  - intros H. apply the_return_gate in H. destruct H as [[_ [H | [H | H]]] | [H _]].
    + cbn in H. lia.
    + discriminate H.
    + discriminate H.
    + discriminate H.
  - apply E. reflexivity.
  - apply the_return_gate. left. split; [ reflexivity | left; cbn; lia ].
  - apply E. reflexivity.
  - intros H. apply the_return_gate in H. destruct H as [[H _] | [_ H]]; discriminate H.
Qed.

(** Where both answers are "yes", where they part. *)
Corollary both_gates_open : forall A, M_det A = 1 \/ M_det A = -1 ->
  ((rational_eigenvalue A /\ returns A) <->
   (A = M_id \/ A = R2 \/ (M_det A = -1 /\ M_tr A = 0))).
Proof.
  intros A Hu. destruct (the_eigenvalue_gate_at_unit_determinant A) as [G1 G2].
  rewrite the_return_gate. split.
  - intros [He Hr]. destruct Hr as [[Hd [Ht | [H | H]]] | H].
    + apply (G1 Hd) in He. lia.
    + left. exact H.
    + right. left. exact H.
    + right. right. exact H.
  - intros [-> | [-> | [Hd Ht]]].
    + split; [ apply G1; [ reflexivity | left; reflexivity ] | left; split; [ reflexivity | right; left; reflexivity ] ].
    + split; [ apply G1; [ reflexivity | right; reflexivity ] | left; split; [ reflexivity | right; right; reflexivity ] ].
    + split; [ apply (G2 Hd); exact Ht | right; split; assumption ].
Qed.

(* ===================================================================== *)
(** ** Part IV: every quadratic root has its matrix                       *)
(* ===================================================================== *)

(** The matrix whose eigenvalues are the two roots of D. *)
Definition root_matrix (D : Z) : M2Z := mkM 0 D 1 0.

Theorem every_root_has_its_matrix : forall D : Z,
  Delta (root_matrix D) = 4 * D /\
  (rational_eigenvalue (root_matrix D) <-> exists r : Q, (r * r == inject_Z D)%Q) /\
  (square (Delta (root_matrix D)) <-> square D).
Proof.
  intros D.
  assert (E : Delta (root_matrix D) = 4 * D) by (unfold Delta, root_matrix, M_tr, M_det; cbn [m11 m12 m21 m22]; ring).
  assert (Hq : rational_eigenvalue (root_matrix D) <-> exists r : Q, (r * r == inject_Z D)%Q).
  { unfold rational_eigenvalue, root_matrix, M_tr, M_det. cbn [m11 m12 m21 m22].
    replace (0 + 0) with 0 by lia. replace (0 * 0 - D * 1) with (- D) by ring. rewrite inject_Z_opp.
    change (inject_Z 0) with 0%Q.
    split; intros [x Hx]; exists x.
    - assert (H : (x * x == (x * x - 0 * x + - inject_Z D) + inject_Z D)%Q) by ring.
      rewrite H, Hx. ring.
    - rewrite Hx. ring. }
  split; [ exact E | split; [ exact Hq | ] ].
  rewrite <- (proj1 (the_eigenvalue_gate (root_matrix D))), Hq. split.
  - intros [r Hr]. destruct (rational_square_is_perfect r D Hr) as [m Hm]. exists m. symmetry. exact Hm.
  - intros [m Hm]. exists (inject_Z m). rewrite <- inject_Z_mult, Hm. reflexivity.
Qed.

Corollary the_four_indices_have_no_rational_eigenvalue :
  ~ rational_eigenvalue (root_matrix 2) /\ ~ rational_eigenvalue (root_matrix 3) /\
  ~ rational_eigenvalue (root_matrix 5) /\ ~ rational_eigenvalue (root_matrix 8).
Proof.
  assert (G : forall D, squareb (Delta (root_matrix D)) = false -> ~ rational_eigenvalue (root_matrix D)).
  { intros D H Hr. apply (proj1 (the_eigenvalue_gate _)) in Hr. apply squareb_spec in Hr. congruence. }
  repeat split; apply G; reflexivity.
Qed.

(* ===================================================================== *)
(** ** Part V: one matrix, two gates                                      *)
(* ===================================================================== *)

Theorem one_matrix_two_gates :
  (forall A, rational_eigenvalue A <-> square (Delta A)) /\
  (forall A, returns A <->
     (M_det A = 1 /\ (-1 <= M_tr A <= 1 \/ A = M_id \/ A = R2)) \/ (M_det A = -1 /\ M_tr A = 0)) /\
  (ElementDrawn rational_eigenvalue /\ ElementDrawn returns) /\
  ((rational_eigenvalue shear /\ ~ returns shear) /\ (~ rational_eigenvalue sixth /\ returns sixth)).
Proof.
  split; [ exact (fun A => proj1 (the_eigenvalue_gate A)) | ].
  split; [ exact the_return_gate | ].
  split; [ split; [ exact the_eigenvalue_gate_is_decided | exact the_return_gate_is_decided ] | ].
  destruct the_two_gates_are_independent as [_ [H1 [H2 _]]]. split; assumption.
Qed.
