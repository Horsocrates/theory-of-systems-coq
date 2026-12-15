(** * CatalanSeries.v — the generating series of the Catalan numbers as a solution of a rule

    WHAT IS PROVED
      Let C be the formal series whose n-th coefficient is the number of Dyck paths of length 2n
      ([num_dyck], Catalan.v).  In the ring of formal series (FormalSeriesRing.v)
          C = 1 + x * C * C                                  [catalan_generating_equation],
      and this equation has no other solution: a formal series with F = 1 + x*F*F has the Catalan
      numbers as its coefficients                             [catalan_series_is_the_only_solution].
      The square is completed as well: (1 - 2xC)^2 = 1 - 4x   [catalan_discriminant].
      The equation says the same as the recurrence C_(n+1) = sum C_i C_(n-i): each coefficient is
      made of the ones before it, so the rule gives the whole process from its first place.

    E/R/R
      Rules    the equation F = 1 + x*F*F; the recurrence is its reading coefficient by coefficient
      Roles    "generating series": the role of the rule that gives the coefficients one by one
      Elements the numbers 1, 1, 2, 5, 14, ... — each is got at a finite stage
      P4       the series is a process of its coefficients; nothing is said of its value at a point
               (that is a separate reading, analysis/SeriesEvaluation.v)

    STATUS: 7 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates (audit of the tome, Part XVII) | Date: December 2026 *)

From Stdlib Require Import QArith Lqa Lia ZArith List Setoid Morphisms Ring.
From ToS Require Import SeriesConvergence.
From ToS Require Import CauchyProduct.
From ToS Require Import FormalPowerSeries.
From ToS Require Import algebra.FormalSeriesRing.
From ToS Require Import Catalan.
From ToS Require Import Catalan_recurrence.
Open Scope Q_scope.

Definition q_of (n : nat) : Q := inject_Z (Z.of_nat n).

Definition catalan_series : FPS := fun n => q_of (num_dyck n).

Lemma q_of_sum : forall (f : nat -> nat) n,
  partial_sum (fun i => q_of (f i)) n == q_of (sum_to f n).
Proof.
  intros f n. induction n as [| n IH].
  - simpl. unfold sum_to. simpl. rewrite Nat.add_0_r. reflexivity.
  - cbn [partial_sum]. rewrite IH. unfold sum_to.
    rewrite (seq_S (S n) 0), map_app, fold_right_app. cbn [map fold_right plus].
    rewrite Nat.add_0_r. unfold q_of.
    assert (H : forall l a, fold_right Nat.add a l = (fold_right Nat.add 0 l + a)%nat).
    { induction l as [| x l IHl]; intro a; simpl; [ reflexivity | rewrite IHl; lia ]. }
    rewrite (H _ (f (S n))), Nat2Z.inj_add, inject_Z_plus. reflexivity.
Qed.

(** The square of the series has the Catalan convolution as its coefficients. *)
Lemma catalan_square : forall n, fps_mul catalan_series catalan_series n == q_of (catalan_conv n).
Proof.
  intro n. unfold fps_mul, conv, catalan_conv. rewrite <- q_of_sum.
  apply partial_sum_ext_le. intros i Hi. unfold catalan_series, q_of.
  rewrite Nat2Z.inj_mul, inject_Z_mult. reflexivity.
Qed.

(** THE GENERATING EQUATION in the ring of formal series. *)
Theorem catalan_generating_equation :
  fps_eq catalan_series (fps_add fps_one (fps_mul fps_X (fps_mul catalan_series catalan_series))).
Proof.
  intros [| n]; unfold fps_add.
  - rewrite fps_X_mul_0. reflexivity.
  - rewrite fps_X_mul, catalan_square, <- catalan_recurrence. unfold fps_one, catalan_series. ring.
Qed.

(** Read at a coefficient, the equation is the recurrence. *)
Lemma solution_coefficients : forall F,
  fps_eq F (fps_add fps_one (fps_mul fps_X (fps_mul F F))) ->
  F 0%nat == 1 /\ forall n, F (S n) == partial_sum (fun i => F i * F (n - i)%nat) n.
Proof.
  intros F HF. split.
  - rewrite (HF 0%nat). unfold fps_add. rewrite fps_X_mul_0. unfold fps_one. ring.
  - intro n. rewrite (HF (S n)). unfold fps_add. rewrite fps_X_mul. unfold fps_one, fps_mul, conv. ring.
Qed.

(** THE RULE HAS ONE SOLUTION: the equation alone gives every Catalan number. *)
Theorem catalan_series_is_the_only_solution : forall F,
  fps_eq F (fps_add fps_one (fps_mul fps_X (fps_mul F F))) -> fps_eq F catalan_series.
Proof.
  intros F HF. destruct (solution_coefficients F HF) as [F0 FS].
  destruct (solution_coefficients catalan_series catalan_generating_equation) as [C0 CS].
  assert (H : forall n k, (k <= n)%nat -> F k == catalan_series k).
  { induction n as [| n IH]; intros k Hk.
    - replace k with 0%nat by lia. rewrite F0, C0. reflexivity.
    - destruct (Nat.eq_dec k (S n)) as [-> | Hne]; [ | apply IH; lia ].
      rewrite FS, CS. apply partial_sum_ext_le. intros i Hi.
      rewrite (IH i Hi), (IH (n - i)%nat) by lia. reflexivity. }
  intro n. exact (H n n (Nat.le_refl n)).
Qed.

Definition fps_two : FPS := fps_add fps_one fps_one.

(** The square completed: the discriminant of the rule is the polynomial 1 - 4x. *)
Theorem catalan_discriminant :
  let D := fps_sub fps_one (fps_mul fps_two (fps_mul fps_X catalan_series)) in
  fps_eq (fps_mul D D) (fps_sub fps_one (fps_mul (fps_mul fps_two fps_two) fps_X)).
Proof.
  intro D.
  assert (E : fps_eq (fps_sub catalan_series (fps_mul fps_X (fps_mul catalan_series catalan_series))) fps_one).
  { intro n. unfold fps_sub. rewrite (catalan_generating_equation n) at 1. unfold fps_add. ring. }
  transitivity (fps_sub fps_one (fps_mul (fps_mul (fps_mul fps_two fps_two) fps_X)
     (fps_sub catalan_series (fps_mul fps_X (fps_mul catalan_series catalan_series))))).
  - unfold D, fps_two. ring.
  - rewrite E. ring.
Qed.

(** The first seven coefficients. *)
Example catalan_series_values :
  map catalan_series (seq 0 7) = (1 :: 1 :: 2 :: 5 :: 14 :: 42 :: 132 :: nil)%list.
Proof. vm_compute. reflexivity. Qed.
