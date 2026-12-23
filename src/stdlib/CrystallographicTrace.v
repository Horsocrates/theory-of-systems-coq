(** * CrystallographicTrace.v — the integer-trace (lattice) form of the crystallographic
      restriction.  The file studies the integer sequence aₖ₊₂ = t·aₖ₊₁ − aₖ with a₀=2, a₁=t.
      Pure ℤ, no matrices: that aₖ = tr(Mᵏ) for an integer 2×2 matrix M with det 1, and
      that a finite order of M is then one of {1,2,3,4,6}, is proved in CrystallographicOrders.v
      (tr_pow_cheb, sl2z_order_trace).  Here: for |t| ≥ 3 the sequence NEVER returns to 2
      (cheb_ne2), and for t ∈ {−2,−1,0,1,2} it takes the value 2 at k = 2,3,4,6,1
      (cheb_realizable).  This is the trace side of LatticePolygons.v, complementing the
      SO(3,ℚ)/Niven form in CrystallographicRestriction.v.

    Elements: the integer trace sequence cheb t k; the five traces {−2,−1,0,1,2}, for which
              it takes the value 2 at k = 2,3,4,6,1; the growth for t ≥ 3 (L1 + P4)
    Roles:    Element side = the FINITE set of traces for which the sequence returns to 2;
              role-limit/forbidden = |t|≥3, where it never returns to 2 (a non-terminating
              growth of the absolute value); matrices and their orders stay outside the
              file, see CrystallographicOrders.v
    Rules:    the recurrence aₖ₊₂ = t·aₖ₊₁ − aₖ with a₀=2, a₁=t; the growth law for t ≥ 3

    THE DEEP POINT — for an integer trace t with |t| ≥ 3 the sequence never returns to 2.
    The sequence follows the Chebyshev-like recurrence
      cheb t 0 = 2,  cheb t 1 = t,  cheb t (k+2) = t·cheb t (k+1) − cheb t k,
    which the traces tr(Mᵏ) of a matrix with det 1 obey (tr_pow_cheb, another file).
      · ELEMENT / allowed: the five integer traces {−2,−1,0,1,2} DO return to 2, at
        k = 2,3,4,6,1 (`cheb_realizable`); that these are first returns is not stated here.
      · FORBIDDEN / role-limit: for t ≥ 3 the sequence is strictly increasing (`cheb_mono`)
        and exceeds 2 from k = 1 on (`cheb_gt2`); for t ≤ −3 the same values come with an
        alternating sign (`cheb_neg`), so cheb t n ≠ 2 for all n ≥ 1 (`cheb_ne2`).
    One direction only: a return to 2 does not give a finite order.  The shear (1 1; 0 1)
    has trace 2 at every power and no finite order.  The matrix theorems, with the orders
    {1,2,3,4,6}, are in CrystallographicOrders.v.

    ============ E/R/R разбор ============
      Rules (L5): рекуррента aₖ₊₂=t·aₖ₊₁−aₖ (a₀=2, a₁=t); закон роста при t≥3.
      Roles (L4): Element = КОНЕЧНОЕ множество следов {−2,−1,0,1,2}, при которых последовательность
                  возвращается к 2 (при k = 2,3,4,6,1); role-limit = |t|≥3: возврата к 2 нет,
                  модуль растёт (нетерминирующий рост).
      Elements  : целочисл. последовательность cheb t k; пять возвращающихся следов; рост (L1+P4).
    ДИАГНОСТИКА (P4): при |t|≥3 последовательность не возвращается к 2, при |t|≤2 возвращается. О порядке
    матрицы это говорит в одну сторону: конечный порядок ⟹ |t|≤2; обратное неверно (сдвиг, след 2).
    Порядки {1,2,3,4,6} для целочисленных матриц доказаны в CrystallographicOrders.v.

    STATUS: 11 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: June 2026
*)

From Stdlib Require Import ZArith Lia.

Open Scope Z_scope.

(* ===================================================================== *)
(*  The trace-of-powers sequence: cheb t k = tr(Mᵏ) for trace t, det 1    *)
(* ===================================================================== *)

Fixpoint cheb (t : Z) (k : nat) : Z :=
  match k with
  | O => 2
  | S O => t
  | S (S m as k') => t * cheb t k' - cheb t m
  end.

(** The defining recurrence, definitionally: aₖ₊₂ = t·aₖ₊₁ − aₖ. *)
Lemma cheb_SS : forall t m, cheb t (S (S m)) = t * cheb t (S m) - cheb t m.
Proof. reflexivity. Qed.

(* ===================================================================== *)
(*  Forbidden: |t| ≥ 3 ⟹ the sequence grows, never returns to 2           *)
(* ===================================================================== *)

(** For t ≥ 3 the sequence is ≥ 2 and strictly increasing. *)
Lemma cheb_mono : forall t, 3 <= t ->
  forall k, 2 <= cheb t k /\ cheb t k < cheb t (S k).
Proof.
  intros t Ht. induction k.
  - simpl. split; lia.
  - destruct IHk as [Hlo Hlt]. split.
    + lia.
    + rewrite cheb_SS. nia.
Qed.

(** For t ≥ 3 and k ≥ 1, the trace exceeds 2 — so it never equals tr(I) = 2. *)
Lemma cheb_gt2 : forall t, 3 <= t -> forall k, (1 <= k)%nat -> cheb t k > 2.
Proof.
  intros t Ht k Hk. destruct k as [| j].
  - lia.
  - destruct (cheb_mono t Ht j) as [Hlo Hlt]. lia.
Qed.

(* ===================================================================== *)
(*  The alternating sign, to handle the negative-trace case               *)
(* ===================================================================== *)

Fixpoint altsign (k : nat) : Z := match k with O => 1 | S m => - altsign m end.

Lemma altsign_SS : forall k, altsign (S k) = - altsign k.
Proof. reflexivity. Qed.

Lemma altsign_pm1 : forall k, altsign k = 1 \/ altsign k = -1.
Proof.
  induction k.
  - left. reflexivity.
  - rewrite altsign_SS. destruct IHk as [H | H]; rewrite H.
    + right. reflexivity.
    + left. reflexivity.
Qed.

(** cheb(−t) k = (−1)ᵏ · cheb t k (carried as a consecutive pair). *)
Lemma cheb_neg_pair : forall t k,
  cheb (-t) k = altsign k * cheb t k
  /\ cheb (-t) (S k) = altsign (S k) * cheb t (S k).
Proof.
  intros t. induction k.
  - split.
    + reflexivity.
    + change (cheb (- t) (S 0)) with (- t).
      change (cheb t (S 0)) with t.
      change (altsign (S 0)) with (-1).
      ring.
  - destruct IHk as [H0 H1]. split.
    + exact H1.
    + rewrite (cheb_SS (-t) k), (cheb_SS t k), H1, H0.
      replace (altsign (S (S k))) with (altsign k) by (rewrite !altsign_SS; ring).
      replace (altsign (S k)) with (- altsign k) by (rewrite altsign_SS; ring).
      ring.
Qed.

Lemma cheb_neg : forall t k, cheb (-t) k = altsign k * cheb t k.
Proof. intros t k. destruct (cheb_neg_pair t k) as [H _]. exact H. Qed.

(** ★ |t| ≥ 3 ⟹ cheb t n ≠ 2 for all n ≥ 1: a forbidden trace never returns to the
    identity trace, so the rotation has no finite order. *)
Lemma cheb_ne2 : forall t, (3 <= t \/ t <= -3) ->
  forall k, (1 <= k)%nat -> cheb t k <> 2.
Proof.
  intros t Ht k Hk Hcontra.
  destruct Ht as [Hpos | Hneg].
  - pose proof (cheb_gt2 t Hpos k Hk). lia.
  - assert (Hu : 3 <= - t) by lia.
    pose proof (cheb_gt2 (- t) Hu k Hk) as Hgt.
    pose proof (cheb_neg t k) as Hng.
    rewrite Hcontra in Hng.
    destruct (altsign_pm1 k) as [Ha | Ha]; rewrite Ha in Hng; lia.
Qed.

(* ===================================================================== *)
(*  Element / allowed: the five integer traces DO return to 2             *)
(* ===================================================================== *)

(** ★ The five allowed traces {2,−2,−1,0,1} return to tr(I)=2 at orders n=1,2,3,4,6 —
    the realizable lattice rotations (square n=4 ↔ trace 0, hexagonal n=6 ↔ trace 1, …). *)
Lemma cheb_realizable :
  cheb 2 1 = 2 /\ cheb (-2) 2 = 2 /\ cheb (-1) 3 = 2 /\ cheb 0 4 = 2 /\ cheb 1 6 = 2.
Proof. repeat split; reflexivity. Qed.

(** Concrete forbidden case: trace 3 (a would-be rotation that is too "fast") never
    returns to 2 — no finite order. *)
Lemma cheb_3_never : forall k, (1 <= k)%nat -> cheb 3 k <> 2.
Proof. intros k Hk. apply (cheb_ne2 3); [ left; lia | exact Hk ]. Qed.

(* ===================================================================== *)
(*  Synthesis                                                             *)
(* ===================================================================== *)

(** The crystallographic restriction on the trace sequence:
      (a) FORBIDDEN — |t| ≥ 3 ⟹ the sequence never returns to 2;
      (b) ALLOWED — for the traces {2,−2,−1,0,1} it takes the value 2 at k = 1,2,3,4,6;
      (c) the recurrence that the traces of powers obey (Cayley–Hamilton, det 1).
    The step to matrices and to their orders {1,2,3,4,6} is in CrystallographicOrders.v. *)
Theorem crystallographic_trace_synthesis :
  (forall t, (3 <= t \/ t <= -3) -> forall k, (1 <= k)%nat -> cheb t k <> 2)
  /\ (cheb 2 1 = 2 /\ cheb (-2) 2 = 2 /\ cheb (-1) 3 = 2 /\ cheb 0 4 = 2 /\ cheb 1 6 = 2)
  /\ (forall t m, cheb t (S (S m)) = t * cheb t (S m) - cheb t m).
Proof.
  split; [ exact cheb_ne2 | ].
  split; [ exact cheb_realizable | exact cheb_SS ].
Qed.
