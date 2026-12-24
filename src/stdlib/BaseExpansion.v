(** * BaseExpansion.v — facts behind positional base-b expansions.  Digits are not defined
      in the file.  A repeating block d of length L corresponds to the rational d/(b^L-1)
      (Element: 3/9 = 1/3, 142857/999999 = 1/7); the infinite sum is a role-limit.
      √2 is a role-limit: no fraction p/10^k has the square 2.  The equivalence
      rational ⟺ terminating or eventually periodic is not proved here.  Compare
      ContinuedFractions.v and SternBrocot.v, where the finite objects of the
      cluster are continued fractions and paths, and here decimal expansions.

    Elements: the rational values 1/3=0.(3), 1/7=0.(142857), 1/11=0.(09); the geometric-sum
              identity (L1 + P4)
    Roles:    Element side = TERMINATING or eventually-PERIODIC expansions = rationals
              (d/(b^L−1) or p/b^k — finite-actual rational values; the geometric sum closes);
              role-limit = APERIODIC expansions = irrationals (√2's base-10 expansion never
              terminates / periodizes)
    Rules:    the geometric series 1+b+…+b^{n−1} = (b^n−1)/(b−1); a period-L block d has value
              d/(b^L−1); a terminating expansion is p/b^k

    THE POINT — a base-b expansion is a process (nat→digit).  A terminating expansion of
    length k is p/b^k, a rational Element.  For a block d of length L repeated forever the
    partial sums are rational, and their role-limit is d/(b^L−1); the algebraic
    backbone is the geometric-series identity (b−1)·(1+b+…+b^{n−1}) = b^n−1
    (`geom_sum`).  The three fractions of this form are reduced in the file:
    0.(3)=3/9=1/3, 0.(09)=9/99=1/11, 0.(142857)=142857/999999=1/7
    (`repeating_third`, `repeating_eleventh`, `repeating_seventh`).  The step from the
    digits to these fractions is a reading, not a lemma.  √2 has NO terminating
    base-10 expansion (`sqrt2_no_finite_expansion`): p/10^k is rational, and no
    rational has the square 2 (`no_rational_sqrt2`).  So √2 is a role-limit here:
    never a finite fraction p/10^k.  That its expansion is not periodic would need
    the rationality of periodic expansions, which is not proved in this file.

    ============ E/R/R разбор ============
      Rules (L5): геометрическая сумма 1+b+…+b^{n−1}=(b^n−1)/(b−1); период-L блок d = d/(b^L−1);
                  терминирующее разложение = p/b^k.
      Roles (L4): Element = рациональные значения p/b^k и d/(b^L−1);
                  role-limit = √2 (дроби p/10^k с квадратом 2 нет; непериодичность не доказана).
      Elements  : рац. значения 1/3,1/7,1/11; тождество геометрической суммы (L1+P4).
    ДИАГНОСТИКА (P4): разложение = процесс nat→цифра (в файле не определён); конечное разложение —
    рациональный элемент; равносильности «периодическое ⟺ рациональное» файл не доказывает.
    Параллель ContinuedFractions/SternBrocot; для √2 нет дроби p/10^k с квадратом 2.

    STATUS: 8 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: June 2026
*)

From Stdlib Require Import ZArith Lia QArith.
From ToS Require Import analysis.Sqrt2Irrational.

Open Scope Z_scope.

(* ===================================================================== *)
(*  The geometric-series backbone: (b−1)·(1+b+…+b^{n−1}) = b^n − 1         *)
(* ===================================================================== *)

(** b^n. *)
Fixpoint bpow (b : Z) (n : nat) : Z := match n with O => 1 | S m => b * bpow b m end.

(** 1 + b + b² + … + b^{n−1} (Horner form). *)
Fixpoint gsum (b : Z) (n : nat) : Z := match n with O => 0 | S m => 1 + b * gsum b m end.

Lemma gsum_S : forall (b : Z) (n : nat), gsum b (S n) = 1 + b * gsum b n.
Proof. reflexivity. Qed.

Lemma bpow_S : forall (b : Z) (n : nat), bpow b (S n) = b * bpow b n.
Proof. reflexivity. Qed.

(** ★ The geometric-series identity: (b−1)·(1+b+…+b^{n−1}) = b^n − 1.  It stands behind the
    rule 0.(d) = d/(b^L−1) for a block d of length L; the rule itself is not proved
    in this file. *)
Lemma geom_sum : forall (b : Z) (n : nat), (b - 1) * gsum b n = bpow b n - 1.
Proof.
  intros b. induction n.
  - simpl. ring.
  - rewrite gsum_S, bpow_S.
    assert (Hgoal : (b - 1) * (1 + b * gsum b n)
                    = (b - 1) + b * ((b - 1) * gsum b n)) by ring.
    rewrite Hgoal, IHn. ring.
Qed.

(* ===================================================================== *)
(*  Element: periodic expansions are rational                            *)
(* ===================================================================== *)

Open Scope Q_scope.

(** 3/9 = 1/3, the fraction read as 0.(3) in base 10. *)
Lemma repeating_third : 1 # 3 == 3 # 9.
Proof. vm_compute. reflexivity. Qed.

(** 9/99 = 1/11, the fraction read as 0.(09). *)
Lemma repeating_eleventh : 1 # 11 == 9 # 99.
Proof. vm_compute. reflexivity. Qed.

(** 142857/999999 = 1/7, the fraction read as 0.(142857). *)
Lemma repeating_seventh : 1 # 7 == 142857 # 999999.
Proof. vm_compute. reflexivity. Qed.

(* ===================================================================== *)
(*  Role-limit: √2 has no terminating base-10 expansion                  *)
(* ===================================================================== *)

(** ★ √2 has no terminating base-10 expansion: a terminating expansion of length k is the
    rational p/10^k, and no rational squares to 2 (`no_rational_sqrt2`).  So √2 is a
    role-limit here; that its expansion is not periodic is not proved in this file. *)
Theorem sqrt2_no_finite_expansion : forall (p : Z) (k : nat),
  ~ ((inject_Z p / inject_Z (bpow 10 k)) * (inject_Z p / inject_Z (bpow 10 k)) == 2).
Proof. intros p k. exact (no_rational_sqrt2 _). Qed.

(* ===================================================================== *)
(*  Synthesis                                                            *)
(* ===================================================================== *)

(** The three facts together:
      (a) the geometric-series identity (b−1)·(1+…+b^{n−1}) = b^n−1;
      (b) the fractions read as periodic expansions: 1/3=3/9, 1/11=9/99,
          1/7=142857/999999;
      (c) ROLE-LIMIT — √2 has no terminating base-10 expansion p/10^k. *)
Theorem base_expansion_synthesis :
  (forall (b : Z) (n : nat), ((b - 1) * gsum b n = bpow b n - 1)%Z)
  /\ (1 # 3 == 3 # 9 /\ 1 # 11 == 9 # 99 /\ 1 # 7 == 142857 # 999999)
  /\ (forall (p : Z) (k : nat),
        ~ ((inject_Z p / inject_Z (bpow 10 k)) * (inject_Z p / inject_Z (bpow 10 k)) == 2)).
Proof.
  split; [ exact geom_sum | ].
  split.
  - split; [ exact repeating_third | split; [ exact repeating_eleventh | exact repeating_seventh ] ].
  - exact sqrt2_no_finite_expansion.
Qed.
