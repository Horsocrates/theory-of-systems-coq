(** * DefiniteIndefinite.v — two binary quadratic forms compared: over the integers
      x²+y² is SELECTIVE (n ≡ 3 mod 4 is never a sum
      of two squares — a role-limit family), while over the rationals x²−y² is
      UNIVERSAL (it represents EVERY rational — always an Element).

    Elements: the representable n; the mod-4 residues; the witness ((n+1)/2,(n−1)/2)
              (L1 + P4)
    Roles:    the form x²+y² over ℤ = SELECTIVE (n ≡ 3 mod 4 = a role-limit family,
              no representation) vs the form x²−y² over ℚ = UNIVERSAL (represents
              every n, always an Element); two examples, not a rule about signatures
    Rules:    squares mod 4 ∈ {0,1}; a sum of two squares is never ≡ 3 mod 4 (the
              local obstruction); the indefinite form x²−y² = (x−y)(x+y) factors;
              the two forms differ in signature (+,+ vs +,−)

    THE POINT — two forms that behave differently, side by side.  This continues
    `SumTwoSquares.v`.  The form x²+y² over the integers is selective: squares
    mod 4 are 0 or 1, so a sum of two squares is ≡ 0, 1 or 2 mod 4 — NEVER 3
    (`sum_two_sq_mod4`).  Hence every n ≡ 3 mod 4 (3, 7, 11, 19, …) is NOT a sum of
    two integer squares (`n3mod4_not_sum`) — a whole role-limit family, the local
    (mod-4) obstruction.  By contrast the form x²−y² over the rationals is UNIVERSAL:
    for any rational n, take x=(n+1)/2, y=(n−1)/2, then x²−y² = n
    (`difference_universal`) — every rational is a difference of two rational squares,
    no exceptions, always an Element.  The form factors as (x−y)(x+y), so representing
    n is just factoring n.
    THE LIMITS OF THE COMPARISON (standard facts, not theorems of this file): the two
    statements are over different domains — over the integers x²−y² misses n ≡ 2 mod 4;
    and signature alone does not decide universality — the indefinite form x²−2y² does
    not represent 3 even over ℚ.  What makes x²−y² universal is the factorization into
    two rational linear factors.

    ============ E/R/R разбор ============
      Rules (L5): квадраты mod 4 ∈{0,1}; сумма двух квадратов mod 4 ≠3; x²−y²=(x−y)(x+y);
                  сигнатуры двух форм: (+,+) и (+,−).
      Roles (L4): x²+y² над ℤ = селективна (n≡3 mod4 = role-limit-семья) vs
                  x²−y² над ℚ = универсальна (каждое n, Element); два примера, не общее правило.
      Elements  : представимые n; mod-4-вычеты; свидетель (n+1)/2,(n−1)/2 (L1+P4).
    ДИАГНОСТИКА (P4): x²+y² над ℤ не представляет семью n≡3 mod4 (role-limit, локальная обструкция);
    x²−y² над ℚ представляет каждую дробь (всё Element, раскладывается на два множителя).
    Общего правила о сигнатуре нет: x²−2y² неопределённая, но 3 не представляет (не теорема файла).

    STATUS: 5 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: June 2026
*)

From Stdlib Require Import QArith Lia ZArith Lqa.

Open Scope Z_scope.

(* ================================================================= *)
(** ** The DEFINITE form x²+y² is selective: never ≡ 3 mod 4          *)
(* ================================================================= *)

Lemma sq_mod4 : forall n : Z, (n*n) mod 4 = 0 \/ (n*n) mod 4 = 1.
Proof.
  intro n. rewrite (Z.mul_mod n n 4) by lia.
  pose proof (Z.mod_pos_bound n 4 ltac:(lia)) as Hb.
  destruct (Z.eq_dec (n mod 4) 0) as [E | N0]. { rewrite E. left. reflexivity. }
  destruct (Z.eq_dec (n mod 4) 1) as [E | N1]. { rewrite E. right. reflexivity. }
  destruct (Z.eq_dec (n mod 4) 2) as [E | N2]. { rewrite E. left. reflexivity. }
  assert (E3 : n mod 4 = 3) by lia. rewrite E3. right. reflexivity.
Qed.

(** ★ A sum of two squares is never ≡ 3 mod 4 (the local obstruction). *)
Lemma sum_two_sq_mod4 : forall a b : Z, (a*a + b*b) mod 4 <> 3.
Proof.
  intros a b. rewrite (Z.add_mod (a*a) (b*b) 4) by lia.
  destruct (sq_mod4 a) as [Ha | Ha]; destruct (sq_mod4 b) as [Hb | Hb];
    rewrite Ha, Hb; discriminate.
Qed.

(** Hence every n ≡ 3 mod 4 (3, 7, 11, …) is NOT a sum of two integer squares — a
    whole role-limit family. *)
Theorem n3mod4_not_sum : forall n a b : Z, n mod 4 = 3 -> a*a + b*b <> n.
Proof.
  intros n a b Hn Heq. apply (sum_two_sq_mod4 a b). rewrite Heq. exact Hn.
Qed.

(* ================================================================= *)
(** ** The INDEFINITE form x²−y² is universal: it represents every n  *)
(* ================================================================= *)

Open Scope Q_scope.

(** ★ Every rational is a difference of two rational squares: x=(n+1)/2, y=(n−1)/2
    give x²−y²=n.  The indefinite form is UNIVERSAL — always an Element, no
    obstruction. *)
Theorem difference_universal : forall n : Q, exists x y : Q, x*x - y*y == n.
Proof.
  intro n. exists ((n+1)*(1#2)), ((n-1)*(1#2)). ring.
Qed.

(* ================================================================= *)
(** ** Synthesis                                                      *)
(* ================================================================= *)

(** The two forms side by side:
      (a) a sum of two squares is never ≡ 3 mod 4 (the definite form's local
          obstruction);
      (b) so every n ≡ 3 mod 4 is NOT a sum of two squares — x²+y² over ℤ is
          SELECTIVE (a role-limit family);
      (c) but every rational IS a difference of two rational squares — x²−y² over ℚ is
          UNIVERSAL (always an Element). *)
Theorem definite_indefinite_synthesis :
  (forall a b : Z, ((a*a + b*b) mod 4 <> 3)%Z)
  /\ (forall n a b : Z, (n mod 4 = 3)%Z -> (a*a + b*b <> n)%Z)
  /\ (forall n : Q, exists x y : Q, x*x - y*y == n).
Proof.
  split; [ exact sum_two_sq_mod4 | ].
  split; [ exact n3mod4_not_sum | exact difference_universal ].
Qed.
