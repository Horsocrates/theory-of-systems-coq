(** * BellTsirelson.v — Bell / CHSH over ℚ: a rational value above the classical bound
      (an Element); the Tsirelson value 2√2 is a role-limit (that it is the maximum: quoted).

    Elements: rational correlations (4/5, −44/125); the local bound 2; the rational
              CHSH violation 344/125; the 3-4-5 Pythagorean angle (L1 + P4)
    Roles:    the local-realistic bound (Element) vs the Tsirelson maximum 2√2
              (role-limit); the rational 3-4-5 config as the Element-side witness of
              genuine nonlocality
    Rules:    the CHSH functional E₀₀+E₀₁+E₁₀−E₁₁; the ±1 constraint (a²=1) ⟹
              classical CHSH² = 4; the quantum correlation = cos(angle); the
              Chebyshev identity cos3θ = 4cos³θ − 3cosθ; (2√2)² = 8

    What the file proves, read through the finitization boundary.
      · CLASSICAL VALUE.  For ±1 deterministic local strategies CHSH² = 4
        identically (the cross term b₀²−b₁² vanishes), so CHSH = 2 or -2: a rational
        Element.  Mixtures of strategies are not treated here.
      · THE VIOLATION IS RATIONAL.  With the 3-4-5 angle (cosθ = 4/5) the
        correlations 4/5, 4/5, 4/5, -44/125 give CHSH = 344/125 = 2.752 > 2.
        That a correlation is the cosine of an angle is taken from physics; no
        quantum state is defined in this file.
      · 2√2 IS A ROLE-LIMIT.  (2√2)² = 8, and no rational has the square 8
        (via no_rational_sqrt2).  That 2√2 is the largest quantum value
        (Tsirelson) is quoted, not proved here.

    The reading: to exceed 2, rational correlations are enough (an Element); √2 enters
    only with the value 2√2 (a role-limit).  The four angles used are θ, θ, θ, 3θ with
    cosθ = 4/5, and all four cosines are rational.  Whether the settings themselves
    can be described over ℚ, and the relation to Gisin's question on Pythagorean
    angles, are not examined in this file.

    So the statement is about numbers: 344/125 > 2, and 8 has no rational root.

    ============ E/R/R разбор ============
      Rules (L5): функционал CHSH; a²=1 ⟹ классич²=4; квантовая корреляция = cos;
                  Чебышёв cos3θ=4cos³θ−3cosθ; (2√2)²=8.
      Roles (L4): локально-реалистическая граница (Element) vs максимум Цирельсона
                  (role-limit); рациональное нарушение 3-4-5 = свидетель Element-стороны.
      Elements  : рациональные корреляции (4/5, −44/125), граница 2, нарушение 344/125.
    ДИАГНОСТИКА (P4): значение выше 2 получено рациональными корреляциями 4/5 и −44/125;
    2√2 = role-limit (рационального числа с квадратом 8 нет). Квантовое состояние
    в файле не определено; вывод о континууме — чтение, а не утверждение файла.

    STATUS: 6 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: June 2026
*)

From Stdlib Require Import QArith Qabs ZArith Lia Lqa.
From ToS Require Import analysis.Sqrt2Irrational.
Open Scope Q_scope.

(** The CHSH functional on four correlations. *)
Definition chsh (e00 e01 e10 e11 : Q) : Q := e00 + e01 + e10 - e11.

(* ===================================================================== *)
(*  Classical (local-realistic) bound: ±1 strategies give CHSH² = 4       *)
(* ===================================================================== *)

(** Over ℚ, x² = 1 forces x = ±1. *)
Lemma pm1 : forall x : Q, x * x == 1 -> x == 1 \/ x == -(1).
Proof.
  intros x H.
  assert (Hf : (x - 1) * (x + 1) == 0).
  { assert (Hr : (x - 1) * (x + 1) == x * x - 1) by ring.
    rewrite Hr, H. ring. }
  apply Qmult_integral in Hf. destruct Hf as [H1 | H2]; [ left | right ]; lra.
Qed.

(** For ±1 deterministic local outcomes, CHSH² = 4 exactly: CHSH = 2 or -2, a rational
    Element.  (Correlations Eᵢⱼ = aᵢ·bⱼ; mixtures of strategies are not treated.) *)
Theorem chsh_classical_sq : forall a0 a1 b0 b1 : Q,
  a0*a0 == 1 -> a1*a1 == 1 -> b0*b0 == 1 -> b1*b1 == 1 ->
  chsh (a0*b0) (a0*b1) (a1*b0) (a1*b1) * chsh (a0*b0) (a0*b1) (a1*b0) (a1*b1) == 4.
Proof.
  intros a0 a1 b0 b1 Ha0 Ha1 Hb0 Hb1.
  assert (Hid :
    chsh (a0*b0) (a0*b1) (a1*b0) (a1*b1) * chsh (a0*b0) (a0*b1) (a1*b0) (a1*b1)
    == 4 + (a0*a0 - 1) * ((b0+b1)*(b0+b1)) + (a1*a1 - 1) * ((b0-b1)*(b0-b1))
         + (b0*b0 - 1) * (2 + 2*a0*a1) + (b1*b1 - 1) * (2 - 2*a0*a1))
    by (unfold chsh; ring).
  rewrite Hid, Ha0, Ha1, Hb0, Hb1. ring.
Qed.

(* ===================================================================== *)
(*  Quantum: the 3-4-5 angle gives a RATIONAL violation 344/125 > 2       *)
(* ===================================================================== *)

(** The Chebyshev value cos 3θ = 4cos³θ − 3cosθ for the 3-4-5 angle (cosθ = 4/5)
    is the rational −44/125 — the fourth correlation of the violating config. *)
Theorem cos3theta_345 :
  4 * (4#5) * (4#5) * (4#5) - 3 * (4#5) == -(44#125).
Proof. vm_compute. reflexivity. Qed.

(** ★ Rational correlations beat the classical value.  The cosines of θ, θ, θ, 3θ for the
    3-4-5 angle are (4/5, 4/5, 4/5, −44/125), all in [-1, 1], and CHSH = 344/125 > 2.
    That a singlet pair has such correlations (up to renaming an outcome) is
    taken from physics. *)
Theorem chsh_rational_violation :
  chsh (4#5) (4#5) (4#5) (-(44#125)) == 344#125
  /\ 344#125 > 2
  /\ (-(1) <= 4#5 <= 1) /\ (-(1) <= -(44#125) <= 1).
Proof. repeat split; (vm_compute; reflexivity) || lra. Qed.

(* ===================================================================== *)
(*  Tsirelson: the maximal violation 2√2 is a role-limit                  *)
(* ===================================================================== *)

(** (2√2)² = 8, and no rational has the square 8 (via √2): the Tsirelson value
    is a role-limit, not a rational number; its maximality is not proved here. *)
Theorem tsirelson_role_limit : ~ (exists r : Q, r * r == 8).
Proof.
  intros [r Hr]. apply (no_rational_sqrt2 (r * (1#2))).
  assert (Hs : (r * (1#2)) * (r * (1#2)) == (r * r) * (1#4)) by ring.
  rewrite Hs, Hr. vm_compute. reflexivity.
Qed.

(* ===================================================================== *)
(*  Synthesis                                                             *)
(* ===================================================================== *)

(** Three facts in one statement: CHSH² = 4 for ±1 outcomes, rational correlations with
    CHSH = 344/125 > 2, and no rational number with the square 8 (the value 2√2
    is a role-limit). *)
Theorem bell_tsirelson_synthesis :
  (forall a0 a1 b0 b1 : Q,
     a0*a0 == 1 -> a1*a1 == 1 -> b0*b0 == 1 -> b1*b1 == 1 ->
     chsh (a0*b0) (a0*b1) (a1*b0) (a1*b1) * chsh (a0*b0) (a0*b1) (a1*b0) (a1*b1) == 4)
  /\ (chsh (4#5) (4#5) (4#5) (-(44#125)) == 344#125 /\ 344#125 > 2)
  /\ ~ (exists r : Q, r * r == 8).
Proof.
  split. exact chsh_classical_sq.
  split. split; [ vm_compute; reflexivity | lra ].
  exact tsirelson_role_limit.
Qed.
