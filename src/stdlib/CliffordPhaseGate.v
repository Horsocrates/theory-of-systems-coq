(** * CliffordPhaseGate.v — direction ① (second brick): S vs T, formally.
      The Clifford phase S is the rational point i and closes at order 4 (an
      Element); the 45° phase point of T has no rational coordinates (2a² = 1 has
      no rational solution) — a role-limit. REUSES the repo's √2 result.

    Elements: rational approximants of the 45° point — the Pell triangles
              (3,4,5),(20,21,29),(119,120,169),… (PythagoreanDensity.v)
    Roles:    S-gate phase = i (a process that CLOSES at order 4 → an Element);
              T-gate phase = the 45° point = the √2 R-process (never closes)
    Rules:    i⁴ = 1 (S terminates); the Pell recurrence t_{n+1}=1/(2+t_n) generates
              the T-process; `no_rational_sqrt2` ⟹ it never terminates in an Element

    ============ E/R/R разбор: фаза T — это ПРОЦЕСС, не «иррациональное число» =====
    Ключ (как в FeigenbaumERR.v (removed on 2027-01-01) / AperyConstantERR.v (removed on 2027-01-01)): иррациональное в ToS — это
    R-ПРОЦЕСС (полный E/R/R-объект), а НЕ только «Правило, запрещающее Элемент».
    «Иррационально ли оно» — НЕ-ВОПРОС в P4 (FeigenbaumERR): никакой рациональный
    объект НЕ ЕСТЬ точка 45° изначально; есть лишь последовательность приближений.
      Elements (L1): рациональные приближения — тройки Пелля (3,4,5)→(20,21,29)→
        (119,120,169)→… (PythagoreanDensity.v); и/или сходимости √2 (Ньютон/цепная
        дробь). Каждое — конкретный Q-Element.
      Rules (L5): порождающее правило — рекуррентность Пелля t_{n+1}=1/(2+t_n)
        (PythagoreanDensity.v); эквивалентно Ньютон x→(x+2/x)/2 или алгебраическое
        x²=2 (√2 алгебраично, IrrationalsClassification.v (removed on 2027-01-01)). Скорость — свойство
        Правила, не предела.
      Roles (L4): диагональ единичного квадрата; гипотенуза равнобедренного; фаза
        T-гейта; нормировка Адамара H/√2.
    ВЫВОД: точка 45° = T-фаза ЕСТЬ этот R-процесс Пелля. `no_rational_sqrt2` — НЕ
    «доказательство иррациональности», а доказательство, что процесс НЕ ЗАВЕРШАЕТСЯ
    Элементом (только-процесс) — это КОРРЕКТНЫЙ P4-статус, не дефект. Поэтому
    role-limit = НЕЗАВЕРШАЮЩИЙСЯ процесс (положительно), а не «Роль без Элемента».
    КОНТРАСТ: фаза S = i — рациональная точка, и её орбита замыкается на порядке 4 =
    Element. Гипотеза: граница Клиффорда = граница финитизации; здесь доказан только
    контраст двух точек: i рациональна, а точка 45° — role-limit (2a²=1 без решений в ℚ).
    ДИАГНОСТИКА (P4): не «T иррационален» (не-вопрос), а «T-фаза = незавершающийся
    R-процесс Пелля» (положительно); `no_rational_sqrt2` = не-завершаемость, не дефект.

    STATUS: 2 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: June 2026
*)

From Stdlib Require Import QArith Qabs ZArith Lia Lqa.
From ToS Require Import stdlib.PythagoreanTriples.
From ToS Require Import stdlib.FinitizationBoundary.
From ToS Require Import analysis.Sqrt2Irrational.
Open Scope Q_scope.

(* ===== The 45° point IS the non-terminating √2 process (reuses canonical √2) === *)

(** The 45° point (T-gate phase) read as a role-limit: its rational approximants are
    the Pell triangles (PythagoreanDensity.v), their Rule is the Pell recurrence.
    This lemma states one fact: no a∈ℚ has 2a²=1, so no approximant equals the
    point. The process itself is not in the statement.
    Derived from `no_rational_sqrt2`: 2a²=1 ⟹ (2a)²=2, impossible. *)
Lemma no_rational_45 : ~ exists a : Q, 2 * a * a == 1.
Proof.
  intros [a Ha].
  apply (no_rational_sqrt2 (2 * a)).
  assert (H : (2 * a) * (2 * a) == 2 * (2 * a * a)) by ring.
  rewrite H, Ha. ring.
Qed.

(* ===== The formal S vs T separation across the finitization boundary ==== *)

(** Clifford S (phase i, order 4): the orbit of the rational point i closes (an
    Element of the ℚ-finite core). The phase point of T (45°) has equal
    coordinates a with 2a² = 1, and no rational a does that: a role-limit. The
    contrast is about rational coordinates; as a rotation 45° also returns, at the
    eighth step (a known fact, not proved here). *)
Theorem clifford_S_vs_T :
  (* S-phase: i = (0,1) closes at order 4 → an Element *)
  (fst (cmul (cmul (cmul i_pt i_pt) i_pt) i_pt) == 1 /\
   snd (cmul (cmul (cmul i_pt i_pt) i_pt) i_pt) == 0)
  /\
  (* T-phase: no rational a with 2a² = 1, the 45° point is a role-limit *)
  (~ exists a : Q, 2 * a * a == 1).
Proof.
  split; [ exact quarter_turn_closes | exact no_rational_45 ].
Qed.
