(** * FibonacciWord.v — the Fibonacci words S_{n+1}=S_n S_{n−1} over two letters (known as the
      1D quasicrystal).  The finite stages S_n are Element-side (lengths |S_n|=F_{n+1} and a-counts
      #a(S_n)=F_n are Fibonacci integers), while the golden ratio φ, tied to the letter
      frequency, is a role-limit: no rational equals it.  The limit of the frequency, the
      aperiodicity and the link with 5-fold symmetry (④) are readings, not theorems here.

    Elements: the finite Fibonacci words S_n; the lengths 1,1,2,3,5,8 and a-counts 0,1,1,2,3
              (Fibonacci integers) (L1 + P4)
    Roles:    Element side = the finite stages S_n (finite, computable; Fibonacci lengths and
              counts); role-limit = the golden ratio φ (irrational); intended: the frequency
              of the infinite word, which is not formalized in this file
    Rules:    the recursion S_{n+1}=S_n S_{n−1} (concatenation); |S_n|=F_{n+1};
              #a(S_n)=F_n; intended: #a/|S|=F_n/F_{n+1}→1/φ (not proved)

    THE POINT — each finite Fibonacci word is computable, and the golden ratio is not a rational.
    The word S_n (over {a,b}) is built
    by concatenation S_{n+1}=S_n S_{n−1}, so |S_n| obeys the Fibonacci recurrence
    (`fibword_length_rec`) — the lengths are 1,1,2,3,5,8 (`fibword_lengths`) and the a-counts
    are 0,1,1,2,3 (`fibword_counts`), Fibonacci integers (Element side: each finite stage is
    computable).  No rational satisfies q²=q+1 (`golden_frequency_role_limit`): φ is a
    role-limit.
    KNOWN FACTS, NOT PROVED HERE: the a-frequency #a/|S| = F_n/F_{n+1} tends to 1/φ; the
    infinite word is aperiodic; it models a 1D quasicrystal.  The crystallographic restriction
    (④: a periodic crystal has no 5-fold symmetry) is in CrystallographicRestriction.v; the
    link between the two is a reading.  The same φ as in GoldenFibonacci.

    ============ E/R/R разбор ============
      Rules (L5): приписывание S_{n+1}=S_n S_{n−1}; длины |S_n|=F_{n+1}; #a(S_n)=F_n; замысел: φ из
                  частоты #a/|S|=F_n/F_{n+1}→1/φ (предел не доказан).
      Roles (L4): Element = конечные слова S_n (конечны, вычислимы; Фибоначчи-длины/счёты); role-limit =
                  золотое сечение φ (не дробь); бесконечное слово в файле не определено.
      Elements  : конечные слова; длины 1,1,2,3,5,8; счёты 0,1,1,2,3 (целые Фибоначчи; L1+P4).
    ДИАГНОСТИКА (P4): конечные слова = Element; φ = role-limit (дроби с q²=q+1 нет). Известное чтение:
    слово Фибоначчи — модель 1D-квазикристалла; непериодичность, предел частоты и связь с ④
    (запрет 5-кратной симметрии для периодических) здесь не доказаны. То же φ, что в GoldenFibonacci.

    STATUS: 8 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: June 2026
*)

From Stdlib Require Import List ZArith Lia QArith.
From ToS Require Import stdlib.GoldenFibonacci.

Open Scope nat_scope.

(* ===================================================================== *)
(*  The Fibonacci word: S_0=b, S_1=a, S_{n+1}=S_n S_{n−1}                  *)
(* ===================================================================== *)

Fixpoint fibword (n : nat) : list bool :=
  match n with
  | O => false :: nil          (* S_0 = b *)
  | S O => true :: nil          (* S_1 = a *)
  | S (S m as k) => fibword k ++ fibword m
  end.

Lemma fibword_SS : forall m, fibword (S (S m)) = fibword (S m) ++ fibword m.
Proof. reflexivity. Qed.

(* ===================================================================== *)
(*  Lengths obey the Fibonacci recurrence (the quasicrystal's structure)  *)
(* ===================================================================== *)

(** ★ The lengths obey the Fibonacci recurrence |S_{n+1}| = |S_n| + |S_{n−1}|. *)
Lemma fibword_length_rec : forall m,
  length (fibword (S (S m))) = length (fibword (S m)) + length (fibword m).
Proof. intro m. rewrite fibword_SS, length_app. reflexivity. Qed.

(** The lengths are the Fibonacci numbers 1,1,2,3,5,8 (= F_{n+1}). *)
Lemma fibword_lengths :
  length (fibword 0) = 1 /\ length (fibword 1) = 1 /\ length (fibword 2) = 2
  /\ length (fibword 3) = 3 /\ length (fibword 4) = 5 /\ length (fibword 5) = 8.
Proof. repeat split; reflexivity. Qed.

(* ===================================================================== *)
(*  a-letter counts also obey the Fibonacci recurrence                    *)
(* ===================================================================== *)

(** Count the a's (true) in a word. *)
Fixpoint counta (l : list bool) : nat :=
  match l with nil => 0 | true :: t => S (counta t) | false :: t => counta t end.

Lemma counta_app : forall l1 l2, counta (l1 ++ l2) = counta l1 + counta l2.
Proof.
  induction l1 as [| x l1 IH]; intro l2; simpl.
  - reflexivity.
  - destruct x; rewrite IH; reflexivity.
Qed.

(** ★ The a-counts obey the Fibonacci recurrence #a(S_{n+1}) = #a(S_n) + #a(S_{n−1}). *)
Lemma fibword_counta_rec : forall m,
  counta (fibword (S (S m))) = counta (fibword (S m)) + counta (fibword m).
Proof. intro m. rewrite fibword_SS, counta_app. reflexivity. Qed.

(** The a-counts are the Fibonacci numbers 0,1,1,2,3 (= F_n). *)
Lemma fibword_counts :
  counta (fibword 0) = 0 /\ counta (fibword 1) = 1 /\ counta (fibword 2) = 1
  /\ counta (fibword 3) = 2 /\ counta (fibword 4) = 3.
Proof. repeat split; reflexivity. Qed.

(* ===================================================================== *)
(*  Role-limit: the golden ratio φ is irrational                         *)
(* ===================================================================== *)

(** ★ φ is irrational: no rational satisfies q²=q+1
    (`no_rational_golden`).  The known limit #a/|S| = F_n/F_{n+1} → 1/φ is not proved here;
    it is the reason why φ is recalled in this file. *)
Theorem golden_frequency_role_limit : ~ (exists q : Q, (q * q == q + 1)%Q).
Proof. exact no_rational_golden. Qed.

(* ===================================================================== *)
(*  Synthesis                                                            *)
(* ===================================================================== *)

(** The Fibonacci word (1D quasicrystal), split by the finitization boundary:
      (a) the lengths obey the Fibonacci recurrence (Element: finite Fibonacci stages);
      (b) the lengths are 1,1,2,3,5,8;
      (c) the a-counts obey the Fibonacci recurrence (and are 0,1,1,2,3);
      (d) ROLE-LIMIT — the golden ratio φ is irrational. *)
Theorem fibonacci_word_synthesis :
  (forall m, length (fibword (S (S m))) = length (fibword (S m)) + length (fibword m))
  /\ (length (fibword 4) = 5 /\ length (fibword 5) = 8)
  /\ (forall m, counta (fibword (S (S m))) = counta (fibword (S m)) + counta (fibword m))
  /\ (counta (fibword 4) = 3)
  /\ ~ (exists q : Q, (q * q == q + 1)%Q).
Proof.
  split; [ exact fibword_length_rec | ].
  split; [ split; reflexivity | ].
  split; [ exact fibword_counta_rec | ].
  split; [ reflexivity | exact golden_frequency_role_limit ].
Qed.
