(** * BitString.v — Bit-string layer over Binarity (F-13, Part II sync)

    Синхронизация репозитория с прозой II.4 («число как двоичный выбор»):
    слой ЗАПИСИ (Bit, BitString, длина = счёт бит) поверх Binarity.v, которого
    в коде не было (Side/L2/L3 были, bit-string — нет).

    ============ E/R/R разбор: бит и двоичная запись ============
      Rules (L5): раздельность Marked<>Unmarked и исчерпанность (чтение: L2 + L3) = бит
                  как двоичность (side_binarity: две леммы Binarity.v); добавление бита = S длины.
      Roles (L4): «сторона» Marked/Unmarked (одна позиция); «число = количество
                  бит» (bit_length) — роль-количество (ср. II.4).
      Elements  : биты и записи (BitString = list Bit), конечны (L1+P4).

    ДИАГНОСТИКА: число здесь — РОЛЬ (длина записи), не сам объект; бит — позиция
    из двух сторон (L2/L3), не «вещь». Запись конечна (P4). Связь с II.4: третий
    путь к ℕ (число = количество бит).

    STATUS: 7 Qed, 0 Admitted, 0 axioms (что держат формулы: итоговая заметка)
    Author: Horsocrates | Date: May 2026
*)

From Stdlib Require Import List Bool Lia.
Import ListNotations.
From ToS Require Import foundation.Binarity.

(* ===================================================================== *)
(*  Binarity as a single proposition (two lemmas of Binarity.v)           *)
(* ===================================================================== *)

Definition side_binarity : Prop :=
  Marked <> Unmarked /\ (forall s : Side, s = Marked \/ s = Unmarked).

Lemma side_is_binary : side_binarity.
Proof. split; [ exact L2_exclusive | exact L3_exhaustive ]. Qed.

(** The two sides, enumerated; exactly two. *)
Definition all_sides : list Side := [Marked; Unmarked].

Lemma all_sides_complete : forall s : Side, In s all_sides.
Proof. intros s. destruct (L3_exhaustive s) as [H|H]; subst; simpl; auto. Qed.

Lemma all_sides_length : length all_sides = 2%nat.
Proof. reflexivity. Qed.

(* ===================================================================== *)
(*  Bit-string layer: a number is a count of bits                         *)
(* ===================================================================== *)

Definition Bit := Side.
Definition BitString := list Bit.

Definition bit_length (bs : BitString) : nat := length bs.

Definition add_bit (b : Bit) (bs : BitString) : BitString := b :: bs.

Lemma add_bit_increments_length : forall b bs,
  bit_length (add_bit b bs) = S (bit_length bs).
Proof. reflexivity. Qed.

(** A one-bit string exists. *)
Definition one_bit : BitString := [Marked].

Lemma one_bit_length : bit_length one_bit = 1%nat.
Proof. reflexivity. Qed.

(** "число = количество бит": a nonempty bitstring has a positive count. *)
Definition positive_bit_count (bs : BitString) : Prop := (bit_length bs >= 1)%nat.

Lemma nonempty_positive_count : forall bs, bs <> [] -> positive_bit_count bs.
Proof.
  intros bs Hne. unfold positive_bit_count, bit_length.
  destruct bs as [|b bs']; [ contradiction | simpl; lia ].
Qed.

(** Induction principle for NONEMPTY bitstrings (base = single bit, step
    preserves nonemptiness). *)
Lemma nonempty_bitstring_ind :
  forall (P : BitString -> Prop),
    (forall b : Bit, P [b]) ->
    (forall b bs, bs <> [] -> P bs -> P (b :: bs)) ->
    forall bs, bs <> [] -> P bs.
Proof.
  intros P Hbase Hstep bs.
  induction bs as [|b bs' IH]; intros Hne.
  - contradiction.
  - destruct bs' as [|b2 bs''].
    + apply Hbase.
    + apply Hstep; [ discriminate | apply IH; discriminate ].
Qed.

(* ===================================================================== *)
(*  Что держат формулы файла (итоговая заметка)                          *)
(* ===================================================================== *)

(** (Аудит foundation, второе чтение, шаг 53, декабрь 2026.)
    1. Двоичность.  side_binarity — конъюнкция двух лемм файла Binarity.v: конструкторы Marked и
       Unmarked различны (L2_exclusive), третьего конструктора нет (L3_exhaustive).  Обе леммы
       читают объявление типа Side с двумя конструкторами; Binarity.v говорит это сам.  Имена
       L2 и L3 — чтение: законы Логики в формулы не входят.
    2. all_sides — список двух сторон: он полон (all_sides_complete) и имеет длину 2
       (all_sides_length).  Что сторон ровно две при любом полном списке без повторов, доказано
       в соседнем BitStringCount.v (side_count_exactly_two).
    3. Запись.  Bit — другое имя типа Side, BitString — список битов, bit_length — длина
       списка, add_bit — приписывание в начало.  add_bit_increments_length и one_bit_length
       читают определение длины списка.
    4. Число как количество бит.  positive_bit_count bs — длина не меньше 1;
       nonempty_positive_count: у непустой записи она такова.  nonempty_bitstring_ind — индукция
       по непустым записям.  Обратное направление, счёт записей длины K (их two_pow K) и связь
       с индукцией по натуральным числам доказаны в BitStringCount.v.
    5. В формулы файла не входят: законы L2, L3, L5, роль, число как роль, P4.  Это чтение
       шапки; формулы — о списках над типом с двумя конструкторами.
    ЦЕНА: все 7 утверждений замкнуты в глобальном контексте, без аксиом. *)
