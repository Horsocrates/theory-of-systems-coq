# Шаг 17 аудита foundation: «Непротиворечие» — потенциал, полюса и путь к SU(N) (`RoleToSUNGrounding.v`)

**Внесено 08.12.2026.** Слово автора: «Все А - вноси» — 136-а (слова и раздел формул). Файл перенесён из
собранного черновика дословно: 31 утверждение, все без аксиом; в строке рамки нового раздела дата — 08.12.2026.
Подпись сайта не меняется. Под карточкой H75 свода поставлена заметка «Сверка (08.12.2026)».

Первый файл пункта 5 очереди. Вопрос 136; до слова автора ничего не вносится. Оба варианта «стало» собраны
компилятором вне хранилища (`C:/Users/abary/tos-audit-build/_fnd/scratch/s17/a` и `…/s17/b`), все утверждения
без аксиом; концы строк LF. После слова файл переносится оттуда как есть.

Том на файл не ссылается, ни один файл его не импортирует (проверено). Прежние формулы не меняются ни в одном
варианте: меняются слова (47 строк, строка в строку), новое дописано в конец. Прежние 261 строка остаются на
своих номерах.

## Главное: что говорят слова и что держат формулы

Мысль файла — Ваша поправка: суперпозиция есть потенциальность (роль-предел), а не «оба полюса сразу»;
Непротиворечие относится к актуализованному и выполняется. Эта мысль и её слова (строки 12–23 шапки) остаются
как есть. Расхождения — в словах о том, сколько из пути к группе SU(N) «выведено».

Что найдено чтением (таблица `03`, группа B; шесть находок: две существенные, три умеренные, одна мелкая):

- **«Показатель Борна 2 выведен: единственный вращательный инвариант».** Формулы держат три вещи: всякое
  вращение сохраняет сумму квадратов амплитуд; верно неравенство 1 < 3/5 + 4/5; в таблице `status` у строки
  `BornWeight` записано слово `Derived`. Единственность показателя не утверждается: в неравенстве нет ни
  вращения, ни показателя.
- **«Статусы требований».** Таблица `status` записана рукой. Теоремы `linearity_is_potentiality_not_posit` и
  `no_antilaw_posit` читают её метки: «в таблице нет слова Posit» верно потому, что его туда не вписали.
- **«det = 1 выведено».** Определителя в файле нет. `phase_preserves_dist` — смена знака обеих амплитуд сохраняет
  сумму квадратов. Перестановка ролей `swap` тоже её сохраняет, а её определитель равен −1.
- **«Вывод role→SU(N)».** В файле две роли и рациональные амплитуды. Числа N, комплексных амплитуд, группы и
  самой SU(N) в формулах нет.
- **Файл расходится сам с собой.** Строки 3, 212–213, 242–244: вес Борна — «один честный открытый остаток».
  Строки 25–26, 37–40, 50–51, 217–219: «открытого остатка нет», показатель «выведен». Соседний файл
  `BornRuleDescent.v` записывает третье: выбор нормы — вход (`NormChoice = PositedInput`).
- **Три утверждения о потенциале и полюсах** (`L2_holds_on_actualized`, `superposition_is_potential_not_both`,
  `resolution_actualizes`) верны сразу по определениям: они записывают, как положены слова «в потенциале» и
  «актуализован». Запись акта `Distinction` файл не импортирует.
- **Имена.** `one_norm_broken_by_rotation` — неравенство 1 < 3/5 + 4/5; `interference_cancels` — «есть два
  ненулевых рациональных числа с нулевой суммой».

Так как том на файл не ссылается, здесь можно не только привести слова к формулам, но и записать обещанное
формулами. Отсюда два варианта.

- **Вариант А (мой совет): слова и раздел формул.** В конец файла встаёт раздел из 17 утверждений (всего в
  файле станет 31, все без аксиом). Три его итога простыми словами:
  1. *Показатель.* Вес состояния (a, b) с показателем p — это |a|^p + |b|^p. Доказано: при натуральном p ≥ 1
     вес сохраняется всеми вращениями ровно при p = 2. Свидетель: вращение (3/5, 4/5) переводит полюс (1, 0) в
     (3/5, 4/5); вес при p = 1 становится 7/5, при p = 2 остаётся 1, при p = 3 и дальше становится меньше 1.
     Тем самым «двойка — единственный показатель» получает формулу. Что вес обязан сохраняться вращениями —
     вход (так записано в `BornRuleDescent.v`); что вес есть вероятность — горизонт.
  2. *Определитель.* Доказано: у всякого преобразования, сохраняющего сумму квадратов, квадрат определителя
     равен 1, то есть определитель равен +1 или −1. Оба знака встречаются: у вращений +1, у перестановки ролей
     −1. У смены знака обеих амплитуд определитель +1. Значит, в этой модели условие det = 1 — дополнительный
     отбор. Чтение «общая фаза выносится из U(N), остаётся SU(N)» относится к комплексным амплитудам — горизонт.
  3. *Интерференция в терминах модели.* Доказано: сумма двух состояний в потенциале, (1, 1) и (1, −1), есть
     актуализованный полюс (амплитуды второго полюса сокращаются); при неотрицательных амплитудах сумма двух
     состояний в потенциале остаётся в потенциале. Сложение состояний — моё добавление к модели файла.
- **Вариант Б: только слова.** Формулы прежние (14 утверждений). Там, где слова обещали больше, сказано: «в этом
  файле не утверждается».

В обоих вариантах: таблица `status` названа записанной рукой, её метки — чтением текста, и метки не меняются;
слова «открытый остаток» и «открытого остатка нет» заменены одним: что доказано, что вход, что горизонт; путь
к SU(N) назван горизонтом (слово «горизонт» — из Вашего слова от 11.11.2026 о невыведенном).

По сверке на 07.12.2026 утверждения о единственности показателя с переменным p в слое `src/foundation` не
найдено: `BornRuleDescent.only_square_conserved` держит те же две части (форма сохраняется; 1 < 3/5 + 4/5).

## Вопрос 136. `RoleToSUNGrounding.v`: какой вариант вносить

- **136-а (совет)** — вариант А: слова и раздел формул (места 1–9 ниже).
- **136-б** — вариант Б: только слова (места 1–7 и итоговая заметка варианта Б; места 8 нет).

Ниже — полное «было — стало». Где варианты расходятся, показаны оба «стало».

### Место 1. Шапка (строки 1, 3, 7, 9)

Было:

```coq
(** * RoleToSUNGrounding.v — deriving role→SU(N): how far distinction reaches (CORRECTED ontology).
       quantum content relocates to INTERFERENCE (signed/complex weight), with Born's |·|² left Open.
    Rules:    unitarity = preserve dist_form (DERIVED); L2 preserved on the ACTUALIZED level;
    STATUS:   14 Qed, 0 Admitted, 0 new axioms
```

Стало (вариант А):

```coq
(** * RoleToSUNGrounding.v — two roles, rational amplitudes: potential and poles (the way to SU(N): the text).
       quantum content relocates to INTERFERENCE (signed weight).  What is proved: the closing note.
    Rules:    swap, rotations and the sign flip preserve dist_form; L2 holds on the ACTUALIZED level;
    STATUS:   31 Qed, 0 Admitted, 0 axioms
```

В варианте Б строка 9 иная (остальные те же):

```coq
    STATUS:   14 Qed, 0 Admitted, 0 axioms
```

Строки 12–23 шапки («THE CORRECTION», начало «CONSEQUENCE») остаются.

### Место 2. Шапка, конец «CONSEQUENCE» (строки 24–26)

Было:

```coq
    The signed/complex weight is role-limit-grounded (the Z_4 Element i, its closure the phase); and the
    quadratic Born weight |·|² is DERIVED — the unique rotation invariant (born_exponent_is_derived;
    BornRuleDescent.square_preserved), NOT an open residual.
```

Стало (вариант А):

```coq
    The amplitudes of this file are rational and signed; complex amplitudes (the Z_4 Element i, the
    phase) are the reading of the text.  Among the weights |a|^p + |b|^p with a natural p >= 1 the
    rotations preserve only p = 2 (rotation_invariant_exponent_is_two); the invariance is an input.
```

Стало (вариант Б):

```coq
    The amplitudes of this file are rational and signed; complex amplitudes (the Z_4 Element i, the
    phase) are the reading of the text.  On the weight |·|² the file proves: rotations preserve the
    square form, and 1 < 3/5 + 4/5.  That 2 is the only such exponent is not stated in this file.
```

### Место 3. Шапка, «LEDGER» (строки 28–40)

Было:

```coq
    LEDGER (corrected, Born closed):
      Unitarity   — DERIVED   (preserve distinguishability — swap_/rot_preserves_dist).
      SpecialDet  — DERIVED   (factor the reflexive global phase — phase_preserves_dist).
      BornWeight  — DERIVED   (the SQUARE is the unique rotation invariant — born_exponent_is_derived,
                    BornRuleDescent; given interference, p=2 is forced — closed, not Open).
      Continuity  — ROLE-LIMIT (closure of the rational rotations; the continuum, P4).
      Linearity   — ROLE-LIMIT (POTENTIALITY — the potential mode of distinction) — NOT a posit.
    Net: role→SU(N) reduces to the theory's OWN foundational footing (the role-limit / continuous side
    of the Element/role-limit boundary + the 2 axioms) + ENTIRELY derived structure (unitarity, det=1,
    AND the Born exponent 2).  There is NO new SM-specific anti-law posit and NO open residual: the one
    input is "be on the role-limit side" (interference/continuity/potentiality).  The earlier
    "superposition = relaxed L2" reading is withdrawn (potentiality nuance); the Born weight is closed
    (BornRuleDescent).
```

Стало (вариант А):

```coq
    LEDGER (the table `status` is written by hand; what is proved for each row):
      Unitarity   — swap, every rotation and the sign flip preserve dist_form (swap_/rot_/phase_
                    preserves_dist).  That a symmetry has to preserve it is the reading of the text.
      SpecialDet  — a matrix that preserves dist_form has det·det = 1 (form_preserving_det_square);
                    both signs occur: rotations +1, swap −1.  Here det = 1 is a further selection.
      BornWeight  — for a natural p >= 1 the weight |a|^p + |b|^p is preserved by every rotation
                    exactly when p = 2 (rotation_invariant_exponent_is_two).  That the weight has to
                    be rotation-invariant is an input (BornRuleDescent: NormChoice = PositedInput).
      Continuity  — ROLE-LIMIT in the text; this file has no formula about closure or continuity.
      Linearity   — ROLE-LIMIT (POTENTIALITY — the potential mode of distinction) — NOT a posit.
    Net: the file has two roles and rational amplitudes: the rational rotations of the plane, the
    swap and the sign flip.  N roles, complex amplitudes, the weight as a probability and the group
    SU(N) are the horizon.  The earlier "superposition = relaxed L2" reading is withdrawn.
```

В варианте Б строки о `SpecialDet` и `BornWeight` (31–35) иные, остальные те же:

```coq
      SpecialDet  — the file has no determinant.  swap (determinant −1) preserves dist_form too, so
                    the preservation of the form does not single out det = 1.
      BornWeight  — proved: rotations preserve the square form; 1 < 3/5 + 4/5.  That 2 is the only
                    such exponent is not stated here.  That the weight has to be rotation-invariant
                    is an input (BornRuleDescent: NormChoice = PositedInput).
```

### Место 4. Шапка, разбор (строки 49–51)

Было:

```coq
      содержание — интерференция (role-limit через Z_4); борновский показатель 2 ВЫВЕДЕН (единственный вращательный
      инвариант — born_exponent_is_derived/BornRuleDescent). Единственный вход — сторона role-limit; БЕЗ открытого
      остатка. role→SU(N) = выведенное + фундамент теории. Уровень: `синтез+наблюдение`. *)
```

Стало (вариант А):

```coq
      содержание — интерференция знаковых весов. Показатель 2: при натуральном p >= 1 вес |a|^p + |b|^p
      сохраняется всеми вращениями ровно при p = 2 (rotation_invariant_exponent_is_two); инвариантность веса
      при вращениях — вход (BornRuleDescent). SU(N) — горизонт. Уровень: `синтез+наблюдение`. *)
```

Стало (вариант Б):

```coq
      содержание — интерференция знаковых весов. О показателе 2 доказано: вращения сохраняют квадратичную
      форму, и 1 < 3/5 + 4/5; единственность показателя здесь не утверждается; инвариантность веса при
      вращениях — вход (BornRuleDescent). SU(N) — горизонт. Уровень: `синтез+наблюдение`. *)
```

Строки 42–48 разбора остаются.

### Место 5. Слова над теоремами (строки 144, 156–159, 163, 175)

Было:

```coq
(** ★ UNITARITY DERIVED: any rotation preserving c²+s²=1 preserves the distinguishability form. *)
(** ★ The 1-norm is BROKEN by a rotation (the (3,4,5) image of (1,0) has 1-norm 7/5 > 1).  So among the
    p-norms ONLY p=2 survives the rotation — the exponent 2 (the Born weight) is the UNIQUE rotation
    invariant: DERIVED, not an Open residual.  Full descent: BornRuleDescent.square_preserved /
    only_square_conserved. *)
(** ★ det=1 DERIVED: the global phase (reflexive self-distinction) preserves everything observable. *)
(** ★ INTERFERENCE: signed/complex amplitudes can CANCEL — two nonzero contributions sum to zero. *)
```

Стало (вариант А):

```coq
(** ★ Every rotation (c·c + s·s = 1) preserves the distinguishability form. *)
(** ★ The formula below is the inequality 1 < |3/5| + |4/5|.  The rotation rot (3/5) (4/5) takes the
    pole (1, 0) to (3/5, 4/5): the sum of the absolute values grows from 1 to 7/5.  That for a natural
    p >= 1 only the exponent 2 is preserved by every rotation: rotation_invariant_exponent_is_two
    (end of the file).  Cf. BornRuleDescent.square_preserved / only_square_conserved. *)
(** ★ The sign flip of both amplitudes (the global phase −1) preserves the distinguishability form. *)
(** ★ INTERFERENCE: signed amplitudes can CANCEL (the formula: two nonzero rationals with zero sum). *)
```

В варианте Б строки 157–159 иные:

```coq
    pole (1, 0) to (3/5, 4/5): the sum of the absolute values grows from 1 to 7/5.  That 2 is the only
    exponent preserved by the rotations is not stated in this file.
    Cf. BornRuleDescent.square_preserved / only_square_conserved. *)
```

### Место 6. Таблица `status` и слова при ней (строки 189, 200–203, 207, 211–213, 217–219)

Было:

```coq
(*  THE LEDGER: 5 requirements of SU(N), corrected statuses           *)
  | SpecialDet => Derived     (* factor the reflexive global phase *)
  | BornWeight => Derived     (* the SQUARE is the unique rotation invariant (born_exponent_is_derived;
                                 full descent BornRuleDescent.square_preserved) — closed, not Open *)
  | Continuity => RoleLimit   (* Lie group = process-closure of rational rotations (P4) *)
(** ★ THE CORRECTION, in the ledger: Linearity/superposition is POTENTIALITY (role-limit). *)
(** ★ No requirement is an anti-law POSIT: the ¬L2 reading is gone.  What remains is the theory's own
    foundational footing (potentiality/role-limit + the 2 axioms) plus ONE honest Open residual
    (the Born weight).  Honest: this neither fakes a derivation nor invents a posit. *)
(** ★ THE BORN WEIGHT CLOSES: the exponent 2 is DERIVED — the rotation preserves the 2-norm
    (rot_preserves_dist) but BREAKS the 1-norm (one_norm_broken_by_rotation), so p=2 is the unique
    rotation invariant.  Given interference, the Born weight is forced — not Open.  The single
```

Стало (вариант А):

```coq
(*  THE LEDGER: a table of five requirements, written by hand         *)
  | SpecialDet => Derived     (* the reading of the text; proved here: det·det = 1, both signs occur *)
  | BornWeight => Derived     (* for a natural p >= 1 only p = 2 is rotation-invariant
                                 (rotation_invariant_exponent_is_two); the invariance is an input *)
  | Continuity => RoleLimit   (* the reading of the text: closure of the rational rotations (P4) *)
(** ★ THE CORRECTION, as a row of the table (true by the definition of status): Linearity = RoleLimit. *)
(** ★ No row of the table carries the label Posit (the table is written by hand: this reads the table).
    The statements about the model are L2_holds_on_actualized and superposition_is_potential_not_both:
    a superposition is not "both poles", so the ¬L2 reading is gone. *)
(** ★ THE BORN WEIGHT, what this theorem holds: every rotation preserves the square form
    (rot_preserves_dist); 1 < 3/5 + 4/5; the row BornWeight carries the label Derived.  That only
    p = 2 is rotation-invariant: rotation_invariant_exponent_is_two (end of the file).  The single
```

В варианте Б строки 200–202 и 218–219 иные:

```coq
  | SpecialDet => Derived     (* the reading of the text; the file has no determinant *)
  | BornWeight => Derived     (* proved: rotations preserve the square form; 1 < 3/5 + 4/5;
                                 the label is the reading of the text (see the closing note) *)
    (rot_preserves_dist); 1 < 3/5 + 4/5; the row BornWeight carries the label Derived.  That 2 is
    the only rotation-invariant exponent is not stated in this file.  The single
```

Метки таблицы (`Derived`, `RoleLimit`) и строки 220–222 («remaining INPUT is…») остаются.

### Место 7. Слова над итоговой теоремой (строки 237, 240, 242–244)

Было:

```coq
(** The corrected attempt:
      DERIVED: the distinction-preserving (unitary) symmetry and the reflexive phase;
      no anti-law posit — Linearity = potentiality (role-limit), Born weight Open.
    So role→SU(N) is reduced to the theory's own footing + derived structure, with one Open residual
    (Born), and NO new logic-violating posit. *)
```

Стало (оба варианта):

```coq
(** The corrected attempt, as the conjunction below holds it:
      PROVED: swap and the sign flip preserve the distinguishability form;
      two readings of the hand-written table: Linearity = RoleLimit, no row carries Posit.
    The Born weight, the determinant and the way to SU(N): the closing note says what is proved,
    what is an input and what is the horizon. *)
```

Сама теорема `role_to_SUN_attempt` не меняется.

### Место 8 (только вариант А). Новый раздел «WHAT THE WORDS PROMISE, AS FORMULAS» — после строки 261

Определения и главные утверждения раздела (доказательства — в черновике; всё собрано компилятором):

```coq
Fixpoint qpow (q : Q) (n : nat) : Q :=
  match n with
  | O => 1
  | S k => q * qpow q k
  end.

Definition pow_weight (p : nat) (s : RoleState) : Q :=
  qpow (Qabs (amp_plus s)) p + qpow (Qabs (amp_minus s)) p.

Theorem square_weight_preserved : forall c sn x y,
  c*c + sn*sn == 1 ->
  pow_weight 2 (apply2 (rot c sn) (x, y)) == pow_weight 2 (x, y).

Theorem only_exponent_two_preserved :
  forall p : nat, (1 <= p)%nat ->
    (pow_weight p (apply2 (rot (3#5) (4#5)) (1, 0)) == pow_weight p (1, 0) <-> p = 2%nat).

Theorem rotation_invariant_exponent_is_two :
  forall p : nat, (1 <= p)%nat ->
    ((forall c sn x y, c*c + sn*sn == 1 ->
        pow_weight p (apply2 (rot c sn) (x, y)) == pow_weight p (x, y)) <-> p = 2%nat).

Definition det2 (m : (Q*Q)*(Q*Q)) : Q :=
  fst (fst m) * snd (snd m) - snd (fst m) * fst (snd m).

Theorem form_preserving_det_square :
  forall m : (Q*Q)*(Q*Q),
    (forall s, dist_form (apply2 m s) == dist_form s) -> det2 m * det2 m == 1.

Theorem form_preservers_have_both_det_signs :
  (forall c sn, c*c + sn*sn == 1 ->
     (forall x y, dist_form (apply2 (rot c sn) (x, y)) == dist_form (x, y))
     /\ det2 (rot c sn) == 1)
  /\ ((forall s, dist_form (apply2 swap s) == dist_form s) /\ det2 swap == -(1))
  /\ ((forall s, dist_form (apply2 global_phase s) == dist_form s) /\ det2 global_phase == 1).

Definition add_states (s t : RoleState) : RoleState :=
  (amp_plus s + amp_plus t, amp_minus s + amp_minus t).

Theorem signed_potentials_sum_to_a_pole :
  in_potential (1, 1) /\ in_potential (1, -(1))
  /\ actual_positive (add_states (1, 1) (1, -(1))).

Definition nonneg_state (s : RoleState) : Prop := 0 <= amp_plus s /\ 0 <= amp_minus s.

Theorem nonneg_potentials_stay_potential :
  forall s t, nonneg_state s -> nonneg_state t -> in_potential s -> in_potential t ->
    in_potential (add_states s t).
```

Вспомогательные леммы раздела: `qpow_comp`, `qpow_pos`, `pow_weight_two` (вес с показателем 2 есть `dist_form`),
`pow_weight_rotated_pole`, `pow_weight_pole`, `rotated_pole_weight_decreases`, `rotated_pole_weight_below_one`,
`rot_det_one`, `swap_det_minus_one`, `global_phase_det_one`. Всего в разделе 17 утверждений.

### Место 9. Итоговая заметка — в самом конце файла

Вариант А:

```coq

(** 1. THE MODEL.  A state is a pair of rational amplitudes over two roles.  "Actualized pole": one
       amplitude is nonzero and the other is zero; "in potential": both are nonzero.  With these
       definitions L2_holds_on_actualized, superposition_is_potential_not_both and
       resolution_actualizes follow from the definitions at once: they record how the words
       "potential" and "actualized" are set down, and that, so set down, a superposition is not a
       state with both poles actualized.  The record Distinction of the project
       (foundation/Distinction.v) is not imported by this file.

    2. THE SQUARE FORM AND THE EXPONENT.  swap, every rotation with c·c + s·s = 1 and the sign flip
       preserve dist_form.  one_norm_broken_by_rotation is the inequality 1 < 3/5 + 4/5.  The
       statement about the exponent is rotation_invariant_exponent_is_two: for a natural p >= 1
       the weight |a|^p + |b|^p is preserved by every rotation exactly when p = 2 (the witness for
       p <> 2 is the rotation rot (3/5) (4/5) on the pole (1, 0): only_exponent_two_preserved).
       For p = 0 the weight is the constant 2.  Exponents that are not natural numbers are outside
       the statement.  Not derived: that the weight has to be invariant under the rotations (an
       input; BornRuleDescent: NormChoice = PositedInput) and that the weight is a probability
       (the horizon).

    3. THE DETERMINANT.  A matrix that preserves dist_form on every state has det·det = 1
       (form_preserving_det_square).  Both signs occur: the rotations have det = 1, swap has
       det = −1 (form_preservers_have_both_det_signs).  The sign flip (global_phase) has det = 1,
       so phase_preserves_dist says nothing about the determinant.  In this model det = 1 is a
       further selection.  The reading "the global phase is factored out of U(N), SU(N) remains"
       concerns complex amplitudes: the horizon.

    4. INTERFERENCE.  interference_cancels: there are two nonzero rationals with zero sum.  In the
       terms of the model: the sum of two states in potential, (1, 1) and (1, −1), is an actualized
       pole (signed_potentials_sum_to_a_pole); with non-negative amplitudes the sum of two states
       in potential stays in potential (nonneg_potentials_stay_potential).

    5. THE TABLE status is written by hand: its labels are the readings of the text.
       linearity_is_potentiality_not_posit and no_antilaw_posit read the labels; the third conjunct
       of born_exponent_is_derived reads the label of the row BornWeight.  What is proved for the
       rows is in items 2-4; for the row Continuity this file has no formula.

    6. THE WAY TO SU(N).  The file has two roles and rational amplitudes: its transformations are
       the rational rotations of the plane, the swap and the sign flip.  N roles, complex
       amplitudes, the group structure and SU(N) itself are the horizon.

    PRICE (Print Assumptions): every statement of the file is closed (no axioms). *)
```

В варианте Б пункты 1, 5, 6 и строка о цене те же, пункты 2–4 иные:

```coq
    2. THE SQUARE FORM AND THE EXPONENT.  swap, every rotation with c·c + s·s = 1 and the sign flip
       preserve dist_form.  one_norm_broken_by_rotation is the inequality 1 < 3/5 + 4/5; no rotation
       and no exponent stand in it.  That 2 is the only exponent whose weight |a|^p + |b|^p is
       preserved by the rotations is not stated in this file (BornRuleDescent.only_square_conserved
       has the same two parts: the square form is preserved, 1 < 3/5 + 4/5).  Not derived: that the
       weight has to be invariant under the rotations (an input; BornRuleDescent: NormChoice =
       PositedInput) and that the weight is a probability (the horizon).

    3. THE DETERMINANT.  The file has no determinant.  swap = ((0,1),(1,0)) has the determinant
       0·0 − 1·1 = −1 and preserves dist_form (swap_preserves_dist), so the preservation of the form
       does not single out det = 1.  The sign flip (global_phase) has the determinant
       (−1)·(−1) − 0·0 = 1, so phase_preserves_dist says nothing about the determinant.  The reading
       "the global phase is factored out of U(N), SU(N) remains" concerns complex amplitudes: the
       horizon.

    4. INTERFERENCE.  interference_cancels: there are two nonzero rationals with zero sum;
       classical_no_cancel: two non-negative rationals with zero sum are both zero.  States are not
       added in this file.
```

## Подпись на сайте

Страница «Непротиворечие», блок «Код формализации»: «в модели суперпозиция — потенциал без актуализованного
полюса; на актуализованном уровне Непротиворечие выполняется». Подпись соответствует формулам в обоих вариантах;
замены не требуется.

## Что остаётся вне шага

- Карточка H75 свода `Книги/HIGHLIGHTS.md` повторяет слова файла: «Показатель Борна 2 ВЫВЕДЕН (закрывает
  остаток)», «det=1 = рефлексивная фаза», «ни открытого остатка». После шага под карточкой встанет заметка с
  датой о том, что держат формулы, и новое число утверждений; слова самой карточки — отдельное слово автора.
- `BornRuleDescent.v` (соседний файл о показателе) — в свой черёд по очереди чтения; после варианта А в нём
  уместна отсылка к новой теореме.
- Комплексные амплитуды, N ролей, группа SU(N), вес как вероятность — горизонт.

