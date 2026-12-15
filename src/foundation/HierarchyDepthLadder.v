(** * HierarchyDepthLadder.v — НАПРАВЛЕНИЕ «Процессная иерархия», ступень 2 (глубина = рунг).

   Ступень 1 (ProcessHierarchyCore) дала восходящую башню роль-типов Level n.  Здесь — её
   ГЛУБИНА: этаж башни соответствует рунгу ВСЕВЕДЕНИЯ (RoleLimitLadder), то есть тому, сколько
   завершённой бесконечности требует вопрос на этом этаже.  Подъём role-limit-стороны градуирован, и
   градация КОНСТРУКТИВНА (видна лишь через P4: классически схлопывается).

   ★ Соответствие этаж -> рунг (что держат формулы — итоговая заметка в конце файла):
     -- этаж 0 (Level 0 = nat): равенство РАЗРЕШИМО — рунг 0, Element, без всякого всеведения;
     -- этаж 1 (Level 1 = nat->bool, роль-тип): вопрос «срабатывает или никогда» есть РОВНО LPO
        (level1_decision_is_LPO; decide_level1 и LPO — одна формула) — рунг LPO (Σ⁰₁);
     -- выше (чтение): каскад над этажом 1 — рунг LPO_omega; LPO_omega -> LPO (lpo_omega_lpo):
        более высокий этаж требует больше всеведения; вопроса об этаже 2 в формулах нет.

   ★ Градация КОНСТРУКТИВНА (честный P4-пункт): LEM -> decide_level1 (lem_decides_level1) — классически
     этаж 1 решается, рунг СХЛОПЫВАЕТСЯ; глубина видна только без LEM.  Это и значит «подъём role-limit-
     стороны виден лишь через P4».

   HONEST SCOPE.  Машинно-закрыто, 0 аксиом (LEM/LPO — Prop-ГИПОТЕЗЫ, не аксиомы).  Это НИЖНИЕ рунги
   соответствия этаж<->всеведение (0=разрешимо, 1=LPO) + направление градации; ПОЛНОГО изоморфизма
   этаж_n <-> рунг_n для всех n НЕ строим (выше LPO_omega — конструктивная reverse math, цитата
   RoleLimitLadder).  Строгость рунгов (необратимость импликаций) — модель, не здесь (как в RoleLimitLadder).

   Elements: булева g : Level 1; равенство на Level 0.
   Roles:    этаж = вопрос данной кванторной глубины; рунг = требуемое всеведение; LEM = оракул-схлоп.
   Rules:    этаж 0 разрешим; этаж 1 = LPO; LEM схлопывает; LPO_omega -> LPO (строгость — не здесь).
   ДИАГНОСТИКА (P4): глубина этажа = рунг всеведения; градация конструктивна (классически плоско).

   ДОПОЛНЕНИЕ (декабрь 2026).  Рунг для каждой кванторной глубины — QuantifierDepthLadder.v: рунг глубины d
   равносилен тому, что у всякой игры из d ходов есть победитель; глубина 1 = LPO, глубина 2 = LPO_omega.
   Высота этажа глубины не задаёт: тот же вопрос об этаже 2 решается перебором, когда решение читает
   конечное начало нити (the_question_about_a_reading_is_decided, TowerOfFloors.v).

   STATUS: 7 Qed, 0 Admitted, 0 axioms (что держат формулы — итоговая заметка в конце файла)
   Author: Horsocrates | Date: June 2026
*)

From Stdlib Require Import Arith Lia.
From ToS Require Import foundation.ProcessHierarchyCore.
From ToS Require Import foundation.RoleLimitLadder.

(** Этаж 0 (Level 0 = nat): равенство РАЗРЕШИМО — рунг 0, Element. *)
Lemma level0_decidable : forall x y : Level 0, {x = y} + {x <> y}.
Proof. apply Nat.eq_dec. Qed.

(** Решение на этаже 1 (роль-тип nat -> bool): «срабатывает или никогда». *)
Definition decide_level1 : Prop :=
  forall g : Level 1, (exists n, g n = true) \/ (forall n, g n = false).

(** decide_level1 и LPO — одна формула (Level 1 = nat -> bool): равносильность по определению. *)
Lemma level1_decision_is_LPO : decide_level1 <-> LPO.
Proof. unfold decide_level1, LPO. split; intro H; exact H. Qed.

(** LEM -> decide_level1 (то же, что lem_lpo).  Чтение: градация КОНСТРУКТИВНА — рунг схлопывается. *)
Lemma lem_decides_level1 : LEM -> decide_level1.
Proof.
  intros lem g. destruct (lem (exists n, g n = true)) as [H | H].
  - left. exact H.
  - right. intro n. destruct (g n) eqn:E.
    + exfalso. apply H. exists n. exact E.
    + reflexivity.
Qed.

(** Свод четырёх фактов.  Чтение: глубина этажа = рунг всеведения; градация видна лишь через P4. *)
Theorem hierarchy_depth_is_omniscience_grading :
  (forall x y : Level 0, x = y \/ x <> y)   (* этаж 0: разрешимо (Element, рунг 0) *)
  /\ (decide_level1 <-> LPO)                 (* этаж 1: рунг LPO *)
  /\ (LEM -> decide_level1)                  (* классически рунг схлопывается *)
  /\ (LPO_omega -> LPO).                      (* каскадный рунг влечёт LPO; строгость — не здесь *)
Proof.
  split; [ intros x y; destruct (level0_decidable x y); [left | right]; assumption | ].
  split; [ apply level1_decision_is_LPO | ].
  split; [ apply lem_decides_level1 | ].
  apply lpo_omega_lpo.
Qed.

(** ** Декабрь 2026: один вопрос — равенство — на двух этажах *)

From Stdlib Require Import Bool.

(** decide_level1 и LPO — одна формула: Level 1 раскрывается в nat -> bool. *)
Theorem the_level1_question_is_the_LPO_formula : decide_level1 = LPO.
Proof. reflexivity. Qed.

(** Вопрос этажа 0 — равенство — на этаже 1, со свидетелем: «различаются в каком-то месте либо
    равны всюду» равносильно LPO. *)
Theorem equality_on_level1_with_a_witness_is_LPO :
  (forall f g : Level 1, (exists n, f n <> g n) \/ (forall n, f n = g n)) <-> LPO.
Proof.
  split.
  - intros H g. destruct (H g (fun _ => false)) as [[n Hn] | Hall].
    + left. exists n. destruct (g n); [ reflexivity | exfalso; apply Hn; reflexivity ].
    + right. exact Hall.
  - intros lpo f g. destruct (lpo (fun n => xorb (f n) (g n))) as [[n Hn] | Hall].
    + left. exists n. intro E. rewrite E, xorb_nilpotent in Hn. discriminate.
    + right. intro n. specialize (Hall n). cbv beta in Hall.
      destruct (f n), (g n); simpl in Hall; congruence.
Qed.

(** Тот же вопрос без свидетеля: «равны всюду либо не всюду» равносильно WLPO. *)
Theorem equality_on_level1_without_a_witness_is_WLPO :
  (forall f g : Level 1, (forall n, f n = g n) \/ ~ (forall n, f n = g n)) <-> WLPO.
Proof.
  split.
  - intros H g. exact (H g (fun _ => false)).
  - intros wlpo f g. destruct (wlpo (fun n => xorb (f n) (g n))) as [Hall | Hnot].
    + left. intro n. specialize (Hall n). cbv beta in Hall.
      destruct (f n), (g n); simpl in Hall; congruence.
    + right. intro E. apply Hnot. intro n. rewrite (E n). apply xorb_nilpotent.
Qed.

(** ** Что держат формулы файла (итоговая заметка) *)

(** (Аудит foundation, второе чтение, шаг 47, декабрь 2026.)
    1. level0_decidable: равенство натуральных чисел разрешимо (Nat.eq_dec).
    2. decide_level1 — формула LPO, записанная через Level 1: это одна формула
       (the_level1_question_is_the_LPO_formula), и level1_decision_is_LPO верна по определению.
    3. lem_decides_level1 — то же, что RoleLimitLadder.lem_lpo.  Что без LEM этаж 1 не решается,
       формулы не утверждают: LPO здесь посылка, её отрицание не доказывается.
    4. LPO_omega -> LPO — факт лестницы (lpo_omega_lpo).  Вопроса об этаже 2 в формулах нет;
       строгость рунгов не доказывается (шапка говорит это сама).
    5. Один вопрос на двух этажах: равенство на этаже 0 решено без посылки; на этаже 1 со
       свидетелем оно равносильно LPO (equality_on_level1_with_a_witness_is_LPO), без свидетеля —
       WLPO (equality_on_level1_without_a_witness_is_WLPO).
    6. Чтение: глубина этажа = рунг всеведения; градация видна лишь через P4.
    ЦЕНА: все 7 утверждений — Closed under the global context; LEM и LPO — посылки-высказывания. *)
