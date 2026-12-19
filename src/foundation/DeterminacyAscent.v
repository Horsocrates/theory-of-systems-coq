(** * DeterminacyAscent.v — НАПРАВЛЕНИЕ «Процессная иерархия», ступень 3 (детерминированность вверх).

   Ступени 1–2 дали восходящую башню роль-типов (ProcessHierarchyCore) и её ГЛУБИНУ как рунг всеведения
   (HierarchyDepthLadder).  Здесь — ПРИЛОЖЕНИЕ к детерминированности игр: она тоже не «стена», а
   ОРДИНАЛ-ИНДЕКСИРОВАННЫЙ ПОДЪЁМ, и аксиома входит в него в ОДНОЙ точно локализованной точке.

   ОТКАТ «стены» (метод P4).  Классически борелевская (Мартина) детерминированность лезет по ЗАВЕРШЁННОЙ
   башне итерированных степеней (consistency-strength ~ω₁ итераций powerset).  Откатываем:
     -- НИЖНИЙ рунг (конечная/клопен игра) — РАЗРЕШИМ обратной индукцией, БЕЗ всякого оракула (0 ax;
        mover_wins тотальна, FiniteGameDeterminacy);
     -- шаг от конечного к бесконечному («выиграет ли игрок I КОГДА-НИБУДЬ») — это РОВНО LPO, тот же
        рунг всеведения, что этаж 1 башни (HierarchyDepthLadder); LEM его схлопывает;
     -- чтение: индекс рунга — ординал-процесс ω (Ordinal), подъём ПОРОЖДАЮЩ; в формулах два рунга.
   Итог: аксиома входит НЕ как стена, а в одной точке (финит→инфинит = LPO), точно локализованной.

   ★ GENUINE зубы:
     -- finite_depth_decidable: значение mover_wins g есть true или false ({}+{}; разбор значения);
     -- eventual_decided_is_LPO: дихотомия «I выигрывает на каком-то этапе ∨ никогда» для ВСЕХ игр-
        процессов (gp — любая последовательность конечных деревьев) РОВНО эквивалентна LPO (GLeaf);
     -- eventual_decided_classical: LEM схлопывает этот рунг;
     -- determinacy_ascent_height_is_omega: ω = OLim nat_to_ord под новым именем; игр не читает;
     -- determinacy_ranks_unbounded: над всяким натуральным есть большее; рунгов в формуле нет.

   HONEST SCOPE.  Машинно-закрыто, 0 аксиом (LEM/LPO — Prop-ГИПОТЕЗЫ, не аксиомы).  Это НИЖНИЙ подъём:
   конечный рунг (0 ax) + Σ⁰₁-рунг «выиграет ли I когда-нибудь» = LPO.  ПОЛНУЮ стратегическую
   детерминированность Гейла–Стюарта для открытых игр (у I ЕСТЬ выигрышная стратегия ∨ у II есть) и тем
   более полную борелевскую (Мартин, consistency-strength ω₁ итераций powerset) НЕ строим — это
   ГОРИЗОНТ-ПОДЪЁМ, локализованный рунгом, а НЕ бинарная стена.  Что LPO-эквивалентность клопен/открытой
   value-дихотомии для разрешимых игр известна (constructive reverse math, Bishop/Ishihara) — здесь
   ПЕРЕИСПОЛЬЗОВАНО; mine — размещение на ординал-процесс-подъёме + мост к обратной индукции (mover_wins).

   Elements: процесс конечных игр gp : nat -> GameTree; value-процесс fun K => mover_wins (gp K); рунг-индекс nat_to_ord.
   Roles:    этап = конечная игра (Element, разрешима обратной индукцией); «выиграет ли I когда-нибудь» = Σ⁰₁-вопрос; индекс = ω-процесс.
   Rules:    конечный этап разрешим (0 ax); дихотомия eventual = LPO (один рунг всеведения); LEM схлопывает; подъём порождающ (нет max), индекс ω.
   ДИАГНОСТИКА (P4): подъём потенциален (каждый рунг — процесс), не завершён; аксиома входит ТОЧНО на шаге финит→инфинит (LPO), локализована; полный Борель = consistency-strength горизонт, подъём не стена.

   ДОПОЛНЕНИЕ (декабрь 2026).  Теорема Гейла — Стюарта для открытых игр с двумя ходами на каждом шаге
   построена: OpenGameStrategies.v, determinacy_of_open_games_is_LPO (обе стратегии; цена LPO; посылка
   YesNoChoice нужна в одну сторону).  При бесконечном выборе на шаге игры из d ходов стоят рунга глубины d
   (QuantifierDepthLadder.v).  Горизонтом остаются открытые игры с бесконечным выбором и борелевские.

   STATUS: 14 Qed, 0 Admitted, 0 axioms (что держат формулы — итоговая заметка в конце файла)
   Author: Horsocrates | Date: June 2026
*)

From Stdlib Require Import Arith Lia Bool.
From ToS Require Import foundation.Ordinal.
From ToS Require Import foundation.FiniteGameDeterminacy.
From ToS Require Import foundation.RoleLimitLadder.

(* ===================================================================== *)
(*  Нижний рунг: конечная игра РЕШАЕМА обратной индукцией (0 ax, без оракула) *)
(* ===================================================================== *)

(** Значение mover_wins g есть true или false ({}+{}): разбор булева значения; обратная индукция —
    в определении mover_wins.  Чтение: рунг 0 подъёма — Element-сторона, без всякого всеведения. *)
Lemma finite_depth_decidable : forall g : GameTree, {mover_wins g = true} + {mover_wins g = false}.
Proof. intro g. destruct (mover_wins g); [ left | right ]; reflexivity. Qed.

(* ===================================================================== *)
(*  Шаг финит -> инфинит: «выиграет ли I когда-нибудь» = РОВНО LPO          *)
(* ===================================================================== *)

(** value-процесс: на этапе K — mover_wins (gp K); gp — любая последовательность (усечения: в конце). *)
Definition open_value (gp : nat -> GameTree) (K : nat) : bool := mover_wins (gp K).

(** Σ⁰₁-дихотомия: игрок I выигрывает на КАКОМ-ТО этапе, либо НИКОГДА (ни на одном конечном этапе).
    Это НЕ полная стратегическая детерминированность Гейла–Стюарта — это её Σ⁰₁-ядро («когда-нибудь»). *)
Definition eventual_decided (gp : nat -> GameTree) : Prop :=
  (exists K, open_value gp K = true) \/ (forall K, open_value gp K = false).

(** ★ Дихотомия по ВСЕМ последовательностям конечных деревьев равносильна LPO (HierarchyDepthLadder,
    этаж 1): каждый булев процесс g есть value-процесс последовательности листьев
    (fun K => GLeaf (g K)).  Чтение — мост направления; по усечениям открытых игр — в конце файла. *)
Theorem eventual_decided_is_LPO :
  (forall gp, eventual_decided gp) <-> LPO.
Proof.
  unfold eventual_decided, open_value, LPO. split.
  - intros H g. specialize (H (fun K => GLeaf (g K))). simpl in H. exact H.
  - intros lpo gp. exact (lpo (fun K => mover_wins (gp K))).
Qed.

(** Рунг СХЛОПЫВАЕТСЯ классически: LEM решает Σ⁰₁-дихотомию для каждой игры. *)
Theorem eventual_decided_classical : LEM -> forall gp, eventual_decided gp.
Proof. intros lem. apply (proj2 eventual_decided_is_LPO). apply lem_lpo. exact lem. Qed.

(* ===================================================================== *)
(*  ω = OLim nat_to_ord; над всяким n есть большее (чтение: индекс рунга)   *)
(* ===================================================================== *)

Definition determinacy_rank_index (n : nat) : Ord := nat_to_ord n.

(** ω = OLim nat_to_ord под именем determinacy_rank_index.  Чтение: высота подъёма — ОРДИНАЛ-ПРОЦЕСС. *)
Theorem determinacy_ascent_height_is_omega : omega = OLim determinacy_rank_index.
Proof. reflexivity. Qed.

(** Над всяким натуральным есть большее; рунгов в формуле нет.  Чтение: подъём порождающ. *)
Theorem determinacy_ranks_unbounded : forall B : nat, exists n : nat, (n > B)%nat.
Proof. intro B. exists (S B). lia. Qed.

(* ===================================================================== *)
(*  Свод (чтение: детерминированность — ординал-процесс-подъём, не стена)    *)
(* ===================================================================== *)

(** Свод пяти фактов.  Чтение: детерминированность есть ОРДИНАЛ-ИНДЕКСИРОВАННЫЙ ПОДЪЁМ, а не стена:
      -- конечный/клопен рунг ДОСТИГНУТ 0-ax (обратная индукция решает всякую конечную игру);
      -- открытый/Σ⁰₁ рунг «выиграет ли I когда-нибудь» = РОВНО LPO (LEM его схлопывает);
      -- ω = OLim nat_to_ord; над всяким n есть большее (чтение: индекс рунга — ω, максимального нет).
    Полная борелевская детерминированность (Мартин) — consistency-strength ГОРИЗОНТ выше: открытый
    подъём, локализованный рунгом, а НЕ стена. *)
Theorem determinacy_is_ordinal_process_ascent :
  (forall g : GameTree, mover_wins g = true \/ mover_wins g = false)  (* конечный рунг: решён, без оракула *)
  /\ ((forall gp, eventual_decided gp) <-> LPO)                        (* открытый Σ⁰₁-рунг = LPO *)
  /\ (LEM -> forall gp, eventual_decided gp)                           (* классически схлопывается *)
  /\ omega = OLim determinacy_rank_index                               (* индекс рунга = ω-процесс *)
  /\ (forall n : nat, exists m : nat, (n < m)%nat).                    (* порождающ: нет максимального рунга *)
Proof.
  split; [ exact finite_game_determined | ].
  split; [ exact eventual_decided_is_LPO | ].
  split; [ exact eventual_decided_classical | ].
  split; [ exact determinacy_ascent_height_is_omega | ].
  intro n; exists (S n); lia.
Qed.

(* ===================================================================== *)
(*  Декабрь 2026: конечные отрезки, стратегии, усечения открытой игры    *)
(* ===================================================================== *)

From Stdlib Require Import List.
Import ListNotations.

(** Вопрос о первых N этапах решён без посылки (связка: RoleLimitLadder.finite_search); посылку LPO
    требует вопрос обо всех этапах. *)
Theorem every_finite_stretch_of_stages_is_decided_without_a_premise :
  forall (gp : nat -> GameTree) (N : nat),
    (exists K, K < N /\ open_value gp K = true) \/ (forall K, K < N -> open_value gp K = false).
Proof. intros gp N. exact (finite_search (open_value gp) N). Qed.

(** Дихотомия на языке стратегий (связка: finite_game_strategically_determined): на каком-то этапе
    у ходящего есть выигрыш (Win) либо на каждом этапе он проигрывает (Lose). *)
Theorem the_eventual_dichotomy_in_terms_of_winning :
  forall gp : nat -> GameTree,
    eventual_decided gp <-> ((exists K, Win (gp K)) \/ (forall K, Lose (gp K))).
Proof.
  intro gp. unfold eventual_decided, open_value.
  assert (HW : forall K, mover_wins (gp K) = true <-> Win (gp K))
    by (intro K; exact (proj1 (proj2 (proj2 (finite_game_strategically_determined (gp K)))))).
  assert (HL : forall K, mover_wins (gp K) = false <-> Lose (gp K))
    by (intro K; exact (proj2 (proj2 (proj2 (finite_game_strategically_determined (gp K)))))).
  split; intros [[K H] | H].
  - left. exists K. exact (proj1 (HW K) H).
  - right. intro K. exact (proj1 (HL K) (H K)).
  - left. exists K. exact (proj2 (HW K) H).
  - right. intro K. exact (proj2 (HL K) (H K)).
Qed.

(** Усечения ОДНОЙ игры.  Позиция — список сделанных ходов; условие W читает позицию: «игрок I уже
    выиграл».  seen_by_mover K b — значение b игрока I глазами того, кто ходит после K ходов. *)
Fixpoint seen_by_mover (K : nat) (b : bool) : bool :=
  match K with
  | O => b
  | S k => negb (seen_by_mover k b)
  end.

Lemma seen_by_mover_negb : forall K b, seen_by_mover K (negb b) = negb (seen_by_mover K b).
Proof. induction K as [| k IH]; intro b; simpl; [ reflexivity | rewrite IH; reflexivity ]. Qed.

Lemma seen_by_mover_twice : forall K b, seen_by_mover K (seen_by_mover K b) = b.
Proof.
  induction K as [| k IH]; intro b; simpl; [ reflexivity | ].
  rewrite seen_by_mover_negb, negb_involutive. apply IH.
Qed.

(** truncated_game W K pos — дерево глубины K от позиции pos; в листе стоит W, прочитанное ходящим. *)
Fixpoint truncated_game (W : list bool -> bool) (K : nat) (pos : list bool) : GameTree :=
  match K with
  | O => GLeaf (seen_by_mover (length pos) (W pos))
  | S k => GNode [truncated_game W k (pos ++ [false]); truncated_game W k (pos ++ [true])]
  end.

Definition open_truncation (W : list bool -> bool) (K : nat) : GameTree := truncated_game W K [].

(** Условие открытой игры: выигрыш игрока I, раз наступив, сохраняется при продолжении позиции. *)
Definition open_condition (W : list bool -> bool) : Prop :=
  forall p q : list bool, W p = true -> W (p ++ q) = true.

(** Когда условие читает только длину позиции, значение усечения считается явно. *)
Lemma truncation_of_a_length_condition : forall (g : nat -> bool) (K : nat) (pos : list bool),
  mover_wins (truncated_game (fun p => g (length p)) K pos)
  = seen_by_mover K (seen_by_mover (length pos + K) (g (length pos + K))).
Proof.
  intros g K. induction K as [| k IH]; intro pos.
  - simpl. rewrite Nat.add_0_r. reflexivity.
  - change (truncated_game (fun p => g (length p)) (S k) pos)
      with (GNode [truncated_game (fun p => g (length p)) k (pos ++ [false]);
                   truncated_game (fun p => g (length p)) k (pos ++ [true])]).
    rewrite mover_wins_node. cbn [any_neg].
    rewrite !IH, !length_app. cbn [length].
    replace (length pos + 1 + k) with (length pos + S k) by lia.
    set (y := seen_by_mover (length pos + S k) (g (length pos + S k))).
    change (seen_by_mover (S k) y) with (negb (seen_by_mover k y)).
    destruct (seen_by_mover k y); reflexivity.
Qed.

(** Всякий булев процесс есть value-процесс усечений одной игры. *)
Theorem a_length_condition_gives_any_boolean_process :
  forall (g : nat -> bool) (K : nat),
    open_value (open_truncation (fun p => g (length p))) K = g K.
Proof.
  intros g K. unfold open_value, open_truncation.
  rewrite truncation_of_a_length_condition. cbn [length Nat.add].
  apply seen_by_mover_twice.
Qed.

(** fired_by g K: процесс g сработал на каком-то шаге не позже K. *)
Fixpoint fired_by (g : nat -> bool) (K : nat) : bool :=
  match K with
  | O => g O
  | S k => fired_by g k || g (S k)
  end.

Lemma fired_by_spec : forall (g : nat -> bool) (K : nat),
  fired_by g K = true <-> exists k, k <= K /\ g k = true.
Proof.
  intros g K. induction K as [| K IH]; simpl.
  - split.
    + intro H. exists 0. split; [ lia | exact H ].
    + intros [k [Hk H]]. assert (k = 0) by lia. subst k. exact H.
  - rewrite orb_true_iff, IH. split.
    + intros [[k [Hk H]] | H].
      * exists k. split; [ lia | exact H ].
      * exists (S K). split; [ lia | exact H ].
    + intros [k [Hk H]]. destruct (Nat.eq_dec k (S K)) as [E | Hne].
      * right. rewrite <- E. exact H.
      * left. exists k. split; [ lia | exact H ].
Qed.

(** ★ Дихотомия по усечениям ОТКРЫТЫХ игр уже равносильна LPO: сужение со всех последовательностей
    деревьев до усечений одной игры с открытым условием цену не снижает. *)
Theorem the_eventual_dichotomy_over_truncations_of_open_games_is_LPO :
  (forall W : list bool -> bool, open_condition W -> eventual_decided (open_truncation W)) <-> LPO.
Proof.
  split.
  - intros H g.
    assert (Hopen : open_condition (fun p => fired_by g (length p))).
    { intros p q Hp. apply fired_by_spec in Hp. destruct Hp as [k [Hk Hg]].
      apply fired_by_spec. exists k. split; [ rewrite length_app; lia | exact Hg ]. }
    destruct (H _ Hopen) as [[K HK] | Hn].
    + left. rewrite (a_length_condition_gives_any_boolean_process (fired_by g) K) in HK.
      apply fired_by_spec in HK. destruct HK as [k [_ Hg]]. exists k. exact Hg.
    + right. intro n. specialize (Hn n).
      rewrite (a_length_condition_gives_any_boolean_process (fired_by g) n) in Hn.
      destruct (g n) eqn:E; [ | reflexivity ].
      assert (Hf : fired_by g n = true)
        by (apply fired_by_spec; exists n; split; [ lia | exact E ]).
      rewrite Hf in Hn. discriminate.
  - intros lpo W _. exact (proj2 eventual_decided_is_LPO lpo (open_truncation W)).
Qed.

(* ===================================================================== *)
(*  Что держат формулы файла (итоговая заметка)                          *)
(* ===================================================================== *)

(** (Аудит foundation, второе чтение, шаг 47, декабрь 2026.)
    1. finite_depth_decidable: значение mover_wins g есть true или false — разбор булева значения;
       обратная индукция стоит в определении mover_wins.  Стратегии конечной игры —
       FiniteGameDeterminacy.finite_game_strategically_determined.
    2. eventual_decided_is_LPO: gp — любая последовательность конечных деревьев; связи между gp K и
       gp (S K) определение не требует; доказательство берёт листья fun K => GLeaf (g K).
    3. Усечения одной игры — truncated_game и open_truncation; дихотомия по усечениям открытых игр
       равносильна LPO (the_eventual_dichotomy_over_truncations_of_open_games_is_LPO): сужение
       класса цену не снижает.  На языке стратегий — the_eventual_dichotomy_in_terms_of_winning.
    4. Вопрос о первых N этапах решён без посылки
       (every_finite_stretch_of_stages_is_decided_without_a_premise); посылка LPO входит на шаге
       от первых N этапов ко всем этапам.
    5. determinacy_ascent_height_is_omega: omega = OLim nat_to_ord, записанное через
       determinacy_rank_index (то же равенство — ProcessHierarchyCore.tower_height_is_limit_process);
       игр формула не читает.  determinacy_ranks_unbounded: над всяким натуральным есть большее.
       В формулах файла два рунга: конечный отрезок и «когда-нибудь» (LPO); семейства рунгов,
       занумерованного ординалами, в файле нет.
    6. Чтение: детерминированность — ординал-индексированный подъём, а не стена; посылка входит в
       одной точке.  Выигрышные стратегии в открытых играх — в OpenGameStrategies.v и
       FinitelyBranchingAndClosedGames.v (LPO при YesNoChoice); борелевская детерминированность — горизонт.
    ЦЕНА: все 14 утверждений — Closed under the global context; LEM и LPO — посылки-высказывания. *)
