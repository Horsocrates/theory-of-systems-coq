(** * ReasoningConstitution.v — the constitution of a pass of reasoning as a ToS System

    The canon the leading program executes (ar-instrument: constitution.json and
    core/pass.mjs).  A pass of reasoning: step 0 (the foundation: what is asked),
    the six domains of the Architecture of Reasoning, the answer.  The pass is an
    instance of [FunctionalSystem]; the program is a transition system over the
    events of its ledger; theorems (а)–(ж) hold for EVERY rule of every step —
    they say what the program guarantees whatever the agent writes.
    Source: journal 08 of line И, the report «08 Инструмент для ИИ — аудит Д1–Д6
    и архитектура 2026-12-07», sections 5.5 and 5.7; accepted by the author on
    2026-12-08 («Да, все пять»).

    Elements: the steps 0..7 (0 foundation; 1..6 recognition, clarification,
              framework, comparison, inference, reflection; 7 the answer); the
              records (an abstract type [Rec]); the events of the ledger (a record
              handed in; a return sent by the operator); the state of a pass
              (pointer, records of the current course, round, returns spent,
              ledger, status).
    Roles:    [takes] — the dependence: the records step k reads; the rule of a
              step — the verdict on a record, given what the step takes;
              [returns_by_record] — where a record of step k may send the work
              back; the operator — outside the pass and outside its budget; the
              taken frame — the decision of step 3, read by step 4; reflection —
              step 6, one level above the course 0..5 it watches.
    Rules:    the dependence is ordered (acyclic) and the transitions are free
              within it; a form is issued only after the record of the previous
              step is accepted; a return goes to an earlier step and carries its
              reason; a blocked record gets the same form again and the last round
              stops the pass («сбой в шаге N»); returns sent by records are under a
              budget; the status is computed by the rules from the records; an
              accepted record, the taken frame among them, is released only by a
              return; the ledger is only appended.
    Status:   kernel theorems (а)–(ж) proved for every rule of every step; bridges
              to KnowledgeDomainCycle, ReflectionRecursion, ComparisonLevels,
              KnowledgeQuestion, ERRWellFormedness, ERRActualization.
    STATUS: 71 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026

    ============================== E/R/R razbor ==============================
    Goal: one formal canon under the program that leads a model through the
      Architecture of Reasoning: what the program guarantees about ORDER,
      RETURNS, TERMINATION and STATUS, independently of what the model writes.
    Rules (given first): the canon of the domains — «упорядочена зависимость,
      переходы свободны» (site page «Домены»).  The grounds of transition,
      verbatim from that page:
        D1 «Материала хватает для единицы работы; единица выделена»
        D2 «Термины определены явно и не меняют значения; скрытые допущения
            названы; цель вопроса сформирована»
        D3 «Рамка взята с основанием („почему эта“); названо, что она оставляет
            за границей»
        D4 «Список сравнения заполнен: мерило приложено ко всему заданному
            материалу»
        D5 «Следствие записано и помечено — либо записано воздержание с
            названной нехваткой»
        D6 «Ответ закрыт проверкой по цели; границы проведены; открытые
            вопросы названы»
      The ground of step 0 is the wording of the instrument (constitution.json
      marks it as such).  Here the ground of a step IS its rule: [rule k]
      returns [VAccept] exactly when the ground of step k holds for the record.
    Roles (the functions the rules call for): judging a record (the rule of a
      step); feeding (takes); sending back (returns_by_record, the operator);
      holding the decision (the frame); watching the course (reflection).
    Elements (selected for the roles): the eight steps, the records, the events,
      the state.  Finite enumerations and lists only (P4): a pass is a process of
      events, its state the fold of its ledger ([run_is_fold]).
    P4 diagnostic (could it be otherwise?):
      - a form issued before the previous record is accepted would let a step
        build on nothing — premature transition; (а) closes it;
      - a "return" to a later step would be a skip in disguise; (б);
      - without finite budgets of rounds and returns a pass could circle for
        ever — stalling; the work left decreases only because both are finite; (в);
      - a status reported by the agent would make the program a scribe, not a
        judge; (д): the status is the rule applied to the record;
      - if reflection were an element of the course it watches, the slice would
        contain its own observer; no full self-view forbids it; (е);
      - a frame changed in passing would let the comparison switch its measure
        (moving the goalposts); (ж): only a return releases it.
    Boundary: Coq proves properties of the program — order, termination,
      statuses.  Whether the content of a record is true is the soft zone:
      controls, references, reflection.  The rule of each step is a parameter;
      the checks of the instrument are its instances.  The rule may read the
      goal and the material of the pass: they are constants inside the rule.
    Model and program (core/pass.mjs): [kstep] is the fold step of the ledger
      ([apply] over the events [submitted]/[verdict]/[operator_return]/[stopped]).
      A step the program computes itself (the comparison of a picture) is a
      record the program hands in.  The budget of tokens and cost is a flag on
      the record event: it stops an open pass after the verdict, as the program
      does.  Passes made before 2026-12-08 start at step 1; the model starts at
      step 0.  The tables [takes], [returns_by_record] and [table_budgets] are
      compared with constitution.json by the test of the instrument
      (tests/kernel.test.mjs).
*)

From Stdlib Require Import List Arith Lia Bool Relations.
Import ListNotations.
From ToS Require Import TheoryOfSystems_Core_ERR.
From ToS Require foundation.ERRActualization.
From ToS Require foundation.KnowledgeDomainCycle.
From ToS Require foundation.ReflectionRecursion.
From ToS Require foundation.ComparisonLevels.
From ToS Require foundation.KnowledgeQuestion.
From ToS Require foundation.ERRWellFormedness.

(* ================================================================== *)
(** ** 1. The table: steps, dependence, returns, budgets               *)
(* ================================================================== *)

(** Steps are numbered as in constitution.json: 0 the foundation, 1..6 the
    domains, 7 the answer.  The pointer of a pass reaches 8 once the answer
    is accepted. *)
Definition answer_step : nat := 7.
Definition past_answer : nat := 8.

(** What each step takes (constitution.json, "takes"). *)
Definition takes (k : nat) : list nat :=
  match k with
  | 0 => []
  | 1 => []
  | 2 => [1]
  | 3 => [1; 2]
  | 4 => [1; 2; 3]
  | 5 => [0; 1; 2; 3; 4]
  | 6 => [0; 1; 2; 3; 4; 5]
  | 7 => [0; 4; 5; 6]
  | _ => []
  end.

(** Where a record of step k may send the work back
    (constitution.json, "returns" / "by_record"). *)
Definition returns_by_record (k : nat) : list nat :=
  match k with
  | 2 => [1]
  | 5 => [1; 2; 3; 4]
  | 6 => [0; 1; 2; 3; 4; 5]
  | _ => []
  end.

Record Budgets := mkBudgets {
  rounds_per_step : nat;
  returns_per_pass : nat
}.

(** constitution.json, "budgets": 3 rounds a step, 5 returns a pass. *)
Definition table_budgets : Budgets := mkBudgets 3 5.

Lemma takes_earlier : forall k j, In j (takes k) -> j < k.
Proof.
  intros k j H.
  destruct k as [|[|[|[|[|[|[|[|k]]]]]]]]; simpl in H;
    repeat (destruct H as [H|H]; [subst; lia|]); contradiction.
Qed.

(** (б), the table: a record sends the work back only to an earlier step. *)
Lemma returns_earlier : forall k j, In j (returns_by_record k) -> j < k.
Proof.
  intros k j H.
  destruct k as [|[|[|[|[|[|[|k]]]]]]]; simpl in H;
    repeat (destruct H as [H|H]; [subst; lia|]); contradiction.
Qed.

(* ================================================================== *)
(** ** 2. The pass as a FunctionalSystem                               *)
(* ================================================================== *)

Inductive PassStep :=
  | SFoundation | SRecognition | SClarification | SFramework
  | SComparison | SInference | SReflection | SAnswer.

Definition step_no (s : PassStep) : nat :=
  match s with
  | SFoundation => 0 | SRecognition => 1 | SClarification => 2 | SFramework => 3
  | SComparison => 4 | SInference => 5 | SReflection => 6 | SAnswer => 7
  end.

Definition all_steps : list PassStep :=
  [SFoundation; SRecognition; SClarification; SFramework;
   SComparison; SInference; SReflection; SAnswer].

Lemma all_steps_numbered : map step_no all_steps = seq 0 8.
Proof. reflexivity. Qed.

(** The role of dependence: [feeds a b] — the record of [a] is taken by [b]. *)
Definition feeds (a b : PassStep) : Prop := In (step_no a) (takes (step_no b)).

Lemma feeds_earlier : forall a b, feeds a b -> step_no a < step_no b.
Proof. intros a b H. exact (takes_earlier _ _ H). Qed.

(** The rule of the system: the dependence is ordered — no element depends
    on itself through any chain. *)
Definition OrderedDependence : Constitution :=
  fun (D : Type) (R : D -> D -> Prop) => forall x : D, ~ clos_trans D R x x.

Lemma feeds_chain_earlier :
  forall a b, clos_trans PassStep feeds a b -> step_no a < step_no b.
Proof.
  intros a b H. induction H as [x y Hxy | x y z _ IH1 _ IH2].
  - exact (feeds_earlier _ _ Hxy).
  - lia.
Qed.

Lemma feeds_acyclic : OrderedDependence PassStep feeds.
Proof. intros x H. pose proof (feeds_chain_earlier x x H). lia. Qed.

(** The pass: its elements are the steps, each a system of the first level;
    the pass itself is a system of the second level. *)
Definition pass_system : FunctionalSystem L2 :=
  {| fs_constitution := OrderedDependence;
     fs_domain := PassStep;
     fs_relations := feeds;
     fs_functional := feeds_acyclic;
     fs_element_level := fun _ => L1;
     fs_level_valid := fun _ => L1_lt_L2 |}.

(** The pass as an E/R/R system: Elements — the steps; Roles — the dependence
    (what feeds what); Rules — the ordered dependence, which holds. *)
Theorem pass_is_a_system :
  get_Elements pass_system = PassStep /\
  (forall a b : PassStep, get_Roles pass_system a b <-> In (step_no a) (takes (step_no b))) /\
  get_Rules pass_system.
Proof.
  split; [reflexivity|]. split.
  - intros a b. apply iff_refl.
  - exact feeds_acyclic.
Qed.

(* ================================================================== *)
(** ** 3. The program: a transition system over the ledger              *)
(* ================================================================== *)

(** The verdict of the rule of a step on a record. *)
Inductive Verdict :=
  | VBlock                                (* a form or hard violation *)
  | VAccept                               (* the ground of transition holds *)
  | VReturn (to : nat) (why : list nat).  (* the record sends the work back, with reasons *)

(** How a pass stops; each stop names its step. *)
Inductive StopWhy :=
  | Failure (at_step : nat)                       (* «сбой в шаге N» *)
  | ReturnsExhausted (at_step defect_step : nat)  (* «возвраты исчерпаны: дефект в шаге N» *)
  | OverBudget (at_step : nat).                   (* the budget of tokens or cost is spent *)

Definition stop_step (w : StopWhy) : nat :=
  match w with
  | Failure k => k
  | ReturnsExhausted k _ => k
  | OverBudget k => k
  end.

Inductive PassStatus := PassOpen | PassClosed | PassStopped (why : StopWhy).

Definition nonempty {A : Type} (l : list A) : bool :=
  match l with [] => false | _ => true end.

Lemma nonempty_true : forall (A : Type) (l : list A), nonempty l = true -> l <> [].
Proof. intros A l H E. subst l. discriminate H. Qed.

(** A record may send the work back only where the table allows, and only
    with a reason. *)
Definition allowed_return (k to : nat) (why : list nat) : bool :=
  existsb (Nat.eqb to) (returns_by_record k) && nonempty why.

Lemma allowed_return_spec : forall k to why,
  allowed_return k to why = true -> In to (returns_by_record k) /\ why <> [].
Proof.
  intros k to why H. unfold allowed_return in H. apply andb_prop in H as [H1 H2].
  split.
  - apply existsb_exists in H1 as [x [Hx Ex]]. apply Nat.eqb_eq in Ex. subst x. exact Hx.
  - exact (nonempty_true _ _ H2).
Qed.

Lemma nth_error_firstn_lt : forall (A : Type) (l : list A) n i,
  i < n -> nth_error (firstn n l) i = nth_error l i.
Proof.
  intros A l n. revert l. induction n as [|n IH]; intros l i Hi; [lia|].
  destruct l as [|a l]; simpl; [reflexivity|].
  destruct i as [|i]; simpl; [reflexivity | apply IH; lia].
Qed.

Lemma nth_error_firstn_ge : forall (A : Type) (l : list A) n i,
  n <= i -> nth_error (firstn n l) i = None.
Proof.
  intros A l n i H. apply nth_error_None. rewrite length_firstn.
  apply Nat.le_trans with n; [apply Nat.le_min_l | exact H].
Qed.

Section Kernel.

(** A record handed in, as the program reads it.  Its content is the soft
    zone; the kernel sees it only through the rule. *)
Variable Rec : Type.
Variable B : Budgets.
(** The rule of step k: the verdict on a record, given what step k takes. *)
Variable rule : nat -> list (nat * option Rec) -> Rec -> Verdict.
(** The measure a record of step 3 takes (the frame). *)
Variable frame_of : Rec -> nat.

Inductive PassEvent :=
  | ERecord (r : Rec) (over_budget : bool)   (* a record for the current step *)
  | EOperator (to : nat) (why : list nat).   (* a return sent by the operator *)

Record PassState := mkPass {
  ps_at : nat;                  (* the step whose form is out; 8 after the answer *)
  ps_recs : list Rec;           (* the records of the current course, step by step *)
  ps_round : nat;               (* blocked rounds spent at the current step *)
  ps_returns : nat;             (* returns sent by records *)
  ps_ledger : list (nat * Rec); (* every record ever accepted, with its step *)
  ps_status : PassStatus
}.

Definition start : PassState := mkPass 0 [] 0 0 [] PassOpen.

(** What step k reads: the records of the steps it takes. *)
Definition view (recs : list Rec) (k : nat) : list (nat * option Rec) :=
  map (fun j => (j, nth_error recs j)) (takes k).

Definition set_status (s : PassState) (st : PassStatus) : PassState :=
  mkPass (ps_at s) (ps_recs s) (ps_round s) (ps_returns s) (ps_ledger s) st.

Definition spend_round (s : PassState) : PassState :=
  if S (ps_round s) <? rounds_per_step B
  then mkPass (ps_at s) (ps_recs s) (S (ps_round s)) (ps_returns s) (ps_ledger s) (ps_status s)
  else set_status s (PassStopped (Failure (ps_at s))).

Definition go_back (s : PassState) (to returns : nat) : PassState :=
  mkPass to (firstn to (ps_recs s)) 0 returns (ps_ledger s) PassOpen.

Definition accept (s : PassState) (r : Rec) : PassState :=
  mkPass (S (ps_at s)) (ps_recs s ++ [r]) 0 (ps_returns s)
         (ps_ledger s ++ [(ps_at s, r)])
         (if ps_at s =? answer_step then PassClosed else PassOpen).

(** The verdict on a record of the current step. *)
Definition judge (s : PassState) (r : Rec) : PassState :=
  match rule (ps_at s) (view (ps_recs s) (ps_at s)) r with
  | VBlock => spend_round s
  | VAccept => accept s r
  | VReturn to why =>
      if allowed_return (ps_at s) to why
      then if ps_returns s <? returns_per_pass B
           then go_back s to (S (ps_returns s))
           else set_status s (PassStopped (ReturnsExhausted (ps_at s) to))
      else spend_round s
  end.

(** After the verdict: an open pass whose usage is over the budget stops. *)
Definition after_budget (s : PassState) (over : bool) : PassState :=
  match ps_status s with
  | PassOpen => if over then set_status s (PassStopped (OverBudget (ps_at s))) else s
  | _ => s
  end.

(** The operator sends an open or closed pass back to an earlier step, and
    reopens a stopped pass at the step where it stopped or earlier. *)
Definition operator_may (s : PassState) (to : nat) : bool :=
  match ps_status s with
  | PassStopped _ => to <=? ps_at s
  | _ => to <? ps_at s
  end.

Definition kstep (s : PassState) (e : PassEvent) : PassState :=
  match e with
  | ERecord r over =>
      match ps_status s with
      | PassOpen => after_budget (judge s r) over
      | _ => s
      end
  | EOperator to why =>
      if operator_may s to && nonempty why then go_back s to (ps_returns s) else s
  end.

Fixpoint run (s : PassState) (es : list PassEvent) : PassState :=
  match es with
  | [] => s
  | e :: rest => run (kstep s e) rest
  end.

(** The state is the fold of the ledger of events. *)
Lemma run_is_fold : forall es s, run s es = fold_left kstep es s.
Proof. induction es as [|e es IH]; intro s; simpl; [reflexivity | apply IH]. Qed.

Lemma run_app : forall es1 es2 s, run s (es1 ++ es2) = run (run s es1) es2.
Proof. induction es1 as [|e es IH]; intros es2 s; simpl; [reflexivity | apply IH]. Qed.

(* ------------------------------------------------------------------ *)
(** *** 3.1. The invariant of every pass                                *)
(* ------------------------------------------------------------------ *)

Definition Inv (s : PassState) : Prop :=
  length (ps_recs s) = ps_at s /\
  (ps_status s = PassOpen -> ps_at s <= answer_step) /\
  (ps_status s = PassClosed -> ps_at s = past_answer) /\
  (forall w, ps_status s = PassStopped w -> stop_step w = ps_at s /\ ps_at s <= answer_step) /\
  (forall j r, nth_error (ps_recs s) j = Some r -> rule j (view (ps_recs s) j) r = VAccept) /\
  (forall j r, nth_error (ps_recs s) j = Some r -> In (j, r) (ps_ledger s)) /\
  ps_returns s <= returns_per_pass B.

Lemma view_stable : forall recs recs' k,
  (forall i, i < k -> nth_error recs' i = nth_error recs i) ->
  view recs' k = view recs k.
Proof.
  intros recs recs' k H. unfold view. apply map_ext_in. intros i Hi.
  rewrite (H i (takes_earlier k i Hi)). reflexivity.
Qed.

Lemma Inv_set_stopped : forall s w, Inv s -> ps_at s <= answer_step ->
  stop_step w = ps_at s -> Inv (set_status s (PassStopped w)).
Proof.
  intros s w (Hlen & Hop & Hcl & Hst & Hrule & Hled & Hret) Hat Hw.
  unfold Inv, set_status; simpl.
  refine (conj Hlen (conj _ (conj _ (conj _ (conj Hrule (conj Hled Hret)))))).
  - intro E; discriminate E.
  - intro E; discriminate E.
  - intros w' E. injection E as E. subst w'. split; [exact Hw | exact Hat].
Qed.

Lemma Inv_spend_round : forall s, Inv s -> ps_status s = PassOpen -> Inv (spend_round s).
Proof.
  intros s HI Ho. pose proof HI as (Hlen & Hop & Hcl & Hst & Hrule & Hled & Hret).
  unfold spend_round. destruct (S (ps_round s) <? rounds_per_step B).
  - unfold Inv; simpl.
    exact (conj Hlen (conj Hop (conj Hcl (conj Hst (conj Hrule (conj Hled Hret)))))).
  - apply Inv_set_stopped; [exact HI | exact (Hop Ho) | reflexivity].
Qed.

Lemma Inv_go_back : forall s to n, Inv s -> to <= ps_at s -> to <= answer_step ->
  n <= returns_per_pass B -> Inv (go_back s to n).
Proof.
  intros s to n (Hlen & Hop & Hcl & Hst & Hrule & Hled & Hret) Hto Hto7 Hn.
  unfold Inv, go_back; simpl.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ Hn)))))).
  - rewrite length_firstn, Hlen. apply Nat.min_l. exact Hto.
  - intros _. exact Hto7.
  - intro E; discriminate E.
  - intros w E; discriminate E.
  - intros j r H.
    destruct (Nat.lt_ge_cases j to) as [Hj|Hj].
    + rewrite (nth_error_firstn_lt _ _ _ _ Hj) in H.
      rewrite (view_stable (ps_recs s) (firstn to (ps_recs s)) j).
      * exact (Hrule j r H).
      * intros i Hi. apply nth_error_firstn_lt. lia.
    + rewrite (nth_error_firstn_ge _ _ _ _ Hj) in H. discriminate H.
  - intros j r H.
    destruct (Nat.lt_ge_cases j to) as [Hj|Hj].
    + rewrite (nth_error_firstn_lt _ _ _ _ Hj) in H. exact (Hled j r H).
    + rewrite (nth_error_firstn_ge _ _ _ _ Hj) in H. discriminate H.
Qed.

Lemma Inv_accept : forall s r, Inv s -> ps_status s = PassOpen ->
  rule (ps_at s) (view (ps_recs s) (ps_at s)) r = VAccept -> Inv (accept s r).
Proof.
  intros s r (Hlen & Hop & Hcl & Hst & Hrule & Hled & Hret) Ho Hr.
  specialize (Hop Ho).
  unfold Inv, accept; simpl.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ Hret)))))).
  - rewrite length_app. simpl. lia.
  - intro E. destruct (ps_at s =? answer_step) eqn:Ea; [discriminate E|].
    apply Nat.eqb_neq in Ea. unfold answer_step in *. lia.
  - intro E. destruct (ps_at s =? answer_step) eqn:Ea; [|discriminate E].
    apply Nat.eqb_eq in Ea. unfold answer_step, past_answer in *. lia.
  - intros w E. destruct (ps_at s =? answer_step); discriminate E.
  - intros j r' H.
    destruct (Nat.lt_ge_cases j (length (ps_recs s))) as [Hj|Hj].
    + rewrite nth_error_app1 in H by exact Hj.
      rewrite (view_stable (ps_recs s) (ps_recs s ++ [r]) j).
      * exact (Hrule j r' H).
      * intros i Hi. apply nth_error_app1. lia.
    + rewrite nth_error_app2 in H by exact Hj.
      destruct (j - length (ps_recs s)) as [|m] eqn:Em.
      * simpl in H. injection H as Heq. subst r'.
        assert (Hj' : j = ps_at s) by lia. subst j.
        rewrite (view_stable (ps_recs s) (ps_recs s ++ [r]) (ps_at s)).
        -- exact Hr.
        -- intros i Hi. apply nth_error_app1. lia.
      * destruct m; simpl in H; discriminate H.
  - intros j r' H.
    destruct (Nat.lt_ge_cases j (length (ps_recs s))) as [Hj|Hj].
    + rewrite nth_error_app1 in H by exact Hj. apply in_or_app. left. exact (Hled j r' H).
    + rewrite nth_error_app2 in H by exact Hj.
      destruct (j - length (ps_recs s)) as [|m] eqn:Em.
      * simpl in H. injection H as Heq. subst r'.
        apply in_or_app. right. simpl. left. f_equal. lia.
      * destruct m; simpl in H; discriminate H.
Qed.

Lemma Inv_after_budget : forall s o, Inv s -> Inv (after_budget s o).
Proof.
  intros s o HI.
  unfold after_budget. destruct (ps_status s) eqn:E; try exact HI.
  destruct o; [|exact HI].
  apply Inv_set_stopped; [exact HI | | reflexivity].
  destruct HI as (_ & Hop & _). exact (Hop E).
Qed.

Lemma Inv_judge : forall s r, Inv s -> ps_status s = PassOpen -> Inv (judge s r).
Proof.
  intros s r HI Ho. pose proof HI as (Hlen & Hop & Hcl & Hst & Hrule & Hled & Hret).
  unfold judge.
  destruct (rule (ps_at s) (view (ps_recs s) (ps_at s)) r) as [| |to why] eqn:Ev.
  - apply Inv_spend_round; assumption.
  - apply Inv_accept; assumption.
  - destruct (allowed_return (ps_at s) to why) eqn:Ea.
    + destruct (allowed_return_spec _ _ _ Ea) as [Hin _].
      pose proof (returns_earlier _ _ Hin) as Hlt.
      pose proof (Hop Ho) as H7.
      destruct (ps_returns s <? returns_per_pass B) eqn:Eb.
      * apply Nat.ltb_lt in Eb.
        apply Inv_go_back; [exact HI | lia | unfold answer_step in *; lia | lia].
      * apply Inv_set_stopped; [exact HI | exact H7 | reflexivity].
    + apply Inv_spend_round; assumption.
Qed.

Lemma Inv_step : forall s e, Inv s -> Inv (kstep s e).
Proof.
  intros s e HI.
  destruct e as [r o | to why]; unfold kstep.
  - destruct (ps_status s) eqn:E; try exact HI.
    apply Inv_after_budget. apply Inv_judge; assumption.
  - destruct (operator_may s to && nonempty why) eqn:Em; [|exact HI].
    apply andb_prop in Em as [Hm _].
    unfold operator_may in Hm.
    destruct (ps_status s) eqn:E; cbn in Hm;
      pose proof HI as (Hlen & Hop & Hcl & Hst & Hrule & Hled & Hret).
    + apply Nat.ltb_lt in Hm. pose proof (Hop E) as H7.
      apply Inv_go_back; [exact HI | lia | unfold answer_step in *; lia | exact Hret].
    + apply Nat.ltb_lt in Hm. pose proof (Hcl E) as H8.
      apply Inv_go_back; [exact HI | lia | unfold answer_step, past_answer in *; lia | exact Hret].
    + apply Nat.leb_le in Hm. destruct (Hst _ E) as [_ H7].
      apply Inv_go_back; [exact HI | exact Hm | lia | exact Hret].
Qed.

Lemma Inv_start : Inv start.
Proof.
  unfold Inv, start; simpl.
  refine (conj eq_refl (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
  - intros _. unfold answer_step. lia.
  - intro E; discriminate E.
  - intros w E; discriminate E.
  - intros j r H. destruct j; discriminate H.
  - intros j r H. destruct j; discriminate H.
  - lia.
Qed.

Lemma Inv_run : forall es s, Inv s -> Inv (run s es).
Proof.
  induction es as [|e es IH]; intros s HI; simpl; [exact HI|].
  apply IH. apply Inv_step. exact HI.
Qed.

(** Every pass the program builds from its start satisfies the invariant. *)
Theorem every_pass_well_kept : forall es, Inv (run start es).
Proof. intro es. apply Inv_run. exact Inv_start. Qed.

(* ------------------------------------------------------------------ *)
(** *** 3.2. The shape of one step of the program                        *)
(* ------------------------------------------------------------------ *)

Lemma after_budget_keeps : forall s o,
  ps_at (after_budget s o) = ps_at s /\ ps_recs (after_budget s o) = ps_recs s /\
  ps_ledger (after_budget s o) = ps_ledger s /\ ps_returns (after_budget s o) = ps_returns s.
Proof.
  intros s o. unfold after_budget.
  destruct (ps_status s); [destruct o|..]; repeat split; reflexivity.
Qed.

Lemma after_budget_open : forall s o,
  ps_status (after_budget s o) = PassOpen -> after_budget s o = s.
Proof.
  intros s o H. unfold after_budget in *. destruct (ps_status s) eqn:E; try reflexivity.
  destruct o; [|reflexivity].
  try rewrite E in H. simpl in H. discriminate H.
Qed.

(** One step of the program is one of four: nothing but the round or the
    status changes; the record of the current step is accepted; a record
    sends the work back; the operator sends it back. *)
Lemma kstep_cases : forall s e,
  (ps_at (kstep s e) = ps_at s /\ ps_recs (kstep s e) = ps_recs s /\
   ps_ledger (kstep s e) = ps_ledger s /\ ps_returns (kstep s e) = ps_returns s)
  \/
  (exists r o, e = ERecord r o /\ ps_status s = PassOpen /\
     rule (ps_at s) (view (ps_recs s) (ps_at s)) r = VAccept /\
     ps_at (kstep s e) = S (ps_at s) /\ ps_recs (kstep s e) = ps_recs s ++ [r] /\
     ps_ledger (kstep s e) = ps_ledger s ++ [(ps_at s, r)] /\
     ps_returns (kstep s e) = ps_returns s)
  \/
  (exists r o to why, e = ERecord r o /\ ps_status s = PassOpen /\
     rule (ps_at s) (view (ps_recs s) (ps_at s)) r = VReturn to why /\
     In to (returns_by_record (ps_at s)) /\ why <> [] /\
     ps_at (kstep s e) = to /\ ps_recs (kstep s e) = firstn to (ps_recs s) /\
     ps_ledger (kstep s e) = ps_ledger s /\ ps_returns (kstep s e) = S (ps_returns s))
  \/
  (exists to why, e = EOperator to why /\ operator_may s to = true /\ why <> [] /\
     ps_at (kstep s e) = to /\ ps_recs (kstep s e) = firstn to (ps_recs s) /\
     ps_ledger (kstep s e) = ps_ledger s /\ ps_returns (kstep s e) = ps_returns s /\
     ps_status (kstep s e) = PassOpen).
Proof.
  intros s e. destruct e as [r o | to why].
  - unfold kstep. destruct (ps_status s) eqn:Es.
    2, 3: left; repeat split; reflexivity.
    destruct (after_budget_keeps (judge s r) o) as (A1 & A2 & A3 & A4).
    rewrite A1, A2, A3, A4.
    unfold judge.
    destruct (rule (ps_at s) (view (ps_recs s) (ps_at s)) r) as [| |to why] eqn:Ev.
    + left. unfold spend_round.
      destruct (S (ps_round s) <? rounds_per_step B); repeat split; reflexivity.
    + right; left. exists r, o. repeat split; first [reflexivity | assumption].
    + destruct (allowed_return (ps_at s) to why) eqn:Ea.
      * destruct (allowed_return_spec _ _ _ Ea) as [Hin Hwhy].
        destruct (ps_returns s <? returns_per_pass B) eqn:Eb.
        -- right; right; left. exists r, o, to, why.
           repeat split; first [reflexivity | assumption].
        -- left. repeat split; reflexivity.
      * left. unfold spend_round.
        destruct (S (ps_round s) <? rounds_per_step B); repeat split; reflexivity.
  - unfold kstep. destruct (operator_may s to && nonempty why) eqn:Em.
    + apply andb_prop in Em as [Hm Hn].
      right; right; right. exists to, why.
      repeat split; first [reflexivity | assumption | exact (nonempty_true _ _ Hn)].
    + left. repeat split; reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(** *** 3.3. (а) No skip                                                *)
(* ------------------------------------------------------------------ *)

(** Every step before the current one holds an accepted record, and that
    record passed the rule of its step over the records it takes. *)
Theorem no_skip : forall s, Inv s -> forall k, k < ps_at s ->
  exists r, nth_error (ps_recs s) k = Some r /\ rule k (view (ps_recs s) k) r = VAccept.
Proof.
  intros s (Hlen & _ & _ & _ & Hrule & _ & _) k Hk.
  destruct (nth_error (ps_recs s) k) as [r|] eqn:E.
  - exists r. split; [reflexivity | exact (Hrule k r E)].
  - apply nth_error_None in E. lia.
Qed.

(** (а) The form of step k+1 is out only when the record of step k is accepted. *)
Theorem form_after_accepted : forall s k, Inv s -> ps_status s = PassOpen ->
  ps_at s = S k ->
  exists r, nth_error (ps_recs s) k = Some r /\ rule k (view (ps_recs s) k) r = VAccept.
Proof. intros s k HI _ Hat. apply no_skip; [exact HI | lia]. Qed.

(** (а) The pointer never jumps: one event moves it at most one step ahead. *)
Theorem pointer_moves_by_one : forall s e, ps_at (kstep s e) <= S (ps_at s).
Proof.
  intros s e.
  destruct (kstep_cases s e) as
    [(A & _) | [(r & o & _ & _ & _ & A & _) |
     [(r & o & to & why & _ & _ & _ & Hin & _ & A & _) | (to & why & _ & Hm & _ & A & _)]]];
    rewrite A.
  - lia.
  - lia.
  - pose proof (returns_earlier _ _ Hin). lia.
  - unfold operator_may in Hm.
    destruct (ps_status s);
      [apply Nat.ltb_lt in Hm | apply Nat.ltb_lt in Hm | apply Nat.leb_le in Hm]; lia.
Qed.

(** (а) The pointer moves ahead only by an accepted record. *)
Theorem ahead_only_by_acceptance : forall s e, ps_at (kstep s e) = S (ps_at s) ->
  exists r o, e = ERecord r o /\ rule (ps_at s) (view (ps_recs s) (ps_at s)) r = VAccept.
Proof.
  intros s e H.
  destruct (kstep_cases s e) as
    [(A & _) | [(r & o & He & _ & Hr & _) |
     [(r & o & to & why & _ & _ & _ & Hin & _ & A & _) | (to & why & _ & Hm & _ & A & _)]]].
  - lia.
  - exists r, o. split; assumption.
  - pose proof (returns_earlier _ _ Hin). lia.
  - unfold operator_may in Hm.
    destruct (ps_status s);
      [apply Nat.ltb_lt in Hm | apply Nat.ltb_lt in Hm | apply Nat.leb_le in Hm]; lia.
Qed.

(* ------------------------------------------------------------------ *)
(** *** 3.4. (б) Returns: to an earlier step, with a reason              *)
(* ------------------------------------------------------------------ *)

(** (б) Every move of the pointer back is a return with its reason: sent by
    a record, to a step its table allows, or sent by the operator. *)
Theorem back_moves_are_returns : forall s e, ps_at (kstep s e) < ps_at s ->
  (exists r o to why, e = ERecord r o /\
     rule (ps_at s) (view (ps_recs s) (ps_at s)) r = VReturn to why /\
     In to (returns_by_record (ps_at s)) /\ why <> [] /\ ps_at (kstep s e) = to)
  \/ (exists to why, e = EOperator to why /\ why <> [] /\ ps_at (kstep s e) = to).
Proof.
  intros s e H.
  destruct (kstep_cases s e) as
    [(A & _) | [(r & o & _ & _ & _ & A & _) |
     [(r & o & to & why & He & _ & Hr & Hin & Hw & A & _) | (to & why & He & _ & Hw & A & _)]]].
  - lia.
  - lia.
  - left. exists r, o, to, why. repeat split; assumption.
  - right. exists to, why. repeat split; assumption.
Qed.

(** (б) A return the operator sends without a reason is not taken. *)
Theorem return_without_reason_refused : forall s to, kstep s (EOperator to []) = s.
Proof. intros s to. unfold kstep. simpl. rewrite andb_false_r. reflexivity. Qed.

(** (б) A return a record asks for where the table does not allow it, or
    without a reason, is a blocked record: the pointer stays. *)
Theorem return_outside_table_blocked : forall s r o to why,
  ps_status s = PassOpen ->
  rule (ps_at s) (view (ps_recs s) (ps_at s)) r = VReturn to why ->
  allowed_return (ps_at s) to why = false ->
  ps_at (kstep s (ERecord r o)) = ps_at s.
Proof.
  intros s r o to why Ho Hr Ha. unfold kstep. rewrite Ho.
  destruct (after_budget_keeps (judge s r) o) as (A & _). rewrite A.
  unfold judge. rewrite Hr, Ha. unfold spend_round.
  destruct (S (ps_round s) <? rounds_per_step B); reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(** *** 3.5. (в) Every pass ends                                         *)
(* ------------------------------------------------------------------ *)

(** The work left: the returns left first, then the steps ahead, then the
    rounds left at the current step — a lexicographic measure written as
    one number. *)
Definition work_left (s : PassState) : nat :=
  (returns_per_pass B - ps_returns s) * (9 * S (rounds_per_step B))
  + (past_answer - ps_at s) * S (rounds_per_step B)
  + (rounds_per_step B - ps_round s).

Lemma spend_decreases : forall s,
  ps_status (spend_round s) = PassOpen -> work_left (spend_round s) < work_left s.
Proof.
  intros s H. revert H. unfold spend_round.
  destruct (S (ps_round s) <? rounds_per_step B) eqn:E; intro H.
  - apply Nat.ltb_lt in E. unfold work_left. cbn [ps_at ps_round ps_returns].
    apply Nat.add_lt_mono_l. lia.
  - discriminate H.
Qed.

Lemma accept_decreases : forall s r, ps_at s <= answer_step ->
  work_left (accept s r) < work_left s.
Proof.
  intros s r H. unfold work_left, accept, past_answer, answer_step in *.
  cbn [ps_at ps_round ps_returns].
  replace (8 - ps_at s) with (S (8 - S (ps_at s))) by lia.
  rewrite (Nat.mul_succ_l (8 - S (ps_at s)) (S (rounds_per_step B))).
  lia.
Qed.

Lemma go_back_decreases : forall s to, ps_returns s < returns_per_pass B ->
  to <= answer_step -> work_left (go_back s to (S (ps_returns s))) < work_left s.
Proof.
  intros s to H1 H2. unfold work_left, go_back, past_answer, answer_step in *.
  cbn [ps_at ps_round ps_returns].
  replace (returns_per_pass B - ps_returns s)
    with (S (returns_per_pass B - S (ps_returns s))) by lia.
  rewrite (Nat.mul_succ_l (returns_per_pass B - S (ps_returns s)) (9 * S (rounds_per_step B))).
  assert (Hq : (8 - to) * S (rounds_per_step B) <= 8 * S (rounds_per_step B))
    by (apply Nat.mul_le_mono_r; lia).
  revert Hq.
  generalize ((8 - to) * S (rounds_per_step B)) as q.
  generalize ((8 - ps_at s) * S (rounds_per_step B)) as q'.
  generalize ((returns_per_pass B - S (ps_returns s)) * (9 * S (rounds_per_step B))) as p.
  intros p q' q Hq. lia.
Qed.

Lemma judge_decreases : forall s r, Inv s -> ps_status s = PassOpen ->
  ps_status (judge s r) = PassOpen -> work_left (judge s r) < work_left s.
Proof.
  intros s r HI Ho Hj. pose proof HI as (Hlen & Hop & Hcl & Hst & Hrule & Hled & Hret).
  specialize (Hop Ho). revert Hj. unfold judge.
  destruct (rule (ps_at s) (view (ps_recs s) (ps_at s)) r) as [| |to why] eqn:Ev; intro Hj.
  - apply spend_decreases. exact Hj.
  - apply accept_decreases. exact Hop.
  - revert Hj. destruct (allowed_return (ps_at s) to why) eqn:Ea; intro Hj.
    + destruct (allowed_return_spec _ _ _ Ea) as [Hin _].
      pose proof (returns_earlier _ _ Hin) as Hlt.
      revert Hj. destruct (ps_returns s <? returns_per_pass B) eqn:Eb; intro Hj.
      * apply Nat.ltb_lt in Eb. apply go_back_decreases; [exact Eb | unfold answer_step in *; lia].
      * discriminate Hj.
    + apply spend_decreases. exact Hj.
Qed.

Lemma record_decreases : forall s r o, Inv s -> ps_status s = PassOpen ->
  ps_status (kstep s (ERecord r o)) = PassOpen ->
  work_left (kstep s (ERecord r o)) < work_left s.
Proof.
  intros s r o HI Ho Ho'.
  assert (E : kstep s (ERecord r o) = after_budget (judge s r) o)
    by (unfold kstep; rewrite Ho; reflexivity).
  rewrite E in *.
  pose proof (after_budget_open _ _ Ho') as E2.
  rewrite E2 in Ho' |- *.
  apply judge_decreases; assumption.
Qed.

Definition is_record (e : PassEvent) : bool :=
  match e with ERecord _ _ => true | EOperator _ _ => false end.

Lemma records_on_ended : forall es s, ps_status s <> PassOpen ->
  forallb is_record es = true -> run s es = s.
Proof.
  induction es as [|e es IH]; intros s Hs Hr; [reflexivity|].
  destruct e as [r o | to why]; simpl in Hr; [|discriminate Hr].
  change (run s (ERecord r o :: es)) with (run (kstep s (ERecord r o)) es).
  assert (E : kstep s (ERecord r o) = s).
  { unfold kstep. destruct (ps_status s) eqn:Es;
      [exfalso; apply Hs; first [reflexivity | exact Es] | reflexivity | reflexivity]. }
  rewrite E. apply IH; assumption.
Qed.

(** (в) Every pass ends: a sequence of records longer than the work left
    brings an open pass to its end — the answer or a stop. *)
Theorem pass_ends : forall es s, Inv s -> ps_status s = PassOpen ->
  forallb is_record es = true -> work_left s < length es ->
  ps_status (run s es) <> PassOpen.
Proof.
  induction es as [|e es IH]; intros s HI Ho Hr Hl.
  - simpl in Hl. lia.
  - change (length (e :: es)) with (S (length es)) in Hl.
    change (run s (e :: es)) with (run (kstep s e) es).
    destruct e as [r o | to why]; simpl in Hr; [|discriminate Hr].
    destruct (ps_status (kstep s (ERecord r o))) eqn:E.
    + apply IH.
      * apply Inv_step. exact HI.
      * exact E.
      * exact Hr.
      * pose proof (record_decreases s r o HI Ho E). lia.
    + rewrite records_on_ended; [rewrite E; discriminate | rewrite E; discriminate | exact Hr].
    + rewrite records_on_ended; [rewrite E; discriminate | rewrite E; discriminate | exact Hr].
Qed.

(** (в) An ended pass ends with the answer or with a stop that names its step. *)
Theorem pass_ends_named : forall s, Inv s -> ps_status s <> PassOpen ->
  (ps_status s = PassClosed /\ ps_at s = past_answer) \/
  (exists w, ps_status s = PassStopped w /\ stop_step w = ps_at s /\ ps_at s <= answer_step).
Proof.
  intros s HI H.
  destruct (ps_status s) eqn:E.
  - exfalso. apply H. first [reflexivity | exact E].
  - left. split; [reflexivity|]. destruct HI as (_ & _ & Hcl & _). exact (Hcl E).
  - right. exists why. destruct HI as (_ & _ & _ & Hst & _). destruct (Hst why E) as [A1 A2].
    split; [reflexivity | split; assumption].
Qed.

(** (в) The bound from the start: the budgets fix the work left. *)
Theorem start_work_left :
  work_left start = returns_per_pass B * (9 * S (rounds_per_step B))
                    + 8 * S (rounds_per_step B) + rounds_per_step B.
Proof.
  unfold work_left, start. cbn [ps_at ps_round ps_returns].
  rewrite !Nat.sub_0_r. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(** *** 3.6. (г) The answer rests on accepted grounds                    *)
(* ------------------------------------------------------------------ *)

(** (г) A closed pass holds, for every step 0..7, a record that passed the
    rule of its step — the ground of transition — over the records it takes. *)
Theorem answer_rests_on_accepted_grounds : forall s, Inv s -> ps_status s = PassClosed ->
  forall k, k <= answer_step ->
  exists r, nth_error (ps_recs s) k = Some r /\ rule k (view (ps_recs s) k) r = VAccept.
Proof.
  intros s HI Hc k Hk. pose proof HI as (_ & _ & Hcl & _).
  apply no_skip; [exact HI|]. rewrite (Hcl Hc). unfold past_answer, answer_step in *. lia.
Qed.

(** (г) In particular the answer is closed by the check of step 6, which
    reads the records of steps 0..5. *)
Corollary answer_closed_by_reflection : forall s, Inv s -> ps_status s = PassClosed ->
  exists r, nth_error (ps_recs s) 6 = Some r /\ rule 6 (view (ps_recs s) 6) r = VAccept.
Proof.
  intros s HI Hc. apply (answer_rests_on_accepted_grounds s HI Hc 6).
  unfold answer_step. lia.
Qed.

(* ------------------------------------------------------------------ *)
(** *** 3.7. (д) The status is the rule applied to the record            *)
(* ------------------------------------------------------------------ *)

Definition status_part (s : PassState) : nat * nat * nat * PassStatus :=
  (ps_at s, ps_round s, ps_returns s, ps_status s).

(** (д) Two records with the same verdict of the rule move the pass alike:
    the status depends on the record only through the rule.  An event carries
    no status of its own — the agent hands in a record, never a status. *)
Theorem status_is_rule_of_record : forall s r1 r2 o,
  rule (ps_at s) (view (ps_recs s) (ps_at s)) r1 =
  rule (ps_at s) (view (ps_recs s) (ps_at s)) r2 ->
  status_part (kstep s (ERecord r1 o)) = status_part (kstep s (ERecord r2 o)).
Proof.
  intros s r1 r2 o H. unfold kstep. destruct (ps_status s) eqn:Es; try reflexivity.
  unfold judge. rewrite H.
  destruct (rule (ps_at s) (view (ps_recs s) (ps_at s)) r2) as [| |to why].
  - reflexivity.
  - unfold after_budget, accept, status_part, set_status. simpl.
    destruct (ps_at s =? answer_step); [reflexivity | destruct o; reflexivity].
  - reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(** *** 3.8. (ж) Status preservation; the taken frame                    *)
(* ------------------------------------------------------------------ *)

(** (ж) An accepted record stays while the pointer stays above its step:
    only moving the pointer to its step or below releases it. *)
Theorem accepted_kept_unless_return : forall s e j, Inv s ->
  j < ps_at s -> j < ps_at (kstep s e) ->
  nth_error (ps_recs (kstep s e)) j = nth_error (ps_recs s) j.
Proof.
  intros s e j HI Hj Hj'.
  destruct (kstep_cases s e) as
    [(_ & R & _) | [(r & o & _ & _ & _ & _ & R & _) |
     [(r & o & to & why & _ & _ & _ & _ & _ & A & R & _) | (to & why & _ & _ & _ & A & R & _)]]];
    rewrite R.
  - reflexivity.
  - pose proof HI as (Hlen & _). apply nth_error_app1. lia.
  - apply nth_error_firstn_lt. lia.
  - apply nth_error_firstn_lt. lia.
Qed.

(** The frame taken at step 3: the measure of the accepted record of step 3. *)
Definition taken_frame (s : PassState) : option nat :=
  if 3 <? ps_at s then option_map frame_of (nth_error (ps_recs s) 3) else None.

(** Step 4 reads the record of step 3, the frame with it. *)
Lemma comparison_reads_the_frame : forall recs, In (3, nth_error recs 3) (view recs 4).
Proof. intro recs. simpl. right. right. left. reflexivity. Qed.

(** (ж) The frame changes only in two ways: it is taken when the record of
    step 3 is accepted, or it is released when the pointer goes back to
    step 3 or below. *)
Theorem frame_changes_only_by_return : forall s e, Inv s ->
  taken_frame (kstep s e) <> taken_frame s ->
  (ps_at s = 3 /\ ps_at (kstep s e) = 4) \/ (ps_at (kstep s e) <= 3 /\ 3 < ps_at s).
Proof.
  intros s e HI H. pose proof (pointer_moves_by_one s e) as Hp.
  revert H. unfold taken_frame.
  destruct (3 <? ps_at (kstep s e)) eqn:E1; destruct (3 <? ps_at s) eqn:E2; intro H.
  - exfalso. apply H. apply Nat.ltb_lt in E1. apply Nat.ltb_lt in E2.
    rewrite (accepted_kept_unless_return s e 3 HI E2 E1). reflexivity.
  - left. apply Nat.ltb_lt in E1. apply Nat.ltb_ge in E2. lia.
  - right. apply Nat.ltb_ge in E1. apply Nat.ltb_lt in E2. lia.
  - exfalso. apply H. reflexivity.
Qed.

(** (ж) with (б): once taken, the frame is released only by a return with
    its reason. *)
Corollary frame_released_only_by_a_return : forall s e, Inv s -> 3 < ps_at s ->
  taken_frame (kstep s e) <> taken_frame s ->
  (exists r o to why, e = ERecord r o /\
     rule (ps_at s) (view (ps_recs s) (ps_at s)) r = VReturn to why /\
     In to (returns_by_record (ps_at s)) /\ why <> [] /\ ps_at (kstep s e) = to)
  \/ (exists to why, e = EOperator to why /\ why <> [] /\ ps_at (kstep s e) = to).
Proof.
  intros s e HI H3 H.
  destruct (frame_changes_only_by_return s e HI H) as [[A _] | [A _]].
  - lia.
  - apply back_moves_are_returns. lia.
Qed.

(* ------------------------------------------------------------------ *)
(** *** 3.9. The ledger: only appended                                   *)
(* ------------------------------------------------------------------ *)

(** A return never overwrites: the ledger of accepted records only grows. *)
Theorem ledger_only_appended : forall s e, exists l, ps_ledger (kstep s e) = ps_ledger s ++ l.
Proof.
  intros s e.
  destruct (kstep_cases s e) as
    [(_ & _ & L & _) | [(r & o & _ & _ & _ & _ & _ & L & _) |
     [(r & o & to & why & _ & _ & _ & _ & _ & _ & _ & L & _) | (to & why & _ & _ & _ & _ & _ & L & _)]]].
  - exists []. rewrite L, app_nil_r. reflexivity.
  - exists [(ps_at s, r)]. exact L.
  - exists []. rewrite L, app_nil_r. reflexivity.
  - exists []. rewrite L, app_nil_r. reflexivity.
Qed.

(** The records of the current course are drawn from the ledger. *)
Theorem course_drawn_from_ledger : forall s, Inv s ->
  forall j r, nth_error (ps_recs s) j = Some r -> In (j, r) (ps_ledger s).
Proof. intros s (_ & _ & _ & _ & _ & Hled & _). exact Hled. Qed.

(* ------------------------------------------------------------------ *)
(** *** 3.10. (е) Reflection is judged by the rule, over the slice       *)
(* ------------------------------------------------------------------ *)

(** Step 6 reads exactly the slice of the field before it: steps 0..5. *)
Theorem reflection_reads_the_slice : forall recs,
  map fst (view recs 6) = ReflectionRecursion.field 6.
Proof. intro recs. reflexivity. Qed.

(** (е) The record of step 6 is not its own judge: it is accepted only by
    the rule of step 6, applied by the program over the slice 0..5. *)
Theorem reflection_checked_by_rule : forall s r, Inv s ->
  nth_error (ps_recs s) 6 = Some r -> rule 6 (view (ps_recs s) 6) r = VAccept.
Proof. intros s r (_ & _ & _ & _ & Hrule & _). exact (Hrule 6 r). Qed.

End Kernel.

(** (в) For the budgets of the table, every pass ends within 216 records. *)
Theorem table_work_left : forall Rec : Type, work_left Rec table_budgets (start Rec) = 215.
Proof. intro Rec. reflexivity. Qed.

(* ================================================================== *)
(** ** 4. (е) Reflection: one level above the course                   *)
(* ================================================================== *)

(** The course reflection watches: steps 0..5. *)
Definition in_course (s : PassStep) : bool := step_no s <? 6.

Definition CourseStep : Type := { s : PassStep | in_course s = true }.

Definition course_feeds (a b : CourseStep) : Prop := feeds (proj1_sig a) (proj1_sig b).

Lemma course_chain_earlier : forall a b, clos_trans CourseStep course_feeds a b ->
  step_no (proj1_sig a) < step_no (proj1_sig b).
Proof.
  intros a b H. induction H as [x y Hxy | x y z _ IH1 _ IH2].
  - exact (feeds_earlier _ _ Hxy).
  - lia.
Qed.

Lemma course_acyclic : OrderedDependence CourseStep course_feeds.
Proof. intros x H. pose proof (course_chain_earlier x x H). lia. Qed.

Definition course_system : FunctionalSystem L2 :=
  {| fs_constitution := OrderedDependence;
     fs_domain := CourseStep;
     fs_relations := course_feeds;
     fs_functional := course_acyclic;
     fs_element_level := fun _ => L1;
     fs_level_valid := fun _ => L1_lt_L2 |}.

(** Reflection looks at the course from one level up (ERRActualization.fs_lift). *)
Definition reflection_view : FunctionalSystem L3 := ERRActualization.fs_lift course_system.

(** (е) Lifted, the course keeps its elements and its roles: reflection
    watches the same records, one level above them. *)
Theorem reflection_lifts_the_course :
  get_Elements reflection_view = get_Elements course_system /\
  get_Roles reflection_view = get_Roles course_system /\
  get_Rules reflection_view = get_Rules course_system.
Proof. split; [reflexivity | split; reflexivity]. Qed.

(** (е) Reflection is outside the course it watches; no full self-view:
    the current step is not in the slice, and the grown field does not fit
    back into it (ReflectionRecursion). *)
Theorem reflection_outside_its_course :
  in_course SReflection = false /\ in_course SAnswer = false /\
  ~ In (step_no SReflection) (ReflectionRecursion.field 6) /\
  ~ incl (ReflectionRecursion.field 7) (ReflectionRecursion.field 6).
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split.
  - exact (ReflectionRecursion.current_not_in_slice 6).
  - exact (ReflectionRecursion.no_full_self_view 6).
Qed.

(** Reflection re-runs the five stages of reasoning on the course: the
    domains 1..5 are the stages of ReflectionRecursion. *)
Definition stage_of_step (s : PassStep) : option ReflectionRecursion.Stage :=
  match s with
  | SRecognition => Some ReflectionRecursion.D1
  | SClarification => Some ReflectionRecursion.D2
  | SFramework => Some ReflectionRecursion.D3
  | SComparison => Some ReflectionRecursion.D4
  | SInference => Some ReflectionRecursion.D5
  | _ => None
  end.

Theorem reflection_reruns_the_five :
  map stage_of_step [SRecognition; SClarification; SFramework; SComparison; SInference]
  = map Some ReflectionRecursion.reflection_stages.
Proof. reflexivity. Qed.

(* ================================================================== *)
(** ** 5. Bridges                                                      *)
(* ================================================================== *)

(** *** 5.1. KnowledgeDomainCycle: the six domains of the pass *)

Definition domain_of (s : PassStep) : option KnowledgeDomainCycle.Domain :=
  match s with
  | SRecognition => Some KnowledgeDomainCycle.D1
  | SClarification => Some KnowledgeDomainCycle.D2
  | SFramework => Some KnowledgeDomainCycle.D3
  | SComparison => Some KnowledgeDomainCycle.D4
  | SInference => Some KnowledgeDomainCycle.D5
  | SReflection => Some KnowledgeDomainCycle.D6
  | _ => None
  end.

Theorem domain_numbers_agree : forall s d,
  domain_of s = Some d -> KnowledgeDomainCycle.dom_index d = step_no s.
Proof. intros [] d H; simpl in H; try discriminate H; injection H as <-; reflexivity. Qed.

(** The stages of the path never step back along the pass. *)
Theorem stages_monotone_along_the_pass : forall s1 s2 d1 d2,
  domain_of s1 = Some d1 -> domain_of s2 = Some d2 -> step_no s1 <= step_no s2 ->
  KnowledgeDomainCycle.stage_rank (KnowledgeDomainCycle.stage_of d1)
  <= KnowledgeDomainCycle.stage_rank (KnowledgeDomainCycle.stage_of d2).
Proof.
  intros s1 s2 d1 d2 H1 H2 H. apply KnowledgeDomainCycle.cycle_monotone.
  rewrite (domain_numbers_agree _ _ H1), (domain_numbers_agree _ _ H2). exact H.
Qed.

(** The verifying domain of the cycle is the reflection step of the pass. *)
Theorem verifier_is_reflection : forall s d, domain_of s = Some d ->
  (KnowledgeDomainCycle.stage_of d = KnowledgeDomainCycle.SVerify <-> s = SReflection).
Proof.
  intros s d H. rewrite KnowledgeDomainCycle.unique_verifier.
  destruct s; simpl in H; try discriminate H; injection H as <-;
    split; intro E; first [reflexivity | discriminate E].
Qed.

(** The decision enters the pass once — at the framework step, whose
    record holds the taken frame (ж). *)
Theorem decision_is_the_framework : forall s d, domain_of s = Some d ->
  (KnowledgeDomainCycle.leading_kind d = KnowledgeDomainCycle.CSelective <-> s = SFramework).
Proof.
  intros s d H. rewrite KnowledgeDomainCycle.unique_decision_domain.
  destruct s; simpl in H; try discriminate H; injection H as <-;
    split; intro E; first [reflexivity | discriminate E].
Qed.

(** *** 5.2. ComparisonLevels: the hard check of the measure in step 4 *)

(** Every row of the comparison carries the measure taken at step 3. *)
Definition measure_kept (taken : nat) (rows : list ComparisonLevels.Rel) : bool :=
  ComparisonLevels.uniform taken rows.

Theorem rows_under_the_taken_measure : forall m rs,
  measure_kept m (map (fun r => (m, r)) rs) = true.
Proof. intros m rs. apply ComparisonLevels.uniform_map. Qed.

(** A row with another measure blocks the record of step 4 (MEASURE_SWITCHED):
    moving the goalposts nullifies the list (ComparisonLevels.switch_invalidates). *)
Theorem switched_measure_blocked : forall m m2 r1 r2 l, m2 <> m ->
  measure_kept m ((m, r1) :: (m2, r2) :: l) = false.
Proof.
  intros m m2 r1 r2 l H. unfold measure_kept.
  change (ComparisonLevels.uniform m ((m, r1) :: (m2, r2) :: l))
    with (ComparisonLevels.valid ((m, r1) :: (m2, r2) :: l)).
  apply ComparisonLevels.switch_invalidates. intro E. apply H. symmetry. exact E.
Qed.

(** *** 5.3. KnowledgeQuestion: step 0 *)

Definition all_defects : list KnowledgeQuestion.Defect :=
  [KnowledgeQuestion.D_BuiltInAssumption; KnowledgeQuestion.D_MergedQuestions;
   KnowledgeQuestion.D_TopicExclusion; KnowledgeQuestion.D_ContextExclusion;
   KnowledgeQuestion.D_ImpossibleGoal].

(** The findings of step 0: the defects that strike the recorded question
    (catalog group 1.A: 1.A.6, 1.A.3, 1.A.4, 1.A.5, 1.A.7). *)
Definition question_findings (q : KnowledgeQuestion.Question) : list KnowledgeQuestion.Defect :=
  filter (fun d => KnowledgeQuestion.strikes d q) all_defects.

Theorem findings_are_the_defects : forall q d,
  In d (question_findings q) <-> KnowledgeQuestion.strikes d q = true.
Proof.
  intros q d. unfold question_findings. rewrite filter_In. split.
  - intros [_ H]. exact H.
  - intro H. split; [|exact H].
    destruct d; simpl;
      [left | right; left | right; right; left | right; right; right; left
      | right; right; right; right; left]; reflexivity.
Qed.

Theorem well_formed_question_no_findings : forall q,
  KnowledgeQuestion.well_formed q = true -> question_findings q = [].
Proof.
  intros q H.
  destruct (question_findings q) as [|d l] eqn:E; [reflexivity|]. exfalso.
  assert (Hd : In d (question_findings q)) by (rewrite E; left; reflexivity).
  apply findings_are_the_defects in Hd.
  rewrite (KnowledgeQuestion.wf_no_defect q d H) in Hd. discriminate Hd.
Qed.

(** At step 0 a defect of the question is a finding, not a block: the record
    is judged by its form (is the question recorded?); the defects travel on
    to the answer, whose rule asks for a caveat (CAVEAT_MISSING). *)
Definition foundation_verdict (recorded : bool) (q : KnowledgeQuestion.Question) : Verdict :=
  if recorded then VAccept else VBlock.

Definition caveat_due (q : KnowledgeQuestion.Question) (caveat_given : bool) : bool :=
  match question_findings q with [] => true | _ => caveat_given end.

Theorem defects_do_not_block : forall b q1 q2,
  foundation_verdict b q1 = foundation_verdict b q2.
Proof. reflexivity. Qed.

Theorem defect_needs_caveat : forall q d,
  KnowledgeQuestion.strikes d q = true -> caveat_due q false = false.
Proof.
  intros q d H. apply findings_are_the_defects in H. unfold caveat_due.
  destruct (question_findings q) as [|x l] eqn:E; [|reflexivity].
  simpl in H. contradiction.
Qed.

(** *** 5.4. ERRWellFormedness: the pass is a well-formed construction *)

(** Components 0..7 — the steps (Elements); 8 — the dependence (Role);
    9 — the constitution (Rule).  The role refers to the steps; the rule
    refers to the role and the steps. *)
Definition pass_err : ERRWellFormedness.ERRSystem :=
  ERRWellFormedness.mkERRSys 10
    (fun i => if i <? 8 then ERRWellFormedness.Cat_Element
              else if i =? 8 then ERRWellFormedness.Cat_Role
              else ERRWellFormedness.Cat_Rule)
    (fun i j => ((i =? 8) && (j <? 8)) || ((i =? 9) && (j <? 9))).

(** No component refers to itself; no rule refers to a rule. *)
Theorem pass_err_well_formed : ERRWellFormedness.is_well_formed pass_err = true.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(** ** 6. What rests on what                                            *)
(* ================================================================== *)

Print Assumptions pass_is_a_system.
Print Assumptions every_pass_well_kept.
Print Assumptions form_after_accepted.
Print Assumptions back_moves_are_returns.
Print Assumptions pass_ends.
Print Assumptions answer_rests_on_accepted_grounds.
Print Assumptions status_is_rule_of_record.
Print Assumptions reflection_lifts_the_course.
Print Assumptions reflection_outside_its_course.
Print Assumptions frame_released_only_by_a_return.
Print Assumptions ledger_only_appended.
Print Assumptions switched_measure_blocked.
Print Assumptions defect_needs_caveat.
Print Assumptions pass_err_well_formed.
