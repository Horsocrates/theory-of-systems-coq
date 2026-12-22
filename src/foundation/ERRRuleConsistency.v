(** * ERRRuleConsistency.v — WF5: the whole list of a system's rules can be obeyed together

    Elements: a specification of a project (the cases it must serve, the admissible runs, the
              full list of rules with their conditions of application); one run per case, the
              witness; five small models: three workshop rules, the finite Berry line, modes,
              stages, a bounded grid search.
    Roles:    [required] — the scope: the cases the task obliges the system to serve;
              [admissible] — what counts as a run of a case, triggers and mandatory actions
              included; [holds] — a rule read on a run, with its condition, moment, object and
              relation; the common run — the witness of consistency; [CheckedProject] — the
              admission to the appointment of an element to a role.
    Rules:    WF5 — for EVERY required case there EXISTS ONE admissible run on which ALL the
              rules of the list hold.  Non-Contradiction is the ground of the check; Order gives
              its place, after the rules are set and before the elements are selected;
              Sufficient Reason asks for the grounds of the scope and of every rule.
    Status:   the criterion, its consequences and the five models are proved; the criterion is
              relative to a specification, and what it leaves open is listed below.  Parts
              IX-XI (21.12.2026) read the rules as constraints under the Law of
              Non-Contradiction, show what the order of determination gives for the statuses,
              and check levels and order on the referee pool.
    STATUS: 98 Qed, 3 Defined, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026

    ============================== E/R/R разбор ==============================
    Where the requirement comes from.  From the goal of a system follow the functions it needs.
    The rules say how the functions are performed and how they are linked.  Before elements are
    selected for the roles, it has to be settled that the rules admit a joint performance.

    Rules (the generating rule first).  The order of quantifiers is the whole content:
        forall case, required case -> exists run, admissible case run /\ ALL rules hold on run.
      One witness for all the rules.  "Every rule has a run of its own" is weaker, and the
      three workshop rules separate the two statements.
    Roles.  Three levels of one check, obtained by restricting the list:
        one rule      — WF5 [r];
        one function  — WF5 on the rules of that function;
        the system    — WF5 on the whole list, link rules and common limits included.
      The whole gives every part on the SAME run ([wf5_common_run_restricts]).  The parts do
      not give the whole ([parts_do_not_give_whole]).
    Elements.  Concrete specifications and their witnesses: a distribution of machines, a number
      named by a line, a value in a mode, a course over stages.
    Diagnostic.  Everything here is on the element side: finite data, explicit witnesses, 0
      axioms.  Derived: restriction to parts, monotonicity in the scope and in admissibility,
      impossibility from one unservable required case.  Posited: the specification itself.

    What the criterion leaves open (each point is a separate question):
      - the scope: with an empty [required] the formula holds for any rules ([wf5_empty_scope]),
        and narrowing the scope keeps it ([wf5_scope_narrow]); so removing the inconvenient
        cases proves nothing about the project — the scope needs its own ground;
      - "some case is served" is weaker than "every required case is served"
        ([Modes.one_good_mode_not_enough]);
      - uniqueness of the run ([Workshops.limit_five_two_runs]);
      - completeness of the functions, reaching the goal, the existence of a suitable bearer:
        a proof in Prop is a witness, and the selection of an element stays a separate step
        ([ConcreteRoles.fill] keeps its checks: vacancy and eligibility);
      - automation: a witness in Prop is no solver.  The Boolean check below works on a finite
        list of cases and a finite list of candidate runs with decidable rules, and it is
        equivalent to the criterion inside these bounds ([wf5_check_correct]).

    Link to the appointment.  [CheckedProject] keeps in one record a plan of role slots, a
    specification of rules, their labels by role and the proof of WF5; the fit of the
    specification to the plan is justified separately.  [checked_fill] is [ConcreteRoles.fill]
    on that plan.  For rules that cannot be obeyed together no such record exists
    ([no_project_for_inconsistent_rules]).  A direct [ConcreteRoles.fill] carries no such proof.

    Relation to the four structural conditions.  [ERR_WellFormed_Full] (Roles.v, [mkWF4]) holds
    components, fillings and dependencies and has no data about runs.  [ERR_WellFormed_5] adds
    the specification and the proof of WF5 beside it.  The four conditions never decide the
    fifth ([four_conditions_do_not_decide_fifth]).  Since 21.12.2026 every condition of the
    record has content: condition 3 is the order of levels in every filling, condition 4 is an
    order of determination, condition 2 is a theorem from condition 1.  The record gained a
    third list (the fillings), so its extracted type has a third field.

    Rules as constraints (Part IX).  A rule is a constraint on the run; the list of rules is a
    list of constraints.  The check against the Law of Non-Contradiction: in no required case
    does the list entail a statement together with its negation ([noncontradictory]).  WF5
    gives it ([wf5_noncontradictory]).  Non-Contradiction alone gives that the absence of a
    common run is impossible ([noncontradictory_iff_not_not]); the run itself is what WF5
    adds, and the converse for all lists is exactly the removal of a double negation
    ([noncontradictory_gives_wf5_under_dne], [converse_for_all_lists_is_dne]), stated as a
    premise.  The admission keeps WF5 with its witness.

    The order of determination (Part X).  E/R/R: the rule is the order itself, a numbering in
    which every item is determined after what it depends on; the roles are the rules of the
    statuses, each reading only what its item depends on; the elements are the statuses,
    reached step by step ([status_approx]).  With the order every status is determined, and in
    exactly one way ([ordered_statuses_determined]).  A circle through negation has no status,
    a circle through identity has two.  Diagnostic: the order is posited by condition 4, the
    statuses are derived, each at a finite step.

    The referee pool (Part XI).  The game takes its referee from the pool of the tournament:
    the requirement of the role in the game is a place in the pool ([game_referee_from_pool]).
    Boundary: two places in the pool, one place in the game, fixed numbering of people; the
    choice among the members of the pool is not modelled.
*)

From Stdlib Require Import List.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.
Import ListNotations.

From ToS Require Import TheoryOfSystems_Core_ERR.
From ToS Require Import Roles.

(* ========================================================================= *)
(*                   PART I: THE CRITERION                                   *)
(* ========================================================================= *)

Section RuleConsistency.
  Context {Case Run Rule : Type}.
  Variable required : Case -> Prop.
  Variable admissible : Case -> Run -> Prop.
  Variable holds : Case -> Run -> Rule -> Prop.

  (** One run serves a case under a list of rules. *)
  Definition serves (rules : list Rule) (c : Case) (run : Run) : Prop :=
    admissible c run /\ Forall (holds c run) rules.

  (** WF5: every required case has one admissible run satisfying the whole list. *)
  Definition WF5 (rules : list Rule) : Prop :=
    forall c, required c -> exists run, serves rules c run.

  (** Two weaker statements, named so that a text can say which one is proved. *)
  Definition each_rule_alone (rules : list Rule) : Prop :=
    forall r, In r rules -> WF5 [r].

  Definition some_case_served (rules : list Rule) : Prop :=
    exists c, required c /\ exists run, serves rules c run.

  (** A case in which no admissible run satisfies the whole list. *)
  Definition unservable (rules : list Rule) (c : Case) : Prop :=
    forall run, admissible c run -> ~ Forall (holds c run) rules.

  Lemma serves_restrict : forall rules part c run,
    incl part rules -> serves rules c run -> serves part c run.
  Proof.
    intros rules part c run Hincl [Hadm Hall]. split; [exact Hadm|].
    apply Forall_forall. intros r Hr.
    exact (proj1 (Forall_forall _ _) Hall r (Hincl r Hr)).
  Qed.

  (** From the proof of WF5: one common run for a required case. *)
  Theorem wf5_common_run : forall rules c,
    WF5 rules -> required c ->
    exists run, admissible c run /\ forall r, In r rules -> holds c run r.
  Proof.
    intros rules c H Hc. destruct (H c Hc) as [run [Hadm Hall]].
    exists run. split; [exact Hadm|]. exact (proj1 (Forall_forall _ _) Hall).
  Qed.

  (** The linking theorem: the common run, then its restriction to any part of the list.
      The run is chosen before the part. *)
  Theorem wf5_common_run_restricts : forall rules c,
    WF5 rules -> required c ->
    exists run, forall part, incl part rules -> serves part c run.
  Proof.
    intros rules c H Hc. destruct (H c Hc) as [run Hrun].
    exists run. intros part Hincl. exact (serves_restrict rules part c run Hincl Hrun).
  Qed.

  Theorem wf5_restrict : forall rules part,
    incl part rules -> WF5 rules -> WF5 part.
  Proof.
    intros rules part Hincl H c Hc. destruct (H c Hc) as [run Hrun].
    exists run. exact (serves_restrict rules part c run Hincl Hrun).
  Qed.

  Corollary wf5_each_rule : forall rules, WF5 rules -> each_rule_alone rules.
  Proof.
    intros rules H r Hr. apply (wf5_restrict rules [r]); [|exact H].
    intros x Hx. destruct Hx as [Hx|Hx]; [subst x; exact Hr|destruct Hx].
  Qed.

  (** One unservable required case refutes the criterion. *)
  Theorem wf5_refuted_by_case : forall rules c,
    required c -> unservable rules c -> ~ WF5 rules.
  Proof.
    intros rules c Hc Hno H. destruct (H c Hc) as [run [Hadm Hall]].
    exact (Hno run Hadm Hall).
  Qed.

  (** With an empty scope the formula holds for any list. *)
  Theorem wf5_empty_scope : forall rules,
    (forall c, ~ required c) -> WF5 rules.
  Proof. intros rules Hempty c Hc. destruct (Hempty c Hc). Qed.

  Theorem wf5_gives_some_case : forall rules,
    WF5 rules -> (exists c, required c) -> some_case_served rules.
  Proof.
    intros rules H [c Hc]. exists c. split; [exact Hc|exact (H c Hc)].
  Qed.

  (** With no rules the criterion says: every required case has an admissible run. *)
  Lemma wf5_no_rules :
    WF5 [] <-> forall c, required c -> exists run, admissible c run.
  Proof.
    split.
    - intros H c Hc. destruct (H c Hc) as [run [Hadm _]]. exists run. exact Hadm.
    - intros H c Hc. destruct (H c Hc) as [run Hadm]. exists run.
      split; [exact Hadm|constructor].
  Qed.
End RuleConsistency.

(* ========================================================================= *)
(*                   PART II: SCOPE, ADMISSIBILITY, FUNCTION LEVEL           *)
(* ========================================================================= *)

Section Monotone.
  Context {Case Run Rule : Type}.

  (** A narrower scope keeps the criterion.  So its truth for a narrowed scope says nothing
      about the cases that were left out. *)
  Theorem wf5_scope_narrow :
    forall (required required' : Case -> Prop) (admissible : Case -> Run -> Prop)
           (holds : Case -> Run -> Rule -> Prop) rules,
      (forall c, required' c -> required c) ->
      WF5 required admissible holds rules -> WF5 required' admissible holds rules.
  Proof. intros req req' adm hold rules Hsub H c Hc. exact (H c (Hsub c Hc)). Qed.

  (** Wider admissibility keeps the criterion.  Read backwards: adding triggers and mandatory
      actions to [admissible] can remove a run that satisfied the rules by doing nothing. *)
  Theorem wf5_admissible_widen :
    forall (required : Case -> Prop) (admissible admissible' : Case -> Run -> Prop)
           (holds : Case -> Run -> Rule -> Prop) rules,
      (forall c run, admissible c run -> admissible' c run) ->
      WF5 required admissible holds rules -> WF5 required admissible' holds rules.
  Proof.
    intros req adm adm' hold rules Hsub H c Hc. destruct (H c Hc) as [run [Hadm Hall]].
    exists run. split; [exact (Hsub c run Hadm)|exact Hall].
  Qed.

  (** The criterion respects equivalent specifications. *)
  Theorem wf5_ext :
    forall (required required' : Case -> Prop) (admissible admissible' : Case -> Run -> Prop)
           (holds holds' : Case -> Run -> Rule -> Prop) rules,
      (forall c, required c <-> required' c) ->
      (forall c run, admissible c run <-> admissible' c run) ->
      (forall c run r, holds c run r <-> holds' c run r) ->
      (WF5 required admissible holds rules <-> WF5 required' admissible' holds' rules).
  Proof.
    intros req req' adm adm' hold hold' rules Hreq Hadm Hhold. split.
    - intros H c Hc. destruct (H c (proj2 (Hreq c) Hc)) as [run [Ha Hall]].
      exists run. split; [exact (proj1 (Hadm c run) Ha)|].
      apply Forall_forall. intros r Hr.
      exact (proj1 (Hhold c run r) (proj1 (Forall_forall _ _) Hall r Hr)).
    - intros H c Hc. destruct (H c (proj1 (Hreq c) Hc)) as [run [Ha Hall]].
      exists run. split; [exact (proj2 (Hadm c run) Ha)|].
      apply Forall_forall. intros r Hr.
      exact (proj2 (Hhold c run r) (proj1 (Forall_forall _ _) Hall r Hr)).
  Qed.

  (** Function level with its own kind of run: if the rules of a function read only the part
      [proj run] of the system's run, the system-level proof gives the function-level one. *)
  Theorem wf5_project :
    forall {RunF : Type} (required : Case -> Prop)
           (admissible : Case -> Run -> Prop) (holds : Case -> Run -> Rule -> Prop)
           (proj : Run -> RunF)
           (admissibleF : Case -> RunF -> Prop) (holdsF : Case -> RunF -> Rule -> Prop)
           rules part,
      incl part rules ->
      (forall c run, admissible c run -> admissibleF c (proj run)) ->
      (forall c run r, In r part -> holds c run r -> holdsF c (proj run) r) ->
      WF5 required admissible holds rules -> WF5 required admissibleF holdsF part.
  Proof.
    intros RunF req adm hold proj admF holdF rules part Hincl Hadm Hhold H c Hc.
    destruct (H c Hc) as [run [Ha Hall]].
    exists (proj run). split; [exact (Hadm c run Ha)|].
    apply Forall_forall. intros r Hr. apply Hhold; [exact Hr|].
    exact (proj1 (Forall_forall _ _) Hall r (Hincl r Hr)).
  Qed.
End Monotone.

(* ========================================================================= *)
(*                   PART III: CONDITIONS OF APPLICATION                     *)
(* ========================================================================= *)

(** A rule with its condition: when [applies] is met on the run, [demand] must be met. *)
Record CondRule (Case Run : Type) : Type := mkCondRule {
  applies : Case -> Run -> Prop;
  demand : Case -> Run -> Prop
}.
Arguments mkCondRule {Case Run}.
Arguments applies {Case Run}.
Arguments demand {Case Run}.

Definition cond_holds {Case Run : Type} (c : Case) (run : Run) (r : CondRule Case Run) : Prop :=
  applies r c run -> demand r c run.

Section Conditions.
  Context {Case Run : Type}.

  Lemma cond_rule_idle : forall (r : CondRule Case Run) c run,
    ~ applies r c run -> cond_holds c run r.
  Proof. intros r c run Hoff Hon. destruct (Hoff Hon). Qed.

  Lemma cond_rule_active : forall (r : CondRule Case Run) c run,
    applies r c run -> (cond_holds c run r <-> demand r c run).
  Proof.
    intros r c run Hon. split; [intro H; exact (H Hon)|intros H _; exact H].
  Qed.

  (** Two rules active on every admissible run of a case, with demands that exclude each
      other: the case cannot be served. *)
  Theorem active_clash_unservable :
    forall (admissible : Case -> Run -> Prop) (r1 r2 : CondRule Case Run) rules c,
      In r1 rules -> In r2 rules ->
      (forall run, admissible c run -> applies r1 c run /\ applies r2 c run) ->
      (forall run, demand r1 c run -> demand r2 c run -> False) ->
      unservable admissible cond_holds rules c.
  Proof.
    intros adm r1 r2 rules c H1 H2 Hon Hclash run Hadm Hall.
    destruct (Hon run Hadm) as [Ha1 Ha2].
    exact (Hclash run (proj1 (Forall_forall _ _) Hall r1 H1 Ha1)
                      (proj1 (Forall_forall _ _) Hall r2 H2 Ha2)).
  Qed.
End Conditions.

(** Modes: one rule asks for x = 0 in mode A, another for x = 1 in mode B. *)
Module Modes.
  Inductive Mode : Type := OnlyA | OnlyB | Both.

  Definition rule_A : CondRule Mode nat :=
    mkCondRule (fun m _ => m = OnlyA \/ m = Both) (fun _ x => x = 0).
  Definition rule_B : CondRule Mode nat :=
    mkCondRule (fun m _ => m = OnlyB \/ m = Both) (fun _ x => x = 1).
  Definition rules : list (CondRule Mode nat) := [rule_A; rule_B].

  Definition every_mode (_ : Mode) : Prop := True.
  Definition exclusive_modes (m : Mode) : Prop := m <> Both.
  Definition any_value (_ : Mode) (_ : nat) : Prop := True.

  Lemma only_A_served : serves any_value cond_holds rules OnlyA 0.
  Proof.
    split; [exact I|]. unfold rules, cond_holds.
    constructor; [cbn; intros _; reflexivity|].
    constructor; [cbn; intros [H|H]; discriminate H|constructor].
  Qed.

  Lemma only_B_served : serves any_value cond_holds rules OnlyB 1.
  Proof.
    split; [exact I|]. unfold rules, cond_holds.
    constructor; [cbn; intros [H|H]; discriminate H|].
    constructor; [cbn; intros _; reflexivity|constructor].
  Qed.

  (** Mutually exclusive modes: both are checked, and both are served. *)
  Theorem exclusive_modes_ok : WF5 exclusive_modes any_value cond_holds rules.
  Proof.
    intros m Hm. destruct m.
    - exists 0. exact only_A_served.
    - exists 1. exact only_B_served.
    - destruct (Hm eq_refl).
  Qed.

  (** A case in which both demands bear on one value. *)
  Theorem overlap_unservable : unservable any_value cond_holds rules Both.
  Proof.
    apply (active_clash_unservable any_value rule_A rule_B).
    - left. reflexivity.
    - right. left. reflexivity.
    - intros run _. split; right; reflexivity.
    - intros run H0 H1. cbn in H0, H1. lia.
  Qed.

  Theorem overlap_refutes : ~ WF5 every_mode any_value cond_holds rules.
  Proof.
    apply (wf5_refuted_by_case every_mode any_value cond_holds rules Both).
    - exact I.
    - exact overlap_unservable.
  Qed.

  (** One served mode is not enough when another required mode cannot be served. *)
  Theorem one_good_mode_not_enough :
    some_case_served every_mode any_value cond_holds rules /\
    ~ WF5 every_mode any_value cond_holds rules.
  Proof.
    split; [|exact overlap_refutes].
    exists OnlyA. split; [exact I|]. exists 0. exact only_A_served.
  Qed.

  (** The same rules pass or fail with the scope: the scope is part of the claim. *)
  Theorem scope_is_part_of_the_claim :
    WF5 exclusive_modes any_value cond_holds rules /\
    ~ WF5 every_mode any_value cond_holds rules.
  Proof. split; [exact exclusive_modes_ok|exact overlap_refutes]. Qed.
End Modes.

(** Stages: a run is a course of values over stages; a rule fixes the value at its stage. *)
Module Stages.
  Definition Course : Type := nat -> nat.
  Record StageRule : Type := mkStageRule { at_stage : nat; value : nat }.

  Definition stage_holds (_ : unit) (run : Course) (r : StageRule) : Prop :=
    run (at_stage r) = value r.
  Definition the_task (_ : unit) : Prop := True.
  Definition any_course (_ : unit) (_ : Course) : Prop := True.

  (** Opposite prescriptions for different stages are compatible. *)
  Theorem different_stages_compatible : forall s t v w, s <> t ->
    WF5 the_task any_course stage_holds [mkStageRule s v; mkStageRule t w].
  Proof.
    intros s t v w Hst c _. exists (fun n => if Nat.eqb n s then v else w).
    split; [exact I|].
    constructor.
    - unfold stage_holds. cbn. rewrite Nat.eqb_refl. reflexivity.
    - constructor; [|constructor]. unfold stage_holds. cbn.
      destruct (Nat.eqb_spec t s) as [E|N]; [destruct (Hst (eq_sym E))|reflexivity].
  Qed.

  (** Different prescriptions for one stage cannot be obeyed together. *)
  Theorem same_stage_clash : forall s v w, v <> w ->
    ~ WF5 the_task any_course stage_holds [mkStageRule s v; mkStageRule s w].
  Proof.
    intros s v w Hvw H. destruct (H tt I) as [run [_ Hall]].
    pose proof (Forall_inv Hall) as H1.
    pose proof (Forall_inv (Forall_inv_tail Hall)) as H2.
    unfold stage_holds in H1, H2. cbn in H1, H2. apply Hvw. congruence.
  Qed.
End Stages.

(* ========================================================================= *)
(*                   PART IV: THREE WORKSHOP RULES                           *)
(* ========================================================================= *)

(** The first workshop is due at least two machines, the second at least two, and at most
    [n] machines may be issued.  A machine goes to one workshop only: this is the form of the
    run, a pair of counts, and the total issued is their sum. *)
Module Workshops.
  Definition Distribution : Type := (nat * nat)%type.
  Inductive ShopRule : Type := First2 | Second2 | Limit (n : nat).

  Definition shop_holds (_ : unit) (d : Distribution) (r : ShopRule) : Prop :=
    match r with
    | First2 => 2 <= fst d
    | Second2 => 2 <= snd d
    | Limit n => fst d + snd d <= n
    end.
  Definition the_order (_ : unit) : Prop := True.
  Definition any_distribution (_ : unit) (_ : Distribution) : Prop := True.

  Definition ShopWF5 : list ShopRule -> Prop := WF5 the_order any_distribution shop_holds.
  Definition three_rules : list ShopRule := [First2; Second2; Limit 3].

  Local Ltac shop := repeat (constructor; [cbn; lia|]); constructor.

  Lemma shop_witness : forall rules d,
    Forall (shop_holds tt d) rules -> ShopWF5 rules.
  Proof. intros rules d H c _. destruct c. exists d. split; [exact I|exact H]. Qed.

  (** Any two of the three rules can be obeyed. *)
  Theorem first_second_ok : ShopWF5 [First2; Second2].
  Proof. apply (shop_witness _ (2, 2)). shop. Qed.

  Theorem first_limit_ok : ShopWF5 [First2; Limit 3].
  Proof. apply (shop_witness _ (2, 1)). shop. Qed.

  Theorem second_limit_ok : ShopWF5 [Second2; Limit 3].
  Proof. apply (shop_witness _ (1, 2)). shop. Qed.

  (** All three together ask for at least four machines. *)
  Theorem three_rules_need_four : forall n,
    ShopWF5 [First2; Second2; Limit n] <-> 4 <= n.
  Proof.
    intro n. split.
    - intro H. destruct (H tt I) as [[x y] [_ Hall]].
      pose proof (Forall_inv Hall) as H1.
      pose proof (Forall_inv (Forall_inv_tail Hall)) as H2.
      pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail Hall))) as H3.
      cbn in H1, H2, H3. lia.
    - intro Hn. apply (shop_witness _ (2, 2)). shop.
  Qed.

  Theorem three_rules_impossible : ~ ShopWF5 three_rules.
  Proof.
    intro H. apply (proj1 (three_rules_need_four 3)) in H. lia.
  Qed.

  (** One limit changed, three to four: the whole list is obeyed by (2, 2). *)
  Theorem limit_four_ok : ShopWF5 [First2; Second2; Limit 4].
  Proof. apply (proj2 (three_rules_need_four 4)). lia. Qed.

  (** Every part of the list that misses at least one of the three rules can be obeyed. *)
  Theorem any_proper_part_ok : forall part r,
    In r three_rules -> ~ In r part -> incl part three_rules -> ShopWF5 part.
  Proof.
    intros part r Hr Hout Hincl. unfold three_rules in Hr, Hincl.
    assert (Hcases : incl part [First2; Second2] \/
                     incl part [First2; Limit 3] \/
                     incl part [Second2; Limit 3]).
    { destruct Hr as [E|[E|[E|E]]]; [subst r|subst r|subst r|destruct E].
      - right. right. intros x Hx.
        destruct (Hincl x Hx) as [E|[E|[E|E]]]; [subst x|subst x|subst x|destruct E].
        + destruct (Hout Hx).
        + left. reflexivity.
        + right. left. reflexivity.
      - right. left. intros x Hx.
        destruct (Hincl x Hx) as [E|[E|[E|E]]]; [subst x|subst x|subst x|destruct E].
        + left. reflexivity.
        + destruct (Hout Hx).
        + right. left. reflexivity.
      - left. intros x Hx.
        destruct (Hincl x Hx) as [E|[E|[E|E]]]; [subst x|subst x|subst x|destruct E].
        + left. reflexivity.
        + right. left. reflexivity.
        + destruct (Hout Hx). }
    destruct Hcases as [H|[H|H]].
    - exact (wf5_restrict the_order any_distribution shop_holds _ part H first_second_ok).
    - exact (wf5_restrict the_order any_distribution shop_holds _ part H first_limit_ok).
    - exact (wf5_restrict the_order any_distribution shop_holds _ part H second_limit_ok).
  Qed.

  (** The parts do not give the whole: each rule alone, and each pair, can be obeyed; the
      three together cannot. *)
  Theorem parts_do_not_give_whole :
    each_rule_alone the_order any_distribution shop_holds three_rules /\
    ShopWF5 [First2; Second2] /\ ShopWF5 [First2; Limit 3] /\ ShopWF5 [Second2; Limit 3] /\
    ~ ShopWF5 three_rules.
  Proof.
    split; [|split; [exact first_second_ok|split; [exact first_limit_ok|
             split; [exact second_limit_ok|exact three_rules_impossible]]]].
    intros r Hr. apply (any_proper_part_ok [r] (match r with First2 => Second2 | _ => First2 end)).
    - destruct r; [right; left; reflexivity|left; reflexivity|left; reflexivity].
    - intros [E|E]; [destruct r; discriminate E|destruct E].
    - intros x [E|E]; [subst x; exact Hr|destruct E].
  Qed.

  (** The criterion does not ask for a unique run. *)
  Theorem limit_five_two_runs :
    serves any_distribution shop_holds [First2; Second2; Limit 5] tt (2, 2) /\
    serves any_distribution shop_holds [First2; Second2; Limit 5] tt (3, 2) /\
    (2, 2) <> (3, 2).
  Proof.
    split; [split; [exact I|shop]|split; [split; [exact I|shop]|discriminate]].
  Qed.

  (** The same demands written with triggers: "if a workshop gets machines, then at least
      two".  The run that issues nothing satisfies all of them. *)
  Definition triggered_rules : list (CondRule unit Distribution) :=
    [ mkCondRule (fun _ d => 1 <= fst d) (fun _ d => 2 <= fst d);
      mkCondRule (fun _ d => 1 <= snd d) (fun _ d => 2 <= snd d);
      mkCondRule (fun _ _ => 0 <= 0) (fun _ d => fst d + snd d <= 3) ].

  Theorem idle_run_passes :
    serves any_distribution cond_holds triggered_rules tt (0, 0).
  Proof.
    split; [exact I|]. unfold triggered_rules, cond_holds.
    repeat (constructor; [cbn; lia|]); constructor.
  Qed.

  (** The mandatory action belongs to the specification: both workshops must be supplied.
      Then the idle run is no longer admissible, and no run is left. *)
  Definition both_supplied (_ : unit) (d : Distribution) : Prop :=
    1 <= fst d /\ 1 <= snd d.

  Theorem mandatory_supply_removes_idle_run :
    ~ WF5 the_order both_supplied cond_holds triggered_rules.
  Proof.
    intro H. destruct (H tt I) as [[x y] [[Hx Hy] Hall]].
    pose proof (Forall_inv Hall) as H1.
    pose proof (Forall_inv (Forall_inv_tail Hall)) as H2.
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail Hall))) as H3.
    unfold cond_holds in H1, H2, H3. cbn in Hx, Hy, H1, H2, H3.
    specialize (H1 Hx). specialize (H2 Hy). specialize (H3 (le_n 0)). lia.
  Qed.
End Workshops.

(* ========================================================================= *)
(*                   PART V: THE FINITE BERRY LINE                           *)
(* ========================================================================= *)

(** The first two lines name 1 and 3.  The function of the third line: to name the first
    positive integer that is missing.  The rule of accounting decides the outcome: which
    version of the list the line consults.  A self-contained small model. *)
Module BerryFinite.
  Definition first_gap (named : nat -> Prop) (k : nat) : Prop :=
    1 <= k /\ ~ named k /\ forall j, 1 <= j -> j < k -> named j.

  Definition least_named (named : nat -> Prop) (k : nat) : Prop :=
    1 <= k /\ named k /\ forall j, 1 <= j -> named j -> k <= j.

  (** The next version of a list: one value entered. *)
  Definition added (previous : nat -> Prop) (v n : nat) : Prop := previous n \/ n = v.

  Lemma first_gap_unique : forall named a b,
    first_gap named a -> first_gap named b -> a = b.
  Proof.
    intros named a b [Ha [Na La]] [Hb [Nb Lb]].
    destruct (Nat.lt_trichotomy a b) as [H|[H|H]]; [|exact H|].
    - destruct (Na (Lb a Ha H)).
    - destruct (Nb (La b Hb H)).
  Qed.

  (** The gap is sought in the previous list.  Once its value is entered, the next version
      is another list, and its gap lies later: two states, two answers. *)
  Theorem new_gap_later : forall previous v k,
    first_gap previous v -> first_gap (added previous v) k -> v < k.
  Proof.
    intros previous v k [V [_ earlier]] [K [N _]].
    destruct (Nat.lt_trichotomy v k) as [H|[H|H]]; [exact H| |].
    - exfalso. apply N. right. symmetry. exact H.
    - exfalso. apply N. left. exact (earlier k K H).
  Qed.

  (** The line belongs to the list that determines its result: whatever [v] is offered, the
      line already names [v] there, while a gap must be named by no line.  For any previous
      list. *)
  Theorem no_self_inclusive_value : forall previous v,
    ~ first_gap (added previous v) v.
  Proof. intros previous v [_ [H _]]. apply H. right. reflexivity. Qed.

  (** The first two lines name 1 and 3. *)
  Definition old (n : nat) : Prop := n = 1 \/ n = 3.

  (** By the previous list: 2 fits, and only 2. *)
  Lemma old_gap : first_gap old 2.
  Proof.
    unfold first_gap, old. split; [lia|]. split; [lia|]. intros j H1 H2. lia.
  Qed.

  Lemma old_gap_unique : forall k, first_gap old k -> k = 2.
  Proof. intros k H. exact (first_gap_unique old k 2 H old_gap). Qed.

  (** After 2 is entered the first gap is 4. *)
  Lemma with_two : first_gap (added old 2) 4.
  Proof.
    unfold first_gap, added, old. split; [lia|]. split; [lia|].
    intros j H1 H2. lia.
  Qed.

  Lemma versions_differ : added old 2 2 /\ ~ old 2.
  Proof. unfold added, old. lia. Qed.

  (** Control: the whole list is kept, and the least positive NAMED number is sought.  Whatever
      the third line names, even zero, the answer is 1, given by the first line.  A reference to
      the whole list does not by itself give a contradiction. *)
  Theorem positive_control : forall v k, least_named (added old v) k <-> k = 1.
  Proof.
    intros v k. split.
    - intros [H [_ least]].
      assert (N : added old v 1) by (left; left; reflexivity).
      specialize (least 1 (le_n 1) N). lia.
    - intro E. subst k. split; [exact (le_n 1)|].
      split; [left; left; reflexivity|]. intros j H1 _. exact H1.
  Qed.

  (** The same as rules of ONE function, read by the common criterion.  A run of the third
      line: the version of the list it consults and the number it names. *)
  Record Answer : Type := mkAnswer { consulted : nat -> Prop; number : nat }.

  Inductive LineRule : Type :=
  | ConsultPrevious   (* the list consulted is the previous one *)
  | ConsultOwnList    (* the list consulted counts the line's own answer *)
  | NameFirstGap      (* the number named is the first gap of the list consulted *)
  | NameLeastNamed.   (* the number named is the least number named in the list consulted *)

  Definition line_holds (_ : unit) (a : Answer) (r : LineRule) : Prop :=
    match r with
    | ConsultPrevious => forall n, consulted a n <-> old n
    | ConsultOwnList => forall n, consulted a n <-> added old (number a) n
    | NameFirstGap => first_gap (consulted a) (number a)
    | NameLeastNamed => least_named (consulted a) (number a)
    end.
  Definition the_line (_ : unit) : Prop := True.
  Definition any_answer (_ : unit) (_ : Answer) : Prop := True.

  Definition LineWF5 : list LineRule -> Prop := WF5 the_line any_answer line_holds.

  Theorem berry_previous_list_ok : LineWF5 [ConsultPrevious; NameFirstGap].
  Proof.
    intros c _. exists (mkAnswer old 2). split; [exact I|].
    constructor; [exact (fun n => iff_refl (old n))|].
    constructor; [exact old_gap|constructor].
  Qed.

  Theorem berry_same_list_impossible : ~ LineWF5 [ConsultOwnList; NameFirstGap].
  Proof.
    intro H. destruct (H tt I) as [a [_ Hall]].
    pose proof (Forall_inv Hall) as Hlist.
    pose proof (Forall_inv (Forall_inv_tail Hall)) as Hgap.
    cbn in Hlist, Hgap. destruct Hgap as [_ [Hn _]].
    apply Hn. apply (proj2 (Hlist (number a))). right. reflexivity.
  Qed.

  Theorem berry_least_named_ok : LineWF5 [ConsultOwnList; NameLeastNamed].
  Proof.
    intros c _. exists (mkAnswer (added old 1) 1). split; [exact I|].
    constructor; [exact (fun n => iff_refl (added old 1 n))|].
    constructor; [exact (proj2 (positive_control 1 1) eq_refl)|constructor].
  Qed.

  (** Each of the two clashing rules can be obeyed alone: the incompatibility arises inside
      the rules of one function. *)
  Theorem berry_each_rule_alone : LineWF5 [ConsultOwnList] /\ LineWF5 [NameFirstGap].
  Proof.
    split.
    - intros c _. exists (mkAnswer (added old 0) 0). split; [exact I|].
      constructor; [exact (fun n => iff_refl (added old 0 n))|constructor].
    - intros c _. exists (mkAnswer old 2). split; [exact I|].
      constructor; [exact old_gap|constructor].
  Qed.
End BerryFinite.

(* ========================================================================= *)
(*                   PART VI: A BOUNDED BOOLEAN CHECK                        *)
(* ========================================================================= *)

(** Bounds of the automation, stated in the types: a finite list of cases, a finite list of
    candidate runs for each case, rules decided by a Boolean function. *)
Section FiniteCheck.
  Context {Case Run Rule : Type}.
  Variable cases : list Case.
  Variable candidates : Case -> list Run.
  Variable holdsb : Case -> Run -> Rule -> bool.

  Definition run_passes (rules : list Rule) (c : Case) (run : Run) : bool :=
    forallb (holdsb c run) rules.

  Definition wf5_check (rules : list Rule) : bool :=
    forallb (fun c => existsb (run_passes rules c) (candidates c)) cases.

  (** Inside these bounds the check is the criterion. *)
  Theorem wf5_check_correct : forall rules,
    wf5_check rules = true <->
    WF5 (fun c => In c cases) (fun c run => In run (candidates c))
        (fun c run r => holdsb c run r = true) rules.
  Proof.
    intro rules. unfold wf5_check, run_passes. split.
    - intros H c Hc.
      pose proof (proj1 (forallb_forall _ _) H c Hc) as Hex.
      apply existsb_exists in Hex. destruct Hex as [run [Hin Hok]].
      exists run. split; [exact Hin|].
      apply Forall_forall. intros r Hr.
      exact (proj1 (forallb_forall _ _) Hok r Hr).
    - intro H. apply forallb_forall. intros c Hc.
      destruct (H c Hc) as [run [Hin Hall]].
      apply existsb_exists. exists run. split; [exact Hin|].
      apply forallb_forall. intros r Hr.
      exact (proj1 (Forall_forall _ _) Hall r Hr).
  Qed.
End FiniteCheck.

(** The check run on the workshops, over the grid of distributions 0..4 by 0..4.  What it
    decides is the criterion for runs on this grid.  The statement for all distributions is
    [Workshops.three_rules_need_four], proved by arithmetic. *)
Module WorkshopGrid.
  Import Workshops.

  Definition shop_holdsb (_ : unit) (d : Distribution) (r : ShopRule) : bool :=
    match r with
    | First2 => Nat.leb 2 (fst d)
    | Second2 => Nat.leb 2 (snd d)
    | Limit n => Nat.leb (fst d + snd d) n
    end.

  Lemma shop_holdsb_spec : forall c d r, shop_holdsb c d r = true <-> shop_holds c d r.
  Proof.
    intros c d r. destruct r.
    - exact (Nat.leb_le 2 (fst d)).
    - exact (Nat.leb_le 2 (snd d)).
    - exact (Nat.leb_le (fst d + snd d) n).
  Qed.

  Definition grid (_ : unit) : list Distribution :=
    list_prod (seq 0 5) (seq 0 5).

  Definition grid_check (rules : list ShopRule) : bool :=
    wf5_check [tt] grid shop_holdsb rules.

  Lemma grid_rejects_three_rules : grid_check three_rules = false.
  Proof. vm_compute. reflexivity. Qed.

  Lemma grid_accepts_limit_four : grid_check [First2; Second2; Limit 4] = true.
  Proof. vm_compute. reflexivity. Qed.

  (** The computed answer, read as the criterion on the grid. *)
  Theorem three_rules_fail_on_grid :
    ~ WF5 (fun c => In c [tt]) (fun c d => In d (grid c)) shop_holds three_rules.
  Proof.
    intro H.
    assert (Hb : WF5 (fun c => In c [tt]) (fun c d => In d (grid c))
                     (fun c d r => shop_holdsb c d r = true) three_rules).
    { apply (proj2 (wf5_ext _ _ _ _ _ _ three_rules
               (fun c => iff_refl _) (fun c d => iff_refl _) shop_holdsb_spec)).
      exact H. }
    apply (proj2 (wf5_check_correct [tt] grid shop_holdsb three_rules)) in Hb.
    change (grid_check three_rules = true) in Hb.
    rewrite grid_rejects_three_rules in Hb. discriminate Hb.
  Qed.
End WorkshopGrid.

(* ========================================================================= *)
(*                   PART VII: THE FIFTH CONDITION OF WELL-FORMEDNESS        *)
(* ========================================================================= *)

(** The rules of a project, with what is needed to read them. *)
Record ProjectSpec : Type := mkProjectSpec {
  ps_Case : Type;
  ps_Run : Type;
  ps_Rule : Type;
  ps_required : ps_Case -> Prop;
  ps_admissible : ps_Case -> ps_Run -> Prop;
  ps_holds : ps_Case -> ps_Run -> ps_Rule -> Prop;
  ps_rules : list ps_Rule
}.

Definition spec_consistent (sp : ProjectSpec) : Prop :=
  WF5 (ps_required sp) (ps_admissible sp) (ps_holds sp) (ps_rules sp).

(** The workshops as a specification, with the limit as a parameter. *)
Definition shop_spec (limit : nat) : ProjectSpec :=
  mkProjectSpec unit Workshops.Distribution Workshops.ShopRule
    Workshops.the_order Workshops.any_distribution Workshops.shop_holds
    [Workshops.First2; Workshops.Second2; Workshops.Limit limit].

Lemma shop_spec_consistent_iff : forall n, spec_consistent (shop_spec n) <-> 4 <= n.
Proof. intro n. exact (Workshops.three_rules_need_four n). Qed.

(** The four structural conditions of Roles.v and the fifth beside them. *)
Record ERR_WellFormed_5 : Type := mkWF5 {
  wf5_structure : ERR_WellFormed_Full;
  wf5_spec : ProjectSpec;
  wf5_consistent : spec_consistent wf5_spec
}.

(** What a well-formed construction gives: every required case has one common run. *)
Theorem well_formed_5_serves : forall (w : ERR_WellFormed_5) c,
  ps_required (wf5_spec w) c ->
  exists run, ps_admissible (wf5_spec w) c run /\
              forall r, In r (ps_rules (wf5_spec w)) -> ps_holds (wf5_spec w) c run r.
Proof.
  intros w c Hc.
  exact (wf5_common_run (ps_required (wf5_spec w)) (ps_admissible (wf5_spec w))
           (ps_holds (wf5_spec w)) (ps_rules (wf5_spec w)) c (wf5_consistent w) Hc).
Qed.

Theorem inconsistent_spec_not_well_formed : forall sp,
  ~ spec_consistent sp -> forall w : ERR_WellFormed_5, wf5_spec w <> sp.
Proof. intros sp Hno w E. apply Hno. rewrite <- E. exact (wf5_consistent w). Qed.

(** Whatever construction satisfies the four conditions, it can be completed with rules that
    are obeyed together, and it cannot be completed with the three workshop rules.  The four
    conditions do not decide the fifth. *)
Theorem four_conditions_do_not_decide_fifth : forall wf4 : ERR_WellFormed_Full,
  (exists w, wf5_structure w = wf4 /\ wf5_spec w = shop_spec 4) /\
  (forall w, wf5_structure w = wf4 -> wf5_spec w <> shop_spec 3).
Proof.
  intro wf4. split.
  - exists (mkWF5 wf4 (shop_spec 4) (proj2 (shop_spec_consistent_iff 4) (le_n 4))).
    split; reflexivity.
  - intros w _. apply inconsistent_spec_not_well_formed.
    intro H. apply (proj1 (shop_spec_consistent_iff 3)) in H. lia.
Qed.

(* ========================================================================= *)
(*                   PART VIII: ADMISSION TO THE APPOINTMENT                 *)
(* ========================================================================= *)

Section Admission.
  Context {L : Level} {Sys : System L}.

  (** A checked project: a plan of role slots, a specification of rules, the function (role)
      each rule is labelled with — [None] is meant for a rule that links functions or sets a
      common limit, and the record accepts any labels — and the proof of WF5 for the list. *)
  Record CheckedProject : Type := mkCheckedProject {
    cp_plan : ConcreteRoles.Plan Sys;
    cp_spec : ProjectSpec;
    cp_function : ps_Rule cp_spec -> option (ConcreteRoles.Key Sys cp_plan);
    cp_consistent : spec_consistent cp_spec
  }.

  Definition concerns (P : CheckedProject) (r : ConcreteRoles.Key Sys (cp_plan P))
      (rule : ps_Rule (cp_spec P)) : bool :=
    match cp_function P rule with
    | Some k => if ConcreteRoles.key_eq (cp_plan P) k r then true else false
    | None => false
    end.

  (** The rules of the function of one role. *)
  Definition rules_of (P : CheckedProject) (r : ConcreteRoles.Key Sys (cp_plan P))
      : list (ps_Rule (cp_spec P)) :=
    filter (concerns P r) (ps_rules (cp_spec P)).

  (** Function level from the system level: for every role of the plan the rules of its
      function can be obeyed together. *)
  Theorem function_rules_consistent : forall (P : CheckedProject) r,
    WF5 (ps_required (cp_spec P)) (ps_admissible (cp_spec P)) (ps_holds (cp_spec P))
        (rules_of P r).
  Proof.
    intros P r.
    apply (wf5_restrict (ps_required (cp_spec P)) (ps_admissible (cp_spec P))
             (ps_holds (cp_spec P)) (ps_rules (cp_spec P)) (rules_of P r)).
    - apply incl_filter.
    - exact (cp_consistent P).
  Qed.

  (** The appointment through the checked project: the old [fill], on the plan of the
      record that carries the proof. *)
  Definition checked_fill (P : CheckedProject)
      (s : ConcreteRoles.State (cp_plan P)) (r : ConcreteRoles.Key Sys (cp_plan P))
      (e : ElemOf L Sys)
      (free : ConcreteRoles.occupant (cp_plan P) s r = None)
      (ok : ConcreteRoles.eligible (cp_plan P) r e) : ConcreteRoles.State (cp_plan P) :=
    ConcreteRoles.fill (cp_plan P) s r e free ok.

  Theorem checked_fill_is_fill : forall P s r e free ok,
    checked_fill P s r e free ok = ConcreteRoles.fill (cp_plan P) s r e free ok.
  Proof. reflexivity. Qed.

  (** The admission concerns the same project: the slot filled belongs to the plan of [P],
      and the common run exists for the rules of [P]. *)
  Theorem admission_carries_consistency : forall P s r e free ok,
    ConcreteRoles.occupant (cp_plan P) (checked_fill P s r e free ok) r = Some e /\
    forall c, ps_required (cp_spec P) c ->
      exists run, forall part, incl part (ps_rules (cp_spec P)) ->
        serves (ps_admissible (cp_spec P)) (ps_holds (cp_spec P)) part c run.
  Proof.
    intros P s r e free ok. split.
    - apply ConcreteRoles.fill_at.
    - intros c Hc.
      exact (wf5_common_run_restricts (ps_required (cp_spec P)) (ps_admissible (cp_spec P))
               (ps_holds (cp_spec P)) (ps_rules (cp_spec P)) c (cp_consistent P) Hc).
  Qed.

  (** For rules that cannot be obeyed together there is no checked project, whatever the
      plan and whoever would be selected. *)
  Theorem no_project_for_inconsistent_rules : forall sp,
    ~ spec_consistent sp -> forall P : CheckedProject, cp_spec P <> sp.
  Proof. intros sp Hno P E. apply Hno. rewrite <- E. exact (cp_consistent P). Qed.

  Corollary three_workshop_rules_admit_no_project :
    forall P : CheckedProject, cp_spec P <> shop_spec 3.
  Proof.
    apply no_project_for_inconsistent_rules.
    intro H. apply (proj1 (shop_spec_consistent_iff 3)) in H. lia.
  Qed.

  (** With the limit of four the project exists over any plan.  Whether four machines are at
      hand and who distributes them is settled separately. *)
  Theorem limit_four_project_exists : forall plan : ConcreteRoles.Plan Sys,
    exists P : CheckedProject, cp_plan P = plan /\ cp_spec P = shop_spec 4.
  Proof.
    intro plan.
    exists (mkCheckedProject plan (shop_spec 4) (fun _ => None)
              (proj2 (shop_spec_consistent_iff 4) (le_n 4))).
    split; reflexivity.
  Qed.
End Admission.

(* ========================================================================= *)
(*        PART IX: RULES AS CONSTRAINTS AND THE LAW OF NON-CONTRADICTION      *)
(* ========================================================================= *)

(** A rule is a constraint on the run, and the list of rules is a list of constraints.  The
    logical check of the whole list against the Law of Non-Contradiction: in no required case
    does the list entail a statement about the run together with its negation.  (Author's
    thought of 21.12.2026.) *)

Section ConstraintReading.
  Context {Case Run Rule : Type}.
  Variable required : Case -> Prop.
  Variable admissible : Case -> Run -> Prop.
  Variable holds : Case -> Run -> Rule -> Prop.

  (** The list of constraints entails a statement about the run of a case. *)
  Definition entails (rules : list Rule) (c : Case) (Q : Run -> Prop) : Prop :=
    forall run, serves admissible holds rules c run -> Q run.

  (** The whole list agrees with the Law of Non-Contradiction. *)
  Definition noncontradictory (rules : list Rule) : Prop :=
    forall c, required c -> forall Q : Run -> Prop,
      ~ (entails rules c Q /\ entails rules c (fun run => ~ Q run)).

  (** The list contradicts itself in a case exactly when no admissible run of that case
      satisfies all of it. *)
  Lemma contradiction_iff_unservable : forall rules c,
    (exists Q, entails rules c Q /\ entails rules c (fun run => ~ Q run)) <->
    unservable admissible holds rules c.
  Proof.
    intros rules c. split.
    - intros [Q [H1 H2]] run Hadm Hall.
      exact (H2 run (conj Hadm Hall) (H1 run (conj Hadm Hall))).
    - intro Hno. exists (fun _ => True). split.
      + intros run _. exact I.
      + intros run [Hadm Hall] _. exact (Hno run Hadm Hall).
  Qed.

  (** The common run is the ground: a list that can be obeyed entails no contradiction. *)
  Theorem wf5_noncontradictory : forall rules,
    WF5 required admissible holds rules -> noncontradictory rules.
  Proof.
    intros rules H c Hc Q [H1 H2]. destruct (H c Hc) as [run Hrun].
    exact (H2 run Hrun (H1 run Hrun)).
  Qed.

  (** What Non-Contradiction alone says: the absence of a common run is impossible.  The run
      itself is not yet shown. *)
  Theorem noncontradictory_iff_not_not : forall rules,
    noncontradictory rules <->
    forall c, required c -> ~ ~ exists run, serves admissible holds rules c run.
  Proof.
    intro rules. split.
    - intros H c Hc Hnex. apply (H c Hc (fun _ => True)). split.
      + intros run _. exact I.
      + intros run Hrun _. apply Hnex. exists run. exact Hrun.
    - intros H c Hc Q [H1 H2]. apply (H c Hc). intros [run Hrun].
      exact (H2 run Hrun (H1 run Hrun)).
  Qed.
End ConstraintReading.

(** The price of the converse.  From Non-Contradiction to the common run one passes by removing
    a double negation, and for all lists together the converse is exactly that principle.  It
    is stated here as a premise; no axiom is used. *)
Theorem noncontradictory_gives_wf5_under_dne :
  (forall P : Prop, ~ ~ P -> P) ->
  forall (Case Run Rule : Type) (required : Case -> Prop)
         (admissible : Case -> Run -> Prop) (holds : Case -> Run -> Rule -> Prop)
         (rules : list Rule),
    noncontradictory required admissible holds rules -> WF5 required admissible holds rules.
Proof.
  intros dne Case Run Rule required admissible holds rules H c Hc. apply dne.
  exact (proj1 (noncontradictory_iff_not_not required admissible holds rules) H c Hc).
Qed.

Theorem converse_for_all_lists_is_dne :
  (forall (Case Run Rule : Type) (required : Case -> Prop)
          (admissible : Case -> Run -> Prop) (holds : Case -> Run -> Rule -> Prop)
          (rules : list Rule),
     noncontradictory required admissible holds rules ->
     WF5 required admissible holds rules) ->
  forall P : Prop, ~ ~ P -> P.
Proof.
  intros H P HnnP.
  (* a specification with no rules whose runs are the proofs of P *)
  assert (Hnc : noncontradictory (fun _ : unit => True) (fun (_ : unit) (_ : P) => True)
                  (fun (_ : unit) (_ : P) (_ : unit) => True) []).
  { intros c _ Q [H1 H2]. apply HnnP. intro p.
    exact (H2 p (conj I (Forall_nil _)) (H1 p (conj I (Forall_nil _)))). }
  destruct (H unit P unit _ _ _ [] Hnc tt I) as [p _]. exact p.
Qed.

(** Checking the pairs does not check the list: every pair of the three workshop constraints
    is free of contradiction, and the whole list contradicts itself. *)
Theorem pairs_do_not_decide_the_list :
  noncontradictory Workshops.the_order Workshops.any_distribution Workshops.shop_holds
                   [Workshops.First2; Workshops.Second2] /\
  noncontradictory Workshops.the_order Workshops.any_distribution Workshops.shop_holds
                   [Workshops.First2; Workshops.Limit 3] /\
  noncontradictory Workshops.the_order Workshops.any_distribution Workshops.shop_holds
                   [Workshops.Second2; Workshops.Limit 3] /\
  ~ noncontradictory Workshops.the_order Workshops.any_distribution Workshops.shop_holds
                     Workshops.three_rules.
Proof.
  split; [exact (wf5_noncontradictory _ _ _ _ Workshops.first_second_ok)|].
  split; [exact (wf5_noncontradictory _ _ _ _ Workshops.first_limit_ok)|].
  split; [exact (wf5_noncontradictory _ _ _ _ Workshops.second_limit_ok)|].
  intro H.
  apply (proj1 (noncontradictory_iff_not_not _ _ _ _) H tt I). intro Hex.
  apply Workshops.three_rules_impossible. intros [] _. exact Hex.
Qed.

(** In a well-formed construction the list of rules entails no statement together with its
    negation.  This takes the place of the former corollary of Roles.v whose conclusion was
    True. *)
Theorem well_formed_no_contradiction : forall (w : ERR_WellFormed_5) c,
  ps_required (wf5_spec w) c ->
  forall Q : ps_Run (wf5_spec w) -> Prop,
    ~ (entails (ps_admissible (wf5_spec w)) (ps_holds (wf5_spec w))
               (ps_rules (wf5_spec w)) c Q /\
       entails (ps_admissible (wf5_spec w)) (ps_holds (wf5_spec w))
               (ps_rules (wf5_spec w)) c (fun run => ~ Q run)).
Proof.
  intros w c Hc Q.
  exact (wf5_noncontradictory (ps_required (wf5_spec w)) (ps_admissible (wf5_spec w))
           (ps_holds (wf5_spec w)) (ps_rules (wf5_spec w)) (wf5_consistent w) c Hc Q).
Qed.

(* ========================================================================= *)
(*        PART X: THE ORDER OF DETERMINATION AND THE STATUSES                *)
(* ========================================================================= *)

(** Condition 4 of Roles.v asks for an order of determination.  A dependency is a deterministic
    dependence of construction (author's word of 21.12.2026): the item is determined through
    what it depends on.  Here is what the order gives.  Each item has a rule that yields its
    status from the statuses of the items it depends on; with an order of determination every
    status is determined, and in exactly one way. *)

Section StatusDetermination.
  Variable St : Type.
  Variable d0 : St.
  Variable deps : list Dependency.
  (** The rule of an item: its status from the statuses of the others. *)
  Variable rule : nat -> (nat -> St) -> St.

  Definition status_reads (i j : nat) : Prop :=
    exists d, In d deps /\ dep_from d = i /\ dep_to d = j.

  (** The rule of an item reads only what the item depends on. *)
  Definition status_rule_local : Prop := forall i s1 s2,
    (forall j, status_reads i j -> s1 j = s2 j) -> rule i s1 = rule i s2.

  (** Every status is the one its rule yields. *)
  Definition statuses_determined (s : nat -> St) : Prop := forall i, s i = rule i s.

  Hypothesis Hlocal : status_rule_local.
  Variable rank : nat -> nat.
  Hypothesis rank_ok : ranked_by rank deps.

  (** Determination step by step: after k steps every item of rank below k has its status. *)
  Fixpoint status_approx (k : nat) : nat -> St :=
    match k with
    | O => fun _ => d0
    | S k' => fun i => rule i (status_approx k')
    end.

  Lemma status_reads_rank : forall i j, status_reads i j -> rank j < rank i.
  Proof. intros i j [d [Hd [E1 E2]]]. subst. exact (rank_ok d Hd). Qed.

  Lemma status_approx_step : forall k i,
    rank i < k -> status_approx (S k) i = status_approx k i.
  Proof.
    induction k as [|k IH]; intros i Hi.
    - lia.
    - change (rule i (status_approx (S k)) = rule i (status_approx k)).
      apply Hlocal. intros j Hj. apply IH. pose proof (status_reads_rank i j Hj). lia.
  Qed.

  Lemma status_approx_stable : forall m k i,
    rank i < k -> status_approx (k + m) i = status_approx k i.
  Proof.
    induction m as [|m IH]; intros k i Hi.
    - rewrite Nat.add_0_r. reflexivity.
    - rewrite Nat.add_succ_r.
      transitivity (status_approx (k + m) i);
        [apply status_approx_step; lia | exact (IH k i Hi)].
  Qed.

  (** The status of an item: reached one step after its rank. *)
  Definition status_by_order (i : nat) : St := status_approx (S (rank i)) i.

  Lemma status_by_order_agrees : forall i j,
    status_reads i j -> status_approx (rank i) j = status_by_order j.
  Proof.
    intros i j Hj. pose proof (status_reads_rank i j Hj) as Hr. unfold status_by_order.
    replace (rank i) with (S (rank j) + (rank i - S (rank j))) by lia.
    apply status_approx_stable. lia.
  Qed.

  Theorem status_by_order_determined : statuses_determined status_by_order.
  Proof.
    intro i. change (rule i (status_approx (rank i)) = rule i status_by_order).
    apply Hlocal. intros j Hj. exact (status_by_order_agrees i j Hj).
  Qed.

  Theorem status_by_order_unique : forall s',
    statuses_determined s' -> forall i, s' i = status_by_order i.
  Proof.
    intros s' Hs'.
    assert (H : forall n i, rank i < n -> s' i = status_by_order i).
    { induction n as [|n IH]; intros i Hi.
      - lia.
      - transitivity (rule i s'); [exact (Hs' i)|].
        transitivity (rule i status_by_order);
          [|symmetry; exact (status_by_order_determined i)].
        apply Hlocal. intros j Hj. apply IH.
        pose proof (status_reads_rank i j Hj). lia. }
    intro i. exact (H (S (rank i)) i (Nat.lt_succ_diag_r _)).
  Qed.
End StatusDetermination.

(** With an order of determination every status is determined, and in exactly one way. *)
Theorem ordered_statuses_determined :
  forall (St : Type) (d0 : St) deps (rule : nat -> (nat -> St) -> St),
    status_rule_local St deps rule -> deps_acyclic deps ->
    exists s, statuses_determined St rule s /\
              forall s', statuses_determined St rule s' -> forall i, s' i = s i.
Proof.
  intros St d0 deps rule Hlocal [rank Hrank].
  exists (status_by_order St d0 rule rank). split.
  - exact (status_by_order_determined St d0 deps rule Hlocal rank Hrank).
  - exact (status_by_order_unique St d0 deps rule Hlocal rank Hrank).
Qed.

(** The same over the dependencies of a well-formed construction. *)
Theorem wf4_statuses_determined :
  forall (wf : ERR_WellFormed_Full) (St : Type) (d0 : St)
         (rule : nat -> (nat -> St) -> St),
    status_rule_local St (wf4_deps wf) rule ->
    exists s, statuses_determined St rule s /\
              forall s', statuses_determined St rule s' -> forall i, s' i = s i.
Proof.
  intros wf St d0 rule Hlocal.
  exact (ordered_statuses_determined St d0 (wf4_deps wf) rule Hlocal (wf4_cond4 wf)).
Qed.

(** A circle through negation: "this is false".  No status. *)
Definition liar_rule (i : nat) (s : nat -> bool) : bool :=
  match i with O => negb (s 0) | _ => false end.

Lemma liar_rule_local : status_rule_local bool [mkDep 0 0 Dep_Horizontal] liar_rule.
Proof.
  intros [|i] s1 s2 H; [|reflexivity]. cbn. f_equal. apply H.
  exists (mkDep 0 0 Dep_Horizontal). split; [left; reflexivity | split; reflexivity].
Qed.

Theorem liar_no_status : ~ exists s, statuses_determined bool liar_rule s.
Proof. intros [s H]. specialize (H 0). cbn in H. destruct (s 0); discriminate. Qed.

(** A circle through identity: "this is true".  Two statuses, and no ground to choose. *)
Definition truth_teller_rule (i : nat) (s : nat -> bool) : bool :=
  match i with O => s 0 | _ => false end.

Theorem truth_teller_two_statuses :
  statuses_determined bool truth_teller_rule (fun _ => false) /\
  statuses_determined bool truth_teller_rule
    (fun i => match i with O => true | _ => false end).
Proof. split; intros [|i]; reflexivity. Qed.

(** A circle in two steps: "the next one is false" and "the previous one is true". *)
Definition pair_deps : list Dependency :=
  [mkDep 0 1 Dep_Horizontal; mkDep 1 0 Dep_Horizontal].

Definition pair_rule (i : nat) (s : nat -> bool) : bool :=
  match i with O => negb (s 1) | S O => s 0 | _ => false end.

Lemma pair_rule_local : status_rule_local bool pair_deps pair_rule.
Proof.
  intros [|[|i]] s1 s2 H; [| |reflexivity]; cbn.
  - f_equal. apply H. exists (mkDep 0 1 Dep_Horizontal).
    split; [left; reflexivity | split; reflexivity].
  - apply H. exists (mkDep 1 0 Dep_Horizontal).
    split; [right; left; reflexivity | split; reflexivity].
Qed.

Theorem pair_no_status : ~ exists s, statuses_determined bool pair_rule s.
Proof.
  intros [s H]. pose proof (H 0) as H0. pose proof (H 1) as H1.
  cbn in H0, H1. rewrite H1 in H0. destruct (s 0); discriminate.
Qed.

(** The circle in two steps passes the former weak check and has no order of determination:
    the present condition 4 rejects it, the former one let it through. *)
Theorem pair_passes_weak_check_only : no_direct_loop pair_deps /\ ~ deps_acyclic pair_deps.
Proof.
  split.
  - intros [idx H]. cbn in H. destruct H as [H|[H|H]]; [congruence|congruence|exact H].
  - intro H. apply (acyclic_no_return pair_deps H 0).
    exact (dp_more pair_deps (mkDep 0 1 Dep_Horizontal) 0 (or_introl eq_refl)
             (dp_one pair_deps (mkDep 1 0 Dep_Horizontal) (or_intror (or_introl eq_refl)))).
Qed.

(** The rules of the statuses as a list checked by WF5. *)
Definition status_spec (St : Type) (rule : nat -> (nat -> St) -> St)
    (items : list nat) : ProjectSpec :=
  mkProjectSpec unit (nat -> St) nat (fun _ => True) (fun _ _ => True)
                (fun _ s i => s i = rule i s) items.

(** Condition 4 gives the fifth condition for the rules of the statuses. *)
Theorem ordered_status_rules_consistent :
  forall (St : Type) (d0 : St) deps (rule : nat -> (nat -> St) -> St) items,
    status_rule_local St deps rule -> deps_acyclic deps ->
    spec_consistent (status_spec St rule items).
Proof.
  intros St d0 deps rule items Hlocal Hord.
  destruct (ordered_statuses_determined St d0 deps rule Hlocal Hord) as [s [Hs _]].
  intros c _. exists s. split; [exact I|].
  apply Forall_forall. intros i _. exact (Hs i).
Qed.

(** The rule of the liar, taken as a list of one constraint, does not pass the check. *)
Theorem liar_rules_inconsistent : ~ spec_consistent (status_spec bool liar_rule [0]).
Proof.
  intro H. destruct (H tt I) as [s [_ Hall]].
  pose proof (Forall_inv Hall) as H0. cbn in H0. destruct (s 0); discriminate.
Qed.

(* ========================================================================= *)
(*        PART XI: THE REFEREE POOL — LEVELS AND ORDER ON ONE EXAMPLE        *)
(* ========================================================================= *)

(** Author's word of 21.12.2026: the system "game" takes from the pool "referee" of the system
    "tournament".  The pool is a role of the tournament; the referee's place of the game is
    filled from it.  The example checks three things on this construction: the taking from
    the pool, the order of levels in every filling, and the order of determination. *)

Module RefereePool.
  (** People are numbered; the tournament and the game count them by the same numbers. *)
  Lemma L1_lt_L4 : L1 << L4_level.
  Proof. exact (level_lt_trans L1 L3 L4_level L1_lt_L3 (or_introl eq_refl)). Qed.

  Definition tournament_sys : System L4_level := {|
    sys_criterion := {| crit_domain := nat; crit_predicate := fun _ => True;
                        crit_level_witness := L1; crit_level_valid := L1_lt_L4 |};
    sys_pos_bound := Unbounded;
    sys_uniqueness := UniquePerRole;
  |}.

  Definition game_sys : System L3 := {|
    sys_criterion := {| crit_domain := nat; crit_predicate := fun _ => True;
                        crit_level_witness := L1; crit_level_valid := L1_lt_L3 |};
    sys_pos_bound := Unbounded;
    sys_uniqueness := UniquePerRole;
  |}.

  (** The pool "referee" of the tournament: two places. *)
  Definition tournament_plan : ConcreteRoles.Plan tournament_sys.
  Proof.
    refine (ConcreteRoles.make_plan tournament_sys bool
              (fun r : bool => mkRoleSpec nat (if r then 0 else 1) (fun _ => True) Optional)
              _ _).
    - intros [|] [|] E; cbn in E; try reflexivity; discriminate E.
    - intro r. right. reflexivity.
  Defined.

  Definition in_pool (ts : ConcreteRoles.State tournament_plan) (e : nat) : Prop :=
    exists place, ConcreteRoles.occupant tournament_plan ts place = Some e.

  (** The game: one referee's place, and the requirement of the role is to stand in the pool
      of the tournament. *)
  Definition game_plan (ts : ConcreteRoles.State tournament_plan)
      : ConcreteRoles.Plan game_sys.
  Proof.
    refine (ConcreteRoles.make_plan game_sys unit
              (fun _ : unit => mkRoleSpec nat 0 (in_pool ts) Optional) _ _).
    - intros [] [] _. reflexivity.
    - intro r. right. reflexivity.
  Defined.

  (** The game takes from the pool: whoever stands at the referee's place of the game stands
      in the pool of the tournament. *)
  Theorem game_referee_from_pool :
    forall ts (gs : ConcreteRoles.State (game_plan ts)) e,
      ConcreteRoles.occupant (game_plan ts) gs tt = Some e -> in_pool ts e.
  Proof.
    intros ts gs e H.
    exact (proj2 (ConcreteRoles.qualified (game_plan ts) gs tt e H)).
  Qed.

  (** Every member of the pool can be taken. *)
  Theorem pool_member_can_be_taken : forall ts e, in_pool ts e ->
    exists gs : ConcreteRoles.State (game_plan ts),
      ConcreteRoles.occupant (game_plan ts) gs tt = Some e.
  Proof.
    intros ts e H.
    exists (ConcreteRoles.fill (game_plan ts) (ConcreteRoles.empty (game_plan ts)) tt e
              eq_refl (conj I H)).
    exact (ConcreteRoles.fill_at (game_plan ts) (ConcreteRoles.empty (game_plan ts)) tt e
             eq_refl (conj I H)).
  Qed.

  (** Whoever stands outside the pool is not at the referee's place of any game. *)
  Theorem outside_pool_not_taken : forall ts e, ~ in_pool ts e ->
    forall gs : ConcreteRoles.State (game_plan ts),
      ConcreteRoles.occupant (game_plan ts) gs tt <> Some e.
  Proof. intros ts e Hout gs H. exact (Hout (game_referee_from_pool ts gs e H)). Qed.

  (** A pool of two referees, numbers 7 and 9. *)
  Definition pool_7_9 : ConcreteRoles.State tournament_plan :=
    ConcreteRoles.fill tournament_plan
      (ConcreteRoles.fill tournament_plan (ConcreteRoles.empty tournament_plan)
         true 7 eq_refl (conj I I))
      false 9 eq_refl (conj I I).

  Lemma pool_7_9_places :
    ConcreteRoles.occupant tournament_plan pool_7_9 true = Some 7 /\
    ConcreteRoles.occupant tournament_plan pool_7_9 false = Some 9.
  Proof. split; reflexivity. Qed.

  Theorem seven_and_nine_in_pool_three_outside :
    in_pool pool_7_9 7 /\ in_pool pool_7_9 9 /\ ~ in_pool pool_7_9 3.
  Proof.
    destruct pool_7_9_places as [Ht Hf].
    split; [exists true; exact Ht|].
    split; [exists false; exact Hf|].
    intros [[|] H]; [rewrite Ht in H|rewrite Hf in H]; discriminate H.
  Qed.

  (** Levels.  The referee is a system of level L2, the game of L3, the tournament of L4.
      Three fillings: the referee in the pool of the tournament, the referee at his place in
      the game, the game in the tournament. *)
  Definition referee_sys : System L2 := example_nat_system.

  Definition referee_in_pool : RoleFilling :=
    existT _ L2 (mkRoleInstance L2 referee_sys L4_level 0).
  Definition referee_in_game : RoleFilling :=
    existT _ L2 (mkRoleInstance L2 referee_sys L3 1).
  Definition game_in_tournament : RoleFilling :=
    existT _ L3 (mkRoleInstance L3 game_sys L4_level 2).

  Theorem every_filling_respects_levels :
    fillings_respect_levels [referee_in_pool; referee_in_game; game_in_tournament].
  Proof.
    intros f [E|[E|[E|[]]]]; subst f; unfold filling_valid, role_level_valid; cbn.
    - right. left. reflexivity.
    - left. reflexivity.
    - left. reflexivity.
  Qed.

  (** A game filling a role in a system of its own level is rejected. *)
  Theorem game_in_own_level_rejected :
    ~ filling_valid (existT _ L3 (mkRoleInstance L3 game_sys L3 3)).
  Proof.
    intro H.
    exact (filling_parent_differs (existT _ L3 (mkRoleInstance L3 game_sys L3 3)) H eq_refl).
  Qed.

  (** The order of determination.  Item 0 is the pool of the tournament, item 1 the referee's
      place of the game: the place is determined through the pool. *)
  Definition place_through_pool : list Dependency := [mkDep 1 0 Dep_External].

  Theorem pool_then_place : deps_acyclic place_through_pool.
  Proof. apply (check_rank_sound (fun i => i)). reflexivity. Qed.

  (** If the pool were in its turn determined through the place, there would be no order. *)
  Theorem pool_through_place_has_no_order :
    ~ deps_acyclic [mkDep 1 0 Dep_External; mkDep 0 1 Dep_External].
  Proof.
    intro H.
    apply (acyclic_no_return [mkDep 1 0 Dep_External; mkDep 0 1 Dep_External] H 1).
    exact (dp_more [mkDep 1 0 Dep_External; mkDep 0 1 Dep_External]
             (mkDep 1 0 Dep_External) 1 (or_introl eq_refl)
             (dp_one [mkDep 1 0 Dep_External; mkDep 0 1 Dep_External]
                (mkDep 0 1 Dep_External) (or_intror (or_introl eq_refl)))).
  Qed.

  (** The construction satisfies the four conditions of Roles.v.  Components: the role of the
      pool, the role of the referee of the game, the referee as an element. *)
  Definition referee_record : ERR_WellFormed_Full.
  Proof.
    refine (mkWF4 [mkCategorized 0 Cat_Role; mkCategorized 1 Cat_Role;
                   mkCategorized 2 Cat_Element]
                  place_through_pool
                  [referee_in_pool; referee_in_game; game_in_tournament]
                  _ every_filling_respects_levels pool_then_place).
    intros c1 c2 H1 H2 E. cbn in H1, H2.
    destruct H1 as [H1|[H1|[H1|[]]]]; destruct H2 as [H2|[H2|[H2|[]]]];
      subst c1 c2; cbn in E; try reflexivity; discriminate E.
  Defined.
End RefereePool.

(** What a well-formed construction gives, the five conditions together. *)
Theorem well_formed_5_gives : forall (w : ERR_WellFormed_5),
  (* 1 and 2: no element is its own rule *)
  (forall c, In c (wf4_components (wf5_structure w)) -> cc_category c = Cat_Element ->
     ~ exists c', In c' (wf4_components (wf5_structure w)) /\
                  cc_id c' = cc_id c /\ cc_category c' = Cat_Rule) /\
  (* 3: every filling stands below its containing system *)
  (forall f, In f (wf4_fillings (wf5_structure w)) ->
     projT1 f << ri_parent_level (projT1 f) (projT2 f)) /\
  (* 4: nothing is determined through itself *)
  (forall a, ~ dep_path (wf4_deps (wf5_structure w)) a a) /\
  (* 5: every required case has one run on which all the rules hold *)
  (forall c, ps_required (wf5_spec w) c ->
     exists run, ps_admissible (wf5_spec w) c run /\
                 forall r, In r (ps_rules (wf5_spec w)) -> ps_holds (wf5_spec w) c run r).
Proof.
  intro w.
  split; [exact (wf4_implies_category_separation (wf5_structure w))|].
  split; [exact (wf4_filling_below_parent (wf5_structure w))|].
  split; [exact (wf4_no_return (wf5_structure w))|].
  exact (well_formed_5_serves w).
Qed.

(* ========================================================================= *)
(*                   SUMMARY                                                 *)
(* ========================================================================= *)

(**
  PROVEN:

  Part I    — the criterion: serves_restrict, wf5_common_run, wf5_common_run_restricts,
              wf5_restrict, wf5_each_rule, wf5_refuted_by_case, wf5_empty_scope,
              wf5_gives_some_case, wf5_no_rules
  Part II   — scope, admissibility, function level: wf5_scope_narrow, wf5_admissible_widen,
              wf5_ext, wf5_project
  Part III  — conditions of application: cond_rule_idle, cond_rule_active,
              active_clash_unservable; Modes (7), Stages (2)
  Part IV   — three workshop rules: the pairs, three_rules_need_four, three_rules_impossible,
              limit_four_ok, any_proper_part_ok, parts_do_not_give_whole,
              limit_five_two_runs, idle_run_passes, mandatory_supply_removes_idle_run
  Part V    — the finite Berry line: first_gap_unique, new_gap_later,
              no_self_inclusive_value, old_gap, old_gap_unique, with_two, versions_differ,
              positive_control, and the four statements in the
              form of the criterion
  Part VI   — bounded Boolean check: wf5_check_correct; the grid of the workshops
  Part VII  — the fifth condition: well_formed_5_serves, inconsistent_spec_not_well_formed,
              four_conditions_do_not_decide_fifth
  Part VIII — admission: function_rules_consistent, checked_fill_is_fill,
              admission_carries_consistency, no_project_for_inconsistent_rules,
              three_workshop_rules_admit_no_project, limit_four_project_exists
  Part IX   — rules as constraints: contradiction_iff_unservable, wf5_noncontradictory,
              noncontradictory_iff_not_not, noncontradictory_gives_wf5_under_dne,
              converse_for_all_lists_is_dne, pairs_do_not_decide_the_list,
              well_formed_no_contradiction
  Part X    — the order of determination: status_by_order_determined,
              status_by_order_unique, ordered_statuses_determined, wf4_statuses_determined,
              liar_no_status, truth_teller_two_statuses, pair_no_status,
              pair_passes_weak_check_only, ordered_status_rules_consistent,
              liar_rules_inconsistent
  Part XI   — the referee pool: game_referee_from_pool, pool_member_can_be_taken,
              outside_pool_not_taken, seven_and_nine_in_pool_three_outside,
              every_filling_respects_levels, game_in_own_level_rejected, pool_then_place,
              pool_through_place_has_no_order, referee_record; and the five conditions
              together: well_formed_5_gives

  AXIOMS: none.  The removal of a double negation appears in Part IX as a premise of two
  theorems and is not assumed.
*)

Print Assumptions wf5_common_run_restricts.
Print Assumptions wf5_restrict.
Print Assumptions wf5_check_correct.
Print Assumptions Workshops.three_rules_need_four.
Print Assumptions Workshops.parts_do_not_give_whole.
Print Assumptions Workshops.mandatory_supply_removes_idle_run.
Print Assumptions BerryFinite.berry_same_list_impossible.
Print Assumptions BerryFinite.no_self_inclusive_value.
Print Assumptions BerryFinite.new_gap_later.
Print Assumptions BerryFinite.positive_control.
Print Assumptions Modes.one_good_mode_not_enough.
Print Assumptions Stages.same_stage_clash.
Print Assumptions WorkshopGrid.three_rules_fail_on_grid.
Print Assumptions four_conditions_do_not_decide_fifth.
Print Assumptions function_rules_consistent.
Print Assumptions admission_carries_consistency.
Print Assumptions no_project_for_inconsistent_rules.
Print Assumptions wf5_noncontradictory.
Print Assumptions noncontradictory_iff_not_not.
Print Assumptions contradiction_iff_unservable.
Print Assumptions noncontradictory_gives_wf5_under_dne.
Print Assumptions converse_for_all_lists_is_dne.
Print Assumptions pairs_do_not_decide_the_list.
Print Assumptions well_formed_no_contradiction.
Print Assumptions ordered_statuses_determined.
Print Assumptions wf4_statuses_determined.
Print Assumptions liar_no_status.
Print Assumptions pair_no_status.
Print Assumptions pair_passes_weak_check_only.
Print Assumptions ordered_status_rules_consistent.
Print Assumptions liar_rules_inconsistent.
Print Assumptions RefereePool.game_referee_from_pool.
Print Assumptions RefereePool.pool_member_can_be_taken.
Print Assumptions RefereePool.seven_and_nine_in_pool_three_outside.
Print Assumptions RefereePool.every_filling_respects_levels.
Print Assumptions RefereePool.pool_through_place_has_no_order.
Print Assumptions RefereePool.referee_record.
Print Assumptions well_formed_5_gives.
