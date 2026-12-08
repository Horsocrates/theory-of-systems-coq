(** * KnowledgeFailure.v — T-typology: the FIVE structurally distinct modes in which knowing a
      system A can fail, each with its own cause and its own (ir)recoverability

    The grand synthesis of the Theory-of-Knowledge branch.  Across the nine prior files the branch
    derived several DIFFERENT ways knowledge falls short; scattered, they look alike ("you didn't
    learn it").  Here they are separated into five modes that differ in KIND — in what blocks them
    and in what (if anything) lifts the block:

      (1) BOTTLENECK   (soft, CAPACITY): effective depth = min(object, channel, threshold); the
                       binding (weakest) limiter caps the read.  RECOVERABLE: raise the binding
                       limiter to the object's depth and the read is full again (eff = obj).
                       [KnowledgeDepth.eff]
      (2) MISMATCH     (hard, TYPE/MODE): the ground dictates the mode; PRESENCE is had only through
                       the meeting, never through ANY information channel.  NO remedy within the
                       wrong mode — a type wall, not a capacity shortfall (no budget even appears).
                       [KnowledgeInsight.fulfills]
      (3) ROLE-LIMIT   (asymptotic, GROWTH): the knowable field outruns acquisition (growth g >
                       rate r); the deficit DIVERGES; no amount of TIME suffices — the field is
                       infinite.  [KnowledgeGap / KnowledgeMutability.variant_diverges, Species II]
      (4) DEADLINE     (temporal, FINITE): A changes (A1 -> A2) at the end of its stability window W;
                       if rate*W < amount you finish short AT THE DEADLINE — yet the amount IS
                       learnable given more time.  You ran out of WINDOW, not capacity.
                       [rate, W, amount are numbers; the window as a formula: the last section]
      (5) NOT THE SAME SYSTEM (IDENTITY): at the next stage the ESSENCE is another one (A -> not-A);
                       what stands there is not the A that was known.  [KnowledgeMutability.essence_change]

    The pairwise contrasts are the point: 1 vs 2 = recoverable vs categorical; 3 vs 4 = infinite
    field vs finite-but-too-late; 4 vs 5 = the same system vs not the same system.

    ============================== E/R/R разбор ==============================
    Rules (each mode = failure of a DIFFERENT rule):
      (1) R3 width/attention — the read is capped by the weakest of three limiters (eff = min).
      (2) the ground-dictates-the-mode rule — presence's ground is the meeting, not a channel;
          substituting a channel cannot fulfil it.
      (3) R4 field-growth outruns R3 acquisition — the chase diverges (g > r).
      (4) the window rule — A's non-fixed config holds only for W steps (A1 -> A2 then fires).
      (5) R-identity (A=A) — the law is not broken: at another essence the next stage is not-A.
    Roles (L4): bottleneck = capacity limiter; mismatch = type/mode wall; role-limit = infinite
      chase; deadline = finite clock; not the same system = another essence at the next stage.
    Elements (L1+P4): eff(obj,chan,thr); the modes and fulfills; field/known/r/g; rate/W/amount;
      inv_of and essence_change.
    P4 diagnostic (could the failure be otherwise — is there a remedy?):
      Each mode answers differently; the answers stand as five statements: (1) raising the binding
      limiter restores eff = obj (recoverable); (2) presence stays unfulfilled through every channel
      (no remedy); (3) the deficit is unbounded (no time suffices); (4) the amount is still learnable
      with more steps (only the window failed); (5) the next stage is not the same system.  The
      contrasts 1 vs 2, 3 vs 4, 4 vs 5 as formulas: the last section and the closing note.
    Honesty wall:
      This file CLASSIFIES; the load-bearing theorems are CITED (proved in KnowledgeDepth /
      KnowledgeInsight / KnowledgeGap / KnowledgeMutability), not re-proved.  Genuinely new here:
      the TAXONOMY (five distinct kinds with distinct remedies) and the mode-4 DEADLINE result
      (time-not-capacity, rate*W vs amount).  NOT claimed: that these are ALL possible failures
      (no completeness claim).  "The source ceases / every mode of knowing A ends" is the reading;
      the formula of mode 5 is the definition essence_change read back at one step.

    STATUS: 22 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: June 2026
*)

From Stdlib Require Import List PeanoNat Lia Bool.
Import ListNotations.
From ToS Require Import foundation.KnowledgeProcess.      (* GenProcess, observe *)
From ToS Require Import foundation.KnowledgeDepth.        (* eff, eff_le_obj, raise_nonbinding_obj_useless *)
From ToS Require Import foundation.KnowledgeInformation.  (* KnowType = KPresence | KThat | KHow *)
From ToS Require Import foundation.KnowledgeInsight.      (* Mode, is_channel, fulfills, usmotrenie_is_a_that_channel *)
From ToS Require Import foundation.KnowledgeMutability.   (* stable_window, essence_change, same_system, variant_change, variant_diverges *)

(* ===================================================================== *)
(*  MODE 1 — BOTTLENECK (soft, capacity): the weakest limiter caps; but   *)
(*           the wall LIFTS when the binding limiter is raised             *)
(* ===================================================================== *)

(** ★ MODE 1: effective depth is capped at the object's offered depth (and, more sharply, at the
    binding/weakest of the three limiters) — a CAPACITY shortfall. *)
Theorem mode1_bottleneck_caps : forall obj chan thr, eff obj chan thr <= obj.
Proof. exact eff_le_obj. Qed.

(** ★★ MODE 1 is RECOVERABLE: raise the limiters to the object's depth and the read is FULL again
    (eff = obj).  The soft wall lifts.  (Contrast mode 2, which never lifts.) *)
Theorem mode1_recoverable :
  forall obj chan thr, obj <= chan -> obj <= thr -> eff obj chan thr = obj.
Proof.
  intros obj chan thr Hc Ht. unfold eff.
  assert (Hm : obj <= Nat.min chan thr) by (apply Nat.min_glb; assumption).
  apply Nat.min_l. exact Hm.
Qed.

(** ★ MODE 1 diagnostic (the bottleneck): raising a NON-binding limiter (the object's offered
    depth) is useless — only raising the binding limiter helps. *)
Theorem mode1_wrong_lever_useless :
  forall obj obj' chan thr, Nat.min chan thr <= obj -> obj <= obj' ->
    eff obj' chan thr = eff obj chan thr.
Proof. exact raise_nonbinding_obj_useless. Qed.

(* ===================================================================== *)
(*  MODE 2 — MISMATCH (hard, type): the wrong mode never fulfils, ever     *)
(* ===================================================================== *)

(** ★★ MODE 2: PRESENCE cannot be had through ANY information channel — only through the meeting.
    No effort within the wrong mode helps; it is a TYPE wall, not a capacity shortfall (no budget
    parameter even appears).  (Contrast mode 1's graded, recoverable cap.) *)
Theorem mode2_mismatch_categorical :
  forall m, is_channel m = true -> ~ fulfills KPresence m.
Proof.
  intros m Hch Hf. destruct m.
  - simpl in Hch. discriminate.
  - simpl in Hf. exact Hf.
  - simpl in Hf. exact Hf.
  - simpl in Hf. exact Hf.
Qed.

(** MODE 2 witness (the author's correction): even усмотрение (a genuine channel) cannot deliver
    PRESENCE — KnowledgeInsight.usmotrenie_is_a_that_channel. *)
Theorem mode2_insight_not_presence : ~ fulfills KPresence Usmotrenie.
Proof. exact (proj2 usmotrenie_is_a_that_channel). Qed.

(** MODE 2 witness: knowledge-HOW is not had by insight — a process must be PASSED THROUGH, not
    grasped whole. *)
Theorem mode2_how_needs_passing : ~ fulfills KHow Usmotrenie.
Proof. simpl. intro H. exact H. Qed.

(* ===================================================================== *)
(*  MODE 3 — ROLE-LIMIT (asymptotic, growth): the field outruns the chase  *)
(* ===================================================================== *)

(** ★★ MODE 3: when the knowable field outruns acquisition (growth g > rate r), the deficit
    DIVERGES — knowledge never completes, and no amount of TIME suffices (the field is infinite).
    KnowledgeMutability.variant_diverges (= KnowledgeGap.deficit_diverges, Species II). *)
Theorem mode3_role_limit :
  forall (vfield vknown : nat -> nat) (r g : nat),
    (forall n, vknown (S n) <= vknown n + r) ->
    (forall n, vfield n + g <= vfield (S n)) ->
    r < g -> vknown 0 <= vfield 0 ->
    forall B, exists n, vknown n + B < vfield n.
Proof. exact variant_diverges. Qed.

(* ===================================================================== *)
(*  MODE 4 — DEADLINE (temporal, finite): the window closes before you do  *)
(* ===================================================================== *)

(** Steady acquisition: rate items per step. *)
Definition learned (rate n : nat) : nat := rate * n.

(** ★ MODE 4: within W steps you acquire learned rate W = rate*W; if rate*W >= amount you finish in
    time (the premise, read back through the definition of learned). *)
Theorem mode4_window_meets_deadline :
  forall rate W amount, amount <= rate * W -> amount <= learned rate W.
Proof. intros rate W amount H. unfold learned. exact H. Qed.

(** A FIXED amount is ALWAYS eventually learnable given enough steps (rate >= 1) — capacity is never
    the obstacle for a finite knowable. *)
Theorem fixed_amount_eventually_learnable :
  forall rate amount, 1 <= rate -> exists N, amount <= learned rate N.
Proof. intros rate amount Hr. exists amount. unfold learned. nia. Qed.

(** ★★ MODE 4 is TEMPORAL, not capacity: if the window is too short (rate*W < amount) you are short
    AT THE DEADLINE, YET the amount IS learnable given more time.  W is a number here; the window
    as a formula: mode4_variant_window, mode4_essence_window.  (Contrast mode 3: no time suffices.) *)
Theorem mode4_deadline_is_time_not_capacity :
  forall rate W amount, 1 <= rate -> rate * W < amount ->
    learned rate W < amount /\ (exists N, amount <= learned rate N).
Proof.
  intros rate W amount Hr Hshort. split.
  - unfold learned. exact Hshort.
  - apply fixed_amount_eventually_learnable. exact Hr.
Qed.

(** The window W of the ESSENCE, given as a premise: while no essence-change fires, A=A holds across
    [0,W] (KnowledgeMutability.stable_window_keeps_identity) — so what is gathered within W is valid
    of one and the same A. *)
Theorem mode4_window_is_derived :
  forall {Inv} (inv_of : GenProcess Inv) (W : nat),
    stable_window inv_of W -> forall t, t <= W -> same_system inv_of 0 t.
Proof. intros Inv inv_of W. exact (stable_window_keeps_identity inv_of W). Qed.

(* ===================================================================== *)
(*  MODE 5 — NOT THE SAME SYSTEM (identity): another essence at the step   *)
(* ===================================================================== *)

(** ★★ MODE 5: at another ESSENCE the next stage is not the same system (A -> not-A); the law of
    identity is not broken.  The definition essence_change read back at one step:
    KnowledgeMutability.essence_change_is_not_same_system. *)
Theorem mode5_not_same_system :
  forall {Inv} (inv_of : GenProcess Inv) t,
    essence_change inv_of t -> ~ same_system inv_of t (S t).
Proof. intros Inv inv_of t. exact (essence_change_is_not_same_system inv_of t). Qed.

(** ★ MODES 4 vs 5 — the two kinds of change at one step: after a variant change the next stage is
    the SAME system (A=A holds); at another essence the next stage is NOT the same system.  The two
    kinds exclude each other at a step (KnowledgeMutability.change_kinds_exclusive). *)
Theorem mode4_same_system_mode5_not_same :
  forall {Inv Var} (inv_of : GenProcess Inv) (var_of : GenProcess Var) t,
    (variant_change inv_of var_of t -> same_system inv_of t (S t))
    /\ (essence_change inv_of t -> ~ same_system inv_of t (S t)).
Proof.
  intros Inv Var inv_of var_of t. split.
  - exact (variant_change_keeps_identity inv_of var_of t).
  - exact (essence_change_is_not_same_system inv_of t).
Qed.

(* ===================================================================== *)
(*  CAPSTONE — the five modes, distinct in cause and remedy                *)
(* ===================================================================== *)

(** ★★★ THE FIVE FAILURE MODES of knowing a system A — five statements, one per mode:
    (1) BOTTLENECK — capacity; RECOVERABLE (raise the binding limiter to obj => eff = obj);
    (2) MISMATCH — wrong mode; categorical; NO remedy (presence not via any channel);
    (3) ROLE-LIMIT — field outruns acquisition; NEVER completes (no time suffices);
    (4) DEADLINE — short at W (rate*W < amount); capacity was fine (amount still learnable);
    (5) NOT THE SAME SYSTEM — another essence at the step (A->not-A).
    1 vs 2: recoverable vs categorical.  3 vs 4: infinite field vs finite-but-late.
    4 vs 5: the same system vs not the same system.  (No completeness claim.) *)
Theorem five_failure_modes :
  (forall obj chan thr, obj <= chan -> obj <= thr -> eff obj chan thr = obj)
  /\ (forall m, is_channel m = true -> ~ fulfills KPresence m)
  /\ (forall (vfield vknown : nat -> nat) (r g : nat),
        (forall n, vknown (S n) <= vknown n + r) ->
        (forall n, vfield n + g <= vfield (S n)) ->
        r < g -> vknown 0 <= vfield 0 ->
        forall B, exists n, vknown n + B < vfield n)
  /\ (forall rate W amount, 1 <= rate -> rate * W < amount ->
        learned rate W < amount /\ (exists N, amount <= learned rate N))
  /\ (forall (Inv : Type) (inv_of : GenProcess Inv) t,
        essence_change inv_of t -> ~ same_system inv_of t (S t)).
Proof.
  split; [ exact mode1_recoverable | ].
  split; [ exact mode2_mismatch_categorical | ].
  split; [ exact mode3_role_limit | ].
  split.
  - exact mode4_deadline_is_time_not_capacity.
  - intros Inv inv_of t. exact (mode5_not_same_system inv_of t).
Qed.

Print Assumptions five_failure_modes.
Print Assumptions mode4_deadline_is_time_not_capacity.
Print Assumptions mode2_mismatch_categorical.

(* ========================================================================= *)
(*  SUMMARY                                                                    *)
(*  22 Qed, 0 Admitted, 0 axioms.                                            *)
(*  The five distinct failure modes of knowing a system A: BOTTLENECK         *)
(*  (mode1_recoverable — capacity, recoverable), MISMATCH                     *)
(*  (mode2_mismatch_categorical — type wall, no remedy), ROLE-LIMIT           *)
(*  (mode3_role_limit — infinite field, never completes), DEADLINE            *)
(*  (mode4_deadline_is_time_not_capacity — short at W, capacity fine),        *)
(*  NOT THE SAME SYSTEM (mode5_not_same_system — another essence at the       *)
(*  step).  The contrasts 1 vs 2, 3 vs 4, 4 vs 5                              *)
(*  stand as formulas in the last section.  New here: the taxonomy + the      *)
(*  mode-4 deadline (time-not-capacity); the rest CITED from KnowledgeDepth / *)
(*  KnowledgeInsight / KnowledgeGap / KnowledgeMutability.  No completeness   *)
(*  claim.  What the formulas hold: the closing note at the end of the file. *)
(* ========================================================================= *)

(* ===================================================================== *)
(*  WHAT THE WORDS PROMISE, AS FORMULAS (added 08.12.2026)                 *)
(* ===================================================================== *)

(** MODE 1 as a formula: the read falls short of the object exactly when one of the two limiters
    (channel, threshold) stands below the object's depth. *)
Theorem mode1_shortfall_iff :
  forall obj chan thr, eff obj chan thr < obj <-> (chan < obj \/ thr < obj).
Proof. intros obj chan thr. unfold eff. lia. Qed.

(** 1 vs 2 in ONE statement: for every object a remedy of mode 1 exists (limiters with eff = obj);
    presence is fulfilled by the meeting alone, so among the channels there is no remedy of mode 2. *)
Theorem mode1_remedy_exists_mode2_none :
  (forall obj, exists chan thr, eff obj chan thr = obj)
  /\ (forall m, fulfills KPresence m <-> m = Meeting).
Proof.
  split.
  - intro obj. exists obj, obj. unfold eff. lia.
  - intro m. destruct m; simpl; split; intro H;
      try reflexivity; try exact I; try contradiction; try discriminate.
Qed.

(** MODE 3, "never completes", as a formula: from the first step on the known stays strictly below
    the field.  (variant_diverges states that the deficit exceeds every bound at some step.) *)
Theorem mode3_never_completes :
  forall (vfield vknown : nat -> nat) (r g : nat),
    (forall n, vknown (S n) <= vknown n + r) ->
    (forall n, vfield n + g <= vfield (S n)) ->
    r < g -> vknown 0 <= vfield 0 ->
    forall n, 1 <= n -> vknown n < vfield n.
Proof.
  intros vfield vknown r g Hk Hf Hrg H0.
  assert (Hinv : forall n, vknown n + n * g <= vfield n + n * r).
  { induction n as [|n IH].
    - simpl. lia.
    - specialize (Hk n). specialize (Hf n). simpl. lia. }
  intros n Hn. specialize (Hinv n).
  assert (Hlt : n * r < n * g) by (apply Nat.mul_lt_mono_pos_l; lia).
  lia.
Qed.

(** 3 vs 4 in ONE statement: in mode 4 some time suffices for the amount; in mode 3 no time from the
    first step on closes the field. *)
Theorem mode3_no_time_mode4_some_time :
  (forall rate amount, 1 <= rate -> exists N, amount <= learned rate N)
  /\ (forall (vfield vknown : nat -> nat) (r g : nat),
        (forall n, vknown (S n) <= vknown n + r) ->
        (forall n, vfield n + g <= vfield (S n)) ->
        r < g -> vknown 0 <= vfield 0 ->
        ~ exists n, 1 <= n /\ vfield n <= vknown n).
Proof.
  split.
  - exact fixed_amount_eventually_learnable.
  - intros vfield vknown r g Hk Hf Hrg H0 [n [Hn Hle]].
    pose proof (mode3_never_completes vfield vknown r g Hk Hf Hrg H0 n Hn) as Hlt. lia.
Qed.

(** MODE 4: every time that suffices for the amount lies beyond the window. *)
Theorem mode4_sufficient_time_is_beyond_window :
  forall rate W amount N, rate * W < amount -> amount <= learned rate N -> W < N.
Proof.
  intros rate W amount N Hshort Hen. unfold learned in Hen.
  destruct (Nat.lt_ge_cases W N) as [Hlt | Hge]; [ exact Hlt | ].
  pose proof (Nat.mul_le_mono_l N W rate Hge) as Hm. lia.
Qed.

(** The window of the WORDS of mode 4 (A1 -> A2): the configuration holds for W steps, then a variant
    change fires.  The configuration is one over [0,W], another one at W+1, and the system is the
    same across the step. *)
Theorem mode4_variant_window :
  forall {Inv Var} (inv_of : GenProcess Inv) (var_of : GenProcess Var) (W : nat),
    (forall t, t < W -> observe var_of (S t) = observe var_of t) ->
    variant_change inv_of var_of W ->
    (forall t, t <= W -> observe var_of t = observe var_of 0)
    /\ observe var_of (S W) <> observe var_of 0
    /\ same_system inv_of W (S W).
Proof.
  intros Inv Var inv_of var_of W Hfix [Hinv Hvar].
  assert (Hc : forall t, t <= W -> observe var_of t = observe var_of 0).
  { induction t as [|t IH]; intro Ht.
    - reflexivity.
    - rewrite (Hfix t) by lia. apply IH. lia. }
  split; [ exact Hc | ]. split.
  - intro E. apply Hvar. rewrite E. apply Hc. apply Nat.le_refl.
  - unfold same_system. exact Hinv.
Qed.

(** The window of the FORMULAS of mode 4 (stable_window speaks about the essence): when the first
    step with another essence closes it, the amount is short at W, the system is one over [0,W], the
    stage W+1 is not the same system, and every sufficient time lies at W+1 or later. *)
Theorem mode4_essence_window :
  forall {Inv} (inv_of : GenProcess Inv) (rate W amount : nat),
    stable_window inv_of W -> essence_change inv_of W -> rate * W < amount ->
    learned rate W < amount
    /\ (forall t, t <= W -> same_system inv_of 0 t)
    /\ ~ same_system inv_of 0 (S W)
    /\ (forall N, amount <= learned rate N -> S W <= N).
Proof.
  intros Inv inv_of rate W amount Hw He Hshort.
  destruct (window_ends_at_first_essence_change inv_of W Hw He) as [Hin Hout].
  split; [ unfold learned; exact Hshort | ].
  split; [ exact Hin | ].
  split; [ exact Hout | ].
  intros N Hen. apply (mode4_sufficient_time_is_beyond_window rate W amount N Hshort Hen).
Qed.

(** MODE 5 speaks about ONE step.  A boolean process: another essence at step 0, stage 1 is not the
    same system as stage 0, and stage 2 carries the first value of the essence again. *)
Theorem mode5_speaks_about_one_step :
  exists inv_of : GenProcess bool,
    essence_change inv_of 0 /\ ~ same_system inv_of 0 1 /\ same_system inv_of 0 2.
Proof.
  destruct same_system_needs_no_window as [inv_of [He Hs]].
  exists inv_of. split; [ exact He | ]. split; [ | exact Hs ].
  exact (essence_change_is_not_same_system inv_of 0 He).
Qed.

(* ===================================================================== *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                      *)
(* ===================================================================== *)

(** 1. WHAT IS CITED.  mode1_bottleneck_caps, mode1_wrong_lever_useless, mode3_role_limit,
       mode4_window_is_derived, mode5_not_same_system and both halves of
       mode4_same_system_mode5_not_same are statements of KnowledgeDepth.v and KnowledgeMutability.v
       under names of this file.

    2. READ BACK FROM THE DEFINITIONS.  The three statements of mode 2 are the table fulfills read
       back.  mode4_window_meets_deadline is its premise through the definition of learned; so is
       the first half of mode4_deadline_is_time_not_capacity.  In mode5_not_same_system the
       premise (essence_change) and the conclusion are one formula.

    3. MODE 5 AND THE LAW OF IDENTITY (the word of the author, 08.12.2026).  Identity is a law of
       Logic and cannot be broken.  At another essence the next stage is not the same system
       (not-A).  The essence of a natural system does not change; the essence of a created system
       (its goal) may be re-decided, and then it is no longer the system that was at the start.
       "Terminal", "the source ceases", "every mode of knowing A ends" are the reading: the formula
       of mode 5 speaks about one step, and the model has a process whose essence takes its first
       value again two stages later (mode5_speaks_about_one_step).

    4. THE WINDOW OF MODE 4.  The words: the configuration A1 holds for W steps, then A1 -> A2
       fires and A stays A.  mode4_deadline_is_time_not_capacity speaks about three numbers (rate,
       W, amount).  mode4_window_is_derived speaks about the window of the ESSENCE (stable_window);
       a variant change does not close that window.
       The window of the words as a formula: mode4_variant_window.  The window of the essence
       joined with the deadline: mode4_essence_window — there the step that closes the window is
       the step of mode 5, and every sufficient time lies beyond it
       (mode4_sufficient_time_is_beyond_window).

    5. THE CONTRASTS.  five_failure_modes is a conjunction of five statements about five different
       objects (eff; fulfills; vfield and vknown; learned; inv_of).
       The contrasts as formulas: 1 vs 2 — mode1_remedy_exists_mode2_none (the shortfall of mode 1:
       mode1_shortfall_iff); 3 vs 4 — mode3_no_time_mode4_some_time (with mode3_never_completes);
       4 vs 5 — mode4_variant_window against mode4_essence_window, and
       KnowledgeMutability.change_kinds_exclusive.
       No statement says that the five modes are all the modes.

    PRICE (Print Assumptions): every statement of the file is closed (no axioms). *)
