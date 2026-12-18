(** * TuringWhileEquivalence.v — Single-tape Turing machines, Turing–While equivalence, and polynomial-time invariance

    Elements: single-tape Turing configurations (state, left, head, right); WhileLanguage trees and runs_bitcost traces
    Roles:    TM transition table; tree-pointer step counter (runs) vs allocation bit-cost counter (runs_bitcost); Polish prefix stack tape
    Rules:    linear-step & quadratic-bitcost simulation TM -> WhileLanguage; structured single-tape compiler WhileLanguage -> TM

    Proves (0 axioms):
    1. fork_exponential_tree_growth & iter_dup_exponential_bitcost:
       iter_dup k runs in 4*k + 1 tree steps (WhileComplexity.runs) and builds a tree of size 2^(k+1) - 1,
       whereas runs_bitcost charges >= 2^(k+1) - 2, separating unit-cost pointer sharing from explicit bit allocation;
    2. compile_tm_dec_runs_and_bc & compile_tm_semi_iff:
       every valid single-tape deterministic Turing machine M running in T steps on w : list bool is simulated in
       WhileLanguage in O(T + |w|) WhileComplexity.runs steps and O((T + |w| + 1)^2) runs_bitcost steps;
    3. compile_while_to_tm_forward_bc, compile_while_to_tm_reverse, compile_while_to_tm_accept_iff & compile_while_to_tm_reject_iff:
       every WhileLanguage program p0 compiles to a concrete valid single-tape deterministic Turing machine
       (compile_while_to_tm p0) simulating runs_bitcost in polynomial TM steps with exact reverse soundness;
    4. re_tm_iff_while, decidable_tm_iff_while, in_P_tm_iff_while_bitcost, and in_P_tm_to_while_P
       (answering the Turing-machine step-agreement horizon of WhileComplexity.v and Chapters 15.6-15.7:
       equivalence for runs_bitcost and the one-way inclusion in_P_tm_to_while_P for the unit-cost count
       runs; the converse inclusion for runs is not proved here).

    STATUS: 156 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import PeanoNat List Bool Lia.
From ToS Require Import cs.WhileLanguage cs.WhileComplexity cs.BoundaryDecidability.
From ToS Require Import cs.UniversalWhileAndInvariance cs.KleeneRegexChomskyFull.
Import ListNotations.

(* ========================================================================= *)
(* 1. Pointer-DAG Sharing (runs) vs Explicit Allocation Cost (runs_bitcost)  *)
(* ========================================================================= *)

Fixpoint iter_dup (k : nat) : prog :=
  match k with
  | O => Id
  | S k' => Seq (iter_dup k') (Fork Id Id)
  end.

Fixpoint full_tree (k : nat) : data :=
  match k with
  | O => L
  | S k' => N (full_tree k') (full_tree k')
  end.

Lemma sz_pos : forall d : data, 1 <= sz d.
Proof.
  induction d; simpl; lia.
Qed.

Lemma sz_full_tree : forall k : nat,
  sz (full_tree k) + 1 = 2 ^ (k + 1).
Proof.
  induction k as [| k IH]; [reflexivity |].
  replace (S k + 1) with (S (k + 1)) by lia.
  cbn [sz full_tree Nat.pow]. lia.
Qed.

(** Unit-cost tree Fork builds an exponential-size unfolded tree in 4*k + 1 steps: *)
Theorem fork_exponential_tree_growth : forall k : nat,
  runs (iter_dup k) L (full_tree k) (4 * k + 1) /\
  sz (full_tree k) + 1 = 2 ^ (k + 1).
Proof.
  intro k. split; [| apply sz_full_tree].
  induction k as [| k IH]; [apply rn_id |].
  cbn [iter_dup full_tree].
  replace (4 * S k + 1) with (S ((4 * k + 1) + 3)) by lia.
  eapply rn_seq; [exact IH |].
  change 3 with (S (1 + 1)).
  apply rn_fork; apply rn_id.
Qed.

(** Honest bit/allocation-cost operational semantics: materializing Quote d or
    Fork's pair N y z charges the size of the newly allocated tree cells. *)
Inductive runs_bitcost : prog -> data -> data -> nat -> Prop :=
  | rbc_id    : forall x, runs_bitcost Id x x 1
  | rbc_hd    : forall x, runs_bitcost Hd x (hd x) 1
  | rbc_tl    : forall x, runs_bitcost Tl x (tl x) 1
  | rbc_quote : forall d x, runs_bitcost (Quote d) x d (1 + sz d)
  | rbc_fork  : forall p q x y z s t,
                  runs_bitcost p x y s -> runs_bitcost q x z t ->
                  runs_bitcost (Fork p q) x (N y z) (1 + sz y + sz z + s + t)
  | rbc_seq   : forall p q x y z s t,
                  runs_bitcost p x y s -> runs_bitcost q y z t ->
                  runs_bitcost (Seq p q) x z (1 + s + t)
  | rbc_stop  : forall p x, hd x = L -> runs_bitcost (While p) x x 1
  | rbc_loop  : forall p x y z s t,
                  hd x <> L -> runs_bitcost p x y s -> runs_bitcost (While p) y z t ->
                  runs_bitcost (While p) x z (1 + s + t).

Lemma runs_bitcost_pos : forall p x y tb,
  runs_bitcost p x y tb -> 1 <= tb.
Proof.
  induction 1; lia.
Qed.

Lemma runs_bitcost_exec : forall p x y tb,
  runs_bitcost p x y tb -> exec p x y.
Proof.
  induction 1; try (constructor; assumption).
  - eapply ex_seq; eassumption.
  - eapply ex_loop; eassumption.
Qed.

Lemma exec_runs_bitcost : forall p x y,
  exec p x y -> exists tb, runs_bitcost p x y tb.
Proof.
  induction 1;
    repeat match goal with H : exists tb, _ |- _ => destruct H as [? ?] end;
    eexists; econstructor; eassumption.
Qed.

Lemma runs_bitcost_det : forall p x y1 tb1 y2 tb2,
  runs_bitcost p x y1 tb1 -> runs_bitcost p x y2 tb2 -> y1 = y2 /\ tb1 = tb2.
Proof.
  intros p x y1 tb1 y2 tb2 H1. revert y2 tb2.
  induction H1 as [x | x | x | d x
    | p q x y z s t H1a IH1 H1b IH2
    | p q x y z s t H1a IH1 H1b IH2
    | p x Hhd
    | p x y z s t Hhd H1a IH1 H1b IH2];
    intros y2 tb2 H2; try clear H1a H1b;
    inversion H2; subst; try (split; reflexivity); try contradiction.
  - match goal with Ha : runs_bitcost p x _ _, Hb : runs_bitcost q x _ _ |- _ =>
      destruct (IH1 _ _ Ha) as [-> ->]; destruct (IH2 _ _ Hb) as [-> ->]; split; reflexivity end.
  - match goal with Ha : runs_bitcost p x ?m _, Hb : runs_bitcost q ?m y2 _ |- _ =>
      destruct (IH1 _ _ Ha) as [-> ->]; destruct (IH2 _ _ Hb) as [-> ->]; split; reflexivity end.
  - match goal with Ha : runs_bitcost p x ?m _, Hb : runs_bitcost (While p) ?m y2 _ |- _ =>
      destruct (IH1 _ _ Ha) as [-> ->]; destruct (IH2 _ _ Hb) as [-> ->]; split; reflexivity end.
Qed.

Lemma runs_le_bitcost : forall p x y tb,
  runs_bitcost p x y tb -> exists t, runs p x y t /\ t <= tb.
Proof.
  induction 1.
  - exists 1; split; [apply rn_id | lia].
  - exists 1; split; [apply rn_hd | lia].
  - exists 1; split; [apply rn_tl | lia].
  - exists 1; split; [apply rn_quote | lia].
  - destruct IHruns_bitcost1 as [s1 [Hs1 Hls1]].
    destruct IHruns_bitcost2 as [t1 [Ht1 Hlt1]].
    exists (S (s1 + t1)); split; [apply rn_fork; assumption | lia].
  - destruct IHruns_bitcost1 as [s1 [Hs1 Hls1]].
    destruct IHruns_bitcost2 as [t1 [Ht1 Hlt1]].
    exists (S (s1 + t1)); split; [eapply rn_seq; eassumption | lia].
  - exists 1; split; [apply rn_stop; assumption | lia].
  - destruct IHruns_bitcost1 as [s1 [Hs1 Hls1]].
    destruct IHruns_bitcost2 as [t1 [Ht1 Hlt1]].
    exists (S (s1 + t1)); split; [eapply rn_loop; eassumption | lia].
Qed.

Lemma sz_hd_le : forall x, sz (hd x) <= sz x.
Proof. destruct x; simpl; lia. Qed.

Lemma sz_tl_le : forall x, sz (tl x) <= sz x.
Proof. destruct x; simpl; lia. Qed.

(** Fundamental space-by-time bound of runs_bitcost: *)
Lemma bitcost_bounds_output_size : forall p x y tb,
  runs_bitcost p x y tb -> sz y <= sz x + tb.
Proof.
  induction 1; simpl.
  - lia.
  - pose proof (sz_hd_le x); lia.
  - pose proof (sz_tl_le x); lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
Qed.

(** Under runs_bitcost, iter_dup k genuinely requires >= 2^(k+1) - 2 cost: *)
Corollary iter_dup_exponential_bitcost : forall k y tb,
  runs_bitcost (iter_dup k) L y tb -> 2 ^ (k + 1) <= tb + 2.
Proof.
  intros k y tb Hbc.
  pose proof (runs_bitcost_exec _ _ _ _ Hbc) as Hex.
  destruct (fork_exponential_tree_growth k) as [Hr Hsz].
  pose proof (runs_exec _ _ _ _ Hr) as Hex0.
  assert (Ey : y = full_tree k) by (eapply exec_det; [exact Hex | exact Hex0]).
  subst y.
  pose proof (bitcost_bounds_output_size _ _ _ _ Hbc) as Hleb.
  simpl in Hleb. lia.
Qed.

Definition in_P_While_bitcost (Lang : list bool -> Prop) : Prop :=
  exists (r : prog) (a k : nat), forall w, exists y tb,
    runs_bitcost r (enc_bits w) y tb /\
    tb <= poly a k (length w) /\
    ((y = tt_ /\ Lang w) \/ (y = ff_ /\ ~ Lang w)).

(* ========================================================================= *)
(* 2. Deterministic Single-Tape Turing Machines (Record TM)                  *)
(* ========================================================================= *)

Inductive Dir : Type :=
  | MoveL : Dir
  | MoveR : Dir
  | Stay  : Dir.

(** Single-tape deterministic Turing machine:
    - states: 0 .. tm_num_states - 1
    - tape alphabet: 0 .. tm_num_syms - 1
      with 0 = Blank, 1 = Bit false, 2 = Bit true (tm_num_syms >= 3). *)
Record TM : Type := mkTM {
  tm_num_states : nat;
  tm_num_syms   : nat;
  tm_start      : nat;
  tm_accept     : nat;
  tm_reject     : nat;
  tm_trans      : nat -> nat -> nat * nat * Dir
}.

Definition tm_valid (M : TM) : Prop :=
  3 <= tm_num_syms M /\
  tm_start M < tm_num_states M /\
  tm_accept M < tm_num_states M /\
  tm_reject M < tm_num_states M /\
  tm_accept M <> tm_reject M /\
  forall q a, q < tm_num_states M -> a < tm_num_syms M ->
    let '(q', w, _) := tm_trans M q a in
    q' < tm_num_states M /\ w < tm_num_syms M.

Record TMConfig : Type := mkTMCfg {
  tmc_state : nat;
  tmc_left  : list nat;
  tmc_head  : nat;
  tmc_right : list nat
}.

Definition tape_move (d : Dir) (l : list nat) (w : nat) (r : list nat)
  : list nat * nat * list nat :=
  match d with
  | Stay => (l, w, r)
  | MoveR =>
      match r with
      | [] => (w :: l, 0, [])
      | h :: r' => (w :: l, h, r')
      end
  | MoveL =>
      match l with
      | [] => ([], 0, w :: r)
      | h :: l' => (l', h, w :: r)
      end
  end.

Definition tm_is_halted (M : TM) (q : nat) : bool :=
  Nat.eqb q (tm_accept M) || Nat.eqb q (tm_reject M).

Definition tm_step (M : TM) (c : TMConfig) : TMConfig :=
  if tm_is_halted M (tmc_state c) then c
  else
    let '(q', w, d) := tm_trans M (tmc_state c) (tmc_head c) in
    let '(l', h', r') := tape_move d (tmc_left c) w (tmc_right c) in
    mkTMCfg q' l' h' r'.

Fixpoint tm_run (M : TM) (steps : nat) (c : TMConfig) : TMConfig :=
  match steps with
  | O => c
  | S s => tm_run M s (tm_step M c)
  end.

Lemma tm_run_add : forall M s1 s2 c,
  tm_run M (s1 + s2) c = tm_run M s2 (tm_run M s1 c).
Proof.
  intros M s1. induction s1 as [| s1 IH]; intros s2 c; simpl; [reflexivity | apply IH].
Qed.

Lemma tm_run_halted : forall M T c,
  tm_is_halted M (tmc_state c) = true ->
  tm_run M T c = c.
Proof.
  intros M T. induction T as [| T IH]; intros c Hh; simpl; [reflexivity |].
  unfold tm_step. rewrite Hh. apply IH, Hh.
Qed.

Definition bit_sym (b : bool) : nat := if b then 2 else 1.

Definition tm_init (M : TM) (w : list bool) : TMConfig :=
  match w with
  | [] => mkTMCfg (tm_start M) [] 0 []
  | b :: w' => mkTMCfg (tm_start M) [] (bit_sym b) (map bit_sym w')
  end.

Definition tm_halts_in (M : TM) (w : list bool) (T : nat) (acc : bool) : Prop :=
  tmc_state (tm_run M T (tm_init M w)) = (if acc then tm_accept M else tm_reject M).

Definition re_TM (Lang : list bool -> Prop) : Prop :=
  exists M : TM, tm_valid M /\ forall w, Lang w <-> exists T, tm_halts_in M w T true.

Definition decidable_TM (Lang : list bool -> Prop) : Prop :=
  exists M : TM, tm_valid M /\
    forall w, exists T,
      (tm_halts_in M w T true /\ Lang w) \/
      (tm_halts_in M w T false /\ ~ Lang w).

Definition in_P_TM (Lang : list bool -> Prop) : Prop :=
  exists (M : TM) (a k : nat),
    tm_valid M /\
    forall w, exists T,
      T <= poly a k (length w) /\
      ((tm_halts_in M w T true /\ Lang w) \/
       (tm_halts_in M w T false /\ ~ Lang w)).

Lemma tm_cfg_valid_step : forall M c,
  tm_valid M ->
  tmc_state c < tm_num_states M ->
  Forall (fun a => a < tm_num_syms M) (tmc_left c) ->
  tmc_head c < tm_num_syms M ->
  Forall (fun a => a < tm_num_syms M) (tmc_right c) ->
  let c' := tm_step M c in
  tmc_state c' < tm_num_states M /\
  Forall (fun a => a < tm_num_syms M) (tmc_left c') /\
  tmc_head c' < tm_num_syms M /\
  Forall (fun a => a < tm_num_syms M) (tmc_right c') /\
  length (tmc_left c') + length (tmc_right c') <=
    S (length (tmc_left c) + length (tmc_right c)).
Proof.
  intros M c [Hsyms [_ [_ [_ [_ Htr]]]]] Hq Hl Hh Hr.
  unfold tm_step.
  destruct (tm_is_halted M (tmc_state c)).
  - repeat split; try assumption; lia.
  - specialize (Htr (tmc_state c) (tmc_head c) Hq Hh).
    destruct (tm_trans M (tmc_state c) (tmc_head c)) as [[q' w] d].
    destruct Htr as [Hq' Hw].
    destruct d; simpl.
    + destruct (tmc_left c) as [| x l']; simpl.
      * repeat split; try assumption; [lia | constructor; assumption | lia].
      * inversion Hl; subst.
        repeat split; try assumption; [constructor; assumption | lia].
    + destruct (tmc_right c) as [| x r']; simpl.
      * repeat split; try assumption; [constructor; assumption | lia | lia].
      * inversion Hr; subst.
        repeat split; try assumption; [constructor; assumption | lia].
    + repeat split; try assumption; lia.
Qed.

Lemma tm_init_valid : forall M w,
  tm_valid M ->
  tmc_state (tm_init M w) < tm_num_states M /\
  Forall (fun a => a < tm_num_syms M) (tmc_left (tm_init M w)) /\
  tmc_head (tm_init M w) < tm_num_syms M /\
  Forall (fun a => a < tm_num_syms M) (tmc_right (tm_init M w)) /\
  length (tmc_left (tm_init M w)) + length (tmc_right (tm_init M w)) <= length w.
Proof.
  intros M [| b w'] [Hsyms [Hst _]]; simpl.
  - repeat split; try constructor; lia.
  - repeat split; try constructor; [exact Hst | destruct b; simpl; lia | | rewrite length_map; lia].
    induction w' as [| b' ws IH]; constructor; [destruct b'; simpl; lia | exact IH].
Qed.

Lemma tm_run_valid_bounds : forall M w T,
  tm_valid M ->
  let c := tm_run M T (tm_init M w) in
  tmc_state c < tm_num_states M /\
  Forall (fun a => a < tm_num_syms M) (tmc_left c) /\
  tmc_head c < tm_num_syms M /\
  Forall (fun a => a < tm_num_syms M) (tmc_right c) /\
  length (tmc_left c) + length (tmc_right c) <= length w + T.
Proof.
  intros M w T Hval.
  assert (Hgen : forall steps c0,
    tmc_state c0 < tm_num_states M ->
    Forall (fun a => a < tm_num_syms M) (tmc_left c0) ->
    tmc_head c0 < tm_num_syms M ->
    Forall (fun a => a < tm_num_syms M) (tmc_right c0) ->
    let c := tm_run M steps c0 in
    tmc_state c < tm_num_states M /\
    Forall (fun a => a < tm_num_syms M) (tmc_left c) /\
    tmc_head c < tm_num_syms M /\
    Forall (fun a => a < tm_num_syms M) (tmc_right c) /\
    length (tmc_left c) + length (tmc_right c) <=
      length (tmc_left c0) + length (tmc_right c0) + steps).
  { induction steps as [| s IH]; intros c0 Hq Hl Hh Hr; simpl.
    - repeat split; try assumption; lia.
    - destruct (tm_cfg_valid_step M c0 Hval Hq Hl Hh Hr) as [Hq1 [Hl1 [Hh1 [Hr1 Hlen1]]]].
      destruct (IH (tm_step M c0) Hq1 Hl1 Hh1 Hr1) as [Hq2 [Hl2 [Hh2 [Hr2 Hlen2]]]].
      repeat split; try assumption; lia. }
  destruct (tm_init_valid M w Hval) as [Hq0 [Hl0 [Hh0 [Hr0 Hlen0]]]].
  destruct (Hgen T (tm_init M w) Hq0 Hl0 Hh0 Hr0) as [Hq [Hl [Hh [Hr Hlen]]]].
  repeat split; try assumption; lia.
Qed.

(* ========================================================================= *)
(* 3. Forward Compiler: TM -> WhileLanguage (Linear runs & Poly runs_bitcost)*)
(* ========================================================================= *)

(** Cost-aware IfL lemmas for runs and runs_bitcost: *)
Fixpoint prog_cost (p : prog) : nat :=
  match p with
  | Id | Hd | Tl => 1
  | Quote d => 1 + sz d
  | Fork p1 p2 | Seq p1 p2 => 1 + prog_cost p1 + prog_cost p2
  | While p1 => 1 + prog_cost p1
  end.

Lemma prog_cost_pos : forall p, 1 <= prog_cost p.
Proof. destruct p; simpl; lia. Qed.

Lemma guard_L_bc : forall P s,
  exists tb, runs_bitcost (Guard P) (N L s) s tb /\ tb <= 3.
Proof.
  intros P s. unfold Guard.
  exists 3. split; [| lia].
  change 3 with (1 + 1 + 1).
  eapply rbc_seq; [apply rbc_stop; reflexivity | apply rbc_tl].
Qed.

Lemma guard_nonL_bc : forall P flg s y tp,
  flg <> L ->
  runs_bitcost P s y tp ->
  exists tb, runs_bitcost (Guard P) (N flg s) y tb /\ tb <= tp + sz y + 10.
Proof.
  intros P flg s y tp Hne Hp. unfold Guard.
  eexists; split.
  - eapply rbc_seq; [| apply (rbc_tl (N L y))].
    eapply rbc_loop; [simpl; exact Hne | | apply rbc_stop; reflexivity].
    apply rbc_fork; [apply rbc_quote | eapply rbc_seq; [apply (rbc_tl (N flg s)) | exact Hp]].
  - simpl; lia.
Qed.

Lemma ifL_bitcost_true : forall cond thenP elseP x c y tc tt,
  runs_bitcost cond x c tc ->
  c = L ->
  runs_bitcost thenP x y tt ->
  exists tb,
    runs_bitcost (IfL cond thenP elseP) x y tb /\
    tb <= tc + tt + 4 * sz x + 4 * sz y + 70.
Proof.
  intros cond thenP elseP x c y tc tt Hc -> Ht.
  unfold IfL.
  destruct (guard_L_bc (Fork (Quote L) (Seq Tl elseP)) (N (N L L) x)) as [t1 [Hr1 Hb1]].
  destruct (guard_nonL_bc thenP (N L L) x y tt ltac:(discriminate) Ht) as [t2 [Hr2 Hb2]].
  eexists; split.
  - eapply rbc_seq.
    + apply rbc_fork; [exact Hc | apply rbc_fork; [apply rbc_quote | apply rbc_id]].
    + eapply rbc_seq; [exact Hr1 | exact Hr2].
  - simpl; lia.
Qed.

Lemma ifL_bitcost_false : forall cond thenP elseP x c y tc te,
  runs_bitcost cond x c tc ->
  c <> L ->
  runs_bitcost elseP x y te ->
  exists tb,
    runs_bitcost (IfL cond thenP elseP) x y tb /\
    tb <= tc + te + 4 * sz x + 4 * sz c + 4 * sz y + 70.
Proof.
  intros cond thenP elseP x c y tc te Hc Hne He.
  unfold IfL.
  assert (Hbody : exists tb0,
    runs_bitcost (Fork (Quote L) (Seq Tl elseP)) (N (N L L) x) (N L y) tb0 /\
    tb0 <= te + sz y + 10).
  { eexists; split.
    - apply rbc_fork; [apply rbc_quote | eapply rbc_seq; [apply rbc_tl | exact He]].
    - simpl; lia. }
  destruct Hbody as [tb0 [Hrb0 Hbb0]].
  destruct (guard_nonL_bc (Fork (Quote L) (Seq Tl elseP)) c (N (N L L) x) (N L y) tb0 Hne Hrb0)
    as [t1 [Hr1 Hb1]].
  destruct (guard_L_bc thenP y) as [t2 [Hr2 Hb2]].
  eexists; split.
  - eapply rbc_seq.
    + apply rbc_fork; [exact Hc | apply rbc_fork; [apply rbc_quote | apply rbc_id]].
    + eapply rbc_seq; [exact Hr1 | exact Hr2].
  - simpl in *; lia.
Qed.

(** Unary encodings for TM states, tape symbols, and configurations: *)
Fixpoint enc_unat (n : nat) : data :=
  match n with
  | O => L
  | S k => N tt_ (enc_unat k)
  end.

Definition enc_tmsym (a : nat) : data := N tt_ (enc_unat a).

Definition enc_tmtape (l : list nat) : data := enc_list enc_tmsym l.

Definition enc_tmcfg (M : TM) (c : TMConfig) : data :=
  let flg := if tm_is_halted M (tmc_state c) then L else tt_ in
  N flg (N (enc_unat (tmc_state c))
           (N (enc_tmtape (tmc_left c))
              (N (enc_tmsym (tmc_head c))
                 (enc_tmtape (tmc_right c))))).

Lemma sz_enc_unat : forall n, sz (enc_unat n) = 6 * n + 1.
Proof.
  induction n as [| n IH]; simpl; lia.
Qed.

Lemma sz_enc_tmsym : forall a, sz (enc_tmsym a) = 6 * a + 7.
Proof.
  intro a; unfold enc_tmsym; simpl; rewrite sz_enc_unat; lia.
Qed.

Lemma sz_enc_tmtape_bound : forall K l,
  Forall (fun a => a < K) l ->
  sz (enc_tmtape l) <= (6 * K + 8) * length l + 1.
Proof.
  intros K l H. induction H as [| a l Ha Hl IH]; simpl; [lia |].
  rewrite sz_enc_unat. fold (enc_tmtape l). nia.
Qed.

Lemma sz_enc_tmcfg_bound : forall M c,
  tmc_state c < tm_num_states M ->
  Forall (fun a => a < tm_num_syms M) (tmc_left c) ->
  tmc_head c < tm_num_syms M ->
  Forall (fun a => a < tm_num_syms M) (tmc_right c) ->
  sz (enc_tmcfg M c) <=
    (6 * tm_num_states M + 6 * tm_num_syms M + 30) *
    (length (tmc_left c) + length (tmc_right c) + 1).
Proof.
  intros M c Hq Hl Hh Hr.
  unfold enc_tmcfg.
  pose proof (sz_enc_tmtape_bound (tm_num_syms M) (tmc_left c) Hl) as Hsl.
  pose proof (sz_enc_tmtape_bound (tm_num_syms M) (tmc_right c) Hr) as Hsr.
  destruct (tm_is_halted M (tmc_state c)); simpl;
    rewrite !sz_enc_unat; nia.
Qed.

(** Projections on enc_tmcfg: *)
Definition tmc_p_q : prog := Seq Tl Hd.
Definition tmc_p_l : prog := Seq Tl (Seq Tl Hd).
Definition tmc_p_h : prog := Seq Tl (Seq Tl (Seq Tl Hd)).
Definition tmc_p_r : prog := Seq Tl (Seq Tl (Seq Tl Tl)).

(** Build next enc_tmcfg for fixed (q', w, d) when input is enc_tmcfg M c: *)
Definition prog_tm_move (M : TM) (q' w : nat) (d : Dir) : prog :=
  let flg := if tm_is_halted M q' then L else tt_ in
  let pq := Quote (enc_unat q') in
  let pw := Quote (enc_tmsym w) in
  let p0 := Quote (enc_tmsym 0) in
  match d with
  | Stay =>
      Fork (Quote flg) (Fork pq (Fork tmc_p_l (Fork pw tmc_p_r)))
  | MoveR =>
      IfL tmc_p_r
          (Fork (Quote flg) (Fork pq (Fork (Fork pw tmc_p_l) (Fork p0 (Quote L)))))
          (Fork (Quote flg) (Fork pq (Fork (Fork pw tmc_p_l)
                                           (Fork (Seq tmc_p_r Hd) (Seq tmc_p_r Tl)))))
  | MoveL =>
      IfL tmc_p_l
          (Fork (Quote flg) (Fork pq (Fork (Quote L) (Fork p0 (Fork pw tmc_p_r)))))
          (Fork (Quote flg) (Fork pq (Fork (Seq tmc_p_l Tl)
                                           (Fork (Seq tmc_p_l Hd) (Fork pw tmc_p_r)))))
  end.

Lemma run_proj_bc : forall c,
  (exists t, runs_bitcost tmc_p_q c (hd (tl c)) t /\ t <= 3) /\
  (exists t, runs_bitcost tmc_p_l c (hd (tl (tl c))) t /\ t <= 5) /\
  (exists t, runs_bitcost tmc_p_h c (hd (tl (tl (tl c)))) t /\ t <= 7) /\
  (exists t, runs_bitcost tmc_p_r c (tl (tl (tl (tl c)))) t /\ t <= 7).
Proof.
  intro c. repeat split; unfold tmc_p_q, tmc_p_l, tmc_p_h, tmc_p_r.
  - eexists; split; [eapply rbc_seq; [apply rbc_tl | apply rbc_hd] | lia].
  - eexists; split; [eapply rbc_seq; [apply rbc_tl | eapply rbc_seq; [apply rbc_tl | apply rbc_hd]] | lia].
  - eexists; split; [eapply rbc_seq; [apply rbc_tl | eapply rbc_seq; [apply rbc_tl | eapply rbc_seq; [apply rbc_tl | apply rbc_hd]]] | lia].
  - eexists; split; [eapply rbc_seq; [apply rbc_tl | eapply rbc_seq; [apply rbc_tl | eapply rbc_seq; [apply rbc_tl | apply rbc_tl]]] | lia].
Qed.

Lemma prog_tm_move_bc : forall M c q' w d,
  tm_is_halted M (tmc_state c) = false ->
  tm_trans M (tmc_state c) (tmc_head c) = (q', w, d) ->
  q' < tm_num_states M ->
  w < tm_num_syms M ->
  exists tb,
    runs_bitcost (prog_tm_move M q' w d) (enc_tmcfg M c) (enc_tmcfg M (tm_step M c)) tb /\
    tb <= 40 * sz (enc_tmcfg M c) + 80 * tm_num_states M + 80 * tm_num_syms M + 400.
Proof.
  intros M c q' w d Hnh Etr Hq' Hw.
  unfold tm_step. rewrite Hnh, Etr.
  set (x := enc_tmcfg M c).
  destruct (run_proj_bc x) as [_ [[tl_c [Hrl Hbl]] [_ [tr_c [Hrr Hbr]]]]].
  assert (El : hd (tl (tl x)) = enc_tmtape (tmc_left c)) by reflexivity.
  assert (Er : tl (tl (tl (tl x))) = enc_tmtape (tmc_right c)) by reflexivity.
  rewrite El in Hrl; rewrite Er in Hrr.
  assert (Hsz_l : sz (enc_tmtape (tmc_left c)) <= sz x)
    by (unfold x, enc_tmcfg; simpl; lia).
  assert (Hsz_r : sz (enc_tmtape (tmc_right c)) <= sz x)
    by (unfold x, enc_tmcfg; simpl; lia).
  clearbody x.
  assert (Hsz_q : sz (enc_unat q') <= 6 * tm_num_states M + 1)
    by (rewrite sz_enc_unat; lia).
  assert (Hsz_w : sz (enc_tmsym w) <= 6 * tm_num_syms M + 7)
    by (rewrite sz_enc_tmsym; lia).
  assert (Hsz_0 : sz (enc_tmsym 0) = 7) by reflexivity.
  destruct d; unfold prog_tm_move; cbn [tape_move tmc_left tmc_right tmc_state tmc_head].
  - (* MoveL *)
    destruct (tmc_left c) as [| a l'] eqn:Eleft.
    + assert (Hbr0 : exists tb0,
        runs_bitcost
          (Fork (Quote (if tm_is_halted M q' then L else tt_))
                (Fork (Quote (enc_unat q'))
                      (Fork (Quote L)
                            (Fork (Quote (enc_tmsym 0)) (Fork (Quote (enc_tmsym w)) tmc_p_r)))))
          x (enc_tmcfg M (mkTMCfg q' [] 0 (w :: tmc_right c))) tb0 /\
        tb0 <= 15 * sz x + 40 * tm_num_states M + 40 * tm_num_syms M + 200).
      { eexists; split.
        - unfold enc_tmcfg; cbn [tmc_state tmc_left tmc_head tmc_right].
          change (enc_tmtape []) with L.
          change (enc_tmtape (w :: tmc_right c)) with (N (enc_tmsym w) (enc_tmtape (tmc_right c))).
          apply rbc_fork; [apply rbc_quote |].
          apply rbc_fork; [apply rbc_quote |].
          apply rbc_fork; [apply rbc_quote |].
          apply rbc_fork; [apply rbc_quote |].
          apply rbc_fork; [apply rbc_quote | exact Hrr].
        - destruct (tm_is_halted M q'); cbn [sz tt_]; lia. }
      destruct Hbr0 as [tb0 [Hrb0 Hbb0]].
      edestruct ifL_bitcost_true as [tb [Hrb Hbb]]; [exact Hrl | reflexivity | exact Hrb0 |].
      exists tb; split; [exact Hrb |].
      assert (Hsz_out : sz (enc_tmcfg M (mkTMCfg q' [] 0 (w :: tmc_right c))) <=
                        sz x + 6 * tm_num_states M + 6 * tm_num_syms M + 30).
      { unfold enc_tmcfg; cbn [tmc_state tmc_left tmc_head tmc_right].
        change (enc_tmtape []) with L.
        change (enc_tmtape (w :: tmc_right c)) with (N (enc_tmsym w) (enc_tmtape (tmc_right c))).
        destruct (tm_is_halted M q'); cbn [sz tt_]; lia. }
      lia.
    + assert (Hne : enc_tmtape (a :: l') <> L) by discriminate.
      assert (Hsz_a : sz (enc_tmsym a) + sz (enc_tmtape l') <= sz x).
      { change (enc_tmtape (a :: l')) with (N (enc_tmsym a) (enc_tmtape l')) in Hsz_l.
        cbn [sz] in Hsz_l; lia. }
      assert (Hbr1 : exists tb1,
        runs_bitcost
          (Fork (Quote (if tm_is_halted M q' then L else tt_))
                (Fork (Quote (enc_unat q'))
                      (Fork (Seq tmc_p_l Tl)
                            (Fork (Seq tmc_p_l Hd) (Fork (Quote (enc_tmsym w)) tmc_p_r)))))
          x (enc_tmcfg M (mkTMCfg q' l' a (w :: tmc_right c))) tb1 /\
        tb1 <= 15 * sz x + 40 * tm_num_states M + 40 * tm_num_syms M + 200).
      { eexists; split.
        - unfold enc_tmcfg; cbn [tmc_state tmc_left tmc_head tmc_right].
          change (enc_tmtape (w :: tmc_right c)) with (N (enc_tmsym w) (enc_tmtape (tmc_right c))).
          change (enc_tmtape l') with (tl (enc_tmtape (a :: l'))).
          change (enc_tmsym a) with (hd (enc_tmtape (a :: l'))).
          apply rbc_fork; [apply rbc_quote |].
          apply rbc_fork; [apply rbc_quote |].
          apply rbc_fork; [eapply rbc_seq; [exact Hrl | apply rbc_tl] |].
          apply rbc_fork; [eapply rbc_seq; [exact Hrl | apply rbc_hd] |].
          apply rbc_fork; [apply rbc_quote | exact Hrr].
        - change (tl (enc_tmtape (a :: l'))) with (enc_tmtape l').
          change (hd (enc_tmtape (a :: l'))) with (enc_tmsym a).
          destruct (tm_is_halted M q'); cbn [sz tt_]; lia. }
      destruct Hbr1 as [tb1 [Hrb1 Hbb1]].
      edestruct ifL_bitcost_false as [tb [Hrb Hbb]]; [exact Hrl | exact Hne | exact Hrb1 |].
      exists tb; split; [exact Hrb |].
      assert (Hsz_al : sz (enc_tmtape (a :: l')) <= sz x) by exact Hsz_l.
      assert (Hsz_out : sz (enc_tmcfg M (mkTMCfg q' l' a (w :: tmc_right c))) <=
                        2 * sz x + 6 * tm_num_states M + 6 * tm_num_syms M + 30).
      { unfold enc_tmcfg; cbn [tmc_state tmc_left tmc_head tmc_right].
        change (enc_tmtape (w :: tmc_right c)) with (N (enc_tmsym w) (enc_tmtape (tmc_right c))).
        destruct (tm_is_halted M q'); cbn [sz tt_]; lia. }
      lia.
  - (* MoveR *)
    destruct (tmc_right c) as [| a r'] eqn:Eright.
    + assert (Hbr0 : exists tb0,
        runs_bitcost
          (Fork (Quote (if tm_is_halted M q' then L else tt_))
                (Fork (Quote (enc_unat q'))
                      (Fork (Fork (Quote (enc_tmsym w)) tmc_p_l)
                            (Fork (Quote (enc_tmsym 0)) (Quote L)))))
          x (enc_tmcfg M (mkTMCfg q' (w :: tmc_left c) 0 [])) tb0 /\
        tb0 <= 15 * sz x + 40 * tm_num_states M + 40 * tm_num_syms M + 200).
      { eexists; split.
        - unfold enc_tmcfg; cbn [tmc_state tmc_left tmc_head tmc_right].
          change (enc_tmtape []) with L.
          change (enc_tmtape (w :: tmc_left c)) with (N (enc_tmsym w) (enc_tmtape (tmc_left c))).
          apply rbc_fork; [apply rbc_quote |].
          apply rbc_fork; [apply rbc_quote |].
          apply rbc_fork; [apply rbc_fork; [apply rbc_quote | exact Hrl] |].
          apply rbc_fork; [apply rbc_quote | apply rbc_quote].
        - destruct (tm_is_halted M q'); cbn [sz tt_]; lia. }
      destruct Hbr0 as [tb0 [Hrb0 Hbb0]].
      edestruct ifL_bitcost_true as [tb [Hrb Hbb]]; [exact Hrr | reflexivity | exact Hrb0 |].
      exists tb; split; [exact Hrb |].
      assert (Hsz_out : sz (enc_tmcfg M (mkTMCfg q' (w :: tmc_left c) 0 [])) <=
                        sz x + 6 * tm_num_states M + 6 * tm_num_syms M + 30).
      { unfold enc_tmcfg; cbn [tmc_state tmc_left tmc_head tmc_right].
        change (enc_tmtape []) with L.
        change (enc_tmtape (w :: tmc_left c)) with (N (enc_tmsym w) (enc_tmtape (tmc_left c))).
        destruct (tm_is_halted M q'); cbn [sz tt_]; lia. }
      lia.
    + assert (Hne : enc_tmtape (a :: r') <> L) by discriminate.
      assert (Hsz_a : sz (enc_tmsym a) + sz (enc_tmtape r') <= sz x).
      { change (enc_tmtape (a :: r')) with (N (enc_tmsym a) (enc_tmtape r')) in Hsz_r.
        cbn [sz] in Hsz_r; lia. }
      assert (Hbr1 : exists tb1,
        runs_bitcost
          (Fork (Quote (if tm_is_halted M q' then L else tt_))
                (Fork (Quote (enc_unat q'))
                      (Fork (Fork (Quote (enc_tmsym w)) tmc_p_l)
                            (Fork (Seq tmc_p_r Hd) (Seq tmc_p_r Tl)))))
          x (enc_tmcfg M (mkTMCfg q' (w :: tmc_left c) a r')) tb1 /\
        tb1 <= 15 * sz x + 40 * tm_num_states M + 40 * tm_num_syms M + 200).
      { eexists; split.
        - unfold enc_tmcfg; cbn [tmc_state tmc_left tmc_head tmc_right].
          change (enc_tmtape (w :: tmc_left c)) with (N (enc_tmsym w) (enc_tmtape (tmc_left c))).
          change (enc_tmsym a) with (hd (enc_tmtape (a :: r'))).
          change (enc_tmtape r') with (tl (enc_tmtape (a :: r'))).
          apply rbc_fork; [apply rbc_quote |].
          apply rbc_fork; [apply rbc_quote |].
          apply rbc_fork; [apply rbc_fork; [apply rbc_quote | exact Hrl] |].
          apply rbc_fork; [eapply rbc_seq; [exact Hrr | apply rbc_hd]
                         | eapply rbc_seq; [exact Hrr | apply rbc_tl]].
        - change (hd (enc_tmtape (a :: r'))) with (enc_tmsym a).
          change (tl (enc_tmtape (a :: r'))) with (enc_tmtape r').
          destruct (tm_is_halted M q'); cbn [sz tt_]; lia. }
      destruct Hbr1 as [tb1 [Hrb1 Hbb1]].
      edestruct ifL_bitcost_false as [tb [Hrb Hbb]]; [exact Hrr | exact Hne | exact Hrb1 |].
      exists tb; split; [exact Hrb |].
      assert (Hsz_ar : sz (enc_tmtape (a :: r')) <= sz x) by exact Hsz_r.
      assert (Hsz_out : sz (enc_tmcfg M (mkTMCfg q' (w :: tmc_left c) a r')) <=
                        2 * sz x + 6 * tm_num_states M + 6 * tm_num_syms M + 30).
      { unfold enc_tmcfg; cbn [tmc_state tmc_left tmc_head tmc_right].
        change (enc_tmtape (w :: tmc_left c)) with (N (enc_tmsym w) (enc_tmtape (tmc_left c))).
        destruct (tm_is_halted M q'); cbn [sz tt_]; lia. }
      lia.
  - (* Stay *)
    eexists; split.
    + unfold enc_tmcfg; cbn [tmc_state tmc_left tmc_head tmc_right].
      apply rbc_fork; [apply rbc_quote |].
      apply rbc_fork; [apply rbc_quote |].
      apply rbc_fork; [exact Hrl |].
      apply rbc_fork; [apply rbc_quote | exact Hrr].
    + destruct (tm_is_halted M q'); cbn [sz tt_]; lia.
Qed.

(** Generic unary bounded cascade: given getter : prog producing enc_unat (n - base)
    for base <= n < base + rem, dispatch to body n! *)
Fixpoint dispatch_unat (rem base : nat) (getter : prog) (body : nat -> prog) : prog :=
  match rem with
  | O => Quote L
  | S rem' =>
      IfL getter
          (body base)
          (dispatch_unat rem' (S base) (Seq getter Tl) body)
  end.

Lemma dispatch_unat_bc : forall rem base getter body x k y tg tb_body,
  k < rem ->
  runs_bitcost getter x (enc_unat k) tg ->
  runs_bitcost (body (base + k)) x y tb_body ->
  exists tb,
    runs_bitcost (dispatch_unat rem base getter body) x y tb /\
    tb <= (rem + 1) * (tg + 2 * rem + 4 * sz x + 4 * sz y + 24 * rem + 100) + tb_body.
Proof.
  induction rem as [| rem IH]; intros base getter body x k y tg tb_body Hlt Hget Hbody; [lia |].
  simpl.
  destruct k as [| k'].
  - replace (base + 0) with base in Hbody by lia.
    edestruct ifL_bitcost_true as [tb [Hrb Hbb]]; [exact Hget | reflexivity | exact Hbody |].
    exists tb; split; [exact Hrb | nia].
  - assert (Hne : enc_unat (S k') <> L) by discriminate.
    assert (Hget' : runs_bitcost (Seq getter Tl) x (enc_unat k') (1 + tg + 1)).
    { change (enc_unat k') with (tl (enc_unat (S k'))).
      eapply rbc_seq; [exact Hget | apply rbc_tl]. }
    replace (base + S k') with (S base + k') in Hbody by lia.
    destruct (IH (S base) (Seq getter Tl) body x k' y (1 + tg + 1) tb_body ltac:(lia) Hget' Hbody)
      as [tb_rec [Hr_rec Hb_rec]].
    edestruct ifL_bitcost_false as [tb [Hrb Hbb]]; [exact Hget | exact Hne | exact Hr_rec |].
    exists tb; split; [exact Hrb |].
    assert (Hsz_k : sz (enc_unat (S k')) <= 6 * rem + 7) by (rewrite sz_enc_unat; lia).
    nia.
Qed.

(** Wait: also prove a constant-overhead WhileComplexity.runs bound for prog_tm_move and dispatch_unat! *)
Lemma guard_L_runs : forall P s,
  exists t, runs (Guard P) (N L s) s t /\ t <= 3.
Proof.
  intros P s. unfold Guard.
  exists 3; split; [| lia].
  change 3 with (S (1 + 1)).
  eapply rn_seq; [apply rn_stop; reflexivity | apply rn_tl].
Qed.

Lemma guard_nonL_runs : forall P flg s y tp,
  flg <> L ->
  runs P s y tp ->
  exists t, runs (Guard P) (N flg s) y t /\ t <= tp + 8.
Proof.
  intros P flg s y tp Hne Hp. unfold Guard.
  eexists; split.
  - eapply rn_seq; [| apply (rn_tl (N L y))].
    eapply rn_loop; [simpl; exact Hne | | apply rn_stop; reflexivity].
    apply rn_fork; [apply rn_quote | eapply rn_seq; [apply (rn_tl (N flg s)) | exact Hp]].
  - lia.
Qed.

Lemma ifL_runs_true : forall cond thenP elseP x y tc tt,
  runs cond x L tc ->
  runs thenP x y tt ->
  exists t, runs (IfL cond thenP elseP) x y t /\ t <= tc + tt + 25.
Proof.
  intros cond thenP elseP x y tc tt Hc Ht.
  unfold IfL.
  destruct (guard_L_runs (Fork (Quote L) (Seq Tl elseP)) (N (N L L) x)) as [t1 [Hr1 Hb1]].
  destruct (guard_nonL_runs thenP (N L L) x y tt ltac:(discriminate) Ht) as [t2 [Hr2 Hb2]].
  eexists; split.
  - eapply rn_seq.
    + apply rn_fork; [exact Hc | apply rn_fork; [apply rn_quote | apply rn_id]].
    + eapply rn_seq; [exact Hr1 | exact Hr2].
  - lia.
Qed.

Lemma ifL_runs_false : forall cond thenP elseP x c y tc te,
  runs cond x c tc ->
  c <> L ->
  runs elseP x y te ->
  exists t, runs (IfL cond thenP elseP) x y t /\ t <= tc + te + 25.
Proof.
  intros cond thenP elseP x c y tc te Hc Hne He.
  unfold IfL.
  assert (Hbody : exists t0,
    runs (Fork (Quote L) (Seq Tl elseP)) (N (N L L) x) (N L y) t0 /\ t0 <= te + 4).
  { eexists; split.
    - apply rn_fork; [apply rn_quote | eapply rn_seq; [apply rn_tl | exact He]].
    - lia. }
  destruct Hbody as [t0 [Hr0 Hb0]].
  destruct (guard_nonL_runs (Fork (Quote L) (Seq Tl elseP)) c (N (N L L) x) (N L y) t0 Hne Hr0)
    as [t1 [Hr1 Hb1]].
  destruct (guard_L_runs thenP y) as [t2 [Hr2 Hb2]].
  eexists; split.
  - eapply rn_seq.
    + apply rn_fork; [exact Hc | apply rn_fork; [apply rn_quote | apply rn_id]].
    + eapply rn_seq; [exact Hr1 | exact Hr2].
  - lia.
Qed.

Lemma prog_tm_move_runs_const : forall M c q' w d,
  tm_is_halted M (tmc_state c) = false ->
  tm_trans M (tmc_state c) (tmc_head c) = (q', w, d) ->
  exists t,
    runs (prog_tm_move M q' w d) (enc_tmcfg M c) (enc_tmcfg M (tm_step M c)) t /\
    t <= 80.
Proof.
  intros M c q' w d Hnh Etr.
  unfold tm_step. rewrite Hnh, Etr.
  set (x := enc_tmcfg M c).
  assert (Hrl : runs tmc_p_l x (enc_tmtape (tmc_left c)) 5)
    by (unfold tmc_p_l; change 5 with (S (1 + S (1 + 1)));
        eapply rn_seq; [apply rn_tl | eapply rn_seq; [apply rn_tl | apply rn_hd]]).
  assert (Hrr : runs tmc_p_r x (enc_tmtape (tmc_right c)) 7)
    by (unfold tmc_p_r; change 7 with (S (1 + S (1 + S (1 + 1))));
        eapply rn_seq; [apply rn_tl | eapply rn_seq; [apply rn_tl | eapply rn_seq; [apply rn_tl | apply rn_tl]]]).
  destruct d; unfold prog_tm_move; simpl.
  - destruct (tmc_left c) as [| a l'] eqn:El; simpl.
    + assert (Hb0 : exists t0,
        runs (Fork (Quote (if tm_is_halted M q' then L else tt_))
                   (Fork (Quote (enc_unat q'))
                         (Fork (Quote L)
                               (Fork (Quote (enc_tmsym 0)) (Fork (Quote (enc_tmsym w)) tmc_p_r)))))
             x (enc_tmcfg M (mkTMCfg q' [] 0 (w :: tmc_right c))) t0 /\ t0 <= 25).
      { eexists; split.
        - unfold enc_tmcfg; simpl.
          apply rn_fork; [apply rn_quote |].
          apply rn_fork; [apply rn_quote |].
          apply rn_fork; [apply rn_quote |].
          apply rn_fork; [apply rn_quote |].
          apply rn_fork; [apply rn_quote | exact Hrr].
        - lia. }
      destruct Hb0 as [t0 [Hr0 Ht0]].
      edestruct ifL_runs_true as [t [Hr Ht]]; [exact Hrl | exact Hr0 |].
      exists t; split; [exact Hr | lia].
    + assert (Hb1 : exists t1,
        runs (Fork (Quote (if tm_is_halted M q' then L else tt_))
                   (Fork (Quote (enc_unat q'))
                         (Fork (Seq tmc_p_l Tl)
                               (Fork (Seq tmc_p_l Hd) (Fork (Quote (enc_tmsym w)) tmc_p_r)))))
             x (enc_tmcfg M (mkTMCfg q' l' a (w :: tmc_right c))) t1 /\ t1 <= 35).
      { eexists; split.
        - unfold enc_tmcfg; simpl.
          change (enc_tmtape l') with (tl (enc_tmtape (a :: l'))).
          change (enc_tmsym a) with (hd (enc_tmtape (a :: l'))).
          apply rn_fork; [apply rn_quote |].
          apply rn_fork; [apply rn_quote |].
          apply rn_fork; [eapply rn_seq; [exact Hrl | apply rn_tl] |].
          apply rn_fork; [eapply rn_seq; [exact Hrl | apply rn_hd] |].
          apply rn_fork; [apply rn_quote | exact Hrr].
        - lia. }
      destruct Hb1 as [t1 [Hr1 Ht1]].
      edestruct ifL_runs_false as [t [Hr Ht]]; [exact Hrl | discriminate | exact Hr1 |].
      exists t; split; [exact Hr | lia].
  - destruct (tmc_right c) as [| a r'] eqn:Er; simpl.
    + assert (Hb0 : exists t0,
        runs (Fork (Quote (if tm_is_halted M q' then L else tt_))
                   (Fork (Quote (enc_unat q'))
                         (Fork (Fork (Quote (enc_tmsym w)) tmc_p_l)
                               (Fork (Quote (enc_tmsym 0)) (Quote L)))))
             x (enc_tmcfg M (mkTMCfg q' (w :: tmc_left c) 0 [])) t0 /\ t0 <= 25).
      { eexists; split.
        - unfold enc_tmcfg; simpl.
          apply rn_fork; [apply rn_quote |].
          apply rn_fork; [apply rn_quote |].
          apply rn_fork; [apply rn_fork; [apply rn_quote | exact Hrl] |].
          apply rn_fork; [apply rn_quote | apply rn_quote].
        - lia. }
      destruct Hb0 as [t0 [Hr0 Ht0]].
      edestruct ifL_runs_true as [t [Hr Ht]]; [exact Hrr | exact Hr0 |].
      exists t; split; [exact Hr | lia].
    + assert (Hb1 : exists t1,
        runs (Fork (Quote (if tm_is_halted M q' then L else tt_))
                   (Fork (Quote (enc_unat q'))
                         (Fork (Fork (Quote (enc_tmsym w)) tmc_p_l)
                               (Fork (Seq tmc_p_r Hd) (Seq tmc_p_r Tl)))))
             x (enc_tmcfg M (mkTMCfg q' (w :: tmc_left c) a r')) t1 /\ t1 <= 35).
      { eexists; split.
        - unfold enc_tmcfg; simpl.
          change (enc_tmsym a) with (hd (enc_tmtape (a :: r'))).
          change (enc_tmtape r') with (tl (enc_tmtape (a :: r'))).
          apply rn_fork; [apply rn_quote |].
          apply rn_fork; [apply rn_quote |].
          apply rn_fork; [apply rn_fork; [apply rn_quote | exact Hrl] |].
          apply rn_fork; [eapply rn_seq; [exact Hrr | apply rn_hd]
                         | eapply rn_seq; [exact Hrr | apply rn_tl]].
        - lia. }
      destruct Hb1 as [t1 [Hr1 Ht1]].
      edestruct ifL_runs_false as [t [Hr Ht]]; [exact Hrr | discriminate | exact Hr1 |].
      exists t; split; [exact Hr | lia].
  - eexists; split.
    + unfold enc_tmcfg; simpl.
      apply rn_fork; [apply rn_quote |].
      apply rn_fork; [apply rn_quote |].
      apply rn_fork; [exact Hrl |].
      apply rn_fork; [apply rn_quote | exact Hrr].
    + lia.
Qed.

Lemma dispatch_unat_runs_const : forall rem base getter body x k y tg tb_body,
  k < rem ->
  runs getter x (enc_unat k) tg ->
  runs (body (base + k)) x y tb_body ->
  exists t,
    runs (dispatch_unat rem base getter body) x y t /\
    t <= (rem + 1) * (tg + 2 * rem + 30) + tb_body.
Proof.
  induction rem as [| rem IH]; intros base getter body x k y tg tb_body Hlt Hget Hbody; [lia |].
  simpl. destruct k as [| k'].
  - replace (base + 0) with base in Hbody by lia.
    edestruct ifL_runs_true as [t [Hr Ht]]; [exact Hget | exact Hbody |].
    exists t; split; [exact Hr | nia].
  - assert (Hget' : runs (Seq getter Tl) x (enc_unat k') (S (tg + 1)))
      by (change (enc_unat k') with (tl (enc_unat (S k'))); eapply rn_seq; [exact Hget | apply rn_tl]).
    replace (base + S k') with (S base + k') in Hbody by lia.
    destruct (IH (S base) (Seq getter Tl) body x k' y (S (tg + 1)) tb_body ltac:(lia) Hget' Hbody)
      as [t_rec [Hr_rec Ht_rec]].
    edestruct ifL_runs_false as [t [Hr Ht]]; [exact Hget | discriminate | exact Hr_rec |].
    exists t; split; [exact Hr | nia].
Qed.

(** Full 1-step transition program in WhileLanguage: *)
Definition compile_tm_step (M : TM) : prog :=
  dispatch_unat (tm_num_states M) 0 tmc_p_q
    (fun q =>
       dispatch_unat (tm_num_syms M) 0 (Seq tmc_p_h Tl)
         (fun a =>
            let '(q', w, d) := tm_trans M q a in
            prog_tm_move M q' w d)).

Lemma compile_tm_step_runs_and_bc : forall M c,
  tm_valid M ->
  tmc_state c < tm_num_states M ->
  Forall (fun a => a < tm_num_syms M) (tmc_left c) ->
  tmc_head c < tm_num_syms M ->
  Forall (fun a => a < tm_num_syms M) (tmc_right c) ->
  tm_is_halted M (tmc_state c) = false ->
  let C_st := tm_num_states M + tm_num_syms M + 60 in
  (exists t,
     runs (compile_tm_step M) (enc_tmcfg M c) (enc_tmcfg M (tm_step M c)) t /\
     t <= 100 * C_st * C_st) /\
  (exists tb,
     runs_bitcost (compile_tm_step M) (enc_tmcfg M c) (enc_tmcfg M (tm_step M c)) tb /\
     tb <= 15 * C_st * C_st * (sz (enc_tmcfg M c) + C_st)).
Proof.
  intros M c Hval Hq Hl Hh Hr Hnh C_st.
  destruct Hval as [Hsyms [_ [_ [_ [_ Htr]]]]].
  pose proof (Htr (tmc_state c) (tmc_head c) Hq Hh) as Htr_ca.
  destruct (tm_trans M (tmc_state c) (tmc_head c)) as [[q' w] d] eqn:Etr.
  destruct Htr_ca as [Hq' Hw].
  unfold compile_tm_step.
  split.
  - (* runs *)
    destruct (prog_tm_move_runs_const M c q' w d Hnh Etr) as [tmv [Hrmv Htmv]].
    assert (Hgh : runs (Seq tmc_p_h Tl) (enc_tmcfg M c) (enc_unat (tmc_head c)) 9).
    { unfold tmc_p_h.
      change (enc_unat (tmc_head c)) with (tl (hd (tl (tl (tl (enc_tmcfg M c)))))).
      change 9 with (S (7 + 1)).
      eapply rn_seq; [| apply rn_tl].
      change 7 with (S (1 + S (1 + S (1 + 1)))).
      eapply rn_seq; [apply rn_tl | eapply rn_seq; [apply rn_tl | eapply rn_seq; [apply rn_tl | apply rn_hd]]]. }
    assert (Hbody_a : runs (let '(q'0, w0, d0) := tm_trans M (tmc_state c) (0 + tmc_head c) in
                            prog_tm_move M q'0 w0 d0)
                           (enc_tmcfg M c) (enc_tmcfg M (tm_step M c)) tmv)
      by (simpl; rewrite Etr; exact Hrmv).
    destruct (dispatch_unat_runs_const (tm_num_syms M) 0 (Seq tmc_p_h Tl)
                (fun a => let '(q'0, w0, d0) := tm_trans M (tmc_state c) a in prog_tm_move M q'0 w0 d0)
                (enc_tmcfg M c) (tmc_head c) (enc_tmcfg M (tm_step M c)) 9 tmv Hh Hgh Hbody_a)
      as [ta [Hra Hta]].
    assert (Hgq : runs tmc_p_q (enc_tmcfg M c) (enc_unat (tmc_state c)) 3)
      by (unfold tmc_p_q; change 3 with (S (1 + 1)); eapply rn_seq; [apply rn_tl | apply rn_hd]).
    destruct (dispatch_unat_runs_const (tm_num_states M) 0 tmc_p_q
                (fun q => dispatch_unat (tm_num_syms M) 0 (Seq tmc_p_h Tl)
                            (fun a => let '(q'0, w0, d0) := tm_trans M q a in prog_tm_move M q'0 w0 d0))
                (enc_tmcfg M c) (tmc_state c) (enc_tmcfg M (tm_step M c)) 3 ta Hq Hgq Hra)
      as [tq [Hrq Htq]].
    exists tq; split; [exact Hrq | unfold C_st; nia].
  - (* runs_bitcost *)
    destruct (prog_tm_move_bc M c q' w d Hnh Etr Hq' Hw) as [tbmv [Hbmv Htbmv]].
    destruct (run_proj_bc (enc_tmcfg M c)) as [[tgq [Hrgq Hbgq]] [_ [[tgh [Hrgh Hbgh]] _]]].
    assert (Hgh : runs_bitcost (Seq tmc_p_h Tl) (enc_tmcfg M c) (enc_unat (tmc_head c)) (1 + tgh + 1)).
    { change (enc_unat (tmc_head c)) with (tl (hd (tl (tl (tl (enc_tmcfg M c)))))).
      eapply rbc_seq; [exact Hrgh | apply rbc_tl]. }
    assert (Hbody_a : runs_bitcost (let '(q'0, w0, d0) := tm_trans M (tmc_state c) (0 + tmc_head c) in
                                    prog_tm_move M q'0 w0 d0)
                                   (enc_tmcfg M c) (enc_tmcfg M (tm_step M c)) tbmv)
      by (simpl; rewrite Etr; exact Hbmv).
    destruct (dispatch_unat_bc (tm_num_syms M) 0 (Seq tmc_p_h Tl)
                (fun a => let '(q'0, w0, d0) := tm_trans M (tmc_state c) a in prog_tm_move M q'0 w0 d0)
                (enc_tmcfg M c) (tmc_head c) (enc_tmcfg M (tm_step M c)) (1 + tgh + 1) tbmv Hh Hgh Hbody_a)
      as [tba [Hrba Htba]].
    destruct (dispatch_unat_bc (tm_num_states M) 0 tmc_p_q
                (fun q => dispatch_unat (tm_num_syms M) 0 (Seq tmc_p_h Tl)
                            (fun a => let '(q'0, w0, d0) := tm_trans M q a in prog_tm_move M q'0 w0 d0))
                (enc_tmcfg M c) (tmc_state c) (enc_tmcfg M (tm_step M c)) tgq tba Hq Hrgq Hrba)
      as [tbq [Hrbq Htbq]].
    exists tbq; split; [exact Hrbq |].
    set (S0 := sz (enc_tmcfg M c)) in *.
    set (S1 := sz (enc_tmcfg M (tm_step M c))) in *.
    assert (HC1 : tm_num_states M + 1 <= C_st /\ tm_num_syms M + 1 <= C_st /\
                  80 * tm_num_states M + 80 * tm_num_syms M + 400 <= 80 * C_st /\ 60 <= C_st)
      by (unfold C_st; lia).
    assert (HS1 : S1 <= 41 * S0 + 80 * C_st).
    { pose proof (bitcost_bounds_output_size _ _ _ _ Hbmv) as Hsb.
      fold S0 S1 in Hsb. clear -Hsb Htbmv HC1; lia. }
    assert (Hmv : tbmv <= 40 * S0 + 80 * C_st) by (clear -Htbmv HC1; lia).
    clearbody C_st S0 S1.
    assert (Hla : (1 + tgh + 1) + 2 * tm_num_syms M + 4 * S0 + 4 * S1 + 24 * tm_num_syms M + 100 <=
                  200 * S0 + 360 * C_st) by (clear -Hbgh HS1 HC1; lia).
    assert (Hma : (tm_num_syms M + 1) * ((1 + tgh + 1) + 2 * tm_num_syms M + 4 * S0 + 4 * S1 + 24 * tm_num_syms M + 100) <=
                  C_st * (200 * S0 + 360 * C_st))
      by (apply Nat.mul_le_mono; [lia | exact Hla]).
    assert (Ha : tba <= C_st * (240 * S0 + 440 * C_st)).
    { assert (H40 : 40 * S0 + 80 * C_st <= C_st * (40 * S0 + 80 * C_st)).
      { replace (40 * S0 + 80 * C_st) with (1 * (40 * S0 + 80 * C_st)) at 1 by lia.
        apply Nat.mul_le_mono; lia. }
      assert (Hdist : C_st * (200 * S0 + 360 * C_st) + C_st * (40 * S0 + 80 * C_st) =
                      C_st * (240 * S0 + 440 * C_st))
        by (rewrite <- Nat.mul_add_distr_l; f_equal; lia).
      lia. }
    assert (Hlq : tgq + 2 * tm_num_states M + 4 * S0 + 4 * S1 + 24 * tm_num_states M + 100 <=
                  200 * S0 + 360 * C_st) by (clear -Hbgq HS1 HC1; lia).
    assert (Hmq : (tm_num_states M + 1) * (tgq + 2 * tm_num_states M + 4 * S0 + 4 * S1 + 24 * tm_num_states M + 100) <=
                  C_st * (200 * S0 + 360 * C_st))
      by (apply Nat.mul_le_mono; [lia | exact Hlq]).
    assert (Hq_tot : tbq <= C_st * (440 * S0 + 800 * C_st)).
    { assert (Hdist : C_st * (200 * S0 + 360 * C_st) + C_st * (240 * S0 + 440 * C_st) =
                      C_st * (440 * S0 + 800 * C_st))
        by (rewrite <- Nat.mul_add_distr_l; f_equal; lia).
      lia. }
    assert (Hfin : 440 * S0 + 800 * C_st <= (15 * C_st) * (S0 + C_st)).
    { rewrite Nat.mul_add_distr_l.
      assert (440 * S0 <= (15 * C_st) * S0) by (apply Nat.mul_le_mono; lia).
      assert (800 * C_st <= (15 * C_st) * C_st) by (apply Nat.mul_le_mono; lia).
      lia. }
    assert (Hfin2 : C_st * (440 * S0 + 800 * C_st) <= C_st * ((15 * C_st) * (S0 + C_st)))
      by (apply Nat.mul_le_mono; [lia | exact Hfin]).
    replace (15 * C_st * C_st * (S0 + C_st)) with (C_st * ((15 * C_st) * (S0 + C_st)))
      by (clear; nia).
    lia.
Qed.

(** Initialize enc_bits w -> enc_tmcfg M (tm_init M w) in linear runs & quadratic bitcost: *)
Definition map_bitsym_step : prog :=
  Fork (Seq Hd Tl)
       (Fork (IfB (Seq Hd Hd) (Quote (enc_tmsym 2)) (Quote (enc_tmsym 1)))
             Tl).

Definition map_bitsym_prog : prog :=
  Seq (Fork Id (Quote L))
      (Seq (While map_bitsym_step)
           (Seq (Fork Tl (Quote L)) rev_app)).

Lemma step_quad_bound_k : forall c k step rec u v,
  1 <= c ->
  step <= c * (u + v + k) ->
  rec <= c * (u + 1) * (u + S v + k) ->
  1 + step + rec <= c * (S u + 1) * (S u + v + k).
Proof. intros; nia. Qed.

Lemma mul3_mono : forall a1 b1 a2 b2 a3 b3,
  a1 <= b1 -> a2 <= b2 -> a3 <= b3 -> a1 * a2 * a3 <= b1 * b2 * b3.
Proof.
  intros; apply Nat.mul_le_mono; [apply Nat.mul_le_mono; assumption | assumption].
Qed.

Lemma rev_app_runs_bc_20 : forall {X : Type} (f : X -> data) (a b : list X),
  (forall x, In x a -> sz (f x) <= 20) ->
  (forall x, In x b -> sz (f x) <= 20) ->
  (exists t, runs rev_app (N (enc_list f a) (enc_list f b))
                  (enc_list f (rev_append a b)) t /\
             t <= 15 * length a + 10) /\
  (exists tb, runs_bitcost rev_app (N (enc_list f a) (enc_list f b))
                           (enc_list f (rev_append a b)) tb /\
              tb <= 240 * (length a + 1) * (length a + length b + 2)).
Proof.
  intros X f a b Ha Hb.
  unfold rev_app.
  assert (Hloop : forall u v,
    (forall x, In x u -> sz (f x) <= 20) ->
    (forall x, In x v -> sz (f x) <= 20) ->
    (exists t, runs (While rev_step) (N (enc_list f u) (enc_list f v))
                    (N L (enc_list f (rev_append u v))) t /\
               t <= 15 * length u + 2) /\
    (exists tb, runs_bitcost (While rev_step) (N (enc_list f u) (enc_list f v))
                             (N L (enc_list f (rev_append u v))) tb /\
                tb <= 200 * (length u + 1) * (length u + length v + 1))).
  { induction u as [| x u IH]; intros v Hu Hv; cbn [enc_list rev_append length].
    - split.
      + exists 1; split; [apply rn_stop; reflexivity | lia].
      + exists 1; split; [apply rbc_stop; reflexivity | lia].
    - fold (enc_list f u) (enc_list f v) (enc_list f (rev_append u (x :: v))). assert (Hu' : forall y, In y u -> sz (f y) <= 20) by (intros y Hy; apply Hu; right; exact Hy).
      assert (Hv' : forall y, In y (x :: v) -> sz (f y) <= 20)
        by (intros y [<- | Hy]; [apply Hu; left; reflexivity | apply Hv; exact Hy]).
      destruct (IH (x :: v) Hu' Hv') as [[t1 [Hr1 Ht1]] [tb1 [Hrb1 Htb1]]].
      split.
      + eexists; split.
        * eapply rn_loop; [discriminate | | exact Hr1].
          unfold rev_step.
          apply rn_fork; [eapply rn_seq; [apply rn_hd | apply rn_tl]
                         | apply rn_fork; [eapply rn_seq; [apply rn_hd | apply rn_hd] | apply rn_tl]].
        * lia.
      + assert (Hsz_u : sz (enc_list f u) <= 21 * length u + 1).
        { clear -Hu'. induction u as [| z us IHs]; simpl; [lia |].
          assert (Hz : sz (f z) <= 20) by (apply Hu'; left; reflexivity).
          assert (Hus : sz (enc_list f us) <= 21 * length us + 1)
            by (apply IHs; intros y Hy; apply Hu'; right; exact Hy).
          lia. }
        assert (Hsz_v : sz (enc_list f v) <= 21 * length v + 1).
        { clear -Hv. induction v as [| z vs IHs]; simpl; [lia |].
          assert (Hz : sz (f z) <= 20) by (apply Hv; left; reflexivity).
          assert (Hvs : sz (enc_list f vs) <= 21 * length vs + 1)
            by (apply IHs; intros y Hy; apply Hv; right; exact Hy).
          lia. }
        assert (Hx : sz (f x) <= 20) by (apply Hu; left; reflexivity).
        change (enc_list f (x :: v)) with (N (f x) (enc_list f v)) in Hrb1.
        eexists; split.
        * eapply rbc_loop; [discriminate | | exact Hrb1].
          unfold rev_step.
          apply rbc_fork; [eapply rbc_seq; [apply rbc_hd | apply rbc_tl]
                          | apply rbc_fork; [eapply rbc_seq; [apply rbc_hd | apply rbc_hd] | apply rbc_tl]].
        * cbn [hd tl sz]; cbn [length] in Htb1.
          apply (step_quad_bound_k 200 1 _ tb1 (length u) (length v)); [lia | lia | exact Htb1]. }
  destruct (Hloop a b Ha Hb) as [[t1 [Hr1 Ht1]] [tb1 [Hrb1 Htb1]]].
  split.
  - eexists; split; [eapply rn_seq; [exact Hr1 | apply rn_tl] | lia].
  - eexists; split; [eapply rbc_seq; [exact Hrb1 | apply rbc_tl] |].
    assert (Hm1 : 200 * (length a + 1) * (length a + length b + 1) <=
                  200 * (length a + 1) * (length a + length b + 2))
      by (apply mul3_mono; lia).
    assert (Hm2 : 1 * 1 * 2 <= 40 * (length a + 1) * (length a + length b + 2))
      by (apply mul3_mono; lia).
    assert (Hdist : 200 * (length a + 1) * (length a + length b + 2) +
                    40 * (length a + 1) * (length a + length b + 2) =
                    240 * (length a + 1) * (length a + length b + 2)).
    { set (P := (length a + 1) * (length a + length b + 2)).
      replace (200 * (length a + 1) * (length a + length b + 2)) with (200 * P)
        by (unfold P; apply Nat.mul_assoc).
      replace (40 * (length a + 1) * (length a + length b + 2)) with (40 * P)
        by (unfold P; apply Nat.mul_assoc).
      replace (240 * (length a + 1) * (length a + length b + 2)) with (240 * P)
        by (unfold P; apply Nat.mul_assoc).
      lia. }
    lia.
Qed.

Lemma map_bitsym_runs_bc : forall w,
  (exists t, runs map_bitsym_prog (enc_bits w) (enc_tmtape (map bit_sym w)) t /\
             t <= 100 * length w + 50) /\
  (exists tb, runs_bitcost map_bitsym_prog (enc_bits w) (enc_tmtape (map bit_sym w)) tb /\
              tb <= 500 * (length w + 10) * (length w + 10)).
Proof.
  intro w. unfold map_bitsym_prog.
  assert (Hloop : forall u acc,
    Forall (fun a => a < 3) acc ->
    (exists t, runs (While map_bitsym_step)
                    (N (enc_bits u) (enc_tmtape acc))
                    (N L (enc_tmtape (rev_append (map bit_sym u) acc))) t /\
               t <= 50 * length u + 2) /\
    (exists tb, runs_bitcost (While map_bitsym_step)
                             (N (enc_bits u) (enc_tmtape acc))
                             (N L (enc_tmtape (rev_append (map bit_sym u) acc))) tb /\
                tb <= 200 * (length u + 1) * (length u + length acc + 5))).
  { induction u as [| b u IH]; intros acc Hacc; cbn [enc_bits enc_list map rev_append length].
    - split.
      + exists 1; split; [apply rn_stop; reflexivity | lia].
      + exists 1; split; [apply rbc_stop; reflexivity |].
        assert (1 * 1 * 1 <= 200 * (0 + 1) * (0 + length acc + 5)) by (apply mul3_mono; lia).
        lia.
    - fold (enc_list enc_bool u); change (enc_list enc_bool u) with (enc_bits u). assert (Hacc' : Forall (fun a => a < 3) (bit_sym b :: acc))
        by (constructor; [destruct b; simpl; lia | exact Hacc]).
      destruct (IH (bit_sym b :: acc) Hacc') as [[t1 [Hr1 Ht1]] [tb1 [Hrb1 Htb1]]].
      assert (Hsz_u : sz (enc_bits u) <= 6 * length u + 1)
        by (clear; induction u as [| [|] us IHs]; unfold enc_bits in *; simpl; lia).
      pose proof (sz_enc_tmtape_bound 3 acc Hacc) as Hsz_acc.
      set (x0 := N (N (enc_bool b) (enc_bits u)) (enc_tmtape acc)).
      assert (Hsz_x0 : sz x0 <= 6 * length u + 26 * length acc + 10)
        by (unfold x0; destruct b; simpl; lia).
      split.
      + assert (Hif : exists tif,
          runs (IfB (Seq Hd Hd) (Quote (enc_tmsym 2)) (Quote (enc_tmsym 1)))
               x0 (enc_tmsym (bit_sym b)) tif /\ tif <= 35).
        { unfold IfB, x0. destruct b; simpl.
          - destruct (ifL_runs_false (Seq (Seq Hd Hd) Hd) (Quote (enc_tmsym 1)) (Quote (enc_tmsym 2))
                        (N (N tt_ (enc_bits u)) (enc_tmtape acc)) (N L L) (enc_tmsym 2) 5 1)
              as [tif [Hrif Htif]]; [| discriminate | apply rn_quote | exists tif; split; [exact Hrif | lia]].
            change 5 with (S (S (1 + 1) + 1)).
            eapply rn_seq; [eapply rn_seq; [apply rn_hd | apply rn_hd] | apply rn_hd].
          - destruct (ifL_runs_true (Seq (Seq Hd Hd) Hd) (Quote (enc_tmsym 1)) (Quote (enc_tmsym 2))
                        (N (N ff_ (enc_bits u)) (enc_tmtape acc)) (enc_tmsym 1) 5 1)
              as [tif [Hrif Htif]]; [| apply rn_quote | exists tif; split; [exact Hrif | lia]].
            change 5 with (S (S (1 + 1) + 1)).
            eapply rn_seq; [eapply rn_seq; [apply rn_hd | apply rn_hd] | apply rn_hd]. }
        destruct Hif as [tif [Hrif Htif]].
        eexists; split.
        * eapply rn_loop; [discriminate | | exact Hr1].
          unfold map_bitsym_step.
          apply rn_fork; [eapply rn_seq; [apply rn_hd | apply rn_tl]
                         | apply rn_fork; [exact Hrif | apply rn_tl]].
        * lia.
      + assert (Hif : exists tbif,
          runs_bitcost (IfB (Seq Hd Hd) (Quote (enc_tmsym 2)) (Quote (enc_tmsym 1)))
                       x0 (enc_tmsym (bit_sym b)) tbif /\
          tbif <= 4 * sz x0 + 200).
        { unfold IfB, x0. destruct b; simpl.
          - destruct (ifL_bitcost_false (Seq (Seq Hd Hd) Hd) (Quote (enc_tmsym 1)) (Quote (enc_tmsym 2))
                        (N (N tt_ (enc_bits u)) (enc_tmtape acc)) (N L L) (enc_tmsym 2) 5 20)
              as [tbif [Hrif Htif]]; [| discriminate | apply rbc_quote |].
            + change 5 with (1 + (1 + 1 + 1) + 1).
              eapply rbc_seq; [eapply rbc_seq; [apply rbc_hd | apply rbc_hd] | apply rbc_hd].
            + exists tbif; split; [exact Hrif | simpl in Htif |- *; lia].
          - destruct (ifL_bitcost_true (Seq (Seq Hd Hd) Hd) (Quote (enc_tmsym 1)) (Quote (enc_tmsym 2))
                        (N (N ff_ (enc_bits u)) (enc_tmtape acc)) L (enc_tmsym 1) 5 14)
              as [tbif [Hrif Htif]]; [| reflexivity | apply rbc_quote |].
            + change 5 with (1 + (1 + 1 + 1) + 1).
              eapply rbc_seq; [eapply rbc_seq; [apply rbc_hd | apply rbc_hd] | apply rbc_hd].
            + exists tbif; split; [exact Hrif | simpl in Htif |- *; lia]. }
        destruct Hif as [tbif [Hrif Htif]].
        assert (Hsz_bs : sz (enc_tmsym (bit_sym b)) <= 19) by (destruct b; simpl; lia).
        change (enc_tmtape (bit_sym b :: acc)) with (N (enc_tmsym (bit_sym b)) (enc_tmtape acc)) in Hrb1.
        eexists; split.
        * eapply rbc_loop; [discriminate | | exact Hrb1].
          unfold map_bitsym_step.
          apply rbc_fork; [eapply rbc_seq; [apply rbc_hd | apply rbc_tl]
                          | apply rbc_fork; [exact Hrif | apply rbc_tl]].
        * cbn [hd tl sz];
          change (enc_list enc_bool u) with (enc_bits u);
          change (enc_list enc_tmsym acc) with (enc_tmtape acc) in *;
          cbn [length] in Htb1.
          unfold x0 in Htif, Hsz_x0.
          apply (step_quad_bound_k 200 5 _ tb1 (length u) (length acc)); [lia | lia | exact Htb1]. }
  destruct (Hloop w [] (Forall_nil _)) as [[t1 [Hr1 Ht1]] [tb1 [Hrb1 Htb1]]].
  rewrite <- rev_alt in Hr1, Hrb1.
  assert (Hbnd_rev : forall x, In x (rev (map bit_sym w)) -> sz (enc_tmsym x) <= 20).
  { intros x Hx. apply in_rev in Hx. apply in_map_iff in Hx as [[|] [<- _]]; simpl; lia. }
  assert (Hbnd_nil : forall x, In x (@nil nat) -> sz (enc_tmsym x) <= 20) by (intros x []).
  destruct (rev_app_runs_bc_20 enc_tmsym (rev (map bit_sym w)) [] Hbnd_rev Hbnd_nil)
    as [[t2 [Hr2 Ht2]] [tb2 [Hrb2 Htb2]]].
  rewrite <- rev_alt, rev_involutive in Hr2, Hrb2.
  rewrite length_rev, length_map in Ht2, Htb2.
  assert (Hsz_w : sz (enc_bits w) <= 6 * length w + 1)
    by (clear; induction w as [| [|] ws IHs]; unfold enc_bits in *; simpl; lia).
  assert (Hsz_rev : sz (enc_tmtape (rev (map bit_sym w))) <= 26 * length w + 1).
  { assert (Hf3 : Forall (fun a => a < 3) (rev (map bit_sym w))).
    { apply Forall_forall. intros x Hx. apply in_rev in Hx.
      apply in_map_iff in Hx as [[|] [<- _]]; simpl; lia. }
    pose proof (sz_enc_tmtape_bound 3 (rev (map bit_sym w)) Hf3) as Hsb.
    rewrite length_rev, length_map in Hsb. exact Hsb. }
  split.
  - eexists; split.
    + eapply rn_seq; [apply rn_fork; [apply rn_id | apply rn_quote] |].
      eapply rn_seq; [exact Hr1 |].
      eapply rn_seq; [apply rn_fork; [apply rn_tl | apply rn_quote] | exact Hr2].
    + lia.
  - eexists; split.
    + eapply rbc_seq; [apply rbc_fork; [apply rbc_id | apply rbc_quote] |].
      eapply rbc_seq; [exact Hrb1 |].
      eapply rbc_seq; [apply rbc_fork; [apply rbc_tl | apply rbc_quote] | exact Hrb2].
    + cbn [hd tl sz length].
      change (enc_list enc_tmsym (rev (map bit_sym w))) with (enc_tmtape (rev (map bit_sym w))).
      set (P := (length w + 10) * (length w + 10)).
      assert (Hb1' : tb1 <= 200 * P)
        by (eapply Nat.le_trans; [exact Htb1 | unfold P; rewrite Nat.mul_assoc; apply mul3_mono; cbn [length]; lia]).
      assert (Hb2' : tb2 <= 240 * P)
        by (eapply Nat.le_trans; [exact Htb2 | unfold P; rewrite Nat.mul_assoc; apply mul3_mono; cbn [length]; lia]).
      assert (Hb3' : 40 * (length w + 10) * 1 <= 40 * P)
        by (unfold P; rewrite Nat.mul_assoc; apply mul3_mono; lia).
      replace (500 * (length w + 10) * (length w + 10)) with (500 * P)
        by (unfold P; apply Nat.mul_assoc).
      lia.
Qed.

Definition compile_tm_init (M : TM) : prog :=
  let flg0 := if tm_is_halted M (tm_start M) then L else tt_ in
  let q0 := enc_unat (tm_start M) in
  Seq map_bitsym_prog
      (IfL Id
           (Quote (N flg0 (N q0 (N L (N (enc_tmsym 0) L)))))
           (Fork (Quote flg0)
                 (Fork (Quote q0)
                       (Fork (Quote L) (Fork Hd Tl))))).

Lemma compile_tm_init_runs_bc : forall M w,
  tm_valid M ->
  let C_st := tm_num_states M + tm_num_syms M + 60 in
  (exists t, runs (compile_tm_init M) (enc_bits w) (enc_tmcfg M (tm_init M w)) t /\
             t <= 100 * length w + 100) /\
  (exists tb, runs_bitcost (compile_tm_init M) (enc_bits w) (enc_tmcfg M (tm_init M w)) tb /\
              tb <= 14 * C_st * (length w + 10) * (length w + 10)).
Proof.
  intros M w Hval C_st.
  destruct (map_bitsym_runs_bc w) as [[t1 [Hr1 Ht1]] [tb1 [Hrb1 Htb1]]].
  destruct Hval as [Hsyms [Hst _]].
  unfold compile_tm_init.
  destruct w as [| b w']; cbn [tm_init map enc_bits enc_tmtape enc_list length] in *.
  - split.
    + destruct (ifL_runs_true Id
                  (Quote (N (if tm_is_halted M (tm_start M) then L else tt_)
                            (N (enc_unat (tm_start M)) (N L (N (enc_tmsym 0) L)))))
                  (Fork (Quote (if tm_is_halted M (tm_start M) then L else tt_))
                        (Fork (Quote (enc_unat (tm_start M))) (Fork (Quote L) (Fork Hd Tl))))
                  L (enc_tmcfg M (mkTMCfg (tm_start M) [] 0 [])) 1 1 (rn_id L) (rn_quote _ _))
        as [t2 [Hr2 Ht2]].
      eexists; split; [eapply rn_seq; [exact Hr1 | exact Hr2] | lia].
    + set (out0 := enc_tmcfg M (mkTMCfg (tm_start M) [] 0 [])).
      assert (Hsz0 : sz out0 <= 6 * tm_num_states M + 30)
        by (unfold out0, enc_tmcfg; cbn [tmc_state tmc_left tmc_head tmc_right];
            destruct (tm_is_halted M (tm_start M)); simpl; rewrite sz_enc_unat; lia).
      destruct (ifL_bitcost_true Id (Quote out0)
                  (Fork (Quote (if tm_is_halted M (tm_start M) then L else tt_))
                        (Fork (Quote (enc_unat (tm_start M))) (Fork (Quote L) (Fork Hd Tl))))
                  L L out0 1 (1 + sz out0) (rbc_id L) eq_refl (rbc_quote _ _))
        as [tb2 [Hrb2 Htb2]].
      eexists; split; [eapply rbc_seq; [exact Hrb1 | exact Hrb2] |].
      assert (HC : 60 <= C_st /\ tm_num_states M <= C_st) by (unfold C_st; lia).
      replace (0 + 10) with 10 in * by lia.
      clearbody C_st out0; cbn [sz] in Htb1, Htb2 |- *; clear -Htb1 Htb2 Hsz0 HC; lia.
  - set (tp := N (enc_tmsym (bit_sym b)) (enc_tmtape (map bit_sym w'))).
    set (out1 := enc_tmcfg M (mkTMCfg (tm_start M) [] (bit_sym b) (map bit_sym w'))).
    split.
    + assert (Hbr : exists t_f,
        runs (Fork (Quote (if tm_is_halted M (tm_start M) then L else tt_))
                   (Fork (Quote (enc_unat (tm_start M))) (Fork (Quote L) (Fork Hd Tl))))
             tp out1 t_f /\ t_f <= 15).
      { eexists; split.
        - unfold out1, enc_tmcfg; simpl.
          change (enc_tmsym (bit_sym b)) with (hd tp).
          change (enc_tmtape (map bit_sym w')) with (tl tp).
          apply rn_fork; [apply rn_quote |].
          apply rn_fork; [apply rn_quote |].
          apply rn_fork; [apply rn_quote | apply rn_fork; [apply rn_hd | apply rn_tl]].
        - lia. }
      destruct Hbr as [tf [Hrf Htf]].
      edestruct ifL_runs_false as [t2 [Hr2 Ht2]]; [apply (rn_id tp) | discriminate | exact Hrf |].
      eexists; split; [eapply rn_seq; [exact Hr1 | exact Hr2] | lia].
    + assert (Hf3 : Forall (fun a => a < 3) (map bit_sym w')).
      { clear; induction w' as [| b0 ws IHs]; simpl; [constructor | constructor; [destruct b0; simpl; lia | exact IHs]]. }
      pose proof (sz_enc_tmtape_bound 3 (map bit_sym w') Hf3) as Hsz_tp'.
      rewrite length_map in Hsz_tp'.
      unfold tp, out1, enc_tmcfg in *; cbn [tmc_state tmc_left tmc_head tmc_right enc_tmtape] in Hrb1 |- *.
      change (enc_list enc_tmsym (map bit_sym w')) with (enc_tmtape (map bit_sym w')) in Hrb1 |- *.
      set (tl_tp := enc_tmtape (map bit_sym w')) in *.
      clearbody tl_tp.
      clear tp out1.
      set (tp := N (enc_tmsym (bit_sym b)) tl_tp) in *.
      set (out1 := N (if tm_is_halted M (tm_start M) then L else tt_)
                     (N (enc_unat (tm_start M)) (N L (N (enc_tmsym (bit_sym b)) tl_tp)))) in *.
      assert (Hsz_tp : sz tp <= 26 * length w' + 25)
        by (unfold tp; destruct b; cbn [sz bit_sym enc_tmsym enc_unat tt_ ff_]; lia).
      assert (Hsz_out : sz out1 <= 6 * tm_num_states M + 26 * length w' + 50)
        by (unfold out1; destruct (tm_is_halted M (tm_start M));
            cbn [sz tt_ ff_]; rewrite !sz_enc_unat, !sz_enc_tmsym;
            destruct b; cbn [bit_sym]; lia).
      assert (Hbr : exists tbf,
        runs_bitcost (Fork (Quote (if tm_is_halted M (tm_start M) then L else tt_))
                           (Fork (Quote (enc_unat (tm_start M))) (Fork (Quote L) (Fork Hd Tl))))
                     tp out1 tbf /\ tbf <= 20 * tm_num_states M + 120 * length w' + 200).
      { eexists; split.
        - unfold out1.
          change (enc_tmsym (bit_sym b)) with (hd tp).
          change tl_tp with (tl tp).
          apply rbc_fork; [apply rbc_quote |].
          apply rbc_fork; [apply rbc_quote |].
          apply rbc_fork; [apply rbc_quote | apply rbc_fork; [apply rbc_hd | apply rbc_tl]].
        - unfold tp; cbn [hd tl]; destruct (tm_is_halted M (tm_start M));
          cbn [sz tt_ ff_]; rewrite !sz_enc_unat, !sz_enc_tmsym;
          destruct b; cbn [bit_sym]; lia. }
      destruct Hbr as [tbf [Hrbf Htbf]].
      edestruct ifL_bitcost_false as [tb2 [Hrb2 Htb2]]; [apply (rbc_id tp) | discriminate | exact Hrbf |].
      eexists; split; [eapply rbc_seq; [exact Hrb1 | exact Hrb2] |].
      assert (HC : 60 <= C_st /\ tm_num_states M <= C_st) by (unfold C_st; lia).
      clearbody C_st tp out1.
      set (K := S (length w') + 10).
      set (P := K * K).
      replace (S (length w') + 10) with K in Htb1 |- * by reflexivity.
      replace (500 * K * K) with (500 * P) in Htb1 by (unfold P; apply Nat.mul_assoc).
      assert (HP100 : 100 <= P) by (change 100 with (10 * 10); unfold P, K; apply Nat.mul_le_mono; lia).
      assert (HP_lw : 180 * K <= 18 * P).
      { unfold P.
        replace (180 * K) with (K * 180) by apply Nat.mul_comm.
        replace (18 * (K * K)) with (K * (18 * K))
          by (rewrite !Nat.mul_assoc; f_equal; apply Nat.mul_comm).
        apply Nat.mul_le_mono; unfold K; lia. }
      assert (Htb2_b : tb2 <= 100 * C_st + 1800 * K)
        by (unfold K; lia).
      assert (H1800 : 1800 * K <= 180 * P)
        by (replace (1800 * K) with (10 * (180 * K)) by apply Nat.mul_assoc;
            replace (180 * P) with (10 * (18 * P)) by apply Nat.mul_assoc;
            apply Nat.mul_le_mono; lia).
      assert (Hsum : 1 + tb1 + tb2 <= 681 * P + 100 * C_st) by lia.
      assert (H1 : 681 * P <= (13 * C_st) * P) by (apply Nat.mul_le_mono; lia).
      assert (H2 : 100 * C_st <= C_st * P)
        by (rewrite (Nat.mul_comm C_st P); apply Nat.mul_le_mono; lia).
      replace (14 * C_st * K * K) with ((14 * C_st) * P)
        by (unfold P; apply Nat.mul_assoc).
      replace ((14 * C_st) * P) with ((13 * C_st) * P + C_st * P)
        by (rewrite <- Nat.mul_add_distr_r; f_equal; lia).
      lia.
Qed.

(** Extract first halting step T0 <= T constructively: *)
Lemma tm_first_halt_step : forall M c0 T,
  tm_is_halted M (tmc_state (tm_run M T c0)) = true ->
  exists T0,
    T0 <= T /\
    tm_run M T0 c0 = tm_run M T c0 /\
    tm_is_halted M (tmc_state (tm_run M T0 c0)) = true /\
    (forall j, j < T0 -> tm_is_halted M (tmc_state (tm_run M j c0)) = false).
Proof.
  intros M c0 T. revert c0.
  induction T as [| T IH]; intros c0 Hh; simpl in *.
  - exists 0. split; [lia | split; [reflexivity | split; [exact Hh | intros j Hj; lia]]].
  - destruct (tm_is_halted M (tmc_state c0)) eqn:E0.
    + exists 0. simpl. rewrite (tm_run_halted M T (tm_step M c0)).
      * assert (Est : tm_step M c0 = c0) by (unfold tm_step; rewrite E0; reflexivity).
        rewrite Est.
        split; [lia | split; [reflexivity | split; [exact E0 | intros j Hj; lia]]].
      * unfold tm_step. rewrite E0. exact E0.
    + destruct (IH (tm_step M c0) Hh) as [T0 [Hle [Erun [Hh0 Hprev]]]].
      exists (S T0). simpl.
      split; [lia | split; [exact Erun | split; [exact Hh0 |]]].
      intros [| j] Hj; simpl; [exact E0 | apply Hprev; lia].
Qed.

Definition compile_tm_check_acc (M : TM) : prog :=
  dispatch_unat (tm_num_states M) 0 tmc_p_q
    (fun q => Quote (enc_bool (Nat.eqb q (tm_accept M)))).

Definition compile_tm_dec (M : TM) : prog :=
  Seq (compile_tm_init M)
      (Seq (While (compile_tm_step M))
           (compile_tm_check_acc M)).

Definition compile_tm_semi (M : TM) : prog :=
  Seq (compile_tm_dec M) (IfL Hd Never Id).

Lemma compile_tm_loop_runs_bc : forall M T0 c0,
  tm_valid M ->
  tmc_state c0 < tm_num_states M ->
  Forall (fun a => a < tm_num_syms M) (tmc_left c0) ->
  tmc_head c0 < tm_num_syms M ->
  Forall (fun a => a < tm_num_syms M) (tmc_right c0) ->
  tm_is_halted M (tmc_state (tm_run M T0 c0)) = true ->
  (forall j, j < T0 -> tm_is_halted M (tmc_state (tm_run M j c0)) = false) ->
  let C_st := tm_num_states M + tm_num_syms M + 60 in
  let L0 := length (tmc_left c0) + length (tmc_right c0) + 1 in
  (exists t,
     runs (While (compile_tm_step M)) (enc_tmcfg M c0) (enc_tmcfg M (tm_run M T0 c0)) t /\
     t <= 102 * C_st * C_st * T0 + 1) /\
  (exists tb,
     runs_bitcost (While (compile_tm_step M)) (enc_tmcfg M c0) (enc_tmcfg M (tm_run M T0 c0)) tb /\
     tb <= 20 * (C_st * C_st * C_st * C_st) * (T0 + 1) * (L0 + T0 + 1)).
Proof.
  intros M T0.
  induction T0 as [| T0 IH]; intros c0 Hval Hq Hl Hh Hr Hhalt Hprev C_st L0; cbn [tm_run] in *.
  - split.
    + exists 1; split; [apply rn_stop; unfold enc_tmcfg; rewrite Hhalt; reflexivity | lia].
    + exists 1; split; [apply rbc_stop; unfold enc_tmcfg; rewrite Hhalt; reflexivity |].
      assert (HC : 60 <= C_st) by (unfold C_st; lia). clearbody C_st L0.
      assert (HC4 : 1 <= C_st * C_st * C_st * C_st)
        by (change 1 with (1 * 1 * 1 * 1); apply Nat.mul_le_mono; [apply mul3_mono; lia | lia]).
      assert (1 * 1 * 1 <= 20 * (C_st * C_st * C_st * C_st) * (0 + 1) * (L0 + 0 + 1))
        by (apply mul3_mono; lia).
      lia.
  - pose proof (Hprev 0 ltac:(lia)) as E0. simpl in E0.
    destruct (compile_tm_step_runs_and_bc M c0 Hval Hq Hl Hh Hr E0)
      as [[t1 [Hr1 Ht1]] [tb1 [Hrb1 Htb1]]].
    fold C_st in Ht1, Htb1.
    destruct (tm_cfg_valid_step M c0 Hval Hq Hl Hh Hr) as [Hq1 [Hl1 [Hh1 [Hr1' Hlen1]]]].
    assert (Hprev1 : forall j, j < T0 -> tm_is_halted M (tmc_state (tm_run M j (tm_step M c0))) = false)
      by (intros j Hj; exact (Hprev (S j) ltac:(lia))).
    destruct (IH (tm_step M c0) Hval Hq1 Hl1 Hh1 Hr1' Hhalt Hprev1)
      as [[t2 [Hr2 Ht2]] [tb2 [Hrb2 Htb2]]].
    fold C_st in Ht2, Htb2.
    assert (Hne : hd (enc_tmcfg M c0) <> L)
      by (unfold enc_tmcfg; rewrite E0; simpl; discriminate).
    split.
    + eexists; split; [eapply rn_loop; [exact Hne | exact Hr1 | exact Hr2] |].
      assert (HC : 1 <= C_st) by (unfold C_st; lia). clearbody C_st.
      replace (102 * C_st * C_st * S T0) with (102 * C_st * C_st * T0 + 102 * C_st * C_st)
        by (rewrite Nat.mul_succ_r; reflexivity).
      assert (1 <= C_st * C_st) by (change 1 with (1 * 1); apply Nat.mul_le_mono; lia).
      lia.
    + pose proof (sz_enc_tmcfg_bound M c0 Hq Hl Hh Hr) as Hsz0.
      assert (Hsz_bound : sz (enc_tmcfg M c0) <= 30 * C_st * L0).
      { assert (HC6 : 6 * tm_num_states M + 6 * tm_num_syms M + 30 <= 30 * C_st) by (unfold C_st; lia).
        fold L0 in Hsz0.
        eapply Nat.le_trans; [exact Hsz0 | apply Nat.mul_le_mono; [exact HC6 | lia]]. }
      set (L1 := length (tmc_left (tm_step M c0)) + length (tmc_right (tm_step M c0)) + 1) in *.
      assert (HL1 : L1 <= L0 + 1) by (unfold L1, L0 in *; lia).
      eexists; split; [eapply rbc_loop; [exact Hne | exact Hrb1 | exact Hrb2] |].
      assert (HC : 60 <= C_st) by (unfold C_st; lia).
      assert (HL0 : 1 <= L0) by (unfold L0; lia).
      clearbody C_st L0 L1.
      assert (Hs1 : sz (enc_tmcfg M c0) + C_st <= 31 * C_st * L0).
      { assert (C_st <= C_st * L0) by (replace C_st with (C_st * 1) at 1 by lia; apply Nat.mul_le_mono; lia).
        replace (31 * C_st * L0) with (30 * C_st * L0 + C_st * L0)
          by (replace (31 * C_st * L0) with ((30 * C_st + C_st) * L0) by (f_equal; lia);
              rewrite Nat.mul_add_distr_r; reflexivity).
        lia. }
      assert (Hstep_b : tb1 <= 15 * C_st * C_st * (31 * C_st * L0))
        by (eapply Nat.le_trans; [exact Htb1 | apply Nat.mul_le_mono; [lia | exact Hs1]]).
      assert (Hstep_c4 : tb1 <= 20 * (C_st * C_st * C_st * C_st) * (T0 + L0 + 1)).
      { assert (H20 : 15 * C_st * C_st * (31 * C_st * L0) <= 20 * (C_st * C_st * C_st * C_st) * L0).
        { replace (15 * C_st * C_st * (31 * C_st * L0)) with (((15 * 31) * (C_st * C_st * C_st)) * L0)
            by (rewrite !Nat.mul_assoc; f_equal;
                replace (15 * C_st * C_st * 31 * C_st) with (15 * 31 * C_st * C_st * C_st)
                  by (f_equal;
                      replace (15 * C_st * C_st * 31) with (15 * 31 * C_st * C_st)
                        by (replace (15 * C_st * C_st * 31) with ((15 * (C_st * C_st)) * 31) by (rewrite !Nat.mul_assoc; reflexivity);
                            replace ((15 * (C_st * C_st)) * 31) with (15 * ((C_st * C_st) * 31)) by (rewrite !Nat.mul_assoc; reflexivity);
                            rewrite (Nat.mul_comm (C_st * C_st) 31); rewrite !Nat.mul_assoc; reflexivity);
                      reflexivity);
                reflexivity).
          replace (20 * (C_st * C_st * C_st * C_st) * L0) with (((20 * C_st) * (C_st * C_st * C_st)) * L0)
            by (rewrite !Nat.mul_assoc; reflexivity).
          apply Nat.mul_le_mono; [apply Nat.mul_le_mono; lia | lia]. }
        eapply Nat.le_trans; [exact Hstep_b |].
        eapply Nat.le_trans; [exact H20 | apply Nat.mul_le_mono; lia]. }
      assert (Hrec_b : tb2 <= 20 * (C_st * C_st * C_st * C_st) * (T0 + 1) * (T0 + S L0 + 1))
        by (eapply Nat.le_trans; [exact Htb2 | apply mul3_mono; lia]).
      replace (L0 + S T0 + 1) with (S T0 + L0 + 1) by lia.
      assert (HC4_pos : 1 <= 20 * (C_st * C_st * C_st * C_st))
        by (change 1 with (1 * 1); apply Nat.mul_le_mono;
            [lia | change 1 with (1 * 1 * 1 * 1); apply Nat.mul_le_mono; [apply mul3_mono; lia | lia]]).
      apply (step_quad_bound_k (20 * (C_st * C_st * C_st * C_st)) 1 tb1 tb2 T0 L0);
        [exact HC4_pos | exact Hstep_c4 | exact Hrec_b].
Qed.

Theorem compile_tm_dec_runs_and_bc : forall M w T (acc : bool),
  tm_valid M ->
  tm_halts_in M w T acc ->
  let C_st := tm_num_states M + tm_num_syms M + 60 in
  (exists t,
     runs (compile_tm_dec M) (enc_bits w) (enc_bool acc) t /\
     t <= 200 * C_st * C_st * (T + length w + 2)) /\
  (exists tb,
     runs_bitcost (compile_tm_dec M) (enc_bits w) (enc_bool acc) tb /\
     tb <= 40 * (C_st * C_st * C_st * C_st) * (T + length w + 12) * (T + length w + 12)).
Proof.
  intros M w T acc Hval Hhalt C_st.
  unfold tm_halts_in in Hhalt.
  assert (Hish : tm_is_halted M (tmc_state (tm_run M T (tm_init M w))) = true).
  { unfold tm_is_halted. rewrite Hhalt.
    destruct acc; [rewrite Nat.eqb_refl; reflexivity | rewrite Nat.eqb_refl, orb_true_r; reflexivity]. }
  destruct (tm_first_halt_step M (tm_init M w) T Hish)
    as [T0 [HT0 [Erun [Hish0 Hprev0]]]].
  destruct (compile_tm_init_runs_bc M w Hval) as [[t_in [Hr_in Ht_in]] [tb_in [Hrb_in Htb_in]]].
  fold C_st in Htb_in.
  destruct (tm_init_valid M w Hval) as [Hq0 [Hl0 [Hh0 [Hr0 Hlen0]]]].
  destruct (compile_tm_loop_runs_bc M T0 (tm_init M w) Hval Hq0 Hl0 Hh0 Hr0 Hish0 Hprev0)
    as [[t_lp [Hr_lp Ht_lp]] [tb_lp [Hrb_lp Htb_lp]]].
  fold C_st in Ht_lp, Htb_lp.
  set (c_fin := tm_run M T0 (tm_init M w)) in *.
  destruct (tm_run_valid_bounds M w T0 Hval) as [Hq_f [Hl_f [Hh_f [Hr_f Hlen_f]]]].
  fold c_fin in Hq_f, Hl_f, Hh_f, Hr_f, Hlen_f.
  assert (Eacc : Nat.eqb (tmc_state c_fin) (tm_accept M) = acc).
  { rewrite Erun, Hhalt. destruct Hval as [_ [_ [_ [_ [Hneq _]]]]].
    destruct acc.
    - apply Nat.eqb_refl.
    - apply Nat.eqb_neq. intro E; exact (Hneq (eq_sym E)). }
  unfold compile_tm_dec, compile_tm_check_acc.
  split.
  - assert (Hgq : runs tmc_p_q (enc_tmcfg M c_fin) (enc_unat (tmc_state c_fin)) 3)
      by (unfold tmc_p_q; change 3 with (S (1 + 1)); eapply rn_seq; [apply rn_tl | apply rn_hd]).
    assert (Hqb : runs (Quote (enc_bool (Nat.eqb (0 + tmc_state c_fin) (tm_accept M))))
                       (enc_tmcfg M c_fin) (enc_bool acc) 1)
      by (simpl; rewrite Eacc; apply rn_quote).
    destruct (dispatch_unat_runs_const (tm_num_states M) 0 tmc_p_q
                (fun q => Quote (enc_bool (Nat.eqb q (tm_accept M))))
                (enc_tmcfg M c_fin) (tmc_state c_fin) (enc_bool acc) 3 1 Hq_f Hgq Hqb)
      as [t_ch [Hr_ch Ht_ch]].
    eexists; split.
    + eapply rn_seq; [exact Hr_in | eapply rn_seq; [exact Hr_lp | exact Hr_ch]].
    + assert (HC : tm_num_states M + 1 <= C_st /\ 60 <= C_st) by (unfold C_st; lia).
      clearbody C_st.
      assert (Hch_b : t_ch <= C_st * (35 * C_st))
        by (eapply Nat.le_trans; [exact Ht_ch | replace (C_st * (35 * C_st) + 1) with (C_st * (35 * C_st) + 1) by reflexivity];
            assert ((tm_num_states M + 1) * (3 + 2 * tm_num_states M + 30) <= C_st * (34 * C_st))
              by (apply Nat.mul_le_mono; lia);
            assert (1 <= C_st * C_st) by (change 1 with (1 * 1); apply Nat.mul_le_mono; lia);
            replace (C_st * (35 * C_st)) with (C_st * (34 * C_st) + C_st * C_st)
              by (rewrite <- Nat.mul_add_distr_l; f_equal; lia);
            lia).
      set (C2 := C_st * C_st).
      assert (HC2 : 60 <= C2)
        by (unfold C2; replace 60 with (60 * 1) by lia; apply Nat.mul_le_mono; lia).
      replace (102 * C_st * C_st) with (102 * C2) in Ht_lp by (unfold C2; rewrite !Nat.mul_assoc; reflexivity).
      replace (200 * C_st * C_st) with (200 * C2) by (unfold C2; rewrite !Nat.mul_assoc; reflexivity).
      replace (C_st * (35 * C_st)) with (35 * C2) in Hch_b
        by (unfold C2; rewrite !Nat.mul_assoc; f_equal; apply Nat.mul_comm).
      clearbody C2.
      assert (H1 : 100 * length w <= 100 * C2 * length w)
        by (replace (100 * length w) with ((100 * 1) * length w) by lia;
            apply Nat.mul_le_mono; [apply Nat.mul_le_mono; lia | lia]).
      assert (H2 : 102 * C2 * T0 <= 102 * C2 * T)
        by (apply Nat.mul_le_mono; lia).
      rewrite !Nat.mul_add_distr_l.
      lia.
  - destruct (run_proj_bc (enc_tmcfg M c_fin)) as [[tgq [Hrgq Hbgq]] _].
    assert (Hqb : runs_bitcost (Quote (enc_bool (Nat.eqb (0 + tmc_state c_fin) (tm_accept M))))
                               (enc_tmcfg M c_fin) (enc_bool acc) (1 + sz (enc_bool acc)))
      by (simpl; rewrite Eacc; apply rbc_quote).
    destruct (dispatch_unat_bc (tm_num_states M) 0 tmc_p_q
                (fun q => Quote (enc_bool (Nat.eqb q (tm_accept M))))
                (enc_tmcfg M c_fin) (tmc_state c_fin) (enc_bool acc) tgq (1 + sz (enc_bool acc))
                Hq_f Hrgq Hqb)
      as [tb_ch [Hrb_ch Htb_ch]].
    pose proof (sz_enc_tmcfg_bound M c_fin Hq_f Hl_f Hh_f Hr_f) as Hsz_fin.
    assert (Hsz_acc : sz (enc_bool acc) <= 5) by (destruct acc; simpl; lia).
    eexists; split.
    + eapply rbc_seq; [exact Hrb_in | eapply rbc_seq; [exact Hrb_lp | exact Hrb_ch]].
    + assert (HC : tm_num_states M + 1 <= C_st /\ 6 * tm_num_states M + 6 * tm_num_syms M + 30 <= 30 * C_st /\ 60 <= C_st)
        by (unfold C_st; lia).
      clearbody C_st.
      set (M_len := T + length w + 12).
      assert (HM12 : 12 <= M_len) by (unfold M_len; lia).
      assert (Hsz_f2 : sz (enc_tmcfg M c_fin) <= 30 * C_st * M_len).
      { eapply Nat.le_trans; [exact Hsz_fin |].
        apply Nat.mul_le_mono; [lia | unfold M_len; lia]. }
      assert (Hcm : C_st <= C_st * M_len)
        by (replace C_st with (C_st * 1) at 1 by lia; apply Nat.mul_le_mono; lia).
      assert (Hch_lin : tgq + 2 * tm_num_states M + 4 * sz (enc_tmcfg M c_fin) + 4 * sz (enc_bool acc) +
                        24 * tm_num_states M + 100 <= 150 * C_st * M_len).
      { replace (150 * C_st * M_len) with (120 * C_st * M_len + 30 * C_st * M_len)
          by (replace (150 * C_st * M_len) with ((120 * C_st + 30 * C_st) * M_len) by (f_equal; lia);
              rewrite Nat.mul_add_distr_r; reflexivity).
        assert (30 * C_st <= 30 * C_st * M_len)
          by (replace (30 * C_st) with ((30 * C_st) * 1) at 1 by lia; apply Nat.mul_le_mono; lia).
        lia. }
      assert (Hch_b : tb_ch <= C_st * (151 * C_st * M_len)).
      { assert ((tm_num_states M + 1) * (tgq + 2 * tm_num_states M + 4 * sz (enc_tmcfg M c_fin) + 4 * sz (enc_bool acc) +
                24 * tm_num_states M + 100) <= C_st * (150 * C_st * M_len))
          by (apply Nat.mul_le_mono; [lia | exact Hch_lin]).
        assert (1 + sz (enc_bool acc) <= C_st * (C_st * M_len)).
        { assert (6 <= C_st * 1) by lia.
          assert (C_st * 1 <= C_st * (C_st * M_len))
            by (apply Nat.mul_le_mono; [lia | change 1 with (1 * 1); apply Nat.mul_le_mono; lia]).
          lia. }
        replace (C_st * (151 * C_st * M_len)) with (C_st * (150 * C_st * M_len) + C_st * (C_st * M_len))
          by (rewrite <- Nat.mul_add_distr_l; f_equal;
              replace (151 * C_st * M_len) with ((150 * C_st + C_st) * M_len) by (f_equal; lia);
              rewrite Nat.mul_add_distr_r; reflexivity).
        lia. }
      set (C4 := C_st * C_st * C_st * C_st) in *.
      assert (Hch_c4 : tb_ch <= 5 * C4 * M_len * M_len).
      { assert (H151 : C_st * (151 * C_st * M_len) <= 5 * C4 * M_len).
        { unfold C4.
          replace (C_st * (151 * C_st * M_len)) with ((151 * (C_st * C_st)) * M_len)
            by (rewrite !Nat.mul_assoc; f_equal;
                replace (C_st * 151 * C_st) with (151 * C_st * C_st)
                  by (f_equal; apply Nat.mul_comm);
                reflexivity).
          apply Nat.mul_le_mono; [| lia].
          replace (151 * (C_st * C_st)) with (151 * 1 * (C_st * C_st)) by lia.
          replace (5 * (C_st * C_st * C_st * C_st)) with ((5 * C_st) * C_st * (C_st * C_st))
            by (rewrite !Nat.mul_assoc; reflexivity).
          apply Nat.mul_le_mono; [| lia].
          apply Nat.mul_le_mono; lia. }
        eapply Nat.le_trans; [exact Hch_b |].
        eapply Nat.le_trans; [exact H151 |].
        replace (5 * C4 * M_len) with ((5 * C4 * M_len) * 1) at 1 by lia.
        apply Nat.mul_le_mono; lia. }
      assert (Hin_c4 : tb_in <= 14 * C4 * M_len * M_len).
      { eapply Nat.le_trans; [exact Htb_in |].
        apply mul3_mono; [| unfold M_len; lia | unfold M_len; lia].
        unfold C4.
        replace (14 * C_st) with (14 * C_st * 1 * 1 * 1) at 1 by lia.
        replace (14 * (C_st * C_st * C_st * C_st)) with (14 * C_st * C_st * C_st * C_st)
          by (rewrite !Nat.mul_assoc; reflexivity).
        apply Nat.mul_le_mono; [apply mul3_mono; [apply Nat.mul_le_mono; lia | lia | lia] | lia]. }
      assert (Hlp_c4 : tb_lp <= 20 * C4 * M_len * M_len).
      { eapply Nat.le_trans; [exact Htb_lp |].
        apply mul3_mono; [lia | unfold M_len; lia | unfold M_len; lia]. }
      fold M_len.
      set (P := C4 * M_len * M_len).
      assert (HP1 : 1 <= P).
      { unfold P, C4. change 1 with (1 * 1 * 1).
        apply mul3_mono; [| lia | lia].
        change 1 with (1 * 1 * 1 * 1). apply Nat.mul_le_mono; [apply mul3_mono; lia | lia]. }
      replace (5 * C4 * M_len * M_len) with (5 * P) in Hch_c4 by (unfold P; rewrite !Nat.mul_assoc; reflexivity).
      replace (14 * C4 * M_len * M_len) with (14 * P) in Hin_c4 by (unfold P; rewrite !Nat.mul_assoc; reflexivity).
      replace (20 * C4 * M_len * M_len) with (20 * P) in Hlp_c4 by (unfold P; rewrite !Nat.mul_assoc; reflexivity).
      replace (40 * C4 * M_len * M_len) with (40 * P) by (unfold P; rewrite !Nat.mul_assoc; reflexivity).
      lia.
Qed.

(** Converse halting extraction for compile_tm_semi M: *)
Lemma compile_tm_while_inv : forall M z0 z,
  tm_valid M ->
  exec (While (compile_tm_step M)) z0 z ->
  forall c,
    z0 = enc_tmcfg M c ->
    tmc_state c < tm_num_states M ->
    Forall (fun a => a < tm_num_syms M) (tmc_left c) ->
    tmc_head c < tm_num_syms M ->
    Forall (fun a => a < tm_num_syms M) (tmc_right c) ->
    exists T,
      tm_is_halted M (tmc_state (tm_run M T c)) = true /\
      z = enc_tmcfg M (tm_run M T c).
Proof.
  intros M z0 z Hval Hex.
  remember (While (compile_tm_step M)) as pw eqn:Epw.
  induction Hex; intros c Ez0 Hq Hl Hh Hr; try discriminate Epw.
  - injection Epw as ->. subst x.
    destruct (tm_is_halted M (tmc_state c)) eqn:Eish.
    + exists 0; simpl; split; [exact Eish | reflexivity].
    + exfalso; unfold enc_tmcfg in H; rewrite Eish in H; simpl in H; discriminate H.
  - injection Epw as ->. subst x.
    destruct (tm_is_halted M (tmc_state c)) eqn:Eish.
    + exfalso; unfold enc_tmcfg in H; rewrite Eish in H; simpl in H; congruence.
    + destruct (compile_tm_step_runs_and_bc M c Hval Hq Hl Hh Hr Eish)
        as [[t1 [Hr1 _]] _].
      pose proof (runs_exec _ _ _ _ Hr1) as Hex_step.
      assert (Ey : y = enc_tmcfg M (tm_step M c))
        by (eapply exec_det; [exact Hex1 | exact Hex_step]).
      destruct (tm_cfg_valid_step M c Hval Hq Hl Hh Hr)
        as [Hq1 [Hl1 [Hh1 [Hr1' _]]]].
      destruct (IHHex2 eq_refl (tm_step M c) Ey Hq1 Hl1 Hh1 Hr1')
        as [T' [HhT' Ez]].
      exists (S T'); simpl; split; [exact HhT' | exact Ez].
Qed.

Theorem compile_tm_semi_iff : forall M w,
  tm_valid M ->
  (Halts (compile_tm_semi M) (enc_bits w) <-> exists T, tm_halts_in M w T true).
Proof.
  intros M w Hval. split.
  - intros [y Hy]. unfold compile_tm_semi in Hy.
    apply seq_inv in Hy as [b [Hb Hif]].
    unfold compile_tm_dec in Hb.
    apply seq_inv in Hb as [c0_d [Hinit Hrest]].
    apply seq_inv in Hrest as [cf_d [Hloop Hchk]].
    destruct (compile_tm_init_runs_bc M w Hval) as [[t_in [Hr_in _]] _].
    assert (Ec0 : c0_d = enc_tmcfg M (tm_init M w))
      by (eapply exec_det; [exact Hinit | exact (runs_exec _ _ _ _ Hr_in)]).
    destruct (tm_init_valid M w Hval) as [Hq0 [Hl0 [Hh0 [Hr0 _]]]].
    destruct (compile_tm_while_inv M c0_d cf_d Hval Hloop (tm_init M w) Ec0 Hq0 Hl0 Hh0 Hr0)
      as [T [Hish Ecf]].
    subst cf_d.
    set (c_fin := tm_run M T (tm_init M w)) in *.
    destruct (tm_run_valid_bounds M w T Hval) as [Hqf _].
    fold c_fin in Hqf.
    assert (Hgq : runs tmc_p_q (enc_tmcfg M c_fin) (enc_unat (tmc_state c_fin)) 3)
      by (unfold tmc_p_q; change 3 with (S (1 + 1)); eapply rn_seq; [apply rn_tl | apply rn_hd]).
    set (acc := Nat.eqb (tmc_state c_fin) (tm_accept M)).
    assert (Hqb : runs (Quote (enc_bool (Nat.eqb (0 + tmc_state c_fin) (tm_accept M))))
                       (enc_tmcfg M c_fin) (enc_bool acc) 1)
      by (simpl; apply rn_quote).
    destruct (dispatch_unat_runs_const (tm_num_states M) 0 tmc_p_q
                (fun q => Quote (enc_bool (Nat.eqb q (tm_accept M))))
                (enc_tmcfg M c_fin) (tmc_state c_fin) (enc_bool acc) 3 1 Hqf Hgq Hqb)
      as [tch [Hrch _]].
    assert (Eb : b = enc_bool acc)
      by (eapply exec_det; [exact Hchk | exact (runs_exec _ _ _ _ Hrch)]).
    subst b.
    destruct acc eqn:Eacc.
    + exists T. unfold tm_halts_in; fold c_fin.
      apply Nat.eqb_eq in Eacc. exact Eacc.
    + exfalso. simpl in Hif.
      destruct (ifL_inv Hd Never Id ff_ L y (ex_hd ff_) Hif) as [[_ Hnev] | [Hne _]].
      * apply (never_diverges ff_). exists y; exact Hnev.
      * exact (Hne eq_refl).
  - intros [T Hhalt].
    destruct (compile_tm_dec_runs_and_bc M w T true Hval Hhalt) as [[t [Hr _]] _].
    exists tt_. unfold compile_tm_semi.
    eapply ex_seq; [exact (runs_exec _ _ _ _ Hr) |].
    eapply ifL_false; [apply (ex_hd tt_) | discriminate | apply ex_id].
Qed.

(** Polynomial composition helpers: *)
Lemma nat_le_sq : forall m : nat, m <= m * m.
Proof. destruct m; simpl; nia. Qed.

Lemma pow_le_succ_pow : forall n k : nat,
  n ^ k <= n ^ (k + 1) + 1 /\ n <= n ^ (k + 1) + 1.
Proof.
  intros [| n] k.
  - destruct k; simpl; lia.
  - split.
    + assert (H : S n ^ k <= S n ^ (k + 1)) by (apply Nat.pow_le_mono_r; lia). lia.
    + assert (H : S n ^ 1 <= S n ^ (k + 1)) by (apply Nat.pow_le_mono_r; lia).
      simpl in H; lia.
Qed.

Lemma pow_sq_eq : forall n m : nat, n ^ m * n ^ m = n ^ (m + m).
Proof.
  intros n m; symmetry; apply Nat.pow_add_r.
Qed.

Lemma poly_sq_bound : forall x u v m : nat,
  x <= u * m + v ->
  let w := (u + v) * (u + v) + 1 in
  x * x <= w * (m * m) + w.
Proof.
  intros x u v m Hx w. unfold w.
  pose proof (nat_le_sq m) as Hmsq.
  assert (Hxx : x * x <= (u * m + v) * (u * m + v))
    by (apply Nat.mul_le_mono; exact Hx).
  eapply Nat.le_trans; [exact Hxx |].
  clear -Hmsq; nia.
Qed.

Theorem in_P_tm_to_while_bitcost : forall Lang,
  in_P_TM Lang -> in_P_While_bitcost Lang.
Proof.
  intros Lang [M [a [k [Hval Hspec]]]].
  set (C_st := tm_num_states M + tm_num_syms M + 60).
  set (C4 := 40 * (C_st * C_st * C_st * C_st)).
  set (U := a + 2).
  set (V := 2 * a + 15).
  set (K' := (k + 1) + (k + 1)).
  set (W := (U + V) * (U + V) + 1).
  set (A' := C4 * W).
  exists (compile_tm_dec M), A', K'.
  intro w.
  destruct (Hspec w) as [T [HT Hout]].
  set (n := length w) in *.
  destruct (pow_le_succ_pow n k) as [Hpk Hpn].
  assert (HTn : T + n + 12 <= U * n ^ (k + 1) + V).
  { unfold poly, U, V in *.
    assert (Ha : a * n ^ k <= a * (n ^ (k + 1) + 1))
      by (apply Nat.mul_le_mono; [lia | exact Hpk]).
    rewrite Nat.mul_add_distr_l in Ha.
    rewrite !Nat.mul_add_distr_r.
    lia. }
  pose proof (poly_sq_bound (T + n + 12) U V (n ^ (k + 1)) HTn) as Hsq.
  cbv zeta in Hsq; fold W in Hsq.
  rewrite (pow_sq_eq n (k + 1)) in Hsq.
  fold K' in Hsq.
  destruct Hout as [[Hht HL] | [Hhf HnL]].
  - destruct (compile_tm_dec_runs_and_bc M w T true Hval Hht) as [_ [tb [Hrb Htb]]].
    fold C_st n in Htb.
    fold C4 in Htb.
    exists tt_, tb. split; [exact Hrb | split].
    + replace (C4 * (T + n + 12) * (T + n + 12))
        with (C4 * ((T + n + 12) * (T + n + 12))) in Htb
        by (rewrite !Nat.mul_assoc; reflexivity).
      eapply Nat.le_trans; [exact Htb |].
      unfold poly, A'.
      rewrite <- Nat.mul_assoc, <- Nat.mul_add_distr_l.
      apply Nat.mul_le_mono; [lia | exact Hsq].
    + left; split; [reflexivity | exact HL].
  - destruct (compile_tm_dec_runs_and_bc M w T false Hval Hhf) as [_ [tb [Hrb Htb]]].
    fold C_st n in Htb.
    fold C4 in Htb.
    exists ff_, tb. split; [exact Hrb | split].
    + replace (C4 * (T + n + 12) * (T + n + 12))
        with (C4 * ((T + n + 12) * (T + n + 12))) in Htb
        by (rewrite !Nat.mul_assoc; reflexivity).
      eapply Nat.le_trans; [exact Htb |].
      unfold poly, A'.
      rewrite <- Nat.mul_assoc, <- Nat.mul_add_distr_l.
      apply Nat.mul_le_mono; [lia | exact Hsq].
    + right; split; [reflexivity | exact HnL].
Qed.

(** Lift Lang : list bool -> Prop to data -> Prop for WhileComplexity.in_P: *)
Definition lift_bits_lang (Lang : list bool -> Prop) (x : data) : Prop :=
  exists w : list bool, x = enc_bits w /\ Lang w.

Definition is_bool_tree_b (b : data) : bool :=
  match b with
  | N L L => true
  | N (N L L) L => true
  | _ => false
  end.

Definition is_bool_tree_prog : prog :=
  IfL Id (Quote ff_)
      (IfL Tl
           (IfL Hd (Quote tt_)
                (IfL (Seq Hd Hd)
                     (IfL (Seq Hd Tl) (Quote tt_) (Quote ff_))
                     (Quote ff_)))
           (Quote ff_)).

Local Ltac step_runs_ht :=
  cbn [hd tl];
  lazymatch goal with
  | |- runs (Seq _ _) _ _ _ => eapply rn_seq; [step_runs_ht | step_runs_ht]
  | |- runs Hd _ _ _ => apply rn_hd
  | |- runs Tl _ _ _ => apply rn_tl
  | |- runs Id _ _ _ => apply rn_id
  | |- runs (Quote _) _ _ _ => apply rn_quote
  end.

Local Ltac solve_ibt B :=
  lazymatch goal with
  | |- exists t, runs (IfL ?c ?th ?el) ?x ?y t /\ _ =>
      let B' := eval compute in (B - 30) in
      let Hc := fresh "Hc" in
      assert (Hc : exists tc, runs c x (match c with
                                        | Id => x
                                        | Hd => hd x
                                        | Tl => tl x
                                        | Seq Hd Hd => hd (hd x)
                                        | _ => tl (hd x)
                                        end) tc /\ tc <= 3)
        by (eexists; split; [step_runs_ht | lia]);
      destruct Hc as [? [Hc ?]];
      cbn [hd tl] in Hc;
      lazymatch type of Hc with
      | runs _ _ L _ =>
          let Hb := fresh "Hb" in
          assert (Hb : exists tb, runs th x y tb /\ tb <= B') by solve_ibt B';
          destruct Hb as [? [Hb ?]];
          edestruct ifL_runs_true as [? [? ?]]; [exact Hc | exact Hb |];
          eexists; split; [eassumption | lia]
      | _ =>
          let Hb := fresh "Hb" in
          assert (Hb : exists tb, runs el x y tb /\ tb <= B') by solve_ibt B';
          destruct Hb as [? [Hb ?]];
          edestruct ifL_runs_false as [? [? ?]]; [exact Hc | discriminate | exact Hb |];
          eexists; split; [eassumption | lia]
      end
  | |- exists t, runs (Quote ?d) ?x ?d t /\ _ =>
      exists 1; split; [apply rn_quote | lia]
  end.

Lemma is_bool_tree_prog_runs : forall b,
  exists t,
    runs is_bool_tree_prog b (enc_bool (is_bool_tree_b b)) t /\
    t <= 160.
Proof.
  intro b. unfold is_bool_tree_prog.
  destruct b as [| [| [| u11 u12] [| u21 u22]] [| v1 v2]]; simpl; solve_ibt 160.
Qed.

Fixpoint is_enc_bits_b (x : data) : bool :=
  match x with
  | L => true
  | N b rest => is_bool_tree_b b && is_enc_bits_b rest
  end.

Lemma is_enc_bits_b_iff : forall x,
  is_enc_bits_b x = true <-> exists w, x = enc_bits w.
Proof.
  induction x as [| b IHb rest IHrest]; simpl.
  - split; [intros _; exists []; reflexivity | reflexivity].
  - rewrite andb_true_iff, IHrest. split.
    + intros [Hb [w ->]].
      destruct b as [| [| [|] [|]] [|]]; simpl in Hb; try discriminate.
      * exists (false :: w); reflexivity.
      * exists (true :: w); reflexivity.
    + intros [[| [|] w] E]; simpl in E; [discriminate E | |];
        injection E as Eb Erest; subst b rest; split; try reflexivity; exists w; reflexivity.
Qed.

(** Loop checking is_enc_bits_b in linear runs: state is N cur ok *)
Definition check_bits_step : prog :=
  IfB (Seq (Seq Hd Hd) is_bool_tree_prog)
      (Fork (Seq Hd Tl) Tl)
      (Fork (Quote L) (Quote ff_)).

Definition check_bits_prog : prog :=
  Seq (Fork Id (Quote tt_))
      (Seq (While check_bits_step) Tl).

Lemma check_bits_prog_runs : forall x,
  exists t,
    runs check_bits_prog x (enc_bool (is_enc_bits_b x)) t /\
    t <= 220 * sz x + 20.
Proof.
  intro x. unfold check_bits_prog.
  assert (Hloop : forall cur,
    exists t,
      runs (While check_bits_step) (N cur tt_) (N L (enc_bool (is_enc_bits_b cur))) t /\
      t <= 220 * sz cur).
  { induction cur as [| b _ rest IH]; simpl.
    - exists 1; split; [apply rn_stop; reflexivity | lia].
    - pose proof (sz_pos b) as Hbpos.
      destruct (is_bool_tree_prog_runs b) as [tb [Hrb Htb]].
      assert (Hcond : runs (Seq (Seq (Seq Hd Hd) is_bool_tree_prog) Hd)
                           (N (N b rest) tt_) (hd (enc_bool (is_bool_tree_b b))) (S (S (S (1 + 1) + tb) + 1))).
      { eapply rn_seq; [| apply rn_hd].
        eapply rn_seq; [eapply rn_seq; [apply rn_hd | apply rn_hd] | exact Hrb]. }
      destruct (is_bool_tree_b b) eqn:Eb; simpl.
      + destruct IH as [tr [Hrr Htr]].
        assert (Hthen : runs (Fork (Seq Hd Tl) Tl) (N (N b rest) tt_) (N rest tt_) 5).
        { change 5 with (S (S (1 + 1) + 1)).
          apply rn_fork; [eapply rn_seq; [apply rn_hd | apply rn_tl] | apply rn_tl]. }
        unfold check_bits_step, IfB.
        edestruct ifL_runs_false as [ts [Hrs Hts]]; [exact Hcond | discriminate | exact Hthen |].
        eexists; split; [eapply rn_loop; [discriminate | exact Hrs | exact Hrr] | lia].
      + assert (Helse : runs (Fork (Quote L) (Quote ff_)) (N (N b rest) tt_) (N L ff_) 3)
          by (change 3 with (S (1 + 1)); apply rn_fork; apply rn_quote).
        unfold check_bits_step, IfB.
        edestruct ifL_runs_true as [ts [Hrs Hts]]; [exact Hcond | exact Helse |].
        eexists; split.
        * eapply rn_loop; [discriminate | exact Hrs | apply rn_stop; reflexivity].
        * pose proof (sz_pos rest); lia. }
  destruct (Hloop x) as [tlp [Hrlp Htlp]].
  eexists; split.
  - eapply rn_seq; [apply rn_fork; [apply rn_id | apply rn_quote] |].
    eapply rn_seq; [exact Hrlp | apply rn_tl].
  - lia.
Qed.

Lemma length_le_sz_enc_bits : forall w,
  length w <= sz (enc_bits w).
Proof.
  induction w as [| [|] w IH]; unfold enc_bits in *; simpl; lia.
Qed.

Theorem in_P_while_bitcost_to_while_P : forall Lang,
  in_P_While_bitcost Lang -> in_P (lift_bits_lang Lang).
Proof.
  intros Lang [r [a [k Hspec]]].
  exists (IfB check_bits_prog r (Quote ff_)), (2 * a + 300), (k + 1).
  intro x.
  destruct (check_bits_prog_runs x) as [tc [Hrc Htc]].
  destruct (is_enc_bits_b x) eqn:Eok.
  - pose proof (proj1 (is_enc_bits_b_iff x) Eok) as [w ->].
    destruct (Hspec w) as [y [tb [Hrb [Htb Hout]]]].
    destruct (runs_le_bitcost _ _ _ _ Hrb) as [tr [Hrr Htr]].
    unfold IfB.
    assert (Hch : runs (Seq check_bits_prog Hd) (enc_bits w) (N L L) (S (tc + 1)))
      by (change (N L L) with (hd (enc_bool true));
          eapply rn_seq; [exact Hrc | apply rn_hd]).
    destruct (ifL_runs_false (Seq check_bits_prog Hd) (Quote ff_) r
                (enc_bits w) (N L L) y (S (tc + 1)) tr Hch ltac:(discriminate) Hrr)
      as [t [Hr Ht]].
    exists y, t. split; [exact Hr |].
    pose proof (length_le_sz_enc_bits w) as Hlen.
    destruct (pow_le_succ_pow (sz (enc_bits w)) k) as [Hpk Hpn].
    assert (Hwpow : length w ^ k <= sz (enc_bits w) ^ k)
      by (apply Nat.pow_le_mono_l; exact Hlen).
    split.
    + unfold poly in *.
      assert (Ha1 : a * length w ^ k <= a * (sz (enc_bits w) ^ (k + 1) + 1))
        by (apply Nat.mul_le_mono; lia).
      rewrite Nat.mul_add_distr_l in Ha1.
      rewrite Nat.mul_add_distr_r.
      lia.
    + destruct Hout as [[-> HL] | [-> HnL]].
      * left; split; [reflexivity | exists w; split; [reflexivity | exact HL]].
      * right; split; [reflexivity | intros [w' [Ew' HL']]].
        assert (Ew : w' = w).
        { clear -Ew'. revert w Ew'.
          induction w' as [| b' w' IH]; intros [| b w] E; simpl in E;
            try discriminate; [reflexivity |].
          injection E as Eb Ew.
          replace b' with b by (destruct b', b; simpl in Eb; try reflexivity; discriminate).
          f_equal; exact (IH w Ew). }
        subst w'; exact (HnL HL').
  - unfold IfB.
    assert (Hch : runs (Seq check_bits_prog Hd) x L (S (tc + 1)))
      by (change L with (hd (enc_bool false));
          eapply rn_seq; [exact Hrc | apply rn_hd]).
    destruct (ifL_runs_true (Seq check_bits_prog Hd) (Quote ff_) r
                x ff_ (S (tc + 1)) 1 Hch (rn_quote _ _))
      as [t [Hr Ht]].
    exists ff_, t. split; [exact Hr |].
    destruct (pow_le_succ_pow (sz x) k) as [_ Hpn].
    split.
    + unfold poly. rewrite Nat.mul_add_distr_r.
      assert (0 <= a * sz x ^ (k + 1)) by lia.
      lia.
    + right; split; [reflexivity |].
    intros [w [-> _]].
    assert (Et : is_enc_bits_b (enc_bits w) = true)
      by (apply is_enc_bits_b_iff; exists w; reflexivity).
    congruence.
Qed.

Corollary in_P_tm_to_while_P : forall Lang,
  in_P_TM Lang -> in_P (lift_bits_lang Lang).
Proof.
  intros Lang Htm.
  exact (in_P_while_bitcost_to_while_P Lang (in_P_tm_to_while_bitcost Lang Htm)).
Qed.

(* ========================================================================= *)
(* 4. Reverse Compiler: WhileLanguage -> Single-Tape TM & Bidirectional <->  *)
(* ========================================================================= *)

(** 4A. Structured single-tape Turing programs and compilation to flat TM *)

Definition Tape : Type := (list nat * nat * list nat)%type.

Inductive TMProg : Type :=
  | TMP_Nop   : TMProg
  | TMP_Act   : nat -> Dir -> TMProg
  | TMP_Seq   : TMProg -> TMProg -> TMProg
  | TMP_If    : nat -> TMProg -> TMProg -> TMProg
  | TMP_While : (nat -> bool) -> TMProg -> TMProg.

Fixpoint tmp_size (P : TMProg) : nat :=
  match P with
  | TMP_Nop => 1
  | TMP_Act _ _ => 1
  | TMP_Seq A B => tmp_size A + tmp_size B
  | TMP_If _ A B => 1 + tmp_size A + tmp_size B
  | TMP_While _ body => 1 + tmp_size body
  end.

Lemma tmp_size_pos : forall P, 1 <= tmp_size P.
Proof.
  induction P; simpl; lia.
Qed.

Fixpoint tmp_wf_b (K : nat) (P : TMProg) : bool :=
  match P with
  | TMP_Nop => true
  | TMP_Act w _ => w <? K
  | TMP_Seq A B => tmp_wf_b K A && tmp_wf_b K B
  | TMP_If _ A B => tmp_wf_b K A && tmp_wf_b K B
  | TMP_While _ body => tmp_wf_b K body
  end.

Fixpoint tmp_gen (P : TMProg) (base exit q a : nat) : nat * nat * Dir :=
  match P with
  | TMP_Nop => (exit, a, Stay)
  | TMP_Act w d => (exit, w, d)
  | TMP_Seq A B =>
      let mid := base + tmp_size A in
      if q <? mid then tmp_gen A base mid q a
      else tmp_gen B mid exit q a
  | TMP_If a0 A B =>
      let bA := base + 1 in
      let bB := base + 1 + tmp_size A in
      if q =? base then
        if a =? a0 then (bA, a, Stay) else (bB, a, Stay)
      else if q <? bB then
        tmp_gen A bA exit q a
      else
        tmp_gen B bB exit q a
  | TMP_While cond body =>
      if q =? base then
        if cond a then (base + 1, a, Stay) else (exit, a, Stay)
      else
        tmp_gen body (base + 1) base q a
  end.

Lemma tmp_gen_valid : forall K P base exit q a,
  tmp_wf_b K P = true ->
  base <= q < base + tmp_size P ->
  a < K ->
  let '(q', w', _) := tmp_gen P base exit q a in
  ((base <= q' < base + tmp_size P) \/ q' = exit) /\ w' < K.
Proof.
  intros K P.
  induction P as [| w d | A IHA B IHB | a0 A IHA B IHB | cond body IHb];
    intros base exit q a Hwf Hq Ha; simpl in *.
  - split; [right; reflexivity | exact Ha].
  - apply Nat.ltb_lt in Hwf. split; [right; reflexivity | exact Hwf].
  - apply andb_true_iff in Hwf as [HwA HwB].
    destruct (q <? base + tmp_size A) eqn:Eqm.
    + apply Nat.ltb_lt in Eqm.
      pose proof (IHA base (base + tmp_size A) q a HwA ltac:(lia) Ha) as Hres.
      destruct (tmp_gen A base (base + tmp_size A) q a) as [[q' w'] dir].
      pose proof (tmp_size_pos B).
      destruct Hres as [Hq' Hw']; split; [lia | exact Hw'].
    + apply Nat.ltb_ge in Eqm.
      pose proof (IHB (base + tmp_size A) exit q a HwB ltac:(lia) Ha) as Hres.
      destruct (tmp_gen B (base + tmp_size A) exit q a) as [[q' w'] dir].
      destruct Hres as [Hq' Hw']; split; [lia | exact Hw'].
  - apply andb_true_iff in Hwf as [HwA HwB].
    pose proof (tmp_size_pos A); pose proof (tmp_size_pos B).
    destruct (q =? base) eqn:Eq0.
    + destruct (a =? a0); simpl; split; try lia; exact Ha.
    + apply Nat.eqb_neq in Eq0.
      destruct (q <? base + 1 + tmp_size A) eqn:EqA.
      * apply Nat.ltb_lt in EqA.
        pose proof (IHA (base + 1) exit q a HwA ltac:(lia) Ha) as Hres.
        destruct (tmp_gen A (base + 1) exit q a) as [[q' w'] dir].
        destruct Hres as [Hq' Hw']; split; [lia | exact Hw'].
      * apply Nat.ltb_ge in EqA.
        pose proof (IHB (base + 1 + tmp_size A) exit q a HwB ltac:(lia) Ha) as Hres.
        destruct (tmp_gen B (base + 1 + tmp_size A) exit q a) as [[q' w'] dir].
        destruct Hres as [Hq' Hw']; split; [lia | exact Hw'].
  - pose proof (tmp_size_pos body).
    destruct (q =? base) eqn:Eq0.
    + destruct (cond a); simpl; split; try lia; exact Ha.
    + apply Nat.eqb_neq in Eq0.
      pose proof (IHb (base + 1) base q a Hwf ltac:(lia) Ha) as Hres.
      destruct (tmp_gen body (base + 1) base q a) as [[q' w'] dir].
      destruct Hres as [Hq' Hw']; split; [lia | exact Hw'].
Qed.

Inductive tmp_runs (K : nat) : TMProg -> Tape -> Tape -> nat -> Prop :=
  | tmpr_nop : forall l h r,
      h < K ->
      tmp_runs K TMP_Nop (l, h, r) (l, h, r) 1
  | tmpr_act : forall w d l h r,
      h < K -> w < K ->
      tmp_runs K (TMP_Act w d) (l, h, r) (tape_move d l w r) 1
  | tmpr_seq : forall A B tp1 tp2 tp3 t1 t2,
      tmp_runs K A tp1 tp2 t1 ->
      tmp_runs K B tp2 tp3 t2 ->
      tmp_runs K (TMP_Seq A B) tp1 tp3 (t1 + t2)
  | tmpr_if_true : forall a0 A B l h r tp' t,
      h < K -> h = a0 ->
      tmp_runs K A (l, h, r) tp' t ->
      tmp_runs K (TMP_If a0 A B) (l, h, r) tp' (1 + t)
  | tmpr_if_false : forall a0 A B l h r tp' t,
      h < K -> h <> a0 ->
      tmp_runs K B (l, h, r) tp' t ->
      tmp_runs K (TMP_If a0 A B) (l, h, r) tp' (1 + t)
  | tmpr_while_false : forall cond body l h r,
      h < K -> cond h = false ->
      tmp_runs K (TMP_While cond body) (l, h, r) (l, h, r) 1
  | tmpr_while_true : forall cond body l h r tp1 tp2 t1 t2,
      h < K -> cond h = true ->
      tmp_runs K body (l, h, r) tp1 t1 ->
      tmp_runs K (TMP_While cond body) tp1 tp2 t2 ->
      tmp_runs K (TMP_While cond body) (l, h, r) tp2 (1 + t1 + t2).

Lemma tmp_runs_pos : forall K P tp tp' t,
  tmp_runs K P tp tp' t -> 1 <= t.
Proof.
  induction 1; lia.
Qed.

Lemma tmp_runs_to_tm_run : forall K M P tp tp' t,
  tmp_runs K P tp tp' t ->
  forall base exit,
    (forall q, base <= q < base + tmp_size P ->
       tm_is_halted M q = false /\
       forall a, a < K -> tm_trans M q a = tmp_gen P base exit q a) ->
    let '(l, h, r) := tp in
    let '(l', h', r') := tp' in
    tm_run M t (mkTMCfg base l h r) = mkTMCfg exit l' h' r'.
Proof.
  intros K M P tp tp' t Hrun.
  induction Hrun; intros base exit Hag.
  - pose proof (tmp_size_pos TMP_Nop).
    destruct (Hag base ltac:(simpl; lia)) as [Hnh Htr].
    simpl. unfold tm_step; simpl. rewrite Hnh, (Htr h H). reflexivity.
  - pose proof (tmp_size_pos (TMP_Act w d)).
    destruct (Hag base ltac:(simpl; lia)) as [Hnh Htr].
    simpl. unfold tm_step; simpl. rewrite Hnh, (Htr h H); simpl.
    destruct (tape_move d l w r) as [[l' h'] r']; reflexivity.
  - destruct tp1 as [[l1 h1] r1], tp2 as [[l2 h2] r2], tp3 as [[l3 h3] r3].
    rewrite tm_run_add.
    assert (HagA : forall q, base <= q < base + tmp_size A ->
              tm_is_halted M q = false /\
              forall a, a < K -> tm_trans M q a = tmp_gen A base (base + tmp_size A) q a).
    { intros q Hq. pose proof (tmp_size_pos B).
      destruct (Hag q ltac:(simpl; lia)) as [Hnh Htr].
      split; [exact Hnh | intros a Ha; rewrite (Htr a Ha); simpl].
      destruct (q <? base + tmp_size A) eqn:Eqm; [reflexivity | apply Nat.ltb_ge in Eqm; lia]. }
    assert (HagB : forall q, base + tmp_size A <= q < base + tmp_size A + tmp_size B ->
              tm_is_halted M q = false /\
              forall a, a < K -> tm_trans M q a = tmp_gen B (base + tmp_size A) exit q a).
    { intros q Hq.
      destruct (Hag q ltac:(simpl; lia)) as [Hnh Htr].
      split; [exact Hnh | intros a Ha; rewrite (Htr a Ha); simpl].
      destruct (q <? base + tmp_size A) eqn:Eqm; [apply Nat.ltb_lt in Eqm; lia | reflexivity]. }
    pose proof (IHHrun1 base (base + tmp_size A) HagA) as E1. simpl in E1. rewrite E1.
    pose proof (IHHrun2 (base + tmp_size A) exit HagB) as E2. simpl in E2. exact E2.
  - subst a0. destruct tp' as [[l' h'] r'].
    pose proof (tmp_size_pos A); pose proof (tmp_size_pos B).
    destruct (Hag base ltac:(simpl; lia)) as [Hnh0 Htr0].
    change (1 + t) with (S t); cbn [tm_run].
    assert (Est : tm_step M (mkTMCfg base l h r) = mkTMCfg (base + 1) l h r).
    { unfold tm_step; simpl. rewrite Hnh0, (Htr0 h H); simpl.
      rewrite !Nat.eqb_refl; reflexivity. }
    rewrite Est.
    assert (HagA : forall q, base + 1 <= q < base + 1 + tmp_size A ->
              tm_is_halted M q = false /\
              forall a, a < K -> tm_trans M q a = tmp_gen A (base + 1) exit q a).
    { intros q Hq. destruct (Hag q ltac:(simpl; lia)) as [Hnh Htr].
      split; [exact Hnh | intros a Ha; rewrite (Htr a Ha); simpl].
      replace (q =? base) with false by (symmetry; apply Nat.eqb_neq; lia).
      replace (q <? base + 1 + tmp_size A) with true by (symmetry; apply Nat.ltb_lt; lia).
      reflexivity. }
    pose proof (IHHrun (base + 1) exit HagA) as E1; simpl in E1; exact E1.
  - destruct tp' as [[l' h'] r'].
    pose proof (tmp_size_pos A); pose proof (tmp_size_pos B).
    destruct (Hag base ltac:(simpl; lia)) as [Hnh0 Htr0].
    change (1 + t) with (S t); cbn [tm_run].
    assert (Est : tm_step M (mkTMCfg base l h r) = mkTMCfg (base + 1 + tmp_size A) l h r).
    { unfold tm_step; simpl. rewrite Hnh0, (Htr0 h H); simpl.
      rewrite Nat.eqb_refl.
      replace (h =? a0) with false by (symmetry; apply Nat.eqb_neq; exact H0).
      reflexivity. }
    rewrite Est.
    assert (HagB : forall q, base + 1 + tmp_size A <= q < base + 1 + tmp_size A + tmp_size B ->
              tm_is_halted M q = false /\
              forall a, a < K -> tm_trans M q a = tmp_gen B (base + 1 + tmp_size A) exit q a).
    { intros q Hq. destruct (Hag q ltac:(simpl; lia)) as [Hnh Htr].
      split; [exact Hnh | intros a Ha; rewrite (Htr a Ha); simpl].
      replace (q =? base) with false by (symmetry; apply Nat.eqb_neq; lia).
      replace (q <? base + 1 + tmp_size A) with false by (symmetry; apply Nat.ltb_ge; lia).
      reflexivity. }
    pose proof (IHHrun (base + 1 + tmp_size A) exit HagB) as E1; simpl in E1; exact E1.
  - pose proof (tmp_size_pos body).
    destruct (Hag base ltac:(simpl; lia)) as [Hnh0 Htr0].
    simpl. unfold tm_step; simpl. rewrite Hnh0, (Htr0 h H); simpl.
    rewrite Nat.eqb_refl, H0. reflexivity.
  - pose proof (tmp_size_pos body).
    destruct tp1 as [[l1 h1] r1], tp2 as [[l2 h2] r2].
    destruct (Hag base ltac:(simpl; lia)) as [Hnh0 Htr0].
    change (1 + t1 + t2) with (S (t1 + t2)).
    cbn [tm_run].
    assert (Est : tm_step M (mkTMCfg base l h r) = mkTMCfg (base + 1) l h r).
    { unfold tm_step; simpl. rewrite Hnh0, (Htr0 h H); simpl.
      rewrite Nat.eqb_refl, H0. reflexivity. }
    rewrite Est, tm_run_add.
    assert (HagBody : forall q, base + 1 <= q < base + 1 + tmp_size body ->
              tm_is_halted M q = false /\
              forall a, a < K -> tm_trans M q a = tmp_gen body (base + 1) base q a).
    { intros q Hq. destruct (Hag q ltac:(simpl; lia)) as [Hnh Htr].
      split; [exact Hnh | intros a Ha; rewrite (Htr a Ha); simpl].
      replace (q =? base) with false by (symmetry; apply Nat.eqb_neq; lia).
      reflexivity. }
    pose proof (IHHrun1 (base + 1) base HagBody) as E1. simpl in E1. rewrite E1.
    pose proof (IHHrun2 base exit Hag) as E2. simpl in E2. exact E2.
Qed.

(** Compile a whole TMProg P into a flat TM with final head predicate accept_b: *)
Definition tmp_to_tm (K : nat) (P : TMProg) (accept_b : nat -> bool) : TM :=
  let sz := tmp_size P in
  mkTM (sz + 3) K 0 (sz + 1) (sz + 2)
    (fun q a =>
       if q <? sz then tmp_gen P 0 sz q a
       else if q =? sz then
         (if accept_b a then sz + 1 else sz + 2, 0, Stay)
       else
         (q, 0, Stay)).

Lemma tmp_to_tm_valid : forall K P accept_b,
  3 <= K ->
  tmp_wf_b K P = true ->
  tm_valid (tmp_to_tm K P accept_b).
Proof.
  intros K P accept_b HK Hwf.
  unfold tm_valid, tmp_to_tm; simpl.
  pose proof (tmp_size_pos P).
  repeat split; try lia.
  intros q a Hq Ha.
  destruct (q <? tmp_size P) eqn:Eqs.
  - apply Nat.ltb_lt in Eqs.
    pose proof (tmp_gen_valid K P 0 (tmp_size P) q a Hwf ltac:(lia) Ha) as Hres.
    destruct (tmp_gen P 0 (tmp_size P) q a) as [[q' w'] d].
    destruct Hres as [Hq' Hw']; split; lia.
  - destruct (q =? tmp_size P); [destruct (accept_b a); split; lia | split; lia].
Qed.

Lemma tmp_to_tm_agrees : forall K P accept_b q,
  q < tmp_size P ->
  tm_is_halted (tmp_to_tm K P accept_b) q = false /\
  forall a, a < K -> tm_trans (tmp_to_tm K P accept_b) q a = tmp_gen P 0 (tmp_size P) q a.
Proof.
  intros K P accept_b q Hq.
  split.
  - unfold tm_is_halted, tmp_to_tm; simpl.
    replace (q =? tmp_size P + 1) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (q =? tmp_size P + 2) with false by (symmetry; apply Nat.eqb_neq; lia).
    reflexivity.
  - intros a Ha. unfold tmp_to_tm; simpl.
    replace (q <? tmp_size P) with true by (symmetry; apply Nat.ltb_lt; exact Hq).
    reflexivity.
Qed.

(** Bounded switch macro tmp_switch n off br: *)
Fixpoint tmp_switch (n off : nat) (br : nat -> TMProg) : TMProg :=
  match n with
  | O => TMP_Nop
  | S n' => TMP_If off (br off) (tmp_switch n' (S off) br)
  end.

Lemma tmp_switch_wf : forall K n off br,
  (forall a, off <= a < off + n -> tmp_wf_b K (br a) = true) ->
  tmp_wf_b K (tmp_switch n off br) = true.
Proof.
  intros K n; induction n as [| n IH]; intros off br Hbr; simpl; [reflexivity |].
  rewrite (Hbr off ltac:(lia)), IH; [reflexivity | intros a Ha; apply Hbr; lia].
Qed.

Lemma tmp_switch_runs : forall K n off br l h r tp' t,
  h < K ->
  off <= h < off + n ->
  tmp_runs K (br h) (l, h, r) tp' t ->
  exists ts, tmp_runs K (tmp_switch n off br) (l, h, r) tp' ts /\ ts <= t + n + 1.
Proof.
  intros K n; induction n as [| n IH]; intros off br l h r tp' t Hh Hr Hrun; [lia |].
  simpl. destruct (Nat.eq_dec h off) as [-> | Hne].
  - exists (1 + t); split; [apply tmpr_if_true; [exact Hh | reflexivity | exact Hrun] | lia].
  - destruct (IH (S off) br l h r tp' t Hh ltac:(lia) Hrun) as [ts [Hrs Hts]].
    exists (1 + ts); split; [apply tmpr_if_false; [exact Hh | exact Hne | exact Hrs] | lia].
Qed.

(** Move while keeping current symbol under head: *)
Definition tmp_move (K : nat) (d : Dir) : TMProg :=
  tmp_switch K 0 (fun a => TMP_Act a d).

Lemma tmp_move_wf : forall K d, tmp_wf_b K (tmp_move K d) = true.
Proof.
  intros K d; unfold tmp_move; apply tmp_switch_wf.
  intros a Ha; simpl; apply Nat.ltb_lt; lia.
Qed.

Lemma tmp_move_runs : forall K d l h r,
  h < K ->
  exists t, tmp_runs K (tmp_move K d) (l, h, r) (tape_move d l h r) t /\ t <= K + 3.
Proof.
  intros K d l h r Hh.
  destruct (tmp_switch_runs K K 0 (fun a => TMP_Act a d) l h r (tape_move d l h r) 1
              Hh ltac:(lia) (tmpr_act K h d l h r Hh Hh)) as [ts [Hrs Hts]].
  exists ts; split; [exact Hrs | lia].
Qed.

(** Logical tape representation modulo trailing blanks: *)
Definition is_blanks (z : list nat) : Prop := Forall (fun a => a = 0) z.

Lemma is_blanks_nil : is_blanks [].
Proof. constructor. Qed.

Lemma is_blanks_cons0 : forall z, is_blanks z -> is_blanks (0 :: z).
Proof. intros z H; constructor; [reflexivity | exact H]. Qed.

Definition tape_represents (l v : list nat) (tp : Tape) : Prop :=
  match v with
  | [] => exists z, tp = (l, 0, z) /\ is_blanks z
  | h :: r => exists z, tp = (l, h, r ++ z) /\ is_blanks z
  end.

Lemma tape_represents_init : forall M w,
  let c0 := tm_init M w in
  tape_represents [] (map bit_sym w) (tmc_left c0, tmc_head c0, tmc_right c0).
Proof.
  intros M [| b w']; simpl; exists [];
    [split; [reflexivity | apply is_blanks_nil]
    | rewrite app_nil_r; split; [reflexivity | apply is_blanks_nil]].
Qed.

Lemma tape_represents_head : forall l v l0 h0 r0,
  tape_represents l v (l0, h0, r0) ->
  l0 = l /\ h0 = List.hd 0 v.
Proof.
  intros l [| a v'] l0 h0 r0 [z [E _]]; injection E as -> -> _; split; reflexivity.
Qed.

(** Basic list-level primitives on tape_represents: *)
Lemma tmp_set_head_spec : forall K s a l v tp,
  0 < K -> a < K -> s < K -> 1 <= s ->
  tape_represents l (a :: v) tp ->
  exists tp' t,
    tmp_runs K (TMP_Act s Stay) tp tp' t /\
    tape_represents l (s :: v) tp' /\
    t <= 2.
Proof.
  intros K s a l v tp HK Ha Hs Hs1 [z [-> Hz]].
  exists (l, s, v ++ z), 1.
  split; [apply (tmpr_act K s Stay l a (v ++ z) Ha Hs) |].
  split; [exists z; split; [reflexivity | exact Hz] | lia].
Qed.

Lemma tmp_step_R_spec : forall K a l v tp,
  a < K ->
  tape_represents l (a :: v) tp ->
  exists tp' t,
    tmp_runs K (tmp_move K MoveR) tp tp' t /\
    tape_represents (a :: l) v tp' /\
    t <= K + 3.
Proof.
  intros K a l v tp Ha [z [-> Hz]].
  destruct (tmp_move_runs K MoveR l a (v ++ z) Ha) as [t [Hr Ht]].
  exists (tape_move MoveR l a (v ++ z)), t.
  split; [exact Hr | split; [| exact Ht]].
  destruct v as [| b v']; simpl.
  - destruct z as [| z0 z'].
    + exists []; split; [reflexivity | apply is_blanks_nil].
    + inversion Hz; subst z0.
      exists z'; split; [reflexivity | assumption].
  - exists z; split; [reflexivity | exact Hz].
Qed.

Lemma tmp_step_L_spec : forall K a l v tp,
  0 < K -> a < K ->
  (forall x, In x v -> 1 <= x /\ x < K) ->
  tape_represents (a :: l) v tp ->
  exists tp' t,
    tmp_runs K (tmp_move K MoveL) tp tp' t /\
    tape_represents l (a :: v) tp' /\
    t <= K + 3.
Proof.
  intros K a l [| b v'] tp HK Ha Hv [z [-> Hz]].
  - destruct (tmp_move_runs K MoveL (a :: l) 0 z HK) as [t [Hr Ht]].
    exists (l, a, 0 :: z), t.
    split; [exact Hr | split; [| exact Ht]].
    exists (0 :: z); simpl; split; [reflexivity | apply is_blanks_cons0; exact Hz].
  - destruct (Hv b (or_introl eq_refl)) as [_ HbK].
    destruct (tmp_move_runs K MoveL (a :: l) b (v' ++ z) HbK) as [t [Hr Ht]].
    exists (l, a, b :: v' ++ z), t.
    split; [exact Hr | split; [| exact Ht]].
    exists z; simpl; split; [reflexivity | exact Hz].
Qed.

(** push_head_1 K Base s: transforms tape_represents l v -> tape_represents l (s :: v) *)
Definition push_head_1 (K Base s : nat) : TMProg :=
  TMP_If 0
    (TMP_Act s Stay)
    (TMP_Seq
      (tmp_switch Base 0 (fun a => TMP_Act (Base + a) Stay))
      (TMP_Seq
        (TMP_While (fun h => negb (h =? 0)) (tmp_move K MoveR))
        (TMP_While (fun h => h =? 0)
          (TMP_Seq (tmp_move K MoveL)
            (tmp_switch K 0 (fun x =>
               if x <? Base then
                 TMP_Seq (TMP_Act 0 MoveR) (TMP_Act x MoveL)
               else
                 TMP_Seq (tmp_move K MoveR)
                         (TMP_Seq (TMP_Act (x - Base) MoveL) (TMP_Act s Stay)))))))).

Local Ltac solve_tmp_wf :=
  repeat match goal with
  | |- tmp_wf_b _ (TMP_Seq _ _) = true => cbn [tmp_wf_b]; apply andb_true_intro; split
  | |- tmp_wf_b _ (TMP_If _ _ _) = true => cbn [tmp_wf_b]; apply andb_true_intro; split
  | |- tmp_wf_b _ (TMP_While _ _) = true => cbn [tmp_wf_b]
  | |- tmp_wf_b _ (tmp_move _ _) = true => apply tmp_move_wf
  | |- tmp_wf_b _ (tmp_switch _ _ _) = true =>
      let x := fresh "x" in let Hx := fresh "Hx" in
      apply tmp_switch_wf; intros x Hx
  | |- tmp_wf_b _ TMP_Nop = true => reflexivity
  | |- tmp_wf_b _ (TMP_Act _ _) = true => cbn [tmp_wf_b]; apply Nat.ltb_lt; lia
  | |- tmp_wf_b _ (if ?c then _ else _) = true => destruct c eqn:?
  | |- (_ && _) = true => apply andb_true_intro; split
  | |- (_ <? _) = true => apply Nat.ltb_lt; lia
  | |- true = true => reflexivity
  end.

Lemma push_head_1_wf : forall K Base s,
  K = 2 * Base -> 1 <= s < Base ->
  tmp_wf_b K (push_head_1 K Base s) = true.
Proof.
  intros K Base s HK Hs; unfold push_head_1; solve_tmp_wf.
Qed.

Lemma scan_right_to_0_spec : forall K u l tp,
  0 < K ->
  (forall x, In x u -> 1 <= x /\ x < K) ->
  tape_represents l u tp ->
  exists tp' t,
    tmp_runs K (TMP_While (fun h => negb (h =? 0)) (tmp_move K MoveR)) tp tp' t /\
    tape_represents (rev u ++ l) [] tp' /\
    t <= (K + 5) * (length u + 1).
Proof.
  intros K u; induction u as [| a u IH]; intros l tp HK Hu Hrep; simpl in *.
  - destruct Hrep as [z [-> Hz]].
    exists (l, 0, z), 1.
    split; [apply tmpr_while_false; [exact HK | reflexivity] |].
    split; [exists z; split; [reflexivity | exact Hz] | lia].
  - destruct (Hu a (or_introl eq_refl)) as [Ha1 HaK].
    destruct Hrep as [z [Etp Hz]].
    destruct (tmp_step_R_spec K a l u tp HaK) as [tp1 [t1 [Hr1 [Hrep1 Ht1]]]];
      [exists z; split; [exact Etp | exact Hz] |].
    destruct (IH (a :: l) tp1 HK (fun x Hx => Hu x (or_intror Hx)) Hrep1)
      as [tp2 [t2 [Hr2 [Hrep2 Ht2]]]].
    subst tp.
    exists tp2, (1 + t1 + t2).
    split.
    + eapply tmpr_while_true; [exact HaK | | exact Hr1 | exact Hr2].
      replace (a =? 0) with false by (symmetry; apply Nat.eqb_neq; lia); reflexivity.
    + split; [rewrite <- app_assoc; simpl; exact Hrep2 | rewrite Nat.mul_succ_r; lia].
Qed.

Lemma push_head_1_spec : forall K Base s l v tp,
  K = 2 * Base ->
  1 <= s < Base ->
  (forall x, In x v -> 1 <= x /\ x < Base) ->
  tape_represents l v tp ->
  exists tp' t,
    tmp_runs K (push_head_1 K Base s) tp tp' t /\
    tape_represents l (s :: v) tp' /\
    t <= 8 * K * (length v + 4).
Proof.
  intros K Base s l [| a0 v'] tp HK Hs Hv Hrep; unfold push_head_1.
  - destruct Hrep as [z [-> Hz]].
    assert (HK0 : 0 < K) by lia.
    assert (HsK : s < K) by lia.
    exists (l, s, z), 2.
    split.
    + apply tmpr_if_true; [exact HK0 | reflexivity | apply tmpr_act; [exact HK0 | exact HsK]].
    + split; [exists z; simpl; split; [reflexivity | exact Hz] | lia].
  - destruct (Hv a0 (or_introl eq_refl)) as [Ha0_1 Ha0_B].
    destruct Hrep as [z [-> Hz]].
    assert (Ha0_K : a0 < K) by lia.
    assert (Hstar_K : Base + a0 < K) by lia.
    destruct (tmp_switch_runs K Base 0 (fun a => TMP_Act (Base + a) Stay)
                l a0 (v' ++ z) (l, Base + a0, v' ++ z) 1
                Ha0_K ltac:(lia) (tmpr_act K (Base + a0) Stay l a0 (v' ++ z) Ha0_K Hstar_K))
      as [t_st [Hr_st Ht_st]].
    assert (Hu_bnd : forall x, In x ((Base + a0) :: v') -> 1 <= x /\ x < K).
    { intros x [<- | Hx]; [lia | destruct (Hv x (or_intror Hx)); lia]. }
    assert (Hrep_st : tape_represents l ((Base + a0) :: v') (l, Base + a0, v' ++ z))
      by (exists z; split; [reflexivity | exact Hz]).
    destruct (scan_right_to_0_spec K ((Base + a0) :: v') l (l, Base + a0, v' ++ z)
                ltac:(lia) Hu_bnd Hrep_st)
      as [tp_end [t_sc [Hr_sc [Hrep_end Ht_sc]]]].
    simpl in Hrep_end; rewrite <- app_assoc in Hrep_end; simpl in Hrep_end.
    destruct Hrep_end as [z' [-> Hz']].
    set (bub_body :=
          TMP_Seq (tmp_move K MoveL)
            (tmp_switch K 0 (fun x =>
               if x <? Base then
                 TMP_Seq (TMP_Act 0 MoveR) (TMP_Act x MoveL)
               else
                 TMP_Seq (tmp_move K MoveR)
                         (TMP_Seq (TMP_Act (x - Base) MoveL) (TMP_Act s Stay))))).
    assert (Hbub : forall u r_done z1,
      (forall x, In x u -> 1 <= x /\ x < Base) ->
      is_blanks z1 ->
      exists t_b,
        tmp_runs K (TMP_While (fun h => h =? 0) bub_body)
          (u ++ (Base + a0) :: l, 0, r_done ++ z1)
          (l, s, a0 :: (rev u ++ r_done) ++ z1) t_b /\
        t_b <= 4 * K * (length u + 2)).
    { induction u as [| x u IH]; intros r_done z1 Hu Hz1; simpl.
      - destruct (tmp_move_runs K MoveL ((Base + a0) :: l) 0 (r_done ++ z1) ltac:(lia))
          as [tm1 [Hrm1 Htm1]].
        simpl in Hrm1.
        destruct (tmp_move_runs K MoveR l (Base + a0) (0 :: r_done ++ z1) Hstar_K)
          as [tm2 [Hrm2 Htm2]].
        simpl in Hrm2.
        assert (Hact_br : tmp_runs K
                  (if Base + a0 <? Base then TMP_Seq (TMP_Act 0 MoveR) (TMP_Act (Base + a0) MoveL)
                   else TMP_Seq (tmp_move K MoveR)
                                (TMP_Seq (TMP_Act (Base + a0 - Base) MoveL) (TMP_Act s Stay)))
                  (l, Base + a0, 0 :: r_done ++ z1)
                  (l, s, a0 :: r_done ++ z1) (tm2 + 2)).
        { replace (Base + a0 <? Base) with false by (symmetry; apply Nat.ltb_ge; lia).
          replace (Base + a0 - Base) with a0 by lia.
          change (tm2 + 2) with (tm2 + (1 + 1)).
          eapply tmpr_seq; [exact Hrm2 |].
          eapply tmpr_seq.
          - apply (tmpr_act K a0 MoveL ((Base + a0) :: l) 0 (r_done ++ z1) ltac:(lia) Ha0_K).
          - simpl. apply (tmpr_act K s Stay l (Base + a0) (a0 :: r_done ++ z1) Hstar_K ltac:(lia)). }
        destruct (tmp_switch_runs K K 0
                    (fun x => if x <? Base then TMP_Seq (TMP_Act 0 MoveR) (TMP_Act x MoveL)
                              else TMP_Seq (tmp_move K MoveR)
                                           (TMP_Seq (TMP_Act (x - Base) MoveL) (TMP_Act s Stay)))
                    l (Base + a0) (0 :: r_done ++ z1) (l, s, a0 :: r_done ++ z1) (tm2 + 2)
                    Hstar_K ltac:(lia) Hact_br)
          as [tsw [Hrsw Htsw]].
        exists (1 + (tm1 + tsw) + 1).
        split.
        + eapply tmpr_while_true; [lia | reflexivity | |].
          * eapply tmpr_seq; [exact Hrm1 | exact Hrsw].
          * apply tmpr_while_false; [lia | apply Nat.eqb_neq; lia].
        + lia.
      - destruct (Hu x (or_introl eq_refl)) as [Hx1 HxB].
        assert (HxK : x < K) by lia.
        destruct (tmp_move_runs K MoveL (x :: u ++ (Base + a0) :: l) 0 (r_done ++ z1) ltac:(lia))
          as [tm1 [Hrm1 Htm1]].
        simpl in Hrm1.
        assert (Hact_br : tmp_runs K
                  (if x <? Base then TMP_Seq (TMP_Act 0 MoveR) (TMP_Act x MoveL)
                   else TMP_Seq (tmp_move K MoveR)
                                (TMP_Seq (TMP_Act (x - Base) MoveL) (TMP_Act s Stay)))
                  (u ++ (Base + a0) :: l, x, 0 :: r_done ++ z1)
                  (u ++ (Base + a0) :: l, 0, (x :: r_done) ++ z1) 2).
        { replace (x <? Base) with true by (symmetry; apply Nat.ltb_lt; exact HxB).
          change 2 with (1 + 1).
          eapply tmpr_seq.
          - apply (tmpr_act K 0 MoveR (u ++ (Base + a0) :: l) x (0 :: r_done ++ z1) HxK ltac:(lia)).
          - simpl. apply (tmpr_act K x MoveL (0 :: u ++ (Base + a0) :: l) 0 (r_done ++ z1) ltac:(lia) HxK). }
        destruct (tmp_switch_runs K K 0
                    (fun x0 => if x0 <? Base then TMP_Seq (TMP_Act 0 MoveR) (TMP_Act x0 MoveL)
                               else TMP_Seq (tmp_move K MoveR)
                                            (TMP_Seq (TMP_Act (x0 - Base) MoveL) (TMP_Act s Stay)))
                    (u ++ (Base + a0) :: l) x (0 :: r_done ++ z1)
                    (u ++ (Base + a0) :: l, 0, (x :: r_done) ++ z1) 2
                    HxK ltac:(lia) Hact_br)
          as [tsw [Hrsw Htsw]].
        destruct (IH (x :: r_done) z1 (fun y Hy => Hu y (or_intror Hy)) Hz1)
          as [tb2 [Hrb2 Htb2]].
        repeat (rewrite <- app_assoc in Hrb2); simpl in Hrb2.
        exists (1 + (tm1 + tsw) + tb2).
        split.
        + repeat rewrite <- app_assoc; simpl.
          eapply tmpr_while_true; [lia | reflexivity | | exact Hrb2].
          eapply tmpr_seq; [exact Hrm1 | exact Hrsw].
        + rewrite Nat.mul_succ_r; lia. }
    assert (Hrev_v : forall x, In x (rev v') -> 1 <= x /\ x < Base)
      by (intros x Hx; apply in_rev in Hx; exact (Hv x (or_intror Hx))).
    destruct (Hbub (rev v') [] z' Hrev_v Hz') as [t_b [Hr_b Ht_b]].
    rewrite rev_involutive, app_nil_r in Hr_b.
    rewrite length_rev in Ht_b.
    exists (l, s, a0 :: v' ++ z'), (1 + (t_st + (t_sc + t_b))).
    split.
    + apply tmpr_if_false; [exact Ha0_K | lia |].
      eapply tmpr_seq; [exact Hr_st | eapply tmpr_seq; [exact Hr_sc | exact Hr_b]].
    + split.
      * exists z'; simpl; split; [reflexivity | exact Hz'].
      * cbn [length] in Ht_sc |- *.
        assert (Ht_sc' : t_sc <= 3 * K * (length v' + 2))
          by (eapply Nat.le_trans; [exact Ht_sc | apply Nat.mul_le_mono; lia]).
        replace (S (length v') + 4) with (length v' + 5) by lia.
        rewrite !Nat.mul_add_distr_l in Ht_sc', Ht_b |- *.
        rewrite <- !Nat.mul_assoc in Ht_sc', Ht_b |- *.
        set (KV := K * length v') in *; lia.
Qed.

(** drop_head_1 K Base: transforms tape_represents l (a0 :: v') -> tape_represents l v' *)
Definition drop_head_1 (K Base : nat) : TMProg :=
  TMP_Seq (TMP_Act 0 MoveR)
    (TMP_If 0
      (tmp_move K MoveL)
      (TMP_Seq
        (tmp_switch Base 0 (fun x =>
           TMP_Seq (TMP_Act Base MoveL)
                   (TMP_Seq (TMP_Act (Base + x) MoveR) (tmp_move K MoveR))))
        (TMP_Seq
          (TMP_While (fun h => negb (h =? 0))
            (tmp_switch Base 0 (fun x =>
               TMP_Seq (TMP_Act Base MoveL)
                       (TMP_Seq (TMP_Act x MoveR) (tmp_move K MoveR)))))
          (TMP_Seq
            (TMP_Seq (tmp_move K MoveL) (TMP_Act 0 MoveL))
            (TMP_Seq
              (TMP_While (fun h => h <? Base) (tmp_move K MoveL))
              (tmp_switch K 0 (fun x => TMP_Act (x - Base) Stay))))))).

Lemma drop_head_1_wf : forall K Base,
  K = 2 * Base -> 1 <= Base ->
  tmp_wf_b K (drop_head_1 K Base) = true.
Proof.
  intros K Base HK HB; unfold drop_head_1; solve_tmp_wf.
Qed.

Lemma drop_head_1_spec : forall K Base a0 l v' tp,
  K = 2 * Base -> 1 <= Base ->
  a0 < K ->
  (forall x, In x v' -> 1 <= x /\ x < Base) ->
  tape_represents l (a0 :: v') tp ->
  exists tp' t,
    tmp_runs K (drop_head_1 K Base) tp tp' t /\
    tape_represents l v' tp' /\
    t <= 12 * K * (length v' + 4).
Proof.
  intros K Base a0 l [| a1 v''] tp HK HB Ha0 Hv' [z [-> Hz]]; unfold drop_head_1.
  - assert (Hact0 : tmp_runs K (TMP_Act 0 MoveR) (l, a0, z) (tape_move MoveR l 0 z) 1)
      by (apply tmpr_act; [exact Ha0 | lia]).
    assert (Ez0 : exists zt, tape_move MoveR l 0 z = (0 :: l, 0, zt) /\ is_blanks zt).
    { destruct z as [| z0 zt]; simpl.
      - exists []; split; [reflexivity | apply is_blanks_nil].
      - inversion Hz; subst z0; exists zt; split; [reflexivity | assumption]. }
    destruct Ez0 as [zt [Emv Hzt]].
    rewrite Emv in Hact0.
    destruct (tmp_move_runs K MoveL (0 :: l) 0 zt ltac:(lia)) as [tm [Hrm Htm]].
    simpl in Hrm.
    exists (l, 0, 0 :: zt), (1 + (1 + tm)).
    split.
    + eapply tmpr_seq; [exact Hact0 | apply tmpr_if_true; [lia | reflexivity | exact Hrm]].
    + split; [exists (0 :: zt); split; [reflexivity | apply is_blanks_cons0; exact Hzt] | lia].
  - destruct (Hv' a1 (or_introl eq_refl)) as [Ha1_1 Ha1_B].
    assert (Ha1_K : a1 < K) by lia.
    assert (Hact0 : tmp_runs K (TMP_Act 0 MoveR) (l, a0, (a1 :: v'') ++ z) (0 :: l, a1, v'' ++ z) 1)
      by (apply tmpr_act; [exact Ha0 | lia]).
    assert (Hrep_v'' : tape_represents (Base :: (Base + a1) :: l) v''
                         (tape_move MoveR ((Base + a1) :: l) Base (v'' ++ z))).
    { destruct v'' as [| a2 v3]; simpl.
      - destruct z as [| z0 zt];
          [exists []; split; [reflexivity | apply is_blanks_nil]
          | inversion Hz; subst z0; exists zt; split; [reflexivity | assumption]].
      - exists z; split; [reflexivity | exact Hz]. }
    destruct (tmp_move_runs K MoveR ((Base + a1) :: l) Base (v'' ++ z) ltac:(lia))
      as [tm0 [Hrm0 Htm0]].
    assert (Hsw1_br : tmp_runs K
              (TMP_Seq (TMP_Act Base MoveL)
                       (TMP_Seq (TMP_Act (Base + a1) MoveR) (tmp_move K MoveR)))
              (0 :: l, a1, v'' ++ z)
              (tape_move MoveR ((Base + a1) :: l) Base (v'' ++ z)) (1 + (1 + tm0))).
    { eapply tmpr_seq; [apply (tmpr_act K Base MoveL (0 :: l) a1 (v'' ++ z) Ha1_K ltac:(lia)) |].
      cbn [tape_move]. eapply tmpr_seq; [apply (tmpr_act K (Base + a1) MoveR l 0 (Base :: v'' ++ z) ltac:(lia) ltac:(lia)) |].
      cbn [tape_move]. exact Hrm0. }
    destruct (tmp_switch_runs K Base 0
                (fun x => TMP_Seq (TMP_Act Base MoveL)
                                  (TMP_Seq (TMP_Act (Base + x) MoveR) (tmp_move K MoveR)))
                (0 :: l) a1 (v'' ++ z)
                (tape_move MoveR ((Base + a1) :: l) Base (v'' ++ z)) (1 + (1 + tm0))
                Ha1_K ltac:(lia) Hsw1_br)
      as [tsw1 [Hrsw1 Htsw1]].
    set (sh_body :=
          tmp_switch Base 0 (fun x =>
            TMP_Seq (TMP_Act Base MoveL)
                    (TMP_Seq (TMP_Act x MoveR) (tmp_move K MoveR)))).
    assert (Hsh : forall u L_acc tp0,
      (forall x, In x u -> 1 <= x /\ x < Base) ->
      tape_represents (Base :: L_acc) u tp0 ->
      exists tp1 t_s,
        tmp_runs K (TMP_While (fun h => negb (h =? 0)) sh_body) tp0 tp1 t_s /\
        tape_represents (Base :: rev u ++ L_acc) [] tp1 /\
        t_s <= 4 * K * (length u + 1)).
    { induction u as [| x u IH]; intros L_acc tp0 Hu Hrep0; simpl.
      - destruct Hrep0 as [z1 [-> Hz1]].
        exists (Base :: L_acc, 0, z1), 1.
        split; [apply tmpr_while_false; [lia | reflexivity] |].
        split; [exists z1; split; [reflexivity | exact Hz1] | lia].
      - destruct (Hu x (or_introl eq_refl)) as [Hx1 HxB].
        destruct Hrep0 as [z1 [-> Hz1]].
        destruct (tmp_move_runs K MoveR (x :: L_acc) Base (u ++ z1) ltac:(lia))
          as [tmx [Hrmx Htmx]].
        assert (Hbrx : tmp_runs K
                  (TMP_Seq (TMP_Act Base MoveL)
                           (TMP_Seq (TMP_Act x MoveR) (tmp_move K MoveR)))
                  (Base :: L_acc, x, u ++ z1)
                  (tape_move MoveR (x :: L_acc) Base (u ++ z1)) (1 + (1 + tmx))).
        { eapply tmpr_seq; [apply (tmpr_act K Base MoveL (Base :: L_acc) x (u ++ z1) ltac:(lia) ltac:(lia)) |].
          cbn [tape_move]. eapply tmpr_seq; [apply (tmpr_act K x MoveR L_acc Base (Base :: u ++ z1) ltac:(lia) ltac:(lia)) |].
          cbn [tape_move]. exact Hrmx. }
        destruct (tmp_switch_runs K Base 0
                    (fun x0 => TMP_Seq (TMP_Act Base MoveL)
                                       (TMP_Seq (TMP_Act x0 MoveR) (tmp_move K MoveR)))
                    (Base :: L_acc) x (u ++ z1)
                    (tape_move MoveR (x :: L_acc) Base (u ++ z1)) (1 + (1 + tmx))
                    ltac:(lia) ltac:(lia) Hbrx)
          as [tswx [Hrswx Htswx]].
        assert (Hrep_next : tape_represents (Base :: x :: L_acc) u
                              (tape_move MoveR (x :: L_acc) Base (u ++ z1))).
        { destruct u as [| x2 u2]; simpl.
          - destruct z1 as [| z10 z1t];
              [exists []; split; [reflexivity | apply is_blanks_nil]
              | inversion Hz1; subst z10; exists z1t; split; [reflexivity | assumption]].
          - exists z1; split; [reflexivity | exact Hz1]. }
        destruct (IH (x :: L_acc) _ (fun y Hy => Hu y (or_intror Hy)) Hrep_next)
          as [tp1 [ts2 [Hrs2 [Hrep1 Hts2]]]].
        exists tp1, (1 + tswx + ts2).
        split.
        + eapply tmpr_while_true; [lia | | exact Hrswx | exact Hrs2].
          replace (x =? 0) with false by (symmetry; apply Nat.eqb_neq; lia); reflexivity.
        + split; [rewrite <- app_assoc; simpl; exact Hrep1 | rewrite Nat.mul_succ_r; lia]. }
    destruct (Hsh v'' ((Base + a1) :: l) _ (fun y Hy => Hv' y (or_intror Hy)) Hrep_v'')
      as [tp_sh [t_sh [Hr_sh [[z2 [-> Hz2]] Ht_sh]]]].
    destruct (tmp_move_runs K MoveL (Base :: rev v'' ++ (Base + a1) :: l) 0 z2 ltac:(lia))
      as [tml1 [Hrml1 Html1]].
    simpl in Hrml1.
    assert (Hclr : tmp_runs K (TMP_Seq (tmp_move K MoveL) (TMP_Act 0 MoveL))
                     (Base :: rev v'' ++ (Base + a1) :: l, 0, z2)
                     (tape_move MoveL (rev v'' ++ (Base + a1) :: l) 0 (0 :: z2))
                     (tml1 + 1)).
    { eapply tmpr_seq; [exact Hrml1 | apply tmpr_act; lia]. }
    assert (Hback_ne : forall ur h0 r_tail tp0,
      (forall x, In x ur -> 1 <= x /\ x < Base) ->
      1 <= h0 < Base ->
      (forall x, In x r_tail -> 1 <= x /\ x < Base) ->
      tape_represents (ur ++ (Base + a1) :: l) (h0 :: r_tail) tp0 ->
      exists tp1 t_bk,
        tmp_runs K (TMP_While (fun h => h <? Base) (tmp_move K MoveL)) tp0 tp1 t_bk /\
        tape_represents l ((Base + a1) :: rev ur ++ h0 :: r_tail) tp1 /\
        t_bk <= 3 * K * (length ur + 2)).
    { induction ur as [| x ur IH]; intros h0 r_tail tp0 Hur Hh0 Hrt Hrep0; simpl.
      - assert (Hrt_K : forall y, In y (h0 :: r_tail) -> 1 <= y /\ y < K)
          by (intros y [<- | Hy]; [lia | destruct (Hrt y Hy); lia]).
        destruct (tmp_step_L_spec K (Base + a1) l (h0 :: r_tail) tp0 ltac:(lia) ltac:(lia) Hrt_K Hrep0)
          as [tp1 [tm [Hrm [Hrep1 Htm]]]].
        destruct tp0 as [[l0 hh0] rr0].
        destruct (tape_represents_head _ _ _ _ _ Hrep0) as [_ Ehh0]; simpl in Ehh0; subst hh0.
        destruct tp1 as [[l1 hh1] rr1].
        destruct (tape_represents_head _ _ _ _ _ Hrep1) as [_ Ehh1]; simpl in Ehh1; subst hh1.
        exists (l1, Base + a1, rr1), (1 + tm + 1).
        split.
        + eapply tmpr_while_true; [lia | apply Nat.ltb_lt; lia | exact Hrm |].
          apply tmpr_while_false; [lia | apply Nat.ltb_ge; lia].
        + split; [exact Hrep1 | lia].
      - destruct (Hur x (or_introl eq_refl)) as [Hx1 HxB].
        assert (Hrt_K : forall y, In y (h0 :: r_tail) -> 1 <= y /\ y < K)
          by (intros y [<- | Hy]; [lia | destruct (Hrt y Hy); lia]).
        destruct (tmp_step_L_spec K x (ur ++ (Base + a1) :: l) (h0 :: r_tail) tp0 ltac:(lia) ltac:(lia) Hrt_K Hrep0)
          as [tp1 [tm [Hrm [Hrep1 Htm]]]].
        assert (Hrt' : forall y, In y (h0 :: r_tail) -> 1 <= y /\ y < Base)
          by (intros y [<- | Hy]; [lia | exact (Hrt y Hy)]).
        destruct (IH x (h0 :: r_tail) tp1 (fun y Hy => Hur y (or_intror Hy)) (conj Hx1 HxB) Hrt' Hrep1)
          as [tp2 [tb2 [Hrb2 [Hrep2 Htb2]]]].
        destruct tp0 as [[l0 hh0] rr0].
        destruct (tape_represents_head _ _ _ _ _ Hrep0) as [_ Ehh0]; simpl in Ehh0; subst hh0.
        exists tp2, (1 + tm + tb2).
        split.
        + eapply tmpr_while_true; [lia | apply Nat.ltb_lt; lia | exact Hrm | exact Hrb2].
        + split; [rewrite <- app_assoc; simpl; exact Hrep2 | rewrite Nat.mul_succ_r; lia]. }
    assert (Hback_all : exists tp_bk t_bk,
      tmp_runs K (TMP_While (fun h => h <? Base) (tmp_move K MoveL))
        (tape_move MoveL (rev v'' ++ (Base + a1) :: l) 0 (0 :: z2)) tp_bk t_bk /\
      tape_represents l ((Base + a1) :: v'') tp_bk /\
      t_bk <= 3 * K * (length v'' + 2)).
    { assert (Hrv_bnd : forall x, In x (rev v'') -> 1 <= x /\ x < Base)
        by (intros x Hx; apply in_rev in Hx; exact (Hv' x (or_intror Hx))).
      destruct (rev v'') as [| w0 ur] eqn:Erv.
      - assert (Ev'' : v'' = [])
          by (rewrite <- (rev_involutive v''), Erv; reflexivity).
        subst v''; simpl.
        exists (l, Base + a1, 0 :: 0 :: z2), 1.
        split; [apply tmpr_while_false; [lia | apply Nat.ltb_ge; lia] |].
        split; [exists (0 :: 0 :: z2); simpl; split; [reflexivity | repeat apply is_blanks_cons0; exact Hz2] | lia].
      - destruct (Hrv_bnd w0 (or_introl eq_refl)) as [Hw0_1 Hw0_B].
        assert (Hrep_w0 : tape_represents (ur ++ (Base + a1) :: l) [w0]
                            (tape_move MoveL ((w0 :: ur) ++ (Base + a1) :: l) 0 (0 :: z2)))
          by (exists (0 :: 0 :: z2); simpl; split; [reflexivity | repeat apply is_blanks_cons0; exact Hz2]).
        destruct (Hback_ne ur w0 [] _ (fun y Hy => Hrv_bnd y (or_intror Hy))
                    (conj Hw0_1 Hw0_B) (fun y Hy => False_ind _ Hy) Hrep_w0)
          as [tp_bk [t_bk [Hr_bk [Hrep_bk Ht_bk]]]].
        assert (Eur : rev ur ++ [w0] = v'')
          by (change (rev ur ++ [w0]) with (rev (w0 :: ur)); rewrite <- Erv, rev_involutive; reflexivity).
        rewrite Eur in Hrep_bk.
        assert (Elu : S (length ur) = length v'')
          by (change (S (length ur)) with (length (w0 :: ur)); rewrite <- Erv, length_rev; reflexivity).
        exists tp_bk, t_bk; split; [exact Hr_bk | split; [exact Hrep_bk | lia]]. }
    destruct Hback_all as [tp_bk [t_bk [Hr_bk [[z3 [-> Hz3]] Ht_bk]]]].
    assert (Hunstar : tmp_runs K (TMP_Act (Base + a1 - Base) Stay)
                        (l, Base + a1, v'' ++ z3) (l, a1, v'' ++ z3) 1)
      by (replace (Base + a1 - Base) with a1 by lia; apply tmpr_act; lia).
    destruct (tmp_switch_runs K K 0 (fun x => TMP_Act (x - Base) Stay)
                l (Base + a1) (v'' ++ z3) (l, a1, v'' ++ z3) 1
                ltac:(lia) ltac:(lia) Hunstar)
      as [t_un [Hr_un Ht_un]].
    exists (l, a1, v'' ++ z3),
           (1 + (1 + (tsw1 + (t_sh + ((tml1 + 1) + (t_bk + t_un)))))).
    split.
    + eapply tmpr_seq; [exact Hact0 |].
      apply tmpr_if_false; [exact Ha1_K | lia |].
      eapply tmpr_seq; [exact Hrsw1 |].
      eapply tmpr_seq; [exact Hr_sh |].
      eapply tmpr_seq; [exact Hclr |].
      eapply tmpr_seq; [exact Hr_bk | exact Hr_un].
    + split.
      * exists z3; simpl; split; [reflexivity | exact Hz3].
      * cbn [length]; replace (S (length v'') + 4) with (length v'' + 5) by lia.
        rewrite !Nat.mul_add_distr_l in Ht_sh, Ht_bk |- *.
        rewrite <- !Nat.mul_assoc in Ht_sh, Ht_bk |- *.
        set (KV := K * length v'') in *; lia.
Qed.

(** Derived left-stack primitives push_left_1 and pop_left_1: *)
Definition push_left_1 (K Base s : nat) : TMProg :=
  TMP_Seq (push_head_1 K Base s) (tmp_move K MoveR).

Definition pop_left_1 (K Base : nat) : TMProg :=
  TMP_Seq (tmp_move K MoveL) (drop_head_1 K Base).

Lemma push_left_1_wf : forall K Base s,
  K = 2 * Base -> 1 <= s < Base ->
  tmp_wf_b K (push_left_1 K Base s) = true.
Proof.
  intros K Base s HK Hs; unfold push_left_1; cbn [tmp_wf_b].
  apply andb_true_intro; split; [exact (push_head_1_wf K Base s HK Hs) | apply tmp_move_wf].
Qed.

Lemma pop_left_1_wf : forall K Base,
  K = 2 * Base -> 1 <= Base ->
  tmp_wf_b K (pop_left_1 K Base) = true.
Proof.
  intros K Base HK HB; unfold pop_left_1; cbn [tmp_wf_b].
  apply andb_true_intro; split; [apply tmp_move_wf | exact (drop_head_1_wf K Base HK HB)].
Qed.

Lemma push_left_1_spec : forall K Base s l v tp,
  K = 2 * Base ->
  1 <= s < Base ->
  (forall x, In x v -> 1 <= x /\ x < Base) ->
  tape_represents l v tp ->
  exists tp' t,
    tmp_runs K (push_left_1 K Base s) tp tp' t /\
    tape_represents (s :: l) v tp' /\
    t <= 10 * K * (length v + 4).
Proof.
  intros K Base s l v tp HK Hs Hv Hrep.
  destruct (push_head_1_spec K Base s l v tp HK Hs Hv Hrep)
    as [tp1 [t1 [Hr1 [Hrep1 Ht1]]]].
  destruct (tmp_step_R_spec K s l v tp1 ltac:(lia) Hrep1)
    as [tp2 [t2 [Hr2 [Hrep2 Ht2]]]].
  exists tp2, (t1 + t2).
  split; [eapply tmpr_seq; [exact Hr1 | exact Hr2] |].
  split; [exact Hrep2 | rewrite !Nat.mul_add_distr_l, <- !Nat.mul_assoc in Ht1 |- *; set (KV := K * length v) in *; lia].
Qed.

Lemma pop_left_1_spec : forall K Base s l v tp,
  K = 2 * Base ->
  1 <= s < Base ->
  (forall x, In x v -> 1 <= x /\ x < Base) ->
  tape_represents (s :: l) v tp ->
  exists tp' t,
    tmp_runs K (pop_left_1 K Base) tp tp' t /\
    tape_represents l v tp' /\
    t <= 14 * K * (length v + 4).
Proof.
  intros K Base s l v tp HK Hs Hv Hrep.
  assert (HvK : forall x, In x v -> 1 <= x /\ x < K)
    by (intros x Hx; destruct (Hv x Hx); lia).
  destruct (tmp_step_L_spec K s l v tp ltac:(lia) ltac:(lia) HvK Hrep)
    as [tp1 [t1 [Hr1 [Hrep1 Ht1]]]].
  destruct (drop_head_1_spec K Base s l v tp1 HK ltac:(lia) ltac:(lia) Hv Hrep1)
    as [tp2 [t2 [Hr2 [Hrep2 Ht2]]]].
  exists tp2, (t1 + t2).
  split; [eapply tmpr_seq; [exact Hr1 | exact Hr2] |].
  split; [exact Hrep2 | rewrite !Nat.mul_add_distr_l, <- !Nat.mul_assoc in Ht2 |- *; set (KV := K * length v) in *; lia].
Qed.

(** 4B. Small-Step Continuation Machine, Polish Prefix Single-Tape Compiler,
        and Bidirectional Turing <-> WhileLanguage Equivalences *)

Definition tmp_runs_le (K : nat) (P : TMProg) (tp tp' : Tape) (B : nat) : Prop :=
  exists t, tmp_runs K P tp tp' t /\ t <= B.

Lemma tmp_runs_le_weaken : forall K P tp tp' B1 B2,
  B1 <= B2 -> tmp_runs_le K P tp tp' B1 -> tmp_runs_le K P tp tp' B2.
Proof.
  intros K P tp tp' B1 B2 Hle [t [Hr Ht]]; exists t; split; [exact Hr | lia].
Qed.

Lemma tmp_runs_le_seq : forall K A B tp1 tp2 tp3 B1 B2,
  tmp_runs_le K A tp1 tp2 B1 ->
  tmp_runs_le K B tp2 tp3 B2 ->
  tmp_runs_le K (TMP_Seq A B) tp1 tp3 (B1 + B2).
Proof.
  intros K A B tp1 tp2 tp3 B1 B2 [t1 [Hr1 Ht1]] [t2 [Hr2 Ht2]].
  exists (t1 + t2); split; [eapply tmpr_seq; [exact Hr1 | exact Hr2] | lia].
Qed.

Lemma tmp_runs_le_if_true : forall K a0 A B l h r tp' B1,
  h < K -> h = a0 ->
  tmp_runs_le K A (l, h, r) tp' B1 ->
  tmp_runs_le K (TMP_If a0 A B) (l, h, r) tp' (1 + B1).
Proof.
  intros K a0 A B l h r tp' B1 Hh Heq [t [Hr Ht]].
  exists (1 + t); split; [apply tmpr_if_true; [exact Hh | exact Heq | exact Hr] | lia].
Qed.

Lemma tmp_runs_le_if_false : forall K a0 A B l h r tp' B1,
  h < K -> h <> a0 ->
  tmp_runs_le K B (l, h, r) tp' B1 ->
  tmp_runs_le K (TMP_If a0 A B) (l, h, r) tp' (1 + B1).
Proof.
  intros K a0 A B l h r tp' B1 Hh Hne [t [Hr Ht]].
  exists (1 + t); split; [apply tmpr_if_false; [exact Hh | exact Hne | exact Hr] | lia].
Qed.

Lemma tmp_runs_le_switch : forall K n off br l h r tp' B1,
  h < K -> off <= h < off + n ->
  tmp_runs_le K (br h) (l, h, r) tp' B1 ->
  tmp_runs_le K (tmp_switch n off br) (l, h, r) tp' (B1 + n + 1).
Proof.
  intros K n off br l h r tp' B1 Hh Hr [t [Hrun Ht]].
  destruct (tmp_switch_runs K n off br l h r tp' t Hh Hr Hrun) as [ts [Hrs Hts]].
  exists ts; split; [exact Hrs | lia].
Qed.

(** Program equality, subprogram table, and Quote size bound: *)
Fixpoint prog_eqb (p q : prog) : bool :=
  match p, q with
  | Id, Id => true
  | Hd, Hd => true
  | Tl, Tl => true
  | Quote d1, Quote d2 => data_eqb d1 d2
  | Fork p1 p2, Fork q1 q2 => prog_eqb p1 q1 && prog_eqb p2 q2
  | Seq p1 p2, Seq q1 q2 => prog_eqb p1 q1 && prog_eqb p2 q2
  | While p1, While q1 => prog_eqb p1 q1
  | _, _ => false
  end.

Lemma prog_eqb_eq : forall p q, prog_eqb p q = true <-> p = q.
Proof.
  induction p as [| | | d1 | p1 IH1 p2 IH2 | p1 IH1 p2 IH2 | p1 IH1];
    intros [| | | d2 | q1 q2 | q1 q2 | q1]; simpl;
    try (split; [discriminate | discriminate]);
    try (split; [reflexivity | reflexivity]).
  - rewrite data_eqb_eq. split; [intros ->; reflexivity | intro E; injection E as ->; reflexivity].
  - rewrite andb_true_iff, IH1, IH2.
    split; [intros [-> ->]; reflexivity | intro E; injection E as -> ->; split; reflexivity].
  - rewrite andb_true_iff, IH1, IH2.
    split; [intros [-> ->]; reflexivity | intro E; injection E as -> ->; split; reflexivity].
  - rewrite IH1. split; [intros ->; reflexivity | intro E; injection E as ->; reflexivity].
Qed.

Fixpoint subprogs (p : prog) : list prog :=
  p :: match p with
       | Id | Hd | Tl | Quote _ => []
       | Fork p1 p2 | Seq p1 p2 => subprogs p1 ++ subprogs p2
       | While p1 => subprogs p1
       end.

Lemma subprogs_self : forall p, In p (subprogs p).
Proof. intro p; destruct p; simpl; left; reflexivity. Qed.

Lemma subprogs_closed : forall p0 p,
  In p (subprogs p0) ->
  match p with
  | Id | Hd | Tl | Quote _ => In p (subprogs p0)
  | Fork p1 p2 | Seq p1 p2 => In p1 (subprogs p0) /\ In p2 (subprogs p0)
  | While p1 => In p1 (subprogs p0)
  end.
Proof.
  induction p0 as [| | | d0 | a1 IHa1 a2 IHa2 | a1 IHa1 a2 IHa2 | a1 IHa1];
    intros p Hp; simpl in Hp.
  - destruct Hp as [<- | []]; simpl; left; reflexivity.
  - destruct Hp as [<- | []]; simpl; left; reflexivity.
  - destruct Hp as [<- | []]; simpl; left; reflexivity.
  - destruct Hp as [<- | []]; simpl; left; reflexivity.
  - destruct Hp as [<- | Hp].
    + simpl; split; right; apply in_or_app;
        [left; apply subprogs_self | right; apply subprogs_self].
    + apply in_app_or in Hp as [Hp | Hp].
      * pose proof (IHa1 p Hp) as Hc; destruct p; simpl in *;
          try (right; apply in_or_app; left; exact Hc);
          destruct Hc as [H1 H2]; split; right; apply in_or_app; left; assumption.
      * pose proof (IHa2 p Hp) as Hc; destruct p; simpl in *;
          try (right; apply in_or_app; right; exact Hc);
          destruct Hc as [H1 H2]; split; right; apply in_or_app; right; assumption.
  - destruct Hp as [<- | Hp].
    + simpl; split; right; apply in_or_app;
        [left; apply subprogs_self | right; apply subprogs_self].
    + apply in_app_or in Hp as [Hp | Hp].
      * pose proof (IHa1 p Hp) as Hc; destruct p; simpl in *;
          try (right; apply in_or_app; left; exact Hc);
          destruct Hc as [H1 H2]; split; right; apply in_or_app; left; assumption.
      * pose proof (IHa2 p Hp) as Hc; destruct p; simpl in *;
          try (right; apply in_or_app; right; exact Hc);
          destruct Hc as [H1 H2]; split; right; apply in_or_app; right; assumption.
  - destruct Hp as [<- | Hp].
    + simpl; right; apply subprogs_self.
    + pose proof (IHa1 p Hp) as Hc; destruct p; simpl in *;
        try (right; exact Hc);
        destruct Hc as [H1 H2]; split; right; assumption.
Qed.

Fixpoint find_prog (subs : list prog) (p : prog) : nat :=
  match subs with
  | [] => 0
  | q :: rest => if prog_eqb p q then 0 else S (find_prog rest p)
  end.

Lemma find_prog_spec : forall subs p,
  In p subs ->
  find_prog subs p < length subs /\ nth (find_prog subs p) subs Id = p.
Proof.
  induction subs as [| q rest IH]; intros p Hp; simpl in *; [destruct Hp |].
  destruct (prog_eqb p q) eqn:E.
  - apply prog_eqb_eq in E as ->. split; [lia | reflexivity].
  - destruct Hp as [-> | Hp].
    + exfalso; assert (Et : prog_eqb p p = true) by (apply prog_eqb_eq; reflexivity); congruence.
    + destruct (IH p Hp) as [Hlt Hnth]; split; [lia | exact Hnth].
Qed.

Lemma find_prog_head : forall p0, find_prog (subprogs p0) p0 = 0.
Proof.
  intro p0; assert (Et : prog_eqb p0 p0 = true) by (apply prog_eqb_eq; reflexivity).
  destruct p0; cbn [subprogs find_prog]; rewrite Et; reflexivity.
Qed.

Fixpoint max_quote_sz (subs : list prog) : nat :=
  match subs with
  | [] => 5
  | Quote d :: rest => Nat.max (sz d) (max_quote_sz rest)
  | _ :: rest => max_quote_sz rest
  end.

Lemma max_quote_sz_ge5 : forall subs, 5 <= max_quote_sz subs.
Proof.
  induction subs as [| [| | | d | | | ] rest IH]; simpl; lia.
Qed.

Lemma max_quote_sz_spec : forall subs d,
  In (Quote d) subs -> sz d <= max_quote_sz subs.
Proof.
  induction subs as [| q rest IH]; intros d Hin; simpl in Hin; [destruct Hin |].
  destruct Hin as [-> | Hin]; simpl; [lia |].
  pose proof (IH d Hin); destruct q; simpl; lia.
Qed.

(** Small-step continuation machine for WhileLanguage: *)
Inductive Frame : Type :=
  | Fr_Seq   : prog -> Frame
  | Fr_Fork1 : prog -> data -> Frame
  | Fr_Fork2 : data -> Frame.

Inductive MachState : Type :=
  | MS_Eval : prog -> list Frame -> data -> MachState
  | MS_Ret  : list Frame -> data -> MachState.

Definition ms_stack (st : MachState) : list Frame :=
  match st with
  | MS_Eval _ k _ => k
  | MS_Ret k _ => k
  end.

Definition ms_curr_sz (st : MachState) : nat :=
  match st with
  | MS_Eval _ _ x => sz x
  | MS_Ret _ v => sz v
  end.

Definition frame_wf (subs : list prog) (f : Frame) : Prop :=
  match f with
  | Fr_Seq p => In p subs
  | Fr_Fork1 p _ => In p subs
  | Fr_Fork2 _ => 1 <= length subs
  end.

Definition ms_wf (subs : list prog) (st : MachState) : Prop :=
  1 <= length subs /\
  Forall (frame_wf subs) (ms_stack st) /\
  match st with
  | MS_Eval p _ _ => In p subs
  | MS_Ret _ _ => 1 <= length subs
  end.

Definition ms_step (st : MachState) : option MachState :=
  match st with
  | MS_Eval Id k x => Some (MS_Ret k x)
  | MS_Eval Hd k x => Some (MS_Ret k (hd x))
  | MS_Eval Tl k x => Some (MS_Ret k (tl x))
  | MS_Eval (Quote d) k _ => Some (MS_Ret k d)
  | MS_Eval (Seq p1 p2) k x => Some (MS_Eval p1 (Fr_Seq p2 :: k) x)
  | MS_Eval (Fork p1 p2) k x => Some (MS_Eval p1 (Fr_Fork1 p2 x :: k) x)
  | MS_Eval (While p1) k x =>
      if data_eqb (hd x) L then Some (MS_Ret k x)
      else Some (MS_Eval p1 (Fr_Seq (While p1) :: k) x)
  | MS_Ret [] _ => None
  | MS_Ret (Fr_Seq p2 :: k) y => Some (MS_Eval p2 k y)
  | MS_Ret (Fr_Fork1 p2 x :: k) y => Some (MS_Eval p2 (Fr_Fork2 y :: k) x)
  | MS_Ret (Fr_Fork2 y :: k) z => Some (MS_Ret k (N y z))
  end.

Lemma ms_step_wf : forall p0 st st',
  ms_wf (subprogs p0) st ->
  ms_step st = Some st' ->
  ms_wf (subprogs p0) st'.
Proof.
  intros p0 st st' [Hlen [Hstk Hcur]] Est.
  destruct st as [[| | | d | p1 p2 | p1 p2 | p1] k x | [| [p2 | p2 x | y] k] v];
    simpl in *; try discriminate.
  - injection Est as <-; simpl; repeat split; assumption.
  - injection Est as <-; simpl; repeat split; assumption.
  - injection Est as <-; simpl; repeat split; assumption.
  - injection Est as <-; simpl; repeat split; assumption.
  - injection Est as <-; simpl.
    destruct (subprogs_closed p0 (Fork p1 p2) Hcur) as [H1 H2].
    repeat split; [exact Hlen | constructor; [exact H2 | exact Hstk] | exact H1].
  - injection Est as <-; simpl.
    destruct (subprogs_closed p0 (Seq p1 p2) Hcur) as [H1 H2].
    repeat split; [exact Hlen | constructor; [exact H2 | exact Hstk] | exact H1].
  - destruct (data_eqb (hd x) L).
    + injection Est as <-; simpl; repeat split; assumption.
    + injection Est as <-; simpl.
      pose proof (subprogs_closed p0 (While p1) Hcur) as H1.
      repeat split; [exact Hlen | constructor; [exact Hcur | exact Hstk] | exact H1].
  - injection Est as <-; inversion Hstk; subst; simpl; repeat split; assumption.
  - injection Est as <-; inversion Hstk; subst; simpl.
    repeat split; [exact Hlen | constructor; [exact Hlen | assumption] | assumption].
  - injection Est as <-; inversion Hstk; subst; simpl; repeat split; assumption.
Qed.

(** Bounded small-step traces and simulation of runs_bitcost: *)
Inductive ms_bsteps (B : nat) : nat -> MachState -> MachState -> Prop :=
  | msbs_0 : forall st,
      ms_curr_sz st <= B ->
      ms_bsteps B 0 st st
  | msbs_S : forall n st1 st2 st3,
      ms_curr_sz st1 <= B ->
      ms_step st1 = Some st2 ->
      ms_bsteps B n st2 st3 ->
      ms_bsteps B (S n) st1 st3.

Lemma ms_bsteps_mono : forall B1 B2 n st1 st2,
  B1 <= B2 -> ms_bsteps B1 n st1 st2 -> ms_bsteps B2 n st1 st2.
Proof.
  intros B1 B2 n st1 st2 Hle H.
  induction H; [apply msbs_0; lia | eapply msbs_S; [lia | eassumption | exact IHms_bsteps]].
Qed.

Lemma ms_bsteps_trans : forall B n1 n2 st1 st2 st3,
  ms_bsteps B n1 st1 st2 ->
  ms_bsteps B n2 st2 st3 ->
  ms_bsteps B (n1 + n2) st1 st3.
Proof.
  intros B n1 n2 st1 st2 st3 H1 H2.
  induction H1; simpl; [exact H2 | eapply msbs_S; [exact H | exact H0 | exact (IHms_bsteps H2)]].
Qed.

Lemma ms_eval_runs_bc : forall p x y tb,
  runs_bitcost p x y tb ->
  forall B0 k,
    sz x <= B0 ->
    exists n,
      ms_bsteps (B0 + tb) n (MS_Eval p k x) (MS_Ret k y) /\
      1 <= n <= 3 * tb.
Proof.
  intros p x y tb Hrb.
  induction Hrb; intros B0 k Hx.
  - exists 1; split; [eapply msbs_S; [simpl; lia | reflexivity | apply msbs_0; simpl; lia] | lia].
  - pose proof (sz_hd_le x); exists 1; split;
      [eapply msbs_S; [simpl; lia | reflexivity | apply msbs_0; simpl; lia] | lia].
  - pose proof (sz_tl_le x); exists 1; split;
      [eapply msbs_S; [simpl; lia | reflexivity | apply msbs_0; simpl; lia] | lia].
  - exists 1; split; [eapply msbs_S; [simpl; lia | reflexivity | apply msbs_0; simpl; lia] | lia].
  - destruct (IHHrb1 B0 (Fr_Fork1 q x :: k) Hx) as [n1 [Hs1 Hn1]].
    destruct (IHHrb2 B0 (Fr_Fork2 y :: k) Hx) as [n2 [Hs2 Hn2]].
    set (B := B0 + (1 + sz y + sz z + s + t)).
    pose proof (ms_bsteps_mono (B0 + s) B _ _ _ ltac:(unfold B; lia) Hs1) as Hs1'.
    pose proof (ms_bsteps_mono (B0 + t) B _ _ _ ltac:(unfold B; lia) Hs2) as Hs2'.
    pose proof (bitcost_bounds_output_size _ _ _ _ Hrb1) as Hy_sz.
    pose proof (bitcost_bounds_output_size _ _ _ _ Hrb2) as Hz_sz.
    pose proof (sz_pos y); pose proof (sz_pos z).
    assert (Hmid : ms_bsteps B (S (n2 + 1)) (MS_Ret (Fr_Fork1 q x :: k) y) (MS_Ret k (N y z))).
    { eapply msbs_S; [simpl; unfold B; lia | reflexivity |].
      eapply ms_bsteps_trans; [exact Hs2' |].
      eapply msbs_S; [simpl; unfold B; lia | reflexivity | apply msbs_0; simpl; unfold B; lia]. }
    exists (S (n1 + S (n2 + 1))).
    split; [| lia].
    eapply msbs_S; [simpl; unfold B; lia | reflexivity |].
    eapply ms_bsteps_trans; [exact Hs1' | exact Hmid].
  - destruct (IHHrb1 B0 (Fr_Seq q :: k) Hx) as [n1 [Hs1 Hn1]].
    pose proof (bitcost_bounds_output_size _ _ _ _ Hrb1) as Hy_sz.
    destruct (IHHrb2 (B0 + s) k ltac:(lia)) as [n2 [Hs2 Hn2]].
    set (B := B0 + (1 + s + t)).
    pose proof (ms_bsteps_mono (B0 + s) B _ _ _ ltac:(unfold B; lia) Hs1) as Hs1'.
    pose proof (ms_bsteps_mono (B0 + s + t) B _ _ _ ltac:(unfold B; lia) Hs2) as Hs2'.
    exists (S (n1 + S n2)).
    split; [| lia].
    eapply msbs_S; [simpl; unfold B; lia | reflexivity |].
    eapply ms_bsteps_trans; [exact Hs1' |].
    eapply msbs_S; [simpl; unfold B; lia | reflexivity | exact Hs2'].
  - exists 1; split; [| lia].
    eapply msbs_S; [simpl; lia | | apply msbs_0; simpl; lia].
    simpl; rewrite H; simpl; reflexivity.
  - destruct (IHHrb1 B0 (Fr_Seq (While p) :: k) Hx) as [n1 [Hs1 Hn1]].
    pose proof (bitcost_bounds_output_size _ _ _ _ Hrb1) as Hy_sz.
    destruct (IHHrb2 (B0 + s) k ltac:(lia)) as [n2 [Hs2 Hn2]].
    set (B := B0 + (1 + s + t)).
    pose proof (ms_bsteps_mono (B0 + s) B _ _ _ ltac:(unfold B; lia) Hs1) as Hs1'.
    pose proof (ms_bsteps_mono (B0 + s + t) B _ _ _ ltac:(unfold B; lia) Hs2) as Hs2'.
    exists (S (n1 + S n2)).
    split; [| lia].
    eapply msbs_S; [simpl; unfold B; lia | |].
    + simpl. destruct (data_eqb (hd x) L) eqn:Ed;
        [apply data_eqb_eq in Ed; contradiction | reflexivity].
    + eapply ms_bsteps_trans; [exact Hs1' |].
      eapply msbs_S; [simpl; unfold B; lia | reflexivity | exact Hs2'].
Qed.

(** Backward soundness of ms_step: *)
Inductive stack_exec : list Frame -> data -> data -> Prop :=
  | se_nil : forall v,
      stack_exec [] v v
  | se_seq : forall p k v w out,
      exec p v w -> stack_exec k w out ->
      stack_exec (Fr_Seq p :: k) v out
  | se_fork1 : forall p x k y z out,
      exec p x z -> stack_exec k (N y z) out ->
      stack_exec (Fr_Fork1 p x :: k) y out
  | se_fork2 : forall y k z out,
      stack_exec k (N y z) out ->
      stack_exec (Fr_Fork2 y :: k) z out.

Definition ms_denotes (st : MachState) (out : data) : Prop :=
  match st with
  | MS_Ret k v => stack_exec k v out
  | MS_Eval p k x => exists v, exec p x v /\ stack_exec k v out
  end.

Lemma ms_sound_step : forall st st' out,
  ms_step st = Some st' ->
  ms_denotes st' out ->
  ms_denotes st out.
Proof.
  intros st st' out Est Hden.
  destruct st as [[| | | d | p1 p2 | p1 p2 | p1] k x | [| [p2 | p2 x | y] k] v];
    simpl in Est; try discriminate.
  - injection Est as <-; simpl in *; exists x; split; [apply ex_id | exact Hden].
  - injection Est as <-; simpl in *; exists (hd x); split; [apply ex_hd | exact Hden].
  - injection Est as <-; simpl in *; exists (tl x); split; [apply ex_tl | exact Hden].
  - injection Est as <-; simpl in *; exists d; split; [apply ex_quote | exact Hden].
  - injection Est as <-; simpl in *.
    destruct Hden as [y [Hy Hse]].
    inversion Hse as [| | ? ? ? ? z ? Hz Hk |]; subst.
    exists (N y z); split; [apply ex_fork; [exact Hy | exact Hz] | exact Hk].
  - injection Est as <-; simpl in *.
    destruct Hden as [y [Hy Hse]].
    inversion Hse as [| ? ? ? z ? Hz Hk | |]; subst.
    exists z; split; [eapply ex_seq; [exact Hy | exact Hz] | exact Hk].
  - destruct (data_eqb (hd x) L) eqn:Ed.
    + injection Est as <-; simpl in *.
      apply data_eqb_eq in Ed.
      exists x; split; [apply ex_stop; exact Ed | exact Hden].
    + injection Est as <-; simpl in *.
      assert (Hne : hd x <> L)
        by (intros E; rewrite E in Ed; simpl in Ed; discriminate).
      destruct Hden as [y [Hy Hse]].
      inversion Hse as [| ? ? ? z ? Hz Hk | |]; subst.
      exists z; split; [eapply ex_loop; [exact Hne | exact Hy | exact Hz] | exact Hk].
  - injection Est as <-; simpl in *.
    destruct Hden as [w [Hw Hk]].
    eapply se_seq; [exact Hw | exact Hk].
  - injection Est as <-; simpl in *.
    destruct Hden as [z [Hz Hse]].
    inversion Hse; subst.
    eapply se_fork1; [exact Hz | assumption].
  - injection Est as <-; simpl in *.
    apply se_fork2; exact Hden.
Qed.

(** Polish prefix encoding of binary trees and continuation stacks: *)
Fixpoint pre_data (d : data) : list nat :=
  match d with
  | L => [3]
  | N a b => 4 :: pre_data a ++ pre_data b
  end.

Lemma pre_data_len : forall d, length (pre_data d) = sz d.
Proof.
  induction d as [| a IHa b IHb]; simpl; [reflexivity | rewrite length_app; lia].
Qed.

Lemma pre_data_syms : forall d x, In x (pre_data d) -> x = 3 \/ x = 4.
Proof.
  induction d as [| a IHa b IHb]; intros x Hx; simpl in Hx.
  - destruct Hx as [<- | []]; left; reflexivity.
  - destruct Hx as [<- | Hx]; [right; reflexivity |].
    apply in_app_or in Hx as [Hx | Hx]; [exact (IHa x Hx) | exact (IHb x Hx)].
Qed.

Lemma pre_data_nonempty : forall d, pre_data d <> [].
Proof. destruct d; simpl; discriminate. Qed.

Lemma pre_data_prefix_inj : forall d1 d2 r1 r2,
  pre_data d1 ++ r1 = pre_data d2 ++ r2 ->
  d1 = d2 /\ r1 = r2.
Proof.
  induction d1 as [| a1 IHa1 b1 IHb1]; intros [| a2 b2] r1 r2 E; simpl in E;
    try discriminate.
  - injection E as ->; split; reflexivity.
  - injection E as E.
    repeat (rewrite <- app_assoc in E).
    destruct (IHa1 a2 (pre_data b1 ++ r1) (pre_data b2 ++ r2) E) as [<- E'].
    destruct (IHb1 b2 r1 r2 E') as [<- ->].
    split; reflexivity.
Qed.

Lemma pre_data_inj : forall d1 d2, pre_data d1 = pre_data d2 -> d1 = d2.
Proof.
  intros d1 d2 E.
  rewrite <- (app_nil_r (pre_data d1)), <- (app_nil_r (pre_data d2)) in E.
  exact (proj1 (pre_data_prefix_inj d1 d2 [] [] E)).
Qed.

Definition marked_pre (d : data) : list nat :=
  map (fun s => if s =? 3 then 10 else 11) (pre_data d).

Lemma marked_pre_len : forall d, length (marked_pre d) = sz d.
Proof.
  intro d; unfold marked_pre; rewrite length_map; apply pre_data_len.
Qed.

Lemma marked_pre_syms : forall d x, In x (marked_pre d) -> x = 10 \/ x = 11.
Proof.
  intros d x Hx; unfold marked_pre in Hx.
  apply in_map_iff in Hx as [s [<- Hs]].
  destruct (s =? 3); [left; reflexivity | right; reflexivity].
Qed.

(** Generic scan and word macros over tape_represents: *)
Definition push_R_pred (K : nat) (pred : nat -> bool) : TMProg :=
  TMP_While pred (tmp_move K MoveR).

Lemma push_R_pred_wf : forall K pred, tmp_wf_b K (push_R_pred K pred) = true.
Proof. intros; unfold push_R_pred; solve_tmp_wf. Qed.

Lemma push_R_pred_spec : forall K pred u rest l tp,
  4 <= K ->
  (forall x, In x u -> 1 <= x /\ x < K /\ pred x = true) ->
  (forall x, In x rest -> 1 <= x /\ x < K) ->
  pred (List.hd 0 rest) = false ->
  tape_represents l (u ++ rest) tp ->
  exists tp',
    tmp_runs_le K (push_R_pred K pred) tp tp' (2 * K * (length u + 1)) /\
    tape_represents (rev u ++ l) rest tp'.
Proof.
  intros K pred u; induction u as [| a u IH]; intros rest l tp HK Hu Hrest Hhd Hrep;
    cbn [app rev length map Nat.add] in *.
  - destruct rest as [| b rest'].
    + destruct Hrep as [z [-> Hz]]; simpl in Hhd.
      exists (l, 0, z); split.
      * exists 1; split; [apply tmpr_while_false; [lia | exact Hhd] | lia].
      * exists z; split; [reflexivity | exact Hz].
    + destruct (Hrest b (or_introl eq_refl)) as [_ HbK].
      destruct Hrep as [z [-> Hz]]; simpl in Hhd.
      exists (l, b, rest' ++ z); split.
      * exists 1; split; [apply tmpr_while_false; [exact HbK | exact Hhd] | lia].
      * exists z; split; [reflexivity | exact Hz].
  - destruct (Hu a (or_introl eq_refl)) as [Ha1 [HaK Hap]].
    destruct tp as [[l0 h0] r0].
    destruct (tape_represents_head _ _ _ _ _ Hrep) as [_ Eh0]; simpl in Eh0; subst h0.
    destruct (tmp_step_R_spec K a l (u ++ rest) (l0, a, r0) HaK Hrep)
      as [tp1 [t1 [Hr1 [Hrep1 Ht1]]]].
    destruct (IH rest (a :: l) tp1 HK (fun x Hx => Hu x (or_intror Hx)) Hrest Hhd Hrep1)
      as [tp2 [[t2 [Hr2 Ht2]] Hrep2]].
    exists tp2; split.
    + exists (1 + t1 + t2); split.
      * eapply tmpr_while_true; [exact HaK | exact Hap | exact Hr1 | exact Hr2].
      * rewrite Nat.mul_succ_r; lia.
    + rewrite <- app_assoc; simpl; exact Hrep2.
Qed.

Definition pull_L_pred (K : nat) (pred : nat -> bool) : TMProg :=
  TMP_Seq (tmp_move K MoveL) (TMP_While pred (tmp_move K MoveL)).

Lemma pull_L_pred_wf : forall K pred, tmp_wf_b K (pull_L_pred K pred) = true.
Proof. intros; unfold pull_L_pred; solve_tmp_wf. Qed.

Lemma pull_L_pred_spec : forall K pred u s l' v tp,
  4 <= K ->
  1 <= s < K ->
  pred s = false ->
  (forall x, In x u -> 1 <= x /\ x < K /\ pred x = true) ->
  (forall x, In x v -> 1 <= x /\ x < K) ->
  tape_represents (u ++ s :: l') v tp ->
  exists tp',
    tmp_runs_le K (pull_L_pred K pred) tp tp' (2 * K * (length u + 3)) /\
    tape_represents l' (s :: rev u ++ v) tp'.
Proof.
  intros K pred u s l' v tp HK Hs Hps Hu Hv Hrep.
  assert (Hloop : forall ur h0 r_tail tp0,
    (forall x, In x ur -> 1 <= x /\ x < K /\ pred x = true) ->
    1 <= h0 < K -> pred h0 = true ->
    (forall x, In x r_tail -> 1 <= x /\ x < K) ->
    tape_represents (ur ++ s :: l') (h0 :: r_tail) tp0 ->
    exists tp1,
      tmp_runs_le K (TMP_While pred (tmp_move K MoveL)) tp0 tp1 (2 * K * (length ur + 2)) /\
      tape_represents l' (s :: rev ur ++ h0 :: r_tail) tp1).
  { induction ur as [| x ur IH]; intros h0 r_tail tp0 Hur Hh0 Hph0 Hrt Hrep0;
      cbn [app rev length map Nat.add] in *.
    - assert (Hrt' : forall y, In y (h0 :: r_tail) -> 1 <= y /\ y < K)
        by (intros y [<- | Hy]; [lia | exact (Hrt y Hy)]).
      destruct (tmp_step_L_spec K s l' (h0 :: r_tail) tp0 ltac:(lia) ltac:(lia) Hrt' Hrep0)
        as [tp1 [tm [Hrm [Hrep1 Htm]]]].
      destruct tp0 as [[l0 hh0] rr0].
      destruct (tape_represents_head _ _ _ _ _ Hrep0) as [_ Ehh0]; simpl in Ehh0; subst hh0.
      destruct tp1 as [[l1 hh1] rr1].
      destruct (tape_represents_head _ _ _ _ _ Hrep1) as [_ Ehh1]; simpl in Ehh1; subst hh1.
      exists (l1, s, rr1); split.
      + exists (1 + tm + 1); split.
        * eapply tmpr_while_true; [lia | exact Hph0 | exact Hrm |].
          apply tmpr_while_false; [lia | exact Hps].
        * lia.
      + exact Hrep1.
    - destruct (Hur x (or_introl eq_refl)) as [Hx1 [HxK Hpx]].
      assert (Hrt' : forall y, In y (h0 :: r_tail) -> 1 <= y /\ y < K)
        by (intros y [<- | Hy]; [lia | exact (Hrt y Hy)]).
      destruct (tmp_step_L_spec K x (ur ++ s :: l') (h0 :: r_tail) tp0 ltac:(lia) HxK Hrt' Hrep0)
        as [tp1 [tm [Hrm [Hrep1 Htm]]]].
      destruct (IH x (h0 :: r_tail) tp1 (fun y Hy => Hur y (or_intror Hy))
                  (conj Hx1 HxK) Hpx Hrt' Hrep1)
        as [tp2 [[tb2 [Hrb2 Htb2]] Hrep2]].
      destruct tp0 as [[l0 hh0] rr0].
      destruct (tape_represents_head _ _ _ _ _ Hrep0) as [_ Ehh0]; simpl in Ehh0; subst hh0.
      exists tp2; split.
      + exists (1 + tm + tb2); split.
        * eapply tmpr_while_true; [lia | exact Hph0 | exact Hrm | exact Hrb2].
        * rewrite Nat.mul_succ_r; lia.
      + rewrite <- app_assoc; simpl; exact Hrep2. }
  destruct u as [| a u']; cbn [app rev length map Nat.add] in *.
  - destruct (tmp_step_L_spec K s l' v tp ltac:(lia) ltac:(lia) Hv Hrep)
      as [tp1 [t1 [Hr1 [Hrep1 Ht1]]]].
    destruct tp1 as [[l1 hh1] rr1].
    destruct (tape_represents_head _ _ _ _ _ Hrep1) as [_ Ehh1]; simpl in Ehh1; subst hh1.
    exists (l1, s, rr1); split.
    + exists (t1 + 1); split;
        [eapply tmpr_seq; [exact Hr1 | apply tmpr_while_false; [lia | exact Hps]] | lia].
    + exact Hrep1.
  - destruct (Hu a (or_introl eq_refl)) as [Ha1 [HaK Hap]].
    destruct (tmp_step_L_spec K a (u' ++ s :: l') v tp ltac:(lia) HaK Hv Hrep)
      as [tp1 [t1 [Hr1 [Hrep1 Ht1]]]].
    destruct (Hloop u' a v tp1 (fun y Hy => Hu y (or_intror Hy)) (conj Ha1 HaK) Hap Hv Hrep1)
      as [tp2 [[t2 [Hr2 Ht2]] Hrep2]].
    exists tp2; split.
    + exists (t1 + t2); split; [eapply tmpr_seq; [exact Hr1 | exact Hr2] | rewrite Nat.mul_succ_r; lia].
    + rewrite <- app_assoc; simpl; exact Hrep2.
Qed.

Definition drop_while_pred (K Base : nat) (pred : nat -> bool) : TMProg :=
  TMP_While pred (drop_head_1 K Base).

Lemma drop_while_pred_wf : forall K Base pred,
  K = 2 * Base -> 1 <= Base ->
  tmp_wf_b K (drop_while_pred K Base pred) = true.
Proof.
  intros K Base pred HK HB; unfold drop_while_pred; cbn [tmp_wf_b]; apply (drop_head_1_wf K Base HK HB).
Qed.

Lemma drop_while_pred_spec : forall K Base pred u rest l tp,
  K = 2 * Base -> 1 <= Base ->
  (forall x, In x u -> 1 <= x /\ x < Base /\ pred x = true) ->
  (forall x, In x rest -> 1 <= x /\ x < Base) ->
  pred (List.hd 0 rest) = false ->
  tape_represents l (u ++ rest) tp ->
  exists tp',
    tmp_runs_le K (drop_while_pred K Base pred) tp tp'
      (13 * K * (length u + 1) * (length u + length rest + 4)) /\
    tape_represents l rest tp'.
Proof.
  intros K Base pred u; induction u as [| a u IH];
    intros rest l tp HK HB Hu Hrest Hhd Hrep; cbn [app rev length map Nat.add] in *.
  - destruct rest as [| b rest']; simpl in Hhd.
    + destruct Hrep as [z [-> Hz]].
      exists (l, 0, z); split;
        [exists 1; split; [apply tmpr_while_false; [lia | exact Hhd] |]
        | exists z; split; [reflexivity | exact Hz]].
      assert (1 * 1 * 1 <= 13 * K * (0 + 1) * (0 + 0 + 4)) by (apply mul3_mono; lia); lia.
    + destruct (Hrest b (or_introl eq_refl)) as [_ HbB].
      destruct Hrep as [z [-> Hz]].
      exists (l, b, rest' ++ z); split;
        [exists 1; split; [apply tmpr_while_false; [lia | exact Hhd] |]
        | exists z; split; [reflexivity | exact Hz]].
      assert (1 * 1 * 1 <= 13 * K * (0 + 1) * (0 + S (length rest') + 4)) by (apply mul3_mono; lia); lia.
  - destruct (Hu a (or_introl eq_refl)) as [Ha1 [HaB Hap]].
    assert (Hur : forall x, In x (u ++ rest) -> 1 <= x /\ x < Base).
    { intros x Hx; apply in_app_or in Hx as [Hx | Hx];
        [destruct (Hu x (or_intror Hx)) as [? [? _]]; lia | exact (Hrest x Hx)]. }
    destruct tp as [[l0 h0] r0].
    destruct (tape_represents_head _ _ _ _ _ Hrep) as [_ Eh0]; simpl in Eh0; subst h0.
    destruct (drop_head_1_spec K Base a l (u ++ rest) (l0, a, r0) HK HB ltac:(lia) Hur Hrep)
      as [tp1 [t1 [Hr1 [Hrep1 Ht1]]]].
    rewrite length_app in Ht1.
    destruct (IH rest l tp1 HK HB (fun x Hx => Hu x (or_intror Hx)) Hrest Hhd Hrep1)
      as [tp2 [[t2 [Hr2 Ht2]] Hrep2]].
    exists tp2; split; [| exact Hrep2].
    exists (1 + t1 + t2); split.
    + eapply tmpr_while_true; [lia | exact Hap | exact Hr1 | exact Hr2].
    + assert (Ht1' : t1 <= 13 * K * (length u + length rest + 4))
        by (eapply Nat.le_trans; [exact Ht1 | apply Nat.mul_le_mono; lia]).
      replace (13 * K * S (length u + 1) * S (length u + length rest + 4))
        with (13 * K * (S (length u) + 1) * (S (length u) + (length rest + 3) + 1))
        by (f_equal; lia).
      assert (Ht1'' : t1 <= 13 * K * (length u + (length rest + 3) + 1))
        by (replace (length u + (length rest + 3) + 1) with (length u + length rest + 4) by lia; exact Ht1').
      assert (Ht2' : t2 <= 13 * K * (length u + 1) * (length u + S (length rest + 3) + 1))
        by (eapply Nat.le_trans; [exact Ht2 | apply mul3_mono; lia]).
      apply (step_quad_bound_k (13 * K) 1 t1 t2 (length u) (length rest + 3));
        [lia | exact Ht1'' | exact Ht2'].
Qed.

Definition clear_right (K Base : nat) : TMProg :=
  drop_while_pred K Base (fun h => negb (h =? 0)).

Lemma clear_right_wf : forall K Base,
  K = 2 * Base -> 1 <= Base ->
  tmp_wf_b K (clear_right K Base) = true.
Proof. intros; apply drop_while_pred_wf; assumption. Qed.

Lemma clear_right_spec : forall K Base v l tp,
  K = 2 * Base -> 1 <= Base ->
  (forall x, In x v -> 1 <= x /\ x < Base) ->
  tape_represents l v tp ->
  exists tp',
    tmp_runs_le K (clear_right K Base) tp tp'
      (13 * K * (length v + 1) * (length v + 4)) /\
    tape_represents l [] tp'.
Proof.
  intros K Base v l tp HK HB Hv Hrep.
  rewrite <- (app_nil_r v) in Hrep.
  assert (Hu : forall x, In x v -> 1 <= x /\ x < Base /\ negb (x =? 0) = true).
  { intros x Hx; destruct (Hv x Hx) as [H1 H2]; repeat split; try assumption.
    replace (x =? 0) with false by (symmetry; apply Nat.eqb_neq; lia); reflexivity. }
  destruct (drop_while_pred_spec K Base (fun h => negb (h =? 0)) v [] l tp
              HK HB Hu (fun x Hx => False_ind _ Hx) eq_refl Hrep)
    as [tp' [Hrun Hrep']].
  simpl in Hrun; replace (length v + 0 + 4) with (length v + 4) in Hrun by lia.
  exists tp'; split; [exact Hrun | exact Hrep'].
Qed.

Fixpoint push_word (K Base : nat) (u : list nat) : TMProg :=
  match u with
  | [] => TMP_Nop
  | s :: u' => TMP_Seq (push_word K Base u') (push_head_1 K Base s)
  end.

Lemma push_word_wf : forall K Base u,
  K = 2 * Base ->
  (forall x, In x u -> 1 <= x /\ x < Base) ->
  tmp_wf_b K (push_word K Base u) = true.
Proof.
  intros K Base u HK; induction u as [| s u IH]; intro Hu; cbn [push_word tmp_wf_b]; [reflexivity |].
  apply andb_true_intro; split;
    [exact (IH (fun x Hx => Hu x (or_intror Hx)))
    | exact (push_head_1_wf K Base s HK (Hu s (or_introl eq_refl)))].
Qed.

Lemma push_word_spec : forall K Base u v l tp,
  K = 2 * Base -> 1 <= Base ->
  (forall x, In x u -> 1 <= x /\ x < Base) ->
  (forall x, In x v -> 1 <= x /\ x < Base) ->
  tape_represents l v tp ->
  exists tp',
    tmp_runs_le K (push_word K Base u) tp tp'
      (9 * K * (length u + 1) * (length u + length v + 4)) /\
    tape_represents l (u ++ v) tp'.
Proof.
  intros K Base u; induction u as [| s u IH]; intros v l tp HK HB Hu Hv Hrep;
    cbn [push_word length app Nat.add].
  - destruct tp as [[l0 h0] r0].
    assert (Hh0 : h0 < K).
    { destruct v as [| a v']; destruct Hrep as [z [E _]]; injection E as _ -> _;
        [lia | destruct (Hv a (or_introl eq_refl)); lia]. }
    exists (l0, h0, r0); split.
    + exists 1; split; [apply tmpr_nop; exact Hh0 |].
      assert (1 * 1 * 1 <= 9 * K * (0 + 1) * (0 + length v + 4)) by (apply mul3_mono; lia); lia.
    + exact Hrep.
  - destruct (Hu s (or_introl eq_refl)) as [Hs1 HsB].
    destruct (IH v l tp HK HB (fun x Hx => Hu x (or_intror Hx)) Hv Hrep)
      as [tp1 [[t1 [Hr1 Ht1]] Hrep1]].
    assert (Huv : forall x, In x (u ++ v) -> 1 <= x /\ x < Base)
      by (intros x Hx; apply in_app_or in Hx as [Hx | Hx]; [exact (Hu x (or_intror Hx)) | exact (Hv x Hx)]).
    destruct (push_head_1_spec K Base s l (u ++ v) tp1 HK (conj Hs1 HsB) Huv Hrep1)
      as [tp2 [t2 [Hr2 [Hrep2 Ht2]]]].
    rewrite length_app in Ht2.
    exists tp2; split; [| exact Hrep2].
    exists (t1 + t2); split; [eapply tmpr_seq; [exact Hr1 | exact Hr2] |].
    assert (Ht2' : t2 <= 9 * K * (length u + (length v + 3) + 1))
      by (eapply Nat.le_trans; [exact Ht2 | replace (length u + (length v + 3) + 1) with (length u + length v + 4) by lia; apply Nat.mul_le_mono; lia]).
    assert (Ht1' : t1 <= 9 * K * (length u + 1) * (length u + S (length v + 3) + 1))
      by (eapply Nat.le_trans; [exact Ht1 | apply mul3_mono; lia]).
    assert (Hq : 1 + t2 + t1 <= 9 * K * (S (length u) + 1) * (S (length u) + (length v + 3) + 1))
      by (apply (step_quad_bound_k (9 * K) 1 t2 t1 (length u) (length v + 3)); [lia | exact Ht2' | exact Ht1']).
    replace (9 * K * S (length u + 1) * S (length u + length v + 4))
      with (9 * K * (S (length u) + 1) * (S (length u) + (length v + 3) + 1))
      by (f_equal; lia).
    lia.
Qed.

(** Symbol predicates: *)
Definition is_12 (h : nat) : bool := (h =? 1) || (h =? 2).
Definition is_34 (h : nat) : bool := (h =? 3) || (h =? 4).
Definition is_10_11 (h : nat) : bool := (h =? 10) || (h =? 11).
Definition is_8_10_11 (h : nat) : bool := (h =? 8) || (h =? 10) || (h =? 11).
Definition is_34_10 (h : nat) : bool := (h =? 3) || (h =? 4) || (h =? 10).

(** 1) init_enc_bits: converts initial tape (map bit_sym w) into
       tape_represents [6] (12 :: pre_data (enc_bits w)) *)
Definition init_enc_bits (K Base : nat) : TMProg :=
  TMP_Seq (push_left_1 K Base 6)
    (TMP_Seq (push_R_pred K is_12)
      (TMP_Seq (push_head_1 K Base 3)
        (TMP_Seq (tmp_move K MoveL)
          (TMP_Seq
            (TMP_While is_12
              (TMP_If 1
                (TMP_Seq (drop_head_1 K Base)
                  (TMP_Seq (push_word K Base [4; 4; 3; 3]) (tmp_move K MoveL)))
                (TMP_Seq (drop_head_1 K Base)
                  (TMP_Seq (push_word K Base [4; 4; 4; 3; 3; 3]) (tmp_move K MoveL)))))
            (TMP_Seq (tmp_move K MoveR) (push_head_1 K Base 12)))))).

Local Ltac step_wf_sub :=
  repeat match goal with
  | |- tmp_wf_b ?K (TMP_Seq ?a ?b) = true =>
      change (tmp_wf_b K a && tmp_wf_b K b = true); apply andb_true_intro; split
  | |- tmp_wf_b ?K (TMP_If _ ?a ?b) = true =>
      change (tmp_wf_b K a && tmp_wf_b K b = true); apply andb_true_intro; split
  | |- tmp_wf_b ?K (TMP_While _ ?b) = true => change (tmp_wf_b K b = true)
  | |- tmp_wf_b _ TMP_Nop = true => reflexivity
  | |- tmp_wf_b _ (TMP_Act _ _) = true => cbn [tmp_wf_b]; apply Nat.ltb_lt; lia
  | |- tmp_wf_b _ (tmp_move _ _) = true => apply tmp_move_wf
  | |- tmp_wf_b _ (push_R_pred _ _) = true => apply push_R_pred_wf
  | |- tmp_wf_b _ (pull_L_pred _ _) = true => apply pull_L_pred_wf
  | |- tmp_wf_b _ (push_head_1 _ _ _) = true => apply push_head_1_wf; lia
  | |- tmp_wf_b _ (drop_head_1 _ _) = true => apply drop_head_1_wf; lia
  | |- tmp_wf_b _ (push_left_1 _ _ _) = true => apply push_left_1_wf; lia
  | |- tmp_wf_b _ (pop_left_1 _ _) = true => apply pop_left_1_wf; lia
  | |- tmp_wf_b _ (drop_while_pred _ _ _) = true => apply drop_while_pred_wf; lia
  | |- tmp_wf_b _ (clear_right _ _) = true => apply clear_right_wf; lia
  end.

Lemma init_enc_bits_wf : forall K Base,
  K = 2 * Base -> 14 <= Base ->
  tmp_wf_b K (init_enc_bits K Base) = true.
Proof.
  intros K Base HK HB; unfold init_enc_bits; step_wf_sub;
    (apply push_word_wf; [exact HK | intros x Hx; simpl in Hx; intuition lia]).
Qed.

Lemma tmpr_seq_inv : forall K A B tp1 tp3 t,
  tmp_runs K (TMP_Seq A B) tp1 tp3 t ->
  exists tp2 t1 t2,
    t = t1 + t2 /\ tmp_runs K A tp1 tp2 t1 /\ tmp_runs K B tp2 tp3 t2.
Proof.
  intros K A B tp1 tp3 t H; inversion H; eexists _, _, _; repeat split; eassumption.
Qed.

Lemma init_enc_bits_spec : forall K Base M w,
  K = 2 * Base -> 14 <= Base ->
  let c0 := tm_init M w in
  exists tp',
    tmp_runs_le K (init_enc_bits K Base)
      (tmc_left c0, tmc_head c0, tmc_right c0) tp'
      (300 * K * (6 * length w + 10) * (6 * length w + 10)) /\
    tape_represents [6] (12 :: pre_data (enc_bits w)) tp'.
Proof.
  intros K Base M w HK HB c0.
  pose proof (tape_represents_init M w) as Hinit; fold c0 in Hinit.
  assert (Hbw : forall x, In x (map bit_sym w) -> 1 <= x /\ x < Base).
  { intros x Hx; apply in_map_iff in Hx as [[|] [<- _]]; simpl; lia. }
  destruct (push_left_1_spec K Base 6 [] (map bit_sym w) _ HK ltac:(lia) Hbw Hinit)
    as [tp1 [t1 [Hr1 [Hrep1 Ht1]]]].
  rewrite length_map in Ht1.
  assert (Hbw_p : forall x, In x (map bit_sym w) -> 1 <= x /\ x < K /\ is_12 x = true).
  { intros x Hx; apply in_map_iff in Hx as [[|] [<- _]]; simpl; repeat split; try lia; reflexivity. }
  rewrite <- (app_nil_r (map bit_sym w)) in Hrep1.
  destruct (push_R_pred_spec K is_12 (map bit_sym w) [] [6] tp1 ltac:(lia) Hbw_p
              (fun x Hx => False_ind _ Hx) eq_refl Hrep1)
    as [tp2 [[t2 [Hr2 Ht2]] Hrep2]].
  rewrite length_map in Ht2.
  destruct (push_head_1_spec K Base 3 (rev (map bit_sym w) ++ [6]) [] tp2
              HK ltac:(lia) (fun x Hx => False_ind _ Hx) Hrep2)
    as [tp3 [t3 [Hr3 [Hrep3 Ht3]]]].
  rewrite <- map_rev in Hrep3.
  assert (Hp3 : forall d x, In x (pre_data d) -> 1 <= x /\ x < Base)
    by (intros d x Hx; destruct (pre_data_syms d x Hx); lia).
  assert (Hp3K : forall d x, In x (pre_data d) -> 1 <= x /\ x < K)
    by (intros d x Hx; destruct (pre_data_syms d x Hx); lia).
  set (bld_body :=
        TMP_If 1
          (TMP_Seq (drop_head_1 K Base)
            (TMP_Seq (push_word K Base [4; 4; 3; 3]) (tmp_move K MoveL)))
          (TMP_Seq (drop_head_1 K Base)
            (TMP_Seq (push_word K Base [4; 4; 4; 3; 3; 3]) (tmp_move K MoveL)))).
  assert (Hbld : forall u acc tp_in,
    tape_represents (map bit_sym u ++ [6]) (pre_data (enc_bits acc)) tp_in ->
    exists tp_out,
      tmp_runs_le K (TMP_Seq (tmp_move K MoveL) (TMP_While is_12 bld_body)) tp_in tp_out
        (100 * K * (length u + 1) * (6 * (length u + length acc) + 20)) /\
      tape_represents [] (6 :: pre_data (enc_bits (rev_append u acc))) tp_out).
  { induction u as [| b u IH]; intros acc tp_in Hrin; cbn [map app rev_append].
    - destruct (tmp_step_L_spec K 6 [] (pre_data (enc_bits acc)) tp_in
                  ltac:(lia) ltac:(lia) (Hp3K _) Hrin)
        as [tpa [ta [Hra [Hrepa Hta]]]].
      destruct tpa as [[la ha] ra].
      destruct (tape_represents_head _ _ _ _ _ Hrepa) as [_ Eha]; simpl in Eha; subst ha.
      exists (la, 6, ra); split; [| exact Hrepa].
      exists (ta + 1); split.
      + eapply tmpr_seq; [exact Hra | apply tmpr_while_false; [lia | reflexivity]].
      + assert ((K + 4) * 1 * 1 <= 100 * K * (0 + 1) * (6 * (0 + length acc) + 20))
          by (apply mul3_mono; lia); lia.
    - assert (Hbs : 1 <= bit_sym b /\ bit_sym b < K /\ is_12 (bit_sym b) = true)
        by (destruct b; simpl; repeat split; try lia; reflexivity).
      destruct Hbs as [Hb1 [HbK Hbp]].
      destruct (tmp_step_L_spec K (bit_sym b) (map bit_sym u ++ [6]) (pre_data (enc_bits acc))
                  tp_in ltac:(lia) HbK (Hp3K _) Hrin)
        as [tp_s [ts [Hrs [Hreps Hts]]]].
      destruct (drop_head_1_spec K Base (bit_sym b) (map bit_sym u ++ [6]) (pre_data (enc_bits acc))
                  tp_s HK ltac:(lia) HbK (Hp3 _) Hreps)
        as [tp_d [td [Hrd [Hrepd Htd]]]].
      assert (Hsz_acc : length (pre_data (enc_bits acc)) <= 6 * length acc + 1).
      { rewrite pre_data_len; clear; induction acc as [| [|] ac IHac]; unfold enc_bits in *; simpl; lia. }
      set (wd := if b then [4; 4; 4; 3; 3; 3] else [4; 4; 3; 3]).
      assert (Hwd_bnd : forall x, In x wd -> 1 <= x /\ x < Base)
        by (unfold wd; destruct b; intros x Hx; simpl in Hx; intuition lia).
      destruct (push_word_spec K Base wd (pre_data (enc_bits acc)) (map bit_sym u ++ [6])
                  tp_d HK ltac:(lia) Hwd_bnd (Hp3 _) Hrepd)
        as [tp_w [[tw [Hrw Htw]] Hrepw]].
      assert (Ewd : wd ++ pre_data (enc_bits acc) = pre_data (enc_bits (b :: acc)))
        by (unfold wd; destruct b; reflexivity).
      rewrite Ewd in Hrepw.
      destruct (IH (b :: acc) tp_w Hrepw) as [tp_out [[t_rec [Hr_rec Ht_rec]] Hrep_out]].
      apply tmpr_seq_inv in Hr_rec as [tp_mid [tm_l [tw_rec [Et_rec [Hrm_l Hrw_rec]]]]]; subst t_rec.
      destruct tp_s as [[ls hs] rs].
      destruct (tape_represents_head _ _ _ _ _ Hreps) as [_ Ehs]; simpl in Ehs; subst hs.
      assert (Hbr : exists tbr, tmp_runs K bld_body (ls, bit_sym b, rs) tp_mid tbr /\
                                tbr <= 1 + td + tw + tm_l).
      { unfold bld_body, wd in *; destruct b; simpl in *.
        - exists (1 + (td + (tw + tm_l))); split; [| lia].
          apply tmpr_if_false; [lia | lia |].
          eapply tmpr_seq; [exact Hrd | eapply tmpr_seq; [exact Hrw | exact Hrm_l]].
        - exists (1 + (td + (tw + tm_l))); split; [| lia].
          apply tmpr_if_true; [lia | reflexivity |].
          eapply tmpr_seq; [exact Hrd | eapply tmpr_seq; [exact Hrw | exact Hrm_l]]. }
      destruct Hbr as [tbr [Hrbr Htbr]].
      exists tp_out; split; [| exact Hrep_out].
      exists (ts + (1 + tbr + tw_rec)); split.
      + eapply tmpr_seq; [exact Hrs |].
        eapply tmpr_while_true; [exact HbK | exact Hbp | exact Hrbr | exact Hrw_rec].
      + assert (Hlw : length wd <= 6) by (unfold wd; destruct b; simpl; lia).
        assert (Htw_b : tw <= 9 * K * 7 * (6 * length acc + 11))
          by (eapply Nat.le_trans; [exact Htw | apply mul3_mono; lia]).
        assert (Htd_b : td <= 12 * K * (6 * length acc + 5))
          by (eapply Nat.le_trans; [exact Htd | apply Nat.mul_le_mono; lia]).
        cbn [length] in Ht_rec |- *.
        replace (6 * (length u + S (length acc)) + 20)
          with (6 * (S (length u) + length acc) + 20) in Ht_rec by lia.
        set (N_tot := 6 * (S (length u) + length acc) + 20) in *.
        assert (HN20 : 26 <= N_tot) by (unfold N_tot; lia).
        assert (Hstep_N : ts + 1 + td + tw <= 99 * K * N_tot).
        { assert (6 * length acc + 11 <= N_tot) by (unfold N_tot; lia).
          assert (9 * K * 7 * (6 * length acc + 11) <= (63 * K) * N_tot)
            by (replace (9 * K * 7) with (63 * K) by lia; apply Nat.mul_le_mono; lia).
          assert (12 * K * (6 * length acc + 5) <= (12 * K) * N_tot)
            by (apply Nat.mul_le_mono; [lia | unfold N_tot; lia]).
          assert (2 * K <= (24 * K) * N_tot)
            by (replace (2 * K) with ((2 * K) * 1) at 1 by lia; apply Nat.mul_le_mono; lia).
          replace (99 * K * N_tot) with ((63 * K) * N_tot + (12 * K) * N_tot + (24 * K) * N_tot)
            by (rewrite <- !Nat.mul_add_distr_r; f_equal; lia).
          lia. }
        replace (S (length u) + 1) with (S (length u + 1)) by lia.
        replace (100 * K * S (length u + 1) * N_tot)
          with (100 * K * (length u + 1) * N_tot + 100 * K * N_tot)
          by (replace (100 * K * S (length u + 1)) with (100 * K * (length u + 1) + 100 * K)
                by (rewrite Nat.mul_succ_r; lia);
              rewrite Nat.mul_add_distr_r; reflexivity).
        assert (1 * K * 1 <= 1 * K * N_tot) by (apply mul3_mono; lia).
        lia. }
  change [3] with (pre_data (enc_bits [])) in Hrep3.
  destruct (Hbld (rev w) [] tp3 Hrep3) as [tp4 [[t4 [Hr4 Ht4]] Hrep4]].
  rewrite <- rev_alt, rev_involutive in Hrep4.
  rewrite length_rev in Ht4; cbn [length] in Ht4.
  destruct (tmp_step_R_spec K 6 [] (pre_data (enc_bits w)) tp4 ltac:(lia) Hrep4)
    as [tp5 [t5 [Hr5 [Hrep5 Ht5]]]].
  destruct (push_head_1_spec K Base 12 [6] (pre_data (enc_bits w)) tp5
              HK ltac:(lia) (Hp3 _) Hrep5)
    as [tp6 [t6 [Hr6 [Hrep6 Ht6]]]].
  assert (Hsz_w : length (pre_data (enc_bits w)) <= 6 * length w + 1)
    by (rewrite pre_data_len; clear; induction w as [| [|] ws IHws]; unfold enc_bits in *; simpl; lia).
  exists tp6; split; [| exact Hrep6].
  exists (t1 + (t2 + (t3 + (t4 + (t5 + t6))))); split.
  - unfold init_enc_bits, bld_body in *.
    apply tmpr_seq_inv in Hr4 as [tp3_m [t4a [t4b [Et4 [Hr4a Hr4b]]]]]; subst t4.
    eapply tmpr_seq; [exact Hr1 |].
    eapply tmpr_seq; [exact Hr2 |].
    eapply tmpr_seq; [exact Hr3 |].
    rewrite <- Nat.add_assoc.
    eapply tmpr_seq; [exact Hr4a |].
    eapply tmpr_seq; [exact Hr4b |].
    eapply tmpr_seq; [exact Hr5 | exact Hr6].
  - set (M_w := 6 * length w + 10).
    assert (HM10 : 10 <= M_w) by (unfold M_w; lia).
    assert (Ht4_m : t4 <= 200 * K * M_w * M_w).
    { replace (6 * (length w + 0) + 20) with (6 * length w + 20) in Ht4 by lia.
      assert (6 * length w + 20 <= 2 * M_w) by (unfold M_w; lia).
      assert (100 * K * (length w + 1) * (6 * length w + 20) <= 100 * K * M_w * (2 * M_w))
        by (apply mul3_mono; [lia | unfold M_w; lia | lia]).
      replace (100 * K * M_w * (2 * M_w)) with (200 * K * M_w * M_w) in H0
        by (replace (100 * K * M_w * (2 * M_w)) with ((100 * K * M_w * 2) * M_w) by (rewrite !Nat.mul_assoc; reflexivity);
            f_equal;
            replace (100 * K * M_w * 2) with ((100 * K) * (M_w * 2)) by (rewrite !Nat.mul_assoc; reflexivity);
            rewrite (Nat.mul_comm M_w 2); rewrite !Nat.mul_assoc; f_equal; lia).
      lia. }
    assert (Hrest_m : t1 + t2 + t3 + t5 + t6 <= 50 * K * M_w).
    { assert (t1 <= 10 * K * M_w) by (eapply Nat.le_trans; [exact Ht1 | apply Nat.mul_le_mono; unfold M_w; lia]).
      assert (t2 <= 2 * K * M_w) by (eapply Nat.le_trans; [exact Ht2 | apply Nat.mul_le_mono; unfold M_w; lia]).
      assert (t3 <= 4 * K * M_w) by (cbn [length] in Ht3; assert (32 * K <= 4 * K * M_w)
        by (replace (32 * K) with ((4 * K) * 8) by lia; apply Nat.mul_le_mono; lia); lia).
      assert (t5 <= 2 * K * M_w) by (assert (2 * K <= 2 * K * M_w)
        by (replace (2 * K) with ((2 * K) * 1) at 1 by lia; apply Nat.mul_le_mono; lia); lia).
      assert (t6 <= 8 * K * M_w) by (eapply Nat.le_trans; [exact Ht6 | apply Nat.mul_le_mono; unfold M_w; lia]).
      replace (50 * K * M_w) with (10 * K * M_w + 2 * K * M_w + 4 * K * M_w + 2 * K * M_w + 8 * K * M_w + 24 * K * M_w)
        by (rewrite <- !Nat.mul_add_distr_r; f_equal; lia).
      lia. }
    assert (50 * K * M_w <= 50 * K * M_w * M_w)
      by (replace (50 * K * M_w) with ((50 * K * M_w) * 1) at 1 by lia; apply Nat.mul_le_mono; lia).
    set (P := K * M_w * M_w).
    replace (200 * K * M_w * M_w) with (200 * P) in Ht4_m by (unfold P; rewrite !Nat.mul_assoc; reflexivity).
    replace (50 * K * M_w * M_w) with (50 * P) in H by (unfold P; rewrite !Nat.mul_assoc; reflexivity).
    replace (300 * K * M_w * M_w) with (300 * P) by (unfold P; rewrite !Nat.mul_assoc; reflexivity).
    lia.
Qed.

(** 2) mark_first_tree: marks pre_data a at the front of pre_data a ++ rest into marked_pre a *)
Definition mark_step_body (K Base : nat) : TMProg :=
  TMP_Seq (drop_head_1 K Base)
    (TMP_Seq (push_R_pred K is_8_10_11)
      (TMP_If 3
        (TMP_Seq (TMP_Act 10 Stay)
          (TMP_Seq (pull_L_pred K is_8_10_11) (tmp_move K MoveR)))
        (TMP_Seq (TMP_Act 11 Stay)
          (TMP_Seq (pull_L_pred K is_8_10_11)
            (TMP_Seq (tmp_move K MoveR)
              (TMP_Seq (push_head_1 K Base 8) (push_head_1 K Base 8))))))).

Definition mark_first_tree (K Base : nat) : TMProg :=
  TMP_Seq (push_left_1 K Base 9)
    (TMP_Seq (push_head_1 K Base 8)
      (TMP_Seq (TMP_While (fun h => h =? 8) (mark_step_body K Base))
               (pop_left_1 K Base))).

Lemma mark_first_tree_wf : forall K Base,
  K = 2 * Base -> 14 <= Base ->
  tmp_wf_b K (mark_first_tree K Base) = true.
Proof.
  intros K Base HK HB; unfold mark_first_tree, mark_step_body; step_wf_sub.
Qed.

(** Direct big-step chaining lemma for TMP_While: if P runs body m times from tp1 to tp2
    and TMP_While cond body runs from tp2 to tp3 in t2, then TMP_While cond body runs
    from tp1 to tp3! *)
Inductive tmp_while_chain (K : nat) (cond : nat -> bool) (body : TMProg)
  : Tape -> Tape -> nat -> Prop :=
  | twc_0 : forall tp,
      tmp_while_chain K cond body tp tp 0
  | twc_S : forall l h r tp1 tp2 t1 t2,
      h < K -> cond h = true ->
      tmp_runs K body (l, h, r) tp1 t1 ->
      tmp_while_chain K cond body tp1 tp2 t2 ->
      tmp_while_chain K cond body (l, h, r) tp2 (1 + t1 + t2).

Lemma tmp_while_chain_trans : forall K cond body tp1 tp2 tp3 t1 t2,
  tmp_while_chain K cond body tp1 tp2 t1 ->
  tmp_while_chain K cond body tp2 tp3 t2 ->
  tmp_while_chain K cond body tp1 tp3 (t1 + t2).
Proof.
  intros K cond body tp1 tp2 tp3 t1 t2 H1 H2.
  induction H1 as [tp | l h r tpa tpb ta tb Hh Hc Hrb Hch IH]; [exact H2 |].
  replace ((1 + ta + tb) + t2) with (1 + ta + (tb + t2)) by lia.
  eapply twc_S; [exact Hh | exact Hc | exact Hrb | exact (IH H2)].
Qed.

Lemma tmp_while_chain_finish : forall K cond body tp1 l2 h2 r2 t,
  tmp_while_chain K cond body tp1 (l2, h2, r2) t ->
  h2 < K -> cond h2 = false ->
  tmp_runs K (TMP_While cond body) tp1 (l2, h2, r2) (t + 1).
Proof.
  intros K cond body tp1 l2 h2 r2 t Hch Hh2 Hc2.
  remember (l2, h2, r2) as tp2 eqn:E2.
  induction Hch as [tp | l h r tpa tpb ta tb Hh Hc Hrb Hch' IH]; subst.
  - simpl; apply tmpr_while_false; [exact Hh2 | exact Hc2].
  - replace (1 + ta + tb + 1) with (1 + ta + (tb + 1)) by lia.
    eapply tmpr_while_true; [exact Hh | exact Hc | exact Hrb | exact (IH eq_refl)].
Qed.

Lemma mark_first_tree_spec : forall K Base a rest L0 tp,
  K = 2 * Base -> 14 <= Base ->
  (forall x, In x rest -> x = 3 \/ x = 4) ->
  tape_represents L0 (pre_data a ++ rest) tp ->
  let M_tot := 3 * sz a + length rest + 15 in
  exists tp',
    tmp_runs_le K (mark_first_tree K Base) tp tp'
      (60 * K * M_tot * (sz a + 1)) /\
    tape_represents L0 (marked_pre a ++ rest) tp'.
Proof.
  intros K Base a rest L0 tp HK HB Hrest Hrep M_tot.
  assert (Har_bnd : forall x, In x (pre_data a ++ rest) -> 1 <= x /\ x < Base).
  { intros x Hx; apply in_app_or in Hx as [Hx | Hx];
      [destruct (pre_data_syms a x Hx) | destruct (Hrest x Hx)]; lia. }
  destruct (push_left_1_spec K Base 9 L0 (pre_data a ++ rest) tp HK ltac:(lia) Har_bnd Hrep)
    as [tp1 [t1 [Hr1 [Hrep1 Ht1]]]].
  destruct (push_head_1_spec K Base 8 (9 :: L0) (pre_data a ++ rest) tp1 HK ltac:(lia) Har_bnd Hrep1)
    as [tp2 [t2 [Hr2 [Hrep2 Ht2]]]].
  rewrite length_app, pre_data_len in Ht1, Ht2.
  assert (Htree : forall a0 c pref r0 tp_in,
    (forall x, In x pref -> x = 10 \/ x = 11) ->
    (forall x, In x r0 -> x = 3 \/ x = 4) ->
    c + length pref + 2 * sz a0 + length r0 + 10 <= M_tot ->
    tape_represents (9 :: L0) (repeat 8 (S c) ++ pref ++ pre_data a0 ++ r0) tp_in ->
    exists tp_out t_ch,
      tmp_while_chain K (fun h => h =? 8) (mark_step_body K Base) tp_in tp_out t_ch /\
      tape_represents (9 :: L0) (repeat 8 c ++ (pref ++ marked_pre a0) ++ r0) tp_out /\
      t_ch <= 40 * K * M_tot * sz a0).
  { induction a0 as [| a1 IHa1 a2 IHa2]; intros c pref r0 tp_in Hpref Hr0 HM Hrin.
    - (* Leaf L: pre_data L = [3], marked_pre L = [10] *)
      cbn [repeat app pre_data marked_pre map] in Hrin |- *.
      assert (Hrem_b : forall x, In x (repeat 8 c ++ pref ++ 3 :: r0) -> 1 <= x /\ x < Base).
      { intros x Hx; apply in_app_or in Hx as [Hx | Hx].
        - apply repeat_spec in Hx; lia.
        - apply in_app_or in Hx as [Hx | [<- | Hx]];
            [destruct (Hpref x Hx) | | destruct (Hr0 x Hx)]; lia. }
      destruct tp_in as [[li hi] ri].
      destruct (tape_represents_head _ _ _ _ _ Hrin) as [_ Ehi]; simpl in Ehi; subst hi.
      destruct (drop_head_1_spec K Base 8 (9 :: L0) (repeat 8 c ++ pref ++ 3 :: r0) (li, 8, ri)
                  HK ltac:(lia) ltac:(lia) Hrem_b Hrin)
        as [tpd [td [Hrd [Hrepd Htd]]]].
      rewrite !length_app, repeat_length in Htd; cbn [length] in Htd.
      replace (repeat 8 c ++ pref ++ 3 :: r0) with ((repeat 8 c ++ pref) ++ (3 :: r0)) in Hrepd
        by (rewrite <- app_assoc; reflexivity).
      assert (Hu8 : forall x, In x (repeat 8 c ++ pref) -> 1 <= x /\ x < K /\ is_8_10_11 x = true).
      { intros x Hx; apply in_app_or in Hx as [Hx | Hx].
        - apply repeat_spec in Hx; subst x; repeat split; try lia; reflexivity.
        - destruct (Hpref x Hx) as [-> | ->]; repeat split; try lia; reflexivity. }
      assert (Hr3 : forall x, In x (3 :: r0) -> 1 <= x /\ x < K)
        by (intros x [<- | Hx]; [lia | destruct (Hr0 x Hx); lia]).
      destruct (push_R_pred_spec K is_8_10_11 (repeat 8 c ++ pref) (3 :: r0) (9 :: L0) tpd
                  ltac:(lia) Hu8 Hr3 eq_refl Hrepd)
        as [tps [[ts [Hrs Hts]] Hreps]].
      rewrite length_app, repeat_length in Hts.
      destruct tps as [[ls hs] rs].
      destruct (tape_represents_head _ _ _ _ _ Hreps) as [_ Ehs]; simpl in Ehs; subst hs.
      destruct (tmp_set_head_spec K 10 3 (rev (repeat 8 c ++ pref) ++ 9 :: L0) r0 (ls, 3, rs)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hreps)
        as [tpa [ta [Hra [Hrepa Hta]]]].
      assert (Hrev8' : forall x, In x (rev (repeat 8 c ++ pref)) -> 1 <= x /\ x < K /\ is_8_10_11 x = true)
        by (intros x Hx; apply in_rev in Hx; exact (Hu8 x Hx)).
      assert (Hr10K : forall x, In x (10 :: r0) -> 1 <= x /\ x < K)
        by (intros x [<- | Hx]; [lia | destruct (Hr0 x Hx); lia]).
      destruct (pull_L_pred_spec K is_8_10_11 (rev (repeat 8 c ++ pref)) 9 L0 (10 :: r0) tpa
                  ltac:(lia) ltac:(lia) eq_refl Hrev8' Hr10K Hrepa)
        as [tpp [[tp_l [Hrp Htp_l]] Hrepp]].
      rewrite rev_involutive in Hrepp.
      rewrite length_rev, length_app, repeat_length in Htp_l.
      destruct (tmp_step_R_spec K 9 L0 ((repeat 8 c ++ pref) ++ 10 :: r0) tpp ltac:(lia) Hrepp)
        as [tp_out [tr [Hrr [Hrep_out Htr]]]].
      repeat (rewrite <- app_assoc in Hrep_out); simpl in Hrep_out.
      exists tp_out, (1 + (td + (ts + (1 + (ta + (tp_l + tr))))) + 0).
      split.
      + eapply twc_S; [lia | reflexivity | | apply twc_0].
        unfold mark_step_body.
        eapply tmpr_seq; [exact Hrd |].
        eapply tmpr_seq; [exact Hrs |].
        apply tmpr_if_true; [lia | reflexivity |].
        eapply tmpr_seq; [exact Hra | eapply tmpr_seq; [exact Hrp | exact Hrr]].
      + split.
        * repeat rewrite <- app_assoc; simpl; exact Hrep_out.
        * cbn [sz]; rewrite Nat.mul_1_r.
          assert (td <= 12 * K * M_tot) by (eapply Nat.le_trans; [exact Htd | apply Nat.mul_le_mono; lia]).
          assert (ts <= 2 * K * M_tot) by (eapply Nat.le_trans; [exact Hts | apply Nat.mul_le_mono; lia]).
          assert (tp_l <= 2 * K * M_tot) by (eapply Nat.le_trans; [exact Htp_l | apply Nat.mul_le_mono; lia]).
          assert (2 * K <= 20 * K * M_tot)
            by (replace (2 * K) with ((2 * K) * 1) at 1 by lia; apply Nat.mul_le_mono; lia).
          replace (40 * K * M_tot) with (12 * K * M_tot + 2 * K * M_tot + 2 * K * M_tot + 20 * K * M_tot + 4 * K * M_tot)
            by (rewrite <- !Nat.mul_add_distr_r; f_equal; lia).
          lia.
    - (* Node N a1 a2: pre_data = 4 :: pre_data a1 ++ pre_data a2 *)
      cbn [repeat pre_data app] in Hrin.
      repeat (rewrite <- app_assoc in Hrin).
      set (tail12 := pre_data a1 ++ pre_data a2 ++ r0) in *.
      assert (Htail_s : forall x, In x tail12 -> x = 3 \/ x = 4).
      { intros x Hx; unfold tail12 in Hx.
        apply in_app_or in Hx as [Hx | Hx]; [exact (pre_data_syms a1 x Hx) |].
        apply in_app_or in Hx as [Hx | Hx]; [exact (pre_data_syms a2 x Hx) | exact (Hr0 x Hx)]. }
      assert (Hltail : length tail12 = sz a1 + sz a2 + length r0)
        by (unfold tail12; rewrite !length_app, !pre_data_len; lia).
      assert (Hrem_b : forall x, In x (repeat 8 c ++ pref ++ 4 :: tail12) -> 1 <= x /\ x < Base).
      { intros x Hx; apply in_app_or in Hx as [Hx | Hx];
          [apply repeat_spec in Hx; lia
          | apply in_app_or in Hx as [Hx | [<- | Hx]];
              [destruct (Hpref x Hx) | | destruct (Htail_s x Hx)]; lia]. }
      destruct tp_in as [[li hi] ri].
      destruct (tape_represents_head _ _ _ _ _ Hrin) as [_ Ehi]; simpl in Ehi; subst hi.
      destruct (drop_head_1_spec K Base 8 (9 :: L0) (repeat 8 c ++ pref ++ 4 :: tail12) (li, 8, ri)
                  HK ltac:(lia) ltac:(lia) Hrem_b Hrin)
        as [tpd [td [Hrd [Hrepd Htd]]]].
      rewrite !length_app, repeat_length in Htd; cbn [length] in Htd.
      replace (repeat 8 c ++ pref ++ 4 :: tail12) with ((repeat 8 c ++ pref) ++ (4 :: tail12)) in Hrepd
        by (rewrite <- app_assoc; reflexivity).
      assert (Hu8 : forall x, In x (repeat 8 c ++ pref) -> 1 <= x /\ x < K /\ is_8_10_11 x = true).
      { intros x Hx; apply in_app_or in Hx as [Hx | Hx];
          [apply repeat_spec in Hx; subst x; repeat split; try lia; reflexivity
          | destruct (Hpref x Hx) as [-> | ->]; repeat split; try lia; reflexivity]. }
      assert (Hr4 : forall x, In x (4 :: tail12) -> 1 <= x /\ x < K)
        by (intros x [<- | Hx]; [lia | destruct (Htail_s x Hx); lia]).
      destruct (push_R_pred_spec K is_8_10_11 (repeat 8 c ++ pref) (4 :: tail12) (9 :: L0) tpd
                  ltac:(lia) Hu8 Hr4 eq_refl Hrepd)
        as [tps [[ts [Hrs Hts]] Hreps]].
      rewrite length_app, repeat_length in Hts.
      destruct tps as [[ls hs] rs].
      destruct (tape_represents_head _ _ _ _ _ Hreps) as [_ Ehs]; simpl in Ehs; subst hs.
      destruct (tmp_set_head_spec K 11 4 (rev (repeat 8 c ++ pref) ++ 9 :: L0) tail12 (ls, 4, rs)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hreps)
        as [tpa [ta [Hra [Hrepa Hta]]]].
      assert (Hrev8 : forall x, In x (rev (repeat 8 c ++ pref)) -> 1 <= x /\ x < K /\ is_8_10_11 x = true)
        by (intros x Hx; apply in_rev in Hx; exact (Hu8 x Hx)).
      assert (Hr11K : forall x, In x (11 :: tail12) -> 1 <= x /\ x < K)
        by (intros x [<- | Hx]; [lia | destruct (Htail_s x Hx); lia]).
      destruct (pull_L_pred_spec K is_8_10_11 (rev (repeat 8 c ++ pref)) 9 L0 (11 :: tail12) tpa
                  ltac:(lia) ltac:(lia) eq_refl Hrev8 Hr11K Hrepa)
        as [tpp [[tp_l [Hrp Htp_l]] Hrepp]].
      rewrite rev_involutive in Hrepp.
      rewrite length_rev, length_app, repeat_length in Htp_l.
      destruct (tmp_step_R_spec K 9 L0 ((repeat 8 c ++ pref) ++ 11 :: tail12) tpp ltac:(lia) Hrepp)
        as [tpr [tr [Hrr [Hrepr Htr]]]].
      assert (Hb1 : forall x, In x ((repeat 8 c ++ pref) ++ 11 :: tail12) -> 1 <= x /\ x < Base).
      { intros x Hx; apply in_app_or in Hx as [Hx | [<- | Hx]];
          [apply in_app_or in Hx as [Hx | Hx];
            [apply repeat_spec in Hx | destruct (Hpref x Hx)]
          | | destruct (Htail_s x Hx)]; lia. }
      destruct (push_head_1_spec K Base 8 (9 :: L0) ((repeat 8 c ++ pref) ++ 11 :: tail12) tpr
                  HK ltac:(lia) Hb1 Hrepr)
        as [tpp1 [tp1_t [Hrp1 [Hrepp1 Htp1]]]].
      assert (Hb2 : forall x, In x (8 :: (repeat 8 c ++ pref) ++ 11 :: tail12) -> 1 <= x /\ x < Base)
        by (intros x [<- | Hx]; [lia | exact (Hb1 x Hx)]).
      destruct (push_head_1_spec K Base 8 (9 :: L0) (8 :: (repeat 8 c ++ pref) ++ 11 :: tail12) tpp1
                  HK ltac:(lia) Hb2 Hrepp1)
        as [tp_mid [tp2_t [Hrp2 [Hrep_mid Htp2]]]].
      rewrite !length_app, repeat_length in Htp1; cbn [length] in Htp1, Htp2.
      rewrite !length_app, repeat_length in Htp2; cbn [length] in Htp2.
      assert (Erep_mid : tape_represents (9 :: L0)
                (repeat 8 (S (S c)) ++ (pref ++ [11]) ++ pre_data a1 ++ (pre_data a2 ++ r0)) tp_mid).
      { unfold tail12 in Hrep_mid; cbn [repeat] in *;
        repeat (rewrite <- app_assoc in Hrep_mid |- *); simpl in Hrep_mid |- *; exact Hrep_mid. }
      assert (Hpref1 : forall x, In x (pref ++ [11]) -> x = 10 \/ x = 11)
        by (intros x Hx; apply in_app_or in Hx as [Hx | [<- | []]]; [exact (Hpref x Hx) | right; reflexivity]).
      assert (Hr0_1 : forall x, In x (pre_data a2 ++ r0) -> x = 3 \/ x = 4)
        by (intros x Hx; apply in_app_or in Hx as [Hx | Hx]; [exact (pre_data_syms a2 x Hx) | exact (Hr0 x Hx)]).
      assert (HM1 : S c + length (pref ++ [11]) + 2 * sz a1 + length (pre_data a2 ++ r0) + 10 <= M_tot)
        by (rewrite !length_app, pre_data_len; cbn [length sz] in HM |- *; lia).
      destruct (IHa1 (S c) (pref ++ [11]) (pre_data a2 ++ r0) tp_mid Hpref1 Hr0_1 HM1 Erep_mid)
        as [tp_m1 [tch1 [Hrch1 [Hrep_m1 Htch1]]]].
      assert (Hpref2 : forall x, In x ((pref ++ [11]) ++ marked_pre a1) -> x = 10 \/ x = 11)
        by (intros x Hx; apply in_app_or in Hx as [Hx | Hx]; [exact (Hpref1 x Hx) | exact (marked_pre_syms a1 x Hx)]).
      assert (HM2 : c + length ((pref ++ [11]) ++ marked_pre a1) + 2 * sz a2 + length r0 + 10 <= M_tot)
        by (rewrite !length_app, marked_pre_len; cbn [length sz] in HM |- *; lia).
      destruct (IHa2 c ((pref ++ [11]) ++ marked_pre a1) r0 tp_m1 Hpref2 Hr0 HM2 Hrep_m1)
        as [tp_out [tch2 [Hrch2 [Hrep_out Htch2]]]].
      set (t_node := td + (ts + (1 + (ta + (tp_l + (tr + (tp1_t + tp2_t))))))).
      assert (Hnode_run : tmp_runs K (mark_step_body K Base) (li, 8, ri) tp_mid t_node).
      { unfold mark_step_body, t_node.
        eapply tmpr_seq; [exact Hrd |].
        eapply tmpr_seq; [exact Hrs |].
        apply tmpr_if_false; [lia | lia |].
        eapply tmpr_seq; [exact Hra |].
        eapply tmpr_seq; [exact Hrp |].
        eapply tmpr_seq; [exact Hrr |].
        eapply tmpr_seq; [exact Hrp1 | exact Hrp2]. }
      pose proof (tmp_while_chain_trans _ _ _ _ _ _ _ _ Hrch1 Hrch2) as Hrch12.
      exists tp_out, (1 + t_node + (tch1 + tch2)).
      split; [eapply twc_S; [lia | reflexivity | exact Hnode_run | exact Hrch12] |].
      split.
      + unfold marked_pre in Hrep_out |- *; cbn [pre_data map] in Hrep_out |- *;
        repeat (rewrite map_app in Hrep_out |- *);
        repeat (rewrite <- app_assoc in Hrep_out); cbn [app] in Hrep_out;
        repeat (rewrite <- app_assoc in Hrep_out);
        repeat (rewrite <- app_assoc); cbn [app];
        replace (if 4 =? 3 then 10 else 11) with 11 by reflexivity;
        rewrite !map_app; repeat (rewrite <- app_assoc);
        exact Hrep_out.
      + assert (Htn_b : 1 + t_node <= 40 * K * M_tot).
        { unfold t_node; cbn [sz] in HM.
          assert (td <= 12 * K * M_tot) by (eapply Nat.le_trans; [exact Htd | apply Nat.mul_le_mono; lia]).
          assert (ts <= 2 * K * M_tot) by (eapply Nat.le_trans; [exact Hts | apply Nat.mul_le_mono; lia]).
          assert (tp_l <= 2 * K * M_tot) by (eapply Nat.le_trans; [exact Htp_l | apply Nat.mul_le_mono; lia]).
          assert (tp1_t <= 8 * K * M_tot) by (eapply Nat.le_trans; [exact Htp1 | apply Nat.mul_le_mono; lia]).
          assert (tp2_t <= 8 * K * M_tot) by (eapply Nat.le_trans; [exact Htp2 | apply Nat.mul_le_mono; lia]).
          assert (2 * K <= 6 * K * M_tot)
            by (replace (2 * K) with ((2 * K) * 1) at 1 by lia; apply Nat.mul_le_mono; lia).
          replace (40 * K * M_tot)
            with (12 * K * M_tot + 2 * K * M_tot + 2 * K * M_tot + 8 * K * M_tot + 8 * K * M_tot + 6 * K * M_tot + 2 * K * M_tot)
            by (rewrite <- !Nat.mul_add_distr_r; f_equal; lia).
          lia. }
        cbn [sz]; rewrite Nat.mul_succ_r, Nat.mul_add_distr_l; lia. }
  assert (Hrep2' : tape_represents (9 :: L0) (repeat 8 (S 0) ++ [] ++ pre_data a ++ rest) tp2)
    by (simpl; exact Hrep2).
  destruct (Htree a 0 [] rest tp2 (fun x Hx => False_ind _ Hx) Hrest
              ltac:(unfold M_tot; simpl; lia) Hrep2')
    as [tp3 [tch [Hrch [Hrep3 Htch]]]].
  simpl in Hrep3.
  destruct tp3 as [[l3 h3] r3].
  destruct (tape_represents_head _ _ _ _ _ Hrep3) as [_ Eh3].
  assert (Hh3_10 : h3 = 10 \/ h3 = 11).
  { destruct a; simpl in Eh3; subst h3; [left; reflexivity | right; reflexivity]. }
  assert (Hwh_fin : tmp_runs K (TMP_While (fun h => h =? 8) (mark_step_body K Base))
                      tp2 (l3, h3, r3) (tch + 1)).
  { apply (tmp_while_chain_finish _ _ _ _ _ _ _ _ Hrch);
      [destruct Hh3_10; lia | destruct Hh3_10 as [-> | ->]; reflexivity]. }
  assert (Hmr_bnd : forall x, In x (marked_pre a ++ rest) -> 1 <= x /\ x < Base).
  { intros x Hx; apply in_app_or in Hx as [Hx | Hx];
      [destruct (marked_pre_syms a x Hx) | destruct (Hrest x Hx)]; lia. }
  destruct (pop_left_1_spec K Base 9 L0 (marked_pre a ++ rest) (l3, h3, r3)
              HK ltac:(lia) Hmr_bnd Hrep3)
    as [tp4 [t4 [Hr4 [Hrep4 Ht4]]]].
  rewrite length_app, marked_pre_len in Ht4.
  exists tp4; split; [| exact Hrep4].
  exists (t1 + (t2 + ((tch + 1) + t4))); split.
  - unfold mark_first_tree.
    eapply tmpr_seq; [exact Hr1 | eapply tmpr_seq; [exact Hr2 | eapply tmpr_seq; [exact Hwh_fin | exact Hr4]]].
  - assert (t1 <= 10 * K * M_tot) by (eapply Nat.le_trans; [exact Ht1 | apply Nat.mul_le_mono; unfold M_tot; lia]).
    assert (t2 <= 8 * K * M_tot) by (eapply Nat.le_trans; [exact Ht2 | apply Nat.mul_le_mono; unfold M_tot; lia]).
    assert (t4 <= 14 * K * M_tot) by (eapply Nat.le_trans; [exact Ht4 | apply Nat.mul_le_mono; unfold M_tot; lia]).
    assert (1 <= 2 * K * M_tot) by (change 1 with (1 * 1 * 1); apply mul3_mono; [lia | lia | unfold M_tot; lia]).
    rewrite Nat.mul_add_distr_l, Nat.mul_1_r.
    assert (40 * K * M_tot * sz a <= 60 * K * M_tot * sz a) by (apply mul3_mono; lia).
    replace (60 * K * M_tot) with (10 * K * M_tot + 8 * K * M_tot + 14 * K * M_tot + 2 * K * M_tot + 26 * K * M_tot)
      by (rewrite <- !Nat.mul_add_distr_r; f_equal; lia).
    lia.
Qed.

(** 3) unmark_step_R: scans across marked_pre u ({10, 11}), restoring {3, 4} onto left *)
Definition unmark_step_R (K : nat) : TMProg :=
  TMP_While is_10_11
    (TMP_If 10
      (TMP_Seq (TMP_Act 3 Stay) (tmp_move K MoveR))
      (TMP_Seq (TMP_Act 4 Stay) (tmp_move K MoveR))).

Lemma unmark_step_R_wf : forall K, 14 <= K -> tmp_wf_b K (unmark_step_R K) = true.
Proof. intros; unfold unmark_step_R; solve_tmp_wf. Qed.

Lemma unmark_step_R_spec : forall K u rest L0 tp,
  14 <= K ->
  (forall x, In x u -> x = 3 \/ x = 4) ->
  (forall x, In x rest -> 1 <= x /\ x < K) ->
  is_10_11 (List.hd 0 rest) = false ->
  tape_represents L0 (map (fun s => if s =? 3 then 10 else 11) u ++ rest) tp ->
  exists tp',
    tmp_runs_le K (unmark_step_R K) tp tp' (3 * K * (length u + 1)) /\
    tape_represents (rev u ++ L0) rest tp'.
Proof.
  intros K u; induction u as [| a u IH]; intros rest L0 tp HK Hu Hrest Hhd Hrep;
    cbn [app rev length map Nat.add] in *.
  - destruct rest as [| b rest']; simpl in Hhd.
    + destruct Hrep as [z [-> Hz]].
      exists (L0, 0, z); split;
        [exists 1; split; [apply tmpr_while_false; [lia | exact Hhd] | lia]
        | exists z; split; [reflexivity | exact Hz]].
    + destruct (Hrest b (or_introl eq_refl)) as [_ HbK].
      destruct Hrep as [z [-> Hz]].
      exists (L0, b, rest' ++ z); split;
        [exists 1; split; [apply tmpr_while_false; [lia | exact Hhd] | lia]
        | exists z; split; [reflexivity | exact Hz]].
  - set (ma := if a =? 3 then 10 else 11).
    fold ma in Hrep.
    destruct tp as [[l0 h0] r0].
    destruct (tape_represents_head _ _ _ _ _ Hrep) as [_ Eh0]; simpl in Eh0; subst h0.
    assert (Ha34 : a = 3 \/ a = 4) by (exact (Hu a (or_introl eq_refl))).
    destruct (tmp_set_head_spec K a ma L0 (map (fun s => if s =? 3 then 10 else 11) u ++ rest)
                (l0, ma, r0) ltac:(lia) ltac:(unfold ma; destruct Ha34 as [-> | ->]; simpl; lia)
                ltac:(destruct Ha34; lia) ltac:(destruct Ha34; lia) Hrep)
      as [tp1 [t1 [Hr1 [Hrep1 Ht1]]]].
    destruct (tmp_step_R_spec K a L0 (map (fun s => if s =? 3 then 10 else 11) u ++ rest)
                tp1 ltac:(destruct Ha34; lia) Hrep1)
      as [tp2 [t2 [Hr2 [Hrep2 Ht2]]]].
    destruct (IH rest (a :: L0) tp2 HK (fun x Hx => Hu x (or_intror Hx)) Hrest Hhd Hrep2)
      as [tp3 [[t3 [Hr3 Ht3]] Hrep3]].
    exists tp3; split.
    + exists (1 + (1 + (t1 + t2)) + t3); split.
      * eapply tmpr_while_true;
          [unfold ma; destruct Ha34 as [-> | ->]; simpl; lia
          | unfold ma; destruct Ha34 as [-> | ->]; reflexivity
          | unfold ma; destruct Ha34 as [-> | ->]; simpl in *;
              [apply tmpr_if_true; [lia | reflexivity | eapply tmpr_seq; [exact Hr1 | exact Hr2]]
              | apply tmpr_if_false; [lia | lia | eapply tmpr_seq; [exact Hr1 | exact Hr2]]]
          | exact Hr3].
      * rewrite Nat.mul_succ_r; lia.
    + rewrite <- app_assoc; simpl; exact Hrep3.
Qed.

(** 4) dup_to_left: duplicates word u (over {3, 4}) onto left as rev u:
       tape_represents L0 u -> tape_represents (rev u ++ L0) u *)
Definition dup_step_body (K Base : nat) : TMProg :=
  TMP_If 3
    (TMP_Seq (TMP_Act 10 Stay)
      (TMP_Seq (pull_L_pred K is_10_11)
        (TMP_Seq (push_left_1 K Base 3)
          (TMP_Seq (tmp_move K MoveR) (push_R_pred K is_10_11)))))
    (TMP_Seq (TMP_Act 11 Stay)
      (TMP_Seq (pull_L_pred K is_10_11)
        (TMP_Seq (push_left_1 K Base 4)
          (TMP_Seq (tmp_move K MoveR) (push_R_pred K is_10_11))))).

Definition dup_to_left (K Base : nat) : TMProg :=
  TMP_Seq (push_left_1 K Base 8)
    (TMP_Seq (TMP_While is_34 (dup_step_body K Base))
      (TMP_Seq (pull_L_pred K is_10_11)
        (TMP_Seq (tmp_move K MoveR)
          (TMP_Seq (unmark_step_R K)
            (TMP_Seq (pull_L_pred K is_34) (drop_head_1 K Base)))))).

Lemma dup_to_left_wf : forall K Base,
  K = 2 * Base -> 14 <= Base ->
  tmp_wf_b K (dup_to_left K Base) = true.
Proof.
  intros K Base HK HB; unfold dup_to_left, dup_step_body;
    step_wf_sub; apply unmark_step_R_wf; lia.
Qed.

Lemma dup_to_left_spec : forall K Base u L0 tp,
  K = 2 * Base -> 14 <= Base ->
  (forall x, In x u -> x = 3 \/ x = 4) ->
  tape_represents L0 u tp ->
  let M_tot := 2 * length u + 15 in
  exists tp',
    tmp_runs_le K (dup_to_left K Base) tp tp'
      (40 * K * M_tot * (length u + 2)) /\
    tape_represents (rev u ++ L0) u tp'.
Proof.
  intros K Base u L0 tp HK HB Hu Hrep M_tot.
  assert (HuB : forall x, In x u -> 1 <= x /\ x < Base)
    by (intros x Hx; destruct (Hu x Hx); lia).
  destruct (push_left_1_spec K Base 8 L0 u tp HK ltac:(lia) HuB Hrep)
    as [tp1 [t1 [Hr1 [Hrep1 Ht1]]]].
  set (mk := fun s => if s =? 3 then 10 else 11).
  assert (Hloop : forall rem pref L_acc tp_in,
    (forall x, In x rem -> x = 3 \/ x = 4) ->
    (forall x, In x pref -> x = 3 \/ x = 4) ->
    length pref + length rem + 10 <= M_tot ->
    tape_represents (rev (map mk pref) ++ 8 :: L_acc) rem tp_in ->
    exists tp_out,
      tmp_runs_le K (TMP_While is_34 (dup_step_body K Base)) tp_in tp_out
        (20 * K * M_tot * (length rem + 1)) /\
      tape_represents (rev (map mk (pref ++ rem)) ++ 8 :: rev rem ++ L_acc) [] tp_out).
  { induction rem as [| a rem IH]; intros pref L_acc tp_in Hrem Hpref HM Hrin;
      cbn [app rev length map Nat.add] in *.
    - rewrite app_nil_r; destruct Hrin as [z [-> Hz]].
      exists (rev (map mk pref) ++ 8 :: L_acc, 0, z); split;
        [exists 1; split; [apply tmpr_while_false; [lia | reflexivity] |]
        | exists z; split; [reflexivity | exact Hz]].
      assert (1 * 1 * 1 <= 20 * K * M_tot * (0 + 1)) by (apply mul3_mono; [lia | unfold M_tot; lia | lia]); lia.
    - assert (Ha34 : a = 3 \/ a = 4) by (exact (Hrem a (or_introl eq_refl))).
      destruct tp_in as [[li hi] ri].
      destruct (tape_represents_head _ _ _ _ _ Hrin) as [_ Ehi]; simpl in Ehi; subst hi.
      set (ma := mk a).
      destruct (tmp_set_head_spec K ma a (rev (map mk pref) ++ 8 :: L_acc) rem (li, a, ri)
                  ltac:(lia) ltac:(destruct Ha34; lia)
                  ltac:(unfold ma, mk; destruct Ha34 as [-> | ->]; simpl; lia)
                  ltac:(unfold ma, mk; destruct Ha34 as [-> | ->]; simpl; lia) Hrin)
        as [tpa [ta [Hra [Hrepa Hta]]]].
      assert (Hmk_p : forall x, In x (rev (map mk pref)) -> 1 <= x /\ x < K /\ is_10_11 x = true).
      { intros x Hx; apply in_rev in Hx; apply in_map_iff in Hx as [s [<- Hs]].
        unfold mk; destruct (s =? 3); repeat split; try lia; reflexivity. }
      assert (Hma_rem_K : forall x, In x (ma :: rem) -> 1 <= x /\ x < K).
      { intros x [<- | Hx];
          [unfold ma, mk; destruct Ha34 as [-> | ->]; simpl; lia
          | destruct (Hrem x (or_intror Hx)); lia]. }
      destruct (pull_L_pred_spec K is_10_11 (rev (map mk pref)) 8 L_acc (ma :: rem) tpa
                  ltac:(lia) ltac:(lia) eq_refl Hmk_p Hma_rem_K Hrepa)
        as [tpp [[tp_l [Hrp Htp_l]] Hrepp]].
      rewrite rev_involutive in Hrepp.
      rewrite length_rev, length_map in Htp_l.
      assert (H8_bnd : forall x, In x (8 :: map mk pref ++ ma :: rem) -> 1 <= x /\ x < Base).
      { intros x [<- | Hx]; [lia |].
        apply in_app_or in Hx as [Hx | [<- | Hx]].
        - apply in_map_iff in Hx as [s [<- _]]; unfold mk; destruct (s =? 3); lia.
        - unfold ma, mk; destruct Ha34 as [-> | ->]; simpl; lia.
        - destruct (Hrem x (or_intror Hx)); lia. }
      destruct (push_left_1_spec K Base a L_acc (8 :: map mk pref ++ ma :: rem) tpp
                  HK ltac:(destruct Ha34; lia) H8_bnd Hrepp)
        as [tp_pl [t_pl [Hr_pl [Hrep_pl Ht_pl]]]].
      cbn [length] in Ht_pl; rewrite !length_app, length_map in Ht_pl; cbn [length] in Ht_pl.
      destruct (tmp_step_R_spec K 8 (a :: L_acc) (map mk pref ++ ma :: rem) tp_pl ltac:(lia) Hrep_pl)
        as [tp_sr [t_sr [Hr_sr [Hrep_sr Ht_sr]]]].
      replace (map mk pref ++ ma :: rem) with ((map mk pref ++ [ma]) ++ rem) in Hrep_sr
        by (rewrite <- app_assoc; reflexivity).
      assert (Hmk1_p : forall x, In x (map mk pref ++ [ma]) -> 1 <= x /\ x < K /\ is_10_11 x = true).
      { intros x Hx; apply in_app_or in Hx as [Hx | [<- | []]].
        - apply in_map_iff in Hx as [s [<- _]]; unfold mk; destruct (s =? 3); repeat split; try lia; reflexivity.
        - unfold ma, mk; destruct Ha34 as [-> | ->]; simpl; repeat split; try lia; reflexivity. }
      assert (HremK : forall x, In x rem -> 1 <= x /\ x < K)
        by (intros x Hx; destruct (Hrem x (or_intror Hx)); lia).
      assert (Hhd_rem : is_10_11 (List.hd 0 rem) = false)
        by (destruct rem as [| b rem']; [reflexivity | destruct (Hrem b (or_intror (or_introl eq_refl))) as [-> | ->]; reflexivity]).
      destruct (push_R_pred_spec K is_10_11 (map mk pref ++ [ma]) rem (8 :: a :: L_acc) tp_sr
                  ltac:(lia) Hmk1_p HremK Hhd_rem Hrep_sr)
        as [tp_pr [[t_pr [Hr_pr Ht_pr]] Hrep_pr]].
      rewrite length_app, length_map in Ht_pr; cbn [length] in Ht_pr.
      replace (map mk pref ++ [ma]) with (map mk (pref ++ [a])) in Hrep_pr
        by (rewrite map_app; reflexivity).
      assert (Hpref' : forall x, In x (pref ++ [a]) -> x = 3 \/ x = 4)
        by (intros x Hx; apply in_app_or in Hx as [Hx | [<- | []]]; [exact (Hpref x Hx) | exact Ha34]).
      assert (HM' : length (pref ++ [a]) + length rem + 10 <= M_tot)
        by (rewrite length_app; simpl; lia).
      destruct (IH (pref ++ [a]) (a :: L_acc) tp_pr (fun x Hx => Hrem x (or_intror Hx)) Hpref' HM' Hrep_pr)
        as [tp_out [[t_rec [Hr_rec Ht_rec]] Hrep_out]].
      exists tp_out; split.
      + exists (1 + (1 + (ta + (tp_l + (t_pl + (t_sr + t_pr))))) + t_rec); split.
        * eapply tmpr_while_true;
            [destruct Ha34; lia | destruct Ha34 as [-> | ->]; reflexivity | | exact Hr_rec].
          unfold dup_step_body, ma, mk in *; destruct Ha34 as [-> | ->]; simpl in *;
            [apply tmpr_if_true; [lia | reflexivity |] | apply tmpr_if_false; [lia | lia |]];
            (eapply tmpr_seq; [exact Hra | eapply tmpr_seq; [exact Hrp |
             eapply tmpr_seq; [exact Hr_pl | eapply tmpr_seq; [exact Hr_sr | exact Hr_pr]]]]).
        * assert (tp_l <= 2 * K * M_tot) by (eapply Nat.le_trans; [exact Htp_l | apply Nat.mul_le_mono; lia]).
          assert (t_pl <= 10 * K * M_tot) by (eapply Nat.le_trans; [exact Ht_pl | apply Nat.mul_le_mono; lia]).
          assert (t_pr <= 2 * K * M_tot) by (eapply Nat.le_trans; [exact Ht_pr | apply Nat.mul_le_mono; lia]).
          assert (2 * K <= 6 * K * M_tot)
            by (replace (2 * K) with ((2 * K) * 1) at 1 by lia; apply Nat.mul_le_mono; [lia | unfold M_tot; lia]).
          replace (20 * K * M_tot * S (length rem + 1))
            with (20 * K * M_tot * (length rem + 1) + 20 * K * M_tot)
            by (rewrite Nat.mul_succ_r; reflexivity).
          replace (20 * K * M_tot) with (2 * K * M_tot + 10 * K * M_tot + 2 * K * M_tot + 6 * K * M_tot) at 2
            by (rewrite <- !Nat.mul_add_distr_r; f_equal; lia).
          lia.
      + replace ((pref ++ [a]) ++ rem) with (pref ++ a :: rem) in Hrep_out
          by (rewrite <- app_assoc; reflexivity).
        rewrite <- app_assoc; cbn [app]; exact Hrep_out. }
  assert (Hrep1' : tape_represents (rev (map mk []) ++ 8 :: L0) u tp1) by (simpl; exact Hrep1).
  destruct (Hloop u [] L0 tp1 Hu (fun x Hx => False_ind _ Hx) ltac:(unfold M_tot; simpl; lia) Hrep1')
    as [tp2 [[t2 [Hr2 Ht2]] Hrep2]]; simpl in Hrep2.
  assert (Hrev_mk : forall x, In x (rev (map mk u)) -> 1 <= x /\ x < K /\ is_10_11 x = true).
  { intros x Hx; apply in_rev in Hx; apply in_map_iff in Hx as [s [<- _]].
    unfold mk; destruct (s =? 3); repeat split; try lia; reflexivity. }
  destruct (pull_L_pred_spec K is_10_11 (rev (map mk u)) 8 (rev u ++ L0) [] tp2
              ltac:(lia) ltac:(lia) eq_refl Hrev_mk (fun x Hx => False_ind _ Hx) Hrep2)
    as [tp3 [[t3 [Hr3 Ht3]] Hrep3]].
  rewrite rev_involutive, app_nil_r in Hrep3.
  rewrite length_rev, length_map in Ht3.
  destruct (tmp_step_R_spec K 8 (rev u ++ L0) (map mk u) tp3 ltac:(lia) Hrep3)
    as [tp4 [t4 [Hr4 [Hrep4 Ht4]]]].
  rewrite <- (app_nil_r (map mk u)) in Hrep4.
  destruct (unmark_step_R_spec K u [] (8 :: rev u ++ L0) tp4 ltac:(lia) Hu
              (fun x Hx => False_ind _ Hx) eq_refl Hrep4)
    as [tp5 [[t5 [Hr5 Ht5]] Hrep5]].
  assert (Hrev_u : forall x, In x (rev u) -> 1 <= x /\ x < K /\ is_34 x = true)
    by (intros x Hx; apply in_rev in Hx; destruct (Hu x Hx) as [-> | ->]; repeat split; try lia; reflexivity).
  destruct (pull_L_pred_spec K is_34 (rev u) 8 (rev u ++ L0) [] tp5
              ltac:(lia) ltac:(lia) eq_refl Hrev_u (fun x Hx => False_ind _ Hx) Hrep5)
    as [tp6 [[t6 [Hr6 Ht6]] Hrep6]].
  rewrite rev_involutive, app_nil_r in Hrep6.
  rewrite length_rev in Ht6.
  destruct (drop_head_1_spec K Base 8 (rev u ++ L0) u tp6 HK ltac:(lia) ltac:(lia) HuB Hrep6)
    as [tp7 [t7 [Hr7 [Hrep7 Ht7]]]].
  exists tp7; split; [| exact Hrep7].
  exists (t1 + (t2 + (t3 + (t4 + (t5 + (t6 + t7)))))); split.
  - unfold dup_to_left.
    eapply tmpr_seq; [exact Hr1 | eapply tmpr_seq; [exact Hr2 | eapply tmpr_seq; [exact Hr3 |
    eapply tmpr_seq; [exact Hr4 | eapply tmpr_seq; [exact Hr5 | eapply tmpr_seq; [exact Hr6 | exact Hr7]]]]]].
  - assert (t1 <= 10 * K * M_tot) by (eapply Nat.le_trans; [exact Ht1 | apply Nat.mul_le_mono; unfold M_tot; lia]).
    assert (t3 <= 2 * K * M_tot) by (eapply Nat.le_trans; [exact Ht3 | apply Nat.mul_le_mono; unfold M_tot; lia]).
    assert (t5 <= 3 * K * M_tot) by (eapply Nat.le_trans; [exact Ht5 | apply Nat.mul_le_mono; unfold M_tot; lia]).
    assert (t6 <= 2 * K * M_tot) by (eapply Nat.le_trans; [exact Ht6 | apply Nat.mul_le_mono; unfold M_tot; lia]).
    assert (t7 <= 12 * K * M_tot) by (eapply Nat.le_trans; [exact Ht7 | apply Nat.mul_le_mono; unfold M_tot; lia]).
    assert (2 * K <= 5 * K * M_tot)
      by (replace (2 * K) with ((2 * K) * 1) at 1 by lia; apply Nat.mul_le_mono; [lia | unfold M_tot; lia]).
    replace (40 * K * M_tot * (length u + 2))
      with (40 * K * M_tot * (length u + 1) + 40 * K * M_tot)
      by (replace (length u + 2) with (S (length u + 1)) by lia; rewrite Nat.mul_succ_r; reflexivity).
    assert (20 * K * M_tot * (length u + 1) <= 40 * K * M_tot * (length u + 1))
      by (apply mul3_mono; lia).
    replace (40 * K * M_tot)
      with (10 * K * M_tot + 2 * K * M_tot + 3 * K * M_tot + 2 * K * M_tot + 12 * K * M_tot + 5 * K * M_tot + 6 * K * M_tot) at 2
      by (rewrite <- !Nat.mul_add_distr_r; f_equal; lia).
    lia.
Qed.

(** 5) swap_xy_prog: from tape_represents L0 (9 :: ux ++ 10 :: uy) (where ux, uy over {3, 4}),
       produces tape_represents (7 :: rev uy ++ 9 :: L0) (tag :: ux) *)
Definition swap_xy_step (K Base : nat) : TMProg :=
  TMP_If 3
    (TMP_Seq (drop_head_1 K Base)
      (TMP_Seq (pull_L_pred K is_34_10)
        (TMP_Seq (push_left_1 K Base 3)
          (TMP_Seq (tmp_move K MoveR)
            (TMP_Seq (push_R_pred K is_34) (tmp_move K MoveR))))))
    (TMP_Seq (drop_head_1 K Base)
      (TMP_Seq (pull_L_pred K is_34_10)
        (TMP_Seq (push_left_1 K Base 4)
          (TMP_Seq (tmp_move K MoveR)
            (TMP_Seq (push_R_pred K is_34) (tmp_move K MoveR)))))).

Definition swap_xy_prog (K Base tag : nat) : TMProg :=
  TMP_Seq (tmp_move K MoveR)
    (TMP_Seq (push_left_1 K Base 8)
      (TMP_Seq (push_R_pred K is_34)
        (TMP_Seq (tmp_move K MoveR)
          (TMP_Seq (TMP_While is_34 (swap_xy_step K Base))
            (TMP_Seq (tmp_move K MoveL)
              (TMP_Seq (drop_head_1 K Base)
                (TMP_Seq (pull_L_pred K is_34)
                  (TMP_Seq (TMP_Act tag Stay) (push_left_1 K Base 7))))))))).

Lemma swap_xy_prog_wf : forall K Base tag,
  K = 2 * Base -> 14 <= Base -> 1 <= tag < Base ->
  tmp_wf_b K (swap_xy_prog K Base tag) = true.
Proof.
  intros K Base tag HK HB Htag; unfold swap_xy_prog, swap_xy_step; step_wf_sub.
Qed.

Lemma swap_xy_prog_spec : forall K Base tag ux uy L0 tp,
  K = 2 * Base -> 14 <= Base -> 1 <= tag < Base ->
  (forall x, In x ux -> x = 3 \/ x = 4) ->
  (forall x, In x uy -> x = 3 \/ x = 4) ->
  tape_represents L0 (9 :: ux ++ 10 :: uy) tp ->
  let M_tot := length ux + length uy + 15 in
  exists tp',
    tmp_runs_le K (swap_xy_prog K Base tag) tp tp'
      (50 * K * M_tot * (length uy + 2)) /\
    tape_represents (7 :: rev uy ++ 9 :: L0) (tag :: ux) tp'.
Proof.
  intros K Base tag ux uy L0 tp HK HB Htag Hux Huy Hrep M_tot.
  destruct (tmp_step_R_spec K 9 L0 (ux ++ 10 :: uy) tp ltac:(lia) Hrep)
    as [tp1 [t1 [Hr1 [Hrep1 Ht1]]]].
  assert (Hx10y_B : forall x, In x (ux ++ 10 :: uy) -> 1 <= x /\ x < Base).
  { intros x Hx; apply in_app_or in Hx as [Hx | [<- | Hx]];
      [destruct (Hux x Hx) | | destruct (Huy x Hx)]; lia. }
  destruct (push_left_1_spec K Base 8 (9 :: L0) (ux ++ 10 :: uy) tp1 HK ltac:(lia) Hx10y_B Hrep1)
    as [tp2 [t2 [Hr2 [Hrep2 Ht2]]]].
  rewrite length_app in Ht2; cbn [length] in Ht2.
  assert (Hux_p : forall x, In x ux -> 1 <= x /\ x < K /\ is_34 x = true)
    by (intros x Hx; destruct (Hux x Hx) as [-> | ->]; repeat split; try lia; reflexivity).
  assert (H10y_K : forall x, In x (10 :: uy) -> 1 <= x /\ x < K)
    by (intros x [<- | Hx]; [lia | destruct (Huy x Hx); lia]).
  destruct (push_R_pred_spec K is_34 ux (10 :: uy) (8 :: 9 :: L0) tp2 ltac:(lia) Hux_p H10y_K eq_refl Hrep2)
    as [tp3 [[t3 [Hr3 Ht3]] Hrep3]].
  destruct (tmp_step_R_spec K 10 (rev ux ++ 8 :: 9 :: L0) uy tp3 ltac:(lia) Hrep3)
    as [tp4 [t4 [Hr4 [Hrep4 Ht4]]]].
  assert (Hloop : forall y_rem L_y tp_in,
    (forall x, In x y_rem -> x = 3 \/ x = 4) ->
    length ux + length y_rem + 10 <= M_tot ->
    tape_represents (10 :: rev ux ++ 8 :: L_y) y_rem tp_in ->
    exists tp_out,
      tmp_runs_le K (TMP_While is_34 (swap_xy_step K Base)) tp_in tp_out
        (30 * K * M_tot * (length y_rem + 1)) /\
      tape_represents (10 :: rev ux ++ 8 :: rev y_rem ++ L_y) [] tp_out).
  { induction y_rem as [| a y_rem IH]; intros L_y tp_in Hy HM Hrin;
      cbn [app rev length map Nat.add] in *.
    - destruct Hrin as [z [-> Hz]].
      exists (10 :: rev ux ++ 8 :: L_y, 0, z); split;
        [exists 1; split; [apply tmpr_while_false; [lia | reflexivity] |]
        | exists z; split; [reflexivity | exact Hz]].
      assert (1 * 1 * 1 <= 30 * K * M_tot * (0 + 1)) by (apply mul3_mono; [lia | unfold M_tot; lia | lia]); lia.
    - assert (Ha34 : a = 3 \/ a = 4) by (exact (Hy a (or_introl eq_refl))).
      assert (HyrB : forall x, In x y_rem -> 1 <= x /\ x < Base)
        by (intros x Hx; destruct (Hy x (or_intror Hx)); lia).
      destruct tp_in as [[li hi] ri].
      destruct (tape_represents_head _ _ _ _ _ Hrin) as [_ Ehi]; simpl in Ehi; subst hi.
      destruct (drop_head_1_spec K Base a (10 :: rev ux ++ 8 :: L_y) y_rem (li, a, ri)
                  HK ltac:(lia) ltac:(destruct Ha34; lia) HyrB Hrin)
        as [tpd [td [Hrd [Hrepd Htd]]]].
      change (10 :: rev ux ++ 8 :: L_y) with ((10 :: rev ux) ++ 8 :: L_y) in Hrepd.
      assert (H10rx : forall x, In x (10 :: rev ux) -> 1 <= x /\ x < K /\ is_34_10 x = true).
      { intros x [<- | Hx]; [repeat split; try lia; reflexivity |].
        apply in_rev in Hx; destruct (Hux x Hx) as [-> | ->]; repeat split; try lia; reflexivity. }
      assert (HyrK : forall x, In x y_rem -> 1 <= x /\ x < K)
        by (intros x Hx; destruct (Hy x (or_intror Hx)); lia).
      destruct (pull_L_pred_spec K is_34_10 (10 :: rev ux) 8 L_y y_rem tpd
                  ltac:(lia) ltac:(lia) eq_refl H10rx HyrK Hrepd)
        as [tpp [[tp_l [Hrp Htp_l]] Hrepp]].
      simpl in Hrepp; rewrite rev_involutive, <- app_assoc in Hrepp; simpl in Hrepp.
      cbn [length] in Htp_l; rewrite length_rev in Htp_l.
      assert (H8_b : forall x, In x (8 :: ux ++ 10 :: y_rem) -> 1 <= x /\ x < Base).
      { intros x [<- | Hx]; [lia | apply in_app_or in Hx as [Hx | [<- | Hx]];
          [destruct (Hux x Hx) | | destruct (Hy x (or_intror Hx))]; lia]. }
      destruct (push_left_1_spec K Base a L_y (8 :: ux ++ 10 :: y_rem) tpp
                  HK ltac:(destruct Ha34; lia) H8_b Hrepp)
        as [tp_pl [t_pl [Hr_pl [Hrep_pl Ht_pl]]]].
      cbn [length] in Ht_pl; rewrite length_app in Ht_pl; cbn [length] in Ht_pl.
      destruct (tmp_step_R_spec K 8 (a :: L_y) (ux ++ 10 :: y_rem) tp_pl ltac:(lia) Hrep_pl)
        as [tp_r1 [t_r1 [Hr_r1 [Hrep_r1 Ht_r1]]]].
      assert (H10yrK : forall x, In x (10 :: y_rem) -> 1 <= x /\ x < K)
        by (intros x [<- | Hx]; [lia | destruct (Hy x (or_intror Hx)); lia]).
      destruct (push_R_pred_spec K is_34 ux (10 :: y_rem) (8 :: a :: L_y) tp_r1
                  ltac:(lia) Hux_p H10yrK eq_refl Hrep_r1)
        as [tp_pr [[t_pr [Hr_pr Ht_pr]] Hrep_pr]].
      destruct (tmp_step_R_spec K 10 (rev ux ++ 8 :: a :: L_y) y_rem tp_pr ltac:(lia) Hrep_pr)
        as [tp_r2 [t_r2 [Hr_r2 [Hrep_r2 Ht_r2]]]].
      destruct (IH (a :: L_y) tp_r2 (fun x Hx => Hy x (or_intror Hx)) ltac:(lia) Hrep_r2)
        as [tp_out [[t_rec [Hr_rec Ht_rec]] Hrep_out]].
      exists tp_out; split.
      + exists (1 + (1 + (td + (tp_l + (t_pl + (t_r1 + (t_pr + t_r2)))))) + t_rec); split.
        * eapply tmpr_while_true;
            [destruct Ha34; lia | destruct Ha34 as [-> | ->]; reflexivity | | exact Hr_rec].
          unfold swap_xy_step; destruct Ha34 as [-> | ->];
            [apply tmpr_if_true; [lia | reflexivity |] | apply tmpr_if_false; [lia | lia |]];
            (eapply tmpr_seq; [exact Hrd | eapply tmpr_seq; [exact Hrp |
             eapply tmpr_seq; [exact Hr_pl | eapply tmpr_seq; [exact Hr_r1 |
             eapply tmpr_seq; [exact Hr_pr | exact Hr_r2]]]]]).
        * assert (td <= 12 * K * M_tot) by (eapply Nat.le_trans; [exact Htd | apply Nat.mul_le_mono; lia]).
          assert (tp_l <= 2 * K * M_tot) by (eapply Nat.le_trans; [exact Htp_l | apply Nat.mul_le_mono; lia]).
          assert (t_pl <= 10 * K * M_tot) by (eapply Nat.le_trans; [exact Ht_pl | apply Nat.mul_le_mono; lia]).
          assert (t_pr <= 2 * K * M_tot) by (eapply Nat.le_trans; [exact Ht_pr | apply Nat.mul_le_mono; lia]).
          assert (3 * K <= 4 * K * M_tot)
            by (replace (3 * K) with ((3 * K) * 1) at 1 by lia; apply Nat.mul_le_mono; [lia | unfold M_tot; lia]).
          replace (30 * K * M_tot * S (length y_rem + 1))
            with (30 * K * M_tot * (length y_rem + 1) + 30 * K * M_tot)
            by (rewrite Nat.mul_succ_r; reflexivity).
          replace (30 * K * M_tot) with (12 * K * M_tot + 2 * K * M_tot + 10 * K * M_tot + 2 * K * M_tot + 4 * K * M_tot) at 2
            by (rewrite <- !Nat.mul_add_distr_r; f_equal; lia).
          lia.
      + rewrite <- app_assoc; simpl; exact Hrep_out. }
  destruct (Hloop uy (9 :: L0) tp4 Huy ltac:(unfold M_tot; lia) Hrep4)
    as [tp5 [[t5 [Hr5 Ht5]] Hrep5]].
  destruct (tmp_step_L_spec K 10 (rev ux ++ 8 :: rev uy ++ 9 :: L0) [] tp5
              ltac:(lia) ltac:(lia) (fun x Hx => False_ind _ Hx) Hrep5)
    as [tp6 [t6 [Hr6 [Hrep6 Ht6]]]].
  destruct (drop_head_1_spec K Base 10 (rev ux ++ 8 :: rev uy ++ 9 :: L0) [] tp6
              HK ltac:(lia) ltac:(lia) (fun x Hx => False_ind _ Hx) Hrep6)
    as [tp7 [t7 [Hr7 [Hrep7 Ht7]]]].
  assert (Hrx_p : forall x, In x (rev ux) -> 1 <= x /\ x < K /\ is_34 x = true)
    by (intros x Hx; apply in_rev in Hx; destruct (Hux x Hx) as [-> | ->]; repeat split; try lia; reflexivity).
  destruct (pull_L_pred_spec K is_34 (rev ux) 8 (rev uy ++ 9 :: L0) [] tp7
              ltac:(lia) ltac:(lia) eq_refl Hrx_p (fun x Hx => False_ind _ Hx) Hrep7)
    as [tp8 [[t8 [Hr8 Ht8]] Hrep8]].
  rewrite rev_involutive, app_nil_r in Hrep8; rewrite length_rev in Ht8.
  destruct (tmp_set_head_spec K tag 8 (rev uy ++ 9 :: L0) ux tp8
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hrep8)
    as [tp9 [t9 [Hr9 [Hrep9 Ht9]]]].
  assert (Htx_B : forall x, In x (tag :: ux) -> 1 <= x /\ x < Base)
    by (intros x [<- | Hx]; [lia | destruct (Hux x Hx); lia]).
  destruct (push_left_1_spec K Base 7 (rev uy ++ 9 :: L0) (tag :: ux) tp9 HK ltac:(lia) Htx_B Hrep9)
    as [tp10 [t10 [Hr10 [Hrep10 Ht10]]]]; cbn [length] in Ht7, Ht10.
  exists tp10; split; [| exact Hrep10].
  exists (t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + (t8 + (t9 + t10))))))))); split.
  - unfold swap_xy_prog.
    eapply tmpr_seq; [exact Hr1 | eapply tmpr_seq; [exact Hr2 | eapply tmpr_seq; [exact Hr3 |
    eapply tmpr_seq; [exact Hr4 | eapply tmpr_seq; [exact Hr5 | eapply tmpr_seq; [exact Hr6 |
    eapply tmpr_seq; [exact Hr7 | eapply tmpr_seq; [exact Hr8 | eapply tmpr_seq; [exact Hr9 | exact Hr10]]]]]]]]].
  - assert (t2 <= 10 * K * M_tot) by (eapply Nat.le_trans; [exact Ht2 | apply Nat.mul_le_mono; unfold M_tot; lia]).
    assert (t3 <= 2 * K * M_tot) by (eapply Nat.le_trans; [exact Ht3 | apply Nat.mul_le_mono; unfold M_tot; lia]).
    assert (t7 <= 4 * K * M_tot)
      by (assert (48 * K <= 4 * K * M_tot) by (replace (48 * K) with ((4 * K) * 12) by lia; apply Nat.mul_le_mono; [lia | unfold M_tot; lia]); lia).
    assert (t8 <= 2 * K * M_tot) by (eapply Nat.le_trans; [exact Ht8 | apply Nat.mul_le_mono; unfold M_tot; lia]).
    assert (t10 <= 10 * K * M_tot) by (eapply Nat.le_trans; [exact Ht10 | apply Nat.mul_le_mono; unfold M_tot; lia]).
    assert (4 * K <= 10 * K * M_tot)
      by (replace (4 * K) with ((4 * K) * 1) at 1 by lia; apply Nat.mul_le_mono; [lia | unfold M_tot; lia]).
    replace (50 * K * M_tot * (length uy + 2))
      with (50 * K * M_tot * (length uy + 1) + 50 * K * M_tot)
      by (replace (length uy + 2) with (S (length uy + 1)) by lia; rewrite Nat.mul_succ_r; reflexivity).
    assert (30 * K * M_tot * (length uy + 1) <= 50 * K * M_tot * (length uy + 1))
      by (apply mul3_mono; lia).
    replace (50 * K * M_tot)
      with (10 * K * M_tot + 2 * K * M_tot + 4 * K * M_tot + 2 * K * M_tot + 10 * K * M_tot + 10 * K * M_tot + 12 * K * M_tot) at 2
      by (rewrite <- !Nat.mul_add_distr_r; f_equal; lia).
    lia.
Qed.

(** 6) check_tt_prog: checks whether pre_data v = [4; 4; 3; 3; 3] (v = tt_),
       leaving head = 2 if v = tt_ and head = 1 if v <> tt_ *)
Fixpoint check_exact_word (K Base : nat) (pat : list nat) : TMProg :=
  match pat with
  | [] => TMP_If 0 (TMP_Act 2 Stay) (TMP_Act 1 Stay)
  | s :: pat' =>
      TMP_If s
        (TMP_Seq (drop_head_1 K Base) (check_exact_word K Base pat'))
        (TMP_Act 1 Stay)
  end.

Definition check_tt_prog (K Base : nat) : TMProg :=
  check_exact_word K Base [4; 4; 3; 3; 3].

Lemma check_tt_prog_wf : forall K Base,
  K = 2 * Base -> 14 <= Base ->
  tmp_wf_b K (check_tt_prog K Base) = true.
Proof.
  intros K Base HK HB; unfold check_tt_prog; cbn [check_exact_word]; step_wf_sub.
Qed.

Lemma check_exact_word_spec : forall K Base pat u L0 tp,
  K = 2 * Base -> 14 <= Base ->
  (forall x, In x pat -> 1 <= x /\ x < Base) ->
  (forall x, In x u -> 1 <= x /\ x < Base) ->
  tape_represents L0 u tp ->
  exists l' r' t,
    tmp_runs K (check_exact_word K Base pat) tp
      (l', if list_eq_dec Nat.eq_dec u pat then 2 else 1, r') t /\
    t <= 15 * K * (length pat + 1) * (length u + 5).
Proof.
  intros K Base pat; induction pat as [| s pat IH]; intros u L0 tp HK HB Hpat Hu Hrep;
    cbn [check_exact_word length Nat.add].
  - destruct u as [| a u']; cbn [length].
    + destruct Hrep as [z [-> Hz]].
      replace (if list_eq_dec Nat.eq_dec [] [] then 2 else 1) with 2
        by (destruct (list_eq_dec Nat.eq_dec (@nil nat) []); [reflexivity | exfalso; auto]).
      exists L0, z, 2; split.
      * apply tmpr_if_true; [lia | reflexivity | apply tmpr_act; lia].
      * assert (2 * 1 * 1 <= 15 * K * (0 + 1) * (0 + 5)) by (apply mul3_mono; lia); lia.
    + destruct (Hu a (or_introl eq_refl)) as [Ha1 HaB].
      destruct Hrep as [z [-> Hz]].
      replace (if list_eq_dec Nat.eq_dec (a :: u') [] then 2 else 1) with 1
        by (destruct (list_eq_dec Nat.eq_dec (a :: u') []); [discriminate | reflexivity]).
      exists L0, (u' ++ z), 2; split.
      * apply tmpr_if_false; [lia | lia | apply tmpr_act; lia].
      * assert (2 * 1 * 1 <= 15 * K * (0 + 1) * (S (length u') + 5)) by (apply mul3_mono; lia); lia.
  - destruct (Hpat s (or_introl eq_refl)) as [Hs1 HsB].
    destruct u as [| a u']; cbn [length].
    + destruct Hrep as [z [-> Hz]].
      replace (if list_eq_dec Nat.eq_dec [] (s :: pat) then 2 else 1) with 1
        by (destruct (list_eq_dec Nat.eq_dec [] (s :: pat)); [discriminate | reflexivity]).
      exists L0, z, 2; split.
      * apply tmpr_if_false; [lia | lia | apply tmpr_act; lia].
      * assert (2 * 1 * 1 <= 15 * K * S (length pat + 1) * (0 + 5)) by (apply mul3_mono; lia); lia.
    + destruct (Hu a (or_introl eq_refl)) as [Ha1 HaB].
      destruct (Nat.eq_dec a s) as [-> | Hne].
      * destruct tp as [[l0 h0] r0].
        destruct (tape_represents_head _ _ _ _ _ Hrep) as [_ Eh0]; simpl in Eh0; subst h0.
        destruct (drop_head_1_spec K Base s L0 u' (l0, s, r0) HK ltac:(lia) ltac:(lia)
                    (fun x Hx => Hu x (or_intror Hx)) Hrep)
          as [tp1 [t1 [Hr1 [Hrep1 Ht1]]]].
        destruct (IH u' L0 tp1 HK HB (fun x Hx => Hpat x (or_intror Hx))
                    (fun x Hx => Hu x (or_intror Hx)) Hrep1)
          as [l' [r' [t2 [Hr2 Ht2]]]].
        replace (if list_eq_dec Nat.eq_dec (s :: u') (s :: pat) then 2 else 1)
          with (if list_eq_dec Nat.eq_dec u' pat then 2 else 1)
          by (destruct (list_eq_dec Nat.eq_dec (s :: u') (s :: pat)) as [E1 | E1],
                       (list_eq_dec Nat.eq_dec u' pat) as [E2 | E2];
                try reflexivity; [injection E1; contradiction | subst u'; exfalso; exact (E1 eq_refl)]).
        exists l', r', (1 + (t1 + t2)); split.
        -- apply tmpr_if_true; [lia | reflexivity | eapply tmpr_seq; [exact Hr1 | exact Hr2]].
        -- assert (Ht1' : t1 <= 14 * K * (S (length u') + 5))
             by (eapply Nat.le_trans; [exact Ht1 | apply Nat.mul_le_mono; lia]).
           assert (Ht2' : t2 <= 15 * K * (length pat + 1) * (S (length u') + 5))
             by (eapply Nat.le_trans; [exact Ht2 | apply mul3_mono; lia]).
           replace (15 * K * S (length pat + 1) * (S (length u') + 5))
             with (15 * K * (length pat + 1) * (S (length u') + 5) + 15 * K * (S (length u') + 5))
             by (replace (15 * K * S (length pat + 1)) with (15 * K * (length pat + 1) + 15 * K)
                   by (rewrite Nat.mul_succ_r; reflexivity);
                 rewrite Nat.mul_add_distr_r; reflexivity).
           assert (1 <= K * (S (length u') + 5))
             by (change 1 with (1 * 1); apply Nat.mul_le_mono; lia).
           replace (15 * K * (S (length u') + 5))
             with (14 * K * (S (length u') + 5) + K * (S (length u') + 5))
             by (rewrite <- Nat.mul_add_distr_r; f_equal; lia).
           lia.
      * destruct Hrep as [z [-> Hz]].
        replace (if list_eq_dec Nat.eq_dec (a :: u') (s :: pat) then 2 else 1) with 1
          by (destruct (list_eq_dec Nat.eq_dec (a :: u') (s :: pat)) as [E | _];
                [injection E; contradiction | reflexivity]).
        exists L0, (u' ++ z), 2; split.
        -- apply tmpr_if_false; [lia | exact Hne | apply tmpr_act; lia].
        -- assert (2 * 1 * 1 <= 15 * K * S (length pat + 1) * (S (length u') + 5)) by (apply mul3_mono; lia); lia.
Qed.

Lemma check_tt_prog_spec : forall K Base v L0 tp,
  K = 2 * Base -> 14 <= Base ->
  tape_represents L0 (pre_data v) tp ->
  exists l' r' t,
    tmp_runs K (check_tt_prog K Base) tp
      (l', if data_eqb v tt_ then 2 else 1, r') t /\
    t <= 100 * K * (sz v + 6).
Proof.
  intros K Base v L0 tp HK HB Hrep.
  assert (Hpat : forall x, In x [4; 4; 3; 3; 3] -> 1 <= x /\ x < Base)
    by (intros x Hx; simpl in Hx; intuition lia).
  assert (Hv : forall x, In x (pre_data v) -> 1 <= x /\ x < Base)
    by (intros x Hx; destruct (pre_data_syms v x Hx); lia).
  destruct (check_exact_word_spec K Base [4; 4; 3; 3; 3] (pre_data v) L0 tp HK HB Hpat Hv Hrep)
    as [l' [r' [t [Hr Ht]]]].
  rewrite pre_data_len in Ht; cbn [length] in Ht.
  replace (if list_eq_dec Nat.eq_dec (pre_data v) [4; 4; 3; 3; 3] then 2 else 1)
    with (if data_eqb v tt_ then 2 else 1) in Hr.
  - exists l', r', t; split; [exact Hr |].
    replace (15 * K * 6) with (90 * K) in Ht by lia.
    eapply Nat.le_trans; [exact Ht | apply Nat.mul_le_mono; lia].
  - change [4; 4; 3; 3; 3] with (pre_data tt_).
    destruct (data_eqb v tt_) eqn:Ed, (list_eq_dec Nat.eq_dec (pre_data v) (pre_data tt_)) as [El | El];
      try reflexivity.
    + apply data_eqb_eq in Ed; subst v; exfalso; exact (El eq_refl).
    + apply pre_data_inj in El; subst v;
      assert (Et : data_eqb tt_ tt_ = true) by (apply data_eqb_eq; reflexivity); congruence.
Qed.

(** Stack & state tape layout and single small-step interpreter interp_step: *)
Definition enc_frame (subs : list prog) (f : Frame) : list nat :=
  match f with
  | Fr_Seq p => [12 + 2 * find_prog subs p]
  | Fr_Fork1 p x => (12 + 2 * find_prog subs p + 1) :: rev (pre_data x) ++ [9]
  | Fr_Fork2 y => 7 :: rev (pre_data y) ++ [9]
  end.

Definition enc_stack (subs : list prog) (k : list Frame) : list nat :=
  flat_map (enc_frame subs) k ++ [6].

Lemma enc_stack_top_not_34 : forall subs k,
  exists top k_tail,
    enc_stack subs k = top :: k_tail /\
    is_34 top = false.
Proof.
  intros subs [| [p | p x | y] k]; unfold enc_stack; simpl.
  - exists 6, []; split; reflexivity.
  - exists (12 + 2 * find_prog subs p), (flat_map (enc_frame subs) k ++ [6]);
      split; [reflexivity | unfold is_34; apply orb_false_iff; split; apply Nat.eqb_neq; lia].
  - exists (12 + 2 * find_prog subs p + 1), (rev (pre_data x) ++ 9 :: flat_map (enc_frame subs) k ++ [6]);
      split; [rewrite <- !app_assoc; simpl; reflexivity | unfold is_34; apply orb_false_iff; split; apply Nat.eqb_neq; lia].
  - exists 7, (rev (pre_data y) ++ 9 :: flat_map (enc_frame subs) k ++ [6]);
      split; [rewrite <- !app_assoc; simpl; reflexivity | reflexivity].
Qed.

Lemma enc_stack_syms : forall subs k,
  let Base := 12 + 2 * length subs in
  Forall (frame_wf subs) k ->
  forall x, In x (enc_stack subs k) -> 1 <= x /\ x < Base.
Proof.
  intros subs k Base Hwf.
  induction Hwf as [| f k Hf Hk IH]; intros x Hx; unfold enc_stack in *; simpl in Hx.
  - destruct Hx as [<- | []]; unfold Base; lia.
  - rewrite <- app_assoc in Hx; apply in_app_or in Hx as [Hx | Hx]; [| exact (IH x Hx)].
    destruct f as [p | p d | d]; simpl in *.
    + destruct Hx as [<- | []]; destruct (find_prog_spec subs p Hf); unfold Base; lia.
    + destruct (find_prog_spec subs p Hf).
      destruct Hx as [<- | Hx]; [unfold Base; lia |].
      apply in_app_or in Hx as [Hx | [<- | []]];
        [apply in_rev in Hx; destruct (pre_data_syms d x Hx); unfold Base; lia | unfold Base; lia].
    + destruct Hx as [<- | Hx]; [unfold Base; lia |].
      apply in_app_or in Hx as [Hx | [<- | []]];
        [apply in_rev in Hx; destruct (pre_data_syms d x Hx); unfold Base; lia | unfold Base; lia].
Qed.

Lemma ms_step_stack_grow : forall subs B st st',
  ms_curr_sz st <= B ->
  ms_step st = Some st' ->
  length (enc_stack subs (ms_stack st')) <= length (enc_stack subs (ms_stack st)) + B + 3.
Proof.
  intros subs B st st' Hsz Est.
  destruct st as [[| | | d | p1 p2 | p1 p2 | p1] k x | [| [p2 | p2 x | y] k] v];
    simpl in *; try discriminate;
    try (injection Est as <-; unfold enc_stack; simpl; rewrite !length_app, ?length_rev, ?pre_data_len; simpl; lia).
  destruct (data_eqb (hd x) L);
    injection Est as <-; unfold enc_stack; simpl; lia.
Qed.

Definition ms_right (subs : list prog) (st : MachState) : list nat :=
  match st with
  | MS_Eval p _ x => (12 + 2 * find_prog subs p) :: pre_data x
  | MS_Ret _ v => 5 :: pre_data v
  end.

Definition ms_rep (subs : list prog) (st : MachState) (tp : Tape) : Prop :=
  tape_represents (enc_stack subs (ms_stack st)) (ms_right subs st) tp.

(** Compile one evaluation branch for subprogram at index idx: *)
Definition eval_branch_prog (subs : list prog) (K Base idx : nat) : TMProg :=
  match nth idx subs Id with
  | Id => TMP_Act 5 Stay
  | Quote d =>
      TMP_Seq (clear_right K Base) (push_word K Base (5 :: pre_data d))
  | Seq p1 p2 =>
      let idx1 := find_prog subs p1 in
      let idx2 := find_prog subs p2 in
      TMP_Seq (TMP_Act (12 + 2 * idx1) Stay) (push_left_1 K Base (12 + 2 * idx2))
  | Fork p1 p2 =>
      let idx1 := find_prog subs p1 in
      let idx2 := find_prog subs p2 in
      TMP_Seq (drop_head_1 K Base)
        (TMP_Seq (push_left_1 K Base 9)
          (TMP_Seq (dup_to_left K Base)
            (TMP_Seq (push_left_1 K Base (12 + 2 * idx2 + 1))
                     (push_head_1 K Base (12 + 2 * idx1)))))
  | While p1 =>
      let idx1 := find_prog subs p1 in
      TMP_Seq (drop_head_1 K Base)
        (TMP_If 3
          (push_head_1 K Base 5)
          (TMP_Seq (tmp_move K MoveR)
            (TMP_If 3
              (TMP_Seq (tmp_move K MoveL) (push_head_1 K Base 5))
              (TMP_Seq (tmp_move K MoveL)
                (TMP_Seq (push_left_1 K Base (12 + 2 * idx))
                         (push_head_1 K Base (12 + 2 * idx1)))))))
  | Tl =>
      TMP_Seq (drop_head_1 K Base)
        (TMP_If 3
          (push_head_1 K Base 5)
          (TMP_Seq (drop_head_1 K Base)
            (TMP_Seq (mark_first_tree K Base)
              (TMP_Seq (drop_while_pred K Base is_10_11)
                       (push_head_1 K Base 5)))))
  | Hd =>
      TMP_Seq (drop_head_1 K Base)
        (TMP_If 3
          (push_head_1 K Base 5)
          (TMP_Seq (drop_head_1 K Base)
            (TMP_Seq (mark_first_tree K Base)
              (TMP_Seq (unmark_step_R K)
                (TMP_Seq (clear_right K Base)
                  (TMP_Seq (pull_L_pred K is_34)
                    (TMP_Seq (tmp_move K MoveR) (push_head_1 K Base 5))))))))
  end.

(** Return dispatch branch when head is top of enc_stack k (after drop_head_1 ;; step_L): *)
Definition ret_top_branch (subs : list prog) (K Base top : nat) : TMProg :=
  if top =? 6 then
    TMP_Seq (drop_head_1 K Base) (check_tt_prog K Base)
  else if top =? 7 then
    TMP_Seq (drop_head_1 K Base)
      (TMP_Seq (pull_L_pred K is_34)
        (TMP_Seq (TMP_Act 4 Stay) (push_head_1 K Base 5)))
  else if (12 <=? top) && (top <? Base) then
    if Nat.even (top - 12) then
      TMP_Nop
    else
      let idx := Nat.div2 (top - 13) in
      TMP_Seq (TMP_Act 10 Stay)
        (TMP_Seq (pull_L_pred K is_34)
                 (swap_xy_prog K Base (12 + 2 * idx)))
  else
    TMP_Nop.

Definition interp_step (subs : list prog) (K Base : nat) : TMProg :=
  TMP_If 5
    (TMP_Seq (drop_head_1 K Base)
      (TMP_Seq (tmp_move K MoveL)
               (tmp_switch Base 0 (ret_top_branch subs K Base))))
    (tmp_switch (length subs) 0
      (fun idx => TMP_If (12 + 2 * idx) (eval_branch_prog subs K Base idx) TMP_Nop)).

(** Use direct head-indexed switch over 0 .. Base - 1 for O(Base) dispatch! *)
Definition interp_head_branch (subs : list prog) (K Base h : nat) : TMProg :=
  if h =? 5 then
    TMP_Seq (drop_head_1 K Base)
      (TMP_Seq (tmp_move K MoveL)
               (tmp_switch Base 0 (ret_top_branch subs K Base)))
  else if (12 <=? h) && (h <? Base) && Nat.even (h - 12) then
    eval_branch_prog subs K Base (Nat.div2 (h - 12))
  else
    TMP_Nop.

Definition interp_step_fast (subs : list prog) (K Base : nat) : TMProg :=
  tmp_switch Base 0 (interp_head_branch subs K Base).

Lemma even_2m : forall m, Nat.even (2 * m) = true /\ Nat.div2 (2 * m) = m.
Proof.
  induction m as [| m [IHe IHd]]; simpl; [split; reflexivity |].
  replace (m + S (m + 0)) with (S (2 * m)) by lia.
  simpl. replace (m + (m + 0)) with (2 * m) in * by lia.
  rewrite IHe, IHd; split; reflexivity.
Qed.

Lemma odd_2m1 : forall m, Nat.even (2 * m + 1) = false /\ Nat.div2 (2 * m) = m.
Proof.
  intro m; destruct (even_2m m) as [He Hd].
  replace (2 * m + 1) with (S (2 * m)) by lia.
  rewrite Nat.even_succ; unfold Nat.odd; rewrite He; split; [reflexivity | exact Hd].
Qed.

Lemma eval_branch_prog_wf : forall p0 K Base idx,
  let subs := subprogs p0 in
  Base = 12 + 2 * length subs -> K = 2 * Base ->
  idx < length subs ->
  tmp_wf_b K (eval_branch_prog subs K Base idx) = true.
Proof.
  intros p0 K Base idx subs HBase HK Hidx.
  assert (Hin : In (nth idx subs Id) subs) by (apply nth_In; exact Hidx).
  assert (HB14 : 14 <= Base) by (unfold subs in *; destruct p0; simpl in *; lia).
  unfold eval_branch_prog.
  pose proof (subprogs_closed p0 (nth idx subs Id) Hin) as Hcl.
  destruct (nth idx subs Id) as [| | | d | p1 p2 | p1 p2 | p1].
  - step_wf_sub.
  - step_wf_sub; [apply mark_first_tree_wf; lia | apply unmark_step_R_wf; lia].
  - step_wf_sub; apply mark_first_tree_wf; lia.
  - step_wf_sub; apply push_word_wf; [exact HK | intros x [<- | Hx]; [lia | destruct (pre_data_syms d x Hx); lia]].
  - destruct Hcl as [Hp1 Hp2].
    destruct (find_prog_spec subs p1 Hp1) as [Hi1 _].
    destruct (find_prog_spec subs p2 Hp2) as [Hi2 _].
    step_wf_sub; apply dup_to_left_wf; lia.
  - destruct Hcl as [Hp1 Hp2].
    destruct (find_prog_spec subs p1 Hp1) as [Hi1 _].
    destruct (find_prog_spec subs p2 Hp2) as [Hi2 _].
    step_wf_sub.
  - destruct (find_prog_spec subs p1 Hcl) as [Hi1 _].
    step_wf_sub.
Qed.

Lemma interp_step_fast_wf : forall p0 K Base,
  let subs := subprogs p0 in
  Base = 12 + 2 * length subs -> K = 2 * Base ->
  tmp_wf_b K (interp_step_fast subs K Base) = true.
Proof.
  intros p0 K Base subs HBase HK.
  assert (HB14 : 14 <= Base) by (unfold subs in *; destruct p0; simpl in *; lia).
  assert (Hdiv_ok : forall top, 12 <= top -> top < Base -> Nat.even (top - 12) = false ->
            1 <= 12 + 2 * Nat.div2 (top - 13) /\ 12 + 2 * Nat.div2 (top - 13) < Base).
  { intros top Ht12 HtB Eev.
    assert (Ht13 : 13 <= top)
      by (destruct (Nat.eq_dec top 12) as [-> | Hne]; [simpl in Eev; discriminate | lia]).
    assert (H2d : forall n, 2 * Nat.div2 n <= n /\ 2 * Nat.div2 (S n) <= S n).
    { clear; induction n as [| n [IH0 IH1]]; [simpl; lia | split; [exact IH1 | simpl; lia]]. }
    pose proof (proj1 (H2d (top - 13))) as Hd.
    set (d := Nat.div2 (top - 13)) in *.
    clear -Ht13 HtB Hd; lia. }
  unfold interp_step_fast; apply tmp_switch_wf; intros h Hh.
  unfold interp_head_branch.
  destruct (h =? 5).
  - step_wf_sub.
    apply tmp_switch_wf; intros top Htop; unfold ret_top_branch.
    destruct (top =? 6); [step_wf_sub; apply check_tt_prog_wf; lia |].
    destruct (top =? 7); [step_wf_sub |].
    destruct ((12 <=? top) && (top <? Base)) eqn:Ebnd; [| reflexivity].
    apply andb_true_iff in Ebnd as [Ht12 HtB]; apply Nat.leb_le in Ht12; apply Nat.ltb_lt in HtB.
    destruct (Nat.even (top - 12)) eqn:Eev; [reflexivity |].
    cbv zeta; step_wf_sub.
    exact (swap_xy_prog_wf K Base _ HK HB14 (Hdiv_ok top Ht12 HtB Eev)).
  - destruct ((12 <=? h) && (h <? Base) && Nat.even (h - 12)) eqn:Eev; [| reflexivity].
    apply andb_true_iff in Eev as [Ebnd Hev]; apply andb_true_iff in Ebnd as [Hh12 HhB].
    apply Nat.leb_le in Hh12; apply Nat.ltb_lt in HhB.
    assert (H2e : forall n, (Nat.even n = true -> 2 * Nat.div2 n = n) /\
                            (Nat.even (S n) = true -> 2 * Nat.div2 (S n) = S n)).
    { clear; induction n as [| n [IH0 IH1]];
        [simpl; split; [reflexivity | discriminate]
        | split; [exact IH1 | simpl; intro He; pose proof (IH0 He); lia]]. }
    pose proof (proj1 (H2e (h - 12)) Hev) as Hd.
    apply (eval_branch_prog_wf p0 K Base (Nat.div2 (h - 12)) HBase HK).
    unfold subs in HBase.
    set (d := Nat.div2 (h - 12)) in *; set (M_s := length (subprogs p0)) in *.
    clear -HBase Hh12 HhB Hd; lia.
Qed.

(** One small-step simulation theorem:
    - Non-terminal state (ms_step st = Some st'):
      interp_step_fast transforms ms_rep st -> ms_rep st' in <= 400 * K * N * N steps
      where N = length (enc_stack k) + ms_curr_sz st + max_quote_sz subs + 20!
    - Terminal state (st = MS_Ret [] v):
      interp_step_fast transforms ms_rep (MS_Ret [] v) -> (l', if data_eqb v tt_ then 2 else 1, r')
      in <= 400 * K * N * N steps! *)

Lemma interp_step_nonterm_spec : forall p0 K Base st st' tp,
  let subs := subprogs p0 in
  Base = 12 + 2 * length subs -> K = 2 * Base ->
  ms_wf subs st ->
  ms_step st = Some st' ->
  ms_rep subs st tp ->
  let N_sz := length (enc_stack subs (ms_stack st)) + ms_curr_sz st + max_quote_sz subs + 25 in
  exists tp',
    tmp_runs_le K (interp_step_fast subs K Base) tp tp' (300 * K * N_sz * N_sz) /\
    ms_rep subs st' tp'.
Proof.
  intros p0 K Base st st' tp subs HBase HK [Hslen [Hstk Hcur]] Est Hrep N_sz.
  assert (HB : 14 <= Base) by (unfold subs in *; destruct p0; simpl in *; lia).
  assert (HN25 : 25 <= N_sz) by (unfold N_sz; lia).
  assert (Hp3B : forall d x, In x (pre_data d) -> 1 <= x /\ x < Base)
    by (intros d x Hx; destruct (pre_data_syms d x Hx); lia).
  assert (Hp3K : forall d x, In x (pre_data d) -> 1 <= x /\ x < K)
    by (intros d x Hx; destruct (pre_data_syms d x Hx); lia).
  unfold interp_step_fast.
  destruct st as [p k x | k v].
  - (* MS_Eval p k x *)
    destruct (find_prog_spec subs p Hcur) as [Hidx Enth].
    set (idx := find_prog subs p) in *.
    set (h0 := 12 + 2 * idx).
    assert (Hh0B : h0 < Base) by (unfold h0; lia).
    destruct tp as [[l0 hh] r0].
    destruct (tape_represents_head _ _ _ _ _ Hrep) as [_ Ehh]; simpl in Ehh; subst hh.
    assert (Ebr : interp_head_branch subs K Base h0 = eval_branch_prog subs K Base idx).
    { unfold interp_head_branch, h0.
      replace (12 + 2 * idx =? 5) with false by (symmetry; apply Nat.eqb_neq; lia).
      replace (12 <=? 12 + 2 * idx) with true by (symmetry; apply Nat.leb_le; lia).
      replace (12 + 2 * idx <? Base) with true by (symmetry; apply Nat.ltb_lt; lia).
      replace (12 + 2 * idx - 12) with (2 * idx) by lia.
      destruct (even_2m idx) as [-> ->]; reflexivity. }
    assert (Hbranch : exists tp' t_b,
      tmp_runs K (eval_branch_prog subs K Base idx) (l0, h0, r0) tp' t_b /\
      t_b <= 250 * K * N_sz * N_sz /\
      ms_rep subs st' tp').
    { unfold eval_branch_prog; rewrite Enth.
      pose proof (subprogs_closed p0 p Hcur) as Hcl.
      destruct p as [| | | d | p1 p2 | p1 p2 | p1]; simpl in Est.
      - (* Id *)
        injection Est as <-.
        destruct (tmp_set_head_spec K 5 h0 (enc_stack subs k) (pre_data x) (l0, h0, r0)
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hrep)
          as [tp' [t1 [Hr1 [Hrep1 Ht1]]]].
        exists tp', t1; repeat split; [exact Hr1 | | exact Hrep1].
        assert (2 * 1 * 1 <= 250 * K * N_sz * N_sz) by (apply mul3_mono; lia); lia.
      - (* Hd *)
        injection Est as <-.
        destruct (drop_head_1_spec K Base h0 (enc_stack subs k) (pre_data x) (l0, h0, r0)
                    HK ltac:(lia) ltac:(lia) (Hp3B x) Hrep)
          as [tp1 [t1 [Hr1 [Hrep1 Ht1]]]]; rewrite pre_data_len in Ht1.
        destruct x as [| a b]; cbn [pre_data hd ms_curr_sz] in *.
        + destruct tp1 as [[l1 h1] r1]; destruct (tape_represents_head _ _ _ _ _ Hrep1) as [_ Eh1]; simpl in Eh1; subst h1.
          destruct (push_head_1_spec K Base 5 (enc_stack subs k) [3] (l1, 3, r1) HK ltac:(lia) (Hp3B L) Hrep1)
            as [tp2 [t2 [Hr2 [Hrep2 Ht2]]]]; cbn [length] in Ht1, Ht2.
          exists tp2, (t1 + (1 + t2)); repeat split.
          * eapply tmpr_seq; [exact Hr1 | apply tmpr_if_true; [lia | reflexivity | exact Hr2]].
          * assert ((12 * K * 5 + 1 + 8 * K * 5) * 1 <= (250 * K * N_sz) * N_sz)
              by (apply Nat.mul_le_mono; [replace (12 * K * 5 + 1 + 8 * K * 5) with (100 * K + 1) by lia;
                  assert (101 * K <= 250 * K * N_sz)
                    by (replace (101 * K) with ((101 * K) * 1) at 1 by lia; apply Nat.mul_le_mono; lia); lia | lia]); lia.
          * exact Hrep2.
        + destruct tp1 as [[l1 h1] r1]; destruct (tape_represents_head _ _ _ _ _ Hrep1) as [_ Eh1]; simpl in Eh1; subst h1.
          assert (HabB : forall y, In y (pre_data a ++ pre_data b) -> 1 <= y /\ y < Base)
            by (intros y Hy; apply in_app_or in Hy as [Hy | Hy]; [exact (Hp3B a y Hy) | exact (Hp3B b y Hy)]).
          destruct (drop_head_1_spec K Base 4 (enc_stack subs k) (pre_data a ++ pre_data b) (l1, 4, r1)
                      HK ltac:(lia) ltac:(lia) HabB Hrep1)
            as [tp2 [t2 [Hr2 [Hrep2 Ht2]]]]; rewrite length_app, !pre_data_len in Ht2.
          destruct (mark_first_tree_spec K Base a (pre_data b) (enc_stack subs k) tp2
                      HK HB (pre_data_syms b) Hrep2)
            as [tp3 [[t3 [Hr3 Ht3]] Hrep3]]; rewrite pre_data_len in Ht3.
          assert (Hhd_b : is_10_11 (List.hd 0 (pre_data b)) = false)
            by (destruct b; reflexivity).
          destruct (unmark_step_R_spec K (pre_data a) (pre_data b) (enc_stack subs k) tp3
                      ltac:(lia) (pre_data_syms a) (Hp3K b) Hhd_b Hrep3)
            as [tp4 [[t4 [Hr4 Ht4]] Hrep4]]; rewrite pre_data_len in Ht4.
          destruct (clear_right_spec K Base (pre_data b) (rev (pre_data a) ++ enc_stack subs k) tp4
                      HK ltac:(lia) (Hp3B b) Hrep4)
            as [tp5 [[t5 [Hr5 Ht5]] Hrep5]]; rewrite pre_data_len in Ht5.
          destruct (enc_stack_top_not_34 subs k) as [top [k_tail [Etop Hnot34]]].
          rewrite Etop in Hrep5.
          assert (HtopB : 1 <= top /\ top < Base)
            by (rewrite HBase; apply (enc_stack_syms subs k Hstk top); rewrite Etop; left; reflexivity).
          assert (Hra_p : forall y, In y (rev (pre_data a)) -> 1 <= y /\ y < K /\ is_34 y = true)
            by (intros y Hy; apply in_rev in Hy; destruct (pre_data_syms a y Hy) as [-> | ->]; repeat split; try lia; reflexivity).
          destruct (pull_L_pred_spec K is_34 (rev (pre_data a)) top k_tail [] tp5
                      ltac:(lia) ltac:(lia) Hnot34 Hra_p (fun y Hy => False_ind _ Hy) Hrep5)
            as [tp6 [[t6 [Hr6 Ht6]] Hrep6]].
          rewrite rev_involutive, app_nil_r in Hrep6; rewrite length_rev, pre_data_len in Ht6.
          destruct (tmp_step_R_spec K top k_tail (pre_data a) tp6 ltac:(lia) Hrep6)
            as [tp7 [t7 [Hr7 [Hrep7 Ht7]]]]; rewrite <- Etop in Hrep7.
          destruct (push_head_1_spec K Base 5 (enc_stack subs k) (pre_data a) tp7 HK ltac:(lia) (Hp3B a) Hrep7)
            as [tp8 [t8 [Hr8 [Hrep8 Ht8]]]]; rewrite pre_data_len in Ht8.
          exists tp8, (t1 + (1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + t8)))))))); repeat split.
          * eapply tmpr_seq; [exact Hr1 | apply tmpr_if_false; [lia | lia |
            eapply tmpr_seq; [exact Hr2 | eapply tmpr_seq; [exact Hr3 | eapply tmpr_seq; [exact Hr4 |
            eapply tmpr_seq; [exact Hr5 | eapply tmpr_seq; [exact Hr6 | eapply tmpr_seq; [exact Hr7 | exact Hr8]]]]]]]].
          * cbn [sz] in N_sz.
            assert (HM3 : 3 * sz a + sz b + 15 <= 3 * N_sz) by (unfold N_sz; simpl; lia).
            assert (Ht3_n : t3 <= 180 * K * N_sz * N_sz).
            { assert (60 * K * (3 * sz a + sz b + 15) * (sz a + 1) <= 60 * K * (3 * N_sz) * N_sz)
                by (apply mul3_mono; [lia | exact HM3 | unfold N_sz; simpl; lia]).
              replace (60 * K * (3 * N_sz) * N_sz) with (180 * K * N_sz * N_sz) in H
                by (replace (60 * K * (3 * N_sz)) with (180 * K * N_sz)
                      by (replace (60 * K * (3 * N_sz)) with ((60 * K) * (3 * N_sz)) by reflexivity;
                          rewrite Nat.mul_assoc; f_equal; rewrite <- Nat.mul_assoc, (Nat.mul_comm K 3), Nat.mul_assoc; f_equal; lia);
                    reflexivity).
              lia. }
            assert (Ht5_n : t5 <= 13 * K * N_sz * N_sz)
              by (eapply Nat.le_trans; [exact Ht5 | apply mul3_mono; [lia | unfold N_sz; simpl; lia | unfold N_sz; simpl; lia]]).
            assert (Hlin : t1 + 1 + t2 + t4 + t6 + t7 + t8 <= 45 * K * N_sz).
            { assert (t1 <= 12 * K * N_sz) by (eapply Nat.le_trans; [exact Ht1 | apply Nat.mul_le_mono; [lia | unfold N_sz; simpl; lia]]).
              assert (t2 <= 12 * K * N_sz) by (eapply Nat.le_trans; [exact Ht2 | apply Nat.mul_le_mono; [lia | unfold N_sz; simpl; lia]]).
              assert (t4 <= 3 * K * N_sz) by (eapply Nat.le_trans; [exact Ht4 | apply Nat.mul_le_mono; [lia | unfold N_sz; simpl; lia]]).
              assert (t6 <= 2 * K * N_sz) by (eapply Nat.le_trans; [exact Ht6 | apply Nat.mul_le_mono; [lia | unfold N_sz; simpl; lia]]).
              assert (t8 <= 8 * K * N_sz) by (eapply Nat.le_trans; [exact Ht8 | apply Nat.mul_le_mono; [lia | unfold N_sz; simpl; lia]]).
              assert (2 * K <= 8 * K * N_sz) by (replace (2 * K) with ((2 * K) * 1) at 1 by lia; apply Nat.mul_le_mono; lia).
              replace (45 * K * N_sz) with (12 * K * N_sz + 12 * K * N_sz + 3 * K * N_sz + 2 * K * N_sz + 8 * K * N_sz + 8 * K * N_sz)
                by (rewrite <- !Nat.mul_add_distr_r; f_equal; lia).
              lia. }
            assert (45 * K * N_sz <= 45 * K * N_sz * N_sz)
              by (replace (45 * K * N_sz) with ((45 * K * N_sz) * 1) at 1 by lia; apply Nat.mul_le_mono; lia).
            set (P := K * N_sz * N_sz).
            replace (180 * K * N_sz * N_sz) with (180 * P) in Ht3_n by (unfold P; rewrite !Nat.mul_assoc; reflexivity).
            replace (13 * K * N_sz * N_sz) with (13 * P) in Ht5_n by (unfold P; rewrite !Nat.mul_assoc; reflexivity).
            replace (45 * K * N_sz * N_sz) with (45 * P) in H by (unfold P; rewrite !Nat.mul_assoc; reflexivity).
            replace (250 * K * N_sz * N_sz) with (250 * P) by (unfold P; rewrite !Nat.mul_assoc; reflexivity).
            lia.
          * exact Hrep8.
      - (* Tl *)
        injection Est as <-.
        destruct (drop_head_1_spec K Base h0 (enc_stack subs k) (pre_data x) (l0, h0, r0)
                    HK ltac:(lia) ltac:(lia) (Hp3B x) Hrep)
          as [tp1 [t1 [Hr1 [Hrep1 Ht1]]]]; rewrite pre_data_len in Ht1.
        destruct x as [| a b]; cbn [pre_data tl ms_curr_sz] in *.
        + destruct tp1 as [[l1 h1] r1]; destruct (tape_represents_head _ _ _ _ _ Hrep1) as [_ Eh1]; simpl in Eh1; subst h1.
          destruct (push_head_1_spec K Base 5 (enc_stack subs k) [3] (l1, 3, r1) HK ltac:(lia) (Hp3B L) Hrep1)
            as [tp2 [t2 [Hr2 [Hrep2 Ht2]]]]; cbn [length] in Ht1, Ht2.
          exists tp2, (t1 + (1 + t2)); repeat split.
          * eapply tmpr_seq; [exact Hr1 | apply tmpr_if_true; [lia | reflexivity | exact Hr2]].
          * assert (101 * K <= 250 * K * N_sz)
              by (replace (101 * K) with ((101 * K) * 1) at 1 by lia; apply Nat.mul_le_mono; lia).
            assert ((101 * K) * 1 <= (250 * K * N_sz) * N_sz)
              by (apply Nat.mul_le_mono; lia); lia.
          * exact Hrep2.
        + destruct tp1 as [[l1 h1] r1]; destruct (tape_represents_head _ _ _ _ _ Hrep1) as [_ Eh1]; simpl in Eh1; subst h1.
          assert (HabB : forall y, In y (pre_data a ++ pre_data b) -> 1 <= y /\ y < Base)
            by (intros y Hy; apply in_app_or in Hy as [Hy | Hy]; [exact (Hp3B a y Hy) | exact (Hp3B b y Hy)]).
          destruct (drop_head_1_spec K Base 4 (enc_stack subs k) (pre_data a ++ pre_data b) (l1, 4, r1)
                      HK ltac:(lia) ltac:(lia) HabB Hrep1)
            as [tp2 [t2 [Hr2 [Hrep2 Ht2]]]]; rewrite length_app, !pre_data_len in Ht2.
          destruct (mark_first_tree_spec K Base a (pre_data b) (enc_stack subs k) tp2
                      HK HB (pre_data_syms b) Hrep2)
            as [tp3 [[t3 [Hr3 Ht3]] Hrep3]]; rewrite pre_data_len in Ht3.
          assert (Hma_p : forall y, In y (marked_pre a) -> 1 <= y /\ y < Base /\ is_10_11 y = true)
            by (intros y Hy; destruct (marked_pre_syms a y Hy) as [-> | ->]; repeat split; try lia; reflexivity).
          assert (Hhd_b : is_10_11 (List.hd 0 (pre_data b)) = false)
            by (destruct b; reflexivity).
          destruct (drop_while_pred_spec K Base is_10_11 (marked_pre a) (pre_data b) (enc_stack subs k) tp3
                      HK ltac:(lia) Hma_p (Hp3B b) Hhd_b Hrep3)
            as [tp4 [[t4 [Hr4 Ht4]] Hrep4]]; rewrite marked_pre_len, pre_data_len in Ht4.
          destruct (push_head_1_spec K Base 5 (enc_stack subs k) (pre_data b) tp4 HK ltac:(lia) (Hp3B b) Hrep4)
            as [tp5 [t5 [Hr5 [Hrep5 Ht5]]]]; rewrite pre_data_len in Ht5.
          exists tp5, (t1 + (1 + (t2 + (t3 + (t4 + t5))))); repeat split.
          * eapply tmpr_seq; [exact Hr1 | apply tmpr_if_false; [lia | lia |
            eapply tmpr_seq; [exact Hr2 | eapply tmpr_seq; [exact Hr3 | eapply tmpr_seq; [exact Hr4 | exact Hr5]]]]].
          * assert (HM3 : 3 * sz a + sz b + 15 <= 3 * N_sz) by (unfold N_sz; simpl; lia).
            assert (Ht3_n : t3 <= 180 * K * N_sz * N_sz).
            { assert (60 * K * (3 * sz a + sz b + 15) * (sz a + 1) <= 60 * K * (3 * N_sz) * N_sz)
                by (apply mul3_mono; [lia | exact HM3 | unfold N_sz; simpl; lia]).
              replace (60 * K * (3 * N_sz) * N_sz) with (180 * K * N_sz * N_sz) in H
                by (replace (60 * K * (3 * N_sz)) with (180 * K * N_sz)
                      by (replace (60 * K * (3 * N_sz)) with ((60 * K) * (3 * N_sz)) by reflexivity;
                          rewrite Nat.mul_assoc; f_equal; rewrite <- Nat.mul_assoc, (Nat.mul_comm K 3), Nat.mul_assoc; f_equal; lia);
                    reflexivity).
              lia. }
            assert (Ht4_n : t4 <= 13 * K * N_sz * N_sz)
              by (eapply Nat.le_trans; [exact Ht4 | apply mul3_mono; [lia | unfold N_sz; simpl; lia | unfold N_sz; simpl; lia]]).
            assert (Hlin : t1 + 1 + t2 + t5 <= 40 * K * N_sz).
            { assert (t1 <= 12 * K * N_sz) by (eapply Nat.le_trans; [exact Ht1 | apply Nat.mul_le_mono; [lia | unfold N_sz; simpl; lia]]).
              assert (t2 <= 12 * K * N_sz) by (eapply Nat.le_trans; [exact Ht2 | apply Nat.mul_le_mono; [lia | unfold N_sz; simpl; lia]]).
              assert (t5 <= 8 * K * N_sz) by (eapply Nat.le_trans; [exact Ht5 | apply Nat.mul_le_mono; [lia | unfold N_sz; simpl; lia]]).
              assert (1 <= 8 * K * N_sz) by (change 1 with (1 * 1 * 1); apply mul3_mono; lia).
              replace (40 * K * N_sz) with (12 * K * N_sz + 12 * K * N_sz + 8 * K * N_sz + 8 * K * N_sz)
                by (rewrite <- !Nat.mul_add_distr_r; f_equal; lia).
              lia. }
            assert (40 * K * N_sz <= 40 * K * N_sz * N_sz)
              by (replace (40 * K * N_sz) with ((40 * K * N_sz) * 1) at 1 by lia; apply Nat.mul_le_mono; lia).
            set (P := K * N_sz * N_sz).
            replace (180 * K * N_sz * N_sz) with (180 * P) in Ht3_n by (unfold P; rewrite !Nat.mul_assoc; reflexivity).
            replace (13 * K * N_sz * N_sz) with (13 * P) in Ht4_n by (unfold P; rewrite !Nat.mul_assoc; reflexivity).
            replace (40 * K * N_sz * N_sz) with (40 * P) in H by (unfold P; rewrite !Nat.mul_assoc; reflexivity).
            replace (250 * K * N_sz * N_sz) with (250 * P) by (unfold P; rewrite !Nat.mul_assoc; reflexivity).
            lia.
          * exact Hrep5.
      - (* Quote d *)
        injection Est as <-.
        pose proof (max_quote_sz_spec subs d Hcur) as Hdq.
        assert (Hhx_B : forall y, In y (h0 :: pre_data x) -> 1 <= y /\ y < Base)
          by (intros y [<- | Hy]; [unfold h0; lia | exact (Hp3B x y Hy)]).
        destruct (clear_right_spec K Base (h0 :: pre_data x) (enc_stack subs k) (l0, h0, r0)
                    HK ltac:(lia) Hhx_B Hrep)
          as [tp1 [[t1 [Hr1 Ht1]] Hrep1]]; cbn [length] in Ht1; rewrite pre_data_len in Ht1.
        assert (H5d_B : forall y, In y (5 :: pre_data d) -> 1 <= y /\ y < Base)
          by (intros y [<- | Hy]; [lia | exact (Hp3B d y Hy)]).
        destruct (push_word_spec K Base (5 :: pre_data d) [] (enc_stack subs k) tp1
                    HK ltac:(lia) H5d_B (fun y Hy => False_ind _ Hy) Hrep1)
          as [tp2 [[t2 [Hr2 Ht2]] Hrep2]].
        rewrite app_nil_r in Hrep2; cbn [length] in Ht2; rewrite pre_data_len in Ht2.
        exists tp2, (t1 + t2); repeat split.
        + eapply tmpr_seq; [exact Hr1 | exact Hr2].
        + assert (Ht1_n : t1 <= 13 * K * N_sz * N_sz)
            by (eapply Nat.le_trans; [exact Ht1 | apply mul3_mono; [lia | unfold N_sz; simpl; lia | unfold N_sz; simpl; lia]]).
          assert (Ht2_n : t2 <= 9 * K * N_sz * N_sz)
            by (eapply Nat.le_trans; [exact Ht2 | apply mul3_mono; [lia | unfold N_sz; simpl; lia | unfold N_sz; simpl; lia]]).
          set (P := K * N_sz * N_sz).
          replace (13 * K * N_sz * N_sz) with (13 * P) in Ht1_n by (unfold P; rewrite !Nat.mul_assoc; reflexivity).
          replace (9 * K * N_sz * N_sz) with (9 * P) in Ht2_n by (unfold P; rewrite !Nat.mul_assoc; reflexivity).
          replace (250 * K * N_sz * N_sz) with (250 * P) by (unfold P; rewrite !Nat.mul_assoc; reflexivity).
          lia.
        + exact Hrep2.
      - (* Fork p1 p2 *)
        injection Est as <-.
        destruct Hcl as [Hp1 Hp2].
        destruct (find_prog_spec subs p1 Hp1) as [Hi1 _].
        destruct (find_prog_spec subs p2 Hp2) as [Hi2 _].
        destruct (drop_head_1_spec K Base h0 (enc_stack subs k) (pre_data x) (l0, h0, r0)
                    HK ltac:(lia) ltac:(lia) (Hp3B x) Hrep)
          as [tp1 [t1 [Hr1 [Hrep1 Ht1]]]]; rewrite pre_data_len in Ht1.
        destruct (push_left_1_spec K Base 9 (enc_stack subs k) (pre_data x) tp1 HK ltac:(lia) (Hp3B x) Hrep1)
          as [tp2 [t2 [Hr2 [Hrep2 Ht2]]]]; rewrite pre_data_len in Ht2.
        destruct (dup_to_left_spec K Base (pre_data x) (9 :: enc_stack subs k) tp2 HK HB (pre_data_syms x) Hrep2)
          as [tp3 [[t3 [Hr3 Ht3]] Hrep3]]; rewrite !pre_data_len in Ht3.
        destruct (push_left_1_spec K Base (12 + 2 * find_prog subs p2 + 1)
                    (rev (pre_data x) ++ 9 :: enc_stack subs k) (pre_data x) tp3
                    HK ltac:(lia) (Hp3B x) Hrep3)
          as [tp4 [t4 [Hr4 [Hrep4 Ht4]]]]; rewrite pre_data_len in Ht4.
        destruct (push_head_1_spec K Base (12 + 2 * find_prog subs p1)
                    ((12 + 2 * find_prog subs p2 + 1) :: rev (pre_data x) ++ 9 :: enc_stack subs k)
                    (pre_data x) tp4 HK ltac:(lia) (Hp3B x) Hrep4)
          as [tp5 [t5 [Hr5 [Hrep5 Ht5]]]]; rewrite pre_data_len in Ht5.
        exists tp5, (t1 + (t2 + (t3 + (t4 + t5)))); repeat split.
        + eapply tmpr_seq; [exact Hr1 | eapply tmpr_seq; [exact Hr2 | eapply tmpr_seq; [exact Hr3 |
          eapply tmpr_seq; [exact Hr4 | exact Hr5]]]].
        + assert (Ht3_n : t3 <= 80 * K * N_sz * N_sz).
          { assert (40 * K * (2 * sz x + 15) * (sz x + 2) <= 40 * K * (2 * N_sz) * N_sz)
              by (apply mul3_mono; [lia | unfold N_sz; simpl; lia | unfold N_sz; simpl; lia]).
            replace (40 * K * (2 * N_sz) * N_sz) with (80 * K * N_sz * N_sz) in H
              by (replace (40 * K * (2 * N_sz)) with (80 * K * N_sz)
                    by (replace (40 * K * (2 * N_sz)) with ((40 * K) * (2 * N_sz)) by reflexivity;
                        rewrite Nat.mul_assoc; f_equal; rewrite <- Nat.mul_assoc, (Nat.mul_comm K 2), Nat.mul_assoc; f_equal; lia);
                  reflexivity).
            lia. }
          assert (Hlin : t1 + t2 + t4 + t5 <= 40 * K * N_sz).
          { assert (t1 <= 12 * K * N_sz) by (eapply Nat.le_trans; [exact Ht1 | apply Nat.mul_le_mono; [lia | unfold N_sz; simpl; lia]]).
              assert (t2 <= 10 * K * N_sz) by (eapply Nat.le_trans; [exact Ht2 | apply Nat.mul_le_mono; [lia | unfold N_sz; simpl; lia]]).
              assert (t4 <= 10 * K * N_sz) by (eapply Nat.le_trans; [exact Ht4 | apply Nat.mul_le_mono; [lia | unfold N_sz; simpl; lia]]).
              assert (t5 <= 8 * K * N_sz) by (eapply Nat.le_trans; [exact Ht5 | apply Nat.mul_le_mono; [lia | unfold N_sz; simpl; lia]]).
              replace (40 * K * N_sz) with (12 * K * N_sz + 10 * K * N_sz + 10 * K * N_sz + 8 * K * N_sz)
                by (rewrite <- !Nat.mul_add_distr_r; f_equal; lia).
              lia. }
          assert (40 * K * N_sz <= 40 * K * N_sz * N_sz)
            by (replace (40 * K * N_sz) with ((40 * K * N_sz) * 1) at 1 by lia; apply Nat.mul_le_mono; lia).
          set (P := K * N_sz * N_sz).
          replace (80 * K * N_sz * N_sz) with (80 * P) in Ht3_n by (unfold P; rewrite !Nat.mul_assoc; reflexivity).
          replace (40 * K * N_sz * N_sz) with (40 * P) in H by (unfold P; rewrite !Nat.mul_assoc; reflexivity).
          replace (250 * K * N_sz * N_sz) with (250 * P) by (unfold P; rewrite !Nat.mul_assoc; reflexivity).
          lia.
        + unfold ms_rep, enc_stack; simpl; rewrite <- !app_assoc; simpl; exact Hrep5.
      - (* Seq p1 p2 *)
        injection Est as <-.
        destruct Hcl as [Hp1 Hp2].
        destruct (find_prog_spec subs p1 Hp1) as [Hi1 _].
        destruct (find_prog_spec subs p2 Hp2) as [Hi2 _].
        destruct (tmp_set_head_spec K (12 + 2 * find_prog subs p1) h0 (enc_stack subs k) (pre_data x) (l0, h0, r0)
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hrep)
          as [tp1 [t1 [Hr1 [Hrep1 Ht1]]]].
        assert (H1x_B : forall y, In y ((12 + 2 * find_prog subs p1) :: pre_data x) -> 1 <= y /\ y < Base)
          by (intros y [<- | Hy]; [lia | exact (Hp3B x y Hy)]).
        destruct (push_left_1_spec K Base (12 + 2 * find_prog subs p2) (enc_stack subs k)
                    ((12 + 2 * find_prog subs p1) :: pre_data x) tp1 HK ltac:(lia) H1x_B Hrep1)
          as [tp2 [t2 [Hr2 [Hrep2 Ht2]]]]; cbn [length] in Ht2; rewrite pre_data_len in Ht2.
        exists tp2, (t1 + t2); repeat split.
        + eapply tmpr_seq; [exact Hr1 | exact Hr2].
        + assert (t2 <= 10 * K * N_sz) by (eapply Nat.le_trans; [exact Ht2 | apply Nat.mul_le_mono; [lia | unfold N_sz; simpl; lia]]).
          assert (2 + 10 * K * N_sz <= 12 * K * N_sz)
            by (assert (2 <= 2 * K * N_sz) by (change 2 with (2 * 1 * 1); apply mul3_mono; lia);
                replace (12 * K * N_sz) with (2 * K * N_sz + 10 * K * N_sz) by (rewrite <- Nat.mul_add_distr_r; f_equal; lia); lia).
          assert (12 * K * N_sz <= 250 * K * N_sz * N_sz)
            by (replace (12 * K * N_sz) with ((12 * K * N_sz) * 1) at 1 by lia;
                apply Nat.mul_le_mono; [apply Nat.mul_le_mono; [apply Nat.mul_le_mono; lia | lia] | lia]).
          lia.
        + exact Hrep2.
      - (* While p1 *)
        destruct (find_prog_spec subs p1 Hcl) as [Hi1 _].
        destruct (drop_head_1_spec K Base h0 (enc_stack subs k) (pre_data x) (l0, h0, r0)
                    HK ltac:(lia) ltac:(lia) (Hp3B x) Hrep)
          as [tp1 [t1 [Hr1 [Hrep1 Ht1]]]]; rewrite pre_data_len in Ht1.
        destruct x as [| [| a1 a2] b]; cbn [hd data_eqb pre_data] in *.
        + injection Est as <-.
          destruct tp1 as [[l1 h1] r1]; destruct (tape_represents_head _ _ _ _ _ Hrep1) as [_ Eh1]; simpl in Eh1; subst h1.
          destruct (push_head_1_spec K Base 5 (enc_stack subs k) [3] (l1, 3, r1) HK ltac:(lia) (Hp3B L) Hrep1)
            as [tp2 [t2 [Hr2 [Hrep2 Ht2]]]]; cbn [length] in Ht2.
          exists tp2, (t1 + (1 + t2)); repeat split.
          * eapply tmpr_seq; [exact Hr1 | apply tmpr_if_true; [lia | reflexivity | exact Hr2]].
          * assert (t1 <= 12 * K * N_sz) by (eapply Nat.le_trans; [exact Ht1 | apply Nat.mul_le_mono; [lia | unfold N_sz; simpl; lia]]).
            assert (41 * K <= 50 * K * N_sz)
              by (replace (41 * K) with ((41 * K) * 1) at 1 by lia; apply Nat.mul_le_mono; [apply Nat.mul_le_mono; lia | lia]).
            assert (62 * K * N_sz <= 250 * K * N_sz * N_sz)
              by (replace (62 * K * N_sz) with ((62 * K * N_sz) * 1) at 1 by lia;
                  apply Nat.mul_le_mono; [apply mul3_mono; lia | lia]).
            replace (62 * K * N_sz) with (12 * K * N_sz + 50 * K * N_sz) in H1 by (rewrite <- Nat.mul_add_distr_r; f_equal; lia); lia.
          * exact Hrep2.
        + injection Est as <-.
          destruct tp1 as [[l1 h1] r1]; destruct (tape_represents_head _ _ _ _ _ Hrep1) as [_ Eh1]; simpl in Eh1; subst h1.
          destruct (tmp_step_R_spec K 4 (enc_stack subs k) (3 :: pre_data b) (l1, 4, r1) ltac:(lia) Hrep1)
            as [tp2 [t2 [Hr2 [Hrep2 Ht2]]]].
          destruct tp2 as [[l2 h2] r2]; destruct (tape_represents_head _ _ _ _ _ Hrep2) as [_ Eh2]; simpl in Eh2; subst h2.
          assert (H3bK : forall y, In y (3 :: pre_data b) -> 1 <= y /\ y < K)
            by (intros y [<- | Hy]; [lia | exact (Hp3K b y Hy)]).
          destruct (tmp_step_L_spec K 4 (enc_stack subs k) (3 :: pre_data b) (l2, 3, r2) ltac:(lia) ltac:(lia) H3bK Hrep2)
            as [tp3 [t3 [Hr3 [Hrep3 Ht3]]]].
          destruct (push_head_1_spec K Base 5 (enc_stack subs k) (pre_data (N L b)) tp3 HK ltac:(lia) (Hp3B (N L b)) Hrep3)
            as [tp4 [t4 [Hr4 [Hrep4 Ht4]]]]; rewrite pre_data_len in Ht4.
          exists tp4, (t1 + (1 + (t2 + (1 + (t3 + t4))))); repeat split.
          * eapply tmpr_seq; [exact Hr1 | apply tmpr_if_false; [lia | lia |
            eapply tmpr_seq; [exact Hr2 | apply tmpr_if_true; [lia | reflexivity |
            eapply tmpr_seq; [exact Hr3 | exact Hr4]]]]].
          * assert (t1 <= 12 * K * N_sz) by (eapply Nat.le_trans; [exact Ht1 | apply Nat.mul_le_mono; [lia | unfold N_sz; simpl; lia]]).
            assert (t4 <= 8 * K * N_sz) by (eapply Nat.le_trans; [exact Ht4 | apply Nat.mul_le_mono; [lia | unfold N_sz; simpl; lia]]).
            assert (3 * K <= 10 * K * N_sz) by (replace (3 * K) with ((3 * K) * 1) at 1 by lia; apply Nat.mul_le_mono; [apply Nat.mul_le_mono; lia | lia]).
            assert (30 * K * N_sz <= 250 * K * N_sz * N_sz)
              by (replace (30 * K * N_sz) with ((30 * K * N_sz) * 1) at 1 by lia; apply Nat.mul_le_mono; [apply mul3_mono; lia | lia]).
            replace (30 * K * N_sz) with (12 * K * N_sz + 8 * K * N_sz + 10 * K * N_sz) in H2 by (rewrite <- !Nat.mul_add_distr_r; f_equal; lia); lia.
          * exact Hrep4.
        + injection Est as <-.
          set (x0 := N (N a1 a2) b) in *.
          destruct tp1 as [[l1 h1] r1]; destruct (tape_represents_head _ _ _ _ _ Hrep1) as [_ Eh1]; simpl in Eh1; subst h1.
          cbn [app] in Hrep1; rewrite <- app_assoc in Hrep1.
          destruct (tmp_step_R_spec K 4 (enc_stack subs k) (4 :: pre_data a1 ++ pre_data a2 ++ pre_data b) (l1, 4, r1) ltac:(lia) Hrep1)
            as [tp2 [t2 [Hr2 [Hrep2 Ht2]]]].
          destruct tp2 as [[l2 h2] r2]; destruct (tape_represents_head _ _ _ _ _ Hrep2) as [_ Eh2]; simpl in Eh2; subst h2.
          assert (H4abK : forall y, In y (4 :: pre_data a1 ++ pre_data a2 ++ pre_data b) -> 1 <= y /\ y < K).
          { intros y [<- | Hy]; [lia |].
            apply in_app_or in Hy as [Hy | Hy]; [exact (Hp3K a1 y Hy) |].
            apply in_app_or in Hy as [Hy | Hy]; [exact (Hp3K a2 y Hy) | exact (Hp3K b y Hy)]. }
          destruct (tmp_step_L_spec K 4 (enc_stack subs k) (4 :: pre_data a1 ++ pre_data a2 ++ pre_data b)
                      (l2, 4, r2) ltac:(lia) ltac:(lia) H4abK Hrep2)
            as [tp3 [t3 [Hr3 [Hrep3 Ht3]]]].
          replace (4 :: 4 :: pre_data a1 ++ pre_data a2 ++ pre_data b) with (pre_data x0) in Hrep3
            by (unfold x0; simpl; rewrite <- app_assoc; reflexivity).
          destruct (push_left_1_spec K Base (12 + 2 * idx) (enc_stack subs k) (pre_data x0) tp3
                      HK ltac:(lia) (Hp3B x0) Hrep3)
            as [tp4 [t4 [Hr4 [Hrep4 Ht4]]]]; rewrite pre_data_len in Ht4.
          destruct (push_head_1_spec K Base (12 + 2 * find_prog subs p1)
                      ((12 + 2 * idx) :: enc_stack subs k) (pre_data x0) tp4
                      HK ltac:(lia) (Hp3B x0) Hrep4)
            as [tp5 [t5 [Hr5 [Hrep5 Ht5]]]]; rewrite pre_data_len in Ht5.
          exists tp5, (t1 + (1 + (t2 + (1 + (t3 + (t4 + t5)))))); repeat split.
          * eapply tmpr_seq; [exact Hr1 | apply tmpr_if_false; [lia | lia |
            eapply tmpr_seq; [exact Hr2 | apply tmpr_if_false; [lia | lia |
            eapply tmpr_seq; [exact Hr3 | eapply tmpr_seq; [exact Hr4 | exact Hr5]]]]]].
          * assert (t1 <= 12 * K * N_sz) by (eapply Nat.le_trans; [exact Ht1 | apply Nat.mul_le_mono; [lia | unfold N_sz, x0; simpl; lia]]).
            assert (t4 <= 10 * K * N_sz) by (eapply Nat.le_trans; [exact Ht4 | apply Nat.mul_le_mono; [lia | unfold N_sz, x0; simpl; lia]]).
            assert (t5 <= 8 * K * N_sz) by (eapply Nat.le_trans; [exact Ht5 | apply Nat.mul_le_mono; [lia | unfold N_sz, x0; simpl; lia]]).
            assert (3 * K <= 10 * K * N_sz) by (replace (3 * K) with ((3 * K) * 1) at 1 by lia; apply Nat.mul_le_mono; [apply Nat.mul_le_mono; lia | lia]).
            assert (40 * K * N_sz <= 250 * K * N_sz * N_sz)
              by (replace (40 * K * N_sz) with ((40 * K * N_sz) * 1) at 1 by lia; apply Nat.mul_le_mono; [apply mul3_mono; lia | lia]).
            replace (40 * K * N_sz) with (12 * K * N_sz + 10 * K * N_sz + 8 * K * N_sz + 10 * K * N_sz) in H3 by (rewrite <- !Nat.mul_add_distr_r; f_equal; lia); lia.
          * unfold idx; exact Hrep5. }
    destruct Hbranch as [tp' [t_b [Hr_b [Ht_b Hrep']]]].
    rewrite <- Ebr in Hr_b.
    destruct (tmp_switch_runs K Base 0 (interp_head_branch subs K Base) l0 h0 r0 tp' t_b
                ltac:(lia) ltac:(lia) Hr_b)
      as [ts [Hrs Hts]].
    exists tp'; split; [exists ts; split; [exact Hrs |] | exact Hrep'].
    assert (K + 1 <= 50 * K * N_sz * N_sz).
    { assert (2 * K <= 50 * K * N_sz * N_sz)
        by (replace (2 * K) with ((2 * K) * 1 * 1) by lia; apply mul3_mono; lia); lia. }
    set (P := K * N_sz * N_sz).
    replace (250 * K * N_sz * N_sz) with (250 * P) in Ht_b by (unfold P; rewrite !Nat.mul_assoc; reflexivity).
    replace (50 * K * N_sz * N_sz) with (50 * P) in H by (unfold P; rewrite !Nat.mul_assoc; reflexivity).
    replace (300 * K * N_sz * N_sz) with (300 * P) by (unfold P; rewrite !Nat.mul_assoc; reflexivity).
    lia.
  - (* MS_Ret k v with ms_step (MS_Ret k v) = Some st' *)
    destruct k as [| f k']; [simpl in Est; discriminate |].
    simpl in Hstk; apply Forall_cons_iff in Hstk as [Hf Hk'].
    destruct tp as [[l0 hh] r0].
    destruct (tape_represents_head _ _ _ _ _ Hrep) as [_ Ehh]; simpl in Ehh; subst hh.
    destruct (drop_head_1_spec K Base 5 (enc_stack subs (f :: k')) (pre_data v) (l0, 5, r0)
                HK ltac:(lia) ltac:(lia) (Hp3B v) Hrep)
      as [tp1 [t1 [Hr1 [Hrep1 Ht1]]]]; rewrite pre_data_len in Ht1.
    assert (Hret_br : exists top k_tail tp' t_r,
      enc_stack subs (f :: k') = top :: k_tail /\
      1 <= top /\ top < Base /\
      tmp_runs K (TMP_Seq (tmp_move K MoveL) (tmp_switch Base 0 (ret_top_branch subs K Base))) tp1 tp' t_r /\
      t_r <= 200 * K * N_sz * N_sz /\
      ms_rep subs st' tp').
    { destruct f as [p2 | p2 x | y]; simpl in Est; injection Est as <-.
      - (* Fr_Seq p2 *)
        destruct (find_prog_spec subs p2 Hf) as [Hi2 _].
        set (top := 12 + 2 * find_prog subs p2).
        change (enc_stack subs (Fr_Seq p2 :: k')) with (top :: enc_stack subs k') in Hrep1.
        destruct (tmp_step_L_spec K top (enc_stack subs k') (pre_data v) tp1 ltac:(lia) ltac:(unfold top; lia) (Hp3K v) Hrep1)
          as [tp2 [t2 [Hr2 [Hrep2 Ht2]]]].
        destruct tp2 as [[l2 h2] r2]; destruct (tape_represents_head _ _ _ _ _ Hrep2) as [_ Eh2]; simpl in Eh2; subst h2.
        assert (Eret : ret_top_branch subs K Base top = TMP_Nop).
        { unfold ret_top_branch, top.
          replace (12 + 2 * find_prog subs p2 =? 6) with false by (symmetry; apply Nat.eqb_neq; lia).
          replace (12 + 2 * find_prog subs p2 =? 7) with false by (symmetry; apply Nat.eqb_neq; lia).
          replace (12 <=? 12 + 2 * find_prog subs p2) with true by (symmetry; apply Nat.leb_le; lia).
          replace (12 + 2 * find_prog subs p2 <? Base) with true by (symmetry; apply Nat.ltb_lt; lia).
          replace (12 + 2 * find_prog subs p2 - 12) with (2 * find_prog subs p2) by lia.
          destruct (even_2m (find_prog subs p2)) as [-> _]; reflexivity. }
        assert (Hnop : tmp_runs K (ret_top_branch subs K Base top) (l2, top, r2) (l2, top, r2) 1)
          by (rewrite Eret; apply tmpr_nop; unfold top; lia).
        destruct (tmp_switch_runs K Base 0 (ret_top_branch subs K Base) l2 top r2 (l2, top, r2) 1
                    ltac:(unfold top; lia) ltac:(unfold top; lia) Hnop)
          as [tsw [Hrsw Htsw]].
        exists top, (enc_stack subs k'), (l2, top, r2), (t2 + tsw).
        split; [reflexivity | split; [unfold top; lia | split; [unfold top; lia |
          split; [eapply tmpr_seq; [exact Hr2 | exact Hrsw] | split; [| exact Hrep2]]]]].
        assert (H3K : 3 * K <= 200 * K * N_sz * N_sz)
          by (replace (3 * K) with ((3 * K) * 1 * 1) by lia; apply mul3_mono; lia).
        eapply Nat.le_trans; [| exact H3K]; lia.
      - (* Fr_Fork1 p2 x *)
        destruct (find_prog_spec subs p2 Hf) as [Hi2 _].
        set (idx2 := find_prog subs p2) in *.
        set (top := 12 + 2 * idx2 + 1).
        assert (Estk : enc_stack subs (Fr_Fork1 p2 x :: k') = top :: rev (pre_data x) ++ 9 :: enc_stack subs k')
          by (unfold enc_stack; simpl; rewrite <- !app_assoc; simpl; reflexivity).
        rewrite Estk in Hrep1.
        assert (Hsz_x : sz x + 5 <= N_sz).
        { unfold N_sz; cbn [ms_stack]; rewrite Estk; simpl; rewrite !length_app, length_rev, pre_data_len; lia. }
        destruct (tmp_step_L_spec K top (rev (pre_data x) ++ 9 :: enc_stack subs k') (pre_data v) tp1
                    ltac:(lia) ltac:(unfold top; lia) (Hp3K v) Hrep1)
          as [tp2 [t2 [Hr2 [Hrep2 Ht2]]]].
        destruct tp2 as [[l2 h2] r2]; destruct (tape_represents_head _ _ _ _ _ Hrep2) as [_ Eh2]; simpl in Eh2; subst h2.
        assert (Eret : ret_top_branch subs K Base top =
                       TMP_Seq (TMP_Act 10 Stay)
                         (TMP_Seq (pull_L_pred K is_34)
                                  (swap_xy_prog K Base (12 + 2 * idx2)))).
        { unfold ret_top_branch, top.
          replace (12 + 2 * idx2 + 1 =? 6) with false by (symmetry; apply Nat.eqb_neq; lia).
          replace (12 + 2 * idx2 + 1 =? 7) with false by (symmetry; apply Nat.eqb_neq; lia).
          replace (12 <=? 12 + 2 * idx2 + 1) with true by (symmetry; apply Nat.leb_le; lia).
          replace (12 + 2 * idx2 + 1 <? Base) with true by (symmetry; apply Nat.ltb_lt; lia).
          replace (12 + 2 * idx2 + 1 - 12) with (2 * idx2 + 1) by lia.
          replace (12 + 2 * idx2 + 1 - 13) with (2 * idx2) by lia.
          destruct (odd_2m1 idx2) as [-> ->]; reflexivity. }
        destruct (tmp_set_head_spec K 10 top (rev (pre_data x) ++ 9 :: enc_stack subs k') (pre_data v) (l2, top, r2)
                    ltac:(lia) ltac:(unfold top; lia) ltac:(lia) ltac:(lia) Hrep2)
          as [tp3 [t3 [Hr3 [Hrep3 Ht3]]]].
        assert (Hrx_p : forall z0, In z0 (rev (pre_data x)) -> 1 <= z0 /\ z0 < K /\ is_34 z0 = true)
          by (intros z0 Hz0; apply in_rev in Hz0; destruct (pre_data_syms x z0 Hz0) as [-> | ->]; repeat split; try lia; reflexivity).
        assert (H10vK : forall z0, In z0 (10 :: pre_data v) -> 1 <= z0 /\ z0 < K)
          by (intros z0 [<- | Hz0]; [lia | exact (Hp3K v z0 Hz0)]).
        destruct (pull_L_pred_spec K is_34 (rev (pre_data x)) 9 (enc_stack subs k') (10 :: pre_data v) tp3
                    ltac:(lia) ltac:(lia) eq_refl Hrx_p H10vK Hrep3)
          as [tp4 [[t4 [Hr4 Ht4]] Hrep4]].
        rewrite rev_involutive in Hrep4; rewrite length_rev, pre_data_len in Ht4.
        destruct (swap_xy_prog_spec K Base (12 + 2 * idx2) (pre_data x) (pre_data v) (enc_stack subs k') tp4
                    HK HB ltac:(lia) (pre_data_syms x) (pre_data_syms v) Hrep4)
          as [tp5 [[t5 [Hr5 Ht5]] Hrep5]]; rewrite !pre_data_len in Ht5.
        assert (Hbr_run : tmp_runs K (ret_top_branch subs K Base top) (l2, top, r2) tp5 (t3 + (t4 + t5)))
          by (rewrite Eret; eapply tmpr_seq; [exact Hr3 | eapply tmpr_seq; [exact Hr4 | exact Hr5]]).
        destruct (tmp_switch_runs K Base 0 (ret_top_branch subs K Base) l2 top r2 tp5 (t3 + (t4 + t5))
                    ltac:(unfold top; lia) ltac:(unfold top; lia) Hbr_run)
          as [tsw [Hrsw Htsw]].
        exists top, (rev (pre_data x) ++ 9 :: enc_stack subs k'), tp5, (t2 + tsw).
        split; [exact Estk | split; [unfold top; lia | split; [unfold top; lia |
          split; [eapply tmpr_seq; [exact Hr2 | exact Hrsw] | split]]]].
        + assert (Ht5_n : t5 <= 100 * K * N_sz * N_sz).
          { assert (50 * K * (sz x + sz v + 15) * (sz v + 2) <= 50 * K * (2 * N_sz) * N_sz)
              by (apply mul3_mono; [lia | unfold N_sz in *; simpl in *; lia | unfold N_sz in *; simpl in *; lia]).
            replace (50 * K * (2 * N_sz) * N_sz) with (100 * K * N_sz * N_sz) in H
              by (replace (50 * K * (2 * N_sz)) with (100 * K * N_sz)
                    by (replace (50 * K * (2 * N_sz)) with ((50 * K) * (2 * N_sz)) by reflexivity;
                        rewrite Nat.mul_assoc; f_equal; rewrite <- Nat.mul_assoc, (Nat.mul_comm K 2), Nat.mul_assoc; f_equal; lia);
                  reflexivity).
            lia. }
          assert (Ht4_n : t4 <= 2 * K * N_sz) by (eapply Nat.le_trans; [exact Ht4 | apply Nat.mul_le_mono; [lia | lia]]).
          assert (Ht23_n : t2 + t3 + Base + 2 <= 4 * K * N_sz)
            by (assert (H34 : 3 * K <= 4 * K * N_sz)
                  by (replace (3 * K) with ((3 * K) * 1) at 1 by lia; apply Nat.mul_le_mono; [apply Nat.mul_le_mono; lia | lia]);
                eapply Nat.le_trans; [| exact H34]; lia).
          assert (H6_50 : 6 * K * N_sz <= 50 * K * N_sz * N_sz)
            by (replace (6 * K * N_sz) with ((6 * K * N_sz) * 1) at 1 by lia; apply Nat.mul_le_mono; [apply mul3_mono; lia | lia]).
          set (KN := K * N_sz).
          replace (2 * K * N_sz) with (2 * KN) in Ht4_n by (unfold KN; rewrite !Nat.mul_assoc; reflexivity).
          replace (4 * K * N_sz) with (4 * KN) in Ht23_n by (unfold KN; rewrite !Nat.mul_assoc; reflexivity).
          replace (6 * K * N_sz) with (6 * KN) in H6_50 by (unfold KN; rewrite !Nat.mul_assoc; reflexivity).
          set (P := K * N_sz * N_sz).
          replace (100 * K * N_sz * N_sz) with (100 * P) in Ht5_n by (unfold P; rewrite !Nat.mul_assoc; reflexivity).
          replace (50 * K * N_sz * N_sz) with (50 * P) in H6_50 by (unfold P; rewrite !Nat.mul_assoc; reflexivity).
          replace (200 * K * N_sz * N_sz) with (200 * P) by (unfold P; rewrite !Nat.mul_assoc; reflexivity).
          lia.
        + unfold ms_rep, enc_stack; simpl; rewrite <- !app_assoc; simpl; exact Hrep5.
      - (* Fr_Fork2 y *)
        assert (Estk : enc_stack subs (Fr_Fork2 y :: k') = 7 :: rev (pre_data y) ++ 9 :: enc_stack subs k')
          by (unfold enc_stack; simpl; rewrite <- !app_assoc; simpl; reflexivity).
        rewrite Estk in Hrep1.
        assert (Hsz_y : sz y + 5 <= N_sz)
          by (unfold N_sz; cbn [ms_stack]; rewrite Estk; simpl; rewrite !length_app, length_rev, pre_data_len; lia).
        destruct (tmp_step_L_spec K 7 (rev (pre_data y) ++ 9 :: enc_stack subs k') (pre_data v) tp1
                    ltac:(lia) ltac:(lia) (Hp3K v) Hrep1)
          as [tp2 [t2 [Hr2 [Hrep2 Ht2]]]].
        destruct tp2 as [[l2 h2] r2]; destruct (tape_represents_head _ _ _ _ _ Hrep2) as [_ Eh2]; simpl in Eh2; subst h2.
        destruct (drop_head_1_spec K Base 7 (rev (pre_data y) ++ 9 :: enc_stack subs k') (pre_data v) (l2, 7, r2)
                    HK ltac:(lia) ltac:(lia) (Hp3B v) Hrep2)
          as [tp3 [t3 [Hr3 [Hrep3 Ht3]]]]; rewrite pre_data_len in Ht3.
        assert (Hry_p : forall z0, In z0 (rev (pre_data y)) -> 1 <= z0 /\ z0 < K /\ is_34 z0 = true)
          by (intros z0 Hz0; apply in_rev in Hz0; destruct (pre_data_syms y z0 Hz0) as [-> | ->]; repeat split; try lia; reflexivity).
        destruct (pull_L_pred_spec K is_34 (rev (pre_data y)) 9 (enc_stack subs k') (pre_data v) tp3
                    ltac:(lia) ltac:(lia) eq_refl Hry_p (Hp3K v) Hrep3)
          as [tp4 [[t4 [Hr4 Ht4]] Hrep4]].
        rewrite rev_involutive in Hrep4; rewrite length_rev, pre_data_len in Ht4.
        destruct (tmp_set_head_spec K 4 9 (enc_stack subs k') (pre_data y ++ pre_data v) tp4
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hrep4)
          as [tp5 [t5 [Hr5 [Hrep5 Ht5]]]].
        change (4 :: pre_data y ++ pre_data v) with (pre_data (N y v)) in Hrep5.
        destruct (push_head_1_spec K Base 5 (enc_stack subs k') (pre_data (N y v)) tp5
                    HK ltac:(lia) (Hp3B (N y v)) Hrep5)
          as [tp6 [t6 [Hr6 [Hrep6 Ht6]]]]; rewrite pre_data_len in Ht6; cbn [sz] in Ht6.
        assert (Hbr_run : tmp_runs K (ret_top_branch subs K Base 7) (l2, 7, r2) tp6 (t3 + (t4 + (t5 + t6))))
          by (unfold ret_top_branch; simpl;
              eapply tmpr_seq; [exact Hr3 | eapply tmpr_seq; [exact Hr4 | eapply tmpr_seq; [exact Hr5 | exact Hr6]]]).
        destruct (tmp_switch_runs K Base 0 (ret_top_branch subs K Base) l2 7 r2 tp6 (t3 + (t4 + (t5 + t6)))
                    ltac:(lia) ltac:(lia) Hbr_run)
          as [tsw [Hrsw Htsw]].
        exists 7, (rev (pre_data y) ++ 9 :: enc_stack subs k'), tp6, (t2 + tsw).
        split; [exact Estk | split; [lia | split; [lia |
          split; [eapply tmpr_seq; [exact Hr2 | exact Hrsw] | split; [| exact Hrep6]]]]].
        assert (Ht3_n : t3 <= 12 * K * N_sz) by (eapply Nat.le_trans; [exact Ht3 | apply Nat.mul_le_mono; [lia | unfold N_sz; simpl; lia]]).
        assert (Ht4_n : t4 <= 2 * K * N_sz) by (eapply Nat.le_trans; [exact Ht4 | apply Nat.mul_le_mono; [lia | lia]]).
        assert (Ht6_n : t6 <= 16 * K * N_sz).
        { assert (H2N : sz y + sz v + 5 <= 2 * N_sz) by (unfold N_sz in *; simpl in *; lia).
          assert (H8N : 8 * K * (1 + sz y + sz v + 4) <= 8 * K * (2 * N_sz)) by (apply Nat.mul_le_mono; lia).
          replace (8 * K * (2 * N_sz)) with (16 * K * N_sz) in H8N
            by (replace (8 * K * (2 * N_sz)) with ((8 * K) * (2 * N_sz)) by reflexivity;
                rewrite Nat.mul_assoc; f_equal; rewrite <- Nat.mul_assoc, (Nat.mul_comm K 2), Nat.mul_assoc; f_equal; lia).
          eapply Nat.le_trans; [exact Ht6 | exact H8N]. }
        assert (Ht25_n : t2 + t5 + Base + 1 <= 10 * K * N_sz)
          by (assert (H3_10 : 3 * K <= 10 * K * N_sz)
                by (replace (3 * K) with ((3 * K) * 1) at 1 by lia; apply Nat.mul_le_mono; [apply Nat.mul_le_mono; lia | lia]);
              eapply Nat.le_trans; [| exact H3_10]; lia).
        assert (H40_200 : 40 * K * N_sz <= 200 * K * N_sz * N_sz)
          by (replace (40 * K * N_sz) with ((40 * K * N_sz) * 1) at 1 by lia; apply Nat.mul_le_mono; [apply mul3_mono; lia | lia]).
        set (KN := K * N_sz).
        replace (12 * K * N_sz) with (12 * KN) in Ht3_n by (unfold KN; rewrite !Nat.mul_assoc; reflexivity).
        replace (2 * K * N_sz) with (2 * KN) in Ht4_n by (unfold KN; rewrite !Nat.mul_assoc; reflexivity).
        replace (16 * K * N_sz) with (16 * KN) in Ht6_n by (unfold KN; rewrite !Nat.mul_assoc; reflexivity).
        replace (10 * K * N_sz) with (10 * KN) in Ht25_n by (unfold KN; rewrite !Nat.mul_assoc; reflexivity).
        replace (40 * K * N_sz) with (40 * KN) in H40_200 by (unfold KN; rewrite !Nat.mul_assoc; reflexivity).
        eapply Nat.le_trans; [| exact H40_200]; lia. }
    destruct Hret_br as [top [k_tail [tp' [t_r [Etop [Ht1_b [HtB [Hr_r [Ht_r Hrep']]]]]]]]].
    assert (H5_run : tmp_runs K (interp_head_branch subs K Base 5) (l0, 5, r0) tp' (t1 + t_r))
      by (unfold interp_head_branch; simpl; eapply tmpr_seq; [exact Hr1 | exact Hr_r]).
    destruct (tmp_switch_runs K Base 0 (interp_head_branch subs K Base) l0 5 r0 tp' (t1 + t_r)
                ltac:(lia) ltac:(lia) H5_run)
      as [ts [Hrs Hts]].
    exists tp'; split; [exists ts; split; [exact Hrs |] | exact Hrep'].
    assert (Ht1_n : t1 <= 12 * K * N_sz) by (eapply Nat.le_trans; [exact Ht1 | apply Nat.mul_le_mono; [lia | unfold N_sz; simpl; lia]]).
    assert (HB1_n : Base + 1 <= 8 * K * N_sz)
      by (assert (HK8 : K <= 8 * K * N_sz) by (replace K with (K * 1) at 1 by lia; apply Nat.mul_le_mono; lia);
          eapply Nat.le_trans; [| exact HK8]; lia).
    assert (H20_100 : 20 * K * N_sz <= 100 * K * N_sz * N_sz)
      by (replace (20 * K * N_sz) with ((20 * K * N_sz) * 1) at 1 by lia; apply Nat.mul_le_mono; [apply mul3_mono; lia | lia]).
    set (KN := K * N_sz).
    replace (12 * K * N_sz) with (12 * KN) in Ht1_n by (unfold KN; rewrite !Nat.mul_assoc; reflexivity).
    replace (8 * K * N_sz) with (8 * KN) in HB1_n by (unfold KN; rewrite !Nat.mul_assoc; reflexivity).
    replace (20 * K * N_sz) with (20 * KN) in H20_100 by (unfold KN; rewrite !Nat.mul_assoc; reflexivity).
    set (P := K * N_sz * N_sz).
    replace (200 * K * N_sz * N_sz) with (200 * P) in Ht_r by (unfold P; rewrite !Nat.mul_assoc; reflexivity).
    replace (100 * K * N_sz * N_sz) with (100 * P) in H20_100 by (unfold P; rewrite !Nat.mul_assoc; reflexivity).
    replace (300 * K * N_sz * N_sz) with (300 * P) by (unfold P; rewrite !Nat.mul_assoc; reflexivity).
    lia.
Qed.

Lemma interp_step_term_spec : forall p0 K Base v tp,
  let subs := subprogs p0 in
  Base = 12 + 2 * length subs -> K = 2 * Base ->
  ms_rep subs (MS_Ret [] v) tp ->
  exists l' r' t,
    tmp_runs K (interp_step_fast subs K Base) tp
      (l', if data_eqb v tt_ then 2 else 1, r') t /\
    t <= 150 * K * (sz v + 10).
Proof.
  intros p0 K Base v tp subs HBase HK Hrep.
  assert (HB14 : 14 <= Base) by (unfold subs in *; destruct p0; simpl in *; lia).
  assert (Hp3B : forall d x, In x (pre_data d) -> 1 <= x /\ x < Base)
    by (intros d x Hx; destruct (pre_data_syms d x Hx); lia).
  assert (Hp3K : forall d x, In x (pre_data d) -> 1 <= x /\ x < K)
    by (intros d x Hx; destruct (pre_data_syms d x Hx); lia).
  destruct tp as [[l0 hh] r0].
  destruct (tape_represents_head _ _ _ _ _ Hrep) as [_ Ehh]; simpl in Ehh; subst hh.
  destruct (drop_head_1_spec K Base 5 [6] (pre_data v) (l0, 5, r0) HK ltac:(lia) ltac:(lia) (Hp3B v) Hrep)
    as [tp1 [t1 [Hr1 [Hrep1 Ht1]]]]; rewrite pre_data_len in Ht1.
  destruct (tmp_step_L_spec K 6 [] (pre_data v) tp1 ltac:(lia) ltac:(lia) (Hp3K v) Hrep1)
    as [tp2 [t2 [Hr2 [Hrep2 Ht2]]]].
  destruct tp2 as [[l2 h2] r2]; destruct (tape_represents_head _ _ _ _ _ Hrep2) as [_ Eh2]; simpl in Eh2; subst h2.
  destruct (drop_head_1_spec K Base 6 [] (pre_data v) (l2, 6, r2) HK ltac:(lia) ltac:(lia) (Hp3B v) Hrep2)
    as [tp3 [t3 [Hr3 [Hrep3 Ht3]]]]; rewrite pre_data_len in Ht3.
  destruct (check_tt_prog_spec K Base v [] tp3 HK HB14 Hrep3)
    as [l' [r' [t4 [Hr4 Ht4]]]].
  assert (Hbr6 : tmp_runs K (ret_top_branch subs K Base 6) (l2, 6, r2)
                   (l', if data_eqb v tt_ then 2 else 1, r') (t3 + t4))
    by (unfold ret_top_branch; simpl; eapply tmpr_seq; [exact Hr3 | exact Hr4]).
  destruct (tmp_switch_runs K Base 0 (ret_top_branch subs K Base) l2 6 r2 _ (t3 + t4)
              ltac:(lia) ltac:(lia) Hbr6)
    as [tsw1 [Hrsw1 Htsw1]].
  assert (Hbr5 : tmp_runs K (interp_head_branch subs K Base 5) (l0, 5, r0) _ (t1 + (t2 + tsw1)))
    by (unfold interp_head_branch; simpl; eapply tmpr_seq; [exact Hr1 | eapply tmpr_seq; [exact Hr2 | exact Hrsw1]]).
  destruct (tmp_switch_runs K Base 0 (interp_head_branch subs K Base) l0 5 r0 _ (t1 + (t2 + tsw1))
              ltac:(lia) ltac:(lia) Hbr5)
    as [tsw2 [Hrsw2 Htsw2]].
  exists l', r', tsw2; split; [exact Hrsw2 |].
  rewrite !Nat.mul_add_distr_l in Ht1, Ht3, Ht4 |- *; lia.
Qed.

(** Complete WhileLanguage -> Single-Tape TM Compiler: *)
Definition compile_while_prog (p0 : prog) : TMProg :=
  let subs := subprogs p0 in
  let Base := 12 + 2 * length subs in
  let K := 2 * Base in
  TMP_Seq (init_enc_bits K Base)
          (TMP_While (fun h => 5 <=? h) (interp_step_fast subs K Base)).

Definition compile_while_to_tm (p0 : prog) : TM :=
  let subs := subprogs p0 in
  let Base := 12 + 2 * length subs in
  let K := 2 * Base in
  tmp_to_tm K (compile_while_prog p0) (fun h => h =? 2).

Theorem compile_while_to_tm_valid : forall p0,
  tm_valid (compile_while_to_tm p0).
Proof.
  intro p0; unfold compile_while_to_tm, compile_while_prog.
  set (subs := subprogs p0); set (Base := 12 + 2 * length subs); set (K := 2 * Base).
  assert (HB14 : 14 <= Base) by (unfold Base, subs; destruct p0; simpl; lia).
  apply tmp_to_tm_valid; [unfold K; lia |].
  cbn [tmp_wf_b]; apply andb_true_intro; split;
    [apply init_enc_bits_wf; unfold K; lia | apply (interp_step_fast_wf p0 K Base eq_refl eq_refl)].
Qed.

Lemma tmp_to_tm_final_step : forall K P accept_b l h r,
  tmc_state (tm_step (tmp_to_tm K P accept_b) (mkTMCfg (tmp_size P) l h r)) =
  (if accept_b h then tm_accept (tmp_to_tm K P accept_b) else tm_reject (tmp_to_tm K P accept_b)).
Proof.
  intros K P accept_b l h r.
  unfold tm_step, tm_is_halted, tmp_to_tm; simpl.
  replace (tmp_size P =? tmp_size P + 1) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (tmp_size P =? tmp_size P + 2) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (tmp_size P <? tmp_size P) with false by (symmetry; apply Nat.ltb_ge; lia).
  rewrite Nat.eqb_refl; destruct (accept_b h); reflexivity.
Qed.

Lemma tmp_to_tm_seq_forward : forall K P accept_b w l' h' r' t,
  let M := tmp_to_tm K P accept_b in
  tmp_runs K P (tmc_left (tm_init M w), tmc_head (tm_init M w), tmc_right (tm_init M w))
    (l', h', r') t ->
  tm_halts_in M w (t + 1) (accept_b h').
Proof.
  intros K P accept_b w l' h' r' t M HrunP.
  assert (Hag : forall q, 0 <= q < 0 + tmp_size P ->
            tm_is_halted M q = false /\
            forall a, a < K -> tm_trans M q a = tmp_gen P 0 (tmp_size P) q a)
    by (intros q Hq; unfold M; apply tmp_to_tm_agrees; lia).
  pose proof (tmp_runs_to_tm_run K M P _ _ t HrunP 0 (tmp_size P) Hag) as Erun.
  cbv beta iota in Erun.
  assert (Ec0 : mkTMCfg 0 (tmc_left (tm_init M w)) (tmc_head (tm_init M w)) (tmc_right (tm_init M w)) = tm_init M w)
    by (destruct w; reflexivity).
  rewrite Ec0 in Erun.
  unfold tm_halts_in; rewrite tm_run_add, Erun; cbn [tm_run].
  unfold M; rewrite tmp_to_tm_final_step.
  destruct (accept_b h'); reflexivity.
Qed.

Lemma tmp_to_tm_seq_while_agrees : forall K P_init cond P_body accept_b,
  let P := TMP_Seq P_init (TMP_While cond P_body) in
  let M := tmp_to_tm K P accept_b in
  let q_lp := tmp_size P_init in
  let PW := TMP_While cond P_body in
  (forall q, 0 <= q < 0 + q_lp ->
     tm_is_halted M q = false /\
     forall a, a < K -> tm_trans M q a = tmp_gen P_init 0 q_lp q a) /\
  tm_is_halted M q_lp = false /\
  (forall q, q_lp <= q < q_lp + tmp_size PW ->
     tm_is_halted M q = false /\
     forall a, a < K -> tm_trans M q a = tmp_gen PW q_lp (tmp_size P) q a) /\
  (forall q, q_lp + 1 <= q < q_lp + 1 + tmp_size P_body ->
     tm_is_halted M q = false /\
     forall a, a < K -> tm_trans M q a = tmp_gen P_body (q_lp + 1) q_lp q a) /\
  (forall la ha ra, ha < K -> cond ha = true ->
     tm_step M (mkTMCfg q_lp la ha ra) = mkTMCfg (q_lp + 1) la ha ra).
Proof.
  intros K P_init cond P_body accept_b P M q_lp PW.
  assert (Hq_lp_lt : q_lp < tmp_size P)
    by (unfold P, q_lp; cbn [tmp_size]; pose proof (tmp_size_pos P_body); lia).
  assert (Hag_in : forall q, 0 <= q < 0 + q_lp ->
            tm_is_halted M q = false /\
            forall a, a < K -> tm_trans M q a = tmp_gen P_init 0 q_lp q a).
  { intros q Hq; destruct (tmp_to_tm_agrees K P accept_b q ltac:(lia)) as [Hnh Htr].
    fold M in Hnh, Htr; split; [exact Hnh | intros a Ha; rewrite (Htr a Ha)].
    unfold P; cbn [tmp_gen Nat.add]; fold q_lp.
    replace (q <? q_lp) with true by (symmetry; apply Nat.ltb_lt; lia); reflexivity. }
  assert (Hnh_qlp : tm_is_halted M q_lp = false)
    by (unfold M; exact (proj1 (tmp_to_tm_agrees K P accept_b q_lp Hq_lp_lt))).
  assert (Hag_pw : forall q, q_lp <= q < q_lp + tmp_size PW ->
            tm_is_halted M q = false /\
            forall a, a < K -> tm_trans M q a = tmp_gen PW q_lp (tmp_size P) q a).
  { intros q Hq.
    assert (HqP : q < tmp_size P) by (unfold P, PW, q_lp in *; cbn [tmp_size] in *; lia).
    destruct (tmp_to_tm_agrees K P accept_b q HqP) as [Hnh Htr].
    fold M in Hnh, Htr; split; [exact Hnh | intros a Ha; rewrite (Htr a Ha)].
    unfold P; fold PW; cbn [tmp_gen Nat.add]; fold q_lp.
    replace (q <? q_lp) with false by (symmetry; apply Nat.ltb_ge; lia); reflexivity. }
  assert (Hag_body : forall q, q_lp + 1 <= q < q_lp + 1 + tmp_size P_body ->
            tm_is_halted M q = false /\
            forall a, a < K -> tm_trans M q a = tmp_gen P_body (q_lp + 1) q_lp q a).
  { intros q Hq.
    destruct (Hag_pw q ltac:(unfold PW; cbn [tmp_size]; lia)) as [Hnh Htr].
    split; [exact Hnh | intros a Ha; rewrite (Htr a Ha); unfold PW; cbn [tmp_gen]].
    replace (q =? q_lp) with false by (symmetry; apply Nat.eqb_neq; lia); reflexivity. }
  assert (Hstep_qlp : forall la ha ra, ha < K -> cond ha = true ->
            tm_step M (mkTMCfg q_lp la ha ra) = mkTMCfg (q_lp + 1) la ha ra).
  { intros la ha ra HhaK Hc.
    destruct (Hag_pw q_lp ltac:(unfold PW; cbn [tmp_size]; pose proof (tmp_size_pos P_body); lia))
      as [Hnh0 Htr0].
    unfold tm_step; cbn [tmc_state tmc_left tmc_head tmc_right];
      rewrite Hnh0, (Htr0 ha HhaK); unfold PW; cbn [tmp_gen].
    rewrite Nat.eqb_refl, Hc; reflexivity. }
  exact (conj Hag_in (conj Hnh_qlp (conj Hag_pw (conj Hag_body Hstep_qlp)))).
Qed.

(** Forward polynomial-time simulation of runs_bitcost on compile_while_to_tm: *)
Theorem compile_while_to_tm_forward_bc : forall p0 w y tb,
  runs_bitcost p0 (enc_bits w) y tb ->
  let subs := subprogs p0 in
  let K := 2 * (12 + 2 * length subs) in
  let Q := max_quote_sz subs in
  let B := 4 * (6 * length w + tb + Q + 30) in
  exists T,
    tm_halts_in (compile_while_to_tm p0) w T (data_eqb y tt_) /\
    T <= 500 * K * (B * B * B * B * B).
Proof.
  intros p0 w y tb Hrb subs K Q B.
  unfold compile_while_to_tm; cbv zeta; fold subs K.
  set (P := compile_while_prog p0).
  set (B0 := 6 * length w + tb + Q + 30).
  change (4 * (6 * length w + tb + Q + 30)) with (4 * B0) in B.
  set (Base := 12 + 2 * length subs) in *.
  set (M := tmp_to_tm K P (fun h => h =? 2)).
  assert (HB14 : 14 <= Base) by (unfold Base, subs; destruct p0; simpl; lia).
  assert (HB0_30 : 30 <= B0) by (unfold B0; lia).
  assert (HB30 : 120 <= B) by (unfold B; lia).
  assert (Hsz_w : sz (enc_bits w) <= 6 * length w + 1)
    by (clear; induction w as [| [|] ws IH]; unfold enc_bits in *; simpl; lia).
  destruct (init_enc_bits_spec K Base M w eq_refl HB14) as [tp0 [[t_in [Hr_in Ht_in]] Hrep0]].
  assert (Hms0 : ms_rep subs (MS_Eval p0 [] (enc_bits w)) tp0).
  { unfold ms_rep, ms_right, enc_stack, subs; rewrite find_prog_head; simpl; exact Hrep0. }
  destruct (ms_eval_runs_bc p0 (enc_bits w) y tb Hrb (6 * length w + 1) [] Hsz_w)
    as [n [Hbsteps Hn]].
  pose proof (ms_bsteps_mono (6 * length w + 1 + tb) B0 _ _ _ ltac:(unfold B0; lia) Hbsteps) as HbstepsB.
  assert (Hwf0 : ms_wf subs (MS_Eval p0 [] (enc_bits w))).
  { unfold ms_wf, subs; repeat split; [destruct p0; simpl; lia | constructor | apply subprogs_self]. }
  assert (Hchain : forall m st1 st2 tp_a,
    ms_bsteps B0 m st1 st2 ->
    ms_wf subs st1 ->
    ms_rep subs st1 tp_a ->
    st2 = MS_Ret [] y ->
    let L_st := length (enc_stack subs (ms_stack st1)) + m * (B0 + 3) + B0 + Q + 25 in
    exists l' r' t_lp,
      tmp_runs K (TMP_While (fun h => 5 <=? h) (interp_step_fast subs K Base))
        tp_a (l', if data_eqb y tt_ then 2 else 1, r') t_lp /\
      t_lp <= 302 * K * (m + 1) * (L_st * L_st)).
  { intros m st1 st2 tp_a Hbs. revert tp_a.
    induction Hbs as [st Hsz | m st1 st2 st3 Hsz Est Hbs IH]; intros tp_a Hwf Hra Est2 L_st.
    - subst st.
      destruct (interp_step_term_spec p0 K Base y tp_a eq_refl eq_refl Hra)
        as [l' [r' [tt [Hrt Htt]]]].
      destruct tp_a as [[la ha] ra].
      destruct (tape_represents_head _ _ _ _ _ Hra) as [_ Eha]; simpl in Eha; subst ha.
      exists l', r', (1 + tt + 1); split.
      + eapply tmpr_while_true; [unfold K, Base; lia | reflexivity | exact Hrt |].
        apply tmpr_while_false; [destruct (data_eqb y tt_); unfold K, Base; lia
                                | destruct (data_eqb y tt_); reflexivity].
      + assert (HszL : sz y + 10 <= L_st) by (unfold L_st; simpl in *; lia).
        assert (HL1 : 1 <= L_st) by (unfold L_st; lia).
        assert (Htt' : tt <= 150 * K * L_st)
          by (eapply Nat.le_trans; [exact Htt | apply Nat.mul_le_mono; lia]).
        assert (H2KL : 2 <= 2 * K * L_st)
          by (change 2 with (2 * 1 * 1); apply mul3_mono; [lia | unfold K, Base; lia | lia]).
        assert (H152 : 1 + tt + 1 <= 152 * K * L_st).
        { set (KL := K * L_st).
          replace (150 * K * L_st) with (150 * KL) in Htt' by (unfold KL; rewrite !Nat.mul_assoc; reflexivity).
          replace (2 * K * L_st) with (2 * KL) in H2KL by (unfold KL; rewrite !Nat.mul_assoc; reflexivity).
          replace (152 * K * L_st) with (152 * KL) by (unfold KL; rewrite !Nat.mul_assoc; reflexivity).
          lia. }
        eapply Nat.le_trans; [exact H152 |].
        replace (152 * K * L_st) with (152 * K * 1 * (L_st * 1)) by (rewrite !Nat.mul_1_r; reflexivity).
        apply mul3_mono; [unfold K, Base; lia | lia | apply Nat.mul_le_mono; lia].
    - pose proof (ms_step_wf p0 st1 st2 Hwf Est) as Hwf2.
      pose proof (ms_step_stack_grow subs B0 st1 st2 Hsz Est) as Hgrow.
      destruct (interp_step_nonterm_spec p0 K Base st1 st2 tp_a eq_refl eq_refl Hwf Est Hra)
        as [tp_b [[t1 [Hr1 Ht1]] Hrb']].
      destruct (IH tp_b Hwf2 Hrb' Est2) as [l' [r' [t2 [Hr2 Ht2]]]].
      destruct tp_a as [[la ha] ra].
      destruct (tape_represents_head _ _ _ _ _ Hra) as [_ Eha].
      assert (Hha5 : ha < K /\ (5 <=? ha) = true).
      { destruct st1 as [p1 k1 x1 | k1 v1]; simpl in Eha, Hwf; subst ha.
        - destruct Hwf as [_ [_ Hp1]]; destruct (find_prog_spec subs p1 Hp1);
            split; [unfold K, Base; lia | apply Nat.leb_le; lia].
        - split; [unfold K, Base; lia | reflexivity]. }
      destruct Hha5 as [HhaK Hha_ge].
      exists l', r', (1 + t1 + t2); split.
      + eapply tmpr_while_true; [exact HhaK | exact Hha_ge | exact Hr1 | exact Hr2].
      + fold subs in Ht1.
        set (N1 := length (enc_stack subs (ms_stack st1)) + ms_curr_sz st1 + max_quote_sz subs + 25) in Ht1.
        set (L2 := length (enc_stack subs (ms_stack st2)) + m * (B0 + 3) + B0 + Q + 25) in Ht2.
        assert (HN1_L : N1 <= L_st) by (unfold N1, L_st, Q; lia).
        assert (HL2_L : L2 <= L_st) by (unfold L2, L_st; rewrite Nat.mul_succ_l; lia).
        assert (Ht1_L : t1 <= 300 * K * (L_st * L_st)).
        { replace (300 * K * N1 * N1) with (300 * K * (N1 * N1)) in Ht1 by (rewrite !Nat.mul_assoc; reflexivity).
          eapply Nat.le_trans; [exact Ht1 | apply Nat.mul_le_mono; [lia | apply Nat.mul_le_mono; exact HN1_L]]. }
        assert (Ht2_L : t2 <= 302 * K * (m + 1) * (L_st * L_st))
          by (eapply Nat.le_trans; [exact Ht2 | apply mul3_mono; [lia | lia | apply Nat.mul_le_mono; exact HL2_L]]).
        assert (H1_2 : 1 <= 2 * K * (L_st * L_st))
          by (change 1 with (1 * 1 * (1 * 1)); apply Nat.mul_le_mono;
              [apply Nat.mul_le_mono; [lia | unfold K, Base; lia] | apply Nat.mul_le_mono; unfold L_st; lia]).
        replace (302 * K * (S m + 1) * (L_st * L_st))
          with (2 * K * (L_st * L_st) + 300 * K * (L_st * L_st) + 302 * K * (m + 1) * (L_st * L_st))
          by (replace (302 * K * (S m + 1)) with (2 * K + 300 * K + 302 * K * (m + 1))
                by (replace (S m + 1) with (S (m + 1)) by lia; rewrite Nat.mul_succ_r; lia);
              rewrite !Nat.mul_add_distr_r; reflexivity).
        apply Nat.add_le_mono; [apply Nat.add_le_mono; [exact H1_2 | exact Ht1_L] | exact Ht2_L]. }
  destruct (Hchain n _ _ tp0 HbstepsB Hwf0 Hms0 eq_refl) as [l' [r' [t_lp [Hr_lp Ht_lp]]]].
  assert (HrunP : tmp_runs K P (tmc_left (tm_init M w), tmc_head (tm_init M w), tmc_right (tm_init M w))
                    (l', if data_eqb y tt_ then 2 else 1, r') (t_in + t_lp))
    by (unfold P, compile_while_prog; fold subs Base K; eapply tmpr_seq; [exact Hr_in | exact Hr_lp]).
  exists ((t_in + t_lp) + 1); split.
  - pose proof (tmp_to_tm_seq_forward K P (fun h => h =? 2) w l' (if data_eqb y tt_ then 2 else 1) r' (t_in + t_lp) HrunP) as Hh.
    cbv zeta in Hh; fold M in Hh.
    destruct (data_eqb y tt_); exact Hh.
  - assert (HnB : n + 1 <= B) by (unfold B, B0; lia).
    set (L0 := length (enc_stack subs (ms_stack (MS_Eval p0 [] (enc_bits w)))) + n * (B0 + 3) + B0 + Q + 25) in Ht_lp.
    assert (HL0_B2 : L0 <= B * B).
    { unfold L0, enc_stack; cbn [ms_stack flat_map app length].
      assert (n * (B0 + 3) <= (3 * B0) * (B0 + 3)) by (apply Nat.mul_le_mono; [unfold B0; lia | lia]).
      assert ((3 * B0) * (B0 + 3) + B0 + Q + 26 <= 4 * (B0 * B0)).
      { rewrite Nat.mul_add_distr_l.
        assert (3 * B0 * 3 + B0 + Q + 26 <= B0 * 13) by (unfold B0; lia).
        assert (B0 * 13 <= B0 * B0) by (apply Nat.mul_le_mono; lia).
        replace (3 * B0 * B0) with (3 * (B0 * B0)) in * by (rewrite !Nat.mul_assoc; reflexivity).
        set (BB := B0 * B0) in *; lia. }
      assert (4 * (B0 * B0) <= B * B)
        by (unfold B; replace (4 * (B0 * B0)) with ((4 * B0) * (1 * B0))
              by (rewrite !Nat.mul_assoc; f_equal; lia);
            apply Nat.mul_le_mono; lia).
      set (BB0 := B0 * B0) in *; set (BB1 := B * B) in *; lia. }
    assert (HL0_sq : L0 * L0 <= (B * B) * (B * B))
      by (apply Nat.mul_le_mono; exact HL0_B2).
    assert (Ht_lp_B5 : t_lp <= 302 * K * (B * B * B * B * B)).
    { assert (t_lp <= 302 * K * B * ((B * B) * (B * B)))
        by (eapply Nat.le_trans; [exact Ht_lp | apply mul3_mono; [lia | exact HnB | exact HL0_sq]]).
      replace (302 * K * B * ((B * B) * (B * B))) with (302 * K * (B * B * B * B * B)) in H
        by (rewrite !Nat.mul_assoc; reflexivity).
      exact H. }
    assert (Ht_in_B5 : t_in + 1 <= 150 * K * (B * B * B * B * B)).
    { assert (Ht_in_2 : t_in <= 300 * K * B0 * B0)
        by (eapply Nat.le_trans; [exact Ht_in | apply mul3_mono; [lia | unfold B0; lia | unfold B0; lia]]).
      assert (300 * K * B0 * B0 <= 100 * K * (B * B * B * B * B)).
      { replace (300 * K * B0 * B0) with ((100 * K) * (3 * B0) * B0 * 1 * 1 * 1)
          by (rewrite !Nat.mul_1_r;
              replace ((100 * K) * (3 * B0)) with (300 * K * B0)
                by (rewrite Nat.mul_assoc, <- (Nat.mul_assoc 100 K 3), (Nat.mul_comm K 3), !Nat.mul_assoc; reflexivity);
              reflexivity).
        replace (100 * K * (B * B * B * B * B)) with ((100 * K) * B * B * B * B * B)
          by (rewrite !Nat.mul_assoc; reflexivity).
        apply Nat.mul_le_mono; [| unfold B; lia].
        apply Nat.mul_le_mono; [| unfold B; lia].
        apply Nat.mul_le_mono; [| unfold B; lia].
        apply mul3_mono; [lia | unfold B; lia | unfold B; lia]. }
      assert (H1_50 : 1 <= 50 * K * (B * B * B * B * B))
        by (change 1 with (1 * 1 * (1 * 1 * 1 * 1 * 1));
            apply mul3_mono; [lia | unfold K, Base; lia |
              apply Nat.mul_le_mono; [apply Nat.mul_le_mono; [apply mul3_mono; lia | lia] | lia]]).
      replace (150 * K * (B * B * B * B * B))
        with (100 * K * (B * B * B * B * B) + 50 * K * (B * B * B * B * B))
        by (replace (150 * K) with (100 * K + 50 * K) by lia; rewrite Nat.mul_add_distr_r; reflexivity).
      apply Nat.add_le_mono; [eapply Nat.le_trans; [exact Ht_in_2 | exact H] | exact H1_50]. }
    set (P5 := K * (B * B * B * B * B)).
    replace (302 * K * (B * B * B * B * B)) with (302 * P5) in Ht_lp_B5 by (unfold P5; rewrite !Nat.mul_assoc; reflexivity).
    replace (150 * K * (B * B * B * B * B)) with (150 * P5) in Ht_in_B5 by (unfold P5; rewrite !Nat.mul_assoc; reflexivity).
    replace (500 * K * (B * B * B * B * B)) with (500 * P5) by (unfold P5; rewrite !Nat.mul_assoc; reflexivity).
    lia.
Qed.

(** Determinism + freeze reverse soundness for compile_while_to_tm: *)
Lemma tm_not_halted_before_nonhalted : forall M c t rem,
  tm_is_halted M (tmc_state (tm_run M t c)) = false ->
  tm_is_halted M (tmc_state (tm_run M rem c)) = true ->
  t <= rem /\ tm_run M (rem - t) (tm_run M t c) = tm_run M rem c.
Proof.
  intros M c t rem Hnh Hh.
  destruct (t <=? rem) eqn:Etr.
  - apply Nat.leb_le in Etr.
    split; [exact Etr |].
    replace rem with (t + (rem - t)) at 2 by lia.
    symmetry; apply tm_run_add.
  - apply Nat.leb_gt in Etr; exfalso.
    replace t with (rem + (t - rem)) in Hnh by lia.
    rewrite tm_run_add, (tm_run_halted M (t - rem) (tm_run M rem c) Hh) in Hnh.
    congruence.
Qed.

Theorem compile_while_to_tm_reverse : forall p0 w T acc,
  tm_halts_in (compile_while_to_tm p0) w T acc ->
  exists y,
    exec p0 (enc_bits w) y /\
    data_eqb y tt_ = acc.
Proof.
  intros p0 w T acc Hhalt.
  pose proof (compile_while_to_tm_valid p0) as HvalM.
  unfold compile_while_to_tm, compile_while_prog in Hhalt, HvalM; cbv zeta in Hhalt, HvalM.
  set (subs := subprogs p0) in *.
  set (Base := 12 + 2 * length subs) in *.
  set (K := 2 * Base) in *.
  set (P_init := init_enc_bits K Base) in *.
  set (P_body := interp_step_fast subs K Base) in *.
  set (PW := TMP_While (fun h => 5 <=? h) P_body) in *.
  set (P := TMP_Seq P_init PW) in *.
  set (M := tmp_to_tm K P (fun h => h =? 2)) in *.
  set (q_lp := tmp_size P_init).
  destruct (tmp_to_tm_seq_while_agrees K P_init (fun h => 5 <=? h) P_body (fun h => h =? 2))
    as [Hag_in [Hnh_qlp [Hag_pw [Hag_body Hstep_qlp]]]].
  fold PW P M q_lp in Hag_in, Hnh_qlp, Hag_pw, Hag_body, Hstep_qlp.
  assert (HB14 : 14 <= Base) by (unfold Base, subs; destruct p0; simpl; lia).
  assert (Hish_T : tm_is_halted M (tmc_state (tm_run M T (tm_init M w))) = true).
  { unfold tm_halts_in in Hhalt; unfold tm_is_halted; rewrite Hhalt.
    destruct acc; [rewrite Nat.eqb_refl; reflexivity | rewrite Nat.eqb_refl, orb_true_r; reflexivity]. }
  destruct (init_enc_bits_spec K Base M w eq_refl HB14) as [tp0 [[t_in [Hr_in _]] Hrep0]].
  fold P_init in Hr_in.
  destruct tp0 as [[l0 h0] r0].
  pose proof (tmp_runs_to_tm_run K M P_init _ (l0, h0, r0) t_in Hr_in 0 q_lp Hag_in) as Einit.
  cbv beta iota in Einit.
  assert (Ec0 : mkTMCfg 0 (tmc_left (tm_init M w)) (tmc_head (tm_init M w)) (tmc_right (tm_init M w)) = tm_init M w)
    by (destruct w; reflexivity).
  rewrite Ec0 in Einit.
  assert (Hnh_init : tm_is_halted M (tmc_state (tm_run M t_in (tm_init M w))) = false)
    by (rewrite Einit; cbn [tmc_state]; exact Hnh_qlp).
  destruct (tm_not_halted_before_nonhalted M (tm_init M w) t_in T Hnh_init Hish_T)
    as [Hle_in Erem0].
  assert (Hfuel : forall fuel rem st la ha ra,
    rem < fuel ->
    ms_wf subs st ->
    ms_rep subs st (la, ha, ra) ->
    tmc_state (tm_run M rem (mkTMCfg q_lp la ha ra)) = (if acc then tm_accept M else tm_reject M) ->
    exists out, ms_denotes st out /\ data_eqb out tt_ = acc).
  { induction fuel as [| fuel IH]; intros rem st la ha ra Hrf Hwf Hra Ehalt; [lia |].
    assert (Hish_r : tm_is_halted M (tmc_state (tm_run M rem (mkTMCfg q_lp la ha ra))) = true).
    { unfold tm_is_halted; rewrite Ehalt; destruct acc;
        [rewrite Nat.eqb_refl; reflexivity | rewrite Nat.eqb_refl, orb_true_r; reflexivity]. }
    destruct (tape_represents_head _ _ _ _ _ Hra) as [_ Eha].
    assert (Hha5 : ha < K /\ (5 <=? ha) = true).
    { destruct st as [p1 k1 x1 | k1 v1]; cbn [ms_right List.hd] in Eha; cbn [ms_wf] in Hwf; subst ha.
      - destruct Hwf as [_ [_ Hp1]]; destruct (find_prog_spec subs p1 Hp1);
          split; [unfold K, Base; lia | apply Nat.leb_le; lia].
      - split; [unfold K, Base; lia | reflexivity]. }
    destruct Hha5 as [HhaK Hha_ge].
    pose proof (Hstep_qlp la ha ra HhaK Hha_ge) as Est1.
    destruct (ms_step st) as [st' |] eqn:Emst.
    - (* Non-terminal: steps back to q_lp in 1 + ts >= 2 steps *)
      destruct (interp_step_nonterm_spec p0 K Base st st' (la, ha, ra) eq_refl eq_refl Hwf Emst Hra)
        as [[[lb hb] rb] [[ts [Hrs _]] Hrb]].
      fold subs P_body in Hrs.
      pose proof (tmp_runs_pos _ _ _ _ _ Hrs) as Hts_pos.
      pose proof (tmp_runs_to_tm_run K M P_body _ _ ts Hrs (q_lp + 1) q_lp Hag_body) as Ebody.
      cbv beta iota in Ebody.
      assert (Estep_all : tm_run M (S ts) (mkTMCfg q_lp la ha ra) = mkTMCfg q_lp lb hb rb)
        by (cbn [tm_run]; rewrite Est1; exact Ebody).
      assert (Hnh_all : tm_is_halted M (tmc_state (tm_run M (S ts) (mkTMCfg q_lp la ha ra))) = false)
        by (rewrite Estep_all; cbn [tmc_state]; exact Hnh_qlp).
      destruct (tm_not_halted_before_nonhalted M (mkTMCfg q_lp la ha ra) (S ts) rem Hnh_all Hish_r)
        as [Hle_s Erem_s].
      rewrite Estep_all in Erem_s.
      rewrite <- Erem_s in Ehalt.
      destruct (IH (rem - S ts) st' lb hb rb ltac:(lia) (ms_step_wf p0 st st' Hwf Emst) Hrb Ehalt)
        as [out [Hden Ed]].
      exists out; split; [exact (ms_sound_step st st' out Emst Hden) | exact Ed].
    - (* Terminal: st MUST be MS_Ret [] v *)
      assert (Est_ret : exists v, st = MS_Ret [] v).
      { destruct st as [[| | | d | p1 p2 | p1 p2 | p1] k1 x1 | [| [p2 | p2 x1 | y1] k1] v1];
          cbn [ms_step] in Emst; try discriminate;
          [destruct (data_eqb (hd x1) L); discriminate | exists v1; reflexivity]. }
      destruct Est_ret as [v ->].
      destruct (interp_step_term_spec p0 K Base v (la, ha, ra) eq_refl eq_refl Hra)
        as [l' [r' [tt [Hrt _]]]].
      fold subs P_body in Hrt.
      set (h_res := if data_eqb v tt_ then 2 else 1) in *.
      assert (Hfin_pw : tmp_runs K PW (la, ha, ra) (l', h_res, r') (1 + tt + 1)).
      { eapply tmpr_while_true; [exact HhaK | exact Hha_ge | exact Hrt |].
        apply tmpr_while_false; [unfold h_res; destruct (data_eqb v tt_); unfold K, Base; lia
                                | unfold h_res; destruct (data_eqb v tt_); reflexivity]. }
      pose proof (tmp_runs_to_tm_run K M PW _ _ (1 + tt + 1) Hfin_pw q_lp (tmp_size P) Hag_pw) as Epw.
      cbv beta iota in Epw.
      assert (Efin : tmc_state (tm_run M ((1 + tt + 1) + 1) (mkTMCfg q_lp la ha ra)) =
                     (if data_eqb v tt_ then tm_accept M else tm_reject M)).
      { rewrite tm_run_add, Epw; cbn [tm_run].
        unfold M; rewrite tmp_to_tm_final_step.
        unfold h_res; destruct (data_eqb v tt_); reflexivity. }
      set (t_end := (1 + tt + 1) + 1) in *.
      assert (Hish_end : tm_is_halted M (tmc_state (tm_run M t_end (mkTMCfg q_lp la ha ra))) = true).
      { unfold tm_is_halted; rewrite Efin; destruct (data_eqb v tt_);
          [rewrite Nat.eqb_refl; reflexivity | rewrite Nat.eqb_refl, orb_true_r; reflexivity]. }
      (* Freeze argument: running both rem and t_end to rem + t_end agrees! *)
      assert (E1 : tm_run M (rem + t_end) (mkTMCfg q_lp la ha ra) = tm_run M rem (mkTMCfg q_lp la ha ra))
        by (rewrite tm_run_add; apply tm_run_halted; exact Hish_r).
      assert (E2 : tm_run M (t_end + rem) (mkTMCfg q_lp la ha ra) = tm_run M t_end (mkTMCfg q_lp la ha ra))
        by (rewrite tm_run_add; apply tm_run_halted; exact Hish_end).
      replace (t_end + rem) with (rem + t_end) in E2 by lia.
      assert (Est_eq : tmc_state (tm_run M t_end (mkTMCfg q_lp la ha ra)) =
                       tmc_state (tm_run M rem (mkTMCfg q_lp la ha ra)))
        by congruence.
      rewrite Efin, Ehalt in Est_eq.
      destruct HvalM as [_ [_ [_ [_ [Hneq _]]]]].
      exists v; split; [simpl; apply se_nil |].
      destruct (data_eqb v tt_), acc; try reflexivity;
        [exfalso; exact (Hneq Est_eq) | exfalso; exact (Hneq (eq_sym Est_eq))]. }
  assert (Hms0 : ms_rep subs (MS_Eval p0 [] (enc_bits w)) (l0, h0, r0))
    by (unfold ms_rep, ms_right, enc_stack, subs; rewrite find_prog_head; simpl; exact Hrep0).
  assert (Hwf0 : ms_wf subs (MS_Eval p0 [] (enc_bits w)))
    by (unfold ms_wf, subs; repeat split; [destruct p0; simpl; lia | constructor | apply subprogs_self]).
  rewrite Einit in Erem0.
  unfold tm_halts_in in Hhalt.
  rewrite <- Erem0 in Hhalt.
  destruct (Hfuel (S (T - t_in)) (T - t_in) (MS_Eval p0 [] (enc_bits w)) l0 h0 r0
              ltac:(lia) Hwf0 Hms0 Hhalt)
    as [out [[v_in [Hex Hse]] <-]].
  inversion Hse; subst.
  exists out; split; [exact Hex | reflexivity].
Qed.

(** ========================================================================= *)
(** 4C. Bidirectional Capstone Equivalences: Turing Machines <-> WhileLanguage *)
(** ========================================================================= *)

Theorem compile_while_to_tm_accept_iff : forall p0 w,
  exec p0 (enc_bits w) tt_ <->
  exists T, tm_halts_in (compile_while_to_tm p0) w T true.
Proof.
  intros p0 w; split.
  - intro Hex.
    destruct (exec_runs_bitcost _ _ _ Hex) as [tb Hrb].
    destruct (compile_while_to_tm_forward_bc p0 w tt_ tb Hrb) as [T [Hh _]].
    replace (data_eqb tt_ tt_) with true in Hh by (symmetry; apply data_eqb_eq; reflexivity).
    exists T; exact Hh.
  - intros [T Hh].
    destruct (compile_while_to_tm_reverse p0 w T true Hh) as [y [Hex Ed]].
    apply data_eqb_eq in Ed as ->; exact Hex.
Qed.

Theorem compile_while_to_tm_reject_iff : forall p0 w,
  (exists y, y <> tt_ /\ exec p0 (enc_bits w) y) <->
  exists T, tm_halts_in (compile_while_to_tm p0) w T false.
Proof.
  intros p0 w; split.
  - intros [y [Hne Hex]].
    destruct (exec_runs_bitcost _ _ _ Hex) as [tb Hrb].
    destruct (compile_while_to_tm_forward_bc p0 w y tb Hrb) as [T [Hh _]].
    replace (data_eqb y tt_) with false in Hh
      by (destruct (data_eqb y tt_) eqn:E; [apply data_eqb_eq in E; contradiction | reflexivity]).
    exists T; exact Hh.
  - intros [T Hh].
    destruct (compile_while_to_tm_reverse p0 w T false Hh) as [y [Hex Ed]].
    exists y; split; [intro E; subst y; simpl in Ed; discriminate | exact Hex].
Qed.

Theorem re_tm_iff_while : forall Lang,
  re_TM Lang <-> re_bool_lang Lang.
Proof.
  intro Lang; split.
  - intros [M [Hval Hspec]].
    exists (compile_tm_semi M).
    intro w; rewrite (Hspec w), (compile_tm_semi_iff M w Hval); tauto.
  - intros [p Hspec].
    exists (compile_while_to_tm (Seq p (Quote tt_))).
    split; [apply compile_while_to_tm_valid |].
    intro w; rewrite (Hspec w), <- compile_while_to_tm_accept_iff.
    split.
    + intros [y Hy]; eapply ex_seq; [exact Hy | apply ex_quote].
    + intro Hseq; apply seq_inv in Hseq as [y [Hy _]]; exists y; exact Hy.
Qed.

Theorem decidable_tm_iff_while : forall Lang,
  decidable_TM Lang <-> while_decidable_bool Lang.
Proof.
  intro Lang; split.
  - intros [M [Hval Hspec]].
    exists (compile_tm_dec M).
    intro w; destruct (Hspec w) as [T [[Hht HL] | [Hhf HnL]]].
    + destruct (compile_tm_dec_runs_and_bc M w T true Hval Hht) as [[t [Hr _]] _].
      left; split; [exact (runs_exec _ _ _ _ Hr) | exact HL].
    + destruct (compile_tm_dec_runs_and_bc M w T false Hval Hhf) as [[t [Hr _]] _].
      right; split; [exact (runs_exec _ _ _ _ Hr) | exact HnL].
  - intros [r Hspec].
    exists (compile_while_to_tm r).
    split; [apply compile_while_to_tm_valid |].
    intro w; destruct (Hspec w) as [[Htt HL] | [Hff HnL]].
    + destruct (proj1 (compile_while_to_tm_accept_iff r w) Htt) as [T HT].
      exists T; left; split; [exact HT | exact HL].
    + assert (Hex : exists y, y <> tt_ /\ exec r (enc_bits w) y)
        by (exists ff_; split; [discriminate | exact Hff]).
      destruct (proj1 (compile_while_to_tm_reject_iff r w) Hex) as [T HT].
      exists T; right; split; [exact HT | exact HnL].
Qed.

Lemma poly_pow5_bound : forall x u v m : nat,
  x <= u * m + v ->
  let w1 := (u + v) * (u + v) + 1 in
  let w2 := (w1 + w1) * (w1 + w1) + 1 in
  let w5 := (w2 + w2) * (u + v) + 1 in
  x * x * x * x * x <= w5 * (m * m * m * m * m) + w5.
Proof.
  intros x u v m Hx w1 w2 w5.
  pose proof (poly_sq_bound x u v m Hx) as H2; fold w1 in H2.
  pose proof (poly_sq_bound (x * x) w1 w1 (m * m) H2) as H4; fold w2 in H4.
  pose proof (nat_le_sq m) as Hm2.
  pose proof (nat_le_sq (m * m)) as Hm4.
  assert (Hx4 : x * x * x * x <= w2 * (m * m * m * m) + w2)
    by (replace (x * x * x * x) with ((x * x) * (x * x)) by (rewrite !Nat.mul_assoc; reflexivity);
        replace (m * m * m * m) with ((m * m) * (m * m)) by (rewrite !Nat.mul_assoc; reflexivity);
        exact H4).
  assert (Hx5 : (x * x * x * x) * x <= (w2 * (m * m * m * m) + w2) * (u * m + v))
    by (apply Nat.mul_le_mono; [exact Hx4 | exact Hx]).
  eapply Nat.le_trans; [exact Hx5 |].
  unfold w5; clearbody w1 w2.
  destruct m as [| m'].
  - repeat rewrite Nat.mul_0_r; repeat rewrite Nat.add_0_l; repeat rewrite Nat.add_0_r.
    assert (w2 * v <= (w2 + w2) * (u + v)) by (apply Nat.mul_le_mono; lia).
    lia.
  - set (M4 := S m' * S m' * S m' * S m').
    set (M5 := M4 * S m').
    change (S m' * S m' * S m' * S m') with M4.
    change (M4 * S m') with M5.
    assert (HM4_1 : 1 <= M4)
      by (unfold M4; change 1 with (1 * 1 * 1 * 1); apply Nat.mul_le_mono; [apply mul3_mono; lia | lia]).
    assert (Hw2M : w2 * M4 + w2 <= (w2 + w2) * M4)
      by (rewrite Nat.mul_add_distr_r; apply Nat.add_le_mono; [lia | replace w2 with (w2 * 1) at 1 by lia; apply Nat.mul_le_mono; lia]).
    assert (Humv : u * S m' + v <= (u + v) * S m')
      by (rewrite Nat.mul_add_distr_r; apply Nat.add_le_mono; [lia | replace v with (v * 1) at 1 by lia; apply Nat.mul_le_mono; lia]).
    assert (Hprod : (w2 * M4 + w2) * (u * S m' + v) <= ((w2 + w2) * M4) * ((u + v) * S m'))
      by (apply Nat.mul_le_mono; [exact Hw2M | exact Humv]).
    assert (Ecomm : ((w2 + w2) * M4) * ((u + v) * S m') = (((w2 + w2) * (u + v)) * M5)).
    { unfold M5.
      transitivity ((w2 + w2) * (M4 * ((u + v) * S m'))); [symmetry; apply Nat.mul_assoc |].
      transitivity ((w2 + w2) * ((u + v) * (M4 * S m'))); [| apply Nat.mul_assoc].
      f_equal.
      transitivity (((u + v) * S m') * M4); [apply Nat.mul_comm |].
      transitivity ((u + v) * (S m' * M4)); [symmetry; apply Nat.mul_assoc |].
      f_equal; apply Nat.mul_comm. }
    rewrite Ecomm in Hprod.
    eapply Nat.le_trans; [exact Hprod |].
    eapply Nat.le_trans; [apply (Nat.le_add_r _ ((w2 + w2) * (u + v) + 1)) |].
    apply Nat.add_le_mono; [apply Nat.mul_le_mono; lia | lia].
Qed.

Theorem in_P_while_bitcost_to_tm : forall Lang,
  in_P_While_bitcost Lang -> in_P_TM Lang.
Proof.
  intros Lang [r [a [k Hspec]]].
  set (subs := subprogs r).
  set (K := 2 * (12 + 2 * length subs)).
  set (Q := max_quote_sz subs).
  set (U := 4 * (a + 7)).
  set (V := 4 * (2 * a + Q + 40)).
  set (W1 := (U + V) * (U + V) + 1).
  set (W2 := (W1 + W1) * (W1 + W1) + 1).
  set (W5 := (W2 + W2) * (U + V) + 1).
  set (K5 := (k + 1) + (k + 1) + (k + 1) + (k + 1) + (k + 1)).
  set (A5 := (500 * K) * W5).
  exists (compile_while_to_tm r), A5, K5.
  split; [apply compile_while_to_tm_valid |].
  intro w.
  destruct (Hspec w) as [y [tb [Hrb [Htb Hout]]]].
  destruct (compile_while_to_tm_forward_bc r w y tb Hrb) as [T [Hh HT]].
  fold subs K Q in HT.
  set (n := length w) in *.
  set (B := 4 * (6 * n + tb + Q + 30)) in HT.
  destruct (pow_le_succ_pow n k) as [Hpk Hpn].
  assert (HB_lin : B <= U * n ^ (k + 1) + V).
  { clear W1 W2 W5 K5 A5 HT Hh Hrb Hout.
    unfold B, U, V, poly in *.
    assert (Ha : a * n ^ k <= a * (n ^ (k + 1) + 1))
      by (apply Nat.mul_le_mono; [apply Nat.le_refl | exact Hpk]).
    rewrite Nat.mul_add_distr_l in Ha.
    assert (Hn6 : 6 * n <= 6 * (n ^ (k + 1) + 1))
      by (apply Nat.mul_le_mono; [apply Nat.le_refl | exact Hpn]).
    rewrite Nat.mul_add_distr_l in Hn6.
    assert (Hsum : 6 * n + tb + Q + 30 <= (a + 7) * n ^ (k + 1) + (2 * a + Q + 40))
      by (rewrite !Nat.mul_add_distr_r; lia).
    eapply Nat.le_trans; [apply Nat.mul_le_mono; [apply Nat.le_refl | exact Hsum] |].
    rewrite Nat.mul_add_distr_l, Nat.mul_assoc; apply Nat.le_refl. }
  pose proof (poly_pow5_bound B U V (n ^ (k + 1)) HB_lin) as HB5.
  cbv zeta in HB5; fold W1 in HB5; fold W2 in HB5; fold W5 in HB5.
  assert (Epow5 : n ^ (k + 1) * n ^ (k + 1) * n ^ (k + 1) * n ^ (k + 1) * n ^ (k + 1) = n ^ K5).
  { unfold K5; rewrite !Nat.pow_add_r; reflexivity. }
  rewrite Epow5 in HB5.
  exists T; split.
  - eapply Nat.le_trans; [exact HT |].
    transitivity ((500 * K) * (W5 * n ^ K5 + W5)).
    + apply Nat.mul_le_mono; [apply Nat.le_refl | exact HB5].
    + unfold poly, A5; rewrite Nat.mul_add_distr_l, Nat.mul_assoc; apply Nat.le_refl.
  - destruct Hout as [[-> HL] | [-> HnL]].
    + replace (data_eqb tt_ tt_) with true in Hh by (symmetry; apply data_eqb_eq; reflexivity).
      left; split; [exact Hh | exact HL].
    + replace (data_eqb ff_ tt_) with false in Hh by reflexivity.
      right; split; [exact Hh | exact HnL].
Qed.

Theorem in_P_tm_iff_while_bitcost : forall Lang,
  in_P_TM Lang <-> in_P_While_bitcost Lang.
Proof.
  intro Lang; split; [apply in_P_tm_to_while_bitcost | apply in_P_while_bitcost_to_tm].
Qed.

