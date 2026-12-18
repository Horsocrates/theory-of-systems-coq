(** * KleeneRegexChomskyFull.v — Subset construction, Kleene's theorem, Bar-Hillel pumping, and the four-rung Chomsky hierarchy

    Elements: finite bit-vectors BVec k, regular expressions RegExp, parse trees PTree, noncontracting strings
    Roles:    subset state in 2^Q; Kleene DP path stage k; CNF nonterminal; three-zone CSG messenger; RE decider/recognizer
    Rules:    Rabin-Scott subset transition; McNaughton-Yamada-Kleene recursion; epsilon-free/CNF/monotone rewriting; BFS & While simulation

    Proves (0 axioms):
    1. dfa_complement_accepts, nfa_to_dfa_accepts, and nfa_iff_regular_recognized
       (closing NFA <-> DFA subset construction and Automata.dfa_complement semantics);
    2. regex_iff_regular_recognized (full bidirectional Kleene theorem: RegExp <-> regular_recognized);
    3. cfl_pumping_lemma (Bar-Hillel pumping lemma via epsilon-elimination, unit-elimination, and CNF parse trees);
    4. fin_context_free_strictly_inside_context_sensitive (witness {0^n 1 0^n 1 0^n}) and context_sensitive_element_drawn;
    5. context_sensitive_is_while_decidable_bool, context_sensitive_strictly_inside_re_bool, and chomsky_four_rungs_strict
       (regular_recognized ⊊ fin_context_free ⊊ context_sensitive ⊊ re_bool_lang).

    STATUS: 163 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import PeanoNat List Bool Lia.
From ToS Require Import stdlib.Automata.
From ToS Require Import cs.BoundaryDecidability cs.RegularElementFloor.
From ToS Require Import cs.PumpingRoleLimit cs.PumpingPigeonhole cs.ChomskyHierarchy cs.ContextFreeLanguages.
From ToS Require Import cs.WhileLanguage cs.UniversalWhileAndInvariance.
Import ListNotations.

(* ========================================================================= *)
(* 0. Generic Finite-Universe Monotone Fixpoint Closure                      *)
(* ========================================================================= *)

Section FinClosure.
  Context {A : Type} (eqd : forall x y : A, {x = y} + {x <> y}).

  Definition in_bool (x : A) (l : list A) : bool :=
    if in_dec eqd x l then true else false.

  Lemma in_bool_iff : forall x l, in_bool x l = true <-> In x l.
  Proof.
    intros x l. unfold in_bool. destruct (in_dec eqd x l); split; intro H;
      try assumption; try reflexivity; try discriminate; contradiction.
  Qed.

  Definition add_unique_gen (cur cands : list A) : list A :=
    fold_left (fun acc x => if in_bool x acc then acc else x :: acc) cands cur.

  Lemma add_unique_gen_spec : forall cands cur,
    NoDup cur ->
    NoDup (add_unique_gen cur cands) /\
    (forall x, In x (add_unique_gen cur cands) <-> (In x cur \/ In x cands)) /\
    length cur <= length (add_unique_gen cur cands).
  Proof.
    induction cands as [| c rest IH]; intros cur Hnd; simpl.
    - split; [exact Hnd | split; [intro x; tauto | lia]].
    - set (cur' := if in_bool c cur then cur else c :: cur).
      assert (Hnd' : NoDup cur').
      { unfold cur'. destruct (in_bool c cur) eqn:E; [exact Hnd |].
        constructor; [intro H; apply in_bool_iff in H; congruence | exact Hnd]. }
      destruct (IH cur' Hnd') as [Hnd2 [Hin2 Hlen2]].
      split; [exact Hnd2 | split].
      + intro x. rewrite Hin2. unfold cur'.
        destruct (in_bool c cur) eqn:E.
        * apply in_bool_iff in E. split; [intros [H | H]; auto | intros [H | [<- | H]]; auto].
        * simpl. tauto.
      + assert (Hle1 : length cur <= length cur') by (unfold cur'; destruct (in_bool c cur); simpl; lia).
        lia.
  Qed.

  Variable univ : list A.
  Variable step_cands : list A -> list A.

  Fixpoint fin_closure_loop (fuel : nat) (cur : list A) : list A :=
    match fuel with
    | O => cur
    | S f =>
        let next := add_unique_gen cur (step_cands cur) in
        if Nat.eqb (length next) (length cur) then cur
        else fin_closure_loop f next
    end.

  Definition fin_closure (init : list A) : list A :=
    fin_closure_loop (S (length univ)) (add_unique_gen [] init).

  Lemma fin_closure_spec : forall (init : list A) (P : A -> Prop),
    (forall x, In x init -> In x univ) ->
    (forall cur x, (forall y, In y cur -> In y univ) -> In x (step_cands cur) -> In x univ) ->
    (forall x, In x init -> P x) ->
    (forall cur x, (forall y, In y cur -> P y) -> In x (step_cands cur) -> P x) ->
    let res := fin_closure init in
    NoDup res /\
    (forall x, In x init -> In x res) /\
    (forall x, In x res -> In x univ) /\
    (forall x, In x res -> P x) /\
    (forall x, In x (step_cands res) -> In x res).
  Proof.
    intros init P Hinit_u Hstep_u Hinit_P Hstep_P.
    unfold fin_closure.
    set (cur0 := add_unique_gen [] init).
    assert (Hnd0 : NoDup cur0).
    { exact (proj1 (add_unique_gen_spec init [] (NoDup_nil A))). }
    assert (Hin0 : forall x, In x cur0 <-> In x init).
    { intro x. destruct (add_unique_gen_spec init [] (NoDup_nil A)) as [_ [H _]].
      unfold cur0. rewrite H. simpl. tauto. }
    assert (Hu0 : forall x, In x cur0 -> In x univ) by (intros x Hx; apply Hinit_u, Hin0, Hx).
    assert (HP0 : forall x, In x cur0 -> P x) by (intros x Hx; apply Hinit_P, Hin0, Hx).
    assert (Hbud0 : length univ < S (length univ) + length cur0) by lia.
    assert (Hgen : forall fuel cur,
      NoDup cur ->
      (forall x, In x cur -> In x univ) ->
      (forall x, In x cur -> P x) ->
      length univ < fuel + length cur ->
      let res := fin_closure_loop fuel cur in
      NoDup res /\
      (forall x, In x cur -> In x res) /\
      (forall x, In x res -> In x univ) /\
      (forall x, In x res -> P x) /\
      (forall x, In x (step_cands res) -> In x res)).
    { induction fuel as [| f IH]; intros cur Hnd Hu HP Hbud.
      - exfalso. pose proof (NoDup_incl_length Hnd Hu) as Hle. lia.
      - simpl. set (next := add_unique_gen cur (step_cands cur)).
        destruct (add_unique_gen_spec (step_cands cur) cur Hnd) as [Hnd_n [Hin_n Hle_n]].
        fold next in Hnd_n, Hin_n, Hle_n.
        destruct (Nat.eqb_spec (length next) (length cur)) as [Heq | Hne].
        + split; [exact Hnd | split; [intros x Hx; exact Hx | split; [exact Hu | split; [exact HP |]]]].
          intros x Hx. destruct (in_dec eqd x cur) as [Hin | Hnin]; [exact Hin |].
          exfalso.
          assert (Hinc : incl (x :: cur) next).
          { intros y [<- | Hy]; apply Hin_n; [right; exact Hx | left; exact Hy]. }
          assert (Hnd_x : NoDup (x :: cur)) by (constructor; assumption).
          pose proof (NoDup_incl_length Hnd_x Hinc) as Hbad. simpl in Hbad. lia.
        + assert (Hlt : length cur < length next) by lia.
          assert (Hu_n : forall x, In x next -> In x univ).
          { intros x Hx. apply Hin_n in Hx. destruct Hx as [Hx | Hx]; [exact (Hu x Hx) | exact (Hstep_u cur x Hu Hx)]. }
          assert (HP_n : forall x, In x next -> P x).
          { intros x Hx. apply Hin_n in Hx. destruct Hx as [Hx | Hx]; [exact (HP x Hx) | exact (Hstep_P cur x HP Hx)]. }
          destruct (IH next Hnd_n Hu_n HP_n ltac:(lia)) as [R1 [R2 [R3 [R4 R5]]]].
          repeat split; try assumption.
          intros x Hx. apply R2, Hin_n. left; exact Hx. }
    destruct (Hgen (S (length univ)) cur0 Hnd0 Hu0 HP0 Hbud0) as [R1 [R2 [R3 [R4 R5]]]].
    repeat split; try assumption.
    intros x Hx. apply R2, Hin0, Hx.
  Qed.
End FinClosure.

(* ========================================================================= *)
(* 1. Automata.dfa_complement & Rabin-Scott Subset Construction (NFA <-> DFA) *)
(* ========================================================================= *)

Lemma in_accept_iff : forall accept s,
  in_accept accept s = true <-> In s accept.
Proof.
  intros accept s. unfold in_accept. rewrite existsb_exists. split.
  - intros [x [Hx Heq]]. apply Nat.eqb_eq in Heq. subst x. exact Hx.
  - intro Hs. exists s. split; [exact Hs | apply Nat.eqb_refl].
Qed.

Theorem dfa_complement_accepts : forall (d : DFA) (w : list nat),
  dfa_run d (dfa_start d) w < dfa_num_states d ->
  dfa_accepts (dfa_complement d) w = negb (dfa_accepts d w).
Proof.
  intros d w Hlt.
  unfold dfa_accepts. rewrite dfa_complement_start, dfa_complement_run.
  set (q := dfa_run d (dfa_start d) w) in *.
  destruct (in_accept (dfa_accept d) q) eqn:E.
  - cbn [negb]. destruct (in_accept (dfa_accept (dfa_complement d)) q) eqn:Ec; [| reflexivity].
    apply in_accept_iff in Ec. simpl in Ec. apply filter_In in Ec.
    destruct Ec as [_ Hneg]. rewrite E in Hneg. discriminate Hneg.
  - cbn [negb]. apply in_accept_iff. simpl. apply filter_In. split.
    + apply in_seq. lia.
    + rewrite E. reflexivity.
Qed.

Lemma dfa_run_bounded : forall (d : DFA) (w : list nat) (q : nat),
  q < dfa_num_states d ->
  (forall s a, s < dfa_num_states d -> dfa_trans d s a < dfa_num_states d) ->
  dfa_run d q w < dfa_num_states d.
Proof.
  intros d w. induction w as [| a rest IH]; intros q Hq Htr; simpl.
  - exact Hq.
  - apply IH; [apply Htr; exact Hq | exact Htr].
Qed.

Fixpoint BVec (k : nat) : Type :=
  match k with
  | O => unit
  | S k' => (bool * BVec k')%type
  end.

Lemma bvec_eq_dec : forall k (u v : BVec k), {u = v} + {u <> v}.
Proof.
  induction k as [| k IH]; intros u v.
  - destruct u, v. left. reflexivity.
  - destruct u as [b1 u'], v as [b2 v'].
    destruct (bool_dec b1 b2) as [-> | Hnb]; [| right; congruence].
    destruct (IH u' v') as [-> | Hnu]; [left; reflexivity | right; congruence].
Qed.

Fixpoint all_bvecs (k : nat) : list (BVec k) :=
  match k with
  | O => [tt]
  | S k' => map (pair false) (all_bvecs k') ++ map (pair true) (all_bvecs k')
  end.

Lemma all_bvecs_complete : forall k (v : BVec k), In v (all_bvecs k).
Proof.
  induction k as [| k IH]; intro v; simpl.
  - destruct v. left. reflexivity.
  - destruct v as [[|] v']; apply in_or_app; [right | left]; apply in_map; apply IH.
Qed.

Fixpoint subset_of_list {Q : Type} (eqd : forall x y : Q, {x = y} + {x <> y})
  (enum : list Q) (S : list Q) : BVec (length enum) :=
  match enum with
  | [] => tt
  | x :: rest =>
      (if in_dec eqd x S then true else false, subset_of_list eqd rest S)
  end.

Fixpoint list_of_subset {Q : Type} (enum : list Q) : BVec (length enum) -> list Q :=
  match enum with
  | [] => fun _ => []
  | x :: rest => fun v =>
      (if fst v then [x] else []) ++ list_of_subset rest (snd v)
  end.

Lemma subset_to_in : forall {Q : Type} (eqd : forall x y : Q, {x = y} + {x <> y})
  (enum : list Q) (S : list Q) (q : Q),
  In q (list_of_subset enum (subset_of_list eqd enum S)) -> In q S.
Proof.
  intros Q eqd enum S q.
  induction enum as [| x rest IH]; simpl; intro H; [destruct H |].
  apply in_app_iff in H. destruct (in_dec eqd x S) as [HxS | _]; simpl in H.
  - destruct H as [[-> | []] | H]; [exact HxS | exact (IH H)].
  - destruct H as [[] | H]. exact (IH H).
Qed.

Lemma in_to_subset : forall {Q : Type} (eqd : forall x y : Q, {x = y} + {x <> y})
  (enum : list Q) (S : list Q) (q : Q),
  In q enum -> In q S -> In q (list_of_subset enum (subset_of_list eqd enum S)).
Proof.
  intros Q eqd enum S q.
  induction enum as [| x rest IH]; intros Hen HqS; simpl in *; [destruct Hen |].
  apply in_app_iff. destruct Hen as [-> | Hren].
  - destruct (in_dec eqd q S) as [_ | Hno]; [left; simpl; left; reflexivity | contradiction].
  - right. exact (IH Hren HqS).
Qed.

Lemma subset_roundtrip_iff : forall {Q : Type} (eqd : forall x y : Q, {x = y} + {x <> y})
  (enum : list Q) (S : list Q) (q : Q),
  In q enum ->
  (In q (list_of_subset enum (subset_of_list eqd enum S)) <-> In q S).
Proof.
  intros Q eqd enum S q Hen. split.
  - apply subset_to_in.
  - apply in_to_subset. exact Hen.
Qed.

Fixpoint index_bvec (k : nat) : BVec k -> nat :=
  match k with
  | O => fun _ => 0
  | S k' => fun v => (if fst v then Nat.pow 2 k' else 0) + index_bvec k' (snd v)
  end.

Fixpoint bvec_of_nat (k : nat) (n : nat) : BVec k :=
  match k with
  | O => tt
  | S k' =>
      if Nat.ltb n (Nat.pow 2 k')
      then (false, bvec_of_nat k' n)
      else (true, bvec_of_nat k' (n - Nat.pow 2 k'))
  end.

Lemma pow2_pos : forall k, 1 <= Nat.pow 2 k.
Proof. induction k as [| k IH]; simpl; lia. Qed.

Lemma index_bvec_lt : forall k (v : BVec k), index_bvec k v < Nat.pow 2 k.
Proof.
  induction k as [| k IH]; intro v; simpl.
  - lia.
  - destruct v as [[|] u]; simpl; pose proof (IH u); lia.
Qed.

Lemma bvec_of_index : forall k (v : BVec k), bvec_of_nat k (index_bvec k v) = v.
Proof.
  induction k as [| k IH]; intro v; simpl.
  - destruct v. reflexivity.
  - destruct v as [[|] u]; simpl; pose proof (index_bvec_lt k u) as Hlt.
    + destruct (Nat.ltb_spec (Nat.pow 2 k + index_bvec k u) (Nat.pow 2 k)); [lia |].
      replace (Nat.pow 2 k + index_bvec k u - Nat.pow 2 k) with (index_bvec k u) by lia.
      rewrite IH. reflexivity.
    + destruct (Nat.ltb_spec (index_bvec k u) (Nat.pow 2 k)); [| lia].
      rewrite IH. reflexivity.
Qed.

Definition nfa_enum (m : nat) : list nat := seq 0 m.

Definition encode_nat_subset (m : nat) (S : list nat) : nat :=
  index_bvec (length (nfa_enum m)) (subset_of_list Nat.eq_dec (nfa_enum m) S).

Definition decode_nat_subset (m : nat) (code : nat) : list nat :=
  list_of_subset (nfa_enum m) (bvec_of_nat (length (nfa_enum m)) code).

Lemma decode_encode_nat_subset : forall m S q,
  q < m -> (In q (decode_nat_subset m (encode_nat_subset m S)) <-> In q S).
Proof.
  intros m S q Hlt. unfold decode_nat_subset, encode_nat_subset.
  rewrite bvec_of_index. apply subset_roundtrip_iff.
  unfold nfa_enum. apply in_seq. lia.
Qed.

Lemma decode_nat_subset_bounded : forall m code q,
  In q (decode_nat_subset m code) -> q < m.
Proof.
  intros m code q H. unfold decode_nat_subset in H.
  assert (Hen : forall l (v : BVec (length l)), In q (list_of_subset l v) -> In q l).
  { intros l. induction l as [| x rest IH]; intros v H0; simpl in *; [destruct H0 |].
    destruct v as [[|] v']; simpl in H0.
    - destruct H0 as [-> | H0]; [left; reflexivity | right; exact (IH v' H0)].
    - right; exact (IH v' H0). }
  apply Hen in H. unfold nfa_enum in H. apply in_seq in H. lia.
Qed.

Definition nfa_to_dfa (n : NFA) : DFA :=
  let m := nfa_num_states n in
  let Npow := Nat.pow 2 (length (nfa_enum m)) in
  mkDFA Npow
        (encode_nat_subset m (nfa_start n))
        (filter (fun c => existsb (fun s => existsb (Nat.eqb s) (nfa_accept n))
                                  (decode_nat_subset m c))
                (seq 0 Npow))
        (fun c a => encode_nat_subset m (nfa_step n (decode_nat_subset m c) a)).

Definition nfa_well_formed (n : NFA) : Prop :=
  (forall s, In s (nfa_start n) -> s < nfa_num_states n) /\
  (forall s a s', s < nfa_num_states n -> In s' (nfa_trans n s a) -> s' < nfa_num_states n).

Lemma nfa_to_dfa_run_inv : forall (n : NFA) (Hwf : nfa_well_formed n) (w : list nat) (cur : list nat) (c : nat),
  c < dfa_num_states (nfa_to_dfa n) ->
  (forall s, In s cur -> s < nfa_num_states n) ->
  (forall s, In s (decode_nat_subset (nfa_num_states n) c) <-> In s cur) ->
  dfa_run (nfa_to_dfa n) c w < dfa_num_states (nfa_to_dfa n) /\
  (forall s, In s (decode_nat_subset (nfa_num_states n) (dfa_run (nfa_to_dfa n) c w)) <->
             In s (nfa_run n cur w)).
Proof.
  intros n [Hst Htr] w.
  induction w as [| a rest IH]; intros cur c Hc Hcur Heqv; simpl.
  - split; [exact Hc | exact Heqv].
  - set (m := nfa_num_states n) in *.
    set (c' := encode_nat_subset m (nfa_step n (decode_nat_subset m c) a)).
    assert (Hc' : c' < Nat.pow 2 (length (nfa_enum m))) by apply index_bvec_lt.
    assert (Hcur' : forall s, In s (nfa_step n cur a) -> s < m).
    { intros s Hs. unfold nfa_step in Hs. apply in_flat_map in Hs.
      destruct Hs as [p [Hp Hsp]]. exact (Htr p a s (Hcur p Hp) Hsp). }
    assert (Heqv' : forall s, In s (decode_nat_subset m c') <-> In s (nfa_step n cur a)).
    { intro s. split; intro Hs.
      - pose proof (decode_nat_subset_bounded m c' s Hs) as Hsm.
        apply (proj1 (decode_encode_nat_subset m _ s Hsm)) in Hs.
        unfold nfa_step in *. apply in_flat_map in Hs. apply in_flat_map.
        destruct Hs as [p [Hp Hsp]]. exists p. split; [apply Heqv; exact Hp | exact Hsp].
      - pose proof (Hcur' s Hs) as Hsm.
        apply (proj2 (decode_encode_nat_subset m _ s Hsm)).
        unfold nfa_step in *. apply in_flat_map in Hs. apply in_flat_map.
        destruct Hs as [p [Hp Hsp]]. exists p. split; [apply Heqv; exact Hp | exact Hsp]. }
    exact (IH (nfa_step n cur a) c' Hc' Hcur' Heqv').
Qed.

Theorem nfa_to_dfa_accepts : forall (n : NFA) (w : list nat),
  nfa_well_formed n ->
  dfa_accepts (nfa_to_dfa n) w = nfa_accepts n w.
Proof.
  intros n w [Hst Htr].
  assert (Hc0 : dfa_start (nfa_to_dfa n) < dfa_num_states (nfa_to_dfa n)) by apply index_bvec_lt.
  assert (Heqv0 : forall s, In s (decode_nat_subset (nfa_num_states n) (dfa_start (nfa_to_dfa n))) <->
                            In s (nfa_start n)).
  { intro s. split; intro Hs.
    - pose proof (decode_nat_subset_bounded _ _ s Hs) as Hsm.
      exact (proj1 (decode_encode_nat_subset _ _ s Hsm) Hs).
    - exact (proj2 (decode_encode_nat_subset _ _ s (Hst s Hs)) Hs). }
  destruct (nfa_to_dfa_run_inv n (conj Hst Htr) w (nfa_start n) (dfa_start (nfa_to_dfa n)) Hc0 Hst Heqv0)
    as [Hfin Heqfin].
  unfold dfa_accepts, nfa_accepts.
  destruct (existsb (fun s => existsb (Nat.eqb s) (nfa_accept n)) (nfa_run n (nfa_start n) w)) eqn:Er.
  - apply in_accept_iff. simpl. apply filter_In. split.
    + apply in_seq. simpl in Hfin. lia.
    + apply existsb_exists in Er. apply existsb_exists.
      destruct Er as [s [Hs Hacc]]. exists s. split; [apply Heqfin; exact Hs | exact Hacc].
  - destruct (in_accept (dfa_accept (nfa_to_dfa n)) (dfa_run (nfa_to_dfa n) (dfa_start (nfa_to_dfa n)) w)) eqn:Ed;
      [| reflexivity].
    apply in_accept_iff in Ed. simpl in Ed. apply filter_In in Ed. destruct Ed as [_ Hacc].
    apply existsb_exists in Hacc. destruct Hacc as [s [Hs Has]].
    assert (Er' : existsb (fun s0 => existsb (Nat.eqb s0) (nfa_accept n)) (nfa_run n (nfa_start n) w) = true).
    { apply existsb_exists. exists s. split; [apply Heqfin; exact Hs | exact Has]. }
    congruence.
Qed.

Definition nfa_fold {Q : Type} (ndelta : Q -> bool -> list Q) (cur : list Q) (w : list bool) : list Q :=
  fold_left (fun s a => flat_map (fun q => ndelta q a) s) w cur.

Lemma nfa_fold_app : forall {Q : Type} (ndelta : Q -> bool -> list Q) (w1 w2 : list bool) (cur : list Q),
  nfa_fold ndelta cur (w1 ++ w2) = nfa_fold ndelta (nfa_fold ndelta cur w1) w2.
Proof. intros. unfold nfa_fold. apply fold_left_app. Qed.

Definition nfa_recognized (L : list bool -> Prop) : Prop :=
  exists (Q : Type) (eqdecQ : forall x y : Q, {x = y} + {x <> y})
         (ndelta : Q -> bool -> list Q) (nacc : Q -> bool) (starts : list Q) (enum : list Q),
    (forall q, In q enum) /\
    (forall w, existsb nacc (nfa_fold ndelta starts w) = true <-> L w).

Lemma nfa_to_regular_recognized : forall L,
  nfa_recognized L -> regular_recognized L.
Proof.
  intros L [Q [eqd [ndelta [nacc [starts [enum [Hen Hrec]]]]]]].
  set (k := length enum).
  set (ddelta := fun (v : BVec k) (a : bool) =>
    subset_of_list eqd enum (flat_map (fun q => ndelta q a) (list_of_subset enum v))).
  set (dq0 := subset_of_list eqd enum starts).
  set (dacc := fun (v : BVec k) => existsb nacc (list_of_subset enum v)).
  exists (BVec k), (bvec_eq_dec k), ddelta, dacc, dq0, (all_bvecs k).
  split; [apply all_bvecs_complete |].
  assert (Hinv : forall w cur (v : BVec k),
    (forall q, In q (list_of_subset enum v) <-> In q cur) ->
    forall q, In q (list_of_subset enum (run ddelta v w)) <-> In q (nfa_fold ndelta cur w)).
  { induction w as [| a rest IH]; intros cur v Heq; [exact Heq |].
    simpl. apply IH. intro q. unfold ddelta.
    rewrite (subset_roundtrip_iff eqd enum _ q (Hen q)).
    rewrite !in_flat_map. split; intros [p [Hp Hqp]]; exists p; split; try exact Hqp; apply Heq; exact Hp. }
  intro w. rewrite <- Hrec. unfold accepts, dacc.
  rewrite !existsb_exists.
  pose proof (Hinv w starts dq0 (fun q => subset_roundtrip_iff eqd enum starts q (Hen q))) as Hw.
  split; intros [q [Hq Ha]]; exists q; split; try exact Ha; apply Hw; exact Hq.
Qed.

Lemma regular_to_nfa_recognized : forall L,
  regular_recognized L -> nfa_recognized L.
Proof.
  intros L [Q [eqd [delta [acc [q0 [enum [Hen Hrec]]]]]]].
  exists Q, eqd, (fun q a => [delta q a]), acc, [q0], enum.
  split; [exact Hen |].
  assert (Hrun : forall w q, nfa_fold (fun s a => [delta s a]) [q] w = [run delta q w]).
  { induction w as [| a rest IH]; intro q; simpl; [reflexivity |].
    unfold nfa_fold in *. simpl. apply IH. }
  intro w. rewrite Hrun. simpl. rewrite orb_false_r. apply Hrec.
Qed.

Theorem nfa_iff_regular_recognized : forall L,
  nfa_recognized L <-> regular_recognized L.
Proof.
  intro L. split; [apply nfa_to_regular_recognized | apply regular_to_nfa_recognized].
Qed.

(* ========================================================================= *)
(* 2. Full Bidirectional Kleene Theorem (RegExp <-> regular_recognized)      *)
(* ========================================================================= *)

Inductive RegExp : Type :=
  | RE_Empty  : RegExp
  | RE_Eps    : RegExp
  | RE_Char   : bool -> RegExp
  | RE_Union  : RegExp -> RegExp -> RegExp
  | RE_Concat : RegExp -> RegExp -> RegExp
  | RE_Star   : RegExp -> RegExp.

Inductive re_matches : RegExp -> list bool -> Prop :=
  | rem_eps     : re_matches RE_Eps []
  | rem_char    : forall b, re_matches (RE_Char b) [b]
  | rem_union_l : forall r1 r2 w, re_matches r1 w -> re_matches (RE_Union r1 r2) w
  | rem_union_r : forall r1 r2 w, re_matches r2 w -> re_matches (RE_Union r1 r2) w
  | rem_concat  : forall r1 r2 u v, re_matches r1 u -> re_matches r2 v ->
                    re_matches (RE_Concat r1 r2) (u ++ v)
  | rem_star_0  : forall r, re_matches (RE_Star r) []
  | rem_star_S  : forall r u v, re_matches r u -> re_matches (RE_Star r) v ->
                    re_matches (RE_Star r) (u ++ v).

Lemma unit_eq_dec : forall x y : unit, {x = y} + {x <> y}.
Proof. intros [] []. left. reflexivity. Qed.

Lemma opt_eq_dec : forall {A : Type},
  (forall x y : A, {x = y} + {x <> y}) ->
  forall x y : option A, {x = y} + {x <> y}.
Proof.
  intros A eqA [a |] [b |]; [destruct (eqA a b); [left; congruence | right; congruence]
                            | right; discriminate | right; discriminate | left; reflexivity].
Qed.

Lemma sum_eq_dec : forall {A B : Type},
  (forall x y : A, {x = y} + {x <> y}) ->
  (forall x y : B, {x = y} + {x <> y}) ->
  forall x y : A + B, {x = y} + {x <> y}.
Proof.
  intros A B eqA eqB [a1 | b1] [a2 | b2];
    [destruct (eqA a1 a2); [left; congruence | right; congruence]
    | right; discriminate
    | right; discriminate
    | destruct (eqB b1 b2); [left; congruence | right; congruence]].
Qed.

Lemma regular_empty : regular_recognized (re_matches RE_Empty).
Proof.
  exists unit, unit_eq_dec, (fun _ _ => tt), (fun _ => false), tt, [tt].
  split; [intros []; left; reflexivity |].
  intro w. unfold accepts. split; [discriminate | intro H; inversion H].
Qed.

Lemma regular_eps : regular_recognized (re_matches RE_Eps).
Proof.
  exists bool, bool_dec, (fun _ _ => false), (fun q => q), true, [false; true].
  split; [intros [|]; simpl; auto |].
  intro w. destruct w as [| b rest]; unfold accepts; simpl.
  - split; [intros _; constructor | intros _; reflexivity].
  - assert (Hf : forall l, run (fun _ _ : bool => false) false l = false).
    { induction l as [| c l IH]; simpl; [reflexivity | exact IH]. }
    rewrite Hf. split; [discriminate | intro H; inversion H].
Qed.

Lemma regular_char : forall b, regular_recognized (re_matches (RE_Char b)).
Proof.
  intro b.
  set (delta := fun (q : option bool) (a : bool) =>
    match q with
    | Some false => if Bool.eqb a b then Some true else None
    | _ => None
    end).
  set (acc := fun (q : option bool) => match q with Some true => true | _ => false end).
  exists (option bool), (opt_eq_dec bool_dec), delta, acc, (Some false), [None; Some false; Some true].
  split; [intros [[|] |]; simpl; auto |].
  assert (Hnone : forall l, run delta None l = None).
  { induction l as [| c l IH]; simpl; [reflexivity | exact IH]. }
  intro w. destruct w as [| a [| c rest]]; unfold accepts; simpl.
  - split; [discriminate | intro H; inversion H].
  - unfold delta; simpl. destruct (Bool.eqb_spec a b) as [-> | Hne]; simpl.
    + split; [intros _; constructor | intros _; reflexivity].
    + split; [discriminate | intro H; inversion H; congruence].
  - unfold delta at 1. destruct (Bool.eqb a b); simpl; rewrite Hnone; simpl;
      (split; [discriminate | intro H; inversion H]).
Qed.

Lemma regular_concat : forall P1 P2,
  regular_recognized P1 -> regular_recognized P2 ->
  regular_recognized (fun w => exists u v, w = u ++ v /\ P1 u /\ P2 v).
Proof.
  intros P1 P2 [Q1 [eq1 [d1 [a1 [s1 [en1 [Hen1 Hrec1]]]]]]]
               [Q2 [eq2 [d2 [a2 [s2 [en2 [Hen2 Hrec2]]]]]]].
  apply nfa_to_regular_recognized.
  set (starts := if a1 s1 then [inl s1; inr s2] else [inl s1]).
  set (ndelta := fun (q : Q1 + Q2) (b : bool) =>
    match q with
    | inl q1 => if a1 (d1 q1 b) then [inl (d1 q1 b); inr s2] else [inl (d1 q1 b)]
    | inr q2 => [inr (d2 q2 b)]
    end).
  set (nacc := fun (q : Q1 + Q2) => match q with inl _ => false | inr q2 => a2 q2 end).
  exists (Q1 + Q2)%type, (sum_eq_dec eq1 eq2), ndelta, nacc, starts,
         (map inl en1 ++ map inr en2).
  split.
  - intros [q1 | q2]; apply in_or_app; [left; apply in_map, Hen1 | right; apply in_map, Hen2].
  - assert (Hinv : forall w,
      (forall q1, In (inl q1) (nfa_fold ndelta starts w) <-> q1 = run d1 s1 w) /\
      (forall q2, In (inr q2) (nfa_fold ndelta starts w) <->
        exists u v, w = u ++ v /\ accepts d1 a1 s1 u = true /\ q2 = run d2 s2 v)).
    { intro w. induction w as [| b w' IH] using rev_ind.
      - unfold starts, nfa_fold; simpl. split.
        + intro q1. destruct (a1 s1); simpl; split; intro H;
            try (destruct H as [E | [E | []]]; inversion E; reflexivity);
            try (destruct H as [E | []]; inversion E; reflexivity);
            subst; left; reflexivity.
        + intro q2. destruct (a1 s1) eqn:Ea1; simpl.
          * split.
            -- intros [E | [E | []]]; [discriminate | injection E as <-].
               exists [], []. repeat split; exact Ea1.
            -- intros [u [v [Hnil [Hu ->]]]].
               destruct u; [| discriminate Hnil]. destruct v; [| discriminate Hnil].
               right; left; reflexivity.
          * split; [intros [E | []]; discriminate |].
            intros [u [v [Hnil [Hu _]]]].
            destruct u; [| discriminate Hnil]. unfold accepts in Hu; simpl in Hu. congruence.
      - destruct IH as [IH1 IH2].
        rewrite nfa_fold_app. unfold nfa_fold at 1; simpl. split.
        + intro q1. rewrite in_flat_map. split.
          * intros [[p1 | p2] [Hp Hstep]]; simpl in Hstep.
            -- apply IH1 in Hp. subst p1. rewrite run_app; simpl.
               destruct (a1 (d1 (run d1 s1 w') b)); simpl in Hstep;
                 [destruct Hstep as [E | [E | []]]; inversion E; reflexivity
                 | destruct Hstep as [E | []]; inversion E; reflexivity].
            -- destruct Hstep as [E | []]; discriminate E.
          * intro Hq1. subst q1. exists (inl (run d1 s1 w')). split.
            -- apply IH1. reflexivity.
            -- simpl. rewrite run_app; simpl.
               destruct (a1 (d1 (run d1 s1 w') b)); simpl; left; reflexivity.
        + intro q2. rewrite in_flat_map. split.
          * intros [[p1 | p2] [Hp Hstep]]; simpl in Hstep.
            -- apply IH1 in Hp. subst p1.
               destruct (a1 (d1 (run d1 s1 w') b)) eqn:Ea; simpl in Hstep;
                 [destruct Hstep as [E | [E | []]]; [discriminate | injection E as <-]
                 | destruct Hstep as [E | []]; discriminate].
               exists (w' ++ [b]), []. rewrite app_nil_r. repeat split.
               unfold accepts; rewrite run_app; simpl; exact Ea.
            -- apply IH2 in Hp. destruct Hp as [u [v [-> [Hu ->]]]].
               destruct Hstep as [E | []]. injection E as <-.
               exists u, (v ++ [b]). rewrite app_assoc. repeat split; [exact Hu |].
               rewrite run_app; simpl; reflexivity.
          * intros [u [v [Heq [Hu ->]]]].
            destruct v as [| c v'] using rev_ind.
            -- rewrite app_nil_r in Heq. subst u. simpl.
               exists (inl (run d1 s1 w')). split; [apply IH1; reflexivity |].
               unfold accepts in Hu. rewrite run_app in Hu; simpl in Hu.
               simpl. rewrite Hu. right; left; reflexivity.
            -- rewrite app_assoc in Heq. apply app_inj_tail in Heq. destruct Heq as [-> ->].
               exists (inr (run d2 s2 v')). split.
               ++ apply IH2. exists u, v'. repeat split; exact Hu.
               ++ simpl. rewrite run_app; simpl. left; reflexivity. }
    intro w. destruct (Hinv w) as [_ H2].
    rewrite existsb_exists. split.
    + intros [[q1 | q2] [Hq Ha]]; simpl in Ha; [discriminate |].
      apply H2 in Hq. destruct Hq as [u [v [-> [Hu ->]]]].
      exists u, v. split; [reflexivity | split; [apply Hrec1; exact Hu | apply Hrec2; exact Ha]].
    + intros [u [v [-> [Hu Hv]]]].
      apply Hrec1 in Hu. apply Hrec2 in Hv.
      exists (inr (run d2 s2 v)). split; [apply H2; exists u, v; auto | exact Hv].
Qed.

Inductive star_pred (P : list bool -> Prop) : list bool -> Prop :=
  | sp_nil  : star_pred P []
  | sp_step : forall u v, P u -> star_pred P v -> star_pred P (u ++ v).

Lemma star_pred_app : forall P u v,
  star_pred P u -> star_pred P v -> star_pred P (u ++ v).
Proof.
  intros P u v H1 H2. induction H1 as [| a b Ha Hb IH]; simpl; [exact H2 |].
  rewrite <- app_assoc. exact (sp_step P a (b ++ v) Ha IH).
Qed.

Lemma star_pred_last : forall P w,
  star_pred P w -> w = [] \/ exists u v, w = u ++ v /\ v <> [] /\ star_pred P u /\ P v.
Proof.
  intros P w H. induction H as [| a b Ha Hb IH].
  - left. reflexivity.
  - destruct IH as [-> | [u [v [-> [Hne [Hu Hv]]]]]].
    + rewrite app_nil_r. destruct a as [| c a']; [left; reflexivity |].
      right. exists [], (c :: a'). split; [reflexivity | split; [discriminate | split; [constructor | exact Ha]]].
    + right. exists (a ++ u), v. split; [apply app_assoc |].
      split; [exact Hne | split; [exact (sp_step P a u Ha Hu) | exact Hv]].
Qed.

Lemma regular_star : forall P,
  regular_recognized P -> regular_recognized (star_pred P).
Proof.
  intros P [Q [eqd [d [a [s0 [en [Hen Hrec]]]]]]].
  apply nfa_to_regular_recognized.
  set (starts := [None; Some s0]).
  set (ndelta := fun (q : option Q) (b : bool) =>
    match q with
    | None => []
    | Some p => if a (d p b) then [Some (d p b); Some s0; None] else [Some (d p b)]
    end).
  set (nacc := fun (q : option Q) => match q with None => true | Some _ => false end).
  exists (option Q), (opt_eq_dec eqd), ndelta, nacc, starts, (None :: map Some en).
  split.
  - intros [q |]; simpl; [right; apply in_map, Hen | left; reflexivity].
  - assert (Hinv : forall w,
      (In None (nfa_fold ndelta starts w) <-> star_pred P w) /\
      (forall q, In (Some q) (nfa_fold ndelta starts w) <->
        exists u v, w = u ++ v /\ star_pred P u /\ q = run d s0 v)).
    { intro w. induction w as [| b w' IH] using rev_ind.
      - unfold starts, nfa_fold; simpl. split.
        + split; [intros _; constructor | intros _; left; reflexivity].
        + intro q. split.
          * intros [E | [E | []]]; [discriminate | injection E as <-].
            exists [], []. repeat split; constructor.
          * intros [u [v [Hnil [_ ->]]]].
            destruct u; [| discriminate Hnil]. destruct v; [| discriminate Hnil].
            right; left; reflexivity.
      - destruct IH as [IHn IHs].
        rewrite nfa_fold_app. unfold nfa_fold at 1; simpl. split.
        + rewrite in_flat_map. split.
          * intros [[p |] [Hp Hstep]]; simpl in Hstep; [| destruct Hstep].
            apply IHs in Hp. destruct Hp as [u [v [-> [Hu ->]]]].
            destruct (a (d (run d s0 v) b)) eqn:Ea; simpl in Hstep;
              [| destruct Hstep as [E | []]; discriminate].
            rewrite <- app_assoc. apply star_pred_app; [exact Hu |].
            replace (v ++ [b]) with ((v ++ [b]) ++ []) by apply app_nil_r.
            apply sp_step; [apply Hrec; unfold accepts; rewrite run_app; simpl; exact Ea | apply sp_nil].
          * intro Hst. destruct (star_pred_last P (w' ++ [b]) Hst) as [Hnil | [u [v [Heq [Hne [Hu Hv]]]]]].
            -- destruct w'; discriminate Hnil.
            -- destruct v as [| c v'] using rev_ind; [contradiction |].
               rewrite app_assoc in Heq. apply app_inj_tail in Heq. destruct Heq as [-> ->].
               exists (Some (run d s0 v')). split.
               ++ apply IHs. exists u, v'. auto.
               ++ apply Hrec in Hv. unfold accepts in Hv. rewrite run_app in Hv; simpl in Hv.
                  simpl. rewrite Hv. right; right; left; reflexivity.
        + intro q. rewrite in_flat_map. split.
          * intros [[p |] [Hp Hstep]]; simpl in Hstep; [| destruct Hstep].
            apply IHs in Hp. destruct Hp as [u [v [-> [Hu ->]]]].
            destruct (a (d (run d s0 v) b)) eqn:Ea; simpl in Hstep.
            -- destruct Hstep as [E | [E | [E | []]]]; try discriminate; injection E as <-.
               ++ exists u, (v ++ [b]). rewrite app_assoc. repeat split; [exact Hu |].
                  rewrite run_app; simpl; reflexivity.
               ++ exists (u ++ v ++ [b]), []. rewrite app_nil_r, app_assoc.
                  split; [reflexivity | split; [| reflexivity]].
                  rewrite <- app_assoc. apply star_pred_app; [exact Hu |].
                  replace (v ++ [b]) with ((v ++ [b]) ++ []) by apply app_nil_r.
                  apply sp_step; [apply Hrec; unfold accepts; rewrite run_app; simpl; exact Ea | apply sp_nil].
            -- destruct Hstep as [E | []]. injection E as <-.
               exists u, (v ++ [b]). rewrite app_assoc. repeat split; [exact Hu |].
               rewrite run_app; simpl; reflexivity.
          * intros [u [v [Heq [Hu ->]]]].
            destruct v as [| c v'] using rev_ind.
            -- rewrite app_nil_r in Heq. subst u.
               destruct (star_pred_last P (w' ++ [b]) Hu) as [Hnil | [u1 [v1 [Heq1 [Hne1 [Hu1 Hv1]]]]]].
               ++ destruct w'; discriminate Hnil.
               ++ destruct v1 as [| c1 v1'] using rev_ind; [contradiction |].
                  rewrite app_assoc in Heq1. apply app_inj_tail in Heq1. destruct Heq1 as [-> ->].
                  exists (Some (run d s0 v1')). split; [apply IHs; exists u1, v1'; auto |].
                  apply Hrec in Hv1. unfold accepts in Hv1. rewrite run_app in Hv1; simpl in Hv1.
                  simpl. rewrite Hv1. right; left; reflexivity.
            -- rewrite app_assoc in Heq. apply app_inj_tail in Heq. destruct Heq as [-> ->].
               exists (Some (run d s0 v')). split; [apply IHs; exists u, v'; auto |].
               simpl. rewrite run_app; simpl.
               destruct (a (d (run d s0 v') c)); left; reflexivity. }
    intro w. destruct (Hinv w) as [Hn _].
    rewrite existsb_exists. split.
    + intros [[q |] [Hq Ha]]; simpl in Ha; [discriminate | apply Hn; exact Hq].
    + intro Hst. exists None. split; [apply Hn; exact Hst | reflexivity].
Qed.

Lemma regular_ext : forall P1 P2,
  (forall w, P1 w <-> P2 w) -> regular_recognized P1 -> regular_recognized P2.
Proof.
  intros P1 P2 Heq [Q [eqd [d [a [q0 [en [Hen Hrec]]]]]]].
  exists Q, eqd, d, a, q0, en. split; [exact Hen |].
  intro w. rewrite (Hrec w). apply Heq.
Qed.

Theorem regex_to_regular_recognized : forall r : RegExp,
  regular_recognized (re_matches r).
Proof.
  induction r as [| | b | r1 IH1 r2 IH2 | r1 IH1 r2 IH2 | r IH].
  - exact regular_empty.
  - exact regular_eps.
  - exact (regular_char b).
  - apply (regular_ext (fun w => re_matches r1 w \/ re_matches r2 w)).
    + intro w. split; [intros [H | H]; [apply rem_union_l | apply rem_union_r]; exact H
                      | intro H; inversion H; auto].
    + exact (regular_union _ _ IH1 IH2).
  - apply (regular_ext (fun w => exists u v, w = u ++ v /\ re_matches r1 u /\ re_matches r2 v)).
    + intro w. split; [intros [u [v [-> [H1 H2]]]]; exact (rem_concat r1 r2 u v H1 H2)
                      | intro H; inversion H; subst; eauto 6].
    + exact (regular_concat _ _ IH1 IH2).
  - apply (regular_ext (star_pred (re_matches r))).
    + intro w. split; intro H.
      * induction H; [apply rem_star_0 | exact (rem_star_S r u v H IHstar_pred)].
      * remember (RE_Star r) as sr eqn:Esr. induction H; try discriminate.
        -- apply sp_nil.
        -- injection Esr as ->. exact (sp_step _ u v H (IHre_matches2 eq_refl)).
    + exact (regular_star _ IH).
Qed.

Fixpoint kleene_path (d : nat -> bool -> nat) (k : nat) (i j : nat) (w : list bool) : Prop :=
  match w with
  | [] => i = j
  | [b] => d i b = j
  | b :: rest => d i b < k /\ kleene_path d k (d i b) j rest
  end.

Lemma kleene_path_mono : forall d k1 k2 i j w,
  k1 <= k2 -> kleene_path d k1 i j w -> kleene_path d k2 i j w.
Proof.
  intros d k1 k2 i j w Hle. revert i.
  induction w as [| b [| c rest] IH]; intros i H; simpl in *; [exact H | exact H |].
  destruct H as [Hlt Hkp]. split; [lia | exact (IH (d i b) Hkp)].
Qed.

Lemma kleene_path_join : forall d k m j u v,
  m < S k ->
  kleene_path d (S k) m j v ->
  forall i, kleene_path d (S k) i m u -> kleene_path d (S k) i j (u ++ v).
Proof.
  intros d k m j u v Hm Hv.
  induction u as [| b [| c u'] IH]; intros i Hu.
  - simpl in Hu. subst i. exact Hv.
  - simpl in Hu. subst m. destruct v as [| b2 v']; simpl.
    + simpl in Hv. exact Hv.
    + split; [exact Hm | exact Hv].
  - simpl in Hu. destruct Hu as [Hlt Hu].
    pose proof (IH (d i b) Hu) as Hrec.
    change ((b :: c :: u') ++ v) with (b :: (c :: u') ++ v).
    destruct ((c :: u') ++ v) as [| x xs] eqn:E; [discriminate E |].
    simpl. split; [exact Hlt | exact Hrec].
Qed.

Lemma kleene_path_star : forall d k w,
  star_pred (kleene_path d k k k) w -> kleene_path d (S k) k k w.
Proof.
  intros d k w H.
  induction H as [| u v Hu _ IH]; [simpl; reflexivity |].
  exact (kleene_path_join d k k k u v ltac:(lia) IH k
           (kleene_path_mono d k (S k) k k u ltac:(lia) Hu)).
Qed.

Lemma kleene_path_step_iff : forall d k i j w,
  kleene_path d (S k) i j w <->
  (kleene_path d k i j w \/
   exists w1 wmid w2, w = w1 ++ wmid ++ w2 /\
     kleene_path d k i k w1 /\
     star_pred (kleene_path d k k k) wmid /\
     kleene_path d k k j w2).
Proof.
  intros d k i j w. split.
  - revert i. induction w as [| b [| c rest] IH]; intros i H.
    + left. exact H.
    + left. exact H.
    + simpl in H. destruct H as [Hlt Hkp].
      destruct (IH (d i b) Hkp) as [Hlow | [u1 [umid [u2 [Heq [Hu1 [Hum Hu2]]]]]]].
      * destruct (Nat.eq_dec (d i b) k) as [Heqk | Hnek].
        -- right. exists [b], [], (c :: rest). split; [reflexivity |].
           split; [simpl; exact Heqk | split; [apply sp_nil | rewrite Heqk in Hlow; exact Hlow]].
        -- left. simpl. split; [lia | exact Hlow].
      * destruct (Nat.eq_dec (d i b) k) as [Heqk | Hnek].
        -- right. exists [b], (u1 ++ umid), u2.
           split; [simpl; rewrite <- app_assoc; f_equal; exact Heq |].
           split; [simpl; exact Heqk | split; [| exact Hu2]].
           apply sp_step; [rewrite Heqk in Hu1; exact Hu1 | exact Hum].
        -- destruct u1 as [| x u1'].
           ++ simpl in Hu1. exfalso. exact (Hnek Hu1).
           ++ right. exists (b :: x :: u1'), umid, u2.
              split; [simpl; f_equal; exact Heq |].
              split; [simpl; split; [lia | exact Hu1] | split; [exact Hum | exact Hu2]].
  - intros [Hlow | [w1 [wmid [w2 [-> [Hw1 [Hwm Hw2]]]]]]].
    + exact (kleene_path_mono d k (S k) i j w ltac:(lia) Hlow).
    + apply (kleene_path_join d k k j w1 (wmid ++ w2) ltac:(lia)).
      * apply (kleene_path_join d k k j wmid w2 ltac:(lia)).
        -- exact (kleene_path_mono d k (S k) k j w2 ltac:(lia) Hw2).
        -- exact (kleene_path_star d k wmid Hwm).
      * exact (kleene_path_mono d k (S k) i k w1 ltac:(lia) Hw1).
Qed.

Fixpoint kleene_re (d : nat -> bool -> nat) (k : nat) (i j : nat) : RegExp :=
  match k with
  | O =>
      RE_Union (if Nat.eqb i j then RE_Eps else RE_Empty)
               (RE_Union (if Nat.eqb (d i false) j then RE_Char false else RE_Empty)
                         (if Nat.eqb (d i true) j then RE_Char true else RE_Empty))
  | S k' =>
      RE_Union (kleene_re d k' i j)
               (RE_Concat (kleene_re d k' i k')
                          (RE_Concat (RE_Star (kleene_re d k' k' k'))
                                     (kleene_re d k' k' j)))
  end.

Lemma re_matches_star_iff_pred : forall r w,
  re_matches (RE_Star r) w <-> star_pred (re_matches r) w.
Proof.
  intros r w. split; intro H.
  - remember (RE_Star r) as sr eqn:Esr. induction H; try discriminate.
    + apply sp_nil.
    + injection Esr as ->. exact (sp_step _ u v H (IHre_matches2 eq_refl)).
  - induction H; [apply rem_star_0 | exact (rem_star_S r u v H IHstar_pred)].
Qed.

Lemma kleene_re_spec : forall d k i j w,
  re_matches (kleene_re d k i j) w <-> kleene_path d k i j w.
Proof.
  intros d k. induction k as [| k IH]; intros i j w.
  - simpl. split; intro H.
    + inversion H as [| | ? ? ? H1 | ? ? ? H2 | | |]; subst.
      * destruct (Nat.eqb_spec i j) as [-> | _]; inversion H1; subst; simpl; reflexivity.
      * inversion H2 as [| | ? ? ? H3 | ? ? ? H4 | | |]; subst.
        -- destruct (Nat.eqb_spec (d i false) j) as [He | _]; [inversion H3; subst; simpl; reflexivity | inversion H3].
        -- destruct (Nat.eqb_spec (d i true) j) as [He | _]; [inversion H4; subst; simpl; reflexivity | inversion H4].
    + destruct w as [| b [| c rest]]; simpl in H.
      * subst j. apply rem_union_l. rewrite Nat.eqb_refl. apply rem_eps.
      * subst j. apply rem_union_r. destruct b.
        -- apply rem_union_r. rewrite Nat.eqb_refl. apply rem_char.
        -- apply rem_union_l. rewrite Nat.eqb_refl. apply rem_char.
      * lia.
  - rewrite kleene_path_step_iff. simpl. split; intro H.
    + inversion H as [| | ? ? ? H1 | ? ? ? H2 | | |]; subst.
      * left. apply IH. exact H1.
      * right. inversion H2 as [| | | | ? ? w1 wr Hw1 Hwr | |]; subst.
        inversion Hwr as [| | | | ? ? wmid w2 Hwm Hw2 | |]; subst.
        exists w1, wmid, w2. split; [reflexivity |].
        split; [apply IH; exact Hw1 | split; [| apply IH; exact Hw2]].
        apply re_matches_star_iff_pred in Hwm.
        clear -Hwm IH. induction Hwm as [| u v Hu Hv IHst]; [apply sp_nil |].
        apply sp_step; [apply IH; exact Hu | exact IHst].
    + destruct H as [H1 | [w1 [wmid [w2 [-> [Hw1 [Hwm Hw2]]]]]]].
      * apply rem_union_l. apply IH. exact H1.
      * apply rem_union_r. apply rem_concat; [apply IH; exact Hw1 |].
        apply rem_concat; [| apply IH; exact Hw2].
        apply re_matches_star_iff_pred.
        clear -Hwm IH. induction Hwm as [| u v Hu Hv IHst]; [apply sp_nil |].
        apply sp_step; [apply IH; exact Hu | exact IHst].
Qed.

Lemma kleene_path_full : forall d N i j w,
  (forall q b, q < N -> d q b < N) ->
  i < N ->
  (kleene_path d N i j w <-> run d i w = j).
Proof.
  intros d N i j w Htr. revert i.
  induction w as [| b [| c rest] IH]; intros i Hi; simpl.
  - tauto.
  - tauto.
  - pose proof (Htr i b Hi) as Hdb.
    rewrite (IH (d i b) Hdb). split; [intros [_ H]; exact H | intro H; split; [exact Hdb | exact H]].
Qed.

Fixpoint re_union_list (rs : list RegExp) : RegExp :=
  match rs with
  | [] => RE_Empty
  | r :: rest => RE_Union r (re_union_list rest)
  end.

Lemma re_union_list_spec : forall rs w,
  re_matches (re_union_list rs) w <-> exists r, In r rs /\ re_matches r w.
Proof.
  induction rs as [| r rest IH]; intro w; simpl.
  - split; [intro H; inversion H | intros [r [[] _]]].
  - split.
    + intro H. inversion H as [| | ? ? ? H1 | ? ? ? H2 | | |]; subst.
      * exists r. split; [left; reflexivity | exact H1].
      * apply IH in H2. destruct H2 as [r' [Hr' Hmr']]. exists r'. split; [right; exact Hr' | exact Hmr'].
    + intros [r' [[<- | Hr'] Hmr']].
      * apply rem_union_l. exact Hmr'.
      * apply rem_union_r. apply IH. exists r'. auto.
Qed.

Fixpoint find_index {Q : Type} (eqd : forall x y : Q, {x = y} + {x <> y})
  (l : list Q) (x : Q) : nat :=
  match l with
  | [] => 0
  | y :: rest => if eqd x y then 0 else S (find_index eqd rest x)
  end.

Lemma find_index_lt : forall {Q : Type} (eqd : forall x y : Q, {x = y} + {x <> y})
  (l : list Q) (x : Q),
  In x l -> find_index eqd l x < length l.
Proof.
  intros Q eqd l x. induction l as [| y rest IH]; simpl; intro H; [destruct H |].
  destruct (eqd x y) as [-> | Hne]; [lia |].
  destruct H as [Heq | H]; [ exfalso; exact (Hne (eq_sym Heq)) | pose proof (IH H); lia ].
Qed.

Lemma nth_find_index : forall {Q : Type} (eqd : forall x y : Q, {x = y} + {x <> y})
  (l : list Q) (dflt x : Q),
  In x l -> nth (find_index eqd l x) l dflt = x.
Proof.
  intros Q eqd l dflt x. induction l as [| y rest IH]; simpl; intro H; [destruct H |].
  destruct (eqd x y) as [-> | Hne]; [reflexivity |].
  destruct H as [Heq | H]; [ exfalso; exact (Hne (eq_sym Heq)) | exact (IH H) ].
Qed.

Theorem regular_recognized_to_regex : forall L,
  regular_recognized L -> exists r : RegExp, forall w, re_matches r w <-> L w.
Proof.
  intros L [Q [eqd [delta [acc [q0 [enum [Hen Hrec]]]]]]].
  set (en := nodup eqd enum).
  assert (Hen_all : forall q, In q en) by (intro q; apply nodup_In, Hen).
  set (N := length en).
  set (idx := find_index eqd en).
  set (st := fun i => nth i en q0).
  set (d_nat := fun i b => idx (delta (st i) b)).
  assert (Hd_lt : forall i b, i < N -> d_nat i b < N).
  { intros i b _. unfold d_nat, idx, N. apply find_index_lt, Hen_all. }
  assert (Hq0_lt : idx q0 < N) by (apply find_index_lt, Hen_all).
  assert (Hrun_eq : forall w q, run d_nat (idx q) w = idx (run delta q w)).
  { induction w as [| b rest IH]; intro q; simpl; [reflexivity |].
    unfold d_nat at 2. unfold st, idx. rewrite (nth_find_index eqd en q0 q (Hen_all q)).
    apply IH. }
  set (finals := filter (fun j => acc (st j)) (seq 0 N)).
  exists (re_union_list (map (fun j => kleene_re d_nat N (idx q0) j) finals)).
  intro w. rewrite re_union_list_spec. rewrite <- Hrec. unfold accepts.
  split.
  - intros [r [Hr Hmr]]. apply in_map_iff in Hr. destruct Hr as [j [<- Hj]].
    apply filter_In in Hj. destruct Hj as [Hjseq Haccj]. apply in_seq in Hjseq.
    apply kleene_re_spec in Hmr.
    apply (kleene_path_full d_nat N (idx q0) j w Hd_lt Hq0_lt) in Hmr.
    rewrite Hrun_eq in Hmr. subst j.
    unfold st, idx in Haccj. rewrite (nth_find_index eqd en q0 _ (Hen_all _)) in Haccj.
    exact Haccj.
  - intro Hacc.
    set (qf := run delta q0 w) in *.
    exists (kleene_re d_nat N (idx q0) (idx qf)). split.
    + apply in_map. apply filter_In. split.
      * apply in_seq. unfold idx, N. pose proof (find_index_lt eqd en qf (Hen_all qf)). lia.
      * unfold st, idx. rewrite (nth_find_index eqd en q0 qf (Hen_all qf)). exact Hacc.
    + apply kleene_re_spec.
      apply (kleene_path_full d_nat N (idx q0) (idx qf) w Hd_lt Hq0_lt).
      apply Hrun_eq.
Qed.

Theorem regex_iff_regular_recognized :
  (forall r : RegExp, regular_recognized (re_matches r)) /\
  (forall L, regular_recognized L -> exists r : RegExp, forall w, re_matches r w <-> L w).
Proof.
  split; [exact regex_to_regular_recognized | exact regular_recognized_to_regex].
Qed.

(* ========================================================================= *)
(* 3. Discrete CFGs, Epsilon/Unit Elimination, CNF & Bar-Hillel Pumping      *)
(* ========================================================================= *)

Definition fin_context_free (L : list bool -> Prop) : Prop :=
  exists (G : Grammar) (eqd : forall x y : gvar G, {x = y} + {x <> y}),
    forall w, language G w <-> L w.

Lemma fin_context_free_is_context_free : forall L,
  fin_context_free L -> context_free L.
Proof. intros L [G [_ H]]. exists G. exact H. Qed.

Lemma regular_is_fin_context_free : forall L,
  regular_recognized L -> fin_context_free L.
Proof.
  intros L [Q [eqd [delta [acc [q0 [enum [Hen Hacc]]]]]]].
  exists (automaton_grammar Q delta acc q0 enum), eqd.
  intro w. unfold language. rewrite <- Hacc.
  apply (automaton_grammar_spec Q delta acc q0 enum Hen w q0).
Qed.

Lemma anbn_is_fin_context_free : fin_context_free (fun w => CFG_anbn w).
Proof. exists anbn_grammar, unit_eq_dec. exact anbn_grammar_spec. Qed.

Theorem regular_strictly_inside_fin_context_free :
  (forall L, regular_recognized L -> fin_context_free L) /\
  (exists L, fin_context_free L /\ ~ regular_recognized L).
Proof.
  split; [exact regular_is_fin_context_free |].
  exists (fun w => CFG_anbn w). split; [exact anbn_is_fin_context_free | exact (proj2 regular_subsetneq_context_free)].
Qed.

Record NatCFG := mkNatCFG {
  ncfg_nvars : nat;
  ncfg_rules : list (nat * list (sym nat))
}.

Definition sym_ok (nvars : nat) (s : sym nat) : bool :=
  match s with
  | T _ => true
  | NT v => Nat.ltb v nvars
  end.

Definition ncfg_to_grammar (N : NatCFG) : Grammar :=
  mkGrammar nat 0 (ncfg_rules N).

Definition ncfg_valid (N : NatCFG) : Prop :=
  1 <= ncfg_nvars N /\
  forall v rhs, In (v, rhs) (ncfg_rules N) ->
    v < ncfg_nvars N /\ forallb (sym_ok (ncfg_nvars N)) rhs = true.

Definition sym_vars {V : Type} (rhs : list (sym V)) : list V :=
  flat_map (fun s => match s with T _ => [] | NT v => [v] end) rhs.

Definition grammar_all_vars (G : Grammar) (eqd : forall x y : gvar G, {x = y} + {x <> y}) : list (gvar G) :=
  gstart G :: nodup eqd (remove eqd (gstart G)
    (flat_map (fun p => fst p :: sym_vars (snd p)) (grules G))).

Lemma grammar_all_vars_start : forall G eqd,
  find_index eqd (grammar_all_vars G eqd) (gstart G) = 0.
Proof.
  intros G eqd. unfold grammar_all_vars. simpl.
  destruct (eqd (gstart G) (gstart G)); [reflexivity | contradiction].
Qed.

Lemma not_in_remove_self : forall {A : Type} (eqd : forall x y : A, {x = y} + {x <> y}) x l,
  ~ In x (remove eqd x l).
Proof.
  intros A eqd x l H. destruct (in_remove eqd l x x H) as [_ Hne]. exact (Hne eq_refl).
Qed.

Lemma grammar_all_vars_in : forall G eqd v,
  (v = gstart G \/
   In v (flat_map (fun p => fst p :: sym_vars (snd p)) (grules G))) ->
  In v (grammar_all_vars G eqd).
Proof.
  intros G eqd v [-> | Hin]; unfold grammar_all_vars; simpl; [left; reflexivity |].
  destruct (eqd v (gstart G)) as [-> | Hne]; [left; reflexivity |].
  right. apply nodup_In, in_in_remove; assumption.
Qed.

Definition map_sym {U V : Type} (f : U -> V) (s : sym U) : sym V :=
  match s with T b => T b | NT v => NT (f v) end.

Definition grammar_to_ncfg (G : Grammar) (eqd : forall x y : gvar G, {x = y} + {x <> y}) : NatCFG :=
  let vs := grammar_all_vars G eqd in
  let idx := find_index eqd vs in
  mkNatCFG (length vs)
           (map (fun p => (idx (fst p), map (map_sym idx) (snd p))) (grules G)).

Lemma grammar_to_ncfg_valid : forall G eqd,
  ncfg_valid (grammar_to_ncfg G eqd).
Proof.
  intros G eqd. unfold grammar_to_ncfg, ncfg_valid.
  remember (grammar_all_vars G eqd) as vs eqn:Evs.
  split; [subst vs; unfold grammar_all_vars; simpl; lia |].
  intros v rhs H. simpl in H. apply in_map_iff in H.
  destruct H as [[v0 rhs0] [Heq Hin]]. injection Heq as <- <-. simpl. subst vs. split.
  - apply find_index_lt, grammar_all_vars_in. right.
    apply in_flat_map. exists (v0, rhs0). split; [exact Hin | left; reflexivity].
  - apply forallb_forall. intros x Hx. apply in_map_iff in Hx.
    destruct Hx as [[b | u0] [<- Hu0]]; cbn [map_sym sym_ok ncfg_nvars]; [reflexivity |].
    apply Nat.ltb_lt, find_index_lt, grammar_all_vars_in. right.
    apply in_flat_map. exists (v0, rhs0). split; [exact Hin | right].
    unfold sym_vars. apply in_flat_map. exists (NT u0). split; [exact Hu0 | left; reflexivity].
Qed.

Lemma gen_app_iff : forall (G : Grammar) s1 s2 w,
  gen G (s1 ++ s2) w <-> exists w1 w2, w = w1 ++ w2 /\ gen G s1 w1 /\ gen G s2 w2.
Proof.
  intros G s1. induction s1 as [| x rest IH]; intros s2 w; simpl.
  - split.
    + intro H. exists [], w. repeat split; [constructor | exact H].
    + intros [w1 [w2 [-> [H1 H2]]]]. apply gen_nil_inv in H1. subst w1. exact H2.
  - destruct x as [b | v].
    + split.
      * intro H. apply gen_char_inv in H. destruct H as [u [-> Hu]].
        apply IH in Hu. destruct Hu as [w1 [w2 [-> [H1 H2]]]].
        exists (b :: w1), w2. repeat split; [apply g_char; exact H1 | exact H2].
      * intros [w1 [w2 [-> [H1 H2]]]]. apply gen_char_inv in H1.
        destruct H1 as [u [-> Hu]]. simpl. apply g_char. apply IH. eauto.
    + split.
      * intro H. apply gen_rule_inv in H. destruct H as [rhs [u [t [-> [Hr [Hu Ht]]]]]].
        apply IH in Ht. destruct Ht as [w1 [w2 [-> [H1 H2]]]].
        exists (u ++ w1), w2. rewrite <- app_assoc. repeat split; [| exact H2].
        eapply g_rule; [exact Hr | exact Hu | exact H1].
      * intros [w1 [w2 [-> [H1 H2]]]]. apply gen_rule_inv in H1.
        destruct H1 as [rhs [u [t [-> [Hr [Hu Ht]]]]]].
        rewrite <- app_assoc. eapply g_rule; [exact Hr | exact Hu | apply IH; eauto].
Qed.

Lemma grammar_to_ncfg_spec : forall G eqd w,
  language (ncfg_to_grammar (grammar_to_ncfg G eqd)) w <-> language G w.
Proof.
  intros G eqd w.
  set (vs := grammar_all_vars G eqd).
  set (idx := find_index eqd vs).
  set (N := ncfg_to_grammar (grammar_to_ncfg G eqd)).
  assert (Hfwd : forall s u, gen G s u ->
    (forall v, In (NT v) s -> In v vs) ->
    gen N (map (map_sym idx) s) u).
  { intros s u H. induction H as [| b s0 w0 H0 IH | v rhs s0 u0 w0 Hr H1 IH1 H2 IH2]; intro Hvs; simpl.
    - apply g_nil.
    - apply g_char. apply IH. intros v Hv. apply Hvs. right; exact Hv.
    - eapply g_rule.
      + cbn [grules N grammar_to_ncfg]. apply in_map_iff.
        exists (v, rhs). split; [reflexivity | exact Hr].
      + apply IH1. intros x Hx. apply grammar_all_vars_in. right.
        apply in_flat_map. exists (v, rhs). split; [exact Hr | right].
        unfold sym_vars. apply in_flat_map. exists (NT x). split; [exact Hx | left; reflexivity].
      + apply IH2. intros x Hx. apply Hvs. right; exact Hx. }
  assert (Hbwd : forall sn u, gen N sn u ->
    forall s, sn = map (map_sym idx) s ->
    (forall v, In (NT v) s -> In v vs) ->
    gen G s u).
  { intros sn u H. induction H as [| b sn0 w0 H0 IH | vn rhsn sn0 u0 w0 Hr H1 IH1 H2 IH2];
      intros s Es Hvs.
    - destruct s; [apply g_nil | discriminate Es].
    - destruct s as [| [b' | v'] s0]; try discriminate Es.
      simpl in Es. injection Es as <- Es.
      apply g_char. apply (IH s0 Es). intros v Hv. apply Hvs. right; exact Hv.
    - destruct s as [| [b' | v'] s0]; try discriminate Es.
      simpl in Es. injection Es as Ev Es.
      unfold N, ncfg_to_grammar, grammar_to_ncfg in Hr. fold vs in Hr. fold idx in Hr.
      cbn [grules] in Hr. apply in_map_iff in Hr.
      destruct Hr as [[v0 rhs0] [Heq Hr0]]. injection Heq as Ev0 Erhs0.
      assert (Hv'vs : In v' vs) by (apply Hvs; left; reflexivity).
      assert (Hv0vs : In v0 vs).
      { apply grammar_all_vars_in. right. apply in_flat_map.
        exists (v0, rhs0). split; [exact Hr0 | left; reflexivity]. }
      assert (Ev_eq : v0 = v').
      { rewrite <- (nth_find_index eqd vs (gstart G) v0 Hv0vs).
        rewrite <- (nth_find_index eqd vs (gstart G) v' Hv'vs).
        fold idx. congruence. }
      subst v0.
      eapply g_rule; [exact Hr0 | |].
      + apply (IH1 rhs0 (eq_sym Erhs0)).
        intros x Hx. apply grammar_all_vars_in. right. apply in_flat_map.
        exists (v', rhs0). split; [exact Hr0 | right].
        unfold sym_vars. apply in_flat_map. exists (NT x). split; [exact Hx | left; reflexivity].
      + apply (IH2 s0 Es). intros x Hx. apply Hvs. right; exact Hx. }
  unfold language. split; intro H.
  - apply (Hbwd [@NT nat 0] w H [NT (gstart G)]).
    + simpl. unfold idx, vs. rewrite grammar_all_vars_start. reflexivity.
    + intros v [E | []]. injection E as <-. apply grammar_all_vars_in. left; reflexivity.
  - pose proof (Hfwd [NT (gstart G)] w H) as Hn.
    simpl in Hn. unfold idx, vs in Hn. rewrite grammar_all_vars_start in Hn.
    apply Hn. intros v [E | []]. injection E as <-. apply grammar_all_vars_in. left; reflexivity.
Qed.

Definition sym_nullable (nulls : list nat) (s : sym nat) : bool :=
  match s with
  | T _ => false
  | NT v => in_bool Nat.eq_dec v nulls
  end.

Definition nullable_cands (N : NatCFG) (cur : list nat) : list nat :=
  map fst (filter (fun p => forallb (sym_nullable cur) (snd p)) (ncfg_rules N)).

Definition compute_nullables (N : NatCFG) : list nat :=
  fin_closure Nat.eq_dec (seq 0 (ncfg_nvars N)) (nullable_cands N) [].

Lemma gen_nullable_rhs : forall (N : NatCFG) nulls rhs,
  (forall v, In v nulls -> gen (ncfg_to_grammar N) [@NT nat v] []) ->
  forallb (sym_nullable nulls) rhs = true ->
  gen (ncfg_to_grammar N) rhs [].
Proof.
  intros N nulls rhs Hn.
  induction rhs as [| [b | v] rest IH]; simpl; intro H; [apply g_nil | discriminate |].
  apply andb_true_iff in H. destruct H as [Hv Hrest].
  apply (in_bool_iff Nat.eq_dec) in Hv.
  pose proof (Hn v Hv) as Hgv.
  apply gen_nt_inv in Hgv. destruct Hgv as [r [Hr Hgr]].
  change (@nil bool) with ((@nil bool) ++ (@nil bool)).
  eapply g_rule; [exact Hr | exact Hgr | exact (IH Hrest)].
Qed.

Lemma compute_nullables_iff : forall N,
  ncfg_valid N ->
  forall v, In v (compute_nullables N) <-> gen (ncfg_to_grammar N) [@NT nat v] [].
Proof.
  intros N [Hpos Hrules] v.
  unfold compute_nullables.
  pose proof (fin_closure_spec Nat.eq_dec (seq 0 (ncfg_nvars N)) (nullable_cands N) []
    (fun u => gen (ncfg_to_grammar N) [@NT nat u] [])) as Hcl.
  destruct Hcl as [_ [_ [_ [Hsound Hclosed]]]].
  - intros x [].
  - intros cur x _ Hx. unfold nullable_cands in Hx. apply in_map_iff in Hx.
    destruct Hx as [[u rhs] [<- Hf]]. apply filter_In in Hf. destruct Hf as [Hr _].
    simpl. apply in_seq. pose proof (proj1 (Hrules u rhs Hr)). lia.
  - intros x [].
  - intros cur x HP Hx. unfold nullable_cands in Hx. apply in_map_iff in Hx.
    destruct Hx as [[u rhs] [<- Hf]]. apply filter_In in Hf. destruct Hf as [Hr Hfa].
    simpl in *. eapply gen_nt; [exact Hr | exact (gen_nullable_rhs N cur rhs HP Hfa)].
  - split; [apply Hsound |].
    set (res := fin_closure Nat.eq_dec (seq 0 (ncfg_nvars N)) (nullable_cands N) []) in *.
    assert (Hgen : forall s w, gen (ncfg_to_grammar N) s w ->
      w = [] -> forallb (sym_nullable res) s = true).
    { intros s w H. induction H as [| b s0 w0 _ _ | u rhs s0 u0 w0 Hr H1 IH1 H2 IH2]; intro Ew.
      - reflexivity.
      - discriminate Ew.
      - apply app_eq_nil in Ew. destruct Ew as [Eu Ew0].
        simpl. apply andb_true_iff. split; [| exact (IH2 Ew0)].
        apply (in_bool_iff Nat.eq_dec). apply Hclosed.
        unfold nullable_cands. apply in_map_iff. exists (u, rhs). split; [reflexivity |].
        apply filter_In. split; [exact Hr | exact (IH1 Eu)]. }
    intro Hg. pose proof (Hgen [@NT nat v] [] Hg eq_refl) as Hf.
    simpl in Hf. rewrite andb_true_r in Hf. apply (in_bool_iff Nat.eq_dec) in Hf. exact Hf.
Qed.

Fixpoint expand_nullable (nulls : list nat) (rhs : list (sym nat)) : list (list (sym nat)) :=
  match rhs with
  | [] => [[]]
  | x :: rest =>
      let rec := expand_nullable nulls rest in
      let keep := map (cons x) rec in
      match x with
      | NT v => if in_bool Nat.eq_dec v nulls then keep ++ rec else keep
      | T _ => keep
      end
  end.

Definition eps_elim_ncfg (N : NatCFG) : NatCFG :=
  let nulls := compute_nullables N in
  mkNatCFG (ncfg_nvars N)
    (flat_map (fun p =>
      map (pair (fst p))
          (filter (fun r => match r with [] => false | _ => true end)
                  (expand_nullable nulls (snd p))))
      (ncfg_rules N)).

Lemma expand_nullable_ok : forall nvars nulls rhs rhs',
  forallb (sym_ok nvars) rhs = true ->
  In rhs' (expand_nullable nulls rhs) ->
  forallb (sym_ok nvars) rhs' = true.
Proof.
  intros nvars nulls rhs.
  induction rhs as [| x rest IH]; intros rhs' Hok Hin; simpl in *.
  - destruct Hin as [<- | []]. reflexivity.
  - apply andb_true_iff in Hok. destruct Hok as [Hx Hrest].
    destruct x as [b | v].
    + apply in_map_iff in Hin. destruct Hin as [r0 [<- Hr0]].
      simpl. exact (IH r0 Hrest Hr0).
    + simpl in Hx. destruct (in_bool Nat.eq_dec v nulls).
      * apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
        -- apply in_map_iff in Hin. destruct Hin as [r0 [<- Hr0]].
           simpl. rewrite Hx. exact (IH r0 Hrest Hr0).
        -- exact (IH rhs' Hrest Hin).
      * apply in_map_iff in Hin. destruct Hin as [r0 [<- Hr0]].
        simpl. rewrite Hx. exact (IH r0 Hrest Hr0).
Qed.

Lemma eps_elim_valid_nonempty : forall N,
  ncfg_valid N ->
  ncfg_valid (eps_elim_ncfg N) /\
  (forall v rhs, In (v, rhs) (ncfg_rules (eps_elim_ncfg N)) -> 1 <= length rhs).
Proof.
  intros N [Hpos Hrules]. split.
  - split; [exact Hpos |].
    intros v rhs H. unfold eps_elim_ncfg in H; simpl in H.
    apply in_flat_map in H. destruct H as [[u rhs0] [Hr Hmap]].
    apply in_map_iff in Hmap. destruct Hmap as [r' [Heq Hf]].
    injection Heq as <- <-. apply filter_In in Hf. destruct Hf as [Hexp _].
    destruct (Hrules u rhs0 Hr) as [Hu Hok]. split; [exact Hu |].
    exact (expand_nullable_ok (ncfg_nvars N) _ rhs0 r' Hok Hexp).
  - intros v rhs H. unfold eps_elim_ncfg in H; simpl in H.
    apply in_flat_map in H. destruct H as [[u rhs0] [_ Hmap]].
    apply in_map_iff in Hmap. destruct Hmap as [r' [Heq Hf]].
    injection Heq as <- <-. apply filter_In in Hf. destruct Hf as [_ Hne].
    destruct r'; [discriminate Hne | simpl; lia].
Qed.

Lemma eps_elim_spec : forall N w,
  ncfg_valid N ->
  w <> [] ->
  (language (ncfg_to_grammar (eps_elim_ncfg N)) w <-> language (ncfg_to_grammar N) w).
Proof.
  intros N w Hval Hwne.
  set (nulls := compute_nullables N).
  pose proof (compute_nullables_iff N Hval) as Hnull_iff.
  fold nulls in Hnull_iff.
  set (G := ncfg_to_grammar N).
  set (G' := ncfg_to_grammar (eps_elim_ncfg N)).
  assert (Hexp_sound : forall rhs rhs' u,
    In rhs' (expand_nullable nulls rhs) ->
    gen G rhs' u ->
    gen G rhs u).
  { induction rhs as [| x rest IH]; intros rhs' u Hin Hg; simpl in Hin.
    - destruct Hin as [<- | []]. exact Hg.
    - destruct x as [b | v].
      + apply in_map_iff in Hin. destruct Hin as [r0 [<- Hr0]].
        apply gen_char_inv in Hg. destruct Hg as [u0 [-> Hg0]].
        apply g_char. exact (IH r0 u0 Hr0 Hg0).
      + destruct (in_bool Nat.eq_dec v nulls) eqn:Ev.
        * apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
          -- apply in_map_iff in Hin. destruct Hin as [r0 [<- Hr0]].
             apply gen_rule_inv in Hg. destruct Hg as [r1 [w1 [w2 [-> [Hr1 [Hw1 Hw2]]]]]].
             eapply g_rule; [exact Hr1 | exact Hw1 | exact (IH r0 w2 Hr0 Hw2)].
          -- apply (in_bool_iff Nat.eq_dec) in Ev. apply Hnull_iff in Ev.
             apply gen_nt_inv in Ev. destruct Ev as [rv [Hrv Hgv]].
             change u with ([] ++ u).
             eapply g_rule; [exact Hrv | exact Hgv | exact (IH rhs' u Hin Hg)].
        * apply in_map_iff in Hin. destruct Hin as [r0 [<- Hr0]].
          apply gen_rule_inv in Hg. destruct Hg as [r1 [w1 [w2 [-> [Hr1 [Hw1 Hw2]]]]]].
          eapply g_rule; [exact Hr1 | exact Hw1 | exact (IH r0 w2 Hr0 Hw2)]. }
  assert (Hsound : forall (s : list (sym nat)) u, gen (ncfg_to_grammar (eps_elim_ncfg N)) s u -> gen (ncfg_to_grammar N) s u).
  { intros s u H. induction H as [| b s0 w0 _ IH | v rhs' s0 u0 w0 Hr _ IH1 _ IH2].
    - exact (g_nil _).
    - exact (g_char _ _ _ _ IH).
    - cbn [grules ncfg_to_grammar eps_elim_ncfg] in Hr. apply in_flat_map in Hr.
      destruct Hr as [[v0 rhs0] [Hr0 Hmap]]. apply in_map_iff in Hmap.
      destruct Hmap as [r' [Heq Hf]]. injection Heq as <- <-.
      apply filter_In in Hf. destruct Hf as [Hexp _].
      simpl in *. eapply g_rule; [exact Hr0 | exact (Hexp_sound rhs0 r' u0 Hexp IH1) | exact IH2]. }
  assert (Hcomp : forall (s : list (sym nat)) u, gen (ncfg_to_grammar N) s u ->
    (u = [] /\ In [] (expand_nullable nulls s)) \/
    (u <> [] /\ exists s', s' <> [] /\ In s' (expand_nullable nulls s) /\ gen (ncfg_to_grammar (eps_elim_ncfg N)) s' u)).
  { intros s u H. induction H as [| b s0 w0 H0 IH | v rhs0 s0 u0 w0 Hr H1 IH1 H2 IH2].
    - left. split; [reflexivity | simpl; left; reflexivity].
    - right. split; [discriminate |].
      destruct IH as [[-> Hnil] | [_ [s' [Hne [Hin Hg']]]]].
      + exists [T b]. split; [discriminate | split].
        * simpl. apply in_map_iff. exists []. auto.
        * exact (g_char _ _ _ _ (g_nil _)).
      + exists (T b :: s'). split; [discriminate | split].
        * simpl. apply in_map_iff. exists s'. auto.
        * exact (g_char _ _ _ _ Hg').
    - destruct IH1 as [[-> Hnil1] | [Hne1 [rhs' [Hrne [Hrin Hrg']]]]];
      destruct IH2 as [[-> Hnil2] | [Hne2 [s' [Hsne [Hsin Hsg']]]]].
      + left. split; [reflexivity |]. simpl.
        assert (Hv : in_bool Nat.eq_dec v nulls = true).
        { apply (in_bool_iff Nat.eq_dec), Hnull_iff. eapply gen_nt; [exact Hr | exact H1]. }
        rewrite Hv. apply in_app_iff. right. exact Hnil2.
      + right. split; [exact Hne2 |]. exists s'. split; [exact Hsne | split; [| exact Hsg']].
        simpl. assert (Hv : in_bool Nat.eq_dec v nulls = true).
        { apply (in_bool_iff Nat.eq_dec), Hnull_iff. eapply gen_nt; [exact Hr | exact H1]. }
        rewrite Hv. apply in_app_iff. right. exact Hsin.
      + rewrite app_nil_r. right. split; [exact Hne1 |].
        assert (Hrule' : In (v, rhs') (grules G')).
        { cbn [grules G' eps_elim_ncfg]. apply in_flat_map. exists (v, rhs0). split; [exact Hr |].
          apply in_map_iff. exists rhs'. split; [reflexivity |].
          apply filter_In. split; [exact Hrin | destruct rhs'; [contradiction | reflexivity]]. }
        exists [NT v]. split; [discriminate | split].
        * simpl. destruct (in_bool Nat.eq_dec v nulls).
          -- apply in_app_iff. left. apply in_map_iff. exists []. auto.
          -- apply in_map_iff. exists []. auto.
        * exact (gen_nt G' v rhs' u0 Hrule' Hrg').
      + right. split; [intro Hbad; apply app_eq_nil in Hbad; destruct Hbad; contradiction |].
        assert (Hrule' : In (v, rhs') (grules G')).
        { cbn [grules G' eps_elim_ncfg]. apply in_flat_map. exists (v, rhs0). split; [exact Hr |].
          apply in_map_iff. exists rhs'. split; [reflexivity |].
          apply filter_In. split; [exact Hrin | destruct rhs'; [contradiction | reflexivity]]. }
        exists (NT v :: s'). split; [discriminate | split].
        * simpl. destruct (in_bool Nat.eq_dec v nulls).
          -- apply in_app_iff. left. apply in_map_iff. exists s'. auto.
          -- apply in_map_iff. exists s'. auto.
        * exact (g_rule (ncfg_to_grammar (eps_elim_ncfg N)) _ _ _ _ _ Hrule' Hrg' Hsg'). }
  unfold language. split.
  - apply Hsound.
  - intro Hg. destruct (Hcomp [@NT nat 0] w Hg) as [[Ew _] | [_ [s' [Hne [Hin Hg']]]]]; [contradiction |].
    simpl in Hin. destruct (in_bool Nat.eq_dec 0 nulls); simpl in Hin.
    + destruct Hin as [<- | [<- | []]]; [exact Hg' | contradiction].
    + destruct Hin as [<- | []]. exact Hg'.
Qed.

(** ---- Step B1: Terminal lifting ---- *)
Definition lift_term_sym (vf vt : nat) (s : sym nat) : sym nat :=
  match s with
  | T false => NT vf
  | T true  => NT vt
  | NT v    => NT v
  end.

Definition lift_terms_rule (vf vt : nat) (p : nat * list (sym nat)) : nat * list (sym nat) :=
  let (v, rhs) := p in
  match rhs with
  | [T b] => (v, [T b])
  | _     => (v, map (lift_term_sym vf vt) rhs)
  end.

Definition lift_terms_ncfg (N : NatCFG) : NatCFG :=
  let vf := ncfg_nvars N in
  let vt := S vf in
  mkNatCFG (S vt)
           ((vf, [T false]) :: (vt, [T true]) :: map (lift_terms_rule vf vt) (ncfg_rules N)).

Definition no_mixed_terms (N : NatCFG) : Prop :=
  forall v rhs, In (v, rhs) (ncfg_rules N) ->
    (exists b, rhs = [T b]) \/
    (1 <= length rhs /\ forall s, In s rhs -> exists u, s = NT u).

Lemma lift_terms_valid : forall N,
  ncfg_valid N ->
  (forall v rhs, In (v, rhs) (ncfg_rules N) -> 1 <= length rhs) ->
  ncfg_valid (lift_terms_ncfg N) /\ no_mixed_terms (lift_terms_ncfg N).
Proof.
  intros N [Hpos Hrules] Hne.
  set (vf := ncfg_nvars N). set (vt := S vf).
  assert (Hmap_ok : forall l, forallb (sym_ok vf) l = true ->
    forallb (sym_ok (S vt)) (map (lift_term_sym vf vt) l) = true).
  { intros l Hl. apply forallb_forall. intros x Hx.
    apply in_map_iff in Hx. destruct Hx as [[[] | q] [<- Hq]]; simpl;
      try (apply Nat.ltb_lt; unfold vt; lia).
    pose proof (proj1 (forallb_forall _ _) Hl (NT q) Hq) as Hqk.
    simpl in Hqk. apply Nat.ltb_lt in Hqk. apply Nat.ltb_lt; unfold vt; lia. }
  split.
  - split; [unfold lift_terms_ncfg; simpl; lia |].
    intros v rhs [E | [E | Hr]].
    + injection E as <- <-. simpl. split; [lia | reflexivity].
    + injection E as <- <-. simpl. split; [lia | reflexivity].
    + apply in_map_iff in Hr. destruct Hr as [[v0 rhs0] [Heq Hr0]].
      destruct (Hrules v0 rhs0 Hr0) as [Hv0 Hok0].
      unfold lift_terms_rule in Heq.
      destruct rhs0 as [| [b | u] [| s2 rest]].
      * injection Heq as <- <-; split; [simpl; unfold vt, vf in *; lia | reflexivity].
      * injection Heq as <- <-; split; [simpl; unfold vt, vf in *; lia | reflexivity].
      * injection Heq as <- <-; split; [simpl; unfold vt, vf in *; lia | exact (Hmap_ok _ Hok0)].
      * injection Heq as <- <-; split; [simpl; unfold vt, vf in *; lia | exact (Hmap_ok _ Hok0)].
      * injection Heq as <- <-; split; [simpl; unfold vt, vf in *; lia | exact (Hmap_ok _ Hok0)].
  - intros v rhs [E | [E | Hr]].
    + injection E as <- <-. left. exists false. reflexivity.
    + injection E as <- <-. left. exists true. reflexivity.
    + apply in_map_iff in Hr. destruct Hr as [[v0 rhs0] [Heq Hr0]].
      pose proof (Hne v0 rhs0 Hr0) as Hlen0.
      unfold lift_terms_rule in Heq.
      assert (Hmap_nt : forall l, 1 <= length l ->
        1 <= length (map (lift_term_sym vf vt) l) /\
        forall s, In s (map (lift_term_sym vf vt) l) -> exists u, s = NT u).
      { intros l Hl. rewrite length_map. split; [exact Hl |].
        intros s Hs. apply in_map_iff in Hs. destruct Hs as [[[] | q] [<- _]]; eexists; reflexivity. }
      destruct rhs0 as [| [b | u] [| s2 rest]].
      * simpl in Hlen0; lia.
      * injection Heq as <- <-. left. exists b. reflexivity.
      * injection Heq as <- <-. right. exact (Hmap_nt _ Hlen0).
      * injection Heq as <- <-. right. exact (Hmap_nt _ Hlen0).
      * injection Heq as <- <-. right. exact (Hmap_nt _ Hlen0).
Qed.

Lemma lift_terms_spec : forall N w,
  ncfg_valid N ->
  (forall v rhs, In (v, rhs) (ncfg_rules N) -> 1 <= length rhs) ->
  (language (ncfg_to_grammar (lift_terms_ncfg N)) w <-> language (ncfg_to_grammar N) w).
Proof.
  intros N w [Hpos Hrules] Hne.
  set (vf := ncfg_nvars N). set (vt := S vf).
  set (G := ncfg_to_grammar N).
  set (M := ncfg_to_grammar (lift_terms_ncfg N)).
  assert (Hlift_rhs : forall (rhs : list (sym nat)) u,
    gen (ncfg_to_grammar (lift_terms_ncfg N)) rhs u ->
    gen (ncfg_to_grammar (lift_terms_ncfg N)) (map (lift_term_sym vf vt) rhs) u).
  { induction rhs as [| [b | v] rest IH]; intros u Hg; simpl; [exact Hg | |].
    - apply gen_char_inv in Hg. destruct Hg as [u0 [-> Hg0]].
      destruct b; simpl.
      + change (true :: u0) with ([true] ++ u0).
        eapply g_rule; [right; left; reflexivity | apply g_char, g_nil | apply IH, Hg0].
      + change (false :: u0) with ([false] ++ u0).
        eapply g_rule; [left; reflexivity | apply g_char, g_nil | apply IH, Hg0].
    - apply gen_rule_inv in Hg. destruct Hg as [r [u1 [u2 [-> [Hr [Hu1 Hu2]]]]]].
      eapply g_rule; [exact Hr | exact Hu1 | apply IH, Hu2]. }
  assert (Hfwd : forall (s : list (sym nat)) u,
    gen (ncfg_to_grammar N) s u -> gen (ncfg_to_grammar (lift_terms_ncfg N)) s u).
  { intros s u H. induction H as [| b s0 w0 _ IH | v rhs s0 u0 w0 Hr _ IH1 _ IH2].
    - exact (g_nil _).
    - exact (g_char _ _ _ _ IH).
    - assert (Hmr : In (lift_terms_rule vf vt (v, rhs)) (grules M)).
      { unfold M, ncfg_to_grammar, lift_terms_ncfg. fold vf vt. cbn [grules In].
        right; right. exact (in_map (lift_terms_rule vf vt) (ncfg_rules N) (v, rhs) Hr). }
      unfold lift_terms_rule in Hmr.
      destruct rhs as [| [b | q] [| s2 rest]].
      + pose proof (Hne v [] Hr); simpl in *; lia.
      + exact (g_rule (ncfg_to_grammar (lift_terms_ncfg N)) _ _ _ _ _ Hmr IH1 IH2).
      + exact (g_rule (ncfg_to_grammar (lift_terms_ncfg N)) _ _ _ _ _ Hmr (Hlift_rhs _ _ IH1) IH2).
      + exact (g_rule (ncfg_to_grammar (lift_terms_ncfg N)) _ _ _ _ _ Hmr (Hlift_rhs _ _ IH1) IH2).
      + exact (g_rule (ncfg_to_grammar (lift_terms_ncfg N)) _ _ _ _ _ Hmr (Hlift_rhs _ _ IH1) IH2). }
  set (unlift := fun s : sym nat =>
    match s with
    | T b => T b
    | NT q => if Nat.eqb q vf then T false else if Nat.eqb q vt then T true else NT q
    end).
  assert (Hunlift_id : forall rhs,
    forallb (sym_ok vf) rhs = true ->
    map unlift (map (lift_term_sym vf vt) rhs) = rhs).
  { induction rhs as [| [b | q] rest IH]; intro Hok; simpl in *; [reflexivity | |].
    - f_equal; [| exact (IH Hok)].
      destruct b; unfold lift_term_sym, unlift.
      + destruct (Nat.eqb_spec vt vf); [unfold vt in *; lia | rewrite Nat.eqb_refl; reflexivity].
      + rewrite Nat.eqb_refl. reflexivity.
    - apply andb_true_iff in Hok. destruct Hok as [Hq Hrest].
      apply Nat.ltb_lt in Hq. f_equal; [| exact (IH Hrest)].
      unfold unlift. destruct (Nat.eqb_spec q vf); [lia |].
      destruct (Nat.eqb_spec q vt); [unfold vt in *; lia | reflexivity]. }
  assert (Hbwd : forall (s : list (sym nat)) u,
    gen (ncfg_to_grammar (lift_terms_ncfg N)) s u -> gen (ncfg_to_grammar N) (map unlift s) u).
  { intros s u H. induction H as [| b s0 w0 _ IH | v rhs s0 u0 w0 Hr _ IH1 _ IH2]; cbn [map].
    - exact (g_nil _).
    - exact (g_char _ _ _ _ IH).
    - unfold ncfg_to_grammar, lift_terms_ncfg in Hr. fold vf in Hr. fold vt in Hr.
      cbn [grules In] in Hr. destruct Hr as [E | [E | Hr]].
      + injection E as Ev <-. rewrite <- Ev. unfold unlift at 1. rewrite Nat.eqb_refl.
        simpl in IH1. apply gen_char_inv in IH1. destruct IH1 as [z [-> Hz]].
        apply gen_nil_inv in Hz. subst z. simpl. exact (g_char _ _ _ _ IH2).
      + injection E as Ev <-. rewrite <- Ev. unfold unlift at 1.
        destruct (Nat.eqb_spec vt vf); [unfold vt in *; lia |]. rewrite Nat.eqb_refl.
        simpl in IH1. apply gen_char_inv in IH1. destruct IH1 as [z [-> Hz]].
        apply gen_nil_inv in Hz. subst z. simpl. exact (g_char _ _ _ _ IH2).
      + apply in_map_iff in Hr. destruct Hr as [[v0 rhs0] [Heq Hr0]].
        destruct (Hrules v0 rhs0 Hr0) as [Hv0 Hok0].
        assert (Efst : v = v0) by (unfold lift_terms_rule in Heq; destruct rhs0 as [| [[] | ?] [| ? ?]]; congruence).
        assert (Esnd : map unlift rhs = rhs0).
        { assert (Er : rhs = snd (lift_terms_rule vf vt (v0, rhs0))) by (rewrite Heq; reflexivity).
          rewrite Er. unfold lift_terms_rule.
          destruct rhs0 as [| [b | q] [| s2 rest]]; try (apply Hunlift_id; exact Hok0).
          simpl. reflexivity. }
        subst v. unfold unlift at 1.
        destruct (Nat.eqb_spec v0 vf); [lia |].
        destruct (Nat.eqb_spec v0 vt); [unfold vt in *; lia |].
        rewrite Esnd in IH1. exact (g_rule (ncfg_to_grammar N) _ _ _ _ _ Hr0 IH1 IH2). }
  unfold language. split.
  - intro H. pose proof (Hbwd [@NT nat 0] w H) as Hg. cbn [map] in Hg. unfold unlift in Hg.
    destruct (Nat.eqb_spec 0 vf); [unfold vf in *; lia |].
    destruct (Nat.eqb_spec 0 vt); [unfold vt in *; lia | exact Hg].
  - apply Hfwd.
Qed.

(** ---- Step B2: Iterated 1-step splitting of long rules ---- *)
Fixpoint split_first_long (fresh : nat) (rs : list (nat * list (sym nat)))
  : option (list (nat * list (sym nat))) :=
  match rs with
  | [] => None
  | (v, a :: b :: c :: rest) :: tail =>
      Some ((v, [a; NT fresh]) :: (fresh, b :: c :: rest) :: tail)
  | r :: tail =>
      match split_first_long fresh tail with
      | Some tail' => Some (r :: tail')
      | None => None
      end
  end.

Fixpoint rules_excess (rs : list (nat * list (sym nat))) : nat :=
  match rs with
  | [] => 0
  | (_, rhs) :: tail => (length rhs - 2) + rules_excess tail
  end.

Lemma split_first_long_decomp : forall fresh rs rs',
  split_first_long fresh rs = Some rs' ->
  exists pre v a b c rest tail,
    rs = pre ++ (v, a :: b :: c :: rest) :: tail /\
    rs' = pre ++ (v, [a; NT fresh]) :: (fresh, b :: c :: rest) :: tail.
Proof.
  intros fresh rs. induction rs as [| [v rhs] tail IH]; intros rs' H; simpl in H; [discriminate |].
  destruct rhs as [| a [| b [| c rest]]].
  - destruct (split_first_long fresh tail) as [t' |] eqn:Et; [| discriminate].
    injection H as <-. destruct (IH t' eq_refl) as [pre [v0 [a0 [b0 [c0 [r0 [tl [-> ->]]]]]]]].
    exists ((v, []) :: pre), v0, a0, b0, c0, r0, tl. split; reflexivity.
  - destruct (split_first_long fresh tail) as [t' |] eqn:Et; [| discriminate].
    injection H as <-. destruct (IH t' eq_refl) as [pre [v0 [a0 [b0 [c0 [r0 [tl [-> ->]]]]]]]].
    exists ((v, [a]) :: pre), v0, a0, b0, c0, r0, tl. split; reflexivity.
  - destruct (split_first_long fresh tail) as [t' |] eqn:Et; [| discriminate].
    injection H as <-. destruct (IH t' eq_refl) as [pre [v0 [a0 [b0 [c0 [r0 [tl [-> ->]]]]]]]].
    exists ((v, [a; b]) :: pre), v0, a0, b0, c0, r0, tl. split; reflexivity.
  - injection H as <-.
    exists [], v, a, b, c, rest, tail. split; reflexivity.
Qed.

Lemma split_first_long_none : forall fresh rs,
  split_first_long fresh rs = None ->
  forall v rhs, In (v, rhs) rs -> length rhs <= 2.
Proof.
  intros fresh rs. induction rs as [| [v0 rhs0] tail IH]; intros Hnone v rhs Hin; simpl in *.
  - destruct Hin.
  - destruct rhs0 as [| a [| b [| c rest]]];
      try discriminate Hnone;
      (destruct (split_first_long fresh tail) eqn:Et; [discriminate Hnone |]);
      (destruct Hin as [Heq | Hin]; [injection Heq as <- <-; simpl; lia | exact (IH eq_refl v rhs Hin)]).
Qed.

Lemma rules_excess_app : forall r1 r2,
  rules_excess (r1 ++ r2) = rules_excess r1 + rules_excess r2.
Proof.
  induction r1 as [| [v rhs] rest IH]; intro r2; simpl; [reflexivity | rewrite IH; lia].
Qed.

Definition split_step_ncfg (M : NatCFG) : option NatCFG :=
  match split_first_long (ncfg_nvars M) (ncfg_rules M) with
  | Some rs' => Some (mkNatCFG (S (ncfg_nvars M)) rs')
  | None => None
  end.

Lemma sym_ok_mono : forall n1 n2 l,
  n1 <= n2 -> forallb (sym_ok n1) l = true -> forallb (sym_ok n2) l = true.
Proof.
  intros n1 n2 l Hle H. apply forallb_forall. intros [b | v] Hx; [reflexivity |].
  pose proof (proj1 (forallb_forall _ _) H (NT v) Hx) as Hv.
  simpl in *. apply Nat.ltb_lt in Hv. apply Nat.ltb_lt. lia.
Qed.

Lemma split_step_ncfg_spec : forall M M',
  split_step_ncfg M = Some M' ->
  ncfg_valid M ->
  no_mixed_terms M ->
  ncfg_valid M' /\
  no_mixed_terms M' /\
  rules_excess (ncfg_rules M') < rules_excess (ncfg_rules M) /\
  (forall w, language (ncfg_to_grammar M') w <-> language (ncfg_to_grammar M) w).
Proof.
  intros M M' Hst [Hpos Hrules] Hnomix.
  unfold split_step_ncfg in Hst.
  destruct (split_first_long (ncfg_nvars M) (ncfg_rules M)) as [rs' |] eqn:Esp; [| discriminate].
  injection Hst as <-.
  set (fresh := ncfg_nvars M) in *.
  destruct (split_first_long_decomp fresh (ncfg_rules M) rs' Esp)
    as [pre [v0 [a0 [b0 [c0 [rest0 [tail [Ers Ers']]]]]]]].
  assert (Hr_orig : In (v0, a0 :: b0 :: c0 :: rest0) (ncfg_rules M)).
  { rewrite Ers. apply in_or_app. right; left; reflexivity. }
  destruct (Hrules v0 _ Hr_orig) as [Hv0 Hok_orig].
  destruct (Hnomix v0 _ Hr_orig) as [[tb Etb] | [_ Hnt_orig]]; [discriminate Etb |].
  change (forallb (sym_ok fresh) (a0 :: b0 :: c0 :: rest0) = true)
    with (sym_ok fresh a0 && forallb (sym_ok fresh) (b0 :: c0 :: rest0) = true) in Hok_orig.
  apply andb_true_iff in Hok_orig as [Ha0 Hok_bc].
  assert (Ha0' : sym_ok (S fresh) a0 = true).
  { destruct a0 as [| q]; [reflexivity | simpl in *; apply Nat.ltb_lt in Ha0; apply Nat.ltb_lt; lia]. }
  split.
  - split; [simpl; lia |].
    intros v rhs H; simpl in H |- *. rewrite Ers' in H.
    apply in_app_iff in H. destruct H as [H | [E | [E | H]]].
    + assert (Hin : In (v, rhs) (ncfg_rules M)) by (rewrite Ers; apply in_or_app; left; exact H).
      destruct (Hrules v rhs Hin) as [H1 H2].
      split; [lia | exact (sym_ok_mono fresh (S fresh) rhs ltac:(lia) H2)].
    + injection E as <- <-. split; [lia |].
      simpl. rewrite Ha0', andb_true_r. simpl. apply Nat.ltb_lt. lia.
    + injection E as <- <-. split; [lia | exact (sym_ok_mono fresh (S fresh) _ ltac:(lia) Hok_bc)].
    + assert (Hin : In (v, rhs) (ncfg_rules M)) by (rewrite Ers; apply in_or_app; right; right; exact H).
      destruct (Hrules v rhs Hin) as [H1 H2].
      split; [lia | exact (sym_ok_mono fresh (S fresh) rhs ltac:(lia) H2)].
  - split.
    + intros v rhs H; simpl in H. rewrite Ers' in H.
      apply in_app_iff in H. destruct H as [H | [E | [E | H]]].
      * apply (Hnomix v rhs). rewrite Ers. apply in_or_app. left; exact H.
      * injection E as <- <-. right. split; [simpl; lia |].
        intros s [<- | [<- | []]]; [apply Hnt_orig; left; reflexivity | exists fresh; reflexivity].
      * injection E as <- <-. right. split; [simpl; lia |].
        intros s Hs. apply Hnt_orig. right; exact Hs.
      * apply (Hnomix v rhs). rewrite Ers. apply in_or_app. right; right; exact H.
    + split.
      * simpl. rewrite Ers, Ers', !rules_excess_app. simpl. lia.
      * intro w.
        set (GM := ncfg_to_grammar M).
        set (GM' := ncfg_to_grammar (mkNatCFG (S fresh) rs')).
        assert (Hfwd : forall (s : list (sym nat)) u,
          gen (ncfg_to_grammar M) s u -> gen (ncfg_to_grammar (mkNatCFG (S fresh) rs')) s u).
        { intros s u H. induction H as [| b s1 w1 _ IH | v rhs s1 u1 w1 Hr _ IH1 _ IH2].
          - exact (g_nil _).
          - exact (g_char _ _ _ _ IH).
          - simpl in Hr. rewrite Ers in Hr. apply in_app_iff in Hr.
            destruct Hr as [Hr | [E | Hr]].
            + assert (Hrin : In (v, rhs) rs') by (rewrite Ers'; apply in_or_app; left; exact Hr).
              exact (g_rule (ncfg_to_grammar (mkNatCFG (S fresh) rs')) _ _ _ _ _ Hrin IH1 IH2).
            + injection E as <- <-.
              change (a0 :: b0 :: c0 :: rest0) with ([a0] ++ (b0 :: c0 :: rest0)) in IH1.
              apply gen_app_iff in IH1. destruct IH1 as [wa [wbc [-> [Hwa Hwbc]]]].
              assert (Hfr : gen GM' [@NT nat fresh] wbc).
              { eapply gen_nt; [simpl; rewrite Ers'; apply in_or_app; right; right; left; reflexivity | exact Hwbc]. }
              assert (Hpair : gen GM' ([a0] ++ [@NT nat fresh]) (wa ++ wbc)).
              { apply gen_app_iff. exists wa, wbc. auto. }
              assert (Hrin0 : In (v0, [a0; @NT nat fresh]) rs') by (rewrite Ers'; apply in_or_app; right; left; reflexivity).
              exact (g_rule (ncfg_to_grammar (mkNatCFG (S fresh) rs')) _ _ _ _ _ Hrin0 Hpair IH2).
            + assert (Hrin : In (v, rhs) rs') by (rewrite Ers'; apply in_or_app; right; right; right; exact Hr).
              exact (g_rule (ncfg_to_grammar (mkNatCFG (S fresh) rs')) _ _ _ _ _ Hrin IH1 IH2). }
        set (expf := fun s : sym nat =>
          match s with
          | T b => [T b]
          | NT q => if Nat.eqb q fresh then b0 :: c0 :: rest0 else [NT q]
          end).
        assert (Hexp_id : forall l, forallb (sym_ok fresh) l = true -> flat_map expf l = l).
        { induction l as [| [b | q] rest IH]; intro Hok; simpl in *; [reflexivity | f_equal; exact (IH Hok) |].
          apply andb_true_iff in Hok as [Hq Hrest]. apply Nat.ltb_lt in Hq.
          destruct (Nat.eqb_spec q fresh); [lia | simpl; f_equal; exact (IH Hrest)]. }
        assert (Hbwd : forall (s : list (sym nat)) u,
          gen (ncfg_to_grammar (mkNatCFG (S fresh) rs')) s u -> gen (ncfg_to_grammar M) (flat_map expf s) u).
        { intros s u H. induction H as [| b s1 w1 _ IH | v rhs s1 u1 w1 Hr _ IH1 _ IH2]; simpl.
          - exact (g_nil _).
          - exact (g_char _ _ _ _ IH).
          - apply gen_app_iff. exists u1, w1. split; [reflexivity | split; [| exact IH2]].
            simpl in Hr. rewrite Ers' in Hr. apply in_app_iff in Hr.
            destruct Hr as [Hr | [E | [E | Hr]]].
            + assert (Hin : In (v, rhs) (ncfg_rules M)) by (rewrite Ers; apply in_or_app; left; exact Hr).
              destruct (Hrules v rhs Hin) as [Hv Hok].
              destruct (Nat.eqb_spec v fresh); [lia |].
              rewrite (Hexp_id rhs Hok) in IH1. exact (gen_nt GM v rhs u1 Hin IH1).
            + injection E as <- <-.
              destruct (Nat.eqb_spec v0 fresh); [lia |].
              simpl in IH1. rewrite app_nil_r in IH1.
              assert (Ea : expf a0 = [a0]).
              { destruct a0 as [| qa]; [reflexivity | simpl in Ha0; apply Nat.ltb_lt in Ha0; simpl; destruct (Nat.eqb_spec qa fresh); [lia | reflexivity]]. }
              rewrite Ea, Nat.eqb_refl in IH1. simpl in IH1.
              exact (gen_nt GM v0 (a0 :: b0 :: c0 :: rest0) u1 Hr_orig IH1).
            + injection E as <- <-. rewrite Nat.eqb_refl.
              rewrite (Hexp_id _ Hok_bc) in IH1. exact IH1.
            + assert (Hin : In (v, rhs) (ncfg_rules M)) by (rewrite Ers; apply in_or_app; right; right; exact Hr).
              destruct (Hrules v rhs Hin) as [Hv Hok].
              destruct (Nat.eqb_spec v fresh); [lia |].
              rewrite (Hexp_id rhs Hok) in IH1. exact (gen_nt GM v rhs u1 Hin IH1). }
        unfold language. split; [| apply Hfwd].
        intro H. pose proof (Hbwd [@NT nat 0] w H) as Hg.
        cbn [flat_map app] in Hg. unfold expf in Hg.
        destruct (Nat.eqb_spec 0 fresh); [unfold fresh in *; lia | exact Hg].
Qed.

Fixpoint split_all_loop (fuel : nat) (M : NatCFG) : NatCFG :=
  match fuel with
  | O => M
  | S f =>
      match split_step_ncfg M with
      | Some M' => split_all_loop f M'
      | None => M
      end
  end.

Definition binarize_all_ncfg (M : NatCFG) : NatCFG :=
  split_all_loop (rules_excess (ncfg_rules M)) M.

Lemma binarize_all_ncfg_spec : forall M,
  ncfg_valid M ->
  no_mixed_terms M ->
  let B := binarize_all_ncfg M in
  ncfg_valid B /\
  no_mixed_terms B /\
  (forall v rhs, In (v, rhs) (ncfg_rules B) -> length rhs <= 2) /\
  (forall w, language (ncfg_to_grammar B) w <-> language (ncfg_to_grammar M) w).
Proof.
  intros M Hval Hnm. unfold binarize_all_ncfg.
  assert (Hgen : forall fuel cur,
    rules_excess (ncfg_rules cur) <= fuel ->
    ncfg_valid cur ->
    no_mixed_terms cur ->
    let B := split_all_loop fuel cur in
    ncfg_valid B /\
    no_mixed_terms B /\
    (forall v rhs, In (v, rhs) (ncfg_rules B) -> length rhs <= 2) /\
    (forall w, language (ncfg_to_grammar B) w <-> language (ncfg_to_grammar cur) w)).
  { induction fuel as [| f IH]; intros cur Hex Hvc Hnmc; simpl.
    - destruct (split_step_ncfg cur) as [cur' |] eqn:Est.
      + destruct (split_step_ncfg_spec cur cur' Est Hvc Hnmc) as [_ [_ [Hlt _]]]. lia.
      + unfold split_step_ncfg in Est.
        destruct (split_first_long (ncfg_nvars cur) (ncfg_rules cur)) eqn:Ef; [discriminate |].
        split; [exact Hvc | split; [exact Hnmc | split; [exact (split_first_long_none _ _ Ef) | intro; tauto]]].
    - destruct (split_step_ncfg cur) as [cur' |] eqn:Est.
      + destruct (split_step_ncfg_spec cur cur' Est Hvc Hnmc) as [Hv' [Hn' [Hlt Heq']]].
        destruct (IH cur' ltac:(lia) Hv' Hn') as [R1 [R2 [R3 R4]]].
        split; [exact R1 | split; [exact R2 | split; [exact R3 |]]].
        intro w. rewrite (R4 w). apply Heq'.
      + unfold split_step_ncfg in Est.
        destruct (split_first_long (ncfg_nvars cur) (ncfg_rules cur)) eqn:Ef; [discriminate |].
        split; [exact Hvc | split; [exact Hnmc | split; [exact (split_first_long_none _ _ Ef) | intro; tauto]]]. }
  exact (Hgen (rules_excess (ncfg_rules M)) M (Nat.le_refl _) Hval Hnm).
Qed.

(** ---- Step C: Unit-rule elimination -> Pure Chomsky Normal Form (CNF) ---- *)
Definition unit_cands (B : NatCFG) (cur : list nat) : list nat :=
  flat_map (fun p =>
    if in_bool Nat.eq_dec (fst p) cur then
      match snd p with
      | [NT u] => [u]
      | _ => []
      end
    else []) (ncfg_rules B).

Definition unit_reach (B : NatCFG) (v : nat) : list nat :=
  fin_closure Nat.eq_dec (seq 0 (ncfg_nvars B)) (unit_cands B) [v].

Inductive unit_derives (B : NatCFG) : nat -> nat -> Prop :=
  | ud_refl : forall v, unit_derives B v v
  | ud_step : forall v m u, unit_derives B v m -> In (m, [@NT nat u]) (ncfg_rules B) -> unit_derives B v u.

Lemma unit_derives_prepend : forall B u q m,
  In (u, [@NT nat q]) (ncfg_rules B) -> unit_derives B q m -> unit_derives B u m.
Proof.
  intros B u q m Hr Hm. revert u Hr.
  induction Hm as [q | q m1 m2 _ IH Hst]; intros u Hr.
  - exact (ud_step B u u q (ud_refl B u) Hr).
  - exact (ud_step B u m1 m2 (IH u Hr) Hst).
Qed.

Lemma unit_reach_iff : forall B v u,
  ncfg_valid B ->
  v < ncfg_nvars B ->
  (In u (unit_reach B v) <-> unit_derives B v u).
Proof.
  intros B v u [Hpos Hrules] Hv.
  pose proof (fin_closure_spec Nat.eq_dec (seq 0 (ncfg_nvars B)) (unit_cands B) [v]
                (unit_derives B v)) as Hcl.
  cbv zeta in Hcl. fold (unit_reach B v) in Hcl.
  destruct Hcl as [_ [Hinit [_ [Hsound Hclosed]]]].
  - intros x [<- | []]. apply in_seq. lia.
  - intros cur x _ Hx. unfold unit_cands in Hx. apply in_flat_map in Hx.
    destruct Hx as [[m rhs] [Hr Hif]]. simpl in Hif.
    destruct (in_bool Nat.eq_dec m cur); [| destruct Hif].
    destruct rhs as [| [b | q] [| s2 rest]]; try destruct Hif.
    + subst q. destruct (Hrules m [@NT nat x] Hr) as [_ Hok].
      simpl in Hok. rewrite andb_true_r in Hok. apply Nat.ltb_lt in Hok.
      apply in_seq. lia.
    + contradiction.
  - intros x [<- | []]. apply ud_refl.
  - intros cur x HP Hx. unfold unit_cands in Hx. apply in_flat_map in Hx.
    destruct Hx as [[m rhs] [Hr Hif]]. simpl in Hif.
    destruct (in_bool Nat.eq_dec m cur) eqn:Em; [| destruct Hif].
    apply (in_bool_iff Nat.eq_dec) in Em.
    destruct rhs as [| [b | q] [| s2 rest]]; try destruct Hif; [| contradiction].
    subst q. exact (ud_step B v m x (HP m Em) Hr).
  - split; [apply Hsound |].
    intro Hud. induction Hud as [v | v m q Hwm IH Hmq].
    + apply Hinit. left; reflexivity.
    + apply Hclosed. unfold unit_cands. apply in_flat_map.
      exists (m, [@NT nat q]). split; [exact Hmq |].
      cbv beta; cbn [fst snd].
      rewrite (proj2 (in_bool_iff Nat.eq_dec m _) (IH Hv Hinit Hsound Hclosed)).
      simpl; left; reflexivity.
Qed.

Record CNFGrammar := mkCNF {
  cnf_nvars : nat;
  cnf_terms : list (nat * bool);
  cnf_bins  : list (nat * (nat * nat))
}.

Definition build_cnf_from_bin (B : NatCFG) : CNFGrammar :=
  let vs := seq 0 (ncfg_nvars B) in
  mkCNF (ncfg_nvars B)
    (flat_map (fun v =>
      flat_map (fun u =>
        flat_map (fun p =>
          if Nat.eqb (fst p) u then
            match snd p with [T b] => [(v, b)] | _ => [] end
          else []) (ncfg_rules B))
        (unit_reach B v)) vs)
    (flat_map (fun v =>
      flat_map (fun u =>
        flat_map (fun p =>
          if Nat.eqb (fst p) u then
            match snd p with [NT b1; NT b2] => [(v, (b1, b2))] | _ => [] end
          else []) (ncfg_rules B))
        (unit_reach B v)) vs).

Inductive PTree (C : CNFGrammar) : Type :=
  | PT_Leaf : nat -> bool -> PTree C
  | PT_Node : nat -> PTree C -> PTree C -> PTree C.
Arguments PT_Leaf {C} _ _.
Arguments PT_Node {C} _ _ _.

Definition pt_root {C} (t : PTree C) : nat :=
  match t with
  | PT_Leaf a _ => a
  | PT_Node a _ _ => a
  end.

Fixpoint pt_yield {C} (t : PTree C) : list bool :=
  match t with
  | PT_Leaf _ b => [b]
  | PT_Node _ t1 t2 => pt_yield t1 ++ pt_yield t2
  end.

Fixpoint pt_height {C} (t : PTree C) : nat :=
  match t with
  | PT_Leaf _ _ => 1
  | PT_Node _ t1 t2 => S (Nat.max (pt_height t1) (pt_height t2))
  end.

Fixpoint pt_valid {C : CNFGrammar} (t : PTree C) : Prop :=
  match t with
  | PT_Leaf a b => a < cnf_nvars C /\ In (a, b) (cnf_terms C)
  | PT_Node a t1 t2 =>
      a < cnf_nvars C /\
      In (a, (pt_root t1, pt_root t2)) (cnf_bins C) /\
      pt_valid t1 /\ pt_valid t2
  end.

Lemma build_cnf_ptree_iff : forall B v w,
  ncfg_valid B ->
  no_mixed_terms B ->
  (forall u rhs, In (u, rhs) (ncfg_rules B) -> length rhs <= 2) ->
  v < ncfg_nvars B ->
  (gen (ncfg_to_grammar B) [@NT nat v] w <->
   exists t : PTree (build_cnf_from_bin B),
     pt_valid t /\ pt_root t = v /\ pt_yield t = w).
Proof.
  intros B v w Hval Hnm Hle2 Hv.
  destruct Hval as [Hpos Hrules].
  set (C := build_cnf_from_bin B).
  assert (Hud_gen : forall a b u0,
    unit_derives B a b -> gen (ncfg_to_grammar B) [@NT nat b] u0 ->
    gen (ncfg_to_grammar B) [@NT nat a] u0).
  { intros a b u0 Hud. induction Hud as [x | x m q Hxm IH Hmq]; intro Hg; [exact Hg |].
    apply IH. exact (gen_nt (ncfg_to_grammar B) m [@NT nat q] u0 Hmq Hg). }
  split.
  - (* gen -> PTree *)
    assert (Hall : forall s u0, gen (ncfg_to_grammar B) s u0 ->
      forall a, s = [@NT nat a] -> a < ncfg_nvars B ->
      exists t : PTree C, pt_valid t /\ pt_root t = a /\ pt_yield t = u0).
    { intros s u0 H.
      (* Simultaneous induction on gen G s u0! *)
      assert (Hstrong :
        (forall a, s = [@NT nat a] -> a < ncfg_nvars B ->
           exists t : PTree C, pt_valid t /\ pt_root t = a /\ pt_yield t = u0) /\
        (forall b1 b2, s = [@NT nat b1; @NT nat b2] -> b1 < ncfg_nvars B -> b2 < ncfg_nvars B ->
           exists t1 t2 : PTree C, pt_valid t1 /\ pt_valid t2 /\
             pt_root t1 = b1 /\ pt_root t2 = b2 /\ u0 = pt_yield t1 ++ pt_yield t2)).
      { induction H as [| ch s1 w1 H1 [IH1a IH1b] | u rhs s1 u1 w1 Hr H1 [IH1a IH1b] H2 [IH2a IH2b]]; split.
        - intros a Ea; discriminate Ea.
        - intros b1 b2 Eb; discriminate Eb.
        - intros a Ea; discriminate Ea.
        - intros b1 b2 Eb; discriminate Eb.
        - intros a Ea Ha. injection Ea as <- ->.
          apply gen_nil_inv in H2. subst w1. rewrite app_nil_r.
          pose proof (Hle2 u rhs Hr) as Hlen2.
          destruct (Hrules u rhs Hr) as [Hu Hok].
          destruct (Hnm u rhs Hr) as [[tb ->] | [Hlen1 Hnts]].
          + (* rhs = [T tb] *)
            apply gen_char_inv in H1. destruct H1 as [z [-> Hz]].
            apply gen_nil_inv in Hz. subst z.
            exists (PT_Leaf u tb). repeat split; try reflexivity; [exact Hu |].
            unfold C, build_cnf_from_bin; simpl.
            apply in_flat_map. exists u. split; [apply in_seq; lia |].
            apply in_flat_map. exists u. split; [apply (proj2 (unit_reach_iff B u u (conj Hpos Hrules) Hu)), ud_refl |].
            apply in_flat_map. exists (u, [T tb]). split; [exact Hr | simpl; rewrite Nat.eqb_refl; left; reflexivity].
          + (* rhs consists of 1 or 2 NTs *)
            destruct rhs as [| s_1 [| s_2 [| s_3 rest]]]; simpl in Hlen1, Hlen2; try lia.
            * (* unit rule u -> [NT q] *)
              destruct (Hnts s_1 (or_introl eq_refl)) as [q ->].
              simpl in Hok; rewrite andb_true_r in Hok; apply Nat.ltb_lt in Hok.
              destruct (IH1a q eq_refl Hok) as [tq [Hvq [Erq Eyq]]].
              (* Prepend unit step u -> q at the root of tq! *)
              destruct tq as [rq b_leaf | rq tl tr]; simpl in Erq; subst rq.
              -- destruct Hvq as [Hq Hterm].
                 exists (PT_Leaf u b_leaf). repeat split; try reflexivity; [exact Hu | | exact Eyq].
                 unfold C, build_cnf_from_bin in Hterm |- *; simpl in Hterm |- *.
                 apply in_flat_map in Hterm. destruct Hterm as [q' [_ Hterm]].
                 apply in_flat_map in Hterm. destruct Hterm as [m [Hm Hterm]].
                 apply in_flat_map in Hterm. destruct Hterm as [[m0 r0] [Hr0 Hif]].
                 simpl in Hif. destruct (Nat.eqb_spec m0 m) as [-> | _]; [| destruct Hif].
                 destruct r0 as [| [tb | ?] [| ? ?]]; simpl in Hif; try contradiction.
                 destruct Hif as [Hif | []]. injection Hif as -> <-.
                 apply (proj1 (unit_reach_iff B q m (conj Hpos Hrules) Hok)) in Hm.
                 pose proof (unit_derives_prepend B u q m Hr Hm) as Hum.
                 apply in_flat_map. exists u. split; [apply in_seq; lia |].
                 apply in_flat_map. exists m. split; [apply (proj2 (unit_reach_iff B u m (conj Hpos Hrules) Hu)); exact Hum |].
                 apply in_flat_map. exists (m, [T tb]). split; [exact Hr0 | simpl; rewrite Nat.eqb_refl; left; reflexivity].
              -- destruct Hvq as [Hq [Hbin [Hvtl Hvtr]]].
                 exists (PT_Node u tl tr). repeat split; try reflexivity; [exact Hu | | exact Hvtl | exact Hvtr | exact Eyq].
                 unfold C, build_cnf_from_bin in Hbin |- *; simpl in Hbin |- *.
                 apply in_flat_map in Hbin. destruct Hbin as [q' [_ Hbin]].
                 apply in_flat_map in Hbin. destruct Hbin as [m [Hm Hbin]].
                 apply in_flat_map in Hbin. destruct Hbin as [[m0 r0] [Hr0 Hif]].
                 simpl in Hif. destruct (Nat.eqb_spec m0 m) as [-> | _]; [| destruct Hif].
                 destruct r0 as [| [| c1] [| [| c2] [| ? ?]]]; simpl in Hif; try contradiction.
                 destruct Hif as [Hif | []]. injection Hif as -> -> ->.
                 apply (proj1 (unit_reach_iff B q m (conj Hpos Hrules) Hok)) in Hm.
                 pose proof (unit_derives_prepend B u q m Hr Hm) as Hum.
                 apply in_flat_map. exists u. split; [apply in_seq; lia |].
                 apply in_flat_map. exists m. split; [apply (proj2 (unit_reach_iff B u m (conj Hpos Hrules) Hu)); exact Hum |].
                 apply in_flat_map. exists (m, [NT (pt_root tl); NT (pt_root tr)]).
                 split; [exact Hr0 | simpl; rewrite Nat.eqb_refl; left; reflexivity].
            * (* binary rule u -> [NT q1; NT q2] *)
              destruct (Hnts s_1 (or_introl eq_refl)) as [q1 ->].
              destruct (Hnts s_2 (or_intror (or_introl eq_refl))) as [q2 ->].
              simpl in Hok. apply andb_true_iff in Hok as [Hq1 Hok].
              apply andb_true_iff in Hok as [Hq2 _].
              apply Nat.ltb_lt in Hq1. apply Nat.ltb_lt in Hq2.
              destruct (IH1b q1 q2 eq_refl Hq1 Hq2) as [t1 [t2 [Hv1 [Hv2 [Er1 [Er2 ->]]]]]].
              exists (PT_Node u t1 t2). repeat split; try reflexivity; [exact Hu | | exact Hv1 | exact Hv2].
              unfold C, build_cnf_from_bin; simpl.
              apply in_flat_map. exists u. split; [apply in_seq; lia |].
              apply in_flat_map. exists u. split; [apply (proj2 (unit_reach_iff B u u (conj Hpos Hrules) Hu)), ud_refl |].
              apply in_flat_map. exists (u, [NT q1; NT q2]).
              split; [exact Hr | simpl; rewrite Nat.eqb_refl, <- Er1, <- Er2; left; reflexivity].
        - intros b1 b2 Eb Hb1 Hb2. injection Eb as <- ->.
          assert (Hu1 : exists t1 : PTree C, pt_valid t1 /\ pt_root t1 = u /\ pt_yield t1 = u1).
          { pose proof (gen_nt (ncfg_to_grammar B) u rhs u1 Hr H1) as Hgu.
            (* Use the first conjunct we just proved? Even simpler: derive t1 via IH2a-style? Wait:
               in g_rule u rhs [NT b2] u1 w1, IH2a ALREADY handles [NT b2] -> t2, and for u -> rhs -> u1,
               we can handle [NT u] by calling a separate lemma on single-NT after proving by induction,
               OR notice rhs is already handled by the exact same 3 cases! *)
            pose proof (Hle2 u rhs Hr) as Hlen2.
            destruct (Hrules u rhs Hr) as [Hu Hok].
            destruct (Hnm u rhs Hr) as [[tb ->] | [Hlen1 Hnts]].
            - apply gen_char_inv in H1. destruct H1 as [z [-> Hz]].
              apply gen_nil_inv in Hz. subst z.
              exists (PT_Leaf u tb). repeat split; try reflexivity; [exact Hu |].
              unfold C, build_cnf_from_bin; simpl.
              apply in_flat_map. exists u. split; [apply in_seq; lia |].
              apply in_flat_map. exists u. split; [apply (proj2 (unit_reach_iff B u u (conj Hpos Hrules) Hu)), ud_refl |].
              apply in_flat_map. exists (u, [T tb]). split; [exact Hr | simpl; rewrite Nat.eqb_refl; left; reflexivity].
            - destruct rhs as [| s_1 [| s_2 [| s_3 rest]]]; simpl in Hlen1, Hlen2; try lia.
              + destruct (Hnts s_1 (or_introl eq_refl)) as [q ->].
                simpl in Hok; rewrite andb_true_r in Hok; apply Nat.ltb_lt in Hok.
                destruct (IH1a q eq_refl Hok) as [tq [Hvq [Erq Eyq]]].
                destruct tq as [rq b_leaf | rq tl tr]; simpl in Erq; subst rq.
                * destruct Hvq as [Hq Hterm].
                  exists (PT_Leaf u b_leaf). repeat split; try reflexivity; [exact Hu | | exact Eyq].
                  unfold C, build_cnf_from_bin in Hterm |- *; simpl in Hterm |- *.
                  apply in_flat_map in Hterm. destruct Hterm as [q' [_ Hterm]].
                  apply in_flat_map in Hterm. destruct Hterm as [m [Hm Hterm]].
                  apply in_flat_map in Hterm. destruct Hterm as [[m0 r0] [Hr0 Hif]].
                  simpl in Hif. destruct (Nat.eqb_spec m0 m) as [-> | _]; [| destruct Hif].
                  destruct r0 as [| [tb | ?] [| ? ?]]; simpl in Hif; try contradiction.
                  destruct Hif as [Hif | []]. injection Hif as -> <-.
                  apply (proj1 (unit_reach_iff B q m (conj Hpos Hrules) Hok)) in Hm.
                  pose proof (unit_derives_prepend B u q m Hr Hm) as Hum.
                  apply in_flat_map. exists u. split; [apply in_seq; lia |].
                  apply in_flat_map. exists m. split; [apply (proj2 (unit_reach_iff B u m (conj Hpos Hrules) Hu)); exact Hum |].
                  apply in_flat_map. exists (m, [T tb]). split; [exact Hr0 | simpl; rewrite Nat.eqb_refl; left; reflexivity].
                * destruct Hvq as [Hq [Hbin [Hvtl Hvtr]]].
                  exists (PT_Node u tl tr). repeat split; try reflexivity; [exact Hu | | exact Hvtl | exact Hvtr | exact Eyq].
                  unfold C, build_cnf_from_bin in Hbin |- *; simpl in Hbin |- *.
                  apply in_flat_map in Hbin. destruct Hbin as [q' [_ Hbin]].
                  apply in_flat_map in Hbin. destruct Hbin as [m [Hm Hbin]].
                  apply in_flat_map in Hbin. destruct Hbin as [[m0 r0] [Hr0 Hif]].
                  simpl in Hif. destruct (Nat.eqb_spec m0 m) as [-> | _]; [| destruct Hif].
                  destruct r0 as [| [| c1] [| [| c2] [| ? ?]]]; simpl in Hif; try contradiction.
                  destruct Hif as [Hif | []]. injection Hif as -> -> ->.
                  apply (proj1 (unit_reach_iff B q m (conj Hpos Hrules) Hok)) in Hm.
                  pose proof (unit_derives_prepend B u q m Hr Hm) as Hum.
                  apply in_flat_map. exists u. split; [apply in_seq; lia |].
                  apply in_flat_map. exists m. split; [apply (proj2 (unit_reach_iff B u m (conj Hpos Hrules) Hu)); exact Hum |].
                  apply in_flat_map. exists (m, [NT (pt_root tl); NT (pt_root tr)]).
                  split; [exact Hr0 | simpl; rewrite Nat.eqb_refl; left; reflexivity].
              + destruct (Hnts s_1 (or_introl eq_refl)) as [q1 ->].
                destruct (Hnts s_2 (or_intror (or_introl eq_refl))) as [q2 ->].
                simpl in Hok. apply andb_true_iff in Hok as [Hq1 Hok].
                apply andb_true_iff in Hok as [Hq2 _].
                apply Nat.ltb_lt in Hq1. apply Nat.ltb_lt in Hq2.
                destruct (IH1b q1 q2 eq_refl Hq1 Hq2) as [t1 [t2 [Hv1 [Hv2 [Er1 [Er2 ->]]]]]].
                exists (PT_Node u t1 t2). repeat split; try reflexivity; [exact Hu | | exact Hv1 | exact Hv2].
                unfold C, build_cnf_from_bin; simpl.
                apply in_flat_map. exists u. split; [apply in_seq; lia |].
                apply in_flat_map. exists u. split; [apply (proj2 (unit_reach_iff B u u (conj Hpos Hrules) Hu)), ud_refl |].
                apply in_flat_map. exists (u, [NT q1; NT q2]).
                split; [exact Hr | simpl; rewrite Nat.eqb_refl, <- Er1, <- Er2; left; reflexivity]. }
          destruct Hu1 as [t1 [Hv1 [Er1 Ey1]]].
          destruct (IH2a b2 eq_refl Hb2) as [t2 [Hv2 [Er2 Ey2]]].
          exists t1, t2. subst u1 w1. auto 8. }
      exact (proj1 Hstrong). }
    intro Hg. exact (Hall [@NT nat v] w Hg v eq_refl Hv).
  - (* PTree -> gen *)
    intros [t [Hvt [Ert Eyt]]]. subst v w. clear Hv.
    induction t as [a b | a t1 IH1 t2 IH2]; simpl in *.
    + destruct Hvt as [Ha Hterm].
      unfold C, build_cnf_from_bin in Hterm; simpl in Hterm.
      apply in_flat_map in Hterm. destruct Hterm as [v' [_ Hterm]].
      apply in_flat_map in Hterm. destruct Hterm as [u [Hu Hterm]].
      apply in_flat_map in Hterm. destruct Hterm as [[u0 r0] [Hr0 Hif]].
      simpl in Hif. destruct (Nat.eqb_spec u0 u) as [-> | _]; [| destruct Hif].
      destruct r0 as [| [tb | ?] [| ? ?]]; simpl in Hif; try contradiction.
      destruct Hif as [Hif | []]. injection Hif as -> ->.
      apply (proj1 (unit_reach_iff B a u (conj Hpos Hrules) Ha)) in Hu.
      apply (Hud_gen a u [b] Hu).
      exact (gen_nt (ncfg_to_grammar B) u [T b] [b] Hr0 (g_char _ b [] [] (g_nil _))).
    + destruct Hvt as [Ha [Hbin [Hv1 Hv2]]].
      pose proof (IH1 Hv1) as Hg1.
      pose proof (IH2 Hv2) as Hg2.
      unfold C, build_cnf_from_bin in Hbin; simpl in Hbin.
      apply in_flat_map in Hbin. destruct Hbin as [v' [_ Hbin]].
      apply in_flat_map in Hbin. destruct Hbin as [u [Hu Hbin]].
      apply in_flat_map in Hbin. destruct Hbin as [[u0 r0] [Hr0 Hif]].
      simpl in Hif. destruct (Nat.eqb_spec u0 u) as [-> | _]; [| destruct Hif].
      destruct r0 as [| [| c1] [| [| c2] [| ? ?]]]; simpl in Hif; try contradiction.
      destruct Hif as [Hif | []]. injection Hif as -> -> ->.
      apply (proj1 (unit_reach_iff B a u (conj Hpos Hrules) Ha)) in Hu.
      apply (Hud_gen a u (pt_yield t1 ++ pt_yield t2) Hu).
      eapply gen_nt; [exact Hr0 |].
      change [NT (pt_root t1); NT (pt_root t2)] with ([NT (pt_root t1)] ++ [NT (pt_root t2)]).
      apply gen_app_iff. exists (pt_yield t1), (pt_yield t2). auto.
Qed.

(** ---- Parse Tree Height/Yield Bound & Context Extraction for Bar-Hillel ---- *)

Lemma ptree_yield_bounds : forall {C} (t : PTree C),
  1 <= pt_height t /\
  1 <= length (pt_yield t) /\
  length (pt_yield t) <= Nat.pow 2 (pt_height t - 1).
Proof.
  intros C t. induction t as [a b | a t1 [Hh1 [Hl1 Hu1]] t2 [Hh2 [Hl2 Hu2]]]; simpl.
  - repeat split; lia.
  - rewrite length_app.
    assert (Hpow_mono : forall x y, x <= y -> Nat.pow 2 x <= Nat.pow 2 y).
    { clear. intros x y Hle. induction Hle as [| y Hle IH]; [lia | simpl; lia]. }
    assert (Hmge : 1 <= Nat.max (pt_height t1) (pt_height t2) /\
                    pt_height t1 <= Nat.max (pt_height t1) (pt_height t2) /\
                    pt_height t2 <= Nat.max (pt_height t1) (pt_height t2)) by lia.
    set (m := Nat.max (pt_height t1) (pt_height t2)) in *.
    replace (m - 0) with m by lia.
    assert (Hm1 : pt_height t1 - 1 <= m - 1) by lia.
    assert (Hm2 : pt_height t2 - 1 <= m - 1) by lia.
    pose proof (Hpow_mono _ _ Hm1) as Hp1.
    pose proof (Hpow_mono _ _ Hm2) as Hp2.
    assert (H2m : Nat.pow 2 m = 2 * Nat.pow 2 (m - 1)).
    { destruct m as [| m']; [lia | simpl; replace (m' - 0) with m' by lia; lia]. }
    repeat split; lia.
Qed.

(** One-hole parse-tree context for pumping: *)
Inductive PTCtx (C : CNFGrammar) : Type :=
  | PTC_Hole : nat -> PTCtx C
  | PTC_L    : nat -> PTCtx C -> PTree C -> PTCtx C
  | PTC_R    : nat -> PTree C -> PTCtx C -> PTCtx C.
Arguments PTC_Hole {C} _.
Arguments PTC_L {C} _ _ _.
Arguments PTC_R {C} _ _ _.

Definition ctx_root {C} (K : PTCtx C) : nat :=
  match K with
  | PTC_Hole a => a
  | PTC_L a _ _ => a
  | PTC_R a _ _ => a
  end.

Fixpoint ctx_hole {C} (K : PTCtx C) : nat :=
  match K with
  | PTC_Hole a => a
  | PTC_L _ K1 _ => ctx_hole K1
  | PTC_R _ _ K2 => ctx_hole K2
  end.

Fixpoint ctx_plug {C} (K : PTCtx C) (t : PTree C) : PTree C :=
  match K with
  | PTC_Hole _ => t
  | PTC_L a K1 t2 => PT_Node a (ctx_plug K1 t) t2
  | PTC_R a t1 K2 => PT_Node a t1 (ctx_plug K2 t)
  end.

Fixpoint ctx_left {C} (K : PTCtx C) : list bool :=
  match K with
  | PTC_Hole _ => []
  | PTC_L _ K1 _ => ctx_left K1
  | PTC_R _ t1 K2 => pt_yield t1 ++ ctx_left K2
  end.

Fixpoint ctx_right {C} (K : PTCtx C) : list bool :=
  match K with
  | PTC_Hole _ => []
  | PTC_L _ K1 t2 => ctx_right K1 ++ pt_yield t2
  | PTC_R _ _ K2 => ctx_right K2
  end.

Fixpoint ctx_valid {C} (K : PTCtx C) : Prop :=
  match K with
  | PTC_Hole a => a < cnf_nvars C
  | PTC_L a K1 t2 =>
      a < cnf_nvars C /\
      In (a, (ctx_root K1, pt_root t2)) (cnf_bins C) /\
      ctx_valid K1 /\ pt_valid t2
  | PTC_R a t1 K2 =>
      a < cnf_nvars C /\
      In (a, (pt_root t1, ctx_root K2)) (cnf_bins C) /\
      pt_valid t1 /\ ctx_valid K2
  end.

Lemma ctx_plug_root : forall {C} (K : PTCtx C) (t : PTree C),
  pt_root t = ctx_hole K -> pt_root (ctx_plug K t) = ctx_root K.
Proof.
  intros C K t H. induction K; simpl in *; [exact H | reflexivity | reflexivity].
Qed.

Lemma ctx_plug_valid : forall {C} (K : PTCtx C) (t : PTree C),
  ctx_valid K -> pt_valid t -> pt_root t = ctx_hole K -> pt_valid (ctx_plug K t).
Proof.
  intros C K t HK Ht Hr.
  induction K as [a | a K1 IH t2 | a t1 K2 IH]; simpl in *.
  - exact Ht.
  - destruct HK as [Ha [Hbin [HK1 Ht2]]].
    rewrite (ctx_plug_root K1 t Hr). auto.
  - destruct HK as [Ha [Hbin [Ht1 HK2]]].
    rewrite (ctx_plug_root K2 t Hr). auto.
Qed.

Lemma ctx_plug_yield : forall {C} (K : PTCtx C) (t : PTree C),
  pt_yield (ctx_plug K t) = ctx_left K ++ pt_yield t ++ ctx_right K.
Proof.
  intros C K t. induction K as [a | a K1 IH t2 | a t1 K2 IH]; simpl.
  - rewrite app_nil_r. reflexivity.
  - rewrite IH, !app_assoc. reflexivity.
  - rewrite IH, !app_assoc. reflexivity.
Qed.

(** Spine decomposition along the tallest branch: *)
Lemma spine_cut_at_height : forall {C} (t : PTree C) (h : nat),
  pt_valid t ->
  1 <= h ->
  h <= pt_height t ->
  exists (K : PTCtx C) (sub : PTree C),
    t = ctx_plug K sub /\
    ctx_valid K /\
    pt_valid sub /\
    ctx_root K = pt_root t /\
    ctx_hole K = pt_root sub /\
    pt_height sub = h.
Proof.
  intros C t. induction t as [a b | a t1 IH1 t2 IH2]; intros h Hvt Hh1 Hhle; simpl in *.
  - assert (Eh : h = 1) by lia. subst h.
    exists (PTC_Hole a), (PT_Leaf a b).
    destruct Hvt as [Ha Ht]. repeat split; assumption.
  - destruct Hvt as [Ha [Hbin [Hv1 Hv2]]].
    destruct (Nat.eq_dec h (S (Nat.max (pt_height t1) (pt_height t2)))) as [Eh | Hneh].
    + exists (PTC_Hole a), (PT_Node a t1 t2).
      repeat split; try assumption; symmetry; exact Eh.
    + assert (Hle_max : h <= Nat.max (pt_height t1) (pt_height t2)) by lia.
      destruct (Nat.leb_spec (pt_height t2) (pt_height t1)) as [H1ge2 | H2gt1].
      * assert (Hh_t1 : h <= pt_height t1) by lia.
        destruct (IH1 h Hv1 Hh1 Hh_t1) as [K1 [sub [-> [HK1 [Hsub [ErK1 [EhK1 Ehsub]]]]]]].
        exists (PTC_L a K1 t2), sub.
        simpl. rewrite ErK1. repeat split; assumption.
      * assert (Hh_t2 : h <= pt_height t2) by lia.
        destruct (IH2 h Hv2 Hh1 Hh_t2) as [K2 [sub [-> [HK2 [Hsub [ErK2 [EhK2 Ehsub]]]]]]].
        exists (PTC_R a t1 K2), sub.
        simpl. rewrite ErK2. repeat split; assumption.
Qed.

Lemma ctx_nonempty_step_L : forall {C} a (K : PTCtx C) (t2 : PTree C),
  1 <= length (ctx_left (PTC_L a K t2) ++ ctx_right (PTC_L a K t2)).
Proof.
  intros C a K t2. simpl. rewrite !length_app.
  pose proof (proj1 (proj2 (ptree_yield_bounds t2))). lia.
Qed.

Lemma ctx_nonempty_step_R : forall {C} a (t1 : PTree C) (K : PTCtx C),
  1 <= length (ctx_left (PTC_R a t1 K) ++ ctx_right (PTC_R a t1 K)).
Proof.
  intros C a t1 K. simpl. rewrite !length_app.
  pose proof (proj1 (proj2 (ptree_yield_bounds t1))). lia.
Qed.

(** Direct repeated-root extraction along the tallest spine by pigeonhole: *)
Fixpoint spine_roots {C} (t : PTree C) : list nat :=
  match t with
  | PT_Leaf _ _ => []
  | PT_Node a t1 t2 =>
      a :: (if Nat.leb (pt_height t2) (pt_height t1) then spine_roots t1 else spine_roots t2)
  end.

Lemma spine_roots_len : forall {C} (t : PTree C),
  length (spine_roots t) = pt_height t - 1.
Proof.
  intros C t. induction t as [a b | a t1 IH1 t2 IH2]; simpl; [reflexivity |].
  replace (Nat.max (pt_height t1) (pt_height t2) - 0) with (Nat.max (pt_height t1) (pt_height t2)) by lia.
  pose proof (proj1 (ptree_yield_bounds t1)).
  pose proof (proj1 (ptree_yield_bounds t2)).
  destruct (Nat.leb_spec (pt_height t2) (pt_height t1)); [rewrite IH1 | rewrite IH2]; lia.
Qed.

Lemma nth_skipn_add : forall (l : list nat) i d,
  nth d (skipn i l) 0 = nth (i + d) l 0.
Proof.
  induction l as [| x rest IH]; intros [| i] d; simpl; try reflexivity.
  - destruct d; reflexivity.
  - apply IH.
Qed.

Lemma spine_nth_split : forall {C} (t : PTree C) (i : nat),
  pt_valid t ->
  i < pt_height t - 1 ->
  exists (K : PTCtx C) (sub : PTree C),
    t = ctx_plug K sub /\
    ctx_valid K /\
    pt_valid sub /\
    ctx_root K = pt_root t /\
    ctx_hole K = pt_root sub /\
    pt_root sub = nth i (spine_roots t) 0 /\
    spine_roots sub = skipn i (spine_roots t) /\
    pt_height sub = pt_height t - i /\
    (1 <= i -> 1 <= length (ctx_left K ++ ctx_right K)).
Proof.
  intros C t. induction t as [a b | a t1 IH1 t2 IH2]; intros i Hvt Hi; simpl in *; [lia |].
  replace (Nat.max (pt_height t1) (pt_height t2) - 0) with (Nat.max (pt_height t1) (pt_height t2)) in Hi by lia.
  destruct Hvt as [Ha [Hbin [Hv1 Hv2]]].
  destruct i as [| i'].
  - exists (PTC_Hole a), (PT_Node a t1 t2).
    simpl. repeat split; try assumption; try lia.
  - destruct (Nat.leb_spec (pt_height t2) (pt_height t1)) as [H1ge2 | H2gt1].
    + assert (Hi' : i' < pt_height t1 - 1) by (pose proof (proj1 (ptree_yield_bounds t1)); lia).
      destruct (IH1 i' Hv1 Hi') as [K1 [sub [-> [HK1 [Hsub [ErK1 [EhK1 [Ersub [Esr [Ehsub _]]]]]]]]]].
      exists (PTC_L a K1 t2), sub. simpl. rewrite ErK1.
      repeat split; try assumption; [lia | intros _; exact (ctx_nonempty_step_L a K1 t2)].
    + assert (Hi' : i' < pt_height t2 - 1) by (pose proof (proj1 (ptree_yield_bounds t2)); lia).
      destruct (IH2 i' Hv2 Hi') as [K2 [sub [-> [HK2 [Hsub [ErK2 [EhK2 [Ersub [Esr [Ehsub _]]]]]]]]]].
      exists (PTC_R a t1 K2), sub. simpl. rewrite ErK2.
      repeat split; try assumption; [lia | intros _; exact (ctx_nonempty_step_R a t1 K2)].
Qed.

Lemma spine_roots_bounded : forall {C} (t : PTree C) x,
  pt_valid t -> In x (spine_roots t) -> x < cnf_nvars C.
Proof.
  intros C t. induction t as [a b | a t1 IH1 t2 IH2]; intros x Hvt Hx; simpl in *; [destruct Hx |].
  destruct Hvt as [Ha [_ [Hv1 Hv2]]].
  destruct Hx as [<- | Hx]; [exact Ha |].
  destruct (Nat.leb (pt_height t2) (pt_height t1)); [exact (IH1 x Hv1 Hx) | exact (IH2 x Hv2 Hx)].
Qed.

Lemma list_pigeonhole_nat : forall (m : nat) (l : list nat),
  m < length l ->
  (forall x, In x l -> x < m) ->
  exists i j, i < j /\ j < length l /\ nth i l 0 = nth j l 0.
Proof.
  intros m l Hlen Hb.
  assert (Hnnd : ~ NoDup l).
  { intro Hnd.
    assert (Hinc : incl l (seq 0 m)) by (intros x Hx; apply in_seq; pose proof (Hb x Hx); lia).
    pose proof (NoDup_incl_length Hnd Hinc) as Hle. rewrite length_seq in Hle. lia. }
  clear Hlen Hb m.
  induction l as [| x rest IH].
  - exfalso. apply Hnnd. constructor.
  - destruct (in_dec Nat.eq_dec x rest) as [Hin | Hnin].
    + pose proof (find_index_lt Nat.eq_dec rest x Hin) as Hlt.
      pose proof (nth_find_index Nat.eq_dec rest 0 x Hin) as Hnth.
      exists 0, (S (find_index Nat.eq_dec rest x)).
      simpl. split; [lia | split; [lia | symmetry; exact Hnth]].
    + assert (Hnnd' : ~ NoDup rest) by (intro H; apply Hnnd; constructor; assumption).
      destruct (IH Hnnd') as [i [j [Hij [Hj Heq]]]].
      exists (S i), (S j). simpl. repeat split; try lia; exact Heq.
Qed.

Fixpoint ctx_iter {C} (K : PTCtx C) (n : nat) (base : PTree C) : PTree C :=
  match n with
  | O => base
  | S n' => ctx_plug K (ctx_iter K n' base)
  end.

Lemma ctx_iter_spec : forall {C} (K : PTCtx C) (base : PTree C) (n : nat),
  ctx_valid K ->
  pt_valid base ->
  ctx_root K = ctx_hole K ->
  pt_root base = ctx_hole K ->
  pt_valid (ctx_iter K n base) /\
  pt_root (ctx_iter K n base) = ctx_hole K /\
  pt_yield (ctx_iter K n base) =
    repeat_word (ctx_left K) n ++ pt_yield base ++ repeat_word (ctx_right K) n.
Proof.
  intros C K base n HK Hbase Eloop Ebase.
  induction n as [| n [IHv [IHr IHy]]]; simpl.
  - rewrite app_nil_r. auto.
  - split; [exact (ctx_plug_valid K _ HK IHv IHr) |].
    split; [rewrite (ctx_plug_root K _ IHr); exact Eloop |].
    rewrite ctx_plug_yield, IHy.
    assert (Hrr : forall (w : list bool) m, repeat_word w m ++ w = w ++ repeat_word w m).
    { clear. intros w m. induction m as [| m IH]; simpl.
      - rewrite app_nil_r. reflexivity.
      - rewrite <- app_assoc, IH. reflexivity. }
    rewrite <- (Hrr (ctx_right K) n), !app_assoc. reflexivity.
Qed.

(** ★ BAR-HILLEL PUMPING LEMMA FOR DISCRETE CONTEXT-FREE LANGUAGES: *)
Theorem cfl_pumping_lemma : forall L,
  fin_context_free L ->
  exists p : nat, 1 <= p /\
    forall w, L w -> p <= length w ->
      exists u v x y z,
        w = u ++ v ++ x ++ y ++ z /\
        1 <= length (v ++ y) /\
        length (v ++ x ++ y) <= p /\
        forall i, L (u ++ repeat_word v i ++ x ++ repeat_word y i ++ z).
Proof.
  intros L [G [eqd Hlang]].
  set (N0 := grammar_to_ncfg G eqd).
  pose proof (grammar_to_ncfg_valid G eqd) as Hv0.
  set (N1 := eps_elim_ncfg N0).
  destruct (eps_elim_valid_nonempty N0 Hv0) as [Hv1 Hne1].
  set (N2 := lift_terms_ncfg N1).
  destruct (lift_terms_valid N1 Hv1 Hne1) as [Hv2 Hnm2].
  set (B := binarize_all_ncfg N2).
  destruct (binarize_all_ncfg_spec N2 Hv2 Hnm2) as [HvB [HnmB [Hle2B HeqB]]].
  set (C := build_cnf_from_bin B).
  set (V := cnf_nvars C).
  set (p := Nat.pow 2 (S V)).
  exists p.
  assert (Hp1 : 1 <= p) by (unfold p; apply pow2_pos).
  split; [exact Hp1 |].
  intros w HLw Hplen.
  assert (Hwne : w <> []) by (intro Ew; subst w; simpl in Hplen; lia).
  assert (HLB : forall u, L u -> u <> [] ->
    exists t : PTree C, pt_valid t /\ pt_root t = 0 /\ pt_yield t = u).
  { intros u HLu Hune.
    apply Hlang in HLu.
    apply (proj2 (grammar_to_ncfg_spec G eqd u)) in HLu.
    apply (proj2 (eps_elim_spec N0 u Hv0 Hune)) in HLu.
    apply (proj2 (lift_terms_spec N1 u Hv1 Hne1)) in HLu.
    apply (proj2 (HeqB u)) in HLu.
    pose proof (proj1 HvB) as HposB.
    exact (proj1 (build_cnf_ptree_iff B 0 u HvB HnmB Hle2B HposB) HLu). }
  assert (HBL : forall t : PTree C, pt_valid t -> pt_root t = 0 -> L (pt_yield t)).
  { intros t Hvt Ert.
    pose proof (proj1 (proj2 (ptree_yield_bounds t))) as Hylen.
    assert (Hyne : pt_yield t <> []) by (destruct (pt_yield t); simpl in Hylen; [lia | discriminate]).
    pose proof (proj1 HvB) as HposB.
    assert (HgB : language (ncfg_to_grammar B) (pt_yield t)).
    { unfold language; simpl.
      apply (proj2 (build_cnf_ptree_iff B 0 (pt_yield t) HvB HnmB Hle2B HposB)).
      exists t. auto. }
    apply (proj1 (HeqB _)) in HgB.
    apply (proj1 (lift_terms_spec N1 _ Hv1 Hne1)) in HgB.
    apply (proj1 (eps_elim_spec N0 _ Hv0 Hyne)) in HgB.
    apply (proj1 (grammar_to_ncfg_spec G eqd _)) in HgB.
    apply Hlang. exact HgB. }
  destruct (HLB w HLw Hwne) as [t [Hvt [Ert Eyt]]].
  (* Height of t must be >= V + 2 because length w >= 2^(V+1): *)
  assert (Hht : S (S V) <= pt_height t).
  { destruct (ptree_yield_bounds t) as [Hh1 [_ Hpow]].
    rewrite Eyt in Hpow.
    destruct (Nat.lt_ge_cases (pt_height t) (S (S V))) as [Hlt | Hge]; [| exact Hge].
    assert (HleV : pt_height t - 1 <= V) by lia.
    assert (Hpm : forall a b, a <= b -> Nat.pow 2 a <= Nat.pow 2 b).
    { intros a b H. induction H; [lia | simpl; lia]. }
    pose proof (Hpm _ _ HleV) as H2.
    pose proof (pow2_pos V) as HpV.
    unfold p in Hplen. simpl in Hplen. lia. }
  (* Cut off a bottom subtree `sub` of exact height V + 2 along the tallest spine: *)
  destruct (spine_cut_at_height t (S (S V)) Hvt ltac:(lia) Hht)
    as [K_out [sub [Et [HK_out [Hsub [ErK_out [EhK_out Ehsub]]]]]]].
  (* Inside `sub`, `spine_roots sub` has length (V + 2) - 1 = V + 1 > V: *)
  assert (Hlen_sr : V < length (spine_roots sub)).
  { rewrite spine_roots_len, Ehsub. lia. }
  destruct (list_pigeonhole_nat V (spine_roots sub) Hlen_sr
              (fun x Hx => spine_roots_bounded sub x Hsub Hx))
    as [i [j [Hij [Hj Heq_ij]]]].
  rewrite spine_roots_len in Hj.
  assert (Hi_lt : i < pt_height sub - 1) by lia.
  destruct (spine_nth_split sub i Hsub Hi_lt)
    as [K_up [t_up [Esub [HK_up [Ht_up [ErK_up [EhK_up [Ert_up [Esr_up [Eht_up _]]]]]]]]]].
  assert (Hji_lt : j - i < pt_height t_up - 1) by lia.
  destruct (spine_nth_split t_up (j - i) Ht_up Hji_lt)
    as [K_mid [t_low [Et_up [HK_mid [Ht_low [ErK_mid [EhK_mid [Ert_low [_ [_ Hnonemp_mid]]]]]]]]]].
  assert (Eroot_match : pt_root t_up = pt_root t_low).
  { rewrite Ert_up, Ert_low, Esr_up, nth_skipn_add.
    replace (i + (j - i)) with j by lia. exact Heq_ij. }
  exists (ctx_left K_out ++ ctx_left K_up),
         (ctx_left K_mid),
         (pt_yield t_low),
         (ctx_right K_mid),
         (ctx_right K_up ++ ctx_right K_out).
  split.
  - rewrite <- Eyt, Et, Esub, Et_up, !ctx_plug_yield.
    rewrite !app_assoc. reflexivity.
  - split.
    + apply Hnonemp_mid. lia.
    + split.
      * assert (Ey_up : pt_yield t_up = ctx_left K_mid ++ pt_yield t_low ++ ctx_right K_mid).
        { rewrite Et_up at 1. apply ctx_plug_yield. }
        rewrite <- Ey_up.
        assert (Hle_sub : length (pt_yield t_up) <= length (pt_yield sub)).
        { rewrite Esub, ctx_plug_yield, !length_app. lia. }
        pose proof (proj2 (proj2 (ptree_yield_bounds sub))) as Hpow_sub.
        rewrite Ehsub in Hpow_sub.
        replace (S (S V) - 1) with (S V) in Hpow_sub by lia.
        unfold p. lia.
      * intro n.
        assert (Eloop : ctx_root K_mid = ctx_hole K_mid).
        { rewrite ErK_mid, EhK_mid. exact Eroot_match. }
        assert (Ebase : pt_root t_low = ctx_hole K_mid) by (symmetry; exact EhK_mid).
        destruct (ctx_iter_spec K_mid t_low n HK_mid Ht_low Eloop Ebase)
          as [Hv_it [Er_it Ey_it]].
        assert (Eh_up_it : pt_root (ctx_iter K_mid n t_low) = ctx_hole K_up).
        { rewrite Er_it, EhK_mid, EhK_up. symmetry; exact Eroot_match. }
        pose proof (ctx_plug_valid K_up _ HK_up Hv_it Eh_up_it) as Hv_mid2.
        pose proof (ctx_plug_root K_up _ Eh_up_it) as Er_mid2.
        assert (Eh_out_it : pt_root (ctx_plug K_up (ctx_iter K_mid n t_low)) = ctx_hole K_out).
        { rewrite Er_mid2, ErK_up, EhK_out. reflexivity. }
        pose proof (ctx_plug_valid K_out _ HK_out Hv_mid2 Eh_out_it) as Hv_all.
        pose proof (ctx_plug_root K_out _ Eh_out_it) as Er_all.
        rewrite ErK_out, Ert in Er_all.
        pose proof (HBL _ Hv_all Er_all) as HL_all.
        rewrite !ctx_plug_yield, Ey_it in HL_all.
        replace ((ctx_left K_out ++ ctx_left K_up) ++
                 repeat_word (ctx_left K_mid) n ++
                 pt_yield t_low ++
                 repeat_word (ctx_right K_mid) n ++
                 ctx_right K_up ++ ctx_right K_out)
          with (ctx_left K_out ++
                (ctx_left K_up ++
                 (repeat_word (ctx_left K_mid) n ++ pt_yield t_low ++ repeat_word (ctx_right K_mid) n) ++
                 ctx_right K_up) ++
                ctx_right K_out)
          by (rewrite !app_assoc; reflexivity).
        exact HL_all.
Qed.

(* ========================================================================= *)
(* 4. Noncontracting Context-Sensitive Grammars & CFL ⊊ CSG                  *)
(* ========================================================================= *)

Record CSGrammar := mkCSG {
  csg_nvars     : nat;
  csg_allow_eps : bool;
  csg_rules     : list (list (sym nat) * list (sym nat))
}.

Definition csg_valid (G : CSGrammar) : Prop :=
  1 <= csg_nvars G /\
  forall lhs rhs, In (lhs, rhs) (csg_rules G) ->
    1 <= length lhs /\
    length lhs <= length rhs /\
    forallb (sym_ok (csg_nvars G)) lhs = true /\
    forallb (sym_ok (csg_nvars G)) rhs = true.

Inductive csg_step (G : CSGrammar) : list (sym nat) -> list (sym nat) -> Prop :=
  | csgs_rule : forall pre lhs rhs post,
      In (lhs, rhs) (csg_rules G) ->
      csg_step G (pre ++ lhs ++ post) (pre ++ rhs ++ post).

Inductive csg_derives (G : CSGrammar) : list (sym nat) -> list (sym nat) -> Prop :=
  | csgd_refl : forall s, csg_derives G s s
  | csgd_step : forall s1 s2 s3, csg_step G s1 s2 -> csg_derives G s2 s3 -> csg_derives G s1 s3.

Definition csg_language (G : CSGrammar) (w : list bool) : Prop :=
  match w with
  | [] => csg_allow_eps G = true
  | _ :: _ => csg_derives G [@NT nat 0] (map (@T nat) w)
  end.

Definition context_sensitive (L : list bool -> Prop) : Prop :=
  exists G : CSGrammar, csg_valid G /\ forall w, csg_language G w <-> L w.

Lemma csg_derives_trans : forall G s1 s2 s3,
  csg_derives G s1 s2 -> csg_derives G s2 s3 -> csg_derives G s1 s3.
Proof.
  intros G s1 s2 s3 H12 H23. induction H12 as [s | a b c Hab _ IH]; [exact H23 |].
  exact (csgd_step G a b s3 Hab (IH H23)).
Qed.

Lemma csg_derives_cong : forall G pre post s1 s2,
  csg_derives G s1 s2 -> csg_derives G (pre ++ s1 ++ post) (pre ++ s2 ++ post).
Proof.
  intros G pre post s1 s2 H. induction H as [s | a b c Hab _ IH]; [apply csgd_refl |].
  inversion Hab as [p0 lhs rhs q0 Hr]; subst.
  eapply csgd_step; [| exact IH].
  replace (pre ++ (p0 ++ lhs ++ q0) ++ post) with ((pre ++ p0) ++ lhs ++ (q0 ++ post))
    by (rewrite !app_assoc; reflexivity).
  replace (pre ++ (p0 ++ rhs ++ q0) ++ post) with ((pre ++ p0) ++ rhs ++ (q0 ++ post))
    by (rewrite !app_assoc; reflexivity).
  exact (csgs_rule G (pre ++ p0) lhs rhs (q0 ++ post) Hr).
Qed.

Lemma csg_step_monotone : forall G s1 s2,
  csg_valid G ->
  csg_step G s1 s2 ->
  length s1 <= length s2 /\
  (forallb (sym_ok (csg_nvars G)) s1 = true -> forallb (sym_ok (csg_nvars G)) s2 = true).
Proof.
  intros G s1 s2 [_ Hrules] Hst.
  inversion Hst as [pre lhs rhs post Hr]; subst.
  destruct (Hrules lhs rhs Hr) as [_ [Hlen [Hok_l Hok_r]]].
  split.
  - rewrite !length_app. lia.
  - intro Hok1. rewrite !forallb_app in Hok1 |- *.
    apply andb_true_iff in Hok1 as [Hp Hlq].
    apply andb_true_iff in Hlq as [_ Hq].
    rewrite Hp, Hok_r, Hq. reflexivity.
Qed.

Lemma csg_derives_monotone : forall G s1 s2,
  csg_valid G ->
  csg_derives G s1 s2 ->
  length s1 <= length s2 /\
  (forallb (sym_ok (csg_nvars G)) s1 = true -> forallb (sym_ok (csg_nvars G)) s2 = true).
Proof.
  intros G s1 s2 Hval H. induction H as [s | a b c Hab _ [IHl IHo]].
  - split; [lia | intro H; exact H].
  - destruct (csg_step_monotone G a b Hval Hab) as [Hl1 Ho1].
    split; [lia | intro Ha; exact (IHo (Ho1 Ha))].
Qed.

(** ---- Inclusion: fin_context_free ⊆ context_sensitive ---- *)
Theorem fin_context_free_is_context_sensitive : forall L,
  fin_context_free L -> context_sensitive L.
Proof.
  intros L [G [eqd Hlang]].
  set (N0 := grammar_to_ncfg G eqd).
  pose proof (grammar_to_ncfg_valid G eqd) as Hv0.
  set (nulls := compute_nullables N0).
  set (N1 := eps_elim_ncfg N0).
  destruct (eps_elim_valid_nonempty N0 Hv0) as [[Hpos1 Hrules1] Hne1].
  set (C := mkCSG (ncfg_nvars N1)
                  (in_bool Nat.eq_dec 0 nulls)
                  (map (fun p => ([@NT nat (fst p)], snd p)) (ncfg_rules N1))).
  assert (HvalC : csg_valid C).
  { split; [exact Hpos1 |].
    intros lhs rhs Hr; simpl in Hr. apply in_map_iff in Hr.
    destruct Hr as [[v r0] [Heq Hr0]]. injection Heq as <- <-; simpl.
    destruct (Hrules1 v r0 Hr0) as [Hv Hok].
    pose proof (Hne1 v r0 Hr0) as Hlen.
    repeat split; try lia; [simpl; rewrite andb_true_r; apply Nat.ltb_lt; exact Hv | exact Hok]. }
  exists C. split; [exact HvalC |].
  intro w. destruct w as [| b w'].
  - unfold csg_language; simpl.
    rewrite (in_bool_iff Nat.eq_dec).
    unfold nulls. rewrite (compute_nullables_iff N0 Hv0 0).
    change (gen (ncfg_to_grammar N0) [@NT nat 0] []) with (language (ncfg_to_grammar N0) []).
    unfold N0. rewrite (grammar_to_ncfg_spec G eqd []). apply Hlang.
  - set (w := b :: w').
    assert (Hwne : w <> []) by discriminate.
    unfold csg_language; fold w.
    rewrite <- (Hlang w), <- (grammar_to_ncfg_spec G eqd w). fold N0.
    rewrite <- (eps_elim_spec N0 w Hv0 Hwne). fold N1.
    unfold language; simpl.
    split.
    + (* csg_derives C [NT 0] (map T w) -> gen (ncfg_to_grammar N1) [NT 0] w *)
      assert (Hmap_gen : forall u, gen (ncfg_to_grammar N1) (map (@T nat) u) u).
      { induction u as [| c u' IH]; simpl; [exact (g_nil _) | exact (g_char _ _ _ _ IH)]. }
      assert (Hstep_bwd : forall s1 s2 u,
        csg_step C s1 s2 ->
        gen (ncfg_to_grammar N1) s2 u ->
        gen (ncfg_to_grammar N1) s1 u).
      { intros s1 s2 u Hst Hg2.
        inversion Hst as [pre lhs rhs post Hr]; subst.
        simpl in Hr. apply in_map_iff in Hr.
        destruct Hr as [[v r0] [Heq Hr0]]. injection Heq as <- <-; simpl in *.
        apply gen_app_iff in Hg2. destruct Hg2 as [u_pre [u_rest [-> [Hg_pre Hg_rest]]]].
        apply gen_app_iff in Hg_rest. destruct Hg_rest as [u_r [u_post [-> [Hg_r Hg_post]]]].
        apply gen_app_iff. exists u_pre, (u_r ++ u_post). split; [reflexivity | split; [exact Hg_pre |]].
        exact (g_rule (ncfg_to_grammar N1) v r0 post u_r u_post Hr0 Hg_r Hg_post). }
      intro Hder.
      assert (Hwalk : forall sa sb, csg_derives C sa sb -> gen (ncfg_to_grammar N1) sb w -> gen (ncfg_to_grammar N1) sa w).
      { intros sa sb H. induction H as [s | s1 s2 s3 Hst _ IH]; intro Hb; [exact Hb | exact (Hstep_bwd s1 s2 w Hst (IH Hb))]. }
      exact (Hwalk _ _ Hder (Hmap_gen w)).
    + (* gen (ncfg_to_grammar N1) s u -> csg_derives C s (map T u) *)
      assert (Hfwd : forall (s : list (sym nat)) u,
        gen (ncfg_to_grammar N1) s u -> csg_derives C s (map (@T nat) u)).
      { intros s u H. induction H as [| ch s0 w0 _ IH | v rhs s0 u0 w0 Hr _ IH1 _ IH2]; simpl.
        - apply csgd_refl.
        - pose proof (csg_derives_cong C [@T nat ch] [] s0 (map (@T nat) w0) IH) as Hc.
          simpl in Hc. rewrite !app_nil_r in Hc. exact Hc.
        - rewrite map_app.
          assert (HrC : In ([@NT nat v], rhs) (csg_rules C)).
          { simpl. apply in_map_iff. exists (v, rhs). auto. }
          eapply csgd_step.
          + change (@NT nat v :: s0) with ([] ++ [@NT nat v] ++ s0).
            exact (csgs_rule C [] [@NT nat v] rhs s0 HrC).
          + simpl. apply csg_derives_trans with (s2 := map (@T nat) u0 ++ s0).
            * replace (rhs ++ s0) with ([] ++ rhs ++ s0) by reflexivity.
              replace (map (@T nat) u0 ++ s0) with ([] ++ map (@T nat) u0 ++ s0) by reflexivity.
              exact (csg_derives_cong C [] s0 rhs (map (@T nat) u0) IH1).
            * replace (map (@T nat) u0 ++ s0) with (map (@T nat) u0 ++ s0 ++ []) by (rewrite app_nil_r; reflexivity).
              replace (map (@T nat) u0 ++ map (@T nat) w0) with (map (@T nat) u0 ++ map (@T nat) w0 ++ []) by (rewrite app_nil_r; reflexivity).
              exact (csg_derives_cong C (map (@T nat) u0) [] s0 (map (@T nat) w0) IH2). }
      apply Hfwd.
Qed.

(** ---- Decidability of CSG membership (ElementDrawn) via fin_closure ---- *)
Lemma sym_nat_eq_dec : forall x y : sym nat, {x = y} + {x <> y}.
Proof.
  intros [b1 | v1] [b2 | v2];
    [destruct (bool_dec b1 b2); [left; congruence | right; congruence]
    | right; discriminate
    | right; discriminate
    | destruct (Nat.eq_dec v1 v2); [left; congruence | right; congruence]].
Qed.

Definition str_eq_dec : forall x y : list (sym nat), {x = y} + {x <> y} :=
  list_eq_dec sym_nat_eq_dec.

Definition sym_univ (V : nat) : list (sym nat) :=
  T false :: T true :: map (@NT nat) (seq 0 V).

Lemma sym_univ_iff : forall V x,
  In x (sym_univ V) <-> sym_ok V x = true.
Proof.
  intros V [b | v]; unfold sym_univ; simpl.
  - destruct b; split; intro; auto.
  - split.
    + intros [E | [E | H]]; try discriminate.
      apply in_map_iff in H. destruct H as [u [Eu Hseq]]. injection Eu as <-.
      apply in_seq in Hseq. apply Nat.ltb_lt. lia.
    + intro H. apply Nat.ltb_lt in H. right; right.
      apply in_map_iff. exists v. split; [reflexivity | apply in_seq; lia].
Qed.

Fixpoint all_strs_exact (U : list (sym nat)) (k : nat) : list (list (sym nat)) :=
  match k with
  | O => [[]]
  | S k' =>
      let prev := all_strs_exact U k' in
      flat_map (fun x => map (cons x) prev) U
  end.

Lemma all_strs_exact_iff : forall V k s,
  In s (all_strs_exact (sym_univ V) k) <->
  (length s = k /\ forallb (sym_ok V) s = true).
Proof.
  intros V k. induction k as [| k IH]; intro s; cbn [all_strs_exact].
  - destruct s; simpl; split; intro H;
      [split; reflexivity | left; reflexivity | destruct H as [H | []]; discriminate | destruct H; lia].
  - rewrite in_flat_map. split.
    + intros [x [Hx Hmap]]. apply in_map_iff in Hmap.
      destruct Hmap as [s0 [<- Hs0]]. apply IH in Hs0 as [Hlen Hok].
      apply sym_univ_iff in Hx. simpl. rewrite Hx, Hok. split; [lia | reflexivity].
    + intros [Hlen Hok]. destruct s as [| x s0]; [simpl in Hlen; lia |].
      simpl in Hlen, Hok. apply andb_true_iff in Hok as [Hx Hok0].
      exists x. split; [apply sym_univ_iff; exact Hx |].
      apply in_map_iff. exists s0. split; [reflexivity | apply IH; split; [lia | exact Hok0]].
Qed.

Fixpoint all_strs_le (U : list (sym nat)) (m : nat) : list (list (sym nat)) :=
  match m with
  | O => [[]]
  | S m' => all_strs_exact U (S m') ++ all_strs_le U m'
  end.

Lemma all_strs_le_iff : forall V m s,
  In s (all_strs_le (sym_univ V) m) <->
  (length s <= m /\ forallb (sym_ok V) s = true).
Proof.
  intros V m. induction m as [| m IH]; intro s; cbn [all_strs_le].
  - destruct s; simpl; split; intro H;
      [split; reflexivity | left; reflexivity | destruct H as [H | []]; discriminate | destruct H; lia].
  - rewrite in_app_iff, all_strs_exact_iff, IH.
    split; [intros [[H1 H2] | [H1 H2]]; split; try lia; assumption
           | intros [H1 H2]; destruct (Nat.eq_dec (length s) (S m)); [left | right]; split; try lia; exact H2].
Qed.

Fixpoint splits_of {X : Type} (l : list X) : list (list X * list X) :=
  ([], l) ::
  match l with
  | [] => []
  | x :: xs => map (fun p => (x :: fst p, snd p)) (splits_of xs)
  end.

Lemma splits_of_iff : forall {X : Type} (l a b : list X),
  In (a, b) (splits_of l) <-> l = a ++ b.
Proof.
  intros X l. induction l as [| x xs IH]; intros a b; simpl.
  - split.
    + intros [E | []]. injection E as <- <-. reflexivity.
    + intro H. symmetry in H. apply app_eq_nil in H as [-> ->]. left; reflexivity.
  - split.
    + intros [E | Hmap].
      * injection E as <- <-. reflexivity.
      * apply in_map_iff in Hmap. destruct Hmap as [[a0 b0] [E Hab]].
        simpl in E. injection E as <- <-. simpl. f_equal. apply IH. exact Hab.
    + destruct a as [| y a0]; simpl; intro H.
      * subst b. left; reflexivity.
      * injection H as -> Hxs. right. apply in_map_iff.
        exists (a0, b). split; [reflexivity | apply IH; exact Hxs].
Qed.

Fixpoint strip_prefix_sym (pre s : list (sym nat)) : option (list (sym nat)) :=
  match pre with
  | [] => Some s
  | x :: pre' =>
      match s with
      | [] => None
      | y :: s' =>
          if sym_nat_eq_dec x y then strip_prefix_sym pre' s' else None
      end
  end.

Lemma strip_prefix_sym_iff : forall pre s post,
  strip_prefix_sym pre s = Some post <-> s = pre ++ post.
Proof.
  induction pre as [| x pre' IH]; intros s post; simpl.
  - split; [intro H; injection H as <-; reflexivity | intros ->; reflexivity].
  - destruct s as [| y s']; simpl.
    + split; discriminate.
    + destruct (sym_nat_eq_dec x y) as [<- | Hne].
      * rewrite IH. split; [intros ->; reflexivity | intro H; injection H as H; exact H].
      * split; [discriminate | intro H; injection H as E _; exfalso; exact (Hne (eq_sym E))].
Qed.

Definition csg_step_bounded_list (G : CSGrammar) (maxL : nat) (s : list (sym nat))
  : list (list (sym nat)) :=
  flat_map (fun sp : list (sym nat) * list (sym nat) =>
    let (pre, suf) := sp in
    flat_map (fun rl : list (sym nat) * list (sym nat) =>
      let (lhs, rhs) := rl in
      match strip_prefix_sym lhs suf with
      | Some post =>
          let cand := pre ++ rhs ++ post in
          if Nat.leb (length cand) maxL then [cand] else []
      | None => []
      end) (csg_rules G))
    (splits_of s).

Lemma csg_step_bounded_list_iff : forall G maxL s s',
  In s' (csg_step_bounded_list G maxL s) <->
  (csg_step G s s' /\ length s' <= maxL).
Proof.
  intros G maxL s s'. unfold csg_step_bounded_list. rewrite in_flat_map. split.
  - intros [[pre suf] [Hsp Hrl]].
    apply splits_of_iff in Hsp.
    apply in_flat_map in Hrl. destruct Hrl as [[lhs rhs] [Hr Hst]].
    destruct (strip_prefix_sym lhs suf) as [post |] eqn:Estr; [| destruct Hst].
    apply strip_prefix_sym_iff in Estr.
    destruct (Nat.leb_spec (length (pre ++ rhs ++ post)) maxL) as [Hle | _]; [| destruct Hst].
    destruct Hst as [<- | []].
    subst s suf. split; [exact (csgs_rule G pre lhs rhs post Hr) | exact Hle].
  - intros [Hst Hle].
    inversion Hst as [pre lhs rhs post Hr]; subst.
    exists (pre, lhs ++ post). split; [apply splits_of_iff; reflexivity |].
    apply in_flat_map. exists (lhs, rhs). split; [exact Hr |].
    assert (Estr : strip_prefix_sym lhs (lhs ++ post) = Some post)
      by (apply strip_prefix_sym_iff; reflexivity).
    rewrite Estr.
    destruct (Nat.leb_spec (length (pre ++ rhs ++ post)) maxL); [left; reflexivity | lia].
Qed.

Definition csg_reach_bounded (G : CSGrammar) (maxL : nat) : list (list (sym nat)) :=
  fin_closure str_eq_dec
    (all_strs_le (sym_univ (csg_nvars G)) maxL)
    (flat_map (csg_step_bounded_list G maxL))
    [[@NT nat 0]].

Lemma csg_reach_bounded_iff : forall G maxL target,
  csg_valid G ->
  1 <= maxL ->
  length target <= maxL ->
  (In target (csg_reach_bounded G maxL) <-> csg_derives G [@NT nat 0] target).
Proof.
  intros G maxL target Hval Hmax1 Htar.
  destruct Hval as [Hpos Hrules].
  unfold csg_reach_bounded.
  pose proof (fin_closure_spec str_eq_dec
    (all_strs_le (sym_univ (csg_nvars G)) maxL)
    (flat_map (csg_step_bounded_list G maxL))
    [[@NT nat 0]]
    (fun s => csg_derives G [@NT nat 0] s)) as Hcl.
  cbv zeta in Hcl. fold (csg_reach_bounded G maxL) in Hcl.
  destruct Hcl as [_ [Hinit [_ [Hsound Hclosed]]]].
  - intros s [<- | []]. apply all_strs_le_iff. simpl.
    rewrite andb_true_r. split; [exact Hmax1 | apply Nat.ltb_lt; lia].
  - intros cur s' Hu Hs'. apply in_flat_map in Hs'. destruct Hs' as [s [Hs Hstep]].
    apply csg_step_bounded_list_iff in Hstep as [Hst Hlen'].
    pose proof (Hu s Hs) as Hsu. apply all_strs_le_iff in Hsu as [_ Hok_s].
    destruct (csg_step_monotone G s s' (conj Hpos Hrules) Hst) as [_ Hok'].
    apply all_strs_le_iff. split; [exact Hlen' | exact (Hok' Hok_s)].
  - intros s [<- | []]. apply csgd_refl.
  - intros cur s' HP Hs'. apply in_flat_map in Hs'. destruct Hs' as [s [Hs Hstep]].
    apply csg_step_bounded_list_iff in Hstep as [Hst _].
    exact (csg_derives_trans G [@NT nat 0] s s' (HP s Hs)
             (csgd_step G s s' s' Hst (csgd_refl G s'))).
  - split; [apply Hsound |].
    intro Hder.
    (* Every intermediate string in s =>* target has length <= length target <= maxL! *)
    assert (Hwalk : forall s t,
      csg_derives G s t ->
      length t <= maxL ->
      In s (csg_reach_bounded G maxL) ->
      In t (csg_reach_bounded G maxL)).
    { intros s t H. induction H as [s | s1 s2 s3 Hst Hrest IH]; intros Ht Hs1; [exact Hs1 |].
      apply (IH Ht). apply Hclosed. apply in_flat_map.
      exists s1. split; [exact Hs1 |].
      apply csg_step_bounded_list_iff. split; [exact Hst |].
      destruct (csg_derives_monotone G s2 s3 (conj Hpos Hrules) Hrest) as [H23 _].
      lia. }
    exact (Hwalk [@NT nat 0] target Hder Htar (Hinit _ (or_introl eq_refl))).
Qed.

Definition csg_decide (G : CSGrammar) (w : list bool) : bool :=
  match w with
  | [] => csg_allow_eps G
  | _ :: _ => in_bool str_eq_dec (map (@T nat) w) (csg_reach_bounded G (length w))
  end.

Theorem csg_decide_iff : forall G w,
  csg_valid G ->
  (csg_decide G w = true <-> csg_language G w).
Proof.
  intros G [| b rest] Hval; simpl; [tauto |].
  rewrite (in_bool_iff str_eq_dec).
  apply csg_reach_bounded_iff; [exact Hval | lia | simpl; rewrite length_map; lia].
Qed.

(** ★ EVERY CONTEXT-SENSITIVE LANGUAGE IS AN ELEMENT-DRAWN BOUNDARY: *)
Theorem context_sensitive_element_drawn : forall L,
  context_sensitive L -> ElementDrawn L.
Proof.
  intros L [G [Hval Hlang]].
  exists (csg_decide G). intro w.
  rewrite (csg_decide_iff G w Hval). apply Hlang.
Qed.

(** ---- Witness Separation: L_three_blocks = {0^n 1 0^n 1 0^n | n >= 0} ---- *)

Definition word_three_blocks (n : nat) : list bool :=
  repeat false n ++ [true] ++ repeat false n ++ [true] ++ repeat false n.

Definition L_three_blocks (w : list bool) : Prop :=
  exists n : nat, w = word_three_blocks n.

(** 6-rule noncontracting CSGrammar for {0^n 1 0^n 1 0^n}:
    Variables: 0 = S (start), 1 = R (left-to-middle messenger), 2 = Q (middle-to-right messenger). *)
Definition three_blocks_csg : CSGrammar :=
  mkCSG 3 false
    [ ([@NT nat 0], [@T nat true; @T nat true]);
      ([@NT nat 0], [@T nat false; @NT nat 1; @NT nat 0]);
      ([@NT nat 1; @T nat false], [@T nat false; @NT nat 1]);
      ([@NT nat 1; @T nat true],  [@T nat true; @T nat false; @NT nat 2]);
      ([@NT nat 2; @T nat false], [@T nat false; @NT nat 2]);
      ([@NT nat 2; @T nat true],  [@T nat true; @T nat false]) ].

Lemma three_blocks_csg_valid : csg_valid three_blocks_csg.
Proof.
  split; [simpl; lia |].
  intros lhs rhs H; simpl in H.
  destruct H as [E | [E | [E | [E | [E | [E | []]]]]]];
    injection E as <- <-; simpl; repeat split; try lia; reflexivity.
Qed.

(** Forward derivation [NT 0] =>* map T (0^n 1 0^n 1 0^n): *)
Fixpoint pair_0R (k : nat) : list (sym nat) :=
  match k with
  | O => []
  | S k' => pair_0R k' ++ [@T nat false; @NT nat 1]
  end.

Lemma csg_one_rule : forall G pre lhs rhs post,
  In (lhs, rhs) (csg_rules G) ->
  csg_derives G (pre ++ lhs ++ post) (pre ++ rhs ++ post).
Proof.
  intros G pre lhs rhs post Hr.
  eapply csgd_step; [exact (csgs_rule G pre lhs rhs post Hr) | apply csgd_refl].
Qed.

Lemma tb_gen_spine : forall n,
  csg_derives three_blocks_csg [@NT nat 0] (pair_0R n ++ [@NT nat 0]).
Proof.
  induction n as [| n IH]; simpl; [apply csgd_refl |].
  apply csg_derives_trans with (s2 := pair_0R n ++ [@NT nat 0]); [exact IH |].
  replace (pair_0R n ++ [@NT nat 0]) with (pair_0R n ++ [@NT nat 0] ++ []) by (rewrite app_nil_r; reflexivity).
  replace ((pair_0R n ++ [@T nat false; @NT nat 1]) ++ [@NT nat 0])
    with (pair_0R n ++ [@T nat false; @NT nat 1; @NT nat 0] ++ [])
    by (rewrite <- app_assoc, app_nil_r; reflexivity).
  apply csg_one_rule. simpl. right; left; reflexivity.
Qed.

Lemma tb_move_R_zeros : forall j pre post,
  csg_derives three_blocks_csg
    (pre ++ [@NT nat 1] ++ repeat (@T nat false) j ++ post)
    (pre ++ repeat (@T nat false) j ++ [@NT nat 1] ++ post).
Proof.
  induction j as [| j IH]; intros pre post; simpl; [apply csgd_refl |].
  apply csg_derives_trans with
    (s2 := (pre ++ [@T nat false]) ++ [@NT nat 1] ++ repeat (@T nat false) j ++ post).
  - replace (pre ++ @NT nat 1 :: @T nat false :: repeat (@T nat false) j ++ post)
      with (pre ++ [@NT nat 1; @T nat false] ++ (repeat (@T nat false) j ++ post)) by reflexivity.
    replace ((pre ++ [@T nat false]) ++ [@NT nat 1] ++ repeat (@T nat false) j ++ post)
      with (pre ++ [@T nat false; @NT nat 1] ++ (repeat (@T nat false) j ++ post))
      by (rewrite <- app_assoc; reflexivity).
    apply csg_one_rule. simpl. right; right; left; reflexivity.
  - pose proof (IH (pre ++ [@T nat false]) post) as Hrec.
    rewrite <- (app_assoc pre [@T nat false]) in Hrec.
    rewrite <- (app_assoc pre [@T nat false]) in Hrec.
    rewrite <- (app_assoc pre [@T nat false]).
    simpl in Hrec |- *. exact Hrec.
Qed.

Lemma tb_move_Q_zeros : forall j pre post,
  csg_derives three_blocks_csg
    (pre ++ [@NT nat 2] ++ repeat (@T nat false) j ++ post)
    (pre ++ repeat (@T nat false) j ++ [@NT nat 2] ++ post).
Proof.
  induction j as [| j IH]; intros pre post; simpl; [apply csgd_refl |].
  apply csg_derives_trans with
    (s2 := (pre ++ [@T nat false]) ++ [@NT nat 2] ++ repeat (@T nat false) j ++ post).
  - replace (pre ++ @NT nat 2 :: @T nat false :: repeat (@T nat false) j ++ post)
      with (pre ++ [@NT nat 2; @T nat false] ++ (repeat (@T nat false) j ++ post)) by reflexivity.
    replace ((pre ++ [@T nat false]) ++ [@NT nat 2] ++ repeat (@T nat false) j ++ post)
      with (pre ++ [@T nat false; @NT nat 2] ++ (repeat (@T nat false) j ++ post))
      by (rewrite <- app_assoc; reflexivity).
    apply csg_one_rule. simpl. right; right; right; right; left; reflexivity.
  - pose proof (IH (pre ++ [@T nat false]) post) as Hrec.
    rewrite <- (app_assoc pre [@T nat false]) in Hrec.
    rewrite <- (app_assoc pre [@T nat false]) in Hrec.
    rewrite <- (app_assoc pre [@T nat false]).
    simpl in Hrec |- *. exact Hrec.
Qed.

Lemma tb_sweep_all_R : forall k j,
  csg_derives three_blocks_csg
    (pair_0R k ++ repeat (@T nat false) j ++ [@T nat true] ++ repeat (@T nat false) j ++ [@T nat true] ++ repeat (@T nat false) j)
    (repeat (@T nat false) (k + j) ++ [@T nat true] ++ repeat (@T nat false) (k + j) ++ [@T nat true] ++ repeat (@T nat false) (k + j)).
Proof.
  induction k as [| k IH]; intro j; cbn [pair_0R plus]; [apply csgd_refl |].
  apply csg_derives_trans with
    (s2 := (pair_0R k ++ [@T nat false]) ++ repeat (@T nat false) j ++ [@NT nat 1] ++
           ([@T nat true] ++ repeat (@T nat false) j ++ [@T nat true] ++ repeat (@T nat false) j)).
  - pose proof (tb_move_R_zeros j (pair_0R k ++ [@T nat false])
      ([@T nat true] ++ repeat (@T nat false) j ++ [@T nat true] ++ repeat (@T nat false) j)) as H.
    repeat (rewrite <- app_assoc in H). repeat rewrite <- app_assoc.
    cbn [app repeat] in H |- *. exact H.
  - apply csg_derives_trans with
      (s2 := (pair_0R k ++ repeat (@T nat false) (S j)) ++ [@T nat true; @T nat false; @NT nat 2] ++
             (repeat (@T nat false) j ++ [@T nat true] ++ repeat (@T nat false) j)).
    + assert (Hr : In ([@NT nat 1; @T nat true], [@T nat true; @T nat false; @NT nat 2]) (csg_rules three_blocks_csg))
        by (simpl; right; right; right; left; reflexivity).
      pose proof (csg_one_rule three_blocks_csg (pair_0R k ++ repeat (@T nat false) (S j))
        [@NT nat 1; @T nat true] [@T nat true; @T nat false; @NT nat 2]
        (repeat (@T nat false) j ++ [@T nat true] ++ repeat (@T nat false) j) Hr) as H.
      assert (E0 : repeat (@T nat false) (S j) = [@T nat false] ++ repeat (@T nat false) j) by reflexivity.
      rewrite E0 in H |- *.
      repeat (rewrite <- app_assoc in H). repeat rewrite <- app_assoc.
      cbn [app] in H |- *. exact H.
    + apply csg_derives_trans with
        (s2 := (pair_0R k ++ repeat (@T nat false) (S j) ++ [@T nat true; @T nat false]) ++
               repeat (@T nat false) j ++ [@NT nat 2] ++ ([@T nat true] ++ repeat (@T nat false) j)).
      * pose proof (tb_move_Q_zeros j (pair_0R k ++ repeat (@T nat false) (S j) ++ [@T nat true; @T nat false])
          ([@T nat true] ++ repeat (@T nat false) j)) as H.
        repeat (rewrite <- app_assoc in H). repeat rewrite <- app_assoc.
        cbn [app] in H |- *. exact H.
      * apply csg_derives_trans with
          (s2 := pair_0R k ++ repeat (@T nat false) (S j) ++ [@T nat true] ++ repeat (@T nat false) (S j) ++ [@T nat true] ++ repeat (@T nat false) (S j)).
        -- assert (Hr : In ([@NT nat 2; @T nat true], [@T nat true; @T nat false]) (csg_rules three_blocks_csg))
             by (simpl; right; right; right; right; right; left; reflexivity).
           pose proof (csg_one_rule three_blocks_csg
             (pair_0R k ++ repeat (@T nat false) (S j) ++ [@T nat true] ++ repeat (@T nat false) (S j))
             [@NT nat 2; @T nat true] [@T nat true; @T nat false]
             (repeat (@T nat false) j) Hr) as H.
           assert (E0 : repeat (@T nat false) (S j) = [@T nat false] ++ repeat (@T nat false) j) by reflexivity.
           rewrite E0 in H |- *.
           repeat (rewrite <- app_assoc in H). repeat rewrite <- app_assoc.
           cbn [app] in H |- *. exact H.
        -- replace (S (k + j)) with (k + S j) by lia.
           exact (IH (S j)).
Qed.

Lemma tb_forward : forall n,
  csg_language three_blocks_csg (word_three_blocks n).
Proof.
  intro n.
  assert (Hmap : map (@T nat) (word_three_blocks n) =
    repeat (@T nat false) n ++ [@T nat true] ++ repeat (@T nat false) n ++ [@T nat true] ++ repeat (@T nat false) n).
  { unfold word_three_blocks. rewrite !map_app. simpl.
    assert (Hr : forall m, map (@T nat) (repeat false m) = repeat (@T nat false) m).
    { induction m as [| m IH]; simpl; [reflexivity | f_equal; exact IH]. }
    rewrite !Hr. reflexivity. }
  unfold csg_language.
  destruct (word_three_blocks n) as [| b0 rest0] eqn:Ew.
  - exfalso. unfold word_three_blocks in Ew. destruct n; discriminate Ew.
  - rewrite Hmap.
    apply csg_derives_trans with (s2 := pair_0R n ++ [@NT nat 0]); [apply tb_gen_spine |].
    apply csg_derives_trans with (s2 := pair_0R n ++ [@T nat true; @T nat true]).
    + replace (pair_0R n ++ [@NT nat 0]) with (pair_0R n ++ [@NT nat 0] ++ []) by (rewrite app_nil_r; reflexivity).
      replace (pair_0R n ++ [@T nat true; @T nat true]) with (pair_0R n ++ [@T nat true; @T nat true] ++ []) by (rewrite app_nil_r; reflexivity).
      apply csg_one_rule. simpl. left; reflexivity.
    + pose proof (tb_sweep_all_R n 0) as Hsw.
      simpl in Hsw. rewrite Nat.add_0_r in Hsw.
      replace (pair_0R n ++ [@T nat true; @T nat true])
        with (pair_0R n ++ [] ++ [@T nat true] ++ [] ++ [@T nat true] ++ [])
        by reflexivity.
      exact Hsw.
Qed.

(** Backward soundness of three_blocks_csg via 3-zone conservation invariant: *)
Definition sym_nat_eqb (x y : sym nat) : bool :=
  match x, y with
  | T b1, T b2 => Bool.eqb b1 b2
  | NT v1, NT v2 => Nat.eqb v1 v2
  | _, _ => false
  end.

Lemma sym_nat_eqb_eq : forall x y, sym_nat_eqb x y = true <-> x = y.
Proof.
  intros [b1 | v1] [b2 | v2]; simpl;
    [rewrite Bool.eqb_true_iff; split; congruence
    | split; discriminate
    | split; discriminate
    | rewrite Nat.eqb_eq; split; congruence].
Qed.

Fixpoint count_sym (x : sym nat) (s : list (sym nat)) : nat :=
  match s with
  | [] => 0
  | y :: rest => (if sym_nat_eqb x y then 1 else 0) + count_sym x rest
  end.

Lemma count_sym_app : forall x a b,
  count_sym x (a ++ b) = count_sym x a + count_sym x b.
Proof.
  intros x a b. induction a as [| y rest IH]; simpl; [reflexivity | rewrite IH; lia].
Qed.

Lemma count_sym_zero_not_in : forall x s,
  ~ In x s -> count_sym x s = 0.
Proof.
  intros x s. induction s as [| y rest IH]; simpl; intro H; [reflexivity |].
  destruct (sym_nat_eqb x y) eqn:E.
  - apply sym_nat_eqb_eq in E. subst y. exfalso; apply H; left; reflexivity.
  - apply IH. intro Hr; apply H; right; exact Hr.
Qed.

Definition zone1_ok (s : list (sym nat)) : Prop :=
  forall x, In x s -> x = @T nat false \/ x = @NT nat 1.

Definition zone2_ok (s : list (sym nat)) : Prop :=
  forall x, In x s -> x = @T nat false \/ x = @NT nat 2.

Definition zone3_ok (s : list (sym nat)) : Prop :=
  forall x, In x s -> x = @T nat false.

Lemma skip_prefix_not_in : forall {X : Type} (pre : list X) (h : X) (tl a b : list X),
  pre ++ (h :: tl) = a ++ b ->
  ~ In h a ->
  exists pre2, pre = a ++ pre2 /\ pre2 ++ (h :: tl) = b.
Proof.
  intros X pre h tl a. revert pre.
  induction a as [| y a' IH]; intros pre b Heq Hnin; simpl in *.
  - exists pre. auto.
  - destruct pre as [| p0 pre']; simpl in Heq.
    + injection Heq as -> _. exfalso; apply Hnin; left; reflexivity.
    + injection Heq as -> Heq'.
      destruct (IH pre' b Heq' (fun H => Hnin (or_intror H))) as [pre2 [-> <-]].
      exists pre2. auto.
Qed.

Lemma match2_in_prefix : forall {X : Type} (pre : list X) (h x : X) (post z : list X) (sep : X) (rest : list X),
  pre ++ [h; x] ++ post = z ++ sep :: rest ->
  ~ In h (sep :: rest) ->
  (exists p2, z = pre ++ [h; x] ++ p2 /\ post = p2 ++ sep :: rest) \/
  (z = pre ++ [h] /\ x = sep /\ post = rest).
Proof.
  intros X pre h x post.
  induction pre as [| p0 pre' IH]; intros z sep rest Heq Hnin; simpl in *.
  - destruct z as [| y1 [| y2 z']].
    + simpl in Heq. injection Heq as -> _. exfalso; apply Hnin; left; reflexivity.
    + simpl in Heq. injection Heq as <- -> ->. right. auto.
    + simpl in Heq. injection Heq as <- <- ->. left. exists z'. auto.
  - destruct z as [| y z'].
    + simpl in Heq. injection Heq as -> Erest.
      exfalso; apply Hnin; right. rewrite <- Erest.
      apply in_or_app; right; left; reflexivity.
    + simpl in Heq. injection Heq as <- Heq'.
      destruct (IH z' sep rest Heq' Hnin) as [[p2 [-> ->]] | [-> [-> ->]]].
      * left. exists p2. auto.
      * right. auto.
Qed.

Definition tb_inv (s : list (sym nat)) : Prop :=
  (exists z1,
     s = z1 ++ [@NT nat 0] /\
     zone1_ok z1 /\
     count_sym (@T nat false) z1 = count_sym (@NT nat 1) z1) \/
  (exists z1 z2 z3,
     s = z1 ++ [@T nat true] ++ z2 ++ [@T nat true] ++ z3 /\
     zone1_ok z1 /\ zone2_ok z2 /\ zone3_ok z3 /\
     count_sym (@T nat false) z1 = count_sym (@T nat false) z2 + count_sym (@NT nat 1) z1 /\
     count_sym (@T nat false) z2 = count_sym (@T nat false) z3 + count_sym (@NT nat 2) z2).

Lemma tb_inv_step : forall s1 s2,
  csg_step three_blocks_csg s1 s2 -> tb_inv s1 -> tb_inv s2.
Proof.
  intros s1 s2 Hst Hinv.
  inversion Hst as [pre lhs rhs post Hr]; subst.
  simpl in Hr.
  destruct Hinv as [[z1 [Es [Hz1 Hc1]]] | [z1 [z2 [z3 [Es [Hz1 [Hz2 [Hz3 [Hc12 Hc23]]]]]]]]].
  - (* Phase 1: s1 = z1 ++ [NT 0], with z1 in {T false, NT 1}* *)
    assert (Hno_S_z1 : ~ In (@NT nat 0) z1).
    { intro H; destruct (Hz1 _ H); discriminate. }
    assert (Hno_1_s1 : ~ In (@T nat true) (z1 ++ [@NT nat 0])).
    { intro H; apply in_app_iff in H as [H | [H | []]]; [destruct (Hz1 _ H); discriminate | discriminate]. }
    assert (Hno_Q_s1 : ~ In (@NT nat 2) (z1 ++ [@NT nat 0])).
    { intro H; apply in_app_iff in H as [H | [H | []]]; [destruct (Hz1 _ H); discriminate | discriminate]. }
    destruct Hr as [E | [E | [E | [E | [E | [E | []]]]]]]; injection E as <- <-.
    + (* Rule 1: [NT 0] -> [T true; T true] *)
      destruct (skip_prefix_not_in pre (@NT nat 0) post z1 [@NT nat 0] Es Hno_S_z1)
        as [pre2 [-> Eend]].
      destruct pre2; [| destruct pre2; discriminate Eend].
      simpl in Eend; injection Eend as ->. rewrite app_nil_r.
      right. exists z1, [], [].
      split; [reflexivity | repeat split; try assumption; try (intros x []); simpl; lia].
    + (* Rule 2: [NT 0] -> [T false; NT 1; NT 0] *)
      destruct (skip_prefix_not_in pre (@NT nat 0) post z1 [@NT nat 0] Es Hno_S_z1)
        as [pre2 [-> Eend]].
      destruct pre2; [| destruct pre2; discriminate Eend].
      simpl in Eend; injection Eend as ->. rewrite !app_nil_r.
      left. exists (z1 ++ [@T nat false; @NT nat 1]).
      split; [repeat rewrite <- app_assoc; cbn [app]; reflexivity | split].
      * intros x Hx; apply in_app_iff in Hx as [Hx | [<- | [<- | []]]]; auto.
      * rewrite !count_sym_app; simpl; lia.
    + (* Rule 3: [NT 1; T false] -> [T false; NT 1] *)
      assert (Hno_R_end : ~ In (@NT nat 1) [@NT nat 0]) by (intros [H | []]; discriminate).
      destruct (match2_in_prefix pre (@NT nat 1) (@T nat false) post z1 (@NT nat 0) [] Es Hno_R_end)
        as [[p2 [-> ->]] | [_ [Hbad _]]]; [| discriminate Hbad].
      left. exists (pre ++ [@T nat false; @NT nat 1] ++ p2).
      split; [repeat rewrite <- app_assoc; cbn [app]; reflexivity | split].
      * intros x Hx. rewrite !in_app_iff in Hx.
        destruct Hx as [Hx | [[<- | [<- | []]] | Hx]]; auto;
          apply Hz1; rewrite !in_app_iff; auto.
      * repeat (rewrite count_sym_app in Hc1); repeat rewrite count_sym_app; simpl in *; lia.
    + (* Rule 4: impossible, no T true in Phase 1 *)
      exfalso. apply Hno_1_s1. rewrite <- Es.
      apply in_or_app; right; right; left; reflexivity.
    + (* Rule 5: impossible, no NT 2 in Phase 1 *)
      exfalso. apply Hno_Q_s1. rewrite <- Es.
      apply in_or_app; right; left; reflexivity.
    + (* Rule 6: impossible, no NT 2 in Phase 1 *)
      exfalso. apply Hno_Q_s1. rewrite <- Es.
      apply in_or_app; right; left; reflexivity.
  - (* Phase 2: s1 = z1 ++ [T true] ++ z2 ++ [T true] ++ z3 *)
    assert (Hno_S : ~ In (@NT nat 0) (z1 ++ [@T nat true] ++ z2 ++ [@T nat true] ++ z3)).
    { intro H. repeat (apply in_app_iff in H as [H | H]);
        try (destruct (Hz1 _ H); discriminate);
        try (destruct (Hz2 _ H); discriminate);
        try (pose proof (Hz3 _ H); discriminate);
        destruct H as [H | []]; discriminate. }
    assert (Hno_R_tail : ~ In (@NT nat 1) (@T nat true :: z2 ++ [@T nat true] ++ z3)).
    { intros [H | H]; [discriminate |].
      repeat (apply in_app_iff in H as [H | H]);
        try (destruct (Hz2 _ H); discriminate);
        try (pose proof (Hz3 _ H); discriminate);
        destruct H as [H | []]; discriminate. }
    assert (Hno_Q_z1 : ~ In (@NT nat 2) (z1 ++ [@T nat true])).
    { intro H; apply in_app_iff in H as [H | [H | []]]; [destruct (Hz1 _ H); discriminate | discriminate]. }
    assert (Hno_Q_tail : ~ In (@NT nat 2) (@T nat true :: z3)).
    { intros [H | H]; [discriminate | pose proof (Hz3 _ H); discriminate]. }
    destruct Hr as [E | [E | [E | [E | [E | [E | []]]]]]]; injection E as <- <-.
    + exfalso; apply Hno_S; rewrite <- Es; apply in_or_app; right; left; reflexivity.
    + exfalso; apply Hno_S; rewrite <- Es; apply in_or_app; right; left; reflexivity.
    + (* Rule 3: [NT 1; T false] -> [T false; NT 1] inside z1 *)
      destruct (match2_in_prefix pre (@NT nat 1) (@T nat false) post z1 (@T nat true)
                  (z2 ++ [@T nat true] ++ z3) Es Hno_R_tail)
        as [[p2 [-> ->]] | [_ [Hbad _]]]; [| discriminate Hbad].
      right. exists (pre ++ [@T nat false; @NT nat 1] ++ p2), z2, z3.
      split; [repeat rewrite <- app_assoc; cbn [app]; reflexivity | split].
      * intros x Hx; rewrite !in_app_iff in Hx;
          destruct Hx as [Hx | [[<- | [<- | []]] | Hx]]; auto;
          apply Hz1; rewrite !in_app_iff; auto.
      * repeat split; try assumption;
          repeat (rewrite count_sym_app in Hc12); repeat rewrite count_sym_app; simpl in *; lia.
    + (* Rule 4: [NT 1; T true] -> [T true; T false; NT 2] at z1 / first-1 boundary *)
      destruct (match2_in_prefix pre (@NT nat 1) (@T nat true) post z1 (@T nat true)
                  (z2 ++ [@T nat true] ++ z3) Es Hno_R_tail)
        as [[p2 [Ez1 _]] | [-> [_ ->]]].
      * exfalso. assert (Ht : In (@T nat true) z1)
          by (rewrite Ez1; apply in_or_app; right; right; left; reflexivity).
        destruct (Hz1 _ Ht); discriminate.
      * right. exists pre, ([@T nat false; @NT nat 2] ++ z2), z3.
        split; [repeat rewrite <- app_assoc; cbn [app]; reflexivity | split].
        -- intros x Hx; apply Hz1; apply in_or_app; left; exact Hx.
        -- split.
           ++ intros x Hx; apply in_app_iff in Hx as [[<- | [<- | []]] | Hx]; auto.
           ++ split; [exact Hz3 |].
              split;
                [repeat (rewrite count_sym_app in Hc12); repeat rewrite count_sym_app; simpl in *; lia
                |repeat (rewrite count_sym_app in Hc23); repeat rewrite count_sym_app; simpl in *; lia].
    + (* Rule 5: [NT 2; T false] -> [T false; NT 2] inside z2 *)
      replace (z1 ++ [@T nat true] ++ z2 ++ [@T nat true] ++ z3)
        with ((z1 ++ [@T nat true]) ++ (z2 ++ @T nat true :: z3)) in Es
        by (repeat rewrite <- app_assoc; cbn [app]; reflexivity).
      destruct (skip_prefix_not_in pre (@NT nat 2) (@T nat false :: post)
                  (z1 ++ [@T nat true]) (z2 ++ @T nat true :: z3) Es Hno_Q_z1)
        as [pre2 [-> Es2]].
      destruct (match2_in_prefix pre2 (@NT nat 2) (@T nat false) post z2 (@T nat true) z3 Es2 Hno_Q_tail)
        as [[p2 [-> ->]] | [_ [Hbad _]]]; [| discriminate Hbad].
      right. exists z1, (pre2 ++ [@T nat false; @NT nat 2] ++ p2), z3.
      split; [repeat rewrite <- app_assoc; cbn [app]; reflexivity | repeat split; try assumption].
      * intros x Hx; rewrite !in_app_iff in Hx;
          destruct Hx as [Hx | [[<- | [<- | []]] | Hx]]; auto;
          apply Hz2; rewrite !in_app_iff; auto.
      * repeat (rewrite count_sym_app in Hc12); repeat (rewrite count_sym_app in Hc23);
        repeat rewrite count_sym_app; simpl in *; lia.
      * repeat (rewrite count_sym_app in Hc12); repeat (rewrite count_sym_app in Hc23);
        repeat rewrite count_sym_app; simpl in *; lia.
    + (* Rule 6: [NT 2; T true] -> [T true; T false] at z2 / second-1 boundary *)
      replace (z1 ++ [@T nat true] ++ z2 ++ [@T nat true] ++ z3)
        with ((z1 ++ [@T nat true]) ++ (z2 ++ @T nat true :: z3)) in Es
        by (repeat rewrite <- app_assoc; cbn [app]; reflexivity).
      destruct (skip_prefix_not_in pre (@NT nat 2) (@T nat true :: post)
                  (z1 ++ [@T nat true]) (z2 ++ @T nat true :: z3) Es Hno_Q_z1)
        as [pre2 [-> Es2]].
      destruct (match2_in_prefix pre2 (@NT nat 2) (@T nat true) post z2 (@T nat true) z3 Es2 Hno_Q_tail)
        as [[p2 [Ez2 _]] | [-> [_ ->]]].
      * exfalso. assert (Ht : In (@T nat true) z2)
          by (rewrite Ez2; apply in_or_app; right; right; left; reflexivity).
        destruct (Hz2 _ Ht); discriminate.
      * right. exists z1, pre2, ([@T nat false] ++ z3).
        split; [repeat rewrite <- app_assoc; cbn [app]; reflexivity | repeat split; try assumption].
        -- intros x Hx; apply Hz2; apply in_or_app; left; exact Hx.
        -- intros x [<- | Hx]; [reflexivity | exact (Hz3 x Hx)].
        -- repeat (rewrite count_sym_app in Hc12); repeat (rewrite count_sym_app in Hc23);
           repeat rewrite count_sym_app; simpl in *; lia.
        -- repeat (rewrite count_sym_app in Hc12); repeat (rewrite count_sym_app in Hc23);
           repeat rewrite count_sym_app; simpl in *; lia.
Qed.

Lemma all_T_false_repeat : forall (z : list (sym nat)),
  (forall x, In x z -> x = @T nat false) ->
  z = repeat (@T nat false) (count_sym (@T nat false) z).
Proof.
  induction z as [| x rest IH]; intro Hall; simpl; [reflexivity |].
  pose proof (Hall x (or_introl eq_refl)) as ->. simpl.
  f_equal. apply IH. intros y Hy; exact (Hall y (or_intror Hy)).
Qed.

Lemma map_T_inj : forall w1 w2 : list bool,
  map (@T nat) w1 = map (@T nat) w2 -> w1 = w2.
Proof.
  induction w1 as [| b1 r1 IH]; intros [| b2 r2] H; simpl in H; try discriminate.
  - reflexivity.
  - injection H as -> Hr. f_equal. exact (IH r2 Hr).
Qed.

Theorem three_blocks_is_context_sensitive : context_sensitive L_three_blocks.
Proof.
  exists three_blocks_csg. split; [exact three_blocks_csg_valid |].
  intro w. split.
  - intro Hlang. destruct w as [| b0 w']; simpl in Hlang; [discriminate Hlang |].
    set (w := b0 :: w') in *.
    assert (Hinv0 : tb_inv [@NT nat 0]).
    { left. exists []. repeat split; intros x []. }
    assert (Hinv : tb_inv (map (@T nat) w)).
    { assert (Hwalk : forall a b, csg_derives three_blocks_csg a b -> tb_inv a -> tb_inv b).
      { intros a b H. induction H as [s | s1 s2 s3 Hst _ IH]; intro Ha; [exact Ha | exact (IH (tb_inv_step _ _ Hst Ha))]. }
      exact (Hwalk _ _ Hlang Hinv0). }
    assert (HonlyT : forall x, In x (map (@T nat) w) -> exists b, x = @T nat b).
    { intros x Hx. apply in_map_iff in Hx as [b [<- _]]. exists b. reflexivity. }
    destruct Hinv as [[z1 [Es _]] | [z1 [z2 [z3 [Es [Hz1 [Hz2 [Hz3 [Hc12 Hc23]]]]]]]]].
    + exfalso.
      assert (Hin0 : In (@NT nat 0) (map (@T nat) w))
        by (rewrite Es; apply in_or_app; right; left; reflexivity).
      destruct (HonlyT _ Hin0) as [b Eb]; discriminate Eb.
    + assert (Hz1_0 : forall x, In x z1 -> x = @T nat false).
      { intros x Hx. destruct (Hz1 x Hx) as [H | ->]; [exact H |].
        exfalso. assert (Hin1 : In (@NT nat 1) (map (@T nat) w))
          by (rewrite Es; apply in_or_app; left; exact Hx).
        destruct (HonlyT _ Hin1) as [b Eb]; discriminate Eb. }
      assert (Hz2_0 : forall x, In x z2 -> x = @T nat false).
      { intros x Hx. destruct (Hz2 x Hx) as [H | ->]; [exact H |].
        exfalso. assert (Hin2 : In (@NT nat 2) (map (@T nat) w))
          by (rewrite Es, !in_app_iff; right; right; left; exact Hx).
        destruct (HonlyT _ Hin2) as [b Eb]; discriminate Eb. }
      assert (HcR : count_sym (@NT nat 1) z1 = 0).
      { apply count_sym_zero_not_in. intro H; pose proof (Hz1_0 _ H); discriminate. }
      assert (HcQ : count_sym (@NT nat 2) z2 = 0).
      { apply count_sym_zero_not_in. intro H; pose proof (Hz2_0 _ H); discriminate. }
      set (n := count_sym (@T nat false) z3).
      assert (En2 : count_sym (@T nat false) z2 = n) by (unfold n; lia).
      assert (En1 : count_sym (@T nat false) z1 = n) by lia.
      pose proof (all_T_false_repeat z1 Hz1_0) as Ez1. rewrite En1 in Ez1.
      pose proof (all_T_false_repeat z2 Hz2_0) as Ez2. rewrite En2 in Ez2.
      pose proof (all_T_false_repeat z3 Hz3) as Ez3. fold n in Ez3.
      rewrite Ez1, Ez2, Ez3 in Es.
      assert (Hmr : forall m, repeat (@T nat false) m = map (@T nat) (repeat false m)).
      { clear. induction m as [| m IH]; simpl; [reflexivity | f_equal; exact IH]. }
      rewrite !Hmr in Es.
      replace (map (@T nat) (repeat false n) ++ [@T nat true] ++ map (@T nat) (repeat false n) ++ [@T nat true] ++ map (@T nat) (repeat false n))
        with (map (@T nat) (word_three_blocks n)) in Es
        by (unfold word_three_blocks; rewrite !map_app; reflexivity).
      exists n. exact (map_T_inj w (word_three_blocks n) Es).
  - intros [n ->]. exact (tb_forward n).
Qed.

(** ---- Refuting fin_context_free L_three_blocks via Bar-Hillel Pumping ---- *)

Fixpoint count_bool (target : bool) (w : list bool) : nat :=
  match w with
  | [] => 0
  | b :: rest => (if Bool.eqb b target then 1 else 0) + count_bool target rest
  end.

Lemma count_bool_app : forall target a b,
  count_bool target (a ++ b) = count_bool target a + count_bool target b.
Proof.
  intros target a b. induction a as [| x rest IH]; simpl; [reflexivity | rewrite IH; lia].
Qed.

Lemma count_bool_repeat : forall target b n,
  count_bool target (repeat b n) = (if Bool.eqb b target then n else 0).
Proof.
  intros target b n. induction n as [| n IH]; simpl; [destruct (Bool.eqb b target); reflexivity |].
  rewrite IH. destruct (Bool.eqb b target); lia.
Qed.

Lemma count_bool_rev : forall target w,
  count_bool target (rev w) = count_bool target w.
Proof.
  intros target w. induction w as [| b rest IH]; simpl; [reflexivity |].
  rewrite count_bool_app, IH; simpl; lia.
Qed.

Fixpoint leading_zeros (w : list bool) : nat :=
  match w with
  | [] => 0
  | false :: rest => S (leading_zeros rest)
  | true :: _ => 0
  end.

Lemma leading_zeros_app_has_one : forall u v,
  1 <= count_bool true u ->
  leading_zeros (u ++ v) = leading_zeros u.
Proof.
  induction u as [| [|] rest IH]; intros v H; simpl in *; [lia | reflexivity |].
  f_equal. exact (IH v H).
Qed.

Lemma leading_zeros_three_blocks : forall n,
  leading_zeros (word_three_blocks n) = n.
Proof.
  intro n. unfold word_three_blocks.
  assert (Hgen : forall k tail, leading_zeros (repeat false k ++ true :: tail) = k).
  { intros k tail. induction k as [| k IH]; simpl; [reflexivity | f_equal; exact IH]. }
  apply Hgen.
Qed.

Lemma rev_repeat : forall {X : Type} (x : X) n,
  rev (repeat x n) = repeat x n.
Proof.
  intros X x n. induction n as [| n IH]; simpl; [reflexivity |].
  rewrite IH. clear IH. induction n as [| n IH]; simpl; [reflexivity | f_equal; exact IH].
Qed.

Lemma rev_three_blocks : forall n,
  rev (word_three_blocks n) = word_three_blocks n.
Proof.
  intro n. unfold word_three_blocks.
  rewrite !rev_app_distr, !rev_repeat; simpl.
  repeat rewrite <- app_assoc; cbn [app]; reflexivity.
Qed.

Lemma three_blocks_counts : forall n,
  count_bool true (word_three_blocks n) = 2 /\
  count_bool false (word_three_blocks n) = 3 * n.
Proof.
  intro n. unfold word_three_blocks.
  rewrite !count_bool_app, !count_bool_repeat; simpl; split; lia.
Qed.

Lemma two_ones_distance_three_blocks : forall n u s z,
  word_three_blocks n = u ++ s ++ z ->
  2 <= count_bool true s ->
  n + 2 <= length s.
Proof.
  intros n u s z Heq H2.
  (* In 0^n ++ [1] ++ 0^n ++ [1] ++ 0^n, if s has >= 2 ones, u and z have 0 ones! *)
  assert (Htot : count_bool true (word_three_blocks n) = 2) by exact (proj1 (three_blocks_counts n)).
  rewrite Heq, !count_bool_app in Htot.
  assert (Hu0 : count_bool true u = 0) by lia.
  assert (Hz0 : count_bool true z = 0) by lia.
  assert (Hall_false : forall l, count_bool true l = 0 -> l = repeat false (length l)).
  { clear. induction l as [| [|] rest IH]; simpl; intro H; [reflexivity | lia | f_equal; exact (IH H)]. }
  pose proof (Hall_false u Hu0) as Eu.
  pose proof (Hall_false z Hz0) as Ez.
  (* Therefore length u <= leading_zeros (word_three_blocks n) = n, and length z <= n! *)
  assert (Hlu : length u <= n).
  { assert (Hlz : leading_zeros (u ++ s ++ z) = n).
    { rewrite <- Heq. apply leading_zeros_three_blocks. }
    rewrite Eu in Hlz.
    clear -Hlz. set (k := length u) in *. clearbody k.
    revert n Hlz. induction k as [| k IH]; intros [| n] H; simpl in *; try lia.
    injection H as H. pose proof (IH n H). lia. }
  assert (Hlz_bound : length z <= n).
  { assert (Er : word_three_blocks n = rev z ++ rev s ++ rev u).
    { rewrite <- (rev_three_blocks n), Heq, !rev_app_distr, !app_assoc. reflexivity. }
    assert (Hrz0 : count_bool true (rev z) = 0) by (rewrite count_bool_rev; exact Hz0).
    pose proof (Hall_false (rev z) Hrz0) as Erz.
    assert (Hlz : leading_zeros (rev z ++ rev s ++ rev u) = n).
    { rewrite <- Er. apply leading_zeros_three_blocks. }
    rewrite Erz, length_rev in Hlz.
    clear -Hlz. set (k := length z) in *. clearbody k.
    revert n Hlz. induction k as [| k IH]; intros [| n] H; simpl in *; try lia.
    injection H as H. pose proof (IH n H). lia. }
  assert (Hlen_all : length (word_three_blocks n) = 3 * n + 2).
  { unfold word_three_blocks. rewrite !length_app, !repeat_length; simpl; lia. }
  rewrite Heq, !length_app in Hlen_all. lia.
Qed.

Theorem three_blocks_not_fin_context_free : ~ fin_context_free L_three_blocks.
Proof.
  intro Hcf.
  destruct (cfl_pumping_lemma L_three_blocks Hcf) as [p [Hp1 Hpump]].
  set (w := word_three_blocks p).
  assert (HLw : L_three_blocks w) by (exists p; reflexivity).
  assert (Hlenw : p <= length w).
  { unfold w, word_three_blocks. rewrite !length_app, !repeat_length; simpl; lia. }
  destruct (Hpump w HLw Hlenw) as [u [v [x [y [z [Ew [Hvy1 [Hvxy_le Hall_i]]]]]]]].
  (* Pump with i = 2 to prove v and y contain zero 1s: *)
  destruct (Hall_i 2) as [m2 Em2].
  pose proof (proj1 (three_blocks_counts p)) as H1_w.
  pose proof (proj1 (three_blocks_counts m2)) as H1_m2.
  rewrite <- Em2, !count_bool_app in H1_m2.
  unfold w in Ew.
  assert (H1_sum : count_bool true (u ++ v ++ x ++ y ++ z) = 2).
  { rewrite <- Ew. exact H1_w. }
  rewrite !count_bool_app in H1_sum.
  simpl in H1_m2. rewrite !count_bool_app in H1_m2. simpl in H1_m2.
  assert (Hv1_0 : count_bool true v = 0) by lia.
  assert (Hy1_0 : count_bool true y = 0) by lia.
  (* Substring v ++ x ++ y has length <= p < p + 2, so it contains at most one 1: *)
  assert (Hvxy_1 : count_bool true (v ++ x ++ y) <= 1).
  { destruct (Nat.lt_ge_cases (count_bool true (v ++ x ++ y)) 2) as [Hlt | Hge]; [lia |].
    assert (Ew' : word_three_blocks p = u ++ (v ++ x ++ y) ++ z)
      by (rewrite Ew, !app_assoc; reflexivity).
    pose proof (two_ones_distance_three_blocks p u (v ++ x ++ y) z Ew' Hge). lia. }
  rewrite !count_bool_app in Hvxy_1.
  (* Therefore u or z contains at least one 1: *)
  assert (Huz1 : 1 <= count_bool true u \/ 1 <= count_bool true z) by lia.
  (* Now pump DOWN with i = 0: w0 = u ++ x ++ z = word_three_blocks m0 with m0 < p: *)
  destruct (Hall_i 0) as [m0 Em0].
  simpl in Em0.
  pose proof (proj2 (three_blocks_counts p)) as H0_w.
  pose proof (proj2 (three_blocks_counts m0)) as H0_m0.
  rewrite Ew, !count_bool_app in H0_w.
  rewrite <- Em0, !count_bool_app in H0_m0.
  assert (Hvy_false : count_bool false v + count_bool false y = length (v ++ y)).
  { rewrite length_app.
    assert (Hcf0 : forall l, count_bool true l = 0 -> count_bool false l = length l).
    { clear. induction l as [| [|] r IH]; simpl; intro H; [reflexivity | lia | pose proof (IH H); lia]. }
    rewrite (Hcf0 v Hv1_0), (Hcf0 y Hy1_0). reflexivity. }
  assert (Hm0_lt : m0 < p) by lia.
  destruct Huz1 as [Hu1 | Hz1].
  - (* First 1 lies inside u => leading_zeros is unchanged = p, forcing m0 = p! *)
    assert (Elz_w : leading_zeros (word_three_blocks p) = leading_zeros u).
    { rewrite Ew. apply leading_zeros_app_has_one. exact Hu1. }
    assert (Elz_m0 : leading_zeros (word_three_blocks m0) = leading_zeros u).
    { rewrite <- Em0. apply leading_zeros_app_has_one. exact Hu1. }
    rewrite leading_zeros_three_blocks in Elz_w, Elz_m0. lia.
  - (* Last 1 lies inside z => first 1 of rev lies inside rev z, forcing m0 = p! *)
    assert (Hrz1 : 1 <= count_bool true (rev z)) by (rewrite count_bool_rev; exact Hz1).
    assert (Elz_w : leading_zeros (rev (word_three_blocks p)) = leading_zeros (rev z)).
    { rewrite Ew, !rev_app_distr. repeat rewrite <- app_assoc.
      apply leading_zeros_app_has_one. exact Hrz1. }
    assert (Elz_m0 : leading_zeros (rev (word_three_blocks m0)) = leading_zeros (rev z)).
    { rewrite <- Em0, !rev_app_distr. repeat rewrite <- app_assoc.
      apply leading_zeros_app_has_one. exact Hrz1. }
    rewrite !rev_three_blocks, !leading_zeros_three_blocks in Elz_w, Elz_m0. lia.
Qed.

(** ★ STRICT INCLUSION: fin_context_free ⊊ context_sensitive: *)
Theorem fin_context_free_strictly_inside_context_sensitive :
  (forall L, fin_context_free L -> context_sensitive L) /\
  (exists L, context_sensitive L /\ ~ fin_context_free L).
Proof.
  split; [exact fin_context_free_is_context_sensitive |].
  exists L_three_blocks.
  split; [exact three_blocks_is_context_sensitive | exact three_blocks_not_fin_context_free].
Qed.


(* ========================================================================= *)
(* 5. Total WhileLanguage Simulation of CSGs & Strict Four-Rung Hierarchy    *)
(* ========================================================================= *)

Definition enc_bool (b : bool) : data := if b then tt_ else ff_.

Fixpoint enc_list {X : Type} (f : X -> data) (l : list X) : data :=
  match l with
  | [] => L
  | x :: xs => N (f x) (enc_list f xs)
  end.

Definition enc_bits : list bool -> data := enc_list enc_bool.

Definition while_decidable_bool (Lang : list bool -> Prop) : Prop :=
  exists r : prog, forall w,
    (exec r (enc_bits w) tt_ /\ Lang w) \/
    (exec r (enc_bits w) ff_ /\ ~ Lang w).

Definition re_bool_lang (Lang : list bool -> Prop) : Prop :=
  exists p : prog, forall w, Lang w <-> Halts p (enc_bits w).

Lemma while_decidable_bool_implies_re : forall Lang,
  while_decidable_bool Lang -> re_bool_lang Lang.
Proof.
  intros Lang [r Hr].
  exists (Seq r (IfL Hd Never Id)). intro w.
  destruct (Hr w) as [[He HL] | [He HnL]].
  - split; intro H.
    + exists tt_. eapply ex_seq; [exact He |].
      eapply ifL_false; [apply (ex_hd tt_) | discriminate | apply ex_id].
    + exact HL.
  - split; intro H; [contradiction | exfalso].
    destruct H as [y Hy]. apply seq_inv in Hy as [b [Hb Hy]].
    assert (Eb : b = ff_) by (eapply exec_det; [exact Hb | exact He]). subst b.
    destruct (ifL_inv Hd Never Id ff_ L y (ex_hd ff_) Hy) as [[_ Hnev] | [Hne _]].
    + apply (never_diverges ff_). exists y. exact Hnev.
    + exact (Hne eq_refl).
Qed.

(** Branching on an enc_bool condition (tt_ -> thenP, ff_ -> elseP): *)
Definition IfB (cond thenP elseP : prog) : prog :=
  IfL (Seq cond Hd) elseP thenP.

Lemma ifB_spec : forall cond thenP elseP x (b : bool) y,
  exec cond x (enc_bool b) ->
  exec (if b then thenP else elseP) x y ->
  exec (IfB cond thenP elseP) x y.
Proof.
  intros cond thenP elseP x [|] y Hc Hbr; unfold IfB, enc_bool in *.
  - eapply ifL_false; [eapply ex_seq; [exact Hc | apply (ex_hd tt_)] | discriminate | exact Hbr].
  - apply ifL_true; [eapply ex_seq; [exact Hc | apply (ex_hd ff_)] | exact Hbr].
Qed.

(** ---- Tree equality decider eq_tree : prog in WhileLanguage ---- *)
Fixpoint data_eqb (a b : data) : bool :=
  match a, b with
  | L, L => true
  | N a1 a2, N b1 b2 => data_eqb a1 b1 && data_eqb a2 b2
  | _, _ => false
  end.

Lemma data_eqb_eq : forall a b, data_eqb a b = true <-> a = b.
Proof.
  induction a as [| a1 IH1 a2 IH2]; intros [| b1 b2]; simpl.
  - tauto.
  - split; discriminate.
  - split; discriminate.
  - rewrite andb_true_iff, IH1, IH2. split; [intros [-> ->]; reflexivity | intro H; injection H as -> ->; auto].
Qed.

Definition eq_p_u    : prog := Seq Hd (Seq Hd Hd).
Definition eq_p_v    : prog := Seq Hd (Seq Hd Tl).
Definition eq_p_rest : prog := Seq Hd Tl.

Definition eq_step : prog :=
  IfL eq_p_u
      (IfL eq_p_v
           (Fork eq_p_rest Tl)
           (Fork (Quote L) (Quote ff_)))
      (IfL eq_p_v
           (Fork (Quote L) (Quote ff_))
           (Fork (Fork (Fork (Seq eq_p_u Hd) (Seq eq_p_v Hd))
                       (Fork (Fork (Seq eq_p_u Tl) (Seq eq_p_v Tl))
                             eq_p_rest))
                 Tl)).

Definition eq_tree : prog :=
  Seq (Fork (Fork Id (Quote L)) (Quote tt_))
      (Seq (While eq_step) Tl).

Local Ltac run_ht :=
  cbn [hd tl];
  lazymatch goal with
  | |- exec (Seq _ _) _ _ => eapply ex_seq; [run_ht | run_ht]
  | |- exec Hd _ _ => apply ex_hd
  | |- exec Tl _ _ => apply ex_tl
  | |- exec Id _ _ => apply ex_id
  | |- exec (Quote _) _ _ => apply ex_quote
  end.

Lemma eq_one_pair : forall u v rest z,
  (data_eqb u v = true ->
   exec (While eq_step) (N rest tt_) z ->
   exec (While eq_step) (N (N (N u v) rest) tt_) z) /\
  (data_eqb u v = false ->
   exec (While eq_step) (N (N (N u v) rest) tt_) (N L ff_)).
Proof.
  induction u as [| u1 IHu1 u2 IHu2]; intros [| v1 v2] rest z; simpl.
  - split.
    + intros _ Hrest. eapply ex_loop; [discriminate | | exact Hrest].
      unfold eq_step, eq_p_u, eq_p_v, eq_p_rest.
      apply ifL_true; [run_ht |].
      apply ifL_true; [run_ht |].
      apply ex_fork; [run_ht | apply ex_tl].
    + discriminate.
  - split; [discriminate | intros _].
    eapply ex_loop; [discriminate | | apply ex_stop; reflexivity].
    unfold eq_step, eq_p_u, eq_p_v, eq_p_rest.
    apply ifL_true; [run_ht |].
    eapply ifL_false; [run_ht | simpl; discriminate |].
    apply ex_fork; apply ex_quote.
  - split; [discriminate | intros _].
    eapply ex_loop; [discriminate | | apply ex_stop; reflexivity].
    unfold eq_step, eq_p_u, eq_p_v, eq_p_rest.
    eapply ifL_false; [run_ht | simpl; discriminate |].
    apply ifL_true; [run_ht |].
    apply ex_fork; apply ex_quote.
  - assert (Hbody : exec eq_step (N (N (N (N u1 u2) (N v1 v2)) rest) tt_)
                                 (N (N (N u1 v1) (N (N u2 v2) rest)) tt_)).
    { unfold eq_step, eq_p_u, eq_p_v, eq_p_rest.
      eapply ifL_false; [run_ht | simpl; discriminate |].
      eapply ifL_false; [run_ht | simpl; discriminate |].
      apply ex_fork; [| apply ex_tl].
      apply ex_fork.
      - apply ex_fork; run_ht.
      - apply ex_fork; [apply ex_fork; run_ht | run_ht]. }
    split.
    + intros Heq Hrest. apply andb_true_iff in Heq as [Heq1 Heq2].
      eapply ex_loop; [discriminate | exact Hbody |].
      apply (proj1 (IHu1 v1 (N (N u2 v2) rest) z) Heq1).
      exact (proj1 (IHu2 v2 rest z) Heq2 Hrest).
    + intro Hneq. eapply ex_loop; [discriminate | exact Hbody |].
      destruct (data_eqb u1 v1) eqn:E1.
      * simpl in Hneq.
        apply (proj1 (IHu1 v1 (N (N u2 v2) rest) (N L ff_)) E1).
        exact (proj2 (IHu2 v2 rest (N L ff_)) Hneq).
      * exact (proj2 (IHu1 v1 (N (N u2 v2) rest) (N L ff_)) E1).
Qed.

Lemma eq_tree_exec : forall a b,
  exec eq_tree (N a b) (enc_bool (data_eqb a b)).
Proof.
  intros a b. unfold eq_tree.
  eapply ex_seq.
  - apply ex_fork; [apply ex_fork; [apply ex_id | apply ex_quote] | apply ex_quote].
  - destruct (data_eqb a b) eqn:E.
    + eapply ex_seq.
      * apply (proj1 (eq_one_pair a b L (N L tt_)) E).
        apply ex_stop. reflexivity.
      * apply (ex_tl (N L tt_)).
    + eapply ex_seq.
      * exact (proj2 (eq_one_pair a b L (N L ff_)) E).
      * apply (ex_tl (N L ff_)).
Qed.

(** ---- List primitives in WhileLanguage: mem_list, len_le, rev_app ---- *)
Definition mem_step : prog :=
  IfB (Seq (Fork (Seq Hd Hd) (Seq Tl Hd)) eq_tree)
      (Fork (Quote L) (Fork (Seq Tl Hd) (Quote tt_)))
      (Fork (Seq Hd Tl) Tl).

Definition mem_list : prog :=
  Seq (Fork Tl (Fork Hd (Quote ff_)))
      (Seq (While mem_step) (Seq Tl Tl)).

Lemma mem_list_exec : forall {X : Type} (f : X -> data) (x : data) (xs : list X),
  exec mem_list (N x (enc_list f xs)) (enc_bool (existsb (data_eqb x) (map f xs))).
Proof.
  intros X f x xs. unfold mem_list.
  eapply ex_seq.
  - apply ex_fork; [apply ex_tl | apply ex_fork; [apply ex_hd | apply ex_quote]].
  - simpl.
    assert (Hloop : forall ys,
      exec (While mem_step) (N (enc_list f ys) (N x ff_))
           (N L (N x (enc_bool (existsb (data_eqb x) (map f ys)))))).
    { induction ys as [| y ys' IH]; simpl.
      - apply ex_stop. reflexivity.
      - eapply ex_loop; [discriminate | |].
        + unfold mem_step.
          eapply ifB_spec with (b := data_eqb (f y) x).
          * eapply ex_seq; [apply ex_fork; run_ht | apply eq_tree_exec].
          * instantiate (1 := if data_eqb (f y) x
                              then N L (N x tt_)
                              else N (enc_list f ys') (N x ff_)).
            destruct (data_eqb (f y) x).
            -- apply ex_fork; [apply ex_quote | apply ex_fork; [run_ht | apply ex_quote]].
            -- apply ex_fork; [run_ht | apply ex_tl].
        + assert (Esym : data_eqb (f y) x = data_eqb x (f y)).
          { destruct (data_eqb (f y) x) eqn:E1, (data_eqb x (f y)) eqn:E2; try reflexivity.
            - apply data_eqb_eq in E1. subst. rewrite (proj2 (data_eqb_eq (f y) (f y)) eq_refl) in E2. discriminate.
            - apply data_eqb_eq in E2. subst. rewrite (proj2 (data_eqb_eq (f y) (f y)) eq_refl) in E1. discriminate. }
          rewrite Esym. destruct (data_eqb x (f y)); simpl.
          * apply ex_stop. reflexivity.
          * exact IH. }
    eapply ex_seq; [apply Hloop |].
    eapply ex_seq; [apply ex_tl | apply ex_tl].
Qed.

Definition len_le_step : prog :=
  IfL (Seq Tl Hd)
      (Fork (Quote L) (Fork (Quote L) (Quote ff_)))
      (Fork (Seq Hd Tl) (Fork (Seq Tl (Seq Hd Tl)) (Quote tt_))).

Definition len_le : prog :=
  Seq (Fork Hd (Fork Tl (Quote tt_)))
      (Seq (While len_le_step) (Seq Tl Tl)).

Lemma len_le_exec : forall {X Y : Type} (f : X -> data) (g : Y -> data) (a : list X) (b : list Y),
  exec len_le (N (enc_list f a) (enc_list g b)) (enc_bool (Nat.leb (length a) (length b))).
Proof.
  intros X Y f g a b. unfold len_le.
  eapply ex_seq.
  - apply ex_fork; [apply ex_hd | apply ex_fork; [apply ex_tl | apply ex_quote]].
  - simpl.
    assert (Hloop : forall u v,
      exists rem,
        exec (While len_le_step) (N (enc_list f u) (N (enc_list g v) tt_))
             (N L (N rem (enc_bool (Nat.leb (length u) (length v)))))).
    { induction u as [| x u' IH]; intros [| y v']; simpl.
      - exists L. apply ex_stop. reflexivity.
      - exists (N (g y) (enc_list g v')). apply ex_stop. reflexivity.
      - exists L. eapply ex_loop; [discriminate | | apply ex_stop; reflexivity].
        unfold len_le_step. apply ifL_true; [run_ht |].
        apply ex_fork; [apply ex_quote | apply ex_fork; apply ex_quote].
      - destruct (IH v') as [rem Hrem]. exists rem.
        eapply ex_loop; [discriminate | | exact Hrem].
        unfold len_le_step. eapply ifL_false; [run_ht | simpl; discriminate |].
        apply ex_fork; [run_ht | apply ex_fork; [run_ht | apply ex_quote]]. }
    destruct (Hloop a b) as [rem Hrem].
    eapply ex_seq; [exact Hrem |].
    eapply ex_seq; [apply ex_tl | apply ex_tl].
Qed.

Definition rev_step : prog :=
  Fork (Seq Hd Tl) (Fork (Seq Hd Hd) Tl).

Definition rev_app : prog :=
  Seq (While rev_step) Tl.

Lemma rev_app_exec : forall {X : Type} (f : X -> data) (a b : list X),
  exec rev_app (N (enc_list f a) (enc_list f b)) (enc_list f (rev_append a b)).
Proof.
  intros X f a. unfold rev_app.
  assert (Hloop : forall u v,
    exec (While rev_step) (N (enc_list f u) (enc_list f v))
         (N L (enc_list f (rev_append u v)))).
  { induction u as [| x u' IH]; intro v; simpl.
    - apply ex_stop. reflexivity.
    - eapply ex_loop; [discriminate | | exact (IH (x :: v))].
      unfold rev_step. apply ex_fork; [run_ht | apply ex_fork; [run_ht | apply ex_tl]]. }
  intro b. eapply ex_seq; [apply Hloop | apply ex_tl].
Qed.

(** ---- Symbol-string encodings & CSGrammar BFS in WhileLanguage ---- *)
Fixpoint enc_nat (n : nat) : data :=
  match n with
  | O => L
  | S n' => N L (enc_nat n')
  end.

Lemma enc_nat_inj : forall m n, enc_nat m = enc_nat n -> m = n.
Proof.
  induction m as [| m IH]; intros [| n] H; simpl in H; try discriminate; [reflexivity |].
  injection H as H. f_equal. exact (IH n H).
Qed.

Definition enc_sym (s : sym nat) : data :=
  match s with
  | T b => N ff_ (enc_bool b)
  | NT v => N tt_ (enc_nat v)
  end.

Lemma enc_sym_inj : forall s1 s2, enc_sym s1 = enc_sym s2 -> s1 = s2.
Proof.
  intros [[|] | v1] [[|] | v2] H; unfold enc_sym, enc_bool, tt_, ff_ in H;
    try discriminate; try reflexivity.
  injection H as H. f_equal. exact (enc_nat_inj v1 v2 H).
Qed.

Definition enc_str : list (sym nat) -> data := enc_list enc_sym.

Lemma enc_str_inj : forall s1 s2, enc_str s1 = enc_str s2 -> s1 = s2.
Proof.
  induction s1 as [| x1 r1 IH]; intros [| x2 r2] H; simpl in H; try discriminate; [reflexivity |].
  injection H as Hx Hr. f_equal; [exact (enc_sym_inj x1 x2 Hx) | exact (IH r2 Hr)].
Qed.

Lemma existsb_enc_str : forall s vis,
  existsb (data_eqb (enc_str s)) (map enc_str vis) = in_bool str_eq_dec s vis.
Proof.
  intros s vis.
  destruct (in_bool str_eq_dec s vis) eqn:Ein.
  - apply (in_bool_iff str_eq_dec) in Ein.
    apply existsb_exists. exists (enc_str s). split.
    + apply in_map. exact Ein.
    + apply data_eqb_eq. reflexivity.
  - destruct (existsb (data_eqb (enc_str s)) (map enc_str vis)) eqn:Eex; [| reflexivity].
    apply existsb_exists in Eex as [d [Hd Heq]].
    apply in_map_iff in Hd as [s' [<- Hs']].
    apply data_eqb_eq in Heq. apply enc_str_inj in Heq. subst s'.
    assert (Ein' : in_bool str_eq_dec s vis = true) by (apply (in_bool_iff str_eq_dec); exact Hs').
    congruence.
Qed.

(** Convert enc_bits w into enc_str (map T w): *)
Definition map_T_step : prog :=
  Fork (Seq Hd Tl) (Fork (Fork (Quote ff_) (Seq Hd Hd)) Tl).

Definition map_T_prog : prog :=
  Seq (Fork Id (Quote L))
      (Seq (While map_T_step)
           (Seq Tl (Seq (Fork Id (Quote L)) rev_app))).

Lemma map_T_prog_exec : forall w,
  exec map_T_prog (enc_bits w) (enc_str (map (@T nat) w)).
Proof.
  intro w. unfold map_T_prog.
  eapply ex_seq; [apply ex_fork; [apply ex_id | apply ex_quote] |].
  assert (Hloop : forall u acc,
    exec (While map_T_step) (N (enc_bits u) (enc_str acc))
         (N L (enc_str (rev_append (map (@T nat) u) acc)))).
  { induction u as [| b u' IH]; intro acc; simpl.
    - apply ex_stop. reflexivity.
    - eapply ex_loop; [discriminate | | exact (IH (@T nat b :: acc))].
      unfold map_T_step.
      apply ex_fork; [run_ht | apply ex_fork; [apply ex_fork; [apply ex_quote | run_ht] | apply ex_tl]]. }
  eapply ex_seq; [apply (Hloop w []) |].
  eapply ex_seq; [apply ex_tl |].
  eapply ex_seq; [apply ex_fork; [apply ex_id | apply ex_quote] |].
  change L with (enc_str []).
  pose proof (rev_app_exec enc_sym (rev_append (map (@T nat) w) []) []) as Hr.
  unfold enc_str.
  assert (Erev : rev_append (rev_append (map (@T nat) w) []) [] = map (@T nat) w).
  { rewrite !rev_append_rev, !app_nil_r, rev_involutive. reflexivity. }
  rewrite Erev in Hr. exact Hr.
Qed.

(** Fixed-rule prefix stripper and RHS prepender: *)
Fixpoint prepend_rhs (rhs : list (sym nat)) : prog :=
  match rhs with
  | [] => Id
  | a :: rest => Fork (Quote (enc_sym a)) (prepend_rhs rest)
  end.

Lemma prepend_rhs_exec : forall rhs post,
  exec (prepend_rhs rhs) (enc_str post) (enc_str (rhs ++ post)).
Proof.
  induction rhs as [| a rest IH]; intro post; simpl.
  - apply ex_id.
  - apply ex_fork; [apply ex_quote | apply IH].
Qed.

Fixpoint strip_lhs (lhs : list (sym nat)) : prog :=
  match lhs with
  | [] => Fork (Quote tt_) Id
  | a :: rest =>
      IfL Id
          (Quote (N ff_ L))
          (IfB (Seq (Fork Hd (Quote (enc_sym a))) eq_tree)
               (Seq Tl (strip_lhs rest))
               (Quote (N ff_ L)))
  end.

Lemma strip_lhs_exec : forall lhs suf,
  exec (strip_lhs lhs) (enc_str suf)
       (match strip_prefix_sym lhs suf with
        | Some post => N tt_ (enc_str post)
        | None => N ff_ L
        end).
Proof.
  induction lhs as [| a rest IH]; intros [| x suf']; simpl.
  - apply ex_fork; [apply ex_quote | apply ex_id].
  - apply ex_fork; [apply ex_quote | apply ex_id].
  - apply ifL_true; [apply ex_id | apply ex_quote].
  - eapply ifL_false; [apply ex_id | simpl; discriminate |].
    eapply ifB_spec with (b := data_eqb (enc_sym x) (enc_sym a)).
    + eapply ex_seq; [apply ex_fork; [apply ex_hd | apply ex_quote] | apply eq_tree_exec].
    + destruct (sym_nat_eq_dec a x) as [-> | Hne].
      * rewrite (proj2 (data_eqb_eq (enc_sym x) (enc_sym x)) eq_refl).
        eapply ex_seq; [apply ex_tl | simpl; apply IH].
      * assert (Efalse : data_eqb (enc_sym x) (enc_sym a) = false).
        { destruct (data_eqb (enc_sym x) (enc_sym a)) eqn:E; [| reflexivity].
          apply data_eqb_eq in E. apply enc_sym_inj in E. exfalso; exact (Hne (eq_sym E)). }
        rewrite Efalse. apply ex_quote.
Qed.

(** All 1-step rewrites of s by a single rule (lhs, rhs): *)
Fixpoint rule_cands_walk (lhs rhs rev_pre suf : list (sym nat)) (out : list (list (sym nat)))
  : list (list (sym nat)) :=
  let out1 :=
    match strip_prefix_sym lhs suf with
    | Some post => rev_append rev_pre (rhs ++ post) :: out
    | None => out
    end in
  match suf with
  | [] => out1
  | h :: t => rule_cands_walk lhs rhs (h :: rev_pre) t out1
  end.

Lemma rule_cands_walk_iff : forall lhs rhs suf rev_pre out s',
  In s' (rule_cands_walk lhs rhs rev_pre suf out) <->
  (In s' out \/
   exists pre2 post, suf = pre2 ++ lhs ++ post /\
                     s' = rev_append rev_pre (pre2 ++ rhs ++ post)).
Proof.
  intros lhs rhs suf.
  induction suf as [| h t IH]; intros rev_pre out s'; simpl.
  - destruct (strip_prefix_sym lhs []) as [post |] eqn:Es.
    + apply strip_prefix_sym_iff in Es.
      split.
      * intros [<- | Hin]; [right; exists [], post; simpl; auto | left; exact Hin].
      * intros [Hin | [pre2 [p0 [E1 ->]]]]; [right; exact Hin |].
        symmetry in E1. apply app_eq_nil in E1 as [-> E1].
        apply app_eq_nil in E1 as [-> ->].
        symmetry in Es. apply app_eq_nil in Es as [_ ->].
        left; reflexivity.
    + split; [intro H; left; exact H |].
      intros [H | [pre2 [p0 [E1 _]]]]; [exact H |].
      symmetry in E1. apply app_eq_nil in E1 as [-> E1].
      assert (Es' : strip_prefix_sym lhs [] = Some p0)
        by (apply strip_prefix_sym_iff; symmetry; exact E1).
      congruence.
  - rewrite IH.
    set (out1 := match strip_prefix_sym lhs (h :: t) with
                 | Some post => rev_append rev_pre (rhs ++ post) :: out
                 | None => out
                 end).
    assert (Hout1 : In s' out1 <->
      (In s' out \/ exists post, h :: t = lhs ++ post /\ s' = rev_append rev_pre (rhs ++ post))).
    { unfold out1. destruct (strip_prefix_sym lhs (h :: t)) as [post |] eqn:Es.
      - apply strip_prefix_sym_iff in Es. simpl.
        split.
        + intros [<- | Hin]; [right; exists post; auto | left; exact Hin].
        + intros [Hin | [p0 [Ep0 ->]]]; [right; exact Hin |].
          rewrite Es in Ep0. apply app_inv_head in Ep0. subst p0. left; reflexivity.
      - split; [intro H; left; exact H |].
        intros [H | [p0 [Ep0 _]]]; [exact H |].
        apply strip_prefix_sym_iff in Ep0. congruence. }
    rewrite Hout1. split.
    + intros [[Hin | [post [Ep ->]]] | [pre2 [post [Et ->]]]].
      * left; exact Hin.
      * right; exists [], post; split; [exact Ep | reflexivity].
      * right; exists (h :: pre2), post; split; [subst t; reflexivity | simpl; reflexivity].
    + intros [Hin | [[| x pre2] [post [Eht ->]]]].
      * left; left; exact Hin.
      * left; right; exists post; split; [exact Eht | reflexivity].
      * simpl in Eht. injection Eht as <- Et.
        right; exists pre2, post; split; [exact Et | simpl; reflexivity].
Qed.

(** State of rule_cands_step: N flag (N rev_pre (N suf out)) *)
Definition rc_rev_pre : prog := Seq Tl Hd.
Definition rc_suf     : prog := Seq Tl (Seq Tl Hd).
Definition rc_out     : prog := Seq Tl (Seq Tl Tl).

Definition rule_cands_step (lhs rhs : list (sym nat)) : prog :=
  (* First evaluate m := strip_lhs lhs suf, pair with state: N m state *)
  Seq (Fork (Seq rc_suf (strip_lhs lhs)) Id)
      (* Compute out1 paired with state: N out1 state *)
      (Seq (Fork (IfB (Seq Hd Hd)
                      (Fork (Seq (Fork (Seq Tl rc_rev_pre)
                                       (Seq (Seq Hd Tl) (prepend_rhs rhs)))
                                 rev_app)
                            (Seq Tl rc_out))
                      (Seq Tl rc_out))
                 Tl)
           (* Now state is N out1 (N flag (N rev_pre (N suf out))); advance suf! *)
           (IfL (Seq Tl rc_suf)
                (Fork (Quote L)
                      (Fork (Seq Tl rc_rev_pre)
                            (Fork (Quote L) Hd)))
                (Fork (Quote tt_)
                      (Fork (Fork (Seq (Seq Tl rc_suf) Hd) (Seq Tl rc_rev_pre))
                            (Fork (Seq (Seq Tl rc_suf) Tl) Hd))))).

Definition rule_cands_prog (lhs rhs : list (sym nat)) : prog :=
  Seq (Fork (Quote tt_) (Fork (Quote L) (Fork Id (Quote L))))
      (Seq (While (rule_cands_step lhs rhs))
           rc_out).

Lemma rule_cands_prog_exec : forall lhs rhs s,
  exec (rule_cands_prog lhs rhs) (enc_str s)
       (enc_list enc_str (rule_cands_walk lhs rhs [] s [])).
Proof.
  intros lhs rhs s. unfold rule_cands_prog.
  eapply ex_seq.
  - apply ex_fork; [apply ex_quote | apply ex_fork; [apply ex_quote | apply ex_fork; [apply ex_id | apply ex_quote]]].
  - assert (Hloop : forall suf rev_pre out,
      exists f_rp,
        exec (While (rule_cands_step lhs rhs))
             (N tt_ (N (enc_str rev_pre) (N (enc_str suf) (enc_list enc_str out))))
             (N L (N f_rp (N L (enc_list enc_str (rule_cands_walk lhs rhs rev_pre suf out)))))).
    { induction suf as [| h t IH]; intros rev_pre out.
      - exists (enc_str rev_pre).
        pose proof (strip_lhs_exec lhs []) as Hsl.
        cbn [rule_cands_walk].
        destruct (strip_prefix_sym lhs []) as [post |] eqn:Es.
        + eapply ex_loop; [discriminate | | apply ex_stop; reflexivity].
          unfold rule_cands_step.
          eapply ex_seq.
          * apply ex_fork; [eapply ex_seq; [unfold rc_suf; run_ht | exact Hsl] | apply ex_id].
          * eapply ex_seq.
            -- apply ex_fork; [| apply ex_tl].
               eapply (ifB_spec _ _ _ _ true).
               ++ run_ht.
               ++ apply ex_fork; [| unfold rc_out; run_ht].
                  eapply ex_seq.
                  ** apply ex_fork.
                     --- unfold rc_rev_pre; run_ht.
                     --- eapply ex_seq; [run_ht | cbn [hd tl]; apply prepend_rhs_exec].
                  ** apply (rev_app_exec enc_sym rev_pre (rhs ++ post)).
            -- apply ifL_true; [unfold rc_suf; run_ht |].
               apply ex_fork; [apply ex_quote |].
               apply ex_fork; [unfold rc_rev_pre; run_ht |].
               apply ex_fork; [apply ex_quote | apply ex_hd].
        + eapply ex_loop; [discriminate | | apply ex_stop; reflexivity].
          unfold rule_cands_step.
          eapply ex_seq.
          * apply ex_fork; [eapply ex_seq; [unfold rc_suf; run_ht | exact Hsl] | apply ex_id].
          * eapply ex_seq.
            -- apply ex_fork; [| apply ex_tl].
               eapply (ifB_spec _ _ _ _ false).
               ++ run_ht.
               ++ unfold rc_out; run_ht.
            -- apply ifL_true; [unfold rc_suf; run_ht |].
               apply ex_fork; [apply ex_quote |].
               apply ex_fork; [unfold rc_rev_pre; run_ht |].
               apply ex_fork; [apply ex_quote | apply ex_hd].
      - set (out1 := match strip_prefix_sym lhs (h :: t) with
                     | Some post => rev_append rev_pre (rhs ++ post) :: out
                     | None => out
                     end).
        destruct (IH (h :: rev_pre) out1) as [f_rp Hrec].
        exists f_rp.
        pose proof (strip_lhs_exec lhs (h :: t)) as Hsl.
        cbn [rule_cands_walk]; fold out1.
        unfold out1 in Hrec |- *.
        destruct (strip_prefix_sym lhs (h :: t)) as [post |] eqn:Es.
        + eapply ex_loop; [discriminate | | exact Hrec].
          unfold rule_cands_step.
          eapply ex_seq.
          * apply ex_fork; [eapply ex_seq; [unfold rc_suf; run_ht | exact Hsl] | apply ex_id].
          * eapply ex_seq.
            -- apply ex_fork; [| apply ex_tl].
               eapply (ifB_spec _ _ _ _ true).
               ++ run_ht.
               ++ apply ex_fork; [| unfold rc_out; run_ht].
                  eapply ex_seq.
                  ** apply ex_fork.
                     --- unfold rc_rev_pre; run_ht.
                     --- eapply ex_seq; [run_ht | cbn [hd tl]; apply prepend_rhs_exec].
                  ** apply (rev_app_exec enc_sym rev_pre (rhs ++ post)).
            -- eapply ifL_false; [unfold rc_suf; run_ht | simpl; discriminate |].
               apply ex_fork; [apply ex_quote |].
               apply ex_fork; [apply ex_fork; [unfold rc_suf; run_ht | unfold rc_rev_pre; run_ht] |].
               apply ex_fork; [unfold rc_suf; run_ht | apply ex_hd].
        + eapply ex_loop; [discriminate | | exact Hrec].
          unfold rule_cands_step.
          eapply ex_seq.
          * apply ex_fork; [eapply ex_seq; [unfold rc_suf; run_ht | exact Hsl] | apply ex_id].
          * eapply ex_seq.
            -- apply ex_fork; [| apply ex_tl].
               eapply (ifB_spec _ _ _ _ false).
               ++ run_ht.
               ++ unfold rc_out; run_ht.
            -- eapply ifL_false; [unfold rc_suf; run_ht | simpl; discriminate |].
               apply ex_fork; [apply ex_quote |].
               apply ex_fork; [apply ex_fork; [unfold rc_suf; run_ht | unfold rc_rev_pre; run_ht] |].
               apply ex_fork; [unfold rc_suf; run_ht | apply ex_hd]. }
    destruct (Hloop s [] []) as [f_rp Hrun].
    eapply ex_seq; [exact Hrun | unfold rc_out; run_ht].
Qed.

(** ---- Bounded deduplicating insertion & outer BFS closure in WhileLanguage ---- *)
Definition flag_data (b : bool) : data := if b then tt_ else L.

Fixpoint add_bounded_coq (maxL : nat) (cands : list (list (sym nat)))
  (chg : bool) (vis : list (list (sym nat))) : bool * list (list (sym nat)) :=
  match cands with
  | [] => (chg, vis)
  | c :: rest =>
      if Nat.leb (length c) maxL && negb (in_bool str_eq_dec c vis)
      then add_bounded_coq maxL rest true (c :: vis)
      else add_bounded_coq maxL rest chg vis
  end.

(** State of add_bounded_step: N cands (N target (N flag vis)) *)
Definition ab_c      : prog := Seq Hd Hd.
Definition ab_rest   : prog := Seq Hd Tl.
Definition ab_target : prog := Seq Tl Hd.
Definition ab_flag   : prog := Seq Tl (Seq Tl Hd).
Definition ab_vis    : prog := Seq Tl (Seq Tl Tl).

Definition add_bounded_step : prog :=
  IfB (Seq (Fork ab_c ab_target) len_le)
      (IfB (Seq (Fork ab_c ab_vis) mem_list)
           (Fork ab_rest Tl)
           (Fork ab_rest (Fork ab_target (Fork (Quote tt_) (Fork ab_c ab_vis)))))
      (Fork ab_rest Tl).

Definition add_bounded_prog : prog :=
  Seq (While add_bounded_step) Tl.

Lemma add_bounded_prog_exec : forall cands target chg vis,
  let res := add_bounded_coq (length target) cands chg vis in
  exec add_bounded_prog
       (N (enc_list enc_str cands) (N (enc_str target) (N (flag_data chg) (enc_list enc_str vis))))
       (N (enc_str target) (N (flag_data (fst res)) (enc_list enc_str (snd res)))).
Proof.
  intros cands target. unfold add_bounded_prog.
  assert (Hloop : forall cs chg vis,
    let res := add_bounded_coq (length target) cs chg vis in
    exec (While add_bounded_step)
         (N (enc_list enc_str cs) (N (enc_str target) (N (flag_data chg) (enc_list enc_str vis))))
         (N L (N (enc_str target) (N (flag_data (fst res)) (enc_list enc_str (snd res)))))).
  { induction cs as [| c rest IH]; intros chg vis; simpl.
    - apply ex_stop. reflexivity.
    - eapply ex_loop; [discriminate | |].
      + unfold add_bounded_step.
        eapply ifB_spec with (b := Nat.leb (length c) (length target)).
        * eapply ex_seq; [apply ex_fork; [unfold ab_c; run_ht | unfold ab_target; run_ht]
                         | apply (len_le_exec enc_sym enc_sym c target)].
        * instantiate (1 :=
            if Nat.leb (length c) (length target) && negb (in_bool str_eq_dec c vis)
            then N (enc_list enc_str rest) (N (enc_str target) (N (flag_data true) (enc_list enc_str (c :: vis))))
            else N (enc_list enc_str rest) (N (enc_str target) (N (flag_data chg) (enc_list enc_str vis)))).
          destruct (Nat.leb (length c) (length target)) eqn:Ele; simpl.
          -- eapply ifB_spec with (b := in_bool str_eq_dec c vis).
             ++ eapply ex_seq; [apply ex_fork; [unfold ab_c; run_ht | unfold ab_vis; run_ht] |].
                rewrite <- (existsb_enc_str c vis).
                apply (mem_list_exec enc_str (enc_str c) vis).
             ++ destruct (in_bool str_eq_dec c vis); simpl.
                ** apply ex_fork; [unfold ab_rest; run_ht | apply ex_tl].
                ** apply ex_fork; [unfold ab_rest; run_ht |].
                   apply ex_fork; [unfold ab_target; run_ht |].
                   apply ex_fork; [apply ex_quote | apply ex_fork; [unfold ab_c; run_ht | unfold ab_vis; run_ht]].
          -- apply ex_fork; [unfold ab_rest; run_ht | apply ex_tl].
      + destruct (Nat.leb (length c) (length target) && negb (in_bool str_eq_dec c vis)); apply IH. }
  intros chg vis; simpl.
  eapply ex_seq; [apply Hloop | apply ex_tl].
Qed.

Fixpoint expand_rules_coq (rs : list (list (sym nat) * list (sym nat)))
  (maxL : nat) (s : list (sym nat)) (st : bool * list (list (sym nat)))
  : bool * list (list (sym nat)) :=
  match rs with
  | [] => st
  | (lhs, rhs) :: rest =>
      let cands := rule_cands_walk lhs rhs [] s [] in
      let st1 := add_bounded_coq maxL cands (fst st) (snd st) in
      expand_rules_coq rest maxL s st1
  end.

(** Input: N s (N target (N flag vis)) -> Output: N target (N flag' vis') *)
Fixpoint expand_rules_prog (rs : list (list (sym nat) * list (sym nat))) : prog :=
  match rs with
  | [] => Tl
  | (lhs, rhs) :: rest =>
      Seq (Fork Hd
                (Seq (Fork (Seq Hd (rule_cands_prog lhs rhs)) Tl)
                     add_bounded_prog))
          (expand_rules_prog rest)
  end.

Lemma expand_rules_prog_exec : forall rs target s chg vis,
  let res := expand_rules_coq rs (length target) s (chg, vis) in
  exec (expand_rules_prog rs)
       (N (enc_str s) (N (enc_str target) (N (flag_data chg) (enc_list enc_str vis))))
       (N (enc_str target) (N (flag_data (fst res)) (enc_list enc_str (snd res)))).
Proof.
  induction rs as [| [lhs rhs] rest IH]; intros target s chg vis; simpl.
  - apply ex_tl.
  - set (cands := rule_cands_walk lhs rhs [] s []).
    pose proof (add_bounded_prog_exec cands target chg vis) as Hab.
    cbv zeta in Hab.
    set (st1 := add_bounded_coq (length target) cands chg vis) in *.
    destruct st1 as [chg1 vis1]; simpl in Hab |- *.
    eapply ex_seq.
    + apply ex_fork; [apply ex_hd |].
      eapply ex_seq.
      * apply ex_fork; [eapply ex_seq; [apply ex_hd | apply rule_cands_prog_exec] | apply ex_tl].
      * exact Hab.
    + apply IH.
Qed.

Fixpoint expand_vis_coq (rs : list (list (sym nat) * list (sym nat)))
  (maxL : nat) (cur : list (list (sym nat))) (st : bool * list (list (sym nat)))
  : bool * list (list (sym nat)) :=
  match cur with
  | [] => st
  | s :: rest =>
      let st1 := expand_rules_coq rs maxL s st in
      expand_vis_coq rs maxL rest st1
  end.

(** Input: N target vis -> Output: N flag' (N target vis') *)
Definition expand_vis_step (rs : list (list (sym nat) * list (sym nat))) : prog :=
  Fork (Seq Hd Tl)
       (Seq (Fork (Seq Hd Hd) Tl)
            (expand_rules_prog rs)).

Definition expand_vis_prog (rs : list (list (sym nat) * list (sym nat))) : prog :=
  Seq (Fork Tl (Fork Hd (Fork (Quote L) Tl)))
      (Seq (While (expand_vis_step rs))
           (Seq Tl (Fork (Seq Tl Hd) (Fork Hd (Seq Tl Tl))))).

Lemma expand_vis_prog_exec : forall rs target vis,
  let res := expand_vis_coq rs (length target) vis (false, vis) in
  exec (expand_vis_prog rs)
       (N (enc_str target) (enc_list enc_str vis))
       (N (flag_data (fst res)) (N (enc_str target) (enc_list enc_str (snd res)))).
Proof.
  intros rs target vis. unfold expand_vis_prog.
  eapply ex_seq.
  - apply ex_fork; [apply ex_tl | apply ex_fork; [apply ex_hd | apply ex_fork; [apply ex_quote | apply ex_tl]]].
  - assert (Hloop : forall cur chg v0,
      let res := expand_vis_coq rs (length target) cur (chg, v0) in
      exec (While (expand_vis_step rs))
           (N (enc_list enc_str cur) (N (enc_str target) (N (flag_data chg) (enc_list enc_str v0))))
           (N L (N (enc_str target) (N (flag_data (fst res)) (enc_list enc_str (snd res)))))).
    { induction cur as [| s rest IH]; intros chg v0; simpl.
      - apply ex_stop. reflexivity.
      - pose proof (expand_rules_prog_exec rs target s chg v0) as Her.
        cbv zeta in Her.
        set (st1 := expand_rules_coq rs (length target) s (chg, v0)) in *.
        destruct st1 as [c1 v1]; simpl in Her |- *.
        eapply ex_loop; [discriminate | |].
        + unfold expand_vis_step.
          apply ex_fork; [run_ht |].
          eapply ex_seq; [apply ex_fork; [run_ht | apply ex_tl] |].
          exact Her.
        + apply IH. }
    eapply ex_seq; [apply (Hloop vis false vis) |].
    eapply ex_seq; [apply ex_tl |].
    apply ex_fork; [run_ht | apply ex_fork; [apply ex_hd | run_ht]].
Qed.

(** Invariants of add_bounded_coq / expand_rules_coq / expand_vis_coq: *)
Lemma add_bounded_coq_spec : forall maxL cands chg vis,
  NoDup vis ->
  let res := add_bounded_coq maxL cands chg vis in
  NoDup (snd res) /\
  (forall x, In x (snd res) <-> (In x vis \/ (In x cands /\ length x <= maxL))) /\
  (chg = true -> fst res = true) /\
  (fst res = false -> snd res = vis /\ forall x, In x cands -> length x <= maxL -> In x vis) /\
  (fst res = true -> chg = true \/ length vis < length (snd res)).
Proof.
  intros maxL cands.
  induction cands as [| c rest IH]; intros chg vis Hnd; simpl.
  - split; [exact Hnd | split; [| split; [intro H; exact H | split; [| intro H; left; exact H]]]].
    + intro x; split; [intro H; left; exact H | intros [H | [[] _]]; exact H].
    + intro Hf; split; [reflexivity | intros x [] _].
  - destruct (Nat.leb_spec (length c) maxL) as [Hle | Hgt].
    + destruct (in_bool str_eq_dec c vis) eqn:Ein; simpl.
      * apply (in_bool_iff str_eq_dec) in Ein.
        destruct (IH chg vis Hnd) as [R1 [R2 [R3 [R4 R5]]]].
        split; [exact R1 | split; [| split; [exact R3 | split; [| exact R5]]]].
        -- intro x. rewrite R2. split; [intros [H | [H1 H2]]; [left; exact H | right; split; [right; exact H1 | exact H2]]
                                       | intros [H | [[<- | H1] H2]]; [left; exact H | left; exact Ein | right; auto]].
        -- intro Hf. destruct (R4 Hf) as [Es Hcl]. split; [exact Es |].
           intros x [<- | Hx] Hxl; [exact Ein | exact (Hcl x Hx Hxl)].
      * assert (Hnin : ~ In c vis) by (intro H; apply (in_bool_iff str_eq_dec) in H; congruence).
        assert (Hnd' : NoDup (c :: vis)) by (constructor; assumption).
        destruct (IH true (c :: vis) Hnd') as [R1 [R2 [R3 [_ _]]]].
        pose proof (R3 eq_refl) as Ef1.
        assert (Hlen_inc : length (c :: vis) <= length (snd (add_bounded_coq maxL rest true (c :: vis)))).
        { apply NoDup_incl_length; [exact Hnd' | intros x Hx; apply R2; left; exact Hx]. }
        split; [exact R1 | split; [| split; [intros _; exact Ef1 | split]]].
        -- intro x. rewrite R2. simpl.
           split; [intros [[<- | H] | [H1 H2]]; [right; split; [left; reflexivity | exact Hle] | left; exact H | right; split; [right; exact H1 | exact H2]]
                  | intros [H | [[<- | H1] H2]]; [left; right; exact H | left; left; reflexivity | right; auto]].
        -- intro Hf; congruence.
        -- intros _; right; simpl in Hlen_inc; lia.
    + simpl. destruct (IH chg vis Hnd) as [R1 [R2 [R3 [R4 R5]]]].
      split; [exact R1 | split; [| split; [exact R3 | split; [| exact R5]]]].
      * intro x. rewrite R2. split; [intros [H | [H1 H2]]; [left; exact H | right; split; [right; exact H1 | exact H2]]
                                     | intros [H | [[<- | H1] H2]]; [left; exact H | lia | right; auto]].
      * intro Hf. destruct (R4 Hf) as [Es Hcl]. split; [exact Es |].
        intros x [<- | Hx] Hxl; [lia | exact (Hcl x Hx Hxl)].
Qed.

Lemma expand_rules_coq_spec : forall rs maxL s chg vis,
  NoDup vis ->
  let res := expand_rules_coq rs maxL s (chg, vis) in
  NoDup (snd res) /\
  (forall x, In x (snd res) <->
     (In x vis \/
      (length x <= maxL /\
       exists lhs rhs pre post, In (lhs, rhs) rs /\ s = pre ++ lhs ++ post /\ x = pre ++ rhs ++ post))) /\
  (chg = true -> fst res = true) /\
  (fst res = false -> snd res = vis /\
     forall lhs rhs pre post, In (lhs, rhs) rs -> s = pre ++ lhs ++ post ->
       length (pre ++ rhs ++ post) <= maxL -> In (pre ++ rhs ++ post) vis) /\
  (fst res = true -> chg = true \/ length vis < length (snd res)).
Proof.
  induction rs as [| [lhs rhs] rest IH]; intros maxL s chg vis Hnd; simpl.
  - split; [exact Hnd | split; [| split; [intro H; exact H | split; [| intro H; left; exact H]]]].
    + intro x; split; [intro H; left; exact H | intros [H | [_ [? [? [? [? [[] _]]]]]]]; exact H].
    + intro Hf; split; [reflexivity | intros ? ? ? ? []].
  - set (cands := rule_cands_walk lhs rhs [] s []).
    assert (Hcands_iff : forall x, In x cands <-> exists pre post, s = pre ++ lhs ++ post /\ x = pre ++ rhs ++ post).
    { intro x. unfold cands. rewrite rule_cands_walk_iff. simpl.
      split; [intros [[] | H]; exact H | intro H; right; exact H]. }
    destruct (add_bounded_coq_spec maxL cands chg vis Hnd) as [A1 [A2 [A3 [A4 A5]]]].
    set (st1 := add_bounded_coq maxL cands chg vis) in *.
    destruct (IH maxL s (fst st1) (snd st1) A1) as [B1 [B2 [B3 [B4 B5]]]].
    replace (expand_rules_coq rest maxL s st1) with (expand_rules_coq rest maxL s (fst st1, snd st1))
      by (destruct st1; reflexivity).
    split; [exact B1 | split; [| split; [intro Hc; exact (B3 (A3 Hc)) | split]]].
    + intro x. rewrite B2, A2, Hcands_iff.
      split.
      * intros [[H | [[pre [post [Es ->]]] Hle]] | [Hle [l0 [r0 [pre [post [Hr [Es ->]]]]]]]].
        -- left; exact H.
        -- right; split; [exact Hle | exists lhs, rhs, pre, post; auto].
        -- right; split; [exact Hle | exists l0, r0, pre, post; split; [right; exact Hr | auto]].
      * intros [H | [Hle [l0 [r0 [pre [post [[E | Hr] [Es ->]]]]]]]].
        -- left; left; exact H.
        -- injection E as <- <-. left; right; split; [exists pre, post; auto | exact Hle].
        -- right; split; [exact Hle | exists l0, r0, pre, post; auto].
    + intro Hbf.
      assert (Haf : fst st1 = false) by (destruct (fst st1) eqn:Ef; [pose proof (B3 eq_refl); congruence | reflexivity]).
      destruct (A4 Haf) as [Es1 Hcl1].
      destruct (B4 Hbf) as [Es2 Hcl2].
      rewrite Es1 in Hcl2.
      split; [congruence |].
      intros l0 r0 pre post [E | Hr] Es Hle.
      * injection E as <- <-. apply Hcl1; [apply Hcands_iff; exists pre, post; auto | exact Hle].
      * exact (Hcl2 l0 r0 pre post Hr Es Hle).
    + intro Hbt.
      assert (Hlen12 : length (snd st1) <= length (snd (expand_rules_coq rest maxL s (fst st1, snd st1)))).
      { apply NoDup_incl_length; [exact A1 | intros x Hx; apply B2; left; exact Hx]. }
      assert (Hlen01 : length vis <= length (snd st1)).
      { apply NoDup_incl_length; [exact Hnd | intros x Hx; apply A2; left; exact Hx]. }
      destruct (B5 Hbt) as [Hat | Hlt2].
      * destruct (A5 Hat) as [Hc | Hlt1]; [left; exact Hc | right; lia].
      * right; lia.
Qed.

Lemma expand_vis_coq_spec : forall G maxL cur chg vis,
  NoDup vis ->
  let res := expand_vis_coq (csg_rules G) maxL cur (chg, vis) in
  NoDup (snd res) /\
  (forall x, In x (snd res) <->
     (In x vis \/ (length x <= maxL /\ exists s, In s cur /\ csg_step G s x))) /\
  (chg = true -> fst res = true) /\
  (fst res = false -> snd res = vis /\
     forall s x, In s cur -> csg_step G s x -> length x <= maxL -> In x vis) /\
  (fst res = true -> chg = true \/ length vis < length (snd res)).
Proof.
  intros G maxL cur.
  induction cur as [| s rest IH]; intros chg vis Hnd; simpl.
  - split; [exact Hnd | split; [| split; [intro H; exact H | split; [| intro H; left; exact H]]]].
    + intro x; split; [intro H; left; exact H | intros [H | [_ [? [[] _]]]]; exact H].
    + intro Hf; split; [reflexivity | intros ? ? []].
  - destruct (expand_rules_coq_spec (csg_rules G) maxL s chg vis Hnd) as [A1 [A2 [A3 [A4 A5]]]].
    set (st1 := expand_rules_coq (csg_rules G) maxL s (chg, vis)) in *.
    destruct (IH (fst st1) (snd st1) A1) as [B1 [B2 [B3 [B4 B5]]]].
    replace (expand_vis_coq (csg_rules G) maxL rest st1) with (expand_vis_coq (csg_rules G) maxL rest (fst st1, snd st1))
      by (destruct st1; reflexivity).
    split; [exact B1 | split; [| split; [intro Hc; exact (B3 (A3 Hc)) | split]]].
    + intro x. rewrite B2, A2.
      split.
      * intros [[H | [Hle [lhs [rhs [pre [post [Hr [-> ->]]]]]]]] | [Hle [s0 [Hs0 Hst]]]].
        -- left; exact H.
        -- right; split; [exact Hle | exists (pre ++ lhs ++ post); split; [left; reflexivity | exact (csgs_rule G pre lhs rhs post Hr)]].
        -- right; split; [exact Hle | exists s0; split; [right; exact Hs0 | exact Hst]].
      * intros [H | [Hle [s0 [[<- | Hs0] Hst]]]].
        -- left; left; exact H.
        -- inversion Hst as [pre lhs rhs post Hr]; subst.
           left; right; split; [exact Hle | exists lhs, rhs, pre, post; auto].
        -- right; split; [exact Hle | exists s0; auto].
    + intro Hbf.
      assert (Haf : fst st1 = false) by (destruct (fst st1) eqn:Ef; [pose proof (B3 eq_refl); congruence | reflexivity]).
      destruct (A4 Haf) as [Es1 Hcl1].
      destruct (B4 Hbf) as [Es2 Hcl2].
      rewrite Es1 in Hcl2.
      split; [congruence |].
      intros s0 x [<- | Hs0] Hst Hle.
      * inversion Hst as [pre lhs rhs post Hr Es Ex]; subst x.
        apply (Hcl1 lhs rhs pre post Hr); [congruence | exact Hle].
      * exact (Hcl2 s0 x Hs0 Hst Hle).
    + intro Hbt.
      assert (Hlen12 : length (snd st1) <= length (snd (expand_vis_coq (csg_rules G) maxL rest (fst st1, snd st1)))).
      { apply NoDup_incl_length; [exact A1 | intros x Hx; apply B2; left; exact Hx]. }
      assert (Hlen01 : length vis <= length (snd st1)).
      { apply NoDup_incl_length; [exact Hnd | intros x Hx; apply A2; left; exact Hx]. }
      destruct (B5 Hbt) as [Hat | Hlt2].
      * destruct (A5 Hat) as [Hc | Hlt1]; [left; exact Hc | right; lia].
      * right; lia.
Qed.

(** Full WhileLanguage decider for any valid CSGrammar G: *)
Definition csg_nonempty_prog (G : CSGrammar) : prog :=
  Seq map_T_prog
      (Seq (Fork (Quote tt_)
                 (Fork Id (Quote (N (enc_str [@NT nat 0]) L))))
           (Seq (While (Seq Tl (expand_vis_prog (csg_rules G))))
                (Seq Tl mem_list))).

Definition csg_decider_prog (G : CSGrammar) : prog :=
  IfL Id
      (Quote (enc_bool (csg_allow_eps G)))
      (csg_nonempty_prog G).

Lemma csg_decider_prog_spec : forall G w,
  csg_valid G ->
  (exec (csg_decider_prog G) (enc_bits w) tt_ /\ csg_language G w) \/
  (exec (csg_decider_prog G) (enc_bits w) ff_ /\ ~ csg_language G w).
Proof.
  intros G [| b w'] Hval.
  - (* w = [] *)
    unfold csg_decider_prog, csg_language; simpl.
    destruct (csg_allow_eps G).
    + left; split; [apply ifL_true; [apply ex_id | apply ex_quote] | reflexivity].
    + right; split; [apply ifL_true; [apply ex_id | apply ex_quote] | discriminate].
  - (* w = b :: w' <> [] *)
    set (w := b :: w').
    set (target := map (@T nat) w).
    set (maxL := length target).
    assert (Hmax1 : 1 <= maxL) by (unfold maxL, target, w; simpl; lia).
    destruct Hval as [Hpos Hrules].
    set (U := all_strs_le (sym_univ (csg_nvars G)) maxL).
    (* Show the BFS While loop terminates at a closed vis: *)
    assert (Hbfs : forall fuel vis,
      NoDup vis ->
      In [@NT nat 0] vis ->
      (forall s, In s vis -> In s U) ->
      (forall s, In s vis -> csg_derives G [@NT nat 0] s) ->
      length U < fuel + length vis ->
      exists vis_fin,
        exec (While (Seq Tl (expand_vis_prog (csg_rules G))))
             (N tt_ (N (enc_str target) (enc_list enc_str vis)))
             (N L (N (enc_str target) (enc_list enc_str vis_fin))) /\
        (In target vis_fin <-> csg_derives G [@NT nat 0] target)).
    { induction fuel as [| f IH]; intros vis Hnd H0 Hu Hder Hbud.
      - exfalso. pose proof (NoDup_incl_length Hnd Hu). lia.
      - pose proof (expand_vis_coq_spec G maxL vis false vis Hnd) as [R_nd [R_in [_ [R_false R_true]]]].
        set (res := expand_vis_coq (csg_rules G) maxL vis (false, vis)) in *.
        pose proof (expand_vis_prog_exec (csg_rules G) target vis) as Hstep.
        fold maxL in Hstep. fold res in Hstep.
        destruct (fst res) eqn:Ef.
        + (* Progress made: length vis < length (snd res) *)
          destruct (R_true eq_refl) as [Hbad | Hlt]; [discriminate Hbad |].
          assert (H0' : In [@NT nat 0] (snd res)) by (apply R_in; left; exact H0).
          assert (Hu' : forall s, In s (snd res) -> In s U).
          { intros s Hs. apply R_in in Hs as [Hs | [Hle [s0 [Hs0 Hst]]]]; [exact (Hu s Hs) |].
            pose proof (Hu s0 Hs0) as Hs0u. apply all_strs_le_iff in Hs0u as [_ Hok0].
            destruct (csg_step_monotone G s0 s (conj Hpos Hrules) Hst) as [_ Hok].
            apply all_strs_le_iff. split; [exact Hle | exact (Hok Hok0)]. }
          assert (Hder' : forall s, In s (snd res) -> csg_derives G [@NT nat 0] s).
          { intros s Hs. apply R_in in Hs as [Hs | [_ [s0 [Hs0 Hst]]]]; [exact (Hder s Hs) |].
            exact (csg_derives_trans G [@NT nat 0] s0 s (Hder s0 Hs0)
                     (csgd_step G s0 s s Hst (csgd_refl G s))). }
          destruct (IH (snd res) R_nd H0' Hu' Hder' ltac:(lia)) as [vis_fin [Hrec Hiff]].
          exists vis_fin. split; [| exact Hiff].
          eapply ex_loop; [discriminate | | exact Hrec].
          eapply ex_seq; [apply ex_tl | simpl in Hstep; rewrite Ef in Hstep; exact Hstep].
        + (* Fixpoint reached: fst res = false -> flag_data false = L -> loop stops! *)
          destruct (R_false eq_refl) as [Evis Hclosed].
          exists vis. split.
          * eapply ex_loop; [discriminate | | apply ex_stop; reflexivity].
            eapply ex_seq; [apply ex_tl | simpl in Hstep; rewrite Ef, Evis in Hstep; exact Hstep].
          * split; [apply Hder |].
            intro Hdt.
            assert (Hwalk : forall s t,
              csg_derives G s t -> length t <= maxL -> In s vis -> In t vis).
            { intros s t H. induction H as [s | s1 s2 s3 Hst Hrest IHw]; intros Ht Hs1; [exact Hs1 |].
              apply (IHw Ht). apply (Hclosed s1 s2 Hs1 Hst).
              destruct (csg_derives_monotone G s2 s3 (conj Hpos Hrules) Hrest) as [H23 _]. lia. }
            exact (Hwalk [@NT nat 0] target Hdt (Nat.le_refl maxL) H0). }
    assert (Hnd0 : NoDup [[@NT nat 0]]) by (constructor; [intros [] | constructor]).
    assert (Hu0 : forall s, In s [[@NT nat 0]] -> In s U).
    { intros s [<- | []]. unfold U. apply all_strs_le_iff. simpl.
      rewrite andb_true_r. split; [exact Hmax1 | apply Nat.ltb_lt; lia]. }
    assert (Hd0 : forall s, In s [[@NT nat 0]] -> csg_derives G [@NT nat 0] s).
    { intros s [<- | []]; apply csgd_refl. }
    destruct (Hbfs (S (length U)) [[@NT nat 0]] Hnd0 (or_introl eq_refl) Hu0 Hd0 ltac:(lia))
      as [vis_fin [Hloop Hiff]].
    assert (Hexec_all : exec (csg_decider_prog G) (enc_bits w)
                             (enc_bool (in_bool str_eq_dec target vis_fin))).
    { unfold csg_decider_prog.
      eapply ifL_false; [apply ex_id | unfold w; simpl; discriminate |].
      unfold csg_nonempty_prog.
      eapply ex_seq; [apply map_T_prog_exec |].
      fold target.
      eapply ex_seq.
      - apply ex_fork; [apply ex_quote | apply ex_fork; [apply ex_id | apply ex_quote]].
      - change (N (enc_str [@NT nat 0]) L) with (enc_list enc_str [[@NT nat 0]]).
        eapply ex_seq; [exact Hloop |].
        eapply ex_seq; [apply ex_tl |].
        rewrite <- (existsb_enc_str target vis_fin).
        exact (mem_list_exec enc_str (enc_str target) vis_fin). }
    unfold csg_language; fold w; fold target.
    destruct (in_bool str_eq_dec target vis_fin) eqn:Ein.
    + left. split; [exact Hexec_all |].
      apply Hiff, (in_bool_iff str_eq_dec), Ein.
    + right. split; [exact Hexec_all |].
      intro Hdt. apply Hiff in Hdt. apply (in_bool_iff str_eq_dec) in Hdt. congruence.
Qed.

(** ★ EVERY CONTEXT-SENSITIVE LANGUAGE IS DECIDED BY A TOTAL WhileLanguage PROGRAM: *)
Theorem context_sensitive_is_while_decidable_bool : forall Lang,
  context_sensitive Lang -> while_decidable_bool Lang.
Proof.
  intros Lang [G [Hval Hlang]].
  exists (csg_decider_prog G). intro w.
  destruct (csg_decider_prog_spec G w Hval) as [[He HL] | [He HnL]].
  - left. split; [exact He | apply Hlang; exact HL].
  - right. split; [exact He | intro H; apply HnL, Hlang, H].
Qed.

Corollary context_sensitive_is_re_bool : forall Lang,
  context_sensitive Lang -> re_bool_lang Lang.
Proof.
  intros Lang Hcs.
  exact (while_decidable_bool_implies_re Lang (context_sensitive_is_while_decidable_bool Lang Hcs)).
Qed.

(** ---- Postfix tree serialization data <-> list bool in WhileLanguage ---- *)
Fixpoint ser_data (d : data) : list bool :=
  match d with
  | L => [false]
  | N a b => ser_data a ++ ser_data b ++ [true]
  end.

Definition ser_step : prog :=
  IfL (Seq Hd Hd)
      (Fork (Seq Hd Tl) (Fork (Quote ff_) Tl))
      (Fork (Fork (Seq (Seq Hd Hd) Tl)
                  (Fork (Seq (Seq Hd Hd) Hd) (Seq Hd Tl)))
            (Fork (Quote tt_) Tl)).

Definition ser_prog : prog :=
  Seq (Fork (Fork Id (Quote L)) (Quote L))
      (Seq (While ser_step) Tl).

Lemma ser_one_exec : forall d rest acc z,
  exec (While ser_step) (N rest (enc_bits (ser_data d ++ acc))) z ->
  exec (While ser_step) (N (N d rest) (enc_bits acc)) z.
Proof.
  induction d as [| a IHa b IHb]; intros rest acc z Hcont; simpl in *.
  - eapply ex_loop; [discriminate | | exact Hcont].
    unfold ser_step. apply ifL_true; [run_ht |].
    apply ex_fork; [run_ht | apply ex_fork; [apply ex_quote | apply ex_tl]].
  - eapply ex_loop; [discriminate | |].
    + unfold ser_step. eapply ifL_false; [run_ht | simpl; discriminate |].
      apply ex_fork.
      * apply ex_fork; [run_ht | apply ex_fork; run_ht].
      * apply ex_fork; [apply ex_quote | apply ex_tl].
    + apply (IHb (N a rest) (true :: acc)).
      apply (IHa rest (ser_data b ++ true :: acc)).
      repeat (rewrite <- app_assoc in Hcont). repeat rewrite <- app_assoc.
      simpl in Hcont |- *. exact Hcont.
Qed.

Lemma ser_prog_exec : forall d,
  exec ser_prog d (enc_bits (ser_data d)).
Proof.
  intro d. unfold ser_prog.
  eapply ex_seq; [apply ex_fork; [apply ex_fork; [apply ex_id | apply ex_quote] | apply ex_quote] |].
  eapply ex_seq.
  - change (Quote L) with (Quote (enc_bits [])).
    apply (ser_one_exec d L [] (N L (enc_bits (ser_data d ++ [])))).
    apply ex_stop. reflexivity.
  - rewrite app_nil_r. apply ex_tl.
Qed.

Fixpoint parse_bits (w : list bool) (stk : list data) : option (list data) :=
  match w with
  | [] => Some stk
  | false :: rest => parse_bits rest (L :: stk)
  | true :: rest =>
      match stk with
      | b :: a :: stk' => parse_bits rest (N a b :: stk')
      | _ => None
      end
  end.

Lemma parse_bits_ser : forall d rest stk,
  parse_bits (ser_data d ++ rest) stk = parse_bits rest (d :: stk).
Proof.
  induction d as [| a IHa b IHb]; intros rest stk; simpl; [reflexivity |].
  repeat rewrite <- app_assoc; simpl.
  rewrite IHa, IHb. reflexivity.
Qed.

Lemma parse_bits_roundtrip : forall d,
  parse_bits (ser_data d) [] = Some [d].
Proof.
  intro d. pose proof (parse_bits_ser d [] []) as H.
  rewrite app_nil_r in H. exact H.
Qed.

(** State of parse_step: N input (N ok stk), where ok = tt_ or ff_ *)
Definition ps_bit  : prog := Seq Hd Hd.
Definition ps_rest : prog := Seq Hd Tl.
Definition ps_ok   : prog := Seq Tl Hd.
Definition ps_stk  : prog := Seq Tl Tl.

Definition parse_step : prog :=
  IfB ps_bit
      (* bit = true: pop b, a from stk, push N a b *)
      (IfL ps_stk
           (Fork (Quote L) (Fork (Quote ff_) (Quote L)))
           (IfL (Seq ps_stk Tl)
                (Fork (Quote L) (Fork (Quote ff_) (Quote L)))
                (Fork ps_rest
                      (Fork ps_ok
                            (Fork (Fork (Seq (Seq ps_stk Tl) Hd) (Seq ps_stk Hd))
                                  (Seq (Seq ps_stk Tl) Tl))))))
      (* bit = false: push L onto stk *)
      (Fork ps_rest (Fork ps_ok (Fork (Quote L) ps_stk))).

Definition parse_prog : prog :=
  Seq (Fork Id (Fork (Quote tt_) (Quote L)))
      (Seq (While parse_step)
           (Seq Tl
                (* Now N ok stk: check ok = tt_ and stk = N d L -> N tt_ d, else N ff_ L *)
                (IfB Hd
                     (IfL Tl
                          (Quote (N ff_ L))
                          (IfL (Seq Tl Tl)
                               (Fork (Quote tt_) (Seq Tl Hd))
                               (Quote (N ff_ L))))
                     (Quote (N ff_ L))))).

Lemma parse_prog_exec : forall w,
  exec parse_prog (enc_bits w)
       (match parse_bits w [] with
        | Some [d] => N tt_ d
        | _ => N ff_ L
        end).
Proof.
  intro w. unfold parse_prog.
  eapply ex_seq; [apply ex_fork; [apply ex_id | apply ex_fork; [apply ex_quote | apply ex_quote]] |].
  assert (Hloop : forall u stk,
    exec (While parse_step) (N (enc_bits u) (N tt_ (enc_list (fun x => x) stk)))
         (match parse_bits u stk with
          | Some stk' => N L (N tt_ (enc_list (fun x => x) stk'))
          | None => N L (N ff_ L)
          end)).
  { induction u as [| [|] rest IH]; intro stk; simpl.
    - apply ex_stop. reflexivity.
    - (* bit = true *)
      destruct stk as [| d1 [| d2 stk']]; simpl.
      + eapply ex_loop; [discriminate | | apply ex_stop; reflexivity].
        unfold parse_step. eapply (ifB_spec _ _ _ _ true); [unfold ps_bit; run_ht |].
        apply ifL_true; [unfold ps_stk; run_ht |].
        apply ex_fork; [apply ex_quote | apply ex_fork; apply ex_quote].
      + eapply ex_loop; [discriminate | | apply ex_stop; reflexivity].
        unfold parse_step. eapply (ifB_spec _ _ _ _ true); [unfold ps_bit; run_ht |].
        eapply ifL_false; [unfold ps_stk; run_ht | simpl; discriminate |].
        apply ifL_true; [unfold ps_stk; run_ht |].
        apply ex_fork; [apply ex_quote | apply ex_fork; apply ex_quote].
      + eapply ex_loop; [discriminate | | apply (IH (N d2 d1 :: stk'))].
        unfold parse_step. eapply (ifB_spec _ _ _ _ true); [unfold ps_bit; run_ht |].
        eapply ifL_false; [unfold ps_stk; run_ht | simpl; discriminate |].
        eapply ifL_false; [unfold ps_stk; run_ht | simpl; discriminate |].
        apply ex_fork; [unfold ps_rest; run_ht |].
        apply ex_fork; [unfold ps_ok; run_ht |].
        apply ex_fork; [apply ex_fork; unfold ps_stk; run_ht | unfold ps_stk; run_ht].
    - (* bit = false *)
      eapply ex_loop; [discriminate | | apply (IH (L :: stk))].
      unfold parse_step. eapply (ifB_spec _ _ _ _ false); [unfold ps_bit; run_ht |].
      apply ex_fork; [unfold ps_rest; run_ht |].
      apply ex_fork; [unfold ps_ok; run_ht |].
      apply ex_fork; [apply ex_quote | unfold ps_stk; run_ht]. }
  eapply ex_seq; [apply (Hloop w []) |].
  destruct (parse_bits w []) as [[| d1 [| d2 stk']] |].
  - eapply ex_seq; [apply ex_tl |].
    eapply (ifB_spec _ _ _ _ true); [apply ex_hd |].
    apply ifL_true; [apply ex_tl | apply ex_quote].
  - eapply ex_seq; [apply ex_tl |].
    eapply (ifB_spec _ _ _ _ true); [apply ex_hd |].
    eapply ifL_false; [apply ex_tl | simpl; discriminate |].
    apply ifL_true; [run_ht |].
    apply ex_fork; [apply ex_quote | run_ht].
  - eapply ex_seq; [apply ex_tl |].
    eapply (ifB_spec _ _ _ _ true); [apply ex_hd |].
    eapply ifL_false; [apply ex_tl | simpl; discriminate |].
    eapply ifL_false; [run_ht | simpl; discriminate | apply ex_quote].
  - eapply ex_seq; [apply ex_tl |].
    eapply (ifB_spec _ _ _ _ false); [apply ex_hd | apply ex_quote].
Qed.

(** Diagonal halting language over bool lists: *)
Definition DiagHaltsBits (w : list bool) : Prop :=
  exists d : data, parse_bits w [] = Some [d] /\ DiagHalts d.

Lemma diag_halts_bits_is_re : re_bool_lang DiagHaltsBits.
Proof.
  exists (Seq parse_prog
              (IfB Hd
                   (Seq Tl (Seq (Fork Id Id) Univ))
                   Never)).
  intro w. unfold DiagHaltsBits.
  pose proof (parse_prog_exec w) as Hp.
  destruct (parse_bits w []) as [[| d1 [| d2 stk']] |] eqn:Ep.
  - split.
    + intros [d [Ed _]]; discriminate Ed.
    + intros [y Hy]. apply seq_inv in Hy as [u [Hu Hy]].
      assert (Eu : u = N ff_ L) by (eapply exec_det; [exact Hu | exact Hp]). subst u.
      unfold IfB in Hy.
      destruct (ifL_inv (Seq Hd Hd) Never (Seq Tl (Seq (Fork Id Id) Univ)) (N ff_ L) L y
                  (ex_seq _ _ _ _ _ (ex_hd _) (ex_hd _)) Hy) as [[_ Hnev] | [Hne _]].
      * exfalso; apply (never_diverges (N ff_ L)); exists y; exact Hnev.
      * exfalso; exact (Hne eq_refl).
  - split.
    + intros [d [Ed [y Hy]]]. injection Ed as <-.
      exists y. eapply ex_seq; [exact Hp |].
      eapply (ifB_spec _ _ _ _ true); [apply ex_hd |].
      eapply ex_seq; [apply ex_tl |].
      eapply ex_seq; [apply ex_fork; apply ex_id | exact Hy].
    + intros [y Hy]. apply seq_inv in Hy as [u [Hu Hy]].
      assert (Eu : u = N tt_ d1) by (eapply exec_det; [exact Hu | exact Hp]). subst u.
      unfold IfB in Hy.
      destruct (ifL_inv (Seq Hd Hd) Never (Seq Tl (Seq (Fork Id Id) Univ)) (N tt_ d1) (N L L) y
                  (ex_seq _ _ _ _ _ (ex_hd _) (ex_hd _)) Hy) as [[Hbad _] | [_ Hrun]];
        [discriminate Hbad |].
      apply seq_inv in Hrun as [d' [Hd' Hrun]].
      apply tl_inv in Hd'. simpl in Hd'. subst d'.
      apply seq_inv in Hrun as [p' [Hp' Hy']].
      apply fork_inv in Hp' as [a [b [-> [Ha Hb]]]].
      apply id_inv in Ha; apply id_inv in Hb; subst a b.
      exists d1. split; [reflexivity | exists y; exact Hy'].
  - split.
    + intros [d [Ed _]]; discriminate Ed.
    + intros [y Hy]. apply seq_inv in Hy as [u [Hu Hy]].
      assert (Eu : u = N ff_ L) by (eapply exec_det; [exact Hu | exact Hp]). subst u.
      unfold IfB in Hy.
      destruct (ifL_inv (Seq Hd Hd) Never (Seq Tl (Seq (Fork Id Id) Univ)) (N ff_ L) L y
                  (ex_seq _ _ _ _ _ (ex_hd _) (ex_hd _)) Hy) as [[_ Hnev] | [Hne _]].
      * exfalso; apply (never_diverges (N ff_ L)); exists y; exact Hnev.
      * exfalso; exact (Hne eq_refl).
  - split.
    + intros [d [Ed _]]; discriminate Ed.
    + intros [y Hy]. apply seq_inv in Hy as [u [Hu Hy]].
      assert (Eu : u = N ff_ L) by (eapply exec_det; [exact Hu | exact Hp]). subst u.
      unfold IfB in Hy.
      destruct (ifL_inv (Seq Hd Hd) Never (Seq Tl (Seq (Fork Id Id) Univ)) (N ff_ L) L y
                  (ex_seq _ _ _ _ _ (ex_hd _) (ex_hd _)) Hy) as [[_ Hnev] | [Hne _]].
      * exfalso; apply (never_diverges (N ff_ L)); exists y; exact Hnev.
      * exfalso; exact (Hne eq_refl).
Qed.

Lemma diag_halts_bits_not_while_decidable : ~ while_decidable_bool DiagHaltsBits.
Proof.
  intros [r Hr].
  assert (Hdec : decidable_data DiagHalts).
  { exists (Seq ser_prog r). intro d.
    pose proof (ser_prog_exec d) as Hser.
    destruct (Hr (ser_data d)) as [[He HL] | [He HnL]].
    - left. split.
      + eapply ex_seq; [exact Hser | exact He].
      + destruct HL as [d' [Ed' Hd']].
        rewrite parse_bits_roundtrip in Ed'. injection Ed' as <-. exact Hd'.
    - right. split.
      + eapply ex_seq; [exact Hser | exact He].
      + intro Hd. apply HnL. exists d. split; [apply parse_bits_roundtrip | exact Hd]. }
  apply complement_diag_halts_not_re.
  exact (decidable_implies_re _ (decidable_complement _ Hdec)).
Qed.

(** ★ STRICT INCLUSION: context_sensitive ⊊ re_bool_lang: *)
Theorem context_sensitive_strictly_inside_re_bool :
  (forall Lang, context_sensitive Lang -> re_bool_lang Lang) /\
  (exists Lang, re_bool_lang Lang /\ ~ context_sensitive Lang).
Proof.
  split; [exact context_sensitive_is_re_bool |].
  exists DiagHaltsBits. split; [exact diag_halts_bits_is_re |].
  intro Hcs.
  exact (diag_halts_bits_not_while_decidable
           (context_sensitive_is_while_decidable_bool DiagHaltsBits Hcs)).
Qed.

(** ★ FULL STRICT FOUR-RUNG CHOMSKY HIERARCHY (0 axioms):
      regular_recognized ⊊ fin_context_free ⊊ context_sensitive ⊊ re_bool_lang *)
Theorem chomsky_four_rungs_strict :
  ((forall Lang, regular_recognized Lang -> fin_context_free Lang) /\
   (exists Lang, fin_context_free Lang /\ ~ regular_recognized Lang)) /\
  ((forall Lang, fin_context_free Lang -> context_sensitive Lang) /\
   (exists Lang, context_sensitive Lang /\ ~ fin_context_free Lang)) /\
  ((forall Lang, context_sensitive Lang -> re_bool_lang Lang) /\
   (exists Lang, re_bool_lang Lang /\ ~ context_sensitive Lang)).
Proof.
  split; [exact regular_strictly_inside_fin_context_free |].
  split; [exact fin_context_free_strictly_inside_context_sensitive
         |exact context_sensitive_strictly_inside_re_bool].
Qed.
