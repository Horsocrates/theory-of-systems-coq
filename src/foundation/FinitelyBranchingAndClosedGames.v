(** * FinitelyBranchingAndClosedGames.v — Variable Finitely-Branching Gale-Stewart Games,
      Dual Closed and Clopen Infinite Games, and Countably-Branching Horizon Lower Bound
      (Part XVIII, Chapters 18.3 and 18.5)

    Elements: variable branching profiles b : nat -> nat (with 1 <= b n);
              positions p : list nat; strategies s, t : list nat -> nat;
              open payoffs W, closed safety trees Safe, horizon-modulus payoffs Payoff,
              and countably-branching open games over all natural-number moves
    Roles:    force_fb b W k p = backward-induction forcing in <= k moves for Player I;
              escape_fb b Safe k p = dual forcing in <= k moves for Player II in closed games;
              clopen horizon modulus N = game counterpart of TowerOfFloors.reads_a_beginning;
              cb_determined = strategic determinacy of countably-branching open games
    Rules:    1. Part I (Variable Finitely-Branching Open Games — Price LPO, 0 axioms):
                 Lifts OpenGameStrategies.v from binary moves (bool) to EVERY variable finite
                 branching profile b : nat -> nat (1 <= b n); cf. Sato (2021):
                 - Every finite horizon n is strategically determined for free (0 axioms);
                 - When forced at horizon n, Player I's winning strategy is computed;
                 - When never forced, Player II's defensive strategy is built under
                   YesNoChoice + WLPO via finite-branching Konig common-bound;
                 - Under YesNoChoice, full determinacy of b-branching open games is
                   equivalent to LPO (determinacy_of_fb_open_games_iff_LPO); the
                   direction from determinacy to LPO needs no premise.
              2. Part II (Dual Closed Games & 0-Axiom Clopen / Continuous Games, 0 axioms):
                 - In closed (Pi^0_1) games on finite branching b, roles swap: Player II's
                   escape strategy is computed with a known horizon, Player I's perpetual
                   survival strategy is built under YesNoChoice + WLPO, and under
                   YesNoChoice full determinacy is equivalent to LPO
                   (determinacy_of_fb_closed_games_iff_LPO);
                 - In clopen / modulus-bounded infinite games (fb_has_horizon_modulus N Payoff),
                   one of the two players has an explicitly computed winning strategy with
                   0 axioms, NO LPO, and NO YesNoChoice (clopen_fb_game_determined_0ax).
              3. Part III (Why Countably-Branching Open Games Are a Horizon Above LPO, 0 axioms):
                 Embedding every finite-depth game of QuantifierDepthLadder.v into a
                 countably-branching open game W_rung_game d g proves WITH NO EXTRA PREMISES
                 that strategic determinacy of countably-branching open games implies
                 EVERY arithmetic rung (countably_branching_open_determinacy_gives_all_rungs :
                 (forall W, fb_open_condition W -> cb_determined W) -> forall d, rung d),
                 in particular LPO, LPO_omega, and rung 3!

    Scope:    both equivalences with LPO hold under the premise YesNoChoice (it is
              used in the direction from LPO to determinacy).  The clopen theorem is
              for payoffs with a given horizon modulus N.  For countably-branching
              open games only a lower bound is proved: their determinacy implies
              every rung; nothing is proved from above.  A move outside the range
              b n is read as move 0 (clamp_move).

    STATUS: 40 Qed, 0 Defined, 0 Admitted, 0 axioms (Closed under the global context)
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import Arith Lia Bool List.
From ToS Require Import foundation.RoleLimitLadder foundation.QuantifierDepthLadder.
From ToS Require Import foundation.DeterminacyAscent.
From ToS Require Import combinatorics.InfinitePigeonholePrice.
From ToS Require Import cs.DecidableSelection.
From ToS Require Import settheory.NashWilliamsStepPriceAndKleeneBrouwer.
Import ListNotations.

Definition FBPos := list nat.
Definition FBStrat := FBPos -> nat.

(* ===================================================================== *)
(** ** 1. Variable finitely-branching Gale-Stewart open games (<-> LPO)  *)
(* ===================================================================== *)

Definition valid_branching (b : nat -> nat) : Prop := forall n : nat, 1 <= b n.

Definition clamp_move (b : nat -> nat) (p : FBPos) (m : nat) : nat :=
  if m <? b (length p) then m else 0.

Lemma clamp_move_lt : forall b p m,
  valid_branching b -> clamp_move b p m < b (length p).
Proof.
  intros b p m Hb. unfold clamp_move.
  destruct (Nat.ltb_spec m (b (length p))) as [Hlt | _]; [ exact Hlt | ].
  pose proof (Hb (length p)). lia.
Qed.

Lemma clamp_move_id : forall b p m,
  m < b (length p) -> clamp_move b p m = m.
Proof.
  intros b p m Hlt. unfold clamp_move.
  destruct (Nat.ltb_spec m (b (length p))); [ reflexivity | lia ].
Qed.

Fixpoint fb_play (b : nat -> nat) (s t : FBStrat) (k : nat) : FBPos :=
  match k with
  | O => []
  | S j =>
      let p := fb_play b s t j in
      let raw := if Nat.even (length p) then s p else t p in
      p ++ [clamp_move b p raw]
  end.

Lemma fb_play_length : forall b s t k, length (fb_play b s t k) = k.
Proof.
  intros b s t. induction k as [| k IH]; [ reflexivity | ].
  cbn [fb_play]. cbv zeta. rewrite length_app, IH. simpl. lia.
Qed.

Lemma fb_play_prefix : forall b s t k m,
  k <= m -> firstn k (fb_play b s t m) = fb_play b s t k.
Proof.
  intros b s t k m Hle.
  induction Hle as [| m Hle IH].
  - rewrite <- (fb_play_length b s t k) at 1. apply firstn_all.
  - cbn [fb_play]. cbv zeta.
    rewrite firstn_app, fb_play_length.
    replace (k - m) with 0 by lia.
    simpl. rewrite app_nil_r. exact IH.
Qed.

Definition fb_first_wins (b : nat -> nat) (W : FBPos -> bool) (s : FBStrat) : Prop :=
  forall t : FBStrat, exists k : nat, W (fb_play b s t k) = true.

Definition fb_second_wins (b : nat -> nat) (W : FBPos -> bool) (t : FBStrat) : Prop :=
  forall (s : FBStrat) (k : nat), W (fb_play b s t k) = false.

Definition fb_determined (b : nat -> nat) (W : FBPos -> bool) : Prop :=
  (exists s : FBStrat, fb_first_wins b W s) \/
  (exists t : FBStrat, fb_second_wins b W t).

Theorem fb_not_both_win : forall b W s t,
  fb_first_wins b W s -> fb_second_wins b W t -> False.
Proof.
  intros b W s t H1 H2.
  destruct (H1 t) as [k Hk]. rewrite (H2 s k) in Hk. discriminate.
Qed.

Definition fb_open_condition (W : FBPos -> bool) : Prop :=
  forall p q : FBPos, W p = true -> W (p ++ q) = true.

Fixpoint force_fb (b : nat -> nat) (W : FBPos -> bool) (k : nat) (p : FBPos) : bool :=
  W p ||
  match k with
  | O => false
  | S j =>
      if Nat.even (length p)
      then existsb (fun m => force_fb b W j (p ++ [m])) (seq 0 (b (length p)))
      else forallb (fun m => force_fb b W j (p ++ [m])) (seq 0 (b (length p)))
  end.

Lemma force_fb_unfold : forall b W k p,
  force_fb b W k p =
  W p ||
  match k with
  | O => false
  | S j =>
      if Nat.even (length p)
      then existsb (fun m => force_fb b W j (p ++ [m])) (seq 0 (b (length p)))
      else forallb (fun m => force_fb b W j (p ++ [m])) (seq 0 (b (length p)))
  end.
Proof. intros b W [| k] p; reflexivity. Qed.

Lemma force_fb_mono : forall b W k m p,
  k <= m -> force_fb b W k p = true -> force_fb b W m p = true.
Proof.
  intros b W k.
  induction k as [| k IH]; intros [| m] p Hle H; try lia; rewrite force_fb_unfold in H |- *.
  - exact H.
  - apply orb_true_iff in H. destruct H as [H | H]; [ rewrite H; reflexivity | discriminate ].
  - apply orb_true_iff in H. apply orb_true_iff.
    destruct H as [H | H]; [ left; exact H | right ].
    destruct (Nat.even (length p)).
    + apply existsb_exists in H. destruct H as [x [Hx Hfk]].
      apply existsb_exists. exists x. split; [ exact Hx | apply (IH m _ ltac:(lia) Hfk) ].
    + rewrite forallb_forall in H |- *.
      intros x Hx. exact (IH m _ ltac:(lia) (H x Hx)).
Qed.

Definition fb_strategy_I (b : nat -> nat) (W : FBPos -> bool) (n : nat) : FBStrat :=
  fun p =>
    match first_witness nat (fun m => force_fb b W (n - S (length p)) (p ++ [m]))
                            (seq 0 (b (length p))) with
    | Some m => m
    | None => 0
    end.

Lemma fb_forced_play : forall b W n,
  valid_branching b ->
  force_fb b W n [] = true ->
  forall t k, k <= n ->
    (exists j, j <= k /\ W (fb_play b (fb_strategy_I b W n) t j) = true) \/
    force_fb b W (n - k) (fb_play b (fb_strategy_I b W n) t k) = true.
Proof.
  intros b W n Hb H0 t.
  induction k as [| k IH]; intro Hk.
  - right. rewrite Nat.sub_0_r. exact H0.
  - destruct (IH ltac:(lia)) as [[j [Hj Hw]] | H]; [ left; exists j; split; [ lia | exact Hw ] | ].
    pose proof (fb_play_length b (fb_strategy_I b W n) t k) as Len.
    cbn [fb_play]. cbv zeta.
    set (p := fb_play b (fb_strategy_I b W n) t k) in *.
    replace (n - k) with (S (n - S k)) in H by lia.
    rewrite force_fb_unfold in H.
    apply orb_true_iff in H. destruct H as [H | H]; [ left; exists k; split; [ lia | exact H ] | right ].
    destruct (Nat.even (length p)) eqn:Ev.
    + unfold fb_strategy_I.
      replace (n - S (length p)) with (n - S k) by lia.
      apply existsb_exists in H.
      destruct (first_witness nat (fun m => force_fb b W (n - S k) (p ++ [m]))
                              (seq 0 (b (length p)))) as [m | ] eqn:Efw.
      * destruct (first_witness_sound nat (fun m0 => force_fb b W (n - S k) (p ++ [m0]))
                                      (seq 0 (b (length p))) m Efw) as [Hin Hfm].
        apply in_seq in Hin.
        rewrite clamp_move_id by lia. exact Hfm.
      * exfalso.
        exact (first_witness_complete nat (fun m0 => force_fb b W (n - S k) (p ++ [m0]))
                 (seq 0 (b (length p))) H Efw).
    + rewrite forallb_forall in H.
      apply H. apply in_seq.
      pose proof (clamp_move_lt b p (t p) Hb). lia.
Qed.

Theorem fb_forced_won_in_n_moves : forall b W n,
  valid_branching b ->
  force_fb b W n [] = true ->
  forall t, exists k, k <= n /\ W (fb_play b (fb_strategy_I b W n) t k) = true.
Proof.
  intros b W n Hb H0 t.
  destruct (fb_forced_play b W n Hb H0 t n (Nat.le_refl n)) as [X | X]; [ exact X | ].
  exists n. split; [ lia | ].
  rewrite Nat.sub_diag in X. simpl in X. rewrite orb_false_r in X. exact X.
Qed.

Definition fb_strategy_II_within (b : nat -> nat) (W : FBPos -> bool) (n : nat) : FBStrat :=
  fun p =>
    match first_witness nat (fun m => negb (force_fb b W (n - S (length p)) (p ++ [m])))
                            (seq 0 (b (length p))) with
    | Some m => m
    | None => 0
    end.

Theorem fb_unforced_held_for_n_moves : forall b W n,
  valid_branching b ->
  force_fb b W n [] = false ->
  forall s k, k <= n -> W (fb_play b s (fb_strategy_II_within b W n) k) = false.
Proof.
  intros b W n Hb H0 s.
  assert (Inv : forall k, k <= n -> force_fb b W (n - k) (fb_play b s (fb_strategy_II_within b W n) k) = false).
  { induction k as [| k IH]; intro Hk; [ rewrite Nat.sub_0_r; exact H0 | ].
    pose proof (IH ltac:(lia)) as H.
    pose proof (fb_play_length b s (fb_strategy_II_within b W n) k) as Len.
    cbn [fb_play]. cbv zeta.
    set (p := fb_play b s (fb_strategy_II_within b W n) k) in *.
    replace (n - k) with (S (n - S k)) in H by lia.
    rewrite force_fb_unfold in H.
    apply orb_false_iff in H. destruct H as [_ H].
    destruct (Nat.even (length p)) eqn:Ev.
    - destruct (force_fb b W (n - S k) (p ++ [clamp_move b p (s p)])) eqn:E; [ exfalso | reflexivity ].
      assert (Hex : existsb (fun m => force_fb b W (n - S k) (p ++ [m])) (seq 0 (b (length p))) = true).
      { apply existsb_exists. exists (clamp_move b p (s p)).
        split; [ apply in_seq; pose proof (clamp_move_lt b p (s p) Hb); lia | exact E ]. }
      congruence.
    - assert (Hex_neg : exists x, In x (seq 0 (b (length p))) /\
                        negb (force_fb b W (n - S k) (p ++ [x])) = true).
      { destruct (existsb (fun m => negb (force_fb b W (n - S k) (p ++ [m])))
                          (seq 0 (b (length p)))) eqn:En.
        - apply existsb_exists in En. exact En.
        - exfalso.
          assert (Hall : forallb (fun m => force_fb b W (n - S k) (p ++ [m]))
                                 (seq 0 (b (length p))) = true).
          { rewrite forallb_forall. intros x Hx.
            destruct (force_fb b W (n - S k) (p ++ [x])) eqn:Ex; [ reflexivity | exfalso ].
            assert (En' : existsb (fun m => negb (force_fb b W (n - S k) (p ++ [m])))
                                  (seq 0 (b (length p))) = true).
            { apply existsb_exists. exists x. split; [ exact Hx | rewrite Ex; reflexivity ]. }
            congruence. }
          congruence. }
      unfold fb_strategy_II_within.
      replace (n - S (length p)) with (n - S k) by lia.
      destruct (first_witness nat (fun m => negb (force_fb b W (n - S k) (p ++ [m])))
                              (seq 0 (b (length p)))) as [m | ] eqn:Efw.
      + destruct (first_witness_sound nat (fun m0 => negb (force_fb b W (n - S k) (p ++ [m0])))
                                      (seq 0 (b (length p))) m Efw) as [Hin Hneg].
        apply in_seq in Hin. apply negb_true_iff in Hneg.
        rewrite clamp_move_id by lia. exact Hneg.
      + exfalso.
        exact (first_witness_complete nat (fun m0 => negb (force_fb b W (n - S k) (p ++ [m0])))
                 (seq 0 (b (length p))) Hex_neg Efw). }
  intros k Hk. pose proof (Inv k Hk) as H.
  rewrite force_fb_unfold in H. apply orb_false_iff in H. exact (proj1 H).
Qed.

(** ★ Every finite horizon is strategically determined for free for ANY finite branching b! *)
Theorem fb_every_finite_horizon_is_free : forall b W n,
  valid_branching b ->
  (exists s, forall t, exists k, k <= n /\ W (fb_play b s t k) = true) \/
  (exists t, forall s k, k <= n -> W (fb_play b s t k) = false).
Proof.
  intros b W n Hb.
  destruct (force_fb b W n []) eqn:E; [ left | right ].
  - exists (fb_strategy_I b W n). exact (fb_forced_won_in_n_moves b W n Hb E).
  - exists (fb_strategy_II_within b W n). exact (fb_unforced_held_for_n_moves b W n Hb E).
Qed.

(** Konig common-horizon lemma for Player II's infinite defensive strategy! *)
Lemma force_fb_list_common_horizon : forall b W (p : FBPos) (l : list nat),
  (forall m, In m l -> ~ (forall k, force_fb b W k (p ++ [m]) = false)) ->
  ~ ~ (exists K, forall m, In m l -> force_fb b W K (p ++ [m]) = true).
Proof.
  intros b W p l.
  induction l as [| m rest IH]; intros Hno Hk.
  - apply Hk. exists 0. intros m [].
  - apply IH; [ intros x Hx; apply Hno; right; exact Hx | ].
    intros [K HK].
    apply (Hno m (or_introl eq_refl)).
    intro k. destruct (force_fb b W k (p ++ [m])) eqn:Ek; [ exfalso | reflexivity ].
    apply Hk. exists (k + K). intros x [<- | Hx].
    + exact (force_fb_mono b W k (k + K) (p ++ [m]) ltac:(lia) Ek).
    + exact (force_fb_mono b W K (k + K) (p ++ [x]) ltac:(lia) (HK x Hx)).
Qed.

Definition fb_strategy_II (b : nat -> nat) (safe : FBPos -> bool) : FBStrat :=
  fun p =>
    match first_witness nat (fun m => safe (p ++ [m])) (seq 0 (b (length p))) with
    | Some m => m
    | None => 0
    end.

Lemma fb_never_forced_stays : forall b W (safe : FBPos -> bool),
  valid_branching b ->
  (forall p, safe p = true <-> forall k, force_fb b W k p = false) ->
  (forall k, force_fb b W k [] = false) ->
  forall s n k, force_fb b W k (fb_play b s (fb_strategy_II b safe) n) = false.
Proof.
  intros b W safe Hb Hs H0 s.
  induction n as [| n IH]; intro k; [ exact (H0 k) | ].
  cbn [fb_play]. cbv zeta.
  set (p := fb_play b s (fb_strategy_II b safe) n) in *.
  destruct (Nat.even (length p)) eqn:Ev.
  - pose proof (IH (S k)) as H.
    rewrite force_fb_unfold, Ev in H.
    apply orb_false_iff in H. destruct H as [_ H].
    destruct (force_fb b W k (p ++ [clamp_move b p (s p)])) eqn:E; [ exfalso | reflexivity ].
    assert (Hex : existsb (fun m => force_fb b W k (p ++ [m])) (seq 0 (b (length p))) = true).
    { apply existsb_exists. exists (clamp_move b p (s p)).
      split; [ apply in_seq; pose proof (clamp_move_lt b p (s p) Hb); lia | exact E ]. }
    congruence.
  - assert (Hsafe_ex : exists m, In m (seq 0 (b (length p))) /\ safe (p ++ [m]) = true).
    { destruct (existsb (fun m => safe (p ++ [m])) (seq 0 (b (length p)))) eqn:Es.
      - apply existsb_exists in Es. exact Es.
      - exfalso.
        assert (Hno : forall m, In m (seq 0 (b (length p))) ->
                      ~ (forall j, force_fb b W j (p ++ [m]) = false)).
        { intros m Hm Hinf. apply Hs in Hinf.
          assert (Es' : existsb (fun x => safe (p ++ [x])) (seq 0 (b (length p))) = true).
          { apply existsb_exists. exists m. split; [ exact Hm | exact Hinf ]. }
          congruence. }
        apply (force_fb_list_common_horizon b W p (seq 0 (b (length p))) Hno).
        intros [K HK].
        pose proof (IH (S K)) as HSK.
        rewrite force_fb_unfold, Ev in HSK.
        apply orb_false_iff in HSK. destruct HSK as [_ Hfa].
        assert (Hfa_true : forallb (fun m => force_fb b W K (p ++ [m])) (seq 0 (b (length p))) = true).
        { rewrite forallb_forall. exact HK. }
        congruence. }
    unfold fb_strategy_II.
    destruct (first_witness nat (fun m => safe (p ++ [m])) (seq 0 (b (length p)))) as [m | ] eqn:Efw.
    + destruct (first_witness_sound nat (fun m0 => safe (p ++ [m0]))
                                    (seq 0 (b (length p))) m Efw) as [Hin Hsm].
      apply in_seq in Hin.
      rewrite clamp_move_id by lia.
      exact (proj1 (Hs (p ++ [m])) Hsm k).
    + exfalso.
      exact (first_witness_complete nat (fun m0 => safe (p ++ [m0]))
               (seq 0 (b (length p))) Hsafe_ex Efw).
Qed.

Lemma fb_safe_exists : forall b W,
  YesNoChoice -> WLPO ->
  exists safe : FBPos -> bool,
    forall p, safe p = true <-> forall k, force_fb b W k p = false.
Proof.
  intros b W AC wlpo.
  destruct (AC (fun c => forall k, force_fb b W k (TowerOfFloors.nats_of c) = false)) as [t Ht].
  { intro c. exact (wlpo (fun k => force_fb b W k (TowerOfFloors.nats_of c))). }
  exists (fun p => t (code_nat_list p)).
  intro p. rewrite (Ht (code_nat_list p)), nats_of_code_nat_list. reflexivity.
Qed.

Theorem fb_second_player_holds_under_WLPO : forall b W,
  valid_branching b ->
  YesNoChoice -> WLPO ->
  (forall k, force_fb b W k [] = false) ->
  exists t : FBStrat, fb_second_wins b W t.
Proof.
  intros b W Hb AC wlpo H0.
  destruct (fb_safe_exists b W AC wlpo) as [safe Hs].
  exists (fb_strategy_II b safe).
  intros s n. pose proof (fb_never_forced_stays b W safe Hb Hs H0 s n 0) as H.
  simpl in H. rewrite orb_false_r in H. exact H.
Qed.

Theorem fb_open_games_determined_under_LPO : forall b W,
  valid_branching b ->
  YesNoChoice -> LPO ->
  fb_determined b W.
Proof.
  intros b W Hb AC lpo.
  destruct (lpo (fun k => force_fb b W k [])) as [[n Hn] | H0].
  - left. exists (fb_strategy_I b W n). intro t.
    destruct (fb_forced_won_in_n_moves b W n Hb Hn t) as [k [_ Hk]].
    exists k. exact Hk.
  - right. exact (fb_second_player_holds_under_WLPO b W Hb AC (lpo_wlpo lpo) H0).
Qed.

Theorem determinacy_of_fb_open_games_gives_LPO : forall b,
  (forall W, fb_open_condition W -> fb_determined b W) -> LPO.
Proof.
  intros b Hdet g.
  assert (Hop : fb_open_condition (fun p : FBPos => fired_by g (length p))).
  { intros p q Hp. apply fired_by_spec in Hp. destruct Hp as [k [Hk Hg]].
    apply fired_by_spec. exists k. split; [ rewrite length_app; lia | exact Hg ]. }
  destruct (Hdet _ Hop) as [[s Hs] | [t Ht]].
  - left. destruct (Hs (fun _ => 0)) as [k Hk].
    apply fired_by_spec in Hk. destruct Hk as [n [_ Hn]].
    exists n. exact Hn.
  - right. intro n. destruct (g n) eqn:E; [ exfalso | reflexivity ].
    pose proof (Ht (fun _ => 0) n) as Hn. cbv beta in Hn.
    rewrite fb_play_length in Hn.
    assert (Hf : fired_by g n = true) by (apply fired_by_spec; exists n; split; [ lia | exact E ]).
    congruence.
Qed.

(** ★★ Open determinacy for arbitrary variable finite branching (0 axioms; cf. Sato 2021):
    for EVERY branching profile b with 1 <= b n, under YesNoChoice, strategic
    determinacy of all b-branching open games is equivalent to LPO. *)
Theorem determinacy_of_fb_open_games_iff_LPO : forall b : nat -> nat,
  valid_branching b ->
  YesNoChoice ->
  ((forall W, fb_open_condition W -> fb_determined b W) <-> LPO).
Proof.
  intros b Hb AC. split.
  - exact (determinacy_of_fb_open_games_gives_LPO b).
  - intros lpo W _. exact (fb_open_games_determined_under_LPO b W Hb AC lpo).
Qed.

(* ===================================================================== *)
(** ** 2. Dual Closed (Pi^0_1) Games & 0-Axiom Clopen (Delta^0_1) Games  *)
(* ===================================================================== *)

(** Closed game with safety condition Safe: Player I wins by keeping Safe true at EVERY stage;
    Player II wins by reaching Safe = false at SOME finite stage! *)
Definition fb_closed_first_wins (b : nat -> nat) (Safe : FBPos -> bool) (s : FBStrat) : Prop :=
  forall (t : FBStrat) (k : nat), Safe (fb_play b s t k) = true.

Definition fb_closed_second_wins (b : nat -> nat) (Safe : FBPos -> bool) (t : FBStrat) : Prop :=
  forall s : FBStrat, exists k : nat, Safe (fb_play b s t k) = false.

Definition fb_closed_determined (b : nat -> nat) (Safe : FBPos -> bool) : Prop :=
  (exists s : FBStrat, fb_closed_first_wins b Safe s) \/
  (exists t : FBStrat, fb_closed_second_wins b Safe t).

Definition fb_closed_condition (Safe : FBPos -> bool) : Prop :=
  forall p q : FBPos, Safe p = false -> Safe (p ++ q) = false.

(** Dual backward-induction escape measure for Player II (who moves at odd length). *)
Fixpoint escape_fb (b : nat -> nat) (Safe : FBPos -> bool) (k : nat) (p : FBPos) : bool :=
  negb (Safe p) ||
  match k with
  | O => false
  | S j =>
      if Nat.even (length p)
      then forallb (fun m => escape_fb b Safe j (p ++ [m])) (seq 0 (b (length p)))
      else existsb (fun m => escape_fb b Safe j (p ++ [m])) (seq 0 (b (length p)))
  end.

Lemma escape_fb_unfold : forall b Safe k p,
  escape_fb b Safe k p =
  negb (Safe p) ||
  match k with
  | O => false
  | S j =>
      if Nat.even (length p)
      then forallb (fun m => escape_fb b Safe j (p ++ [m])) (seq 0 (b (length p)))
      else existsb (fun m => escape_fb b Safe j (p ++ [m])) (seq 0 (b (length p)))
  end.
Proof. intros b Safe [| k] p; reflexivity. Qed.

Lemma escape_fb_mono : forall b Safe k m p,
  k <= m -> escape_fb b Safe k p = true -> escape_fb b Safe m p = true.
Proof.
  intros b Safe k.
  induction k as [| k IH]; intros [| m] p Hle H; try lia; rewrite escape_fb_unfold in H |- *.
  - exact H.
  - apply orb_true_iff in H. destruct H as [H | H]; [ rewrite H; reflexivity | discriminate ].
  - apply orb_true_iff in H. apply orb_true_iff.
    destruct H as [H | H]; [ left; exact H | right ].
    destruct (Nat.even (length p)).
    + rewrite forallb_forall in H |- *.
      intros x Hx. exact (IH m _ ltac:(lia) (H x Hx)).
    + apply existsb_exists in H. destruct H as [x [Hx Hfk]].
      apply existsb_exists. exists x. split; [ exact Hx | apply (IH m _ ltac:(lia) Hfk) ].
Qed.

(** In a closed game, Player II's winning strategy is COMPUTED with known horizon n! *)
Definition fb_closed_strategy_II (b : nat -> nat) (Safe : FBPos -> bool) (n : nat) : FBStrat :=
  fun p =>
    match first_witness nat (fun m => escape_fb b Safe (n - S (length p)) (p ++ [m]))
                            (seq 0 (b (length p))) with
    | Some m => m
    | None => 0
    end.

Theorem fb_closed_escaped_in_n_moves : forall b Safe n,
  valid_branching b ->
  escape_fb b Safe n [] = true ->
  forall s, exists k, k <= n /\ Safe (fb_play b s (fb_closed_strategy_II b Safe n) k) = false.
Proof.
  intros b Safe n Hb H0 s.
  assert (Hplay : forall k, k <= n ->
    (exists j, j <= k /\ Safe (fb_play b s (fb_closed_strategy_II b Safe n) j) = false) \/
    escape_fb b Safe (n - k) (fb_play b s (fb_closed_strategy_II b Safe n) k) = true).
  { induction k as [| k IH]; intro Hk; [ right; rewrite Nat.sub_0_r; exact H0 | ].
    destruct (IH ltac:(lia)) as [[j [Hj Hs0]] | H]; [ left; exists j; split; [ lia | exact Hs0 ] | ].
    pose proof (fb_play_length b s (fb_closed_strategy_II b Safe n) k) as Len.
    cbn [fb_play]. cbv zeta.
    set (p := fb_play b s (fb_closed_strategy_II b Safe n) k) in *.
    replace (n - k) with (S (n - S k)) in H by lia.
    rewrite escape_fb_unfold in H.
    apply orb_true_iff in H. destruct H as [H | H].
    - left. exists k. split; [ lia | apply negb_true_iff in H; exact H ].
    - right. destruct (Nat.even (length p)) eqn:Ev.
      + rewrite forallb_forall in H. apply H. apply in_seq.
        pose proof (clamp_move_lt b p (s p) Hb). lia.
      + unfold fb_closed_strategy_II.
        replace (n - S (length p)) with (n - S k) by lia.
        apply existsb_exists in H.
        destruct (first_witness nat (fun m => escape_fb b Safe (n - S k) (p ++ [m]))
                                (seq 0 (b (length p)))) as [m | ] eqn:Efw.
        * destruct (first_witness_sound nat (fun m0 => escape_fb b Safe (n - S k) (p ++ [m0]))
                                        (seq 0 (b (length p))) m Efw) as [Hin Hfm].
          apply in_seq in Hin. rewrite clamp_move_id by lia. exact Hfm.
        * exfalso.
          exact (first_witness_complete nat (fun m0 => escape_fb b Safe (n - S k) (p ++ [m0]))
                   (seq 0 (b (length p))) H Efw). }
  destruct (Hplay n (Nat.le_refl n)) as [X | X]; [ exact X | ].
  exists n. split; [ lia | ].
  rewrite Nat.sub_diag in X. simpl in X. rewrite orb_false_r in X.
  apply negb_true_iff in X. exact X.
Qed.

Lemma escape_fb_list_common_horizon : forall b Safe (p : FBPos) (l : list nat),
  (forall m, In m l -> ~ (forall k, escape_fb b Safe k (p ++ [m]) = false)) ->
  ~ ~ (exists K, forall m, In m l -> escape_fb b Safe K (p ++ [m]) = true).
Proof.
  intros b Safe p l.
  induction l as [| m rest IH]; intros Hno Hk.
  - apply Hk. exists 0. intros m [].
  - apply IH; [ intros x Hx; apply Hno; right; exact Hx | ].
    intros [K HK].
    apply (Hno m (or_introl eq_refl)).
    intro k. destruct (escape_fb b Safe k (p ++ [m])) eqn:Ek; [ exfalso | reflexivity ].
    apply Hk. exists (k + K). intros x [<- | Hx].
    + exact (escape_fb_mono b Safe k (k + K) (p ++ [m]) ltac:(lia) Ek).
    + exact (escape_fb_mono b Safe K (k + K) (p ++ [x]) ltac:(lia) (HK x Hx)).
Qed.

Definition fb_closed_strategy_I (b : nat -> nat) (safe : FBPos -> bool) : FBStrat :=
  fun p =>
    match first_witness nat (fun m => safe (p ++ [m])) (seq 0 (b (length p))) with
    | Some m => m
    | None => 0
    end.

Theorem fb_closed_first_player_holds_under_WLPO : forall b Safe,
  valid_branching b ->
  YesNoChoice -> WLPO ->
  (forall k, escape_fb b Safe k [] = false) ->
  exists s : FBStrat, fb_closed_first_wins b Safe s.
Proof.
  intros b Safe Hb AC wlpo H0.
  destruct (AC (fun c => forall k, escape_fb b Safe k (TowerOfFloors.nats_of c) = false)) as [t Ht].
  { intro c. exact (wlpo (fun k => escape_fb b Safe k (TowerOfFloors.nats_of c))). }
  pose (safe := fun p : FBPos => t (code_nat_list p)).
  assert (Hs : forall p, safe p = true <-> forall k, escape_fb b Safe k p = false).
  { intro p. unfold safe. rewrite (Ht (code_nat_list p)), nats_of_code_nat_list. reflexivity. }
  exists (fb_closed_strategy_I b safe).
  intros strat_II.
  assert (Inv : forall n k, escape_fb b Safe k (fb_play b (fb_closed_strategy_I b safe) strat_II n) = false).
  { induction n as [| n IH]; intro k; [ exact (H0 k) | ].
    cbn [fb_play]. cbv zeta.
    set (p := fb_play b (fb_closed_strategy_I b safe) strat_II n) in *.
    destruct (Nat.even (length p)) eqn:Ev.
    - assert (Hsafe_ex : exists m, In m (seq 0 (b (length p))) /\ safe (p ++ [m]) = true).
      { destruct (existsb (fun m => safe (p ++ [m])) (seq 0 (b (length p)))) eqn:Es.
        - apply existsb_exists in Es. exact Es.
        - exfalso.
          assert (Hno : forall m, In m (seq 0 (b (length p))) ->
                        ~ (forall j, escape_fb b Safe j (p ++ [m]) = false)).
          { intros m Hm Hinf. apply Hs in Hinf.
            assert (Es' : existsb (fun x => safe (p ++ [x])) (seq 0 (b (length p))) = true).
            { apply existsb_exists. exists m. split; [ exact Hm | exact Hinf ]. }
            congruence. }
          apply (escape_fb_list_common_horizon b Safe p (seq 0 (b (length p))) Hno).
          intros [K HK].
          pose proof (IH (S K)) as HSK.
          rewrite escape_fb_unfold, Ev in HSK.
          apply orb_false_iff in HSK. destruct HSK as [_ Hfa].
          assert (Hfa_true : forallb (fun m => escape_fb b Safe K (p ++ [m]))
                                     (seq 0 (b (length p))) = true).
          { rewrite forallb_forall. exact HK. }
          congruence. }
      unfold fb_closed_strategy_I.
      destruct (first_witness nat (fun m => safe (p ++ [m])) (seq 0 (b (length p)))) as [m | ] eqn:Efw.
      + destruct (first_witness_sound nat (fun m0 => safe (p ++ [m0]))
                                      (seq 0 (b (length p))) m Efw) as [Hin Hsm].
        apply in_seq in Hin. rewrite clamp_move_id by lia.
        exact (proj1 (Hs (p ++ [m])) Hsm k).
      + exfalso.
        exact (first_witness_complete nat (fun m0 => safe (p ++ [m0]))
                 (seq 0 (b (length p))) Hsafe_ex Efw).
    - pose proof (IH (S k)) as H.
      rewrite escape_fb_unfold, Ev in H.
      apply orb_false_iff in H. destruct H as [_ H].
      destruct (escape_fb b Safe k (p ++ [clamp_move b p (strat_II p)])) eqn:E; [ exfalso | reflexivity ].
      assert (Hex : existsb (fun m => escape_fb b Safe k (p ++ [m])) (seq 0 (b (length p))) = true).
      { apply existsb_exists. exists (clamp_move b p (strat_II p)).
        split; [ apply in_seq; pose proof (clamp_move_lt b p (strat_II p) Hb); lia | exact E ]. }
      congruence. }
  intro n. pose proof (Inv n 0) as Hn0.
  simpl in Hn0. rewrite orb_false_r in Hn0.
  apply negb_false_iff in Hn0. exact Hn0.
Qed.

Theorem determinacy_of_fb_closed_games_iff_LPO : forall b : nat -> nat,
  valid_branching b ->
  YesNoChoice ->
  ((forall Safe, fb_closed_condition Safe -> fb_closed_determined b Safe) <-> LPO).
Proof.
  intros b Hb AC. split.
  - intros Hdet g.
    assert (Hcl : fb_closed_condition (fun p : FBPos => negb (fired_by g (length p)))).
    { intros p q Hp. apply negb_false_iff in Hp. apply negb_false_iff.
      apply fired_by_spec in Hp. destruct Hp as [k [Hk Hg]].
      apply fired_by_spec. exists k. split; [ rewrite length_app; lia | exact Hg ]. }
    destruct (Hdet _ Hcl) as [[s Hs] | [t Ht]].
    + right. intro n. destruct (g n) eqn:E; [ exfalso | reflexivity ].
      pose proof (Hs (fun _ => 0) n) as Hn. cbv beta in Hn.
      rewrite fb_play_length in Hn.
      assert (Hf : fired_by g n = true) by (apply fired_by_spec; exists n; split; [ lia | exact E ]).
      rewrite Hf in Hn. discriminate.
    + left. destruct (Ht (fun _ => 0)) as [k Hk]. cbv beta in Hk.
      apply negb_false_iff in Hk. apply fired_by_spec in Hk.
      destruct Hk as [n [_ Hn]]. exists n. exact Hn.
  - intros lpo Safe _.
    destruct (lpo (fun k => escape_fb b Safe k [])) as [[n Hn] | H0].
    + right. exists (fb_closed_strategy_II b Safe n). intro s.
      destruct (fb_closed_escaped_in_n_moves b Safe n Hb Hn s) as [k [_ Hk]].
      exists k. exact Hk.
    + left. exact (fb_closed_first_player_holds_under_WLPO b Safe Hb AC (lpo_wlpo lpo) H0).
Qed.

(** --- 0-Axiom Clopen / Continuous Game Determinacy (bridging reads_a_beginning) --- *)

Definition fb_play_stream (b : nat -> nat) (s t : FBStrat) (i : nat) : nat :=
  nth i (fb_play b s t (S i)) 0.

Lemma fb_play_stream_at_horizon : forall b s t N i,
  i < N -> fb_play_stream b s t i = nth i (fb_play b s t N) 0.
Proof.
  intros b s t N i Hi. unfold fb_play_stream.
  pose proof (fb_play_prefix b s t (S i) N ltac:(lia)) as Hpref.
  rewrite <- Hpref, nth_firstn.
  destruct (Nat.ltb_spec i (S i)); [ reflexivity | lia ].
Qed.

Definition fb_has_horizon_modulus (N : nat) (Payoff : (nat -> nat) -> bool) : Prop :=
  forall alpha beta : nat -> nat,
    (forall i : nat, i < N -> alpha i = beta i) ->
    Payoff alpha = Payoff beta.

(** ★ 0-Axiom Clopen Gale-Stewart Determinacy (NO LPO, NO YesNoChoice!):
    Whenever Payoff reads a finite prefix of length N (as in TowerOfFloors.reads_a_beginning),
    the infinite game is strategically determined by pure backward induction! *)
Theorem clopen_fb_game_determined_0ax :
  forall (b : nat -> nat) (N : nat) (Payoff : (nat -> nat) -> bool),
    valid_branching b ->
    fb_has_horizon_modulus N Payoff ->
    (exists s : FBStrat, forall t : FBStrat, Payoff (fb_play_stream b s t) = true) \/
    (exists t : FBStrat, forall s : FBStrat, Payoff (fb_play_stream b s t) = false).
Proof.
  intros b N Payoff Hb Hmod.
  pose (W_N := fun p : FBPos => (N <=? length p) && Payoff (fun i => nth i p 0)).
  destruct (fb_every_finite_horizon_is_free b W_N N Hb) as [[s Hs] | [t Ht]].
  - left. exists s. intro t.
    destruct (Hs t) as [k [Hkn Hw]].
    unfold W_N in Hw. apply andb_true_iff in Hw. destruct Hw as [Hlen Hpay].
    apply Nat.leb_le in Hlen.
    rewrite fb_play_length in Hlen.
    assert (k = N) as -> by lia.
    rewrite <- Hpay. apply Hmod.
    intros i Hi. exact (fb_play_stream_at_horizon b s t N i Hi).
  - right. exists t. intro s.
    pose proof (Ht s N (Nat.le_refl N)) as Hw.
    unfold W_N in Hw. rewrite fb_play_length, Nat.leb_refl in Hw. simpl in Hw.
    rewrite <- Hw. apply Hmod.
    intros i Hi. exact (fb_play_stream_at_horizon b s t N i Hi).
Qed.

(* ===================================================================== *)
(** ** 3. Countably-branching open games exceed every finite rung d      *)
(* ===================================================================== *)

Fixpoint cb_play (s t : FBStrat) (k : nat) : FBPos :=
  match k with
  | O => []
  | S j =>
      let p := cb_play s t j in
      p ++ [if Nat.even (length p) then s p else t p]
  end.

Lemma cb_play_length : forall s t k, length (cb_play s t k) = k.
Proof.
  intros s t. induction k as [| k IH]; [ reflexivity | ].
  cbn [cb_play]. cbv zeta. rewrite length_app, IH. simpl. lia.
Qed.

Definition cb_first_wins (W : FBPos -> bool) (s : FBStrat) : Prop :=
  forall t : FBStrat, exists k : nat, W (cb_play s t k) = true.

Definition cb_second_wins (W : FBPos -> bool) (t : FBStrat) : Prop :=
  forall (s : FBStrat) (k : nat), W (cb_play s t k) = false.

Definition cb_determined (W : FBPos -> bool) : Prop :=
  (exists s : FBStrat, cb_first_wins W s) \/
  (exists t : FBStrat, cb_second_wins W t).

(** Generalized subgame play starting from an existing history prefix h! *)
Fixpoint cb_play_from (h : FBPos) (s t : FBStrat) (r : nat) : FBPos :=
  match r with
  | O => h
  | S r' =>
      let m := if Nat.even (length h) then s h else t h in
      cb_play_from (h ++ [m]) s t r'
  end.

Lemma cb_play_from_snoc : forall h s t r,
  cb_play_from h s t (S r) =
  let p := cb_play_from h s t r in
  p ++ [if Nat.even (length p) then s p else t p].
Proof.
  intros h s t r. revert h.
  induction r as [| r IH]; intro h; [ reflexivity | ].
  cbn [cb_play_from].
  exact (IH (h ++ [if Nat.even (length h) then s h else t h])).
Qed.

Lemma cb_play_eq_from_nil : forall s t k,
  cb_play s t k = cb_play_from [] s t k.
Proof.
  intros s t. induction k as [| k IH]; [ reflexivity | ].
  rewrite cb_play_from_snoc. cbn [cb_play]. rewrite IH. reflexivity.
Qed.

Lemma cb_play_from_length : forall h s t r,
  length (cb_play_from h s t r) = length h + r.
Proof.
  intros h s t r. revert h.
  induction r as [| r IH]; intro h; [ cbn [cb_play_from]; lia | ].
  cbn [cb_play_from]. rewrite IH, length_app. simpl. lia.
Qed.

Lemma cb_play_from_prefix : forall h s t r,
  exists suffix, cb_play_from h s t r = h ++ suffix.
Proof.
  intros h s t r. revert h.
  induction r as [| r IH]; intro h.
  - exists []. symmetry. apply app_nil_r.
  - cbn [cb_play_from].
    destruct (IH (h ++ [if Nat.even (length h) then s h else t h])) as [suf Esuf].
    exists ((if Nat.even (length h) then s h else t h) :: suf).
    rewrite Esuf, <- app_assoc. reflexivity.
Qed.

(** Open payoff encoding a finite-depth game g of length d from QuantifierDepthLadder.v! *)
Definition W_depth (d : nat) (g : list nat -> bool) (p : FBPos) : bool :=
  (d <=? length p) && g (rev (firstn d p)).

Lemma W_depth_is_open : forall d g, fb_open_condition (W_depth d g).
Proof.
  intros d g p q Hp. unfold W_depth in *.
  apply andb_true_iff in Hp. destruct Hp as [Hlen Hg].
  apply Nat.leb_le in Hlen.
  apply andb_true_iff. split.
  - apply Nat.leb_le. rewrite length_app. lia.
  - rewrite firstn_app.
    replace (d - length p) with 0 by lia.
    simpl. rewrite app_nil_r. exact Hg.
Qed.

Lemma firstn_app_exact : forall {A : Type} (l1 l2 : list A),
  firstn (length l1) (l1 ++ l2) = l1.
Proof.
  intros A l1 l2.
  rewrite firstn_app, Nat.sub_diag. simpl.
  rewrite firstn_all, app_nil_r. reflexivity.
Qed.

(** Replacing a strategy's move at exact position h without changing moves at longer positions. *)
Definition override_at (h : FBPos) (x : nat) (strat : FBStrat) : FBStrat :=
  fun p => if list_eq_dec Nat.eq_dec p h then x else strat p.

Lemma cb_play_from_override_longer : forall h0 x s t h r,
  length h0 < length h ->
  cb_play_from h (override_at h0 x s) t r = cb_play_from h s t r /\
  cb_play_from h s (override_at h0 x t) r = cb_play_from h s t r.
Proof.
  intros h0 x s t h r. revert h.
  induction r as [| r IH]; intros h Hlen; [ split; reflexivity | ].
  assert (Hne : h <> h0) by (intro E; subst; lia).
  cbn [cb_play_from].
  unfold override_at at 1 3.
  destruct (list_eq_dec Nat.eq_dec h h0); [ contradiction | ].
  apply IH. rewrite length_app. simpl. lia.
Qed.

(** Parity alignment with QuantifierDepthLadder.wins:
    In `QuantifierDepthLadder.wins d g []`, each quantifier step flips negation (`exists x, ~ wins ...`),
    so after `d` moves `p = [x0; ...; x_{d-1}]` (stored in reverse as `rev p` by `wins`),
    Player I wins iff `g (rev p) = Nat.even d`. *)

Definition W_rung_game (d : nat) (g : list nat -> bool) (p : FBPos) : bool :=
  (d <=? length p) && Bool.eqb (g (rev (firstn d p))) (Nat.even d).

Lemma W_rung_game_is_open : forall d g, fb_open_condition (W_rung_game d g).
Proof.
  intros d g p q Hp. unfold W_rung_game in *.
  apply andb_true_iff in Hp. destruct Hp as [Hlen Hg].
  apply Nat.leb_le in Hlen.
  apply andb_true_iff. split.
  - apply Nat.leb_le. rewrite length_app. lia.
  - rewrite firstn_app.
    replace (d - length p) with 0 by lia.
    simpl. rewrite app_nil_r. exact Hg.
Qed.

Lemma cb_strategy_I_extracts_wins :
  forall (r : nat) (g : list nat -> bool) (h : FBPos) (s : FBStrat),
    (Nat.even (length h) = true ->
       (forall t : FBStrat, g (rev (cb_play_from h s t r)) = Nat.even (length h + r)) ->
       wins r g (rev h)) /\
    (Nat.even (length h) = false ->
       (forall t : FBStrat, g (rev (cb_play_from h s t r)) = Nat.even (length h + r)) ->
       ~ wins r g (rev h)).
Proof.
  induction r as [| r IH]; intros g h s.
  - rewrite Nat.add_0_r. cbn [cb_play_from wins]. split; intros Hev Hplay.
    + pose proof (Hplay (fun _ => 0)) as H0. rewrite Hev in H0. exact H0.
    + pose proof (Hplay (fun _ => 0)) as H0. rewrite Hev in H0. rewrite H0. discriminate.
  - split; intros Hev Hplay.
    + (* Even length h: Player I plays s h! *)
      exists (s h).
      assert (Hodd : Nat.even (length (h ++ [s h])) = false).
      { rewrite length_app. simpl. rewrite Nat.add_1_r, Nat.even_succ, <- Nat.negb_even, Hev.
        reflexivity. }
      assert (Hrew : rev (h ++ [s h]) = s h :: rev h) by apply rev_unit.
      rewrite <- Hrew.
      apply (proj2 (IH g (h ++ [s h]) s) Hodd).
      intro t.
      pose proof (Hplay t) as Ht.
      cbn [cb_play_from] in Ht. rewrite Hev in Ht.
      rewrite length_app. simpl.
      replace (length h + 1 + r) with (length h + S r) by lia.
      exact Ht.
    + (* Odd length h: Player II can play ANY x via override_at h x! *)
      intros [x Hx]. apply Hx.
      assert (Heven' : Nat.even (length (h ++ [x])) = true).
      { rewrite length_app. simpl. rewrite Nat.add_1_r, Nat.even_succ, <- Nat.negb_even, Hev.
        reflexivity. }
      assert (Hrew : rev (h ++ [x]) = x :: rev h) by apply rev_unit.
      rewrite <- Hrew.
      apply (proj1 (IH g (h ++ [x]) s) Heven').
      intro t.
      pose proof (Hplay (override_at h x t)) as Ht.
      cbn [cb_play_from] in Ht. rewrite Hev in Ht.
      unfold override_at at 1 in Ht.
      destruct (list_eq_dec Nat.eq_dec h h) as [_ | Hne]; [ | exfalso; apply Hne; reflexivity ].
      rewrite (proj2 (cb_play_from_override_longer h x s t (h ++ [x]) r ltac:(rewrite length_app; simpl; lia))) in Ht.
      rewrite length_app. simpl.
      replace (length h + 1 + r) with (length h + S r) by lia.
      exact Ht.
Qed.

Lemma cb_strategy_II_refutes_wins :
  forall (r : nat) (g : list nat -> bool) (h : FBPos) (t : FBStrat),
    (Nat.even (length h) = true ->
       (forall s : FBStrat, g (rev (cb_play_from h s t r)) = negb (Nat.even (length h + r))) ->
       ~ wins r g (rev h)) /\
    (Nat.even (length h) = false ->
       (forall s : FBStrat, g (rev (cb_play_from h s t r)) = negb (Nat.even (length h + r))) ->
       wins r g (rev h)).
Proof.
  induction r as [| r IH]; intros g h t.
  - rewrite Nat.add_0_r. cbn [cb_play_from wins]. split; intros Hev Hplay.
    + pose proof (Hplay (fun _ => 0)) as H0. rewrite Hev in H0. simpl in H0.
      rewrite H0. discriminate.
    + pose proof (Hplay (fun _ => 0)) as H0. rewrite Hev in H0. exact H0.
  - split; intros Hev Hplay.
    + (* Even length h: for ANY move x of Player I, override_at h x enters II's subgame! *)
      intros [x Hx]. apply Hx.
      assert (Hodd : Nat.even (length (h ++ [x])) = false).
      { rewrite length_app. simpl. rewrite Nat.add_1_r, Nat.even_succ, <- Nat.negb_even, Hev.
        reflexivity. }
      assert (Hrew : rev (h ++ [x]) = x :: rev h) by apply rev_unit.
      rewrite <- Hrew.
      apply (proj2 (IH g (h ++ [x]) t) Hodd).
      intro s.
      pose proof (Hplay (override_at h x s)) as Hs.
      cbn [cb_play_from] in Hs. rewrite Hev in Hs.
      unfold override_at at 1 in Hs.
      destruct (list_eq_dec Nat.eq_dec h h) as [_ | Hne]; [ | exfalso; apply Hne; reflexivity ].
      rewrite (proj1 (cb_play_from_override_longer h x s t (h ++ [x]) r ltac:(rewrite length_app; simpl; lia))) in Hs.
      rewrite length_app. simpl.
      replace (length h + 1 + r) with (length h + S r) by lia.
      exact Hs.
    + (* Odd length h: Player II plays t h! *)
      exists (t h).
      assert (Heven' : Nat.even (length (h ++ [t h])) = true).
      { rewrite length_app. simpl. rewrite Nat.add_1_r, Nat.even_succ, <- Nat.negb_even, Hev.
        reflexivity. }
      assert (Hrew : rev (h ++ [t h]) = t h :: rev h) by apply rev_unit.
      rewrite <- Hrew.
      apply (proj1 (IH g (h ++ [t h]) t) Heven').
      intro s.
      pose proof (Hplay s) as Hs.
      cbn [cb_play_from] in Hs. rewrite Hev in Hs.
      rewrite length_app. simpl.
      replace (length h + 1 + r) with (length h + S r) by lia.
      exact Hs.
Qed.

(** ★★★ WHY INFINITE CHOICE AT A STEP IS A HORIZON ABOVE LPO (0 axioms, NO premises!):
    Strategic determinacy of countably-branching open games implies EVERY finite-depth
    rung (rung d for all d : nat — including LPO, LPO_omega, rung 3, ...)! *)
Theorem countably_branching_open_determinacy_gives_all_rungs :
  (forall W : FBPos -> bool, fb_open_condition W -> cb_determined W) ->
  forall d : nat, rung d.
Proof.
  intros Hdet d g.
  destruct (Hdet (W_rung_game d g) (W_rung_game_is_open d g)) as [[s Hs] | [t Ht]].
  - left.
    apply (proj1 (cb_strategy_I_extracts_wins d g [] s) eq_refl).
    intro t.
    destruct (Hs t) as [k Hk].
    unfold W_rung_game in Hk.
    apply andb_true_iff in Hk. destruct Hk as [Hlen Heqb].
    apply Nat.leb_le in Hlen. rewrite cb_play_length in Hlen.
    apply Bool.eqb_prop in Heqb.
    assert (Hpref : firstn d (cb_play s t k) = cb_play s t d).
    { rewrite !cb_play_eq_from_nil in *.
      replace k with (d + (k - d)) by lia.
      assert (Hsplit : forall h m1 m2,
        cb_play_from h s t (m1 + m2) = cb_play_from (cb_play_from h s t m1) s t m2).
      { intros h m1. revert h.
        induction m1 as [| m1 IHm]; intros h m2; [ reflexivity | ].
        cbn [cb_play_from Nat.add]. apply IHm. }
      rewrite (Hsplit [] d (k - d)).
      destruct (cb_play_from_prefix (cb_play_from [] s t d) s t (k - d)) as [suf Esuf].
      rewrite Esuf.
      pose proof (cb_play_from_length [] s t d) as Hld. cbn [length Nat.add] in Hld.
      rewrite <- Hld at 1. apply firstn_app_exact. }
    rewrite Hpref, cb_play_eq_from_nil in Heqb.
    cbn [length Nat.add]. exact Heqb.
  - right.
    apply (proj1 (cb_strategy_II_refutes_wins d g [] t) eq_refl).
    intro s.
    pose proof (Ht s d) as Hd.
    unfold W_rung_game in Hd.
    rewrite cb_play_length, Nat.leb_refl in Hd. cbn [andb length Nat.add] in Hd |- *.
    rewrite <- (cb_play_length s t d) in Hd at 1.
    rewrite firstn_all in Hd.
    rewrite <- cb_play_eq_from_nil.
    destruct (g (rev (cb_play s t d))) eqn:Eg, (Nat.even d) eqn:Ed;
      simpl in Hd |- *; try discriminate; reflexivity.
Qed.

Corollary countably_branching_open_determinacy_gives_LPO_omega :
  (forall W : FBPos -> bool, fb_open_condition W -> cb_determined W) -> LPO_omega.
Proof.
  intro H.
  exact (proj1 depth_2_is_LPO_omega (countably_branching_open_determinacy_gives_all_rungs H 2)).
Qed.

(** Capstone summary of Finitely-Branching, Closed, Clopen, and Countably-Branching Games. *)
Theorem games_hierarchy_capstone :
  (forall b W n, valid_branching b ->
      (exists s, forall t, exists k, k <= n /\ W (fb_play b s t k) = true) \/
      (exists t, forall s k, k <= n -> W (fb_play b s t k) = false)) /\
  (forall b, valid_branching b -> YesNoChoice ->
      ((forall W, fb_open_condition W -> fb_determined b W) <-> LPO)) /\
  (forall b, valid_branching b -> YesNoChoice ->
      ((forall Safe, fb_closed_condition Safe -> fb_closed_determined b Safe) <-> LPO)) /\
  (forall b N Payoff, valid_branching b -> fb_has_horizon_modulus N Payoff ->
      (exists s, forall t, Payoff (fb_play_stream b s t) = true) \/
      (exists t, forall s, Payoff (fb_play_stream b s t) = false)) /\
  ((forall W, fb_open_condition W -> cb_determined W) -> forall d, rung d).
Proof.
  split; [ exact fb_every_finite_horizon_is_free | ].
  split; [ exact determinacy_of_fb_open_games_iff_LPO | ].
  split; [ exact determinacy_of_fb_closed_games_iff_LPO | ].
  split; [ exact clopen_fb_game_determined_0ax | ].
  exact countably_branching_open_determinacy_gives_all_rungs.
Qed.
