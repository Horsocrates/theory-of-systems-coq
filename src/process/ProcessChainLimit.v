(** * ProcessChainLimit.v — The diagonal as the limit of a coherent chain; uniqueness of the pairing

    Theory of Systems — Part XIV (Category of Systems), process reading

    Elements: processes nat -> Q; processes of pairs nat -> Q * Q; chains of
              processes (a table chain k n: member k, stage n).
    Roles:    projection -> reads one component of a process of pairs;
              pairing    -> the process of pairs with the two given components;
              diagonal   -> the process n |-> chain n n, candidate limit of a
                            chain;
              limit of a chain -> a process to which the far members come,
                            eventually within every eps.
    Rules:    a process of pairs is determined by its two projections, stage by
              stage;
              COHERENCE of a chain: far members agree at far stages (the double
              Cauchy condition);
              the distance between two processes is read at far stages only, so
              a limit is determined up to process equivalence.
    Status:   the pairing is unique (setoid and Leibniz form), and with its
              existence this is the universal property of the product;
              the limit of a chain is unique up to process equivalence;
              for a coherent chain the diagonal is Cauchy, the chain tends to
              it, and the limits of the chain are exactly the processes
              equivalent to the diagonal;
              a process is the limit of its own stages exactly when it is
              Cauchy — coherence of the chain of stages IS the Cauchy condition.

    P4 diagnostic (could it be otherwise?): for an arbitrary chain the diagonal
    is only a definition.  The spike chain (member k is 1 at stage k and 0
    elsewhere) tends to the zero process, while its diagonal is constantly 1:
    without a rule the diagonal is not the limit.  Coherence is a rule that
    forces it; it is sufficient and not necessary (the step chain tends to its
    diagonal and is not coherent).  No completed limit object is used anywhere:
    the limit of a chain is itself a process.

    Builds on: process/ProcessCore.v (RealProcess, is_Cauchy, process_equiv),
               process/ProcessLimitColimit.v (process_product,
               directed_colimit).

    STATUS: 34 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import PeanoNat.

Open Scope Q_scope.

From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessLimitColimit.

(* ================================================================= *)
(*  PART 0: two facts about the distance |a - b| (2 Qed)             *)
(* ================================================================= *)

Lemma Qabs_dist_triangle : forall a b c : Q,
  Qabs (a - c) <= Qabs (a - b) + Qabs (b - c).
Proof.
  intros a b c. assert (H : a - c == (a - b) + (b - c)) by ring.
  rewrite H. apply Qabs_triangle.
Qed.

Lemma Qabs_dist_sym : forall a b : Q, Qabs (a - b) == Qabs (b - a).
Proof.
  intros a b. assert (H : a - b == -(b - a)) by ring.
  rewrite H. apply Qabs_opp.
Qed.

(* ================================================================= *)
(*  PART I: the pairing is unique (8 Qed)                            *)
(* ================================================================= *)

(** Two processes of pairs are equal when they agree at every stage, in both
    components (equality of Q is ==). *)
Definition pair_process_eq (p q : nat -> Q * Q) : Prop :=
  forall n : nat, fst (p n) == fst (q n) /\ snd (p n) == snd (q n).

Lemma pair_process_eq_refl : forall p : nat -> Q * Q, pair_process_eq p p.
Proof.
  intros p n. split; reflexivity.
Qed.

Lemma pair_process_eq_sym : forall p q : nat -> Q * Q,
  pair_process_eq p q -> pair_process_eq q p.
Proof.
  intros p q H n. destruct (H n) as [H1 H2]. split; symmetry; assumption.
Qed.

Lemma pair_process_eq_trans : forall p q r : nat -> Q * Q,
  pair_process_eq p q -> pair_process_eq q r -> pair_process_eq p r.
Proof.
  intros p q r Hpq Hqr n.
  destruct (Hpq n) as [A1 A2]. destruct (Hqr n) as [B1 B2]. split.
  - apply Qeq_trans with (fst (q n)); assumption.
  - apply Qeq_trans with (snd (q n)); assumption.
Qed.

(** Uniqueness of the pairing: a process of pairs with the two given
    projections is the pairing, stage by stage. *)
Theorem pairing_unique : forall (R1 R2 : RealProcess) (p : nat -> Q * Q),
  (forall n, process_fst p n == R1 n) ->
  (forall n, process_snd p n == R2 n) ->
  pair_process_eq p (process_product R1 R2).
Proof.
  intros R1 R2 p H1 H2 n. unfold process_product. simpl. split.
  - exact (H1 n).
  - exact (H2 n).
Qed.

(** The same with Leibniz equality of the projections. *)
Theorem pairing_unique_leibniz : forall (R1 R2 : RealProcess) (p : nat -> Q * Q),
  (forall n, process_fst p n = R1 n) ->
  (forall n, process_snd p n = R2 n) ->
  forall n, p n = process_product R1 R2 n.
Proof.
  intros R1 R2 p H1 H2 n. unfold process_product.
  rewrite <- (H1 n). rewrite <- (H2 n). unfold process_fst, process_snd.
  destruct (p n) as [a b]. reflexivity.
Qed.

Theorem two_pairings_agree : forall (R1 R2 : RealProcess) (p q : nat -> Q * Q),
  (forall n, process_fst p n == R1 n) -> (forall n, process_snd p n == R2 n) ->
  (forall n, process_fst q n == R1 n) -> (forall n, process_snd q n == R2 n) ->
  pair_process_eq p q.
Proof.
  intros R1 R2 p q Hp1 Hp2 Hq1 Hq2.
  apply pair_process_eq_trans with (process_product R1 R2).
  - apply pairing_unique; assumption.
  - apply pair_process_eq_sym. apply pairing_unique; assumption.
Qed.

(** The universal property of the product: a process of pairs with the given
    projections exists, and any two such agree. *)
Theorem product_universal_property : forall R1 R2 : RealProcess,
  (exists p : nat -> Q * Q,
     (forall n, process_fst p n == R1 n) /\
     (forall n, process_snd p n == R2 n)) /\
  (forall p q : nat -> Q * Q,
     (forall n, process_fst p n == R1 n) -> (forall n, process_snd p n == R2 n) ->
     (forall n, process_fst q n == R1 n) -> (forall n, process_snd q n == R2 n) ->
     pair_process_eq p q).
Proof.
  intros R1 R2. split.
  - exists (process_product R1 R2). split; intro n.
    + rewrite product_fst. reflexivity.
    + rewrite product_snd. reflexivity.
  - intros p q. exact (two_pairings_agree R1 R2 p q).
Qed.

(** The pairing respects process equivalence in both components. *)
Theorem pairing_respects_equiv : forall R1 R2 S1 S2 : RealProcess,
  R1 ~~ S1 -> R2 ~~ S2 ->
  process_fst (process_product R1 R2) ~~ process_fst (process_product S1 S2) /\
  process_snd (process_product R1 R2) ~~ process_snd (process_product S1 S2).
Proof.
  intros R1 R2 S1 S2 H1 H2. split.
  - intros eps Heps. destruct (H1 eps Heps) as [N HN]. exists N. intros n Hn.
    rewrite !product_fst. exact (HN n Hn).
  - intros eps Heps. destruct (H2 eps Heps) as [N HN]. exists N. intros n Hn.
    rewrite !product_snd. exact (HN n Hn).
Qed.

(* ================================================================= *)
(*  PART II: the limit of a chain; the diagonal of a coherent chain  *)
(*           (8 Qed)                                                 *)
(* ================================================================= *)

(** Coherence: far members of the chain agree at far stages. *)
Definition coherent_chain (chain : nat -> RealProcess) : Prop :=
  forall eps : Q, 0 < eps ->
    exists N : nat, forall j k m n : nat,
      (N <= j)%nat -> (N <= k)%nat -> (N <= m)%nat -> (N <= n)%nat ->
      Qabs (chain j m - chain k n) < eps.

(** Two processes are eventually within eps of each other. *)
Definition eventually_within (eps : Q) (R1 R2 : RealProcess) : Prop :=
  exists N : nat, forall n : nat, (N <= n)%nat -> Qabs (R1 n - R2 n) < eps.

(** The chain tends to L: for every eps the far members are eventually within
    eps of L.  (The stage from which a member is close may depend on the
    member.) *)
Definition chain_tends_to (chain : nat -> RealProcess) (L : RealProcess) : Prop :=
  forall eps : Q, 0 < eps ->
    exists K : nat, forall k : nat, (K <= k)%nat ->
      eventually_within eps (chain k) L.

(** Process equivalence is "eventually within every eps". *)
Lemma process_equiv_eventually : forall R1 R2 : RealProcess,
  R1 ~~ R2 <-> (forall eps : Q, 0 < eps -> eventually_within eps R1 R2).
Proof.
  intros R1 R2. unfold process_equiv, eventually_within. split; intro H; exact H.
Qed.

(** The diagonal of a coherent chain is Cauchy. *)
Theorem coherent_diagonal_cauchy : forall chain : nat -> RealProcess,
  coherent_chain chain -> is_Cauchy (directed_colimit chain).
Proof.
  intros chain Hc eps Heps. destruct (Hc eps Heps) as [N HN].
  exists N. intros m n Hm Hn. unfold directed_colimit.
  apply HN; assumption.
Qed.

(** Far members of a coherent chain are close to the diagonal at far stages
    (one threshold for members and stages). *)
Theorem coherent_members_near_diagonal : forall chain : nat -> RealProcess,
  coherent_chain chain ->
  forall eps : Q, 0 < eps ->
    exists N : nat, forall k n : nat, (N <= k)%nat -> (N <= n)%nat ->
      Qabs (chain k n - directed_colimit chain n) < eps.
Proof.
  intros chain Hc eps Heps. destruct (Hc eps Heps) as [N HN].
  exists N. intros k n Hk Hn. unfold directed_colimit.
  apply HN; assumption.
Qed.

(** A coherent chain tends to its diagonal. *)
Theorem coherent_chain_tends_to_diagonal : forall chain : nat -> RealProcess,
  coherent_chain chain -> chain_tends_to chain (directed_colimit chain).
Proof.
  intros chain Hc eps Heps.
  destruct (coherent_members_near_diagonal chain Hc eps Heps) as [N HN].
  exists N. intros k Hk. exists N. intros n Hn. apply HN; assumption.
Qed.

(** The limit of a chain is unique up to process equivalence (any chain). *)
Theorem chain_limit_unique : forall (chain : nat -> RealProcess) (L1 L2 : RealProcess),
  chain_tends_to chain L1 -> chain_tends_to chain L2 -> L1 ~~ L2.
Proof.
  intros chain L1 L2 H1 H2 eps Heps.
  assert (Heps2 : 0 < eps * (1#2)) by lra.
  destruct (H1 (eps * (1#2)) Heps2) as [K1 HK1].
  destruct (H2 (eps * (1#2)) Heps2) as [K2 HK2].
  remember (Nat.max K1 K2) as k0 eqn:Ek0.
  assert (Hk1 : (K1 <= k0)%nat) by lia.
  assert (Hk2 : (K2 <= k0)%nat) by lia.
  destruct (HK1 k0 Hk1) as [N1 HN1].
  destruct (HK2 k0 Hk2) as [N2 HN2].
  exists (Nat.max N1 N2). intros n Hn.
  assert (A : Qabs (chain k0 n - L1 n) < eps * (1#2)) by (apply HN1; lia).
  assert (B : Qabs (chain k0 n - L2 n) < eps * (1#2)) by (apply HN2; lia).
  assert (T : Qabs (L1 n - L2 n) <=
              Qabs (L1 n - chain k0 n) + Qabs (chain k0 n - L2 n))
    by apply Qabs_dist_triangle.
  assert (Sy : Qabs (L1 n - chain k0 n) == Qabs (chain k0 n - L1 n))
    by apply Qabs_dist_sym.
  lra.
Qed.

(** A process equivalent to a limit is a limit. *)
Theorem chain_limit_respects_equiv : forall (chain : nat -> RealProcess) (L L' : RealProcess),
  chain_tends_to chain L -> L ~~ L' -> chain_tends_to chain L'.
Proof.
  intros chain L L' HL Heq eps Heps.
  assert (Heps2 : 0 < eps * (1#2)) by lra.
  destruct (HL (eps * (1#2)) Heps2) as [K HK].
  destruct (Heq (eps * (1#2)) Heps2) as [M HM].
  exists K. intros k Hk. destruct (HK k Hk) as [N HN].
  exists (Nat.max N M). intros n Hn.
  assert (A : Qabs (chain k n - L n) < eps * (1#2)) by (apply HN; lia).
  assert (B : Qabs (L n - L' n) < eps * (1#2)) by (apply HM; lia).
  assert (T : Qabs (chain k n - L' n) <=
              Qabs (chain k n - L n) + Qabs (L n - L' n))
    by apply Qabs_dist_triangle.
  lra.
Qed.

(** The diagonal is THE limit of a coherent chain: the limits of the chain are
    exactly the processes equivalent to the diagonal. *)
Theorem diagonal_is_the_limit : forall chain : nat -> RealProcess,
  coherent_chain chain ->
  forall L : RealProcess,
    chain_tends_to chain L <-> L ~~ directed_colimit chain.
Proof.
  intros chain Hc L. split.
  - intro HL. apply (chain_limit_unique chain L (directed_colimit chain) HL).
    apply coherent_chain_tends_to_diagonal. exact Hc.
  - intro Heq.
    apply (chain_limit_respects_equiv chain (directed_colimit chain) L).
    + apply coherent_chain_tends_to_diagonal. exact Hc.
    + apply process_equiv_sym. exact Heq.
Qed.

(** Every limit of a coherent chain is Cauchy. *)
Theorem coherent_limit_is_cauchy : forall (chain : nat -> RealProcess) (L : RealProcess),
  coherent_chain chain -> chain_tends_to chain L -> is_Cauchy L.
Proof.
  intros chain L Hc HL.
  apply (equiv_cauchy_l (directed_colimit chain) L).
  - apply process_equiv_sym.
    apply (proj1 (diagonal_is_the_limit chain Hc L)). exact HL.
  - apply coherent_diagonal_cauchy. exact Hc.
Qed.

(* ================================================================= *)
(*  PART III: a process as the limit of its own stages (3 Qed)       *)
(* ================================================================= *)

(** The chain of stages of a process: member k is the constant process at the
    k-th stage of R. *)
Definition stage_chain (R : RealProcess) : nat -> RealProcess :=
  fun k => const_process (R k).

Lemma stage_chain_diagonal : forall (R : RealProcess) (n : nat),
  directed_colimit (stage_chain R) n = R n.
Proof.
  intros R n. reflexivity.
Qed.

(** Coherence of the chain of stages IS the Cauchy condition. *)
Theorem stage_chain_coherent_iff_cauchy : forall R : RealProcess,
  coherent_chain (stage_chain R) <-> is_Cauchy R.
Proof.
  intros R. split.
  - intros Hc eps Heps. destruct (Hc eps Heps) as [N HN].
    exists N. intros m n Hm Hn.
    exact (HN m n N N Hm Hn (Nat.le_refl N) (Nat.le_refl N)).
  - intros HC eps Heps. destruct (HC eps Heps) as [N HN].
    exists N. intros j k m n Hj Hk _ _. unfold stage_chain, const_process.
    apply HN; assumption.
Qed.

(** A process is the limit of its own stages exactly when it is Cauchy. *)
Theorem stages_tend_to_process_iff_cauchy : forall R : RealProcess,
  chain_tends_to (stage_chain R) R <-> is_Cauchy R.
Proof.
  intros R. split.
  - intros HT eps Heps.
    assert (Heps2 : 0 < eps * (1#2)) by lra.
    destruct (HT (eps * (1#2)) Heps2) as [K HK].
    destruct (HK K (Nat.le_refl K)) as [N HN].
    exists N. intros m n Hm Hn.
    assert (A : Qabs (R K - R m) < eps * (1#2)) by exact (HN m Hm).
    assert (B : Qabs (R K - R n) < eps * (1#2)) by exact (HN n Hn).
    assert (T : Qabs (R m - R n) <= Qabs (R m - R K) + Qabs (R K - R n))
      by apply Qabs_dist_triangle.
    assert (Sy : Qabs (R m - R K) == Qabs (R K - R m)) by apply Qabs_dist_sym.
    lra.
  - intros HC.
    exact (coherent_chain_tends_to_diagonal (stage_chain R)
             (proj2 (stage_chain_coherent_iff_cauchy R) HC)).
Qed.

(* ================================================================= *)
(*  PART IV: the boundary — without coherence (12 Qed)               *)
(* ================================================================= *)

(** The spike chain: member k is 1 at stage k and 0 elsewhere. *)
Definition spike_chain : nat -> RealProcess :=
  fun k n => if Nat.eqb k n then 1 else 0.

Lemma spike_chain_off_diagonal : forall k n : nat,
  (k < n)%nat -> spike_chain k n = 0.
Proof.
  intros k n H. unfold spike_chain. destruct (Nat.eqb k n) eqn:E.
  - apply Nat.eqb_eq in E. lia.
  - reflexivity.
Qed.

Lemma spike_chain_diagonal : forall n : nat, directed_colimit spike_chain n = 1.
Proof.
  intros n. unfold directed_colimit, spike_chain. rewrite Nat.eqb_refl.
  reflexivity.
Qed.

(** Every member of the spike chain is eventually zero: the chain tends to the
    zero process. *)
Theorem spike_chain_tends_to_zero : chain_tends_to spike_chain (const_process 0).
Proof.
  intros eps Heps. exists 0%nat. intros k _. exists (S k). intros n Hn.
  rewrite (spike_chain_off_diagonal k n) by lia. unfold const_process.
  assert (H : 0 - 0 == 0) by ring. rewrite H. rewrite Qabs_pos; lra.
Qed.

(** Its diagonal is constantly 1 and is not equivalent to the zero process. *)
Theorem spike_diagonal_not_zero :
  ~ (const_process 0 ~~ directed_colimit spike_chain).
Proof.
  intro H. assert (Hhalf : 0 < 1#2) by reflexivity.
  destruct (H (1#2) Hhalf) as [N HN].
  specialize (HN N (Nat.le_refl N)).
  rewrite spike_chain_diagonal in HN. unfold const_process in HN.
  apply Qlt_alt in HN. vm_compute in HN. discriminate HN.
Qed.

Theorem spike_chain_not_coherent : ~ coherent_chain spike_chain.
Proof.
  intro Hc. apply spike_diagonal_not_zero.
  apply (proj1 (diagonal_is_the_limit spike_chain Hc (const_process 0))).
  exact spike_chain_tends_to_zero.
Qed.

(** Without coherence the diagonal need not be the limit: a chain with a limit
    whose diagonal is not a limit of it. *)
Theorem diagonal_not_limit_without_coherence :
  exists (chain : nat -> RealProcess) (L : RealProcess),
    chain_tends_to chain L /\
    ~ (L ~~ directed_colimit chain) /\
    ~ chain_tends_to chain (directed_colimit chain).
Proof.
  exists spike_chain. exists (const_process 0).
  split; [ exact spike_chain_tends_to_zero | split ].
  - exact spike_diagonal_not_zero.
  - intro Hd. apply spike_diagonal_not_zero.
    exact (chain_limit_unique spike_chain (const_process 0)
             (directed_colimit spike_chain) spike_chain_tends_to_zero Hd).
Qed.

(** The step chain: member k is 1 before stage k and 0 from stage k on. *)
Definition step_chain : nat -> RealProcess :=
  fun k n => if Nat.ltb n k then 1 else 0.

Lemma step_chain_late : forall k n : nat, (k <= n)%nat -> step_chain k n = 0.
Proof.
  intros k n H. unfold step_chain. destruct (Nat.ltb n k) eqn:E.
  - apply Nat.ltb_lt in E. lia.
  - reflexivity.
Qed.

Lemma step_chain_early : forall k n : nat, (n < k)%nat -> step_chain k n = 1.
Proof.
  intros k n H. unfold step_chain. destruct (Nat.ltb n k) eqn:E.
  - reflexivity.
  - apply Nat.ltb_ge in E. lia.
Qed.

Lemma step_chain_diagonal : forall n : nat, directed_colimit step_chain n = 0.
Proof.
  intros n. unfold directed_colimit. apply step_chain_late. apply Nat.le_refl.
Qed.

Theorem step_chain_tends_to_diagonal :
  chain_tends_to step_chain (directed_colimit step_chain).
Proof.
  intros eps Heps. exists 0%nat. intros k _. exists k. intros n Hn.
  rewrite step_chain_diagonal. rewrite (step_chain_late k n Hn).
  assert (H : 0 - 0 == 0) by ring. rewrite H. rewrite Qabs_pos; lra.
Qed.

Theorem step_chain_not_coherent : ~ coherent_chain step_chain.
Proof.
  intro Hc. assert (Hhalf : 0 < 1#2) by reflexivity.
  destruct (Hc (1#2) Hhalf) as [N HN].
  specialize (HN (S N) N N N (Nat.le_succ_diag_r N) (Nat.le_refl N)
                (Nat.le_refl N) (Nat.le_refl N)).
  rewrite (step_chain_early (S N) N) in HN by lia.
  rewrite (step_chain_late N N) in HN by lia.
  apply Qlt_alt in HN. vm_compute in HN. discriminate HN.
Qed.

(** Coherence is sufficient and not necessary: the step chain tends to its
    diagonal, the diagonal is Cauchy, and the chain is not coherent. *)
Theorem coherence_sufficient_not_necessary :
  chain_tends_to step_chain (directed_colimit step_chain) /\
  is_Cauchy (directed_colimit step_chain) /\
  ~ coherent_chain step_chain.
Proof.
  split; [ exact step_chain_tends_to_diagonal | split ].
  - intros eps Heps. exists 0%nat. intros m n _ _.
    rewrite !step_chain_diagonal.
    assert (H : 0 - 0 == 0) by ring. rewrite H. rewrite Qabs_pos; lra.
  - exact step_chain_not_coherent.
Qed.

(* ================================================================= *)
(*  PART V: synthesis (1 Qed)                                        *)
(* ================================================================= *)

Theorem process_chain_limit_synthesis :
  (* product: the pairing is unique *)
  (forall (R1 R2 : RealProcess) (p : nat -> Q * Q),
      (forall n, process_fst p n == R1 n) ->
      (forall n, process_snd p n == R2 n) ->
      pair_process_eq p (process_product R1 R2)) /\
  (* coherent chain: the diagonal is Cauchy and is the limit, unique up to ~~ *)
  (forall chain : nat -> RealProcess, coherent_chain chain ->
      is_Cauchy (directed_colimit chain) /\
      (forall L : RealProcess,
          chain_tends_to chain L <-> L ~~ directed_colimit chain)) /\
  (* a process is the limit of its own stages exactly when it is Cauchy *)
  (forall R : RealProcess, chain_tends_to (stage_chain R) R <-> is_Cauchy R) /\
  (* without coherence the diagonal need not be the limit *)
  (chain_tends_to spike_chain (const_process 0) /\
   ~ (const_process 0 ~~ directed_colimit spike_chain)).
Proof.
  split; [ exact pairing_unique | split; [ | split ] ].
  - intros chain Hc. split.
    + exact (coherent_diagonal_cauchy chain Hc).
    + exact (diagonal_is_the_limit chain Hc).
  - exact stages_tend_to_process_iff_cauchy.
  - split.
    + exact spike_chain_tends_to_zero.
    + exact spike_diagonal_not_zero.
Qed.
