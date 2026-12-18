(** * WhileComplexity.v — Steps, P and NP for the programs of WhileLanguage

    Elements: runs of programs with the number of their steps; certificates
    Roles:    verifier and decider; a certificate plays the part of the hint
    Rules:    a polynomial bound on the number of steps and on the size of a certificate

    The step count [runs] is the number of elementary operations on trees; doubling a tree
    costs one step.  Its relation to the single-tape Turing machine is in
    cs/TuringWhileEquivalence.v: for the count that pays for the size of the created tree
    ([runs_bitcost]) the polynomial class coincides with that of the machine in both
    directions ([in_P_tm_iff_while_bitcost]); for [runs] itself one inclusion is proved
    ([in_P_tm_to_while_P]); the converse inclusion is a horizon.

    P_equals_NP   the question P = NP as a statement about programs with a cost (a definition, not a theorem);
    P_subset_NP   every language of P is in NP;
    NP_decidable  every language of NP is decidable by trying all certificates: without the cost the
                  question has an answer, so the cost is the whole content of P = NP.

    STATUS: 11 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import PeanoNat List Lia.
From ToS Require Import cs.WhileLanguage.
Import ListNotations.

(* runs p x y t -- p started on x stops with y after t elementary steps *)
Inductive runs : prog -> data -> data -> nat -> Prop :=
  | rn_id    : forall x, runs Id x x 1
  | rn_hd    : forall x, runs Hd x (hd x) 1
  | rn_tl    : forall x, runs Tl x (tl x) 1
  | rn_quote : forall d x, runs (Quote d) x d 1
  | rn_fork  : forall p q x y z s t, runs p x y s -> runs q x z t ->
                 runs (Fork p q) x (N y z) (S (s + t))
  | rn_seq   : forall p q x y z s t, runs p x y s -> runs q y z t ->
                 runs (Seq p q) x z (S (s + t))
  | rn_stop  : forall p x, hd x = L -> runs (While p) x x 1
  | rn_loop  : forall p x y z s t, hd x <> L -> runs p x y s -> runs (While p) y z t ->
                 runs (While p) x z (S (s + t)).

Lemma runs_exec : forall p x y t, runs p x y t -> exec p x y.
Proof.
  induction 1; try (constructor; assumption).
  - eapply ex_seq; eassumption.
  - eapply ex_loop; eassumption.
Qed.

Lemma exec_runs : forall p x y, exec p x y -> exists t, runs p x y t.
Proof.
  induction 1;
    repeat match goal with H : exists t, _ |- _ => destruct H as [? ?] end;
    eexists; econstructor; eassumption.
Qed.

Theorem halts_iff_runs : forall p x, Halts p x <-> exists y t, runs p x y t.
Proof.
  intros p x. split.
  - intros [y H]. destruct (exec_runs p x y H) as [t Ht]. exists y, t. exact Ht.
  - intros [y [t H]]. exists y. exact (runs_exec p x y t H).
Qed.

(* the bounded machine: n is the fuel; the result and the number of steps made *)
Fixpoint run (n : nat) (p : prog) (x : data) : option (data * nat) :=
  match n with
  | O => None
  | S m =>
      match p with
      | Id => Some (x, 1)
      | Hd => Some (hd x, 1)
      | Tl => Some (tl x, 1)
      | Quote d => Some (d, 1)
      | Fork p q => match run m p x, run m q x with
                    | Some (y, s), Some (z, t) => Some (N y z, S (s + t)) | _, _ => None end
      | Seq p q => match run m p x with
                   | Some (y, s) => match run m q y with
                                    | Some (z, t) => Some (z, S (s + t)) | None => None end
                   | None => None end
      | While q => match hd x with
                   | L => Some (x, 1)
                   | N _ _ => match run m q x with
                              | Some (y, s) => match run m (While q) y with
                                               | Some (z, t) => Some (z, S (s + t)) | None => None end
                              | None => None end
                   end
      end
  end.

Lemma run_complete : forall p x y t, runs p x y t -> forall n, t <= n -> run n p x = Some (y, t).
Proof.
  induction 1; intros n Hn; (destruct n as [| n]; [lia |]); cbn [run]; try reflexivity.
  - rewrite IHruns1 by lia. rewrite IHruns2 by lia. reflexivity.
  - rewrite IHruns1 by lia. rewrite IHruns2 by lia. reflexivity.
  - rewrite H. reflexivity.
  - destruct (hd x) eqn:E; [contradiction |]. rewrite IHruns1 by lia. rewrite IHruns2 by lia. reflexivity.
Qed.

Lemma run_sound : forall n p x y t, run n p x = Some (y, t) -> runs p x y t.
Proof.
  induction n as [| n IH]; intros p x y t H; [discriminate |].
  destruct p; cbn [run] in H; try (injection H as <- <-; constructor).
  - destruct (run n p1 x) as [[a s] |] eqn:E1; [| discriminate].
    destruct (run n p2 x) as [[b u] |] eqn:E2; [| discriminate].
    injection H as <- <-. apply rn_fork; apply IH; assumption.
  - destruct (run n p1 x) as [[a s] |] eqn:E1; [| discriminate].
    destruct (run n p2 a) as [[b u] |] eqn:E2; [| discriminate].
    injection H as <- <-. eapply rn_seq; apply IH; eassumption.
  - destruct (hd x) eqn:E.
    + injection H as <- <-. apply rn_stop. exact E.
    + destruct (run n p x) as [[a s] |] eqn:E1; [| discriminate].
      destruct (run n (While p) a) as [[b u] |] eqn:E2; [| discriminate].
      injection H as <- <-.
      eapply rn_loop; [rewrite E; discriminate | apply IH; exact E1 | apply IH; exact E2].
Qed.

(* stopping within n steps is decided by a run of depth n *)
Definition halts_by (n : nat) (p : prog) (x : data) : Prop := exists y t, t <= n /\ runs p x y t.

Definition halts_by_dec (n : nat) (p : prog) (x : data) : bool :=
  match run n p x with Some (_, t) => Nat.leb t n | None => false end.

Theorem halts_by_decided : forall n p x, halts_by_dec n p x = true <-> halts_by n p x.
Proof.
  intros n p x. unfold halts_by_dec, halts_by. split.
  - destruct (run n p x) as [[y t] |] eqn:E; [| discriminate]. intro H.
    exists y, t. split; [apply Nat.leb_le; exact H | exact (run_sound n p x y t E)].
  - intros [y [t [Hle H]]]. rewrite (run_complete p x y t H n Hle). apply Nat.leb_le. exact Hle.
Qed.

Theorem halts_iff_by : forall p x, Halts p x <-> exists n, halts_by n p x.
Proof.
  intros p x. rewrite halts_iff_runs. split.
  - intros [y [t H]]. exists t, y, t. split; [apply le_n | exact H].
  - intros [n [y [t [_ H]]]]. exists y, t. exact H.
Qed.

(* ------------------------------------------------------------------ P and NP *)
Definition poly (a k n : nat) : nat := a * n ^ k + a.

(* L is decided by a program within a polynomial number of steps *)
Definition in_P (Q : data -> Prop) : Prop :=
  exists (r : prog) (a k : nat), forall x, exists y t,
    runs r x y t /\ t <= poly a k (sz x) /\ ((y = tt_ /\ Q x) \/ (y = ff_ /\ ~ Q x)).

(* L is verified by a program within a polynomial number of steps
   from a certificate of polynomial size *)
Definition in_NP (Q : data -> Prop) : Prop :=
  exists (r : prog) (a k b j : nat),
    (forall x c, exists y t, runs r (N x c) y t /\ t <= poly a k (sz (N x c))
                             /\ (y = tt_ \/ y = ff_)) /\
    (forall x, Q x <-> exists c, sz c <= poly b j (sz x) /\ exec r (N x c) tt_).

Definition P_equals_NP : Prop := forall Q, in_NP Q -> in_P Q.

Theorem P_subset_NP : forall Q, in_P Q -> in_NP Q.
Proof.
  intros Q [r [a [k Hr]]]. exists (Seq Hd r), (a + 2), k, 1, 0. split.
  - intros x c. destruct (Hr x) as [y [t [Hrun [Ht Hy]]]].
    exists y, (S (1 + t)). split; [eapply rn_seq; [apply rn_hd | exact Hrun] |].
    split; [| destruct Hy as [[Hy _] | [Hy _]]; auto].
    unfold poly in *. assert (Hm : sz x ^ k <= sz (N x c) ^ k) by (apply Nat.pow_le_mono_l; simpl; lia).
    nia.
  - intro x. destruct (Hr x) as [y [t [Hrun [_ Hy]]]]. split.
    + intro HQ. exists L. split; [unfold poly; simpl; lia |].
      destruct Hy as [[-> _] | [_ Hn]]; [| contradiction].
      eapply ex_seq; [apply ex_hd | exact (runs_exec _ _ _ _ Hrun)].
    + intros [c [_ He]]. destruct Hy as [[_ HQ] | [-> _]]; [exact HQ | exfalso].
      apply seq_inv in He. destruct He as [u [Hu He]]. apply hd_inv in Hu. subst u. cbn [hd] in He.
      assert (tt_ = ff_) by (eapply exec_det; [exact He | exact (runs_exec _ _ _ _ Hrun)]).
      discriminate.
Qed.

(* data of a bounded size, as a computed list *)
Fixpoint datas (n : nat) : list data :=
  match n with
  | O => []
  | S m => L :: map (fun ab => N (fst ab) (snd ab)) (list_prod (datas m) (datas m))
  end.

Lemma in_datas : forall n d, sz d <= n -> In d (datas n).
Proof.
  induction n as [| n IH]; intros [| a b] H; simpl in H; try lia; simpl; auto.
  right. apply in_map_iff. exists (a, b). split; [reflexivity | apply in_prod; apply IH; lia].
Qed.

Definition is_tt (o : option (data * nat)) : bool :=
  match o with Some (N (N L L) L, _) => true | _ => false end.

Lemma is_tt_iff : forall o, is_tt o = true <-> exists t, o = Some (tt_, t).
Proof.
  intro o. split; [| intros [t ->]; reflexivity].
  destruct o as [[[| [| [|] [|]] [|]] t] |]; simpl; intro H; try discriminate; exists t; reflexivity.
Qed.

(* Without the cost the question has an answer: every language of NP is decidable --
   all certificates of the allowed size are tried. *)
Theorem NP_decidable : forall Q, in_NP Q ->
  exists dec : data -> bool, forall x, dec x = true <-> Q x.
Proof.
  intros Q [r [a [k [b [j [Htime Hspec]]]]]].
  set (B := fun x => poly b j (sz x)).
  exists (fun x => existsb (fun c => Nat.leb (sz c) (B x) &&
                              is_tt (run (poly a k (sz (N x c))) r (N x c)))%bool (datas (B x))).
  intro x. rewrite existsb_exists, Hspec. split.
  - intros [c [_ Hc]]. apply andb_prop in Hc. destruct Hc as [Hle Hc].
    exists c. split; [apply Nat.leb_le; exact Hle |].
    apply is_tt_iff in Hc. destruct Hc as [t Hc]. exact (runs_exec _ _ _ _ (run_sound _ _ _ _ _ Hc)).
  - intros [c [Hle He]]. exists c. split; [apply in_datas; exact Hle |].
    apply andb_true_intro. split; [apply Nat.leb_le; exact Hle |]. apply is_tt_iff.
    destruct (Htime x c) as [y [t [Hrun [Ht _]]]].
    exists t. rewrite (run_complete _ _ _ _ Hrun _ Ht).
    replace y with tt_; [reflexivity |]. eapply exec_det; [exact He | exact (runs_exec _ _ _ _ Hrun)].
Qed.
