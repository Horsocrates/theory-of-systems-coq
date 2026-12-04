(** * KraftInequality.v — Kraft's inequality for prefix-free codes as ToS System
    Elements: codewords — finite lists of bits; a code — a finite list of codewords.
    Roles:    a codeword is a path in the binary tree; 2 ^ (N - length c) is the number of
              leaves of depth N under that path.
    Rules:    no codeword is the beginning of another (prefix_free) => the leaves under
              different codewords are different => their number is at most 2 ^ N
              (kraft_inequality).  A code read by a decoder that returns the rest of the
              string is prefix-free on different symbols (decodable_prefix_free).
    Status:   Door D1a of the audit of resources of the compression line (file 32 of the
              audit folder).  Stated in natural numbers: the sum of 2 ^ (N - length c)
              instead of the sum of 2 ^ (- length c).  The converse (a prefix-free code
              exists for every list of lengths with this sum) is not formalised here.
    STATUS: 9 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import List Lia PeanoNat Bool.
Import ListNotations.
Local Open Scope nat_scope.

(* ========================================================================= *)
(* DEFINITIONS (fixed by the audit, verbatim)                                *)
(* ========================================================================= *)

Definition is_prefix (u v : list bool) : Prop := exists t : list bool, v = u ++ t.

Fixpoint prefix_free (cs : list (list bool)) : Prop :=
  match cs with
  | nil => True
  | c :: rest =>
      (forall d : list bool, In d rest -> ~ is_prefix c d /\ ~ is_prefix d c) /\ prefix_free rest
  end.

Definition kraft_sum (N : nat) (cs : list (list bool)) : nat :=
  list_sum (map (fun c : list bool => 2 ^ (N - length c)) cs).

(* ========================================================================= *)
(* 1. The two halves of the tree                                             *)
(* ========================================================================= *)

(** The codewords that begin with the bit b, with that bit taken off. *)
Fixpoint tails (b : bool) (cs : list (list bool)) : list (list bool) :=
  match cs with
  | nil => nil
  | nil :: rest => tails b rest
  | (b' :: c') :: rest => if Bool.eqb b b' then c' :: tails b rest else tails b rest
  end.

Lemma in_tails : forall (b : bool) (cs : list (list bool)) (d : list bool),
  In d (tails b cs) <-> In (b :: d) cs.
Proof.
  intros b cs d. induction cs as [|c rest IH]; cbn [tails In].
  - tauto.
  - destruct c as [|b' c'].
    + rewrite IH. split; [intros H; right; exact H |].
      intros [H | H]; [discriminate H | exact H].
    + destruct (Bool.eqb b b') eqn:E.
      * apply Bool.eqb_prop in E. subst b'. cbn [In]. rewrite IH.
        split; intros [H | H].
        -- left. subst d. reflexivity.
        -- right. exact H.
        -- left. injection H as H. exact H.
        -- right. exact H.
      * rewrite IH. split; [intros H; right; exact H |].
        intros [H | H]; [| exact H].
        injection H as H1 H2. subst b'. rewrite Bool.eqb_reflx in E. discriminate E.
Qed.

Lemma is_prefix_cons : forall (b : bool) (u v : list bool), is_prefix u v -> is_prefix (b :: u) (b :: v).
Proof.
  intros b u v [t Ht]. exists t. rewrite Ht. reflexivity.
Qed.

Lemma prefix_free_tails : forall (b : bool) (cs : list (list bool)),
  prefix_free cs -> prefix_free (tails b cs).
Proof.
  intros b cs. induction cs as [|c rest IH]; intros Hpf.
  - exact I.
  - destruct Hpf as [Hc Hrest]. specialize (IH Hrest).
    destruct c as [|b' c']; cbn [tails].
    + exact IH.
    + destruct (Bool.eqb b b') eqn:E; [| exact IH].
      apply Bool.eqb_prop in E. subst b'.
      split; [| exact IH].
      intros d Hd. apply in_tails in Hd.
      destruct (Hc (b :: d) Hd) as [H1 H2].
      split; intros Hp; [apply H1 | apply H2]; apply is_prefix_cons; exact Hp.
Qed.

Lemma kraft_sum_cons : forall (N : nat) (c : list bool) (cs : list (list bool)),
  kraft_sum N (c :: cs) = 2 ^ (N - length c) + kraft_sum N cs.
Proof. reflexivity. Qed.

Lemma kraft_sum_split : forall (N : nat) (cs : list (list bool)),
  ~ In nil cs -> kraft_sum (S N) cs = kraft_sum N (tails false cs) + kraft_sum N (tails true cs).
Proof.
  intros N cs. induction cs as [|c rest IH]; intros Hnil.
  - reflexivity.
  - assert (Hr : ~ In nil rest) by (intros H; apply Hnil; right; exact H).
    specialize (IH Hr).
    destruct c as [|b c'].
    + exfalso. apply Hnil. left. reflexivity.
    + rewrite kraft_sum_cons. cbn [tails length].
      replace (S N - S (length c')) with (N - length c') by lia.
      destruct b; cbn [Bool.eqb]; rewrite !kraft_sum_cons, IH; lia.
Qed.

(** The empty codeword is the beginning of every word: in a prefix-free code it stands alone. *)
Lemma prefix_free_nil : forall cs : list (list bool), prefix_free cs -> In nil cs -> cs = [nil].
Proof.
  intros cs Hpf Hin. destruct cs as [|c rest].
  - destruct Hin.
  - destruct Hpf as [Hc _]. destruct Hin as [Heq | Hin].
    + subst c. destruct rest as [|d rest]; [reflexivity |].
      exfalso. destruct (Hc d (or_introl eq_refl)) as [H1 _]. apply H1. exists d. reflexivity.
    + exfalso. destruct (Hc nil Hin) as [_ H2]. apply H2. exists c. reflexivity.
Qed.

(* ========================================================================= *)
(* 2. Kraft's inequality                                                     *)
(* ========================================================================= *)

Theorem kraft_inequality : forall (N : nat) (cs : list (list bool)),
  prefix_free cs -> (forall c : list bool, In c cs -> length c <= N) -> kraft_sum N cs <= 2 ^ N.
Proof.
  induction N as [|N IH]; intros cs Hpf Hlen.
  - destruct (in_dec (list_eq_dec bool_dec) nil cs) as [Hin | Hnin].
    + rewrite (prefix_free_nil cs Hpf Hin). cbn. lia.
    + destruct cs as [|c rest]; [cbn; lia |].
      exfalso. apply Hnin. left.
      specialize (Hlen c (or_introl eq_refl)). destruct c; [reflexivity | cbn in Hlen; lia].
  - destruct (in_dec (list_eq_dec bool_dec) nil cs) as [Hin | Hnin].
    + rewrite (prefix_free_nil cs Hpf Hin). change (kraft_sum (S N) [nil]) with (2 ^ (S N - 0) + 0).
      rewrite Nat.sub_0_r. lia.
    + rewrite (kraft_sum_split N cs Hnin).
      assert (H : forall b : bool, kraft_sum N (tails b cs) <= 2 ^ N).
      { intros b. apply IH.
        - apply prefix_free_tails. exact Hpf.
        - intros c Hc. apply in_tails in Hc. specialize (Hlen _ Hc). cbn [length] in Hlen. lia. }
      pose proof (H false) as H0. pose proof (H true) as H1.
      rewrite Nat.pow_succ_r'. lia.
Qed.

(* ========================================================================= *)
(* 3. A code read with the rest of the string is prefix-free                 *)
(* ========================================================================= *)

Theorem decodable_prefix_free :
  forall (A : Type) (enc : A -> list bool) (dec1 : list bool -> option (A * list bool)),
  (forall (a : A) (rest : list bool), dec1 (enc a ++ rest) = Some (a, rest)) ->
  forall xs : list A, NoDup xs -> prefix_free (map enc xs).
Proof.
  intros A enc dec1 Hdec xs Hnd.
  assert (Hpre : forall a b : A, is_prefix (enc a) (enc b) -> a = b).
  { intros a b [t Ht].
    pose proof (Hdec b nil) as H1. pose proof (Hdec a t) as H2.
    rewrite app_nil_r, Ht, H2 in H1. injection H1 as H1 _. exact H1. }
  induction Hnd as [|x xs Hx Hnd IH]; cbn [map prefix_free].
  - exact I.
  - split; [| exact IH].
    intros d Hd. apply in_map_iff in Hd. destruct Hd as [y [Hy Hiny]]. subst d.
    split; intros Hp.
    + apply Hpre in Hp. subst y. exact (Hx Hiny).
    + apply Hpre in Hp. subst y. exact (Hx Hiny).
Qed.

Theorem kraft_decodable :
  forall (A : Type) (enc : A -> list bool) (dec1 : list bool -> option (A * list bool)),
  (forall (a : A) (rest : list bool), dec1 (enc a ++ rest) = Some (a, rest)) ->
  forall (N : nat) (xs : list A), NoDup xs -> (forall x : A, In x xs -> length (enc x) <= N) ->
  kraft_sum N (map enc xs) <= 2 ^ N.
Proof.
  intros A enc dec1 Hdec N xs Hnd Hlen.
  apply kraft_inequality.
  - exact (decodable_prefix_free A enc dec1 Hdec xs Hnd).
  - intros c Hc. apply in_map_iff in Hc. destruct Hc as [x [Hx Hin]]. subst c. exact (Hlen x Hin).
Qed.
