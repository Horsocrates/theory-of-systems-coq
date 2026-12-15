(** * InfinitePigeonholePrice.v — what the infinite pigeonhole principle and the infinite Ramsey
      theorem cost

    WHAT IS PROVED
      (finite)    in the first 2k+1 places of a two-coloured sequence one colour occurs more than k
                  times, and which one is read off by counting: an Element for every k
      (infinite)  "one of the two colours occurs infinitely often" for every sequence gives LPO (for a
                  yes/no process the question "does it ever say yes" is answered one way or the other):
                  [infinite_pigeonhole_gives_LPO].  So no search that ends can stand behind it
      (its price) with the rule that writes yes/no answers into one sequence it is exactly LPO:
                  [infinite_pigeonhole_is_LPO] (known in constructive reverse mathematics); without that
                  rule the next rung of RoleLimitLadder, LPO_omega, is enough, and so is the excluded
                  middle
      (Ramsey)    the infinite Ramsey theorem for pairs gives the infinite pigeonhole principle, hence
                  LPO; and it is proved here from two premises written in its statement: the excluded
                  middle and the choice of a witness from a proved "there is a number"
                  (in the corpus these are [classic] and [L4_witness] of ToS_Axioms.v)

    E/R/R
      Rules    the colouring, a rule that answers at every place
      Roles    "the colour that returns without end": a role-limit; no finite stage fills it
      Elements the counts in the finite stages; the pivots chosen one after another
      P4       the passage from "more than k times in 2k+1 places, for every k" to "infinitely often"
               is the passage from a process to a verdict about the whole process; its price is LPO
               at least, and the excluded middle is enough

    STATUS: 19 Qed, 0 Admitted, 0 axioms (the premises are written in the statements)
    Author: Horsocrates (audit of the tome, Part XVII) | Date: December 2026 *)

From Stdlib Require Import List Arith Lia Bool.
From ToS Require Import foundation.RoleLimitLadder.
From ToS Require Import cs.RamseyBoundary.

(* ===================================================================== *)
(*  The finite principle: counting                                         *)
(* ===================================================================== *)

(** How many times the colour b occurs in the first n places. *)
Fixpoint times (c : nat -> bool) (b : bool) (n : nat) : nat :=
  match n with
  | O => O
  | S m => times c b m + (if Bool.eqb (c m) b then 1 else 0)
  end.

Lemma times_split : forall c n, times c true n + times c false n = n.
Proof. intros c n. induction n as [| n IH]; simpl; [ reflexivity | destruct (c n); simpl; lia ]. Qed.

(** The colour with more than k places among the first 2k+1 is computed. *)
Definition leader (c : nat -> bool) (k : nat) : bool := k <? times c true (2 * k + 1).

Theorem finite_pigeonhole_two_colours : forall c k, k < times c (leader c k) (2 * k + 1).
Proof.
  intros c k. pose proof (times_split c (2 * k + 1)) as H. unfold leader.
  destruct (k <? times c true (2 * k + 1)) eqn:E.
  - apply Nat.ltb_lt in E. exact E.
  - apply Nat.ltb_ge in E. lia.
Qed.

(* ===================================================================== *)
(*  The infinite principle and LPO                                         *)
(* ===================================================================== *)

(** The colour b returns after every place. *)
Definition infinitely_often (c : nat -> bool) (b : bool) : Prop := forall n, exists m, n <= m /\ c m = b.

Definition InfinitePigeonhole : Prop :=
  forall c : nat -> bool, infinitely_often c true \/ infinitely_often c false.

(** "The process has already said yes at some place up to m": a colouring made of any yes/no process. *)
Fixpoint already (g : nat -> bool) (m : nat) : bool :=
  match m with O => g O | S k => already g k || g (S k) end.

Lemma already_spec : forall g m, already g m = true <-> exists k, k <= m /\ g k = true.
Proof.
  intros g m. induction m as [| m IH]; simpl.
  - split; [ intro H; exists 0; split; [ lia | exact H ] | ].
    intros [k [Hk Hg]]. replace k with 0 in Hg by lia. exact Hg.
  - rewrite orb_true_iff, IH. split.
    + intros [[k [Hk Hg]] | Hg]; [ exists k; split; [ lia | exact Hg ] | exists (S m); split; [ lia | exact Hg ] ].
    + intros [k [Hk Hg]]. destruct (Nat.eq_dec k (S m)) as [-> | Hne]; [ right; exact Hg | ].
      left. exists k. split; [ lia | exact Hg ].
Qed.

(** THE PRICE FROM BELOW. *)
Theorem infinite_pigeonhole_gives_LPO : InfinitePigeonhole -> LPO.
Proof.
  intros HP g. destruct (HP (already g)) as [Ht | Hf].
  - left. destruct (Ht 0) as [m [_ Hm]]. apply already_spec in Hm.
    destruct Hm as [k [_ Hk]]. exists k. exact Hk.
  - right. intro k. destruct (Hf k) as [m [Hkm Hm]].
    destruct (g k) eqn:E; [ exfalso | reflexivity ].
    assert (Ha : already g m = true) by (apply already_spec; exists k; split; assumption).
    rewrite Ha in Hm. discriminate.
Qed.

(** The colours cannot both stop: no premise is needed for that. *)
Lemma both_colours_cannot_stop : forall c N M,
  (forall m, N <= m -> c m = false) -> (forall m, M <= m -> c m = true) -> False.
Proof.
  intros c N M Hf Ht. pose proof (Hf (N + M) ltac:(lia)) as A. pose proof (Ht (N + M) ltac:(lia)) as B.
  rewrite A in B. discriminate.
Qed.

(** THE PRICE FROM ABOVE: the next rung of the ladder (RoleLimitLadder) is enough. *)
(** The rule that writes yes/no answers, one for each number, into one sequence (a countable choice
    between two answers; it is a premise, not accepted in the corpus as an axiom). *)
Definition YesNoChoice : Prop :=
  forall P : nat -> Prop, (forall n, P n \/ ~ P n) -> exists t : nat -> bool, forall n, t n = true <-> P n.

(** THE EXACT PRICE: with that rule the infinite pigeonhole principle IS LPO. *)
Theorem infinite_pigeonhole_is_LPO : YesNoChoice -> (InfinitePigeonhole <-> LPO).
Proof.
  intros AC. split; [ exact infinite_pigeonhole_gives_LPO | ]. intros O c.
  destruct (AC (fun n => exists m, c (n + m) = true)) as [t Ht].
  { intro n. destruct (O (fun m => c (n + m))) as [H | H]; [ left; exact H | right ].
    intros [m Hm]. rewrite (H m) in Hm. discriminate. }
  destruct (O (fun n => negb (t n))) as [[n Hn] | H].
  - right. intro k. exists (n + k). split; [ lia | ]. destruct (c (n + k)) eqn:E; [ exfalso | reflexivity ].
    assert (T : t n = true) by (apply Ht; exists k; exact E). rewrite T in Hn. discriminate.
  - left. intro n. specialize (H n). assert (T : t n = true) by (destruct (t n); [ reflexivity | discriminate ]).
    apply Ht in T. destruct T as [m Hm]. exists (n + m). split; [ lia | exact Hm ].
Qed.

(** Without that rule the next rung of the ladder is enough. *)
Theorem LPO_omega_gives_infinite_pigeonhole : LPO_omega -> InfinitePigeonhole.
Proof.
  intros HO c. destruct (HO (fun k _ => c k)) as [[N HN] | Hinf].
  - right. intro n. exists (N + n). split; [ lia | ].
    destruct (c (N + n)) eqn:E; [ exfalso | reflexivity ].
    apply (HN (N + n)); [ lia | exists 0; exact E ].
  - left. intro n. destruct (Hinf n) as [k [Hk [m Hm]]]. exists k. split; assumption.
Qed.

Corollary excluded_middle_gives_infinite_pigeonhole : LEM -> InfinitePigeonhole.
Proof.
  intros lem. apply LPO_omega_gives_infinite_pigeonhole. intro a.
  destruct (lem (exists N, forall k, N <= k -> ~ fires a k)) as [H | H]; [ left; exact H | right ].
  intro N. destruct (lem (exists k, N <= k /\ fires a k)) as [K | K]; [ exact K | exfalso ].
  apply H. exists N. intros k Hk Hf. apply K. exists k. split; assumption.
Qed.

(* ===================================================================== *)
(*  The infinite Ramsey theorem for pairs                                  *)
(* ===================================================================== *)

Definition InfiniteRamsey : Prop :=
  forall c : nat -> nat -> bool, exists (b : bool) (H : nat -> nat),
    (forall k l, k < l -> H k < H l) /\ (forall k l, k < l -> c (H k) (H l) = b).

Lemma increasing_ge : forall H : nat -> nat, (forall k l, k < l -> H k < H l) -> forall n, n <= H n.
Proof.
  intros H Hinc n. induction n as [| n IH]; [ lia | ].
  pose proof (Hinc n (S n) (Nat.lt_succ_diag_r n)). lia.
Qed.

(** The colour of a pair may look at its first place only: the theorem for pairs contains the
    principle for places. *)
Theorem infinite_ramsey_gives_pigeonhole : InfiniteRamsey -> InfinitePigeonhole.
Proof.
  intros HR c. destruct (HR (fun i _ => c i)) as [b [H [Hinc Hone]]].
  assert (Hb : infinitely_often c b).
  { intro n. exists (H n). split; [ apply increasing_ge; exact Hinc | ].
    exact (Hone n (S n) (Nat.lt_succ_diag_r n)). }
  destruct b; [ left | right ]; exact Hb.
Qed.

Corollary infinite_ramsey_gives_LPO : InfiniteRamsey -> LPO.
Proof. intro H. apply infinite_pigeonhole_gives_LPO, infinite_ramsey_gives_pigeonhole, H. Qed.

(** The choice of a witness: from a proved "there is a number with P" the number itself. *)
Definition Witness : Type := forall P : nat -> Prop, (exists n, P n) -> { n : nat | P n }.

Section FromPremises.

Variable lem : LEM.
Variable witness : Witness.
Variable c : nat -> nat -> bool.

Definition unbounded (A : nat -> Prop) : Prop := forall n, exists m, n <= m /\ A m.

Definition stage : Type := { A : nat -> Prop | unbounded A }.

Definition pick_sig (A : stage) : { a : nat | proj1_sig A a }.
Proof.
  apply witness. destruct (proj2_sig A 0) as [m [_ Hm]]. exists m. exact Hm.
Defined.

Definition pick (A : stage) : nat := proj1_sig (pick_sig A).

Lemma pick_in : forall A, proj1_sig A (pick A).
Proof. intro A. exact (proj2_sig (pick_sig A)). Qed.

(** What is left of A after the place a when only the pairs (a, m) of colour b are kept. *)
Definition part (A : nat -> Prop) (a : nat) (b : bool) (m : nat) : Prop := A m /\ a < m /\ c a m = b.

Lemma one_part_unbounded : forall A a, unbounded A -> unbounded (part A a true) \/ unbounded (part A a false).
Proof.
  intros A a HA. destruct (lem (unbounded (part A a true))) as [H | H]; [ left; exact H | right ].
  assert (K : exists N, forall m, N <= m -> ~ part A a true m).
  { destruct (lem (exists N, forall m, N <= m -> ~ part A a true m)) as [K | K]; [ exact K | exfalso ].
    apply H. intro n. destruct (lem (exists m, n <= m /\ part A a true m)) as [L | L]; [ exact L | exfalso ].
    apply K. exists n. intros m Hm Hp. apply L. exists m. split; assumption. }
  destruct K as [N HN]. intro n. destruct (HA (N + n + S a)) as [m [Hm Am]]. exists m. split; [ lia | ].
  split; [ exact Am | split; [ lia | ] ]. destruct (c a m) eqn:E; [ exfalso | reflexivity ].
  apply (HN m); [ lia | ]. split; [ exact Am | split; [ lia | exact E ] ].
Qed.

Definition colour_sig (A : stage) :
  { k : nat | unbounded (part (proj1_sig A) (pick A) (Nat.eqb k 0)) }.
Proof.
  apply witness. destruct (one_part_unbounded (proj1_sig A) (pick A) (proj2_sig A)) as [H | H];
    [ exists 0 | exists 1 ]; exact H.
Defined.

Definition colour (A : stage) : bool := Nat.eqb (proj1_sig (colour_sig A)) 0.

Definition next (A : stage) : stage :=
  exist _ (part (proj1_sig A) (pick A) (colour A)) (proj2_sig (colour_sig A)).

Fixpoint run (k : nat) : stage :=
  match k with
  | O => exist _ (fun _ => True) (fun n => ex_intro _ n (conj (le_n n) I))
  | S m => next (run m)
  end.

Lemma run_later : forall i j, i < j -> forall m, proj1_sig (run j) m ->
  part (proj1_sig (run i)) (pick (run i)) (colour (run i)) m.
Proof.
  intros i j Hij. induction Hij as [| j Hij IH]; intros m Hm.
  - exact Hm.
  - apply IH. exact (proj1 Hm).
Qed.

Lemma pivots_increase : forall i j, i < j -> pick (run i) < pick (run j).
Proof. intros i j Hij. exact (proj1 (proj2 (run_later i j Hij _ (pick_in (run j))))). Qed.

Lemma pivots_homogeneous : forall i j, i < j -> c (pick (run i)) (pick (run j)) = colour (run i).
Proof. intros i j Hij. exact (proj2 (proj2 (run_later i j Hij _ (pick_in (run j))))). Qed.

(** The infinite set of one colour; the last step is the chain of RamseyBoundary. *)
Theorem ramsey_for_one_colouring : exists (b : bool) (H : nat -> nat),
  (forall k l, k < l -> H k < H l) /\ (forall k l, k < l -> c (H k) (H l) = b).
Proof.
  set (col := fun i => colour (run i)).
  assert (Hio : exists b, infinitely_often col b).
  { destruct (excluded_middle_gives_infinite_pigeonhole lem col) as [H | H]; [ exists true | exists false ]; exact H. }
  destruct Hio as [b Hb]. destruct (Hb 0) as [s0 [_ Hs0]]. exists b.
  apply (proj2 ramsey_boundary c (fun i => pick (run i)) col pivots_increase pivots_homogeneous b s0 Hs0).
  intro i. destruct (Hb (S i)) as [j [Hij Hj]]. exists j. unfold Rb.
  apply andb_true_iff. split; [ apply Nat.ltb_lt; lia | rewrite Hj; apply eqb_reflx ].
Qed.

End FromPremises.

(** THE INFINITE RAMSEY THEOREM with its price in the statement. *)
Theorem infinite_ramsey_from_premises : LEM -> Witness -> InfiniteRamsey.
Proof. intros lem w c. exact (ramsey_for_one_colouring lem w c). Qed.

(** The boundary in one statement: every finite stage is computed, the infinite verdict costs LPO at
    least, and the two premises are enough. *)
Theorem pigeonhole_and_ramsey_across_the_boundary :
  (forall c k, k < times c (leader c k) (2 * k + 1)) /\
  (InfinitePigeonhole -> LPO) /\ (YesNoChoice -> LPO -> InfinitePigeonhole) /\
  (LPO_omega -> InfinitePigeonhole) /\
  (InfiniteRamsey -> InfinitePigeonhole) /\ (LEM -> Witness -> InfiniteRamsey).
Proof.
  split; [ exact finite_pigeonhole_two_colours | ].
  split; [ exact infinite_pigeonhole_gives_LPO | ].
  split; [ intro AC; exact (proj2 (infinite_pigeonhole_is_LPO AC)) | ].
  split; [ exact LPO_omega_gives_infinite_pigeonhole | ].
  split; [ exact infinite_ramsey_gives_pigeonhole | exact infinite_ramsey_from_premises ].
Qed.
