(** * FiniteRamsey.v — the finite Ramsey theorem for every pair of sizes, as a search that ends

    WHAT IS PROVED
      Let c colour ordered pairs of numbers in two colours.  For every s and t there is a number
      [ramsey_bound s t] such that inside every list of that many distinct vertices the search finds
      either s vertices all of whose pairs (in the order of the list) have the colour true, or t
      vertices all of whose pairs have the colour false.  The result is not only asserted to exist:
      [ramsey_search] returns the list and its colour.
      [ramsey_bound 3 3 = 6] by computation, so for the triangle the general bound is exact: the lower
      side is the pentagon colouring [RamseyBoundary.R33_lower].

    E/R/R
      Rules    the recursion of the bound: R(s+1, t+1) = R(s, t+1) + R(s+1, t), the rule of splitting
               the rest of the vertices by the colour of their pair with the first one
      Roles    "true-clique of size s" and "false-clique of size t": two roles one list may be given
      Elements finite lists of vertices and the value of the colouring on a pair
      P4       for each pair of sizes the search is a process that ends: the finite theory is on the
               side of the Element as a whole, not only for R(3,3)

    STATUS: 16 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates (audit of the tome, Part XVII) | Date: December 2026 *)

From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.

Section Colouring.

Variable V : Type.
Variable c : V -> V -> bool.

(** Every pair of the list, taken in the order of the list, has colour b. *)
Definition one_colour (b : bool) (h : list V) : Prop := ForallOrdPairs (fun x y => c x y = b) h.

(** [h] is got from [l] by leaving some vertices out; the order is kept. *)
Inductive selected : list V -> list V -> Prop :=
| sel_nil : selected [] []
| sel_keep : forall x h l, selected h l -> selected (x :: h) (x :: l)
| sel_skip : forall x h l, selected h l -> selected h (x :: l).

Lemma selected_nil : forall l, selected [] l.
Proof. induction l; constructor; assumption. Qed.

Lemma selected_in : forall h l, selected h l -> forall x, In x h -> In x l.
Proof.
  induction 1; intros y Hy; simpl in *; [ contradiction | | right; auto ].
  destruct Hy as [-> | Hy]; [ left; reflexivity | right; auto ].
Qed.

Lemma selected_trans : forall h l, selected h l -> forall m, selected l m -> selected h m.
Proof.
  intros h l H m Hm. revert h H. induction Hm; intros h' H'.
  - exact H'.
  - inversion H'; subst; [ apply sel_keep | apply sel_skip ]; auto.
  - apply sel_skip. auto.
Qed.

Lemma selected_filter : forall (f : V -> bool) l, selected (filter f l) l.
Proof. intros f l. induction l as [| x l IH]; simpl; [ constructor | destruct (f x); constructor; exact IH ]. Qed.

Lemma selected_NoDup : forall h l, selected h l -> NoDup l -> NoDup h.
Proof.
  intros h l H. induction H as [ | x h l H IH | x h l H IH ]; intro Hn.
  - exact Hn.
  - inversion Hn as [ | x' l' Hx Hl ]; subst. constructor; [ | exact (IH Hl) ].
    intro Hin. apply Hx. exact (selected_in _ _ H _ Hin).
  - inversion Hn as [ | x' l' Hx Hl ]; subst. exact (IH Hl).
Qed.

End Colouring.

(** The bound: the borders are 0 and 1, inside — the sum of the two neighbours. *)
Fixpoint ramsey_bound (s : nat) : nat -> nat :=
  match s with
  | O => fun _ => O
  | S O => fun t => match t with O => O | S _ => 1 end
  | S (S _ as s') =>
      fix inner (t : nat) : nat :=
        match t with
        | O => O
        | S O => 1
        | S (S _ as t') => ramsey_bound s' t + inner t'
        end
  end.

Lemma ramsey_bound_step : forall s t,
  ramsey_bound (S (S s)) (S (S t)) = ramsey_bound (S s) (S (S t)) + ramsey_bound (S (S s)) (S t).
Proof. reflexivity. Qed.

Lemma ramsey_bound_0_r : forall s, ramsey_bound s 0 = 0.
Proof. intros [| [| s]]; reflexivity. Qed.

Lemma ramsey_bound_1_r : forall s, ramsey_bound (S s) 1 = 1.
Proof. intros [| s]; reflexivity. Qed.

Lemma ramsey_bound_3_3 : ramsey_bound 3 3 = 6.
Proof. reflexivity. Qed.

Lemma ramsey_bound_3_4 : ramsey_bound 3 4 = 10 /\ ramsey_bound 4 4 = 20.
Proof. split; reflexivity. Qed.

Section Search.

Variable V : Type.
Variable c : V -> V -> bool.

(** What the search returns: a selected list of the needed size together with its colour. *)
Definition found (s t : nat) (l : list V) : Type :=
  ({ h : list V | selected V h l /\ length h = s /\ one_colour V c true h }
   + { h : list V | selected V h l /\ length h = t /\ one_colour V c false h })%type.

Lemma ramsey_bound_pos : forall a b, 1 <= ramsey_bound (S a) (S b).
Proof.
  induction a as [| a IHa]; intro b; [ simpl; lia | ].
  destruct b as [| b]; [ rewrite ramsey_bound_1_r; lia | ].
  rewrite ramsey_bound_step. specialize (IHa (S b)). lia.
Qed.

(** One more vertex in front of a list chosen among the vertices joined to it by the colour b. *)
Lemma one_colour_cons : forall b v l h, selected V h (filter (fun x => eqb (c v x) b) l) ->
  one_colour V c b h -> one_colour V c b (v :: h).
Proof.
  intros b v l h Hsel Hone. constructor; [ | exact Hone ].
  apply Forall_forall. intros y Hy. apply (selected_in V _ _ Hsel) in Hy.
  apply filter_In in Hy. apply eqb_prop. exact (proj2 Hy).
Qed.

Lemma filter_colour_length : forall v l,
  length (filter (fun x => eqb (c v x) true) l) + length (filter (fun x => eqb (c v x) false) l) = length l.
Proof. intros v l. induction l as [| x l IH]; simpl; [ reflexivity | destruct (c v x); simpl; lia ]. Qed.

(** THE SEARCH.  In every list at least as long as the bound one of the two lists is found. *)
Theorem ramsey_search : forall n s t, s + t <= n -> forall l : list V,
  ramsey_bound s t <= length l -> found s t l.
Proof.
  induction n as [| n IH]; intros s t Hst l Hl.
  - left. exists []. split; [ apply selected_nil | split; [ simpl; lia | constructor ] ].
  - destruct s as [| s].
    { left. exists []. split; [ apply selected_nil | split; [ reflexivity | constructor ] ]. }
    destruct t as [| t].
    { right. exists []. split; [ apply selected_nil | split; [ reflexivity | constructor ] ]. }
    destruct l as [| v l].
    { exfalso. pose proof (ramsey_bound_pos s t). cbn [length] in Hl. lia. }
    destruct s as [| s].
    { left. exists [v]. split; [ constructor; apply selected_nil | split; [ reflexivity | repeat constructor ] ]. }
    destruct t as [| t].
    { right. exists [v]. split; [ constructor; apply selected_nil | split; [ reflexivity | repeat constructor ] ]. }
    rewrite ramsey_bound_step in Hl. simpl length in Hl.
    pose proof (filter_colour_length v l) as Hsplit.
    destruct (le_lt_dec (ramsey_bound (S s) (S (S t))) (length (filter (fun x => eqb (c v x) true) l)))
      as [Hbig | Hsmall].
    + destruct (IH (S s) (S (S t)) ltac:(lia) _ Hbig) as [[h [Hsel [Hlen Hone]]] | [h [Hsel [Hlen Hone]]]].
      * left. exists (v :: h).
        split; [ apply sel_keep; eapply selected_trans; [ exact Hsel | apply selected_filter ] | ].
        split; [ simpl; lia | exact (one_colour_cons true v l h Hsel Hone) ].
      * right. exists h.
        split; [ apply sel_skip; eapply selected_trans; [ exact Hsel | apply selected_filter ] | ].
        split; assumption.
    + assert (Hbig : ramsey_bound (S (S s)) (S t) <= length (filter (fun x => eqb (c v x) false) l)) by lia.
      destruct (IH (S (S s)) (S t) ltac:(lia) _ Hbig) as [[h [Hsel [Hlen Hone]]] | [h [Hsel [Hlen Hone]]]].
      * left. exists h.
        split; [ apply sel_skip; eapply selected_trans; [ exact Hsel | apply selected_filter ] | ].
        split; assumption.
      * right. exists (v :: h).
        split; [ apply sel_keep; eapply selected_trans; [ exact Hsel | apply selected_filter ] | ].
        split; [ simpl; lia | exact (one_colour_cons false v l h Hsel Hone) ].
Qed.

(** THE FINITE THEOREM for distinct vertices: the selected vertices are distinct too. *)
Theorem finite_ramsey : forall s t (l : list V), NoDup l -> ramsey_bound s t <= length l ->
  exists h, NoDup h /\ (forall x, In x h -> In x l) /\
            ((length h = s /\ one_colour V c true h) \/ (length h = t /\ one_colour V c false h)).
Proof.
  intros s t l Hn Hl. destruct (ramsey_search (s + t) s t (le_n _) l Hl) as [[h [Hsel Hh]] | [h [Hsel Hh]]];
    exists h; (split; [ eapply selected_NoDup; eassumption | ]);
    (split; [ apply selected_in; exact Hsel | ]); [ left | right ]; exact Hh.
Qed.

End Search.

(** In the complete graph on [ramsey_bound s s] numbered vertices one colour holds s of them. *)
Corollary ramsey_on_numbers : forall (c : nat -> nat -> bool) s,
  exists b h, length h = s /\ NoDup h /\ (forall x, In x h -> x < ramsey_bound s s) /\
              one_colour nat c b h.
Proof.
  intros c s.
  destruct (finite_ramsey nat c s s (seq 0 (ramsey_bound s s))) as [h [Hn [Hin Hh]]];
    [ apply seq_NoDup | rewrite length_seq; lia | ].
  destruct Hh as [[Hlen Hone] | [Hlen Hone]]; [ exists true | exists false ]; exists h;
    (split; [ exact Hlen | split; [ exact Hn | split; [ | exact Hone ] ] ]);
    intros x Hx; apply Hin in Hx; apply in_seq in Hx; lia.
Qed.
