(** * PlacesFromDistinction.v — The places of the row of acts ARE the numbers:
      derived from the row being made by acts of distinction

    E/R/R reading (done before coding; continues SequentialOrderP4.v, 2026-12-04).

    Elements: the places of the row of acts, p : Place R.  A place is what an act of
              distinction makes: the first place, and after a place the next one.
    Roles:    first_place — the place of the first act (no act stands before it);
              next_place  — the place made by one more act (the unit of distinction);
              row_le q p  — "q stands not later than p": p is reached from q by acts,
                            defined by the row itself, with no number in the definition;
              the count of a place — how many acts made it (place_of n = p).
    Rules:    (L1) one more act makes a NEW place and distinct places stay distinct
                   (next_place_injective, first_place_not_next);
              (generation) the row has no place except those made by acts, one after
                   another, from the first (row_generated).  No number appears in the
                   three rules.

    Proved:   (1) the places of every such row are the natural numbers: every place has
                  exactly one count (places_are_numbers), and the order of the row is
                  the order of the counts (row_le_place_of); the row is linear;
              (2) by every place finitely many acts are performed — the statement and
                  its premises contain no number (finitely_many_acts_by_every_place);
                  counted, they are at most count + 1 (at_most_count_plus_one_acts);
              (3) every system of acts over such a row is a SequentialActSystem
                  (sequential_of_row), so all theorems of SequentialOrderP4.v hold for
                  it; P4 holds at every place (P4_at_every_place);
              (4) the row of UNITS of distinction (a place = the list of units made
                  before it) satisfies the three rules, generation by a THEOREM
                  (unit_row); the place of a stage — of a given list of performed acts
                  — is its count in the sense of CountingPresence.v
                  (place_of_stage_counts): a number is a count of units of distinction,
                  and a place of the row is such a count;
              (5) the generation rule is what excludes an infinite past: a row with
                  injective succession and a first place, but with places made by no
                  act, has a place with infinitely many places before it
                  (ungenerated_row_has_infinite_past).

    P4 diagnostic ("could it be otherwise?").  Once a place is what acts make, it could
    not fail to be a number.  What could be otherwise is a "row" with places made by no
    act — item (5); there finiteness fails.

    WHAT IS AND IS NOT CLAIMED.
      - The premise of SequentialOrderP4.v "the places of the row are natural numbers"
        is now a theorem.  What stands in its place is the DEFINITION of a place: a
        place is made by an act (generation).  In the row of units this is list
        induction, i.e. it rests on the notion of inductive construction of the
        proof system itself: "nothing but what is built".
      - Mathematically (1) is Dedekind's categoricity of simply infinite systems
        (1888); the novelty is the place of the argument in the corpus, not the theorem.
      - "One place holds at most one act" stays in the type of the history, as in
        SequentialOrderP4.v.

    STATUS: 20 Qed + 2 Defined, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import PeanoNat Lia List ZArith.
From ToS Require Import foundation.P4CompletedInfinity.
From ToS Require Import foundation.CausalHistoryP4.
From ToS Require Import foundation.SequentialOrderP4.
From ToS Require Import foundation.Distinction.
From ToS Require Import foundation.CountingPresence.
Import ListNotations.

Local Open Scope nat_scope.

(* ===================================================================== *)
(*  Part I: a row made by acts of distinction                             *)
(* ===================================================================== *)

Record DistinctionRow : Type := mkDistinctionRow {
  Place : Type;

  (** The place of the first act. *)
  first_place : Place;

  (** One more act of distinction makes the next place. *)
  next_place : Place -> Place;

  (** L1: places made after distinct places are distinct. *)
  next_place_injective : forall p q : Place, next_place p = next_place q -> p = q;

  (** L1: the first place is made after no place. *)
  first_place_not_next : forall p : Place, next_place p <> first_place;

  (** Generation: the row has no place except those made by acts, one after another,
      from the first. *)
  row_generated : forall P : Place -> Prop,
      P first_place -> (forall p : Place, P p -> P (next_place p)) ->
      forall p : Place, P p
}.

(** [chain_le nx q p]: p is reached from q by steps of [nx].  Defined by the steps
    themselves; no number in the definition. *)
Inductive chain_le {P : Type} (nx : P -> P) (q : P) : P -> Prop :=
  | chain_le_refl : chain_le nx q q
  | chain_le_next : forall p : P, chain_le nx q p -> chain_le nx q (nx p).

(** q stands not later than p in the row. *)
Definition row_le (R : DistinctionRow) (q p : Place R) : Prop :=
  chain_le (next_place R) q p.

(** q stands strictly before p. *)
Definition row_lt (R : DistinctionRow) (q p : Place R) : Prop :=
  row_le R (next_place R q) p.

Lemma in_opt_list : forall (A : Type) (o : option A) (a : A),
  In a (opt_list o) <-> o = Some a.
Proof.
  intros A o a. destruct o as [b |]; cbn [opt_list In].
  - split.
    + intros [H | []]. subst b. reflexivity.
    + intro H. injection H as H. left. exact H.
  - split.
    + intros [].
    + discriminate.
Qed.

Lemma row_le_first_inv : forall (R : DistinctionRow) (q : Place R),
  row_le R q (first_place R) -> q = first_place R.
Proof.
  intros R q H. unfold row_le in H.
  remember (first_place R) as o eqn:Ho.
  destruct H as [| p H].
  - reflexivity.
  - exfalso. exact (first_place_not_next R p Ho).
Qed.

Lemma row_le_next_inv : forall (R : DistinctionRow) (q p : Place R),
  row_le R q (next_place R p) -> q = next_place R p \/ row_le R q p.
Proof.
  intros R q p H. unfold row_le in *.
  remember (next_place R p) as np eqn:Hnp.
  destruct H as [| p' H].
  - left. reflexivity.
  - right. apply (next_place_injective R) in Hnp. subst p'. exact H.
Qed.

(* ===================================================================== *)
(*  Part II: the places are the numbers                                   *)
(* ===================================================================== *)

(** The place made by n acts after the first one. *)
Fixpoint place_of (R : DistinctionRow) (n : nat) : Place R :=
  match n with
  | O => first_place R
  | S m => next_place R (place_of R m)
  end.

Lemma place_of_injective : forall (R : DistinctionRow) (m n : nat),
  place_of R m = place_of R n -> m = n.
Proof.
  intros R m. induction m as [| m IH]; intros [| n] H; cbn [place_of] in H.
  - reflexivity.
  - exfalso. exact (first_place_not_next R _ (eq_sym H)).
  - exfalso. exact (first_place_not_next R _ H).
  - f_equal. apply IH. apply (next_place_injective R). exact H.
Qed.

Lemma place_of_surjective : forall (R : DistinctionRow) (p : Place R),
  exists n : nat, place_of R n = p.
Proof.
  intro R.
  apply (row_generated R (fun p => exists n : nat, place_of R n = p)).
  - exists O. reflexivity.
  - intros p [n Hn]. exists (S n). cbn [place_of]. rewrite Hn. reflexivity.
Qed.

(** ★★ The places of a row made by acts of distinction are the natural numbers:
    every place has exactly one count. *)
Theorem places_are_numbers : forall (R : DistinctionRow) (p : Place R),
  exists! n : nat, place_of R n = p.
Proof.
  intros R p. destruct (place_of_surjective R p) as [n Hn].
  exists n. split; [ exact Hn | ].
  intros m Hm. apply (place_of_injective R). rewrite Hn, Hm. reflexivity.
Qed.

(** ★ The order of the row is the order of the counts. *)
Theorem row_le_place_of : forall (R : DistinctionRow) (m n : nat),
  row_le R (place_of R m) (place_of R n) <-> m <= n.
Proof.
  intros R m n. split.
  - revert m. induction n as [| n IH]; intros m H.
    + cbn [place_of] in H. apply row_le_first_inv in H.
      change (first_place R) with (place_of R O) in H.
      apply place_of_injective in H. lia.
    + cbn [place_of] in H. apply row_le_next_inv in H. destruct H as [H | H].
      * change (next_place R (place_of R n)) with (place_of R (S n)) in H.
        apply place_of_injective in H. lia.
      * apply IH in H. lia.
  - intro H. unfold row_le. induction H as [| k H IH].
    + apply chain_le_refl.
    + cbn [place_of]. apply chain_le_next. exact IH.
Qed.

(** The row is linear: of two places one stands not later than the other. *)
Theorem row_le_total : forall (R : DistinctionRow) (p q : Place R),
  row_le R p q \/ row_le R q p.
Proof.
  intros R p q.
  destruct (place_of_surjective R p) as [m Hm].
  destruct (place_of_surjective R q) as [n Hn]. subst p q.
  destruct (Nat.le_ge_cases m n) as [H | H].
  - left. apply row_le_place_of. exact H.
  - right. apply row_le_place_of. exact H.
Qed.

(* ===================================================================== *)
(*  Part III: finitely many acts by every place                           *)
(* ===================================================================== *)

(** The act [a] is performed by the place [p]: it stands at a place not later than p. *)
Definition performed_by_place (R : DistinctionRow) (A : Type)
  (h : Place R -> option A) (p : Place R) (a : A) : Prop :=
  exists q : Place R, row_le R q p /\ h q = Some a.

(** ★★ By every place of the row finitely many acts are performed.  Neither the
    statement nor its premises contain a number: the list is built along the row. *)
Theorem finitely_many_acts_by_every_place :
  forall (R : DistinctionRow) (A : Type) (h : Place R -> option A) (p : Place R),
    exists l : list A, forall a : A, performed_by_place R A h p a <-> In a l.
Proof.
  intros R A h.
  apply (row_generated R
           (fun p => exists l : list A,
                       forall a : A, performed_by_place R A h p a <-> In a l)).
  - exists (opt_list (h (first_place R))). intro a. split.
    + intros [q [Hq Hh]]. apply row_le_first_inv in Hq. subst q.
      apply in_opt_list. exact Hh.
    + intro Hin. apply in_opt_list in Hin.
      exists (first_place R). split; [ apply chain_le_refl | exact Hin ].
  - intros p [l Hl]. exists (l ++ opt_list (h (next_place R p))). intro a. split.
    + intros [q [Hq Hh]]. apply in_or_app.
      apply row_le_next_inv in Hq. destruct Hq as [Hq | Hq].
      * right. subst q. apply in_opt_list. exact Hh.
      * left. apply Hl. exists q. split; assumption.
    + intro Hin. apply in_app_or in Hin. destruct Hin as [Hin | Hin].
      * apply Hl in Hin. destruct Hin as [q [Hq Hh]].
        exists q. split; [ apply chain_le_next; exact Hq | exact Hh ].
      * apply in_opt_list in Hin.
        exists (next_place R p). split; [ apply chain_le_refl | exact Hin ].
Qed.

Lemma row_performed_bound :
  forall (R : DistinctionRow) (A : Type) (h : Place R -> option A) (n : nat),
    exists l : list A,
      (forall a : A, performed_by_place R A h (place_of R n) a -> In a l) /\
      length l <= S n.
Proof.
  intros R A h n. induction n as [| n [l [Hl Hlen]]].
  - exists (opt_list (h (first_place R))). split.
    + intros a [q [Hq Hh]]. cbn [place_of] in Hq.
      apply row_le_first_inv in Hq. subst q. apply in_opt_list. exact Hh.
    + destruct (h (first_place R)); cbn; lia.
  - exists (l ++ opt_list (h (place_of R (S n)))). split.
    + intros a [q [Hq Hh]]. apply in_or_app. cbn [place_of] in Hq.
      apply row_le_next_inv in Hq. destruct Hq as [Hq | Hq].
      * right. subst q. apply in_opt_list. exact Hh.
      * left. apply Hl. exists q. split; assumption.
    + rewrite length_app. destruct (h (place_of R (S n))); cbn; lia.
Qed.

(** ★ Counted: by the place of count n at most n + 1 distinct acts are performed. *)
Theorem at_most_count_plus_one_acts :
  forall (R : DistinctionRow) (A : Type) (h : Place R -> option A)
         (n : nat) (sample : list A),
    NoDup sample ->
    (forall a : A, In a sample -> performed_by_place R A h (place_of R n) a) ->
    length sample <= S n.
Proof.
  intros R A h n sample Hnd Hsub.
  destruct (row_performed_bound R A h n) as [l [Hl Hlen]].
  apply Nat.le_trans with (length l); [ | exact Hlen ].
  apply NoDup_incl_length; [ exact Hnd | ].
  intros a Ha. apply Hl, Hsub, Ha.
Qed.

(* ===================================================================== *)
(*  Part IV: systems of acts over a row; P4 at every place                *)
(* ===================================================================== *)

Record RowActSystem : Type := mkRowActSystem {
  rrow : DistinctionRow;
  RAct : Type;
  ract_id : RAct -> nat;
  rlevel : RAct -> nat;

  (** L5 (sequence): a place of the row holds at most one act. *)
  rhistory : Place rrow -> option RAct;

  (** L1: distinct acts constitute distinct elements. *)
  RL1_determinate_identity :
    forall a b : RAct, ract_id a = ract_id b -> a = b;

  (** L5 (hierarchy): an act of a lower level stands before any act of a higher one. *)
  RL5_level_before_next :
    forall (p q : Place rrow) (a b : RAct),
      rhistory p = Some a -> rhistory q = Some b ->
      rlevel a < rlevel b -> row_lt rrow p q
}.

(** Every system of acts over a row made by acts is a system of SequentialOrderP4.v:
    its places are numbered by their counts. *)
Definition sequential_of_row (W : RowActSystem) : SequentialActSystem.
Proof.
  refine (mkSequentialActSystem
            (RAct W)
            (ract_id W)
            (rlevel W)
            (fun n => rhistory W (place_of (rrow W) n))
            (RL1_determinate_identity W)
            _).
  intros j k a b Hj Hk Hlt.
  pose proof (RL5_level_before_next W _ _ a b Hj Hk Hlt) as H.
  unfold row_lt in H.
  change (next_place (rrow W) (place_of (rrow W) j))
    with (place_of (rrow W) (S j)) in H.
  apply (proj1 (row_le_place_of (rrow W) (S j) k)) in H. lia.
Defined.

(** ★ P4 for every system of acts over a row made by acts. *)
Theorem row_order_implies_P4 : forall W : RowActSystem,
  P4_stage_bounded (sid_actual_at (sequential_of_row W)).
Proof.
  intro W. apply sequential_order_implies_P4.
Qed.

(** The element [n] is actual at the place [p]. *)
Definition rid_actual_at (W : RowActSystem) (p : Place (rrow W)) (n : nat) : Prop :=
  exists a : RAct W,
    performed_by_place (rrow W) (RAct W) (rhistory W) p a /\ ract_id W a = n.

(** ★★ P4 at every place: the elements actual at a place are bounded.  The moment is
    a place of the row, not a number given in advance. *)
Theorem P4_at_every_place : forall (W : RowActSystem) (p : Place (rrow W)),
  exists bound : nat, forall n : nat, rid_actual_at W p n -> n <= bound.
Proof.
  intros W p.
  destruct (place_of_surjective (rrow W) p) as [t Ht]. subst p.
  destruct (sequential_order_implies_P4 (sequential_of_row W) t) as [B HB].
  exists B. intros n [a [[q [Hq Hh]] Hid]]. apply HB.
  exists a. split; [ | exact Hid ].
  destruct (place_of_surjective (rrow W) q) as [k Hk]. subst q.
  exists k. split; [ | exact Hh ].
  apply (proj1 (row_le_place_of (rrow W) k t)). exact Hq.
Qed.

(* ===================================================================== *)
(*  Part V: the row of units of distinction                               *)
(* ===================================================================== *)

(** A place is the list of the units of distinction made before it: the first place
    has none, one more act adds one unit.  Generation is a theorem here. *)
Definition unit_row : DistinctionRow.
Proof.
  refine (mkDistinctionRow (list unit) [] (fun s => tt :: s) _ _ _).
  - intros p q H. injection H as H. exact H.
  - intros p H. discriminate H.
  - intros P H0 Hs p. induction p as [| u s IH].
    + exact H0.
    + destruct u. apply Hs. exact IH.
Defined.

(** A place of the row of units is the count of its units. *)
Lemma unit_place_is_its_length : forall p : list unit,
  p = place_of unit_row (length p).
Proof.
  induction p as [| u s IH]; cbn [length place_of].
  - reflexivity.
  - destruct u. change (next_place unit_row (place_of unit_row (length s)))
      with (tt :: place_of unit_row (length s)).
    f_equal. exact IH.
Qed.

(** The place of a stage: one unit for every performed act, whatever the acts are. *)
Definition stage_place {A : Type} (s : list A) : Place unit_row :=
  map (fun _ => tt) s.

(** ★ The place of a stage is its count. *)
Theorem stage_place_is_count : forall (A : Type) (s : list A),
  stage_place s = place_of unit_row (length s).
Proof.
  intros A s. unfold stage_place.
  rewrite (unit_place_is_its_length (map (fun _ : A => tt) s)).
  rewrite length_map. reflexivity.
Qed.

(** ★ For a given list of performed distinctions: its count in the sense of
    CountingPresence.v is n exactly when its place in the row of units is the place
    of count n.  A number is a count of units of distinction; a place of the row is
    such a count. *)
Theorem place_of_stage_counts : forall (Ds : list Distinction) (n : nat),
  counts Ds n <-> stage_place Ds = place_of unit_row n.
Proof.
  intros Ds n. unfold counts. rewrite stage_place_is_count. split.
  - intro H. rewrite H. reflexivity.
  - intro H. apply (place_of_injective unit_row). exact H.
Qed.

(* ===================================================================== *)
(*  Part VI: what the generation rule excludes                            *)
(* ===================================================================== *)

(** A "row" of two parts: the places made by acts (inl) and a second part in which
    every place has a predecessor and none is first (inr). *)
Definition two_part_next (x : nat + Z) : nat + Z :=
  match x with
  | inl n => inl (S n)
  | inr z => inr (z + 1)%Z
  end.

Lemma two_part_chain : forall (k : nat) (z : Z),
  chain_le two_part_next (inr z) (inr (z + Z.of_nat k)%Z).
Proof.
  induction k as [| k IH]; intro z.
  - replace (z + Z.of_nat 0)%Z with z by lia. apply chain_le_refl.
  - replace (z + Z.of_nat (S k))%Z with ((z + Z.of_nat k) + 1)%Z by lia.
    apply (chain_le_next two_part_next (inr z) (inr (z + Z.of_nat k)%Z)).
    apply IH.
Qed.

(** The second part is made by no act: generation fails for the two-part row. *)
Lemma two_part_row_not_generated :
  ~ (forall P : nat + Z -> Prop,
       P (inl O) -> (forall p : nat + Z, P p -> P (two_part_next p)) ->
       forall p : nat + Z, P p).
Proof.
  intro Hgen.
  apply (Hgen (fun x => match x with inl _ => True | inr _ => False end)
              I
              (fun p => match p with inl _ => fun H => H | inr _ => fun H => H end)
              (inr 0%Z)).
Qed.

(** ★★ Without generation finiteness fails: succession is injective, there is a first
    place, and yet some place has infinitely many places before it — no finite list
    holds them all. *)
Theorem ungenerated_row_has_infinite_past :
  exists (P : Type) (first : P) (nx : P -> P),
    (forall p q : P, nx p = nx q -> p = q) /\
    (forall p : P, nx p <> first) /\
    exists p : P, ~ exists l : list P, forall q : P, chain_le nx q p -> In q l.
Proof.
  exists (nat + Z)%type, (inl O), two_part_next.
  split; [ | split ].
  - intros [m | y] [n | z] H; cbn in H; try discriminate H.
    + injection H as H. rewrite H. reflexivity.
    + injection H as H. f_equal. lia.
  - intros [n | z] H; cbn in H; discriminate H.
  - exists (inr 0%Z). intros [l Hl].
    pose (f := fun k : nat => @inr nat Z (- Z.of_nat k)%Z).
    assert (Hinj : forall m n : nat, f m = f n -> m = n).
    { intros m n H. unfold f in H. injection H as H. lia. }
    assert (Hnd : NoDup (map f (seq 0 (S (length l))))).
    { apply map_injective_NoDup; [ exact Hinj | apply seq_NoDup ]. }
    assert (Hincl : incl (map f (seq 0 (S (length l)))) l).
    { intros x Hx. apply in_map_iff in Hx. destruct Hx as [k [Hk _]]. subst x.
      apply Hl. unfold f.
      pose proof (two_part_chain k (- Z.of_nat k)%Z) as Hc.
      replace (- Z.of_nat k + Z.of_nat k)%Z with 0%Z in Hc by lia.
      exact Hc. }
    pose proof (NoDup_incl_length Hnd Hincl) as Hlen.
    rewrite length_map, length_seq in Hlen. lia.
Qed.

(* ===================================================================== *)
(*  Synthesis                                                             *)
(* ===================================================================== *)

(** ★★ Synthesis. *)
Theorem places_from_distinction_synthesis :
  (* 1. the places of a row made by acts are the numbers *)
  (forall (R : DistinctionRow) (p : Place R), exists! n : nat, place_of R n = p) /\
  (* 2. the order of the row is the order of the counts *)
  (forall (R : DistinctionRow) (m n : nat),
      row_le R (place_of R m) (place_of R n) <-> m <= n) /\
  (* 3. finitely many acts by every place — no number in the premises *)
  (forall (R : DistinctionRow) (A : Type) (h : Place R -> option A) (p : Place R),
      exists l : list A, forall a : A, performed_by_place R A h p a <-> In a l) /\
  (* 4. P4 at every place *)
  (forall (W : RowActSystem) (p : Place (rrow W)),
      exists bound : nat, forall n : nat, rid_actual_at W p n -> n <= bound) /\
  (* 5. the place of a stage in the row of units is its count *)
  (forall (A : Type) (s : list A), stage_place s = place_of unit_row (length s)) /\
  (* 6. without generation some place has an infinite past *)
  (exists (P : Type) (first : P) (nx : P -> P),
      (forall p q : P, nx p = nx q -> p = q) /\
      (forall p : P, nx p <> first) /\
      exists p : P, ~ exists l : list P, forall q : P, chain_le nx q p -> In q l).
Proof.
  split; [ exact places_are_numbers | ].
  split; [ exact row_le_place_of | ].
  split; [ exact finitely_many_acts_by_every_place | ].
  split; [ exact P4_at_every_place | ].
  split; [ exact stage_place_is_count | ].
  exact ungenerated_row_has_infinite_past.
Qed.
