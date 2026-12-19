(** * ConstructiveHigmanAndBoundedKruskal.v — Almost-Full Constructive WQO Algebra,
      General Higman's Lemma over Decidable Bar-WQO Alphabets, and Bounded-Depth
      Kruskal's Tree Theorem for All Heights D (Part XVIII, Chapter 18.4)

    Elements: inductive almost-full certificates AF R and boolean AF_b r;
              reverse histories xs : list A under Bar (Good R);
              words list A over arbitrary (including infinite!) decidable Bar-WQO alphabets;
              finite rooted trees t : FTree with height bound tree_depth t <= D
    Roles:    AF R / AF_b r = Vytiniotis-Coquand-Wahlstedt inductive WQO presentation;
              list_le_b r = computable scattered-subword / Higman embedding test;
              tree_embed_b = computable homeomorphic tree embedding test on FTree;
              clamp_depth D = idempotent retraction onto trees of height <= D
    Rules:    1. Part I (Equivalence AF R <-> Bar (Good R) [] & Decidable Intersection/Product,
                 0 axioms):
                 - AF R <-> Bar (Good R) [] (af_iff_bar_good) and AF_b q <-> Bar (Good ...) [];
                 - Boolean partition lemma af_partition_bool (via HigmanGeneralAlphabet.bar_good_sum)
                   and decidable intersection theorem af_inter_bool / bar_good_inter_dec
                   (requiring NO transitivity and NO axioms!);
                 - General constructive binary product closure bar_good_prod_dec / wqo_prod_dec
                   of ANY Bar-WQO with ANY decidable Bar-WQO (generalizing DicksonGeneral).
              2. Part II (General Constructive Higman's Lemma over Arbitrary Decidable
                 Bar-WQO Alphabets — Finite or Infinite! — 0 axioms):
                 - Structural induction afb_higman / bar_good_higman_dec / higman_decidable_wqo:
                   for EVERY decidable relation R with Bar (Good R) [], words list A under
                   list_le R satisfy Bar (Good (list_le R)) [] and is_wqo (list_le R) with
                   0 axioms (no classic, no Nash-Williams minimal bad sequence!);
                 - Concrete infinite-alphabet corollaries: words over (nat, <=), words over
                   d-tuples (ntuple d, ntuple_le d), and nested words list (list nat).
              3. Part III (Decidability of Homeomorphic Tree Embedding & Constructive
                 Kruskal's Tree Theorem for ALL Bounded Depths D, 0 axioms):
                 - Mutual boolean decision procedure tree_embed_b / list_embed_b with exact
                   reflection tree_embed_b_spec / tree_embed_dec;
                 - Closing KruskalFull.v line 24 ("Item 3: bounded depth by Higman is not
                   proved") and lifting Chapter 18.4 [^6] from depth <= 1 to ALL heights D:
                   for EVERY D : nat (with arbitrarily large unbounded branching degree!),
                   bar_good_kruskal_bounded_depth and kruskal_bounded_depth_wqo prove
                   0-axiom well-quasi-ordering of { t : FTree | tree_depth t <= D }.

    Scope:    Higman's lemma is proved for relations with a decision procedure
              ({R x y} + {~ R x y}) and Bar (Good R) [].  FTree is a finite ordered
              tree (the children form a list) and tree_embed is the embedding of
              FiniteTreeEmbedding.v; the Kruskal statement is proved for every fixed
              bound D on the depth.  With no bound on the depth the theorem is
              kruskal_full in KruskalTheorem.v, at the price classic.

    STATUS: 52 Qed, 0 Defined, 0 Admitted, 0 axioms (Closed under the global context)
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import Arith Lia Bool List PeanoNat.
From ToS Require Import settheory.FiniteTreeEmbedding settheory.KruskalTree.
From ToS Require Import settheory.HigmanLemma settheory.DicksonGeneral.
From ToS Require Import settheory.HigmanGeneralAlphabet.
Import ListNotations.

(* ===================================================================== *)
(** ** 1. Almost-Full presentation AF R <-> Bar (Good R) [] & Intersection *)
(* ===================================================================== *)

Inductive AF {A : Type} (R : A -> A -> Prop) : Prop :=
  | AF_now  : (forall x y : A, R x y) -> AF R
  | AF_next : (forall a : A, AF (fun x y : A => R x y \/ R a x)) -> AF R.

Lemma af_mono : forall {A : Type} (R S : A -> A -> Prop),
  (forall x y : A, R x y -> S x y) -> AF R -> AF S.
Proof.
  intros A R S Himp HR.
  revert S Himp.
  induction HR as [R Hfull | R Hall IH]; intros S Himp.
  - apply AF_now. intros x y. exact (Himp x y (Hfull x y)).
  - apply AF_next. intro a.
    apply (IH a (fun x y => S x y \/ S a x)).
    intros x y [H1 | H2]; [ left; exact (Himp x y H1) | right; exact (Himp a x H2) ].
Qed.

Lemma af_pullback : forall {A B : Type}
  (RA : A -> A -> Prop) (RB : B -> B -> Prop) (f : B -> A),
  (forall b1 b2 : B, RA (f b1) (f b2) -> RB b1 b2) ->
  AF RA -> AF RB.
Proof.
  intros A B RA RB f Href HRA.
  revert B RB f Href.
  induction HRA as [RA Hfull | RA Hall IH]; intros B RB f Href.
  - apply AF_now. intros b1 b2. exact (Href b1 b2 (Hfull (f b1) (f b2))).
  - apply AF_next. intro b0.
    apply (IH (f b0) B (fun b1 b2 => RB b1 b2 \/ RB b0 b1) f).
    intros b1 b2 [H1 | H2]; [ left; exact (Href b1 b2 H1) | right; exact (Href b0 b1 H2) ].
Qed.

Lemma bar_good_to_af_aux : forall {A : Type} (R : A -> A -> Prop) (xs : list A),
  Bar (Good R) xs ->
  AF (fun x y : A => R x y \/ Exists (fun z => R z x) xs \/ Good R xs).
Proof.
  intros A R xs Hb.
  induction Hb as [xs Hg | xs Hall IH].
  - apply AF_now. intros x y. right; right. exact Hg.
  - apply AF_next. intro a.
    apply (af_mono (fun x y => R x y \/ Exists (fun z => R z x) (a :: xs) \/ Good R (a :: xs))).
    + intros x y [Hxy | [Hex | Hga]].
      * left; left; exact Hxy.
      * inversion Hex as [z0 xs0 Hax | z0 xs0 Hex']; subst.
        -- right; left; exact Hax.
        -- left; right; left; exact Hex'.
      * inversion Hga as [z0 xs0 Hexa | z0 xs0 Hg']; subst.
        -- right; right; left; exact Hexa.
        -- left; right; right; exact Hg'.
    + exact (IH a).
Qed.

Lemma af_to_bar_good_aux : forall {A : Type} (R : A -> A -> Prop),
  AF R ->
  forall (S : A -> A -> Prop) (xs : list A),
    (forall x y : A, R x y -> S x y \/ Exists (fun z => S z x) xs \/ Good S xs) ->
    Bar (Good S) xs.
Proof.
  intros A R HR.
  induction HR as [R Hfull | R Hall IH]; intros S xs Himp.
  - apply Bar_next. intro a.
    apply Bar_next. intro b.
    destruct (Himp a b (Hfull a b)) as [Hsab | [Hex | Hgs]].
    + apply Bar_now, Good_here, Exists_cons_hd. exact Hsab.
    + apply Bar_now, Good_there, Good_here. exact Hex.
    + apply Bar_now, Good_there, Good_there. exact Hgs.
  - apply Bar_next. intro a.
    apply (IH a S (a :: xs)).
    intros x y [Hrxy | Hrax].
    + destruct (Himp x y Hrxy) as [Hsxy | [Hex | Hgs]].
      * left. exact Hsxy.
      * right; left. apply Exists_cons_tl. exact Hex.
      * right; right. apply Good_there. exact Hgs.
    + destruct (Himp a x Hrax) as [Hsax | [Hex | Hgs]].
      * right; left. apply Exists_cons_hd. exact Hsax.
      * right; right. apply Good_here. exact Hex.
      * right; right. apply Good_there. exact Hgs.
Qed.

(** ★ Fundamental Equivalence: Vytiniotis-Coquand-Wahlstedt AF <-> Bar (Good R) []! *)
Theorem af_iff_bar_good : forall {A : Type} (R : A -> A -> Prop),
  AF R <-> Bar (Good R) [].
Proof.
  intros A R. split.
  - intro HR.
    apply (af_to_bar_good_aux R HR R []).
    intros x y Hxy. left. exact Hxy.
  - intro Hb.
    apply (af_mono (fun x y => R x y \/ Exists (fun z => R z x) [] \/ Good R [])).
    + intros x y [Hxy | [Hex | Hg]].
      * exact Hxy.
      * inversion Hex.
      * inversion Hg.
    + exact (bar_good_to_af_aux R [] Hb).
Qed.

(** Boolean-partition combination of two AF relations via HigmanGeneralAlphabet.bar_good_sum! *)
Lemma af_partition_bool : forall {A : Type}
  (part : A -> bool) (M1 M2 G : A -> A -> Prop),
  (forall x y : A, part x = true -> part y = true -> M1 x y -> G x y) ->
  (forall x y : A, part x = false -> part y = false -> M2 x y -> G x y) ->
  AF M1 -> AF M2 -> AF G.
Proof.
  intros A part M1 M2 G H1 H2 HM1 HM2.
  pose (M1' := fun x y : A => part x = true -> part y = true -> G x y).
  pose (M2' := fun x y : A => part x = false -> part y = false -> G x y).
  assert (HB1 : Bar (Good M1') []).
  { apply af_iff_bar_good. apply (af_mono M1 M1'); [ | exact HM1 ].
    intros x y Hm px py. exact (H1 x y px py Hm). }
  assert (HB2 : Bar (Good M2') []).
  { apply af_iff_bar_good. apply (af_mono M2 M2'); [ | exact HM2 ].
    intros x y Hm px py. exact (H2 x y px py Hm). }
  pose proof (bar_good_sum M1' M2' HB1 HB2) as Hsum.
  apply af_iff_bar_good.
  refine (bar_good_pullback (sum_le M1' M2') G
           (fun x : A => if part x then inl x else inr x)
           _ [] Hsum [] eq_refl).
  intros x y Hs.
  destruct (part x) eqn:Ex, (part y) eqn:Ey; simpl in Hs.
  - exact (Hs Ex Ey).
  - contradiction.
  - contradiction.
  - exact (Hs Ex Ey).
Qed.

(** Boolean AF_b presentation for decidable relations q : A -> A -> bool. *)
Inductive AF_b {A : Type} (q : A -> A -> bool) : Prop :=
  | AFB_now  : (forall x y : A, q x y = true) -> AF_b q
  | AFB_next : (forall a : A, AF_b (fun x y : A => q x y || q a x)) -> AF_b q.

Lemma afb_mono : forall {A : Type} (q s : A -> A -> bool),
  (forall x y : A, q x y = true -> s x y = true) -> AF_b q -> AF_b s.
Proof.
  intros A q s Himp Hq.
  revert s Himp.
  induction Hq as [q Hfull | q Hall IH]; intros s Himp.
  - apply AFB_now. intros x y. exact (Himp x y (Hfull x y)).
  - apply AFB_next. intro a.
    apply (IH a (fun x y => s x y || s a x)).
    intros x y H. apply orb_true_iff in H. apply orb_true_iff.
    destruct H as [H1 | H2]; [ left; exact (Himp x y H1) | right; exact (Himp a x H2) ].
Qed.

Lemma af_to_afb_gen : forall {A : Type} (R : A -> A -> Prop),
  AF R ->
  forall q : A -> A -> bool,
    (forall x y : A, R x y -> q x y = true) -> AF_b q.
Proof.
  intros A R HR.
  induction HR as [R Hfull | R Hall IH]; intros q Himp.
  - apply AFB_now. intros x y. exact (Himp x y (Hfull x y)).
  - apply AFB_next. intro a.
    apply (IH a (fun x y => q x y || q a x)).
    intros x y [H1 | H2]; apply orb_true_iff;
      [ left; exact (Himp x y H1) | right; exact (Himp a x H2) ].
Qed.

Lemma afb_to_af : forall {A : Type} (q : A -> A -> bool),
  AF_b q -> AF (fun x y : A => q x y = true).
Proof.
  intros A q Hq.
  induction Hq as [q Hfull | q Hall IH].
  - apply AF_now. exact Hfull.
  - apply AF_next. intro a.
    apply (af_mono (fun x y => (q x y || q a x) = true)); [ | exact (IH a) ].
    intros x y H. apply orb_true_iff in H. exact H.
Qed.

Theorem afb_iff_bar_good : forall {A : Type} (q : A -> A -> bool),
  AF_b q <-> Bar (Good (fun x y : A => q x y = true)) [].
Proof.
  intros A q. rewrite <- af_iff_bar_good. split.
  - exact (afb_to_af q).
  - intro H. apply (af_to_afb_gen _ H q). intros x y Hxy. exact Hxy.
Qed.

Lemma afb_partition_bool : forall {A : Type}
  (part : A -> bool) (q1 q2 g : A -> A -> bool),
  (forall x y : A, part x = true -> part y = true -> q1 x y = true -> g x y = true) ->
  (forall x y : A, part x = false -> part y = false -> q2 x y = true -> g x y = true) ->
  AF_b q1 -> AF_b q2 -> AF_b g.
Proof.
  intros A part q1 q2 g H1 H2 Hq1 Hq2.
  apply (af_to_afb_gen (fun x y => g x y = true)); [ | intros x y H; exact H ].
  exact (af_partition_bool part
           (fun x y => q1 x y = true)
           (fun x y => q2 x y = true)
           (fun x y => g x y = true)
           H1 H2 (afb_to_af q1 Hq1) (afb_to_af q2 Hq2)).
Qed.

(** ★★ Decidable Intersection Theorem (0 axioms, NO transitivity required!):
    Intersecting ANY AF relation P with ANY boolean AF_b relation q stays AF! *)
Theorem af_inter_bool : forall {A : Type} (P : A -> A -> Prop) (q : A -> A -> bool),
  AF P -> AF_b q -> AF (fun x y : A => P x y /\ q x y = true).
Proof.
  intros A P q HP. revert q.
  induction HP as [P HfullP | P HallP IHP]; intros q HQ.
  - apply (af_mono (fun x y => q x y = true)); [ | exact (afb_to_af q HQ) ].
    intros x y Hq. split; [ exact (HfullP x y) | exact Hq ].
  - induction HQ as [q HfullQ | q HallQ IHQ].
    + apply (af_mono P); [ | exact (AF_next P HallP) ].
      intros x y Hp. split; [ exact Hp | exact (HfullQ x y) ].
    + apply AF_next. intro a.
      apply (af_partition_bool (fun x => q a x)
               (fun x y => (P x y \/ P a x) /\ q x y = true)
               (fun x y => P x y /\ (q x y || q a x) = true)).
      * intros x y Hqax _ [[Hpxy | Hpax] Hqxy].
        -- left. split; [ exact Hpxy | exact Hqxy ].
        -- right. split; [ exact Hpax | exact Hqax ].
      * intros x y Hnqax _ [Hpxy Hqor].
        rewrite Hnqax, orb_false_r in Hqor.
        left. split; [ exact Hpxy | exact Hqor ].
      * exact (IHP a q (AFB_next q HallQ)).
      * exact (IHQ a).
Qed.

Corollary afb_inter : forall {A : Type} (p q : A -> A -> bool),
  AF_b p -> AF_b q -> AF_b (fun x y : A => p x y && q x y).
Proof.
  intros A p q Hp Hq.
  apply (af_to_afb_gen (fun x y => (p x y = true) /\ q x y = true)).
  - exact (af_inter_bool (fun x y => p x y = true) q (afb_to_af p Hp) Hq).
  - intros x y [H1 H2]. apply andb_true_iff. split; assumption.
Qed.

Corollary afb_pullback : forall {A B : Type}
  (qa : A -> A -> bool) (qb : B -> B -> bool) (f : B -> A),
  (forall b1 b2 : B, qa (f b1) (f b2) = true -> qb b1 b2 = true) ->
  AF_b qa -> AF_b qb.
Proof.
  intros A B qa qb f Href Hqa.
  apply (af_to_afb_gen (fun b1 b2 => qb b1 b2 = true)); [ | intros x y H; exact H ].
  apply (af_pullback (fun a1 a2 => qa a1 a2 = true) (fun b1 b2 => qb b1 b2 = true) f Href).
  exact (afb_to_af qa Hqa).
Qed.

(** General decidable intersection & binary product on Bar (Good ...)! *)
Theorem bar_good_inter_dec : forall {A : Type} (P Q : A -> A -> Prop),
  (forall x y : A, {Q x y} + {~ Q x y}) ->
  Bar (Good P) [] ->
  Bar (Good Q) [] ->
  Bar (Good (fun x y : A => P x y /\ Q x y)) [].
Proof.
  intros A P Q Qdec HP HQ.
  pose (qb := fun x y : A => if Qdec x y then true else false).
  assert (Hqb : AF_b qb).
  { apply afb_iff_bar_good.
    apply (bar_good_mono_rel Q (fun x y => qb x y = true) []); [ | exact HQ ].
    intros x y Hq. unfold qb. destruct (Qdec x y); [ reflexivity | contradiction ]. }
  apply (bar_good_mono_rel (fun x y => P x y /\ qb x y = true) (fun x y => P x y /\ Q x y) []).
  - intros x y [Hp Hq]. split; [ exact Hp | ].
    unfold qb in Hq. destruct (Qdec x y) as [Hq' | _]; [ exact Hq' | discriminate ].
  - apply af_iff_bar_good.
    exact (af_inter_bool P qb (proj2 (af_iff_bar_good P) HP) Hqb).
Qed.

Definition prod_rel {A B : Type} (RA : A -> A -> Prop) (RB : B -> B -> Prop)
    (p1 p2 : A * B) : Prop :=
  RA (fst p1) (fst p2) /\ RB (snd p1) (snd p2).

Theorem bar_good_prod_dec : forall {A B : Type}
  (RA : A -> A -> Prop) (RB : B -> B -> Prop),
  (forall b1 b2 : B, {RB b1 b2} + {~ RB b1 b2}) ->
  Bar (Good RA) [] ->
  Bar (Good RB) [] ->
  Bar (Good (prod_rel RA RB)) [].
Proof.
  intros A B RA RB RBdec HA HB.
  apply (bar_good_inter_dec
           (fun p1 p2 : A * B => RA (fst p1) (fst p2))
           (fun p1 p2 : A * B => RB (snd p1) (snd p2))).
  - intros p1 p2. exact (RBdec (snd p1) (snd p2)).
  - apply af_iff_bar_good.
    apply (af_pullback RA (fun p1 p2 : A * B => RA (fst p1) (fst p2)) fst);
      [ intros p1 p2 H; exact H | exact (proj2 (af_iff_bar_good RA) HA) ].
  - apply af_iff_bar_good.
    apply (af_pullback RB (fun p1 p2 : A * B => RB (snd p1) (snd p2)) snd);
      [ intros p1 p2 H; exact H | exact (proj2 (af_iff_bar_good RB) HB) ].
Qed.

Corollary wqo_prod_dec : forall {A B : Type}
  (RA : A -> A -> Prop) (RB : B -> B -> Prop),
  (forall b1 b2 : B, {RB b1 b2} + {~ RB b1 b2}) ->
  Bar (Good RA) [] ->
  Bar (Good RB) [] ->
  is_wqo (prod_rel RA RB).
Proof.
  intros A B RA RB RBdec HA HB.
  apply bar_good_implies_wqo. exact (bar_good_prod_dec RA RB RBdec HA HB).
Qed.

(* ===================================================================== *)
(** ** 2. General Constructive Higman's Lemma over Decidable Bar-WQOs    *)
(* ===================================================================== *)

Fixpoint list_le_b {A : Type} (r : A -> A -> bool) (xs : list A) : list A -> bool :=
  match xs with
  | [] => fun _ => true
  | x :: xs' =>
      fix go (ys : list A) : bool :=
        match ys with
        | [] => false
        | y :: ys' => (r x y && list_le_b r xs' ys') || go ys'
        end
  end.

Lemma list_le_b_spec : forall {A : Type} (r : A -> A -> bool) (xs ys : list A),
  list_le_b r xs ys = true <-> list_le (fun x y : A => r x y = true) xs ys.
Proof.
  intros A r xs.
  induction xs as [| x xs' IHxs]; intro ys.
  - simpl. split; [ intros _; constructor | intros _; reflexivity ].
  - induction ys as [| y ys' IHys]; simpl.
    + split; [ discriminate | intro H; inversion H ].
    + rewrite orb_true_iff, andb_true_iff, IHxs, IHys. split.
      * intros [[Hr Htl] | Hsk].
        -- apply list_le_cons; [ exact Hr | exact Htl ].
        -- apply list_le_skip. exact Hsk.
      * intro H. inversion H as [| x0 l0 y0 m0 Hr Htl | l0 y0 m0 Hsk]; subst.
        -- left. split; [ exact Hr | exact Htl ].
        -- right. exact Hsk.
Qed.

Lemma list_le_app_compat : forall {A : Type} (R : A -> A -> Prop)
  (u1 v1 u2 v2 : list A),
  list_le R u1 v1 -> list_le R u2 v2 -> list_le R (u1 ++ u2) (v1 ++ v2).
Proof.
  intros A R u1 v1 u2 v2 H1 H2.
  induction H1 as [v1 | x u1' y v1' Hxy H1' IH | u1' y v1' H1' IH]; simpl.
  - induction v1 as [| y v1' IHv]; simpl; [ exact H2 | apply list_le_skip; exact IHv ].
  - apply list_le_cons; [ exact Hxy | exact IH ].
  - apply list_le_skip. exact IH.
Qed.

Lemma list_le_skip_prefix : forall {A : Type} (R : A -> A -> Prop)
  (w p u : list A),
  list_le R w u -> list_le R w (p ++ u).
Proof.
  intros A R w p u H.
  induction p as [| x p' IH]; simpl; [ exact H | apply list_le_skip; exact IH ].
Qed.

Lemma list_le_full_by_length : forall {A : Type} (R : A -> A -> Prop),
  (forall x y : A, R x y) ->
  forall xs ys : list A, length xs <= length ys -> list_le R xs ys.
Proof.
  intros A R Hfull xs.
  induction xs as [| x xs' IH]; intros [| y ys'] Hlen; simpl in *.
  - constructor.
  - constructor.
  - lia.
  - apply list_le_cons; [ exact (Hfull x y) | apply IH; lia ].
Qed.

Lemma afb_nat_leb : AF_b Nat.leb.
Proof.
  apply afb_iff_bar_good.
  pose proof (bar_good_ntuple 1) as H1.
  refine (bar_good_pullback (ntuple_le 1) (fun x y : nat => (x <=? y) = true)
           (fun n : nat => (tt, n))
           _ [] H1 [] eq_refl).
  intros x y [_ Hle]. simpl in Hle. apply Nat.leb_le. exact Hle.
Qed.

(** First split of word u at the earliest letter z satisfying r a z = true. *)
Fixpoint split_at_ra {A : Type} (r : A -> A -> bool) (a : A) (u : list A)
    : option (list A * A * list A) :=
  match u with
  | [] => None
  | x :: u' =>
      if r a x then Some ([], x, u')
      else match split_at_ra r a u' with
           | None => None
           | Some (u1, z, u2) => Some (x :: u1, z, u2)
           end
  end.

Lemma split_at_ra_none : forall {A : Type} (r : A -> A -> bool) (a : A) (u : list A),
  split_at_ra r a u = None ->
  forall x : A, In x u -> r a x = false.
Proof.
  intros A r a u.
  induction u as [| y u' IH]; simpl; intros Hnone x Hin; [ contradiction | ].
  destruct (r a y) eqn:Eay; [ discriminate | ].
  destruct (split_at_ra r a u') as [[[u1 z] u2] | ] eqn:Esp; [ discriminate | ].
  destruct Hin as [<- | Hin']; [ exact Eay | exact (IH eq_refl x Hin') ].
Qed.

Lemma split_at_ra_some : forall {A : Type} (r : A -> A -> bool) (a : A) (u : list A)
  (u1 : list A) (z : A) (u2 : list A),
  split_at_ra r a u = Some (u1, z, u2) ->
  u = u1 ++ z :: u2 /\ r a z = true /\ (forall x : A, In x u1 -> r a x = false).
Proof.
  intros A r a u.
  induction u as [| y u' IH]; simpl; intros u1 z u2 Hsome; [ discriminate | ].
  destruct (r a y) eqn:Eay.
  - injection Hsome as <- <- <-.
    split; [ reflexivity | split; [ exact Eay | intros x [] ] ].
  - destruct (split_at_ra r a u') as [[[v1 w] v2] | ] eqn:Esp; [ | discriminate ].
    injection Hsome as <- <- <-.
    destruct (IH v1 w v2 eq_refl) as [Eu [Haw Hno]].
    split; [ simpl; rewrite Eu; reflexivity | split; [ exact Haw | ] ].
    intros x [<- | Hin]; [ exact Eay | exact (Hno x Hin) ].
Qed.

Lemma list_le_ra_without_a : forall {A : Type} (r : A -> A -> bool) (a : A)
  (u v : list A),
  (forall x : A, In x u -> r a x = false) ->
  list_le (fun x y : A => (r x y || r a x) = true) u v ->
  list_le (fun x y : A => r x y = true) u v.
Proof.
  intros A r a u v Hno Hle.
  induction Hle as [v | x u' y v' Hxy Hle' IH | u' y v' Hle' IH].
  - constructor.
  - apply list_le_cons.
    + rewrite (Hno x (or_introl eq_refl)), orb_false_r in Hxy. exact Hxy.
    + apply IH. intros z Hz. apply Hno. right. exact Hz.
  - apply list_le_skip. exact (IH Hno).
Qed.

(** ★★★ GENERAL CONSTRUCTIVE HIGMAN THEOREM OVER ANY DECIDABLE Bar-WQO ALPHABET (0 AXIOMS)! *)
Theorem afb_higman : forall {A : Type} (r : A -> A -> bool),
  AF_b r -> AF_b (list_le_b r).
Proof.
  intros A r Hr.
  induction Hr as [r Hfull | r Hall IH].
  - (* Base case: r is universal -> length pullback of Nat.leb *)
    refine (afb_pullback Nat.leb (list_le_b r) (@length A) _ afb_nat_leb).
    intros u v Hlen. apply Nat.leb_le in Hlen.
    apply list_le_b_spec.
    apply list_le_full_by_length; [ exact Hfull | exact Hlen ].
  - (* Step case: inner structural induction on the arriving word w *)
    apply AFB_next. intro w.
    induction w as [| a w0 IHw].
    + apply AFB_now. intros u v. simpl. rewrite orb_true_r. reflexivity.
    + (* Partition 1: whether list_le_b r (a :: w0) u is already true *)
      pose (ra := fun x y : A => r x y || r a x).
      pose (part1 := fun u : list A => list_le_b r (a :: w0) u).
      apply (afb_partition_bool part1
               (fun _ _ : list A => true)
               (fun u v : list A => list_le_b r u v || list_le_b r (a :: w0) u)
               (fun u v : list A => list_le_b r u v || list_le_b r (a :: w0) u)).
      * intros u v Hu _ _. unfold part1 in Hu. rewrite Hu, orb_true_r. reflexivity.
      * intros u v _ _ H. exact H.
      * apply AFB_now. intros _ _. reflexivity.
      * (* Partition 2 (on ~ list_le_b r (a :: w0) u): whether split_at_ra r a u is Some or None *)
        pose (part2 := fun u : list A =>
                match split_at_ra r a u with Some _ => true | None => false end).
        pose (u1_of := fun u : list A =>
                match split_at_ra r a u with Some (u1, _, _) => u1 | None => [] end).
        pose (mid_of := fun u : list A =>
                match split_at_ra r a u with Some (_, z, _) => z | None => a end).
        pose (u2_of := fun u : list A =>
                match split_at_ra r a u with Some (_, _, u2) => u2 | None => [] end).
        assert (Htriple : AF_b (fun u v : list A =>
                  list_le_b ra (u1_of u) (u1_of v) &&
                  r (mid_of u) (mid_of v) &&
                  (list_le_b r (u2_of u) (u2_of v) || list_le_b r w0 (u2_of u)))).
        { apply afb_inter.
          - apply afb_inter.
            + apply (afb_pullback (list_le_b ra)
                       (fun u v => list_le_b ra (u1_of u) (u1_of v)) u1_of);
                [ intros u v H; exact H | exact (IH a) ].
            + apply (afb_pullback r (fun u v => r (mid_of u) (mid_of v)) mid_of);
                [ intros u v H; exact H | exact (AFB_next r Hall) ].
          - apply (afb_pullback (fun s t => list_le_b r s t || list_le_b r w0 s)
                     (fun u v => list_le_b r (u2_of u) (u2_of v) || list_le_b r w0 (u2_of u))
                     u2_of);
              [ intros u v H; exact H | exact IHw ]. }
        apply (afb_partition_bool part2
                 (fun u v : list A =>
                    list_le_b ra (u1_of u) (u1_of v) &&
                    r (mid_of u) (mid_of v) &&
                    (list_le_b r (u2_of u) (u2_of v) || list_le_b r w0 (u2_of u)))
                 (list_le_b ra)
                 (fun u v : list A => list_le_b r u v || list_le_b r (a :: w0) u)).
        -- (* Both u and v have split_at_ra = Some *)
           intros u v Hu Hv Hcomb.
           unfold part2, u1_of, mid_of, u2_of in *.
           destruct (split_at_ra r a u) as [[[u1 z1] u2] | ] eqn:Eu; [ | discriminate ].
           destruct (split_at_ra r a v) as [[[v1 z2] v2] | ] eqn:Ev; [ | discriminate ].
           destruct (split_at_ra_some r a u u1 z1 u2 Eu) as [Euu [Hraz1 Hnou1]].
           destruct (split_at_ra_some r a v v1 z2 v2 Ev) as [Evv [_ _]].
           apply andb_true_iff in Hcomb. destruct Hcomb as [H12 H3].
           apply andb_true_iff in H12. destruct H12 as [H1 H2].
           apply orb_true_iff in H3. apply orb_true_iff.
           destruct H3 as [Hu2v2 | Hw0u2].
           ++ left. apply list_le_b_spec.
              rewrite Euu, Evv.
              apply list_le_app_compat.
              ** apply (list_le_ra_without_a r a u1 v1 Hnou1).
                 apply list_le_b_spec. exact H1.
              ** apply list_le_cons; [ exact H2 | apply list_le_b_spec; exact Hu2v2 ].
           ++ right. apply list_le_b_spec.
              rewrite Euu.
              apply list_le_skip_prefix.
              apply list_le_cons; [ exact Hraz1 | apply list_le_b_spec; exact Hw0u2 ].
        -- (* Both u and v have split_at_ra = None *)
           intros u v Hu _ Hra.
           unfold part2 in Hu.
           destruct (split_at_ra r a u) as [[[u1 z1] u2] | ] eqn:Eu; [ discriminate | ].
           apply orb_true_iff. left. apply list_le_b_spec.
           apply (list_le_ra_without_a r a u v (split_at_ra_none r a u Eu)).
           apply list_le_b_spec. exact Hra.
        -- exact Htriple.
        -- exact (IH a).
Qed.

Theorem bar_good_higman_dec : forall {A : Type} (R : A -> A -> Prop),
  (forall x y : A, {R x y} + {~ R x y}) ->
  Bar (Good R) [] ->
  Bar (Good (list_le R)) [].
Proof.
  intros A R Rdec HR.
  pose (rb := fun x y : A => if Rdec x y then true else false).
  assert (Hrb : AF_b rb).
  { apply afb_iff_bar_good.
    apply (bar_good_mono_rel R (fun x y => rb x y = true) []); [ | exact HR ].
    intros x y Hxy. unfold rb. destruct (Rdec x y); [ reflexivity | contradiction ]. }
  pose proof (proj1 (afb_iff_bar_good (list_le_b rb)) (afb_higman rb Hrb)) as Hbar_b.
  apply (bar_good_mono_rel (fun u v => list_le_b rb u v = true) (list_le R) []); [ | exact Hbar_b ].
  intros u v Hleb.
  apply list_le_b_spec in Hleb.
  apply (list_le_mono (fun x y => rb x y = true) R); [ | exact Hleb ].
  intros x y Hxy. unfold rb in Hxy.
  destruct (Rdec x y) as [Hr | _]; [ exact Hr | discriminate ].
Qed.

Theorem higman_decidable_wqo : forall {A : Type} (R : A -> A -> Prop),
  (forall x y : A, {R x y} + {~ R x y}) ->
  Bar (Good R) [] ->
  is_wqo (list_le R).
Proof.
  intros A R Rdec HR.
  apply bar_good_implies_wqo. exact (bar_good_higman_dec R Rdec HR).
Qed.

(** Concrete Infinite-Alphabet Corollaries (0 axioms, NO classic!):
    1. Words over (nat, <=) — unbounded letters!
    2. Words over d-tuples (ntuple d, ntuple_le d) for every d : nat!
    3. Nested words-of-words list (list nat)! *)

Lemma bar_good_nat_le_0ax : Bar (Good Nat.le) [].
Proof.
  apply af_iff_bar_good.
  apply (af_mono (fun x y : nat => (x <=? y) = true) Nat.le).
  - intros x y H. apply Nat.leb_le. exact H.
  - exact (afb_to_af Nat.leb afb_nat_leb).
Qed.

Corollary bar_good_higman_nat_le : Bar (Good (list_le Nat.le)) [].
Proof.
  exact (bar_good_higman_dec Nat.le le_dec bar_good_nat_le_0ax).
Qed.

Corollary higman_nat_le_words_0ax : is_wqo (list_le Nat.le).
Proof.
  apply bar_good_implies_wqo. exact bar_good_higman_nat_le.
Qed.

Fixpoint ntuple_le_b (d : nat) : ntuple d -> ntuple d -> bool :=
  match d with
  | O => fun _ _ => true
  | S d' => fun x y => ntuple_le_b d' (fst x) (fst y) && (snd x <=? snd y)
  end.

Lemma ntuple_le_b_spec : forall (d : nat) (x y : ntuple d),
  ntuple_le_b d x y = true <-> ntuple_le d x y.
Proof.
  induction d as [| d IH]; intros x y.
  - simpl. split; [ intros _; constructor | intros _; reflexivity ].
  - simpl. unfold prod_nat_le.
    rewrite andb_true_iff, IH, Nat.leb_le. reflexivity.
Qed.

Lemma ntuple_le_dec : forall (d : nat) (x y : ntuple d),
  {ntuple_le d x y} + {~ ntuple_le d x y}.
Proof.
  intros d x y.
  destruct (ntuple_le_b d x y) eqn:E.
  - left. exact (proj1 (ntuple_le_b_spec d x y) E).
  - right. intro H. pose proof (proj2 (ntuple_le_b_spec d x y) H). congruence.
Qed.

Corollary bar_good_higman_ntuple : forall d : nat,
  Bar (Good (list_le (ntuple_le d))) [].
Proof.
  intro d.
  exact (bar_good_higman_dec (ntuple_le d) (ntuple_le_dec d) (bar_good_ntuple d)).
Qed.

Corollary higman_ntuple_words_0ax : forall d : nat,
  is_wqo (list_le (ntuple_le d)).
Proof.
  intro d. apply bar_good_implies_wqo, bar_good_higman_ntuple.
Qed.

Lemma list_le_dec : forall {A : Type} (R : A -> A -> Prop),
  (forall x y : A, {R x y} + {~ R x y}) ->
  forall u v : list A, {list_le R u v} + {~ list_le R u v}.
Proof.
  intros A R Rdec u v.
  pose (rb := fun x y : A => if Rdec x y then true else false).
  assert (Heq : list_le (fun x y => rb x y = true) u v <-> list_le R u v).
  { split.
    - apply list_le_mono. intros x y H. unfold rb in H.
      destruct (Rdec x y) as [Hr | _]; [ exact Hr | discriminate ].
    - apply list_le_mono. intros x y H. unfold rb.
      destruct (Rdec x y); [ reflexivity | contradiction ]. }
  destruct (list_le_b rb u v) eqn:E.
  - left. apply Heq, list_le_b_spec, E.
  - right. intro H. apply Heq, list_le_b_spec in H. congruence.
Qed.

Corollary bar_good_higman_nested_words :
  Bar (Good (list_le (list_le Nat.le))) [].
Proof.
  exact (bar_good_higman_dec (list_le Nat.le) (list_le_dec Nat.le le_dec) bar_good_higman_nat_le).
Qed.

Corollary higman_nested_words_0ax :
  is_wqo (list_le (list_le Nat.le)).
Proof.
  apply bar_good_implies_wqo. exact bar_good_higman_nested_words.
Qed.

(* ===================================================================== *)
(** ** 3. Decidability of Tree Embedding & Bounded-Depth Kruskal (0 ax)  *)
(* ===================================================================== *)

Lemma FTree_ind_strong (P : FTree -> Prop) :
  P FLeaf ->
  (forall cs : list FTree, (forall c : FTree, In c cs -> P c) -> P (FNode cs)) ->
  forall t : FTree, P t.
Proof.
  intros Hleaf Hnode.
  fix IH 1. intros [| cs].
  - exact Hleaf.
  - apply Hnode.
    induction cs as [| c rest IHcs]; intros c0 Hin; cbn [In] in Hin.
    + contradiction.
    + destruct Hin as [<- | Hin']; [ exact (IH c) | exact (IHcs c0 Hin') ].
Qed.

(** Computable boolean test for homeomorphic tree embedding tree_embed! *)
Fixpoint tree_embed_b (t : FTree) : FTree -> bool :=
  match t with
  | FLeaf => fun _ => true
  | FNode ts =>
      fix on_s (s : FTree) : bool :=
        match s with
        | FLeaf => false
        | FNode ss =>
            (fix any_child (l : list FTree) : bool :=
               match l with
               | [] => false
               | c :: l' => on_s c || any_child l'
               end) ss
            ||
            (fix match_list (xs : list FTree) : list FTree -> bool :=
               match xs with
               | [] => fun _ => true
               | x :: xs' =>
                   fix go_y (ys : list FTree) : bool :=
                     match ys with
                     | [] => false
                     | y :: ys' => (tree_embed_b x y && match_list xs' ys') || go_y ys'
                     end
               end) ts ss
        end
  end.

Lemma list_embed_iff_list_le : forall (xs ys : list FTree),
  list_embed xs ys <-> list_le tree_embed xs ys.
Proof.
  intros xs ys. split.
  - intro H. induction H as [ss | t ts s ss Ht Hts IH | ts s ss Hts IH].
    + constructor.
    + apply list_le_cons; [ exact Ht | exact IH ].
    + apply list_le_skip. exact IH.
  - intro H. induction H as [ss | t ts s ss Ht Hts IH | ts s ss Hts IH].
    + constructor.
    + apply lembed_cons; [ exact Ht | exact IH ].
    + apply lembed_skip. exact IH.
Qed.

Lemma match_list_eq_list_le_b : forall (ts ss : list FTree),
  (fix match_list (xs : list FTree) : list FTree -> bool :=
     match xs with
     | [] => fun _ => true
     | x :: xs' =>
         fix go_y (ys : list FTree) : bool :=
           match ys with
           | [] => false
           | y :: ys' => (tree_embed_b x y && match_list xs' ys') || go_y ys'
           end
     end) ts ss
  = list_le_b tree_embed_b ts ss.
Proof.
  induction ts as [| t ts' IHt]; intro ss; [ reflexivity | ].
  induction ss as [| s ss' IHs]; [ reflexivity | ].
  cbn [list_le_b].
  rewrite IHt, IHs. reflexivity.
Qed.

Lemma any_child_existsb : forall (f : FTree -> bool) (ss : list FTree),
  (fix any_child (l : list FTree) : bool :=
     match l with
     | [] => false
     | c :: l' => f c || any_child l'
     end) ss
  = existsb f ss.
Proof.
  intros f ss. induction ss as [| c ss' IH]; [ reflexivity | ].
  simpl. rewrite IH. reflexivity.
Qed.

Theorem tree_embed_b_spec : forall (t s : FTree),
  tree_embed_b t s = true <-> tree_embed t s.
Proof.
  intro t.
  induction t as [| ts IHt] using FTree_ind_strong.
  - intro s. simpl. split; [ intros _; constructor | intros _; reflexivity ].
  - intro s.
    induction s as [| ss IHs] using FTree_ind_strong.
    + simpl. split; [ discriminate | intro H; inversion H ].
    + cbn [tree_embed_b].
      rewrite any_child_existsb, match_list_eq_list_le_b.
      rewrite orb_true_iff, existsb_exists.
      assert (Hlist_iff : list_le_b tree_embed_b ts ss = true <-> list_embed ts ss).
      { rewrite list_le_b_spec, list_embed_iff_list_le.
        clear IHs.
        assert (Hsub : forall xs ys,
          (forall x, In x xs -> forall s0, tree_embed_b x s0 = true <-> tree_embed x s0) ->
          (list_le (fun x y => tree_embed_b x y = true) xs ys <-> list_le tree_embed xs ys)).
        { intros xs. induction xs as [| x xs' IHxs]; intros ys Hx.
          - split; intro; constructor.
          - induction ys as [| y ys' IHys].
            + split; intro H; inversion H.
            + split; intro H; inversion H as [| x0 l0 y0 m0 Hxy Htl | l0 y0 m0 Hsk]; subst.
              * apply list_le_cons.
                -- exact (proj1 (Hx x (or_introl eq_refl) y) Hxy).
                -- apply (IHxs ys'); [ intros z Hz; apply Hx; right; exact Hz | exact Htl ].
              * apply list_le_skip. exact (proj1 IHys Hsk).
              * apply list_le_cons.
                -- exact (proj2 (Hx x (or_introl eq_refl) y) Hxy).
                -- apply (IHxs ys'); [ intros z Hz; apply Hx; right; exact Hz | exact Htl ].
              * apply list_le_skip. exact (proj2 IHys Hsk). }
        exact (Hsub ts ss IHt). }
      rewrite Hlist_iff.
      split.
      * intros [[c [Hc Hemb_c]] | Hml].
        -- apply (embed_node_skip (FNode ts) c ss Hc).
           exact (proj1 (IHs c Hc) Hemb_c).
        -- apply embed_node_match. exact Hml.
      * intro H. inversion H as [| ts0 ss0 Hml | t0 c ss0 Hc Hemb_c]; subst.
        -- right. exact Hml.
        -- left. exists c. split; [ exact Hc | exact (proj2 (IHs c Hc) Hemb_c) ].
Qed.

Corollary tree_embed_dec : forall (t s : FTree),
  {tree_embed t s} + {~ tree_embed t s}.
Proof.
  intros t s.
  destruct (tree_embed_b t s) eqn:E.
  - left. exact (proj1 (tree_embed_b_spec t s) E).
  - right. intro H. pose proof (proj2 (tree_embed_b_spec t s) H). congruence.
Qed.

(** Clamping a tree to height <= D: idempotent retraction on { t | tree_depth t <= D }. *)
Fixpoint clamp_depth (D : nat) (t : FTree) : FTree :=
  match D, t with
  | O, _ => FLeaf
  | _, FLeaf => FLeaf
  | S d, FNode cs => FNode (map (clamp_depth d) cs)
  end.

Lemma fold_left_max_depth_le : forall (cs : list FTree) (init d : nat),
  fold_left (fun acc c => Nat.max acc (tree_depth c)) cs init <= d <->
  (init <= d /\ forall c : FTree, In c cs -> tree_depth c <= d).
Proof.
  induction cs as [| c rest IH]; intros init d; simpl.
  - split; [ intro H; split; [ exact H | intros c [] ] | intros [H _]; exact H ].
  - rewrite IH. split.
    + intros [Hmax Hrest]. split.
      * lia.
      * intros x [<- | Hx]; [ lia | exact (Hrest x Hx) ].
    + intros [Hinit Hall]. split.
      * pose proof (Hall c (or_introl eq_refl)). lia.
      * intros x Hx. apply Hall. right. exact Hx.
Qed.

Lemma clamp_depth_id : forall (t : FTree) (D : nat),
  tree_depth t <= D -> clamp_depth D t = t.
Proof.
  intro t.
  induction t as [| cs IH] using FTree_ind_strong; intros [| D] Hle.
  - reflexivity.
  - reflexivity.
  - simpl in Hle. lia.
  - cbn [tree_depth] in Hle.
    assert (Hfold : fold_left (fun acc c => Nat.max acc (tree_depth c)) cs 0 <= D) by lia.
    destruct (proj1 (fold_left_max_depth_le cs 0 D) Hfold) as [_ Hch].
    cbn [clamp_depth]. f_equal.
    clear Hle Hfold.
    induction cs as [| c rest IHcs]; [ reflexivity | ].
    cbn [map]. f_equal.
    + apply (IH c (or_introl eq_refl) D (Hch c (or_introl eq_refl))).
    + apply IHcs.
      * intros x Hx. apply IH. right. exact Hx.
      * intros x Hx. apply Hch. right. exact Hx.
Qed.

Lemma list_le_clamped_gives_list_embed : forall (D : nat) (cs1 cs2 : list FTree),
  list_le (fun a b : FTree => tree_embed_b (clamp_depth D a) (clamp_depth D b) = true) cs1 cs2 ->
  list_embed (map (clamp_depth D) cs1) (map (clamp_depth D) cs2).
Proof.
  intros D cs1 cs2 H.
  induction H as [cs2 | a cs1' b cs2' Hab Htl IH | cs1' b cs2' Hsk IH]; simpl.
  - constructor.
  - apply lembed_cons.
    + exact (proj1 (tree_embed_b_spec (clamp_depth D a) (clamp_depth D b)) Hab).
    + exact IH.
  - apply lembed_skip. exact IH.
Qed.

(** ★★★ Constructive Bounded-Depth Kruskal Theorem for ALL Heights D (0 axioms)! *)
Lemma afb_kruskal_clamped : forall D : nat,
  AF_b (fun s t : FTree => tree_embed_b (clamp_depth D s) (clamp_depth D t)).
Proof.
  induction D as [| D IH].
  - apply AFB_now. intros s t. reflexivity.
  - pose (rD := fun a b : FTree => tree_embed_b (clamp_depth D a) (clamp_depth D b)).
    pose proof (afb_higman rD IH) as Hhig.
    pose (is_node := fun t : FTree => match t with FLeaf => false | FNode _ => true end).
    pose (children_of := fun t : FTree => match t with FLeaf => [] | FNode cs => cs end).
    apply (afb_partition_bool is_node
             (fun s t : FTree => list_le_b rD (children_of s) (children_of t))
             (fun _ _ : FTree => true)
             (fun s t : FTree => tree_embed_b (clamp_depth (S D) s) (clamp_depth (S D) t))).
    + intros [| cs1] [| cs2] Hs Ht Hll; try discriminate.
      cbn [children_of] in Hll.
      apply tree_embed_b_spec. cbn [clamp_depth].
      apply embed_node_match.
      apply list_le_clamped_gives_list_embed.
      apply list_le_b_spec. exact Hll.
    + intros [| cs1] [| cs2] Hs _ _; try discriminate; reflexivity.
    + apply (afb_pullback (list_le_b rD)
               (fun s t : FTree => list_le_b rD (children_of s) (children_of t))
               children_of);
        [ intros s t H; exact H | exact Hhig ].
    + apply AFB_now. intros _ _. reflexivity.
Qed.

Theorem bar_good_kruskal_bounded_depth : forall D : nat,
  Bar (Good (fun s t : FTree => tree_embed (clamp_depth D s) (clamp_depth D t))) [].
Proof.
  intro D.
  pose proof (proj1 (afb_iff_bar_good _) (afb_kruskal_clamped D)) as Hb.
  apply (bar_good_mono_rel
           (fun s t => tree_embed_b (clamp_depth D s) (clamp_depth D t) = true)
           (fun s t => tree_embed (clamp_depth D s) (clamp_depth D t))
           []); [ | exact Hb ].
  intros s t H. exact (proj1 (tree_embed_b_spec _ _) H).
Qed.

Theorem kruskal_clamped_wqo : forall D : nat,
  is_wqo (fun s t : FTree => tree_embed (clamp_depth D s) (clamp_depth D t)).
Proof.
  intro D. apply bar_good_implies_wqo, bar_good_kruskal_bounded_depth.
Qed.

(** ★★★ CLOSING KruskalFull.v LINE 24 & LIFTING CHAPTER 18.4 [^6] TO ALL HEIGHTS D:
    For EVERY height bound D : nat and EVERY infinite sequence of finite trees of
    depth <= D (with arbitrarily large unbounded branching degree!), there exist
    i < j such that f i embeds homeomorphically into f j — proved with 0 axioms! *)
Theorem kruskal_bounded_depth_wqo : forall (D : nat) (f : nat -> FTree),
  (forall n : nat, tree_depth (f n) <= D) ->
  exists i j : nat, i < j /\ tree_embed (f i) (f j).
Proof.
  intros D f Hdepth.
  destruct (kruskal_clamped_wqo D f) as [i [j [Hij Hemb]]].
  rewrite (clamp_depth_id (f i) D (Hdepth i)) in Hemb.
  rewrite (clamp_depth_id (f j) D (Hdepth j)) in Hemb.
  exists i, j. split; [ exact Hij | exact Hemb ].
Qed.

(** Capstone summary of Constructive Higman and Bounded-Depth Kruskal. *)
Theorem constructive_higman_and_bounded_kruskal_capstone :
  (forall (A : Type) (R : A -> A -> Prop), AF R <-> Bar (Good R) []) /\
  (forall (A B : Type) (RA : A -> A -> Prop) (RB : B -> B -> Prop),
      (forall b1 b2 : B, {RB b1 b2} + {~ RB b1 b2}) ->
      Bar (Good RA) [] -> Bar (Good RB) [] -> is_wqo (prod_rel RA RB)) /\
  (forall (A : Type) (R : A -> A -> Prop),
      (forall x y : A, {R x y} + {~ R x y}) ->
      Bar (Good R) [] -> is_wqo (list_le R)) /\
  is_wqo (list_le Nat.le) /\
  (forall t s : FTree, tree_embed_b t s = true <-> tree_embed t s) /\
  (forall (D : nat) (f : nat -> FTree),
      (forall n : nat, tree_depth (f n) <= D) ->
      exists i j : nat, i < j /\ tree_embed (f i) (f j)).
Proof.
  split; [ exact (@af_iff_bar_good) | ].
  split; [ exact (@wqo_prod_dec) | ].
  split; [ exact (@higman_decidable_wqo) | ].
  split; [ exact higman_nat_le_words_0ax | ].
  split; [ exact tree_embed_b_spec | exact kruskal_bounded_depth_wqo ].
Qed.

