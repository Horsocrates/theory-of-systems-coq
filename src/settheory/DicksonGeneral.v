(** * DicksonGeneral.v — Constructive General d-Dimensional Dickson's Lemma
      and Monomial Ideal Basis WQO (Part X.6 & XI, Direction X-А)

    Elements: reverse prefixes xs : list A; d-tuples x : ntuple d (and list nat);
              Inductive Bar accessibility trees
    Roles:    Good R xs = finite witness of an increasing pair in history xs;
              Bar P xs = constructive inductive termination certificate (no classic);
              ntuple_le d = coordinatewise product order on N^d (= monomial divisibility!)
    Rules:    (1) Bar (Good R) [] => is_wqo R (6-line structural walk);
              (2) Capped bucket induction + ascending-ceiling spine induction:
                  Bar (Good R) [] => Bar (Good (prod_le R Nat.le)) [] (0 axioms!);
              (3) General d-dimensional Dickson's Lemma: for EVERY dimension d,
                  (ntuple d, ntuple_le d) is a WQO (dickson_general_d, 0 axioms);
              (4) Fixed-length list form (dickson_list_d) and Gordan's Monomial
                  Divisibility Theorem (no infinite sequence of pairwise
                  non-divisible monomials in k[x_1,...,x_d]).

    Upgrades HigmanLemma.dickson_pair from dimension 2 to ALL dimensions d : nat,
    100% constructively (0 axioms, no classic, no Ramsey, no L4_witness).

    STATUS: 17 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import List Lia PeanoNat.
From ToS Require Import settheory.HigmanLemma.
Import ListNotations.

(* ===================================================================== *)
(*  Part I: Inductive Good Histories, Subsequences, and Constructive Bar *)
(* ===================================================================== *)

(** A reverse-chronological history [x_n; ...; x_0] is Good for R if some
    earlier element y in the tail relates by R to a later head element x. *)
Inductive Good {A : Type} (R : A -> A -> Prop) : list A -> Prop :=
  | Good_here  : forall x xs, Exists (fun y => R y x) xs -> Good R (x :: xs)
  | Good_there : forall x xs, Good R xs -> Good R (x :: xs).

Inductive Bar {A : Type} (P : list A -> Prop) : list A -> Prop :=
  | Bar_now  : forall xs, P xs -> Bar P xs
  | Bar_next : forall xs, (forall x : A, Bar P (x :: xs)) -> Bar P xs.

Inductive subseq {A : Type} : list A -> list A -> Prop :=
  | subseq_nil  : forall ys, subseq [] ys
  | subseq_cons : forall x xs ys, subseq xs ys -> subseq (x :: xs) (x :: ys)
  | subseq_skip : forall x xs ys, subseq xs ys -> subseq xs (x :: ys).

Lemma subseq_in : forall {A : Type} (xs ys : list A) (x : A),
  subseq xs ys -> In x xs -> In x ys.
Proof.
  intros A xs ys x Hsub.
  induction Hsub as [ys | z xs ys Hsub IH | z xs ys Hsub IH]; intro Hin; cbn [In] in *.
  - contradiction.
  - destruct Hin as [-> | Hin']; [ left; reflexivity | right; apply IH, Hin' ].
  - right; apply IH, Hin.
Qed.

Lemma good_subseq : forall {A : Type} (R : A -> A -> Prop) (xs ys : list A),
  subseq xs ys -> Good R xs -> Good R ys.
Proof.
  intros A R xs ys Hsub.
  induction Hsub as [ys | x xs ys Hsub IH | x xs ys Hsub IH]; intro Hg.
  - inversion Hg.
  - inversion Hg as [x0 xs0 Hex | x0 xs0 Hg']; subst.
    + apply Good_here.
      apply Exists_exists in Hex. destruct Hex as [y [Hy Hry]].
      apply Exists_exists. exists y. split; [ exact (subseq_in xs ys y Hsub Hy) | exact Hry ].
    + apply Good_there, IH, Hg'.
  - apply Good_there, IH, Hg.
Qed.

Lemma good_mono : forall {A : Type} (R S : A -> A -> Prop) (xs : list A),
  (forall x y, R x y -> S x y) -> Good R xs -> Good S xs.
Proof.
  intros A R S xs Himp Hg.
  induction Hg as [x xs Hex | x xs Hg' IH].
  - apply Good_here.
    apply Exists_exists in Hex. destruct Hex as [y [Hy Hry]].
    apply Exists_exists. exists y. split; [ exact Hy | apply Himp, Hry ].
  - apply Good_there, IH.
Qed.

Lemma good_map_lift : forall {A B : Type} (R : A -> A -> Prop) (S : B -> B -> Prop)
  (f : A -> B) (xs : list A),
  (forall x y, R x y -> S (f x) (f y)) ->
  Good R xs -> Good S (map f xs).
Proof.
  intros A B R S f xs Himp Hg.
  induction Hg as [x xs Hex | x xs Hg' IH]; cbn [map].
  - apply Good_here.
    apply Exists_exists in Hex. destruct Hex as [y [Hy Hry]].
    apply Exists_exists. exists (f y).
    split; [ apply in_map, Hy | apply Himp, Hry ].
  - apply Good_there, IH.
Qed.

(** Reverse prefix [s (n-1); ...; s 0] of an infinite sequence s : nat -> A. *)
Fixpoint rev_prefix {A : Type} (s : nat -> A) (n : nat) : list A :=
  match n with
  | O => []
  | S k => s k :: rev_prefix s k
  end.

Lemma in_rev_prefix : forall {A : Type} (s : nat -> A) (n : nat) (y : A),
  In y (rev_prefix s n) -> exists i : nat, (i < n)%nat /\ y = s i.
Proof.
  intros A s n. induction n as [| k IH]; intros y Hin; cbn [rev_prefix In] in *.
  - contradiction.
  - destruct Hin as [<- | Hin'].
    + exists k. split; [ lia | reflexivity ].
    + destruct (IH y Hin') as [i [Hi Hy]].
      exists i. split; [ lia | exact Hy ].
Qed.

Lemma good_rev_prefix_to_pair : forall {A : Type} (R : A -> A -> Prop)
  (s : nat -> A) (n : nat),
  Good R (rev_prefix s n) ->
  exists i j : nat, (i < j)%nat /\ R (s i) (s j).
Proof.
  intros A R s n. induction n as [| k IH]; intro Hg; cbn [rev_prefix] in Hg.
  - inversion Hg.
  - inversion Hg as [x xs Hex | x xs Hg']; subst.
    + apply Exists_exists in Hex. destruct Hex as [y [Hy Hry]].
      destruct (in_rev_prefix s k y Hy) as [i [Hi ->]].
      exists i, k. split; [ exact Hi | exact Hry ].
    + exact (IH Hg').
Qed.

(** ★ Fundamental Bridge: Bar (Good R) [] constructively implies is_wqo R! *)
Theorem bar_good_implies_wqo : forall {A : Type} (R : A -> A -> Prop),
  Bar (Good R) [] -> is_wqo R.
Proof.
  intros A R Hbar s.
  assert (Hwalk : forall (xs : list A),
    Bar (Good R) xs ->
    forall n : nat, xs = rev_prefix s n ->
    exists i j : nat, (i < j)%nat /\ R (s i) (s j)).
  { intros xs Hb.
    induction Hb as [xs Hg | xs Hall IH]; intros n Hxs.
    - subst xs. exact (good_rev_prefix_to_pair R s n Hg).
    - apply (IH (s n) (S n)). cbn [rev_prefix]. f_equal. exact Hxs. }
  exact (Hwalk [] Hbar 0%nat eq_refl).
Qed.

Lemma bar_good_unit : Bar (Good (fun _ _ : unit => True)) [].
Proof.
  apply Bar_next; intro u0.
  apply Bar_next; intro u1.
  apply Bar_now, Good_here, Exists_cons_hd. exact I.
Qed.

(* ===================================================================== *)
(*  Part II: Constructive Product Theorem  Bar(Good R) => Bar(Good R x <=) *)
(* ===================================================================== *)

Definition prod_nat_le {A : Type} (R : A -> A -> Prop) (p1 p2 : A * nat) : Prop :=
  R (fst p1) (fst p2) /\ (snd p1 <= snd p2)%nat.

Definition eq_snd_R {A : Type} (R : A -> A -> Prop) (p1 p2 : A * nat) : Prop :=
  snd p1 = snd p2 /\ R (fst p1) (fst p2).

Lemma eq_snd_R_implies_prod : forall {A : Type} (R : A -> A -> Prop) (p1 p2 : A * nat),
  eq_snd_R R p1 p2 -> prod_nat_le R p1 p2.
Proof.
  intros A R [a1 n1] [a2 n2] [Heq Hr]; unfold prod_nat_le; cbn in *; split; [ exact Hr | lia ].
Qed.

(** Capped predicate on histories of pairs with snd < M:
    either some pair escapes (>= M), or two pairs at equal height satisfy R. *)
Definition capped_good {A : Type} (R : A -> A -> Prop) (M : nat)
  (ys : list (A * nat)) : Prop :=
  (exists p, In p ys /\ (M <= snd p)%nat) \/ Good (eq_snd_R R) ys.

(** Step 1: Finite-bucket induction on the height cap M! *)
Lemma bar_capped_prod : forall {A : Type} (R : A -> A -> Prop),
  Bar (Good R) [] ->
  forall M : nat, Bar (capped_good R M) [].
Proof.
  intros A R HR.
  induction M as [| M IHM].
  - (* Base M = 0: the very first pair (a, n) has 0 <= n! *)
    apply Bar_next. intros [a n].
    apply Bar_now. left. exists (a, n). split; [ left; reflexivity | lia ].
  - (* Step M -> S M: double structural induction on bucket M (HR) and < M (IHM)! *)
    assert (Hlayer :
      forall (xs : list A), Bar (Good R) xs ->
      forall (ys : list (A * nat)), Bar (capped_good R M) ys ->
      forall (zs : list (A * nat)),
        subseq (map (fun a => (a, M)) xs) zs ->
        subseq ys zs ->
        (forall p, In p ys -> (snd p < M)%nat) ->
        Bar (capped_good R (S M)) zs).
    { intros xs Hxs.
      induction Hxs as [xs Hgx | xs Hall_x IHx].
      - intros ys _ zs Hx_sub _ _.
        apply Bar_now. right.
        apply (good_subseq (eq_snd_R R) (map (fun a => (a, M)) xs) zs Hx_sub).
        apply (good_map_lift R (eq_snd_R R) (fun a => (a, M)) xs); [ | exact Hgx ].
        intros u v Huv. split; [ reflexivity | exact Huv ].
      - intros ys Hys.
        induction Hys as [ys Hcy | ys Hall_y IHy]; intros zs Hx_sub Hy_sub Hy_lt.
        + destruct Hcy as [[p [Hp Hge]] | Hgy].
          * pose proof (Hy_lt p Hp). lia.
          * apply Bar_now. right.
            exact (good_subseq (eq_snd_R R) ys zs Hy_sub Hgy).
        + apply Bar_next. intros [a n].
          destruct (Nat.le_gt_cases (S M) n) as [Hesc | Hlt_SM].
          * (* Escape >= S M *)
            apply Bar_now. left. exists (a, n).
            split; [ left; reflexivity | cbn [snd]; exact Hesc ].
          * assert (n = M \/ n < M)%nat as [-> | Hlt_M] by lia.
            -- (* Lands in top bucket M: step Hxs! *)
               apply (IHx a ys (Bar_next (capped_good R M) ys Hall_y) ((a, M) :: zs)).
               ++ cbn [map]. apply subseq_cons, Hx_sub.
               ++ apply subseq_skip, Hy_sub.
               ++ exact Hy_lt.
            -- (* Lands below M: step Hys! *)
               apply (IHy (a, n) ((a, n) :: zs)).
               ++ apply subseq_skip, Hx_sub.
               ++ apply subseq_cons, Hy_sub.
               ++ intros p [<- | Hp]; [ cbn [snd]; exact Hlt_M | apply Hy_lt, Hp ]. }
    apply (Hlayer [] HR [] IHM []).
    + constructor.
    + constructor.
    + intros p Hp; inversion Hp.
Qed.

(** Ordered spine invariant: in reverse-chronological spine_pairs, every newer
    pair has snd >= every older pair in the tail, and all have snd <= M. *)
Inductive SpineOrdered {A : Type} : list (A * nat) -> Prop :=
  | SO_nil  : SpineOrdered []
  | SO_cons : forall p ps,
      (forall q, In q ps -> (snd q <= snd p)%nat) ->
      SpineOrdered ps ->
      SpineOrdered (p :: ps).

Lemma good_fst_spine_to_prod : forall {A : Type} (R : A -> A -> Prop)
  (sp : list (A * nat)),
  SpineOrdered sp ->
  Good R (map fst sp) ->
  Good (prod_nat_le R) sp.
Proof.
  intros A R sp Hso.
  induction Hso as [| p ps Hge Hso' IH]; intro Hg; cbn [map] in Hg.
  - inversion Hg.
  - inversion Hg as [x xs Hex | x xs Hg']; subst.
    + apply Good_here.
      apply Exists_exists in Hex. destruct Hex as [a_old [Hin Hra]].
      apply in_map_iff in Hin. destruct Hin as [q [<- Hqin]].
      apply Exists_exists. exists q.
      split; [ exact Hqin | split; [ exact Hra | apply Hge, Hqin ] ].
    + apply Good_there, IH, Hg'.
Qed.

(** ★★ Step 2: Ascending-ceiling spine induction closes Bar(Good) under x Nat.le! *)
Theorem bar_good_prod_nat : forall {A : Type} (R : A -> A -> Prop),
  Bar (Good R) [] ->
  Bar (Good (prod_nat_le R)) [].
Proof.
  intros A R HR.
  assert (Hspine :
    forall (xs : list A), Bar (Good R) xs ->
    forall (sp : list (A * nat)) (M : nat),
      xs = map fst sp ->
      SpineOrdered sp ->
      (forall q, In q sp -> (snd q <= M)%nat) ->
      forall (ys : list (A * nat)), Bar (capped_good R M) ys ->
      forall (zs : list (A * nat)),
        subseq sp zs ->
        subseq ys zs ->
        (forall p, In p ys -> (snd p < M)%nat) ->
        Bar (Good (prod_nat_le R)) zs).
  { intros xs Hxs.
    induction Hxs as [xs Hgx | xs Hall_x IHx].
    - intros sp M -> Hso _ _ _ zs Hsp_sub _ _.
      apply Bar_now.
      apply (good_subseq (prod_nat_le R) sp zs Hsp_sub).
      exact (good_fst_spine_to_prod R sp Hso Hgx).
    - intros sp M Hxs_eq Hso Hsp_le ys Hys.
      induction Hys as [ys Hcy | ys Hall_y IHy]; intros zs Hsp_sub Hy_sub Hy_lt.
      + destruct Hcy as [[p [Hp Hge]] | Hgy].
        * pose proof (Hy_lt p Hp). lia.
        * apply Bar_now.
          apply (good_subseq (prod_nat_le R) ys zs Hy_sub).
          exact (good_mono (eq_snd_R R) (prod_nat_le R) ys
                   (eq_snd_R_implies_prod R) Hgy).
      + apply Bar_next. intros [a n].
        destruct (Nat.le_gt_cases M n) as [Hge_M | Hlt_M].
        * (* New ceiling n >= M: step outer spine Hxs and reset capped_good to n! *)
          eapply (IHx a ((a, n) :: sp) n).
          -- cbn [map fst]. f_equal. exact Hxs_eq.
          -- constructor; [ intros q Hq; cbn [snd]; pose proof (Hsp_le q Hq); lia | exact Hso ].
          -- intros q [<- | Hq]; [ cbn [snd]; lia | pose proof (Hsp_le q Hq); lia ].
          -- exact (bar_capped_prod R HR n).
          -- apply subseq_cons, Hsp_sub.
          -- constructor.
          -- intros p Hp; inversion Hp.
        * (* Below ceiling n < M: step inner capped_good Hys! *)
          apply (IHy (a, n) ((a, n) :: zs)).
          -- apply subseq_skip, Hsp_sub.
          -- apply subseq_cons, Hy_sub.
          -- intros p [<- | Hp]; [ cbn [snd]; exact Hlt_M | apply Hy_lt, Hp ]. }
  apply (Hspine [] HR [] 0%nat eq_refl SO_nil
           (fun q Hq => match Hq with end)
           [] (bar_capped_prod R HR 0%nat) []).
  - constructor.
  - constructor.
  - intros p Hp; inversion Hp.
Qed.

(* ===================================================================== *)
(*  Part III: General d-Dimensional Dickson's Lemma & Monomial Basis WQO  *)
(* ===================================================================== *)

Fixpoint ntuple (d : nat) : Type :=
  match d with
  | O => unit
  | S d' => (ntuple d' * nat)%type
  end.

Fixpoint ntuple_le (d : nat) : ntuple d -> ntuple d -> Prop :=
  match d with
  | O => fun _ _ => True
  | S d' => prod_nat_le (ntuple_le d')
  end.

Lemma bar_good_ntuple : forall d : nat, Bar (Good (ntuple_le d)) [].
Proof.
  induction d as [| d' IH]; cbn [ntuple_le].
  - exact bar_good_unit.
  - exact (bar_good_prod_nat (ntuple_le d') IH).
Qed.

(** ★★ GENERAL d-DIMENSIONAL DICKSON'S LEMMA (0 axioms, ALL dimensions d : nat!): *)
Theorem dickson_general_d : forall (d : nat),
  is_wqo (ntuple_le d).
Proof.
  intro d.
  apply bar_good_implies_wqo, bar_good_ntuple.
Qed.

(** Explicit coordinatewise list formulation on fixed-length lists of naturals. *)
Fixpoint vec_coord_le (u v : list nat) : Prop :=
  match u, v with
  | [], [] => True
  | x :: xs, y :: ys => (x <= y)%nat /\ vec_coord_le xs ys
  | _, _ => False
  end.

Fixpoint list_to_ntuple (d : nat) (u : list nat) : ntuple d :=
  match d with
  | O => tt
  | S d' =>
      match u with
      | [] => (list_to_ntuple d' [], 0%nat)
      | x :: xs => (list_to_ntuple d' xs, x)
      end
  end.

Lemma list_to_ntuple_le_iff : forall (d : nat) (u v : list nat),
  length u = d -> length v = d ->
  (ntuple_le d (list_to_ntuple d u) (list_to_ntuple d v) <-> vec_coord_le u v).
Proof.
  induction d as [| d' IH]; intros [| x xs] [| y ys] Hu Hv; cbn in *; try discriminate.
  - split; intro; exact I.
  - injection Hu as Hu. injection Hv as Hv.
    unfold prod_nat_le; cbn [fst snd].
    rewrite (IH xs ys Hu Hv). tauto.
Qed.

Theorem dickson_list_d : forall (d : nat) (s : nat -> list nat),
  (forall n : nat, length (s n) = d) ->
  exists i j : nat, (i < j)%nat /\ vec_coord_le (s i) (s j).
Proof.
  intros d s Hlen.
  destruct (dickson_general_d d (fun n => list_to_ntuple d (s n))) as [i [j [Hij Hle]]].
  exists i, j. split; [ exact Hij | ].
  apply (proj1 (list_to_ntuple_le_iff d (s i) (s j) (Hlen i) (Hlen j))), Hle.
Qed.

(** ★ Gordan's Monomial Divisibility Theorem (Algebraic Geometry Synergy):
    Representing a monomial x_1^(e_1) ... x_d^(e_d) by its exponent vector in N^d,
    monomial divisibility m_1 | m_2 is literally ntuple_le d m_1 m_2.
    Hence NO infinite sequence of monomials in d variables can be pairwise
    non-divisible: every sequence has i < j with m_i | m_j! *)
Definition monomial_divides (d : nat) (m1 m2 : ntuple d) : Prop :=
  ntuple_le d m1 m2.

Corollary gordan_no_infinite_monomial_antichain :
  forall (d : nat) (m : nat -> ntuple d),
    exists i j : nat, (i < j)%nat /\ monomial_divides d (m i) (m j).
Proof.
  intros d m. apply dickson_general_d.
Qed.

