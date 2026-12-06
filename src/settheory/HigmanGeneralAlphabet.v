(** * HigmanGeneralAlphabet.v — Constructive Higman's Lemma for Arbitrary Finite
      Alphabets, Bar-WQO Algebra, Haines Finite-Basis Theorem, and Hybrid
      Higman-Dickson Product WQO (Sub-Package P2.3d: Direction X-B.2; Chapter X.6)

    Theory of Systems — Verified Mathematics Volume (Package 3, Sub-Package P2.3d)

    Elements: finite alphabets (A, A_eq_dec, alphabet), canonical finite types
              Fin k (for all k : nat), words list A, scattered subword /
              embedding witnesses list_le R and subseq, active-letter stripping
              histories T a zs ws, and hybrid configurations Sigma^* x N^d.
    Roles:    Good R xs as finite increasing-pair certificate in reverse history;
              Bar (Good R) [] as constructive inductive WQO witness;
              MultiBar as finite-product accessibility over active letter slots;
              T a zs ws (Coquand-Fridlender stripping relation) as inductive
              descent reducing head-matched words a :: u to tails u;
              Fin k as canonical k-letter alphabet resolving the former PHorizon
              row RHigmanGeneralAlphabet of ChoicePriceMap.v (PZero since 2026-12-04).
    Rules:    1. Part I (Constructive Algebra of Bar-WQOs, 0 axioms):
                 Bar (Good R) [] is closed under empty types (bar_good_empty),
                 monotonicity/pullbacks (bar_good_pullback, wqo_retraction),
                 disjoint sums A + B (bar_good_sum, wqo_sum), options
                 (bar_good_option), and finite discrete pigeonhole on any
                 enumerated type (bar_good_finite_eq, wqo_finite_eq).
              2. Part II (Multi-Slot Accessibility & Stripping Relation T, 0 axioms):
                 bar_good_cons proves Bar (Good R) zs -> Bar (Good R) (x :: zs)
                 in 3 lines without recursion; mb_cons proves binary/iterated
                 product accessibility MultiBar P slots from Forall (Bar P) slots;
                 Coquand-Fridlender's 3-constructor relation T a zs ws lifts
                 Good (list_le eq) from stripped tail histories zs to full word
                 histories ws (T_good_lift), and list_le (@eq A) is proved
                 identical to scattered subword embedding subseq (list_le_eq_iff_subseq).
              3. Part III (General Constructive Higman's Lemma for All Finite
                 Alphabets, 0 axioms — closing ChoicePriceMap.RHigmanGeneralAlphabet):
                 Three-level nested structural induction (number m of missing
                 letters -> MultiBar over active letter slots -> structural
                 induction on the arriving word w) proves Bar (Good (list_le eq)) []
                 and is_wqo (list_le eq) for EVERY finite alphabet A of ANY
                 size k >= 0 (bar_good_higman_finite, higman_general_alphabet),
                 and more generally for EVERY reflexive relation R on any finite
                 alphabet (bar_good_higman_finite_refl, higman_finite_refl_wqo),
                 instantiated on bool (2 letters), Fin k for all k : nat, and
                 bounded-letter sequences in list nat (higman_bounded_nat_words).
              4. Part IV (Haines Upward-Closed Basis & Hybrid Higman-Dickson
                 Lossy-Channel x Counter WQO, 0 axioms):
                 - No infinite subword antichain over any finite alphabet and
                   inevitable redundancy of upward-closed language generators
                   (haines_no_infinite_antichain, upward_closure_redundant_step);
                 - Because Part III proves Bar (Good (list_le eq)) [] (not merely
                   classical is_wqo), feeding it directly into DicksonGeneral's
                   bar_good_prod_nat d times proves WITH ZERO RAMSEY AND ZERO
                   AXIOMS that (list A * ntuple d, list_le eq x ntuple_le d) is
                   a WQO for every finite alphabet A and every dimension d : nat
                   (bar_good_higman_dickson, higman_dickson_hybrid_wqo)!
              5. Part V (ChoicePriceMap Horizon Resolution Certificate, 0 axioms):
                 Machine-checked synthesis higman_horizon_resolved upgrading
                 Part X's former PHorizon item RHigmanGeneralAlphabet ("Higman's
                 lemma for an alphabet of two or more letters") to PZero
                 (Closed under the global context).
    P4 Ontology: Nash-Williams's classical minimal-bad-sequence method reifies an
              infinite bad sequence via Dependent Choice + Excluded Middle to
              derive a contradiction. Here no infinite sequence is ever treated
              as a completed totality: Bar, MultiBar, and T are finite inductive
              rules operating on finite reverse prefixes [w_{n-1}; ...; w_0].
    NOT claimed:
              - Full Kruskal's tree theorem for unbounded depth and unbounded
                degree WITH NO AXIOMS.  (Since 2026-12-06 the full theorem is
                proved on classic alone -- settheory/KruskalTheorem.v,
                kruskal_full; the row RFullKruskal is PL3.)
              - Borel / Martin determinacy (RBorelDeterminacy remains PHorizon).

    STATUS: 58 Qed, 0 Defined, 0 Admitted, 0 axioms (Closed under the global context)
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import List Lia Bool PeanoNat.
From ToS Require Import settheory.HigmanLemma.
From ToS Require Import settheory.DicksonGeneral.
From ToS Require settheory.ChoicePriceMap.
Import ListNotations.

Module CPM := ToS.settheory.ChoicePriceMap.

(* ===================================================================== *)
(*  PART I: CONSTRUCTIVE ALGEBRA OF Bar (Good R) WELL-QUASI-ORDERS       *)
(* ===================================================================== *)

Lemma bar_good_empty :
  Bar (Good (fun _ _ : Empty_set => False)) [].
Proof.
  apply Bar_next. intro e. destruct e.
Qed.

Theorem wqo_empty : is_wqo (fun _ _ : Empty_set => False).
Proof.
  apply bar_good_implies_wqo, bar_good_empty.
Qed.

Lemma bar_good_mono_rel : forall {A : Type} (R S : A -> A -> Prop) (xs : list A),
  (forall x y : A, R x y -> S x y) ->
  Bar (Good R) xs ->
  Bar (Good S) xs.
Proof.
  intros A R S xs Himp Hb.
  induction Hb as [xs Hg | xs Hall IH].
  - apply Bar_now. exact (good_mono R S xs Himp Hg).
  - apply Bar_next. intro x. exact (IH x).
Qed.

Lemma bar_good_pullback : forall {A B : Type}
  (RA : A -> A -> Prop) (RB : B -> B -> Prop) (f : B -> A),
  (forall b1 b2 : B, RA (f b1) (f b2) -> RB b1 b2) ->
  forall (xs : list A),
    Bar (Good RA) xs ->
    forall (ys : list B),
      xs = map f ys ->
      Bar (Good RB) ys.
Proof.
  intros A B RA RB f Hreflect xs Hb.
  induction Hb as [xs Hg | xs Hall IH]; intros ys Heq.
  - apply Bar_now. subst xs.
    clear -Hreflect Hg.
    induction ys as [| y ys' IHy]; cbn [map] in Hg; [inversion Hg |].
    inversion Hg as [x0 xs0 Hex | x0 xs0 Hg']; subst.
    + apply Good_here.
      apply Exists_exists in Hex. destruct Hex as [a [Ha Hra]].
      apply in_map_iff in Ha. destruct Ha as [y0 [<- Hy0]].
      apply Exists_exists. exists y0. split; [exact Hy0 | apply Hreflect; exact Hra].
    + apply Good_there, IHy, Hg'.
  - apply Bar_next. intro b.
    apply (IH (f b) (b :: ys)). cbn [map]. f_equal; exact Heq.
Qed.

Theorem wqo_retraction : forall {A B : Type}
  (RA : A -> A -> Prop) (RB : B -> B -> Prop) (f : B -> A),
  (forall b1 b2 : B, RA (f b1) (f b2) -> RB b1 b2) ->
  is_wqo RA ->
  is_wqo RB.
Proof.
  intros A B RA RB f Href Hwqo s.
  destruct (Hwqo (fun n => f (s n))) as [i [j [Hij Hra]]].
  exists i, j. split; [exact Hij | apply Href; exact Hra].
Qed.

(* Disjoint sum A + B of two Bar-WQOs *)
Definition sum_le {A B : Type} (RA : A -> A -> Prop) (RB : B -> B -> Prop)
    (x y : A + B) : Prop :=
  match x, y with
  | inl a1, inl a2 => RA a1 a2
  | inr b1, inr b2 => RB b1 b2
  | _, _ => False
  end.

Theorem bar_good_sum : forall {A B : Type}
  (RA : A -> A -> Prop) (RB : B -> B -> Prop),
  Bar (Good RA) [] ->
  Bar (Good RB) [] ->
  Bar (Good (sum_le RA RB)) [].
Proof.
  intros A B RA RB HA HB.
  assert (Hsum :
    forall (xs : list A), Bar (Good RA) xs ->
    forall (ys : list B), Bar (Good RB) ys ->
    forall (zs : list (A + B)),
      subseq (map (@inl A B) xs) zs ->
      subseq (map (@inr A B) ys) zs ->
      Bar (Good (sum_le RA RB)) zs).
  { intros xs Hxs.
    induction Hxs as [xs Hgx | xs Hall_x IHx].
    - intros ys _ zs Hsub_x _.
      apply Bar_now.
      apply (good_subseq (sum_le RA RB) (map (@inl A B) xs) zs Hsub_x).
      apply (good_map_lift RA (sum_le RA RB) (@inl A B) xs); [| exact Hgx].
      intros a1 a2 Ha; exact Ha.
    - intros ys Hys.
      induction Hys as [ys Hgy | ys Hall_y IHy]; intros zs Hsub_x Hsub_y.
      + apply Bar_now.
        apply (good_subseq (sum_le RA RB) (map (@inr A B) ys) zs Hsub_y).
        apply (good_map_lift RB (sum_le RA RB) (@inr A B) ys); [| exact Hgy].
        intros b1 b2 Hb; exact Hb.
      + apply Bar_next. intros [a | b].
        * apply (IHx a ys (Bar_next (Good RB) ys Hall_y) (inl a :: zs)).
          -- cbn [map]. apply subseq_cons, Hsub_x.
          -- apply subseq_skip, Hsub_y.
        * apply (IHy b (inr b :: zs)).
          -- apply subseq_skip, Hsub_x.
          -- cbn [map]. apply subseq_cons, Hsub_y. }
  apply (Hsum [] HA [] HB []); constructor.
Qed.

Corollary wqo_sum : forall {A B : Type}
  (RA : A -> A -> Prop) (RB : B -> B -> Prop),
  Bar (Good RA) [] ->
  Bar (Good RB) [] ->
  is_wqo (sum_le RA RB).
Proof.
  intros A B RA RB HA HB.
  apply bar_good_implies_wqo, bar_good_sum; assumption.
Qed.

Definition option_le {A : Type} (R : A -> A -> Prop) (x y : option A) : Prop :=
  match x, y with
  | None, None => True
  | Some a1, Some a2 => R a1 a2
  | _, _ => False
  end.

Theorem bar_good_option : forall {A : Type} (R : A -> A -> Prop),
  Bar (Good R) [] ->
  Bar (Good (option_le R)) [].
Proof.
  intros A R HR.
  pose proof (bar_good_sum R (fun _ _ : unit => True) HR bar_good_unit) as Hsum.
  apply (bar_good_pullback (sum_le R (fun _ _ : unit => True)) (option_le R)
           (fun o => match o with Some a => inl a | None => inr tt end)
           (fun x y H => match x, y return
             sum_le R (fun _ _ : unit => True)
               (match x with Some a => inl a | None => inr tt end)
               (match y with Some a => inl a | None => inr tt end) ->
             option_le R x y with
             | Some _, Some _ => fun h => h
             | None, None => fun h => h
             | Some _, None => fun h => h
             | None, Some _ => fun h => h
             end H)
           [] Hsum [] eq_refl).
Qed.

(* Constructive Dirichlet pigeonhole Bar for any finite enumerated type *)
Fixpoint list_remove {A : Type}
    (eq_dec : forall x y : A, {x = y} + {x <> y}) (x : A) (l : list A) : list A :=
  match l with
  | [] => []
  | y :: r =>
      if eq_dec x y then list_remove eq_dec x r else y :: list_remove eq_dec x r
  end.

Lemma list_remove_length_le : forall {A : Type}
  (eq_dec : forall x y : A, {x = y} + {x <> y}) (x : A) (l : list A),
  (length (list_remove eq_dec x l) <= length l)%nat.
Proof.
  intros A eq_dec x l.
  induction l as [| y r IH]; simpl; [lia |].
  destruct (eq_dec x y); simpl; lia.
Qed.

Lemma remove_in_length_lt : forall {A : Type}
  (eq_dec : forall x y : A, {x = y} + {x <> y}) (x : A) (l : list A),
  In x l ->
  (length (list_remove eq_dec x l) < length l)%nat.
Proof.
  intros A eq_dec x l Hin.
  induction l as [| y r IH]; simpl in *; [contradiction |].
  destruct (eq_dec x y) as [<- | Hne]; simpl.
  - pose proof (list_remove_length_le eq_dec x r). lia.
  - destruct Hin as [Heq | Hin']; [symmetry in Heq; contradiction |].
    pose proof (IH Hin'). lia.
Qed.

Lemma in_list_remove : forall {A : Type}
  (eq_dec : forall x y : A, {x = y} + {x <> y}) (x y : A) (l : list A),
  x <> y -> In y l -> In y (list_remove eq_dec x l).
Proof.
  intros A eq_dec x y l Hne Hin.
  induction l as [| z r IH]; simpl in *; [contradiction |].
  destruct (eq_dec x z) as [<- | Hxz]; simpl.
  - destruct Hin as [Heq | Hin']; [contradiction | exact (IH Hin')].
  - destruct Hin as [-> | Hin']; [left; reflexivity | right; exact (IH Hin')].
Qed.

Theorem bar_good_finite_eq : forall {A : Type}
  (eq_dec : forall x y : A, {x = y} + {x <> y})
  (alphabet : list A),
  (forall a : A, In a alphabet) ->
  Bar (Good (@eq A)) [].
Proof.
  intros A eq_dec alphabet Hfull.
  assert (Hgen : forall (m : nat) (rem xs : list A),
    (length rem <= m)%nat ->
    (forall a : A, In a xs \/ In a rem) ->
    Bar (Good (@eq A)) xs).
  { induction m as [| m' IH]; intros rem xs Hlen Hcov.
    - destruct rem; [| simpl in Hlen; lia].
      apply Bar_next; intro a.
      destruct (Hcov a) as [Hin | []].
      apply Bar_now, Good_here, Exists_exists.
      exists a; split; [exact Hin | reflexivity].
    - apply Bar_next; intro a.
      destruct (in_dec eq_dec a xs) as [Hin | Hnin].
      + apply Bar_now, Good_here, Exists_exists.
        exists a; split; [exact Hin | reflexivity].
      + assert (Hrem : In a rem) by (destruct (Hcov a); [contradiction | assumption]).
        apply (IH (list_remove eq_dec a rem) (a :: xs)).
        * pose proof (remove_in_length_lt eq_dec a rem Hrem); lia.
        * intro b. destruct (eq_dec a b) as [-> | Hne].
          -- left; left; reflexivity.
          -- destruct (Hcov b) as [Hb | Hb].
             ++ left; right; exact Hb.
             ++ right; exact (in_list_remove eq_dec a b rem Hne Hb). }
  exact (Hgen (length alphabet) alphabet [] (Nat.le_refl _) (fun a => or_intror (Hfull a))).
Qed.

Corollary wqo_finite_eq : forall {A : Type}
  (eq_dec : forall x y : A, {x = y} + {x <> y})
  (alphabet : list A),
  (forall a : A, In a alphabet) ->
  is_wqo (@eq A).
Proof.
  intros A eq_dec alphabet Hfull.
  apply bar_good_implies_wqo, (bar_good_finite_eq eq_dec alphabet Hfull).
Qed.


(* ===================================================================== *)
(*  PART II: MULTI-SLOT ACCESSIBILITY MultiBar & STRIPPING RELATION T    *)
(* ===================================================================== *)

(** ★ Three-line non-recursive monotonicity of Bar (Good R) under cons! *)
Lemma bar_good_cons : forall {X : Type} (R : X -> X -> Prop) (zs : list X) (x : X),
  Bar (Good R) zs -> Bar (Good R) (x :: zs).
Proof.
  intros X R zs x [zs0 Hg | zs0 Hall].
  - apply Bar_now, Good_there, Hg.
  - exact (Hall x).
Qed.

Inductive step_one_slot {X : Type} : list (list X) -> list (list X) -> Prop :=
  | sos_here : forall (x : X) (zs : list X) (rest : list (list X)),
      step_one_slot (zs :: rest) ((x :: zs) :: rest)
  | sos_there : forall (zs : list X) (s1 s2 : list (list X)),
      step_one_slot s1 s2 ->
      step_one_slot (zs :: s1) (zs :: s2).

Inductive MultiBar {X : Type} (P : list X -> Prop) : list (list X) -> Prop :=
  | MB_now  : forall slots, Exists P slots -> MultiBar P slots
  | MB_next : forall slots,
      (forall slots', step_one_slot slots slots' -> MultiBar P slots') ->
      MultiBar P slots.

Lemma mb_nil : forall {X : Type} (P : list X -> Prop),
  MultiBar P [].
Proof.
  intros X P. apply MB_next. intros slots' Hs. inversion Hs.
Qed.

(** ★ Double structural induction closing MultiBar under cons! *)
Lemma mb_cons : forall {X : Type} (P : list X -> Prop) (zs : list X),
  Bar P zs ->
  forall (rest : list (list X)), MultiBar P rest ->
  MultiBar P (zs :: rest).
Proof.
  intros X P zs Hz.
  induction Hz as [zs HPz | zs Hall_z IHz].
  - intros rest _. apply MB_now, Exists_cons_hd, HPz.
  - intros rest Hrest.
    induction Hrest as [rest Hex | rest Hall_r IHr].
    + apply MB_now, Exists_cons_tl, Hex.
    + apply MB_next. intros slots' Hstep.
      inversion Hstep as [x zs0 rest0 Heq1 Heq2 | zs0 s1 s2 Hs Heq1 Heq2]; subst.
      * exact (IHz x rest (MB_next P rest Hall_r)).
      * exact (IHr s2 Hs).
Qed.

Theorem forall_bar_to_multibar : forall {X : Type} (P : list X -> Prop) (slots : list (list X)),
  Forall (Bar P) slots ->
  MultiBar P slots.
Proof.
  intros X P slots Hfa.
  induction Hfa as [| zs rest Hz Hrest IH].
  - apply mb_nil.
  - exact (mb_cons P zs Hz rest IH).
Qed.

Lemma step_one_slot_preserves_forall_bar : forall {X : Type} (R : X -> X -> Prop)
  (s1 s2 : list (list X)),
  step_one_slot s1 s2 ->
  Forall (Bar (Good R)) s1 ->
  Forall (Bar (Good R)) s2.
Proof.
  intros X R s1 s2 Hstep.
  induction Hstep as [x zs rest | zs s1' s2' Hs IH]; intro Hfa;
    inversion Hfa as [| z0 r0 Hz Hr]; subst.
  - constructor; [exact (bar_good_cons R zs x Hz) | exact Hr].
  - constructor; [exact Hz | exact (IH Hr)].
Qed.

(* Basic properties of list_le and exact equivalence list_le eq <-> subseq *)
Lemma list_le_refl : forall {A : Type} (R : A -> A -> Prop),
  (forall a : A, R a a) ->
  forall xs : list A, list_le R xs xs.
Proof.
  intros A R Hrefl xs. induction xs as [| x xs' IH].
  - constructor.
  - apply list_le_cons; [apply Hrefl | exact IH].
Qed.

Lemma list_le_mono : forall {A : Type} (R S : A -> A -> Prop),
  (forall x y : A, R x y -> S x y) ->
  forall xs ys : list A, list_le R xs ys -> list_le S xs ys.
Proof.
  intros A R S Himp xs ys Hle.
  induction Hle as [ys | x xs y ys Hxy Hxs IH | xs y ys Hxs IH].
  - constructor.
  - apply list_le_cons; [apply Himp; exact Hxy | exact IH].
  - apply list_le_skip; exact IH.
Qed.

Lemma list_le_trans : forall {A : Type} (R : A -> A -> Prop),
  (forall x y z : A, R x y -> R y z -> R x z) ->
  forall xs ys zs : list A, list_le R xs ys -> list_le R ys zs -> list_le R xs zs.
Proof.
  intros A R Htr xs ys zs H1 H2. revert xs H1.
  induction H2 as [zs | y ys z zs Hyz Hys IH | ys z zs Hys IH]; intros xs H1.
  - inversion H1; constructor.
  - inversion H1 as [| x xs' y0 ys0 Hxy Hxs' | xs' y0 ys0 Hxs']; subst.
    + constructor.
    + apply list_le_cons; [exact (Htr x y z Hxy Hyz) | exact (IH xs' Hxs')].
    + apply list_le_skip; exact (IH xs Hxs').
  - apply list_le_skip; exact (IH xs H1).
Qed.

Theorem list_le_eq_iff_subseq : forall {A : Type} (xs ys : list A),
  list_le (@eq A) xs ys <-> subseq xs ys.
Proof.
  intros A xs ys. split.
  - intro H. induction H as [ys | x xs y ys <- Hxs IH | xs y ys Hxs IH].
    + constructor.
    + apply subseq_cons, IH.
    + apply subseq_skip, IH.
  - intro H. induction H as [ys | x xs ys Hxs IH | x xs ys Hxs IH].
    + constructor.
    + apply list_le_cons; [reflexivity | exact IH].
    + apply list_le_skip, IH.
Qed.

(* Coquand-Fridlender 3-constructor head-stripping relation T *)
Inductive T_strip {A : Type} (a : A) : list (list A) -> list (list A) -> Prop :=
  | TS_init : forall (u : list A) (zs : list (list A)),
      T_strip a (u :: zs) ((a :: u) :: zs)
  | TS_same : forall (v : list A) (zs ws : list (list A)),
      T_strip a zs ws ->
      T_strip a (v :: zs) ((a :: v) :: ws)
  | TS_skip : forall (w : list A) (zs ws : list (list A)),
      T_strip a zs ws ->
      T_strip a zs (w :: ws).

Lemma T_strip_in_lift : forall {A : Type} (a : A) (zs ws : list (list A)),
  T_strip a zs ws ->
  forall y : list A, In y zs -> In y ws \/ In (a :: y) ws.
Proof.
  intros A a zs ws HT.
  induction HT as [u zs | v zs ws HT IH | w zs ws HT IH]; intros y Hy; cbn [In] in *.
  - destruct Hy as [<- | Hy'].
    + right; left; reflexivity.
    + left; right; exact Hy'.
  - destruct Hy as [<- | Hy'].
    + right; left; reflexivity.
    + destruct (IH y Hy') as [H1 | H2]; [left; right; exact H1 | right; right; exact H2].
  - destruct (IH y Hy) as [H1 | H2]; [left; right; exact H1 | right; right; exact H2].
Qed.

Lemma T_strip_good_lift : forall {A : Type} (a : A) (zs ws : list (list A)),
  T_strip a zs ws ->
  Good (list_le (@eq A)) zs ->
  Good (list_le (@eq A)) ws.
Proof.
  intros A a zs ws HT.
  induction HT as [u zs | v zs ws HT IH | w zs ws HT IH]; intro Hg.
  - inversion Hg as [x0 zs0 Hex | x0 zs0 Hg']; subst.
    + apply Good_here.
      apply Exists_exists in Hex. destruct Hex as [y [Hy Hle]].
      apply Exists_exists. exists y.
      split; [exact Hy | apply list_le_skip; exact Hle].
    + apply Good_there, Hg'.
  - inversion Hg as [x0 zs0 Hex | x0 zs0 Hg']; subst.
    + apply Good_here.
      apply Exists_exists in Hex. destruct Hex as [y [Hy Hle]].
      apply Exists_exists.
      destruct (T_strip_in_lift a zs ws HT y Hy) as [Hin_y | Hin_ay].
      * exists y. split; [exact Hin_y | apply list_le_skip; exact Hle].
      * exists (a :: y). split; [exact Hin_ay | apply list_le_cons; [reflexivity | exact Hle]].
    + apply Good_there, IH, Hg'.
  - apply Good_there, IH, Hg.
Qed.

Lemma forall2_TS_skip : forall {A : Type} (w : list A)
  (active : list A) (slots : list (list (list A))) (ws : list (list A)),
  Forall2 (fun a zs => T_strip a zs ws) active slots ->
  Forall2 (fun a zs => T_strip a zs (w :: ws)) active slots.
Proof.
  intros A w active slots ws Hfa2.
  induction Hfa2 as [| a zs act' sl' HT Hrest IH]; constructor.
  - apply TS_skip, HT.
  - exact IH.
Qed.

Lemma step_active_slot : forall {A : Type}
  (b : A) (u : list A) (active : list A) (slots : list (list (list A))) (ws : list (list A)),
  In b active ->
  Forall2 (fun a zs => T_strip a zs ws) active slots ->
  exists slots' : list (list (list A)),
    step_one_slot slots slots' /\
    Forall2 (fun a zs => T_strip a zs ((b :: u) :: ws)) active slots'.
Proof.
  intros A b u active slots ws Hin Hfa2.
  induction Hfa2 as [| a zs act' sl' HT Hrest IH]; cbn [In] in Hin; [contradiction |].
  destruct Hin as [-> | Hin'].
  - exists ((u :: zs) :: sl'). split.
    + apply sos_here.
    + constructor; [apply TS_same, HT | apply forall2_TS_skip, Hrest].
  - destruct (IH Hin') as [sl'' [Hstep Hfa2']].
    exists (zs :: sl''). split.
    + apply sos_there, Hstep.
    + constructor; [apply TS_skip, HT | exact Hfa2'].
Qed.

Lemma bar_good_nil_word : forall {A : Type} (R : A -> A -> Prop) (ws : list (list A)),
  Bar (Good (list_le R)) ([] :: ws).
Proof.
  intros A R ws.
  apply Bar_next. intro z.
  apply Bar_now, Good_here, Exists_cons_hd, list_le_nil.
Qed.


(* ===================================================================== *)
(*  PART III: CONSTRUCTIVE GENERAL HIGMAN'S LEMMA FOR ALL FINITE         *)
(*            ALPHABETS (CLOSING ChoicePriceMap.RHigmanGeneralAlphabet)  *)
(* ===================================================================== *)

Section GeneralFiniteHigman.

  Context {A : Type}.
  Hypothesis A_eq_dec : forall x y : A, {x = y} + {x <> y}.

  Local Notation GoodW := (Good (list_le (@eq A))).

  Lemma exists_good_slots_to_ws : forall (active : list A) (slots : list (list (list A))) (ws : list (list A)),
    Exists GoodW slots ->
    Forall2 (fun a zs => T_strip a zs ws) active slots ->
    GoodW ws.
  Proof.
    intros active slots ws Hex Hfa2.
    revert Hex.
    induction Hfa2 as [| a zs act' sl' HT Hrest IH]; intro Hex; inversion Hex as [zs0 sl0 Hg | zs0 sl0 Hex']; subst.
    - exact (T_strip_good_lift a zs ws HT Hg).
    - exact (IH Hex').
  Qed.

  (** Base layer (m = 0 missing letters): all letters of A are active *)
  Lemma all_active_bar :
    forall (active : list A),
      (forall a : A, In a active) ->
      forall (slots : list (list (list A))),
        MultiBar GoodW slots ->
        forall (ws : list (list A)),
          Forall2 (fun a zs => T_strip a zs ws) active slots ->
          Bar GoodW ws.
  Proof.
    intros active Hact slots Hmb.
    induction Hmb as [slots Hex | slots Hall_mb IH_mb]; intros ws HTrel.
    - apply Bar_now. exact (exists_good_slots_to_ws active slots ws Hex HTrel).
    - apply Bar_next. intro w.
      destruct w as [| b u].
      + apply bar_good_nil_word.
      + destruct (step_active_slot b u active slots ws (Hact b) HTrel)
          as [slots' [Hstep HTrel']].
        exact (IH_mb slots' Hstep ((b :: u) :: ws) HTrel').
  Qed.

  (** ★ Three-level nested structural induction:
      (1) outer induction on upper bound m >= length missing,
      (2) middle induction on MultiBar GoodW slots,
      (3) inner structural induction on the arriving word w! *)
  Lemma partial_active_bar :
    forall (m : nat) (missing active : list A),
      (length missing <= m)%nat ->
      (forall a : A, In a active \/ In a missing) ->
      forall (slots : list (list (list A))) (ws : list (list A)),
        Forall (Bar GoodW) slots ->
        Forall2 (fun a zs => T_strip a zs ws) active slots ->
        Bar GoodW ws.
  Proof.
    induction m as [| m' IHm]; intros missing active Hlen Hcov slots ws Hslots HTrel.
    - destruct missing; [| simpl in Hlen; lia].
      eapply (all_active_bar active).
      + intro a. destruct (Hcov a) as [Ha | []]; exact Ha.
      + exact (forall_bar_to_multibar GoodW slots Hslots).
      + exact HTrel.
    - pose proof (forall_bar_to_multibar GoodW slots Hslots) as Hmb.
      revert ws Hslots HTrel.
      induction Hmb as [slots Hex | slots Hall_mb IH_mb]; intros ws Hslots HTrel.
      + apply Bar_now. exact (exists_good_slots_to_ws active slots ws Hex HTrel).
      + apply Bar_next. intro w.
        induction w as [| b u IHu].
        * apply bar_good_nil_word.
        * destruct (in_dec A_eq_dec b active) as [Hb_in | Hb_nin].
          -- destruct (step_active_slot b u active slots ws Hb_in HTrel)
               as [slots' [Hstep HTrel']].
             apply (IH_mb slots' Hstep ((b :: u) :: ws)).
             ++ exact (step_one_slot_preserves_forall_bar (list_le (@eq A)) slots slots' Hstep Hslots).
             ++ exact HTrel'.
          -- assert (Hb_miss : In b missing)
               by (destruct (Hcov b) as [Hc | Hc]; [contradiction | exact Hc]).
             apply (IHm (list_remove A_eq_dec b missing) (b :: active)
                        ltac:(pose proof (remove_in_length_lt A_eq_dec b missing Hb_miss); lia)
                        ltac:(intro a; destruct (A_eq_dec b a) as [-> | Hne];
                              [left; left; reflexivity |
                               destruct (Hcov a) as [Ha | Ha];
                               [left; right; exact Ha |
                                right; exact (in_list_remove A_eq_dec b a missing Hne Ha)]])
                        ((u :: ws) :: slots)
                        ((b :: u) :: ws)).
             ++ constructor; [exact IHu | exact Hslots].
             ++ constructor; [apply TS_init | apply forall2_TS_skip, HTrel].
  Qed.

End GeneralFiniteHigman.

(** ★★★ CONSTRUCTIVE HIGMAN BAR THEOREM FOR ANY FINITE ALPHABET (0 AXIOMS): *)
Theorem bar_good_higman_finite : forall {A : Type}
  (A_eq_dec : forall x y : A, {x = y} + {x <> y})
  (alphabet : list A),
  (forall a : A, In a alphabet) ->
  Bar (Good (list_le (@eq A))) [].
Proof.
  intros A A_eq_dec alphabet Hfull.
  exact (partial_active_bar A_eq_dec (length alphabet) alphabet []
           (Nat.le_refl _) (fun a => or_intror (Hfull a)) [] []
           (Forall_nil _) (Forall2_nil _)).
Qed.

(** ★★★ HIGMAN'S LEMMA FOR ANY FINITE ALPHABET (0 AXIOMS):
    Upgrades HigmanLemma.higman_unit from 1 letter to ALL finite alphabets! *)
Theorem higman_general_alphabet : forall {A : Type}
  (A_eq_dec : forall x y : A, {x = y} + {x <> y})
  (alphabet : list A),
  (forall a : A, In a alphabet) ->
  is_wqo (list_le (@eq A)).
Proof.
  intros A A_eq_dec alphabet Hfull.
  apply bar_good_implies_wqo, (bar_good_higman_finite A_eq_dec alphabet Hfull).
Qed.

(** Generalization to ANY reflexive relation R on a finite alphabet *)
Theorem bar_good_higman_finite_refl : forall {A : Type}
  (A_eq_dec : forall x y : A, {x = y} + {x <> y})
  (alphabet : list A)
  (R : A -> A -> Prop),
  (forall a : A, In a alphabet) ->
  (forall a : A, R a a) ->
  Bar (Good (list_le R)) [].
Proof.
  intros A A_eq_dec alphabet R Hfull Hrefl.
  apply (bar_good_mono_rel (list_le (@eq A)) (list_le R) []).
  - intros xs ys Hle. apply (list_le_mono (@eq A) R); [intros x y <-; apply Hrefl | exact Hle].
  - exact (bar_good_higman_finite A_eq_dec alphabet Hfull).
Qed.

Corollary higman_finite_refl_wqo : forall {A : Type}
  (A_eq_dec : forall x y : A, {x = y} + {x <> y})
  (alphabet : list A)
  (R : A -> A -> Prop),
  (forall a : A, In a alphabet) ->
  (forall a : A, R a a) ->
  is_wqo (list_le R).
Proof.
  intros A A_eq_dec alphabet R Hfull Hrefl.
  apply bar_good_implies_wqo, (bar_good_higman_finite_refl A_eq_dec alphabet R Hfull Hrefl).
Qed.

(* ---- Concrete Finite Alphabets: bool, Fin k (all k : nat), bounded nat ---- *)

(** Two-letter alphabet bool = {true, false} under discrete equality *)
Theorem higman_bool_eq : is_wqo (list_le (@eq bool)).
Proof.
  apply (higman_general_alphabet bool_dec [true; false]).
  intros [|]; [left | right; left]; reflexivity.
Qed.

(** Two-letter alphabet bool under implication order false <= true *)
Corollary higman_bool_implb : is_wqo (list_le (fun a b : bool => implb a b = true)).
Proof.
  apply (higman_finite_refl_wqo bool_dec [true; false]).
  - intros [|]; [left | right; left]; reflexivity.
  - intros [|]; reflexivity.
Qed.

(** Canonical k-element type Fin k for EVERY k : nat
    (defined structurally via Empty_set and option to avoid dependent
     inversion boilerplate and preserve 0 Defined / pure Prop proofs) *)
Fixpoint Fin (k : nat) : Type :=
  match k with
  | O => Empty_set
  | S k' => option (Fin k')
  end.

Lemma fin_eq_dec : forall (k : nat) (x y : Fin k), {x = y} + {x <> y}.
Proof.
  induction k as [| k' IH]; intros x y; simpl in *.
  - destruct x.
  - destruct x as [a |], y as [b |].
    + destruct (IH a b) as [-> | Hne].
      * left; reflexivity.
      * right; intro Heq; injection Heq as Hab; exact (Hne Hab).
    + right; discriminate.
    + right; discriminate.
    + left; reflexivity.
Qed.

Fixpoint all_fin (k : nat) : list (Fin k) :=
  match k with
  | O => []
  | S k' => None :: map (@Some (Fin k')) (all_fin k')
  end.

Lemma all_fin_length : forall k : nat, length (all_fin k) = k.
Proof.
  induction k as [| k' IH]; simpl; [reflexivity |].
  rewrite length_map, IH. reflexivity.
Qed.

Lemma in_all_fin : forall (k : nat) (x : Fin k), In x (all_fin k).
Proof.
  induction k as [| k' IH]; intros x; simpl in *.
  - destruct x.
  - destruct x as [a |].
    + right; apply in_map, IH.
    + left; reflexivity.
Qed.

(** ★★★ Constructive Bar & WQO for EVERY canonical k-letter alphabet Fin k: *)
Theorem bar_good_higman_fin_k : forall k : nat,
  Bar (Good (list_le (@eq (Fin k)))) [].
Proof.
  intro k.
  exact (bar_good_higman_finite (fin_eq_dec k) (all_fin k) (in_all_fin k)).
Qed.

Theorem higman_fin_k : forall k : nat,
  is_wqo (list_le (@eq (Fin k))).
Proof.
  intro k.
  apply bar_good_implies_wqo, bar_good_higman_fin_k.
Qed.

(** Bounded-letter sequences in list nat: every sequence of natural-number words
    whose letters stay strictly below a uniform bound K has an increasing subword pair *)
Fixpoint nat_to_fin_S (k' n : nat) : Fin (S k') :=
  match k', n with
  | O, _ => None
  | S k'', O => None
  | S k'', S n' => Some (nat_to_fin_S k'' n')
  end.

Lemma nat_to_fin_S_inj_bounded : forall (k' x y : nat),
  (x < S k')%nat ->
  (y < S k')%nat ->
  nat_to_fin_S k' x = nat_to_fin_S k' y ->
  x = y.
Proof.
  induction k' as [| k'' IH]; intros x y Hx Hy Heq.
  - lia.
  - destruct x as [| x'], y as [| y']; simpl in Heq; try discriminate.
    + reflexivity.
    + injection Heq as Heq'.
      f_equal. apply IH; [lia | lia | exact Heq'].
Qed.

Lemma list_le_map_inj_on : forall {X Y : Type} (f : X -> Y) (P : X -> Prop),
  (forall x y : X, P x -> P y -> f x = f y -> x = y) ->
  forall (v u : list X),
    (forall x, In x u -> P x) ->
    (forall y, In y v -> P y) ->
    list_le (@eq Y) (map f u) (map f v) ->
    list_le (@eq X) u v.
Proof.
  intros X Y f P Hinj v.
  induction v as [| b v' IHv]; intros u Hu Hv Hle.
  - cbn [map] in Hle. inversion Hle as [ys Heq1 Heq2 | | ]; subst.
    destruct u as [| a u']; [constructor | discriminate Heq1].
  - destruct u as [| a u'].
    + constructor.
    + cbn [map] in Hle.
      inversion Hle as [| x0 xs0 y0 ys0 Hfab Htail | xs0 y0 ys0 Hskip]; subst.
      * assert (Hab : a = b).
        { apply Hinj; [apply Hu; left; reflexivity | apply Hv; left; reflexivity | exact Hfab]. }
        subst b. apply list_le_cons; [reflexivity |].
        apply IHv; [intros x Hx; apply Hu; right; exact Hx
                   | intros y Hy; apply Hv; right; exact Hy
                   | exact Htail].
      * apply list_le_skip.
        apply IHv; [exact Hu
                   | intros y Hy; apply Hv; right; exact Hy
                   | exact Hskip].
Qed.

Theorem higman_bounded_nat_words : forall (K : nat) (s : nat -> list nat),
  (forall (n x : nat), In x (s n) -> (x < K)%nat) ->
  exists i j : nat, (i < j)%nat /\ list_le (@eq nat) (s i) (s j).
Proof.
  intros [| k'] s Hbnd.
  - (* K = 0: every word s n must be empty *)
    exists 0%nat, 1%nat. split; [lia |].
    specialize (Hbnd 0%nat).
    destruct (s 0%nat) as [| x tl].
    + constructor.
    + exfalso. pose proof (Hbnd x (or_introl eq_refl)). lia.
  - (* K = S k': embed letters {0,...,k'} into Fin (S k') *)
    destruct (higman_fin_k (S k') (fun n => map (nat_to_fin_S k') (s n)))
      as [i [j [Hij Hle]]].
    exists i, j. split; [exact Hij |].
    exact (list_le_map_inj_on (nat_to_fin_S k') (fun x => (x < S k')%nat)
             (nat_to_fin_S_inj_bounded k') (s j) (s i) (Hbnd i) (Hbnd j) Hle).
Qed.


(* ===================================================================== *)
(*  PART IV: HAINES FINITE-BASIS THEOREM, MULTI-CHANNEL WORD PRODUCTS,   *)
(*           AND HYBRID HIGMAN-DICKSON WQO (0 AXIOMS, 0 RAMSEY)          *)
(* ===================================================================== *)

(** 1. Haines's Theorem (1969): No infinite subword antichain over any finite
       alphabet, and every generator sequence for an upward-closed language
       becomes redundant at some finite step. *)
Definition is_subword_antichain {A : Type} (s : nat -> list A) : Prop :=
  forall i j : nat, (i < j)%nat -> ~ subseq (s i) (s j).

Theorem haines_no_infinite_antichain : forall {A : Type}
  (A_eq_dec : forall x y : A, {x = y} + {x <> y})
  (alphabet : list A),
  (forall a : A, In a alphabet) ->
  forall s : nat -> list A,
    ~ is_subword_antichain s.
Proof.
  intros A A_eq_dec alphabet Hfull s Hanti.
  destruct (higman_general_alphabet A_eq_dec alphabet Hfull s)
    as [i [j [Hij Hle]]].
  apply (Hanti i j Hij).
  exact (proj1 (list_le_eq_iff_subseq (s i) (s j)) Hle).
Qed.

Definition in_subword_upward_closure {A : Type} (basis : list (list A)) (w : list A) : Prop :=
  exists u : list A, In u basis /\ subseq u w.

Theorem upward_closure_redundant_step : forall {A : Type}
  (A_eq_dec : forall x y : A, {x = y} + {x <> y})
  (alphabet : list A),
  (forall a : A, In a alphabet) ->
  forall g : nat -> list A,
    exists j : nat, in_subword_upward_closure (rev_prefix g j) (g j).
Proof.
  intros A A_eq_dec alphabet Hfull g.
  destruct (higman_general_alphabet A_eq_dec alphabet Hfull g)
    as [i [j [Hij Hle]]].
  exists j. exists (g i). split.
  - clear Hle.
    induction j as [| j' IH]; [lia |].
    cbn [rev_prefix In].
    assert (i = j' \/ i < j')%nat as [-> | Hlt] by lia.
    + left; reflexivity.
    + right; exact (IH Hlt).
  - exact (proj1 (list_le_eq_iff_subseq (g i) (g j)) Hle).
Qed.

(** 2. Two-Channel Word Product WQO via Unique Delimiter Encoding:
       Encoding (u, v) : list A * list B into list ((A + B) + unit) as
       map inl_A u ++ [inr tt] ++ map inl_B v reflects subseq back to
       both channels simultaneously! *)
Definition prod_le {X Y : Type} (RX : X -> X -> Prop) (RY : Y -> Y -> Prop)
    (p1 p2 : X * Y) : Prop :=
  RX (fst p1) (fst p2) /\ RY (snd p1) (snd p2).

Lemma subseq_sep_split : forall {C : Type} (sep : C) (x2 y2 : list C),
  ~ In sep x2 ->
  ~ In sep y2 ->
  forall x1 y1 : list C,
    subseq (x1 ++ sep :: y1) (x2 ++ sep :: y2) ->
    subseq x1 x2 /\ subseq y1 y2.
Proof.
  intros C sep x2 y2 Hnx2 Hny2.
  induction x2 as [| c x2' IHx2]; intros x1 y1 Hsub; cbn [app In] in *.
  - destruct x1 as [| a x1']; cbn [app] in Hsub.
    + inversion Hsub as [| z xs ys Hs | z xs ys Hs]; subst.
      * split; [constructor | exact Hs].
      * exfalso. apply Hny2.
        exact (subseq_in (sep :: y1) y2 sep Hs (or_introl eq_refl)).
    + exfalso. apply Hny2.
      assert (Hin1 : In sep (x1' ++ sep :: y1))
        by (apply in_or_app; right; left; reflexivity).
      inversion Hsub as [| z xs ys Hs | z xs ys Hs]; subst.
      * exact (subseq_in (x1' ++ sep :: y1) y2 sep Hs Hin1).
      * apply (subseq_in (a :: x1' ++ sep :: y1) y2 sep Hs).
        right; exact Hin1.
  - assert (Hc_ne : c <> sep) by (intro Heq; apply Hnx2; left; exact Heq).
    assert (Hnx2' : ~ In sep x2') by (intro Hin; apply Hnx2; right; exact Hin).
    specialize (IHx2 Hnx2').
    destruct x1 as [| a x1']; cbn [app] in Hsub.
    + inversion Hsub as [| z xs ys Hs Heq | z xs ys Hs]; subst.
      * exfalso; apply Hc_ne; reflexivity.
      * destruct (IHx2 [] y1 Hs) as [_ Hy].
        split; [constructor | exact Hy].
    + inversion Hsub as [| z xs ys Hs | z xs ys Hs]; subst.
      * destruct (IHx2 x1' y1 Hs) as [Hx Hy].
        split; [apply subseq_cons, Hx | exact Hy].
      * destruct (IHx2 (a :: x1') y1 Hs) as [Hx Hy].
        split; [apply subseq_skip, Hx | exact Hy].
Qed.

Lemma subseq_map_inj_reflect : forall {X Y : Type} (f : X -> Y),
  (forall x1 x2 : X, f x1 = f x2 -> x1 = x2) ->
  forall u1 u2 : list X,
    subseq (map f u1) (map f u2) ->
    subseq u1 u2.
Proof.
  intros X Y f Hinj u1 u2. revert u1.
  induction u2 as [| b u2' IH]; intros u1 Hsub; cbn [map] in *.
  - inversion Hsub as [ys Heq | | ]; subst.
    destruct u1; [constructor | discriminate Heq].
  - destruct u1 as [| a u1']; cbn [map] in Hsub.
    + constructor.
    + inversion Hsub; subst.
      * match goal with H : f a = f b |- _ => pose proof (Hinj a b H) as -> end.
        apply subseq_cons, IH; assumption.
      * apply subseq_skip, (IH (a :: u1')); assumption.
Qed.

Theorem bar_good_higman_pair : forall {A B : Type}
  (A_eq_dec : forall x y : A, {x = y} + {x <> y})
  (B_eq_dec : forall x y : B, {x = y} + {x <> y})
  (alphaA : list A) (alphaB : list B),
  (forall a : A, In a alphaA) ->
  (forall b : B, In b alphaB) ->
  Bar (Good (prod_le (list_le (@eq A)) (list_le (@eq B)))) [].
Proof.
  intros A B A_eq_dec B_eq_dec alphaA alphaB HfullA HfullB.
  set (C := ((A + B) + unit)%type).
  assert (C_eq_dec : forall x y : C, {x = y} + {x <> y}).
  { intros [[a1 | b1] | []] [[a2 | b2] | []];
      try (right; discriminate).
    - destruct (A_eq_dec a1 a2) as [-> | Hne];
        [left; reflexivity | right; intro H; injection H as H'; exact (Hne H')].
    - destruct (B_eq_dec b1 b2) as [-> | Hne];
        [left; reflexivity | right; intro H; injection H as H'; exact (Hne H')].
    - left; reflexivity. }
  set (alphaC := (inr tt : C)
                 :: map (fun a => (inl (inl a) : C)) alphaA
                 ++ map (fun b => (inl (inr b) : C)) alphaB).
  assert (HfullC : forall c : C, In c alphaC).
  { intros [[a | b] | []]; unfold alphaC; cbn [In].
    - right; apply in_or_app; left;
        exact (in_map (fun a0 : A => (inl (inl a0) : C)) alphaA a (HfullA a)).
    - right; apply in_or_app; right;
        exact (in_map (fun b0 : B => (inl (inr b0) : C)) alphaB b (HfullB b)).
    - left; reflexivity. }
  pose proof (bar_good_higman_finite C_eq_dec alphaC HfullC) as HbarC.
  set (enc := fun p : list A * list B =>
    map (fun a => (inl (inl a) : C)) (fst p)
    ++ (inr tt : C) :: map (fun b => (inl (inr b) : C)) (snd p)).
  assert (Href : forall p1 p2 : list A * list B,
    list_le (@eq C) (enc p1) (enc p2) ->
    prod_le (list_le (@eq A)) (list_le (@eq B)) p1 p2).
  { intros [u1 v1] [u2 v2] HleC.
    unfold enc, prod_le in *; cbn [fst snd] in *.
    apply list_le_eq_iff_subseq in HleC.
    assert (Hnx2 : ~ In (inr tt : C) (map (fun a => (inl (inl a) : C)) u2)).
    { intro Hin. apply in_map_iff in Hin. destruct Hin as [a [Ha _]]; discriminate Ha. }
    assert (Hny2 : ~ In (inr tt : C) (map (fun b => (inl (inr b) : C)) v2)).
    { intro Hin. apply in_map_iff in Hin. destruct Hin as [b [Hb _]]; discriminate Hb. }
    destruct (subseq_sep_split (inr tt : C) _ _ Hnx2 Hny2 _ _ HleC) as [Hu Hv].
    rewrite !list_le_eq_iff_subseq.
    split.
    - apply (subseq_map_inj_reflect (fun a : A => (inl (inl a) : C)));
        [intros x1 x2 H; injection H as H'; exact H' | exact Hu].
    - apply (subseq_map_inj_reflect (fun b : B => (inl (inr b) : C)));
        [intros x1 x2 H; injection H as H'; exact H' | exact Hv]. }
  exact (bar_good_pullback (list_le (@eq C))
           (prod_le (list_le (@eq A)) (list_le (@eq B)))
           enc Href [] HbarC [] eq_refl).
Qed.

Corollary higman_two_channel_wqo : forall {A B : Type}
  (A_eq_dec : forall x y : A, {x = y} + {x <> y})
  (B_eq_dec : forall x y : B, {x = y} + {x <> y})
  (alphaA : list A) (alphaB : list B),
  (forall a : A, In a alphaA) ->
  (forall b : B, In b alphaB) ->
  is_wqo (prod_le (list_le (@eq A)) (list_le (@eq B))).
Proof.
  intros A B A_eq_dec B_eq_dec alphaA alphaB HA HB.
  apply bar_good_implies_wqo, (bar_good_higman_pair A_eq_dec B_eq_dec alphaA alphaB HA HB).
Qed.

(** 3. Hybrid Higman-Dickson Product WQO (Lossy Channel x d-Counter Space):
       Because Bar (Good R) [] composes directly with DicksonGeneral.bar_good_prod_nat,
       iterating d times yields Bar (Good (prod_le R (ntuple_le d))) [] for ANY
       constructive Bar-WQO R — with ZERO Ramsey and ZERO axioms! *)
Fixpoint iter_prod_nat (X : Type) (d : nat) : Type :=
  match d with
  | O => X
  | S d' => (iter_prod_nat X d' * nat)%type
  end.

Fixpoint iter_prod_nat_le {X : Type} (R : X -> X -> Prop) (d : nat)
    : iter_prod_nat X d -> iter_prod_nat X d -> Prop :=
  match d with
  | O => R
  | S d' => prod_nat_le (iter_prod_nat_le R d')
  end.

Lemma bar_good_iter_prod_nat : forall {X : Type} (R : X -> X -> Prop) (d : nat),
  Bar (Good R) [] ->
  Bar (Good (iter_prod_nat_le R d)) [].
Proof.
  intros X R d HR.
  induction d as [| d' IH]; cbn [iter_prod_nat_le].
  - exact HR.
  - exact (bar_good_prod_nat (iter_prod_nat_le R d') IH).
Qed.

Fixpoint pair_ntuple_to_iter {X : Type} (d : nat) : X * ntuple d -> iter_prod_nat X d :=
  match d with
  | O => fun p => fst p
  | S d' => fun p => (pair_ntuple_to_iter d' (fst p, fst (snd p)), snd (snd p))
  end.

Lemma pair_ntuple_to_iter_reflect : forall {X : Type} (R : X -> X -> Prop) (d : nat)
  (p1 p2 : X * ntuple d),
  iter_prod_nat_le R d (pair_ntuple_to_iter d p1) (pair_ntuple_to_iter d p2) ->
  prod_le R (ntuple_le d) p1 p2.
Proof.
  intros X R d.
  induction d as [| d' IH]; intros [x1 t1] [x2 t2] Hle;
    unfold prod_le in *; cbn [pair_ntuple_to_iter iter_prod_nat_le ntuple_le fst snd] in *.
  - split; [exact Hle | exact I].
  - destruct t1 as [t1' n1], t2 as [t2' n2].
    unfold prod_nat_le in *; cbn [fst snd] in *.
    destruct Hle as [Hrec Hn].
    destruct (IH (x1, t1') (x2, t2') Hrec) as [HR Ht].
    cbn [fst snd] in *.
    split; [exact HR | split; [exact Ht | exact Hn]].
Qed.

Theorem bar_good_prod_ntuple : forall {X : Type} (R : X -> X -> Prop) (d : nat),
  Bar (Good R) [] ->
  Bar (Good (prod_le R (ntuple_le d))) [].
Proof.
  intros X R d HR.
  pose proof (bar_good_iter_prod_nat R d HR) as Hiter.
  exact (bar_good_pullback (iter_prod_nat_le R d) (prod_le R (ntuple_le d))
           (pair_ntuple_to_iter d) (pair_ntuple_to_iter_reflect R d)
           [] Hiter [] eq_refl).
Qed.

(** ★★★ HYBRID HIGMAN-DICKSON BAR & WQO THEOREM (Sigma^* x N^d, 0 AXIOMS): *)
Theorem bar_good_higman_dickson : forall {A : Type}
  (A_eq_dec : forall x y : A, {x = y} + {x <> y})
  (alphabet : list A) (d : nat),
  (forall a : A, In a alphabet) ->
  Bar (Good (prod_le (list_le (@eq A)) (ntuple_le d))) [].
Proof.
  intros A A_eq_dec alphabet d Hfull.
  apply bar_good_prod_ntuple, (bar_good_higman_finite A_eq_dec alphabet Hfull).
Qed.

Theorem higman_dickson_hybrid_wqo : forall {A : Type}
  (A_eq_dec : forall x y : A, {x = y} + {x <> y})
  (alphabet : list A) (d : nat),
  (forall a : A, In a alphabet) ->
  is_wqo (prod_le (list_le (@eq A)) (ntuple_le d)).
Proof.
  intros A A_eq_dec alphabet d Hfull.
  apply bar_good_implies_wqo, (bar_good_higman_dickson A_eq_dec alphabet d Hfull).
Qed.

(** Concrete list-and-vector form: every infinite run (w_n, v_n) of words over a
    finite alphabet together with d-dimensional natural counter vectors has
    indices i < j with BOTH subseq (w_i) (w_j) AND vec_coord_le (v_i) (v_j)! *)
Theorem higman_dickson_words_and_vectors : forall {A : Type}
  (A_eq_dec : forall x y : A, {x = y} + {x <> y})
  (alphabet : list A) (d : nat),
  (forall a : A, In a alphabet) ->
  forall (w : nat -> list A) (v : nat -> list nat),
    (forall n : nat, length (v n) = d) ->
    exists i j : nat,
      (i < j)%nat /\
      subseq (w i) (w j) /\
      vec_coord_le (v i) (v j).
Proof.
  intros A A_eq_dec alphabet d Hfull w v Hlen.
  destruct (higman_dickson_hybrid_wqo A_eq_dec alphabet d Hfull
              (fun n => (w n, list_to_ntuple d (v n))))
    as [i [j [Hij [Hw Hv]]]].
  cbn [fst snd] in Hw, Hv.
  exists i, j. split; [exact Hij | split].
  - exact (proj1 (list_le_eq_iff_subseq (w i) (w j)) Hw).
  - exact (proj1 (list_to_ntuple_le_iff d (v i) (v j) (Hlen i) (Hlen j)) Hv).
Qed.

(** Two-channel lossy system coupled with d-counter Petri net:
    ((list A * list B) * ntuple d) is ALSO a WQO with 0 axioms! *)
Corollary higman_two_channel_dickson_wqo : forall {A B : Type}
  (A_eq_dec : forall x y : A, {x = y} + {x <> y})
  (B_eq_dec : forall x y : B, {x = y} + {x <> y})
  (alphaA : list A) (alphaB : list B) (d : nat),
  (forall a : A, In a alphaA) ->
  (forall b : B, In b alphaB) ->
  is_wqo (prod_le (prod_le (list_le (@eq A)) (list_le (@eq B))) (ntuple_le d)).
Proof.
  intros A B A_eq_dec B_eq_dec alphaA alphaB d HA HB.
  apply bar_good_implies_wqo, bar_good_prod_ntuple.
  exact (bar_good_higman_pair A_eq_dec B_eq_dec alphaA alphaB HA HB).
Qed.


(* ===================================================================== *)
(*  PART V: ChoicePriceMap HORIZON RESOLUTION SYNTHESIS (0 AXIOMS)       *)
(* ===================================================================== *)

(** Machine-checked resolution certificate for Part X's former PHorizon row
    ChoicePriceMap.RHigmanGeneralAlphabet ("Higman's lemma for an alphabet
    of two or more letters"):
      1. ChoicePriceMap.v recorded RHigmanGeneralAlphabet at PHorizon until
         2026-12-04; by the author's word the ledger row now reads PZero, and the
         first conjunct below states the ledger entry next to the theorems backing it;
      2. Higman's lemma now holds with 0 axioms (PZero: Closed under the global
         context) for bool (2 letters), for Fin k for EVERY k : nat, and for ANY
         finite enumerated alphabet (A, A_eq_dec, alphabet);
      3. Haines's subword antichain theorem, two-channel word products, and the
         hybrid Higman-Dickson configuration space Sigma^* x N^d all hold with
         0 axioms as well. *)
Theorem higman_horizon_resolved :
  CPM.price CPM.RHigmanGeneralAlphabet = CPM.PZero /\
  is_wqo (list_le (@eq bool)) /\
  (forall k : nat, is_wqo (list_le (@eq (Fin k)))) /\
  (forall (A : Type) (eq_dec : forall x y : A, {x = y} + {x <> y}) (alphabet : list A),
     (forall a : A, In a alphabet) ->
     is_wqo (list_le (@eq A))) /\
  (forall (A : Type) (eq_dec : forall x y : A, {x = y} + {x <> y}) (alphabet : list A),
     (forall a : A, In a alphabet) ->
     forall s : nat -> list A, ~ is_subword_antichain s) /\
  (forall (A : Type) (eq_dec : forall x y : A, {x = y} + {x <> y}) (alphabet : list A) (d : nat),
     (forall a : A, In a alphabet) ->
     is_wqo (prod_le (list_le (@eq A)) (ntuple_le d))).
Proof.
  repeat split.
  - exact higman_bool_eq.
  - exact higman_fin_k.
  - intros A eq_dec alphabet Hfull.
    exact (higman_general_alphabet eq_dec alphabet Hfull).
  - intros A eq_dec alphabet Hfull s.
    exact (haines_no_infinite_antichain eq_dec alphabet Hfull s).
  - intros A eq_dec alphabet d Hfull.
    exact (higman_dickson_hybrid_wqo eq_dec alphabet d Hfull).
Qed.

