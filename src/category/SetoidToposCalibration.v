(** * SetoidToposCalibration.v — Pullbacks from products & equalizers,
      0-axiom epi / regular-mono image factorization, classification of
      regular monomorphisms by Omega, and the exact Unique-Choice balance
      calibration of SetoidCat

    Theory of Systems — Part XIV (Category of Systems), layer src/category/

    Elements: cospans f : A -> D, g : B -> D; pullback cones; monomorphisms,
              epimorphisms, regular monomorphisms, and bimorphisms in
              SetoidCat; image subsetoids Im(f); functional relations R.
    Roles:    is_pullback       -> universal fibered product over D;
              im_setoid         -> canonical 0-axiom image of any SetoidMor;
              is_regular_mono   -> subobject cut out by an agreement rule;
              SetoidUniqueChoice -> extracting a SetoidMor witness from unique
                                    propositional existence.
    Rules:    (1) in ANY category C, binary products + equalizers assemble into
                  all pullbacks (closing the finite-limit horizon of Ch 14.6),
                  and in SetoidCat the classifier square of SetoidClassifier.v
                  is literally a categorical pullback;
              (2) in SetoidCat at 0 axioms, is_mono <-> reflects_eq and
                  is_epi <-> setoid-surjectivity (proved via omega_setoid without
                  excluded middle!);
              (3) every arrow f : M -> A in SetoidCat admits a canonical 0-axiom
                  factorization f = im_incl(f) . im_surj(f) into an epimorphism
                  followed by a regular monomorphism;
              (4) omega_setoid = (Prop, <->) classifies ALL regular
                  monomorphisms (with unique characteristic map) at 0 axioms;
              (5) SetoidCat is balanced (mono + epi -> iso) IF AND ONLY IF
                  SetoidUniqueChoice holds; the same principle is equivalent
                  to "every monomorphism is regular" and to "every monomorphism
                  is classified by omega_setoid"; it follows from witness
                  extraction (the statement of L4_witness, taken here as a
                  premise).
    Status:   closes the pullback horizon of Chapter 14.6 and replaces the
              inaccurate "missing image factorization" explanation in Chapters
              14.6 and 14.7 (XIV-P4) by theorems: without axioms
              omega_setoid classifies exactly the regular monomorphisms, and
              SetoidCat is balanced iff SetoidUniqueChoice.  The record of a
              topos is not stated in this file.

    P4 diagnostic (could it be otherwise?): cutting out the image
    {a : A | exists x : M, f x ~ a} is a proposition-level rule and requires
    zero axioms.  Inverting a bimorphism M ->> Im(m) demands passing from
    unique existence in Prop to a carrier function in Type — the exact
    constructive boundary of witness extraction (L4_witness / Unique Choice).

    Builds on: stdlib/Category.v, category/SetoidCategory.v,
               category/SetoidProducts.v, category/SetoidEqualizers.v,
               category/SetoidClassifier.v,
               category/AdjunctionCompleteness.v.

    STATUS: 26 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From ToS Require Import stdlib.Category.
From ToS Require Import category.SetoidCategory.
From ToS Require Import category.SetoidProducts.
From ToS Require Import category.SetoidEqualizers.
From ToS Require Import category.SetoidClassifier.
From ToS Require Import category.AdjunctionCompleteness.

(* ================================================================= *)
(*  PART I: General pullbacks from products & equalizers             *)
(* ================================================================= *)

(** Categorical pullback of f : A -> D and g : B -> D in an arbitrary Category C. *)
Definition is_pullback (C : Category)
  (A B D P : cat_obj C)
  (f : cat_mor C A D) (g : cat_mor C B D)
  (p1 : cat_mor C P A) (p2 : cat_mor C P B) : Prop :=
  cat_mor_eq C P D (cat_comp C P A D f p1) (cat_comp C P B D g p2) /\
  forall (Z : cat_obj C) (u1 : cat_mor C Z A) (u2 : cat_mor C Z B),
    cat_mor_eq C Z D (cat_comp C Z A D f u1) (cat_comp C Z B D g u2) ->
    exists m : cat_mor C Z P,
      cat_mor_eq C Z A (cat_comp C Z P A p1 m) u1 /\
      cat_mor_eq C Z B (cat_comp C Z P B p2 m) u2 /\
      forall m' : cat_mor C Z P,
        cat_mor_eq C Z A (cat_comp C Z P A p1 m') u1 ->
        cat_mor_eq C Z B (cat_comp C Z P B p2 m') u2 ->
        cat_mor_eq C Z P m' m.

(** ★ Closing the finite-limit horizon of Chapter 14.6 lines 98-100:
    In ANY category C, a binary product (AxB, pi1, pi2) of (A, B) together
    with an equalizer (P, inc) of (f . pi1, g . pi2) yields a pullback of (f, g). *)
Theorem pullback_from_product_and_equalizer :
  forall (C : Category) (A B D prod P : cat_obj C)
    (f : cat_mor C A D) (g : cat_mor C B D)
    (pi1 : cat_mor C prod A) (pi2 : cat_mor C prod B)
    (inc : cat_mor C P prod),
    is_binary_product C A B prod pi1 pi2 ->
    is_equalizer C prod D
      (cat_comp C prod A D f pi1)
      (cat_comp C prod B D g pi2)
      P inc ->
    is_pullback C A B D P f g
      (cat_comp C P prod A pi1 inc)
      (cat_comp C P prod B pi2 inc).
Proof.
  intros C A B D prod P f g pi1 pi2 inc Hprod [Heq_comm Heq_univ].
  split.
  - (* f . (pi1 . inc) == (f . pi1) . inc == (g . pi2) . inc == g . (pi2 . inc) *)
    apply (cat_mor_eq_trans C P D _
      (cat_comp C P prod D (cat_comp C prod A D f pi1) inc)
      _).
    { apply (cat_assoc C P prod A D inc pi1 f). }
    apply (cat_mor_eq_trans C P D _
      (cat_comp C P prod D (cat_comp C prod B D g pi2) inc)
      _).
    { exact Heq_comm. }
    apply cat_mor_eq_sym.
    apply (cat_assoc C P prod B D inc pi2 g).
  - intros Z u1 u2 Hcomm.
    destruct (Hprod Z u1 u2) as [pair_u [Hp1 [Hp2 Hpair_uniq]]].
    assert (Hpair_eq :
      cat_mor_eq C Z D
        (cat_comp C Z prod D (cat_comp C prod A D f pi1) pair_u)
        (cat_comp C Z prod D (cat_comp C prod B D g pi2) pair_u)).
    { apply (cat_mor_eq_trans C Z D _
        (cat_comp C Z A D f (cat_comp C Z prod A pi1 pair_u))
        _).
      { apply cat_mor_eq_sym. apply (cat_assoc C Z prod A D pair_u pi1 f). }
      apply (cat_mor_eq_trans C Z D _
        (cat_comp C Z A D f u1)
        _).
      { apply cat_comp_compat; [ apply cat_mor_eq_refl | exact Hp1 ]. }
      apply (cat_mor_eq_trans C Z D _
        (cat_comp C Z B D g u2)
        _).
      { exact Hcomm. }
      apply (cat_mor_eq_trans C Z D _
        (cat_comp C Z B D g (cat_comp C Z prod B pi2 pair_u))
        _).
      { apply cat_comp_compat;
          [ apply cat_mor_eq_refl | apply cat_mor_eq_sym; exact Hp2 ]. }
      apply (cat_assoc C Z prod B D pair_u pi2 g). }
    destruct (Heq_univ Z pair_u Hpair_eq) as [m [Hm Hm_uniq]].
    exists m.
    split; [ | split ].
    + (* (pi1 . inc) . m == pi1 . (inc . m) == pi1 . pair_u == u1 *)
      apply (cat_mor_eq_trans C Z A _
        (cat_comp C Z prod A pi1 (cat_comp C Z P prod inc m))
        u1).
      * apply cat_mor_eq_sym. apply (cat_assoc C Z P prod A m inc pi1).
      * apply (cat_mor_eq_trans C Z A _
          (cat_comp C Z prod A pi1 pair_u) u1).
        -- apply cat_comp_compat; [ apply cat_mor_eq_refl | exact Hm ].
        -- exact Hp1.
    + (* (pi2 . inc) . m == u2 *)
      apply (cat_mor_eq_trans C Z B _
        (cat_comp C Z prod B pi2 (cat_comp C Z P prod inc m))
        u2).
      * apply cat_mor_eq_sym. apply (cat_assoc C Z P prod B m inc pi2).
      * apply (cat_mor_eq_trans C Z B _
          (cat_comp C Z prod B pi2 pair_u) u2).
        -- apply cat_comp_compat; [ apply cat_mor_eq_refl | exact Hm ].
        -- exact Hp2.
    + intros m' Hm'1 Hm'2.
      apply Hm_uniq.
      apply Hpair_uniq.
      * apply (cat_mor_eq_trans C Z A _
          (cat_comp C Z P A (cat_comp C P prod A pi1 inc) m') u1).
        -- apply (cat_assoc C Z P prod A m' inc pi1).
        -- exact Hm'1.
      * apply (cat_mor_eq_trans C Z B _
          (cat_comp C Z P B (cat_comp C P prod B pi2 inc) m') u2).
        -- apply (cat_assoc C Z P prod B m' inc pi2).
        -- exact Hm'2.
Qed.

(** General categorical fact: pullbacks preserve monomorphisms. *)
Lemma pullback_of_mono_is_mono :
  forall (C : Category) (A B D P : cat_obj C)
    (f : cat_mor C A D) (g : cat_mor C B D)
    (p1 : cat_mor C P A) (p2 : cat_mor C P B),
    is_pullback C A B D P f g p1 p2 ->
    is_mono C B D g ->
    is_mono C P A p1.
Proof.
  intros C A B D P f g p1 p2 [Hsq Huniv] Hg_mono Z h1 h2 Hh.
  (* Show p2 . h1 == p2 . h2 using mono g *)
  assert (Hp2_eq :
    cat_mor_eq C Z B (cat_comp C Z P B p2 h1) (cat_comp C Z P B p2 h2)).
  { apply Hg_mono.
    apply (cat_mor_eq_trans C Z D _
      (cat_comp C Z P D (cat_comp C P B D g p2) h1) _).
    { apply (cat_assoc C Z P B D h1 p2 g). }
    apply (cat_mor_eq_trans C Z D _
      (cat_comp C Z P D (cat_comp C P A D f p1) h1) _).
    { apply cat_comp_compat;
        [ apply cat_mor_eq_sym; exact Hsq | apply cat_mor_eq_refl ]. }
    apply (cat_mor_eq_trans C Z D _
      (cat_comp C Z A D f (cat_comp C Z P A p1 h1)) _).
    { apply cat_mor_eq_sym. apply (cat_assoc C Z P A D h1 p1 f). }
    apply (cat_mor_eq_trans C Z D _
      (cat_comp C Z A D f (cat_comp C Z P A p1 h2)) _).
    { apply cat_comp_compat; [ apply cat_mor_eq_refl | exact Hh ]. }
    apply (cat_mor_eq_trans C Z D _
      (cat_comp C Z P D (cat_comp C P A D f p1) h2) _).
    { apply (cat_assoc C Z P A D h2 p1 f). }
    apply (cat_mor_eq_trans C Z D _
      (cat_comp C Z P D (cat_comp C P B D g p2) h2) _).
    { apply cat_comp_compat; [ exact Hsq | apply cat_mor_eq_refl ]. }
    apply cat_mor_eq_sym. apply (cat_assoc C Z P B D h2 p2 g). }
  (* Apply pullback uniqueness to the cone (p1 . h2, p2 . h2) *)
  assert (Hcone :
    cat_mor_eq C Z D
      (cat_comp C Z A D f (cat_comp C Z P A p1 h2))
      (cat_comp C Z B D g (cat_comp C Z P B p2 h2))).
  { apply (cat_mor_eq_trans C Z D _
      (cat_comp C Z P D (cat_comp C P A D f p1) h2) _).
    - apply (cat_assoc C Z P A D h2 p1 f).
    - apply (cat_mor_eq_trans C Z D _
        (cat_comp C Z P D (cat_comp C P B D g p2) h2) _).
      + apply cat_comp_compat; [ exact Hsq | apply cat_mor_eq_refl ].
      + apply cat_mor_eq_sym. apply (cat_assoc C Z P B D h2 p2 g). }
  destruct (Huniv Z (cat_comp C Z P A p1 h2) (cat_comp C Z P B p2 h2) Hcone)
    as [m [_ [_ Huniq]]].
  apply (cat_mor_eq_trans C Z P h1 m h2).
  - apply Huniq; [ exact Hh | exact Hp2_eq ].
  - apply cat_mor_eq_sym. apply Huniq; apply cat_mor_eq_refl.
Qed.

(** Explicit pullback construction in SetoidCat via product + equalizer. *)
Definition setoid_pullback (A B D : Setoid)
  (f : SetoidMor A D) (g : SetoidMor B D) : Setoid :=
  eq_setoid (prod_setoid A B) D
    (cat_comp SetoidCat (prod_setoid A B) A D f (setoid_fst A B))
    (cat_comp SetoidCat (prod_setoid A B) B D g (setoid_snd A B)).

Definition setoid_pullback_fst (A B D : Setoid)
  (f : SetoidMor A D) (g : SetoidMor B D) :
  SetoidMor (setoid_pullback A B D f g) A :=
  cat_comp SetoidCat (setoid_pullback A B D f g) (prod_setoid A B) A
    (setoid_fst A B)
    (eq_incl (prod_setoid A B) D
      (cat_comp SetoidCat (prod_setoid A B) A D f (setoid_fst A B))
      (cat_comp SetoidCat (prod_setoid A B) B D g (setoid_snd A B))).

Definition setoid_pullback_snd (A B D : Setoid)
  (f : SetoidMor A D) (g : SetoidMor B D) :
  SetoidMor (setoid_pullback A B D f g) B :=
  cat_comp SetoidCat (setoid_pullback A B D f g) (prod_setoid A B) B
    (setoid_snd A B)
    (eq_incl (prod_setoid A B) D
      (cat_comp SetoidCat (prod_setoid A B) A D f (setoid_fst A B))
      (cat_comp SetoidCat (prod_setoid A B) B D g (setoid_snd A B))).

Theorem setoid_has_pullbacks : forall (A B D : Setoid)
  (f : SetoidMor A D) (g : SetoidMor B D),
  is_pullback SetoidCat A B D (setoid_pullback A B D f g) f g
    (setoid_pullback_fst A B D f g) (setoid_pullback_snd A B D f g).
Proof.
  intros A B D f g.
  apply (pullback_from_product_and_equalizer SetoidCat
    A B D (prod_setoid A B) (setoid_pullback A B D f g) f g
    (setoid_fst A B) (setoid_snd A B)
    (eq_incl (prod_setoid A B) D _ _)).
  - apply setoid_has_binary_products.
  - apply setoid_has_equalizers.
Qed.

(** Canonical terminal arrow to unit_setoid and proof of its uniqueness. *)
Definition to_unit (A : Setoid) : SetoidMor A unit_setoid :=
  mkSetoidMor A unit_setoid (fun _ => tt) (fun _ _ _ => @st_refl unit_setoid tt).

Lemma to_unit_any_eq : forall (Z : Setoid) (f g : SetoidMor Z unit_setoid),
  cat_mor_eq SetoidCat Z unit_setoid f g.
Proof.
  intros Z f g.
  destruct (setoid_terminal Z) as [u Hu].
  apply (cat_mor_eq_trans SetoidCat Z unit_setoid f u g).
  - apply cat_mor_eq_sym. exact (Hu f).
  - exact (Hu g).
Qed.

Lemma setoid_true_holds : sm_map setoid_true tt.
Proof. exact (@st_refl unit_setoid tt). Qed.

(** The subobject square of SetoidClassifier.v is literally a categorical pullback! *)
Theorem classifier_square_is_pullback :
  forall (A : Setoid) (P : st_carrier A -> Prop)
    (HP : forall a a', st_eq a a' -> (P a <-> P a')),
    is_pullback SetoidCat A unit_setoid omega_setoid (sub_setoid A P)
      (char A P HP) setoid_true
      (sub_incl A P) (to_unit (sub_setoid A P)).
Proof.
  intros A P HP. split.
  - intro s. exact (subobject_commute A P HP s).
  - intros Z u1 u2 Hcomm.
    assert (Hz : forall z : st_carrier Z, P (sm_map u1 z)).
    { intro z. specialize (Hcomm z). simpl in Hcomm.
      destruct (sm_map u2 z).
      exact (proj2 Hcomm setoid_true_holds). }
    exists (subobject_mediator Z A P u1 Hz).
    split; [ exact (subobject_univ Z A P u1 Hz) | split ].
    + apply to_unit_any_eq.
    + intros m' Hm'1 _.
      exact (subobject_unique Z A P u1 Hz m' Hm'1).
Qed.

(* ================================================================= *)
(*  PART II: Mono, epi, regular mono, and 0-axiom image factorization *)
(* ================================================================= *)

(** Injectivity up to setoid equality: reflecting st_eq. *)
Definition reflects_eq (M A : Setoid) (m : SetoidMor M A) : Prop :=
  forall x y : st_carrier M,
    st_eq (sm_map m x) (sm_map m y) -> st_eq x y.

(** Surjectivity up to setoid equality. *)
Definition is_setoid_surj (A B : Setoid) (e : SetoidMor A B) : Prop :=
  forall b : st_carrier B, exists a : st_carrier A, st_eq (sm_map e a) b.

Definition point_mor (A : Setoid) (a : st_carrier A) : SetoidMor unit_setoid A :=
  mkSetoidMor unit_setoid A (fun _ => a) (fun _ _ _ => st_refl a).

Theorem setoid_mono_iff_reflects_eq : forall (M A : Setoid) (m : SetoidMor M A),
  is_mono SetoidCat M A m <-> reflects_eq M A m.
Proof.
  intros M A m. split.
  - intros Hmono x y Hxy.
    assert (Hpt : cat_mor_eq SetoidCat unit_setoid A
      (cat_comp SetoidCat unit_setoid M A m (point_mor M x))
      (cat_comp SetoidCat unit_setoid M A m (point_mor M y))).
    { intro u. simpl. exact Hxy. }
    exact (Hmono unit_setoid (point_mor M x) (point_mor M y) Hpt tt).
  - intros Hrefl Z g1 g2 Hg z.
    apply Hrefl. exact (Hg z).
Qed.

(** Image predicate on the target setoid: automatically respects st_eq at 0 axioms! *)
Definition im_pred (M A : Setoid) (f : SetoidMor M A) (a : st_carrier A) : Prop :=
  exists x : st_carrier M, st_eq (sm_map f x) a.

Lemma im_pred_respects : forall (M A : Setoid) (f : SetoidMor M A)
  (a a' : st_carrier A),
  st_eq a a' -> (im_pred M A f a <-> im_pred M A f a').
Proof.
  intros M A f a a' Haa'. unfold im_pred. split.
  - intros [x Hx]. exists x. exact (st_trans Hx Haa').
  - intros [x Hx]. exists x. exact (st_trans Hx (st_sym Haa')).
Qed.

(** ★ 0-axiom characterization of epimorphisms in SetoidCat (via omega_setoid,
    with NO excluded middle!). *)
Theorem setoid_epi_iff_surj : forall (A B : Setoid) (e : SetoidMor A B),
  is_epi SetoidCat A B e <-> is_setoid_surj A B e.
Proof.
  intros A B e. split.
  - intros Hepi b.
    set (g_true := cat_comp SetoidCat B unit_setoid omega_setoid
                     setoid_true (to_unit B)).
    set (g_im := char B (im_pred A B e) (im_pred_respects A B e)).
    assert (Heq : cat_mor_eq SetoidCat A omega_setoid
      (cat_comp SetoidCat A B omega_setoid g_true e)
      (cat_comp SetoidCat A B omega_setoid g_im e)).
    { intro a. simpl. split.
      - intros _. exists a. apply st_refl.
      - intros _. exact setoid_true_holds. }
    pose proof (Hepi omega_setoid g_true g_im Heq b) as Hb.
    simpl in Hb. exact (proj1 Hb setoid_true_holds).
  - intros Hsurj Z g1 g2 Hg b.
    destruct (Hsurj b) as [a Ha].
    apply (st_trans (y := sm_map g1 (sm_map e a))).
    + apply (sm_resp g1). exact (st_sym Ha).
    + apply (st_trans (y := sm_map g2 (sm_map e a))).
      * exact (Hg a).
      * apply (sm_resp g2). exact Ha.
Qed.

(** Regular monomorphism in an arbitrary Category C: an arrow that is an
    equalizer of some parallel pair. *)
Definition is_regular_mono (C : Category) (M A : cat_obj C) (m : cat_mor C M A) : Prop :=
  exists (B : cat_obj C) (f g : cat_mor C A B),
    is_equalizer C A B f g M m.

Lemma regular_mono_is_mono : forall (C : Category) (M A : cat_obj C)
  (m : cat_mor C M A),
  is_regular_mono C M A m -> is_mono C M A m.
Proof.
  intros C M A m [B [f [g [Heq Huniv]]]] Z h1 h2 Hh.
  assert (Hcone :
    cat_mor_eq C Z B
      (cat_comp C Z A B f (cat_comp C Z M A m h2))
      (cat_comp C Z A B g (cat_comp C Z M A m h2))).
  { apply (cat_mor_eq_trans C Z B _
      (cat_comp C Z M B (cat_comp C M A B f m) h2) _).
    - apply (cat_assoc C Z M A B h2 m f).
    - apply (cat_mor_eq_trans C Z B _
        (cat_comp C Z M B (cat_comp C M A B g m) h2) _).
      + apply cat_comp_compat; [ exact Heq | apply cat_mor_eq_refl ].
      + apply cat_mor_eq_sym. apply (cat_assoc C Z M A B h2 m g). }
  destruct (Huniv Z (cat_comp C Z M A m h2) Hcone) as [med [_ Huniq]].
  apply (cat_mor_eq_trans C Z M h1 med h2).
  - apply Huniq. exact Hh.
  - apply cat_mor_eq_sym. apply Huniq. apply cat_mor_eq_refl.
Qed.

(** Every predicate subobject sub_incl A P (with respectful P) is a regular
    monomorphism in SetoidCat! *)
Theorem sub_incl_is_regular_mono : forall (A : Setoid)
  (P : st_carrier A -> Prop)
  (HP : forall a a', st_eq a a' -> (P a <-> P a')),
  is_regular_mono SetoidCat (sub_setoid A P) A (sub_incl A P).
Proof.
  intros A P HP.
  exists omega_setoid,
         (char A P HP),
         (cat_comp SetoidCat A unit_setoid omega_setoid setoid_true (to_unit A)).
  split.
  - intro s. exact (subobject_commute A P HP s).
  - intros X h Hh.
    assert (Hz : forall x : st_carrier X, P (sm_map h x)).
    { intro x. specialize (Hh x). simpl in Hh. exact (proj2 Hh setoid_true_holds). }
    exists (subobject_mediator X A P h Hz).
    split; [ exact (subobject_univ X A P h Hz) | ].
    intros m' Hm'. exact (subobject_unique X A P h Hz m' Hm').
Qed.

(** ★ 0-axiom canonical epi / regular-mono image factorization in SetoidCat
    (correcting XIV-P4: image factorization DOES exist constructively!). *)
Definition im_setoid (M A : Setoid) (f : SetoidMor M A) : Setoid :=
  sub_setoid A (im_pred M A f).

Definition im_incl (M A : Setoid) (f : SetoidMor M A) :
  SetoidMor (im_setoid M A f) A :=
  sub_incl A (im_pred M A f).

Definition im_surj (M A : Setoid) (f : SetoidMor M A) :
  SetoidMor M (im_setoid M A f) :=
  mkSetoidMor M (im_setoid M A f)
    (fun x => exist _ (sm_map f x) (ex_intro _ x (st_refl (sm_map f x))))
    (fun x y Hxy => sm_resp f Hxy).

Theorem im_factorization_commutes : forall (M A : Setoid) (f : SetoidMor M A),
  cat_mor_eq SetoidCat M A
    (cat_comp SetoidCat M (im_setoid M A f) A (im_incl M A f) (im_surj M A f))
    f.
Proof.
  intros M A f x. simpl. apply st_refl.
Qed.

Theorem im_surj_is_epi : forall (M A : Setoid) (f : SetoidMor M A),
  is_epi SetoidCat M (im_setoid M A f) (im_surj M A f).
Proof.
  intros M A f.
  apply setoid_epi_iff_surj.
  intros [a [x Hx]]. exists x. simpl. exact Hx.
Qed.

Theorem im_incl_is_regular_mono : forall (M A : Setoid) (f : SetoidMor M A),
  is_regular_mono SetoidCat (im_setoid M A f) A (im_incl M A f).
Proof.
  intros M A f.
  exact (sub_incl_is_regular_mono A (im_pred M A f) (im_pred_respects M A f)).
Qed.

(** When m : M -> A is a monomorphism, its corestriction im_surj m : M -> Im(m)
    is BOTH monic and epic (a bimorphism). *)
Theorem mono_corestriction_is_bimorphism : forall (M A : Setoid) (m : SetoidMor M A),
  is_mono SetoidCat M A m ->
  is_mono SetoidCat M (im_setoid M A m) (im_surj M A m) /\
  is_epi SetoidCat M (im_setoid M A m) (im_surj M A m).
Proof.
  intros M A m Hmono. split.
  - apply setoid_mono_iff_reflects_eq.
    intros x y Hxy. simpl in Hxy.
    exact (proj1 (setoid_mono_iff_reflects_eq M A m) Hmono x y Hxy).
  - exact (im_surj_is_epi M A m).
Qed.

(* ================================================================= *)
(*  PART III: Omega classifies ALL regular monomorphisms at 0 axioms *)
(* ================================================================= *)

(** An arrow m : M -> A is classified by omega_setoid when there is a
    unique (up to SetoidMorEq) characteristic arrow chi : A -> omega_setoid
    making (M, m, to_unit M) a pullback of setoid_true along chi. *)
Definition classified_by_omega (M A : Setoid) (m : SetoidMor M A) : Prop :=
  exists chi : SetoidMor A omega_setoid,
    is_pullback SetoidCat A unit_setoid omega_setoid M
      chi setoid_true m (to_unit M) /\
    forall chi' : SetoidMor A omega_setoid,
      is_pullback SetoidCat A unit_setoid omega_setoid M
        chi' setoid_true m (to_unit M) ->
      cat_mor_eq SetoidCat A omega_setoid chi' chi.

Lemma equalizer_pred_respects : forall (A B : Setoid) (f g : SetoidMor A B)
  (a a' : st_carrier A),
  st_eq a a' ->
  (st_eq (sm_map f a) (sm_map g a) <-> st_eq (sm_map f a') (sm_map g a')).
Proof.
  intros A B f g a a' Haa'. split; intro Heq.
  - apply (st_trans (y := sm_map f a)).
    + exact (st_sym (sm_resp f Haa')).
    + exact (st_trans Heq (sm_resp g Haa')).
  - apply (st_trans (y := sm_map f a')).
    + exact (sm_resp f Haa').
    + exact (st_trans Heq (st_sym (sm_resp g Haa'))).
Qed.

(** Helper: any pullback of setoid_true along chi characterizes sm_map chi a
    as membership in the setoid image of m! *)
Lemma omega_pullback_iff_in_image :
  forall (M A : Setoid) (m : SetoidMor M A) (chi : SetoidMor A omega_setoid),
    is_pullback SetoidCat A unit_setoid omega_setoid M
      chi setoid_true m (to_unit M) ->
    forall a : st_carrier A, sm_map chi a <-> im_pred M A m a.
Proof.
  intros M A m chi [Hsq Huniv] a. split.
  - intro Hchi_a.
    assert (Hcone :
      cat_mor_eq SetoidCat unit_setoid omega_setoid
        (cat_comp SetoidCat unit_setoid A omega_setoid chi (point_mor A a))
        (cat_comp SetoidCat unit_setoid unit_setoid omega_setoid
           setoid_true (to_unit unit_setoid))).
    { intro u. simpl. split;
        [ intros _; exact setoid_true_holds | intros _; exact Hchi_a ]. }
    destruct (Huniv unit_setoid (point_mor A a) (to_unit unit_setoid) Hcone)
      as [lift [Hlift _]].
    exists (sm_map lift tt).
    exact (Hlift tt).
  - intros [x Hx].
    pose proof (Hsq x) as Hx_true. simpl in Hx_true.
    assert (Hchi_mx : sm_map chi (sm_map m x)) by (exact (proj2 Hx_true setoid_true_holds)).
    exact (proj1 (sm_resp chi Hx) Hchi_mx).
Qed.

(** ★ Exact 0-axiom classification theorem:
    In SetoidCat, an arrow m : M -> A is classified by omega_setoid
    IF AND ONLY IF m is a regular monomorphism! *)
Theorem regular_mono_iff_classified_by_omega :
  forall (M A : Setoid) (m : SetoidMor M A),
    is_regular_mono SetoidCat M A m <-> classified_by_omega M A m.
Proof.
  intros M A m. split.
  - (* Regular mono => classified by omega with unique chi *)
    intros [B [f [g [Heq Huniv]]]].
    set (chi := char A (fun a => st_eq (sm_map f a) (sm_map g a))
                  (equalizer_pred_respects A B f g)).
    assert (Hpb :
      is_pullback SetoidCat A unit_setoid omega_setoid M
        chi setoid_true m (to_unit M)).
    { split.
      - intro x. simpl. split;
          [ intros _; exact setoid_true_holds | intros _; exact (Heq x) ].
      - intros Z u1 u2 Hcomm.
        assert (Hfg : cat_mor_eq SetoidCat Z B
          (cat_comp SetoidCat Z A B f u1)
          (cat_comp SetoidCat Z A B g u1)).
        { intro z. specialize (Hcomm z). simpl in Hcomm.
          destruct (sm_map u2 z).
          exact (proj2 Hcomm setoid_true_holds). }
        destruct (Huniv Z u1 Hfg) as [med [Hmed Hmed_uniq]].
        exists med. split; [ exact Hmed | split ].
        + apply to_unit_any_eq.
        + intros med' Hmed'1 _. exact (Hmed_uniq med' Hmed'1). }
    exists chi. split; [ exact Hpb | ].
    intros chi' Hpb' a.
    pose proof (omega_pullback_iff_in_image M A m chi Hpb a) as H1.
    pose proof (omega_pullback_iff_in_image M A m chi' Hpb' a) as H2.
    simpl. split; intro Hx.
    + exact (proj2 H1 (proj1 H2 Hx)).
    + exact (proj2 H2 (proj1 H1 Hx)).
  - (* Classified by omega => regular mono (equalizer of chi and true . !) *)
    intros [chi [[Hsq Huniv] _]].
    exists omega_setoid,
           chi,
           (cat_comp SetoidCat A unit_setoid omega_setoid setoid_true (to_unit A)).
    split.
    + exact Hsq.
    + intros X h Hh.
      destruct (Huniv X h (to_unit X) Hh) as [med [Hmed1 [_ Hmed_uniq]]].
      exists med. split; [ exact Hmed1 | ].
      intros med' Hmed'.
      apply Hmed_uniq; [ exact Hmed' | apply to_unit_any_eq ].
Qed.

(* ================================================================= *)
(*  PART IV: Exact balance calibration via SetoidUniqueChoice        *)
(* ================================================================= *)

(** A category is balanced when every bimorphism (mono + epi) is an isomorphism. *)
Definition is_balanced (C : Category) : Prop :=
  forall (A B : cat_obj C) (f : cat_mor C A B),
    is_mono C A B f -> is_epi C A B f -> is_iso C A B f.

(** Local unique-choice principle on setoids (witness extraction from
    unique propositional existence, the setoid counterpart of L4_witness). *)
Definition SetoidUniqueChoice : Prop :=
  forall (A B : Setoid) (R : st_carrier A -> st_carrier B -> Prop),
    (forall a a' b b',
       st_eq a a' -> st_eq b b' -> (R a b <-> R a' b')) ->
    (forall a : st_carrier A,
       exists b : st_carrier B,
         R a b /\ forall b' : st_carrier B, R a b' -> st_eq b b') ->
    exists s : SetoidMor A B,
      forall a : st_carrier A, R a (sm_map s a).

(** ★ Reverse-mathematics calibration theorem (0 global axioms):
    SetoidCat is balanced IF AND ONLY IF SetoidUniqueChoice holds! *)
Theorem setoid_balanced_iff_unique_choice :
  is_balanced SetoidCat <-> SetoidUniqueChoice.
Proof.
  split.
  - (* Balanced => SetoidUniqueChoice via the graph subsetoid G_R *)
    intros Hbal A B R Hresp Huniq_ex.
    set (G_R := sub_setoid (prod_setoid A B) (fun p => R (fst p) (snd p))).
    set (p1 := cat_comp SetoidCat G_R (prod_setoid A B) A
                 (setoid_fst A B) (sub_incl (prod_setoid A B) _)).
    set (p2 := cat_comp SetoidCat G_R (prod_setoid A B) B
                 (setoid_snd A B) (sub_incl (prod_setoid A B) _)).
    assert (Hp1_mono : is_mono SetoidCat G_R A p1).
    { apply setoid_mono_iff_reflects_eq.
      intros [[a1 b1] Hr1] [[a2 b2] Hr2] Ha12. simpl in *.
      split; [ exact Ha12 | ].
      assert (Hr1_b2 : R a1 b2).
      { exact (proj2 (Hresp a1 a2 b2 b2 Ha12 (st_refl b2)) Hr2). }
      destruct (Huniq_ex a1) as [b0 [Hb0 Hb0_uniq]].
      apply (st_trans (y := b0)).
      - exact (st_sym (Hb0_uniq b1 Hr1)).
      - exact (Hb0_uniq b2 Hr1_b2). }
    assert (Hp1_epi : is_epi SetoidCat G_R A p1).
    { apply setoid_epi_iff_surj.
      intro a. destruct (Huniq_ex a) as [b [Hb _]].
      exists (exist (fun p : st_carrier A * st_carrier B => R (fst p) (snd p))
                    (a, b) Hb).
      simpl. apply st_refl. }
    destruct (Hbal G_R A p1 Hp1_mono Hp1_epi) as [inv [_ Hp1_inv]].
    exists (cat_comp SetoidCat A G_R B p2 inv).
    intro a. simpl.
    destruct (sm_map inv a) as [[a' b'] Hr'] eqn:Einv.
    pose proof (Hp1_inv a) as Ha'a. simpl in Ha'a.
    rewrite Einv in Ha'a. simpl in Ha'a, Hr' |- *.
    exact (proj1 (Hresp a' a b' b' Ha'a (st_refl b')) Hr').
  - (* SetoidUniqueChoice => Balanced *)
    intros Huc M N f Hmono Hepi.
    pose proof (proj1 (setoid_mono_iff_reflects_eq M N f) Hmono) as Hrefl.
    pose proof (proj1 (setoid_epi_iff_surj M N f) Hepi) as Hsurj.
    set (R := fun (y : st_carrier N) (x : st_carrier M) => st_eq (sm_map f x) y).
    assert (Hresp : forall y y' x x',
      st_eq y y' -> st_eq x x' -> (R y x <-> R y' x')).
    { intros y y' x x' Hyy' Hxx'. unfold R. split; intro H.
      - apply (st_trans (y := sm_map f x)).
        + exact (st_sym (sm_resp f Hxx')).
        + exact (st_trans H Hyy').
      - apply (st_trans (y := sm_map f x')).
        + exact (sm_resp f Hxx').
        + exact (st_trans H (st_sym Hyy')). }
    assert (Huniq_ex : forall y : st_carrier N,
      exists x : st_carrier M, R y x /\ forall x', R y x' -> st_eq x x').
    { intro y. destruct (Hsurj y) as [x Hx].
      exists x. split; [ exact Hx | ].
      intros x' Hx'. apply Hrefl.
      exact (st_trans Hx (st_sym Hx')). }
    destruct (Huc N M R Hresp Huniq_ex) as [g Hg].
    exists g. split.
    + (* g . f == id_M *)
      intro x. simpl. apply Hrefl.
      exact (Hg (sm_map f x)).
    + (* f . g == id_N *)
      intro y. simpl. exact (Hg y).
Qed.

(** Concrete quotient bimorphism illustrating the constructive boundary:
    collapsing bool under the indiscrete relation (b1 = b1) gives a bimorphism
    from unit_setoid into indiscrete_bool_setoid. *)
Definition indiscrete_bool_setoid : Setoid :=
  mkSetoid bool (fun b1 _ => b1 = b1)
    (fun b => eq_refl b)
    (fun _ b2 _ => eq_refl b2)
    (fun b1 _ _ H1 _ => H1).

Definition pick_true_mor : SetoidMor unit_setoid indiscrete_bool_setoid :=
  mkSetoidMor unit_setoid indiscrete_bool_setoid
    (fun _ => true) (fun _ _ _ => eq_refl true).

Lemma pick_true_is_bimorphism :
  is_mono SetoidCat unit_setoid indiscrete_bool_setoid pick_true_mor /\
  is_epi SetoidCat unit_setoid indiscrete_bool_setoid pick_true_mor.
Proof.
  split.
  - apply setoid_mono_iff_reflects_eq.
    intros [] [] _. exact (@st_refl unit_setoid tt).
  - apply setoid_epi_iff_surj.
    intro b. exists tt. reflexivity.
Qed.

(** Corollary: Under SetoidUniqueChoice, EVERY monomorphism in SetoidCat is
    regular and classified by omega_setoid! *)
Theorem unique_choice_classifies_all_monos :
  SetoidUniqueChoice ->
  forall (M A : Setoid) (m : SetoidMor M A),
    is_mono SetoidCat M A m ->
    is_regular_mono SetoidCat M A m /\ classified_by_omega M A m.
Proof.
  intros Huc M A m Hmono.
  pose proof (proj2 setoid_balanced_iff_unique_choice Huc) as Hbal.
  destruct (mono_corestriction_is_bimorphism M A m Hmono) as [Hbm Hbe].
  destruct (Hbal M (im_setoid M A m) (im_surj M A m) Hbm Hbe)
    as [inv [Hinv_l Hinv_r]].
  assert (Hreg : is_regular_mono SetoidCat M A m).
  { destruct (im_incl_is_regular_mono M A m) as [B [f [g [Heq Huniv]]]].
    exists B, f, g. split.
    - (* f . m == g . m via m == im_incl . im_surj *)
      intro x.
      pose proof (Heq (sm_map (im_surj M A m) x)) as Hx.
      simpl in Hx |- *. exact Hx.
    - intros X h Hh.
      destruct (Huniv X h Hh) as [med [Hmed Hmed_uniq]].
      exists (cat_comp SetoidCat X (im_setoid M A m) M inv med).
      split.
      + (* m . (inv . med) == (im_incl . im_surj) . (inv . med)
                           == im_incl . ((im_surj . inv) . med)
                           == im_incl . med == h *)
        intro x. simpl.
        apply (st_trans (y := sm_map (im_incl M A m)
                                (sm_map (im_surj M A m) (sm_map inv (sm_map med x))))).
        * apply st_refl.
        * apply (st_trans (y := sm_map (im_incl M A m) (sm_map med x))).
          -- apply (sm_resp (im_incl M A m)). exact (Hinv_r (sm_map med x)).
          -- exact (Hmed x).
      + intros med' Hmed'.
        assert (Heq_im : cat_mor_eq SetoidCat X (im_setoid M A m)
          (cat_comp SetoidCat X M (im_setoid M A m) (im_surj M A m) med') med).
        { apply Hmed_uniq. intro x. simpl. exact (Hmed' x). }
        intro x. simpl.
        apply (st_trans (y := sm_map inv (sm_map (im_surj M A m) (sm_map med' x)))).
        * exact (st_sym (Hinv_l (sm_map med' x))).
        * apply (sm_resp inv). exact (Heq_im x). }
  split; [ exact Hreg | ].
  exact (proj1 (regular_mono_iff_classified_by_omega M A m) Hreg).
Qed.

(** The converse of the previous corollary: if every monomorphism of
    SetoidCat is regular, then SetoidCat is balanced (an epimorphism that is
    an equalizer of u and v equalizes them only if u == v, and then the
    identity factors through it). *)
Lemma all_monos_regular_gives_balanced :
  (forall (M A : Setoid) (m : SetoidMor M A),
     is_mono SetoidCat M A m -> is_regular_mono SetoidCat M A m) ->
  is_balanced SetoidCat.
Proof.
  intros H A B f Hm He. destruct (H A B f Hm) as [D [u [v Heq]]].
  assert (Huv : cat_mor_eq SetoidCat B D u v).
  { apply (He D u v). exact (proj1 Heq). }
  destruct Heq as [_ Huniv].
  destruct (Huniv B (cat_id SetoidCat B)) as [g [Hg _]].
  { exact (fun b => Huv b). }
  exists g. split.
  - apply (Hm A (cat_comp SetoidCat A B A g f) (cat_id SetoidCat A)).
    intro a. simpl. exact (Hg (sm_map f a)).
  - exact Hg.
Qed.

Theorem all_monos_regular_iff_unique_choice :
  (forall (M A : Setoid) (m : SetoidMor M A),
     is_mono SetoidCat M A m -> is_regular_mono SetoidCat M A m) <->
  SetoidUniqueChoice.
Proof.
  split.
  - intro H. apply setoid_balanced_iff_unique_choice.
    exact (all_monos_regular_gives_balanced H).
  - intros Huc M A m Hm.
    exact (proj1 (unique_choice_classifies_all_monos Huc M A m Hm)).
Qed.

Theorem all_monos_classified_iff_unique_choice :
  (forall (M A : Setoid) (m : SetoidMor M A),
     is_mono SetoidCat M A m -> classified_by_omega M A m) <->
  SetoidUniqueChoice.
Proof.
  split.
  - intro H. apply all_monos_regular_iff_unique_choice. intros M A m Hm.
    apply regular_mono_iff_classified_by_omega. exact (H M A m Hm).
  - intros Huc M A m Hm.
    exact (proj2 (unique_choice_classifies_all_monos Huc M A m Hm)).
Qed.

(** Where the principle stands: witness extraction — the statement of the
    axiom L4_witness (ToS_Axioms.v), taken here as a PREMISE — gives it.
    The theorem itself uses no axiom. *)
Theorem witness_extraction_gives_unique_choice :
  (forall (T : Type) (P : T -> Prop), (exists x, P x) -> {x : T | P x}) ->
  SetoidUniqueChoice.
Proof.
  intros W A B R HR Hex.
  pose (g := fun a => W (st_carrier B)
    (fun b => R a b /\ forall b', R a b' -> st_eq b b') (Hex a)).
  assert (Hg : forall a a', st_eq a a' ->
    st_eq (proj1_sig (g a)) (proj1_sig (g a'))).
  { intros a a' Ha. destruct (g a) as [b [Hb Hu]].
    destruct (g a') as [b' [Hb' Hu']]. simpl. apply Hu.
    apply (proj2 (HR a a' b' b' Ha (@st_refl B b'))). exact Hb'. }
  exists (mkSetoidMor A B (fun a => proj1_sig (g a)) Hg).
  intro a. simpl. exact (proj1 (proj2_sig (g a))).
Qed.

(* ================================================================= *)
(*  PART V: Summary synthesis                                        *)
(* ================================================================= *)

Theorem setoid_topos_calibration_synthesis :
  (* (1) SetoidCat has all pullbacks *)
  (forall (A B D : Setoid) (f : SetoidMor A D) (g : SetoidMor B D),
     is_pullback SetoidCat A B D (setoid_pullback A B D f g) f g
       (setoid_pullback_fst A B D f g) (setoid_pullback_snd A B D f g)) /\
  (* (2) Every SetoidMor factors at 0 axioms as epi followed by regular mono *)
  (forall (M A : Setoid) (f : SetoidMor M A),
     cat_mor_eq SetoidCat M A
       (cat_comp SetoidCat M (im_setoid M A f) A (im_incl M A f) (im_surj M A f)) f /\
     is_epi SetoidCat M (im_setoid M A f) (im_surj M A f) /\
     is_regular_mono SetoidCat (im_setoid M A f) A (im_incl M A f)) /\
  (* (3) Omega classifies precisely the regular monomorphisms at 0 axioms *)
  (forall (M A : Setoid) (m : SetoidMor M A),
     is_regular_mono SetoidCat M A m <-> classified_by_omega M A m) /\
  (* (4) SetoidCat is balanced iff SetoidUniqueChoice holds *)
  (is_balanced SetoidCat <-> SetoidUniqueChoice).
Proof.
  split; [ exact setoid_has_pullbacks | split; [ | split ] ].
  - intros M A f. split; [ exact (im_factorization_commutes M A f) | split ].
    + exact (im_surj_is_epi M A f).
    + exact (im_incl_is_regular_mono M A f).
  - exact regular_mono_iff_classified_by_omega.
  - exact setoid_balanced_iff_unique_choice.
Qed.
