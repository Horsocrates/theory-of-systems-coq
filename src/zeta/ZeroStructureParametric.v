(** * ZeroStructureParametric.v — Parametric Zero Collections & 0-Axiom Enumerability of Box-Isolated Zeros
    Elements: zero predicates [is_zero : CauchyComplex -> Prop]; binary encodings
              [encode : CauchyComplex -> BinProcess]; height-box zero lists
              [zeros_in_box : nat -> list CauchyComplex]; Cantor pairs [pair T idx].
    Roles:    [zero_collection_of is_zero encode] -> parametric Cantor-space image of selected zeros;
              [box_enumerator] -> explicit 0-axiom surjection nat -> BinProcess via [unpair];
              [encode_compat]  -> bridges cc_equiv witnesses to bp_eq in Cantor space.
    Rules:    ZeroStructure.ZC_Empty_prop is refuted (~ ZC_Empty_prop) by RH_Forms.quarter;
              ZeroStructure.zero_collection is the degenerate instance at in_strip_cauchy;
              under any sound & cc_equiv-exhaustive height-box listing zeros_in_box,
              zero_collection_of is_zero encode is constructively enumerable with 0 axioms
              (no PCH, no L4_witness, no classic, no is_closed hypothesis), and all four
              forms of RH reduce to stage-by-stage box verification on zeros_in_box T.
    Status:   complete, constructive, 0 axioms, 0 Admitted.

    STATUS: 25 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith.
From Stdlib Require Import Qabs.
From Stdlib Require Import Lqa.
From Stdlib Require Import Lia.
From Stdlib Require Import ZArith.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Bool.
From Stdlib Require Import List.
Import ListNotations.

From ToS Require Import CauchyReal.
From ToS Require Import ProcessTypes.
From ToS Require Import stdlib.TComplex.
From ToS Require Import zeta.ZetaZeros.
From ToS Require Import zeta.FunctionalEquation.
From ToS Require Import zeta.RH_Statement.
From ToS Require Import zeta.RH_Forms.
From ToS Require Import zeta.LineReflection.
From ToS Require Import zeta.DirichletEtaCriticalStrip.
From ToS Require zeta.ZeroStructure.

Open Scope Q_scope.

(* ========================================================================= *)
(*  PART I: DIAGNOSIS OF ZeroStructure.v & REFUTATION OF ZC_Empty_prop       *)
(* ========================================================================= *)

(** ZeroStructure.ZC_Empty_prop asserts that NO Cauchy process lies in the open
    critical strip 0 < Re < 1. Because in_strip_cauchy imposes no condition on
    zeta, constant strip processes (such as 1/4 or 1/2 + i) refute it with 0 axioms. *)
Theorem ZC_Empty_prop_false : ~ ZeroStructure.ZC_Empty_prop.
Proof.
  intro Hempty.
  exact (Hempty quarter quarter_in_strip_predicate).
Qed.

Theorem strip_inhabited_constructively :
  exists rho : CauchyComplex, in_strip_cauchy rho /\ on_critical_line rho.
Proof.
  exists half_plus_i.
  split; [exact half_plus_i_in_strip_cauchy | exact half_plus_i_on_line].
Qed.

(* ========================================================================= *)
(*  PART II: PARAMETRIC ZERO COLLECTIONS zero_collection_of                  *)
(* ========================================================================= *)

(** Parametric Cantor-space collection associated with any zero predicate is_zero. *)
Definition zero_collection_of
  (is_zero : CauchyComplex -> Prop)
  (encode : CauchyComplex -> BinProcess) : BinCollection :=
  fun p => exists rho : CauchyComplex, is_zero rho /\ bp_eq (encode rho) p.

(** ZeroStructure.zero_collection is literally the instance at is_zero := in_strip_cauchy. *)
Lemma zero_collection_is_strip_instance :
  forall encode : CauchyComplex -> BinProcess,
    ZeroStructure.zero_collection encode = zero_collection_of in_strip_cauchy encode.
Proof.
  intro encode. reflexivity.
Qed.

Lemma bp_eq_refl_local : forall p : BinProcess, bp_eq p p.
Proof. intros p n. reflexivity. Qed.

Lemma bp_eq_sym_local : forall p q : BinProcess, bp_eq p q -> bp_eq q p.
Proof. intros p q H n. symmetry. exact (H n). Qed.

Lemma bp_eq_trans_local : forall p q r : BinProcess,
  bp_eq p q -> bp_eq q r -> bp_eq p r.
Proof. intros p q r H1 H2 n. transitivity (q n); [exact (H1 n) | exact (H2 n)]. Qed.

Lemma zero_collection_of_encode :
  forall (is_zero : CauchyComplex -> Prop)
         (encode : CauchyComplex -> BinProcess)
         (rho : CauchyComplex),
    is_zero rho -> zero_collection_of is_zero encode (encode rho).
Proof.
  intros is_zero encode rho Hz.
  exists rho. split; [exact Hz | apply bp_eq_refl_local].
Qed.

Lemma zero_collection_of_bp_closed :
  forall (is_zero : CauchyComplex -> Prop)
         (encode : CauchyComplex -> BinProcess)
         (p q : BinProcess),
    zero_collection_of is_zero encode p ->
    bp_eq p q ->
    zero_collection_of is_zero encode q.
Proof.
  intros is_zero encode p q [rho [Hz Heq]] Hpq.
  exists rho. split; [exact Hz | apply bp_eq_trans_local with p; assumption].
Qed.

Lemma zero_collection_of_monotone :
  forall (P Q : CauchyComplex -> Prop)
         (encode : CauchyComplex -> BinProcess)
         (p : BinProcess),
    (forall rho, P rho -> Q rho) ->
    zero_collection_of P encode p ->
    zero_collection_of Q encode p.
Proof.
  intros P Q encode p HPQ [rho [HP Heq]].
  exists rho. split; [exact (HPQ rho HP) | exact Heq].
Qed.

Lemma zero_collection_of_ext :
  forall (P Q : CauchyComplex -> Prop)
         (encode : CauchyComplex -> BinProcess)
         (p : BinProcess),
    (forall rho, P rho <-> Q rho) ->
    (zero_collection_of P encode p <-> zero_collection_of Q encode p).
Proof.
  intros P Q encode p HPQ. split; apply zero_collection_of_monotone;
    intros rho H; apply HPQ; exact H.
Qed.

(** Symmetry closure of zero_collection_of under conjugation, central symmetry, and mirror. *)
Lemma zero_collection_of_conj :
  forall (is_zero : CauchyComplex -> Prop)
         (encode : CauchyComplex -> BinProcess)
         (rho : CauchyComplex),
    (forall z, is_zero z -> is_zero (conj_zero z)) ->
    is_zero rho ->
    zero_collection_of is_zero encode (encode (conj_zero rho)).
Proof.
  intros is_zero encode rho Hconj Hz.
  apply zero_collection_of_encode, Hconj, Hz.
Qed.

Definition reflect_cc (rho : CauchyComplex) : CauchyComplex :=
  fun n => reflect (rho n).

Definition mirror_cc (rho : CauchyComplex) : CauchyComplex :=
  fun n => reflect_line (rho n).

Lemma zero_collection_of_reflect :
  forall (is_zero : CauchyComplex -> Prop)
         (encode : CauchyComplex -> BinProcess)
         (rho : CauchyComplex),
    (forall z, is_zero z -> is_zero (reflect_cc z)) ->
    is_zero rho ->
    zero_collection_of is_zero encode (encode (reflect_cc rho)).
Proof.
  intros is_zero encode rho Href Hz.
  apply zero_collection_of_encode, Href, Hz.
Qed.

Lemma zero_collection_of_mirror :
  forall (is_zero : CauchyComplex -> Prop)
         (encode : CauchyComplex -> BinProcess)
         (rho : CauchyComplex),
    (forall z, is_zero z -> is_zero (mirror_cc z)) ->
    is_zero rho ->
    zero_collection_of is_zero encode (encode (mirror_cc rho)).
Proof.
  intros is_zero encode rho Hmir Hz.
  apply zero_collection_of_encode, Hmir, Hz.
Qed.

(** Empty and singleton zero predicates are enumerable with 0 axioms. *)
Lemma empty_predicate_zeros_enumerable :
  forall (is_zero : CauchyComplex -> Prop)
         (encode : CauchyComplex -> BinProcess),
    (forall rho, ~ is_zero rho) ->
    is_enumerable (zero_collection_of is_zero encode).
Proof.
  intros is_zero encode Hempty.
  exists (fun _ _ => false).
  intros p [rho [Hz _]]. exfalso. exact (Hempty rho Hz).
Qed.

Lemma singleton_predicate_zeros_enumerable :
  forall (is_zero : CauchyComplex -> Prop)
         (encode : CauchyComplex -> BinProcess),
    (forall z1 z2, cc_equiv z1 z2 -> bp_eq (encode z1) (encode z2)) ->
    forall rho0 : CauchyComplex,
      is_zero rho0 ->
      (forall rho, is_zero rho -> cc_equiv rho rho0) ->
      is_enumerable (zero_collection_of is_zero encode).
Proof.
  intros is_zero encode Hcompat rho0 Hz0 Huniq.
  exists (fun _ => encode rho0).
  intros p [rho [Hz Heq]].
  exists 0%nat.
  apply bp_eq_trans_local with (encode rho).
  - apply Hcompat, cc_equiv_sym, Huniq, Hz.
  - exact Heq.
Qed.

(** Local-premise PCH reduction: isolates the PCH dependency as an explicit local
    hypothesis on a specific collection, introducing 0 global axioms. *)
Definition local_pch_for (C : BinCollection) : Prop :=
  forall T : PrunedTree,
    (forall p, C p <-> is_path T p) ->
    is_enumerable C \/ has_perfect_subset C.

Theorem zero_dichotomy_of_local_pch :
  forall (is_zero : CauchyComplex -> Prop)
         (encode : CauchyComplex -> BinProcess)
         (T : PrunedTree),
    local_pch_for (zero_collection_of is_zero encode) ->
    (forall p, zero_collection_of is_zero encode p <-> is_path T p) ->
    is_enumerable (zero_collection_of is_zero encode) \/
    has_perfect_subset (zero_collection_of is_zero encode).
Proof.
  intros is_zero encode T Hpch Htree.
  exact (Hpch T Htree).
Qed.

(* ========================================================================= *)
(*  PART III: EXACT CANTOR PAIRING ON nat (0 AXIOMS)                         *)
(* ========================================================================= *)

Fixpoint tri_num (s : nat) : nat :=
  match s with
  | O => O
  | S s' => (tri_num s' + S s')%nat
  end.

Definition nat_pair (a b : nat) : nat :=
  (tri_num (a + b) + b)%nat.

Definition unpair_step (p : nat * nat) : nat * nat :=
  match p with
  | (O, b) => (S b, O)
  | (S a, b) => (a, S b)
  end.

Fixpoint nat_unpair (n : nat) : nat * nat :=
  match n with
  | O => (O, O)
  | S n' => unpair_step (nat_unpair n')
  end.

Lemma nat_unpair_tri_offset : forall s b : nat,
  (b <= s)%nat -> nat_unpair (tri_num s + b) = ((s - b)%nat, b).
Proof.
  induction s as [|s IHs].
  - intros b Hb. assert (b = 0%nat) by lia. subst b. reflexivity.
  - induction b as [|b IHb]; intro Hb.
    + replace (tri_num (S s) + 0)%nat with (S (tri_num s + s))%nat
        by (cbn [tri_num]; lia).
      cbn [nat_unpair].
      rewrite (IHs s (le_n s)).
      replace (s - s)%nat with 0%nat by lia.
      cbn [unpair_step]. replace (S s - 0)%nat with (S s) by lia.
      reflexivity.
    + replace (tri_num (S s) + S b)%nat with (S (tri_num (S s) + b))%nat by lia.
      cbn [nat_unpair].
      rewrite (IHb ltac:(lia)).
      assert (Hpos : (S s - b)%nat = S (s - b)%nat) by lia.
      rewrite Hpos. cbn [unpair_step].
      replace (S s - S b)%nat with (s - b)%nat by lia.
      reflexivity.
Qed.

Theorem nat_unpair_pair : forall a b : nat,
  nat_unpair (nat_pair a b) = (a, b).
Proof.
  intros a b. unfold nat_pair.
  rewrite (nat_unpair_tri_offset (a + b) b ltac:(lia)).
  replace (a + b - b)%nat with a by lia.
  reflexivity.
Qed.

(* ========================================================================= *)
(*  PART IV: 0-AXIOM ENUMERABILITY OF HEIGHT-BOX-ISOLATED ZEROS              *)
(* ========================================================================= *)

(** Exhaustiveness of a stage-by-stage height-box zero listing up to cc_equiv:
    at each integer height stage T, zeros_in_box T lists finitely many isolated
    zeros (e.g. certified by argument-principle / Turing-Lehmer rectangles on
    (0, 1) x [-T, T]), and every zero of is_zero is cc_equiv to one in some box T. *)
Definition box_exhausts_zeros
  (is_zero : CauchyComplex -> Prop)
  (zeros_in_box : nat -> list CauchyComplex) : Prop :=
  forall rho : CauchyComplex,
    is_zero rho ->
    exists (T : nat) (sigma : CauchyComplex),
      In sigma (zeros_in_box T) /\ cc_equiv rho sigma.

Definition box_sound_for_zeros
  (is_zero : CauchyComplex -> Prop)
  (zeros_in_box : nat -> list CauchyComplex) : Prop :=
  forall (T : nat) (sigma : CauchyComplex),
    In sigma (zeros_in_box T) -> is_zero sigma.

(** Explicit computable enumerator flattening (T, idx) via nat_unpair. *)
Definition box_enumerator
  (encode : CauchyComplex -> BinProcess)
  (zeros_in_box : nat -> list CauchyComplex)
  (n : nat) : BinProcess :=
  let '(T, idx) := nat_unpair n in
  match nth_error (zeros_in_box T) idx with
  | Some sigma => encode sigma
  | None => fun _ => false
  end.

Lemma In_nth_error_local {A : Type} : forall (l : list A) (x : A),
  In x l -> exists idx : nat, nth_error l idx = Some x.
Proof.
  induction l as [|y l IH]; intros x Hin; simpl in Hin.
  - contradiction.
  - destruct Hin as [-> | Hin].
    + exists 0%nat. reflexivity.
    + destruct (IH x Hin) as [idx Hidx].
      exists (S idx). simpl. exact Hidx.
Qed.

(** *** MAIN CONSTRUCTIVE ENUMERABILITY THEOREM (0 AXIOMS) ***
    Any box-exhausted zero collection is constructively enumerable without
    ProcessContinuumHypothesis, without L4_witness, without classic, and
    without any tree-closure hypothesis — genuinely using encode_compat! *)
Theorem box_certified_zeros_enumerable :
  forall (is_zero : CauchyComplex -> Prop)
         (encode : CauchyComplex -> BinProcess),
    (forall z1 z2 : CauchyComplex, cc_equiv z1 z2 -> bp_eq (encode z1) (encode z2)) ->
    forall zeros_in_box : nat -> list CauchyComplex,
      box_exhausts_zeros is_zero zeros_in_box ->
      is_enumerable (zero_collection_of is_zero encode).
Proof.
  intros is_zero encode Hcompat zeros_in_box Hexh.
  exists (box_enumerator encode zeros_in_box).
  intros p [rho [Hz Heq_p]].
  destruct (Hexh rho Hz) as [T [sigma [Hin Hcc]]].
  destruct (In_nth_error_local (zeros_in_box T) sigma Hin) as [idx Hnth].
  exists (nat_pair T idx).
  unfold box_enumerator.
  rewrite nat_unpair_pair, Hnth.
  apply bp_eq_trans_local with (encode rho).
  - apply Hcompat. apply cc_equiv_sym. exact Hcc.
  - exact Heq_p.
Qed.

(* ========================================================================= *)
(*  PART V: STAGE-BY-STAGE BOX REDUCTION OF ALL FOUR FORMS OF RH             *)
(* ========================================================================= *)

Lemma on_critical_line_compat : forall z1 z2 : CauchyComplex,
  cc_equiv z1 z2 -> on_critical_line z1 -> on_critical_line z2.
Proof.
  intros z1 z2 Heq Hline eps Heps.
  assert (Heps2 : 0 < eps * (1 # 2)) by lra.
  destruct (Heq (eps * (1 # 2)) Heps2) as [N1 HN1].
  destruct (Hline (eps * (1 # 2)) Heps2) as [N2 HN2].
  exists (Nat.max N1 N2). intros n Hn.
  destruct (HN1 n ltac:(lia)) as [Hre _].
  pose proof (HN2 n ltac:(lia)) as Hhalf.
  assert (Hdecomp : tc_re (z2 n) - (1 # 2) ==
                    (tc_re (z1 n) - (1 # 2)) - (tc_re (z1 n) - tc_re (z2 n)))
    by ring.
  rewrite (Qabs_wd _ _ Hdecomp).
  apply Qle_lt_trans with (Qabs (tc_re (z1 n) - (1 # 2)) +
                           Qabs (- (tc_re (z1 n) - tc_re (z2 n)))).
  - apply Qabs_triangle.
  - rewrite Qabs_opp. lra.
Qed.

(** Under a sound and exhaustive height-box zero listing, RH_zeros_of reduces
    to stage-by-stage verification on each finite list zeros_in_box T. *)
Theorem box_on_line_iff_RH_zeros_of :
  forall (is_zero : CauchyComplex -> Prop)
         (zeros_in_box : nat -> list CauchyComplex),
    box_sound_for_zeros is_zero zeros_in_box ->
    box_exhausts_zeros is_zero zeros_in_box ->
    (RH_zeros_of is_zero <->
     (forall (T : nat) (sigma : CauchyComplex),
        In sigma (zeros_in_box T) -> on_critical_line sigma)).
Proof.
  intros is_zero zeros_in_box Hsound Hexh. split.
  - intros Hrh T sigma Hin.
    apply Hrh. exact (Hsound T sigma Hin).
  - intros Hbox rho Hz.
    destruct (Hexh rho Hz) as [T [sigma [Hin Hcc]]].
    apply (on_critical_line_compat sigma rho (cc_equiv_sym _ _ Hcc)).
    exact (Hbox T sigma Hin).
Qed.

(** Equivalence of stage-by-stage box verification with ALL FOUR forms of RH
    (line, Re -> 1/2, Re self-reflection, and mirror reflection s -> 1 - conj s). *)
Theorem box_on_line_iff_RH_four_forms :
  forall (is_zero : CauchyComplex -> Prop)
         (zeros_in_box : nat -> list CauchyComplex),
    box_sound_for_zeros is_zero zeros_in_box ->
    box_exhausts_zeros is_zero zeros_in_box ->
    let box_prop := forall (T : nat) (sigma : CauchyComplex),
                      In sigma (zeros_in_box T) -> on_critical_line sigma in
    (box_prop <-> RH_zeros_of is_zero) /\
    (box_prop <-> RH_process_of is_zero) /\
    (box_prop <-> RH_fixed_of is_zero) /\
    (box_prop <-> RH_mirror_fixed_of is_zero).
Proof.
  intros is_zero zeros_in_box Hsound Hexh box_prop.
  pose proof (box_on_line_iff_RH_zeros_of is_zero zeros_in_box Hsound Hexh) as H0.
  destruct (RH_four_forms_equivalent is_zero) as [H1 [H2 H3]].
  unfold box_prop.
  split; [tauto|].
  split; [tauto|].
  split; [tauto | tauto].
Qed.

(** Connection with DirichletEtaCriticalStrip: for any honest StripEvaluator E,
    every sound box listing automatically excludes all rational real points p/q in (0, 1). *)
Theorem sound_box_excludes_rational_real_axis :
  forall (E : StripEvaluator)
         (zeros_in_box : nat -> list CauchyComplex)
         (T p q : nat),
    (1 <= p)%nat -> (p < q)%nat ->
    box_sound_for_zeros (is_zero_of_eval E) zeros_in_box ->
    ~ In (rat_strip_const p q) (zeros_in_box T).
Proof.
  intros E zeros_in_box T p q Hp Hpq Hsound Hin.
  apply (rational_strip_constant_not_zero E p q Hp Hpq).
  exact (Hsound T (rat_strip_const p q) Hin).
Qed.

(** Capstone summary of ZeroStructureParametric. *)
Theorem zero_structure_parametric_summary :
  (~ ZeroStructure.ZC_Empty_prop) /\
  (forall encode, ZeroStructure.zero_collection encode = zero_collection_of in_strip_cauchy encode) /\
  (forall is_zero encode,
     (forall z1 z2, cc_equiv z1 z2 -> bp_eq (encode z1) (encode z2)) ->
     forall zeros_in_box,
       box_exhausts_zeros is_zero zeros_in_box ->
       is_enumerable (zero_collection_of is_zero encode)) /\
  (forall is_zero zeros_in_box,
     box_sound_for_zeros is_zero zeros_in_box ->
     box_exhausts_zeros is_zero zeros_in_box ->
     (RH_zeros_of is_zero <->
      (forall T sigma, In sigma (zeros_in_box T) -> on_critical_line sigma))) /\
  (forall (E : StripEvaluator) zeros_in_box T p q,
     (1 <= p)%nat -> (p < q)%nat ->
     box_sound_for_zeros (is_zero_of_eval E) zeros_in_box ->
     ~ In (rat_strip_const p q) (zeros_in_box T)).
Proof.
  split; [exact ZC_Empty_prop_false|].
  split; [exact zero_collection_is_strip_instance|].
  split; [exact box_certified_zeros_enumerable|].
  split; [exact box_on_line_iff_RH_zeros_of|].
  exact sound_box_excludes_rational_real_axis.
Qed.
