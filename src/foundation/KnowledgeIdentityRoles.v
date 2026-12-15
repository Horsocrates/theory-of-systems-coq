(** * KnowledgeIdentityRoles.v — Identity Through Change: Characteristics as Roles (ToS System)

    Formalizes the adjudicated identity thread (working journal TZh-1..TZh-4,
    2026-07-21, Knigi/Logika/00): characteristics of A read as ROLES of the
    system A — critical characteristic = necessary role (must be filled while
    A exists), additional = permitted role (filling contingent), form =
    ELEMENT occupying the role; the modal square realized on role statuses;
    the empty cell (a critical characteristic mutable in its essence) as an
    impossible construction — with a necessary role changed there stands
    not-A taken for A (the author's word of 29.11.2026); the four aspects of
    identity (Ship of Theseus, AR vol. 2 ch. 11) as four criteria over one
    record — the Hobbes table computed from its fields, two of them flags
    written by hand; the ship in time: planks flow, shape and flags stand.

    Elements: fillings (element per role — the form); ships (substrate with
              planks, shape, history, recognition); moments of time.
    Roles:    role statuses of a constitution (necessary / permitted /
              forbidden); four identity criteria (material / structural /
              functional / conceptual); modal layers on role statuses.
    Rules:    well-manifestedness (necessary filled, forbidden empty);
              same A = same constitution; essence always manifest while A
              exists; potential status only for permitted roles; with another
              status of a necessary role — not the same A (not-A taken for A);
              verdict of "the same?" depends on the criterion — the question
              is incomplete until the criterion is named.
    Status:   all proved; self-contained (no ToS imports); what the formulas hold: the closing note.
    STATUS: 26 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: July 2026
*)

From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.

(* ================================================================ *)
(** ** 1. Constitution: characteristics as roles                     *)
(* ================================================================ *)

Inductive RoleStatus : Type := RNecessary | RPermitted | RForbidden.

(** The constitution of A: which role carries which status. This is
    the criterion — what makes A = A. *)
Definition Constitution : Type := nat -> RoleStatus.

(** A manifestation: which element (the FORM) occupies which role. *)
Definition Filling : Type := nat -> option nat.

(** Well-manifested A: every necessary role is filled; no forbidden
    role is filled. Permitted roles are free either way. *)
Definition well_manifested (c : Constitution) (f : Filling) : Prop :=
  forall r, (c r = RNecessary -> exists e, f r = Some e)
         /\ (c r = RForbidden  -> f r = None).

(** Same A = same constitution (identity of the criterion). *)
Definition same_A (c1 c2 : Constitution) : Prop := forall r, c1 r = c2 r.

Lemma same_A_refl : forall c, same_A c c.
Proof. intros c r. reflexivity. Qed.

(** The essence is always manifest while A exists (TZh-V3): the first
    half of the definition well_manifested, read back for one role. *)
Theorem essence_always_manifest : forall c f r,
  well_manifested c f -> c r = RNecessary -> exists e, f r = Some e.
Proof. intros c f r W H. destruct (W r) as [Hn _]. exact (Hn H). Qed.

(* ---------------- a concrete A: the "human" example ---------------- *)

(** Role 0 — necessary (what lets A exist); role 1 — permitted
    (a limb: may be present or absent); the rest — forbidden. *)
Definition human_c : Constitution :=
  fun r => match r with
           | 0 => RNecessary
           | 1 => RPermitted
           | _ => RForbidden
           end.

Definition f_full : Filling :=
  fun r => match r with 0 => Some 10 | 1 => Some 20 | _ => None end.

Definition f_sparse : Filling :=
  fun r => match r with 0 => Some 11 | _ => None end.

Lemma human_full_wm : well_manifested human_c f_full.
Proof.
  intros r. split; intros H.
  - destruct r as [|[|r']]; simpl in H;
      [exists 10; reflexivity | discriminate | discriminate].
  - destruct r as [|[|r']]; simpl in H;
      [discriminate | discriminate | reflexivity].
Qed.

Lemma human_sparse_wm : well_manifested human_c f_sparse.
Proof.
  intros r. split; intros H.
  - destruct r as [|[|r']]; simpl in H;
      [exists 11; reflexivity | discriminate | discriminate].
  - destruct r as [|[|r']]; simpl in H;
      [discriminate | discriminate | reflexivity].
Qed.

(** A permitted role may stand empty — the additional characteristic
    in the unmanifested status ("may be, but is not"). *)
Theorem permitted_may_be_empty :
  well_manifested human_c f_sparse /\
  human_c 1 = RPermitted /\ f_sparse 1 = None.
Proof. split; [apply human_sparse_wm | split; reflexivity]. Qed.

(** The same permitted role may be filled — manifestation differs,
    A stays A. *)
Theorem permitted_may_be_filled :
  well_manifested human_c f_full /\
  human_c 1 = RPermitted /\ f_full 1 = Some 20.
Proof. split; [apply human_full_wm | split; reflexivity]. Qed.

(** A1 -> A2: elements change (10 -> 11), the permitted role empties; both
    fillings manifest ONE constitution (the same_A conjunct is reflexivity). *)
Theorem manifestation_varies_identity_stands :
  same_A human_c human_c /\
  f_full 0 = Some 10 /\ f_sparse 0 = Some 11 /\
  well_manifested human_c f_full /\ well_manifested human_c f_sparse.
Proof.
  split; [apply same_A_refl | split; [reflexivity | split;
    [reflexivity | split; [apply human_full_wm | apply human_sparse_wm]]]].
Qed.

(* ---------------- the empty cell ---------------- *)

(** "The same A with role 0 no longer necessary" — a different
    constitution. *)
Definition other_c : Constitution :=
  fun r => match r with
           | 0 => RPermitted
           | 1 => RPermitted
           | _ => RForbidden
           end.

Theorem change_necessary_is_not_A : ~ same_A human_c other_c.
Proof. intros H. specialize (H 0). simpl in H. discriminate. Qed.

(** The empty cell in general (TZh-V2): a critical characteristic mutable
    in its essence is impossible — with another status of a necessary role
    the constitution is not the same A: not-A taken for A, never A altered. *)
Theorem critical_mutable_impossible : forall c1 c2 r,
  c1 r = RNecessary -> c2 r <> RNecessary -> ~ same_A c1 c2.
Proof.
  intros c1 c2 r H1 H2 Hs. apply H2. rewrite <- (Hs r). exact H1.
Qed.

(* ================================================================ *)
(** ** 2. The modal square on role statuses (TZh-V7)                 *)
(* ================================================================ *)

Inductive Layer : Type := LNecessary | LActual | LPotential | LImpossible.

Definition layer_of (s : RoleStatus) (fill : option nat) : Layer :=
  match s, fill with
  | RNecessary, _      => LNecessary
  | RPermitted, Some _ => LActual
  | RPermitted, None   => LPotential
  | RForbidden, _      => LImpossible
  end.

(** The four rows of the table layer_of, read back (on one constitution: section 5). *)
Theorem square_covered :
  layer_of RNecessary (Some 0) = LNecessary /\
  layer_of RPermitted (Some 0) = LActual /\
  layer_of RPermitted None     = LPotential /\
  layer_of RForbidden None     = LImpossible.
Proof. repeat split; reflexivity. Qed.

(** A forbidden role is never manifest: the second half of well_manifested, read back. *)
Theorem forbidden_never_manifest : forall c f r,
  well_manifested c f -> c r = RForbidden -> f r = None.
Proof. intros c f r W H. destruct (W r) as [_ Hf]. exact (Hf H). Qed.

(** The necessary status gives the necessary layer whatever the filling (a row of layer_of). *)
Theorem essence_layer_stable : forall fill,
  layer_of RNecessary fill = LNecessary.
Proof. intros [e|]; reflexivity. Qed.

(* ================================================================ *)
(** ** 3. Four aspects over one substrate: the Hobbes table          *)
(* ================================================================ *)

Fixpoint list_nat_eqb (a b : list nat) : bool :=
  match a, b with
  | [], [] => true
  | x :: xs, y :: ys => Nat.eqb x y && list_nat_eqb xs ys
  | _, _ => false
  end.

Record Ship : Type := mkShip {
  planks     : list nat;  (** material: the elements *)
  shape      : nat;       (** structural: the organization *)
  continuous : bool;      (** functional: unbroken history of role-filling *)
  recognized : bool       (** conceptual: status granted by witnesses *)
}.

Definition material_same   (a b : Ship) : bool := list_nat_eqb (planks a) (planks b).
Definition structural_same (a b : Ship) : bool := Nat.eqb (shape a) (shape b).
Definition functional_same (a b : Ship) : bool := Bool.eqb (continuous a) (continuous b).
Definition conceptual_same (a b : Ship) : bool := Bool.eqb (recognized a) (recognized b).

Definition original   : Ship := mkShip [1; 2; 3] 0 true  true.
Definition maintained : Ship := mkShip [4; 5; 6] 0 true  true.
Definition rebuilt    : Ship := mkShip [1; 2; 3] 0 false false.

(** The Hobbes table, computed from the fields of three records (the flags
    continuous and recognized are written by hand): the maintained ship is
    the same functionally and conceptually, the rebuilt one — materially;
    both structurally. Different answers to different questions. *)
Theorem hobbes_table :
  material_same   original maintained = false /\
  material_same   original rebuilt    = true  /\
  structural_same original maintained = true  /\
  structural_same original rebuilt    = true  /\
  functional_same original maintained = true  /\
  functional_same original rebuilt    = false /\
  conceptual_same original maintained = true  /\
  conceptual_same original rebuilt    = false.
Proof. repeat split; reflexivity. Qed.

(** "The same?" is incomplete until the criterion is named: the
    verdict on one and the same pair depends on the criterion. *)
Theorem verdict_depends_on_criterion :
  material_same original rebuilt <> functional_same original rebuilt.
Proof. intros H. discriminate H. Qed.

(* ---------------- identity as process ---------------- *)

(** The maintained ship through time: the planks flow; the shape and the
    flags are constants of ship_at and stand at every t. The reading of the
    text: the identity of a process is held by its rule, not by its states. *)
Definition ship_at (t : nat) : Ship :=
  mkShip [t + 1; t + 2; t + 3] 0 true true.

Theorem process_identity : forall t,
  structural_same (ship_at t) (ship_at 0) = true /\
  functional_same (ship_at t) (ship_at 0) = true.
Proof. intros t. split; reflexivity. Qed.

Theorem elements_flow : material_same (ship_at 1) (ship_at 0) = false.
Proof. reflexivity. Qed.

(* ================================================================ *)
(** ** 4. Registry entry: change of essence passed off as alteration *)
(* ================================================================ *)

(** "The same A, just changed in its essence" — the substitution: with a
    different criterion there stands not-A taken for A; there is a role
    where the constitutions disagree, and same_A fails. *)
Theorem essence_change_is_not_A :
  ~ same_A human_c other_c /\ (exists r, human_c r <> other_c r).
Proof.
  split; [exact change_necessary_is_not_A |].
  exists 0. simpl. discriminate.
Qed.

(* ================================================================ *)
(** ** 5. What the words promise, as formulas (added 08.12.2026)     *)
(* ================================================================ *)

(** Replace the filling of one role. *)
Definition set_fill (f : Filling) (r : nat) (x : option nat) : Filling :=
  fun r' => if Nat.eqb r' r then x else f r'.

Lemma set_fill_same : forall f r x, set_fill f r x r = x.
Proof. intros f r x. unfold set_fill. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma set_fill_other : forall f r x r', r' <> r -> set_fill f r x r' = f r'.
Proof.
  intros f r x r' H. unfold set_fill.
  destruct (Nat.eqb r' r) eqn:E; [apply Nat.eqb_eq in E; contradiction | reflexivity].
Qed.

(** The form may change in every filled role: another element in the
    same role leaves A well-manifested. *)
Theorem refilling_keeps_manifestation : forall c f r e e',
  well_manifested c f -> f r = Some e ->
  well_manifested c (set_fill f r (Some e')).
Proof.
  intros c f r e e' W Hf r'. destruct (Nat.eq_dec r' r) as [-> | Hne].
  - rewrite set_fill_same. split.
    + intros _. exists e'. reflexivity.
    + intros Hc. destruct (W r) as [_ Hforb]. rewrite (Hforb Hc) in Hf. discriminate.
  - rewrite (set_fill_other f r (Some e') r' Hne). exact (W r').
Qed.

(** A permitted role may be emptied: A stays well-manifested. *)
Theorem emptying_permitted_keeps_manifestation : forall c f r,
  well_manifested c f -> c r = RPermitted ->
  well_manifested c (set_fill f r None).
Proof.
  intros c f r W Hp r'. destruct (Nat.eq_dec r' r) as [-> | Hne].
  - rewrite set_fill_same. split.
    + intros Hc. rewrite Hp in Hc. discriminate.
    + intros _. reflexivity.
  - rewrite (set_fill_other f r None r' Hne). exact (W r').
Qed.

(** A necessary role may not: with a necessary role emptied the filling
    is not a manifestation of A. *)
Theorem emptying_necessary_breaks_manifestation : forall c f r,
  c r = RNecessary -> ~ well_manifested c (set_fill f r None).
Proof.
  intros c f r Hn W. destruct (W r) as [Hnec _].
  destruct (Hnec Hn) as [e He]. rewrite set_fill_same in He. discriminate.
Qed.

(** same_A compares the status of EVERY role: a constitution with another
    status of any role is not the same A. *)
Theorem status_change_is_not_same_A : forall c1 c2 r,
  c1 r <> c2 r -> ~ same_A c1 c2.
Proof. intros c1 c2 r H Hs. exact (H (Hs r)). Qed.

(** One constitution, two different manifestations. *)
Theorem one_constitution_two_manifestations :
  well_manifested human_c f_full /\ well_manifested human_c f_sparse /\
  (exists r, f_full r <> f_sparse r).
Proof.
  split; [apply human_full_wm | split; [apply human_sparse_wm |]].
  exists 0. simpl. discriminate.
Qed.

(** The four layers on ONE constitution (human_c), over its two
    manifestations. *)
Theorem square_on_one_constitution :
  layer_of (human_c 0) (f_full 0)   = LNecessary /\
  layer_of (human_c 1) (f_full 1)   = LActual /\
  layer_of (human_c 1) (f_sparse 1) = LPotential /\
  layer_of (human_c 2) (f_full 2)   = LImpossible.
Proof. split; [| split; [| split]]; reflexivity. Qed.

(** The potential layer occurs only on a permitted role that stands empty. *)
Theorem potential_only_for_permitted :
  forall (c : Constitution) (f : Filling) (r : nat),
  layer_of (c r) (f r) = LPotential -> c r = RPermitted /\ f r = None.
Proof.
  intros c f r H. destruct (c r); destruct (f r); simpl in H;
    try discriminate. split; reflexivity.
Qed.

(* ================================================================ *)
(** ** CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD             *)
(* ================================================================ *)

(** 1. THE MODEL. A constitution gives every role a status (necessary /
       permitted / forbidden); a filling puts an element or nothing into
       every role; well_manifested is DEFINED as: necessary roles filled,
       forbidden roles empty. same_A compares two constitutions role by
       role and takes no fillings.

    2. READ BACK FROM THE DEFINITIONS. essence_always_manifest and
       forbidden_never_manifest are the two halves of well_manifested;
       square_covered and essence_layer_stable are rows of the table
       layer_of; same_A_refl is reflexivity of the role-by-role equality.

    3. NOT THE SAME A. critical_mutable_impossible,
       change_necessary_is_not_A and essence_change_is_not_A (its
       first conjunct repeats the previous one) state ~ same_A: a
       constitution with another status of a necessary role is not the
       same A. The words of the text: there stands not-A taken for A (the
       author's word of 29.11.2026; the formula of 21.07.2026 read
       "another A"; two theorem names kept it until 2026-12-15 and now end
       in _is_not_A).
       The formula holds for a role of any status
       (status_change_is_not_same_A): same_A compares every role.

    4. WHAT SINGLES OUT THE NECESSARY ROLE is manifestation: emptying a
       permitted role keeps well_manifested, emptying a necessary role
       breaks it (emptying_permitted_keeps_manifestation,
       emptying_necessary_breaks_manifestation); another element in a
       filled role of any status keeps it (refilling_keeps_manifestation).
       One constitution has different manifestations
       (one_constitution_two_manifestations); the four layers stand on the
       one constitution human_c (square_on_one_constitution); the potential
       layer occurs only on a permitted role that stands empty
       (potential_only_for_permitted).

    5. THE SHIP. hobbes_table, verdict_depends_on_criterion, process_identity
       and elements_flow are computed from the fields of the record Ship;
       continuous and recognized are flags written by hand for the three
       ships. The record Ship is not connected with Constitution / same_A:
       that the four criteria are four constitutions over one substrate is
       the reading of the text.

    PRICE (Print Assumptions): every statement of the file is closed (no axioms). *)
