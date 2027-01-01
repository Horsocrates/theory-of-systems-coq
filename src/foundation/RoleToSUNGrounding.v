(** * RoleToSUNGrounding.v — two roles, rational amplitudes: potential and poles (the way to SU(N): the text).
       Superposition is POTENTIALITY (role-limit), NOT an actual contradiction of L2.  The residual
       quantum content relocates to INTERFERENCE (signed weight).  What is proved: the closing note.
    Elements: RoleState (amplitude pair over 2 roles); dist_form (distinguishability); the transforms
    Roles:    actualized pole = Element; superposition = the potential mode (role-limit); measurement
              = actualization (one pole, L4_witness-like)
    Rules:    swap, rotations and the sign flip preserve dist_form; L2 holds on the ACTUALIZED level;
              superposition = potential, not "both"; interference = signed weights cancel
    STATUS:   31 Qed, 0 Admitted, 0 axioms
    Author:   Horsocrates | Date: June 2026

    THE CORRECTION (potentiality nuance).  An amplitude pair (α,β) is NOT "actually both poles" —
    that would be positive ∧ negative = ¬L2, and was a category error (treating the potential as
    actual).  By the ToS ontology (Element = actual / role-limit = potential; P4 = Finite Actuality),
    a superposition is the POTENTIAL to actualize + OR −: it has actualized NEITHER pole.  L2
    (Law_of_NonContradiction, ~(positive ∧ negative)) governs ACTUALIZED distinctions and is
    PRESERVED — no state is both actualized-positive and actualized-negative (L2_holds_on_actualized).
    Measurement actualizes exactly one pole (resolution_actualizes), and L2 holds for the outcome.

    CONSEQUENCE.  Linearity/superposition is NOT an anti-L2 posit — it is POTENTIALITY, a mode the
    framework ALREADY has (role-limit).  The genuine quantum addition is narrower: INTERFERENCE — the
    potential is weighted by SIGNED/COMPLEX amplitudes that can CANCEL (1 + (−1) = 0,
    interference_cancels), which classical potential (probabilities ≥ 0) cannot (classical_no_cancel).
    The amplitudes of this file are rational and signed; complex amplitudes (the Z_4 Element i, the
    phase) are the reading of the text.  Among the weights |a|^p + |b|^p with a natural p >= 1 the
    rotations preserve only p = 2 (rotation_invariant_exponent_is_two); the invariance is an input.

    LEDGER (the table `status` is written by hand; what is proved for each row):
      Unitarity   — swap, every rotation and the sign flip preserve dist_form (swap_/rot_/phase_
                    preserves_dist).  That a symmetry has to preserve it is the reading of the text.
      SpecialDet  — a matrix that preserves dist_form has det·det = 1 (form_preserving_det_square);
                    both signs occur: rotations +1, swap −1.  Here det = 1 is a further selection.
      BornWeight  — for a natural p >= 1 the weight |a|^p + |b|^p is preserved by every rotation
                    exactly when p = 2 (rotation_invariant_exponent_is_two).  That the weight has to
                    be rotation-invariant is an input (BornRuleDescent (removed on 2027-01-01): NormChoice = PositedInput).
      Continuity  — ROLE-LIMIT in the text; this file has no formula about closure or continuity.
      Linearity   — ROLE-LIMIT (POTENTIALITY — the potential mode of distinction) — NOT a posit.
    Net: the file has two roles and rational amplitudes: the rational rotations of the plane, the
    swap and the sign flip.  N roles, complex amplitudes, the weight as a probability and the group
    SU(N) are the horizon.  The earlier "superposition = relaxed L2" reading is withdrawn.

    ============ E/R/R разбор (CORRECTED) ============
      Elements : амплитудные пары; актуализованные полюса (Element); форма различимости dist_form.
      Roles    : суперпозиция = ПОТЕНЦИАЛ (role-limit), не актуальное «оба»; измерение = актуализация (один полюс).
      Rules    : L2 держится на АКТУАЛИЗОВАННОМ уровне (L2_holds_on_actualized); суперпозиция — ни один полюс
                 не актуализован (superposition_is_potential_not_both); интерференция = знаковые веса сокращаются.
      ДИАГНОСТИКА (P4+L4): прошлое «суперпозиция = ¬L2» — категориальная ошибка (потенциал как актуальное).
      Верно: суперпозиция = потенциальность = role-limit (теория это УЖЕ имеет). Анти-L2-постулата НЕТ. Квантовое
      содержание — интерференция знаковых весов. Показатель 2: при натуральном p >= 1 вес |a|^p + |b|^p
      сохраняется всеми вращениями ровно при p = 2 (rotation_invariant_exponent_is_two); инвариантность веса
      при вращениях — вход (BornRuleDescent). SU(N) — горизонт. Уровень: `синтез+наблюдение`. *)

From Stdlib Require Import QArith Qabs Lqa.

Open Scope Q_scope.

(* ================================================================== *)
(*  ROLE STATES over 2 roles (+ and −) — amplitude pairs              *)
(* ================================================================== *)

Definition RoleState := (Q * Q)%type.
Definition amp_plus  (s : RoleState) : Q := fst s.
Definition amp_minus (s : RoleState) : Q := snd s.

(** A nonzero amplitude = the POTENTIAL for that pole (not its actualization). *)
Definition has_pos_amp (s : RoleState) : Prop := ~ (amp_plus s == 0).
Definition has_neg_amp (s : RoleState) : Prop := ~ (amp_minus s == 0).

(** ACTUALIZED poles (Elements): exactly one pole present, the other absent. *)
Definition actual_positive (s : RoleState) : Prop := has_pos_amp s /\ amp_minus s == 0.
Definition actual_negative (s : RoleState) : Prop := amp_plus s == 0 /\ has_neg_amp s.

(** POTENTIAL (role-limit): both amplitudes present — NEITHER pole actualized. *)
Definition in_potential (s : RoleState) : Prop := has_pos_amp s /\ has_neg_amp s.

(* ================================================================== *)
(*  L2 IS PRESERVED; superposition is POTENTIAL, not "both"           *)
(* ================================================================== *)

(** ★ L2 (non-contradiction) HOLDS on the actualized level: no state is both actualized-positive and
    actualized-negative.  Superposition does NOT violate it. *)
Theorem L2_holds_on_actualized :
  forall s, ~ (actual_positive s /\ actual_negative s).
Proof.
  intros s [[_ Hmin] [_ Hneg]]. exact (Hneg Hmin).
Qed.

(** ★ THE CORRECTION: a superposition has actualized NEITHER pole — it is the POTENTIAL for either,
    not the actual conjunction "positive ∧ negative".  (This withdraws the old ¬L2 reading.) *)
Theorem superposition_is_potential_not_both :
  forall s, in_potential s -> ~ actual_positive s /\ ~ actual_negative s.
Proof.
  intros s [Hp Hn]. split.
  - intros [_ Hmin]. exact (Hn Hmin).
  - intros [Hpl _]. exact (Hp Hpl).
Qed.

(** The concrete superposition |+⟩+|−⟩ is in POTENTIAL (a potential for either pole). *)
Definition superposed : RoleState := (1, 1).

Theorem superposed_is_potential : in_potential superposed.
Proof.
  unfold in_potential, has_pos_amp, has_neg_amp, superposed, amp_plus, amp_minus; simpl.
  split; intro H; lra.
Qed.

(** Measurement = actualization: resolve the potential to the + pole — a definite Element, no longer
    in potential.  (The L4_witness-like step; the outcome obeys L2.) *)
Definition resolve_plus (s : RoleState) : RoleState := (amp_plus s, 0).

Theorem resolution_actualizes :
  forall s, has_pos_amp s -> actual_positive (resolve_plus s) /\ ~ in_potential (resolve_plus s).
Proof.
  intros s Hp. split.
  - unfold actual_positive, has_pos_amp, resolve_plus, amp_plus, amp_minus; simpl.
    split; [exact Hp | reflexivity].
  - unfold in_potential, has_neg_amp, resolve_plus, amp_minus; simpl.
    intros [_ Hn]. apply Hn. reflexivity.
Qed.

(* ================================================================== *)
(*  DERIVED: unitarity = preservation of distinguishability           *)
(* ================================================================== *)

(** The distinguishability form: the inner product whose value IS "how distinct the roles are". *)
Definition dist_form (s : RoleState) : Q :=
  amp_plus s * amp_plus s + amp_minus s * amp_minus s.

Definition apply2 (m : (Q*Q)*(Q*Q)) (s : RoleState) : RoleState :=
  (fst (fst m) * amp_plus s + snd (fst m) * amp_minus s,
   fst (snd m) * amp_plus s + snd (snd m) * amp_minus s).

(** The DISCRETE relabel symmetry S_2 (swap the two roles). *)
Definition swap : (Q*Q)*(Q*Q) := ((0,1),(1,0)).

Theorem swap_preserves_dist : forall s, dist_form (apply2 swap s) == dist_form s.
Proof.
  intros [x y]. unfold dist_form, apply2, swap, amp_plus, amp_minus; simpl. ring.
Qed.

(** A rotation with c²+s²=1 — the continuous closure (its rational points are Elements). *)
Definition rot (c sn : Q) : (Q*Q)*(Q*Q) := ((c, -sn),(sn, c)).

(** ★ Every rotation (c·c + s·s = 1) preserves the distinguishability form. *)
Theorem rot_preserves_dist : forall c sn x y,
  c*c + sn*sn == 1 ->
  dist_form (apply2 (rot c sn) (x, y)) == dist_form (x, y).
Proof.
  intros c sn x y Hcs.
  unfold dist_form, apply2, rot, amp_plus, amp_minus; simpl.
  transitivity ((c*c + sn*sn) * (x*x + y*y)).
  - ring.
  - rewrite Hcs. ring.
Qed.

(** ★ The formula below is the inequality 1 < |3/5| + |4/5|.  The rotation rot (3/5) (4/5) takes the
    pole (1, 0) to (3/5, 4/5): the sum of the absolute values grows from 1 to 7/5.  That for a natural
    p >= 1 only the exponent 2 is preserved by every rotation: rotation_invariant_exponent_is_two
    (end of the file).  Cf. BornRuleDescent.square_preserved (removed on 2027-01-01) / only_square_conserved. *)
Lemma one_norm_broken_by_rotation : 1 < Qabs (3#5) + Qabs (4#5).
Proof. vm_compute. reflexivity. Qed.

(** ★ The sign flip of both amplitudes (the global phase −1) preserves the distinguishability form. *)
Definition global_phase : (Q*Q)*(Q*Q) := ((-1,0),(0,-1)).

Theorem phase_preserves_dist : forall s, dist_form (apply2 global_phase s) == dist_form s.
Proof.
  intros [x y]. unfold dist_form, apply2, global_phase, amp_plus, amp_minus; simpl. ring.
Qed.

(* ================================================================== *)
(*  THE QUANTUM CONTENT, RELOCATED: interference (signed weights)     *)
(* ================================================================== *)

(** ★ INTERFERENCE: signed amplitudes can CANCEL (the formula: two nonzero rationals with zero sum). *)
Theorem interference_cancels :
  exists a b : Q, ~ (a == 0) /\ ~ (b == 0) /\ a + b == 0.
Proof.
  exists 1, (-(1)). split; [intro H; lra | split; [intro H; lra | lra]].
Qed.

(** ★ CLASSICAL potential (probabilities ≥ 0) CANNOT cancel — the contrast that makes interference
    the genuine quantum addition (beyond bare potentiality). *)
Theorem classical_no_cancel :
  forall p q : Q, 0 <= p -> 0 <= q -> p + q == 0 -> p == 0 /\ q == 0.
Proof. intros p q Hp Hq Hsum. split; lra. Qed.

(* ================================================================== *)
(*  THE LEDGER: a table of five requirements, written by hand         *)
(* ================================================================== *)

Inductive SUNRequirement :=
  | Linearity | Unitarity | SpecialDet | Continuity | BornWeight.

Inductive ToSStatus := Derived | RoleLimit | Posit.

Definition status (r : SUNRequirement) : ToSStatus :=
  match r with
  | Unitarity  => Derived     (* preserve distinguishability *)
  | SpecialDet => Derived     (* the reading of the text; proved here: det·det = 1, both signs occur *)
  | BornWeight => Derived     (* for a natural p >= 1 only p = 2 is rotation-invariant
                                 (rotation_invariant_exponent_is_two); the invariance is an input *)
  | Continuity => RoleLimit   (* the reading of the text: closure of the rational rotations (P4) *)
  | Linearity  => RoleLimit   (* POTENTIALITY — NOT a posit, NOT ¬L2 *)
  end.

(** ★ THE CORRECTION, as a row of the table (true by the definition of status): Linearity = RoleLimit. *)
Theorem linearity_is_potentiality_not_posit : status Linearity = RoleLimit.
Proof. reflexivity. Qed.

(** ★ No row of the table carries the label Posit (the table is written by hand: this reads the table).
    The statements about the model are L2_holds_on_actualized and superposition_is_potential_not_both:
    a superposition is not "both poles", so the ¬L2 reading is gone. *)
Theorem no_antilaw_posit : forall r, status r <> Posit.
Proof. intros r; destruct r; simpl; discriminate. Qed.

(** ★ THE BORN WEIGHT, what this theorem holds: every rotation preserves the square form
    (rot_preserves_dist); 1 < 3/5 + 4/5; the row BornWeight carries the label Derived.  That only
    p = 2 is rotation-invariant: rotation_invariant_exponent_is_two (end of the file).  The single
    remaining INPUT is "why interference / the 2-norm symmetry" = being on the role-limit (continuous)
    side of the Element/role-limit boundary (the theory's foundation, the ≥1 footing — NOT a new
    posit; cf. BornRuleDescent (removed on 2027-01-01): NormChoice = PositedInput). *)
Theorem born_exponent_is_derived :
  (forall c sn x y, c*c + sn*sn == 1 ->
     dist_form (apply2 (rot c sn) (x, y)) == dist_form (x, y))
  /\ 1 < Qabs (3#5) + Qabs (4#5)
  /\ status BornWeight = Derived.
Proof.
  split; [ exact rot_preserves_dist | ].
  split; [ exact one_norm_broken_by_rotation | reflexivity ].
Qed.

(* ================================================================== *)
(*  SYNTHESIS                                                          *)
(* ================================================================== *)

(** The corrected attempt, as the conjunction below holds it:
      L2 is PRESERVED on the actualized level (L2_holds_on_actualized);
      superposition is POTENTIAL, not "both" (superposition_is_potential_not_both) — withdraws ¬L2;
      PROVED: swap and the sign flip preserve the distinguishability form;
      the quantum content is INTERFERENCE (signed weights cancel; classical can't);
      two readings of the hand-written table: Linearity = RoleLimit, no row carries Posit.
    The Born weight, the determinant and the way to SU(N): the closing note says what is proved,
    what is an input and what is the horizon. *)
Theorem role_to_SUN_attempt :
  (forall s, ~ (actual_positive s /\ actual_negative s))
  /\ (forall s, in_potential s -> ~ actual_positive s /\ ~ actual_negative s)
  /\ (forall s, dist_form (apply2 swap s) == dist_form s)
  /\ (forall s, dist_form (apply2 global_phase s) == dist_form s)
  /\ (exists a b : Q, ~ (a == 0) /\ ~ (b == 0) /\ a + b == 0)
  /\ (forall p q : Q, 0 <= p -> 0 <= q -> p + q == 0 -> p == 0 /\ q == 0)
  /\ (status Linearity = RoleLimit /\ forall r, status r <> Posit).
Proof.
  split; [exact L2_holds_on_actualized|].
  split; [exact superposition_is_potential_not_both|].
  split; [exact swap_preserves_dist|].
  split; [exact phase_preserves_dist|].
  split; [exact interference_cancels|].
  split; [exact classical_no_cancel|].
  split; [exact linearity_is_potentiality_not_posit | exact no_antilaw_posit].
Qed.

(* ================================================================== *)
(*  WHAT THE WORDS PROMISE, AS FORMULAS (added 08.12.2026)             *)
(* ================================================================== *)

(** --- 1. The exponent 2 among the natural exponents --- *)

Fixpoint qpow (q : Q) (n : nat) : Q :=
  match n with
  | O => 1
  | S k => q * qpow q k
  end.

(** The weight with exponent p of the amplitude pair (a, b): |a|^p + |b|^p. *)
Definition pow_weight (p : nat) (s : RoleState) : Q :=
  qpow (Qabs (amp_plus s)) p + qpow (Qabs (amp_minus s)) p.

Lemma qpow_comp : forall (a b : Q) (n : nat), a == b -> qpow a n == qpow b n.
Proof.
  intros a b n Hab. induction n as [|n IH]; cbn [qpow].
  - reflexivity.
  - apply Qmult_comp; assumption.
Qed.

Lemma qpow_pos : forall (q : Q) (n : nat), 0 < q -> 0 < qpow q n.
Proof.
  intros q n Hq. induction n as [|n IH]; cbn [qpow].
  - reflexivity.
  - apply Qmult_lt_0_compat; assumption.
Qed.

(** With the exponent 2 the weight is the distinguishability form. *)
Lemma pow_weight_two : forall s, pow_weight 2 s == dist_form s.
Proof.
  assert (Hsq : forall z : Q, Qabs z * (Qabs z * 1) == z * z).
  { intro z. apply Qabs_case; intros _; ring. }
  intros [x y]. unfold pow_weight, dist_form, amp_plus, amp_minus. cbn [fst snd qpow].
  rewrite (Hsq x), (Hsq y). reflexivity.
Qed.

(** Every rotation preserves the weight with the exponent 2. *)
Theorem square_weight_preserved : forall c sn x y,
  c*c + sn*sn == 1 ->
  pow_weight 2 (apply2 (rot c sn) (x, y)) == pow_weight 2 (x, y).
Proof.
  intros c sn x y H. rewrite !pow_weight_two. apply rot_preserves_dist. exact H.
Qed.

(** The rotation rot (3/5) (4/5) takes the pole (1, 0) to (3/5, 4/5). *)
Lemma pow_weight_rotated_pole : forall p : nat,
  pow_weight p (apply2 (rot (3#5) (4#5)) (1, 0)) == qpow (3#5) p + qpow (4#5) p.
Proof.
  intro p. unfold pow_weight.
  apply Qplus_comp; apply qpow_comp; vm_compute; reflexivity.
Qed.

Lemma pow_weight_pole : forall p : nat, (1 <= p)%nat -> pow_weight p (1, 0) == 1.
Proof.
  intros p Hp. destruct p as [|p]; [inversion Hp|].
  change (pow_weight (S p) (1, 0)) with (1 * qpow 1 p + 0 * qpow 0 p).
  assert (H1 : qpow 1 p == 1).
  { clear Hp. induction p as [|p IH]; cbn [qpow]; [reflexivity | rewrite IH; ring]. }
  rewrite H1. ring.
Qed.

(** (3/5)^p + (4/5)^p strictly decreases in p. *)
Lemma rotated_pole_weight_decreases : forall p : nat,
  qpow (3#5) (S p) + qpow (4#5) (S p) < qpow (3#5) p + qpow (4#5) p.
Proof.
  intro p. cbn [qpow].
  assert (Ha : 0 < qpow (3#5) p) by (apply qpow_pos; reflexivity).
  assert (Hb : 0 < qpow (4#5) p) by (apply qpow_pos; reflexivity).
  set (a := qpow (3#5) p) in *. set (b := qpow (4#5) p) in *.
  lra.
Qed.

Lemma rotated_pole_weight_below_one : forall p : nat,
  qpow (3#5) (S (S (S p))) + qpow (4#5) (S (S (S p))) < 1.
Proof.
  induction p as [|p IH].
  - vm_compute. reflexivity.
  - eapply Qlt_trans; [apply rotated_pole_weight_decreases | exact IH].
Qed.

(** ★ The witness: for a natural exponent p >= 1 the rotation rot (3/5) (4/5) preserves the weight
    of the pole (1, 0) exactly when p = 2 (7/5 for p = 1, 1 for p = 2, less than 1 from p = 3 on). *)
Theorem only_exponent_two_preserved :
  forall p : nat, (1 <= p)%nat ->
    (pow_weight p (apply2 (rot (3#5) (4#5)) (1, 0)) == pow_weight p (1, 0) <-> p = 2%nat).
Proof.
  intros p Hp.
  rewrite pow_weight_rotated_pole, (pow_weight_pole p Hp).
  destruct p as [|[|[|p]]].
  - inversion Hp.
  - split; intro H; [vm_compute in H|]; discriminate.
  - split; [reflexivity | intros _; vm_compute; reflexivity].
  - split; [|intro H; discriminate].
    intro H. exfalso. pose proof (rotated_pole_weight_below_one p) as Hlt.
    rewrite H in Hlt. exact (Qlt_irrefl 1 Hlt).
Qed.

(** ★ THE EXPONENT: for a natural p >= 1 the weight |a|^p + |b|^p is preserved by every rotation
    exactly when p = 2.  (For p = 0 the weight is the constant 2.  Exponents that are not natural
    numbers are outside this statement.) *)
Theorem rotation_invariant_exponent_is_two :
  forall p : nat, (1 <= p)%nat ->
    ((forall c sn x y, c*c + sn*sn == 1 ->
        pow_weight p (apply2 (rot c sn) (x, y)) == pow_weight p (x, y)) <-> p = 2%nat).
Proof.
  intros p Hp. split.
  - intro H. apply (only_exponent_two_preserved p Hp). apply H. vm_compute. reflexivity.
  - intro H. rewrite H. exact square_weight_preserved.
Qed.

(** --- 2. The determinant --- *)

Definition det2 (m : (Q*Q)*(Q*Q)) : Q :=
  fst (fst m) * snd (snd m) - snd (fst m) * fst (snd m).

(** ★ A matrix that preserves the distinguishability form on every state has det·det = 1. *)
Theorem form_preserving_det_square :
  forall m : (Q*Q)*(Q*Q),
    (forall s, dist_form (apply2 m s) == dist_form s) -> det2 m * det2 m == 1.
Proof.
  intros [[a b] [c d]] H.
  assert (E1 : a*a + c*c == 1).
  { transitivity (dist_form (apply2 ((a, b), (c, d)) (1, 0))).
    - unfold dist_form, apply2, amp_plus, amp_minus; cbn [fst snd]; ring.
    - rewrite H. unfold dist_form, amp_plus, amp_minus; cbn [fst snd]; ring. }
  assert (E2 : b*b + d*d == 1).
  { transitivity (dist_form (apply2 ((a, b), (c, d)) (0, 1))).
    - unfold dist_form, apply2, amp_plus, amp_minus; cbn [fst snd]; ring.
    - rewrite H. unfold dist_form, amp_plus, amp_minus; cbn [fst snd]; ring. }
  assert (E11 : (a*a + c*c) + (b*b + d*d) + 2 * (a*b + c*d) == 2).
  { transitivity (dist_form (apply2 ((a, b), (c, d)) (1, 1))).
    - unfold dist_form, apply2, amp_plus, amp_minus; cbn [fst snd]; ring.
    - rewrite H. unfold dist_form, amp_plus, amp_minus; cbn [fst snd]; ring. }
  rewrite E1, E2 in E11.
  assert (E3 : a*b + c*d == 0).
  { set (t := a*b + c*d) in *. lra. }
  unfold det2; cbn [fst snd].
  transitivity ((a*a + c*c) * (b*b + d*d) - (a*b + c*d) * (a*b + c*d)); [ring|].
  rewrite E1, E2, E3. ring.
Qed.

Lemma rot_det_one : forall c sn, c*c + sn*sn == 1 -> det2 (rot c sn) == 1.
Proof.
  intros c sn H. unfold det2, rot; cbn [fst snd].
  transitivity (c*c + sn*sn); [ring | exact H].
Qed.

Lemma swap_det_minus_one : det2 swap == -(1).
Proof. vm_compute. reflexivity. Qed.

Lemma global_phase_det_one : det2 global_phase == 1.
Proof. vm_compute. reflexivity. Qed.

(** ★ Both signs of the determinant occur among the matrices that preserve the form: the rotations
    have det = 1, swap has det = −1.  The sign flip (global_phase) has det = 1. *)
Theorem form_preservers_have_both_det_signs :
  (forall c sn, c*c + sn*sn == 1 ->
     (forall x y, dist_form (apply2 (rot c sn) (x, y)) == dist_form (x, y))
     /\ det2 (rot c sn) == 1)
  /\ ((forall s, dist_form (apply2 swap s) == dist_form s) /\ det2 swap == -(1))
  /\ ((forall s, dist_form (apply2 global_phase s) == dist_form s) /\ det2 global_phase == 1).
Proof.
  split; [| split].
  - intros c sn H. split; [intros x y; apply rot_preserves_dist; exact H | apply rot_det_one; exact H].
  - split; [exact swap_preserves_dist | exact swap_det_minus_one].
  - split; [exact phase_preserves_dist | exact global_phase_det_one].
Qed.

(** --- 3. Interference in the terms of the model --- *)

Definition add_states (s t : RoleState) : RoleState :=
  (amp_plus s + amp_plus t, amp_minus s + amp_minus t).

(** ★ Two states in potential, (1, 1) and (1, −1): their sum is an actualized pole. *)
Theorem signed_potentials_sum_to_a_pole :
  in_potential (1, 1) /\ in_potential (1, -(1))
  /\ actual_positive (add_states (1, 1) (1, -(1))).
Proof.
  unfold in_potential, actual_positive, has_pos_amp, has_neg_amp, add_states, amp_plus, amp_minus.
  cbn [fst snd].
  split; [split; intro H; lra |].
  split; [split; intro H; lra |].
  split; [intro H; lra | lra].
Qed.

Definition nonneg_state (s : RoleState) : Prop := 0 <= amp_plus s /\ 0 <= amp_minus s.

(** ★ With non-negative amplitudes the sum of two states in potential stays in potential. *)
Theorem nonneg_potentials_stay_potential :
  forall s t, nonneg_state s -> nonneg_state t -> in_potential s -> in_potential t ->
    in_potential (add_states s t).
Proof.
  intros [a b] [c d] [Ha Hb] [Hc Hd] [Hpa Hpb] [Hpc Hpd].
  unfold in_potential, has_pos_amp, has_neg_amp, add_states, amp_plus, amp_minus in *.
  cbn [fst snd] in *.
  split; intro H.
  - apply Hpa. lra.
  - apply Hpb. lra.
Qed.

(* ================================================================== *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                  *)
(* ================================================================== *)

(** 1. THE MODEL.  A state is a pair of rational amplitudes over two roles.  "Actualized pole": one
       amplitude is nonzero and the other is zero; "in potential": both are nonzero.  With these
       definitions L2_holds_on_actualized, superposition_is_potential_not_both and
       resolution_actualizes follow from the definitions at once: they record how the words
       "potential" and "actualized" are set down, and that, so set down, a superposition is not a
       state with both poles actualized.  The record Distinction of the project
       (foundation/Distinction.v) is not imported by this file.

    2. THE SQUARE FORM AND THE EXPONENT.  swap, every rotation with c·c + s·s = 1 and the sign flip
       preserve dist_form.  one_norm_broken_by_rotation is the inequality 1 < 3/5 + 4/5.  The
       statement about the exponent is rotation_invariant_exponent_is_two: for a natural p >= 1
       the weight |a|^p + |b|^p is preserved by every rotation exactly when p = 2 (the witness for
       p <> 2 is the rotation rot (3/5) (4/5) on the pole (1, 0): only_exponent_two_preserved).
       For p = 0 the weight is the constant 2.  Exponents that are not natural numbers are outside
       the statement.  Not derived: that the weight has to be invariant under the rotations (an
       input; BornRuleDescent (removed on 2027-01-01): NormChoice = PositedInput) and that the weight is a probability
       (the horizon).

    3. THE DETERMINANT.  A matrix that preserves dist_form on every state has det·det = 1
       (form_preserving_det_square).  Both signs occur: the rotations have det = 1, swap has
       det = −1 (form_preservers_have_both_det_signs).  The sign flip (global_phase) has det = 1,
       so phase_preserves_dist says nothing about the determinant.  In this model det = 1 is a
       further selection.  The reading "the global phase is factored out of U(N), SU(N) remains"
       concerns complex amplitudes: the horizon.

    4. INTERFERENCE.  interference_cancels: there are two nonzero rationals with zero sum.  In the
       terms of the model: the sum of two states in potential, (1, 1) and (1, −1), is an actualized
       pole (signed_potentials_sum_to_a_pole); with non-negative amplitudes the sum of two states
       in potential stays in potential (nonneg_potentials_stay_potential).

    5. THE TABLE status is written by hand: its labels are the readings of the text.
       linearity_is_potentiality_not_posit and no_antilaw_posit read the labels; the third conjunct
       of born_exponent_is_derived reads the label of the row BornWeight.  What is proved for the
       rows is in items 2-4; for the row Continuity this file has no formula.

    6. THE WAY TO SU(N).  The file has two roles and rational amplitudes: its transformations are
       the rational rotations of the plane, the swap and the sign flip.  N roles, complex
       amplitudes, the group structure and SU(N) itself are the horizon.

    PRICE (Print Assumptions): every statement of the file is closed (no axioms). *)
