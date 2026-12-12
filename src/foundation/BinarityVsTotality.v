(** * BinarityVsTotality.v — L3 split: binarity is a theorem, totality is the axiom

    Splitting the Law of Excluded Middle into its two theses:

    * BINARITY  — "no third option": the value-space of every distinction
      has exactly two cells. Constructively PROVABLE — no axiom. This is
      the law derivable from the act of distinction itself (thesis: from
      co-definition + exclusivity, L1 + L2; what the proofs read: closing note).

    * TOTALITY  — "the assignment has always already happened": every
      proposition already HAS one of the two values. NOT provable (a fact
      about the calculus, cited; not a statement of this file): this is the
      axiom `classic`, taken through Distinction.v — not re-declared. The formal
      status of the potential layer («может быть, но нет») is: a
      distinction whose assignment is pending.

    E/R/R structure:
      Elements: the two sides (P, ~P); the pending act; the completed
                act (canonical Distinction); the assignment witness.
      Roles:    positive / negative — roles of the sides (canonical);
                NEW role: the assignment as a position of its own —
                `exhaustive` is not a structural constant but the RECORD
                OF AN EVENT (actualization).
      Rules:    co-definition (L1: p_codef), exclusion (L2, constructive),
                binarity of the value-space (THEOREMS, axiom-free: a
                third region is refutable already for a pending act),
                `actualize` — the transition rule pending -> completed
                (consumes a witness), totality (`classic`) — the single
                ACCEPTED rule: every assignment already available — a
                counting regime, not a world-thesis (TotalityNow.v refutes,
                in a step-model, the reading «what may be, will be»).
      P4 check: binarity is forced by co-definition — could not be
                otherwise (pure CIC). Totality is NOT forced (the Kripke
                models where it fails are a cited fact, not proved here) —
                a named door, not a wall painted to look structural.

    Resolution of the dual-status question for L3:
      L3-as-binarity  — derived  (Qed, closed under global context);
      L3-as-totality  — posited  (Axiom classic, one door);
      what separates them is the act of assignment.

    Bridge to the canon: `pending_of` is the axiom-free twin of
    `distinction_of`; `distinction_of P = actualize (pending_of P)
    (classic P)` holds by reflexivity — the axiom enters the canonical
    constructor EXACTLY at the assignment argument, nowhere else.

    STATUS: 16 Qed, 0 Admitted, 0 new axioms (totality half rests on the
    central `classic` from foundation/Distinction.v only)
    Author: Horsocrates | Date: July 2026
*)

From ToS Require Import foundation.Distinction.

(* ========================================================================= *)
(*  1. Binarity of the value-space: an assigned status is one of two.        *)
(*     Here: Side is declared with two constructors; the lemma reads that.   *)
(* ========================================================================= *)

Inductive Side : Type := Pos | Neg.

Theorem side_binarity : forall s : Side, s = Pos \/ s = Neg.
Proof. intro s. destruct s; [ left | right ]; reflexivity. Qed.

(* ========================================================================= *)
(*  2. Binarity for propositions: it is IMPOSSIBLE that neither P nor ~P     *)
(*     holds. Double-negated excluded middle is an intuitionistic theorem    *)
(*     (Brouwer himself proved this form): the third status is refutable —   *)
(*     while the availability of the assignment is not thereby asserted.    *)
(*     This is the exact formal content of «нет третьей опции».              *)
(* ========================================================================= *)

Theorem L3_binarity : forall P : Prop, ~ ~ (P \/ ~ P).
Proof.
  intros P H.
  apply H. right. intro p.
  apply H. left. exact p.
Qed.

(* ========================================================================= *)
(*  3. For comparison: L2 (non-contradiction) — also axiom-free. Note the    *)
(*     asymmetry: L2 needs nothing; L3-as-totality (below) needs a           *)
(*     postulate. This asymmetry IS the whole dispute.                       *)
(* ========================================================================= *)

Theorem L2_constructive : forall P : Prop, ~ (P /\ ~ P).
Proof. intros P [p np]. exact (np p). Qed.

(* ========================================================================= *)
(*  4. The pending act: two sides co-defined and exclusive — but no          *)
(*     assignment yet. The formal type of the potential layer,               *)
(*     «может быть, но нет».                                                 *)
(* ========================================================================= *)

Record PendingDistinction := mkPending {
  p_pos       : Prop;
  p_neg       : Prop;
  p_codef     : p_neg <-> ~ p_pos;               (* co-definition (L1) *)
  p_exclusive : ~ (p_pos /\ p_neg)               (* L2, built in       *)
}.

(** Binarity holds already for a PENDING act: a third region is
    impossible even before assignment. *)

Theorem pending_binarity :
  forall D : PendingDistinction, ~ ~ (p_pos D \/ p_neg D).
Proof.
  intros D H.
  apply H. right. apply (proj2 (p_codef D)). intro p.
  apply H. left. exact p.
Qed.

(** The axiom-free twin of the canonical `distinction_of`: any Prop
    yields a PENDING distinction with no axiom at all — compare
    Distinction.v, where `distinction_of` must consume `classic` to
    fill the `exhaustive` field. *)

Definition pending_of (P : Prop) : PendingDistinction :=
  mkPending P (~ P)
    (iff_refl (~ P))
    (fun H => match H with conj p np => np p end).

(* ========================================================================= *)
(*  5. The completed act IS the canonical Distinction (Distinction.v):       *)
(*     `exhaustive` read correctly is not a structural constant — it is      *)
(*     the RECORD OF AN EVENT: the act of actualization. `actualize` is      *)
(*     literally the function carrying a pending act plus a witness into     *)
(*     a completed one. Reading (D(K) is not in this file): it grows so.     *)
(* ========================================================================= *)

Definition actualize
  (D : PendingDistinction)
  (assignment : p_pos D \/ p_neg D) : Distinction :=
  mkDistinction (p_pos D) (p_neg D) (p_exclusive D) assignment.

(** Actualization preserves the sides — the event adds the assignment,
    it does not touch the roles. *)

Theorem actualize_sides :
  forall (D : PendingDistinction) (a : p_pos D \/ p_neg D),
    positive (actualize D a) = p_pos D /\ negative (actualize D a) = p_neg D.
Proof. intros D a. split; reflexivity. Qed.

(** Completed acts satisfy the strong disjunction — trivially, by
    projection of the recorded assignment. Uncontested by anyone,
    Brouwer included. *)

Theorem L3_completed :
  forall C : Distinction, positive C \/ negative C.
Proof. intro C. exact (exhaustive C). Qed.

(* ========================================================================= *)
(*  6. TOTALITY — the accepted counting regime, stated as what it is:        *)
(*     every proposition's assignment is already available; every pending    *)
(*     act already completable, no witness supplied. Does not follow from    *)
(*     anything above. Its eternalist ontological reading is refuted in      *)
(*     the sister file TotalityNow.v in the form «what may be, will be»      *)
(*     (a step-model: potential can expire unrealized, the apples rot;       *)
(*     the formula does not contain `classic`). Thesis: totality is a        *)
(*     predicate of the current actual slice, never of the future; what      *)
(*     `classic` accepts is a regime of reckoning, not a world-thesis.       *)
(*     We do NOT declare a fifth copy of the axiom:                          *)
(*     `classic` is imported from Distinction.v, its single canonical        *)
(*     home in the foundation layer.                                         *)
(* ========================================================================= *)

Definition decided (P : Prop) : Prop := P \/ ~ P.

(** Totality restated: `classic` says exactly that every P is decided. *)

Lemma classic_decides : forall P : Prop, decided P.
Proof. exact classic. Qed.

(** Totality closes every pending act at once: *)

Theorem totality_completes :
  forall D : PendingDistinction,
    exists C : Distinction,
      positive C = p_pos D /\ negative C = p_neg D.
Proof.
  intro D.
  destruct (classic (p_pos D)) as [yes | no].
  - exists (actualize D (or_introl yes)). split; reflexivity.
  - exists (actualize D (or_intror (proj2 (p_codef D) no))).
    split; reflexivity.
Qed.

(** The bridge, by pure conversion: the canonical `distinction_of` IS
    the actualization of the axiom-free pending act by totality. The
    axiom enters at the assignment argument and nowhere else. *)

Theorem distinction_of_is_actualization :
  forall P : Prop, distinction_of P = actualize (pending_of P) (classic P).
Proof. intro P. reflexivity. Qed.

(* ========================================================================= *)
(*  Summary of the split:                                                    *)
(*                                                                           *)
(*    side_binarity, L3_binarity, pending_binarity  — theorems, free.        *)
(*      («опции всегда бинарны — третьего не дано»)                          *)
(*    L2_constructive, actualize_sides, L3_completed — theorems, free.       *)
(*      (completed acts are assigned — by definition of completion)          *)
(*    classic_decides, totality_completes,                                   *)
(*    distinction_of_is_actualization               — rest on `classic`.     *)
(*      («назначение всегда уже доступно» — accepted counting regime,       *)
(*       NOT a world-thesis; the form «what may be, will be» is refuted in   *)
(*       TotalityNow.v; the price of case-splits on undecided propositions)  *)
(*                                                                           *)
(*  Both sides of the dispute are right: binarity is derivable,              *)
(*  totality is an axiom. What separates them is the act of assignment.      *)
(* ========================================================================= *)

Print Assumptions side_binarity.
Print Assumptions L3_binarity.
Print Assumptions pending_binarity.
Print Assumptions pending_of.
Print Assumptions totality_completes.
Print Assumptions distinction_of_is_actualization.

(* ========================================================================= *)
(*  7. The two cells and the acts (audit, 08.12.2026).                       *)
(*     The type Side of section 1 is tied here to the pending and to the     *)
(*     completed act; the field p_exclusive is read; and the statement that  *)
(*     every pending act already has its cell is measured against the        *)
(*     excluded middle.                                                      *)
(* ========================================================================= *)

(** The cell s holds for a completed act / for a pending act. *)

Definition cell_of_completed (C : Distinction) (s : Side) : Prop :=
  match s with Pos => positive C | Neg => negative C end.

Definition cell_of_pending (D : PendingDistinction) (s : Side) : Prop :=
  match s with Pos => p_pos D | Neg => p_neg D end.

(** A completed act occupies exactly one of the two cells. *)

Theorem completed_occupies_exactly_one_cell :
  forall C : Distinction,
    exists s : Side,
      cell_of_completed C s /\ forall s' : Side, cell_of_completed C s' -> s' = s.
Proof.
  intro C. destruct (exhaustive C) as [p | n].
  - exists Pos. split; [ exact p | ].
    intros s' H. destruct s'; [ reflexivity | ].
    exfalso. exact (exclusive C (conj p H)).
  - exists Neg. split; [ exact n | ].
    intros s' H. destruct s'; [ | reflexivity ].
    exfalso. exact (exclusive C (conj H n)).
Qed.

(** A pending act never occupies two cells: this reads the field p_exclusive. *)

Theorem pending_never_two_cells :
  forall (D : PendingDistinction) (s1 s2 : Side),
    cell_of_pending D s1 -> cell_of_pending D s2 -> s1 = s2.
Proof.
  intros D s1 s2 H1 H2. destruct s1, s2; try reflexivity; exfalso.
  - exact (p_exclusive D (conj H1 H2)).
  - exact (p_exclusive D (conj H2 H1)).
Qed.

(** "No cell at all" is refutable for a pending act: pending_binarity in the
    terms of the type Side. *)

Theorem pending_no_cell_is_refutable :
  forall D : PendingDistinction, ~ ~ exists s : Side, cell_of_pending D s.
Proof.
  intros D H. apply (pending_binarity D). intros [p | n].
  - apply H. exists Pos. exact p.
  - apply H. exists Neg. exact n.
Qed.

(** Exclusivity follows from co-definition: the field p_exclusive adds no
    premise of its own. *)

Theorem codef_gives_exclusive :
  forall pos neg : Prop, (neg <-> ~ pos) -> ~ (pos /\ neg).
Proof. intros pos neg Hc [p n]. exact (proj1 Hc n p). Qed.

(** For a pending act "one of the sides holds" is the statement
    "P or not P" about its positive side: pending_binarity is L3_binarity
    read through the co-definition. *)

Theorem pending_sides_are_P_or_not_P :
  forall D : PendingDistinction,
    (p_pos D \/ p_neg D) <-> (p_pos D \/ ~ p_pos D).
Proof.
  intro D. split; intros [p | n].
  - left. exact p.
  - right. exact (proj1 (p_codef D) n).
  - left. exact p.
  - right. exact (proj2 (p_codef D) n).
Qed.

(** The cell of a pending act is found exactly when its positive side is
    decided. *)

Theorem pending_cell_iff_decided :
  forall D : PendingDistinction,
    (exists s : Side, cell_of_pending D s) <-> decided (p_pos D).
Proof.
  intro D. unfold decided. split.
  - intros [s H]. destruct s; [ left; exact H | right; exact (proj1 (p_codef D) H) ].
  - intros [p | n]; [ exists Pos; exact p | exists Neg; exact (proj2 (p_codef D) n) ].
Qed.

(** Totality measured: "every pending act already has its cell" is the same
    statement as the excluded middle. No axiom is used in either direction. *)

Theorem every_pending_has_cell_iff_excluded_middle :
  (forall D : PendingDistinction, exists s : Side, cell_of_pending D s) <->
  (forall P : Prop, P \/ ~ P).
Proof.
  split.
  - intros H P.
    exact (proj1 (pending_cell_iff_decided (pending_of P)) (H (pending_of P))).
  - intros EM D. exact (proj2 (pending_cell_iff_decided D) (EM (p_pos D))).
Qed.

Print Assumptions pending_never_two_cells.
Print Assumptions every_pending_has_cell_iff_excluded_middle.

(* ========================================================================= *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD (audit, 08.12.2026)    *)
(*                                                                           *)
(*  1. Binarity. L3_binarity holds for every proposition and reads no        *)
(*     premise. pending_binarity reads one half of the co-definition (from   *)
(*     the negated positive side to the negative side); it is L3_binarity    *)
(*     for the positive side (pending_sides_are_P_or_not_P). A               *)
(*     PendingDistinction is a proposition together with a second one        *)
(*     equivalent to its negation; every proposition yields one              *)
(*     (pending_of). That the assignment is pending is not a field of the    *)
(*     record.                                                               *)
(*  2. The type Side. side_binarity reads the declaration of Side (two       *)
(*     constructors). Section 7 ties the type to the acts: a completed act   *)
(*     occupies exactly one cell (completed_occupies_exactly_one_cell); a    *)
(*     pending act never two (pending_never_two_cells), and that it has no   *)
(*     cell is refutable (pending_no_cell_is_refutable).                     *)
(*  3. Exclusivity. The field p_exclusive follows from p_codef               *)
(*     (codef_gives_exclusive). It is read by pending_never_two_cells and    *)
(*     passed on by actualize.                                               *)
(*  4. Totality. decided P is the disjunction of P and its negation;         *)
(*     classic_decides is the axiom under that name.                         *)
(*     every_pending_has_cell_iff_excluded_middle: that every pending act    *)
(*     already has its cell is the same statement as the excluded middle;    *)
(*     both directions are proved without the axiom. That totality is not    *)
(*     provable in the calculus is a cited fact about the calculus, not a    *)
(*     statement of this file.                                               *)
(*  5. The sister file. TotalityNow.v refutes, in a step-model, the          *)
(*     formula: what is permitted at the start is realized on every lawful   *)
(*     run. That formula contains neither classic nor decided. That          *)
(*     totality is a regime of reckoning about the present is the thesis of  *)
(*     the prose.                                                            *)
(*                                                                           *)
(*  PRICE: classic_decides, totality_completes and                           *)
(*         distinction_of_is_actualization rest on classic; the other 13     *)
(*         statements are closed.                                            *)
(* ========================================================================= *)
