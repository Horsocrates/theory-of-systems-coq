(** * LandauerFromP4.v — can the Landauer floor (>=1 bit per irreversible binary actualization) be DERIVED
       from P4, or is it a fundamental import?  E/R/R analysis (done, not pre-judged) -> it largely REDUCES:
         floor POSITIVITY  <= P4 (permanence: the unchosen branch is RETAINED-inaccessible, not annihilated);
         floor VALUE (=1)  <= L2 (binarity: 2 branches, 1 retained = log2(2) = 1 bit);
         "entropy"          <= the inaccessible-distinction count (the proxy / unit bridge).
       So the Landauer floor is NOT an independent dynamical postulate on top of ToS -- it decomposes into
       P4 + binarity + (entropy = distinction count).  The cost-FREE alternative (annihilation, 0 bits) is
       exactly a NON-permanent past (~P4).

    THE DECOMPOSITION (what forces what).
      A binary distinction has 2 branches; committing actualizes 1.  The unchosen branch's FATE:
        - RETAINED-inaccessible (P4-permanent, determinate past): it persists in the fixed past as an
          inaccessible record -> the inaccessible count rises by (branches - committed) = 1 bit;
        - ANNIHILATED (no trace): the inaccessible count rises by 0 -- BUT then the past is not determinate
          (you cannot tell which branch was the alternative), i.e. NOT permanent = ~P4.
      So cost > 0 IFF permanent (P4); cost value = branches - committed = 1 (binarity).

    HONEST RESIDUAL (a reduction modulo two named residuals, NOT an elimination).
      (R1) "entropy = inaccessible-distinction count" is the proxy / unit bridge to physical thermodynamic
           entropy (k_B ln2 per bit).  NOT removed -- it is the same identification used throughout the arc.
      (R2) The load-bearing reading "P4-determinacy => the unchosen branch is RETAINED (not annihilated)" is
           an INTERPRETATION of P4's content (a determinate fixed past records what was / was not).  Whether
           this reading is genuinely MORE PRIMITIVE than Landauer, or is Landauer in ToS clothing, is itself
           OPEN.  So: the floor decomposes into P4 + binarity + proxy, but the primitiveness of (R2) vs
           Landauer is not settled here.

    Elements: the 2 branches (binary) ; the committed branch (1) ; the unchosen branch's fate ; the count.
    Roles:    permanence (P4) = fate "retained-inaccessible" ; binarity = the count (2-1) ; entropy = count.
    Rules:    P4 => retained ; binarity => retained = 2-1 = 1 ; entropy = count => cost = 1 ; annihilation (=~P4) = 0.

    ============ E/R/R разбор ============
      Elements (L1): 2 ветви (бинарно); зафиксированная ветвь (1); судьба невыбранной; счёт.
      Roles    (L4): постоянство (P4) = судьба «удержана-недоступной»; бинарность = счёт (2-1); энтропия = счёт.
      Rules    (L5): P4 => удержана; бинарность => удержано = 2-1 = 1; энтропия=счёт => cost=1; аннигиляция(=~P4)=0.
      ДИАГНОСТИКА (P4): положительность пола <= P4 (аннигиляция=¬P4 бесплатна); значение(=1) <= бинарность L2;
      энтропия <= счёт. Ландауэр СВОДИТСЯ к P4+бинарность+прокси, не отдельный постулат. ОСТАТОК: (R1)
      энтропия=счёт — единичный мост (наш прокси, не устранён); (R2) чтение «P4-определённость => ветвь удержана,
      не аннигилирована» — интерпретация P4; её примитивность vs Ландауэр ОТКРЫТА. Редукция по модулю (R1),(R2),
      не устранение. Уровень: `редукция импорта к основанию + честный остаток`.

    CORRECTION 1 (see RecordingVsDeterminacy.v, removed on 2027-01-01): the "reduction modulo R2" below OVERSTATED it.  Digging R2
    shows it CONFLATES metaphysical determinacy (P4: the past is a fixed fact) with physical recording (the
    present encodes the fact -- the Landauer-relevant bit).  These are distinct: a determinate past can be
    unrecorded (erased without trace).  The entropy cost attaches to RECORDING, and P4 supplies only the
    FACT, not the encoding.  So Landauer does NOT reduce to P4 -- its positivity rests on RECORDING (a
    separate principle: information physically encoded), NOT on P4-determinacy.  The decomposition below
    (value <= binarity, "entropy" <= count) stands; only the "positivity <= P4" claim is corrected to
    "positivity <= recording".

    CORRECTION 2 (see RecordingFromP4.v): recording itself is not a separate principle.  Under the
    append-only reading of P4 (the made distinction's content stays; the past is fixed) the present keeps
    the past as its beginning and encodes every choice -- recording follows.  So the chain reads:
    positivity <= recording <= P4 read as append-only.  Outside the chain stay: the append-only reading is
    richer than the bare stage counter, and the entropy = count bridge (R1).

    WHAT THE FORMULAS OF THIS FILE HOLD.  `entropy_cost` is defined by a flag: branches - committed for a
    kept past, 0 for an erased one; the theorems of the first three sections unfold this definition.  The
    last section gives the flag its content in the append-only model of RecordingFromP4.v: the cost is the
    growth of the record (`cost_is_record_growth`), and it is positive exactly when the present encodes the
    choice (`floor_positive_iff_choice_recorded`).  P4 is not a formula of this file: it enters as the
    reading "actualization = append".

    STATUS: 9 Qed, 0 Admitted, 0 axioms  (imports foundation.RecordingFromP4)
    Author: Horsocrates (experiment) | Date: June 2026
*)

From Stdlib Require Import Arith Lia.
From ToS Require Import foundation.RecordingFromP4.

(* ===================================================================== *)
(*  A binary distinction, the commit, the unchosen branch's fate           *)
(* ===================================================================== *)

(** A binary distinction (L2): exactly 2 branches. *)
Definition branches : nat := 2.

(** Committing actualizes exactly ONE branch. *)
Definition committed : nat := 1.

(** The unchosen branch's fate, by a flag: a KEPT past retains it as an inaccessible record
    (branches - committed); an ERASED past retains nothing (0).  This is the definition of the model; what
    "kept" means in the append-only model is the last section. *)
Definition retained_inaccessible (permanent : bool) : nat :=
  if permanent then branches - committed else 0.

(** Entropy increment = the inaccessible-distinction count (the proxy / unit bridge to physical entropy). *)
Definition entropy_cost (permanent : bool) : nat := retained_inaccessible permanent.

(* ===================================================================== *)
(*  The floor VALUE: branches - committed, with two branches               *)
(* ===================================================================== *)

(** * The floor value = branches - committed (by the definition of the model). *)
Theorem cost_value_from_binarity : entropy_cost true = branches - committed.
Proof. reflexivity. Qed.

(** With two branches and one committed, exactly one entry is retained.  That K binary acts have 2^K
    records -- one bit per act -- is BitStringCount.v (bitstrings_of_length_count). *)
Theorem binary_retains_one_bit : entropy_cost true = 1.
Proof. reflexivity. Qed.

(* ===================================================================== *)
(*  The floor is POSITIVE exactly for a kept past (the flag)               *)
(* ===================================================================== *)

(** An erased past costs nothing (by the definition of the model). *)
Theorem annihilation_is_free : entropy_cost false = 0.
Proof. reflexivity. Qed.

(** * The floor is POSITIVE for a kept past (by the definition of the model: 2 - 1 > 0). *)
Theorem floor_positive_from_permanence : 0 < entropy_cost true.
Proof. unfold entropy_cost, retained_inaccessible, branches, committed. simpl. lia. Qed.

(** * In the model the cost is positive exactly when the past is kept.  What "kept" amounts to and which
    principle supplies it: the last section and corrections 1-2 of the header. *)
Theorem floor_iff_permanent : forall p, 0 < entropy_cost p <-> p = true.
Proof.
  intro p. destruct p; unfold entropy_cost, retained_inaccessible, branches, committed; simpl.
  - split; intros _; (lia || reflexivity).
  - split; intro H; (discriminate H || (exfalso; lia)).
Qed.

(* ===================================================================== *)
(*  CAPSTONE — the Landauer floor in the model                             *)
(* ===================================================================== *)

(** The Landauer floor in the model (by the definitions above):
      (value)       cost(kept) = branches - committed;
      (= 1)         a binary commit retains exactly one entry;
      (positive)    a kept past has positive cost;
      (free)        an erased past costs 0;
      (iff)         the cost is positive exactly when the past is kept.
    Which principle supplies "kept": recording, and recording follows from P4 read as append-only
    (corrections 1-2 of the header; the theorems of the last section).  Residual: the entropy = count
    proxy R1. *)
Theorem landauer_floor_reduced :
  (entropy_cost true = branches - committed)
  /\ (entropy_cost true = 1)
  /\ (0 < entropy_cost true)
  /\ (entropy_cost false = 0)
  /\ (forall p, 0 < entropy_cost p <-> p = true).
Proof.
  split; [ reflexivity | ].
  split; [ reflexivity | ].
  split; [ exact floor_positive_from_permanence | ].
  split; [ reflexivity | ].
  exact floor_iff_permanent.
Qed.

(* ===================================================================== *)
(*  The flag gets its content: the append-only model of RecordingFromP4.v  *)
(* ===================================================================== *)

(** One step of the model: a KEPT past appends the choice to the record (the actualization of
    RecordingFromP4.v); an ERASED one leaves the record as it was -- the choice leaves no trace. *)
Definition step (permanent : bool) (a : actual) (c : bool) : actual :=
  if permanent then actualize a c else a.

(** * The cost is the growth of the record: one entry for a kept step, none for an erased one. *)
Theorem cost_is_record_growth : forall (p : bool) (a : actual) (c : bool),
  length (step p a c) - length a = entropy_cost p.
Proof.
  intros p a c. destruct p; unfold step.
  - rewrite actualize_adds_one_entry.
    unfold entropy_cost, retained_inaccessible, branches, committed. lia.
  - unfold entropy_cost, retained_inaccessible. lia.
Qed.

(** * The present encodes the choice exactly when the step keeps the past. *)
Theorem kept_step_encodes_choice : forall (p : bool) (a : actual),
  step p a true <> step p a false <-> p = true.
Proof.
  intros p a. destruct p; unfold step; split.
  - intros _. reflexivity.
  - intros _. apply actualize_encodes_choice.
  - intro H. exfalso. apply H. reflexivity.
  - intro H. discriminate H.
Qed.

(** * POSITIVITY <= RECORDING, as a theorem of the model: the cost is positive exactly when the present
    encodes the choice (the two branches give two different presents). *)
Theorem floor_positive_iff_choice_recorded : forall (p : bool) (a : actual),
  0 < entropy_cost p <-> step p a true <> step p a false.
Proof.
  intros p a. rewrite floor_iff_permanent. symmetry. apply kept_step_encodes_choice.
Qed.
