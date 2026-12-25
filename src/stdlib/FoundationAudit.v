(** * FoundationAudit.v — the derivation audit turned REFLEXIVELY on ToS's own physics core (the
      foundation chain).  Having graded predictions (PredictionLedger.v, removed 2026-12-25) and the Weinberg sector
      (WeinbergGapClosing), the audit now grades the foundation's OWN claims by hand-assigned source
      tags; the theorems check the tags: values of two formulas, and claims tagged Posited.

      WHAT IS COMPUTED (definitions from src/foundation/, repeated self-contained here):
        • gauge_generators n := n²−1; su2 = 3, su3 = 8, total = 8+3+1 = 12
          (NestedDistinction.v: gauge_generators, su2_gen, su3_gen, sm_generators);
        • n_cp_phases n := (n−1)(n−2)/2; cp(2)=0, cp(3)=1; every n ≥ 3 has a phase
          (GenerationsFromL4.v: n_cp_phases, three_is_minimum, cp_from_3).
      These are values of two given formulas.  That n roles correspond to SU(n) is a posit
      (header of NestedDistinction.v), so the 12 is a count GIVEN that correspondence.

      WHAT RIDES ON A POSIT:
        • the role assignment [3,2,1] (by depth it is [2,3,1]) satisfies the nesting constraints
          (depth1-binary, no-repeat, depth3-terminal), but so does [2,4,1]
          (NestedDistinction.v: constraints_do_not_force_231) — so [3,2,1] is consistent with
          them, not forced: exactly 3 (the least), the reflexive 1 and the depth are posits;
        • "EXACTLY 3 generations" needs the count (≥3, Structural) PLUS the L4-minimality principle
          (stop at the minimum sufficient — an interpretive Posit) PLUS observation
          (three observed generations — an Indep input; GenerationsFromL4.v keeps the
          observed number in its comments, not in the formula).

      THE VERDICT.  Two formulas are evaluated (12 generators from n²−1 at the given role counts; no CP
      phase for 2 generations, one for 3).  The EXACT
      structures ([3,2,1]; exactly 3) RIDE ON posited interpretive principles (the nesting
      constraints; L4-minimality), as sin²θ_W=3/8 rides on SU(5).  The tags are assigned by hand;
      the theorems check that the tag lists contain or do not contain a given tag, not that
      the tags are right.

    Elements: the re-proved counts (su2=3, su3=8, 12; cp(2)=0, cp(3)=1); the four foundation audits
    Roles:    the counts = values of two formulas (tagged Structural); the interpretive principles =
              "what ToS posits" (the model-riding part)
    Rules:    a foundational claim is Structural iff a forcing count exists, Posited iff it rides on
              an interpretive principle (the audit rule, reflexive)

    ============ E/R/R разбор ============
      Rules (L5): аудит рефлексивно к основанию — Structural, если есть вынуждающий счёт; Posited, если
                  едет на интерпретативном принципе.
      Roles (L4): счёты (n²−1 генераторы, формула CP-фаз) = значения двух формул (Structural);
                  интерпретативные принципы (вложенность, L4-минимальность) = что постулирует.
      Elements  : переказанные счёты (su2=3,su3=8,12; cp(2)=0,cp(3)=1); четыре аудита основания.
    ДИАГНОСТИКА (P4): инструмент обращён на своё физ-ядро ToS: значения двух формул (12 генераторов
    при данном составе ролей, фаза CP с n = 3) и утверждения с пометкой Posited ([3,2,1], «ровно 3» =
    rides_on_model, как 3/8 на SU(5)). Пометки расставлены вручную; теоремы проверяют списки пометок.

    STATUS: 12 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: June 2026
*)

From Stdlib Require Import Arith Lia.
From ToS Require Import stdlib.DerivationAudit.

(* ===================================================================== *)
(*  The genuine Structural counts (re-proved self-contained)               *)
(* ===================================================================== *)

(** SU(N) generator count = N²−1 (NestedDistinction.v: gauge_generators).  Pure counting. *)
Definition gauge_generators (n : nat) : nat := n * n - 1.

Lemma su2_three : gauge_generators 2 = 3%nat.
Proof. reflexivity. Qed.

Lemma su3_eight : gauge_generators 3 = 8%nat.
Proof. reflexivity. Qed.

(** ★ SM total = SU(3) + SU(2) + U(1) = 8 + 3 + 1 = 12 — a count at the given role counts. *)
Lemma sm_twelve : (gauge_generators 3 + gauge_generators 2 + 1 = 12)%nat.
Proof. reflexivity. Qed.

(** CKM CP-phase count = (n−1)(n−2)/2 (GenerationsFromL4.v: n_cp_phases).  Pure counting. *)
Definition n_cp_phases (n : nat) : nat := ((n - 1) * (n - 2) / 2)%nat.

(** ★ cp(2)=0, cp(3)=1: 2 generations give NO CP phase, 3 give one — so ≥3 are needed for CP. *)
Lemma cp_two_zero : n_cp_phases 2 = 0%nat.
Proof. reflexivity. Qed.

Lemma cp_three_one : n_cp_phases 3 = 1%nat.
Proof. reflexivity. Qed.

(* ===================================================================== *)
(*  Audit 1 — the GENUINE COUNTS: first-principles-strict                  *)
(* ===================================================================== *)

(** The 12-generator total: tagged by the formula n²−1 and the role counts, both Structural here.
    The role counts themselves are tagged Posited below (gauge_group_audit). *)
Definition generator_count_audit : Audit := mkAudit (Structural :: Structural :: nil) 1%nat.

Lemma generator_count_strict : first_principles_strict generator_count_audit.
Proof.
  unfold first_principles_strict, generator_count_audit, n_gaps, n_indep, n_posited. simpl.
  split; [ reflexivity | split; reflexivity ].
Qed.

(** The CP-phase count (≥3 for CP): a pure count — first-principles-strict. *)
Definition cp_count_audit : Audit := mkAudit (Structural :: nil) 1%nat.

Lemma cp_count_strict : first_principles_strict cp_count_audit.
Proof.
  unfold first_principles_strict, cp_count_audit, n_gaps, n_indep, n_posited. simpl.
  split; [ reflexivity | split; reflexivity ].
Qed.

(* ===================================================================== *)
(*  Audit 2 — the EXACT STRUCTURES: derived, but ride on a posit           *)
(* ===================================================================== *)

(** The gauge group [3,2,1]: consistent with the nesting constraints but not forced by them
    (constraints_do_not_force_231) — a Posited leaf.  In the tag list there is no
    back-fit (Target), and one posit, as for 3/8 on SU(5). *)
Definition gauge_group_audit : Audit := mkAudit (Structural :: Posited :: nil) 1%nat.

Lemma gauge_group_derived : derived gauge_group_audit.
Proof. unfold derived, gauge_group_audit, n_gaps. reflexivity. Qed.

Lemma gauge_group_rides : rides_on_model gauge_group_audit.
Proof. unfold rides_on_model, gauge_group_audit, n_posited. simpl. lia. Qed.

(** "Exactly 3 generations": the ≥3 count (Structural) + the L4-minimality principle ("stop at the
    minimum" — Posited, interpretive) + observation (3 seen — Indep).  Derived (no back-fit) but
    rides on the L4-minimality posit. *)
Definition generation_count_audit : Audit := mkAudit (Structural :: Posited :: Indep :: nil) 1%nat.

Lemma generation_count_derived : derived generation_count_audit.
Proof. unfold derived, generation_count_audit, n_gaps. reflexivity. Qed.

Lemma generation_count_rides : rides_on_model generation_count_audit.
Proof. unfold rides_on_model, generation_count_audit, n_posited. simpl. lia. Qed.

(* ===================================================================== *)
(*  Synthesis: the honest map of the foundation                            *)
(* ===================================================================== *)

(** The foundation audit:
      (counts, tagged Structural) the 12-generator total (`sm_twelve`) and the CP-phase count
        (`cp_two_zero`, `cp_three_one`) are values of two formulas
        (`generator_count_strict`, `cp_count_strict` check their tag lists);
        the role counts behind the 12 are themselves tagged Posited;
      (exact structures, ride on a posit) the gauge group [3,2,1] (`gauge_group_derived`,
        `gauge_group_rides`) and exactly-3-generations (`generation_count_derived`,
        `generation_count_rides`) have no Target tag but ride on posited interpretive
        principles (the nesting constraints; L4-minimality) — like 3/8 on SU(5).
    Verdict: two formulas are evaluated; the interpretive scaffolding is posited,
    and the tag lists record it. *)
Theorem foundation_audit :
  ((gauge_generators 3 + gauge_generators 2 + 1 = 12)%nat
   /\ first_principles_strict generator_count_audit)
  /\ ((n_cp_phases 2 = 0%nat /\ n_cp_phases 3 = 1%nat)
      /\ first_principles_strict cp_count_audit)
  /\ (derived gauge_group_audit /\ rides_on_model gauge_group_audit)
  /\ (derived generation_count_audit /\ rides_on_model generation_count_audit).
Proof.
  split; [ split; [ exact sm_twelve | exact generator_count_strict ] | ].
  split; [ split; [ split; [ exact cp_two_zero | exact cp_three_one ] | exact cp_count_strict ] | ].
  split; [ split; [ exact gauge_group_derived | exact gauge_group_rides ] | ].
  split; [ exact generation_count_derived | exact generation_count_rides ].
Qed.
