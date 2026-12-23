(** * BasinFraction.v — Two typed-in tables of basin fractions and their comparison

    Theory of Systems — P vs NP Complexity Insights

    Elements: basin_critical, basin_subcritical (values typed in, no source named)
    Roles:    critical → table with decreasing values,
              subcritical → table with values above 88/100
    Rules:    comparisons inside each table and between them;
              no search and no clause-to-variable ratio is defined here
    Status:   critical_decay | subcritical_stable

    Connection: the intended reading is the SAT phase transition for 3-SAT;
    no link between these tables and SAT is proved (horizon).

    STATUS: 14 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.
From Stdlib Require Import QArith.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

(** Basin fraction at critical ratio, indexed by problem size *)
Definition basin_critical (n : nat) : Q :=
  match n with
  | O => 1                     (* trivial: entire space *)
  | S O => 588 # 1000          (* n=1: 58.8% *)
  | S (S O) => 345 # 1000      (* n=2: 34.5% *)
  | S (S (S O)) => 203 # 1000  (* n=3: 20.3% *)
  | _ => 119 # 1000            (* n>=4: ~11.9% *)
  end.

(** Basin fraction at subcritical ratio — stays high *)
Definition basin_subcritical (n : nat) : Q :=
  match n with
  | O => 1
  | S O => 952 # 1000
  | S (S O) => 923 # 1000
  | S (S (S O)) => 901 # 1000
  | _ => 889 # 1000
  end.

(* ===== Concrete computations ===== *)

Lemma basin_crit_0 : basin_critical 0 == 1.
Proof. vm_compute. reflexivity. Qed.

Lemma basin_crit_1 : basin_critical 1 == 588 # 1000.
Proof. vm_compute. reflexivity. Qed.

Lemma basin_crit_2 : basin_critical 2 == 345 # 1000.
Proof. vm_compute. reflexivity. Qed.

Lemma basin_crit_3 : basin_critical 3 == 203 # 1000.
Proof. vm_compute. reflexivity. Qed.

(** Basin decays at critical ratio *)
Lemma basin_decays_1_2 : basin_critical 2 < basin_critical 1.
Proof. unfold basin_critical. lra. Qed.

Lemma basin_decays_2_3 : basin_critical 3 < basin_critical 2.
Proof. unfold basin_critical. lra. Qed.

(** Subcritical stays above 88/100 *)
Lemma subcritical_stable_1 : basin_subcritical 1 > 88 # 100.
Proof. unfold basin_subcritical. lra. Qed.

Lemma subcritical_stable_2 : basin_subcritical 2 > 88 # 100.
Proof. unfold basin_subcritical. lra. Qed.

Lemma subcritical_stable_3 : basin_subcritical 3 > 88 # 100.
Proof. unfold basin_subcritical. lra. Qed.

Lemma subcritical_stable_4 : basin_subcritical 4 > 88 # 100.
Proof. unfold basin_subcritical. lra. Qed.

(** The critical value is below the subcritical one for n = 1 and n = 3 *)
Lemma critical_below_subcritical_1 :
  basin_critical 1 < basin_subcritical 1.
Proof. unfold basin_critical, basin_subcritical. lra. Qed.

Lemma critical_below_subcritical_3 :
  basin_critical 3 < basin_subcritical 3.
Proof. unfold basin_critical, basin_subcritical. lra. Qed.

(** At critical ratio, basin decays below 50% by n=2 *)
Lemma critical_below_half :
  basin_critical 2 < 1 # 2.
Proof. unfold basin_critical. lra. Qed.

(** Two bounds at n = 3: critical below 1/4, subcritical above 9/10 *)
Theorem phase_transition_separates :
  basin_critical 3 < 1 # 4 /\ basin_subcritical 3 > 9 # 10.
Proof.
  split; unfold basin_critical, basin_subcritical; lra.
Qed.
