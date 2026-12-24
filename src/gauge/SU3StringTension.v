(** * SU3StringTension.v -- String tension for SU(3)
    Elements: sigma_su3_strong, sigma comparison
    Roles:    String tension from Creutz ratio at strong coupling
    Rules:    σ = 1 - β/18 (a definition), decreases with β
    Status:   Gauge
    STATUS: 10 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

(* ================================================================== *)
(*  STRING TENSION                                                     *)
(* ================================================================== *)

(** σ_SU3 from Creutz ratio at strong coupling: σ = -ln(β/18), a role-limit;
    its linear part at β = 18 is 1 - β/18 (at β = 6: 2/3 against ≈ 1.10) *)

Definition sigma_su3_strong (beta : Q) : Q :=
  1 - beta * (1#18).

Lemma sigma_at_0 : sigma_su3_strong 0 == 1.
Proof. unfold sigma_su3_strong. ring. Qed.

Lemma sigma_su3_at_6 : sigma_su3_strong 6 == 2#3.
Proof. unfold sigma_su3_strong. ring. Qed.

Lemma sigma_su3_at_12 : sigma_su3_strong 12 == 1#3.
Proof. unfold sigma_su3_strong. ring. Qed.

Lemma sigma_su3_at_18 : sigma_su3_strong 18 == 0.
Proof. unfold sigma_su3_strong. ring. Qed.

(** σ positive at physical coupling *)
Lemma sigma_positive_6 : 0 < sigma_su3_strong 6.
Proof. rewrite sigma_su3_at_6. lra. Qed.

(** Two values of a decreasing linear function *)
Lemma sigma_decreases_6_12 :
  sigma_su3_strong 12 < sigma_su3_strong 6.
Proof. rewrite sigma_su3_at_6, sigma_su3_at_12. lra. Qed.

Lemma sigma_decreases_12_18 :
  sigma_su3_strong 18 < sigma_su3_strong 12.
Proof. rewrite sigma_su3_at_12, sigma_su3_at_18. lra. Qed.

(** σ(5.7) for comparison with MC data *)
Lemma sigma_at_57 : sigma_su3_strong (57#10) == 1 - (57#10) * (1#18).
Proof. unfold sigma_su3_strong. ring. Qed.

(** Ratio σ(6)/σ(12) = (2/3)/(1/3) = 2 *)
Lemma sigma_ratio :
  sigma_su3_strong 6 == 2 * sigma_su3_strong 12.
Proof. rewrite sigma_su3_at_6, sigma_su3_at_12. ring. Qed.

(* ================================================================== *)
(*  SYNTHESIS                                                          *)
(* ================================================================== *)

(** COMPARISON WITH QCD LATTICE DATA (outside the formulas):
    MC at β=6.0: σa² ≈ 0.044 (numerical value, not a theorem; source not named)
    Our strong coupling: σ = 2/3 (too large — expected at strong coupling)
    The physical comparison needs β → ∞ (weak coupling): horizon *)

Theorem string_tension_synthesis :
  sigma_su3_strong 6 == 2#3 /\
  0 < sigma_su3_strong 6 /\
  sigma_su3_strong 12 < sigma_su3_strong 6 /\
  sigma_su3_strong 18 == 0.
Proof.
  split; [|split; [|split]].
  - exact sigma_su3_at_6.
  - exact sigma_positive_6.
  - exact sigma_decreases_6_12.
  - exact sigma_su3_at_18.
Qed.
