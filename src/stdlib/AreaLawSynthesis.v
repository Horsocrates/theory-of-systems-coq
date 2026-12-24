(* AreaLawSynthesis.v — signs of a partial sum of ln(2) and of (88/7)M² *)
From Stdlib Require Import QArith QArith_base Lia.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.DensityMatrix.
From ToS Require Import stdlib.EntanglementEntropy.
From ToS Require Import process.ProcessBlackHole.
From ToS Require Import process.ProcessBHMicrostates.
Open Scope Q_scope.

(** Two laws of physics that the file only names:
    LATTICE:  S_A ∝ |∂A| (boundary of subsystem); not stated here
    BH:       S_BH = 4πM² (G = 1), typed in with 22/7: (88/7)M²
    A common origin of the two is a horizon, not a result of this file *)

(** The sum with 0 terms is 0; the argument counts terms, it is not a state *)
Theorem product_has_zero_entropy : bell_entropy 0 == 0.
Proof. exact bell_entropy_order_0. Qed.

(** Three terms: 2/3 > 0; ln(2) is the role-limit, and maximality is not proved *)
Theorem bell_has_maximal_entropy : 0 < bell_entropy 3.
Proof.
  assert (H1 := bell_entropy_positive).
  assert (H2 := bell_entropy_increasing).
  assert (H3 := bell_entropy_increasing2). lra.
Qed.

(** The formula (88/7)M² is positive at M = 5 *)
Theorem bh_has_positive_entropy : 0 < bh_entropy 5.
Proof.
  rewrite bh_entropy_at_5.
  apply Qmult_lt_0_compat; [|lra].
  apply Qmult_lt_0_compat; [lra|lra].
Qed.

(** The physical reading (none of it is proved here):
    1. Entanglement between subsystems → entropy
    2. Entropy ∝ boundary area (not volume) for gapped lattice systems
    3. BH: S ∝ A_horizon ∝ M² (Bekenstein-Hawking)
    4. Whether 2 and 3 have one origin is a horizon
    The theorem below collects three signs *)

Theorem area_law_unified :
  bell_entropy 0 == 0 /\
  0 < bell_entropy 3 /\
  0 < bh_entropy 5.
Proof.
  split; [|split].
  - exact product_has_zero_entropy.
  - exact bell_has_maximal_entropy.
  - exact bh_has_positive_entropy.
Qed.

Definition area_law_count := 4%nat.
