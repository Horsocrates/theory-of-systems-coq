(** * CTheoremRG.v — values of C_function next to values of the RG coupling
    Elements: C_rg_step, delta_C, coupling_step_and_C_comparison
    Roles:    C_function 1 < C_function 4; coupling_local 1 0 < coupling_local 1 1
    Rules:    No map between the coupling and K is given; the c-theorem is a horizon
    Status:   Stdlib
    STATUS: 6 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.CFunction.
From ToS Require Import stdlib.RGTransportProcess.

Open Scope Q_scope.

(* ================================================================== *)
(*  C-FUNCTION ALONG THE COUPLING FLOW                                *)
(* ================================================================== *)

(** At each RG step n: coupling beta(n), effective lattice has fewer sites.
    RG step 0: beta=1, full lattice (K sites)
    RG step 1: beta=7/4, half lattice (K/2 sites)
    RG step 2: beta=175/64, quarter lattice (K/4 sites)
    C at each step: C(K), C(K/2), C(K/4) -- decreasing *)

(** For K=4 (initial 5 states): *)
Definition C_rg_step_0 : Q := C_function 4.  (* 5 states *)
Definition C_rg_step_1 : Q := C_function 1.  (* 2 states after 4 to 2 *)

Theorem C_decreases_under_rg :
  C_rg_step_1 <= C_rg_step_0.
Proof.
  unfold C_rg_step_0, C_rg_step_1.
  rewrite C_at_1. rewrite C_at_4. lra.
Qed.

(** Rate of C decrease:
    delta_C = C(K) - C(K/2) = entropy lost per RG step *)
Definition delta_C : Q := C_rg_step_0 - C_rg_step_1.

Theorem delta_C_positive : 0 <= delta_C.
Proof.
  unfold delta_C, C_rg_step_0, C_rg_step_1.
  rewrite C_at_4. rewrite C_at_1. lra.
Qed.

Lemma delta_C_value : delta_C == 2 # 3.
Proof.
  unfold delta_C, C_rg_step_0, C_rg_step_1.
  rewrite C_at_4. rewrite C_at_1. lra.
Qed.

(** Four facts side by side: one step of the coupling and one comparison
    of C_function values; no link between them is stated *)
Theorem coupling_step_and_C_comparison :
  (* The coupling grows from step 0 to step 1 *)
  coupling_local 1 0 < coupling_local 1 1 /\
  (* C_function 1 against C_function 4 *)
  C_rg_step_1 <= C_rg_step_0 /\
  (* The coupling at steps 0 and 1 *)
  coupling_local 1 0 == 1 /\
  coupling_local 1 1 == 7 # 4.
Proof.
  split; [|split; [|split]].
  - exact coupling_increasing_01.
  - exact C_decreases_under_rg.
  - exact coupling_local_0.
  - exact coupling_local_1.
Qed.

(** C values form a table:
    K=0: C=0, K=1: C=2/3, K=2: C=1, K=3: C=6/5, K=4: C=4/3
    These are 2K/(K+2), a Pade form of ln(K+1); it stays below 2 for every K *)
Theorem C_value_table :
  C_function 0 == 0 /\
  C_function 1 == 2#3 /\
  C_function 2 == 1 /\
  C_function 3 == 6#5 /\
  C_function 4 == 4#3.
Proof.
  split; [|split; [|split; [|split]]].
  - exact C_at_0. - exact C_at_1. - exact C_at_2.
  - exact C_at_3. - exact C_at_4.
Qed.

Theorem C_step_1_lt_C_step_0 :
  C_rg_step_1 < C_rg_step_0.
Proof.
  unfold C_rg_step_0, C_rg_step_1.
  rewrite C_at_4. rewrite C_at_1. lra.
Qed.
