(** * H2_TopologicalCharge.v — Topological Charge Q_top

    Elements: plaquette charge, total Q_top, instanton number
    Roles:    Q_top -> TopologicalInvariant, instanton -> Tunneling
    Rules:    Q_top := sum of local charges; integrality is proved for charges 0 and 1
    Status:   connected to H2_ChernClass + ProcessThetaExplicit

    STATUS: 13 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith_base Lia ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import List.
Import ListNotations.
From ToS Require Import stdlib.H2_ChernClass.
Open Scope Q_scope.

(* ================================================================== *)
(*  Part I: Local Topological Charge                                   *)
(* ================================================================== *)

(** Topological charge from plaquette product *)
(** For Z_2 gauge: Q_plaq = (1 - P)/2 where P = product of links *)

Definition plaquette_charge (link_product : Q) : Q :=
  (1 - link_product) * (1 # 2).

Lemma charge_trivial : plaquette_charge 1 == 0.
Proof. unfold plaquette_charge. ring. Qed.

Lemma charge_instanton : plaquette_charge (-(1)) == 1.
Proof. unfold plaquette_charge. ring. Qed.

(* ================================================================== *)
(*  Part II: Total Topological Charge                                  *)
(* ================================================================== *)

Definition total_top_charge (charges : list Q) : Q :=
  fold_left Qplus charges 0.

(** K=2 lattice, 1 plaquette: trivial *)
Lemma Qtop_trivial_config :
  total_top_charge [0] == 0.
Proof. vm_compute. reflexivity. Qed.

(** K=2 lattice, 1 plaquette: instanton *)
Lemma Qtop_instanton_config :
  total_top_charge [1] == 1.
Proof. vm_compute. reflexivity. Qed.

(** 2x2 lattice, 4 plaquettes, all trivial *)
Lemma Qtop_flat_2x2 :
  total_top_charge [0; 0; 0; 0] == 0.
Proof. vm_compute. reflexivity. Qed.

(** 2x2 lattice, one instanton + 3 trivial *)
Lemma Qtop_one_instanton :
  total_top_charge [1; 0; 0; 0] == 1.
Proof. vm_compute. reflexivity. Qed.

(** Two instantons *)
Lemma Qtop_two_instantons :
  total_top_charge [1; 0; 1; 0] == 2.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  Part III: Integer Quantization                                     *)
(* ================================================================== *)

(** Each plaquette charge, 0 or 1, is an integer; *)
(** the statement for the sum over a closed surface is not proved here *)

Definition is_integer (q : Q) : Prop :=
  exists n : Z, q == inject_Z n.

Lemma charge_0_integer : is_integer (plaquette_charge 1).
Proof. exists 0%Z. rewrite charge_trivial. vm_compute. reflexivity. Qed.

Lemma charge_1_integer : is_integer (plaquette_charge (-(1))).
Proof. exists 1%Z. rewrite charge_instanton. vm_compute. reflexivity. Qed.

(** The sum of the typed-in list [1; 1] is 2, *)
(** the same number as total_chern of the icosahedron list *)
Lemma Qtop_equals_euler_S2 :
  total_top_charge [1; 1] == total_chern icosa_cherns.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  Part IV: Connection to Strong CP                                   *)
(* ================================================================== *)

(** The theta term: S_theta = theta * Q_top *)
Definition theta_action (theta : Q) (charges : list Q) : Q :=
  theta * total_top_charge charges.

(** theta = 0: the term theta * Q_top is zero for every list of charges *)
Lemma theta_zero_no_cp :
  forall charges, theta_action 0 charges == 0.
Proof.
  intros charges. unfold theta_action. ring.
Qed.

(** For one unit charge the term equals the rational approximation of pi *)
Lemma theta_pi_instanton :
  theta_action pi_approx [1] == pi_approx.
Proof.
  unfold theta_action. simpl.
  unfold total_top_charge. simpl. ring.
Qed.

(* ================================================================== *)
(*  Part V: Synthesis                                                  *)
(* ================================================================== *)

Theorem topological_charge_framework :
  plaquette_charge 1 == 0 /\
  plaquette_charge (-(1)) == 1 /\
  total_top_charge [1; 0; 1; 0] == 2 /\
  theta_action 0 [1; 1] == 0.
Proof.
  split; [|split; [|split]].
  - exact charge_trivial.
  - exact charge_instanton.
  - exact Qtop_two_instantons.
  - exact (theta_zero_no_cp [1; 1]).
Qed.

(* 24.12.2026: the counter topological_charge_count := 15 was removed: it did not equal the number of statements proved in this file (13). *)
