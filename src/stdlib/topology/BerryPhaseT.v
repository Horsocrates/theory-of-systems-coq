(** * BerryPhaseT.v — Berry/Zak phase and topological invariants

    Elements: Zak phase of the SSH chain as a table over classify_ssh
    Roles:    the value 1 marks the label Topological, 0 the other two labels
    Rules:    Zak = 1 (in units of pi) if topological, Zak = 0 if trivial
    Status:   verified | values of a table; no Berry integral is computed

    STATUS: 12 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lqa Bool ZArith.
From ToS Require Import stdlib.topology.SSHModelT.
Open Scope Q_scope.

(** Zak phase in units of pi: 1 if topological, 0 otherwise *)
Definition zak_phase (t1 t2 : Q) : Z :=
  match classify_ssh t1 t2 with
  | Topological => 1%Z
  | Trivial => 0%Z
  | SSHCritical => 0%Z
  end.

(** ---- Concrete Zak phases ---- *)

Theorem zak_topo : zak_phase (1#2) 1 = 1%Z.
Proof. simpl. reflexivity. Qed.

Theorem zak_triv : zak_phase (3#2) 1 = 0%Z.
Proof. simpl. reflexivity. Qed.

Theorem zak_crit : zak_phase 1 1 = 0%Z.
Proof. simpl. reflexivity. Qed.

(** The label Topological gives the value 1 (unfolding of the table) *)
Theorem zak_topological_invariant : forall t1 t2,
  classify_ssh t1 t2 = Topological ->
  zak_phase t1 t2 = 1%Z.
Proof.
  intros t1 t2 H. unfold zak_phase. rewrite H. reflexivity.
Qed.

Theorem zak_trivial_invariant : forall t1 t2,
  classify_ssh t1 t2 = Trivial ->
  zak_phase t1 t2 = 0%Z.
Proof.
  intros t1 t2 H. unfold zak_phase. rewrite H. reflexivity.
Qed.

(** One shifted point: t1 = 1/2 + 1/8 = 5/8, t2 = 1 still gives 1 *)
Theorem zak_stable_concrete :
  zak_phase ((1#2) + (1#8)) 1 = 1%Z.
Proof. simpl. reflexivity. Qed.

(** The difference z1 - z2 of two integers; below they are Zak values of two
    chains (in berry_chern_same of one chain, taken twice), not of two bands
    of one model, and no Chern number is defined here *)
Definition berry_winding (z1 z2 : Z) : Z := (z1 - z2)%Z.

Theorem berry_chern_topo :
  berry_winding (zak_phase (1#2) 1) (zak_phase (3#2) 1) = 1%Z.
Proof. simpl. reflexivity. Qed.

Theorem berry_chern_same :
  berry_winding (zak_phase (3#2) 1) (zak_phase (3#2) 1) = 0%Z.
Proof. simpl. reflexivity. Qed.

(** Strong topological *)
Theorem zak_strong : zak_phase (1#4) 2 = 1%Z.
Proof. simpl. reflexivity. Qed.

(** Deep trivial *)
Theorem zak_deep_triv : zak_phase 3 1 = 0%Z.
Proof. simpl. reflexivity. Qed.

(** The value 1 occurs only for the label Topological *)
Theorem zak_edge_connection : forall t1 t2,
  zak_phase t1 t2 = 1%Z ->
  classify_ssh t1 t2 = Topological.
Proof.
  intros t1 t2 H. unfold zak_phase in H.
  destruct (classify_ssh t1 t2); try discriminate. reflexivity.
Qed.

(** For the label SSHCritical the table has the typed-in value 0 *)
Theorem zak_critical_zero : forall t1 t2,
  classify_ssh t1 t2 = SSHCritical ->
  zak_phase t1 t2 = 0%Z.
Proof.
  intros t1 t2 H. unfold zak_phase. rewrite H. reflexivity.
Qed.
