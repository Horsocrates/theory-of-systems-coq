(* PiDimensional.v — floor(d/2) for small d; in the known ball volume it counts pi *)
(* E/R/R: Elements = dimensions, Roles = pi-count/planes/lines, Rules = floor decomposition *)

From Stdlib Require Import PeanoNat Bool.

(** floor(d/2); known, not proved here: the power of pi in the volume of the d-ball *)
Definition pi_count (d : nat) : nat := d / 2.

(** floor(d/2) again, read as the number of mutually orthogonal rotation planes *)
Definition n_planes (d : nat) : nat := d / 2.

(** Whether there is an extra unpaired line (odd dimension) *)
Definition has_extra_line (d : nat) : bool := Nat.odd d.

(* --- Concrete pi_count values --- *)

Lemma pi_count_1 : pi_count 1 = 0.
Proof. simpl. reflexivity. Qed.

Lemma pi_count_2 : pi_count 2 = 1.
Proof. simpl. reflexivity. Qed.

Lemma pi_count_3 : pi_count 3 = 1.
Proof. simpl. reflexivity. Qed.

Lemma pi_count_4 : pi_count 4 = 2.
Proof. simpl. reflexivity. Qed.

Lemma pi_count_6 : pi_count 6 = 3.
Proof. simpl. reflexivity. Qed.

(* --- Plane/line decomposition --- *)

Lemma planes_3D : n_planes 3 = 1.
Proof. simpl. reflexivity. Qed.

Lemma extra_3D : has_extra_line 3 = true.
Proof. simpl. reflexivity. Qed.

Lemma decomp_3D : n_planes 3 = 1 /\ has_extra_line 3 = true.
Proof. split; simpl; reflexivity. Qed.

Lemma planes_4D : n_planes 4 = 2.
Proof. simpl. reflexivity. Qed.

Lemma extra_4D : has_extra_line 4 = false.
Proof. simpl. reflexivity. Qed.

Lemma decomp_4D : n_planes 4 = 2 /\ has_extra_line 4 = false.
Proof. split; simpl; reflexivity. Qed.

(* --- n! as a table up to 5 (0 beyond); known, not proved: V_{2n} = pi^n / n! --- *)

Definition factorial (n : nat) : nat :=
  match n with
  | O => 1
  | S O => 1
  | S (S O) => 2
  | S (S (S O)) => 6
  | S (S (S (S O))) => 24
  | S (S (S (S (S O)))) => 120
  | _ => 0
  end.

Lemma fact_1 : factorial 1 = 1.
Proof. simpl. reflexivity. Qed.

Lemma fact_2 : factorial 2 = 2.
Proof. simpl. reflexivity. Qed.

Lemma fact_3 : factorial 3 = 6.
Proof. simpl. reflexivity. Qed.
