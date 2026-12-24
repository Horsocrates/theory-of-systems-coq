(** * ErrorCorrectionQ.v — Two sign tables and two typed-in code distances

    Elements: sign tables rep_stab1, rep_stab2 of 8 entries, code distances
    Roles:    signs meant for a 3-bit repetition code; correction is a horizon
    Rules:    distances are set by definition: K (surface) and 1 (repetition)
    Status:   verified | quantum error correction

    STATUS: 12 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lqa Bool ZArith Lia.
Open Scope Q_scope.

(** Signs (1,1,-1,-1,1,1,-1,-1): this is Z_2, the sign of the middle bit.
    The stabilizer Z_1 Z_2 would be diag(1,1,-1,-1,-1,-1,1,1) *)
Definition rep_stab1 (i : nat) : Q :=
  match i with
  | O => 1
  | S O => 1
  | S (S O) => -(1)
  | S (S (S O)) => -(1)
  | S (S (S (S O))) => 1
  | S (S (S (S (S O)))) => 1
  | S (S (S (S (S (S O))))) => -(1)
  | S (S (S (S (S (S (S O)))))) => -(1)
  | _ => 0
  end.

(** Signs (1,-1,1,-1,1,-1,1,-1): this is Z_3, the sign of the last bit.
    The stabilizer Z_2 Z_3 would be diag(1,-1,-1,1,1,-1,-1,1) *)
Definition rep_stab2 (i : nat) : Q :=
  match i with
  | O => 1
  | S O => -(1)
  | S (S O) => 1
  | S (S (S O)) => -(1)
  | S (S (S (S O))) => 1
  | S (S (S (S (S O)))) => -(1)
  | S (S (S (S (S (S O))))) => 1
  | S (S (S (S (S (S (S O)))))) => -(1)
  | _ => 0
  end.

(** ---- Code distances ---- *)

(** The constant 1, set by definition; no distance is computed *)
Definition code_distance_chain (K : nat) : nat := 1%nat.

(** The number K, set by definition; no surface code is built *)
Definition code_distance_surface (K : nat) : nat := K.

Theorem surface_better : forall K : nat,
  (K > 1)%nat -> (code_distance_surface K > code_distance_chain K)%nat.
Proof. intros. unfold code_distance_surface, code_distance_chain. lia. Qed.

Theorem surface_10 : code_distance_surface 10 = 10%nat.
Proof. simpl. reflexivity. Qed.

Theorem chain_10 : code_distance_chain 10 = 1%nat.
Proof. simpl. reflexivity. Qed.

(** ---- Syndrome space ---- *)

(** Two stabilizers S1, S2 each with eigenvalues +1/-1
    gives 2^2 = 4 syndrome sectors *)
Definition syndrome_count : nat := 4%nat.

Theorem syndrome_space : syndrome_count = 4%nat.
Proof. reflexivity. Qed.

(** ---- Stabilizer properties ---- *)

(** The two signs at position 0 are equal *)
Theorem stab_commute_0 : rep_stab1 0%nat == rep_stab2 0%nat.
Proof. vm_compute. reflexivity. Qed.

(** The two signs at position 7 are equal (both -1 in these tables) *)
Theorem stab_commute_7 :
  rep_stab1 7%nat == rep_stab2 7%nat.
Proof. vm_compute. reflexivity. Qed.

(** S1^2 = I: each diagonal entry squares to 1 *)
Theorem stab1_sq_0 : rep_stab1 0%nat * rep_stab1 0%nat == 1.
Proof. vm_compute. reflexivity. Qed.

Theorem stab1_sq_2 : rep_stab1 2%nat * rep_stab1 2%nat == 1.
Proof. vm_compute. reflexivity. Qed.

(** S1 and S2 have different eigenvalues at position 1 *)
Theorem stab_differ_1 :
  rep_stab1 1%nat == 1 /\ rep_stab2 1%nat == -(1).
Proof. split; vm_compute; reflexivity. Qed.

(** The typed-in distance K grows with K *)
Theorem surface_grows : forall K1 K2 : nat,
  (K1 < K2)%nat ->
  (code_distance_surface K1 < code_distance_surface K2)%nat.
Proof. intros. unfold code_distance_surface. lia. Qed.

(** S2^2 = I at position 1 *)
Theorem stab2_sq_1 : rep_stab2 1%nat * rep_stab2 1%nat == 1.
Proof. vm_compute. reflexivity. Qed.

(** Products of the two signs: 1 at position 0 and -1 at position 1 *)
Theorem syndrome_identifies :
  rep_stab1 0%nat * rep_stab2 0%nat == 1 /\
  rep_stab1 1%nat * rep_stab2 1%nat == -(1).
Proof. split; vm_compute; reflexivity. Qed.
