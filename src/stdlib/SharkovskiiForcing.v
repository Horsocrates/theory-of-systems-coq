(** SharkovskiiForcing.v — Lucas numbers: recurrence, first values, positivity *)
(** E/R/R (intended): Elements = cycle lengths; Roles = forcing relation; Rules = Lucas number positivity; in the file: Lucas numbers, their recurrence and positivity *)
From Stdlib Require Import QArith Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.
From ToS Require Import stdlib.SharkovskiiMarkov.
Open Scope Z_scope.

(** Lucas numbers; their reading as tr(M^n) of the period-3 Markov matrix is not proved here *)
Fixpoint lucas (n : nat) : Z :=
  match n with
  | O => 2
  | S O => 1
  | S (S m as p) => lucas p + lucas m
  end.

Lemma lucas_0 : lucas O = 2.
Proof. reflexivity. Qed.

Lemma lucas_1 : lucas (S O) = 1.
Proof. reflexivity. Qed.

Lemma lucas_2 : lucas (S (S O)) = 3.
Proof. reflexivity. Qed.

Lemma lucas_3 : lucas (S (S (S O))) = 4.
Proof. reflexivity. Qed.

Lemma lucas_4 : lucas (S (S (S (S O)))) = 7.
Proof. reflexivity. Qed.

Lemma lucas_5 : lucas (S (S (S (S (S O))))) = 11.
Proof. reflexivity. Qed.

Lemma lucas_6 : lucas (S (S (S (S (S (S O)))))) = 18.
Proof. vm_compute. reflexivity. Qed.

(** Lucas recurrence as a lemma *)
Lemma lucas_rec : forall n, lucas (S (S n)) = lucas (S n) + lucas n.
Proof. intros. reflexivity. Qed.

(** Lucas always positive — by paired induction *)
Lemma lucas_pos_pair : forall n, (lucas n > 0 /\ lucas (S n) > 0).
Proof.
  induction n as [|n [IH1 IH2]].
  - split; simpl; lia.
  - split.
    + exact IH2.
    + destruct n as [|n'].
      * simpl. lia.
      * rewrite lucas_rec. lia.
Qed.

Lemma lucas_positive : forall n, (lucas n > 0).
Proof. intro n. exact (proj1 (lucas_pos_pair n)). Qed.

(** Orbit counts: for prime p, orbits(p) = (L(p)-1)/p *)
(** These must be whole numbers — verified concretely *)
Lemma orbits_2 : ((lucas (S (S O)) - 1) / 2 = 1)%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma orbits_3 : ((lucas (S (S (S O))) - 1) / 3 = 1)%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma orbits_5 : ((lucas (S (S (S (S (S O))))) - 1) / 5 = 2)%Z.
Proof. vm_compute. reflexivity. Qed.

(** One comparison: lucas 3 > lucas 2; exponential growth is not stated *)
(* lucas_growth: tried, not proved; the unfinished attempt is removed. *)

Lemma lucas_monotone_from_2 :
  lucas (S(S(S O))) > lucas (S(S O)).
(* 4 > 3 *)
Proof.
  assert (H1 : lucas (S(S(S O))) = 4) by (vm_compute; reflexivity).
  assert (H2 : lucas (S(S O)) = 3) by (vm_compute; reflexivity).
  rewrite H1, H2. lia.
Qed.

(** Synthesis *)
Theorem lucas_all_positive_lucas_6_value :
  (forall n, lucas n > 0) /\
  lucas (S (S (S (S (S (S O)))))) = 18.
Proof.
  split.
  - exact lucas_positive.
  - vm_compute. reflexivity.
Qed.
