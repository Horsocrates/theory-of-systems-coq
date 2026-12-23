(* NailedSets.v *)
(* Elements: NailedSet inductive type, three interpretations *)
(* Roles: BB_nail (Boltzmann Brain), PH_nail (Past Hypothesis), TwoNail *)
(* Rules: distinctness, comparison of assigned numbers *)

From Coq Require Import QArith Lia Lqa.

Open Scope Q_scope.

(* ===== Nailed Sets: Three Interpretations of Symmetric Process ===== *)

Inductive NailedSet : Type :=
  | BB_nail : NailedSet   (* Boltzmann Brain: fluctuation from equilibrium *)
  | PH_nail : NailedSet   (* Past Hypothesis: low-entropy initial state *)
  | TwoNail : NailedSet.  (* Two-nail: both endpoints fixed *)

(* Concrete examples *)
Definition bb_example : NailedSet := BB_nail.
Definition ph_example : NailedSet := PH_nail.
Definition two_nail_example : NailedSet := TwoNail.

(* --- Distinctness --- *)

Lemma bb_not_ph : BB_nail <> PH_nail.
Proof. discriminate. Qed.

Lemma bb_not_two : BB_nail <> TwoNail.
Proof. discriminate. Qed.

Lemma ph_not_two : PH_nail <> TwoNail.
Proof. discriminate. Qed.

(* --- Decidable equality --- *)
Lemma nailed_set_dec : forall x y : NailedSet, {x = y} + {x <> y}.
Proof. decide equality. Qed.

(* --- Exactly three elements --- *)
Lemma nailed_set_cases : forall x : NailedSet,
  x = BB_nail \/ x = PH_nail \/ x = TwoNail.
Proof. destruct x; auto. Qed.

(* --- Placeholder: nail_true_prop is True by definition; no matrix here --- *)

Definition nail_true_prop (n : NailedSet) : Prop := True.

Lemma nail_true_bb : nail_true_prop BB_nail.
Proof. exact I. Qed.

Lemma nail_true_ph : nail_true_prop PH_nail.
Proof. exact I. Qed.

Lemma nail_true_two : nail_true_prop TwoNail.
Proof. exact I. Qed.

(* --- Numbers of extra assumptions, assigned by definition --- *)

Definition extra_assumptions (n : NailedSet) : nat :=
  match n with
  | BB_nail => 1%nat   (* needs: "we are a fluctuation" *)
  | PH_nail => 0%nat   (* needs nothing beyond process *)
  | TwoNail => 2%nat   (* needs: both endpoints specified *)
  end.

Lemma assigned_count_ph_0 : extra_assumptions PH_nail = 0%nat.
Proof. reflexivity. Qed.

Lemma occam_bb_needs_one : extra_assumptions BB_nail = 1%nat.
Proof. reflexivity. Qed.

Lemma occam_two_needs_two : extra_assumptions TwoNail = 2%nat.
Proof. reflexivity. Qed.

Lemma occam_prefers_PH : (extra_assumptions PH_nail < extra_assumptions BB_nail)%nat.
Proof. simpl. lia. Qed.
