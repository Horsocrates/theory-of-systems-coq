(* AndersonSynthesis.v *)
(* E/R/R: Elements = values of functions defined in AndersonModel.v
         Roles = a classification by the sign of the disorder W, a length 4/W^2, typed-in gaps
         Rules = the answers are definitions; Anderson localization is not proved here *)

Require Import QArith.
Require Import QArith.Qabs.
Require Import Lia.
Require Import ZArith.

From ToS Require Import stdlib.graph.AndersonModel.

Open Scope Q_scope.

(* === Three values of the defined classification (W = 0, 1/1000, 1) === *)

Lemma anderson_1d_theorem :
  classify_anderson 0 = Extended /\
  classify_anderson (1#1000) = Localized /\
  classify_anderson 1 = Localized.
Proof.
  split; [| split]; vm_compute; reflexivity.
Qed.

(* === Localization length summary === *)

Lemma loc_length_summary :
  loc_length_approx (1#10) == 400 /\
  loc_length_approx (1#2) == 16 /\
  loc_length_approx 1 == 4 /\
  loc_length_approx 2 == 1.
Proof.
  split; [| split; [| split]]; vm_compute; reflexivity.
Qed.

(* === mechanism_uses_tridiag is true by definition === *)

Lemma all_mechanisms_tridiag :
  mechanism_uses_tridiag QCD = true /\
  mechanism_uses_tridiag BCS = true /\
  mechanism_uses_tridiag Graphene = true /\
  mechanism_uses_tridiag Hydrogen = true /\
  mechanism_uses_tridiag Anderson = true.
Proof.
  split; [| split; [| split; [| split]]]; reflexivity.
Qed.

(* === Gap hierarchy === *)

Lemma full_gap_hierarchy :
  mechanism_gap BCS < mechanism_gap Anderson /\
  mechanism_gap Anderson < mechanism_gap Graphene /\
  mechanism_gap Graphene < mechanism_gap Hydrogen /\
  mechanism_gap Hydrogen < mechanism_gap QCD.
Proof.
  exact gap_ordering.
Qed.

(* === Grand synthesis === *)

Theorem anderson_grand_synthesis :
  (* 1. Clean system is Extended *)
  classify_anderson 0 = Extended /\
  (* 2. W = 1/1000 is classified as Localized *)
  classify_anderson (1#1000) = Localized /\
  (* 3. Localization length decreases with disorder *)
  loc_length_approx 2 < loc_length_approx (1#10) /\
  (* 4. The constant function mechanism_uses_tridiag *)
  (forall m, mechanism_uses_tridiag m = true) /\
  (* 5. Two typed-in gaps, 1/1000 (eV) and 938 (MeV) *)
  mechanism_gap BCS < mechanism_gap QCD.
Proof.
  split; [| split; [| split; [| split]]].
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - unfold loc_length_approx. simpl. unfold Qlt. simpl. lia.
  - exact all_tridiag.
  - unfold mechanism_gap. unfold Qlt. simpl. lia.
Qed.

Lemma anderson_five_mechanisms :
  forall m, m = QCD \/ m = BCS \/ m = Graphene \/ m = Hydrogen \/ m = Anderson.
Proof. exact five_mechanisms_count. Qed.

Lemma anderson_monotone_loc :
  loc_length_approx 1 < loc_length_approx (1#2) /\
  loc_length_approx 2 < loc_length_approx 1.
Proof.
  split; unfold loc_length_approx; simpl; unfold Qlt; simpl; lia.
Qed.
