(* GraphFoundationSynthesis.v *)
(* E/R/R: Elements = all graph foundation modules
         Roles = values from zoo, classification, Anderson, propagator, spectral, side by side
         Rules = edge counts by formula; path counts and spectral scores are typed-in tables *)

Require Import QArith.
Require Import QArith.Qabs.
Require Import Lia.
Require Import ZArith.

From ToS Require Import stdlib.graph.GraphZoo.
From ToS Require Import stdlib.graph.GraphClassification.
From ToS Require Import stdlib.graph.AndersonModel.
From ToS Require Import stdlib.graph.GraphPropagator.
From ToS Require Import stdlib.graph.SpectralEntropy.

Open Scope Q_scope.

(* === Module 1: Graph Zoo === *)

Lemma zoo_verified :
  chain_edges 8 == 7 /\
  complete_edges 8 == 28 /\
  hbar_chain < hbar_complete 8.
Proof.
  split; [| split].
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - unfold hbar_chain, hbar_complete. simpl. unfold Qlt. simpl. lia.
Qed.

(* === Module 2: Classification === *)

Lemma classification_verified :
  classify_graph (70#100) = GappedGraph (70#100) /\
  classify_graph 0 = CriticalGraph.
Proof.
  split; vm_compute; reflexivity.
Qed.

(* === Module 3: Anderson === *)

Lemma anderson_verified :
  classify_anderson 0 = Extended /\
  classify_anderson 1 = Localized /\
  loc_length_approx (1#10) == 400.
Proof.
  split; [| split]; vm_compute; reflexivity.
Qed.

(* === Module 4: Propagator === *)

Lemma propagator_verified :
  chain_paths 0 0 == 1 /\
  chain_paths 4 0 == 2 /\
  chain_paths 6 0 == 5 /\
  chain_paths 7 1 == 14.
Proof.
  split; [| split; [| split]]; vm_compute; reflexivity.
Qed.

(* === Module 5: Spectral Entropy === *)

Lemma spectral_verified :
  spectral_ratio 3 < spectral_ratio 0 /\
  spectral_ratio 0 > 9#10.
Proof.
  split; unfold spectral_ratio; unfold Qlt; simpl; lia.
Qed.

(* === Grand Unification === *)

Theorem graph_foundation_grand_synthesis :
  (* 1: Edge counts of two graphs *)
  chain_edges 8 == 7 /\
  complete_edges 8 == 28 /\
  (* Pillar 2: Spectral gap classification *)
  classify_graph (70#100) = GappedGraph (70#100) /\
  classify_graph 0 = CriticalGraph /\
  (* 3: Two values of the defined Anderson classification *)
  classify_anderson 0 = Extended /\
  classify_anderson 1 = Localized /\
  (* 4: The third Catalan number, from the typed-in path table *)
  chain_paths 6 0 == 5 /\
  (* Pillar 5: Spectral entropy ordering *)
  spectral_ratio 3 < spectral_ratio 0.
Proof.
  split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]].
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - unfold spectral_ratio. unfold Qlt. simpl. lia.
Qed.

Lemma five_pillars_connected :
  (* Zoo provides graphs *)
  chain_adj 8 0 1 == 1 /\
  (* Classification categorizes them *)
  classify_graph (70#100) = GappedGraph (70#100) /\
  (* The defined length 4/W^2 at W = 1 *)
  loc_length_approx 1 == 4 /\
  (* Propagator counts paths *)
  chain_paths 7 1 == 14 /\
  (* Spectral entropy measures richness *)
  spectral_ratio 0 > spectral_ratio 3.
Proof.
  split; [| split; [| split; [| split]]].
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - unfold spectral_ratio. unfold Qlt. simpl. lia.
Qed.
