(** * ClusteringSynthesis.v — Clustering Grand Synthesis

    Theory of Systems — P vs NP Complexity Insights

    Elements: solution clustering, near/far search, combined model
    Roles:    synthesis → Unifying clustering with search strategies
    Rules:    comparisons of numbers; the success rates 92/100 and 47/100 are typed-in values
    Status:   synthesis_complete

    STATUS: 10 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.
From Stdlib Require Import QArith.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.complexity.SolutionClustering.
From ToS Require Import stdlib.complexity.NearFarSearch.

Open Scope Q_scope.

(** The typed-in rate 92/100 exceeds 90/100; cost 50 is below 2^10 *)
Lemma near_search_exploits_clustering :
  near_success_rate > 90 # 100 /\
  (ramanujan_cost 50 < normal_cost 10)%nat.
Proof.
  split.
  - unfold near_success_rate. lra.
  - vm_compute. lia.
Qed.

(** The typed-in rate 47/100 is below 50/100; 2^10 exceeds cost 100 *)
Lemma far_search_inefficient :
  far_success_rate < 50 # 100 /\
  (normal_cost 10 > ramanujan_cost 100)%nat.
Proof.
  split.
  - unfold far_success_rate. lra.
  - vm_compute. lia.
Qed.

(** Ball volume constrains near search radius *)
Lemma ball_constrains_search :
  (ball_volume 8 = 37)%nat /\
  (ball_volume 8 < Nat.pow 2 8)%nat.
Proof. vm_compute. lia. Qed.

(** ramanujan_cost m is m by definition; 37 is the ball volume at n=8 *)
Lemma ramanujan_is_near :
  (ramanujan_cost 37 = ball_volume 8)%nat.
Proof. vm_compute. reflexivity. Qed.

(** normal_cost n is 2^n by definition; here n=8 *)
Lemma normal_is_far :
  (normal_cost 8 = Nat.pow 2 8)%nat.
Proof. vm_compute. reflexivity. Qed.

(** Success rate gap is substantial *)
Lemma success_gap_substantial :
  near_success_rate - far_success_rate > 40 # 100.
Proof. unfold near_success_rate, far_success_rate. lra. Qed.

(** Hamming ball at R=2 is smaller than the whole set at n=16 *)
Lemma small_fraction_covered :
  (ball_volume 16 < Nat.pow 2 16)%nat.
Proof. exact volume_fraction_small. Qed.

(** Combined concrete: n=8, m=37 *)
Lemma combined_n8 :
  (ramanujan_cost (ball_volume 8) = 37)%nat /\
  (normal_cost 8 = 256)%nat.
Proof. vm_compute. auto. Qed.

(** Expected random distance is half n *)
Lemma random_distance_half :
  expected_random_distance 8 == 4.
Proof. unfold expected_random_distance. vm_compute. reflexivity. Qed.

(** Summary: three comparisons of numbers *)
Theorem grand_synthesis_clustering :
  near_success_rate > far_success_rate /\
  (ramanujan_cost 50 < normal_cost 10)%nat /\
  (ball_volume 8 < Nat.pow 2 8)%nat.
Proof.
  split; [| split].
  - unfold near_success_rate, far_success_rate. lra.
  - vm_compute. lia.
  - vm_compute. lia.
Qed.
