(** * SharkComplexity.v — Sharkovskii-like Complexity Classification

    Theory of Systems — P vs NP Complexity Insights

    Elements: dynamical system types (interval, circle), search complexity
    Roles:    interval → log2 N + 1, circle → N, tree → 2 * (log2 N + 1), by definition
    Rules:    the table is evaluated and compared at N = 64, 128, 256;
              no link between IVT, period structure and search cost is proved here

    Connection: SharkovskiiMarkov.v computes the covering matrix of a
    period-3 orbit. It is NOT imported, to keep this file standalone.
    Sharkovskii's theorem (period-3 implies all periods on intervals)
    is stated in neither of the two files.

    STATUS: 13 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.

(** Dynamical system topology *)
Inductive DynTopology : Type :=
  | Interval  (* compact interval — IVT holds *)
  | Circle    (* circle/torus — IVT does not hold *)
  | Tree      (* tree-like — partial IVT *)
.

(** Whether IVT holds on this topology *)
Definition has_ivt (t : DynTopology) : bool :=
  match t with
  | Interval => true
  | Circle   => false
  | Tree     => true   (* trees have IVT via fixed-point *)
  end.

(** Search cost on this topology *)
Definition topology_search_cost (t : DynTopology) (n : nat) : nat :=
  match t with
  | Interval => Nat.log2 n + 1  (* IVT gives bisection *)
  | Circle   => n                (* no IVT, linear scan *)
  | Tree     => 2 * (Nat.log2 n + 1) (* IVT with branching overhead *)
  end.

(** Complexity classification record *)
Record ComplexityEntry : Type := mkEntry {
  ce_topology : DynTopology;
  ce_has_ivt  : bool;
  ce_cost_class : nat  (* 0=log, 1=linear, 2=exponential *)
}.

(* ===== Concrete entries ===== *)

Definition interval_entry := mkEntry Interval true 0.
Definition circle_entry := mkEntry Circle false 1.
Definition tree_entry := mkEntry Tree true 0.

(* ===== Concrete computations ===== *)

Lemma interval_has_ivt : has_ivt Interval = true.
Proof. reflexivity. Qed.

Lemma circle_no_ivt : has_ivt Circle = false.
Proof. reflexivity. Qed.

Lemma tree_has_ivt : has_ivt Tree = true.
Proof. reflexivity. Qed.

Lemma interval_search_logN : topology_search_cost Interval 256 = 9%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma circle_search_N : topology_search_cost Circle 256 = 256%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma tree_search_2logN : topology_search_cost Tree 256 = 18%nat.
Proof. vm_compute. reflexivity. Qed.

(** Interval search is much cheaper than circle search *)
Lemma interval_beats_circle :
  (topology_search_cost Interval 256 < topology_search_cost Circle 256)%nat.
Proof. vm_compute. lia. Qed.

(** Tree search is still better than circle *)
Lemma tree_beats_circle :
  (topology_search_cost Tree 256 < topology_search_cost Circle 256)%nat.
Proof. vm_compute. lia. Qed.

(** Classification entries are consistent *)
Lemma interval_entry_consistent :
  ce_has_ivt interval_entry = has_ivt (ce_topology interval_entry).
Proof. reflexivity. Qed.

Lemma circle_entry_consistent :
  ce_has_ivt circle_entry = has_ivt (ce_topology circle_entry).
Proof. reflexivity. Qed.

(** At 128 points the interval cost is below the circle cost; the premise is not used *)
Lemma interval_lt_circle_at_128 :
  has_ivt Interval = true ->
  (topology_search_cost Interval 128 < topology_search_cost Circle 128)%nat.
Proof. intros _. vm_compute. lia. Qed.

(** At 64 points the circle cost is 64; the premise is not used *)
Lemma circle_cost_at_64 :
  has_ivt Circle = false ->
  topology_search_cost Circle 64 = 64%nat.
Proof. intros _. vm_compute. reflexivity. Qed.

(** One comparison at 256 points and two values of has_ivt *)
Theorem interval_lt_circle_256_and_marks :
  (topology_search_cost Interval 256 < topology_search_cost Circle 256)%nat /\
  has_ivt Interval = true /\ has_ivt Circle = false.
Proof. split; [| split]; vm_compute; [lia | reflexivity | reflexivity]. Qed.
