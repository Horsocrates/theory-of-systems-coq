(* GraphCuts.v *)
(* Elements: graphs (P4, C3, K4), cuts (vertex subsets), adjacency matrices *)
(* Roles: cut_size counts crossing edges, adjacency encodes structure *)
(* Rules: cut_size is computed on edge lists; minima over all cuts are not treated *)

From Stdlib Require Import QArith.
From Stdlib Require Import List.
Import ListNotations.

Open Scope Q_scope.

(** * Graph adjacency as match on nat pairs *)

Definition P4_adj (i j : nat) : Q :=
  match i, j with
  | O, S O => 1
  | S O, O => 1
  | S O, S (S O) => 1
  | S (S O), S O => 1
  | S (S O), S (S (S O)) => 1
  | S (S (S O)), S (S O) => 1
  | _, _ => 0
  end.

Definition C3_adj (i j : nat) : Q :=
  match i, j with
  | O, S O => 1
  | S O, O => 1
  | S O, S (S O) => 1
  | S (S O), S O => 1
  | O, S (S O) => 1
  | S (S O), O => 1
  | _, _ => 0
  end.

(** * Vertex subset indicator functions *)

Definition S_0 (v : nat) : bool :=
  match v with O => true | _ => false end.

Definition S_01 (v : nat) : bool :=
  match v with O | S O => true | _ => false end.

Definition S_012 (v : nat) : bool :=
  match v with O | S O | S (S O) => true | _ => false end.

(** * Cut size via fold_left on concrete edge lists *)

Definition edge_crosses (S_ind : nat -> bool) (e : nat * nat) : Q :=
  let (u, v) := e in
  if Bool.eqb (S_ind u) (S_ind v) then 0 else 1.

Definition cut_size (S_ind : nat -> bool) (edges : list (nat * nat)) : Q :=
  fold_left (fun acc e => acc + edge_crosses S_ind e) edges 0.

(* P4 edges: 0-1, 1-2, 2-3 *)
Definition P4_edges : list (nat * nat) :=
  [(0%nat, 1%nat); (1%nat, 2%nat); (2%nat, 3%nat)].

(* C3 edges: 0-1, 1-2, 0-2 *)
Definition C3_edges : list (nat * nat) :=
  [(0%nat, 1%nat); (1%nat, 2%nat); (0%nat, 2%nat)].

(** * Concrete cut lemmas for P4 *)

Lemma cut_P4_0 : cut_size S_0 P4_edges == 1.
Proof. vm_compute. reflexivity. Qed.

Lemma cut_P4_01 : cut_size S_01 P4_edges == 1.
Proof. vm_compute. reflexivity. Qed.

Lemma cut_P4_012 : cut_size S_012 P4_edges == 1.
Proof. vm_compute. reflexivity. Qed.

(** * Concrete cut lemmas for C3 *)

Lemma cut_C3_0 : cut_size S_0 C3_edges == 2.
Proof. vm_compute. reflexivity. Qed.

Lemma cut_C3_01 : cut_size S_01 C3_edges == 2.
Proof. vm_compute. reflexivity. Qed.

(** * P4: three cuts of size 1; the other cuts are not considered *)

Theorem P4_three_cuts_eq_1 :
  cut_size S_0 P4_edges == 1 /\
  cut_size S_01 P4_edges == 1 /\
  cut_size S_012 P4_edges == 1.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(** * C3: the cut S_0 has size 2 *)

Theorem C3_cut_S_0_eq_2 :
  cut_size S_0 C3_edges == 2.
Proof. vm_compute. reflexivity. Qed.

(** * K4: complete graph on 4 vertices *)

Definition K4_adj (i j : nat) : Q :=
  match i, j with
  | O, S O => 1 | O, S (S O) => 1 | O, S (S (S O)) => 1
  | S O, O => 1 | S O, S (S O) => 1 | S O, S (S (S O)) => 1
  | S (S O), O => 1 | S (S O), S O => 1 | S (S O), S (S (S O)) => 1
  | S (S (S O)), O => 1 | S (S (S O)), S O => 1 | S (S (S O)), S (S O) => 1
  | _, _ => 0
  end.

Definition K4_edges : list (nat * nat) :=
  [(0%nat,1%nat); (0%nat,2%nat); (0%nat,3%nat);
   (1%nat,2%nat); (1%nat,3%nat); (2%nat,3%nat)].

(** The cut of vertex 0 in K4 has size 3 *)

Definition K4_S0 (v : nat) : bool :=
  match v with O => true | _ => false end.

Lemma K4_singleton_cut : cut_size K4_S0 K4_edges == 3.
Proof. vm_compute. reflexivity. Qed.

(** * Adjacency symmetry *)

Lemma P4_adj_sym : forall i j, P4_adj i j == P4_adj j i.
Proof.
  intros i j.
  destruct i as [|[|[|[|i']]]]; destruct j as [|[|[|[|j']]]];
    simpl; reflexivity.
Qed.

Lemma C3_adj_sym : forall i j, C3_adj i j == C3_adj j i.
Proof.
  intros i j.
  destruct i as [|[|[|i']]]; destruct j as [|[|[|j']]];
    simpl; reflexivity.
Qed.

Lemma K4_adj_sym : forall i j, K4_adj i j == K4_adj j i.
Proof.
  intros i j.
  destruct i as [|[|[|[|i']]]]; destruct j as [|[|[|[|j']]]];
    simpl; reflexivity.
Qed.

(** * Number of edges *)

Definition num_edges (edges : list (nat * nat)) : nat := length edges.

Lemma P4_num_edges : num_edges P4_edges = 3%nat.
Proof. reflexivity. Qed.

Lemma C3_num_edges : num_edges C3_edges = 3%nat.
Proof. reflexivity. Qed.

Lemma K4_num_edges : num_edges K4_edges = 6%nat.
Proof. reflexivity. Qed.

(** * No self-loops *)

Lemma P4_no_self_loop : forall i, P4_adj i i == 0.
Proof.
  intros i. destruct i as [|[|[|[|i']]]]; simpl; reflexivity.
Qed.

Lemma C3_no_self_loop : forall i, C3_adj i i == 0.
Proof.
  intros i. destruct i as [|[|[|i']]]; simpl; reflexivity.
Qed.

Lemma K4_no_self_loop : forall i, K4_adj i i == 0.
Proof.
  intros i. destruct i as [|[|[|[|i']]]]; simpl; reflexivity.
Qed.

(** * Summary: cut theory for small graphs *)

Theorem graph_cuts_summary :
  (* P4: the cut S_0 has size 1 *)
  cut_size S_0 P4_edges == 1 /\
  (* C3: the cut S_0 has size 2 *)
  cut_size S_0 C3_edges == 2 /\
  (* K4: the cut of vertex 0 has size 3 *)
  cut_size K4_S0 K4_edges == 3 /\
  (* The adjacencies of P4 and C3 are symmetric *)
  (forall i j, P4_adj i j == P4_adj j i) /\
  (forall i j, C3_adj i j == C3_adj j i).
Proof.
  split. { vm_compute. reflexivity. }
  split. { vm_compute. reflexivity. }
  split. { vm_compute. reflexivity. }
  split. { exact P4_adj_sym. }
  exact C3_adj_sym.
Qed.
