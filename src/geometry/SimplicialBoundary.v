(** * SimplicialBoundary.v — The boundary of the boundary of EVERY 2-chain is zero
      (Part XII, chapter 2: the simplicial face of the Gauss–Bonnet invariant)

    Elements: vertices — natural numbers; an oriented edge (a, b); an oriented
              triangle (a, b, c); a chain — a finite list of simplices with
              rational coefficients.
    Roles:    the boundary of a triangle [a,b,c] = [b,c] - [a,c] + [a,b];
              the boundary of an edge [a,b] = [b] - [a]; the coefficient of a
              vertex in a 0-chain = role-reading of the chain at that vertex.
    Rules:    the boundary is linear; the boundary of a boundary vanishes.

    ============ E/R/R разбор ============
      Rules (L5): граница треугольника и граница ребра (со знаками);
                  линейность; ∂∂ = 0.
      Roles (L4): коэффициент — роль-кратность симплекса в цепи; значение
                  0-цепи в вершине — роль-отсчёт.
      Elements  : конечные списки симплексов с рациональными коэффициентами
                  (L1 + P4).
    ДИАГНОСТИКА P4: тождество ∂∂ = 0 доказано для ВСЯКОЙ конечной 2-цепи, а не
    проверено на одном заполненном треугольнике. Цепь — конечный список;
    бесконечных сумм и завершённых пространств цепей нет.

    PROVED (all closed under the global context):
      - the full statement for the triangle of [ChainComplex.v]: every entry
        of the product of the two boundary matrices is zero
        ([triangle_boundary_sq_zero]);
      - ★ for every 2-chain c and every vertex v the coefficient of v in the
        boundary of the boundary of c is zero ([boundary_of_boundary_zero]).

    NOT claimed: homology groups and Betti numbers computed from a complex
    (ranks of the boundary matrices); the Euler–Poincaré equality; chains of
    dimension above 2.

    STATUS: 2 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith ZArith Lia List Lqa PeanoNat.
Import ListNotations.
From ToS Require Import stdlib.ChainComplex.
Open Scope Q_scope.

(* the full statement for the triangle of ChainComplex.v: all entries, not three *)
Theorem triangle_boundary_sq_zero : boundary_sq_zero triangle_chain.
Proof.
  intros i j. unfold boundary_sq_zero_entry, triangle_chain. simpl cc_d1. simpl cc_d2.
  do 3 (destruct i as [ | i ];
        [ destruct j as [ | j ]; [ vm_compute; reflexivity | ];
          unfold mat_mul_entry, mat_col, triangle_d1, triangle_d2; simpl;
          destruct j; simpl; ring | ]).
  unfold mat_mul_entry, triangle_d1. simpl. destruct i; reflexivity.
Qed.

(* general: the boundary of the boundary of EVERY 2-chain is zero *)
Definition Tri : Type := (nat * nat * nat)%type.
Definition Edge : Type := (nat * nat)%type.

(* d [a,b,c] = [b,c] - [a,c] + [a,b] *)
Fixpoint d2 (c : list (Q * Tri)) : list (Q * Edge) :=
  match c with
  | [] => []
  | (q, (a, b, c0)) :: tl => (q, (b, c0)) :: (- q, (a, c0)) :: (q, (a, b)) :: d2 tl
  end.

Definition vtx_ind (a v : nat) : Q := if Nat.eqb a v then 1 else 0.

(* coefficient of the vertex v in d of a 1-chain: d [a,b] = [b] - [a] *)
Fixpoint d1_at (c : list (Q * Edge)) (v : nat) : Q :=
  match c with
  | [] => 0
  | (q, (a, b)) :: tl => q * (vtx_ind b v - vtx_ind a v) + d1_at tl v
  end.

Theorem boundary_of_boundary_zero : forall (c : list (Q * Tri)) (v : nat),
  d1_at (d2 c) v == 0.
Proof.
  induction c as [ | [q [[a b] c0]] tl IH ]; intro v.
  - reflexivity.
  - simpl. rewrite IH. ring.
Qed.
