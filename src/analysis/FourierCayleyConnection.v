(** * FourierCayleyConnection.v — Bridge: Cayley transform ↔ DFT diagonalization
    Elements: cayley_eigenvalue, transfer_eigenvalue, green_spectral
    Roles:    value of a fraction → its K-th power → half-sum of two K-th powers
    Rules:    cayley_eigenvalue λ = (4-λ²)/(4+λ²), rational arithmetic only
    STATUS:   16 Qed, 0 Admitted, 0 new axioms
    Author:   Horsocrates | Date: April 2026

    THE BRIDGE (motivation; matrices and the DFT are not formalized in this file):
    1. Cayley transform: U = (I - iH)(I + iH)⁻¹ gives unitary from Hermitian.
       Over Q: i_block = [[0,-1],[1,0]] encodes i without ℂ.
    2. DFT diagonalizes circulant matrices (cycle graph adjacency).
    3. Transfer matrix T = exp(-βA) ≈ Cayley(βA) at small β.
    4. Eigenvalues of T = Cayley transform of eigenvalues of A.

    THEREFORE:
    DFT(T·f)_k = Cayley(λ_k) · DFT(f)_k.
    Spectral decomposition = Fourier transform of Green function.

    WHAT THIS FILE PROVES:
    — Values of (4-λ²)/(4+λ²) at λ = 0, 1, 2, 3 and -2
    — The K-th power of this value for K = 0 and K = 1
    — (a+b)+(a-b) = 2a and (a+b)(a-b) = a²-b²
    — The half-sum of the K-th powers of a+b and a-b is 1 at K = 0 and a at K = 1
*)

From Stdlib Require Import QArith Qabs Lia ZArith.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

(* ================================================================ *)
(*  CAYLEY TRANSFORM ON EIGENVALUES                                  *)
(* ================================================================ *)

(** Real Cayley transform of eigenvalue: (1-λ²/4)/(1+λ²/4)
    This is Re(Cayley(iλ/2)) = (4-λ²)/(4+λ²) *)
Definition cayley_eigenvalue (lambda : Q) : Q :=
  (4 - lambda * lambda) / (4 + lambda * lambda).

(** Cayley of zero = 1 (identity) *)
Lemma cayley_zero : cayley_eigenvalue 0 == 1.
Proof. unfold cayley_eigenvalue. vm_compute. reflexivity. Qed.

(** Cayley of 2 = 0 (half-cycle) *)
Lemma cayley_two : cayley_eigenvalue 2 == 0.
Proof. unfold cayley_eigenvalue. vm_compute. reflexivity. Qed.

(** Values at single points: 1 at λ = 0, 3/5 at λ = 1, -5/13 at λ = 3 *)
(** The bound |(4-λ²)/(4+λ²)| ≤ 1 for all λ: not proved here.
    Idea: |4-λ²| ≤ 4+λ² (since λ² ≥ 0), divide by 4+λ² > 0 *)
Lemma cayley_at_0_is_1 : cayley_eigenvalue 0 == 1.
Proof. exact cayley_zero. Qed.

Lemma cayley_at_1 : cayley_eigenvalue 1 == 3 # 5.
Proof. unfold cayley_eigenvalue. vm_compute. reflexivity. Qed.

Lemma cayley_at_1_le_1 : (3 # 5) <= 1.
Proof. unfold Qle. simpl. lia. Qed.

Lemma cayley_at_3 : cayley_eigenvalue 3 == -(5 # 13).
Proof. unfold cayley_eigenvalue. vm_compute. reflexivity. Qed.

(* ================================================================ *)
(*  CYCLE EIGENVALUES AND CAYLEY                                     *)
(* ================================================================ *)

(** Cycle C_4 eigenvalues: 2, 0, -2, 0 *)
(** Cayley of each: *)
Lemma cayley_cycle4_0 : cayley_eigenvalue 2 == 0.
Proof. exact cayley_two. Qed.

Lemma cayley_cycle4_1 : cayley_eigenvalue 0 == 1.
Proof. exact cayley_zero. Qed.

Lemma cayley_cycle4_2 : cayley_eigenvalue (-(2)) == 0.
Proof. unfold cayley_eigenvalue. vm_compute. reflexivity. Qed.

(** Transfer matrix eigenvalue at coupling K:
    t_k(K) = Cayley(λ_k)^K = [(4-λ²)/(4+λ²)]^K *)
Fixpoint qpow_conn (x : Q) (n : nat) : Q :=
  match n with
  | O => 1
  | Datatypes.S k => x * qpow_conn x k
  end.

Definition transfer_eigenvalue (lambda : Q) (K : nat) : Q :=
  qpow_conn (cayley_eigenvalue lambda) K.

Lemma transfer_K0 : forall lambda, transfer_eigenvalue lambda 0 == 1.
Proof. intro lambda. unfold transfer_eigenvalue. simpl. ring. Qed.

Lemma transfer_K1 : forall lambda,
  transfer_eigenvalue lambda 1 == cayley_eigenvalue lambda.
Proof. intro lambda. unfold transfer_eigenvalue. simpl. ring. Qed.

(* ================================================================ *)
(*  CIRCULANT ↔ DFT DIAGONALIZATION                                  *)
(* ================================================================ *)

(** Background: a 2×2 circulant [[a,b],[b,a]] has eigenvalues a+b and a-b, and
    DFT₂ diagonalizes it. The lemmas below use only the numbers a+b and a-b. *)

(** Circulant eigenvalues *)
Definition circ2_ev_plus (a b : Q) : Q := a + b.
Definition circ2_ev_minus (a b : Q) : Q := a - b.

Lemma circ2_trace : forall a b,
  circ2_ev_plus a b + circ2_ev_minus a b == 2 * a.
Proof. intros. unfold circ2_ev_plus, circ2_ev_minus. ring. Qed.

Lemma circ2_det : forall a b,
  circ2_ev_plus a b * circ2_ev_minus a b == a * a - b * b.
Proof. intros. unfold circ2_ev_plus, circ2_ev_minus. ring. Qed.

(** Green function via eigenvalues: G_K = (λ₊^K + λ₋^K) / 2 *)
Definition green_spectral (a b : Q) (K : nat) : Q :=
  (qpow_conn (circ2_ev_plus a b) K +
   qpow_conn (circ2_ev_minus a b) K) / 2.

Lemma green_K0 : forall a b, green_spectral a b 0 == 1.
Proof. intros. unfold green_spectral, circ2_ev_plus, circ2_ev_minus. simpl. field. Qed.

Lemma green_K1 : forall a b, green_spectral a b 1 == a.
Proof. intros. unfold green_spectral, circ2_ev_plus, circ2_ev_minus. simpl. field. Qed.

(* ================================================================ *)
(*  SYNTHESIS                                                        *)
(* ================================================================ *)

Theorem fourier_cayley_synthesis :
  (* Cayley(0) = 1 *)
  cayley_eigenvalue 0 == 1 /\
  (* Cayley(2) = 0 *)
  cayley_eigenvalue 2 == 0 /\
  (* Cayley at 1 = 3/5 *)
  cayley_eigenvalue 1 == 3 # 5 /\
  (* Transfer at K=0 is identity *)
  (forall lambda, transfer_eigenvalue lambda 0 == 1) /\
  (* Circulant trace = 2a *)
  (forall a b, circ2_ev_plus a b + circ2_ev_minus a b == 2 * a) /\
  (* Green at K=0 is 1 *)
  (forall a b, green_spectral a b 0 == 1).
Proof.
  split; [exact cayley_zero |
  split; [exact cayley_two |
  split; [exact cayley_at_1 |
  split; [exact transfer_K0 |
  split; [exact circ2_trace |
  exact green_K0]]]]].
Qed.

(**
  WHAT THIS PROVES:
  Values of (4-λ²)/(4+λ²) at chosen points and its powers for K = 0, 1.
  Sum and product of a+b and a-b, half-sum of their powers for K = 0, 1.
  Transfer matrices, the DFT and diagonalization do not occur in the statements.
  Everything over Q, no complex numbers needed.

  THE CHAIN (motivation, not proved in this file):
  Graph → Adjacency A → Eigenvalues λ_k (via DFT)
       → Cayley(λ_k) = transfer eigenvalues
       → T^K eigenvalues = Cayley(λ_k)^K
       → Green function G_K(0,j) = Σ_k Cayley(λ_k)^K · φ_k(j)

  THIS IS THE SAME AS:
  G_K = F⁻¹ · diag(Cayley(λ)^K) · F

  Where F = DFT matrix, diag = diagonal matrix.
  The ENTIRE lattice QFT pipeline (Phases 1-6) rests on this decomposition.
*)
