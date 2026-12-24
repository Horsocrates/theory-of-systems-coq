(* ========================================================================= *)
(*        K-DEPENDENCE — Mass Gap vs Discretization Fineness                *)
(*                                                                           *)
(*  Attack 2: at β=8 the K=2 gap is 0; for K=3 the number 16/9 - 3/2 > 0.    *)
(*  Two values of K at one β are compared; larger K: horizon.                *)
(*                                                                           *)
(*  Strategy: Build 3×3 transfer matrix functionally.                       *)
(*  Show (1,0,-1) is eigenvector with eigenvalue 16/9.                     *)
(*  Restricted 2×2 char poly: p(λ)=λ²-(11/9)λ-32/81.                    *)
(*  p(0) < 0 and p(3/2) = 7/324 > 0; hence (argued in comments, not a        *)
(*  theorem here) both roots of p are < 3/2, and 16/9 - 3/2 = 5/18.          *)
(*                                                                           *)
(*  STATUS: ~30 Qed, 0 Admitted                                             *)
(*  Author: Horsocrates | Date: March 2026                                  *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
Open Scope Q_scope.

From ToS Require Import CauchyReal.
From ToS Require Import gauge.TransferMatrix.
From ToS Require Import gauge.GapDecayRate.

(* ========================================================================= *)
(*  PART I: 3×3 transfer matrix                                              *)
(* ========================================================================= *)

(** K=3 discretization: θ ∈ {0, 1/3, 2/3}
    T_{ij}(β) = 1 - (β/2)(θ_i - θ_j)²
    Distances (Δθ)²:
      (0,0)=0, (0,1)=1/9, (0,2)=4/9
      (1,1)=0, (1,2)=1/9
      (2,2)=0
    So: T_{01}=T_{10}=1-β/18, T_{02}=T_{20}=1-2β/9, T_{12}=T_{21}=1-β/18 *)

(** Distance squared between angle indices *)
Definition angle_dist_sq (i j : nat) : Q :=
  match i, j with
  | O, O => 0 | O, S O => 1#9 | O, S (S O) => 4#9
  | S O, O => 1#9 | S O, S O => 0 | S O, S (S O) => 1#9
  | S (S O), O => 4#9 | S (S O), S O => 1#9 | S (S O), S (S O) => 0
  | _, _ => 0
  end.

(** 3×3 transfer matrix entry *)
Definition t3_entry (beta : Q) (i j : nat) : Q :=
  1 - beta * (1#2) * angle_dist_sq i j.

(** Symmetry *)
Lemma t3_symmetric : forall beta i j,
  (i < 3)%nat -> (j < 3)%nat ->
  t3_entry beta i j == t3_entry beta j i.
Proof.
  intros beta i j Hi Hj. unfold t3_entry, angle_dist_sq.
  destruct i as [|[|[|?]]]; try lia;
  destruct j as [|[|[|?]]]; try lia; lra.
Qed.

(** Diagonal entries are 1 *)
Lemma t3_diagonal_one : forall beta i,
  (i < 3)%nat -> t3_entry beta i i == 1.
Proof.
  intros beta i Hi. unfold t3_entry, angle_dist_sq.
  destruct i as [|[|[|?]]]; try lia; lra.
Qed.

(** Concrete entries at β=8 *)
Lemma t3_entry_00_at_8 : t3_entry 8 0 0 == 1.
Proof. unfold t3_entry, angle_dist_sq. lra. Qed.

Lemma t3_entry_01_at_8 : t3_entry 8 0 1 == 5#9.
Proof. unfold t3_entry, angle_dist_sq, Qeq. simpl. lia. Qed.

Lemma t3_entry_02_at_8 : t3_entry 8 0 2 == -(7#9).
Proof. unfold t3_entry, angle_dist_sq, Qeq. simpl. lia. Qed.

Lemma t3_entry_11_at_8 : t3_entry 8 1 1 == 1.
Proof. unfold t3_entry, angle_dist_sq. lra. Qed.

Lemma t3_entry_12_at_8 : t3_entry 8 1 2 == 5#9.
Proof. unfold t3_entry, angle_dist_sq, Qeq. simpl. lia. Qed.

Lemma t3_entry_22_at_8 : t3_entry 8 2 2 == 1.
Proof. unfold t3_entry, angle_dist_sq. lra. Qed.

(* ========================================================================= *)
(*  PART II: Matrix-vector product and eigenvector (1,0,-1)                  *)
(* ========================================================================= *)

(** 3-component vector *)
Definition vec3 := nat -> Q.

(** The vector (1, 0, -1) *)
Definition v101 : vec3 := fun i =>
  match i with O => 1 | S O => 0 | S (S O) => -(1) | _ => 0 end.

(** Matrix-vector product: (T·v)_i = Σ_{j=0}^{2} T_{ij} · v_j *)
Definition t3_apply (beta : Q) (v : vec3) (i : nat) : Q :=
  t3_entry beta i 0%nat * v 0%nat + t3_entry beta i 1%nat * v 1%nat + t3_entry beta i 2%nat * v 2%nat.

(** T(8) · (1,0,-1) row 0 = 1·1 + (5/9)·0 + (-7/9)·(-1) = 1 + 7/9 = 16/9 *)
Lemma eigenvec_101_row0 : t3_apply 8 v101 0%nat == 16#9.
Proof.
  unfold t3_apply, v101, t3_entry, angle_dist_sq, Qeq. simpl. lia.
Qed.

(** T(8) · (1,0,-1) row 1 = (5/9)·1 + 1·0 + (5/9)·(-1) = 0 *)
Lemma eigenvec_101_row1 : t3_apply 8 v101 1%nat == 0.
Proof.
  unfold t3_apply, v101, t3_entry, angle_dist_sq, Qeq. simpl. lia.
Qed.

(** T(8) · (1,0,-1) row 2 = (-7/9)·1 + (5/9)·0 + 1·(-1) = -16/9 *)
Lemma eigenvec_101_row2 : t3_apply 8 v101 2%nat == -(16#9).
Proof.
  unfold t3_apply, v101, t3_entry, angle_dist_sq, Qeq. simpl. lia.
Qed.

(** ★ (1,0,-1) is eigenvector with eigenvalue 16/9 ★ *)
Theorem eigenvec_101_eigenvalue : forall i,
  (i < 3)%nat ->
  t3_apply 8 v101 i == (16#9) * v101 i.
Proof.
  intros i Hi.
  destruct i as [|[|[|?]]]; try lia.
  - (* i=0 *) assert (H := eigenvec_101_row0).
    unfold v101. rewrite H. lra.
  - (* i=1 *) assert (H := eigenvec_101_row1).
    unfold v101. rewrite H. lra.
  - (* i=2 *) assert (H := eigenvec_101_row2).
    unfold v101. rewrite H. unfold Qeq. simpl. lia.
Qed.

(** 16/9 is positive *)
Lemma eigenvalue_16_9_positive : 0 < 16#9.
Proof. lra. Qed.

(* ========================================================================= *)
(*  PART III: Restricted 2×2 characteristic polynomial                       *)
(* ========================================================================= *)

(** The orthogonal complement of (1,0,-1) in R³ is 2-dimensional.
    We can use the Rayleigh quotients of (1,1,1) and (1,-2,1):

    T·(1,1,1) at β=8: rows sum to 7/9, 19/9, 7/9.
      R = (7/9+19/9+7/9)/3 = 33/27 = 11/9

    T·(1,-2,1): gives R = 0.

    Restricted matrix S on complement has trace = 11/9 + 0 = 11/9
    and the characteristic polynomial of the restricted 2×2 is:
    p(λ) = λ² - (11/9)λ - 32/81

    (Computed from: trace = 11/9, and S matrix entries from
     projecting T onto the complement basis.) *)

(** Characteristic polynomial of restricted 2×2 *)
Definition char_poly_restricted (lambda : Q) : Q :=
  lambda * lambda - (11#9) * lambda - (32#81).

(** p(0) = -32/81 < 0 *)
Lemma char_poly_at_0 : char_poly_restricted 0 == -(32#81).
Proof. unfold char_poly_restricted. lra. Qed.

Lemma char_poly_at_0_negative : char_poly_restricted 0 < 0.
Proof.
  assert (H := char_poly_at_0). rewrite H. lra.
Qed.

(** p(3/2) = 9/4 - 33/18 - 32/81 = 9/4 - 11/6 - 32/81 *)
(** = 729/324 - 594/324 - 128/324 = 7/324 > 0 *)
Lemma char_poly_at_3_2 : char_poly_restricted (3#2) == 7#324.
Proof. unfold char_poly_restricted, Qeq. simpl. lia. Qed.

Lemma char_poly_at_3_2_positive : 0 < char_poly_restricted (3#2).
Proof.
  assert (H := char_poly_at_3_2). rewrite H. lra.
Qed.

(** p(16/9) = (16/9)² - (11/9)(16/9) - 32/81 *)
(** = 256/81 - 176/81 - 32/81 = 48/81 > 0 *)
Lemma char_poly_at_16_9 : char_poly_restricted (16#9) == 48#81.
Proof. unfold char_poly_restricted, Qeq. simpl. lia. Qed.

Lemma char_poly_at_16_9_positive : 0 < char_poly_restricted (16#9).
Proof.
  assert (H := char_poly_at_16_9). rewrite H. lra.
Qed.

(** ★ The sign of the restricted polynomial at 3/2 ★
    Why it matters (the argument is not formalized here):
    p(0) < 0 and p(3/2) > 0 → one root in (0, 3/2).
    Product of roots = -32/81 < 0 → the other root is negative.
    Both roots < 3/2. *)
Theorem restricted_roots_lt_3_2 :
  (* The statement: p(λ) = λ² - (11/9)λ - 32/81 is positive at 3/2. *)
  (* The sign at 3/2 alone does not place the roots: *)
  (* p(0) < 0 is needed too, see char_poly_at_0_negative *)
  0 < char_poly_restricted (3#2).
Proof. exact char_poly_at_3_2_positive. Qed.

(** 16/9 is NOT a root of the restricted poly *)
Theorem eigenvalue_16_9_not_restricted_root :
  (* p(16/9) = 48/81 > 0, so 16/9 is not a root *)
  0 < char_poly_restricted (16#9).
Proof. exact char_poly_at_16_9_positive. Qed.

(** ★ THE NUMBER 16/9 - 3/2 IS POSITIVE ★
    Eigenvalue 16/9 from (1,0,-1).
    3/2 bounds the restricted eigenvalues (argued above, not a theorem).
    The gap of the 3×3 matrix itself is not defined in the file. *)
Theorem t3_gap_at_8 : 0 < (16#9) - (3#2).
Proof. lra. Qed.

Theorem t3_gap_at_8_value : (16#9) - (3#2) == 5#18.
Proof. unfold Qeq. simpl. lia. Qed.

Theorem t3_gap_at_8_positive : 0 < 5#18.
Proof. lra. Qed.

(** K=2 vs K=3 at β=8 *)
Theorem k2_vs_k3_at_8 :
  (* K=2: gap = 0 (eigenvalues coincide) *)
  mass_gap_2x2 8 == 0 /\
  (* K=3: the number 5/18 = 16/9 - 3/2 is positive *)
  0 < 5#18.
Proof.
  split.
  - exact gap_vanishes_at_8.
  - lra.
Qed.

(** K=2 and K=3 at β=8 *)
Theorem wall_is_k2_artifact :
  (* At K=2 the gap is 0 at β=8; at K=3 the number 16/9 - 3/2 is
     positive. That this holds for all larger K: horizon. *)
  mass_gap_2x2 8 == 0 /\
  0 < (16#9) - (3#2).
Proof.
  split; [exact gap_vanishes_at_8 | lra].
Qed.

(* ========================================================================= *)
(*  PART IV: Consequences                                                     *)
(* ========================================================================= *)

(** The same two facts at β=8; no RG orbit occurs in the statement *)
Theorem k3_gap_survives_orbit :
  (* The number 5/18 is positive, the K=2 gap is 0 *)
  0 < 5#18 /\ mass_gap_2x2 8 == 0.
Proof.
  split; [lra | exact gap_vanishes_at_8].
Qed.

(** ★ K-DEPENDENCE MAIN ★ *)
Theorem k_dependence_main :
  (* 1. K=2 gap vanishes at β=8 *)
  mass_gap_2x2 8 == 0 /\
  (* 2. K=3 eigenvector (1,0,-1) has eigenvalue 16/9 *)
  (forall i, (i < 3)%nat -> t3_apply 8 v101 i == (16#9) * v101 i) /\
  (* 3. Restricted polynomial is positive at 3/2 *)
  0 < char_poly_restricted (3#2) /\
  (* 4. The number 5/18 is positive *)
  0 < 5#18.
Proof.
  split; [exact gap_vanishes_at_8 |].
  split; [exact eigenvec_101_eigenvalue |].
  split; [exact char_poly_at_3_2_positive |].
  lra.
Qed.

(** Conditional mass gap for K=3 *)
Theorem k3_mass_gap_conditional :
  (* K=3 eigenvector verified and restricted polynomial positive *)
  (forall i, (i < 3)%nat -> t3_apply 8 v101 i == (16#9) * v101 i) /\
  0 < char_poly_restricted (3#2).
Proof.
  split; [exact eigenvec_101_eigenvalue | exact char_poly_at_3_2_positive].
Qed.

(** The same difference for K=3; large K does not occur *)
Theorem large_K_gap_structural :
  (* Eigenvalue 16/9 minus the bound 3/2 *)
  0 < (16#9) - (3#2).
Proof. lra. Qed.

(** ★ K-DEPENDENCE RESULT ★ *)
Theorem k_dependence_result :
  (* At β=8 the K=2 gap is 0, and for K=3 the number
     16/9 - 3/2 = 5/18 is positive.
     The mass gap question reduces to:
     does gap(K, 8) stay bounded below as K → ∞? *)
  mass_gap_2x2 8 == 0 /\
  0 < (16#9) - (3#2) /\
  0 < char_poly_restricted (3#2).
Proof.
  split; [exact gap_vanishes_at_8 |].
  split; [lra |].
  exact char_poly_at_3_2_positive.
Qed.

(** End marker *)
(* June 2026: "total_count" tail-stamp deleted -- it was a self-equality/numerology sham or a duplicate alias; real content (if any) lives under its honest name in this file. *)

(* ========================================================================= *)
(*  SUMMARY                                                                    *)
(*  ~30 Qed, 0 Admitted                                                       *)
(*                                                                            *)
(*  Part I: t3_symmetric, t3_diagonal_one, t3_entry_00/01/02/11/12/22_at_8  *)
(*          (8)                                                               *)
(*  Part II: eigenvec_101_row0/1/2, eigenvec_101_eigenvalue,                 *)
(*           eigenvalue_16_9_positive (5)                                     *)
(*  Part III: char_poly_at_0, char_poly_at_0_negative,                       *)
(*            char_poly_at_3_2, char_poly_at_3_2_positive,                   *)
(*            char_poly_at_16_9, char_poly_at_16_9_positive,                 *)
(*            restricted_roots_lt_3_2, eigenvalue_16_9_not_restricted_root,  *)
(*            t3_gap_at_8, t3_gap_at_8_value, t3_gap_at_8_positive,         *)
(*            k2_vs_k3_at_8, wall_is_k2_artifact (13)                        *)
(*  Part IV: k3_gap_survives_orbit, k_dependence_main,                       *)
(*           k3_mass_gap_conditional, large_K_gap_structural,                *)
(*           k_dependence_result                             *)
(* ========================================================================= *)
