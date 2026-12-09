(** ConnectionClosesGap.v *)
(** Sums of written-in fractions; two lists.  The reading: L1 + connection i + L5 = Barandes' axioms *)
(** (The reading.  What the formulas of this file hold: Part 7 at the end.)
    ELEMENTS: L1 (perm symmetry), L2+L3 (binary distinction -> connection i),
              L5 (domain ordering -> path-dependence)
    ROLES:    DS matrices (from L1), unistochastic matrices (from Cayley(iA)),
              indivisible dynamics (from L5)
    RULES:    Zero-Gate checks structural completeness;
              Gtotal = gERR AND gLevels AND gOrder
    STATUS:   35 Qed, 0 Admitted, 0 axioms *)

From Stdlib Require Import QArith Qabs Lia ZArith List Bool.
From Stdlib Require Import Lqa.
Import ListNotations.
Open Scope Q_scope.

(** ============================================================ *)
(** PART 0: BARANDES CORRESPONDENCE TABLE (THE READING)          *)
(** ============================================================ *)
(**
  *** BARANDES CORRESPONDENCE ***

  WHAT BARANDES POSTULATES:        THE READING OF THIS FILE:
  ---------------------------------------------------------------
  Configuration space              = distinction graph (from A = exists)
  Doubly stochastic transition     = from L1 (permutation symmetry of equilibrium)
  Unistochastic transition laws    = |Cayley(i * theta * A)|^2
                                     (from graph adjacency A + connection i)
  Indivisible dynamics             = from L5 (D(K) subset D(K+1), path-dependence)
  ---------------------------------------------------------------

  The connection i = [[0,-1],[1,0]] is the bridge:
    - It comes from the binary structure of distinction (L2 + L3)
    - L2: every distinction has exactly two sides
    - L3: the sides are complementary (what is A is not B)
    - Together: the minimal antisymmetric structure on 2 elements = i
    - Cayley transform: U = (I + i*theta*A)*(I - i*theta*A)^{-1}
    - |U|^2 is always doubly stochastic (from unitarity)
    - |U|^2 is always unistochastic (by construction from U)

  Philosophical synthesis (the reading; the matrix i is in no formula of this file):
    i is not "imaginary" -- it is the algebraic encoding of
    binary complementarity inherent in any act of distinction.
*)

(** ============================================================ *)
(** PART 1: TWO DOUBLY STOCHASTIC TABLES (THE READING: FROM L1)  *)
(** ============================================================ *)

(** The reading: L1 says that uniform equilibrium is preserved under permutation.
    For an N-state system, uniform = (1/N, ..., 1/N).
    A row-stochastic table that keeps it is doubly stochastic (Part 7; any N: L1_DoublyStochastic.v):
    all rows and columns sum to 1, all entries >= 0.  Checked below: the table of four halves. *)

Definition is_DS_2x2 (a b c d : Q) : Prop :=
  a + b == 1 /\ c + d == 1 /\   (* row sums *)
  a + c == 1 /\ b + d == 1 /\   (* col sums *)
  0 <= a /\ 0 <= b /\ 0 <= c /\ 0 <= d.

Lemma uniform_2_sum : (1#2) + (1#2) == 1.
Proof. ring. Qed.

Lemma DS_uniform_2x2 : is_DS_2x2 (1#2) (1#2) (1#2) (1#2).
Proof.
  unfold is_DS_2x2. repeat split; try ring; lra.
Qed.

(** ============================================================ *)
(** PART 2: SUMS OF 9/25 AND 16/25 (THE READING: CAYLEY)         *)
(** ============================================================ *)

(** The reading: the connection i = [[0,-1],[1,0]] encodes binary distinction.
    For N=2: adjacency A = [[0,1],[1,0]], connection i gives
    Cayley(i*A) at parameter theta.

    At theta = 1:
      U = [[3/5, -4/5], [4/5, 3/5]]
    (The Cayley transform itself is computed in GraphUnitary.v and GraphTransitionN2.v;
     in this file the numbers are written in.  The tie: Part 7.)

    |U|^2 componentwise:
      Gamma = [[9/25, 16/25], [16/25, 9/25]]
*)

(** A sum of two written-in fractions (the reading: a column of U_2, (3/5)^2 + (4/5)^2 = 1) *)
Lemma U2_col0_norm : (9#25) + (16#25) == 1.
Proof. ring. Qed.

Lemma U2_col1_norm : (16#25) + (9#25) == 1.
Proof. ring. Qed.

(** Orthogonality check: col0 . col1 = (3/5)(-4/5) + (4/5)(3/5) = 0 *)
Lemma U2_orthogonality : (-(12#25)) + (12#25) == 0.
Proof. ring. Qed.

(** The same two sums under four more names (the reading: rows and columns of Gamma_2 = |U_2|^2) *)
Lemma Gamma2_row0 : (9#25) + (16#25) == 1.
Proof. ring. Qed.

Lemma Gamma2_row1 : (16#25) + (9#25) == 1.
Proof. ring. Qed.

Lemma Gamma2_col0 : (9#25) + (16#25) == 1.
Proof. ring. Qed.

Lemma Gamma2_col1 : (16#25) + (9#25) == 1.
Proof. ring. Qed.

Lemma Gamma2_is_DS : is_DS_2x2 (9#25) (16#25) (16#25) (9#25).
Proof.
  unfold is_DS_2x2. repeat split; try ring; lra.
Qed.

(** ============================================================ *)
(** PART 3: SUMS OF 4/9, 4/9, 1/9 (THE READING: N=3 CAYLEY)      *)
(** ============================================================ *)

(** For N=3 with the chain graph 0 - 1 - 2 (the matrix M_3 of GraphUnitary.v; the tie: Part 7):
    the Cayley transform is the orthogonal matrix U_3 (in this file the numbers are written in):
      U = [[2/3, -2/3, 1/3],
           [2/3,  1/3, -2/3],
           [1/3,  2/3,  2/3]]

    |U|^2 componentwise:
      Gamma = [[4/9, 4/9, 1/9],
               [4/9, 1/9, 4/9],
               [1/9, 4/9, 4/9]]
*)

(** Three sums of written-in fractions (the reading: each column of U_3 has norm 1) *)
Lemma U3_col0_norm : (4#9) + (4#9) + (1#9) == 1.
Proof. ring. Qed.

Lemma U3_col1_norm : (4#9) + (1#9) + (4#9) == 1.
Proof. ring. Qed.

Lemma U3_col2_norm : (1#9) + (4#9) + (4#9) == 1.
Proof. ring. Qed.

(** U_3 orthogonality: col0 . col1 *)
(** (2/3)(-2/3) + (2/3)(1/3) + (1/3)(2/3)
    = -4/9 + 2/9 + 2/9 = 0 *)
Lemma U3_ortho_01 : (-(4#9)) + (2#9) + (2#9) == 0.
Proof. ring. Qed.

(** The same three sums again (the reading: Gamma_3 row sums) *)
Lemma Gamma3_row0 : (4#9) + (4#9) + (1#9) == 1.
Proof. ring. Qed.

Lemma Gamma3_row1 : (4#9) + (1#9) + (4#9) == 1.
Proof. ring. Qed.

Lemma Gamma3_row2 : (1#9) + (4#9) + (4#9) == 1.
Proof. ring. Qed.

(** The same three sums a third time (the reading: Gamma_3 column sums) *)
Lemma Gamma3_col0 : (4#9) + (4#9) + (1#9) == 1.
Proof. ring. Qed.

Lemma Gamma3_col1 : (4#9) + (1#9) + (4#9) == 1.
Proof. ring. Qed.

Lemma Gamma3_col2 : (1#9) + (4#9) + (4#9) == 1.
Proof. ring. Qed.

(** ============================================================ *)
(** PART 4: TWO LISTS (THE READING: L5 AND INDIVISIBILITY)       *)
(** ============================================================ *)

(** The reading: L5 requires traversal of domains D1 -> D2 -> ... -> D6.
    Two histories that pass through different intermediates
    cannot be reduced to a single direct transition.
    This is Barandes' "indivisible dynamics".  Transition tables are not in the definitions below. *)

(** A history is a list of states visited *)
Definition History := list nat.

(** Two histories are distinct if they differ *)
Definition diff_histories (h1 h2 : History) : Prop := h1 <> h2.

(** An intermediate state is one between first and last *)
Definition has_intermediate (h : History) (s : nat) : Prop :=
  exists prefix suffix,
    h = prefix ++ s :: suffix /\
    prefix <> nil /\
    suffix <> nil.

(** The predicate named indivisible: the two lists have two different intermediate entries.
    The reading: composition through different intermediates gives different results. *)
Definition indivisible (h1 h2 : History) : Prop :=
  exists s1 s2,
    has_intermediate h1 s1 /\
    has_intermediate h2 s2 /\
    s1 <> s2.

Lemma history_12 : ([1;2;3] <> [1;4;3] :> list nat)%nat.
Proof. discriminate. Qed.

Lemma intermediate_via_2 :
  has_intermediate [1%nat;2%nat;3%nat] 2%nat.
Proof.
  exists [1%nat], [3%nat]. simpl. repeat split; discriminate.
Qed.

Lemma intermediate_via_4 :
  has_intermediate [1%nat;4%nat;3%nat] 4%nat.
Proof.
  exists [1%nat], [3%nat]. simpl. repeat split; discriminate.
Qed.

Lemma paths_indivisible :
  indivisible [1%nat;2%nat;3%nat] [1%nat;4%nat;3%nat].
Proof.
  exists 2%nat, 4%nat. repeat split.
  - exact intermediate_via_2.
  - exact intermediate_via_4.
  - discriminate.
Qed.

(** ============================================================ *)
(** PART 5: COMPLETE CHAIN THEOREMS                              *)
(** ============================================================ *)

(** Four facts side by side.  The reading (the complete chain for N=2):
    L1 -> DS, connection i -> Cayley U -> |U|^2 = DS + unistochastic,
    L5 -> path-dependent -> indivisible *)
Theorem complete_chain_N2 :
  (* 1/2 + 1/2 = 1 (the reading: L1, uniform equilibrium) *)
  ((1#2) + (1#2) == 1) /\
  (* Connection: Cayley at theta=1 gives U=[[3/5,-4/5],[4/5,3/5]] *)
  (* |U|^2 = [[9/25, 16/25],[16/25, 9/25]] *)
  ((9#25) + (16#25) == 1) /\   (* row sum *)
  ((16#25) + (9#25) == 1) /\   (* col sum *)
  (* two lists differ (the reading: L5, different paths) *)
  ([1%nat;2%nat] <> [1%nat;3%nat] :> list nat).
Proof.
  repeat split; try ring; try discriminate.
Qed.

(** Six sums side by side: three formulas, each twice (the reading: the complete chain for N=3) *)
Theorem complete_chain_N3 :
  (* Cayley N=3: Gamma = [[4/9,4/9,1/9],[4/9,1/9,4/9],[1/9,4/9,4/9]] *)
  ((4#9) + (4#9) + (1#9) == 1) /\   (* row 0 *)
  ((4#9) + (1#9) + (4#9) == 1) /\   (* row 1 *)
  ((1#9) + (4#9) + (4#9) == 1) /\   (* row 2 *)
  ((4#9) + (4#9) + (1#9) == 1) /\   (* col 0 *)
  ((4#9) + (1#9) + (4#9) == 1) /\   (* col 1 *)
  ((1#9) + (4#9) + (4#9) == 1).     (* col 2 *)
Proof.
  repeat split; ring.
Qed.

(** ============================================================ *)
(** PART 6: THREE FACTS SIDE BY SIDE (THE READING: SYNTHESIS)    *)
(** ============================================================ *)

(** The reading (the complete derivation chain; what is proved and where: Part 7):
    1. A (existence/distinction) gives a graph -> configuration space
    2. L1 (permutation symmetry) -> doubly stochastic transitions
    3. L2+L3 (binary complementarity) -> connection i = [[0,-1],[1,0]]
    4. Graph A + connection i -> Cayley unitary U
    5. |U|^2 is automatically DS (from unitarity) AND unistochastic (by construction)
    6. L5 (domain ordering D1->...->D6) -> path-dependence -> indivisible dynamics

    The reading: this matches ALL of Barandes' axioms for quantum theory:
    - Configuration space: CHECK (from A)
    - Doubly stochastic: CHECK (from L1, confirmed by |U|^2)
    - Unistochastic: CHECK (from Cayley construction)
    - Indivisible: CHECK (from L5 path-dependence)

    The reading: therefore quantum theory is a CONSEQUENCE of the Theory of Systems,
    not an independent postulate system.
*)

Theorem grand_synthesis :
  (* the table of four halves is doubly stochastic (the reading: L1) *)
  is_DS_2x2 (1#2) (1#2) (1#2) (1#2) /\
  (* the table 9/25, 16/25 is doubly stochastic (the reading: the connection, Cayley) *)
  is_DS_2x2 (9#25) (16#25) (16#25) (9#25) /\
  (* two lists have different intermediate entries (the reading: L5, indivisibility) *)
  indivisible [1%nat;2%nat;3%nat] [1%nat;4%nat;3%nat].
Proof.
  split; [| split].
  - exact DS_uniform_2x2.
  - exact Gamma2_is_DS.
  - exact paths_indivisible.
Qed.

(** Theorem count of Parts 1-6: 27 Qed, 0 Admitted (the line said 18).  Part 7 adds 8. *)

(** ============================================================ *)
(** PART 7: WHAT THE FORMULAS OF THIS FILE HOLD                  *)
(** ============================================================ *)

(** (December 2026.)  The graph files are named without Import: the last three theorems of the
    first group tie their matrices to the numbers written into this file. *)
From ToS Require foundation.UnistochasticFromGraph.
From ToS Require foundation.GraphUnitary.
From ToS Require foundation.GraphTransitionN2.

(** A doubly stochastic 2 x 2 table is one number: the entry b, between 0 and 1.  The two tables
    of Parts 1 and 2 are its values at 1/2 and at 16/25. *)
Theorem a_doubly_stochastic_2x2_table_is_one_number : forall a b c d : Q,
  is_DS_2x2 a b c d <->
  (0 <= b /\ b <= 1 /\ a == 1 - b /\ c == b /\ d == 1 - b).
Proof.
  intros a b c d. unfold is_DS_2x2. split.
  - intros [H1 [H2 [H3 [H4 [H5 [H6 [H7 H8]]]]]]]. repeat split; lra.
  - intros [H1 [H2 [H3 [H4 H5]]]]. repeat split; lra.
Qed.

(** The sentence of Part 1 as a formula, for N = 2: a table with nonnegative entries whose rows
    sum to 1 and which keeps the uniform distribution is doubly stochastic.  For every N this is
    L1_doubly_stochastic of L1_DoublyStochastic.v; here it stands in the predicate of this file. *)
Theorem a_row_stochastic_2x2_table_that_keeps_the_uniform_is_doubly_stochastic :
  forall a b c d : Q,
  0 <= a -> 0 <= b -> 0 <= c -> 0 <= d ->
  a + b == 1 -> c + d == 1 ->
  (1 # 2) * a + (1 # 2) * c == 1 # 2 ->
  is_DS_2x2 a b c d.
Proof.
  intros a b c d Ha Hb Hc Hd R0 R1 U. unfold is_DS_2x2. repeat split; lra.
Qed.

(** The tie of the numbers 9/25, 16/25 to the graph: they are the transition table of
    GraphTransitionN2.v at theta = 1, the entrywise square of the Cayley matrix of the graph. *)
Theorem the_written_in_2x2_table_is_the_graph_transition_at_one :
  GraphTransitionN2.Gamma_graph 1 0%nat 0%nat == 9 # 25
  /\ GraphTransitionN2.Gamma_graph 1 0%nat 1%nat == 16 # 25
  /\ GraphTransitionN2.Gamma_graph 1 1%nat 0%nat == 16 # 25
  /\ GraphTransitionN2.Gamma_graph 1 1%nat 1%nat == 9 # 25.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** The numbers 4/9, 4/9, 1/9 of Part 3 are the table Gamma3 of UnistochasticFromGraph.v, the
    entrywise square of its matrix U3. *)
Theorem the_written_in_3x3_numbers_are_the_table_of_the_graph_file :
  (forall i j : nat, UnistochasticFromGraph.Gamma3 i j
     == UnistochasticFromGraph.gamma_of UnistochasticFromGraph.U3 i j)
  /\ UnistochasticFromGraph.Gamma3 0%nat 0%nat == 4 # 9
  /\ UnistochasticFromGraph.Gamma3 0%nat 1%nat == 4 # 9
  /\ UnistochasticFromGraph.Gamma3 0%nat 2%nat == 1 # 9
  /\ UnistochasticFromGraph.Gamma3 1%nat 1%nat == 1 # 9
  /\ UnistochasticFromGraph.Gamma3 1%nat 2%nat == 4 # 9
  /\ UnistochasticFromGraph.Gamma3 2%nat 2%nat == 4 # 9.
Proof.
  split; [ exact UnistochasticFromGraph.Gamma3_is_gamma_of_U3 | ].
  repeat split; vm_compute; reflexivity.
Qed.

(** The matrix U3 is the Cayley transform of the chain graph 0 - 1 - 2 (GraphUnitary.M_3 at
    theta = 1), in the convention of the case N = 2:  U3 (I - M/2) = I + M/2. *)
Definition Id3 (i j : nat) : Q := if Nat.eqb i j then 1 else 0.

Theorem the_3x3_matrix_is_the_cayley_transform_of_the_chain_graph : forall i j : nat,
  (i < 3)%nat -> (j < 3)%nat ->
  UnistochasticFromGraph.mat_prod UnistochasticFromGraph.U3
    (fun a b => Id3 a b - GraphUnitary.M_3 1 a b / 2) 3 i j
  == Id3 i j + GraphUnitary.M_3 1 i j / 2.
Proof.
  intros i j Hi Hj.
  destruct i as [|[|[|i']]]; destruct j as [|[|[|j']]]; try lia;
    vm_compute; reflexivity.
Qed.

(** What the predicate indivisible reads: two lists.  A list with two different intermediate
    entries is indivisible with itself. *)
Theorem a_history_with_two_intermediates_is_indivisible_with_itself :
  indivisible [1%nat; 2%nat; 3%nat; 4%nat] [1%nat; 2%nat; 3%nat; 4%nat].
Proof.
  exists 2%nat, 3%nat. split; [ | split ].
  - exists [1%nat], [3%nat; 4%nat]. simpl. repeat split; discriminate.
  - exists [1%nat; 2%nat], [4%nat]. simpl. repeat split; discriminate.
  - discriminate.
Qed.

Lemma the_only_intermediate_of_three : forall a b c s : nat,
  has_intermediate [a; b; c] s -> s = b.
Proof.
  intros a b c s [p [q [E [Hp Hq]]]].
  destruct p as [| x p]; [ exfalso; apply Hp; reflexivity | ].
  destruct p as [| y p].
  - simpl in E. injection E as _ E2 _. symmetry. exact E2.
  - destruct p as [| z p].
    + simpl in E. injection E as _ _ _ E4. exfalso. apply Hq. symmetry. exact E4.
    + simpl in E. injection E as _ _ _ E4. destruct p; discriminate E4.
Qed.

(** Two lists with different ends and one common intermediate entry are not indivisible. *)
Theorem histories_through_one_intermediate_are_not_indivisible :
  ~ indivisible [1%nat; 2%nat; 3%nat] [5%nat; 2%nat; 7%nat].
Proof.
  intros [s1 [s2 [H1 [H2 Hne]]]].
  apply the_only_intermediate_of_three in H1.
  apply the_only_intermediate_of_three in H2.
  apply Hne. rewrite H1, H2. reflexivity.
Qed.

(** ============================================================ *)
(** CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD            *)
(** ============================================================ *)

(** (Audit of foundation, second reading, step 44, December 2026.)
    1. Parts 1-6 hold: the predicate is_DS_2x2 on four numbers; sums of written-in fractions
       (two formulas of Part 2 stand under six names, three formulas of Part 3 under nine); two
       lists and a predicate on them.  No matrix, no Cayley transform and no connection i is in
       Parts 1-6.
    2. is_DS_2x2 is one number (a_doubly_stochastic_2x2_table_is_one_number).
    3. Part 1 as a formula: a row-stochastic table that keeps the uniform distribution is doubly
       stochastic (a_row_stochastic_2x2_table_that_keeps_the_uniform_is_doubly_stochastic; any
       N: L1_DoublyStochastic.v).  That the uniform distribution is kept is the premise; L1 is
       its reading.
    4. The numbers 9/25, 16/25 are the transition table of the graph at theta = 1
       (the_written_in_2x2_table_is_the_graph_transition_at_one).  The Cayley transform and its
       orthogonality for every theta (N = 2) and unistochastic => doubly stochastic (any N) are
       proved in GraphUnitary.v, UnistochasticFromGraph.v, GraphTransitionN2.v.
    5. The numbers of Part 3 are the table Gamma3 of UnistochasticFromGraph.v
       (the_written_in_3x3_numbers_are_the_table_of_the_graph_file); its matrix U3 is the Cayley
       transform of the chain graph (the_3x3_matrix_is_the_cayley_transform_of_the_chain_graph).
       The comment of Part 3 said: cycle graph.
    6. indivisible reads two lists: a list is indivisible with itself
       (a_history_with_two_intermediates_is_indivisible_with_itself); two lists through one
       intermediate entry are not (histories_through_one_intermediate_are_not_indivisible).
       That the two-step transition table is not the product of the one-step tables is proved
       in GraphTransitionN2.v (two_step_transition_indivisible), for N = 2.
    7. The reading: L1, the connection i (L2 + L3) and L5 give the axioms of Barandes; quantum
       theory is a consequence of the Theory of Systems.  L1, L2, L3, L5, the connection i and
       the axioms of Barandes are in no formula of this file; the chain graph -> Cayley ->
       table -> indivisibility is carried by theorems for N = 2 in GraphTransitionN2.v.
    PRICE: all 35 statements are closed under the global context. *)
