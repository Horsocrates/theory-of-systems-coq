(** * GraphLaplacianGeneral.v — the Laplacian of any finite graph

    WHAT IS PROVED
      stdlib/GraphLaplacian.v (removed on 2027-01-01) computes the entries of D - A for one path graph.  Here the Laplacian is
      given for every graph of Graph.v (an edge (u, v) is read without direction: it joins u and v):
        - every row sums to zero                                         [laplacian_row_sum_zero]
        - the matrix is symmetric                                        [laplacian_symmetric]
        - its quadratic form is the sum of squares of differences over the edges
              x . Lx = sum over edges (x_u - x_v)^2                      [laplacian_energy]
          so it is never negative, and every rational eigenvalue is non-negative
                                                                         [eigenvalues_are_nonnegative]
        - the form is zero exactly when x is constant along every path   [zero_energy_is_constant_on_parts]
        - the graph is connected exactly when only constant vectors have zero energy
                                                                         [connected_iff_only_constants]
      The last statement is what the second eigenvalue ("algebraic connectivity") measures, said without
      the eigenvalue itself, which need not be rational.

    E/R/R
      Rules    the relation of adjacency; D - A, the degree minus the neighbour
      Roles    "potential" x: one value at every vertex; "energy" of a potential
      Elements the entries of the matrix and the values of the form: rational, computed
      P4       connectedness is read from finitely many rational equations

    STATUS: 18 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates (audit of the tome, Part XVII) | Date: December 2026 *)

From Stdlib Require Import PeanoNat QArith Lqa Lia List Bool Setoid Morphisms.
From ToS Require Import stdlib.Graph.
From ToS Require Import stdlib.FiniteSums.
From ToS Require Import stdlib.GraphReachability.
Import ListNotations.
Open Scope Q_scope.

(** What one edge (a, b) adds to the entry (i, j). *)
Definition edge_entry (e : nat * nat) (i j : nat) : Q :=
  let (a, b) := e in
  (if (Nat.eqb i a && Nat.eqb j a)%bool then 1 else 0) + (if (Nat.eqb i b && Nat.eqb j b)%bool then 1 else 0)
  - (if (Nat.eqb i a && Nat.eqb j b)%bool then 1 else 0) - (if (Nat.eqb i b && Nat.eqb j a)%bool then 1 else 0).

(** THE LAPLACIAN of a graph: the sum of the entries of its edges. *)
Definition laplacian (g : Graph) (i j : nat) : Q := lsum (fun e => edge_entry e i j) (g_edges g).

(** Degree and adjacency without direction; D - A. *)
Definition joins (e : nat * nat) (i j : nat) : Q :=
  let (a, b) := e in
  (if (Nat.eqb i a && Nat.eqb j b)%bool then 1 else 0) + (if (Nat.eqb i b && Nat.eqb j a)%bool then 1 else 0).
Definition touches (e : nat * nat) (i : nat) : Q :=
  let (a, b) := e in (if Nat.eqb i a then 1 else 0) + (if Nat.eqb i b then 1 else 0).
Definition adjacency (g : Graph) (i j : nat) : Q := lsum (fun e => joins e i j) (g_edges g).
Definition degree (g : Graph) (i : nat) : Q := lsum (fun e => touches e i) (g_edges g).

Theorem laplacian_is_degree_minus_adjacency : forall g i j,
  laplacian g i j == (if Nat.eqb i j then degree g i else 0) - adjacency g i j.
Proof.
  intros g i j. unfold laplacian, adjacency, degree.
  destruct (Nat.eqb_spec i j) as [-> | Hne].
  - rewrite <- lsum_minus. apply lsum_ext. intros [a b] _. unfold edge_entry, joins, touches.
    destruct (Nat.eqb_spec j a); destruct (Nat.eqb_spec j b); simpl; ring.
  - setoid_replace (0 - lsum (fun e => joins e i j) (g_edges g))
      with (lsum (fun e => 0 - joins e i j) (g_edges g)) by (rewrite lsum_minus, lsum_zero; ring).
    apply lsum_ext. intros [a b] _. unfold edge_entry, joins.
    destruct (Nat.eqb_spec i a); destruct (Nat.eqb_spec i b);
      destruct (Nat.eqb_spec j a); destruct (Nat.eqb_spec j b); subst; simpl; try contradiction; ring.
Qed.

Theorem laplacian_symmetric : forall g i j, laplacian g i j == laplacian g j i.
Proof.
  intros g i j. apply lsum_ext. intros [a b] _. unfold edge_entry.
  destruct (Nat.eqb i a); destruct (Nat.eqb i b); destruct (Nat.eqb j a); destruct (Nat.eqb j b); simpl; ring.
Qed.

(** The value of the matrix at a potential. *)
Definition apply_laplacian (g : Graph) (x : nat -> Q) (i : nat) : Q :=
  lsum (fun j => laplacian g i j * x j) (g_nodes g).

Lemma indicator_sum : forall (x : nat -> Q) l a, NoDup l -> In a l ->
  lsum (fun j => (if Nat.eqb j a then 1 else 0) * x j) l == x a.
Proof.
  intros x l a Hn Ha. rewrite <- (lsum_indicator x l a Hn Ha). apply lsum_ext. intros j _.
  destruct (Nat.eqb j a); ring.
Qed.

(** One edge at a potential: the difference of the values at its ends. *)
Lemma edge_row : forall (x : nat -> Q) l a b i, NoDup l -> In a l -> In b l ->
  lsum (fun j => edge_entry (a, b) i j * x j) l ==
  ((if Nat.eqb i a then 1 else 0) - (if Nat.eqb i b then 1 else 0)) * (x a - x b).
Proof.
  intros x l a b i Hn Ha Hb.
  rewrite (lsum_ext _ _ (fun j =>
     ((if Nat.eqb i a then 1 else 0) - (if Nat.eqb i b then 1 else 0)) * ((if Nat.eqb j a then 1 else 0) * x j)
     + ((if Nat.eqb i b then 1 else 0) - (if Nat.eqb i a then 1 else 0)) * ((if Nat.eqb j b then 1 else 0) * x j))).
  - rewrite lsum_plus, !lsum_scale, !indicator_sum by assumption. ring.
  - intros j _. unfold edge_entry.
    destruct (Nat.eqb i a); destruct (Nat.eqb i b); destruct (Nat.eqb j a); destruct (Nat.eqb j b); simpl; ring.
Qed.

Section Graphs.

Variable g : Graph.
Hypothesis Hg : well_formed g.
Hypothesis Hnodes : NoDup (g_nodes g).

Lemma apply_laplacian_edges : forall x i,
  apply_laplacian g x i ==
  lsum (fun e => ((if Nat.eqb i (fst e) then 1 else 0) - (if Nat.eqb i (snd e) then 1 else 0))
                 * (x (fst e) - x (snd e))) (g_edges g).
Proof.
  intros x i. unfold apply_laplacian, laplacian.
  rewrite (lsum_ext _ _ (fun j => lsum (fun e => edge_entry e i j * x j) (g_edges g)))
    by (intros j _; symmetry; apply lsum_scale_r).
  rewrite lsum_swap. apply lsum_ext. intros [a b] He. destruct (Hg _ _ He) as [Ha Hb].
  simpl. apply edge_row; assumption.
Qed.

(** THE CONSERVATION: every row sums to zero. *)
Theorem laplacian_row_sum_zero : forall i, lsum (fun j => laplacian g i j) (g_nodes g) == 0.
Proof.
  intro i. rewrite (lsum_ext _ _ (fun j => laplacian g i j * 1)) by (intros; ring).
  change (apply_laplacian g (fun _ => 1) i == 0). rewrite apply_laplacian_edges.
  rewrite (lsum_ext _ _ (fun _ => 0)) by (intros; ring). apply lsum_zero.
Qed.

(** The whole of x flows nowhere: the values of Lx sum to zero. *)
Theorem laplacian_total_zero : forall x, lsum (fun i => apply_laplacian g x i) (g_nodes g) == 0.
Proof.
  intro x. unfold apply_laplacian. rewrite lsum_swap.
  rewrite (lsum_ext _ _ (fun _ => 0)); [ apply lsum_zero | ]. intros j _.
  rewrite lsum_scale_r, (lsum_ext _ _ (fun i => laplacian g j i)) by (intros; apply laplacian_symmetric).
  rewrite laplacian_row_sum_zero. ring.
Qed.

Definition energy (x : nat -> Q) : Q := lsum (fun i => x i * apply_laplacian g x i) (g_nodes g).

(** THE FORM OF THE LAPLACIAN is the sum of squares of the differences along the edges. *)
Theorem laplacian_energy : forall x,
  energy x == lsum (fun e => (x (fst e) - x (snd e)) * (x (fst e) - x (snd e))) (g_edges g).
Proof.
  intro x. unfold energy.
  rewrite (lsum_ext _ _ (fun i => lsum (fun e =>
     x i * (((if Nat.eqb i (fst e) then 1 else 0) - (if Nat.eqb i (snd e) then 1 else 0))
            * (x (fst e) - x (snd e)))) (g_edges g)))
    by (intros i _; rewrite apply_laplacian_edges, lsum_scale; reflexivity).
  rewrite lsum_swap. apply lsum_ext. intros [a b] He. destruct (Hg _ _ He) as [Ha Hb]. simpl.
  rewrite (lsum_ext _ _ (fun i => ((if Nat.eqb i a then 1 else 0) * x i - (if Nat.eqb i b then 1 else 0) * x i)
                                  * (x a - x b))) by (intros; ring).
  rewrite lsum_scale_r, lsum_minus, !indicator_sum by assumption. reflexivity.
Qed.

Corollary energy_nonneg : forall x, 0 <= energy x.
Proof. intro x. rewrite laplacian_energy. apply lsum_nonneg. intros. apply Qsq_nonneg_l. Qed.

(** A rational eigenvalue is not negative. *)
Theorem eigenvalues_are_nonnegative : forall lam x,
  (forall i, In i (g_nodes g) -> apply_laplacian g x i == lam * x i) ->
  (exists i, In i (g_nodes g) /\ ~ x i == 0) -> 0 <= lam.
Proof.
  intros lam x Hx [i [Hi Hne]].
  assert (E : energy x == lam * lsum (fun j => x j * x j) (g_nodes g)).
  { unfold energy. rewrite <- lsum_scale. apply lsum_ext. intros j Hj. rewrite (Hx j Hj). ring. }
  pose proof (energy_nonneg x) as H. rewrite E in H.
  assert (Hpos : 0 < lsum (fun j => x j * x j) (g_nodes g)).
  { apply Qnot_le_lt. intro K.
    assert (Z : lsum (fun j => x j * x j) (g_nodes g) == 0).
    { apply Qle_antisym; [ exact K | apply lsum_nonneg; intros; apply Qsq_nonneg_l ]. }
    apply Hne. exact (lsum_squares_zero nat x (g_nodes g) Z i Hi). }
  destruct (Qlt_le_dec lam 0) as [Hl | Hl]; [ exfalso | exact Hl ].
  assert (lam * lsum (fun j => x j * x j) (g_nodes g) < 0); [ | lra ].
  setoid_replace 0 with (0 * lsum (fun j => x j * x j) (g_nodes g)) by ring.
  apply Qmult_lt_compat_r; assumption.
Qed.

(** Two vertices in one part of the graph: joined by edges taken without direction. *)
Inductive joined : nat -> nat -> Prop :=
| joined_refl : forall u, joined u u
| joined_fwd : forall u v w, In (u, v) (g_edges g) -> joined v w -> joined u w
| joined_bwd : forall u v w, In (v, u) (g_edges g) -> joined v w -> joined u w.

(** ZERO ENERGY is being constant on every part. *)
Theorem zero_energy_is_constant_on_parts : forall x,
  energy x == 0 <-> forall u v, joined u v -> x u == x v.
Proof.
  intro x. rewrite laplacian_energy. split.
  - intros H u v Huv.
    assert (Hd : forall a b, In (a, b) (g_edges g) -> x a == x b).
    { intros a b He. pose proof (lsum_squares_zero _ (fun e => x (fst e) - x (snd e)) _ H (a, b) He) as K.
      simpl in K. lra. }
    induction Huv as [u | u v w He _ IH | u v w He _ IH]; [ reflexivity | | ].
    + rewrite (Hd _ _ He). exact IH.
    + rewrite <- (Hd _ _ He). exact IH.
  - intro H. rewrite (lsum_ext _ _ (fun _ => 0)); [ apply lsum_zero | ]. intros [a b] He. simpl.
    rewrite (H a b); [ ring | ]. eapply joined_fwd; [ exact He | constructor ].
Qed.

Definition connected : Prop := forall u v, In u (g_nodes g) -> In v (g_nodes g) -> joined u v.

Corollary connected_gives_only_constants : connected -> forall x, energy x == 0 ->
  forall u v, In u (g_nodes g) -> In v (g_nodes g) -> x u == x v.
Proof. intros Hc x Hx u v Hu Hv. apply (zero_energy_is_constant_on_parts x); [ exact Hx | apply Hc; assumption ]. Qed.

(** The graph with every edge taken in both directions: its search (Graph.v) finds the parts of g. *)
Definition both_ways : Graph := mkGraph (g_nodes g) (g_edges g ++ map (fun e => (snd e, fst e)) (g_edges g)).

Lemma both_ways_edge : forall u v, In (u, v) (g_edges both_ways) <-> In (u, v) (g_edges g) \/ In (v, u) (g_edges g).
Proof.
  intros u v. unfold both_ways. cbn [g_edges]. rewrite in_app_iff, in_map_iff. split.
  - intros [H | [[a b] [E H]]]; [ left; exact H | ]. simpl in E. injection E as <- <-. right. exact H.
  - intros [H | H]; [ left; exact H | right; exists (v, u); split; [ reflexivity | exact H ] ].
Qed.

Lemma both_ways_well_formed : well_formed both_ways.
Proof.
  intros u v H. apply both_ways_edge in H. destruct H as [H | H]; destruct (Hg _ _ H); split; assumption.
Qed.

Lemma joined_is_path : forall u v, joined u v <-> path both_ways u v.
Proof.
  intros u v. split.
  - induction 1 as [u | u w v He _ [p Hp] | u w v He _ [p Hp]].
    + exists []. constructor.
    + exists (w :: p). econstructor; [ apply both_ways_edge; left; exact He | exact Hp ].
    + exists (w :: p). econstructor; [ apply both_ways_edge; right; exact He | exact Hp ].
  - intros [p Hp]. induction Hp as [u | u w p v He _ IH]; [ constructor | ].
    apply both_ways_edge in He. destruct He as [He | He]; [ eapply joined_fwd | eapply joined_bwd ]; eassumption.
Qed.

Corollary joined_is_decided : forall u v, {joined u v} + {~ joined u v}.
Proof.
  intros u v. destruct (reachability_is_decided both_ways u v both_ways_well_formed) as [H | H].
  - left. apply joined_is_path. exact H.
  - right. intro K. apply H, joined_is_path. exact K.
Qed.

Lemma joined_trans : forall u v w, joined u v -> joined v w -> joined u w.
Proof. intros u v w H. induction H; intro K; [ exact K | eapply joined_fwd | eapply joined_bwd ]; eauto. Qed.

(** CONNECTEDNESS READ FROM THE LAPLACIAN: a graph is connected exactly when only the potentials
    constant on all vertices have zero energy. *)
Theorem connected_iff_only_constants :
  connected <-> (forall x, energy x == 0 -> forall u v, In u (g_nodes g) -> In v (g_nodes g) -> x u == x v).
Proof.
  split; [ exact connected_gives_only_constants | ].
  intros H u v Hu Hv.
  set (x := fun w => if joined_is_decided u w then 1 else 0 : Q).
  assert (Hx : energy x == 0).
  { apply zero_energy_is_constant_on_parts. intros a b Hab. unfold x.
    destruct (joined_is_decided u a) as [Ha | Ha]; destruct (joined_is_decided u b) as [Hb | Hb];
      try reflexivity; exfalso.
    - apply Hb. eapply joined_trans; eassumption.
    - apply Ha. apply joined_trans with b; [ exact Hb | ].
      clear -Hab. induction Hab as [u | u v w He H IH | u v w He H IH]; [ constructor | | ].
      + apply joined_trans with v; [ exact IH | eapply joined_bwd; [ exact He | constructor ] ].
      + apply joined_trans with v; [ exact IH | eapply joined_fwd; [ exact He | constructor ] ]. }
  specialize (H x Hx u v Hu Hv). unfold x in H.
  destruct (joined_is_decided u u) as [_ | N]; [ | exfalso; apply N; constructor ].
  destruct (joined_is_decided u v) as [Y | _]; [ exact Y | exfalso; lra ].
Qed.

End Graphs.
