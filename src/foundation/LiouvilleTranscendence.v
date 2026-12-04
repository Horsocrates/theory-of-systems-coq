(** * LiouvilleTranscendence.v — Full Constructive Liouville Theorem,
      Newton–Pell Saturation, and 0-Axiom Transcendence of L = Σ 1/2^(k!)

    Elements: integer polynomial lists cs; rational stages lsum n = lnum n / qden n;
              Newton–Pell dyadic approximants (x_k, y_k)
    Roles:    algebraic process = role-limit tamed by a finite polynomial rule P(x)=0;
              transcendental process = role-limit beyond ALL finite polynomial rules
    Rules:    (1) Bezout–phom identity: q^d · P(x) = (q·x - p)·Q(x) + phom(P,p,q);
              (2) Liouville Diophantine barrier: |R_k - p/q| >= 1 / (2M · q^d)
                  (saturated at d = 2 by Newton = Pell doubling with rate 1/4^(2^k));
              (3) Liouville transcendence: lsum beats 1/q_n^n for all n, hence NO
                  nontrivial polynomial in Z[x] vanishes along any R ~~ lsum.

    Closes the cited classical step in LiouvilleBeyondAlgebraic.v and unifies it with
    H1AlgebraicElement.v and ProcessCore.v — 100% constructively (0 axioms, no classic,
    no L4_witness).

    STATUS: 51 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import ZArith Znumtheory QArith Qabs Lia Lqa List Arith Factorial Wf_nat Setoid Morphisms.
From ToS Require Import algebra.RationalRootTest.
From ToS Require Import foundation.H1AlgebraicElement.
From ToS Require Import foundation.LiouvilleBeyondAlgebraic.
From ToS Require Import process.ProcessCore.
Import ListNotations.

Open Scope Q_scope.

(* ===================================================================== *)
(*  Helpers: Non-negative Q multiplication compatibility & Z powers      *)
(* ===================================================================== *)

Lemma qmult_le_compat_l : forall x y z : Q,
  x <= y -> 0 <= z -> z * x <= z * y.
Proof.
  intros x y z Hxy Hz.
  rewrite (Qmult_comm z x), (Qmult_comm z y).
  apply Qmult_le_compat_r; assumption.
Qed.

Lemma qabs_inject_Z_nonzero : forall z : Z,
  z <> 0%Z -> 1 <= Qabs (inject_Z z).
Proof.
  intros z Hz. unfold Qabs, inject_Z, Qle; simpl; lia.
Qed.

Lemma inject_Z_pos : forall z : Z, (0 < z)%Z -> 0 < inject_Z z.
Proof. intros z Hz. unfold Qlt, inject_Z; simpl; lia. Qed.

Lemma inject_Z_le_iff : forall a b : Z, (a <= b)%Z -> inject_Z a <= inject_Z b.
Proof. intros a b Hab. unfold Qle, inject_Z; simpl; lia. Qed.

Lemma inject_Z_lt_iff : forall a b : Z, (a < b)%Z -> inject_Z a < inject_Z b.
Proof. intros a b Hab. unfold Qlt, inject_Z; simpl; lia. Qed.

Lemma zpow_pos : forall (q : Z) (n : nat),
  (0 < q)%Z -> (0 < zpow q n)%Z.
Proof.
  intros q n Hq. induction n as [| k IH]; simpl; lia.
Qed.

Lemma zpow_mul : forall (a b : Z) (n : nat),
  zpow (a * b) n = (zpow a n * zpow b n)%Z.
Proof.
  intros a b n. induction n as [| k IH]; simpl; [ ring | rewrite IH; ring ].
Qed.

Lemma zpow_mono_exp : forall (q : Z) (d n : nat),
  (1 <= q)%Z -> (d <= n)%nat -> (zpow q d <= zpow q n)%Z.
Proof.
  intros q d n Hq Hdn.
  induction Hdn as [| m Hdm IH].
  - lia.
  - simpl. pose proof (zpow_pos q m ltac:(lia)). nia.
Qed.

Lemma zpow_eq_z_pow : forall (q : Z) (n : nat),
  zpow q n = (q ^ Z.of_nat n)%Z.
Proof.
  intros q n. induction n as [| k IH].
  - simpl. reflexivity.
  - replace (Z.of_nat (S k)) with (Z.succ (Z.of_nat k)) by lia.
    rewrite Z.pow_succ_r by lia.
    simpl. rewrite IH. reflexivity.
Qed.

(* ===================================================================== *)
(*  Part I: Polynomial Evaluation over Q and Exact Bezout–phom Identity   *)
(* ===================================================================== *)

Fixpoint pevalQ (cs : list Z) (x : Q) : Q :=
  match cs with
  | [] => 0
  | a0 :: rest => inject_Z a0 + x * pevalQ rest x
  end.

Lemma pevalQ_proper : forall cs x y, x == y -> pevalQ cs x == pevalQ cs y.
Proof.
  induction cs as [| a0 rest IH]; intros x y Hxy; simpl.
  - lra.
  - pose proof (IH x y Hxy). nra.
Qed.

Fixpoint qpow_nat (q : Q) (n : nat) : Q :=
  match n with
  | O => 1
  | S k => q * qpow_nat q k
  end.

Lemma qpow_nat_inject_Z : forall (q : Z) (n : nat),
  qpow_nat (inject_Z q) n == inject_Z (zpow q n).
Proof.
  intros q n. induction n as [| k IH]; simpl.
  - reflexivity.
  - rewrite IH, <- inject_Z_mult. reflexivity.
Qed.

Fixpoint paddZ (u v : list Z) : list Z :=
  match u, v with
  | [], w => w
  | w, [] => w
  | a :: u', b :: v' => (a + b)%Z :: paddZ u' v'
  end.

Definition pscaleZ (c : Z) (u : list Z) : list Z :=
  map (Z.mul c) u.

Lemma pevalQ_paddZ : forall u v x,
  pevalQ (paddZ u v) x == pevalQ u x + pevalQ v x.
Proof.
  induction u as [| a u' IH]; intros [| b v'] x; simpl; try ring.
  rewrite inject_Z_plus, IH. ring.
Qed.

Lemma pevalQ_pscaleZ : forall c u x,
  pevalQ (pscaleZ c u) x == inject_Z c * pevalQ u x.
Proof.
  intros c u. induction u as [| a u' IH]; intro x; simpl.
  - ring.
  - rewrite inject_Z_mult, IH. ring.
Qed.

(** Integer synthetic division of (a0 :: rest) by (q*x - p). *)
Fixpoint pdiv_lin (cs : list Z) (p q : Z) : list Z :=
  match cs with
  | [] => []
  | [_] => []
  | _ :: rest =>
      paddZ (pscaleZ (zpow q (length rest - 1)) rest)
            (pscaleZ p (pdiv_lin rest p q))
  end.

Lemma length_paddZ_ge : forall u v,
  (length v <= length u)%nat -> length (paddZ u v) = length u.
Proof.
  induction u as [| a u' IH]; intros [| b v'] Hlen; simpl in *; try lia.
  f_equal. apply IH. lia.
Qed.

Lemma length_pscaleZ : forall c u, length (pscaleZ c u) = length u.
Proof. intros c u. unfold pscaleZ. apply length_map. Qed.

Lemma length_pdiv_lin : forall cs p q,
  length (pdiv_lin cs p q) = (length cs - 1)%nat.
Proof.
  induction cs as [| a0 [| a1 rest'] IH]; intros p q.
  - reflexivity.
  - reflexivity.
  - remember (a1 :: rest') as rest eqn:Hrest.
    assert (Hstep : pdiv_lin (a0 :: rest) p q =
      paddZ (pscaleZ (zpow q (length rest - 1)) rest)
            (pscaleZ p (pdiv_lin rest p q))) by (subst rest; reflexivity).
    rewrite Hstep, length_paddZ_ge.
    + rewrite length_pscaleZ. subst rest. simpl. lia.
    + rewrite !length_pscaleZ, IH. subst rest. simpl. lia.
Qed.

(** ★ THE MASTER BEZOUT–PHOM IDENTITY:
      q^d · P(x) == (q·x - p) · Q(x) + phom(P, p, q). *)
Theorem bezout_phom_identity : forall (a0 : Z) (rest : list Z) (p q : Z) (x : Q),
  qpow_nat (inject_Z q) (length rest) * pevalQ (a0 :: rest) x ==
    (inject_Z q * x - inject_Z p) * pevalQ (pdiv_lin (a0 :: rest) p q) x +
    inject_Z (phom (a0 :: rest) p q).
Proof.
  intros a0 rest. revert a0.
  induction rest as [| a1 rest' IH]; intros a0 p q x.
  - cbn [length qpow_nat pevalQ phom pdiv_lin zpow].
    rewrite inject_Z_plus, !inject_Z_mult. simpl. ring.
  - remember (a1 :: rest') as rest eqn:Hrest.
    assert (Hdiv : pdiv_lin (a0 :: rest) p q =
      paddZ (pscaleZ (zpow q (length rest - 1)) rest)
            (pscaleZ p (pdiv_lin rest p q))) by (subst rest; reflexivity).
    assert (Hpeval : pevalQ (a0 :: rest) x = inject_Z a0 + x * pevalQ rest x)
      by reflexivity.
    assert (Hphom : phom (a0 :: rest) p q = (a0 * zpow q (length rest) + p * phom rest p q)%Z)
      by reflexivity.
    rewrite Hdiv, Hpeval, Hphom, pevalQ_paddZ, !pevalQ_pscaleZ.
    assert (Hlen : length rest = S (length rest')) by (subst rest; reflexivity).
    rewrite Hlen.
    replace (S (length rest') - 1)%nat with (length rest') by lia.
    change (qpow_nat (inject_Z q) (S (length rest')))
      with (inject_Z q * qpow_nat (inject_Z q) (length rest')).
    change (zpow q (S (length rest'))) with (q * zpow q (length rest'))%Z.
    rewrite inject_Z_plus, !inject_Z_mult, <- !qpow_nat_inject_Z.
    specialize (IH a1 p q x).
    rewrite <- Hrest in IH.
    transitivity
      (inject_Z q * qpow_nat (inject_Z q) (length rest') * inject_Z a0 +
       inject_Z q * x * (qpow_nat (inject_Z q) (length rest') * pevalQ rest x));
      [ ring | ].
    rewrite IH. ring.
Qed.

Corollary phom_clears_pevalQ : forall (a0 : Z) (rest : list Z) (p q : Z),
  ~ inject_Z q == 0 ->
  qpow_nat (inject_Z q) (length rest) * pevalQ (a0 :: rest) (inject_Z p / inject_Z q) ==
    inject_Z (phom (a0 :: rest) p q).
Proof.
  intros a0 rest p q Hq.
  rewrite (bezout_phom_identity a0 rest p q (inject_Z p / inject_Z q)).
  assert (Hz : inject_Z q * (inject_Z p / inject_Z q) - inject_Z p == 0) by (field; exact Hq).
  rewrite Hz. ring.
Qed.

Lemma nonroot_pevalQ_lower_bound : forall (a0 : Z) (rest : list Z) (p q : Z),
  (0 < q)%Z ->
  phom (a0 :: rest) p q <> 0%Z ->
  1 / inject_Z (zpow q (length rest)) <=
    Qabs (pevalQ (a0 :: rest) (inject_Z p / inject_Z q)).
Proof.
  intros a0 rest p q Hq Hnz.
  assert (HqQ : 0 < inject_Z q) by (unfold Qlt, inject_Z; simpl; lia).
  assert (Hqne : ~ inject_Z q == 0) by lra.
  pose proof (zpow_pos q (length rest) Hq) as Hzp.
  assert (HzpQ : 0 < inject_Z (zpow q (length rest)))
    by (unfold Qlt, inject_Z; simpl; lia).
  pose proof (phom_clears_pevalQ a0 rest p q Hqne) as Hcl.
  rewrite qpow_nat_inject_Z in Hcl.
  pose proof (qabs_inject_Z_nonzero (phom (a0 :: rest) p q) Hnz) as Habs1.
  assert (Habs_cl :
    Qabs (inject_Z (zpow q (length rest)) *
          pevalQ (a0 :: rest) (inject_Z p / inject_Z q)) ==
    Qabs (inject_Z (phom (a0 :: rest) p q))).
  { apply Qabs_wd. exact Hcl. }
  rewrite Qabs_Qmult in Habs_cl.
  rewrite (Qabs_pos (inject_Z (zpow q (length rest)))) in Habs_cl by lra.
  assert (Hmul : 1 <= inject_Z (zpow q (length rest)) *
                      Qabs (pevalQ (a0 :: rest) (inject_Z p / inject_Z q))) by lra.
  apply Qmult_le_l with (z := inject_Z (zpow q (length rest))); [ exact HzpQ | ].
  assert (Hlhs : inject_Z (zpow q (length rest)) * (1 / inject_Z (zpow q (length rest))) == 1)
    by (field; lra).
  lra.
Qed.

(* ===================================================================== *)
(*  Explicit Polynomial Bound and Lipschitz Constant on [-B, B]           *)
(* ===================================================================== *)

Fixpoint pbound (cs : list Z) (B : Q) : Q :=
  match cs with
  | [] => 0
  | a0 :: rest => Qabs (inject_Z a0) + B * pbound rest B
  end.

Lemma pbound_nonneg : forall cs B, 0 <= B -> 0 <= pbound cs B.
Proof.
  induction cs as [| a0 rest IH]; intros B HB; cbn [pbound].
  - lra.
  - specialize (IH B HB).
    pose proof (Qabs_nonneg (inject_Z a0)).
    assert (0 <= B * pbound rest B) by (apply Qmult_le_0_compat; lra).
    lra.
Qed.

Lemma pevalQ_bound : forall cs B x,
  0 <= B -> Qabs x <= B -> Qabs (pevalQ cs x) <= pbound cs B.
Proof.
  induction cs as [| a0 rest IH]; intros B x HB Hx; cbn [pevalQ pbound].
  - rewrite Qabs_pos; lra.
  - apply Qle_trans with (Qabs (inject_Z a0) + Qabs (x * pevalQ rest x)).
    + apply Qabs_triangle.
    + rewrite Qabs_Qmult.
      specialize (IH B x HB Hx).
      assert (Hmul : Qabs x * Qabs (pevalQ rest x) <= B * pbound rest B).
      { apply Qle_trans with (B * Qabs (pevalQ rest x)).
        - apply Qmult_le_compat_r; [ exact Hx | apply Qabs_nonneg ].
        - apply qmult_le_compat_l; [ exact IH | exact HB ]. }
      lra.
Qed.

Fixpoint plip (cs : list Z) (B : Q) : Q :=
  match cs with
  | [] => 0
  | _ :: rest => pbound rest B + B * plip rest B
  end.

Lemma plip_nonneg : forall cs B, 0 <= B -> 0 <= plip cs B.
Proof.
  induction cs as [| a0 rest IH]; intros B HB; cbn [plip].
  - lra.
  - pose proof (pbound_nonneg rest B HB).
    specialize (IH B HB).
    assert (0 <= B * plip rest B) by (apply Qmult_le_0_compat; lra).
    lra.
Qed.

Lemma pevalQ_lipschitz : forall cs B x y,
  0 <= B -> Qabs x <= B -> Qabs y <= B ->
  Qabs (pevalQ cs x - pevalQ cs y) <= plip cs B * Qabs (x - y).
Proof.
  induction cs as [| a0 rest IH]; intros B x y HB Hx Hy; cbn [pevalQ plip].
  - assert (Hz : 0 - 0 == 0) by ring. rewrite Hz, Qabs_pos; lra.
  - assert (Hdecomp :
      inject_Z a0 + x * pevalQ rest x - (inject_Z a0 + y * pevalQ rest y) ==
      (x - y) * pevalQ rest x + y * (pevalQ rest x - pevalQ rest y)) by ring.
    rewrite (Qabs_wd _ _ Hdecomp).
    apply Qle_trans with
      (Qabs ((x - y) * pevalQ rest x) + Qabs (y * (pevalQ rest x - pevalQ rest y))).
    + apply Qabs_triangle.
    + rewrite !Qabs_Qmult.
      pose proof (pevalQ_bound rest B x HB Hx) as Hbx.
      specialize (IH B x y HB Hx Hy).
      assert (Ht1 : Qabs (x - y) * Qabs (pevalQ rest x) <= pbound rest B * Qabs (x - y)).
      { rewrite Qmult_comm. apply Qmult_le_compat_r; [ exact Hbx | apply Qabs_nonneg ]. }
      assert (Ht2 : Qabs y * Qabs (pevalQ rest x - pevalQ rest y) <=
                    B * (plip rest B * Qabs (x - y))).
      { apply Qle_trans with (B * Qabs (pevalQ rest x - pevalQ rest y)).
        - apply Qmult_le_compat_r; [ exact Hy | apply Qabs_nonneg ].
        - apply qmult_le_compat_l; [ exact IH | exact HB ]. }
      lra.
Qed.

(* ===================================================================== *)
(*  Part II: Constructive Process Liouville Diophantine Barrier           *)
(* ===================================================================== *)

(** Homogeneity of phom under scaling (g*p, g*q) -> g^d * phom(p, q). *)
Lemma phom_scale : forall (a0 : Z) (rest : list Z) (g p q : Z),
  phom (a0 :: rest) (g * p) (g * q) = (zpow g (length rest) * phom (a0 :: rest) p q)%Z.
Proof.
  intros a0 rest. revert a0.
  induction rest as [| a1 rest' IH]; intros a0 g p q.
  - cbn [phom length zpow]. ring.
  - remember (a1 :: rest') as rest eqn:Hrest.
    change (phom (a0 :: rest) (g * p) (g * q))
      with (a0 * zpow (g * q) (length rest) + (g * p) * phom rest (g * p) (g * q))%Z.
    change (phom (a0 :: rest) p q)
      with (a0 * zpow q (length rest) + p * phom rest p q)%Z.
    rewrite zpow_mul.
    specialize (IH a1 g p q). rewrite <- Hrest in IH.
    rewrite IH.
    assert (Hlen : length rest = S (length rest')) by (subst rest; reflexivity).
    rewrite Hlen. simpl zpow. ring.
Qed.

(** If ~ AlgElement (a0 :: rest), then phom is non-zero on EVERY (p, q) with q > 0
    (even unreduced pairs, via GCD extraction!). *)
Lemma no_alg_element_phom_nonzero : forall (a0 : Z) (rest : list Z) (p q : Z),
  ~ AlgElement (a0 :: rest) ->
  (0 < q)%Z ->
  phom (a0 :: rest) p q <> 0%Z.
Proof.
  intros a0 rest p q Hno Hq Hzero.
  apply Hno.
  set (g := Z.gcd p q).
  pose proof (Zgcd_is_gcd p q) as Hgcd.
  fold g in Hgcd.
  pose proof (Z.gcd_nonneg p q) as Hgnn. fold g in Hgnn.
  assert (Hgpos : (0 < g)%Z).
  { assert (g = 0 \/ 0 < g)%Z as [Hg0 | Hgp] by lia; [ | exact Hgp ].
    destruct Hgcd as [_ [kq Hkq] _]. subst g. lia. }
  destruct Hgcd as [[p' Hp'] [q' Hq'] Hgmax].
  assert (Hp_eq : p = (g * p')%Z) by lia.
  assert (Hq_eq : q = (g * q')%Z) by lia.
  assert (Hq'pos : (0 < q')%Z) by nia.
  assert (Hrp : rel_prime p' q').
  { apply Zis_gcd_intro; [ apply Z.divide_1_l | apply Z.divide_1_l | ].
    intros d [dp Hdp] [dq Hdq].
    assert (Hdgp : (g * d | p)%Z) by (exists dp; lia).
    assert (Hdgq : (g * d | q)%Z) by (exists dq; lia).
    destruct (Hgmax (g * d)%Z Hdgp Hdgq) as [k Hk].
    exists k. nia. }
  rewrite Hp_eq, Hq_eq, phom_scale in Hzero.
  pose proof (zpow_pos g (length rest) Hgpos) as Hzg.
  assert (Hz' : phom (a0 :: rest) p' q' = 0%Z) by nia.
  exists p', q'. unfold rat_root. split; [ lia | split; assumption ].
Qed.

(** R is an algebraic root process of cs if P(R_k) -> 0. *)
Definition is_alg_root_process (cs : list Z) (R : RealProcess) : Prop :=
  apply_to_process (pevalQ cs) R ~~ const_process 0.

(** ★★ CONSTRUCTIVE PROCESS LIOUVILLE THEOREM (0 axioms):
    If R is bounded by B and P(R_k) -> 0 for an irrational polynomial P of degree d
    (~ AlgElement P), then for EVERY rational p/q in [-B, B] with q > 0, eventually
    |R_k - p/q| >= 1 / (2 * (plip P B + 1) * q^d). *)
Theorem process_liouville_barrier :
  forall (a0 : Z) (rest : list Z) (R : RealProcess) (B : Q),
    0 <= B ->
    (forall k, Qabs (R k) <= B) ->
    ~ AlgElement (a0 :: rest) ->
    is_alg_root_process (a0 :: rest) R ->
    forall (p q : Z),
      (0 < q)%Z ->
      Qabs (inject_Z p / inject_Z q) <= B ->
      exists N : nat, forall k : nat,
        (N <= k)%nat ->
        1 / (2 * (plip (a0 :: rest) B + 1) * inject_Z (zpow q (length rest))) <=
          Qabs (R k - inject_Z p / inject_Z q).
Proof.
  intros a0 rest R B HB Hbd Hno Hroot p q Hq HpqB.
  set (cs := a0 :: rest).
  fold cs in Hroot.
  set (M := plip cs B + 1).
  set (qd := inject_Z (zpow q (length rest))).
  pose proof (plip_nonneg cs B HB) as Hlip.
  assert (HMpos : 0 < M) by (unfold M; lra).
  pose proof (zpow_pos q (length rest) Hq) as Hzp.
  assert (Hqdpos : 0 < qd) by (unfold qd, Qlt, inject_Z; simpl; lia).
  assert (Heps : 0 < 1 / (2 * qd)).
  { unfold Qdiv. apply Qmult_lt_0_compat; [ lra | apply Qinv_lt_0_compat; lra ]. }
  destruct (Hroot (1 / (2 * qd)) Heps) as [N HN].
  exists N. intros k Hk.
  specialize (HN k Hk).
  unfold apply_to_process, const_process in HN.
  assert (Hrk : Qabs (pevalQ cs (R k)) < 1 / (2 * qd)).
  { assert (Heq : pevalQ cs (R k) - 0 == pevalQ cs (R k)) by ring.
    pose proof (Qabs_wd _ _ Heq). lra. }
  pose proof (no_alg_element_phom_nonzero a0 rest p q Hno Hq) as Hnz.
  pose proof (nonroot_pevalQ_lower_bound a0 rest p q Hq Hnz) as Hlow.
  fold cs qd in Hlow.
  pose proof (pevalQ_lipschitz cs B (R k) (inject_Z p / inject_Z q) HB (Hbd k) HpqB) as Hlipk.
  assert (Htri :
    Qabs (pevalQ cs (inject_Z p / inject_Z q)) <=
    Qabs (pevalQ cs (R k)) + Qabs (pevalQ cs (R k) - pevalQ cs (inject_Z p / inject_Z q))).
  { assert (Hsum :
      pevalQ cs (inject_Z p / inject_Z q) ==
      pevalQ cs (R k) + (pevalQ cs (inject_Z p / inject_Z q) - pevalQ cs (R k))) by ring.
    rewrite (Qabs_wd _ _ Hsum).
    apply Qle_trans with
      (Qabs (pevalQ cs (R k)) + Qabs (pevalQ cs (inject_Z p / inject_Z q) - pevalQ cs (R k))).
    - apply Qabs_triangle.
    - rewrite Qabs_Qminus. lra. }
  assert (Hdiff_half : 1 / (2 * qd) <= M * Qabs (R k - inject_Z p / inject_Z q)).
  { assert (Hhalf : 1 / qd - 1 / (2 * qd) == 1 / (2 * qd)) by (field; lra).
    assert (HleM : plip cs B * Qabs (R k - inject_Z p / inject_Z q) <=
                   M * Qabs (R k - inject_Z p / inject_Z q)).
    { unfold M. apply Qmult_le_compat_r; [ lra | apply Qabs_nonneg ]. }
    lra. }
  apply Qmult_le_l with (z := M); [ exact HMpos | ].
  assert (Hlhs : M * (1 / (2 * M * qd)) == 1 / (2 * qd)) by (field; lra).
  lra.
Qed.

(* ===================================================================== *)
(*  Part III: Newton = Pell Doubling (Saturation at d = 2, Direction III-Б) *)
(* ===================================================================== *)

(** Pell self-composition (Brahmagupta doubling) for x^2 - D*y^2 = ±1. *)
Definition pell_double_pair (D : Z) (xy : Z * Z) : Z * Z :=
  let (x, y) := xy in ((x * x + D * y * y)%Z, (2 * x * y)%Z).

Fixpoint pell_dyadic (D : Z) (xy0 : Z * Z) (k : nat) : Z * Z :=
  match k with
  | O => xy0
  | S j => pell_double_pair D (pell_dyadic D xy0 j)
  end.

(** Rational Newton step for r^2 - D = 0. *)
Definition newton_step_D (D : Z) (r : Q) : Q :=
  (r + inject_Z D / r) / 2.

Fixpoint newton_iter_D (D : Z) (r0 : Q) (k : nat) : Q :=
  match k with
  | O => r0
  | S j => newton_step_D D (newton_iter_D D r0 j)
  end.

(** ★ Algebraic identity: one Newton step on x/y IS one Pell doubling! *)
Theorem newton_step_eq_pell_double : forall (D x y : Z),
  (0 < x)%Z -> (0 < y)%Z ->
  newton_step_D D (inject_Z x / inject_Z y) ==
    inject_Z (fst (pell_double_pair D (x, y))) /
    inject_Z (snd (pell_double_pair D (x, y))).
Proof.
  intros D x y Hx Hy.
  unfold newton_step_D.
  cbn [pell_double_pair fst snd].
  rewrite inject_Z_plus, !inject_Z_mult.
  assert (HxQ : 0 < inject_Z x) by (unfold Qlt, inject_Z; simpl; lia).
  assert (HyQ : 0 < inject_Z y) by (unfold Qlt, inject_Z; simpl; lia).
  change (inject_Z 2) with 2.
  field. split; lra.
Qed.

Lemma pell_dyadic_pos : forall (D : Z) (x0 y0 : Z) (k : nat),
  (0 < D)%Z -> (0 < x0)%Z -> (0 < y0)%Z ->
  (0 < fst (pell_dyadic D (x0, y0) k))%Z /\ (0 < snd (pell_dyadic D (x0, y0) k))%Z.
Proof.
  intros D x0 y0 k HD Hx0 Hy0.
  induction k as [| j [IHx IHy]].
  - cbn [pell_dyadic fst snd]. lia.
  - cbn [pell_dyadic].
    destruct (pell_dyadic D (x0, y0) j) as [xj yj].
    cbn [pell_double_pair fst snd] in *.
    split.
    + apply Z.add_pos_pos; repeat apply Z.mul_pos_pos; lia.
    + repeat apply Z.mul_pos_pos; lia.
Qed.

(** ★ Every k-th Newton iterate starting from x0/y0 equals the 2^k-th Pell convergent! *)
Theorem newton_iter_eq_pell_dyadic : forall (D x0 y0 : Z) (k : nat),
  (0 < D)%Z -> (0 < x0)%Z -> (0 < y0)%Z ->
  newton_iter_D D (inject_Z x0 / inject_Z y0) k ==
    inject_Z (fst (pell_dyadic D (x0, y0) k)) /
    inject_Z (snd (pell_dyadic D (x0, y0) k)).
Proof.
  intros D x0 y0 k HD Hx0 Hy0.
  induction k as [| j IH]; cbn [newton_iter_D pell_dyadic]; [ reflexivity | ].
  pose proof (pell_dyadic_pos D x0 y0 j HD Hx0 Hy0) as [Hxj Hyj].
  destruct (pell_dyadic D (x0, y0) j) as [xj yj] eqn:Hpj.
  cbn [fst snd] in Hxj, Hyj, IH.
  assert (Hstep_wd : forall a b : Q, a == b -> ~ b == 0 -> newton_step_D D a == newton_step_D D b).
  { intros a b Hab Hb0. unfold newton_step_D. rewrite Hab. reflexivity. }
  assert (HyjQ : 0 < inject_Z yj) by (unfold Qlt, inject_Z; simpl; lia).
  assert (HxjQ : 0 < inject_Z xj) by (unfold Qlt, inject_Z; simpl; lia).
  assert (Hnz : ~ (inject_Z xj / inject_Z yj) == 0).
  { intro Hc. assert (0 < inject_Z xj / inject_Z yj).
    { unfold Qdiv. apply Qmult_lt_0_compat; [ lra | apply Qinv_lt_0_compat; lra ]. }
    lra. }
  rewrite (Hstep_wd _ _ IH Hnz).
  apply newton_step_eq_pell_double; assumption.
Qed.

(** Pell norm squares under doubling: x'^2 - D*y'^2 = (x^2 - D*y^2)^2. *)
Lemma pell_double_norm_sq : forall D x y : Z,
  let (x', y') := pell_double_pair D (x, y) in
  (x' * x' - D * y' * y' = (x * x - D * y * y) * (x * x - D * y * y))%Z.
Proof. intros D x y. cbn [pell_double_pair]. ring. Qed.

Lemma pell_dyadic_unit : forall D x0 y0 k,
  (x0 * x0 - D * y0 * y0 = 1)%Z ->
  let (xk, yk) := pell_dyadic D (x0, y0) k in
  (xk * xk - D * yk * yk = 1)%Z.
Proof.
  intros D x0 y0 k H0.
  induction k as [| j IH]; cbn [pell_dyadic]; [ exact H0 | ].
  destruct (pell_dyadic D (x0, y0) j) as [xj yj].
  pose proof (pell_double_norm_sq D xj yj) as Hsq.
  cbn [pell_double_pair] in *.
  rewrite Hsq, IH. reflexivity.
Qed.

Fixpoint pow2_nat (k : nat) : nat :=
  match k with O => 1%nat | S j => (2 * pow2_nat j)%nat end.

Lemma pell_dyadic_den_doubly_exp : forall k : nat,
  (zpow 2 (pow2_nat k) <= snd (pell_dyadic 2 (3%Z, 2%Z) k))%Z.
Proof.
  induction k as [| j IH].
  - vm_compute. discriminate.
  - pose proof (pell_dyadic_pos 2 3 2 j ltac:(lia) ltac:(lia) ltac:(lia)) as [Hxj Hyj].
    pose proof (pell_dyadic_unit 2 3 2 j ltac:(lia)) as Hunit.
    cbn [pell_dyadic pow2_nat].
    destruct (pell_dyadic 2 (3%Z, 2%Z) j) as [xj yj].
    cbn [pell_double_pair fst snd] in *.
    assert (Hzpow_sq : zpow 2 (2 * pow2_nat j) =
                       (zpow 2 (pow2_nat j) * zpow 2 (pow2_nat j))%Z).
    { clear IH. induction (pow2_nat j) as [| m IHm]; [ vm_compute; reflexivity | ].
      replace (2 * S m)%nat with (S (S (2 * m)))%nat by lia.
      change (zpow 2 (S (S (2 * m)))) with (2 * (2 * zpow 2 (2 * m)))%Z.
      change (zpow 2 (S m)) with (2 * zpow 2 m)%Z.
      rewrite IHm. ring. }
    rewrite Hzpow_sq.
    pose proof (zpow_pos 2 (pow2_nat j) ltac:(lia)) as Hzpos.
    assert (Hyx : (yj <= xj)%Z) by nia.
    assert (Hsq1 : (zpow 2 (pow2_nat j) * zpow 2 (pow2_nat j) <= yj * yj)%Z) by nia.
    assert (Hsq2 : (yj * yj <= 2 * xj * yj)%Z) by nia.
    lia.
Qed.

(** ★★ Doubly-exponential rate of Newton–Pell for √2 AND exact Liouville d=2 saturation:
    (r_k)^2 - 2 == 1 / y_k^2 <= 1 / 4^(2^k)! *)
Theorem newton_sqrt2_doubly_exponential : forall k : nat,
  let r_k := newton_iter_D 2 (3 # 2) k in
  let y_k := snd (pell_dyadic 2 (3%Z, 2%Z) k) in
  r_k * r_k - 2 == 1 / inject_Z (y_k * y_k)%Z /\
  r_k * r_k - 2 <= 1 / inject_Z (zpow 4 (pow2_nat k)).
Proof.
  intro k. cbn zeta.
  assert (Hiter : newton_iter_D 2 (3 # 2) k ==
                  newton_iter_D 2 (inject_Z 3 / inject_Z 2) k).
  { induction k as [| j IH]; cbn [newton_iter_D].
    - vm_compute; reflexivity.
    - unfold newton_step_D. rewrite IH. reflexivity. }
  pose proof (newton_iter_eq_pell_dyadic 2 3 2 k ltac:(lia) ltac:(lia) ltac:(lia)) as Hpq.
  pose proof (pell_dyadic_unit 2 3 2 k ltac:(lia)) as Hunit.
  pose proof (pell_dyadic_pos 2 3 2 k ltac:(lia) ltac:(lia) ltac:(lia)) as [Hxk Hyk].
  pose proof (pell_dyadic_den_doubly_exp k) as Hden.
  destruct (pell_dyadic 2 (3%Z, 2%Z) k) as [xk yk].
  cbn [fst snd] in *.
  cbn iota in Hunit.
  assert (HykQ : 0 < inject_Z yk) by (unfold Qlt, inject_Z; simpl; lia).
  assert (Heq1 : newton_iter_D 2 (3 # 2) k * newton_iter_D 2 (3 # 2) k - 2 ==
                 1 / inject_Z (yk * yk)%Z).
  { rewrite Hiter, Hpq, inject_Z_mult.
    assert (Hxk_sq : inject_Z xk * inject_Z xk == 2 * (inject_Z yk * inject_Z yk) + 1).
    { change 2 with (inject_Z 2). change 1 with (inject_Z 1).
      rewrite <- !inject_Z_mult, <- inject_Z_plus.
      replace (xk * xk)%Z with (2 * (yk * yk) + 1)%Z by lia.
      reflexivity. }
    transitivity ((inject_Z xk * inject_Z xk - 2 * (inject_Z yk * inject_Z yk)) /
                  (inject_Z yk * inject_Z yk)).
    - field. lra.
    - rewrite Hxk_sq. field. lra. }
  split; [ exact Heq1 | ].
  rewrite Heq1.
  assert (Hz4 : zpow 4 (pow2_nat k) = (zpow 2 (pow2_nat k) * zpow 2 (pow2_nat k))%Z).
  { replace 4%Z with (2 * 2)%Z by lia. apply zpow_mul. }
  pose proof (zpow_pos 2 (pow2_nat k) ltac:(lia)) as Hz2pos.
  set (z4 := zpow 4 (pow2_nat k)) in *.
  set (yy := (yk * yk)%Z) in *.
  assert (HleZ : (z4 <= yy)%Z) by (unfold z4, yy in *; nia).
  assert (Hz4pos : (0 < z4)%Z) by (unfold z4 in *; nia).
  assert (Hz4Q : 0 < inject_Z z4) by (apply inject_Z_pos; exact Hz4pos).
  assert (HyyQ : 0 < inject_Z yy) by (apply inject_Z_pos; unfold yy; nia).
  assert (HleQ : inject_Z z4 <= inject_Z yy) by (apply inject_Z_le_iff; exact HleZ).
  apply Qmult_le_l with (z := inject_Z yy * inject_Z z4).
  - apply Qmult_lt_0_compat; lra.
  - assert (Hl : (inject_Z yy * inject_Z z4) * (1 / inject_Z yy) == inject_Z z4) by (field; lra).
    assert (Hr : (inject_Z yy * inject_Z z4) * (1 / inject_Z z4) == inject_Z yy) by (field; lra).
    lra.
Qed.

(* ===================================================================== *)
(*  Part IV: Full 0-Axiom Transcendence of Liouville's Process lsum        *)
(* ===================================================================== *)

(** Explicit integer numerator of lsum n: lsum n == lnum n / qden n. *)
Fixpoint lnum (n : nat) : Z :=
  match n with
  | O => 1%Z
  | S k => (qden k ^ Z.of_nat k * lnum k + 1)%Z
  end.

Lemma lsum_as_fraction : forall n : nat,
  lsum n == inject_Z (lnum n) / inject_Z (qden n).
Proof.
  induction n as [| k IH].
  - vm_compute. reflexivity.
  - change (lsum (S k)) with (lsum k + lterm (S k)).
    unfold lterm. rewrite IH.
    assert (Hqs : qden (S k) = (qden k ^ Z.of_nat k * qden k)%Z).
    { rewrite qden_superexp, Nat2Z.inj_succ, Z.pow_succ_r by lia. ring. }
    pose proof (qden_ne k) as Hqk.
    pose proof (qden_ne (S k)) as Hqsk.
    change (lnum (S k)) with (qden k ^ Z.of_nat k * lnum k + 1)%Z.
    rewrite Hqs in *.
    rewrite inject_Z_plus, !inject_Z_mult.
    change (inject_Z 1) with 1.
    assert (Hpow_ne : ~ inject_Z (qden k ^ Z.of_nat k) == 0).
    { intro Hc. assert (0 < qden k ^ Z.of_nat k)%Z
        by (apply Z.pow_pos_nonneg; [ apply qden_pos | lia ]).
      pose proof (inject_Z_pos _ H). lra. }
    field. split; assumption.
Qed.

(** Telescoping upper envelope U(k) = lsum k + 1 / qden k is non-increasing for k >= 1! *)
Lemma lsum_envelope_dec : forall k : nat,
  (1 <= k)%nat ->
  lsum (S k) + 1 / inject_Z (qden (S k)) <= lsum k + 1 / inject_Z (qden k).
Proof.
  intros k Hk.
  change (lsum (S k)) with (lsum k + lterm (S k)).
  unfold lterm.
  pose proof (qden_ge2 k) as Hq2.
  assert (Hqsk : (2 * qden k <= qden (S k))%Z).
  { rewrite qden_superexp, Nat2Z.inj_succ, Z.pow_succ_r by lia.
    assert (2 <= qden k ^ Z.of_nat k)%Z.
    { rewrite <- (Z.pow_1_r 2) at 1.
      apply Z.pow_le_mono; lia. }
    nia. }
  assert (Hqpos : 0 < inject_Z (qden k)) by (apply inject_Z_pos, qden_pos).
  assert (Hqspos : 0 < inject_Z (qden (S k))) by (apply inject_Z_pos, qden_pos).
  assert (H2le : 2 / inject_Z (qden (S k)) <= 1 / inject_Z (qden k)).
  { apply Qmult_le_l with (z := inject_Z (qden k) * inject_Z (qden (S k))).
    - apply Qmult_lt_0_compat; lra.
    - assert (Hl : inject_Z (qden k) * inject_Z (qden (S k)) * (2 / inject_Z (qden (S k))) ==
                   2 * inject_Z (qden k)) by (field; lra).
      assert (Hr : inject_Z (qden k) * inject_Z (qden (S k)) * (1 / inject_Z (qden k)) ==
                   inject_Z (qden (S k))) by (field; lra).
      assert (2 * inject_Z (qden k) <= inject_Z (qden (S k))).
      { change 2 with (inject_Z 2). rewrite <- inject_Z_mult.
        apply inject_Z_le_iff. exact Hqsk. }
      lra. }
  assert (Hsum2 : 1 / inject_Z (qden (S k)) + 1 / inject_Z (qden (S k)) ==
                  2 / inject_Z (qden (S k))) by (field; lra).
  lra.
Qed.

Lemma lsum_envelope_le_start : forall n m : nat,
  (1 <= n)%nat -> (n <= m)%nat ->
  lsum m + 1 / inject_Z (qden m) <= lsum n + 1 / inject_Z (qden n).
Proof.
  intros n m Hn1 Hnm.
  induction Hnm as [| k Hnk IH]; [ lra | ].
  apply Qle_trans with (lsum k + 1 / inject_Z (qden k)); [ | exact IH ].
  apply lsum_envelope_dec. lia.
Qed.

Lemma lsum_mono : forall n m : nat,
  (n <= m)%nat -> lsum n <= lsum m.
Proof.
  intros n m Hnm.
  induction Hnm as [| k Hnk IH]; [ lra | ].
  change (lsum (S k)) with (lsum k + lterm (S k)).
  unfold lterm.
  assert (0 < 1 / inject_Z (qden (S k))).
  { unfold Qdiv. apply Qmult_lt_0_compat; [ lra | ].
    apply Qinv_lt_0_compat, inject_Z_pos, qden_pos. }
  lra.
Qed.

(** ★ Exact tail bound for ALL stages m >= n: 0 <= lsum m - lsum n <= 2 / qden (S n). *)
Theorem lsum_tail_bound : forall n m : nat,
  (n <= m)%nat ->
  0 <= lsum m - lsum n /\ lsum m - lsum n <= 2 / inject_Z (qden (S n)).
Proof.
  intros n m Hnm.
  split.
  - pose proof (lsum_mono n m Hnm). lra.
  - assert (m = n \/ S n <= m)%nat as [-> | Hsnm] by lia.
    + assert (0 < 2 / inject_Z (qden (S n))).
      { unfold Qdiv. apply Qmult_lt_0_compat; [ lra | ].
        apply Qinv_lt_0_compat, inject_Z_pos, qden_pos. }
      lra.
    + pose proof (lsum_envelope_le_start (S n) m ltac:(lia) Hsnm) as Henv.
      assert (0 < 1 / inject_Z (qden m)).
      { unfold Qdiv. apply Qmult_lt_0_compat; [ lra | ].
        apply Qinv_lt_0_compat, inject_Z_pos, qden_pos. }
      change (lsum (S n)) with (lsum n + lterm (S n)) in Henv.
      unfold lterm in Henv.
      assert (Hqspos : 0 < inject_Z (qden (S n))) by (apply inject_Z_pos, qden_pos).
      assert (H2 : 1 / inject_Z (qden (S n)) + 1 / inject_Z (qden (S n)) ==
                   2 / inject_Z (qden (S n))) by (field; lra).
      lra.
Qed.

Lemma lsum_abs_le_2 : forall n : nat, Qabs (lsum n) <= 2.
Proof.
  intro n.
  pose proof (lsum_tail_bound 0 n ltac:(lia)) as [Hlo Hhi].
  assert (Hl0 : lsum 0 == 1 # 2) by (vm_compute; reflexivity).
  assert (Hq1 : 2 / inject_Z (qden 1) == 1) by (vm_compute; reflexivity).
  rewrite Qabs_pos; lra.
Qed.

Lemma qden_gt_nat : forall k : nat, (Z.of_nat k < qden k)%Z.
Proof.
  intro k. unfold qden.
  assert (Hkfact : (k <= fact k)%nat).
  { induction k as [| j IH]; simpl; [ lia | ].
    destruct j; simpl in *; lia. }
  assert (Hpow : forall m : nat, (Z.of_nat m < 2 ^ Z.of_nat m)%Z).
  { induction m as [| j IH]; [ simpl; lia | ].
    replace (Z.of_nat (S j)) with (Z.succ (Z.of_nat j)) by lia.
    rewrite Z.pow_succ_r by lia. lia. }
  pose proof (Hpow (fact k)). lia.
Qed.

Lemma qden_archimedean : forall (d : nat) (B : Q),
  exists n : nat, (d <= n)%nat /\ B < inject_Z (qden n).
Proof.
  intros d B.
  set (m := Z.max 0 (Qnum B)).
  set (K := (d + S (Z.to_nat m))%nat).
  exists K. split; [ unfold K; lia | ].
  pose proof (qden_gt_nat K) as Hgt.
  assert (HBle : B <= inject_Z m).
  { unfold m, Qle, inject_Z; simpl.
    destruct B as [[| p | p] q]; simpl; nia. }
  assert (Hm : (Z.of_nat (Z.to_nat m) = m)%Z) by (apply Z2Nat.id; unfold m; lia).
  assert (HKgt : (m < Z.of_nat K)%Z).
  { unfold K. rewrite Nat2Z.inj_add, Nat2Z.inj_succ, Hm. lia. }
  assert (inject_Z m < inject_Z (Z.of_nat K))
    by (apply inject_Z_lt_iff, HKgt).
  assert (inject_Z (Z.of_nat K) < inject_Z (qden K))
    by (apply inject_Z_lt_iff; exact Hgt).
  lra.
Qed.

(** lsum is a constructive 0-axiom Cauchy RealProcess! *)
Theorem lsum_is_Cauchy : is_Cauchy lsum.
Proof.
  apply (cauchy_from_bound lsum (fun k => 2 / inject_Z (qden (S k)))).
  - intros m n.
    destruct (Nat.le_gt_cases n m) as [Hnm | Hmn].
    + rewrite Nat.min_r by lia.
      destruct (lsum_tail_bound n m Hnm) as [H0 H2].
      rewrite Qabs_pos; lra.
    + rewrite Nat.min_l by lia.
      rewrite Qabs_Qminus.
      destruct (lsum_tail_bound m n ltac:(lia)) as [H0 H2].
      rewrite Qabs_pos; lra.
  - intros eps Heps.
    destruct (qden_archimedean 0 (2 / eps)) as [N [_ HN]].
    exists N. intros k Hk.
    assert (HqSN : inject_Z (qden N) <= inject_Z (qden (S k))).
    { apply inject_Z_le_iff. unfold qden.
      apply Z.pow_le_mono_r; [ lia | ].
      apply Nat2Z.inj_le.
      assert (fact N <= fact (S k))%nat.
      { clear HN. assert (N <= S k)%nat as Hle by lia.
        induction Hle as [| j Hj IH]; [ lia | ].
        assert (Hfj : (0 < fact j)%nat) by (clear; induction j; simpl; lia).
        simpl. nia. }
      lia. }
    assert (Hqpos : 0 < inject_Z (qden (S k))) by (apply inject_Z_pos, qden_pos).
    assert (2 / eps < inject_Z (qden (S k))) by lra.
    assert (Hlt_prod : 2 < eps * inject_Z (qden (S k))).
    { apply Qmult_lt_l with (z := / eps); [ apply Qinv_lt_0_compat; lra | ].
      assert (/ eps * 2 == 2 / eps) by (unfold Qdiv; ring).
      assert (/ eps * (eps * inject_Z (qden (S k))) == inject_Z (qden (S k))) by (field; lra).
      lra. }
    apply Qmult_lt_l with (z := inject_Z (qden (S k))); [ exact Hqpos | ].
    assert (Hl : inject_Z (qden (S k)) * (2 / inject_Z (qden (S k))) == 2) by (field; lra).
    assert (Hr : inject_Z (qden (S k)) * eps == eps * inject_Z (qden (S k))) by ring.
    lra.
Qed.

(** Polynomial trimming: strips trailing 0s so the leading coefficient is non-zero. *)
Fixpoint ptrim (cs : list Z) : list Z :=
  match cs with
  | [] => []
  | a0 :: rest =>
      match ptrim rest with
      | [] => if Z.eq_dec a0 0 then [] else [a0]
      | rest' => a0 :: rest'
      end
  end.

Lemma pevalQ_ptrim : forall cs x, pevalQ (ptrim cs) x == pevalQ cs x.
Proof.
  induction cs as [| a0 rest IH]; intro x; simpl; [ reflexivity | ].
  destruct (ptrim rest) as [| b0 rest'] eqn:Htr.
  - destruct (Z.eq_dec a0 0) as [-> | Ha0]; simpl.
    + rewrite <- (IH x). simpl. ring.
    + rewrite <- (IH x). simpl. ring.
  - simpl. rewrite <- (IH x). simpl. reflexivity.
Qed.

Lemma length_ptrim_le : forall cs, (length (ptrim cs) <= length cs)%nat.
Proof.
  induction cs as [| a0 rest IH]; simpl; [ lia | ].
  destruct (ptrim rest) as [| b0 rest'].
  - destruct (Z.eq_dec a0 0); simpl; lia.
  - simpl in *. lia.
Qed.

Lemma ptrim_nonempty_iff : forall cs,
  ptrim cs <> [] <-> Exists (fun c => c <> 0%Z) cs.
Proof.
  induction cs as [| a0 rest IH]; simpl.
  - split; [ intro H; congruence | intro H; inversion H ].
  - destruct (ptrim rest) as [| b0 rest'] eqn:Htr.
    + destruct (Z.eq_dec a0 0) as [-> | Ha0].
      * split; [ intro H; congruence | intro H ].
        inversion H as [x l Hx | x l Hx]; subst; [ lia | ].
        apply IH in Hx; congruence.
      * split; [ intros _; constructor 1; exact Ha0 | intros _; discriminate ].
    + split; [ intros _; constructor 2; apply IH; discriminate | intros _; discriminate ].
Qed.

Lemma ptrim_last_nonzero : forall cs,
  ptrim cs <> [] -> exists init an, ptrim cs = init ++ [an] /\ an <> 0%Z.
Proof.
  induction cs as [| a0 rest IH]; simpl; [ intro H; congruence | ].
  destruct (ptrim rest) as [| b0 rest'] eqn:Htr.
  - destruct (Z.eq_dec a0 0) as [-> | Ha0]; [ intro H; congruence | ].
    intros _. exists [], a0. split; [ reflexivity | exact Ha0 ].
  - intros _.
    destruct (IH ltac:(discriminate)) as [init [an [Heq Han]]].
    exists (a0 :: init), an. split; [ simpl; rewrite Heq; reflexivity | exact Han ].
Qed.

Lemma paddZ_snoc_longer : forall u u_last v,
  length u = length v ->
  paddZ (u ++ [u_last]) v = paddZ u v ++ [u_last].
Proof.
  induction u as [| a u' IH]; intros u_last [| b v'] Hlen; simpl in *; try lia.
  - reflexivity.
  - f_equal. apply IH. lia.
Qed.

Lemma pdiv_lin_preserves_nontrivial : forall a0 mid an p q,
  (0 < q)%Z -> an <> 0%Z ->
  Exists (fun c => c <> 0%Z) (pdiv_lin (a0 :: (mid ++ [an])) p q).
Proof.
  intros a0 mid an p q Hq Han.
  remember (mid ++ [an]) as rest eqn:Hrest.
  destruct rest as [| b0 rest'] eqn:Hr2.
  - destruct mid; simpl in Hrest; congruence.
  - assert (Hstep : pdiv_lin (a0 :: b0 :: rest') p q =
      paddZ (pscaleZ (zpow q (length (b0 :: rest') - 1)) (b0 :: rest'))
            (pscaleZ p (pdiv_lin (b0 :: rest') p q))) by reflexivity.
    rewrite Hstep.
    assert (Hu : pscaleZ (zpow q (length (b0 :: rest') - 1)) (b0 :: rest') =
                 pscaleZ (zpow q (length (b0 :: rest') - 1)) mid ++
                 [(zpow q (length (b0 :: rest') - 1) * an)%Z]).
    { rewrite Hrest. unfold pscaleZ. rewrite map_app. reflexivity. }
    assert (Hlen : length (pscaleZ (zpow q (length (b0 :: rest') - 1)) mid) =
                   length (pscaleZ p (pdiv_lin (b0 :: rest') p q))).
    { rewrite !length_pscaleZ, length_pdiv_lin, Hrest, length_app; simpl; lia. }
    rewrite Hu, (paddZ_snoc_longer _ _ _ Hlen).
    apply Exists_app. right. constructor 1.
    pose proof (zpow_pos q (length (b0 :: rest') - 1) Hq). nia.
Qed.

(** ★★ CORE TRANSCENDENCE ENGINE (by strong induction on polynomial length):
    NO integer polynomial with a non-zero coefficient can vanish along lsum! *)
Theorem no_nonzero_poly_vanishes_on_lsum : forall (cs : list Z),
  Exists (fun c => c <> 0%Z) cs ->
  ~ is_alg_root_process cs lsum.
Proof.
  intro cs.
  remember (length cs) as L eqn:HL.
  revert cs HL.
  induction L as [L IH] using lt_wf_ind.
  intros cs HL Hnz Hroot.
  set (cs1 := ptrim cs).
  assert (Hpt_ne : ptrim cs <> []) by (apply ptrim_nonempty_iff; exact Hnz).
  destruct (ptrim_last_nonzero cs Hpt_ne) as [init [an [Heq_last Han]]].
  fold cs1 in Heq_last.
  assert (Hlen1 : (length cs1 <= L)%nat) by (subst L cs1; apply length_ptrim_le).
  assert (Hroot1 : is_alg_root_process cs1 lsum).
  { intros eps Heps. destruct (Hroot eps Heps) as [N HN].
    exists N. intros m Hm. specialize (HN m Hm).
    unfold apply_to_process, const_process in *.
    assert (Heq : pevalQ cs1 (lsum m) - 0 == pevalQ cs (lsum m) - 0)
      by (unfold cs1; rewrite pevalQ_ptrim; ring).
    pose proof (Qabs_wd _ _ Heq). lra. }
  destruct cs1 as [| a0 rest] eqn:Hcs1_form; [ unfold cs1 in Hcs1_form; congruence | ].
  destruct rest as [| a1 rest'] eqn:Hrest_form.
  - (* Degree 0: constant polynomial [a0] with a0 <> 0 *)
    assert (Ha0 : a0 <> 0%Z).
    { destruct init as [| x0 [| x1 xs]]; simpl in Heq_last; inversion Heq_last; subst; lia. }
    destruct (Hroot1 (1 # 2) ltac:(lra)) as [N HN].
    specialize (HN N ltac:(lia)).
    unfold apply_to_process, const_process in HN.
    cbn [pevalQ] in HN.
    assert (Heq0 : inject_Z a0 + lsum N * 0 - 0 == inject_Z a0) by ring.
    pose proof (Qabs_wd _ _ Heq0).
    pose proof (qabs_inject_Z_nonzero a0 Ha0).
    lra.
  - (* Degree d >= 1 *)
    clear rest Hrest_form.
    remember (a1 :: rest') as rest eqn:Hr_eq.
    set (d := length rest).
    assert (Hd1 : (1 <= d)%nat) by (unfold d; subst rest; simpl; lia).
    set (M := plip (a0 :: rest) 2 + 1).
    pose proof (plip_nonneg (a0 :: rest) 2 ltac:(lra)) as Hlip0.
    assert (HMpos : 1 <= M) by (unfold M; lra).
    destruct (qden_archimedean d (4 * M)) as [n [Hdn Hqn]].
    set (pn := lnum n).
    set (qn := qden n).
    fold qn in Hqn.
    pose proof (qden_pos n) as Hqn_pos. fold qn in Hqn_pos.
    pose proof (qden_ge2 n) as Hqn_ge2. fold qn in Hqn_ge2.
    destruct (Z.eq_dec (phom (a0 :: rest) pn qn) 0%Z) as [Hphom0 | Hphom_nz].
    + (* Case 1: lsum n = pn/qn happens to be an exact root of (a0 :: rest).
         Factor out (qn * x - pn) via bezout_phom_identity and apply IH! *)
      set (qpoly := pdiv_lin (a0 :: rest) pn qn).
      assert (Hqpoly_len : (length qpoly < L)%nat).
      { unfold qpoly. rewrite length_pdiv_lin. simpl in *. lia. }
      assert (Hqpoly_nz : Exists (fun c => c <> 0%Z) qpoly).
      { destruct init as [| i0 mid]; simpl in Heq_last.
        - inversion Heq_last as [[Ha0' Hrest']]. subst rest. discriminate.
        - inversion Heq_last as [[Ha0' Hmid]]. subst i0.
          unfold qpoly. rewrite Hmid.
          apply pdiv_lin_preserves_nontrivial; assumption. }
      apply (IH (length qpoly) Hqpoly_len qpoly eq_refl Hqpoly_nz).
      intros eps Heps.
      set (qnd := inject_Z (zpow qn d)).
      pose proof (zpow_pos qn d Hqn_pos) as Hzp_pos.
      assert (Hqnd_pos : 0 < qnd) by (unfold qnd; apply inject_Z_pos, Hzp_pos).
      set (qsn := inject_Z (qden (S n))).
      assert (Hqsn_pos : 0 < qsn) by (unfold qsn; apply inject_Z_pos, qden_pos).
      assert (HqnQ_pos : 0 < inject_Z qn) by (apply inject_Z_pos, Hqn_pos).
      set (delta := (inject_Z qn / qsn) / qnd).
      assert (Hdelta_pos : 0 < delta).
      { unfold delta, Qdiv.
        repeat apply Qmult_lt_0_compat; try lra; apply Qinv_lt_0_compat; lra. }
      destruct (Hroot1 (eps * delta) (Qmult_lt_0_compat _ _ Heps Hdelta_pos)) as [N0 HN0].
      exists (Nat.max N0 (S n)). intros m Hm.
      unfold apply_to_process, const_process in *.
      specialize (HN0 m ltac:(lia)).
      pose proof (bezout_phom_identity a0 rest pn qn (lsum m)) as Hbez.
      rewrite Hphom0 in Hbez. fold qpoly d in Hbez.
      setoid_rewrite qpow_nat_inject_Z in Hbez. fold qnd in Hbez.
      change (inject_Z 0) with 0 in Hbez.
      assert (Hbez_abs :
        qnd * Qabs (pevalQ (a0 :: rest) (lsum m)) ==
        Qabs (inject_Z qn * lsum m - inject_Z pn) * Qabs (pevalQ qpoly (lsum m))).
      { assert (H1 : qnd * pevalQ (a0 :: rest) (lsum m) ==
                     (inject_Z qn * lsum m - inject_Z pn) * pevalQ qpoly (lsum m)) by lra.
        transitivity (Qabs (qnd * pevalQ (a0 :: rest) (lsum m))).
        - symmetry. rewrite Qabs_Qmult, (Qabs_pos qnd) by lra. reflexivity.
        - rewrite (Qabs_wd _ _ H1), Qabs_Qmult. reflexivity. }
      assert (Hgap_m : inject_Z qn / qsn <= Qabs (inject_Z qn * lsum m - inject_Z pn)).
      { assert (Hln : inject_Z pn == inject_Z qn * lsum n).
        { pose proof (lsum_as_fraction n) as Hfr. fold pn qn in Hfr.
          rewrite Hfr. field. lra. }
        assert (Hrew : inject_Z qn * lsum m - inject_Z pn ==
                       inject_Z qn * (lsum m - lsum n)) by lra.
        rewrite (Qabs_wd _ _ Hrew), Qabs_Qmult, (Qabs_pos (inject_Z qn)) by lra.
        assert (Hge_sn : 1 / qsn <= lsum m - lsum n).
        { pose proof (lsum_mono (S n) m ltac:(lia)) as Hsm.
          change (lsum (S n)) with (lsum n + lterm (S n)) in Hsm.
          unfold lterm in Hsm. fold qsn in Hsm. lra. }
        pose proof (lsum_mono n m ltac:(lia)).
        rewrite (Qabs_pos (lsum m - lsum n)) by lra.
        assert (inject_Z qn / qsn == inject_Z qn * (1 / qsn)) by (field; lra).
        nra. }
      assert (Hqabs0 : Qabs (pevalQ qpoly (lsum m) - 0) == Qabs (pevalQ qpoly (lsum m)))
        by (apply Qabs_wd; ring).
      rewrite Hqabs0.
      assert (Hp0 : Qabs (pevalQ (a0 :: rest) (lsum m) - 0) ==
                    Qabs (pevalQ (a0 :: rest) (lsum m))) by (apply Qabs_wd; ring).
      setoid_rewrite Hp0 in HN0.
      apply Qmult_lt_l with (z := inject_Z qn / qsn).
      { unfold Qdiv. apply Qmult_lt_0_compat; [ lra | apply Qinv_lt_0_compat; lra ]. }
      apply Qle_lt_trans with
        (Qabs (inject_Z qn * lsum m - inject_Z pn) * Qabs (pevalQ qpoly (lsum m))).
      * apply Qmult_le_compat_r; [ exact Hgap_m | apply Qabs_nonneg ].
      * rewrite <- Hbez_abs.
        unfold delta in HN0.
        assert (Hrhs : qnd * (eps * ((inject_Z qn / qsn) / qnd)) ==
                       (inject_Z qn / qsn) * eps) by (field; split; lra).
        nra.
    + (* Case 2: phom <> 0 at stage n — Liouville gap beats 1 / (2 * qn^d)! *)
      pose proof (nonroot_pevalQ_lower_bound a0 rest pn qn Hqn_pos Hphom_nz) as Hlow.
      fold d in Hlow.
      pose proof (lsum_as_fraction n) as Hfrac. fold pn qn in Hfrac.
      setoid_rewrite <- (Qabs_wd _ _ (pevalQ_proper (a0 :: rest) _ _ Hfrac)) in Hlow.
      set (qnd := inject_Z (zpow qn d)). fold qnd in Hlow.
      pose proof (zpow_pos qn d Hqn_pos) as Hzp_pos.
      assert (Hqnd_pos : 0 < qnd) by (unfold qnd; apply inject_Z_pos, Hzp_pos).
      assert (Heps : 0 < 1 / (2 * qnd)).
      { unfold Qdiv. apply Qmult_lt_0_compat; [ lra | apply Qinv_lt_0_compat; lra ]. }
      destruct (Hroot1 (1 / (2 * qnd)) Heps) as [N0 HN0].
      set (m := Nat.max N0 n).
      specialize (HN0 m ltac:(lia)).
      unfold apply_to_process, const_process in HN0.
      assert (Hpm : Qabs (pevalQ (a0 :: rest) (lsum m)) < 1 / (2 * qnd)).
      { assert (Heq0 : pevalQ (a0 :: rest) (lsum m) - 0 == pevalQ (a0 :: rest) (lsum m)) by ring.
        pose proof (Qabs_wd _ _ Heq0). lra. }
      pose proof (pevalQ_lipschitz (a0 :: rest) 2 (lsum m) (lsum n)
                    ltac:(lra) (lsum_abs_le_2 m) (lsum_abs_le_2 n)) as Hlip_mn.
      destruct (lsum_tail_bound n m ltac:(lia)) as [Hmn0 Hmn_hi].
      assert (Habs_mn : Qabs (lsum m - lsum n) <= 2 / inject_Z (qden (S n))).
      { rewrite (Qabs_pos (lsum m - lsum n)) by lra. exact Hmn_hi. }
      assert (Hqsn_ge : (qn * zpow qn d <= qden (S n))%Z).
      { unfold qn. rewrite qden_superexp, Nat2Z.inj_succ, Z.pow_succ_r by lia.
        rewrite <- zpow_eq_z_pow.
        pose proof (zpow_mono_exp (qden n) d n ltac:(lia) Hdn).
        nia. }
      assert (Hqsn_Q : inject_Z qn * qnd <= inject_Z (qden (S n))).
      { unfold qnd. rewrite <- inject_Z_mult. apply inject_Z_le_iff, Hqsn_ge. }
      assert (HqnQ_pos : 0 < inject_Z qn) by (apply inject_Z_pos, Hqn_pos).
      assert (Hqsn_pos : 0 < inject_Z (qden (S n))) by (apply inject_Z_pos, qden_pos).
      assert (Htail_qnd : 2 / inject_Z (qden (S n)) <= 2 / (inject_Z qn * qnd)).
      { apply Qmult_le_l with (z := inject_Z (qden (S n)) * (inject_Z qn * qnd)).
        - repeat apply Qmult_lt_0_compat; lra.
        - assert (Hl : inject_Z (qden (S n)) * (inject_Z qn * qnd) *
                       (2 / inject_Z (qden (S n))) == 2 * (inject_Z qn * qnd))
            by (field; lra).
          assert (Hr : inject_Z (qden (S n)) * (inject_Z qn * qnd) *
                       (2 / (inject_Z qn * qnd)) == 2 * inject_Z (qden (S n)))
            by (field; split; lra).
          lra. }
      assert (Hdiff_lt : Qabs (pevalQ (a0 :: rest) (lsum m) - pevalQ (a0 :: rest) (lsum n)) <
                         1 / (2 * qnd)).
      { apply Qle_lt_trans with (M * (2 / (inject_Z qn * qnd))).
        - apply Qle_trans with (plip (a0 :: rest) 2 * Qabs (lsum m - lsum n)); [ exact Hlip_mn | ].
          apply Qle_trans with (M * Qabs (lsum m - lsum n)).
          + unfold M. apply Qmult_le_compat_r; [ lra | apply Qabs_nonneg ].
          + apply qmult_le_compat_l; [ lra | lra ].
        - apply Qmult_lt_l with (z := 2 * inject_Z qn * qnd).
          + repeat apply Qmult_lt_0_compat; lra.
          + assert (Hl : (2 * inject_Z qn * qnd) * (M * (2 / (inject_Z qn * qnd))) == 4 * M)
              by (field; split; lra).
            assert (Hr : (2 * inject_Z qn * qnd) * (1 / (2 * qnd)) == inject_Z qn)
              by (field; lra).
            lra. }
      assert (Htri :
        Qabs (pevalQ (a0 :: rest) (lsum n)) <=
        Qabs (pevalQ (a0 :: rest) (lsum m)) +
        Qabs (pevalQ (a0 :: rest) (lsum m) - pevalQ (a0 :: rest) (lsum n))).
      { assert (Hsum :
          pevalQ (a0 :: rest) (lsum n) ==
          pevalQ (a0 :: rest) (lsum m) +
          (pevalQ (a0 :: rest) (lsum n) - pevalQ (a0 :: rest) (lsum m))) by ring.
        rewrite (Qabs_wd _ _ Hsum).
        apply Qle_trans with
          (Qabs (pevalQ (a0 :: rest) (lsum m)) +
           Qabs (pevalQ (a0 :: rest) (lsum n) - pevalQ (a0 :: rest) (lsum m))).
        - apply Qabs_triangle.
        - rewrite Qabs_Qminus. lra. }
      assert (H1 : 1 / (2 * qnd) + 1 / (2 * qnd) == 1 / qnd) by (field; lra).
      lra.
Qed.

(** Equivalence-class invariance: ANY process R ~~ lsum is transcendental! *)
Definition is_algebraic_process (R : RealProcess) : Prop :=
  exists cs : list Z, Exists (fun c => c <> 0%Z) cs /\ is_alg_root_process cs R.

Theorem liouville_class_transcendental : forall R : RealProcess,
  R ~~ lsum -> ~ is_algebraic_process R.
Proof.
  intros R Hequiv [cs [Hnz Hroot]].
  apply (no_nonzero_poly_vanishes_on_lsum cs Hnz).
  intros eps Heps.
  set (M := plip cs 3 + 1).
  pose proof (plip_nonneg cs 3 ltac:(lra)) as Hlip0.
  assert (HMpos : 1 <= M) by (unfold M; lra).
  assert (H2sum : eps / 2 + eps / 2 == eps) by (field; lra).
  assert (Heps2 : 0 < eps / 2) by lra.
  assert (Hdelta : 0 < (eps / 2) / M).
  { apply Qmult_lt_0_compat; [ exact Heps2 | apply Qinv_lt_0_compat; lra ]. }
  destruct (Hroot (eps / 2) Heps2) as [N1 HN1].
  destruct (Hequiv 1 ltac:(lra)) as [N2 HN2].
  destruct (Hequiv ((eps / 2) / M) Hdelta) as [N3 HN3].
  exists (Nat.max N1 (Nat.max N2 N3)).
  intros k Hk.
  unfold apply_to_process, const_process in *.
  specialize (HN1 k ltac:(lia)).
  specialize (HN2 k ltac:(lia)).
  specialize (HN3 k ltac:(lia)).
  pose proof (lsum_abs_le_2 k) as Hlk.
  assert (HRk3 : Qabs (R k) <= 3).
  { assert (Hsum : R k == lsum k + (R k - lsum k)) by ring.
    rewrite (Qabs_wd _ _ Hsum).
    pose proof (Qabs_triangle (lsum k) (R k - lsum k)). lra. }
  assert (Hlk3 : Qabs (lsum k) <= 3) by lra.
  pose proof (pevalQ_lipschitz cs 3 (lsum k) (R k) ltac:(lra) Hlk3 HRk3) as Hlipk.
  assert (Hdiff : Qabs (pevalQ cs (lsum k) - pevalQ cs (R k)) < eps / 2).
  { apply Qle_lt_trans with (M * Qabs (R k - lsum k)).
    - setoid_rewrite (Qabs_Qminus (lsum k) (R k)) in Hlipk.
      apply Qle_trans with (plip cs 3 * Qabs (R k - lsum k)); [ exact Hlipk | ].
      unfold M. apply Qmult_le_compat_r; [ lra | apply Qabs_nonneg ].
    - assert (Hr : M * ((eps / 2) / M) == eps / 2) by (field; lra).
      nra. }
  assert (Hsum : pevalQ cs (lsum k) - 0 ==
                 (pevalQ cs (R k) - 0) + (pevalQ cs (lsum k) - pevalQ cs (R k))) by ring.
  rewrite (Qabs_wd _ _ Hsum).
  pose proof (Qabs_triangle (pevalQ cs (R k) - 0) (pevalQ cs (lsum k) - pevalQ cs (R k))).
  lra.
Qed.

Corollary liouville_process_is_transcendental :
  is_Cauchy lsum /\ ~ is_algebraic_process lsum.
Proof.
  split.
  - exact lsum_is_Cauchy.
  - apply liouville_class_transcendental, process_equiv_refl.
Qed.
