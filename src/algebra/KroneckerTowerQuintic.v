(** * KroneckerTowerQuintic.v — Kronecker's Quotient Functor F[x]/(p(x)),
      Invariance of Dimension & General Tower Law [M:F] = [M:L][L:F],
      Eisenstein's Criterion over Q[x], and Full Closure of x^5 - 6x + 3
      (Part XI, chapters 1, 2, 3, 5, and 6)

    Elements: coefficient lists over any decidable [Field] F (polynomials F[x]);
              canonical remainders modulo p(x) and Bezout cofactors; finite lists
              of vectors and bases over field extensions; integer polynomials and
              Eisenstein primes; bisection Cauchy sequences for the 3 real roots
              of x^5 - 6x + 3; all 24 five-cycles and 10 transpositions of S5.
    Roles:    F[x]/(p(x)) = role-universal root-adjunction floor (Kronecker);
              irreducibility of p = role-criterion of invertibility of nonzero
              residues; basis length = role-invariant rung [E:F]; prime p = 3 =
              role-Eisenstein certificate; 3 isolating intervals + 240 generator
              pairs = role-Galois obstruction witness for x^5 - 6x + 3.
    Rules:    Euclidean division + Bezout identity in F[x] => F[x]/(p(x)) is a
              [Field] iff p is irreducible, with decidable equality and power
              basis {1, alpha, ..., alpha^(d-1)} of size deg p; Gaussian row
              elimination => every two bases have the same length and tower
              degrees multiply ([M:F] = [M:L]*[L:F]), blocking every irreducible
              polynomial of non-power-of-2 degree from any [QuadTower]; Gauss +
              Eisenstein => x^5 - 6x + 3 is irreducible over Q, has Constructive
              degree-5 Kronecker field, has EXACTLY 3 Cauchy-real roots, and
              EVERY subgroup of S5 containing ANY 5-cycle and ANY transposition
              is unsolvable (~ SolvableFrom S5 H).

    ============ E/R/R разбор ============
      Rules (L5): алгоритм деления с остатком и соотношение Безу в F[x] делают
                  фактор F[x]/(p(x)) полем тогда и только тогда, когда p
                  неприводим; обмен Штейница фиксирует инвариантность длины
                  базиса и общий закон башни [M:F] = [M:L]*[L:F]; лемма Гаусса
                  о примитивных многочленах и критерий Эйзенштейна дают общий
                  признак неприводимости над Q[x] любой степени; строгая
                  монотонность по кусочным зонам и групповая сопряжённость в S5
                  замыкают анализ и групповое препятствие для x^5 - 6x + 3.
      Roles (L4): F[x]/(p(x)) — роль-универсальный этаж присоединения корня
                  (Кронекер); длина базиса — роль-инвариантный ярус степени;
                  делимость [L:F] | [M:F] — роль-фильтр башни 2^k; три
                  изолирующих интервала и 240 пар (5-цикл, транспозиция) —
                  роль-свидетель неразрешимости для x^5 - 6x + 3.
      Elements  : конечные списки коэффициентов над разрешимым полем F, базисные
                  наборы и матрицы координат, целочисленные многочлены,
                  бисекционные последовательности Коши на Q и 120 перестановок
                  пяти точек (L1 + P4).

    PROVED (all closed under the global context — 0 axioms):
      - Part I (Kronecker quotient functor over any decidable Field F):
        Euclidean division [fp_divmod_spec], Extended Euclidean / Bezout
        algorithm [fp_egcd_spec], quotient ring [KronRing], field [KronExt],
        decidable equality [kron_eq_dec], equivalence [kron_field_iff_irreducible],
        universal root adjunction [kron_adjoins_root], power basis of length
        deg p [kron_power_basis];
      - Part II (Linear algebra & general Tower Law over arbitrary fields):
        Steinitz exchange bound [steinitz_bound], invariance of basis dimension
        [dimension_invariant], product basis [tower_product_basis], general
        Tower Law [general_tower_law], constructive row-reduction span decider
        [vec_in_span_dec_prop], subextension degree divisibility
        [subextension_degree_divides], 2^h basis of every [QuadTower]
        [quad_tower_has_pow2_basis], and general non-power-of-2 obstruction
        [quad_tower_irreducible_root_deg_divides_pow2],
        [odd_degree_irreducible_no_root_in_quad_tower];
      - Part III (Gauss primitive reduction + Eisenstein over Q[x]):
        [gauss_zp_mul_not_div], [zp_prim_part_spec], [eisenstein_irreducible_Q]
        for all degrees >= 1, irreducibility of x^5 - 6x + 3
        [quintic_x5m6x3_irreducible_Q], constructive degree-5 field
        [QuinticField] / [quintic_field_degree_5_and_root], and quadratic-tower
        impossibility [quintic_x5m6x3_no_root_in_quad_tower];
      - Part IV (Exact 3 Cauchy-real roots + universal S5 unsolvability):
        constructive bisection roots [quintic_r1], [quintic_r2], [quintic_r3]
        with full iff classification [quintic_exact_three_real_roots] and
        [quintic_no_four_distinct_real_roots]; semantic characterizations
        [is_transposition_iff_swap] (10 elements) and
        [is_5cycle_iff_single_orbit] (24 elements); universal generation and
        unsolvability across all 24 * 10 = 240 pairs
        [every_5cycle_transposition_generates_S5],
        [every_5cycle_transposition_subgroup_not_solvable]; unified capstone
        [quintic_x5m6x3_complete_closure].

    NOT claimed: construction of the full degree-<=120 splitting field of
    x^5 - 6x + 3 over Q or Complex numbers, the Galois-theoretic identification
    linking degree-5 irreducibility + 3 real / 2 non-real roots to a 5-cycle
    and complex-conjugation transposition inside Aut(Split(f)/Q), or the general
    equivalence "solvable by arbitrary n-th radicals <=> solvable Galois group".

    STATUS: 217 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith Znumtheory List Bool PeanoNat.
From Stdlib Require Import Lqa Setoid Morphisms Ring Ring_theory.
From ToS Require Import stdlib.GroupTheory stdlib.RingField CauchyReal.
From ToS Require Import algebra.FieldExtension algebra.QuadraticExtension.
From ToS Require Import algebra.IrreducibilityQ algebra.QuadraticTower.
From ToS Require Import algebra.SolvableGroup algebra.PermutationGroups.
Import ListNotations.
Open Scope Q_scope.

(* ===================================================================== *)
(*  PART I: KRONECKER'S QUOTIENT FUNCTOR F[x]/(p(x)) OVER ANY DECIDABLE   *)
(*          FIELD F (EUCLIDEAN DIVISION, BEZOUT, FIELD <-> IRREDUCIBLE)  *)
(* ===================================================================== *)

Section KroneckerFunctor.
  Variable F : Field.
  Hypothesis eq_dec : forall x y : fld_car F, {fld_eq F x y} + {~ fld_eq F x y}.

  Local Notation K := (fld_car F).
  Local Notation G := (r_add_group (f_ring F)).
  Local Notation R := (f_ring F).
  Local Notation "x =f y" := (fld_eq F x y) (at level 70, no associativity).
  Local Notation "x +f y" := (fld_add F x y) (at level 50, left associativity).
  Local Notation "x *f y" := (fld_mul F x y) (at level 40, left associativity).
  Local Notation "-f x" := (fld_opp F x) (at level 35, right associativity).
  Local Notation zero := (fld_0 F).
  Local Notation one := (fld_1 F).
  Local Notation inv := (f_inv F).

  #[local] Instance kf_eq_equiv : Equivalence (fld_eq F) := fld_sth F.
  #[local] Instance kf_add_proper :
    Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_add F) := Radd_ext (fld_ext F).
  #[local] Instance kf_mul_proper :
    Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_mul F) := Rmul_ext (fld_ext F).
  #[local] Instance kf_opp_proper :
    Proper (fld_eq F ==> fld_eq F) (fld_opp F) := Ropp_ext (fld_ext F).
  #[local] Instance kf_inv_proper :
    Proper (fld_eq F ==> fld_eq F) (f_inv F) := fld_inv_proper F.

  Add Ring kf_ring : (fld_rth F) (setoid (fld_sth F) (fld_ext F)).

  (* ---- 1. Coefficient access, extensional equality, canonical trim ---- *)

  Fixpoint fp_coeff (p : list K) (i : nat) : K :=
    match p with
    | [] => zero
    | a :: rest => match i with 0%nat => a | S j => fp_coeff rest j end
    end.

  Definition fp_eq (p q : list K) : Prop :=
    forall i : nat, fp_coeff p i =f fp_coeff q i.

  Lemma fp_eq_refl : forall p, fp_eq p p.
  Proof. intros p i. reflexivity. Qed.

  Lemma fp_eq_sym : forall p q, fp_eq p q -> fp_eq q p.
  Proof. intros p q H i. symmetry. exact (H i). Qed.

  Lemma fp_eq_trans : forall p q r, fp_eq p q -> fp_eq q r -> fp_eq p r.
  Proof. intros p q r H1 H2 i. transitivity (fp_coeff q i); auto. Qed.

  Lemma fp_sth : Equivalence fp_eq.
  Proof. split; [exact fp_eq_refl | exact fp_eq_sym | exact fp_eq_trans]. Qed.
  #[local] Instance fp_eq_equiv : Equivalence fp_eq := fp_sth.

  Lemma fp_coeff_ge_len : forall (p : list K) (i : nat),
    (length p <= i)%nat -> fp_coeff p i =f zero.
  Proof.
    induction p as [|a rest IH]; intros i Hi; simpl in *; [reflexivity |].
    destruct i as [|j]; [lia | apply IH; lia].
  Qed.

  Fixpoint fp_trim (p : list K) : list K :=
    match p with
    | [] => []
    | a :: rest =>
        match fp_trim rest with
        | [] => if eq_dec a zero then [] else [a]
        | t => a :: t
        end
    end.

  Lemma fp_coeff_trim : forall (p : list K) (i : nat),
    fp_coeff (fp_trim p) i =f fp_coeff p i.
  Proof.
    induction p as [|a rest IH]; intro i; [reflexivity |].
    cbn [fp_trim]. destruct (fp_trim rest) as [|b t] eqn:Ht.
    - destruct (eq_dec a zero) as [Ha0 | Ha_nz].
      + destruct i as [|i']; simpl; [symmetry; exact Ha0 | exact (IH i')].
      + destruct i as [|i']; simpl; [reflexivity | exact (IH i')].
    - destruct i as [|i']; simpl; [reflexivity | exact (IH i')].
  Qed.

  Lemma fp_trim_eq : forall p, fp_eq (fp_trim p) p.
  Proof. intros p i. apply fp_coeff_trim. Qed.

  Lemma fp_trim_last_nz : forall p : list K,
    fp_trim p = [] \/ ~ last (fp_trim p) zero =f zero.
  Proof.
    induction p as [|a rest IH]; [left; reflexivity |].
    cbn [fp_trim]. destruct (fp_trim rest) as [|b t] eqn:Ht.
    - destruct (eq_dec a zero) as [Ha0 | Ha_nz].
      + left; reflexivity.
      + right; simpl; exact Ha_nz.
    - right. destruct IH as [Hnil | Hnz]; [congruence |].
      change (last (a :: b :: t) zero) with (last (b :: t) zero). exact Hnz.
  Qed.

  Definition fp_len (p : list K) : nat := length (fp_trim p).

  Lemma fp_coeff_last_nz : forall (p : list K) (d : nat),
    fp_len p = S d -> ~ fp_coeff p d =f zero.
  Proof.
    intros p d Hlen. unfold fp_len in Hlen.
    destruct (fp_trim_last_nz p) as [Hnil | Hnz].
    - rewrite Hnil in Hlen; simpl in Hlen; lia.
    - intro H0. apply Hnz.
      rewrite <- (fp_coeff_trim p d) in H0.
      assert (Hnth : fp_coeff (fp_trim p) d = last (fp_trim p) zero).
      { clear -Hlen. revert d Hlen.
        induction (fp_trim p) as [|x xs IH]; intros d Hlen; simpl in Hlen; [lia |].
        destruct xs as [|y ys].
        - simpl in Hlen. assert (d = 0)%nat by lia. subst d. reflexivity.
        - destruct d as [|d']; [simpl in Hlen; lia |].
          change (last (x :: y :: ys) zero) with (last (y :: ys) zero).
          simpl. apply IH. simpl in Hlen |- *. lia. }
      rewrite <- Hnth. exact H0.
  Qed.

  Lemma fp_len_le_iff : forall (p : list K) (n : nat),
    (fp_len p <= n)%nat <-> (forall i : nat, (n <= i)%nat -> fp_coeff p i =f zero).
  Proof.
    intros p n. split.
    - intros Hlen i Hi. rewrite <- fp_coeff_trim.
      apply fp_coeff_ge_len. unfold fp_len in Hlen. lia.
    - intro Hall. destruct (Nat.le_gt_cases (fp_len p) n) as [Hle | Hgt]; [exact Hle |].
      destruct (fp_len p) as [|d] eqn:Hd; [lia |].
      exfalso. apply (fp_coeff_last_nz p d Hd). apply Hall. lia.
  Qed.

  Lemma fp_len_compat : forall p q : list K, fp_eq p q -> fp_len p = fp_len q.
  Proof.
    intros p q Hpq.
    assert (H1 : (fp_len p <= fp_len q)%nat).
    { apply fp_len_le_iff. intros i Hi. rewrite (Hpq i).
      exact (proj1 (fp_len_le_iff q (fp_len q)) (Nat.le_refl _) i Hi). }
    assert (H2 : (fp_len q <= fp_len p)%nat).
    { apply fp_len_le_iff. intros i Hi. rewrite <- (Hpq i).
      exact (proj1 (fp_len_le_iff p (fp_len p)) (Nat.le_refl _) i Hi). }
    lia.
  Qed.

  Lemma fp_len_zero_iff : forall p : list K, fp_len p = 0%nat <-> fp_eq p [].
  Proof.
    intro p. split.
    - intro H0. intro i.
      pose proof (proj1 (fp_len_le_iff p 0) (ltac:(lia)) i (ltac:(lia))) as Hi.
      rewrite (fp_coeff_ge_len [] i (ltac:(simpl; lia))). exact Hi.
    - intro Heq. rewrite (fp_len_compat p [] Heq). reflexivity.
  Qed.

  Lemma fp_eq_dec : forall p q : list K, {fp_eq p q} + {~ fp_eq p q}.
  Proof.
    intros p q.
    set (N := Nat.max (length p) (length q)).
    assert (Hcheck : forall m : nat,
      {forall i : nat, (i < m)%nat -> fp_coeff p i =f fp_coeff q i} +
      {~ (forall i : nat, (i < m)%nat -> fp_coeff p i =f fp_coeff q i)}).
    { induction m as [|m' IH].
      - left. intros i Hi; lia.
      - destruct IH as [Hok | Hbad].
        + destruct (eq_dec (fp_coeff p m') (fp_coeff q m')) as [Hm | Hnm].
          * left. intros i Hi.
            destruct (Nat.eq_dec i m') as [-> | Hne]; [exact Hm | apply Hok; lia].
          * right. intro Hall. apply Hnm, Hall. lia.
        + right. intro Hall. apply Hbad. intros i Hi; apply Hall; lia. }
    destruct (Hcheck N) as [Hok | Hbad].
    - left. intro i. destruct (Nat.lt_ge_cases i N) as [Hlt | Hge].
      + exact (Hok i Hlt).
      + rewrite !fp_coeff_ge_len by lia. reflexivity.
    - right. intro Hall. apply Hbad. intros i _; exact (Hall i).
  Qed.

  (* ---- 2. Polynomial ring structure over F ---- *)

  Fixpoint fp_add (p q : list K) : list K :=
    match p, q with
    | [], _ => q
    | _, [] => p
    | a :: p', b :: q' => (a +f b) :: fp_add p' q'
    end.

  Fixpoint fp_opp (p : list K) : list K :=
    match p with
    | [] => []
    | a :: rest => (-f a) :: fp_opp rest
    end.

  Definition fp_sub (p q : list K) : list K := fp_add p (fp_opp q).

  Fixpoint fp_scale (c : K) (p : list K) : list K :=
    match p with
    | [] => []
    | a :: rest => (c *f a) :: fp_scale c rest
    end.

  Fixpoint fp_mul (p q : list K) : list K :=
    match p with
    | [] => []
    | a :: p' => fp_add (fp_scale a q) (zero :: fp_mul p' q)
    end.

  Lemma fp_coeff_nil : forall i, fp_coeff [] i =f zero.
  Proof. intro i; unfold fp_coeff; destruct i; reflexivity. Qed.

  Lemma fp_coeff_add : forall p q i,
    fp_coeff (fp_add p q) i =f fp_coeff p i +f fp_coeff q i.
  Proof.
    induction p as [|a p' IH]; intros [|b q'] i; unfold fp_coeff; simpl.
    - destruct i; ring.
    - destruct i; ring.
    - destruct i; ring.
    - destruct i as [|i']; [ring | apply IH].
  Qed.

  Lemma fp_coeff_opp : forall p i,
    fp_coeff (fp_opp p) i =f -f (fp_coeff p i).
  Proof.
    induction p as [|a p' IH]; intro i; unfold fp_coeff; simpl.
    - destruct i; ring.
    - destruct i as [|i']; [ring | apply IH].
  Qed.

  Lemma fp_coeff_scale : forall c p i,
    fp_coeff (fp_scale c p) i =f c *f fp_coeff p i.
  Proof.
    intros c p. induction p as [|a p' IH]; intro i; unfold fp_coeff; simpl.
    - destruct i; ring.
    - destruct i as [|i']; [ring | apply IH].
  Qed.

  Lemma fp_coeff_shift : forall p i,
    fp_coeff (zero :: p) i =f match i with 0%nat => zero | S j => fp_coeff p j end.
  Proof. intros p [|j]; reflexivity. Qed.

  Lemma fp_add_compat : forall p p' q q',
    fp_eq p p' -> fp_eq q q' -> fp_eq (fp_add p q) (fp_add p' q').
  Proof.
    intros p p' q q' Hp Hq i. rewrite !fp_coeff_add, (Hp i), (Hq i). reflexivity.
  Qed.

  Lemma fp_opp_compat : forall p p', fp_eq p p' -> fp_eq (fp_opp p) (fp_opp p').
  Proof. intros p p' Hp i. rewrite !fp_coeff_opp, (Hp i). reflexivity. Qed.

  Lemma fp_scale_compat : forall c c' p p',
    c =f c' -> fp_eq p p' -> fp_eq (fp_scale c p) (fp_scale c' p').
  Proof.
    intros c c' p p' Hc Hp i. rewrite !fp_coeff_scale, Hc, (Hp i). reflexivity.
  Qed.

  Lemma fp_shift_compat : forall p p', fp_eq p p' -> fp_eq (zero :: p) (zero :: p').
  Proof. intros p p' Hp [|j]; [reflexivity | exact (Hp j)]. Qed.

  Lemma fp_mul_compat : forall p p' q q',
    fp_eq p p' -> fp_eq q q' -> fp_eq (fp_mul p q) (fp_mul p' q').
  Proof.
    assert (Hright : forall p q q', fp_eq q q' -> fp_eq (fp_mul p q) (fp_mul p q')).
    { induction p as [|a p' IH]; intros q q' Hq; [reflexivity |].
      cbn [fp_mul]. apply fp_add_compat.
      - apply fp_scale_compat; [reflexivity | exact Hq].
      - apply fp_shift_compat, IH, Hq. }
    assert (Hnil_l : forall p, fp_eq p [] -> forall q, fp_eq (fp_mul p q) []).
    { induction p as [|a p' IH]; intros Hp q; [reflexivity |].
      cbn [fp_mul]. intro i. rewrite fp_coeff_add, fp_coeff_scale, fp_coeff_shift, fp_coeff_nil.
      assert (Ha : a =f zero) by exact (Hp 0%nat).
      assert (Hp' : fp_eq p' []) by (intro j; exact (Hp (S j))).
      rewrite Ha. destruct i as [|j]; [ring | rewrite (IH Hp' q j), fp_coeff_nil; ring]. }
    induction p as [|a rest IH]; intros [|b rest'] q q' Hp Hq.
    - reflexivity.
    - symmetry. apply Hnil_l. symmetry; exact Hp.
    - apply Hnil_l; exact Hp.
    - cbn [fp_mul]. apply fp_add_compat.
      + apply fp_scale_compat; [exact (Hp 0%nat) | exact Hq].
      + apply fp_shift_compat, IH; [intro j; exact (Hp (S j)) | exact Hq].
  Qed.

  Lemma fp_ext : ring_eq_ext fp_add fp_mul fp_opp fp_eq.
  Proof.
    constructor.
    - intros p p' Hp q q' Hq. exact (fp_add_compat p p' q q' Hp Hq).
    - intros p p' Hp q q' Hq. exact (fp_mul_compat p p' q q' Hp Hq).
    - intros p p' Hp. exact (fp_opp_compat p p' Hp).
  Qed.

  #[local] Instance fp_add_proper : Proper (fp_eq ==> fp_eq ==> fp_eq) fp_add := Radd_ext fp_ext.
  #[local] Instance fp_mul_proper : Proper (fp_eq ==> fp_eq ==> fp_eq) fp_mul := Rmul_ext fp_ext.
  #[local] Instance fp_opp_proper : Proper (fp_eq ==> fp_eq) fp_opp := Ropp_ext fp_ext.
  #[local] Instance fp_sub_proper : Proper (fp_eq ==> fp_eq ==> fp_eq) fp_sub.
  Proof. intros p p' Hp q q' Hq. unfold fp_sub. rewrite Hp, Hq; reflexivity. Qed.
  #[local] Instance fp_shift_proper : Proper (fp_eq ==> fp_eq) (cons zero) := fp_shift_compat.
  #[local] Instance fp_scale_proper : Proper (fld_eq F ==> fp_eq ==> fp_eq) fp_scale.
  Proof. intros c c' Hc p p' Hp. exact (fp_scale_compat c c' p p' Hc Hp). Qed.

  Lemma fp_add_0_l : forall p, fp_eq (fp_add [] p) p.
  Proof. intros p i; reflexivity. Qed.

  Lemma fp_add_comm : forall p q, fp_eq (fp_add p q) (fp_add q p).
  Proof. intros p q i; rewrite !fp_coeff_add; ring. Qed.

  Lemma fp_add_assoc : forall p q r,
    fp_eq (fp_add p (fp_add q r)) (fp_add (fp_add p q) r).
  Proof. intros p q r i; rewrite !fp_coeff_add; ring. Qed.

  Lemma fp_opp_r : forall p, fp_eq (fp_add p (fp_opp p)) [].
  Proof. intros p i; rewrite fp_coeff_add, fp_coeff_opp, fp_coeff_nil; ring. Qed.

  Lemma fp_mul_1_l : forall p, fp_eq (fp_mul [one] p) p.
  Proof.
    intros p i. cbn [fp_mul]. rewrite fp_coeff_add, fp_coeff_scale, fp_coeff_shift.
    destruct i; [ring | unfold fp_coeff at 2; simpl; ring].
  Qed.

  Lemma fp_mul_nil_r : forall p, fp_eq (fp_mul p []) [].
  Proof.
    induction p as [|a p' IH]; [reflexivity |].
    cbn [fp_mul fp_scale fp_add]. intro i.
    rewrite fp_coeff_shift, fp_coeff_nil.
    destruct i as [|j]; [reflexivity | rewrite (IH j), fp_coeff_nil; reflexivity].
  Qed.

  Lemma fp_mul_shift_r : forall p q,
    fp_eq (fp_mul p (zero :: q)) (zero :: fp_mul p q).
  Proof.
    induction p as [|a p' IH]; intro q.
    - intro i; destruct i; reflexivity.
    - cbn [fp_mul fp_scale]. rewrite IH.
      intro i. destruct i as [|j]; [unfold fp_coeff; simpl; ring |].
      change (fp_coeff (fp_add ((a *f zero) :: fp_scale a q) (zero :: zero :: fp_mul p' q)) (S j))
        with (fp_coeff (fp_add (fp_scale a q) (zero :: fp_mul p' q)) j).
      reflexivity.
  Qed.

  Lemma fp_distrib_r : forall p q r,
    fp_eq (fp_mul (fp_add p q) r) (fp_add (fp_mul p r) (fp_mul q r)).
  Proof.
    induction p as [|a p' IH]; intros [|b q'] r.
    - reflexivity.
    - reflexivity.
    - simpl fp_add at 1; simpl fp_mul at 3; destruct (fp_mul (a :: p') r); reflexivity.
    - cbn [fp_add fp_mul]. rewrite IH.
      intro i. rewrite !fp_coeff_add, !fp_coeff_scale, !fp_coeff_shift.
      destruct i as [|j]; [ring | rewrite !fp_coeff_add; ring].
  Qed.

  Lemma fp_mul_comm : forall p q, fp_eq (fp_mul p q) (fp_mul q p).
  Proof.
    induction p as [|a p' IH]; intro q.
    - symmetry. apply fp_mul_nil_r.
    - cbn [fp_mul]. rewrite IH.
      assert (Hsc : forall b r, fp_eq (fp_scale b r) (fp_mul r [b])).
      { intros b r. induction r as [|c r' IHr]; [reflexivity |].
        cbn [fp_scale fp_mul]. rewrite <- IHr.
        intro i. destruct i as [|j]; simpl; [ring |].
        destruct (fp_scale b r'); destruct j; simpl; ring. }
      rewrite (Hsc a q), <- fp_mul_shift_r.
      transitivity (fp_mul q (fp_add [a] (zero :: p'))).
      + symmetry.
        assert (Hdist_l : forall u v w,
          fp_eq (fp_mul u (fp_add v w)) (fp_add (fp_mul u v) (fp_mul u w))).
        { induction u as [|c u' IHu]; intros v w; [reflexivity |].
          cbn [fp_mul]. rewrite IHu. intro i.
          rewrite !fp_coeff_add, !fp_coeff_scale, !fp_coeff_add, !fp_coeff_shift.
          destruct i as [|j]; [ring | rewrite !fp_coeff_add; ring]. }
        apply Hdist_l.
      + apply fp_mul_compat; [reflexivity |].
        destruct p'; intro i; destruct i; simpl; ring.
  Qed.

  Lemma fp_scale_mul_l : forall c p q,
    fp_eq (fp_mul (fp_scale c p) q) (fp_scale c (fp_mul p q)).
  Proof.
    intros c p q. induction p as [|a p' IH]; [reflexivity |].
    cbn [fp_scale fp_mul]. rewrite IH.
    intro i. rewrite !fp_coeff_scale, !fp_coeff_add, !fp_coeff_scale, !fp_coeff_shift.
    destruct i as [|j]; [ring | rewrite fp_coeff_scale; ring].
  Qed.

  Lemma fp_mul_assoc : forall p q r,
    fp_eq (fp_mul p (fp_mul q r)) (fp_mul (fp_mul p q) r).
  Proof.
    induction p as [|a p' IH]; intros q r; [reflexivity |].
    cbn [fp_mul]. rewrite fp_distrib_r, fp_scale_mul_l, IH.
    apply fp_add_compat.
    - reflexivity.
    - cbn [fp_mul]. intro i; rewrite fp_coeff_add, fp_coeff_scale, fp_coeff_shift.
      destruct i; ring.
  Qed.

  Lemma fp_rth : ring_theory [] [one] fp_add fp_mul fp_sub fp_opp fp_eq.
  Proof.
    constructor.
    - exact fp_add_0_l.
    - exact fp_add_comm.
    - exact fp_add_assoc.
    - exact fp_mul_1_l.
    - exact fp_mul_comm.
    - exact fp_mul_assoc.
    - exact fp_distrib_r.
    - intros p q; reflexivity.
    - exact fp_opp_r.
  Qed.

  Add Ring fp_poly_ring : fp_rth (setoid fp_sth fp_ext).

  (* ---- 3. Degree / length laws for multiplication & Euclidean division ---- *)

  Fixpoint fp_monom (k : nat) (c : K) : list K :=
    match k with
    | 0%nat => [c]
    | S k' => zero :: fp_monom k' c
    end.

  Lemma fp_coeff_monom : forall k c i,
    fp_coeff (fp_monom k c) i =f (if Nat.eq_dec i k then c else zero).
  Proof.
    induction k as [|k' IH]; intros c [|i]; simpl.
    - reflexivity.
    - unfold fp_coeff; simpl; destruct i; reflexivity.
    - reflexivity.
    - change (fp_coeff (zero :: fp_monom k' c) (S i)) with (fp_coeff (fp_monom k' c) i).
      rewrite IH. destruct (Nat.eq_dec i k') as [-> | Hne].
      + destruct (Nat.eq_dec (S k') (S k')) as [_ | Hc]; [reflexivity | congruence].
      + destruct (Nat.eq_dec (S i) (S k')) as [He | _]; [lia | reflexivity].
  Qed.

  Lemma fp_coeff_mul_monom : forall k c g i,
    fp_coeff (fp_mul (fp_monom k c) g) i =f
    (if (i <? k)%nat then zero else c *f fp_coeff g (i - k)%nat).
  Proof.
    induction k as [|k' IH]; intros c g i; cbn [fp_monom fp_mul].
    - simpl Nat.ltb. rewrite Nat.sub_0_r, fp_coeff_add, fp_coeff_scale, fp_coeff_shift.
      destruct i; simpl; ring.
    - rewrite fp_coeff_add, fp_coeff_scale, fp_coeff_shift.
      destruct i as [|i']; [simpl; ring |].
      change (S i' <? S k')%nat with (i' <? k')%nat.
      change (S i' - S k')%nat with (i' - k')%nat.
      rewrite IH. destruct (i' <? k')%nat; ring.
  Qed.

  Lemma fp_len_add_le : forall p q,
    (fp_len (fp_add p q) <= Nat.max (fp_len p) (fp_len q))%nat.
  Proof.
    intros p q. apply fp_len_le_iff. intros i Hi.
    rewrite fp_coeff_add.
    rewrite (proj1 (fp_len_le_iff p (fp_len p)) (Nat.le_refl _) i (ltac:(lia))).
    rewrite (proj1 (fp_len_le_iff q (fp_len q)) (Nat.le_refl _) i (ltac:(lia))).
    ring.
  Qed.

  Lemma fp_len_opp : forall p, fp_len (fp_opp p) = fp_len p.
  Proof.
    intro p. apply Nat.le_antisymm; apply fp_len_le_iff; intros i Hi.
    - rewrite fp_coeff_opp, (proj1 (fp_len_le_iff p (fp_len p)) (Nat.le_refl _) i Hi); ring.
    - pose proof (proj1 (fp_len_le_iff (fp_opp p) (fp_len (fp_opp p))) (Nat.le_refl _) i Hi) as H.
      rewrite fp_coeff_opp in H. transitivity (-f (-f fp_coeff p i)); [ring | rewrite H; ring].
  Qed.

  Lemma fp_mul_coeff_top : forall f g df dg,
    (fp_len f <= S df)%nat -> (fp_len g <= S dg)%nat ->
    fp_coeff (fp_mul f g) (df + dg)%nat =f fp_coeff f df *f fp_coeff g dg /\
    (forall i, (S (df + dg) <= i)%nat -> fp_coeff (fp_mul f g) i =f zero).
  Proof.
    induction f as [|a f' IH]; intros g df dg Hf Hg.
    - split.
      + cbn [fp_mul]. rewrite !fp_coeff_nil; ring.
      + intros i _; apply fp_coeff_nil.
    - cbn [fp_mul]. destruct df as [|df'].
      + (* fp_len (a :: f') <= 1 => f' == [] *)
        assert (Hf' : fp_eq f' []).
        { intro j. exact (proj1 (fp_len_le_iff (a :: f') 1) Hf (S j) (ltac:(lia))). }
        assert (Hmul0 : fp_eq (fp_mul f' g) []).
        { rewrite Hf'. reflexivity. }
        simpl Nat.add. split.
        * rewrite fp_coeff_add, fp_coeff_scale, fp_coeff_shift.
          destruct dg as [|dg']; [simpl; ring |].
          rewrite (Hmul0 dg'), fp_coeff_nil. simpl; ring.
        * intros i Hi. rewrite fp_coeff_add, fp_coeff_scale, fp_coeff_shift.
          rewrite (proj1 (fp_len_le_iff g (fp_len g)) (Nat.le_refl _) i (ltac:(lia))).
          destruct i as [|j]; [lia | rewrite (Hmul0 j), fp_coeff_nil; ring].
      + assert (Hf' : (fp_len f' <= S df')%nat).
        { apply fp_len_le_iff. intros j Hj.
          exact (proj1 (fp_len_le_iff (a :: f') (S (S df'))) Hf (S j) (ltac:(lia))). }
        destruct (IH g df' dg Hf' Hg) as [Htop Hhi].
        simpl Nat.add. split.
        * rewrite fp_coeff_add, fp_coeff_scale, fp_coeff_shift, Htop.
          rewrite (proj1 (fp_len_le_iff g (fp_len g)) (Nat.le_refl _) (S (df' + dg)) (ltac:(lia))).
          simpl; ring.
        * intros i Hi. destruct i as [|j]; [lia |].
          rewrite fp_coeff_add, fp_coeff_scale, fp_coeff_shift.
          rewrite (proj1 (fp_len_le_iff g (fp_len g)) (Nat.le_refl _) (S j) (ltac:(lia))).
          rewrite (Hhi j (ltac:(lia))). ring.
  Qed.

  Lemma fp_len_mul_nonzero : forall f g df dg,
    fp_len f = S df -> fp_len g = S dg ->
    fp_len (fp_mul f g) = S (df + dg).
  Proof.
    intros f g df dg Hf Hg.
    destruct (fp_mul_coeff_top f g df dg (ltac:(lia)) (ltac:(lia))) as [Htop Hhi].
    assert (Hle : (fp_len (fp_mul f g) <= S (df + dg))%nat)
      by (apply fp_len_le_iff; exact Hhi).
    assert (Hge : ~ (fp_len (fp_mul f g) <= df + dg)%nat).
    { intro Hlt.
      pose proof (proj1 (fp_len_le_iff (fp_mul f g) (df + dg)) Hlt (df + dg)%nat (Nat.le_refl _)) as H0.
      rewrite Htop in H0.
      pose proof (fp_coeff_last_nz f df Hf) as Hnzf.
      pose proof (fp_coeff_last_nz g dg Hg) as Hnzg.
      exact (Hnzg (fld_no_zero_div F _ _ H0 Hnzf)). }
    lia.
  Qed.

  (* Euclidean division step & fuel iteration *)
  Definition fp_div_step (f g : list K) : K * nat :=
    let lf := fp_len f in
    let lg := fp_len g in
    let df := pred lf in
    let dg := pred lg in
    (fp_coeff f df *f inv (fp_coeff g dg), (df - dg)%nat).

  Fixpoint fp_divmod_fuel (fuel : nat) (f g : list K) : list K * list K :=
    match fuel with
    | 0%nat => ([], fp_trim f)
    | S fuel' =>
        if (fp_len f <? fp_len g)%nat then ([], fp_trim f)
        else
          let '(c, k) := fp_div_step f g in
          let t := fp_monom k c in
          let f' := fp_sub f (fp_mul t g) in
          let '(q, r) := fp_divmod_fuel fuel' f' g in
          (fp_add t q, r)
    end.

  Definition fp_divmod (f g : list K) : list K * list K :=
    fp_divmod_fuel (S (fp_len f)) f g.

  Definition fp_rem (f g : list K) : list K := snd (fp_divmod f g).

  Lemma fp_div_step_shrinks : forall f g df dg,
    fp_len f = S df -> fp_len g = S dg -> (dg <= df)%nat ->
    let '(c, k) := fp_div_step f g in
    (fp_len (fp_sub f (fp_mul (fp_monom k c) g)) <= df)%nat.
  Proof.
    intros f g df dg Hf Hg Hle. unfold fp_div_step.
    rewrite Hf, Hg. simpl pred.
    apply fp_len_le_iff. intros i Hi.
    unfold fp_sub. rewrite fp_coeff_add, fp_coeff_opp, fp_coeff_mul_monom.
    destruct (Nat.eq_dec i df) as [-> | Hne].
    - assert (Hltb : (df <? df - dg)%nat = false) by (apply Nat.ltb_ge; lia).
      rewrite Hltb. replace (df - (df - dg))%nat with dg by lia.
      pose proof (fp_coeff_last_nz g dg Hg) as Hnzg.
      transitivity (fp_coeff f df +f -f (fp_coeff f df *f (fp_coeff g dg *f inv (fp_coeff g dg))));
        [ring |].
      rewrite (f_inv_r F (fp_coeff g dg) Hnzg). ring.
    - assert (Hi_gt : (S df <= i)%nat) by lia.
      rewrite (proj1 (fp_len_le_iff f (fp_len f)) (Nat.le_refl _) i (ltac:(lia))).
      destruct (i <? df - dg)%nat eqn:Hltb; [ring |].
      apply Nat.ltb_ge in Hltb.
      rewrite (proj1 (fp_len_le_iff g (fp_len g)) (Nat.le_refl _) (i - (df - dg))%nat (ltac:(lia))).
      ring.
  Qed.

  Lemma fp_divmod_fuel_spec : forall fuel f g dg,
    fp_len g = S dg -> (fp_len f < fuel)%nat ->
    let '(q, r) := fp_divmod_fuel fuel f g in
    fp_eq f (fp_add (fp_mul q g) r) /\ (fp_len r < S dg)%nat.
  Proof.
    induction fuel as [|fuel' IH]; intros f g dg Hg Hfuel; [lia |].
    cbn [fp_divmod_fuel]. rewrite Hg.
    destruct (fp_len f <? S dg)%nat eqn:Hlt.
    - apply Nat.ltb_lt in Hlt. split.
      + symmetry. transitivity (fp_add [] (fp_trim f)); [reflexivity |].
        rewrite fp_add_0_l. apply fp_trim_eq.
      + rewrite (fp_len_compat (fp_trim f) f (fp_trim_eq f)). exact Hlt.
    - apply Nat.ltb_ge in Hlt.
      destruct (fp_len f) as [|df] eqn:Hf; [lia |].
      assert (Hle_dg : (dg <= df)%nat) by lia.
      pose proof (fp_div_step_shrinks f g df dg Hf Hg Hle_dg) as Hshr.
      destruct (fp_div_step f g) as [c k] eqn:Hstep.
      set (t := fp_monom k c) in *.
      set (f' := fp_sub f (fp_mul t g)) in *.
      assert (Hf'_fuel : (fp_len f' < fuel')%nat) by lia.
      specialize (IH f' g dg Hg Hf'_fuel).
      destruct (fp_divmod_fuel fuel' f' g) as [q r].
      destruct IH as [Heq' Hlenr].
      split; [| exact Hlenr].
      unfold f' in Heq'.
      transitivity (fp_add (fp_sub f (fp_mul t g)) (fp_mul t g)); [ring |].
      rewrite Heq'. ring.
  Qed.

  Theorem fp_divmod_spec : forall f g,
    (1 <= fp_len g)%nat ->
    let '(q, r) := fp_divmod f g in
    fp_eq f (fp_add (fp_mul q g) r) /\ (fp_len r < fp_len g)%nat.
  Proof.
    intros f g Hg. destruct (fp_len g) as [|dg] eqn:Hlg; [lia |].
    unfold fp_divmod.
    exact (fp_divmod_fuel_spec (S (fp_len f)) f g dg Hlg (Nat.lt_succ_diag_r _)).
  Qed.

  (* ---- 4. Extended Euclidean algorithm (Bezout identity in F[x]) ---- *)

  Fixpoint fp_egcd_fuel (fuel : nat) (a b : list K) : list K * list K * list K :=
    match fuel with
    | 0%nat => (a, [one], [])
    | S fuel' =>
        if Nat.eqb (fp_len b) 0 then (a, [one], [])
        else
          let '(q, r) := fp_divmod a b in
          let '(g, u, v) := fp_egcd_fuel fuel' b r in
          (g, v, fp_sub u (fp_mul q v))
    end.

  Definition fp_egcd (a b : list K) : list K * list K * list K :=
    fp_egcd_fuel (S (fp_len b)) a b.

  Definition fp_divides (g a : list K) : Prop :=
    exists k : list K, fp_eq a (fp_mul k g).

  Lemma fp_egcd_fuel_spec : forall fuel a b,
    (fp_len b < fuel)%nat ->
    let '(g, u, v) := fp_egcd_fuel fuel a b in
    fp_eq (fp_add (fp_mul u a) (fp_mul v b)) g /\
    fp_divides g a /\ fp_divides g b /\
    ((1 <= fp_len a)%nat \/ (1 <= fp_len b)%nat -> (1 <= fp_len g)%nat).
  Proof.
    induction fuel as [|fuel' IH]; intros a b Hfuel; [lia |].
    cbn [fp_egcd_fuel].
    destruct (Nat.eqb (fp_len b) 0) eqn:Hb0.
    - apply Nat.eqb_eq in Hb0.
      pose proof (proj1 (fp_len_zero_iff b) Hb0) as Hbeq.
      repeat split.
      + ring.
      + exists [one]; ring.
      + exists []; rewrite Hbeq; ring.
      + intros [Ha | Hb]; [exact Ha | lia].
    - apply Nat.eqb_neq in Hb0.
      assert (Hb1 : (1 <= fp_len b)%nat) by lia.
      pose proof (fp_divmod_spec a b Hb1) as Hdiv.
      destruct (fp_divmod a b) as [q r].
      destruct Hdiv as [Hqr Hlenr].
      assert (Hr_fuel : (fp_len r < fuel')%nat) by lia.
      specialize (IH b r Hr_fuel).
      destruct (fp_egcd_fuel fuel' b r) as [[g u] v].
      destruct IH as [Hbez [[kb Hkb] [[kr Hkr] Hpos]]].
      assert (Hra : fp_eq r (fp_sub a (fp_mul q b))) by (rewrite Hqr; ring).
      repeat split.
      + transitivity (fp_add (fp_mul u b) (fp_mul v (fp_sub a (fp_mul q b)))); [ring |].
        rewrite <- Hra. exact Hbez.
      + exists (fp_add (fp_mul q kb) kr).
        rewrite Hqr, Hkb, Hkr. ring.
      + exists kb; exact Hkb.
      + intros _. apply Hpos. left; exact Hb1.
  Qed.

  Theorem fp_egcd_spec : forall a b,
    let '(g, u, v) := fp_egcd a b in
    fp_eq (fp_add (fp_mul u a) (fp_mul v b)) g /\
    fp_divides g a /\ fp_divides g b /\
    ((1 <= fp_len a)%nat \/ (1 <= fp_len b)%nat -> (1 <= fp_len g)%nat).
  Proof.
    intros a b. unfold fp_egcd.
    apply fp_egcd_fuel_spec. lia.
  Qed.

  (* ---- 5. Quotient ring F[x]/(p(x)) and Kronecker's Field Theorem ---- *)

  Definition fp_irreducible (p : list K) : Prop :=
    (2 <= fp_len p)%nat /\
    forall f g : list K, fp_eq p (fp_mul f g) ->
      fp_len f = 1%nat \/ fp_len g = 1%nat.

  Definition kron_eq (p a b : list K) : Prop :=
    fp_divides p (fp_sub a b).

  Lemma kron_eq_refl : forall p a, kron_eq p a a.
  Proof. intros p a; exists []; ring. Qed.

  Lemma kron_eq_sym : forall p a b, kron_eq p a b -> kron_eq p b a.
  Proof. intros p a b [q Hq]; exists (fp_opp q); transitivity (fp_opp (fp_sub a b)); [ring | rewrite Hq; ring]. Qed.

  Lemma kron_eq_trans : forall p a b c, kron_eq p a b -> kron_eq p b c -> kron_eq p a c.
  Proof.
    intros p a b c [q1 H1] [q2 H2]; exists (fp_add q1 q2).
    transitivity (fp_add (fp_sub a b) (fp_sub b c)); [ring | rewrite H1, H2; ring].
  Qed.

  Lemma kron_add_compat : forall p a a' b b',
    kron_eq p a a' -> kron_eq p b b' -> kron_eq p (fp_add a b) (fp_add a' b').
  Proof.
    intros p a a' b b' [q1 H1] [q2 H2]; exists (fp_add q1 q2).
    transitivity (fp_add (fp_sub a a') (fp_sub b b')); [ring | rewrite H1, H2; ring].
  Qed.

  Lemma kron_opp_compat : forall p a a',
    kron_eq p a a' -> kron_eq p (fp_opp a) (fp_opp a').
  Proof.
    intros p a a' [q Hq]; exists (fp_opp q).
    transitivity (fp_opp (fp_sub a a')); [ring | rewrite Hq; ring].
  Qed.

  Lemma kron_mul_compat : forall p a a' b b',
    kron_eq p a a' -> kron_eq p b b' -> kron_eq p (fp_mul a b) (fp_mul a' b').
  Proof.
    intros p a a' b b' [q1 H1] [q2 H2].
    exists (fp_add (fp_mul b q1) (fp_mul a' q2)).
    transitivity (fp_add (fp_mul b (fp_sub a a')) (fp_mul a' (fp_sub b b')));
      [ring | rewrite H1, H2; ring].
  Qed.

  Lemma fp_eq_implies_kron : forall p a b, fp_eq a b -> kron_eq p a b.
  Proof. intros p a b Hab; exists []; rewrite Hab; ring. Qed.

  Definition KronGroup (p : list K) : Group :=
    mkGroup (list K) (kron_eq p) fp_add [] fp_opp
      (kron_eq_refl p) (kron_eq_sym p) (kron_eq_trans p)
      (kron_add_compat p) (kron_opp_compat p)
      (fun a b c => fp_eq_implies_kron p _ _ (fp_eq_sym _ _ (fp_add_assoc a b c)))
      (fun a => fp_eq_implies_kron p _ _ (fp_add_0_l a))
      (fun a => fp_eq_implies_kron p _ _
        (fp_eq_trans _ _ _ (fp_add_comm (fp_opp a) a) (fp_opp_r a))).

  Definition KronRing (p : list K) : Ring :=
    mkRing (KronGroup p) fp_mul [one]
      (kron_mul_compat p)
      (fun a b c => fp_eq_implies_kron p _ _ (fp_eq_sym _ _ (fp_mul_assoc a b c)))
      (fun a b => fp_eq_implies_kron p _ _ (fp_mul_comm a b))
      (fun a => fp_eq_implies_kron p _ _ (fp_mul_1_l a))
      (fun a b c => fp_eq_implies_kron p _ _
        (fp_eq_trans _ _ _ (fp_mul_comm a (fp_add b c))
          (fp_eq_trans _ _ _ (fp_distrib_r b c a)
            (fp_add_compat _ _ _ _ (fp_mul_comm b a) (fp_mul_comm c a))))).

  Lemma kron_zero_iff_rem_zero : forall p a,
    (1 <= fp_len p)%nat ->
    (kron_eq p a [] <-> fp_eq (fp_rem a p) []).
  Proof.
    intros p a Hp.
    pose proof (fp_divmod_spec a p Hp) as Hdiv.
    unfold fp_rem. destruct (fp_divmod a p) as [q r]; cbn [snd].
    destruct Hdiv as [Hqr Hlenr]. split.
    - intros [k Hk].
      assert (Hr_mul : fp_eq r (fp_mul (fp_sub k q) p)).
      { transitivity (fp_sub (fp_sub a []) (fp_mul q p)); [rewrite Hqr; ring | rewrite Hk; ring]. }
      destruct (Nat.eq_dec (fp_len (fp_sub k q)) 0) as [Hz | Hnz].
      + pose proof (proj1 (fp_len_zero_iff _) Hz) as H0.
        rewrite Hr_mul, H0. ring.
      + exfalso.
        destruct (fp_len (fp_sub k q)) as [|dk] eqn:Hdk; [lia |].
        destruct (fp_len p) as [|dp] eqn:Hdp; [lia |].
        pose proof (fp_len_mul_nonzero _ _ dk dp Hdk Hdp) as Hlm.
        rewrite <- (fp_len_compat _ _ Hr_mul) in Hlm. lia.
    - intro Hr0. exists q. rewrite Hqr, Hr0. ring.
  Qed.

  Lemma kron_eq_dec : forall p a b,
    (1 <= fp_len p)%nat -> {kron_eq p a b} + {~ kron_eq p a b}.
  Proof.
    intros p a b Hp.
    destruct (fp_eq_dec (fp_rem (fp_sub a b) p) []) as [Hz | Hnz].
    - left. destruct (proj2 (kron_zero_iff_rem_zero p (fp_sub a b) Hp) Hz) as [q Hq].
      exists q. transitivity (fp_sub (fp_sub a b) []); [ring | exact Hq].
    - right. intro Hk. apply Hnz.
      destruct Hk as [q Hq].
      apply (proj1 (kron_zero_iff_rem_zero p (fp_sub a b) Hp)).
      exists q; rewrite Hq; ring.
  Qed.

  Lemma kron_rem_equiv : forall p a,
    (1 <= fp_len p)%nat -> kron_eq p a (fp_rem a p).
  Proof.
    intros p a Hp. pose proof (fp_divmod_spec a p Hp) as Hdiv.
    unfold fp_rem. destruct (fp_divmod a p) as [q r]; cbn [snd].
    destruct Hdiv as [Hqr _]. exists q. rewrite Hqr. ring.
  Qed.

  (* Clean inverse definition parameterized by p with 2 <= fp_len p *)
  Section KroneckerField.
    Variable p : list K.
    Hypothesis Hirr : fp_irreducible p.

    Lemma kron_p_pos : (1 <= fp_len p)%nat.
    Proof. destruct Hirr as [H2 _]; lia. Qed.

    Definition kron_inv (a : list K) : list K :=
      if kron_eq_dec p a [] kron_p_pos then []
      else
        let '(g, u, _) := fp_egcd a p in
        fp_scale (inv (fp_coeff g 0)) u.

    Lemma fp_len_1_is_const : forall g : list K,
      fp_len g = 1%nat -> ~ fp_coeff g 0 =f zero /\ fp_eq g [fp_coeff g 0].
    Proof.
      intros g Hg. split.
      - exact (fp_coeff_last_nz g 0 Hg).
      - intro i. destruct i as [|i'].
        + reflexivity.
        + simpl. exact (proj1 (fp_len_le_iff g 1) (ltac:(lia)) (S i') (ltac:(lia))).
    Qed.

    Lemma kron_inv_r_raw : forall a : list K,
      ~ kron_eq p a [] -> kron_eq p (fp_mul a (kron_inv a)) [one].
    Proof.
      intros a Ha_nz. unfold kron_inv.
      destruct (kron_eq_dec p a [] kron_p_pos) as [Hz | _]; [contradiction |].
      pose proof (fp_egcd_spec a p) as Hegcd.
      destruct (fp_egcd a p) as [[g u] v].
      destruct Hegcd as [Hbez [[ka Hka] [[kp Hkp] Hpos]]].
      destruct Hirr as [Hp2 Hirr_fac].
      (* p = kp * g => either fp_len kp = 1 or fp_len g = 1 *)
      destruct (Hirr_fac kp g Hkp) as [Hkp1 | Hg1].
      - (* fp_len kp = 1 => p divides g => p divides a, contradiction! *)
        exfalso. apply Ha_nz.
        destruct (fp_len_1_is_const kp Hkp1) as [Hc_nz Hkp_c].
        set (ck := inv (fp_coeff kp 0)).
        exists (fp_mul ka [ck]).
        transitivity a; [ring |].
        rewrite Hka.
        assert (Hg_p : fp_eq g (fp_mul [ck] p)).
        { rewrite Hkp.
          transitivity (fp_mul [ck] (fp_mul [fp_coeff kp 0] g)).
          - transitivity (fp_mul (fp_mul [ck] [fp_coeff kp 0]) g); [| ring].
            assert (H1 : fp_eq (fp_mul [ck] [fp_coeff kp 0]) [one]).
            { intro i. destruct i as [|i'].
              - unfold ck; simpl.
                transitivity (fp_coeff kp 0 *f inv (fp_coeff kp 0)); [ring |].
                rewrite (f_inv_r F _ Hc_nz); ring.
              - simpl; destruct i'; simpl; ring. }
            rewrite H1; ring.
          - apply fp_mul_compat; [reflexivity |].
            apply fp_mul_compat; [symmetry; exact Hkp_c | reflexivity]. }
        rewrite Hg_p; ring.
      - (* fp_len g = 1 => Bezout gives inverse! *)
        destruct (fp_len_1_is_const g Hg1) as [Hc_nz Hg_c].
        set (ci := inv (fp_coeff g 0)).
        exists (fp_opp (fp_scale ci v)).
        assert (Hsc_mul : forall y, fp_eq (fp_scale ci y) (fp_mul [ci] y)).
        { intro y. intro i. cbn [fp_mul].
          rewrite fp_coeff_add, fp_coeff_scale, fp_coeff_shift.
          destruct i; simpl; ring. }
        rewrite !Hsc_mul.
        assert (Hci_g : fp_eq (fp_mul [ci] g) [one]).
        { transitivity (fp_mul [ci] [fp_coeff g 0]).
          - apply fp_mul_compat; [reflexivity | exact Hg_c].
          - intro i; destruct i as [|i'].
            + unfold ci; simpl.
              transitivity (fp_coeff g 0 *f inv (fp_coeff g 0)); [ring |].
              rewrite (f_inv_r F _ Hc_nz); ring.
            + simpl; destruct i'; simpl; ring. }
        transitivity (fp_add (fp_sub (fp_mul [ci] (fp_add (fp_mul u a) (fp_mul v p))) [one])
                             (fp_mul (fp_opp (fp_mul [ci] v)) p)); [ring |].
        rewrite Hbez, Hci_g. ring.
    Qed.

    Lemma kron_inv_compat : forall a a' : list K,
      kron_eq p a a' -> kron_eq p (kron_inv a) (kron_inv a').
    Proof.
      intros a a' Haa'.
      destruct (kron_eq_dec p a [] kron_p_pos) as [Ha0 | Ha_nz].
      - assert (Ha'0 : kron_eq p a' [])
          by (apply kron_eq_trans with a; [apply kron_eq_sym; exact Haa' | exact Ha0]).
        unfold kron_inv.
        destruct (kron_eq_dec p a [] kron_p_pos); [| contradiction].
        destruct (kron_eq_dec p a' [] kron_p_pos); [apply kron_eq_refl | contradiction].
      - assert (Ha'_nz : ~ kron_eq p a' []).
        { intro Ha'0. apply Ha_nz. apply kron_eq_trans with a'; assumption. }
        pose proof (kron_inv_r_raw a Ha_nz) as Hu.
        pose proof (kron_inv_r_raw a' Ha'_nz) as Hu'.
        (* Uniqueness of inverse in commutative ring KronRing p *)
        set (u := kron_inv a) in *.
        set (u' := kron_inv a') in *.
        apply kron_eq_trans with (fp_mul u [one]).
        { apply fp_eq_implies_kron; ring. }
        apply kron_eq_trans with (fp_mul u (fp_mul a' u')).
        { apply kron_mul_compat; [apply kron_eq_refl | apply kron_eq_sym; exact Hu']. }
        apply kron_eq_trans with (fp_mul (fp_mul a u) u').
        { apply kron_eq_trans with (fp_mul (fp_mul a' u) u').
          - apply fp_eq_implies_kron; ring.
          - apply kron_mul_compat; [| apply kron_eq_refl].
            apply kron_mul_compat; [apply kron_eq_sym; exact Haa' | apply kron_eq_refl]. }
        apply kron_eq_trans with (fp_mul [one] u').
        { apply kron_mul_compat; [exact Hu | apply kron_eq_refl]. }
        apply fp_eq_implies_kron; ring.
    Qed.

    (** ★ KRONECKER'S QUOTIENT FIELD F[x]/(p(x)) *)
    Definition KronExt : Field :=
      mkField (KronRing p) kron_inv kron_inv_compat kron_inv_r_raw.

    Lemma kron_nontrivial : ~ fld_eq KronExt (fld_1 KronExt) (fld_0 KronExt).
    Proof.
      change (~ kron_eq p [one] []).
      intro H10. destruct H10 as [q Hq].
      pose proof (proj1 Hirr) as Hp2.
      assert (Hone : ~ one =f zero).
      { intro H0.
        assert (Hall0 : fp_eq p []).
        { intro i. transitivity (one *f fp_coeff p i); [ring | rewrite H0, fp_coeff_nil; ring]. }
        pose proof (proj2 (fp_len_zero_iff p) Hall0) as Hlp. lia. }
      assert (Hlen1 : fp_len (fp_sub [one] []) = 1%nat).
      { apply Nat.le_antisymm.
        - apply fp_len_le_iff. intros [|i] Hi; [lia | unfold fp_sub, fp_coeff; simpl; destruct i; ring].
        - destruct (fp_len (fp_sub [one] [])) as [|d] eqn:Hd; [| lia].
          exfalso. apply Hone.
          pose proof (proj1 (fp_len_zero_iff _) Hd 0%nat) as H0.
          unfold fp_sub, fp_coeff in H0; simpl in H0. exact H0. }
      destruct (fp_len q) as [|dq] eqn:Hdq.
      - pose proof (proj1 (fp_len_zero_iff q) Hdq) as Hq0.
        assert (Hsub0 : fp_eq (fp_sub [one] []) []) by (rewrite Hq, Hq0; ring).
        pose proof (proj2 (fp_len_zero_iff _) Hsub0) as H0; lia.
      - destruct (fp_len p) as [|dp] eqn:Hdp; [lia |].
        pose proof (fp_len_mul_nonzero q p dq dp Hdq Hdp) as Hlm.
        rewrite <- (fp_len_compat _ _ Hq) in Hlm. lia.
    Qed.

  End KroneckerField.

  (* Converse of Kronecker: if every nonzero residue mod p is invertible, p is irreducible *)
  Theorem kron_field_iff_irreducible : forall p : list K,
    ~ one =f zero ->
    (2 <= fp_len p)%nat ->
    (fp_irreducible p <->
      forall a : list K, ~ kron_eq p a [] -> exists b : list K, kron_eq p (fp_mul a b) [one]).
  Proof.
    intros p Hone Hp2. split.
    - intros Hirr a Ha_nz. exists (kron_inv p Hirr a).
      exact (kron_inv_r_raw p Hirr a Ha_nz).
    - intros Hinv. split; [exact Hp2 |].
      intros f g Hfg.
      destruct (fp_len f) as [|df] eqn:Hlf.
      { exfalso. pose proof (proj1 (fp_len_zero_iff f) Hlf) as Hf0.
        assert (Hp0 : fp_eq p []) by (rewrite Hfg, Hf0; ring).
        pose proof (proj2 (fp_len_zero_iff p) Hp0); lia. }
      destruct (fp_len g) as [|dg] eqn:Hlg.
      { exfalso. pose proof (proj1 (fp_len_zero_iff g) Hlg) as Hg0.
        assert (Hp0 : fp_eq p []) by (rewrite Hfg, Hg0; ring).
        pose proof (proj2 (fp_len_zero_iff p) Hp0); lia. }
      pose proof (fp_len_mul_nonzero f g df dg Hlf Hlg) as Hmul_len.
      rewrite <- (fp_len_compat _ _ Hfg) in Hmul_len.
      destruct (Nat.eq_dec df 0) as [-> | Hdf]; [left; reflexivity |].
      destruct (Nat.eq_dec dg 0) as [-> | Hdg]; [right; reflexivity |].
      (* Both df >= 1 and dg >= 1 => fp_len f < fp_len p and fp_len g < fp_len p *)
      exfalso.
      assert (Hf_nz : ~ kron_eq p f []).
      { intros [q Hq].
        destruct (fp_len q) as [|dq] eqn:Hdq.
        - pose proof (proj1 (fp_len_zero_iff q) Hdq) as Hq0.
          assert (Hf0 : fp_eq f []) by (transitivity (fp_sub f []); [ring | rewrite Hq, Hq0; ring]).
          pose proof (proj2 (fp_len_zero_iff f) Hf0); lia.
        - destruct (fp_len p) as [|dp] eqn:Hdp; [lia |].
          pose proof (fp_len_mul_nonzero q p dq dp Hdq Hdp) as Hqp.
          assert (Hsub : fp_len (fp_sub f []) = fp_len f)
            by (apply fp_len_compat; ring).
          rewrite <- (fp_len_compat _ _ Hq), Hsub in Hqp. lia. }
      assert (Hg_nz : ~ kron_eq p g []).
      { intros [q Hq].
        destruct (fp_len q) as [|dq] eqn:Hdq.
        - pose proof (proj1 (fp_len_zero_iff q) Hdq) as Hq0.
          assert (Hg0 : fp_eq g []) by (transitivity (fp_sub g []); [ring | rewrite Hq, Hq0; ring]).
          pose proof (proj2 (fp_len_zero_iff g) Hg0); lia.
        - destruct (fp_len p) as [|dp] eqn:Hdp; [lia |].
          pose proof (fp_len_mul_nonzero q p dq dp Hdq Hdp) as Hqp.
          assert (Hsub : fp_len (fp_sub g []) = fp_len g)
            by (apply fp_len_compat; ring).
          rewrite <- (fp_len_compat _ _ Hq), Hsub in Hqp. lia. }
      destruct (Hinv f Hf_nz) as [b [qb Hqb]].
      apply Hg_nz.
      exists (fp_sub b (fp_mul g qb)).
      transitivity (fp_sub (fp_mul b (fp_mul f g)) (fp_mul g (fp_sub (fp_mul f b) [one])));
        [ring |].
      rewrite <- Hfg, Hqb. ring.
  Qed.

  (* ---- 6. Polynomial evaluation in extensions & adjoined root of p ---- *)

  Fixpoint fp_eval_ext (E : Field) (iota : K -> fld_car E)
                       (f : list K) (alpha : fld_car E) : fld_car E :=
    match f with
    | [] => fld_0 E
    | a :: rest => fld_add E (iota a) (fld_mul E alpha (fp_eval_ext E iota rest alpha))
    end.

  Definition kron_of (c : K) : list K := [c].
  Definition kron_root : list K := [zero; one].

  Lemma fp_eval_kron_id : forall (p : list K) (Hirr : fp_irreducible p) (f : list K),
    fp_eq (fp_eval_ext (KronExt p Hirr) kron_of f kron_root) f.
  Proof.
    intros p Hirr. induction f as [|a rest IH]; [reflexivity |].
    cbn [fp_eval_ext]. change (fld_add (KronExt p Hirr)) with fp_add.
    change (fld_mul (KronExt p Hirr)) with fp_mul.
    rewrite IH. unfold kron_of, kron_root.
    intro i. cbn [fp_mul].
    rewrite fp_coeff_add, fp_coeff_add, !fp_coeff_scale, !fp_coeff_shift.
    destruct i as [|j]; [unfold fp_coeff; simpl; ring |].
    rewrite fp_coeff_add, fp_coeff_scale, fp_coeff_shift.
    destruct j as [|j']; unfold fp_coeff; simpl; ring.
  Qed.

  (** ★ KRONECKER ROOT ADJUNCTION: kron_root = [0; 1] is a root of p in KronExt p Hirr *)
  Theorem kron_adjoins_root : forall (p : list K) (Hirr : fp_irreducible p),
    fld_eq (KronExt p Hirr)
      (fp_eval_ext (KronExt p Hirr) kron_of p kron_root)
      (fld_0 (KronExt p Hirr)).
  Proof.
    intros p Hirr. change (kron_eq p (fp_eval_ext (KronExt p Hirr) kron_of p kron_root) []).
    apply kron_eq_trans with p.
    - apply fp_eq_implies_kron, fp_eval_kron_id.
    - exists [one]; ring.
  Qed.

End KroneckerFunctor.

#[local] Instance fp_eq_global (F : Field) : Equivalence (fp_eq F) := fp_sth F.
#[local] Instance fp_add_global (F : Field) :
  Proper (fp_eq F ==> fp_eq F ==> fp_eq F) (fp_add F) := Radd_ext (fp_ext F).
#[local] Instance fp_mul_global (F : Field) :
  Proper (fp_eq F ==> fp_eq F ==> fp_eq F) (fp_mul F) := Rmul_ext (fp_ext F).
#[local] Instance fp_opp_global (F : Field) :
  Proper (fp_eq F ==> fp_eq F) (fp_opp F) := Ropp_ext (fp_ext F).
#[local] Instance fp_scale_global (F : Field) :
  Proper (fld_eq F ==> fp_eq F ==> fp_eq F) (fp_scale F).
Proof. intros c c' Hc p p' Hp. exact (fp_scale_compat F c c' p p' Hc Hp). Qed.

(* ===================================================================== *)
(*  PART II: INVARIANCE OF DIMENSION, GENERAL TOWER LAW [M:F]=[M:L][L:F] *)
(*           AND GENERAL DEGREE OBSTRUCTION IN QUADRATIC TOWERS          *)
(* ===================================================================== *)

Definition is_field_hom (F E : Field) (iota : fld_car F -> fld_car E) : Prop :=
  (forall a b, fld_eq F a b -> fld_eq E (iota a) (iota b)) /\
  (forall a b, fld_eq E (iota (fld_add F a b)) (fld_add E (iota a) (iota b))) /\
  (forall a b, fld_eq E (iota (fld_mul F a b)) (fld_mul E (iota a) (iota b))) /\
  fld_eq E (iota (fld_0 F)) (fld_0 E) /\
  fld_eq E (iota (fld_1 F)) (fld_1 E) /\
  (forall a, fld_eq E (iota a) (fld_0 E) -> fld_eq F a (fld_0 F)).

Lemma field_hom_opp : forall F E iota, is_field_hom F E iota ->
  forall a, fld_eq E (iota (fld_opp F a)) (fld_opp E (iota a)).
Proof.
  intros F E iota [Hwd [Hadd [_ [H0 _]]]] a.
  pose proof (fld_sth F) as EF; pose proof (fld_sth E) as EE.
  pose proof (fld_rth F) as RF; pose proof (fld_rth E) as RE.
  apply (g_unique_inv (r_add_group (f_ring E)) (iota a) (iota (fld_opp F a))).
  apply (g_eq_trans (r_add_group (f_ring E))) with (iota (fld_add F (fld_opp F a) a)).
  - apply (g_eq_sym (r_add_group (f_ring E))), Hadd.
  - apply (g_eq_trans (r_add_group (f_ring E))) with (iota (fld_0 F)).
    + apply Hwd, (g_inv_l (r_add_group (f_ring F))).
    + exact H0.
Qed.

Lemma field_hom_comp : forall F L M iota kappa,
  is_field_hom F L iota -> is_field_hom L M kappa ->
  is_field_hom F M (fun x => kappa (iota x)).
Proof.
  intros F L M iota kappa
    [Iwd [Iadd [Imul [I0 [I1 Iinj]]]]]
    [Kwd [Kadd [Kmul [K0 [K1 Kinj]]]]].
  repeat split.
  - intros a b Hab; apply Kwd, Iwd, Hab.
  - intros a b; apply (g_eq_trans (r_add_group (f_ring M))) with (kappa (fld_add L (iota a) (iota b)));
    [apply Kwd, Iadd | apply Kadd].
  - intros a b; apply (g_eq_trans (r_add_group (f_ring M))) with (kappa (fld_mul L (iota a) (iota b)));
    [apply Kwd, Imul | apply Kmul].
  - apply (g_eq_trans (r_add_group (f_ring M))) with (kappa (fld_0 L)); [apply Kwd, I0 | exact K0].
  - apply (g_eq_trans (r_add_group (f_ring M))) with (kappa (fld_1 L)); [apply Kwd, I1 | exact K1].
  - intros a Ha; apply Iinj, Kinj, Ha.
Qed.

Fixpoint lin_comb (F E : Field) (iota : fld_car F -> fld_car E)
                  (cs : list (fld_car F)) (vs : list (fld_car E)) : fld_car E :=
  match cs, vs with
  | c :: cs', v :: vs' => fld_add E (fld_mul E (iota c) v) (lin_comb F E iota cs' vs')
  | _, _ => fld_0 E
  end.

Definition in_span (F E : Field) (iota : fld_car F -> fld_car E)
                   (B : list (fld_car E)) (x : fld_car E) : Prop :=
  exists cs : list (fld_car F),
    length cs = length B /\ fld_eq E x (lin_comb F E iota cs B).

Definition spans (F E : Field) (iota : fld_car F -> fld_car E)
                 (B : list (fld_car E)) : Prop :=
  forall x : fld_car E, in_span F E iota B x.

Definition lin_indep (F E : Field) (iota : fld_car F -> fld_car E)
                     (B : list (fld_car E)) : Prop :=
  forall cs : list (fld_car F),
    length cs = length B ->
    fld_eq E (lin_comb F E iota cs B) (fld_0 E) ->
    Forall (fun c => fld_eq F c (fld_0 F)) cs.

Definition is_basis (F E : Field) (iota : fld_car F -> fld_car E)
                    (B : list (fld_car E)) : Prop :=
  spans F E iota B /\ lin_indep F E iota B.

Section LinearAlgebraOverField.
  Variable F E : Field.
  Variable iota : fld_car F -> fld_car E.
  Hypothesis Hhom : is_field_hom F E iota.
  Hypothesis eq_dec : forall x y : fld_car F, {fld_eq F x y} + {~ fld_eq F x y}.
  Hypothesis Hnontriv : ~ fld_eq F (fld_1 F) (fld_0 F).

  Local Notation K := (fld_car F).
  Local Notation V := (fld_car E).
  Local Notation "x =f y" := (fld_eq F x y) (at level 70, no associativity).
  Local Notation "x =e y" := (fld_eq E x y) (at level 70, no associativity).

  #[local] Instance la_f_equiv : Equivalence (fld_eq F) := fld_sth F.
  #[local] Instance la_f_add : Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_add F) := Radd_ext (fld_ext F).
  #[local] Instance la_f_mul : Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_mul F) := Rmul_ext (fld_ext F).
  #[local] Instance la_f_opp : Proper (fld_eq F ==> fld_eq F) (fld_opp F) := Ropp_ext (fld_ext F).
  #[local] Instance la_e_equiv : Equivalence (fld_eq E) := fld_sth E.
  #[local] Instance la_e_add : Proper (fld_eq E ==> fld_eq E ==> fld_eq E) (fld_add E) := Radd_ext (fld_ext E).
  #[local] Instance la_e_mul : Proper (fld_eq E ==> fld_eq E ==> fld_eq E) (fld_mul E) := Rmul_ext (fld_ext E).
  #[local] Instance la_e_opp : Proper (fld_eq E ==> fld_eq E) (fld_opp E) := Ropp_ext (fld_ext E).

  Add Ring la_rf : (fld_rth F) (setoid (fld_sth F) (fld_ext F)).
  Add Ring la_re : (fld_rth E) (setoid (fld_sth E) (fld_ext E)).

  Lemma iota_wd : Proper (fld_eq F ==> fld_eq E) iota.
  Proof. intros a b H; exact (proj1 Hhom a b H). Qed.
  #[local] Existing Instance iota_wd.

  Lemma lin_comb_zero_cs : forall B : list V,
    lin_comb F E iota (repeat (fld_0 F) (length B)) B =e fld_0 E.
  Proof.
    induction B as [|b B' IH]; simpl; [reflexivity |].
    destruct Hhom as [_ [_ [_ [H0 _]]]].
    rewrite H0, IH. ring.
  Qed.

  Lemma lin_comb_add : forall cs1 cs2 (B : list V),
    length cs1 = length B -> length cs2 = length B ->
    lin_comb F E iota (map (fun p => fld_add F (fst p) (snd p)) (combine cs1 cs2)) B =e
    fld_add E (lin_comb F E iota cs1 B) (lin_comb F E iota cs2 B).
  Proof.
    intros cs1. induction cs1 as [|c1 cs1' IH]; intros [|c2 cs2'] [|b B'] H1 H2;
      simpl in *; try lia; [ring |].
    destruct Hhom as [_ [Hadd _]].
    rewrite Hadd, IH by lia. ring.
  Qed.

  Lemma lin_comb_scale : forall (a : K) cs (B : list V),
    length cs = length B ->
    lin_comb F E iota (map (fld_mul F a) cs) B =e fld_mul E (iota a) (lin_comb F E iota cs B).
  Proof.
    intros a cs. induction cs as [|c cs' IH]; intros [|b B'] Hlen; simpl in *; try lia.
    - ring.
    - destruct Hhom as [_ [_ [Hmul _]]]. rewrite Hmul, IH by lia. ring.
  Qed.

  Lemma in_span_zero : forall B : list V, in_span F E iota B (fld_0 E).
  Proof.
    intro B. exists (repeat (fld_0 F) (length B)).
    split; [apply repeat_length | symmetry; apply lin_comb_zero_cs].
  Qed.

  Lemma in_span_add : forall B x y,
    in_span F E iota B x -> in_span F E iota B y ->
    in_span F E iota B (fld_add E x y).
  Proof.
    intros B x y [cs1 [HL1 Hx]] [cs2 [HL2 Hy]].
    exists (map (fun p => fld_add F (fst p) (snd p)) (combine cs1 cs2)). split.
    - rewrite length_map, length_combine; lia.
    - rewrite lin_comb_add by lia. rewrite <- Hx, <- Hy. reflexivity.
  Qed.

  Lemma in_span_scale : forall B a x,
    in_span F E iota B x -> in_span F E iota B (fld_mul E (iota a) x).
  Proof.
    intros B a x [cs [HL Hx]].
    exists (map (fld_mul F a) cs). split.
    - rewrite length_map; exact HL.
    - rewrite lin_comb_scale by exact HL. rewrite <- Hx; reflexivity.
  Qed.

  Lemma in_span_wd : forall B x y, x =e y -> in_span F E iota B x -> in_span F E iota B y.
  Proof.
    intros B x y Hxy [cs [HL Hx]]. exists cs; split; [exact HL | rewrite <- Hxy; exact Hx].
  Qed.

  Lemma in_span_elem : forall (B : list V) (v : V), In v B -> in_span F E iota B v.
  Proof.
    induction B as [|b B' IH]; intros v Hin; simpl in Hin; [contradiction |].
    destruct Hin as [-> | Hin].
    - exists (fld_1 F :: repeat (fld_0 F) (length B')). split.
      + simpl; rewrite repeat_length; reflexivity.
      + simpl. destruct Hhom as [_ [_ [_ [_ [H1 _]]]]].
        rewrite H1, lin_comb_zero_cs. ring.
    - destruct (IH v Hin) as [cs [HL Hv]].
      exists (fld_0 F :: cs). split; [simpl; lia |].
      simpl. destruct Hhom as [_ [_ [_ [H0 _]]]]. rewrite H0, <- Hv. ring.
  Qed.

  Lemma in_span_trans : forall B1 B2 x,
    Forall (in_span F E iota B2) B1 ->
    in_span F E iota B1 x -> in_span F E iota B2 x.
  Proof.
    induction B1 as [|b B1' IH]; intros B2 x HB [cs [HL Hx]].
    - destruct cs; simpl in *; [| lia].
      exists (repeat (fld_0 F) (length B2)); split; [apply repeat_length |].
      rewrite Hx, lin_comb_zero_cs; reflexivity.
    - destruct cs as [|c cs']; simpl in HL; [lia |].
      inversion HB as [|? ? Hb HB1']; subst.
      simpl in Hx.
      apply (in_span_wd B2 (fld_add E (fld_mul E (iota c) b) (lin_comb F E iota cs' B1')) x).
      + symmetry; exact Hx.
      + apply in_span_add.
        * apply in_span_scale, Hb.
        * apply (IH B2); [exact HB1' | exists cs'; split; [lia | reflexivity]].
  Qed.

  Fixpoint remove_nth {A : Type} (k : nat) (l : list A) : list A :=
    match k, l with
    | _, [] => []
    | 0%nat, _ :: l' => l'
    | S k', x :: l' => x :: remove_nth k' l'
    end.

  Lemma length_remove_nth : forall {A : Type} (k : nat) (l : list A),
    (k < length l)%nat -> length (remove_nth k l) = (length l - 1)%nat.
  Proof.
    induction k as [|k' IH]; intros [|x l'] Hk; simpl in *; try lia.
    rewrite IH by lia. destruct l'; simpl in *; lia.
  Qed.

  (* Pivot exchange: if v = lin_comb cs B has a nonzero coefficient, B is contained
     in span (v :: B') for some B' of length (length B - 1) *)
  Lemma pivot_exchange : forall (cs : list K) (B : list V) (v : V),
    length cs = length B ->
    v =e lin_comb F E iota cs B ->
    ~ Forall (fun c => c =f fld_0 F) cs ->
    exists B' : list V,
      (1 <= length B)%nat /\
      length B' = (length B - 1)%nat /\
      Forall (in_span F E iota (v :: B')) B.
  Proof.
    induction cs as [|c cs' IH]; intros [|b B_rest] v HL Hv Hnot0; simpl in *; try lia.
    - exfalso; apply Hnot0; constructor.
    - destruct (eq_dec c (fld_0 F)) as [Hc0 | Hc_nz].
      + (* c == 0: recurse on cs' and B_rest *)
        assert (Hnot0' : ~ Forall (fun x => x =f fld_0 F) cs').
        { intro Hall; apply Hnot0; constructor; assumption. }
        assert (Hv' : v =e lin_comb F E iota cs' B_rest).
        { rewrite Hv, Hc0. destruct Hhom as [_ [_ [_ [H0 _]]]]. rewrite H0; ring. }
        destruct (IH B_rest v (ltac:(lia)) Hv' Hnot0') as [B'' [HBpos [HL'' Hall'']]].
        exists (b :: B''). repeat split; [lia | simpl; lia |].
        constructor.
        * apply in_span_elem; simpl; right; left; reflexivity.
        * apply Forall_impl with (P := in_span F E iota (v :: B'')); [| exact Hall''].
          intros w [d_cs [HLd Hw]].
          destruct d_cs as [|d0 d_rest]; simpl in HLd; [lia |].
          exists (d0 :: fld_0 F :: d_rest). split; [simpl; lia |].
          simpl in Hw |- *. destruct Hhom as [_ [_ [_ [H0 _]]]].
          rewrite H0, Hw; ring.
      + (* c <> 0: eliminate b! B' := B_rest *)
        exists B_rest. repeat split; [lia | lia |].
        constructor.
        * (* b = inv c * v + sum (- inv c * c_i) * b_i *)
          set (ci := f_inv F c).
          exists (ci :: map (fun d => fld_opp F (fld_mul F ci d)) cs'). split.
          -- simpl; rewrite length_map; lia.
          -- simpl.
             assert (Hlc : lin_comb F E iota (map (fun d => fld_opp F (fld_mul F ci d)) cs') B_rest =e
                           fld_opp E (fld_mul E (iota ci) (lin_comb F E iota cs' B_rest))).
             { clear -Hhom. revert B_rest.
               induction cs' as [|d ds IHd]; intros [|u us]; cbn [map lin_comb].
               - ring.
               - ring.
               - ring.
               - destruct Hhom as [_ [_ [Hmul _]]].
                 rewrite (field_hom_opp F E iota Hhom), Hmul, IHd. ring. }
             rewrite Hlc, Hv.
             destruct Hhom as [Hwd [_ [Hmul [_ [H1 _]]]]].
             transitivity (fld_mul E (fld_mul E (iota ci) (iota c)) b); [| ring].
             rewrite <- Hmul.
             assert (Hinv : fld_mul F ci c =f fld_1 F).
             { unfold ci. transitivity (fld_mul F c (f_inv F c)); [ring | apply (f_inv_r F c Hc_nz)]. }
             rewrite (Hwd _ _ Hinv), H1. ring.
        * (* Every w in B_rest is in B_rest <= v :: B_rest *)
          clear -Hhom. induction B_rest as [|u us IHu]; constructor.
          -- apply in_span_elem; simpl; right; left; reflexivity.
          -- apply Forall_impl with (P := in_span F E iota (v :: us)); [| exact IHu].
             intros w [d_cs [HLd Hw]].
             destruct d_cs as [|d0 d_rest]; simpl in HLd; [lia |].
             exists (d0 :: fld_0 F :: d_rest); split; [simpl; lia |].
             simpl in Hw |- *. destruct Hhom as [_ [_ [_ [H0 _]]]].
             rewrite H0, Hw; ring.
  Qed.

  Fixpoint proj_list (v : V) (ds : list K) (ws : list V) : list V :=
    match ds, ws with
    | d :: ds', w :: ws' =>
        fld_add E w (fld_opp E (fld_mul E (iota d) v)) :: proj_list v ds' ws'
    | _, _ => []
    end.

  Lemma extract_proj_witness : forall (v : V) (B' ws : list V),
    Forall (in_span F E iota (v :: B')) ws ->
    exists ds : list K,
      length ds = length ws /\
      Forall (in_span F E iota B') (proj_list v ds ws).
  Proof.
    intros v B' ws Hall. induction Hall as [|w ws' Hw Hws IH].
    - exists []; split; [reflexivity | constructor].
    - destruct Hw as [cs [HL Hw_eq]].
      destruct cs as [|d cs']; simpl in HL; [lia |].
      destruct IH as [ds' [HLds Hall']].
      exists (d :: ds'). split; [simpl; lia |].
      simpl. constructor; [| exact Hall'].
      exists cs'; split; [lia |].
      simpl in Hw_eq. rewrite Hw_eq. ring.
  Qed.

  Lemma proj_list_lin_comb : forall (v : V) (cs ds : list K) (ws : list V),
    length cs = length ws -> length ds = length ws ->
    exists s : K,
      lin_comb F E iota cs (proj_list v ds ws) =e
      fld_add E (fld_mul E (iota s) v) (lin_comb F E iota cs ws).
  Proof.
    intros v cs. induction cs as [|c cs' IH]; intros [|d ds'] [|w ws'] H1 H2;
      simpl in *; try lia.
    - exists (fld_0 F). destruct Hhom as [_ [_ [_ [H0 _]]]]. rewrite H0; ring.
    - destruct (IH ds' ws' (ltac:(lia)) (ltac:(lia))) as [s' Hs'].
      exists (fld_add F (fld_opp F (fld_mul F c d)) s').
      rewrite Hs'.
      destruct Hhom as [_ [Hadd [Hmul _]]].
      rewrite Hadd, (field_hom_opp F E iota Hhom), Hmul. ring.
  Qed.

  (** ★ STEINITZ EXCHANGE / GAUSSIAN ELIMINATION BOUND *)
  Theorem steinitz_bound : forall (n : nat) (I B : list V),
    length I = n ->
    lin_indep F E iota I ->
    Forall (in_span F E iota B) I ->
    (length I <= length B)%nat.
  Proof.
    induction n as [|n' IH]; intros I B Hlen Hind Hspan; [lia |].
    destruct I as [|v I']; simpl in Hlen; [lia |].
    inversion Hspan as [|? ? Hv_span HI'_span]; subst.
    destruct Hv_span as [cs_v [HLv Hv_eq]].
    (* cs_v cannot be all zero because v :: I' is linearly independent and 1 <> 0 *)
    assert (Hnot0 : ~ Forall (fun c => c =f fld_0 F) cs_v).
    { intro Hall0. apply Hnontriv.
      assert (Hv0 : v =e fld_0 E).
      { rewrite Hv_eq. clear -Hhom Hall0 HLv. revert B HLv.
        induction Hall0 as [|c cs' Hc0 _ IH0]; intros [|b bs] HL; simpl in *; try lia; [reflexivity |].
        rewrite Hc0, (IH0 bs (ltac:(lia))). destruct Hhom as [_ [_ [_ [H0 _]]]]. rewrite H0; ring. }
      assert (Hrel : lin_comb F E iota (fld_1 F :: repeat (fld_0 F) (length I')) (v :: I') =e fld_0 E).
      { simpl. rewrite Hv0, lin_comb_zero_cs. ring. }
      pose proof (Hind (fld_1 F :: repeat (fld_0 F) (length I'))
        (ltac:(simpl; rewrite repeat_length; reflexivity)) Hrel) as Hfor.
      inversion Hfor; assumption. }
    destruct (pivot_exchange cs_v B v HLv Hv_eq Hnot0) as [B' [HBpos [HLB' HB_in]]].
    assert (HI'_in_vB' : Forall (in_span F E iota (v :: B')) I').
    { apply Forall_impl with (P := in_span F E iota B); [| exact HI'_span].
      intros w Hw. exact (in_span_trans B (v :: B') w HB_in Hw). }
    destruct (extract_proj_witness v B' I' HI'_in_vB') as [ds [HLds Hproj_span]].
    set (Ip := proj_list v ds I').
    assert (HL_Ip : length Ip = n').
    { unfold Ip. clear -Hlen HLds.
      assert (HL' : length I' = n') by lia. subst n'.
      revert ds HLds. induction I' as [|w ws IHw]; intros [|d ds'] HL; simpl in *; try lia.
      f_equal; apply IHw; lia. }
    assert (Hind_Ip : lin_indep F E iota Ip).
    { intros cs HLcs Hrel.
      assert (HLcs_I' : length cs = length I') by lia.
      destruct (proj_list_lin_comb v cs ds I' HLcs_I' HLds) as [s Hs].
      unfold Ip in Hrel. rewrite Hs in Hrel.
      pose proof (Hind (s :: cs) (ltac:(simpl; lia)) Hrel) as Hfor.
      inversion Hfor; assumption. }
    pose proof (IH Ip B' HL_Ip Hind_Ip Hproj_span) as Hbound.
    simpl. lia.
  Qed.

  (** ★★ INVARIANCE OF DIMENSION OVER ANY DECIDABLE NONTRIVIAL FIELD *)
  Theorem dimension_invariant : forall B1 B2 : list V,
    is_basis F E iota B1 ->
    is_basis F E iota B2 ->
    length B1 = length B2.
  Proof.
    intros B1 B2 [Hsp1 Hind1] [Hsp2 Hind2].
    apply Nat.le_antisymm.
    - apply (steinitz_bound (length B1) B1 B2 eq_refl Hind1).
      clear -Hsp2; induction B1; constructor; auto.
    - apply (steinitz_bound (length B2) B2 B1 eq_refl Hind2).
      clear -Hsp1; induction B2; constructor; auto.
  Qed.

End LinearAlgebraOverField.

(* ---- Product basis and General Tower Law [M:F] = [M:L] * [L:F] ---- *)

Definition prod_basis (L M : Field) (kappa : fld_car L -> fld_car M)
                      (B1 : list (fld_car L)) (B2 : list (fld_car M)) : list (fld_car M) :=
  flat_map (fun v => map (fun u => fld_mul M (kappa u) v) B1) B2.

Lemma prod_basis_cons : forall L M kappa B1 v B2',
  prod_basis L M kappa B1 (v :: B2') =
  map (fun u => fld_mul M (kappa u) v) B1 ++ prod_basis L M kappa B1 B2'.
Proof. reflexivity. Qed.

Lemma length_prod_basis : forall L M kappa B1 B2,
  length (prod_basis L M kappa B1 B2) = (length B2 * length B1)%nat.
Proof.
  intros L M kappa B1 B2. unfold prod_basis.
  induction B2 as [|v B2' IH]; simpl; [reflexivity |].
  rewrite length_app, length_map, IH. lia.
Qed.

Section TowerLaw.
  Variable F L M : Field.
  Variable iota : fld_car F -> fld_car L.
  Variable kappa : fld_car L -> fld_car M.
  Hypothesis Hiota : is_field_hom F L iota.
  Hypothesis Hkappa : is_field_hom L M kappa.

  Definition comp_hom (x : fld_car F) : fld_car M := kappa (iota x).

  #[local] Instance tl_f_eq : Equivalence (fld_eq F) := fld_sth F.
  #[local] Instance tl_l_eq : Equivalence (fld_eq L) := fld_sth L.
  #[local] Instance tl_l_add : Proper (fld_eq L ==> fld_eq L ==> fld_eq L) (fld_add L) := Radd_ext (fld_ext L).
  #[local] Instance tl_l_mul : Proper (fld_eq L ==> fld_eq L ==> fld_eq L) (fld_mul L) := Rmul_ext (fld_ext L).
  #[local] Instance tl_l_opp : Proper (fld_eq L ==> fld_eq L) (fld_opp L) := Ropp_ext (fld_ext L).
  #[local] Instance tl_m_eq : Equivalence (fld_eq M) := fld_sth M.
  #[local] Instance tl_m_add : Proper (fld_eq M ==> fld_eq M ==> fld_eq M) (fld_add M) := Radd_ext (fld_ext M).
  #[local] Instance tl_m_mul : Proper (fld_eq M ==> fld_eq M ==> fld_eq M) (fld_mul M) := Rmul_ext (fld_ext M).
  #[local] Instance tl_m_opp : Proper (fld_eq M ==> fld_eq M) (fld_opp M) := Ropp_ext (fld_ext M).

  Add Ring tl_rl : (fld_rth L) (setoid (fld_sth L) (fld_ext L)).
  Add Ring tl_rm : (fld_rth M) (setoid (fld_sth M) (fld_ext M)).

  Lemma kappa_wd : Proper (fld_eq L ==> fld_eq M) kappa.
  Proof. intros a b H; exact (proj1 Hkappa a b H). Qed.
  #[local] Existing Instance kappa_wd.

  Lemma lin_comb_app : forall (E1 E2 : Field) (h : fld_car E1 -> fld_car E2)
    cs1 cs2 vs1 vs2,
    length cs1 = length vs1 ->
    fld_eq E2 (lin_comb E1 E2 h (cs1 ++ cs2) (vs1 ++ vs2))
              (fld_add E2 (lin_comb E1 E2 h cs1 vs1) (lin_comb E1 E2 h cs2 vs2)).
  Proof.
    intros E1 E2 h.
    pose proof (fld_sth E2) as EE2; pose proof (fld_rth E2) as RE2.
    induction cs1 as [|c cs1' IH]; intros cs2 [|v vs1'] vs2 HL; simpl in *; try lia.
    - symmetry. apply (g_id_l (r_add_group (f_ring E2))).
    - apply (g_eq_trans (r_add_group (f_ring E2))) with
        (fld_add E2 (fld_mul E2 (h c) v)
          (fld_add E2 (lin_comb E1 E2 h cs1' vs1') (lin_comb E1 E2 h cs2 vs2))).
      + apply (g_op_compat (r_add_group (f_ring E2))); [apply (g_eq_refl _) | apply IH; lia].
      + apply (g_eq_sym (r_add_group (f_ring E2))), (g_assoc (r_add_group (f_ring E2))).
  Qed.

  Lemma lin_comb_block : forall (cs : list (fld_car F)) (B1 : list (fld_car L)) (v : fld_car M),
    length cs = length B1 ->
    fld_eq M (lin_comb F M comp_hom cs (map (fun u => fld_mul M (kappa u) v) B1))
             (fld_mul M (kappa (lin_comb F L iota cs B1)) v).
  Proof.
    induction cs as [|c cs' IH]; intros [|u B1'] v HL; simpl in *; try lia.
    - destruct Hkappa as [_ [_ [_ [K0 _]]]]. rewrite K0; ring.
    - rewrite (IH B1' v (ltac:(lia))).
      destruct Hkappa as [_ [Kadd [Kmul _]]].
      unfold comp_hom. rewrite Kadd, Kmul. ring.
  Qed.

  (** ★★ GENERAL TOWER PRODUCT BASIS THEOREM *)
  Theorem tower_product_basis : forall B1 B2,
    is_basis F L iota B1 ->
    is_basis L M kappa B2 ->
    is_basis F M comp_hom (prod_basis L M kappa B1 B2).
  Proof.
    intros B1 B2 [Hsp1 Hind1] [Hsp2 Hind2]. split.
    - (* Spanning *)
      intro z. destruct (Hsp2 z) as [ys [HLys Hz]].
      assert (Hblocks : forall ys0 B20,
        length ys0 = length B20 ->
        exists cs : list (fld_car F),
          length cs = length (prod_basis L M kappa B1 B20) /\
          fld_eq M (lin_comb L M kappa ys0 B20)
                   (lin_comb F M comp_hom cs (prod_basis L M kappa B1 B20))).
      { induction ys0 as [|y ys0' IHy]; intros [|v B20'] HLy; cbn [length lin_comb] in HLy |- *; try lia.
        - exists []; split; [reflexivity | reflexivity].
        - destruct (Hsp1 y) as [cs_y [HLcs_y Hy]].
          destruct (IHy B20' (ltac:(lia))) as [cs_rest [HLrest Hrest]].
          exists (cs_y ++ cs_rest). rewrite prod_basis_cons. split.
          + rewrite !length_app, length_map; lia.
          + rewrite lin_comb_app by (rewrite length_map; exact HLcs_y).
            rewrite lin_comb_block by exact HLcs_y.
            rewrite <- Hy, <- Hrest. reflexivity. }
      destruct (Hblocks ys B2 HLys) as [cs [HLcs Hcs]].
      exists cs; split; [exact HLcs | rewrite Hz; exact Hcs].
    - (* Linear independence *)
      clear Hsp1 Hsp2.
      intros cs HLcs Hrel.
      revert cs HLcs Hrel Hind2.
      induction B2 as [|v B2' IH]; intros cs HLcs Hrel Hind2.
      + destruct cs; simpl in HLcs; [constructor | lia].
      + rewrite prod_basis_cons, length_app, length_map in HLcs.
        set (cs1 := firstn (length B1) cs).
        set (cs2 := skipn (length B1) cs).
        assert (Hsplit : cs = cs1 ++ cs2) by (symmetry; apply firstn_skipn).
        assert (HL1 : length cs1 = length B1) by (unfold cs1; rewrite firstn_length_le; lia).
        assert (HL2 : length cs2 = length (prod_basis L M kappa B1 B2'))
          by (unfold cs2; rewrite length_skipn; lia).
        rewrite Hsplit in Hrel |- *.
        rewrite prod_basis_cons in Hrel.
        rewrite lin_comb_app in Hrel by (rewrite length_map; exact HL1).
        rewrite lin_comb_block in Hrel by exact HL1.
        (* Group remaining blocks into L-linear combination over B2' *)
        assert (Hgroup : forall B20 cs0,
          length cs0 = length (prod_basis L M kappa B1 B20) ->
          exists ys0 : list (fld_car L),
            length ys0 = length B20 /\
            fld_eq M (lin_comb F M comp_hom cs0 (prod_basis L M kappa B1 B20))
                     (lin_comb L M kappa ys0 B20)).
        { clear -Hiota Hkappa. induction B20 as [|w B20' IHw]; intros cs0 HL0.
          - exists []; split; [reflexivity | destruct cs0; [reflexivity | simpl in HL0; unfold prod_basis in HL0; simpl in HL0; lia]].
          - rewrite prod_basis_cons, length_app, length_map in HL0.
            destruct (IHw (skipn (length B1) cs0) (ltac:(rewrite length_skipn; lia))) as [ys' [HLys' Hys']].
            exists (lin_comb F L iota (firstn (length B1) cs0) B1 :: ys'). split; [simpl; lia |].
            rewrite <- (firstn_skipn (length B1) cs0) at 1.
            rewrite prod_basis_cons.
            rewrite lin_comb_app by (rewrite length_map, firstn_length_le; lia).
            rewrite lin_comb_block by (rewrite firstn_length_le; lia).
            simpl lin_comb. rewrite Hys'. reflexivity. }
        destruct (Hgroup B2' cs2 HL2) as [ys2 [HLys2 Hys2]].
        rewrite Hys2 in Hrel.
        pose proof (Hind2 (lin_comb F L iota cs1 B1 :: ys2) (ltac:(simpl; lia)) Hrel) as Hy0.
        inversion Hy0 as [|? ? Hy1_0 _].
        pose proof (Hind1 cs1 HL1 Hy1_0) as Hcs1_0.
        apply Forall_app; split; [exact Hcs1_0 |].
        apply (IH cs2 HL2).
        * rewrite Hy1_0 in Hrel. destruct Hkappa as [_ [_ [_ [K0 _]]]].
          rewrite K0, <- Hys2 in Hrel.
          transitivity (fld_add M (fld_mul M (fld_0 M) v)
                         (lin_comb F M comp_hom cs2 (prod_basis L M kappa B1 B2')));
            [ring | exact Hrel].
        * intros ys' HLys' Hrel'.
          pose proof (Hind2 (fld_0 L :: ys') (ltac:(simpl; lia))) as Hsub.
          assert (H0rel : fld_eq M (lin_comb L M kappa (fld_0 L :: ys') (v :: B2')) (fld_0 M)).
          { simpl. destruct Hkappa as [_ [_ [_ [K0 _]]]]. rewrite K0, Hrel'; ring. }
          specialize (Hsub H0rel). inversion Hsub; assumption.
  Qed.

  (** ★★ GENERAL TOWER LAW: [M : F] = [M : L] * [L : F] *)
  Theorem general_tower_law :
    (forall x y : fld_car F, {fld_eq F x y} + {~ fld_eq F x y}) ->
    ~ fld_eq F (fld_1 F) (fld_0 F) ->
    forall B1 B2 B,
      is_basis F L iota B1 ->
      is_basis L M kappa B2 ->
      is_basis F M comp_hom B ->
      length B = (length B2 * length B1)%nat.
  Proof.
    intros Hdec Hnt B1 B2 B HB1 HB2 HB.
    rewrite <- (length_prod_basis L M kappa B1 B2).
    apply (dimension_invariant F M comp_hom (field_hom_comp F L M iota kappa Hiota Hkappa)
             Hdec Hnt B (prod_basis L M kappa B1 B2) HB).
    exact (tower_product_basis B1 B2 HB1 HB2).
  Qed.

End TowerLaw.


(* ===================================================================== *)
(*  SECTION 2C: POWER BASIS OF KronExt, CONSTRUCTIVE SUBEXTENSION        *)
(*              DEGREE DIVISIBILITY, AND GENERAL QuadTower OBSTRUCTION   *)
(* ===================================================================== *)

Section KroneckerBasisAndSubextension.

  (* ---- 1. Embedding and power basis of KronExt F eq_dec p Hirr ---- *)

  Section KronBasis.
    Variable F : Field.
    Hypothesis eq_dec : forall x y : fld_car F, {fld_eq F x y} + {~ fld_eq F x y}.
    Variable p : list (fld_car F).
    Hypothesis Hirr : fp_irreducible F eq_dec p.

    Local Notation K := (fld_car F).
    Local Notation KE := (KronExt F eq_dec p Hirr).

    #[local] Instance kb_f_eq : Equivalence (fld_eq F) := fld_sth F.
    #[local] Instance kb_f_add : Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_add F) := Radd_ext (fld_ext F).
    #[local] Instance kb_f_mul : Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_mul F) := Rmul_ext (fld_ext F).
    #[local] Instance kb_f_opp : Proper (fld_eq F ==> fld_eq F) (fld_opp F) := Ropp_ext (fld_ext F).
    Add Ring kb_rf : (fld_rth F) (setoid (fld_sth F) (fld_ext F)).
    Add Ring kb_pf : (fp_rth F) (setoid (fp_sth F) (fp_ext F)).

    Lemma kron_of_is_field_hom : is_field_hom F KE (kron_of F).
    Proof.
      repeat split.
      - intros a b Hab. exists []. intro i.
        unfold fp_sub, kron_of. destruct i; simpl; [rewrite Hab; ring | ring].
      - intros a b. exists []. intro i.
        unfold fp_sub, kron_of; destruct i; simpl; ring.
      - intros a b. exists []. intro i.
        unfold fp_sub, kron_of; destruct i; simpl; ring.
      - exists []. intro i.
        unfold fp_sub, kron_of; destruct i; simpl; ring.
      - exists []. intro i.
        unfold fp_sub, kron_of; destruct i; simpl; ring.
      - intros a [q Hq].
        pose proof (proj1 Hirr) as Hp2.
        destruct (fp_len F eq_dec q) as [|dq] eqn:Hdq.
        + pose proof (proj1 (fp_len_zero_iff F eq_dec q) Hdq) as Hq0.
          assert (Ha0 : fp_eq F (fp_sub F [a] []) []).
          { transitivity (fp_mul F q p); [exact Hq |].
            clear -Hq0; intro i.
            pose proof (fp_mul_compat F q [] p p Hq0 (fp_eq_refl F p) i) as Hi.
            simpl in Hi; exact Hi. }
          pose proof (Ha0 0%nat) as H0. unfold fp_sub in H0; simpl in H0. exact H0.
        + exfalso.
          destruct (fp_len F eq_dec p) as [|dp] eqn:Hdp; [lia |].
          pose proof (fp_len_mul_nonzero F eq_dec q p dq dp Hdq Hdp) as Hlm.
          change (kron_of F a) with [a] in Hq; change (fld_0 KE) with (@nil K) in Hq.
          rewrite <- (fp_len_compat F eq_dec _ _ Hq) in Hlm.
          assert (Hle1 : (fp_len F eq_dec (fp_sub F [a] []) <= 1)%nat).
          { apply fp_len_le_iff. intros [|i'] Hi; [lia | simpl; ring]. }
          lia.
    Qed.

    (* Recursive power basis: [1], and map (cons 0) on previous *)
    Fixpoint kron_pows (n : nat) : list (list K) :=
      match n with
      | 0%nat => []
      | S n' => [fld_1 F] :: map (cons (fld_0 F)) (kron_pows n')
      end.

    Lemma length_kron_pows : forall n, length (kron_pows n) = n.
    Proof.
      induction n as [|n' IH]; simpl; [reflexivity | rewrite length_map, IH; reflexivity].
    Qed.

    Lemma lin_comb_map_shift : forall (cs : list K) (vs : list (list K)),
      length cs = length vs ->
      fp_eq F (lin_comb F KE (kron_of F) cs (map (cons (fld_0 F)) vs))
              (fld_0 F :: lin_comb F KE (kron_of F) cs vs).
    Proof.
      induction cs as [|c cs' IH]; intros [|v vs'] HL; cbn [map length lin_comb] in HL |- *; try lia.
      - intro i; destruct i; simpl; reflexivity.
      - change (fld_add KE) with (fp_add F).
        change (fld_mul KE) with (fp_mul F).
        pose proof (IH vs' (ltac:(lia))) as IHv.
        intro i.
        rewrite fp_coeff_add.
        destruct i as [|j].
        + rewrite (IHv 0%nat). unfold kron_of; cbn [fp_mul fp_scale fp_add]; simpl; ring.
        + rewrite fp_coeff_shift, fp_coeff_add.
          rewrite (IHv (S j)), fp_coeff_shift.
          unfold kron_of; cbn [fp_mul fp_scale].
          rewrite !fp_coeff_add, !fp_coeff_scale, !fp_coeff_shift.
          simpl; rewrite ?fp_coeff_scale; destruct j; simpl; ring.
    Qed.

    Lemma lin_comb_kron_pows : forall cs : list K,
      fp_eq F (lin_comb F KE (kron_of F) cs (kron_pows (length cs))) cs.
    Proof.
      induction cs as [|c cs' IH]; cbn [length kron_pows lin_comb].
      - reflexivity.
      - change (fld_add KE) with (fp_add F).
        change (fld_mul KE) with (fp_mul F).
        pose proof (lin_comb_map_shift cs' (kron_pows (length cs'))
          (eq_sym (length_kron_pows (length cs')))) as Hsh.
        intro i. rewrite fp_coeff_add.
        pose proof (Hsh i) as Hi.
        destruct i as [|j].
        + rewrite Hi; simpl fp_coeff.
          unfold kron_of; cbn [fp_mul fp_scale fp_add]; simpl; ring.
        + rewrite Hi; simpl fp_coeff; rewrite (IH j).
          unfold kron_of; cbn [fp_mul fp_scale fp_add]; destruct j; simpl; ring.
    Qed.

    (** ★★ POWER BASIS OF KRONECKER EXTENSION: size = deg(p) = pred (fp_len p) *)
    Theorem kron_power_basis :
      is_basis F KE (kron_of F) (kron_pows (pred (fp_len F eq_dec p))) /\
      length (kron_pows (pred (fp_len F eq_dec p))) = pred (fp_len F eq_dec p).
    Proof.
      split; [| apply length_kron_pows].
      pose proof (proj1 Hirr) as Hp2.
      destruct (fp_len F eq_dec p) as [|[|dp']] eqn:Hlp; try lia.
      set (d := S dp'). simpl pred.
      split.
      - (* Spanning *)
        intro a.
        pose proof (kron_rem_equiv F eq_dec p a (ltac:(lia))) as Hrem.
        pose proof (fp_divmod_spec F eq_dec a p (ltac:(lia))) as Hspec.
        unfold fp_rem in Hrem.
        destruct (fp_divmod F eq_dec a p) as [q r]; cbn [snd] in Hrem.
        destruct Hspec as [_ Hlenr]. rewrite Hlp in Hlenr.
        set (cs := map (fp_coeff F r) (seq 0 d)).
        assert (HLcs : length cs = d) by (unfold cs; rewrite length_map, length_seq; reflexivity).
        exists cs. split.
        + rewrite length_kron_pows; exact HLcs.
        + change (kron_eq F p a (lin_comb F KE (kron_of F) cs (kron_pows d))).
          apply (kron_eq_trans F p) with r; [exact Hrem |].
          apply fp_eq_implies_kron.
          transitivity cs.
          * intro i. destruct (Nat.lt_ge_cases i d) as [Hlt | Hge].
            -- unfold cs.
               assert (Hnth : fp_coeff F (map (fp_coeff F r) (seq 0 d)) i = fp_coeff F r i).
               { clear -Hlt.
                 assert (Hgen : forall m s k, (k < m)%nat ->
                   fp_coeff F (map (fp_coeff F r) (seq s m)) k = fp_coeff F r (s + k)%nat).
                 { induction m as [|m' IHm]; intros s k Hk; [lia |].
                   destruct k as [|k']; simpl; [f_equal; lia |].
                   rewrite (IHm (S s) k' (ltac:(lia))). f_equal; lia. }
                 exact (Hgen d 0%nat i Hlt). }
               rewrite Hnth; reflexivity.
            -- rewrite (fp_coeff_ge_len F cs i (ltac:(lia))).
               exact (proj1 (fp_len_le_iff F eq_dec r d) (ltac:(lia)) i Hge).
          * symmetry. rewrite <- HLcs at 1. apply lin_comb_kron_pows.
      - (* Linear independence *)
        intros cs HLcs Hrel.
        rewrite length_kron_pows in HLcs.
        change (kron_eq F p (lin_comb F KE (kron_of F) cs (kron_pows d)) []) in Hrel.
        assert (Hcs_zero : kron_eq F p cs []).
        { apply (kron_eq_trans F p) with (lin_comb F KE (kron_of F) cs (kron_pows d));
            [| exact Hrel].
          apply fp_eq_implies_kron. symmetry.
          rewrite <- HLcs. apply lin_comb_kron_pows. }
        destruct Hcs_zero as [q Hq].
        assert (Hlen_cs : (fp_len F eq_dec (fp_sub F cs []) <= d)%nat).
        { apply fp_len_le_iff. intros i Hi.
          unfold fp_sub. rewrite fp_coeff_add, fp_coeff_opp, fp_coeff_nil.
          rewrite (fp_coeff_ge_len F cs i (ltac:(lia))). ring. }
        destruct (fp_len F eq_dec q) as [|dq] eqn:Hdq.
        + pose proof (proj1 (fp_len_zero_iff F eq_dec q) Hdq) as Hq0.
          assert (Hcs0 : fp_eq F cs []).
          { intro i.
            pose proof (Hq i) as Hi.
            pose proof (fp_mul_compat F q [] p p Hq0 (fp_eq_refl F p) i) as Hmi.
            unfold fp_sub in Hi. rewrite fp_coeff_add, fp_coeff_opp, fp_coeff_nil in Hi.
            transitivity (fld_add F (fp_coeff F cs i) (fld_opp F (fld_0 F))); [ring |].
            rewrite Hi, Hmi. simpl; ring. }
          clear -Hcs0. induction cs as [|c cs' IH]; constructor.
          * exact (Hcs0 0%nat).
          * apply IH. intro j; exact (Hcs0 (S j)).
        + exfalso.
          pose proof (fp_len_mul_nonzero F eq_dec q p dq d Hdq Hlp) as Hlm.
          rewrite <- (fp_len_compat F eq_dec _ _ Hq) in Hlm. lia.
    Qed.

  End KronBasis.

  (* ---- 2. Constructive coordinate span decidability over F^N ---- *)

  Section CoordinateSpanDec.
    Variable F : Field.
    Hypothesis eq_dec : forall x y : fld_car F, {fld_eq F x y} + {~ fld_eq F x y}.

    Local Notation K := (fld_car F).
    Local Notation "x =f y" := (fld_eq F x y) (at level 70, no associativity).
    #[local] Instance cs_f_eq : Equivalence (fld_eq F) := fld_sth F.
    #[local] Instance cs_f_add : Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_add F) := Radd_ext (fld_ext F).
    #[local] Instance cs_f_mul : Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_mul F) := Rmul_ext (fld_ext F).
    #[local] Instance cs_f_opp : Proper (fld_eq F ==> fld_eq F) (fld_opp F) := Ropp_ext (fld_ext F).
    Add Ring cs_rf : (fld_rth F) (setoid (fld_sth F) (fld_ext F)).

    Local Notation vec_eq := (Forall2 (fld_eq F)).

    Local Notation vec_zero n := (repeat (fld_0 F) n).

    Fixpoint vec_add (u v : list K) : list K :=
      match u, v with
      | a :: u', b :: v' => fld_add F a b :: vec_add u' v'
      | _, _ => []
      end.

    Definition vec_scale (c : K) (u : list K) : list K := map (fld_mul F c) u.
    Arguments vec_scale c !u /.

    Definition vec_sub (u v : list K) : list K :=
      vec_add u (map (fld_opp F) v).
    Arguments vec_sub !u !v /.

    Fixpoint vec_comb (n : nat) (cs : list K) (ws : list (list K)) : list K :=
      match cs, ws with
      | c :: cs', w :: ws' => vec_add (vec_scale c w) (vec_comb n cs' ws')
      | _, _ => vec_zero n
      end.

    Definition vec_in_span (n : nat) (ws : list (list K)) (x : list K) : Prop :=
      exists cs : list K, length cs = length ws /\ vec_eq x (vec_comb n cs ws).

    Lemma vec_comb_length : forall n cs ws,
      Forall (fun w => length w = n) ws ->
      length cs = length ws ->
      length (vec_comb n cs ws) = n.
    Proof.
      intros n cs. induction cs as [|c cs' IH]; intros [|w ws'] Hws HL; simpl in *; try lia.
      - apply repeat_length.
      - inversion Hws as [|? ? Hw Hws']; subst.
        pose proof (IH ws' Hws' (ltac:(lia))) as Hrest.
        unfold vec_scale.
        clear -Hrest.
        revert Hrest. generalize (vec_comb (length w) cs' ws'); intro r; intro Hr.
        revert r Hr. induction w as [|a w' IHw]; intros [|b r'] Hr; simpl in *; try lia; auto.
    Qed.

    Lemma vec_comb_cons_coord : forall n cs ws,
      Forall (fun w => length w = S n) ws ->
      length cs = length ws ->
      vec_comb (S n) cs ws =
      lin_comb F F (fun x => x) cs (map (hd (fld_0 F)) ws) ::
      vec_comb n cs (map (@tl K) ws).
    Proof.
      intros n cs. induction cs as [|c cs' IH]; intros [|w ws'] Hws HL; simpl in *; try lia.
      - reflexivity.
      - inversion Hws as [|? ? Hw Hws']; subst.
        destruct w as [|a w']; simpl in Hw; [lia |].
        rewrite (IH ws' Hws' (ltac:(lia))). reflexivity.
    Qed.

    Lemma find_nonzero_head : forall ws : list (list K),
      (forall w, In w ws -> hd (fld_0 F) w =f fld_0 F) \/
      (exists w, In w ws /\ ~ hd (fld_0 F) w =f fld_0 F).
    Proof.
      induction ws as [|w ws' IH].
      - left. intros w H; contradiction.
      - destruct (eq_dec (hd (fld_0 F) w) (fld_0 F)) as [Hw0 | Hw_nz].
        + destruct IH as [Hall0 | [w0 [Hin Hnz]]].
          * left. intros u [<- | Hu]; [exact Hw0 | exact (Hall0 u Hu)].
          * right. exists w0; split; [right; exact Hin | exact Hnz].
        + right. exists w; split; [left; reflexivity | exact Hw_nz].
    Qed.

    Lemma vec_eq_refl_len : forall u : list K, vec_eq u u.
    Proof. induction u; [constructor | constructor; [reflexivity | assumption]]. Qed.

    Lemma vec_eq_sym : forall u v, vec_eq u v -> vec_eq v u.
    Proof. induction 1; [constructor | constructor; [symmetry; assumption | assumption]]. Qed.

    Lemma vec_eq_trans : forall u v w, vec_eq u v -> vec_eq v w -> vec_eq u w.
    Proof.
      intros u v w H1; revert w; induction H1; intros w H2; inversion H2; subst;
        [constructor | constructor; [transitivity y; assumption | auto]].
    Qed.

    Lemma vec_comb_zero_cs : forall n (ws : list (list K)),
      Forall (fun w => length w = n) ws ->
      vec_eq (vec_comb n (repeat (fld_0 F) (length ws)) ws) (vec_zero n).
    Proof.
      intros n ws Hws. induction Hws as [|w ws' Hw Hws' IH]; simpl.
      - apply vec_eq_refl_len.
      - clear Hws'; subst n.
        revert IH. generalize (vec_comb (length w) (repeat (fld_0 F) (length ws')) ws').
        intros r Hr. revert r Hr.
        induction w as [|a w' IHw].
        + intros r Hr. inversion Hr; subst; simpl. apply Forall2_nil.
        + intros r Hr. inversion Hr as [|? ? ? ? Hhd Htl]; subst; simpl.
          apply Forall2_cons; [rewrite Hhd; ring | apply IHw; exact Htl].
    Qed.

    Lemma vec_comb_elem : forall n (ws : list (list K)) (w0 : list K),
      Forall (fun w => length w = n) ws ->
      In w0 ws ->
      exists cs, length cs = length ws /\ vec_eq w0 (vec_comb n cs ws).
    Proof.
      intros n ws w0 Hws Hin. induction Hws as [|w ws' Hw Hws' IH]; simpl in Hin; [contradiction |].
      destruct Hin as [<- | Hin].
      - exists (fld_1 F :: repeat (fld_0 F) (length ws')). split.
        + simpl; rewrite repeat_length; reflexivity.
        + simpl. pose proof (vec_comb_zero_cs n ws' Hws') as Hz.
          subst n. revert Hz. generalize (vec_comb (length w) (repeat (fld_0 F) (length ws')) ws').
          intros r Hr; clear -Hr; revert r Hr.
          induction w as [|a u IHu].
          * intros r Hr; inversion Hr; subst; simpl; apply Forall2_nil.
          * intros r Hr; inversion Hr as [|? ? ? ? Hhd Htl]; subst; simpl.
            apply Forall2_cons; [rewrite Hhd; ring | apply IHu; exact Htl].
      - destruct (IH Hin) as [cs' [HL' Hw0]].
        exists (fld_0 F :: cs'). split; [simpl; lia |].
        simpl. pose proof (vec_comb_length n cs' ws' Hws' HL') as HLr.
        assert (HLw0 : length w0 = n).
        { clear -Hws' Hin. induction Hws'; simpl in Hin; [contradiction | destruct Hin as [<- | ?]; auto]. }
        revert Hw0 HLr. generalize (vec_comb n cs' ws').
        intros r Hw0 HLr.
        clear -Hw0 HLr Hw HLw0.
        revert w w0 r Hw HLw0 Hw0 HLr.
        induction n as [|n' IHn]; intros [|b w'] [|a u] r Hw HLw0 Hw0 HLr; simpl in *; try lia.
        + inversion Hw0; subst; apply Forall2_nil.
        + inversion Hw0 as [|? ? ? ? Hhd Htl]; subst; simpl in *; try lia.
          apply Forall2_cons; [rewrite Hhd; ring | apply (IHn w' u _ (ltac:(lia)) (ltac:(lia)) Htl (ltac:(lia)))].
    Qed.

    Lemma vec_add_comm_eq : forall u v, length u = length v -> vec_eq (vec_add u v) (vec_add v u).
    Proof.
      induction u as [|a u' IH]; intros [|b v'] HL; simpl in *; try lia.
      - apply Forall2_nil.
      - apply Forall2_cons; [ring | apply IH; lia].
    Qed.

    Lemma vec_comb_add_cs : forall n cs1 cs2 ws,
      Forall (fun w => length w = n) ws ->
      length cs1 = length ws -> length cs2 = length ws ->
      vec_eq (vec_comb n (map (fun p => fld_add F (fst p) (snd p)) (combine cs1 cs2)) ws)
             (vec_add (vec_comb n cs1 ws) (vec_comb n cs2 ws)).
    Proof.
      intros n cs1. induction cs1 as [|c1 cs1' IH]; intros [|c2 cs2'] [|w ws'] Hws HL1 HL2;
        simpl in *; try lia.
      - clear; induction n; simpl; [apply Forall2_nil | apply Forall2_cons; [ring | assumption]].
      - inversion Hws as [|? ? Hw Hws']; subst.
        pose proof (IH cs2' ws' Hws' (ltac:(lia)) (ltac:(lia))) as IHr.
        pose proof (vec_comb_length (length w) cs1' ws' Hws' (ltac:(lia))) as L1.
        pose proof (vec_comb_length (length w) cs2' ws' Hws' (ltac:(lia))) as L2.
        revert IHr L1 L2.
        generalize (vec_comb (length w) (map (fun p => fld_add F (fst p) (snd p)) (combine cs1' cs2')) ws').
        generalize (vec_comb (length w) cs1' ws').
        generalize (vec_comb (length w) cs2' ws').
        intros r2 r1 r12 IHr L1 L2.
        clear -IHr L1 L2.
        revert r1 r2 r12 IHr L1 L2.
        induction w as [|a w' IHw]; intros [|b1 r1'] [|b2 r2'] r12 IHr L1 L2;
          simpl in *; try lia.
        + inversion IHr; subst; apply Forall2_nil.
        + inversion IHr as [|? ? ? ? Hhd Htl]; subst; simpl.
          apply Forall2_cons; [rewrite Hhd; ring | apply IHw; auto; lia].
    Qed.

    Lemma vec_comb_scale_cs : forall n a cs ws,
      Forall (fun w => length w = n) ws ->
      length cs = length ws ->
      vec_eq (vec_comb n (map (fld_mul F a) cs) ws)
             (vec_scale a (vec_comb n cs ws)).
    Proof.
      intros n a cs. induction cs as [|c cs' IH]; intros [|w ws'] Hws HL; simpl in *; try lia.
      - clear; induction n; simpl; [apply Forall2_nil | apply Forall2_cons; [ring | assumption]].
      - inversion Hws as [|? ? Hw Hws']; subst.
        pose proof (IH ws' Hws' (ltac:(lia))) as IHr.
        pose proof (vec_comb_length (length w) cs' ws' Hws' (ltac:(lia))) as L1.
        revert IHr L1.
        generalize (vec_comb (length w) (map (fld_mul F a) cs') ws').
        generalize (vec_comb (length w) cs' ws').
        intros r rs IHr L1.
        clear -IHr L1.
        revert r rs IHr L1.
        induction w as [|b w' IHw]; intros [|d r'] rs IHr L1;
          simpl in *; try lia.
        + inversion IHr; subst; apply Forall2_nil.
        + inversion IHr as [|? ? ? ? Hhd Htl]; subst; simpl.
          apply Forall2_cons; [rewrite Hhd; ring | apply IHw; auto; lia].
    Qed.

    (* Decidability in Prop of coordinate span over ANY decidable field F *)
    Theorem vec_in_span_dec_prop : forall (n : nat) (ws : list (list K)) (x : list K),
      Forall (fun w => length w = n) ws ->
      length x = n ->
      vec_in_span n ws x \/ ~ vec_in_span n ws x.
    Proof.
      induction n as [|n' IH]; intros ws x Hws Hx.
      - left. destruct x; [| simpl in Hx; lia].
        exists (repeat (fld_0 F) (length ws)). split; [apply repeat_length |].
        apply vec_eq_sym, vec_comb_zero_cs, Hws.
      - destruct x as [|b y]; simpl in Hx; [lia |].
        assert (Hy : length y = n') by lia.
        destruct (find_nonzero_head ws) as [Hall0 | [w0 [Hin0 Hnz0]]].
        + (* All heads in ws are 0 *)
          destruct (eq_dec b (fld_0 F)) as [Hb0 | Hb_nz].
          * assert (Htl : Forall (fun u => length u = n') (map (@tl K) ws)).
            { clear -Hws. induction Hws as [|w ws' Hw _ IHw]; simpl; constructor; auto.
              destruct w; simpl in *; lia. }
            destruct (IH (map (@tl K) ws) y Htl Hy) as [[cs [HLcs Hy_eq]] | Hno].
            -- left. rewrite length_map in HLcs.
               exists cs. split; [exact HLcs |].
               rewrite vec_comb_cons_coord by assumption.
               constructor; [| exact Hy_eq].
               transitivity (fld_0 F); [exact Hb0 | symmetry].
               clear -Hall0 HLcs.
               revert ws Hall0 HLcs.
               induction cs as [|c cs' IHc]; intros [|w ws'] Hall0 HL; simpl in *; try lia; [reflexivity |].
               rewrite (Hall0 w (or_introl eq_refl)), (IHc ws' (fun u Hu => Hall0 u (or_intror Hu)) (ltac:(lia))).
               ring.
            -- right. intros [cs [HLcs Hxy]].
               apply Hno. exists cs. rewrite length_map; split; [exact HLcs |].
               rewrite vec_comb_cons_coord in Hxy by assumption.
               inversion Hxy; assumption.
          * right. intros [cs [HLcs Hxy]].
            rewrite vec_comb_cons_coord in Hxy by assumption.
            inversion Hxy as [|? ? ? ? Hb_rel _]; subst.
            apply Hb_nz. rewrite Hb_rel.
            clear -Hall0 HLcs.
            revert ws Hall0 HLcs.
            induction cs as [|c cs' IHc]; intros [|w ws'] Hall0 HL; simpl in *; try lia; [reflexivity |].
            rewrite (Hall0 w (or_introl eq_refl)), (IHc ws' (fun u Hu => Hall0 u (or_intror Hu)) (ltac:(lia))).
            ring.
        + (* Pivot w0 = c0 :: u0 with c0 <> 0 *)
          assert (Hw0_len : length w0 = S n').
          { clear -Hws Hin0. induction Hws; simpl in Hin0; [contradiction | destruct Hin0 as [<- | ?]; auto]. }
          destruct w0 as [|c0 u0]; simpl in Hw0_len, Hnz0; [lia |].
          assert (Hu0_len : length u0 = n') by lia.
          set (ci := f_inv F c0).
          set (elim_tl := fun w : list K =>
            vec_sub (tl w) (vec_scale (fld_mul F (hd (fld_0 F) w) ci) u0)).
          set (ws' := map elim_tl ws).
          set (y' := vec_sub y (vec_scale (fld_mul F b ci) u0)).
          assert (Hsub_len : forall p q, length p = n' -> length q = n' -> length (vec_sub p q) = n').
          { clear. intros p q Hp Hq. subst n'. unfold vec_sub.
            revert q Hq. induction p as [|a p' IHp]; intros [|d q'] Hq; simpl in *; try lia; auto. }
          assert (Hsc_len : forall s p, length (vec_scale s p) = length p).
          { intros s p; unfold vec_scale; apply length_map. }
          assert (Hws'_len : Forall (fun u => length u = n') ws').
          { unfold ws'. clear -Hws Hu0_len Hsub_len Hsc_len.
            induction Hws as [|w rest Hw _ IHw]; simpl; constructor; auto.
            unfold elim_tl. apply Hsub_len; [destruct w; simpl in *; lia | rewrite Hsc_len; exact Hu0_len]. }
          assert (Hy'_len : length y' = n')
            by (unfold y'; apply Hsub_len; [exact Hy | rewrite Hsc_len; exact Hu0_len]).
          destruct (IH ws' y' Hws'_len Hy'_len) as [[cs [HLcs Hy'_eq]] | Hno].
          * (* Lift combination from ws' back to ws! *)
            left. unfold ws' in HLcs; rewrite length_map in HLcs.
            destruct (vec_comb_elem (S n') ws (c0 :: u0) Hws Hin0) as [e0 [HLe0 He0]].
            (* Notice: sum cs_i * w_i has some head h; adjusting by (b - h)*ci * w0 matches BOTH head b and tail y! *)
            set (comb1 := vec_comb (S n') cs ws).
            set (h := lin_comb F F (fun x => x) cs (map (hd (fld_0 F)) ws)).
            set (alpha := fld_mul F (fld_add F b (fld_opp F h)) ci).
            exists (map (fun p => fld_add F (fst p) (snd p)) (combine cs (map (fld_mul F alpha) e0))).
            split; [rewrite length_map, length_combine, length_map; lia |].
            apply vec_eq_trans with (vec_add comb1 (vec_scale alpha (c0 :: u0))).
            -- (* Show (b :: y) == comb1 + alpha * (c0 :: u0) *)
               unfold comb1.
               rewrite vec_comb_cons_coord by assumption.
               fold h.
               assert (Hinv : fld_mul F ci c0 =f fld_1 F).
               { unfold ci. transitivity (fld_mul F c0 (f_inv F c0)); [ring | apply (f_inv_r F c0 Hnz0)]. }
               simpl vec_scale; simpl vec_add.
               constructor.
               ++ unfold alpha.
                  transitivity (fld_add F h (fld_mul F (fld_add F b (fld_opp F h)) (fld_mul F ci c0)));
                    [rewrite Hinv; ring | ring].
               ++ (* Tail equality: y == vec_comb n' cs (map tl ws) + alpha * u0 *)
                  (* Relate vec_comb n' cs ws' to vec_comb n' cs (map tl ws) - h * ci * u0 *)
                  assert (Hws'_rel : vec_eq (vec_comb n' cs ws')
                    (vec_sub (vec_comb n' cs (map (@tl K) ws)) (vec_scale (fld_mul F h ci) u0))).
                  { unfold h, ws', elim_tl.
                    clear -Hws HLcs Hu0_len.
                    revert ws Hws HLcs.
                    induction cs as [|c cs0 IHc]; intros [|w rest] Hws HL; simpl in *; try lia.
                    - clear -Hu0_len. subst n'. induction u0; simpl;
                        [apply Forall2_nil | apply Forall2_cons; [ring | assumption]].
                    - inversion Hws as [|whd wtl Hw Hrest]; subst whd wtl.
                      destruct w as [|aw uw]; simpl in Hw; [lia |].
                      assert (Huw : length uw = n') by lia.
                      pose proof (IHc rest Hrest (ltac:(lia))) as IHr.
                      assert (Htl_rest : Forall (fun u => length u = n') (map (@tl K) rest)).
                      { clear -Hrest; induction Hrest; simpl; constructor; auto; destruct x; simpl in *; lia. }
                      pose proof (vec_comb_length n' cs0 (map (@tl K) rest) Htl_rest (ltac:(rewrite length_map; lia))) as Lr.
                      simpl map; simpl lin_comb; simpl hd; simpl tl.
                      revert IHr Lr.
                      generalize (vec_comb n' cs0 (map (fun w => vec_sub (tl w) (vec_scale (fld_mul F (hd (fld_0 F) w) ci) u0)) rest)).
                      generalize (vec_comb n' cs0 (map (@tl K) rest)).
                      generalize (lin_comb F F (fun x => x) cs0 (map (hd (fld_0 F)) rest)).
                      intros s rt rw IHr Lr.
                      clear -IHr Lr Huw Hu0_len.
                      destruct Huw.
                      revert u0 Hu0_len rt Lr rw IHr.
                      induction uw as [|xuw uw' IHuw]; intros [|xu0 u0'] Hu0 [|xrt rt'] Lr rw IHr;
                        simpl in *; try lia.
                      + inversion IHr; subst; apply Forall2_nil.
                      + inversion IHr as [|? ? ? ? Hhd Htl]; subst; simpl.
                        apply Forall2_cons; [rewrite Hhd; ring | apply IHuw; auto; lia]. }
                  pose proof (vec_eq_trans _ _ _ Hy'_eq Hws'_rel) as Hy_rel.
                  unfold y', alpha, h in Hy_rel |- *.
                  assert (Htl_all : Forall (fun u => length u = n') (map (@tl K) ws)).
                  { clear -Hws; induction Hws; simpl; constructor; auto; destruct x; simpl in *; lia. }
                  pose proof (vec_comb_length n' cs (map (@tl K) ws) Htl_all (ltac:(rewrite length_map; lia))) as Lcomb.
                  revert Hy_rel Lcomb.
                  generalize (vec_comb n' cs (map (@tl K) ws)).
                  generalize (lin_comb F F (fun x => x) cs (map (hd (fld_0 F)) ws)).
                  intros hval rcomb Hy_rel Lcomb.
                  clear -Hy_rel Lcomb Hy Hu0_len.
                  destruct Hy.
                  revert u0 Hu0_len rcomb Lcomb Hy_rel.
                  induction y as [|xy y' IHy]; intros [|xu u'] Hu [|xr r'] Lr Hy_rel;
                    simpl in *; try lia.
                  ** apply Forall2_nil.
                  ** inversion Hy_rel as [|? ? ? ? Hhd Htl]; subst.
                     apply Forall2_cons;
                       [transitivity (fld_add F (fld_add F xy (fld_opp F (fld_mul F (fld_mul F b ci) xu)))
                                                (fld_mul F (fld_mul F b ci) xu));
                        [ring | rewrite Hhd; ring]
                       | apply IHy; auto; lia].
            -- (* comb1 + alpha * (c0 :: u0) == vec_comb (S n') (cs + alpha * e0) ws *)
               apply vec_eq_sym.
               apply vec_eq_trans with (vec_add comb1 (vec_comb (S n') (map (fld_mul F alpha) e0) ws)).
               ++ apply vec_comb_add_cs; [exact Hws | exact HLcs | rewrite length_map; exact HLe0].
               ++ pose proof (vec_comb_scale_cs (S n') alpha e0 ws Hws HLe0) as Hsc.
                  pose proof (vec_comb_length (S n') cs ws Hws HLcs) as Lc1.
                  pose proof (vec_comb_length (S n') e0 ws Hws HLe0) as Le0.
                  unfold comb1 in *.
                  clear -Hsc He0 Lc1 Le0 Hw0_len.
                  (* vec_add respects vec_eq on right and vec_scale respects vec_eq *)
                  assert (Hsc2 : vec_eq (vec_comb (S n') (map (fld_mul F alpha) e0) ws)
                                        (vec_scale alpha (c0 :: u0))).
                  { apply vec_eq_trans with (vec_scale alpha (vec_comb (S n') e0 ws)); [exact Hsc |].
                    apply vec_eq_sym in He0.
                    clear -He0; induction He0 as [|? ? ? ? Hhd _ IHHe0]; simpl;
                      [apply Forall2_nil | apply Forall2_cons; [rewrite Hhd; reflexivity | exact IHHe0]]. }
                  revert Hsc2. generalize (vec_comb (S n') (map (fld_mul F alpha) e0) ws).
                  generalize (vec_scale alpha (c0 :: u0)).
                  intros u v Huv.
                  clear -Huv.
                  revert u v Huv.
                  induction (vec_comb (S n') cs ws) as [|a r IHr]; intros u v Huv;
                    destruct Huv as [|b1 b2 u' v' Hhd Htl]; simpl;
                    [apply Forall2_nil | apply Forall2_nil | apply Forall2_nil
                    | apply Forall2_cons; [rewrite Hhd; reflexivity | apply IHr; exact Htl]].
          * (* Contrapositive: if (b :: y) in span ws, then y' in span ws'! *)
            right. intros [cs [HLcs Hxy]].
            apply Hno. exists cs. unfold ws'; rewrite length_map; split; [exact HLcs |].
            rewrite vec_comb_cons_coord in Hxy by assumption.
            inversion Hxy as [|xh1 xh2 xt1 xt2 Hb_eq Hy_eq]; subst xh1 xh2 xt1 xt2.
            (* By identical coordinate algebra, y' == vec_comb n' cs ws' *)
            unfold y', ws', elim_tl.
            clear -Hws HLcs Hb_eq Hy_eq Hy Hu0_len.
            revert b y Hy ws Hws HLcs Hb_eq Hy_eq.
            induction cs as [|c cs' IHc]; intros b y Hy [|w rest] Hws HL Hb_eq Hy_eq; simpl in *; try lia.
            -- (* cs = [], ws = [] => b == 0, y == 0 *)
               clear -Hy Hb_eq Hy_eq Hu0_len.
               destruct Hy.
               revert u0 Hu0_len Hy_eq.
               induction y as [|ay y' IHy]; intros [|au u'] Hu Hy_eq; simpl in *; try lia.
               ++ apply Forall2_nil.
               ++ inversion Hy_eq as [|? ? ? ? Hhd Htl]; subst.
                  apply Forall2_cons; [rewrite Hb_eq, Hhd; ring | apply IHy; auto; lia].
            -- inversion Hws as [|whd wtl Hw Hrest]; subst whd wtl.
               destruct w as [|aw uw]; simpl in Hw; [lia |].
               assert (Huw : length uw = n') by lia.
               set (b_rest := lin_comb F F (fun x => x) cs' (map (hd (fld_0 F)) rest)) in *.
               set (y_rest := vec_comb n' cs' (map (@tl K) rest)) in *.
               assert (Htl_rest : Forall (fun u => length u = n') (map (@tl K) rest)).
               { clear -Hrest; induction Hrest; simpl; constructor; auto; destruct x; simpl in *; lia. }
               assert (HLy_rest : length y_rest = n')
                 by (unfold y_rest; apply vec_comb_length; [exact Htl_rest | rewrite length_map; lia]).
               pose proof (IHc b_rest y_rest HLy_rest rest Hrest (ltac:(lia))
                 (g_eq_refl (r_add_group (f_ring F)) b_rest)
                 (vec_eq_refl_len y_rest)) as IHr.
               revert IHr Hy_eq.
               generalize (vec_comb n' cs' (map (fun w => vec_sub (tl w) (vec_scale (fld_mul F (hd (fld_0 F) w) ci) u0)) rest)).
               intros rws IHr Hy_eq.
               simpl in Hb_eq, Hy_eq.
               clearbody y_rest.
               clear -Hb_eq Hy_eq IHr Hy Huw Hu0_len HLy_rest.
               destruct Hy.
               revert uw Huw u0 Hu0_len y_rest HLy_rest rws Hy_eq IHr.
               induction y as [|xy yt IHy];
                 intros [|xuw uwt] Huw [|xu0 u0t] Hu0 [|xyr yrt] HLyr rws Hy_eq IHr;
                 simpl in *; try lia.
               ++ inversion IHr; subst; apply Forall2_nil.
               ++ inversion Hy_eq as [|? ? ? ? Hh1 Ht1]; inversion IHr as [|xrw rwt ? ? Hh2 Ht2]; subst; simpl.
                  apply Forall2_cons;
                    [rewrite Hb_eq, Hh1, <- Hh2; ring
                    | exact (IHy uwt (ltac:(lia)) u0t (ltac:(lia)) yrt (ltac:(lia)) _ Ht1 Ht2)].
    Qed.

  End CoordinateSpanDec.

  (* ---- 3. Subextension degree divisibility [L:F] | [M:F] ---- *)

  Section SubextensionDivisibility.
    Variable F L M : Field.
    Variable iota : fld_car F -> fld_car L.
    Variable kappa : fld_car L -> fld_car M.
    Hypothesis Hiota : is_field_hom F L iota.
    Hypothesis Hkappa : is_field_hom L M kappa.
    Hypothesis eq_dec_F : forall x y : fld_car F, {fld_eq F x y} + {~ fld_eq F x y}.
    Hypothesis Hnt_F : ~ fld_eq F (fld_1 F) (fld_0 F).

    Local Notation comp := (comp_hom F L M iota kappa).

    #[local] Instance sd_f_eq : Equivalence (fld_eq F) := fld_sth F.
    #[local] Instance sd_f_add : Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_add F) := Radd_ext (fld_ext F).
    #[local] Instance sd_f_mul : Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_mul F) := Rmul_ext (fld_ext F).
    #[local] Instance sd_f_opp : Proper (fld_eq F ==> fld_eq F) (fld_opp F) := Ropp_ext (fld_ext F).
    Add Ring sd_rf : (fld_rth F) (setoid (fld_sth F) (fld_ext F)).
    #[local] Instance sd_l_eq : Equivalence (fld_eq L) := fld_sth L.
    #[local] Instance sd_l_add : Proper (fld_eq L ==> fld_eq L ==> fld_eq L) (fld_add L) := Radd_ext (fld_ext L).
    #[local] Instance sd_l_mul : Proper (fld_eq L ==> fld_eq L ==> fld_eq L) (fld_mul L) := Rmul_ext (fld_ext L).
    #[local] Instance sd_l_opp : Proper (fld_eq L ==> fld_eq L) (fld_opp L) := Ropp_ext (fld_ext L).
    #[local] Instance sd_m_eq : Equivalence (fld_eq M) := fld_sth M.
    #[local] Instance sd_m_add : Proper (fld_eq M ==> fld_eq M ==> fld_eq M) (fld_add M) := Radd_ext (fld_ext M).
    #[local] Instance sd_m_mul : Proper (fld_eq M ==> fld_eq M ==> fld_eq M) (fld_mul M) := Rmul_ext (fld_ext M).
    #[local] Instance sd_m_opp : Proper (fld_eq M ==> fld_eq M) (fld_opp M) := Ropp_ext (fld_ext M).
    Add Ring sd_rl : (fld_rth L) (setoid (fld_sth L) (fld_ext L)).
    Add Ring sd_rm : (fld_rth M) (setoid (fld_sth M) (fld_ext M)).

    Lemma sd_kappa_wd : Proper (fld_eq L ==> fld_eq M) kappa.
    Proof. intros a b H; exact (proj1 Hkappa a b H). Qed.
    #[local] Existing Instance sd_kappa_wd.

    Lemma lin_comb_vec_add : forall (BM : list (fld_car M)) p q,
      is_field_hom F M comp ->
      length p = length BM -> length q = length BM ->
      fld_eq M (lin_comb F M comp (vec_add F p q) BM)
               (fld_add M (lin_comb F M comp p BM) (lin_comb F M comp q BM)).
    Proof.
      induction BM as [|b BM' IH]; intros [|a1 p'] [|a2 q'] Hch Lp Lq; simpl in *; try lia.
      - ring.
      - pose proof (proj1 (proj2 Hch)) as Hadd.
        rewrite Hadd, (IH p' q' Hch (ltac:(lia)) (ltac:(lia))). ring.
    Qed.

    Lemma lin_comb_vec_eq : forall (BM : list (fld_car M)) p q,
      is_field_hom F M comp ->
      Forall2 (fld_eq F) p q ->
      fld_eq M (lin_comb F M comp p BM) (lin_comb F M comp q BM).
    Proof.
      intros BM p q Hch Hpq. revert BM.
      induction Hpq as [|a b p' q' Hab _ IH]; intros [|bm BM']; simpl; [reflexivity | reflexivity | reflexivity |].
      destruct Hch as [Hwd _]. rewrite (Hwd a b Hab), (IH BM'). reflexivity.
    Qed.

    Lemma in_span_F_dec_prop : forall BM (U : list (fld_car M)) (v : fld_car M),
      is_basis F M comp BM ->
      in_span F M comp U v \/ ~ in_span F M comp U v.
    Proof.
      intros BM U v [HspBM HindBM].
      set (N := length BM).
      assert (Hch : is_field_hom F M comp) by exact (field_hom_comp F L M iota kappa Hiota Hkappa).
      assert (HU_coords : exists ws : list (list (fld_car F)),
        length ws = length U /\
        Forall (fun w => length w = N) ws /\
        Forall2 (fun u w => fld_eq M u (lin_comb F M comp w BM)) U ws).
      { clear -HspBM. induction U as [|u U' IHU].
        - exists []; repeat split; constructor.
        - destruct (HspBM u) as [w [HLw Hu]].
          destruct IHU as [ws' [HLws [Hlenws Hrel]]].
          exists (w :: ws'). repeat split; [simpl; lia | constructor; assumption | constructor; assumption]. }
      destruct HU_coords as [ws [HLws [Hlenws HUrel]]].
      destruct (HspBM v) as [x [HLx Hv]].
      assert (Hbridge : forall cs,
        length cs = length U ->
        fld_eq M (lin_comb F M comp cs U)
                 (lin_comb F M comp (vec_comb F N cs ws) BM)).
      { clear Hv HLx v HindBM HspBM.
        revert ws HLws Hlenws HUrel.
        induction U as [|u U' IHU]; intros [|w ws'] HLws Hlenws HUrel [|c cs'] HLcs;
          simpl in *; try lia.
        - symmetry. apply (lin_comb_zero_cs F M comp Hch BM).
        - inversion Hlenws as [|? ? Hw Hlenws']; subst.
          inversion HUrel as [|? ? ? ? Hu HUrel']; subst.
          rewrite Hu, (IHU ws' (ltac:(lia)) Hlenws' HUrel' cs' (ltac:(lia))).
          unfold N in *.
          pose proof (vec_comb_length F (length BM) cs' ws' Hlenws' (ltac:(lia))) as Lvc.
          symmetry.
          rewrite (lin_comb_vec_add BM (vec_scale F c w) (vec_comb F (length BM) cs' ws') Hch)
            by (unfold vec_scale; rewrite ?length_map; lia).
          rewrite (lin_comb_scale F M comp Hch c w BM Hw). reflexivity. }
      destruct (vec_in_span_dec_prop F eq_dec_F N ws x Hlenws HLx) as [[cs [HLcs Hxeq]] | Hno].
      - left. exists cs. rewrite HLws in HLcs. split; [exact HLcs |].
        rewrite Hv, (Hbridge cs HLcs).
        exact (lin_comb_vec_eq BM x (vec_comb F N cs ws) Hch Hxeq).
      - right. intros [cs [HLcs Hveq]].
        apply Hno. exists cs. rewrite HLws; split; [exact HLcs |].
        rewrite Hv, (Hbridge cs HLcs) in Hveq.
        (* By lin_indep BM, x and vec_comb N cs ws have equal difference = 0 *)
        pose proof (vec_comb_length F N cs ws Hlenws (ltac:(lia))) as Lvc.
        set (vc := vec_comb F N cs ws) in *.
        set (diff := map (fun p => fld_add F (fst p) (fld_opp F (snd p))) (combine x vc)).
        assert (HLdiff : length diff = length BM)
          by (unfold diff; rewrite length_map, length_combine; unfold N in *; lia).
        assert (Hdiff0 : fld_eq M (lin_comb F M comp diff BM) (fld_0 M)).
        { assert (Hsub : forall (B0 : list (fld_car M)) p q,
            length p = length B0 -> length q = length B0 ->
            fld_eq M (lin_comb F M comp (map (fun pr => fld_add F (fst pr) (fld_opp F (snd pr))) (combine p q)) B0)
                     (fld_add M (lin_comb F M comp p B0) (fld_opp M (lin_comb F M comp q B0)))).
          { clear -Hch. induction B0 as [|b B0' IHB]; intros [|a1 p'] [|a2 q'] Lp Lq;
              simpl in *; try lia; [ring |].
            pose proof (proj1 (proj2 Hch)) as Hadd.
            rewrite Hadd, (field_hom_opp F M comp Hch), (IHB p' q' (ltac:(lia)) (ltac:(lia))). ring. }
          unfold diff. rewrite (Hsub BM x vc HLx Lvc), Hveq. ring. }
        pose proof (HindBM diff HLdiff Hdiff0) as Hall0.
        unfold diff in Hall0.
        clearbody vc. unfold N in HLx, Lvc.
        clear -Hall0 HLx Lvc.
        destruct HLx.
        revert vc Lvc Hall0.
        induction x as [|a x' IHx]; intros [|b vc'] Lvc Hall0; simpl in *; try lia.
        + apply Forall2_nil.
        + inversion Hall0 as [|? ? Hab Htl]; subst. simpl in Hab.
          apply Forall2_cons;
            [transitivity (fld_add F (fld_add F a (fld_opp F b)) b); [ring | rewrite Hab; ring]
            | apply IHx; [lia | exact Htl]].
    Qed.

    Lemma in_span_L_iff_F : forall B1 S v,
      spans F L iota B1 ->
      (in_span L M kappa S v <-> in_span F M comp (prod_basis L M kappa B1 S) v).
    Proof.
      intros B1 S v Hsp1. split.
      - intros [ys [HLys Hv]].
        assert (Hblocks : forall ys0 S0,
          length ys0 = length S0 ->
          exists cs : list (fld_car F),
            length cs = length (prod_basis L M kappa B1 S0) /\
            fld_eq M (lin_comb L M kappa ys0 S0)
                     (lin_comb F M comp cs (prod_basis L M kappa B1 S0))).
        { induction ys0 as [|y ys0' IHy]; intros [|s S0'] HLy; cbn [length lin_comb] in HLy |- *; try lia.
          - exists []; split; [reflexivity | reflexivity].
          - destruct (Hsp1 y) as [cs_y [HLcs_y Hy]].
            destruct (IHy S0' (ltac:(lia))) as [cs_rest [HLrest Hrest]].
            exists (cs_y ++ cs_rest). rewrite prod_basis_cons. split.
            + rewrite !length_app, length_map; lia.
            + rewrite (lin_comb_app F M comp) by (rewrite length_map; exact HLcs_y).
              rewrite (lin_comb_block F L M iota kappa Hkappa) by exact HLcs_y.
              rewrite <- Hy, <- Hrest. reflexivity. }
        destruct (Hblocks ys S HLys) as [cs [HLcs Hcs]].
        exists cs; split; [exact HLcs | rewrite Hv; exact Hcs].
      - intros [cs [HLcs Hv]].
        assert (Hgroup : forall S0 cs0,
          length cs0 = length (prod_basis L M kappa B1 S0) ->
          exists ys0 : list (fld_car L),
            length ys0 = length S0 /\
            fld_eq M (lin_comb F M comp cs0 (prod_basis L M kappa B1 S0))
                     (lin_comb L M kappa ys0 S0)).
        { clear -Hiota Hkappa. induction S0 as [|s S0' IHs]; intros cs0 HL0.
          - exists []; split; [reflexivity | destruct cs0; [reflexivity | simpl in HL0; unfold prod_basis in HL0; simpl in HL0; lia]].
          - rewrite prod_basis_cons, length_app, length_map in HL0.
            destruct (IHs (skipn (length B1) cs0) (ltac:(rewrite length_skipn; lia))) as [ys' [HLys' Hys']].
            exists (lin_comb F L iota (firstn (length B1) cs0) B1 :: ys'). split; [simpl; lia |].
            rewrite <- (firstn_skipn (length B1) cs0) at 1.
            rewrite prod_basis_cons.
            rewrite (lin_comb_app F M comp) by (rewrite length_map, firstn_length_le; lia).
            rewrite (lin_comb_block F L M iota kappa Hkappa) by (rewrite firstn_length_le; lia).
            simpl lin_comb. rewrite Hys'. reflexivity. }
        destruct (Hgroup S cs HLcs) as [ys [HLys Hys]].
        exists ys; split; [exact HLys | rewrite Hv; exact Hys].
    Qed.

    Lemma lin_indep_L_extend : forall S v,
      (forall x y : fld_car L, {fld_eq L x y} + {~ fld_eq L x y}) ->
      lin_indep L M kappa S ->
      ~ in_span L M kappa S v ->
      lin_indep L M kappa (v :: S).
    Proof.
      intros S v eq_dec_L Hind Hnot cs HLcs Hrel.
      destruct cs as [|c cs']; simpl in HLcs; [lia |].
      simpl in Hrel.
      destruct (eq_dec_L c (fld_0 L)) as [Hc0 | Hc_nz].
      - constructor; [exact Hc0 |].
        apply (Hind cs' (ltac:(lia))).
        rewrite Hc0 in Hrel. destruct Hkappa as [_ [_ [_ [K0 _]]]].
        rewrite K0 in Hrel.
        transitivity (fld_add M (fld_mul M (fld_0 M) v) (lin_comb L M kappa cs' S)); [ring | exact Hrel].
      - exfalso. apply Hnot.
        set (ci := f_inv L c).
        exists (map (fun d => fld_opp L (fld_mul L ci d)) cs'). split.
        + rewrite length_map; lia.
        + assert (Hlc : fld_eq M (lin_comb L M kappa (map (fun d => fld_opp L (fld_mul L ci d)) cs') S)
                                 (fld_opp M (fld_mul M (kappa ci) (lin_comb L M kappa cs' S)))).
          { clear -Hkappa. revert S.
            induction cs' as [|d ds IHd]; intros [|u us]; cbn [map lin_comb].
            - ring.
            - ring.
            - ring.
            - pose proof (proj1 (proj2 (proj2 Hkappa))) as Kmul.
              rewrite (field_hom_opp L M kappa Hkappa), Kmul, IHd. ring. }
          rewrite Hlc.
          assert (Hrel' : fld_eq M (lin_comb L M kappa cs' S) (fld_opp M (fld_mul M (kappa c) v))).
          { transitivity (fld_add M (fld_add M (fld_mul M (kappa c) v) (lin_comb L M kappa cs' S))
                                    (fld_opp M (fld_mul M (kappa c) v))); [ring | rewrite Hrel; ring]. }
          rewrite Hrel'.
          destruct Hkappa as [Kwd [_ [Kmul [_ [K1 _]]]]].
          transitivity (fld_mul M (fld_mul M (kappa ci) (kappa c)) v); [| ring].
          rewrite <- Kmul.
          assert (Hinv : fld_eq L (fld_mul L ci c) (fld_1 L)).
          { unfold ci. transitivity (fld_mul L c (f_inv L c)); [ring | apply (f_inv_r L c Hc_nz)]. }
          rewrite (Kwd _ _ Hinv), K1. ring.
    Qed.

    (** ★★ CONSTRUCTIVE SUBEXTENSION BASIS & DEGREE DIVISIBILITY [L:F] | [M:F] *)
    Theorem subextension_degree_divides : forall B1 BM,
      (forall x y : fld_car L, {fld_eq L x y} + {~ fld_eq L x y}) ->
      is_basis F L iota B1 ->
      is_basis F M comp BM ->
      exists B2 : list (fld_car M),
        is_basis L M kappa B2 /\ length BM = (length B2 * length B1)%nat.
    Proof.
      intros B1 BM eq_dec_L HB1 HBM.
      destruct HB1 as [Hsp1 Hind1].
      (* Greedy basis extraction from BM over L *)
      assert (Hgreedy : forall (C S : list (fld_car M)),
        lin_indep L M kappa S ->
        exists B2 : list (fld_car M),
          lin_indep L M kappa B2 /\
          Forall (in_span L M kappa B2) S /\
          Forall (in_span L M kappa B2) C).
      { induction C as [|c C' IHC]; intros S HindS.
        - exists S. repeat split; [exact HindS | | constructor].
          clear -Hkappa; induction S as [|s S' IHs]; constructor.
          + apply (in_span_elem L M kappa Hkappa (s :: S') s (or_introl eq_refl)).
          + apply Forall_impl with (P := in_span L M kappa S'); [| exact IHs].
            intros w [cs [HL Hw]]. exists (fld_0 L :: cs); split; [simpl; lia |].
            simpl; destruct Hkappa as [_ [_ [_ [K0 _]]]]; rewrite K0, <- Hw; ring.
        - assert (Hdec_c : in_span L M kappa S c \/ ~ in_span L M kappa S c).
          { destruct (in_span_F_dec_prop BM (prod_basis L M kappa B1 S) c HBM) as [Hin | Hout].
            - left. exact (proj2 (in_span_L_iff_F B1 S c Hsp1) Hin).
            - right. intro HinL. exact (Hout (proj1 (in_span_L_iff_F B1 S c Hsp1) HinL)). }
          destruct Hdec_c as [Hc_in | Hc_out].
          + destruct (IHC S HindS) as [B2 [HindB2 [HS_in HC'_in]]].
            exists B2. repeat split; [exact HindB2 | exact HS_in | constructor; [| exact HC'_in]].
            exact (in_span_trans L M kappa Hkappa S B2 c HS_in Hc_in).
          + pose proof (lin_indep_L_extend S c eq_dec_L HindS Hc_out) as Hind_ext.
            destruct (IHC (c :: S) Hind_ext) as [B2 [HindB2 [Hext_in HC'_in]]].
            inversion Hext_in as [|? ? Hc_inB2 HS_inB2]; subst.
            exists B2. repeat split; [exact HindB2 | exact HS_inB2 | constructor; assumption]. }
      assert (Hind_nil : lin_indep L M kappa []).
      { intros cs HL _; destruct cs; simpl in HL; [constructor | lia]. }
      destruct (Hgreedy BM [] Hind_nil) as [B2 [HindB2 [_ HBM_in_B2]]].
      assert (HB2 : is_basis L M kappa B2).
      { split; [| exact HindB2].
        intro z. destruct HBM as [HspBM _].
        destruct (HspBM z) as [cs [HLcs Hz]].
        (* Every F-combination of BM is an L-combination of BM (via iota) *)
        assert (Hz_BM_L : in_span L M kappa BM z).
        { exists (map iota cs). split; [rewrite length_map; exact HLcs |].
          rewrite Hz. clear -Hiota Hkappa HLcs.
          revert BM HLcs. induction cs as [|c cs' IHc]; intros [|b BM'] HL; simpl in *; try lia; [reflexivity |].
          rewrite (IHc BM' (ltac:(lia))). reflexivity. }
        exact (in_span_trans L M kappa Hkappa BM B2 z HBM_in_B2 Hz_BM_L). }
      exists B2. split; [exact HB2 |].
      exact (general_tower_law F L M iota kappa Hiota Hkappa eq_dec_F Hnt_F
               B1 B2 BM (conj Hsp1 Hind1) HB2 HBM).
    Qed.

  End SubextensionDivisibility.

End KroneckerBasisAndSubextension.

(* ---- 4. QuadTower has Q-basis of size 2^h & blocks all non-2^k irreducibles ---- *)

Lemma Q_field_nontrivial : ~ fld_eq Q_field (fld_1 Q_field) (fld_0 Q_field).
Proof. intro H; change (1 == 0) in H; lra. Qed.

Lemma qx_is_field_hom : forall (F : Field) (d : fld_car F) (Hd : fld_nonsquare F d),
  is_field_hom F (QuadExt F d Hd) (qx_of F).
Proof.
  intros F d Hd. pose proof (qx_of_hom F d) as [Hadd [Hmul [H1 H0]]].
  split; [| split; [| split; [| split; [| split]]]].
  - intros a b Hab; split; [exact Hab | apply (g_eq_refl (r_add_group (f_ring F)))].
  - exact Hadd.
  - exact Hmul.
  - exact H0.
  - exact H1.
  - intros a Ha; exact (qx_of_inj F a (fld_0 F) Ha).
Qed.

Section QuadTowerDegreeObstruction.

  Section QxBasisHelper.
    Variable F : Field.
    Variable d : fld_car F.
    Hypothesis Hd : fld_nonsquare F d.

    #[local] Instance qxh_eq : Equivalence (fld_eq F) := fld_sth F.
    #[local] Instance qxh_add : Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_add F) := Radd_ext (fld_ext F).
    #[local] Instance qxh_mul : Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_mul F) := Rmul_ext (fld_ext F).
    #[local] Instance qxh_opp : Proper (fld_eq F ==> fld_eq F) (fld_opp F) := Ropp_ext (fld_ext F).
    Add Ring qxh_rf : (fld_rth F) (setoid (fld_sth F) (fld_ext F)).

    Lemma qx_std_basis : is_basis F (QuadExt F d Hd) (qx_of F) [qx_1 F; qx_root F].
    Proof.
      split.
      - intros [a b]. exists [a; b]. split; [reflexivity |].
        simpl. unfold qx_eq, qx_add, qx_mul, qx_of, qx_1, qx_root, qx_0; cbn [fst snd].
        split; ring.
      - intros [|a [|b [|? ?]]] HL Hrel; simpl in HL; try lia.
        simpl in Hrel. unfold qx_eq, qx_add, qx_mul, qx_of, qx_1, qx_root, qx_0 in Hrel.
        cbn [fst snd] in Hrel. destruct Hrel as [Ha Hb].
        constructor; [| constructor; [| constructor]].
        + transitivity (fst (a, b)); [reflexivity | cbn [fst]; rewrite <- Ha; ring].
        + transitivity (snd (a, b)); [reflexivity | cbn [snd]; rewrite <- Hb; ring].
    Qed.
  End QxBasisHelper.

  (** ★ EVERY FLOOR OF A QuadTower HAS A Q-BASIS OF LENGTH 2^h *)
  Theorem quad_tower_has_pow2_basis :
    forall (K : Field) (iota : Q -> fld_car K), QuadTower K iota ->
    exists (h : nat) (B : list (fld_car K)),
      is_field_hom Q_field K iota /\
      is_basis Q_field K iota B /\
      length B = Nat.pow 2 h.
  Proof.
    intros K iota HT.
    induction HT as [|F iota d Hd HT [h [BF [HhomF [HbasF HlenF]]]]].
    - exists 0%nat, [1].
      split; [split; [| split; [| split; [| split; [| split]]]] | split; [split | reflexivity]].
      + intros a b Hab; exact Hab.
      + intros a b; reflexivity.
      + intros a b; reflexivity.
      + reflexivity.
      + reflexivity.
      + intros a Ha; exact Ha.
      + intro x. exists [x]; split; [reflexivity | simpl; change ((x : Q) == (x : Q) * 1 + 0); lra].
      + intros [|c [|? ?]] HL Hrel; simpl in HL; try lia.
        simpl in Hrel; change ((c : Q) * 1 + 0 == 0) in Hrel.
        constructor; [change ((c : Q) == 0); lra | constructor].
    - exists (S h), (prod_basis F (QuadExt F d Hd) (qx_of F) BF [qx_1 F; qx_root F]).
      pose proof (qx_is_field_hom F d Hd) as Hqx_hom.
      split; [exact (field_hom_comp Q_field F (QuadExt F d Hd) iota (qx_of F) HhomF Hqx_hom) |].
      split; [exact (tower_product_basis Q_field F (QuadExt F d Hd) iota (qx_of F)
                       Hqx_hom BF [qx_1 F; qx_root F] HbasF (qx_std_basis F d Hd)) |].
      rewrite length_prod_basis, HlenF. simpl. lia.
  Qed.

  (* Bridge IrreducibilityQ.irreducible_Q -> fp_irreducible Q_field Qeq_dec *)
  Lemma lead_nz_fp_len_Q : forall p : list Q,
    p <> [] -> lead_nz p -> fp_len Q_field Qeq_dec p = length p.
  Proof.
    intros p Hne Hlnz.
    apply Nat.le_antisymm.
    - apply fp_len_le_iff. intros i Hi. apply fp_coeff_ge_len; exact Hi.
    - destruct (Nat.le_gt_cases (length p) (fp_len Q_field Qeq_dec p)) as [Hle | Hgt]; [exact Hle |].
      exfalso. apply Hlnz.
      destruct p as [|x xs]; [congruence |].
      pose proof (proj1 (fp_len_le_iff Q_field Qeq_dec (x :: xs) (fp_len Q_field Qeq_dec (x :: xs)))
        (Nat.le_refl _) (length xs) (ltac:(simpl in Hgt; lia))) as Hlast0.
      assert (Hnth : fp_coeff Q_field (x :: xs) (length xs) = last (x :: xs) 0).
      { clear; revert x; induction xs as [|y ys IH]; intro x; [reflexivity |].
        change (last (x :: y :: ys) 0) with (last (y :: ys) 0).
        simpl. exact (IH y). }
      rewrite <- Hnth. exact Hlast0.
  Qed.

  Lemma irreducible_Q_to_fp : forall p : list Q,
    irreducible_Q p ->
    fp_irreducible Q_field Qeq_dec p /\ fp_len Q_field Qeq_dec p = S (poly_degree p).
  Proof.
    intros p [Hlead [Hdeg1 Hnred]].
    assert (Hp_ne : p <> []).
    { intro E; subst p; simpl in Hdeg1; unfold poly_degree in Hdeg1; simpl in Hdeg1; lia. }
    pose proof (lead_nz_fp_len_Q p Hp_ne Hlead) as Hlenp.
    assert (HlenS : fp_len Q_field Qeq_dec p = S (poly_degree p)).
    { unfold poly_degree; rewrite Hlenp; destruct p; [congruence | simpl; lia]. }
    split; [| exact HlenS].
    split; [lia |].
    intros f g Hfg.
    set (ft := fp_trim Q_field Qeq_dec f).
    set (gt := fp_trim Q_field Qeq_dec g).
    destruct (fp_len Q_field Qeq_dec f) as [|df] eqn:Hlf.
    { exfalso. pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec f) Hlf) as Hf0.
      assert (Hp0 : fp_eq Q_field p []).
      { transitivity (fp_mul Q_field f g); [exact Hfg |].
        intro i. rewrite (fp_mul_compat Q_field f [] g g Hf0 (fp_eq_refl Q_field g) i).
        reflexivity. }
      pose proof (proj2 (fp_len_zero_iff Q_field Qeq_dec p) Hp0); lia. }
    destruct (fp_len Q_field Qeq_dec g) as [|dg] eqn:Hlg.
    { exfalso. pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec g) Hlg) as Hg0.
      assert (Hp0 : fp_eq Q_field p []).
      { transitivity (fp_mul Q_field f g); [exact Hfg |].
        intro i. rewrite (fp_mul_compat Q_field f f g [] (fp_eq_refl Q_field f) Hg0 i).
        exact (fp_mul_nil_r Q_field f i). }
      pose proof (proj2 (fp_len_zero_iff Q_field Qeq_dec p) Hp0); lia. }
    destruct (Nat.eq_dec df 0) as [-> | Hdf]; [left; reflexivity |].
    destruct (Nat.eq_dec dg 0) as [-> | Hdg]; [right; reflexivity |].
    exfalso. apply Hnred.
    exists ft, gt.
    assert (Hft_lead : lead_nz ft).
    { unfold lead_nz, ft. destruct (fp_trim_last_nz Q_field Qeq_dec f) as [Hnil | Hnz]; [| exact Hnz].
      unfold fp_len in Hlf; rewrite Hnil in Hlf; simpl in Hlf; lia. }
    assert (Hgt_lead : lead_nz gt).
    { unfold lead_nz, gt. destruct (fp_trim_last_nz Q_field Qeq_dec g) as [Hnil | Hnz]; [| exact Hnz].
      unfold fp_len in Hlg; rewrite Hnil in Hlg; simpl in Hlg; lia. }
    repeat split; [exact Hft_lead | exact Hgt_lead
                  | unfold poly_degree, ft in *; unfold fp_len in Hlf; change (fld_car Q_field) with Q in *; rewrite Hlf; simpl; lia
                  | unfold poly_degree, gt in *; unfold fp_len in Hlg; change (fld_car Q_field) with Q in *; rewrite Hlg; simpl; lia |].
    (* Show Forall2 Qeq p (poly_mul ft gt): same length and equal coefficients *)
    assert (Hlen_eq : length p = length (IrreducibilityQ.poly_mul ft gt)).
    { rewrite IrreducibilityQ.length_poly_mul.
      - pose proof (fp_len_mul_nonzero Q_field Qeq_dec f g df dg Hlf Hlg) as Hlm.
        rewrite <- (fp_len_compat Q_field Qeq_dec _ _ Hfg), Hlenp in Hlm.
        unfold ft, gt in *; unfold fp_len in Hlf, Hlg; change (fld_car Q_field) with Q in *; lia.
      - unfold ft in *; intro E; unfold fp_len in Hlf; change (fld_car Q_field) with Q in *; rewrite E in Hlf; simpl in Hlf; lia.
      - unfold gt in *; intro E; unfold fp_len in Hlg; change (fld_car Q_field) with Q in *; rewrite E in Hlg; simpl in Hlg; lia. }
    assert (Hcoeff_eq : fp_eq Q_field p (IrreducibilityQ.poly_mul ft gt)).
    { transitivity (fp_mul Q_field f g); [exact Hfg |].
      change (IrreducibilityQ.poly_mul ft gt) with (fp_mul Q_field ft gt).
      apply (fp_mul_compat Q_field); apply fp_eq_sym, fp_trim_eq. }
    clear -Hlen_eq Hcoeff_eq.
    revert Hlen_eq Hcoeff_eq; generalize (IrreducibilityQ.poly_mul ft gt); intros q Hlen Hc.
    revert q Hlen Hc. induction p as [|a p' IHp]; intros [|b q'] Hlen Hc; simpl in Hlen; try lia.
    - constructor.
    - constructor; [exact (Hc 0%nat) | apply IHp; [lia | intro j; exact (Hc (S j))]].
  Qed.

  (* Evaluation homomorphism F[x]/(p(x)) -> K induced by ANY root alpha of p in K *)
  Section EvalHom.
    Variable K : Field.
    Variable iota : Q -> fld_car K.
    Hypothesis Hiota : is_field_hom Q_field K iota.
    Hypothesis Hnt_K : ~ fld_eq K (fld_1 K) (fld_0 K).

    #[local] Instance eh_eq : Equivalence (fld_eq K) := fld_sth K.
    #[local] Instance eh_add : Proper (fld_eq K ==> fld_eq K ==> fld_eq K) (fld_add K) := Radd_ext (fld_ext K).
    #[local] Instance eh_mul : Proper (fld_eq K ==> fld_eq K ==> fld_eq K) (fld_mul K) := Rmul_ext (fld_ext K).
    #[local] Instance eh_opp : Proper (fld_eq K ==> fld_eq K) (fld_opp K) := Ropp_ext (fld_ext K).
    Add Ring eh_rk : (fld_rth K) (setoid (fld_sth K) (fld_ext K)).

    Lemma eh_iota_wd : Proper (Qeq ==> fld_eq K) iota.
    Proof. intros a b H; exact (proj1 Hiota a b H). Qed.
    #[local] Existing Instance eh_iota_wd.

    Lemma fp_eval_ext_add : forall f g alpha,
      fld_eq K (fp_eval_ext Q_field K iota (fp_add Q_field f g) alpha)
               (fld_add K (fp_eval_ext Q_field K iota f alpha) (fp_eval_ext Q_field K iota g alpha)).
    Proof.
      induction f as [|a f' IH]; intros [|b g'] alpha; cbn [fp_add fp_eval_ext].
      - ring.
      - ring.
      - ring.
      - destruct Hiota as [_ [Iadd _]]. rewrite Iadd, IH. ring.
    Qed.

    Lemma fp_eval_ext_opp : forall f alpha,
      fld_eq K (fp_eval_ext Q_field K iota (fp_opp Q_field f) alpha)
               (fld_opp K (fp_eval_ext Q_field K iota f alpha)).
    Proof.
      induction f as [|a f' IH]; intro alpha; cbn [fp_opp fp_eval_ext]; [ring |].
      rewrite (field_hom_opp Q_field K iota Hiota), IH. ring.
    Qed.

    Lemma fp_eval_ext_scale : forall c f alpha,
      fld_eq K (fp_eval_ext Q_field K iota (fp_scale Q_field c f) alpha)
               (fld_mul K (iota c) (fp_eval_ext Q_field K iota f alpha)).
    Proof.
      intros c f; induction f as [|a f' IH]; intro alpha; cbn [fp_scale fp_eval_ext]; [ring |].
      destruct Hiota as [_ [_ [Imul _]]]. rewrite Imul, IH. ring.
    Qed.

    Lemma fp_eval_ext_mul : forall f g alpha,
      fld_eq K (fp_eval_ext Q_field K iota (fp_mul Q_field f g) alpha)
               (fld_mul K (fp_eval_ext Q_field K iota f alpha) (fp_eval_ext Q_field K iota g alpha)).
    Proof.
      induction f as [|a f' IH]; intros g alpha; cbn [fp_mul fp_eval_ext]; [ring |].
      rewrite fp_eval_ext_add, fp_eval_ext_scale; cbn [fp_eval_ext].
      destruct Hiota as [_ [_ [_ [I0 _]]]]. rewrite I0, IH. ring.
    Qed.

    Lemma fp_eval_ext_wd : forall f g alpha,
      fp_eq Q_field f g ->
      fld_eq K (fp_eval_ext Q_field K iota f alpha)
               (fp_eval_ext Q_field K iota g alpha).
    Proof.
      assert (Hnil : forall h alpha, fp_eq Q_field h [] ->
        fld_eq K (fp_eval_ext Q_field K iota h alpha) (fld_0 K)).
      { induction h as [|a h' IHh]; intros alpha Hh; cbn [fp_eval_ext]; [reflexivity |].
        pose proof (Hh 0%nat) as Ha0; simpl in Ha0.
        rewrite Ha0, (IHh alpha (fun j => Hh (S j))).
        destruct Hiota as [_ [_ [_ [I0 _]]]]. rewrite I0; ring. }
      induction f as [|a f' IH]; intros [|b g'] alpha Hfg.
      - reflexivity.
      - symmetry; apply Hnil; symmetry; exact Hfg.
      - apply Hnil; exact Hfg.
      - cbn [fp_eval_ext].
        pose proof (Hfg 0%nat) as Hab; simpl in Hab.
        rewrite Hab, (IH g' alpha (fun j => Hfg (S j))). reflexivity.
    Qed.

    Lemma root_induces_kron_hom : forall (p : list Q)
      (Hirr : fp_irreducible Q_field Qeq_dec p) (alpha : fld_car K),
      fld_eq K (fp_eval_ext Q_field K iota p alpha) (fld_0 K) ->
      is_field_hom (KronExt Q_field Qeq_dec p Hirr) K
        (fun f => fp_eval_ext Q_field K iota f alpha) /\
      (forall q : Q,
        fld_eq K (fp_eval_ext Q_field K iota (kron_of Q_field q) alpha) (iota q)).
    Proof.
      intros p Hirr alpha Hroot.
      set (KE := KronExt Q_field Qeq_dec p Hirr).
      split.
      - repeat split.
        + intros f g [q Hq].
          assert (Hsub : fld_eq K (fp_eval_ext Q_field K iota (fp_sub Q_field f g) alpha) (fld_0 K)).
          { rewrite (fp_eval_ext_wd _ _ alpha Hq), fp_eval_ext_mul, Hroot. ring. }
          unfold fp_sub in Hsub. rewrite fp_eval_ext_add, fp_eval_ext_opp in Hsub.
          transitivity (fld_add K (fld_add K (fp_eval_ext Q_field K iota f alpha)
                                             (fld_opp K (fp_eval_ext Q_field K iota g alpha)))
                                  (fp_eval_ext Q_field K iota g alpha)); [ring | rewrite Hsub; ring].
        + intros f g; apply fp_eval_ext_add.
        + intros f g; apply fp_eval_ext_mul.
        + reflexivity.
        + change (fld_1 KE) with [fld_1 Q_field]; cbn [fp_eval_ext].
          destruct Hiota as [_ [_ [_ [_ [I1 _]]]]]. rewrite I1; ring.
        + (* Any homomorphism from a Field KE into a nontrivial Field K is injective! *)
          intros f Hf0.
          destruct (kron_eq_dec Q_field Qeq_dec p f [] (kron_p_pos Q_field Qeq_dec p Hirr))
            as [Hz | Hnz]; [exact Hz |].
          exfalso. apply Hnt_K.
          pose proof (kron_inv_r_raw Q_field Qeq_dec p Hirr f Hnz) as [q Hq].
          assert (H1_eval : fld_eq K (fp_eval_ext Q_field K iota [fld_1 Q_field] alpha)
                                     (fld_1 K)).
          { cbn [fp_eval_ext]. destruct Hiota as [_ [_ [_ [_ [I1 _]]]]]; rewrite I1; ring. }
          assert (H0_eval : fld_eq K (fp_eval_ext Q_field K iota (fp_sub Q_field (fp_mul Q_field f (kron_inv Q_field Qeq_dec p Hirr f)) [fld_1 Q_field]) alpha) (fld_0 K)).
          { rewrite (fp_eval_ext_wd _ _ alpha Hq), fp_eval_ext_mul, Hroot; ring. }
          unfold fp_sub in H0_eval.
          rewrite fp_eval_ext_add, fp_eval_ext_opp, fp_eval_ext_mul, Hf0, H1_eval in H0_eval.
          transitivity (fld_opp K (fld_add K (fld_mul K (fld_0 K) (fp_eval_ext Q_field K iota (kron_inv Q_field Qeq_dec p Hirr f) alpha)) (fld_opp K (fld_1 K))));
            [ring | rewrite H0_eval; ring].
      - intro q. cbn [kron_of fp_eval_ext]. ring.
    Qed.
  End EvalHom.

  Lemma quad_tower_nontrivial : forall K iota, QuadTower K iota ->
    ~ fld_eq K (fld_1 K) (fld_0 K).
  Proof.
    intros K iota HT. destruct (quad_tower_has_pow2_basis K iota HT) as [_ [_ [Hhom _]]].
    destruct Hhom as [_ [_ [_ [_ [I1 Iinj]]]]].
    intro H10. apply Q_field_nontrivial, Iinj.
    apply (g_eq_trans (r_add_group (f_ring K))) with (fld_1 K); assumption.
  Qed.

  (** ★★ GENERAL QUADRATIC-TOWER DEGREE DIVISIBILITY THEOREM:
         If p in Q[x] is irreducible and has a root in ANY floor K of ANY QuadTower,
         then poly_degree p divides 2^h! *)
  Theorem quad_tower_irreducible_root_deg_divides_pow2 :
    forall (K : Field) (iota : Q -> fld_car K), QuadTower K iota ->
    forall (p : list Q), irreducible_Q p ->
    forall (alpha : fld_car K),
      fld_eq K (fp_eval_ext Q_field K iota p alpha) (fld_0 K) ->
      exists h m : nat, (m * poly_degree p = Nat.pow 2 h)%nat.
  Proof.
    intros K iota HT p HirrQ alpha Hroot.
    destruct (quad_tower_has_pow2_basis K iota HT) as [h [BK [Hiota [HbasK HlenK]]]].
    pose proof (quad_tower_nontrivial K iota HT) as HntK.
    destruct (irreducible_Q_to_fp p HirrQ) as [Hirr Hlenp].
    set (KE := KronExt Q_field Qeq_dec p Hirr).
    pose proof (kron_of_is_field_hom Q_field Qeq_dec p Hirr) as Hk_hom.
    destruct (root_induces_kron_hom K iota Hiota HntK p Hirr alpha Hroot) as [Hpsi Hpsi_iota].
    set (psi := fun f : fld_car KE => fp_eval_ext Q_field K iota f alpha).
    (* Replace iota with comp_hom Q_field KE K (kron_of Q_field) psi in is_basis *)
    assert (HbasK_comp : is_basis Q_field K (comp_hom Q_field KE K (kron_of Q_field) psi) BK).
    { assert (Hcomp_eq : forall q : Q,
        fld_eq K (comp_hom Q_field KE K (kron_of Q_field) psi q) (iota q))
        by exact Hpsi_iota.
      assert (Hlc_eq : forall cs (B0 : list (fld_car K)),
        fld_eq K (lin_comb Q_field K (comp_hom Q_field KE K (kron_of Q_field) psi) cs B0)
                 (lin_comb Q_field K iota cs B0)).
      { clear -Hcomp_eq. induction cs as [|c cs' IH]; intros [|b B0']; simpl;
          [apply (g_eq_refl _) | apply (g_eq_refl _) | apply (g_eq_refl _) |].
        apply (g_op_compat (r_add_group (f_ring K))).
        - apply (r_mul_compat (f_ring K)); [exact (Hcomp_eq c) | apply (g_eq_refl _)].
        - apply IH. }
      destruct HbasK as [HspK HindK]. split.
      - intro x. destruct (HspK x) as [cs [HL Hx]].
        exists cs; split; [exact HL |].
        apply (g_eq_trans (r_add_group (f_ring K))) with (lin_comb Q_field K iota cs BK);
          [exact Hx | apply (g_eq_sym _), Hlc_eq].
      - intros cs HL Hrel. apply (HindK cs HL).
        apply (g_eq_trans (r_add_group (f_ring K))) with
          (lin_comb Q_field K (comp_hom Q_field KE K (kron_of Q_field) psi) cs BK);
          [apply (g_eq_sym _), Hlc_eq | exact Hrel]. }
    destruct (kron_power_basis Q_field Qeq_dec p Hirr) as [HbasKE HlenKE].
    assert (Hdec_KE : forall x y : fld_car KE, {fld_eq KE x y} + {~ fld_eq KE x y}).
    { intros x y. exact (kron_eq_dec Q_field Qeq_dec p x y (kron_p_pos Q_field Qeq_dec p Hirr)). }
    destruct (subextension_degree_divides Q_field KE K (kron_of Q_field) psi
                Hk_hom Hpsi Qeq_dec Q_field_nontrivial
                (kron_pows Q_field (pred (fp_len Q_field Qeq_dec p))) BK
                Hdec_KE HbasKE HbasK_comp) as [B2 [_ Hdiv]].
    exists h, (length B2).
    change (fld_car KE) with (list (fld_car Q_field)) in Hdiv.
    rewrite HlenK, HlenKE, Hlenp in Hdiv. simpl pred in Hdiv. symmetry; exact Hdiv.
  Qed.

  Lemma odd_factor_not_div_pow2 : forall (h m k q : nat),
    (1 <= k)%nat ->
    (m * ((2 * k + 1) * q) = Nat.pow 2 h)%nat ->
    False.
  Proof.
    induction h as [|h' IH]; intros m k q Hk Heq; simpl in Heq.
    - nia.
    - (* m * (2k+1) * q is even => m * q is even *)
      destruct (Nat.Even_or_Odd (m * q)) as [[u Hu] | [u Hu]].
      + apply (IH u k 1%nat Hk). nia.
      + (* (2u + 1) * (2k + 1) is odd, cannot equal 2 * 2^h'! *)
        nia.
  Qed.

  (** ★★ COROLLARY: NO IRREDUCIBLE POLYNOMIAL OVER Q WITH AN ODD FACTOR >= 3 IN ITS DEGREE
         HAS A ROOT ON ANY FLOOR OF ANY QUADRATIC TOWER! *)
  Theorem odd_degree_irreducible_no_root_in_quad_tower :
    forall (K : Field) (iota : Q -> fld_car K), QuadTower K iota ->
    forall (p : list Q) (k q : nat),
      irreducible_Q p ->
      (1 <= k)%nat ->
      poly_degree p = ((2 * k + 1) * q)%nat ->
      forall x : fld_car K,
        ~ fld_eq K (fp_eval_ext Q_field K iota p x) (fld_0 K).
  Proof.
    intros K iota HT p k q Hirr Hk Hdeg x Hroot.
    destruct (quad_tower_irreducible_root_deg_divides_pow2 K iota HT p Hirr x Hroot)
      as [h [m Hm]].
    rewrite Hdeg in Hm.
    exact (odd_factor_not_div_pow2 h m k q Hk Hm).
  Qed.

End QuadTowerDegreeObstruction.

(* ===================================================================== *)
(*  PART III: GAUSS'S PRIMITIVE LEMMA & EISENSTEIN'S CRITERION OVER Q[x]  *)
(*            AND IRREDUCIBILITY + DEGREE-5 FIELD OF x^5 - 6x + 3        *)
(* ===================================================================== *)

Section EisensteinOverQ.

  #[local] Instance eoq_q_eq : Equivalence (fld_eq Q_field) := fld_sth Q_field.
  #[local] Instance eoq_q_add : Proper (fld_eq Q_field ==> fld_eq Q_field ==> fld_eq Q_field) (fld_add Q_field) := Radd_ext (fld_ext Q_field).
  #[local] Instance eoq_q_mul : Proper (fld_eq Q_field ==> fld_eq Q_field ==> fld_eq Q_field) (fld_mul Q_field) := Rmul_ext (fld_ext Q_field).
  #[local] Instance eoq_q_opp : Proper (fld_eq Q_field ==> fld_eq Q_field) (fld_opp Q_field) := Ropp_ext (fld_ext Q_field).
  Add Ring eoq_rq : (fld_rth Q_field) (setoid (fld_sth Q_field) (fld_ext Q_field)).

  Fixpoint zp_coeff (p : list Z) (i : nat) : Z :=
    match p with
    | [] => 0%Z
    | a :: rest => match i with 0%nat => a | S j => zp_coeff rest j end
    end.

  Fixpoint zp_add (p q : list Z) : list Z :=
    match p, q with
    | [], _ => q
    | _, [] => p
    | a :: p', b :: q' => (a + b)%Z :: zp_add p' q'
    end.

  Definition zp_scale (c : Z) (p : list Z) : list Z := map (Z.mul c) p.

  Fixpoint zp_mul (p q : list Z) : list Z :=
    match p with
    | [] => []
    | a :: p' => zp_add (zp_scale a q) (0%Z :: zp_mul p' q)
    end.

  Definition zp_to_Q (p : list Z) : list Q := map inject_Z p.

  Lemma zp_coeff_add : forall p q i,
    zp_coeff (zp_add p q) i = (zp_coeff p i + zp_coeff q i)%Z.
  Proof.
    induction p as [|a p' IH]; intros [|b q'] [|i]; simpl; try lia; apply IH.
  Qed.

  Lemma zp_coeff_scale : forall c p i,
    zp_coeff (zp_scale c p) i = (c * zp_coeff p i)%Z.
  Proof.
    intros c p; induction p as [|a p' IH]; intros [|i]; simpl; try lia; apply IH.
  Qed.

  Lemma zp_mul_nil_r : forall p i, zp_coeff (zp_mul p []) i = 0%Z.
  Proof.
    induction p as [|a p' IH]; intros [|i]; simpl; [reflexivity | reflexivity | reflexivity | apply IH].
  Qed.

  Lemma zp_mul_shift_r : forall p q i,
    zp_coeff (zp_mul p (0%Z :: q)) i = zp_coeff (0%Z :: zp_mul p q) i.
  Proof.
    induction p as [|a p' IH]; intros q i.
    - destruct i; reflexivity.
    - cbn [zp_mul zp_scale map]. destruct i as [|j]; [simpl; lia |].
      change (zp_coeff (zp_add ((a * 0)%Z :: map (Z.mul a) q) (0%Z :: zp_mul p' (0%Z :: q))) (S j))
        with (zp_coeff (zp_add (zp_scale a q) (zp_mul p' (0%Z :: q))) j).
      rewrite !zp_coeff_add, (IH q j). simpl. rewrite zp_coeff_add. reflexivity.
  Qed.

  Lemma zp_mul_comm_coeff : forall p q i,
    zp_coeff (zp_mul p q) i = zp_coeff (zp_mul q p) i.
  Proof.
    induction p as [|a p' IH]; intros q i.
    - simpl. symmetry; apply zp_mul_nil_r.
    - cbn [zp_mul]. rewrite zp_coeff_add, zp_coeff_scale.
      assert (Hdist : forall u v w k,
        zp_coeff (zp_mul u (zp_add v w)) k = (zp_coeff (zp_mul u v) k + zp_coeff (zp_mul u w) k)%Z).
      { clear; induction u as [|c u' IHu]; intros v w k; [simpl; lia |].
        cbn [zp_mul]. rewrite !zp_coeff_add, !zp_coeff_scale, zp_coeff_add.
        destruct k as [|k']; simpl; [lia | rewrite IHu; lia]. }
      assert (Hsc : forall b r k, zp_coeff (zp_mul r [b]) k = (b * zp_coeff r k)%Z).
      { clear; intros b r; induction r as [|c r' IHr]; intro k; [simpl; lia |].
        cbn [zp_mul zp_scale map]. destruct k as [|k']; [simpl; lia |].
        change (zp_coeff (zp_add [c * b]%Z (0%Z :: zp_mul r' [b])) (S k'))
          with (zp_coeff (zp_mul r' [b]) k').
        apply IHr. }
      assert (Hsplit : forall k, zp_coeff (zp_mul q (a :: p')) k =
                       zp_coeff (zp_mul q (zp_add [a] (0%Z :: p'))) k).
      { clear; intro k. simpl. rewrite Z.add_0_r. destruct p'; reflexivity. }
      rewrite (Hsplit i), Hdist, Hsc, zp_mul_shift_r.
      destruct i as [|j]; simpl; [lia | rewrite (IH q j); reflexivity].
  Qed.

  (** ★ GAUSS'S PRIME NON-DIVISIBILITY LEMMA ON Z[x] *)
  Lemma gauss_zp_mul_not_div : forall (n : nat) (p : Z) (r s : nat) (fz gz : list Z),
    (r + s = n)%nat ->
    prime p ->
    (forall i, (i < r)%nat -> (p | zp_coeff fz i)%Z) ->
    ~ (p | zp_coeff fz r)%Z ->
    (forall j, (j < s)%nat -> (p | zp_coeff gz j)%Z) ->
    ~ (p | zp_coeff gz s)%Z ->
    ~ (p | zp_coeff (zp_mul fz gz) (r + s)%nat)%Z.
  Proof.
    induction n as [|n' IH]; intros p r s fz gz Hrs Hp Hfr Hnfr Hgs Hngs.
    - assert (r = 0 /\ s = 0)%nat as [-> ->] by lia.
      destruct fz as [|a fz']; [apply Hnfr; simpl; apply Z.divide_0_r |].
      destruct gz as [|b gz']; [apply Hngs; simpl; apply Z.divide_0_r |].
      simpl in Hnfr, Hngs |- *.
      replace (a * b + 0)%Z with (a * b)%Z by lia.
      intro Hab. destruct (prime_mult p Hp a b Hab); contradiction.
    - destruct r as [|r'].
      + (* r = 0 => s = S s': swap fz and gz via zp_mul_comm_coeff! *)
        destruct s as [|s']; [lia |].
        rewrite zp_mul_comm_coeff.
        replace (0 + S s')%nat with (S s' + 0)%nat by lia.
        destruct gz as [|b gz']; [apply Hngs; simpl; apply Z.divide_0_r |].
        cbn [zp_mul]. rewrite zp_coeff_add, zp_coeff_scale.
        simpl zp_coeff at 2.
        intro Hsum.
        assert (Hb0 : (p | b)%Z) by exact (Hgs 0%nat (ltac:(lia))).
        assert (Hb_term : (p | b * zp_coeff fz (S s' + 0))%Z)
          by (apply Z.divide_mul_l; exact Hb0).
        assert (Hrest : (p | zp_coeff (zp_mul gz' fz) (s' + 0)%nat)%Z).
        { replace (zp_coeff (zp_mul gz' fz) (s' + 0)%nat) with
            (zp_coeff (zp_add (zp_scale b fz) (0%Z :: zp_mul gz' fz)) (S s' + 0)%nat -
             b * zp_coeff fz (S s' + 0)%nat)%Z.
          - apply Z.divide_sub_r; [| exact Hb_term].
            rewrite zp_coeff_add, zp_coeff_scale; simpl; exact Hsum.
          - rewrite zp_coeff_add, zp_coeff_scale; simpl; lia. }
        apply (IH p s' 0%nat gz' fz (ltac:(lia)) Hp
                 (fun j Hj => Hgs (S j) (ltac:(lia))) Hngs
                 Hfr Hnfr Hrest).
      + (* r = S r': peel head of fz directly! *)
        destruct fz as [|a fz']; [apply Hnfr; simpl; apply Z.divide_0_r |].
        cbn [zp_mul]. rewrite zp_coeff_add, zp_coeff_scale.
        simpl zp_coeff at 2.
        intro Hsum.
        assert (Ha0 : (p | a)%Z) by exact (Hfr 0%nat (ltac:(lia))).
        assert (Ha_term : (p | a * zp_coeff gz (S r' + s))%Z)
          by (apply Z.divide_mul_l; exact Ha0).
        assert (Hrest : (p | zp_coeff (zp_mul fz' gz) (r' + s)%nat)%Z).
        { replace (zp_coeff (zp_mul fz' gz) (r' + s)%nat) with
            ((a * zp_coeff gz (S r' + s)%nat + zp_coeff (zp_mul fz' gz) (r' + s)%nat) -
             a * zp_coeff gz (S r' + s)%nat)%Z by lia.
          apply Z.divide_sub_r; [exact Hsum | exact Ha_term]. }
        apply (IH p r' s fz' gz (ltac:(lia)) Hp
                 (fun i Hi => Hfr (S i) (ltac:(lia))) Hnfr
                 Hgs Hngs Hrest).
  Qed.

  (* First index not divisible by p *)
  Fixpoint first_nondiv (p : Z) (zs : list Z) : option nat :=
    match zs with
    | [] => None
    | a :: rest =>
        if Z.eq_dec (Z.rem a p) 0%Z then
          match first_nondiv p rest with
          | None => None
          | Some k => Some (S k)
          end
        else Some 0%nat
    end.

  Lemma Z_rem_0_iff_div : forall a p : Z, p <> 0%Z -> (Z.rem a p = 0%Z <-> (p | a)%Z).
  Proof.
    intros a p Hp. split.
    - intro Hr. exists (Z.quot a p).
      pose proof (Z.quot_rem' a p) as Hqr. rewrite Hr in Hqr. lia.
    - intros [k ->]. apply Z.rem_mul; exact Hp.
  Qed.

  Lemma first_nondiv_spec : forall (p : Z) (zs : list Z),
    p <> 0%Z ->
    match first_nondiv p zs with
    | None => forall i, (p | zp_coeff zs i)%Z
    | Some r =>
        (r < length zs)%nat /\
        (forall i, (i < r)%nat -> (p | zp_coeff zs i)%Z) /\
        ~ (p | zp_coeff zs r)%Z
    end.
  Proof.
    intros p zs Hp. induction zs as [|a rest IH]; simpl.
    - intro i; apply Z.divide_0_r.
    - destruct (Z.eq_dec (Z.rem a p) 0%Z) as [Hr0 | Hrn0].
      + pose proof (proj1 (Z_rem_0_iff_div a p Hp) Hr0) as Ha_div.
        destruct (first_nondiv p rest) as [k|].
        * destruct IH as [Hk_lt [Hk_low Hk_not]].
          repeat split; [lia | | exact Hk_not].
          intros [|i'] Hi; simpl; [exact Ha_div | apply Hk_low; lia].
        * intros [|i']; simpl; [exact Ha_div | apply IH].
      + repeat split; [lia | intros i Hi; lia |].
        simpl. intro Hdiv. apply Hrn0, (proj2 (Z_rem_0_iff_div a p Hp) Hdiv).
  Qed.

  (* Denominator clearing & GCD content reduction *)
  Fixpoint clear_den (fq : list Q) : positive * list Z :=
    match fq with
    | [] => (1%positive, [])
    | q :: rest =>
        let '(d_rest, zs) := clear_den rest in
        ((Qden q * d_rest)%positive,
         (Qnum q * Z.pos d_rest)%Z :: map (Z.mul (Z.pos (Qden q))) zs)
    end.

  Lemma zp_coeff_to_Q : forall (zs : list Z) (i : nat),
    fp_coeff Q_field (zp_to_Q zs) i == inject_Z (zp_coeff zs i).
  Proof.
    induction zs as [|a rest IH]; intros [|i]; simpl; try reflexivity; apply IH.
  Qed.

  Lemma zp_to_Q_mul : forall fz gz : list Z,
    fp_eq Q_field (zp_to_Q (zp_mul fz gz)) (fp_mul Q_field (zp_to_Q fz) (zp_to_Q gz)).
  Proof.
    induction fz as [|a fz' IH]; intro gz; [reflexivity |].
    cbn [zp_mul zp_to_Q map fp_mul].
    assert (Hadd : forall u v, fp_eq Q_field (zp_to_Q (zp_add u v)) (fp_add Q_field (zp_to_Q u) (zp_to_Q v))).
    { clear; induction u as [|x u' IHu]; intros [|y v']; try reflexivity.
      cbn [zp_add zp_to_Q map fp_add]. intro i; destruct i as [|j]; simpl;
        [rewrite inject_Z_plus; reflexivity | apply IHu]. }
    assert (Hsc : forall c u, fp_eq Q_field (zp_to_Q (zp_scale c u)) (fp_scale Q_field (inject_Z c) (zp_to_Q u))).
    { clear; intros c u; induction u as [|x u' IHu]; [reflexivity |].
      cbn [zp_scale zp_to_Q map fp_scale]. intro i; destruct i as [|j]; simpl;
        [rewrite inject_Z_mult; reflexivity | apply IHu]. }
    intro i. rewrite (Hadd _ _ i), !fp_coeff_add, (Hsc a gz i).
    change (zp_to_Q (0%Z :: zp_mul fz' gz)) with (0 :: zp_to_Q (zp_mul fz' gz)).
    destruct i as [|j]; simpl; [ring |].
    pose proof (IH gz j) as Hj. rewrite Hj. reflexivity.
  Qed.

  Lemma clear_den_spec : forall fq : list Q,
    let '(d, zs) := clear_den fq in
    length zs = length fq /\
    fp_eq Q_field (fp_scale Q_field (inject_Z (Z.pos d)) fq) (zp_to_Q zs).
  Proof.
    induction fq as [|q rest IH]; cbn [clear_den]; [split; reflexivity |].
    destruct (clear_den rest) as [d_rest zs].
    destruct IH as [Hlen Heq].
    split; [simpl; rewrite length_map; lia |].
    intro i. destruct i as [|j].
    - unfold zp_to_Q; cbn [fp_scale map fp_coeff].
      destruct q as [qn qd].
      change (inject_Z (Z.pos (qd * d_rest)) * (qn # qd) == inject_Z (qn * Z.pos d_rest)).
      rewrite Pos2Z.inj_mul, !inject_Z_mult, Qmake_Qdiv.
      field. intro H0; unfold Qeq in H0; simpl in H0; lia.
    - cbn [fp_scale fp_coeff].
      rewrite fp_coeff_scale, zp_coeff_to_Q.
      cbn [zp_coeff]. fold (zp_scale (Z.pos (Qden q)) zs).
      rewrite zp_coeff_scale, inject_Z_mult.
      pose proof (Heq j) as Hj.
      rewrite fp_coeff_scale, zp_coeff_to_Q in Hj.
      rewrite Pos2Z.inj_mul, inject_Z_mult.
      change (fld_mul Q_field) with Qmult in *; change (fld_eq Q_field) with Qeq in *.
      transitivity (inject_Z (Z.pos (Qden q)) * (inject_Z (Z.pos d_rest) * fp_coeff Q_field rest j));
        [ring | rewrite Hj; ring].
  Qed.

  Fixpoint zp_gcd (zs : list Z) : Z :=
    match zs with
    | [] => 0%Z
    | a :: rest => Z.gcd a (zp_gcd rest)
    end.

  Lemma zp_gcd_nonneg : forall zs, (0 <= zp_gcd zs)%Z.
  Proof. induction zs as [|a rest IH]; simpl; [lia | apply Z.gcd_nonneg]. Qed.

  Lemma zp_gcd_div_coeff : forall zs i, (zp_gcd zs | zp_coeff zs i)%Z.
  Proof.
    induction zs as [|a rest IH]; intros [|i]; simpl.
    - apply Z.divide_0_r.
    - apply Z.divide_0_r.
    - apply Z.gcd_divide_l.
    - apply Z.divide_trans with (zp_gcd rest); [apply Z.gcd_divide_r | apply IH].
  Qed.

  Lemma zp_gcd_greatest : forall d zs,
    (forall i, (d | zp_coeff zs i)%Z) -> (d | zp_gcd zs)%Z.
  Proof.
    intros d zs. induction zs as [|a rest IH]; intro Hall; simpl.
    - apply Z.divide_0_r.
    - apply Z.gcd_greatest; [exact (Hall 0%nat) | apply IH; intro j; exact (Hall (S j))].
  Qed.

  Definition zp_prim_part (zs : list Z) : list Z :=
    let g := zp_gcd zs in
    map (fun a => Z.div a g) zs.

  Lemma zp_prim_part_spec : forall zs : list Z,
    (exists i, zp_coeff zs i <> 0%Z) ->
    (0 < zp_gcd zs)%Z /\
    length (zp_prim_part zs) = length zs /\
    zs = zp_scale (zp_gcd zs) (zp_prim_part zs) /\
    (forall p : Z, prime p -> exists r : nat,
      (r < length (zp_prim_part zs))%nat /\
      (forall i, (i < r)%nat -> (p | zp_coeff (zp_prim_part zs) i)%Z) /\
      ~ (p | zp_coeff (zp_prim_part zs) r)%Z).
  Proof.
    intros zs [i0 Hi0].
    set (g := zp_gcd zs).
    assert (Hg_pos : (0 < g)%Z).
    { pose proof (zp_gcd_nonneg zs) as Hnn.
      destruct (Z.eq_dec g 0%Z) as [Hg0 | Hgnz]; [| lia].
      exfalso. apply Hi0.
      destruct (zp_gcd_div_coeff zs i0) as [k Hk]. unfold g in Hg0; rewrite Hg0 in Hk; lia. }
    assert (Hscale : zs = zp_scale g (zp_prim_part zs)).
    { unfold zp_prim_part, zp_scale; fold g.
      assert (Hdiv_in : forall a, In a zs -> (g | a)%Z).
      { assert (Hin_coeff : forall u a, In a u -> exists k, zp_coeff u k = a).
        { clear; induction u as [|x u' IHu]; intros a Hin; simpl in Hin; [contradiction |].
          destruct Hin as [-> | Hin]; [exists 0%nat; reflexivity |].
          destruct (IHu a Hin) as [k Hk]; exists (S k); exact Hk. }
        intros a Hin. destruct (Hin_coeff zs a Hin) as [k <-]. apply zp_gcd_div_coeff. }
      clearbody g. clear -Hg_pos Hdiv_in.
      induction zs as [|a rest IH]; simpl; [reflexivity |].
      f_equal.
      - destruct (Hdiv_in a (or_introl eq_refl)) as [k ->].
        rewrite Z.div_mul by lia. lia.
      - apply IH. intros b Hb; exact (Hdiv_in b (or_intror Hb)). }
    repeat split.
    - exact Hg_pos.
    - unfold zp_prim_part; apply length_map.
    - exact Hscale.
    - intros p Hp.
      assert (Hp_nz : p <> 0%Z) by (pose proof (prime_ge_2 p Hp); lia).
      pose proof (first_nondiv_spec p (zp_prim_part zs) Hp_nz) as Hfn.
      destruct (first_nondiv p (zp_prim_part zs)) as [r|].
      + exists r; exact Hfn.
      + (* Impossible: if p divides all of zp_prim_part zs, then g*p divides g! *)
        exfalso.
        assert (Hgp : (g * p | g)%Z).
        { apply zp_gcd_greatest. intro i.
          rewrite Hscale, zp_coeff_scale.
          destruct (Hfn i) as [k ->]. exists k; lia. }
        destruct Hgp as [k Hk].
        pose proof (prime_ge_2 p Hp) as Hp2.
        assert (Hkp : 1%Z = (k * p)%Z) by (apply Z.mul_cancel_l with g; lia).
        assert (k <= 0 \/ 1 <= k)%Z as [?|?] by lia; nia.
  Qed.

  (** ★★ EISENSTEIN'S IRREDUCIBILITY CRITERION OVER Q[x] (ANY DEGREE >= 1) *)
  Theorem eisenstein_irreducible_Q : forall (az : list Z) (p : Z),
    prime p ->
    (2 <= length az)%nat ->
    last az 0%Z <> 0%Z ->
    ~ (p | last az 0%Z)%Z ->
    (forall i : nat, (i < pred (length az))%nat -> (p | zp_coeff az i)%Z) ->
    ~ (p * p | zp_coeff az 0)%Z ->
    irreducible_Q (zp_to_Q az).
  Proof.
    intros az p Hp Hlen2 Hlast_nz Hnot_lead Hdiv_low Hnot_sq.
    set (n := pred (length az)).
    assert (Hlen_az : length az = S n) by (unfold n; lia).
    assert (Hlead_Q : lead_nz (zp_to_Q az)).
    { unfold lead_nz, zp_to_Q.
      assert (Hlast_map : last (map inject_Z az) 0 = inject_Z (last az 0%Z)).
      { clear; induction az as [|a rest IH]; [reflexivity |].
        destruct rest as [|b r]; [reflexivity |].
        change (last (inject_Z a :: inject_Z b :: map inject_Z r) 0)
          with (last (inject_Z b :: map inject_Z r) 0).
        change (last (a :: b :: r) 0%Z) with (last (b :: r) 0%Z). exact IH. }
      rewrite Hlast_map. intro H0; unfold Qeq in H0; simpl in H0; lia. }
    split; [exact Hlead_Q |].
    split; [unfold poly_degree, zp_to_Q; rewrite length_map; lia |].
    intros [fq [gq [Hlf [Hlg [Hdf [Hdg Hfac]]]]]].
    pose proof (factor_degrees (zp_to_Q az) fq gq Hdf Hdg Hfac) as [Hdeg_sum _].
    unfold poly_degree, zp_to_Q in Hdeg_sum; rewrite length_map in Hdeg_sum.
    (* Clear denominators and reduce fq, gq to primitive integer polynomials fz, gz *)
    pose proof (clear_den_spec fq) as Hcf; destruct (clear_den fq) as [df_pos fz0].
    destruct Hcf as [HLfz0 Hfz0].
    pose proof (clear_den_spec gq) as Hcg; destruct (clear_den gq) as [dg_pos gz0].
    destruct Hcg as [HLgz0 Hgz0].
    assert (Hfz0_nz : exists i, zp_coeff fz0 i <> 0%Z).
    { exists (pred (length fq)). intro H0.
      apply Hlf.
      assert (Hf_ne : fq <> []) by (intro E; subst fq; unfold poly_degree in Hdf; simpl in Hdf; lia).
      pose proof (lead_nz_fp_len_Q fq Hf_ne Hlf) as Hlenf.
      (* easier: evaluate Hfz0 at pred (length fq) *)
      pose proof (Hfz0 (pred (length fq))) as Hi.
      rewrite fp_coeff_scale, zp_coeff_to_Q, H0 in Hi.
      assert (Hnth : fp_coeff Q_field fq (pred (length fq)) = last fq 0).
      { clear -Hf_ne; destruct fq as [|x xs]; [congruence | clear Hf_ne; simpl pred].
        revert x; induction xs as [|y ys IH]; intro x; [reflexivity | simpl; exact (IH y)]. }
      rewrite Hnth in Hi.
      change (inject_Z (Z.pos df_pos) * last fq 0 == 0) in Hi.
      assert (Hpos_df : 0 < inject_Z (Z.pos df_pos)) by (unfold inject_Z, Qlt; simpl; lia).
      nra. }
    assert (Hgz0_nz : exists i, zp_coeff gz0 i <> 0%Z).
    { exists (pred (length gq)). intro H0.
      apply Hlg.
      assert (Hg_ne : gq <> []) by (intro E; subst gq; unfold poly_degree in Hdg; simpl in Hdg; lia).
      pose proof (Hgz0 (pred (length gq))) as Hi.
      rewrite fp_coeff_scale, zp_coeff_to_Q, H0 in Hi.
      assert (Hnth : fp_coeff Q_field gq (pred (length gq)) = last gq 0).
      { clear -Hg_ne; destruct gq as [|x xs]; [congruence | clear Hg_ne; simpl pred].
        revert x; induction xs as [|y ys IH]; intro x; [reflexivity | simpl; exact (IH y)]. }
      rewrite Hnth in Hi.
      change (inject_Z (Z.pos dg_pos) * last gq 0 == 0) in Hi.
      assert (Hpos_dg : 0 < inject_Z (Z.pos dg_pos)) by (unfold inject_Z, Qlt; simpl; lia).
      nra. }
    destruct (zp_prim_part_spec fz0 Hfz0_nz) as [Hgf_pos [HLfz [Hfz_sc Hfz_prim]]].
    destruct (zp_prim_part_spec gz0 Hgz0_nz) as [Hgg_pos [HLgz [Hgz_sc Hgz_prim]]].
    set (fz := zp_prim_part fz0) in *.
    set (gz := zp_prim_part gz0) in *.
    set (D := (Z.pos df_pos * Z.pos dg_pos)%Z).
    set (N := (zp_gcd fz0 * zp_gcd gz0)%Z).
    (* Establish exact integer coefficient identity: D * az_k = N * (fz * gz)_k *)
    assert (HZ_eq : forall k : nat,
      (D * zp_coeff az k = N * zp_coeff (zp_mul fz gz) k)%Z).
    { intro k.
      assert (HQ_eq : inject_Z (D * zp_coeff az k) == inject_Z (N * zp_coeff (zp_mul fz gz) k)).
      { rewrite !inject_Z_mult, <- !zp_coeff_to_Q.
        rewrite (zp_to_Q_mul fz gz k).
        assert (Hfac_fp : fp_eq Q_field (zp_to_Q az) (fp_mul Q_field fq gq)).
        { clear -Hfac. change (fp_mul Q_field fq gq) with (IrreducibilityQ.poly_mul fq gq).
          revert Hfac; generalize (IrreducibilityQ.poly_mul fq gq); intros q H.
          induction H as [|a b u v Hab _ IH]; intros [|i]; simpl; [reflexivity | reflexivity | exact Hab | apply IH]. }
        rewrite (Hfac_fp k).
        unfold D, N. rewrite !inject_Z_mult.
        (* D * (fq * gq) == (df * fq) * (dg * gq) == fz0 * gz0 == N * (fz * gz) *)
        assert (Hscale_fg : fp_eq Q_field
          (fp_scale Q_field (inject_Z (Z.pos df_pos) * inject_Z (Z.pos dg_pos)) (fp_mul Q_field fq gq))
          (fp_mul Q_field (zp_to_Q fz0) (zp_to_Q gz0))).
        { transitivity (fp_mul Q_field (fp_scale Q_field (inject_Z (Z.pos df_pos)) fq)
                                       (fp_scale Q_field (inject_Z (Z.pos dg_pos)) gq)).
          - intro i.
            assert (H1 : fp_eq Q_field
              (fp_mul Q_field (fp_scale Q_field (inject_Z (Z.pos df_pos)) fq)
                              (fp_scale Q_field (inject_Z (Z.pos dg_pos)) gq))
              (fp_scale Q_field (inject_Z (Z.pos df_pos))
                (fp_scale Q_field (inject_Z (Z.pos dg_pos)) (fp_mul Q_field fq gq)))).
            { rewrite (fp_scale_mul_l Q_field).
              apply (fp_scale_compat Q_field); [reflexivity |].
              rewrite (fp_mul_comm Q_field fq _), (fp_scale_mul_l Q_field).
              apply (fp_scale_compat Q_field); [reflexivity | apply fp_mul_comm]. }
            symmetry. rewrite (H1 i), !fp_coeff_scale.
            change (fld_eq Q_field) with Qeq; change (fld_mul Q_field) with Qmult; ring.
          - apply (fp_mul_compat Q_field); [exact Hfz0 | exact Hgz0]. }
        pose proof (Hscale_fg k) as Hsk.
        rewrite fp_coeff_scale in Hsk.
        change (inject_Z (Z.pos df_pos) * inject_Z (Z.pos dg_pos) *
          fp_coeff Q_field (fp_mul Q_field fq gq) k ==
          fp_coeff Q_field (fp_mul Q_field (zp_to_Q fz0) (zp_to_Q gz0)) k) in Hsk.
        rewrite Hsk.
        rewrite Hfz_sc at 1; rewrite Hgz_sc at 1.
        assert (Hsc_z : forall c u, fp_eq Q_field (zp_to_Q (zp_scale c u)) (fp_scale Q_field (inject_Z c) (zp_to_Q u))).
        { clear; intros c u; induction u as [|x u' IHu]; [reflexivity |].
          cbn [zp_scale zp_to_Q map fp_scale]; intros [|j]; simpl;
            [rewrite inject_Z_mult; reflexivity | apply IHu]. }
        assert (H2 : fp_eq Q_field
          (fp_mul Q_field (zp_to_Q (zp_scale (zp_gcd fz0) fz)) (zp_to_Q (zp_scale (zp_gcd gz0) gz)))
          (fp_scale Q_field (inject_Z (zp_gcd fz0) * inject_Z (zp_gcd gz0))
            (fp_mul Q_field (zp_to_Q fz) (zp_to_Q gz)))).
        { transitivity (fp_mul Q_field (fp_scale Q_field (inject_Z (zp_gcd fz0)) (zp_to_Q fz))
                                       (fp_scale Q_field (inject_Z (zp_gcd gz0)) (zp_to_Q gz))).
          - apply (fp_mul_compat Q_field); apply Hsc_z.
          - rewrite (fp_scale_mul_l Q_field).
            transitivity (fp_scale Q_field (inject_Z (zp_gcd fz0))
              (fp_scale Q_field (inject_Z (zp_gcd gz0)) (fp_mul Q_field (zp_to_Q fz) (zp_to_Q gz)))).
            + apply (fp_scale_compat Q_field); [reflexivity |].
              rewrite (fp_mul_comm Q_field (zp_to_Q fz) _), (fp_scale_mul_l Q_field).
              apply (fp_scale_compat Q_field); [reflexivity | apply fp_mul_comm].
            + intro i; rewrite !fp_coeff_scale.
              change (fld_eq Q_field) with Qeq; change (fld_mul Q_field) with Qmult; ring. }
        rewrite (H2 k), fp_coeff_scale. reflexivity. }
      unfold inject_Z, Qeq in HQ_eq; simpl in HQ_eq; rewrite !Z.mul_1_r in HQ_eq; exact HQ_eq. }
    (* Divide D and N by g0 = gcd(D, N) > 0 to get coprime D', N' *)
    assert (HD_pos : (0 < D)%Z) by (unfold D; lia).
    assert (HN_pos : (0 < N)%Z) by (unfold N; nia).
    set (g0 := Z.gcd D N).
    assert (Hg0_pos : (0 < g0)%Z).
    { pose proof (Z.gcd_nonneg D N).
      destruct (Z.eq_dec g0 0%Z) as [Hz0 | Hnz0]; [| lia].
      destruct (Z.gcd_divide_l D N) as [k Hk]; unfold g0 in Hz0; rewrite Hz0 in Hk; nia. }
    set (D' := Z.div D g0).
    set (N' := Z.div N g0).
    assert (HD_split : D = (g0 * D')%Z)
      by (destruct (Z.gcd_divide_l D N) as [k Hk]; fold g0 in Hk; unfold D';
          rewrite Hk at 2; rewrite Z.div_mul by lia; rewrite Hk; ring).
    assert (HN_split : N = (g0 * N')%Z)
      by (destruct (Z.gcd_divide_r D N) as [k Hk]; fold g0 in Hk; unfold N';
          rewrite Hk at 2; rewrite Z.div_mul by lia; rewrite Hk; ring).
    assert (HZ'_eq : forall k : nat,
      (D' * zp_coeff az k = N' * zp_coeff (zp_mul fz gz) k)%Z).
    { intro k. pose proof (HZ_eq k) as Hk. rewrite HD_split, HN_split in Hk.
      apply Z.mul_cancel_l with g0; [lia | rewrite !Z.mul_assoc; exact Hk]. }
    assert (Hcop : rel_prime D' N').
    { apply Zis_gcd_intro.
      - apply Z.divide_1_l.
      - apply Z.divide_1_l.
      - intros c HcD HcN.
        assert (Hcg : (g0 * c | g0)%Z).
        { apply Z.gcd_greatest.
          - rewrite HD_split; destruct HcD as [u ->]; exists u; ring.
          - rewrite HN_split; destruct HcN as [u ->]; exists u; ring. }
        destruct Hcg as [u Hu].
        exists u. apply Z.mul_cancel_l with g0; [lia | rewrite Hu at 1; ring]. }
    (* Pick first non-divisible indices r of fz and s of gz *)
    destruct (Hfz_prim p Hp) as [r [Hr_lt [Hr_low Hr_not]]].
    destruct (Hgz_prim p Hp) as [s [Hs_lt [Hs_low Hs_not]]].
    pose proof (gauss_zp_mul_not_div (r + s) p r s fz gz eq_refl Hp Hr_low Hr_not Hs_low Hs_not)
      as Hprod_not.
    (* 1. p does not divide D' *)
    assert (Hp_not_D' : ~ (p | D')%Z).
    { intro HpD'.
      assert (Hp_div_rhs : (p | N' * zp_coeff (zp_mul fz gz) (r + s)%nat)%Z).
      { rewrite <- HZ'_eq. apply Z.divide_mul_l; exact HpD'. }
      destruct (prime_mult p Hp N' _ Hp_div_rhs) as [HpN' | Hph]; [| contradiction].
      pose proof (Hcop) as [_ _ Hg1].
      destruct (Hg1 p HpD' HpN') as [u Hu].
      pose proof (prime_ge_2 p Hp).
      assert (u <= 0 \/ 1 <= u)%Z as [?|?] by lia; nia. }
    (* 2. p does not divide N' (check leading coefficient k = n!) *)
    assert (Hp_not_N' : ~ (p | N')%Z).
    { intro HpN'.
      assert (Hlast_n : zp_coeff az n = last az 0%Z).
      { clearbody n; clear -Hlen_az. revert n Hlen_az.
        induction az as [|a rest IH]; intros m Hm; simpl in Hm; [lia |].
        destruct rest as [|b r]; [simpl in Hm; assert (m = 0)%nat by lia; subst m; reflexivity |].
        destruct m as [|m']; [simpl in Hm; lia |].
        change (last (a :: b :: r) 0%Z) with (last (b :: r) 0%Z).
        change (zp_coeff (a :: b :: r) (S m')) with (zp_coeff (b :: r) m').
        apply IH. simpl in Hm |- *; lia. }
      assert (Hp_div_lhs : (p | D' * last az 0%Z)%Z).
      { rewrite <- Hlast_n, HZ'_eq. apply Z.divide_mul_l; exact HpN'. }
      destruct (prime_mult p Hp D' (last az 0%Z) Hp_div_lhs); contradiction. }
    (* 3. At k = r + s: p does not divide az_(r+s), so r + s >= n! *)
    assert (Hp_not_ars : ~ (p | zp_coeff az (r + s)%nat)%Z).
    { intro Hpa.
      assert (Hp_rhs : (p | N' * zp_coeff (zp_mul fz gz) (r + s)%nat)%Z).
      { rewrite <- HZ'_eq. apply Z.divide_mul_r; exact Hpa. }
      destruct (prime_mult p Hp N' _ Hp_rhs); contradiction. }
    assert (Hrs_ge_n : (n <= r + s)%nat).
    { destruct (Nat.lt_ge_cases (r + s) n) as [Hlt | Hge]; [| exact Hge].
      exfalso. apply Hp_not_ars, (Hdiv_low (r + s)%nat Hlt). }
    (* 4. Since length fz = length fq and length gz = length gq, r <= deg f and s <= deg g,
          while deg f + deg g = n => r = deg f >= 1 and s = deg g >= 1! *)
    unfold poly_degree in Hdf, Hdg.
    assert (Hr_pos : (1 <= r)%nat) by lia.
    assert (Hs_pos : (1 <= s)%nat) by lia.
    (* 5. Hence p | fz_0 and p | gz_0, so p^2 | fz_0 * gz_0 = (fz*gz)_0, forcing p^2 | az_0! *)
    pose proof (Hr_low 0%nat Hr_pos) as [uf Huf].
    pose proof (Hs_low 0%nat Hs_pos) as [ug Hug].
    assert (Hh0 : zp_coeff (zp_mul fz gz) 0 = (zp_coeff fz 0 * zp_coeff gz 0)%Z).
    { destruct fz; [simpl in Hr_lt; lia |].
      destruct gz; [simpl in Hs_lt; lia |].
      simpl; ring. }
    pose proof (HZ'_eq 0%nat) as Hz0.
    rewrite Hh0, Huf, Hug in Hz0.
    (* D' * az_0 = N' * ((uf * p) * (ug * p)) = (N' * uf * ug) * (p * p) *)
    assert (Hcop_p : rel_prime p D').
    { apply prime_rel_prime; [exact Hp | exact Hp_not_D']. }
    assert (Hcop_p2 : rel_prime (p * p) D').
    { apply rel_prime_sym, rel_prime_mult; apply rel_prime_sym; exact Hcop_p. }
    apply Hnot_sq.
    apply Gauss with D'.
    - exists (N' * uf * ug)%Z. rewrite Hz0; ring.
    - exact Hcop_p2.
  Qed.

  (* Prime 3 certificate *)
  Lemma prime_3 : prime 3%Z.
  Proof.
    apply prime_intro; [lia |].
    intros n Hn.
    assert (Hn_cases : n = 1%Z \/ n = 2%Z) by lia.
    destruct Hn_cases as [-> | ->].
    - apply rel_prime_1.
    - apply Zis_gcd_intro; [apply Z.divide_1_l | apply Z.divide_1_l |].
      intros x [u Hu] [v Hv]. exists (v - u)%Z. lia.
  Qed.

End EisensteinOverQ.

(* ---- Concrete Abel-Ruffini quintic f(x) = x^5 - 6x + 3 ---- *)

Definition quintic_poly_Z : list Z := [3%Z; (-6)%Z; 0%Z; 0%Z; 0%Z; 1%Z].
Definition quintic_poly_Q : list Q := zp_to_Q quintic_poly_Z.

Lemma quintic_poly_Q_explicit : quintic_poly_Q = [3; -(6); 0; 0; 0; 1].
Proof. reflexivity. Qed.

Lemma quintic_poly_Q_degree : poly_degree quintic_poly_Q = 5%nat.
Proof. reflexivity. Qed.

(** ★★ THEOREM: x^5 - 6x + 3 IS IRREDUCIBLE OVER Q (BY EISENSTEIN AT p = 3) *)
Theorem quintic_x5m6x3_irreducible_Q : irreducible_Q quintic_poly_Q.
Proof.
  apply (eisenstein_irreducible_Q quintic_poly_Z 3%Z).
  - exact prime_3.
  - simpl; lia.
  - simpl; lia.
  - intros [k Hk]; simpl in Hk; lia.
  - intros i Hi; simpl in Hi.
    assert (i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4)%nat as Hcases by lia.
    destruct Hcases as [-> | [-> | [-> | [-> | ->]]]]; simpl;
      [exists 1%Z | exists (-2)%Z | exists 0%Z | exists 0%Z | exists 0%Z]; lia.
  - intros [k Hk]; simpl in Hk; lia.
Qed.

(** ★★ CONSTRUCTIVE DEGREE-5 KRONECKER FIELD Q[x]/(x^5 - 6x + 3) *)
Definition QuinticField : Field :=
  KronExt Q_field Qeq_dec quintic_poly_Q
    (proj1 (irreducible_Q_to_fp quintic_poly_Q quintic_x5m6x3_irreducible_Q)).

Definition quintic_adjoined_root : fld_car QuinticField := kron_root Q_field.

Theorem quintic_field_degree_5_and_root :
  is_basis Q_field QuinticField (kron_of Q_field) (kron_pows Q_field 5) /\
  length (kron_pows Q_field 5) = 5%nat /\
  fld_eq QuinticField
    (fp_eval_ext Q_field QuinticField (kron_of Q_field) quintic_poly_Q quintic_adjoined_root)
    (fld_0 QuinticField).
Proof.
  set (Hirr := proj1 (irreducible_Q_to_fp quintic_poly_Q quintic_x5m6x3_irreducible_Q)).
  pose proof (proj2 (irreducible_Q_to_fp quintic_poly_Q quintic_x5m6x3_irreducible_Q)) as Hlen.
  rewrite quintic_poly_Q_degree in Hlen.
  pose proof (kron_power_basis Q_field Qeq_dec quintic_poly_Q Hirr) as [Hbas Hblen].
  unfold QuinticField; fold Hirr.
  assert (Hpred : pred (fp_len Q_field Qeq_dec quintic_poly_Q) = 5%nat) by lia.
  rewrite Hpred in Hbas, Hblen.
  split; [exact Hbas | split; [exact Hblen |]].
  exact (kron_adjoins_root Q_field Qeq_dec quintic_poly_Q Hirr).
Qed.

(** ★★ COROLLARY: x^5 - 6x + 3 HAS NO ROOT IN ANY QUADRATIC TOWER OVER Q *)
Theorem quintic_x5m6x3_no_root_in_quad_tower :
  forall (K : Field) (iota : Q -> fld_car K), QuadTower K iota ->
  forall x : fld_car K,
    ~ fld_eq K (fp_eval_ext Q_field K iota quintic_poly_Q x) (fld_0 K).
Proof.
  intros K iota HT.
  apply (odd_degree_irreducible_no_root_in_quad_tower K iota HT quintic_poly_Q 2%nat 1%nat).
  - exact quintic_x5m6x3_irreducible_Q.
  - lia.
  - reflexivity.
Qed.


(* ===================================================================== *)
(*  PART IV: EXACT 3 CAUCHY-REAL ROOTS OF x^5 - 6x + 3 AND UNIVERSAL     *)
(*           240-PAIR (5-CYCLE, TRANSPOSITION) UNSOLVABILITY IN S5       *)
(* ===================================================================== *)

(* ---- Section 4A: Constructive Exact-3-Real-Root Theorem in CauchyReal ---- *)

Definition q5_eval (x : Q) : Q := x * x * x * x * x - 6 * x + 3.

#[local] Instance q5_eval_proper : Proper (Qeq ==> Qeq) q5_eval.
Proof. intros x y Hxy. unfold q5_eval. rewrite Hxy. reflexivity. Qed.

Lemma q5_eval_eq_poly : forall x : Q, q5_eval x == eval_poly quintic_poly_Q x.
Proof.
  intro x. unfold q5_eval, quintic_poly_Q, quintic_poly_Z, zp_to_Q. simpl. ring.
Qed.

Definition q5_slope4 (x y : Q) : Q :=
  y * y * y * y + y * y * y * x + y * y * x * x + y * x * x * x + x * x * x * x - 6.

Lemma q5_diff_factor : forall x y : Q,
  q5_eval y - q5_eval x == (y - x) * q5_slope4 x y.
Proof. intros x y. unfold q5_eval, q5_slope4. ring. Qed.

Lemma q5_slope4_sym_opp : forall u v : Q,
  q5_slope4 (- u) (- v) == q5_slope4 u v.
Proof. intros u v. unfold q5_slope4. ring. Qed.

Lemma Qmul_nonneg_le : forall a b c d : Q,
  0 <= a -> 0 <= b -> a <= c -> b <= d -> a * b <= c * d.
Proof. intros a b c d Ha Hb Hac Hbd. nra. Qed.

Lemma q5_slope4_ge_one_pos : forall x y : Q,
  (11#10) <= x -> (11#10) <= y -> 1 <= q5_slope4 x y.
Proof.
  intros x y Hx Hy.
  assert (Hx0 : 0 <= x) by lra.
  assert (Hy0 : 0 <= y) by lra.
  assert (Hc0 : 0 <= (11#10)) by lra.
  assert (Hc2 : 0 <= (121#100)) by lra.
  assert (Hx2 : (121#100) <= x * x)
    by (change (121#100) with ((11#10) * (11#10)); apply Qmul_nonneg_le; lra).
  assert (Hy2 : (121#100) <= y * y)
    by (change (121#100) with ((11#10) * (11#10)); apply Qmul_nonneg_le; lra).
  assert (Hxy : (121#100) <= y * x)
    by (change (121#100) with ((11#10) * (11#10)); apply Qmul_nonneg_le; lra).
  assert (Hy4 : (14641#10000) <= (y * y) * (y * y))
    by (change (14641#10000) with ((121#100) * (121#100)); apply Qmul_nonneg_le; lra).
  assert (Hy3x : (14641#10000) <= (y * y) * (y * x))
    by (change (14641#10000) with ((121#100) * (121#100)); apply Qmul_nonneg_le; lra).
  assert (Hy2x2 : (14641#10000) <= (y * y) * (x * x))
    by (change (14641#10000) with ((121#100) * (121#100)); apply Qmul_nonneg_le; lra).
  assert (Hyx3 : (14641#10000) <= (y * x) * (x * x))
    by (change (14641#10000) with ((121#100) * (121#100)); apply Qmul_nonneg_le; lra).
  assert (Hx4 : (14641#10000) <= (x * x) * (x * x))
    by (change (14641#10000) with ((121#100) * (121#100)); apply Qmul_nonneg_le; lra).
  assert (Heq : q5_slope4 x y ==
    (y * y) * (y * y) + (y * y) * (y * x) + (y * y) * (x * x) +
    (y * x) * (x * x) + (x * x) * (x * x) - 6) by (unfold q5_slope4; ring).
  lra.
Qed.

Lemma q5_slope4_ge_one_neg : forall x y : Q,
  x <= -(11#10) -> y <= -(11#10) -> 1 <= q5_slope4 x y.
Proof.
  intros x y Hx Hy.
  assert (Hpos : 1 <= q5_slope4 (- x) (- y)) by (apply q5_slope4_ge_one_pos; lra).
  pose proof (q5_slope4_sym_opp (- x) (- y)) as Hsym.
  assert (Heq : q5_slope4 (- - x) (- - y) == q5_slope4 x y)
    by (unfold q5_slope4; ring).
  lra.
Qed.

Lemma q5_slope4_le_neg_one_unit : forall x y : Q,
  0 <= x -> x <= 1 -> 0 <= y -> y <= 1 -> q5_slope4 x y <= -(1).
Proof.
  intros x y Hx0 Hx1 Hy0 Hy1.
  assert (Hx2_0 : 0 <= x * x) by nra.
  assert (Hy2_0 : 0 <= y * y) by nra.
  assert (Hyx_0 : 0 <= y * x) by nra.
  assert (Hx2_1 : x * x <= 1) by (change 1 with (1 * 1); apply Qmul_nonneg_le; lra).
  assert (Hy2_1 : y * y <= 1) by (change 1 with (1 * 1); apply Qmul_nonneg_le; lra).
  assert (Hyx_1 : y * x <= 1) by (change 1 with (1 * 1); apply Qmul_nonneg_le; lra).
  assert (Hy4 : (y * y) * (y * y) <= 1) by (change 1 with (1 * 1); apply Qmul_nonneg_le; lra).
  assert (Hy3x : (y * y) * (y * x) <= 1) by (change 1 with (1 * 1); apply Qmul_nonneg_le; lra).
  assert (Hy2x2 : (y * y) * (x * x) <= 1) by (change 1 with (1 * 1); apply Qmul_nonneg_le; lra).
  assert (Hyx3 : (y * x) * (x * x) <= 1) by (change 1 with (1 * 1); apply Qmul_nonneg_le; lra).
  assert (Hx4 : (x * x) * (x * x) <= 1) by (change 1 with (1 * 1); apply Qmul_nonneg_le; lra).
  assert (Heq : q5_slope4 x y ==
    (y * y) * (y * y) + (y * y) * (y * x) + (y * y) * (x * x) +
    (y * x) * (x * x) + (x * x) * (x * x) - 6) by (unfold q5_slope4; ring).
  lra.
Qed.

Lemma q5_inc_on_right : forall x y : Q,
  (11#10) <= x -> x <= y -> y - x <= q5_eval y - q5_eval x.
Proof.
  intros x y Hx Hxy.
  pose proof (q5_slope4_ge_one_pos x y Hx ltac:(lra)) as Hs.
  pose proof (q5_diff_factor x y) as Hd.
  assert (Hm : (y - x) * 1 <= (y - x) * q5_slope4 x y) by nra.
  lra.
Qed.

Lemma q5_inc_on_left : forall x y : Q,
  x <= y -> y <= -(11#10) -> y - x <= q5_eval y - q5_eval x.
Proof.
  intros x y Hxy Hy.
  pose proof (q5_slope4_ge_one_neg x y ltac:(lra) Hy) as Hs.
  pose proof (q5_diff_factor x y) as Hd.
  assert (Hm : (y - x) * 1 <= (y - x) * q5_slope4 x y) by nra.
  lra.
Qed.

Lemma q5_dec_on_unit : forall x y : Q,
  0 <= x -> x <= y -> y <= 1 -> q5_eval y - q5_eval x <= -(y - x).
Proof.
  intros x y Hx0 Hxy Hy1.
  pose proof (q5_slope4_le_neg_one_unit x y Hx0 ltac:(lra) ltac:(lra) Hy1) as Hs.
  pose proof (q5_diff_factor x y) as Hd.
  assert (Hm : (y - x) * q5_slope4 x y <= (y - x) * (-(1))) by nra.
  lra.
Qed.

Lemma q5_expansive_left : forall x y : Q,
  x <= -(11#10) -> y <= -(11#10) -> Qabs (x - y) <= Qabs (q5_eval x - q5_eval y).
Proof.
  intros x y Hx Hy.
  destruct (Qlt_le_dec x y) as [Hlt | Hge].
  - pose proof (q5_inc_on_left x y ltac:(lra) Hy) as Hinc.
    assert (H1 : Qabs (x - y) == y - x)
      by (rewrite <- Qabs_opp; assert (- (x - y) == y - x) as E by ring; qabs_rw E; apply Qabs_pos; lra).
    assert (H2 : Qabs (q5_eval x - q5_eval y) == q5_eval y - q5_eval x)
      by (rewrite <- Qabs_opp; assert (- (q5_eval x - q5_eval y) == q5_eval y - q5_eval x) as E by ring;
          qabs_rw E; apply Qabs_pos; lra).
    lra.
  - pose proof (q5_inc_on_left y x Hge Hx) as Hinc.
    rewrite Qabs_pos by lra.
    rewrite Qabs_pos by lra.
    lra.
Qed.

Lemma q5_expansive_unit : forall x y : Q,
  0 <= x -> x <= 1 -> 0 <= y -> y <= 1 -> Qabs (x - y) <= Qabs (q5_eval x - q5_eval y).
Proof.
  intros x y Hx0 Hx1 Hy0 Hy1.
  destruct (Qlt_le_dec x y) as [Hlt | Hge].
  - pose proof (q5_dec_on_unit x y Hx0 ltac:(lra) Hy1) as Hdec.
    assert (H1 : Qabs (x - y) == y - x)
      by (rewrite <- Qabs_opp; assert (- (x - y) == y - x) as E by ring; qabs_rw E; apply Qabs_pos; lra).
    rewrite (Qabs_pos (q5_eval x - q5_eval y)) by lra.
    lra.
  - pose proof (q5_dec_on_unit y x Hy0 Hge Hx1) as Hdec.
    rewrite (Qabs_pos (x - y)) by lra.
    assert (H2 : Qabs (q5_eval x - q5_eval y) == q5_eval y - q5_eval x)
      by (rewrite <- Qabs_opp; assert (- (q5_eval x - q5_eval y) == q5_eval y - q5_eval x) as E by ring;
          qabs_rw E; apply Qabs_pos; lra).
    lra.
Qed.

Lemma q5_expansive_right : forall x y : Q,
  (11#10) <= x -> (11#10) <= y -> Qabs (x - y) <= Qabs (q5_eval x - q5_eval y).
Proof.
  intros x y Hx Hy.
  destruct (Qlt_le_dec x y) as [Hlt | Hge].
  - pose proof (q5_inc_on_right x y Hx ltac:(lra)) as Hinc.
    assert (H1 : Qabs (x - y) == y - x)
      by (rewrite <- Qabs_opp; assert (- (x - y) == y - x) as E by ring; qabs_rw E; apply Qabs_pos; lra).
    assert (H2 : Qabs (q5_eval x - q5_eval y) == q5_eval y - q5_eval x)
      by (rewrite <- Qabs_opp; assert (- (q5_eval x - q5_eval y) == q5_eval y - q5_eval x) as E by ring;
          qabs_rw E; apply Qabs_pos; lra).
    lra.
  - pose proof (q5_inc_on_right y x Hy Hge) as Hinc.
    rewrite Qabs_pos by lra.
    rewrite Qabs_pos by lra.
    lra.
Qed.

(* Lipschitz bound on [-M, M] for any M >= 0: |q5_eval y - q5_eval x| <= (5*M^4 + 6)*|y - x| *)
Lemma q5_lipschitz_box : forall M x y : Q,
  0 <= M -> Qabs x <= M -> Qabs y <= M ->
  Qabs (q5_eval y - q5_eval x) <= (5 * ((M * M) * (M * M)) + 6) * Qabs (y - x).
Proof.
  intros M x y HM Hx Hy.
  pose proof (Qabs_nonneg x) as Hax0.
  pose proof (Qabs_nonneg y) as Hay0.
  assert (HM2_0 : 0 <= M * M) by nra.
  assert (Hx2 : Qabs (x * x) <= M * M)
    by (rewrite Qabs_Qmult; apply Qmul_nonneg_le; lra).
  assert (Hy2 : Qabs (y * y) <= M * M)
    by (rewrite Qabs_Qmult; apply Qmul_nonneg_le; lra).
  assert (Hyx : Qabs (y * x) <= M * M)
    by (rewrite Qabs_Qmult; apply Qmul_nonneg_le; lra).
  pose proof (Qabs_nonneg (x * x)).
  pose proof (Qabs_nonneg (y * y)).
  pose proof (Qabs_nonneg (y * x)).
  assert (Hy4 : Qabs ((y * y) * (y * y)) <= (M * M) * (M * M))
    by (rewrite Qabs_Qmult; apply Qmul_nonneg_le; lra).
  assert (Hy3x : Qabs ((y * y) * (y * x)) <= (M * M) * (M * M))
    by (rewrite Qabs_Qmult; apply Qmul_nonneg_le; lra).
  assert (Hy2x2 : Qabs ((y * y) * (x * x)) <= (M * M) * (M * M))
    by (rewrite Qabs_Qmult; apply Qmul_nonneg_le; lra).
  assert (Hyx3 : Qabs ((y * x) * (x * x)) <= (M * M) * (M * M))
    by (rewrite Qabs_Qmult; apply Qmul_nonneg_le; lra).
  assert (Hx4 : Qabs ((x * x) * (x * x)) <= (M * M) * (M * M))
    by (rewrite Qabs_Qmult; apply Qmul_nonneg_le; lra).
  assert (Hsl : Qabs (q5_slope4 x y) <= 5 * ((M * M) * (M * M)) + 6).
  { set (m1 := (y * y) * (y * y)) in *.
    set (m2 := (y * y) * (y * x)) in *.
    set (m3 := (y * y) * (x * x)) in *.
    set (m4 := (y * x) * (x * x)) in *.
    set (m5 := (x * x) * (x * x)) in *.
    assert (Heq : q5_slope4 x y == ((((m1 + m2) + m3) + m4) + m5) + (-(6)))
      by (unfold q5_slope4, m1, m2, m3, m4, m5; ring).
    qabs_rw Heq.
    pose proof (Qabs_triangle ((((m1 + m2) + m3) + m4) + m5) (-(6))) as T1.
    pose proof (Qabs_triangle (((m1 + m2) + m3) + m4) m5) as T2.
    pose proof (Qabs_triangle ((m1 + m2) + m3) m4) as T3.
    pose proof (Qabs_triangle (m1 + m2) m3) as T4.
    pose proof (Qabs_triangle m1 m2) as T5.
    assert (H6 : Qabs (-(6)) == 6) by (rewrite Qabs_opp, Qabs_pos; lra).
    lra. }
  qabs_rw (q5_diff_factor x y).
  rewrite Qabs_Qmult.
  pose proof (Qabs_nonneg (y - x)).
  pose proof (Qabs_nonneg (q5_slope4 x y)).
  nra.
Qed.

Lemma q5_lipschitz_box3 : forall x y : Q,
  -(3) <= x -> x <= 3 -> -(3) <= y -> y <= 3 ->
  Qabs (q5_eval y - q5_eval x) <= 411 * Qabs (y - x).
Proof.
  intros x y Hx1 Hx2 Hy1 Hy2.
  assert (Hax : Qabs x <= 3) by (apply Qabs_Qle_condition; lra).
  assert (Hay : Qabs y <= 3) by (apply Qabs_Qle_condition; lra).
  pose proof (q5_lipschitz_box 3 x y ltac:(lra) Hax Hay) as HL.
  lra.
Qed.

(* Endpoint evaluations on the 3 isolating boxes *)
Lemma q5_at_neg2 : q5_eval (-(2)) == -(17).
Proof. unfold q5_eval; ring. Qed.

Lemma q5_at_neg3_2 : q5_eval (-(3#2)) == (141#32).
Proof. unfold q5_eval; ring. Qed.

Lemma q5_at_2_5 : q5_eval (2#5) == (1907#3125).
Proof. unfold q5_eval; ring. Qed.

Lemma q5_at_3_5 : q5_eval (3#5) == -(1632#3125).
Proof. unfold q5_eval; ring. Qed.

Lemma q5_at_6_5 : q5_eval (6#5) == -(5349#3125).
Proof. unfold q5_eval; ring. Qed.

Lemma q5_at_3_2 : q5_eval (3#2) == (51#32).
Proof. unfold q5_eval; ring. Qed.

Definition in_box (a b x : Q) : Prop := a <= x /\ x <= b.

Definition in_root_boxes (x : Q) : Prop :=
  in_box (-(2)) (-(3#2)) x \/
  in_box (2#5) (3#5) x \/
  in_box (6#5) (3#2) x.

Lemma pow5_le_11_10 : forall u : Q,
  0 <= u -> u <= (11#10) -> u * u * u * u * u <= (161051#100000).
Proof.
  intros u Hu0 Hu1.
  assert (Hu2_0 : 0 <= u * u) by nra.
  assert (Hu2 : u * u <= (121#100))
    by (change (121#100) with ((11#10) * (11#10)); apply Qmul_nonneg_le; lra).
  assert (Hu4_0 : 0 <= (u * u) * (u * u)) by nra.
  assert (Hu4 : (u * u) * (u * u) <= (14641#10000))
    by (change (14641#10000) with ((121#100) * (121#100)); apply Qmul_nonneg_le; lra).
  assert (Hu5 : u * ((u * u) * (u * u)) <= (161051#100000))
    by (change (161051#100000) with ((11#10) * (14641#10000)); apply Qmul_nonneg_le; lra).
  assert (Heq : u * u * u * u * u == u * ((u * u) * (u * u))) by ring.
  lra.
Qed.

(** Uniform nonvanishing barrier |f(x)| >= 1/2 outside I1 U I2 U I3 *)
Lemma q5_outside_boxes_ge_half : forall x : Q,
  ~ in_root_boxes x -> (1#2) <= Qabs (q5_eval x).
Proof.
  intros x Hout.
  assert (Hge_pos : forall v : Q, (1#2) <= v -> (1#2) <= Qabs v)
    by (intros v Hv; rewrite Qabs_pos by lra; lra).
  assert (Hge_neg : forall v : Q, v <= -(1#2) -> (1#2) <= Qabs v)
    by (intros v Hv; rewrite <- Qabs_opp, Qabs_pos by lra; lra).
  destruct (Qlt_le_dec x (-(2))) as [Hlt_n2 | Hge_n2].
  - (* x < -2: f(x) <= f(-2) = -17 *)
    pose proof (q5_inc_on_left x (-(2)) ltac:(lra) ltac:(lra)) as Hinc.
    pose proof q5_at_neg2. apply Hge_neg; lra.
  - destruct (Qlt_le_dec (-(3#2)) x) as [Hgt_n32 | Hle_n32].
    + (* x > -3/2 *)
      destruct (Qlt_le_dec x (-(11#10))) as [Hlt_n11 | Hge_n11].
      * (* -3/2 < x < -11/10: f(x) >= f(-3/2) = 141/32 *)
        pose proof (q5_inc_on_left (-(3#2)) x ltac:(lra) ltac:(lra)) as Hinc.
        pose proof q5_at_neg3_2. apply Hge_pos; lra.
      * destruct (Qlt_le_dec x 0) as [Hlt_0 | Hge_0].
        -- (* -11/10 <= x < 0: x^5 >= -(11/10)^5, -6x + 3 >= 3 *)
           pose proof (pow5_le_11_10 (- x) ltac:(lra) ltac:(lra)) as Hp5.
           assert (Heq5 : x * x * x * x * x == - ((- x) * (- x) * (- x) * (- x) * (- x))) by ring.
           unfold q5_eval. apply Hge_pos; lra.
        -- destruct (Qlt_le_dec x (2#5)) as [Hlt_25 | Hge_25].
           ++ (* 0 <= x < 2/5: f(x) >= f(2/5) = 1907/3125 *)
              pose proof (q5_dec_on_unit x (2#5) Hge_0 ltac:(lra) ltac:(lra)) as Hdec.
              pose proof q5_at_2_5. apply Hge_pos; lra.
           ++ destruct (Qlt_le_dec (3#5) x) as [Hgt_35 | Hle_35].
              ** destruct (Qlt_le_dec x 1) as [Hlt_1 | Hge_1].
                 --- (* 3/5 < x < 1: f(x) <= f(3/5) = -1632/3125 *)
                     pose proof (q5_dec_on_unit (3#5) x ltac:(lra) ltac:(lra) ltac:(lra)) as Hdec.
                     pose proof q5_at_3_5. apply Hge_neg; lra.
                 --- destruct (Qlt_le_dec x (11#10)) as [Hlt_11 | Hge_11].
                     +++ (* 1 <= x < 11/10: x^5 <= (11/10)^5, -6x + 3 <= -3 *)
                         pose proof (pow5_le_11_10 x ltac:(lra) ltac:(lra)) as Hp5.
                         unfold q5_eval. apply Hge_neg; lra.
                     +++ destruct (Qlt_le_dec x (6#5)) as [Hlt_65 | Hge_65].
                         *** (* 11/10 <= x < 6/5: f(x) <= f(6/5) = -5349/3125 *)
                             pose proof (q5_inc_on_right x (6#5) Hge_11 ltac:(lra)) as Hinc.
                             pose proof q5_at_6_5. apply Hge_neg; lra.
                         *** destruct (Qlt_le_dec (3#2) x) as [Hgt_32 | Hle_32].
                             ---- (* x > 3/2: f(x) >= f(3/2) = 51/32 *)
                                  pose proof (q5_inc_on_right (3#2) x ltac:(lra) ltac:(lra)) as Hinc.
                                  pose proof q5_at_3_2. apply Hge_pos; lra.
                             ---- exfalso; apply Hout; right; right; split; lra.
              ** exfalso; apply Hout; right; left; split; lra.
    + exfalso; apply Hout; left; split; lra.
Qed.

Lemma in_root_boxes_dec : forall x : Q,
  {in_box (-(2)) (-(3#2)) x} + {in_box (2#5) (3#5) x} + {in_box (6#5) (3#2) x} +
  {~ in_root_boxes x}.
Proof.
  intro x.
  destruct (Qlt_le_dec x (-(2))) as [?|?].
  - right; intros [[? ?] | [[? ?] | [? ?]]]; lra.
  - destruct (Qlt_le_dec (-(3#2)) x) as [?|?].
    + destruct (Qlt_le_dec x (2#5)) as [?|?].
      * right; intros [[? ?] | [[? ?] | [? ?]]]; lra.
      * destruct (Qlt_le_dec (3#5) x) as [?|?].
        -- destruct (Qlt_le_dec x (6#5)) as [?|?].
           ++ right; intros [[? ?] | [[? ?] | [? ?]]]; lra.
           ++ destruct (Qlt_le_dec (3#2) x) as [?|?].
              ** right; intros [[? ?] | [[? ?] | [? ?]]]; lra.
              ** left; right; unfold in_box; lra.
        -- left; left; right; unfold in_box; lra.
    + left; left; left; unfold in_box; lra.
Qed.

(* Constructive bisection engine for any Lipschitz function f with f(a) <= 0 <= f(b) *)
Definition q_nonpos (y : Q) : bool := Z.leb (Qnum y) 0%Z.

Lemma q_nonpos_iff : forall y : Q, q_nonpos y = true <-> y <= 0.
Proof.
  intro y. unfold q_nonpos, Qle. simpl.
  rewrite Z.leb_le. lia.
Qed.

Fixpoint bisect_iv (f : Q -> Q) (a b : Q) (n : nat) : Q * Q :=
  match n with
  | 0%nat => (a, b)
  | S k =>
      let '(l, r) := bisect_iv f a b k in
      let m := (l + r) * (1#2) in
      if q_nonpos (f m) then (m, r) else (l, m)
  end.

Fixpoint qpow_half (n : nat) : Q :=
  match n with
  | 0%nat => 1
  | S k => (1#2) * qpow_half k
  end.

Lemma qpow_half_pos : forall n : nat, 0 < qpow_half n.
Proof. induction n as [|k IH]; simpl; lra. Qed.

Fixpoint qnat1 (n : nat) : Q :=
  match n with
  | 0%nat => 1
  | S k => qnat1 k + 1
  end.

Lemma qpow_half_small : forall eps : Q, 0 < eps ->
  exists N : nat, qpow_half N < eps.
Proof.
  intros eps Heps.
  assert (Hge1 : forall n : nat, 1 <= qnat1 n)
    by (induction n as [|k IH]; simpl; lra).
  assert (Hinv : forall n : nat, qpow_half n * qnat1 n <= 1).
  { induction n as [|k IH]; simpl; [lra |].
    pose proof (qpow_half_pos k); pose proof (Hge1 k); nra. }
  assert (Hgt : forall n : nat, inject_Z (Z.of_nat n) < qnat1 n).
  { induction n as [|k IH]; [unfold inject_Z; simpl; lra |].
    rewrite Nat2Z.inj_succ, <- Z.add_1_r, inject_Z_plus.
    change (inject_Z 1) with 1. simpl qnat1; lra. }
  destruct eps as [num den].
  unfold Qlt in Heps; simpl in Heps.
  set (N := Z.to_nat (Z.pos den)).
  exists N.
  pose proof (Hinv N) as HN.
  pose proof (qpow_half_pos N) as Hp.
  pose proof (Hgt N) as Hden.
  assert (HN_eq : Z.of_nat N = Z.pos den) by (unfold N; lia).
  rewrite HN_eq in Hden.
  assert (Heps_den : 1 <= (num # den) * inject_Z (Z.pos den))
    by (unfold inject_Z, Qle, Qmult; simpl; nia).
  assert (Hpos_den : 0 < inject_Z (Z.pos den)) by (unfold inject_Z, Qlt; simpl; lia).
  nra.
Qed.

Lemma bisect_iv_inv : forall (f : Q -> Q) (a b : Q) (n : nat),
  a <= b -> f a <= 0 -> 0 <= f b ->
  let '(l, r) := bisect_iv f a b n in
  a <= l /\ r <= b /\ l <= r /\
  r - l == (b - a) * qpow_half n /\
  f l <= 0 /\ 0 <= f r.
Proof.
  intros f a b n Hab Hfa Hfb.
  induction n as [|k IH].
  - cbn; repeat split; lra.
  - cbn [bisect_iv]; destruct (bisect_iv f a b k) as [l r]; cbv beta iota zeta in *.
    destruct IH as [Hal [Hrb [Hlr [Hwid [Hfl Hfr]]]]].
    destruct (q_nonpos (f ((l + r) * (1#2)))) eqn:Hqm; cbv beta iota zeta.
    + apply q_nonpos_iff in Hqm.
      split; [lra | split; [exact Hrb | split; [lra | split; [| split; [exact Hqm | exact Hfr]]]]].
      cbn [qpow_half]; transitivity ((r - l) * (1#2)); [ring | rewrite Hwid; ring].
    + assert (Hfm_ge : 0 <= f ((l + r) * (1#2))).
      { destruct (Qlt_le_dec (f ((l + r) * (1#2))) 0) as [Hlt | Hge]; [| exact Hge].
        exfalso. assert (Hle : f ((l + r) * (1#2)) <= 0) by lra.
        apply q_nonpos_iff in Hle; rewrite Hle in Hqm; discriminate. }
      split; [exact Hal | split; [lra | split; [lra | split; [| split; [exact Hfl | exact Hfm_ge]]]]].
      cbn [qpow_half]; transitivity ((r - l) * (1#2)); [ring | rewrite Hwid; ring].
Qed.

Lemma bisect_iv_nested_step : forall (f : Q -> Q) (a b : Q) (n : nat),
  fst (bisect_iv f a b n) <= snd (bisect_iv f a b n) ->
  fst (bisect_iv f a b n) <= fst (bisect_iv f a b (S n)) /\
  snd (bisect_iv f a b (S n)) <= snd (bisect_iv f a b n).
Proof.
  intros f a b n Hlr. cbn [bisect_iv].
  destruct (bisect_iv f a b n) as [l r]; cbv zeta; cbn [fst snd] in *.
  destruct (q_nonpos (f ((l + r) * (1#2)))); cbn [fst snd]; lra.
Qed.

Lemma bisect_iv_nested : forall (f : Q -> Q) (a b : Q) (n d : nat),
  a <= b -> f a <= 0 -> 0 <= f b ->
  fst (bisect_iv f a b n) <= fst (bisect_iv f a b (n + d)) /\
  snd (bisect_iv f a b (n + d)) <= snd (bisect_iv f a b n).
Proof.
  intros f a b n d Hab Hfa Hfb.
  induction d as [|d IH].
  - rewrite Nat.add_0_r; split; lra.
  - rewrite Nat.add_succ_r.
    pose proof (bisect_iv_inv f a b (n + d) Hab Hfa Hfb) as Hinv.
    assert (Hlr : fst (bisect_iv f a b (n + d)) <= snd (bisect_iv f a b (n + d))).
    { destruct (bisect_iv f a b (n + d)); simpl; lra. }
    pose proof (bisect_iv_nested_step f a b (n + d) Hlr).
    lra.
Qed.

Definition bisect_seq (f : Q -> Q) (a b : Q) (n : nat) : Q :=
  fst (bisect_iv f a b n).

Lemma qdiv_lt_mul : forall x eps C : Q,
  0 < C -> x < eps / C -> C * x < eps.
Proof.
  intros x eps C HC H.
  assert (Hm : C * x < C * (eps / C)) by nra.
  assert (He : C * (eps / C) == eps) by (field; lra).
  lra.
Qed.

Lemma bisect_seq_is_cauchy : forall (f : Q -> Q) (a b : Q),
  a <= b -> f a <= 0 -> 0 <= f b ->
  is_cauchy (bisect_seq f a b).
Proof.
  intros f a b Hab Hfa Hfb eps Heps.
  destruct (qpow_half_small (eps / (b - a + 1)) ltac:(
    assert (0 < b - a + 1) by lra;
    apply Qlt_shift_div_l; lra)) as [N HN].
  assert (HN_mul : (b - a + 1) * qpow_half N < eps)
    by (apply qdiv_lt_mul; lra).
  exists N.
  intros m n Hm Hn.
  pose proof (qpow_half_pos N).
  assert (Hmono_pow : forall k d, qpow_half (k + d) <= qpow_half k).
  { clear; intros k d; induction d as [|d IH]; [rewrite Nat.add_0_r; lra |].
    rewrite Nat.add_succ_r; simpl; pose proof (qpow_half_pos (k + d)); lra. }
  destruct (Nat.le_ge_cases m n) as [Hmn | Hnm].
  - replace n with (m + (n - m))%nat by lia.
    pose proof (bisect_iv_nested f a b m (n - m) Hab Hfa Hfb) as [Hl Hr].
    pose proof (bisect_iv_inv f a b m Hab Hfa Hfb) as Hinv_m.
    pose proof (bisect_iv_inv f a b (m + (n - m)) Hab Hfa Hfb) as Hinv_n.
    unfold bisect_seq.
    destruct (bisect_iv f a b m) as [lm rm];
    destruct (bisect_iv f a b (m + (n - m))) as [ln rn];
    cbv beta iota zeta in Hinv_m, Hinv_n; cbn [fst snd] in *.
    destruct Hinv_m as [? [? [? [? [? ?]]]]];
    destruct Hinv_n as [? [? [? [? [? ?]]]]].
    assert (Hq : qpow_half m <= qpow_half N)
      by (replace m with (N + (m - N))%nat by lia; apply Hmono_pow).
    assert (Habs : Qabs (lm - ln) == ln - lm)
      by (rewrite <- Qabs_opp; assert (- (lm - ln) == ln - lm) as E by ring;
          qabs_rw E; apply Qabs_pos; lra).
    pose proof (qpow_half_pos m).
    nra.
  - replace m with (n + (m - n))%nat by lia.
    pose proof (bisect_iv_nested f a b n (m - n) Hab Hfa Hfb) as [Hl Hr].
    pose proof (bisect_iv_inv f a b n Hab Hfa Hfb) as Hinv_n.
    pose proof (bisect_iv_inv f a b (n + (m - n)) Hab Hfa Hfb) as Hinv_m.
    unfold bisect_seq.
    destruct (bisect_iv f a b n) as [ln rn];
    destruct (bisect_iv f a b (n + (m - n))) as [lm rm];
    cbv beta iota zeta in Hinv_n, Hinv_m; cbn [fst snd] in *.
    destruct Hinv_n as [? [? [? [? [? ?]]]]];
    destruct Hinv_m as [? [? [? [? [? ?]]]]].
    assert (Hq : qpow_half n <= qpow_half N)
      by (replace n with (N + (n - N))%nat by lia; apply Hmono_pow).
    rewrite (Qabs_pos (lm - ln)) by lra.
    pose proof (qpow_half_pos n).
    nra.
Qed.

Lemma bisect_seq_root_limit : forall (f : Q -> Q) (a b L : Q),
  a <= b -> f a <= 0 -> 0 <= f b -> 0 < L ->
  (forall x y : Q, a <= x -> x <= b -> a <= y -> y <= b ->
     Qabs (f y - f x) <= L * Qabs (y - x)) ->
  forall eps : Q, 0 < eps ->
    exists N : nat, forall n : nat,
      (N <= n)%nat -> Qabs (f (bisect_seq f a b n)) < eps.
Proof.
  intros f a b L Hab Hfa Hfb HL Hlip eps Heps.
  assert (Hden_pos : 0 < L * (b - a + 1)) by nra.
  destruct (qpow_half_small (eps / (L * (b - a + 1))) ltac:(
    apply Qlt_shift_div_l; lra)) as [N HN].
  apply (qdiv_lt_mul _ _ _ Hden_pos) in HN.
  exists N. intros n Hn.
  pose proof (bisect_iv_inv f a b n Hab Hfa Hfb) as Hinv.
  unfold bisect_seq.
  destruct (bisect_iv f a b n) as [ln rn];
  cbv beta iota zeta in Hinv; cbn [fst snd] in *.
  destruct Hinv as [Hal [Hrb [Hlr [Hwid [Hfl Hfr]]]]].
  pose proof (Hlip ln rn Hal ltac:(lra) ltac:(lra) Hrb) as Hlip_n.
  rewrite (Qabs_pos (f rn - f ln)) in Hlip_n by lra.
  rewrite (Qabs_pos (rn - ln)) in Hlip_n by lra.
  assert (Habs_fl : Qabs (f ln) == - f ln)
    by (rewrite <- Qabs_opp, Qabs_pos by lra; ring).
  assert (Hmono_pow : qpow_half n <= qpow_half N).
  { replace n with (N + (n - N))%nat by lia.
    clear; generalize (n - N)%nat as d; intro d; induction d as [|d IH];
      [rewrite Nat.add_0_r; lra | rewrite Nat.add_succ_r; simpl; pose proof (qpow_half_pos (N + d)); lra]. }
  pose proof (qpow_half_pos n).
  nra.
Qed.

(* Constructive Cauchy-real roots r1 in [-2,-3/2], r2 in [2/5,3/5], r3 in [6/5,3/2] *)

Definition quintic_r1 : CauchySeq :=
  mkCauchy (bisect_seq q5_eval (-(2)) (-(3#2)))
    (bisect_seq_is_cauchy q5_eval (-(2)) (-(3#2)) ltac:(lra)
      ltac:(pose proof q5_at_neg2; lra)
      ltac:(pose proof q5_at_neg3_2; lra)).

Definition q5_neg (x : Q) : Q := - q5_eval x.

Definition quintic_r2 : CauchySeq :=
  mkCauchy (bisect_seq q5_neg (2#5) (3#5))
    (bisect_seq_is_cauchy q5_neg (2#5) (3#5) ltac:(lra)
      ltac:(unfold q5_neg; pose proof q5_at_2_5; lra)
      ltac:(unfold q5_neg; pose proof q5_at_3_5; lra)).

Definition quintic_r3 : CauchySeq :=
  mkCauchy (bisect_seq q5_eval (6#5) (3#2))
    (bisect_seq_is_cauchy q5_eval (6#5) (3#2) ltac:(lra)
      ltac:(pose proof q5_at_6_5; lra)
      ltac:(pose proof q5_at_3_2; lra)).

Lemma quintic_r1_in_box : forall n : nat, in_box (-(2)) (-(3#2)) (cs_seq quintic_r1 n).
Proof.
  intro n. cbn [cs_seq quintic_r1]. unfold bisect_seq, in_box.
  pose proof (bisect_iv_inv q5_eval (-(2)) (-(3#2)) n ltac:(lra)
    ltac:(pose proof q5_at_neg2; lra) ltac:(pose proof q5_at_neg3_2; lra)) as H.
  destruct (bisect_iv q5_eval (-(2)) (-(3#2)) n);
  cbv beta iota zeta in H; cbn [fst snd].
  destruct H as [? [? [? _]]]; lra.
Qed.

Lemma quintic_r2_in_box : forall n : nat, in_box (2#5) (3#5) (cs_seq quintic_r2 n).
Proof.
  intro n. cbn [cs_seq quintic_r2]. unfold bisect_seq, in_box.
  pose proof (bisect_iv_inv q5_neg (2#5) (3#5) n ltac:(lra)
    ltac:(unfold q5_neg; pose proof q5_at_2_5; lra)
    ltac:(unfold q5_neg; pose proof q5_at_3_5; lra)) as H.
  destruct (bisect_iv q5_neg (2#5) (3#5) n);
  cbv beta iota zeta in H; cbn [fst snd].
  destruct H as [? [? [? _]]]; lra.
Qed.

Lemma quintic_r3_in_box : forall n : nat, in_box (6#5) (3#2) (cs_seq quintic_r3 n).
Proof.
  intro n. cbn [cs_seq quintic_r3]. unfold bisect_seq, in_box.
  pose proof (bisect_iv_inv q5_eval (6#5) (3#2) n ltac:(lra)
    ltac:(pose proof q5_at_6_5; lra) ltac:(pose proof q5_at_3_2; lra)) as H.
  destruct (bisect_iv q5_eval (6#5) (3#2) n);
  cbv beta iota zeta in H; cbn [fst snd].
  destruct H as [? [? [? _]]]; lra.
Qed.

(** Cauchy-real root predicate: lim_{n -> inf} f(z_n) = 0 *)
Definition is_quintic_real_root (z : CauchySeq) : Prop :=
  forall eps : Q, 0 < eps ->
    exists N : nat, forall n : nat,
      (N <= n)%nat -> Qabs (q5_eval (cs_seq z n)) < eps.

Lemma quintic_r1_is_root : is_quintic_real_root quintic_r1.
Proof.
  intros eps Heps. simpl.
  apply (bisect_seq_root_limit q5_eval (-(2)) (-(3#2)) 411 ltac:(lra)
    ltac:(pose proof q5_at_neg2; lra) ltac:(pose proof q5_at_neg3_2; lra) ltac:(lra)).
  - intros x y Hx1 Hx2 Hy1 Hy2. apply q5_lipschitz_box3; lra.
  - exact Heps.
Qed.

Lemma quintic_r2_is_root : is_quintic_real_root quintic_r2.
Proof.
  intros eps Heps. simpl.
  destruct (bisect_seq_root_limit q5_neg (2#5) (3#5) 411 ltac:(lra)
    ltac:(unfold q5_neg; pose proof q5_at_2_5; lra)
    ltac:(unfold q5_neg; pose proof q5_at_3_5; lra) ltac:(lra)
    ltac:(intros x y Hx1 Hx2 Hy1 Hy2; unfold q5_neg;
          assert (- q5_eval y - - q5_eval x == - (q5_eval y - q5_eval x)) as E by ring;
          qabs_rw E; rewrite Qabs_opp; apply q5_lipschitz_box3; lra)
    eps Heps) as [N HN].
  exists N. intros n Hn.
  pose proof (HN n Hn) as Hn'.
  unfold q5_neg in Hn'; rewrite Qabs_opp in Hn'; exact Hn'.
Qed.

Lemma quintic_r3_is_root : is_quintic_real_root quintic_r3.
Proof.
  intros eps Heps. simpl.
  apply (bisect_seq_root_limit q5_eval (6#5) (3#2) 411 ltac:(lra)
    ltac:(pose proof q5_at_6_5; lra) ltac:(pose proof q5_at_3_2; lra) ltac:(lra)).
  - intros x y Hx1 Hx2 Hy1 Hy2. apply q5_lipschitz_box3; lra.
  - exact Heps.
Qed.

Lemma quintic_r1_neq_r2 : ~ cauchy_equiv quintic_r1 quintic_r2.
Proof.
  intro Heq.
  destruct (Heq (1#2) ltac:(lra)) as [N HN].
  pose proof (HN N (Nat.le_refl N)) as Hdiff.
  pose proof (quintic_r1_in_box N) as [? ?].
  pose proof (quintic_r2_in_box N) as [? ?].
  apply Qabs_Qlt_condition in Hdiff. lra.
Qed.

Lemma quintic_r1_neq_r3 : ~ cauchy_equiv quintic_r1 quintic_r3.
Proof.
  intro Heq.
  destruct (Heq (1#2) ltac:(lra)) as [N HN].
  pose proof (HN N (Nat.le_refl N)) as Hdiff.
  pose proof (quintic_r1_in_box N) as [? ?].
  pose proof (quintic_r3_in_box N) as [? ?].
  apply Qabs_Qlt_condition in Hdiff. lra.
Qed.

Lemma quintic_r2_neq_r3 : ~ cauchy_equiv quintic_r2 quintic_r3.
Proof.
  intro Heq.
  destruct (Heq (1#2) ltac:(lra)) as [N HN].
  pose proof (HN N (Nat.le_refl N)) as Hdiff.
  pose proof (quintic_r2_in_box N) as [? ?].
  pose proof (quintic_r3_in_box N) as [? ?].
  apply Qabs_Qlt_condition in Hdiff. lra.
Qed.

Lemma is_quintic_real_root_from_bounded_equiv : forall z r : CauchySeq,
  (forall n : nat, -(2) <= cs_seq r n /\ cs_seq r n <= 2) ->
  is_quintic_real_root r ->
  cauchy_equiv z r ->
  is_quintic_real_root z.
Proof.
  intros z r Hrb Hr Hzr eps Heps.
  destruct (Hzr 1 ltac:(lra)) as [N0 HN0].
  destruct (Hzr (eps * (1#822)) ltac:(lra)) as [N1 HN1].
  destruct (Hr (eps * (1#2)) ltac:(lra)) as [N2 HN2].
  exists (Nat.max N0 (Nat.max N1 N2)).
  intros n Hn.
  pose proof (HN0 n ltac:(lia)) as Hd0.
  pose proof (HN1 n ltac:(lia)) as Hd1.
  pose proof (HN2 n ltac:(lia)) as Hrn.
  pose proof (Hrb n) as [Hr_lo Hr_hi].
  apply Qabs_Qlt_condition in Hd0.
  pose proof (q5_lipschitz_box3 (cs_seq r n) (cs_seq z n)
    ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra)) as Hlip.
  assert (Hsum : q5_eval (cs_seq z n) ==
    (q5_eval (cs_seq z n) - q5_eval (cs_seq r n)) + q5_eval (cs_seq r n)) by ring.
  qabs_rw Hsum.
  pose proof (Qabs_triangle (q5_eval (cs_seq z n) - q5_eval (cs_seq r n)) (q5_eval (cs_seq r n))).
  lra.
Qed.

(** ★★ CONSTRUCTIVE EXACT-3-REAL-ROOT THEOREM FOR x^5 - 6x + 3 (0 AXIOMS) *)
Theorem quintic_exact_three_real_roots :
  is_quintic_real_root quintic_r1 /\
  is_quintic_real_root quintic_r2 /\
  is_quintic_real_root quintic_r3 /\
  ~ cauchy_equiv quintic_r1 quintic_r2 /\
  ~ cauchy_equiv quintic_r1 quintic_r3 /\
  ~ cauchy_equiv quintic_r2 quintic_r3 /\
  (forall z : CauchySeq,
     is_quintic_real_root z <->
     (cauchy_equiv z quintic_r1 \/
      cauchy_equiv z quintic_r2 \/
      cauchy_equiv z quintic_r3)).
Proof.
  refine (conj quintic_r1_is_root
         (conj quintic_r2_is_root
         (conj quintic_r3_is_root
         (conj quintic_r1_neq_r2
         (conj quintic_r1_neq_r3
         (conj quintic_r2_neq_r3 _)))))).
  intro z; split.
  - (* Forward: every Cauchy-real root is constructively trapped in I1, I2, or I3 *)
    intro Hz.
    destruct (Hz (1#2) ltac:(lra)) as [N1 HN1].
    destruct (cs_cauchy z (1#2) ltac:(lra)) as [N2 HN2].
    set (N0 := Nat.max N1 N2).
    assert (Hin_all : forall n : nat, (N0 <= n)%nat -> in_root_boxes (cs_seq z n)).
    { intros n Hn.
      destruct (in_root_boxes_dec (cs_seq z n)) as [[[B1 | B2] | B3] | Hout].
      - left; exact B1.
      - right; left; exact B2.
      - right; right; exact B3.
      - exfalso.
        pose proof (q5_outside_boxes_ge_half (cs_seq z n) Hout) as Hge.
        pose proof (HN1 n ltac:(unfold N0 in Hn; lia)) as Hlt.
        lra. }
    destruct (in_root_boxes_dec (cs_seq z N0)) as [[[HB1 | HB2] | HB3] | Hout0].
    + (* Trapped in I1 = [-2, -3/2] => converges to quintic_r1 *)
      left. intros eps Heps.
      destruct (Hz (eps * (1#2)) ltac:(lra)) as [Nz HNz].
      destruct (quintic_r1_is_root (eps * (1#2)) ltac:(lra)) as [Nr HNr].
      exists (Nat.max N0 (Nat.max Nz Nr)).
      intros n Hn.
      assert (Hn0 : (N0 <= n)%nat) by lia.
      assert (Hzn_I1 : in_box (-(2)) (-(3#2)) (cs_seq z n)).
      { destruct (Hin_all n Hn0) as [B1 | [B2 | B3]]; [exact B1 | |].
        - pose proof (HN2 n N0 ltac:(unfold N0 in Hn0; lia) ltac:(unfold N0; lia)) as Hc.
          apply Qabs_Qlt_condition in Hc; destruct HB1, B2; lra.
        - pose proof (HN2 n N0 ltac:(unfold N0 in Hn0; lia) ltac:(unfold N0; lia)) as Hc.
          apply Qabs_Qlt_condition in Hc; destruct HB1, B3; lra. }
      pose proof (quintic_r1_in_box n) as Hrn_I1.
      destruct Hzn_I1 as [? ?]; destruct Hrn_I1 as [? ?].
      pose proof (q5_expansive_left (cs_seq z n) (cs_seq quintic_r1 n) ltac:(lra) ltac:(lra)) as Hexp.
      assert (Hsub : q5_eval (cs_seq z n) - q5_eval (cs_seq quintic_r1 n) ==
                     q5_eval (cs_seq z n) + (- q5_eval (cs_seq quintic_r1 n))) by ring.
      rewrite (Qabs_wd _ _ Hsub) in Hexp.
      pose proof (Qabs_triangle (q5_eval (cs_seq z n)) (- q5_eval (cs_seq quintic_r1 n))) as Htri.
      rewrite Qabs_opp in Htri.
      pose proof (HNz n ltac:(lia)).
      pose proof (HNr n ltac:(lia)).
      lra.
    + (* Trapped in I2 = [2/5, 3/5] => converges to quintic_r2 *)
      right; left. intros eps Heps.
      destruct (Hz (eps * (1#2)) ltac:(lra)) as [Nz HNz].
      destruct (quintic_r2_is_root (eps * (1#2)) ltac:(lra)) as [Nr HNr].
      exists (Nat.max N0 (Nat.max Nz Nr)).
      intros n Hn.
      assert (Hn0 : (N0 <= n)%nat) by lia.
      assert (Hzn_I2 : in_box (2#5) (3#5) (cs_seq z n)).
      { destruct (Hin_all n Hn0) as [B1 | [B2 | B3]]; [| exact B2 |].
        - pose proof (HN2 n N0 ltac:(unfold N0 in Hn0; lia) ltac:(unfold N0; lia)) as Hc.
          apply Qabs_Qlt_condition in Hc; destruct HB2, B1; lra.
        - pose proof (HN2 n N0 ltac:(unfold N0 in Hn0; lia) ltac:(unfold N0; lia)) as Hc.
          apply Qabs_Qlt_condition in Hc; destruct HB2, B3; lra. }
      pose proof (quintic_r2_in_box n) as Hrn_I2.
      destruct Hzn_I2 as [? ?]; destruct Hrn_I2 as [? ?].
      pose proof (q5_expansive_unit (cs_seq z n) (cs_seq quintic_r2 n)
        ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra)) as Hexp.
      assert (Hsub : q5_eval (cs_seq z n) - q5_eval (cs_seq quintic_r2 n) ==
                     q5_eval (cs_seq z n) + (- q5_eval (cs_seq quintic_r2 n))) by ring.
      rewrite (Qabs_wd _ _ Hsub) in Hexp.
      pose proof (Qabs_triangle (q5_eval (cs_seq z n)) (- q5_eval (cs_seq quintic_r2 n))) as Htri.
      rewrite Qabs_opp in Htri.
      pose proof (HNz n ltac:(lia)).
      pose proof (HNr n ltac:(lia)).
      lra.
    + (* Trapped in I3 = [6/5, 3/2] => converges to quintic_r3 *)
      right; right. intros eps Heps.
      destruct (Hz (eps * (1#2)) ltac:(lra)) as [Nz HNz].
      destruct (quintic_r3_is_root (eps * (1#2)) ltac:(lra)) as [Nr HNr].
      exists (Nat.max N0 (Nat.max Nz Nr)).
      intros n Hn.
      assert (Hn0 : (N0 <= n)%nat) by lia.
      assert (Hzn_I3 : in_box (6#5) (3#2) (cs_seq z n)).
      { destruct (Hin_all n Hn0) as [B1 | [B2 | B3]]; [| | exact B3].
        - pose proof (HN2 n N0 ltac:(unfold N0 in Hn0; lia) ltac:(unfold N0; lia)) as Hc.
          apply Qabs_Qlt_condition in Hc; destruct HB3, B1; lra.
        - pose proof (HN2 n N0 ltac:(unfold N0 in Hn0; lia) ltac:(unfold N0; lia)) as Hc.
          apply Qabs_Qlt_condition in Hc; destruct HB3, B2; lra. }
      pose proof (quintic_r3_in_box n) as Hrn_I3.
      destruct Hzn_I3 as [? ?]; destruct Hrn_I3 as [? ?].
      pose proof (q5_expansive_right (cs_seq z n) (cs_seq quintic_r3 n) ltac:(lra) ltac:(lra)) as Hexp.
      assert (Hsub : q5_eval (cs_seq z n) - q5_eval (cs_seq quintic_r3 n) ==
                     q5_eval (cs_seq z n) + (- q5_eval (cs_seq quintic_r3 n))) by ring.
      rewrite (Qabs_wd _ _ Hsub) in Hexp.
      pose proof (Qabs_triangle (q5_eval (cs_seq z n)) (- q5_eval (cs_seq quintic_r3 n))) as Htri.
      rewrite Qabs_opp in Htri.
      pose proof (HNz n ltac:(lia)).
      pose proof (HNr n ltac:(lia)).
      lra.
    + exfalso. apply Hout0, (Hin_all N0 (Nat.le_refl N0)).
  - (* Reverse: any CauchySeq equivalent to r1, r2, or r3 is a Cauchy-real root *)
    intros [Hr1 | [Hr2 | Hr3]].
    + apply (is_quintic_real_root_from_bounded_equiv z quintic_r1);
        [intro n; destruct (quintic_r1_in_box n); lra | exact quintic_r1_is_root | exact Hr1].
    + apply (is_quintic_real_root_from_bounded_equiv z quintic_r2);
        [intro n; destruct (quintic_r2_in_box n); lra | exact quintic_r2_is_root | exact Hr2].
    + apply (is_quintic_real_root_from_bounded_equiv z quintic_r3);
        [intro n; destruct (quintic_r3_in_box n); lra | exact quintic_r3_is_root | exact Hr3].
Qed.

(** Corollary: x^5 - 6x + 3 cannot have 4 pairwise-distinct Cauchy-real roots *)
Corollary quintic_no_four_distinct_real_roots :
  forall z1 z2 z3 z4 : CauchySeq,
    is_quintic_real_root z1 ->
    is_quintic_real_root z2 ->
    is_quintic_real_root z3 ->
    is_quintic_real_root z4 ->
    cauchy_equiv z1 z2 \/ cauchy_equiv z1 z3 \/ cauchy_equiv z1 z4 \/
    cauchy_equiv z2 z3 \/ cauchy_equiv z2 z4 \/ cauchy_equiv z3 z4.
Proof.
  intros z1 z2 z3 z4 H1 H2 H3 H4.
  pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 quintic_exact_three_real_roots)))))) as Hcls.
  destruct (proj1 (Hcls z1) H1) as [E1 | [E1 | E1]];
  destruct (proj1 (Hcls z2) H2) as [E2 | [E2 | E2]];
  destruct (proj1 (Hcls z3) H3) as [E3 | [E3 | E3]];
  destruct (proj1 (Hcls z4) H4) as [E4 | [E4 | E4]];
  try (left; exact (cauchy_equiv_trans _ _ _ E1 (cauchy_equiv_sym _ _ E2)));
  try (right; left; exact (cauchy_equiv_trans _ _ _ E1 (cauchy_equiv_sym _ _ E3)));
  try (right; right; left; exact (cauchy_equiv_trans _ _ _ E1 (cauchy_equiv_sym _ _ E4)));
  try (right; right; right; left; exact (cauchy_equiv_trans _ _ _ E2 (cauchy_equiv_sym _ _ E3)));
  try (right; right; right; right; left; exact (cauchy_equiv_trans _ _ _ E2 (cauchy_equiv_sym _ _ E4)));
  try (right; right; right; right; right; exact (cauchy_equiv_trans _ _ _ E3 (cauchy_equiv_sym _ _ E4))).
Qed.

(* ---- Section 4B: Universal 240-Pair (5-Cycle, Transposition) Unsolvability in S5 ---- *)

Section S5UniversalCycleTransposition.

  (* Cycle-shape classifiers on Perm5 *)
  Definition moved_pts (p : Perm5) : list Pt5 :=
    filter (fun i => negb (eqF (ap p i) i)) allF.

  Definition moved_count (p : Perm5) : nat := length (moved_pts p).

  Definition is_transposition (p : Perm5) : bool :=
    isperm p && Nat.eqb (moved_count p) 2.

  Definition is_5cycle (p : Perm5) : bool :=
    isperm p && Nat.eqb (moved_count p) 5 && Nat.eqb (moved_count (cmp p p)) 5.

  (* Semantic validation 1: explicit 2-point swap *)
  Definition swap_ap (i j k : Pt5) : Pt5 :=
    if eqF k i then j else if eqF k j then i else k.

  Definition swapP (i j : Pt5) : Perm5 :=
    mkP (swap_ap i j f0) (swap_ap i j f1) (swap_ap i j f2)
        (swap_ap i j f3) (swap_ap i j f4).

  Definition has_swap_witness_b (p : Perm5) : bool :=
    existsb (fun i => existsb (fun j => negb (eqF i j) && eqP p (swapP i j)) allF) allF.

  Lemma is_transposition_eq_swap_b :
    forallb (fun p => Bool.eqb (is_transposition p) (has_swap_witness_b p)) allP = true.
  Proof. vm_compute. reflexivity. Qed.

  Theorem is_transposition_iff_swap : forall p : Perm5,
    is_transposition p = true <->
    exists i j : Pt5, i <> j /\ p = swapP i j.
  Proof.
    intro p.
    pose proof (proj1 (forallb_forall _ _) is_transposition_eq_swap_b p (In_allP p)) as Hb.
    apply Bool.eqb_prop in Hb. rewrite Hb.
    unfold has_swap_witness_b.
    split.
    - intro H.
      apply existsb_exists in H; destruct H as [i [_ H]].
      apply existsb_exists in H; destruct H as [j [_ H]].
      apply andb_true_iff in H; destruct H as [Hne Heq].
      exists i, j; split.
      + intro E; subst j; rewrite eqF_refl in Hne; discriminate.
      + exact (eqP_true _ _ Heq).
    - intros [i [j [Hne ->]]].
      apply existsb_exists; exists i; split; [apply In_allF |].
      apply existsb_exists; exists j; split; [apply In_allF |].
      apply andb_true_iff; split.
      + destruct (eqF i j) eqn:E; [exfalso; apply Hne, eqF_true, E | reflexivity].
      + apply eqP_refl.
  Qed.

  (* Semantic validation 2: single 5-element orbit (f0, p(f0), p^2(f0), p^3(f0), p^4(f0)) *)
  Fixpoint nodup_pt5 (l : list Pt5) : bool :=
    match l with
    | [] => true
    | x :: r => negb (existsb (eqF x) r) && nodup_pt5 r
    end.

  Lemma nodup_pt5_NoDup : forall l : list Pt5, nodup_pt5 l = true -> NoDup l.
  Proof.
    induction l as [|x r IH]; intro H; [constructor |].
    simpl in H; apply andb_true_iff in H; destruct H as [H1 H2].
    constructor; [| exact (IH H2)].
    intro Hin; apply negb_true_iff in H1.
    assert (E : existsb (eqF x) r = true)
      by (apply existsb_exists; exists x; split; [exact Hin | apply eqF_refl]).
    rewrite E in H1; discriminate.
  Qed.

  Definition orbit5_of_f0 (p : Perm5) : list Pt5 :=
    let x1 := ap p f0 in
    let x2 := ap p x1 in
    let x3 := ap p x2 in
    let x4 := ap p x3 in
    [f0; x1; x2; x3; x4].

  Definition single_5orbit_b (p : Perm5) : bool :=
    isperm p && nodup_pt5 (orbit5_of_f0 p) &&
    eqF (ap p (ap p (ap p (ap p (ap p f0))))) f0.

  Lemma is_5cycle_eq_single_5orbit_b :
    forallb (fun p => Bool.eqb (is_5cycle p) (single_5orbit_b p)) allP = true.
  Proof. vm_compute. reflexivity. Qed.

  Theorem is_5cycle_iff_single_orbit : forall p : Perm5,
    is_5cycle p = true <->
    (isperm p = true /\ NoDup (orbit5_of_f0 p) /\
     ap p (ap p (ap p (ap p (ap p f0)))) = f0).
  Proof.
    intro p.
    pose proof (proj1 (forallb_forall _ _) is_5cycle_eq_single_5orbit_b p (In_allP p)) as Hb.
    apply Bool.eqb_prop in Hb. rewrite Hb.
    unfold single_5orbit_b.
    split.
    - intro H.
      apply andb_true_iff in H; destruct H as [H H5].
      apply andb_true_iff in H; destruct H as [Hp Hnd].
      split; [exact Hp | split; [exact (nodup_pt5_NoDup _ Hnd) | exact (eqF_true _ _ H5)]].
    - intros [Hp [Hnd H5]].
      apply andb_true_iff; split; [apply andb_true_iff; split; [exact Hp |] |].
      + clear -Hnd. generalize (orbit5_of_f0 p) Hnd; clear; intros l H.
        induction H as [|x r Hnin Hnd IH]; [reflexivity |].
        simpl; apply andb_true_iff; split; [| exact IH].
        destruct (existsb (eqF x) r) eqn:E; [| reflexivity].
        exfalso; apply existsb_exists in E; destruct E as [y [Hy Hxy]].
        apply eqF_true in Hxy; subst y; contradiction.
      + subst; rewrite H5, eqF_refl; reflexivity.
  Qed.

  (* Exact counts in S5: 10 transpositions and 24 five-cycles *)
  Definition all_transpositions_S5 : list Perm5 :=
    filter is_transposition (okl isperm).

  Definition all_5cycles_S5 : list Perm5 :=
    filter is_5cycle (okl isperm).

  Theorem transpositions_count_10 :
    NoDup all_transpositions_S5 /\ length all_transpositions_S5 = 10%nat.
  Proof.
    split; [apply nodup_b_NoDup; vm_compute; reflexivity | vm_compute; reflexivity].
  Qed.

  Theorem five_cycles_count_24 :
    NoDup all_5cycles_S5 /\ length all_5cycles_S5 = 24%nat.
  Proof.
    split; [apply nodup_b_NoDup; vm_compute; reflexivity | vm_compute; reflexivity].
  Qed.

  (* Canonical 5-cycle (0 1 2 3 4), explicit conjugator, and frontier BFS *)
  Definition c_std : Perm5 := mkP f1 f2 f3 f4 f0.

  Definition conj_of_5cycle (c : Perm5) : Perm5 :=
    let x1 := ap c f0 in
    let x2 := ap c x1 in
    let x3 := ap c x2 in
    let x4 := ap c x3 in
    mkP f0 x1 x2 x3 x4.

  Lemma all_5cycles_conjugate_to_c_std :
    forallb (fun c =>
      let g := conj_of_5cycle c in
      isperm g && eqP (cmp g (cmp c_std (invP g))) c) all_5cycles_S5 = true.
  Proof. vm_compute. reflexivity. Qed.

  Lemma conj_inv_preserves_transposition :
    forallb (fun g =>
      forallb (fun t => is_transposition (cmp (invP g) (cmp t g)))
              all_transpositions_S5)
            (okl isperm) = true.
  Proof. vm_compute. reflexivity. Qed.

  Definition push_vis (p : Perm5) (st : list Perm5 * list Perm5) : list Perm5 * list Perm5 :=
    if existsb (eqP p) (fst st) then st else (p :: fst st, p :: snd st).

  Fixpoint expand_fr (c ci t : Perm5) (fr : list Perm5) (st : list Perm5 * list Perm5)
    : list Perm5 * list Perm5 :=
    match fr with
    | [] => st
    | q :: rest =>
        let st1 := expand_fr c ci t rest st in
        push_vis (cmp c q) (push_vis (cmp ci q) (push_vis (cmp t q) st1))
    end.

  Fixpoint bfs_ct (c ci t : Perm5) (n : nat) (st : list Perm5 * list Perm5) : list Perm5 :=
    match n with
    | 0%nat => fst st
    | S k =>
        match snd st with
        | [] => fst st
        | fr => bfs_ct c ci t k (expand_fr c ci t fr (fst st, []))
        end
    end.

  Definition c_std_generates_with_b (t : Perm5) : bool :=
    let g := bfs_ct c_std (invP c_std) t 12 ([idP], [idP]) in
    forallb (fun x => existsb (eqP x) g) (okl isperm).

  (** Computational certificate: c_std + any of the 10 transpositions generates S5 *)
  Lemma all_10_transpositions_with_c_std_generate_S5 :
    forallb c_std_generates_with_b all_transpositions_S5 = true.
  Proof. vm_compute. reflexivity. Qed.

  Lemma push_vis_forall : forall (P : Perm5 -> Prop) p st,
    P p -> Forall P (fst st) -> Forall P (snd st) ->
    Forall P (fst (push_vis p st)) /\ Forall P (snd (push_vis p st)).
  Proof.
    intros P p [vis nx] Hp Hvis Hnx; unfold push_vis; cbn [fst snd] in *.
    destruct (existsb (eqP p) vis); cbn [fst snd]; [split; assumption |].
    split; constructor; assumption.
  Qed.

  Lemma c_std_and_transposition_generate_S5 :
    forall (K : SubGrp S5) (t' : gT S5),
      is_transposition (proj1_sig t') = true ->
      mem S5 K (mkS c_std eq_refl) ->
      mem S5 K t' ->
      forall y : gT S5, mem S5 K y.
  Proof.
    intros K t' Ht' Hmc0 Hmt' y.
    set (tp := proj1_sig t').
    assert (Htp_in : In tp all_transpositions_S5).
    { unfold all_transpositions_S5; apply filter_In; split;
        [apply ok_in; exact (proj2_sig t') | exact Ht']. }
    pose proof (proj1 (forallb_forall _ _)
      all_10_transpositions_with_c_std_generate_S5 tp Htp_in) as Hgen.
    unfold c_std_generates_with_b in Hgen.
    set (inK := fun p : Perm5 => exists hp : isperm p = true, mem S5 K (exist _ p hp)).
    assert (HinK_c : forall q, inK q -> inK (cmp c_std q)).
    { intros q [hq Hmq].
      exists (ok_cmp isperm S5_cl c_std q eq_refl hq).
      assert (Heq_op : exist (fun r => isperm r = true) (cmp c_std q)
                         (ok_cmp isperm S5_cl c_std q eq_refl hq) =
                       gop S5 (mkS c_std eq_refl) (exist _ q hq))
        by (apply (PermT_ext isperm); reflexivity).
      rewrite Heq_op; apply (sub_op S5 K); [exact Hmc0 | exact Hmq]. }
    assert (HinK_ci : forall q, inK q -> inK (cmp (invP c_std) q)).
    { intros q [hq Hmq].
      assert (Hci : mem S5 K (ginv S5 (mkS c_std eq_refl)))
        by (apply (sub_inv S5 K); exact Hmc0).
      exists (ok_cmp isperm S5_cl (invP c_std) q eq_refl hq).
      assert (Heq_op : exist (fun r => isperm r = true) (cmp (invP c_std) q)
                         (ok_cmp isperm S5_cl (invP c_std) q eq_refl hq) =
                       gop S5 (ginv S5 (mkS c_std eq_refl)) (exist _ q hq))
        by (apply (PermT_ext isperm); reflexivity).
      rewrite Heq_op; apply (sub_op S5 K); [exact Hci | exact Hmq]. }
    assert (HinK_t : forall q, inK q -> inK (cmp tp q)).
    { intros q [hq Hmq].
      exists (ok_cmp isperm S5_cl tp q (proj2_sig t') hq).
      assert (Heq_op : exist (fun r => isperm r = true) (cmp tp q)
                         (ok_cmp isperm S5_cl tp q (proj2_sig t') hq) =
                       gop S5 t' (exist _ q hq))
        by (apply (PermT_ext isperm); reflexivity).
      rewrite Heq_op; apply (sub_op S5 K); [exact Hmt' | exact Hmq]. }
    assert (Hexp : forall fr st,
      Forall inK fr -> Forall inK (fst st) -> Forall inK (snd st) ->
      Forall inK (fst (expand_fr c_std (invP c_std) tp fr st)) /\
      Forall inK (snd (expand_fr c_std (invP c_std) tp fr st))).
    { induction fr as [|q rest IH]; intros st Hfr Hfst Hsnd; simpl; [split; assumption |].
      inversion Hfr as [|q0 r0 Hq Hrest]; subst q0 r0.
      destruct (IH st Hrest Hfst Hsnd) as [Hf1 Hs1].
      destruct (push_vis_forall inK (cmp tp q) _ (HinK_t q Hq) Hf1 Hs1) as [Hf2 Hs2].
      destruct (push_vis_forall inK (cmp (invP c_std) q) _ (HinK_ci q Hq) Hf2 Hs2) as [Hf3 Hs3].
      exact (push_vis_forall inK (cmp c_std q) _ (HinK_c q Hq) Hf3 Hs3). }
    assert (Hbfs : forall n st,
      Forall inK (fst st) -> Forall inK (snd st) ->
      Forall inK (bfs_ct c_std (invP c_std) tp n st)).
    { induction n as [|k IH]; intros [vis fr] Hfst Hsnd; cbn [bfs_ct fst snd] in *; [exact Hfst |].
      destruct fr as [|q rest]; [exact Hfst |].
      destruct (Hexp (q :: rest) (vis, []) Hsnd Hfst (Forall_nil _)) as [Hf' Hs'].
      exact (IH _ Hf' Hs'). }
    assert (Hid : Forall inK [idP]).
    { constructor; [| constructor]. exists eq_refl.
      assert (Heq_id : exist (fun r => isperm r = true) idP eq_refl = gid S5)
        by (apply (PermT_ext isperm); reflexivity).
      rewrite Heq_id; exact (sub_id S5 K). }
    pose proof (Hbfs 12%nat ([idP], [idP]) Hid Hid) as Hall_inK.
    pose proof (proj1 (forallb_forall _ _) Hgen (proj1_sig y)
      (ok_in isperm _ (proj2_sig y))) as Hy_ex.
    apply existsb_exists in Hy_ex; destruct Hy_ex as [z [Hz Heq_yz]].
    apply eqP_true in Heq_yz; subst z.
    pose proof (proj1 (Forall_forall inK _) Hall_inK (proj1_sig y) Hz) as [hy Hmy].
    assert (Hy_eq : exist (fun r => isperm r = true) (proj1_sig y) hy = y)
      by (apply (PermT_ext isperm); reflexivity).
    rewrite <- Hy_eq; exact Hmy.
  Qed.

  (** ★★ EVERY (5-CYCLE, TRANSPOSITION) PAIR (ALL 24 * 10 = 240 PAIRS) GENERATES ALL OF S5 *)
  Theorem every_5cycle_transposition_generates_S5 :
    forall (H : SubGrp S5) (c t : gT S5),
      is_5cycle (proj1_sig c) = true ->
      is_transposition (proj1_sig t) = true ->
      mem S5 H c ->
      mem S5 H t ->
      forall x : gT S5, mem S5 H x.
  Proof.
    intros H c t Hc5 Ht2 Hmc Hmt x.
    set (cp := proj1_sig c).
    set (tp := proj1_sig t).
    assert (Hcp_in : In cp all_5cycles_S5).
    { unfold all_5cycles_S5; apply filter_In; split;
        [apply ok_in; exact (proj2_sig c) | exact Hc5]. }
    assert (Htp_in : In tp all_transpositions_S5).
    { unfold all_transpositions_S5; apply filter_In; split;
        [apply ok_in; exact (proj2_sig t) | exact Ht2]. }
    pose proof (proj1 (forallb_forall _ _) all_5cycles_conjugate_to_c_std cp Hcp_in) as Hcg.
    cbv zeta in Hcg.
    apply andb_true_iff in Hcg; destruct Hcg as [Hg_perm Hg_conj].
    apply eqP_true in Hg_conj.
    set (gp := conj_of_5cycle cp) in *.
    set (g := mkS gp Hg_perm).
    (* Build conjugate subgroup K = g^-1 H g *)
    assert (Hginv_ginv : ginv S5 (ginv S5 g) = g).
    { symmetry; apply (inv_unique S5 (ginv S5 g) g (ginvl S5 g)). }
    assert (HK_id : mem S5 H (gop S5 g (gop S5 (gid S5) (ginv S5 g)))).
    { rewrite (gidl S5), (ginvr S5); exact (sub_id S5 H). }
    assert (HK_op : forall a b : gT S5,
      mem S5 H (gop S5 g (gop S5 a (ginv S5 g))) ->
      mem S5 H (gop S5 g (gop S5 b (ginv S5 g))) ->
      mem S5 H (gop S5 g (gop S5 (gop S5 a b) (ginv S5 g)))).
    { intros a b Ha Hb.
      assert (E : gop S5 g (gop S5 (gop S5 a b) (ginv S5 g)) =
                  gop S5 (gop S5 g (gop S5 a (ginv S5 g)))
                         (gop S5 g (gop S5 b (ginv S5 g)))).
      { rewrite !(gassoc S5).
        rewrite <- (gassoc S5 (gop S5 g a) (ginv S5 g) g),
                (ginvl S5 g), (gidr S5 (gop S5 g a)).
        reflexivity. }
      rewrite E; exact (sub_op S5 H _ _ Ha Hb). }
    assert (HK_inv : forall a : gT S5,
      mem S5 H (gop S5 g (gop S5 a (ginv S5 g))) ->
      mem S5 H (gop S5 g (gop S5 (ginv S5 a) (ginv S5 g)))).
    { intros a Ha.
      assert (E : gop S5 g (gop S5 (ginv S5 a) (ginv S5 g)) =
                  ginv S5 (gop S5 g (gop S5 a (ginv S5 g)))).
      { rewrite !(inv_op S5), Hginv_ginv, !(gassoc S5). reflexivity. }
      rewrite E; exact (sub_inv S5 H _ Ha). }
    set (K := ({|
      mem := fun y => mem S5 H (gop S5 g (gop S5 y (ginv S5 g)));
      sub_id := HK_id;
      sub_op := HK_op;
      sub_inv := HK_inv
    |} : SubGrp S5)).
    (* c_std lies in K *)
    assert (Hc0_K : mem S5 K (mkS c_std eq_refl)).
    { cbn [mem K].
      assert (Ec : gop S5 g (gop S5 (mkS c_std eq_refl) (ginv S5 g)) = c)
        by (apply (PermT_ext isperm); simpl; exact Hg_conj).
      rewrite Ec; exact Hmc. }
    (* t' := g^-1 t g is a transposition and lies in K *)
    set (t' := gop S5 (ginv S5 g) (gop S5 t g)).
    assert (Ht'_tr : is_transposition (proj1_sig t') = true).
    { pose proof (proj1 (forallb_forall _ _) conj_inv_preserves_transposition
        gp (ok_in isperm gp Hg_perm)) as Hrow.
      exact (proj1 (forallb_forall _ _) Hrow tp Htp_in). }
    assert (Ht'_K : mem S5 K t').
    { cbn [mem K]. unfold t'.
      assert (Et : gop S5 g (gop S5 (gop S5 (ginv S5 g) (gop S5 t g)) (ginv S5 g)) = t).
      { rewrite !(gassoc S5).
        rewrite (ginvr S5 g), (gidl S5 t), <- (gassoc S5 t g (ginv S5 g)),
                (ginvr S5 g), (gidr S5 t). reflexivity. }
      rewrite Et; exact Hmt. }
    (* Apply c_std + t' generation to y := g^-1 x g *)
    pose proof (c_std_and_transposition_generate_S5 K t' Ht'_tr Hc0_K Ht'_K
      (gop S5 (ginv S5 g) (gop S5 x g))) as Hy_K.
    cbn [mem K] in Hy_K.
    assert (Ex : gop S5 g (gop S5 (gop S5 (ginv S5 g) (gop S5 x g)) (ginv S5 g)) = x).
    { rewrite !(gassoc S5).
      rewrite (ginvr S5 g), (gidl S5 x), <- (gassoc S5 x g (ginv S5 g)),
              (ginvr S5 g), (gidr S5 x). reflexivity. }
    rewrite Ex in Hy_K; exact Hy_K.
  Qed.

  (** ★★ EVERY SUBGROUP OF S5 CONTAINING ANY 5-CYCLE AND ANY TRANSPOSITION IS UNSOLVABLE *)
  Theorem every_5cycle_transposition_subgroup_not_solvable :
    forall (H : SubGrp S5) (c t : gT S5),
      is_5cycle (proj1_sig c) = true ->
      is_transposition (proj1_sig t) = true ->
      mem S5 H c ->
      mem S5 H t ->
      ~ SolvableFrom S5 H.
  Proof.
    intros H c t Hc5 Ht2 Hmc Hmt Hsolv.
    apply S5_not_solvable.
    apply (SolvableFrom_transport S5 H (fullS S5)); [| exact Hsolv].
    intro x; split; [intros _; exact I |].
    intros _; exact (every_5cycle_transposition_generates_S5 H c t Hc5 Ht2 Hmc Hmt x).
  Qed.

End S5UniversalCycleTransposition.

(* ===================================================================== *)
(*  UNIFIED CAPSTONE: COMPLETE CLOSURE OF THE QUINTIC x^5 - 6x + 3       *)
(* ===================================================================== *)

Theorem quintic_x5m6x3_complete_closure :
  (* 1. Irreducible of degree 5 over Q (Eisenstein at p = 3) *)
  irreducible_Q quintic_poly_Q /\
  poly_degree quintic_poly_Q = 5%nat /\
  (* 2. Constructive degree-5 Kronecker extension Q[x]/(x^5 - 6x + 3) *)
  is_basis Q_field QuinticField (kron_of Q_field) (kron_pows Q_field 5) /\
  fld_eq QuinticField
    (fp_eval_ext Q_field QuinticField (kron_of Q_field) quintic_poly_Q quintic_adjoined_root)
    (fld_0 QuinticField) /\
  (* 3. Unconstructible in any tower of quadratic extensions (5 does not divide 2^k) *)
  (forall (K : Field) (iota : Q -> fld_car K), QuadTower K iota ->
     forall x : fld_car K,
       ~ fld_eq K (fp_eval_ext Q_field K iota quintic_poly_Q x) (fld_0 K)) /\
  (* 4. Constructively has EXACTLY 3 pairwise-distinct Cauchy-real roots *)
  (is_quintic_real_root quintic_r1 /\
   is_quintic_real_root quintic_r2 /\
   is_quintic_real_root quintic_r3 /\
   ~ cauchy_equiv quintic_r1 quintic_r2 /\
   ~ cauchy_equiv quintic_r1 quintic_r3 /\
   ~ cauchy_equiv quintic_r2 quintic_r3 /\
   (forall z : CauchySeq,
      is_quintic_real_root z <->
      (cauchy_equiv z quintic_r1 \/
       cauchy_equiv z quintic_r2 \/
       cauchy_equiv z quintic_r3))) /\
  (* 5. S5 has 24 five-cycles and 10 transpositions, and EVERY pair generates an unsolvable group *)
  length all_5cycles_S5 = 24%nat /\
  length all_transpositions_S5 = 10%nat /\
  (forall (H : SubGrp S5) (c t : gT S5),
     is_5cycle (proj1_sig c) = true ->
     is_transposition (proj1_sig t) = true ->
     mem S5 H c ->
     mem S5 H t ->
     ~ SolvableFrom S5 H).
Proof.
  destruct quintic_field_degree_5_and_root as [Hbas [_ Hroot]].
  split; [exact quintic_x5m6x3_irreducible_Q |].
  split; [exact quintic_poly_Q_degree |].
  split; [exact Hbas |].
  split; [exact Hroot |].
  split; [exact quintic_x5m6x3_no_root_in_quad_tower |].
  split; [exact quintic_exact_three_real_roots |].
  split; [exact (proj2 five_cycles_count_24) |].
  split; [exact (proj2 transpositions_count_10) |].
  exact every_5cycle_transposition_subgroup_not_solvable.
Qed.

