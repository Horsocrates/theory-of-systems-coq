(** * ProcessCyclotomicFFTCompression.v — Universal Cyclotomic DFT for ALL N >= 1,
      Radix-2 Cooley–Tukey FFT with Certified Butterfly Cost, Nonlinear Best-K-Term
      Compression with Sharp Stechkin Bound, Quantized Codec, and Walsh–Paley
      Gray-Code Sequency over Q (Part VII, Chapters 7.2, 7.3, 7.5)

    Elements: divisors d | N, Euler totient phi(N), cyclotomic polynomials Phi_N(x) in Q[x],
              quotient carrier Cyclo = Q[x]/(Phi_N(x)), primitive root class zeta = [x],
              Radix-2 Cooley–Tukey butterfly pairs (E_r +/- w^r O_r, count B(k) = k * 2^(k-1)),
              Boolean spectral masks M of weight <= K, insertion-sorted best-K mask M_K*,
              uniform quantization grid step Delta > 0, binary Gray code g(s) = s xor (s/2),
              bit-reversal permutation bit_rev_k.
    Roles:    Phi_N(x)        — universal minimal-degree algebraic relation for N-th roots of unity;
              cyclo_conj N    — algebraic Hermitian conjugation a(x) |-> a(x^(N-1)) on Q[x]/(Phi_N(x));
              cyclo_dft / idft — exact N-point discrete Fourier transform & inverse for ALL N >= 1;
              fft_ct          — Radix-2 Decimation-in-Time Cooley–Tukey fast Fourier algorithm;
              best_K_mask     — nonlinear K-largest-magnitude coefficient selector;
              quantize        — uniform scalar quantizer with universal <= Delta/2 error bound;
              bit_rev o gray  — exact bijection from sequency s (sign changes) to Hadamard row i.
    Rules:    Sum_{d|N} phi(d) = N & Prod_{d|N} Phi_d(x) == x^N - 1 (via squarefreeness of x^N - 1);
              Hermitian character orthogonality <chi_k, chi_k'> = N * delta_{k,k'} in Q[x]/(Phi_N);
              exact DFT inversion, Hermitian Plancherel, and cyclic convolution F(f *_N g) = F(f)*F(g);
              Cooley–Tukey FFT equals cyclo_dft on N = 2^k in exactly k * 2^(k-1) butterflies;
              best_K_mask minimizes L2 reconstruction error over ALL masks of weight <= K;
              sharp Stechkin bound ||f - f_{M_K*}||_2^2 <= ||Hf||_1^2 / (4 N K);
              quantized codec rate–distortion <= ||Hf||_1^2 / (4 N K) + K Delta^2 / (4 N);
              Walsh–Paley sequency: sign_changes (had k (bit_rev k (gray_code s))) (2^k) = s.

    ============ E/R/R разбор (P4-диагностика) ============
      Rules (L5): (1) Сумма Эйлера Sum_{d|N} phi(d) = N и факторизация Гаусса–Эйлера
                  Prod_{d|N} Phi_d(x) == x^N - 1 (через бесквадратность x^N - 1 над Q[x]);
                  (2) Универсальный N-точечный круговой DFT над кольцом Q[x]/(Phi_N(x)) для ВСЕХ
                  N >= 1 без требования неприводимости Гаусса: зануление геометрической суммы
                  характеров, эрмитова ортогональность через палиндромность Phi_N, точное
                  обращение, тождество Планшереля и теорема о циклической свёртке;
                  (3) Алгоритм Кули–Тьюки с прореживанием по времени для N = 2^k над
                  Q[x]/(x^(2^(k-1)) + 1) ровно за k * 2^(k-1) бабочек;
                  (4) Глобальная оптимальность нелинейного сжатия по K наибольшим коэффициентам,
                  точная оценка Стечкина ||c - c_{M_K*}||_2^2 <= ||c||_1^2 / (4 K), универсальная
                  граница квантования <= Delta/2 для всех Q и пифагорова оценка скорость–искажение;
                  (5) Точная формула секвентности Уолша–Пэли через код Грея и бит-реверс.
      Roles (L4): Phi_N — алгебраический носитель корней из единицы; cyclo_conj — эрмитово
                  сопряжение без комплексных чисел; fft_ct — быстрый процесс-алгоритм;
                  best_K_mask — нелинейный адаптивный проектор; bit_rev o gray_code — перестановка
                  упорядочения по числу перемен знака.
      Elements  : многочлены над Q, конечные суммы, списки длины 2^k, булевы маски, рациональная
                  целая часть q_floor, побитовый XOR и сдвиг (все объекты конечны, P4).
    ДИАГНОСТИКА ГРАНИЦЫ (Глава 7.3): алгебраический N-точечный DFT для ВСЕХ N >= 1 полностью
      конструктивен над Q[x]/(Phi_N(x)) (0 аксиом). Граница P4 проходит ровно там, где возникают
      трансцендентные объекты: число pi, непрерывные функции sin/cos, экспонента Эйлера e^(2 pi i/N)
      в аналитическом C и нормирующий множитель 1/sqrt(N) при нечётных степенях.

    NOT claimed:
      - irreducibility of Phi_N(x) over Q (Gauss's arithmetic lemma over Z[x] is NOT needed for
        orthogonality, inversion, Plancherel, convolution, or scalar injectivity, which all hold
        unconditionally in the commutative quotient ring Q[x]/(Phi_N(x)));
      - transcendental complex roots exp(2*pi*i/N) in C, continuous Fourier integrals, or sin/cos;
      - asymptotic information-theoretic Shannon entropy coding (Huffman/arithmetic bitstreams)
        or optimality lower bounds for FFT circuit complexity.

    STATUS: 201 Qed, 0 Defined, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Qminmax ZArith Lia Lqa Bool List PeanoNat Sorting Permutation.
From Stdlib Require Import Setoid Morphisms Ring Ring_theory.
Import ListNotations.

From ToS Require Import CauchyReal SeriesConvergence.
From ToS Require Import stdlib.GroupTheory stdlib.RingField.
From ToS Require Import algebra.FieldExtension algebra.QuadraticExtension algebra.KroneckerTowerQuintic.
From ToS Require Import process.ProcessCore process.ProcessArithmetic process.ProcessMCT.
From ToS Require Import process.ProcessFubiniGeneral process.ProcessCanonicalCommutator.
From ToS Require Import process.ProcessCompactSpectral process.ProcessSelfAdjointSpectral.
From ToS Require Import process.ProcessL2CauchySchwarz process.ProcessL2BesselGeneral.
From ToS Require Import process.ProcessWalshHadamard process.ProcessWalshCharacter.
From ToS Require Import process.ProcessFourierON process.ProcessFourierCompression.
From ToS Require Import process.ProcessFastWalsh process.ProcessFastWalshCost.
From ToS Require Import process.ProcessWalshCompaction process.ProcessWalshReconstruction.
From ToS Require Import process.ProcessDiscreteTrig process.ProcessDiscreteCharacters.
From ToS Require Import stdlib.compression.VerifiedQuantization.

Open Scope Q_scope.

(* ===================================================================== *)
(*  PART I: EULER'S TOTIENT DIVISOR SUM & CONSTRUCTIVE CYCLOTOMIC        *)
(*          POLYNOMIALS Phi_N(x) IN Q[x] FOR ALL N >= 1                  *)
(* ===================================================================== *)

Fixpoint list_nat_sum (l : list nat) : nat :=
  match l with
  | [] => 0%nat
  | x :: xs => (x + list_nat_sum xs)%nat
  end.

Definition divisors_of (N : nat) : list nat :=
  filter (fun d => andb (0 <? d)%nat (Nat.eqb (N mod d) 0)) (seq 1 N).

Definition proper_divisors (N : nat) : list nat :=
  filter (fun d => andb (0 <? d)%nat (Nat.eqb (N mod d) 0)) (seq 1 (N - 1)).

Definition totient (d : nat) : nat :=
  length (filter (fun u => Nat.eqb (Nat.gcd u d) 1) (seq 1 d)).

Lemma totient_pos : forall N : nat, (1 <= N)%nat -> (1 <= totient N)%nat.
Proof.
  intros N HN; unfold totient.
  assert (Hin : In 1%nat (filter (fun u => Nat.eqb (Nat.gcd u N) 1) (seq 1 N))).
  { apply filter_In; split; [apply in_seq; lia |].
    reflexivity. }
  destruct (filter (fun u => Nat.eqb (Nat.gcd u N) 1) (seq 1 N)) as [|x xs];
    [inversion Hin | simpl; lia].
Qed.

Lemma divisors_of_spec : forall N d : nat,
  (1 <= N)%nat ->
  (In d (divisors_of N) <-> (1 <= d)%nat /\ (d <= N)%nat /\ (N mod d = 0)%nat).
Proof.
  intros N d HN; unfold divisors_of; rewrite filter_In, in_seq.
  split.
  - intros [[H1 H2] Hb]. apply andb_prop in Hb; destruct Hb as [Hd0 Hmod].
    apply Nat.ltb_lt in Hd0; apply Nat.eqb_eq in Hmod; lia.
  - intros [H1 [H2 Hmod]]; split; [lia |].
    apply andb_true_intro; split; [apply Nat.ltb_lt; lia | apply Nat.eqb_eq; exact Hmod].
Qed.

Lemma proper_divisors_spec : forall N d : nat,
  (In d (proper_divisors N) <-> (1 <= d)%nat /\ (d < N)%nat /\ (N mod d = 0)%nat).
Proof.
  intros N d; unfold proper_divisors; rewrite filter_In, in_seq.
  split.
  - intros [[H1 H2] Hb]. apply andb_prop in Hb; destruct Hb as [Hd0 Hmod].
    apply Nat.ltb_lt in Hd0; apply Nat.eqb_eq in Hmod; lia.
  - intros [H1 [H2 Hmod]]; split; [lia |].
    apply andb_true_intro; split; [apply Nat.ltb_lt; lia | apply Nat.eqb_eq; exact Hmod].
Qed.

Lemma divisors_of_nodup : forall N : nat, NoDup (divisors_of N).
Proof. intro N; unfold divisors_of; apply NoDup_filter, seq_NoDup. Qed.

Lemma proper_divisors_nodup : forall N : nat, NoDup (proper_divisors N).
Proof. intro N; unfold proper_divisors; apply NoDup_filter, seq_NoDup. Qed.

Lemma divisors_of_split : forall N : nat,
  (1 <= N)%nat -> divisors_of N = proper_divisors N ++ [N].
Proof.
  intros N HN; unfold divisors_of, proper_divisors.
  replace (seq 1 N) with (seq 1 ((N - 1) + 1)) by (f_equal; lia).
  rewrite seq_app, filter_app. f_equal.
  replace (1 + (N - 1))%nat with N by lia.
  cbn [seq filter].
  assert (Hb : andb (0 <? N)%nat (Nat.eqb (N mod N) 0) = true).
  { apply andb_true_intro; split;
      [apply Nat.ltb_lt; lia | apply Nat.eqb_eq; apply Nat.Div0.mod_same]. }
  rewrite Hb; reflexivity.
Qed.

(* Partition length of a list over NoDup buckets *)
Lemma sum_filter_cons_nodup : forall (A : Type) (key : A -> nat) (ds : list nat) (x : A) (xs : list A),
  NoDup ds ->
  In (key x) ds ->
  list_nat_sum (map (fun d => length (filter (fun y => Nat.eqb (key y) d) (x :: xs))) ds) =
  S (list_nat_sum (map (fun d => length (filter (fun y => Nat.eqb (key y) d) xs)) ds)).
Proof.
  intros A key ds x xs Hnd; induction Hnd as [|d ds' Hnotin Hnd' IH]; intro Hx; simpl in *.
  - contradiction.
  - destruct Hx as [Heq | Hin].
    + subst d. rewrite Nat.eqb_refl; simpl length.
      assert (Hnot : forall ds2,
        ~ In (key x) ds2 ->
        list_nat_sum (map (fun d => length (if Nat.eqb (key x) d
                                            then x :: filter (fun y => Nat.eqb (key y) d) xs
                                            else filter (fun y => Nat.eqb (key y) d) xs)) ds2) =
        list_nat_sum (map (fun d => length (filter (fun y => Nat.eqb (key y) d) xs)) ds2)).
      { induction ds2 as [|d2 rest2 IH2]; intro Hn2; simpl; [reflexivity |].
        destruct (Nat.eqb_spec (key x) d2) as [E | _]; [exfalso; apply Hn2; left; symmetry; exact E |].
        rewrite (IH2 (fun H => Hn2 (or_intror H))); reflexivity. }
      rewrite (Hnot ds' Hnotin); lia.
    + destruct (Nat.eqb_spec (key x) d) as [E | _]; [subst d; contradiction |].
      rewrite (IH Hin); lia.
Qed.

Lemma partition_length_by_key : forall (A : Type) (key : A -> nat) (ds : list nat) (xs : list A),
  NoDup ds ->
  (forall y, In y xs -> In (key y) ds) ->
  length xs = list_nat_sum (map (fun d => length (filter (fun y => Nat.eqb (key y) d) xs)) ds).
Proof.
  intros A key ds xs Hnd; induction xs as [|x xs' IH]; intro Hin.
  - simpl; clear Hnd Hin; induction ds as [|d ds' IHd]; simpl; [reflexivity | lia].
  - simpl length; rewrite (IH (fun y Hy => Hin y (or_intror Hy))).
    symmetry; apply sum_filter_cons_nodup; [exact Hnd | apply Hin; left; reflexivity].
Qed.

(* Strictly increasing lists of naturals with identical membership are equal *)
Lemma strongly_sorted_lt_eq : forall l1 l2 : list nat,
  StronglySorted lt l1 ->
  StronglySorted lt l2 ->
  (forall x, In x l1 <-> In x l2) ->
  l1 = l2.
Proof.
  induction l1 as [|a l1' IH]; intros [|b l2'] Hs1 Hs2 Hiff.
  - reflexivity.
  - exfalso. pose proof (proj2 (Hiff b) (or_introl eq_refl)); inversion H.
  - exfalso. pose proof (proj1 (Hiff a) (or_introl eq_refl)); inversion H.
  - inversion Hs1 as [|? ? Hhd1 Hfa1]; subst.
    inversion Hs2 as [|? ? Hhd2 Hfa2]; subst.
    assert (Hab : a = b).
    { pose proof (proj1 (Hiff a) (or_introl eq_refl)) as Ha2.
      pose proof (proj2 (Hiff b) (or_introl eq_refl)) as Hb1.
      destruct Ha2 as [E | Ha2']; [symmetry; exact E |].
      destruct Hb1 as [E | Hb1']; [exact E |].
      rewrite Forall_forall in Hfa1, Hfa2.
      pose proof (Hfa2 a Ha2'); pose proof (Hfa1 b Hb1'); lia. }
    subst b; f_equal; apply IH; [exact Hhd1 | exact Hhd2 |].
    intro x; rewrite Forall_forall in Hfa1, Hfa2; split; intro Hx.
    + pose proof (proj1 (Hiff x) (or_intror Hx)) as [Ex | Hx2]; [| exact Hx2].
      pose proof (Hfa1 x Hx); lia.
    + pose proof (proj2 (Hiff x) (or_intror Hx)) as [Ex | Hx1]; [| exact Hx1].
      pose proof (Hfa2 x Hx); lia.
Qed.

Lemma seq_strongly_sorted : forall len start : nat,
  StronglySorted lt (seq start len).
Proof.
  induction len as [|len' IH]; intro start; simpl.
  - constructor.
  - constructor; [apply IH |].
    rewrite Forall_forall; intros x Hx; apply in_seq in Hx; lia.
Qed.

Lemma filter_strongly_sorted : forall (f : nat -> bool) (l : list nat),
  StronglySorted lt l -> StronglySorted lt (filter f l).
Proof.
  intros f l Hs; induction Hs as [|a l' Hs' IH Hfa]; simpl; [constructor |].
  destruct (f a); [| exact IH].
  constructor; [exact IH |].
  rewrite Forall_forall in *; intros x Hx; apply filter_In in Hx; apply Hfa, (proj1 Hx).
Qed.

Lemma map_mul_strongly_sorted : forall (g : nat) (l : list nat),
  (1 <= g)%nat -> StronglySorted lt l -> StronglySorted lt (map (Nat.mul g) l).
Proof.
  intros g l Hg Hs; induction Hs as [|a l' Hs' IH Hfa]; simpl; [constructor |].
  constructor; [exact IH |].
  rewrite Forall_forall in *; intros y Hy; apply in_map_iff in Hy.
  destruct Hy as [x [<- Hx]]; pose proof (Hfa x Hx); nia.
Qed.

(** ★ EULER'S CLASSICAL DIVISOR SUM IDENTITY: Sum_{d | N} phi(d) = N *)
Theorem totient_divisor_sum : forall N : nat,
  (1 <= N)%nat ->
  list_nat_sum (map totient (divisors_of N)) = N.
Proof.
  intros N HN.
  set (key := fun k : nat => (N / Nat.gcd k N)%nat).
  assert (Hkey_in : forall k, In k (seq 1 N) -> In (key k) (divisors_of N)).
  { intros k Hk; apply in_seq in Hk; unfold key.
    set (g := Nat.gcd k N).
    assert (Hg_pos : (1 <= g)%nat).
    { destruct (Nat.eq_dec g 0) as [Hg0 | Hgnz]; [| lia].
      unfold g in Hg0; apply Nat.gcd_eq_0_r in Hg0; lia. }
    pose proof (Nat.gcd_divide_r k N) as [d Hd]; fold g in Hd.
    assert (Hd_pos : (1 <= d)%nat) by nia.
    assert (Hdiv_eq : (N / g = d)%nat).
    { rewrite Hd, Nat.div_mul by lia; reflexivity. }
    rewrite Hdiv_eq; apply (proj2 (divisors_of_spec N d HN)).
    split; [lia | split; [nia |]].
    rewrite Hd, Nat.mul_comm; apply Nat.Div0.mod_mul. }
  pose proof (partition_length_by_key nat key (divisors_of N) (seq 1 N)
                (divisors_of_nodup N) Hkey_in) as Hpart.
  rewrite length_seq in Hpart.
  assert (Hbucket : forall d, In d (divisors_of N) ->
    length (filter (fun k => Nat.eqb (key k) d) (seq 1 N)) = totient d).
  { intros d Hd; apply (proj1 (divisors_of_spec N d HN)) in Hd.
    destruct Hd as [Hd1 [HdN Hmod]].
    set (g := (N / d)%nat).
    assert (HN_eq : (N = d * g)%nat).
    { pose proof (Nat.div_mod_eq N d) as Hdm; unfold g; lia. }
    assert (Hg1 : (1 <= g)%nat) by nia.
    set (L1 := filter (fun k => Nat.eqb (key k) d) (seq 1 N)).
    set (L2 := map (Nat.mul g) (filter (fun u => Nat.eqb (Nat.gcd u d) 1) (seq 1 d))).
    assert (HL_eq : L1 = L2).
    { apply strongly_sorted_lt_eq.
      - unfold L1; apply filter_strongly_sorted, seq_strongly_sorted.
      - unfold L2; apply map_mul_strongly_sorted; [exact Hg1 | apply filter_strongly_sorted, seq_strongly_sorted].
      - intro k; unfold L1, L2; rewrite filter_In, in_seq, in_map_iff; split.
        + intros [[Hk1 Hk2] Hkeq]; apply Nat.eqb_eq in Hkeq; unfold key in Hkeq.
          set (h := Nat.gcd k N) in *.
          assert (Hh_pos : (1 <= h)%nat).
          { destruct (Nat.eq_dec h 0) as [Hh0 | Hhnz]; [| lia].
            unfold h in Hh0; apply Nat.gcd_eq_0_r in Hh0; lia. }
          pose proof (Nat.gcd_divide_r k N) as [qN HqN]; fold h in HqN.
          assert (Hqh : (N / h = qN)%nat) by (rewrite HqN, Nat.div_mul by lia; reflexivity).
          rewrite Hqh in Hkeq; subst qN.
          assert (Hhg : h = g) by nia.
          pose proof (Nat.gcd_divide_l k N) as [u Hu]; fold h in Hu; rewrite Hhg in Hu.
          exists u; split; [symmetry; rewrite Nat.mul_comm; exact Hu |].
          rewrite filter_In, in_seq; split; [nia |].
          apply Nat.eqb_eq.
          assert (Hgcd : Nat.gcd (g * u) (g * d) = g).
          { replace (g * u)%nat with k by (rewrite Hu; lia).
            replace (g * d)%nat with N by lia.
            unfold h in Hhg; exact Hhg. }
          rewrite Nat.gcd_mul_mono_l in Hgcd; nia.
        + intros [u [Hku Hin_u]]; subst k.
          rewrite filter_In, in_seq in Hin_u; destruct Hin_u as [[Hu1 Hu2] Hgcd1].
          apply Nat.eqb_eq in Hgcd1.
          split; [nia |].
          apply Nat.eqb_eq; unfold key.
          replace N with (g * d)%nat by lia.
          rewrite Nat.gcd_mul_mono_l, Hgcd1, Nat.mul_1_r.
          rewrite Nat.mul_comm, Nat.div_mul by lia; reflexivity. }
    rewrite HL_eq; unfold L2, totient; apply length_map. }
  rewrite Hpart at 2; f_equal; apply map_ext_in; intros d Hd; symmetry; exact (Hbucket d Hd).
Qed.

(* ---- Polynomial ring Q[x] via KroneckerTowerQuintic (F := Q_field) ---- *)

Definition qp_coeff : list Q -> nat -> Q := fp_coeff Q_field.
Definition qp_eq : list Q -> list Q -> Prop := fp_eq Q_field.
Definition qp_trim : list Q -> list Q := fp_trim Q_field Qeq_dec.
Definition qp_len : list Q -> nat := fp_len Q_field Qeq_dec.
Definition qp_add : list Q -> list Q -> list Q := fp_add Q_field.
Definition qp_opp : list Q -> list Q := fp_opp Q_field.
Definition qp_sub : list Q -> list Q -> list Q := fp_sub Q_field.
Definition qp_scale : Q -> list Q -> list Q := fp_scale Q_field.
Definition qp_mul : list Q -> list Q -> list Q := fp_mul Q_field.
Definition qp_monom : nat -> Q -> list Q := fp_monom Q_field.
Definition qp_divmod : list Q -> list Q -> list Q * list Q := fp_divmod Q_field Qeq_dec.
Definition qp_rem : list Q -> list Q -> list Q := fp_rem Q_field Qeq_dec.
Definition qp_egcd : list Q -> list Q -> list Q * list Q * list Q := fp_egcd Q_field Qeq_dec.
Definition qp_divides (g a : list Q) : Prop := exists k : list Q, qp_eq a (qp_mul k g).

#[local] Instance qf_eq_equiv : Equivalence (fld_eq Q_field) := fld_sth Q_field.
#[local] Instance qf_add_proper :
  Proper (fld_eq Q_field ==> fld_eq Q_field ==> fld_eq Q_field) (fld_add Q_field) := Radd_ext (fld_ext Q_field).
#[local] Instance qf_mul_proper :
  Proper (fld_eq Q_field ==> fld_eq Q_field ==> fld_eq Q_field) (fld_mul Q_field) := Rmul_ext (fld_ext Q_field).
#[local] Instance qf_opp_proper :
  Proper (fld_eq Q_field ==> fld_eq Q_field) (fld_opp Q_field) := Ropp_ext (fld_ext Q_field).

#[local] Instance qp_eq_equiv : Equivalence qp_eq := fp_sth Q_field.
#[local] Instance qp_add_proper : Proper (qp_eq ==> qp_eq ==> qp_eq) qp_add :=
  Radd_ext (fp_ext Q_field).
#[local] Instance qp_mul_proper : Proper (qp_eq ==> qp_eq ==> qp_eq) qp_mul :=
  Rmul_ext (fp_ext Q_field).
#[local] Instance qp_opp_proper : Proper (qp_eq ==> qp_eq) qp_opp :=
  Ropp_ext (fp_ext Q_field).
#[local] Instance qp_sub_proper : Proper (qp_eq ==> qp_eq ==> qp_eq) qp_sub :=
  fp_sub_proper Q_field.
#[local] Instance qp_scale_proper : Proper (Qeq ==> qp_eq ==> qp_eq) qp_scale :=
  fp_scale_proper Q_field.

Lemma qp_sth : @Equivalence (list Q) qp_eq.
Proof. exact (fp_sth Q_field). Qed.

Lemma qp_ext : @ring_eq_ext (list Q) qp_add qp_mul qp_opp qp_eq.
Proof. exact (fp_ext Q_field). Qed.

Lemma qp_rth : @ring_theory (list Q) [] [1] qp_add qp_mul qp_sub qp_opp qp_eq.
Proof. exact (fp_rth Q_field). Qed.

Add Ring qp_poly_ring : qp_rth (setoid qp_sth qp_ext).

Lemma qp_len_compat : forall p q : list Q, qp_eq p q -> qp_len p = qp_len q.
Proof. exact (fp_len_compat Q_field Qeq_dec). Qed.

Lemma qp_len_zero_iff : forall p : list Q, qp_len p = 0%nat <-> qp_eq p [].
Proof. exact (fp_len_zero_iff Q_field Qeq_dec). Qed.

Lemma qp_len_mul_nonzero : forall f g : list Q, forall df dg : nat,
  qp_len f = S df -> qp_len g = S dg -> qp_len (qp_mul f g) = S (df + dg).
Proof. exact (fp_len_mul_nonzero Q_field Qeq_dec). Qed.

Lemma qp_mul_compat : forall p p' q q' : list Q,
  qp_eq p p' -> qp_eq q q' -> qp_eq (qp_mul p q) (qp_mul p' q').
Proof. exact (fp_mul_compat Q_field). Qed.

Lemma qp_len_le_iff : forall (p : list Q) (n : nat),
  (qp_len p <= n)%nat <-> (forall i : nat, (n <= i)%nat -> qp_coeff p i == 0).
Proof. exact (fp_len_le_iff Q_field Qeq_dec). Qed.

Lemma qp_mul_coeff_top : forall (f g : list Q) (df dg : nat),
  (qp_len f <= S df)%nat -> (qp_len g <= S dg)%nat ->
  qp_coeff (qp_mul f g) (df + dg)%nat == qp_coeff f df * qp_coeff g dg /\
  (forall i, (S (df + dg) <= i)%nat -> qp_coeff (qp_mul f g) i == 0).
Proof. exact (fp_mul_coeff_top Q_field Qeq_dec). Qed.

Lemma qp_divides_compat : forall g g' a a',
  qp_eq g g' -> qp_eq a a' -> (qp_divides g a <-> qp_divides g' a').
Proof.
  intros g g' a a' Hg Ha; split; intros [k Hk]; exists k.
  - rewrite <- Ha, Hk, Hg; reflexivity.
  - rewrite Ha, Hk, <- Hg; reflexivity.
Qed.

#[local] Instance qp_divides_proper : Proper (qp_eq ==> qp_eq ==> iff) qp_divides.
Proof. intros g g' Hg a a' Ha; exact (qp_divides_compat g g' a a' Hg Ha). Qed.

Lemma qp_divides_refl : forall a, qp_divides a a.
Proof. intro a; exists [1]; change (qp_eq a (qp_mul [1] a)); ring. Qed.

Lemma qp_divides_trans : forall a b c,
  qp_divides a b -> qp_divides b c -> qp_divides a c.
Proof.
  intros a b c [k1 H1] [k2 H2]; exists (qp_mul k2 k1); rewrite H2, H1; ring.
Qed.

Lemma qp_divides_add : forall g a b,
  qp_divides g a -> qp_divides g b -> qp_divides g (qp_add a b).
Proof.
  intros g a b [k1 H1] [k2 H2]; exists (qp_add k1 k2); rewrite H1, H2; ring.
Qed.

Lemma qp_divides_sub : forall g a b,
  qp_divides g a -> qp_divides g b -> qp_divides g (qp_sub a b).
Proof.
  intros g a b [k1 H1] [k2 H2]; exists (qp_sub k1 k2); rewrite H1, H2; ring.
Qed.

Lemma qp_divides_mul_l : forall g a b,
  qp_divides g b -> qp_divides g (qp_mul a b).
Proof.
  intros g a b [k Hk]; exists (qp_mul a k); rewrite Hk; ring.
Qed.

Lemma qp_scale_as_mul : forall c p, qp_eq (qp_scale c p) (qp_mul [c] p).
Proof.
  intros c p i; unfold qp_scale, qp_mul, qp_coeff; cbn [fp_mul].
  rewrite fp_coeff_add, fp_coeff_scale, fp_coeff_shift.
  destruct i; simpl; change (fld_0 Q_field) with 0; lra.
Qed.

Definition qp_monic (p : list Q) (d : nat) : Prop :=
  qp_len p = S d /\ qp_coeff p d == 1.

Lemma qp_monic_compat : forall p q d,
  qp_eq p q -> qp_monic p d -> qp_monic q d.
Proof.
  intros p q d Heq [Hlen Hc]; split.
  - rewrite <- (qp_len_compat p q Heq); exact Hlen.
  - symmetry in Heq; transitivity (qp_coeff p d); [exact (Heq d) | exact Hc].
Qed.

Lemma qp_monic_mul : forall p q dp dq,
  qp_monic p dp -> qp_monic q dq -> qp_monic (qp_mul p q) (dp + dq).
Proof.
  intros p q dp dq [Hlp Hcp] [Hlq Hcq]; split.
  - exact (qp_len_mul_nonzero p q dp dq Hlp Hlq).
  - destruct (qp_mul_coeff_top p q dp dq ltac:(lia) ltac:(lia)) as [Htop _].
    rewrite Htop, Hcp, Hcq; ring.
Qed.

Fixpoint qp_prod (ps : list (list Q)) : list Q :=
  match ps with
  | [] => [1]
  | p :: rest => qp_mul p (qp_prod rest)
  end.

Lemma qp_monom_add : forall a b : nat,
  qp_eq (qp_mul (qp_monom a 1) (qp_monom b 1)) (qp_monom (a + b) 1).
Proof.
  intros a b i; unfold qp_coeff, qp_mul, qp_monom.
  rewrite fp_coeff_mul_monom, (fp_coeff_monom Q_field (a + b) 1 i).
  change (fld_0 Q_field) with 0.
  destruct (i <? a)%nat eqn:Hlt.
  - apply Nat.ltb_lt in Hlt.
    destruct (Nat.eq_dec i (a + b)) as [He | _]; [lia | reflexivity].
  - apply Nat.ltb_ge in Hlt.
    rewrite (fp_coeff_monom Q_field b 1 (i - a)).
    destruct (Nat.eq_dec (i - a) b) as [He | Hne].
    + destruct (Nat.eq_dec i (a + b)) as [_ | Hne2]; [change (1 * 1 == 1); ring | lia].
    + destruct (Nat.eq_dec i (a + b)) as [He2 | _]; [lia | change (1 * 0 == 0); ring].
Qed.

Lemma qp_monic_monom : forall n : nat, qp_monic (qp_monom n 1) n.
Proof.
  intro n; split.
  - apply Nat.le_antisymm.
    + apply qp_len_le_iff; intros i Hi; unfold qp_coeff, qp_monom; rewrite fp_coeff_monom.
      destruct (Nat.eq_dec i n); [lia | reflexivity].
    + destruct (Nat.le_gt_cases (S n) (qp_len (qp_monom n 1))) as [Hle | Hgt]; [exact Hle |].
      exfalso. pose proof (proj1 (qp_len_le_iff (qp_monom n 1) (qp_len (qp_monom n 1)))
                 (Nat.le_refl _) n ltac:(lia)) as H0.
      unfold qp_coeff, qp_monom in H0; rewrite fp_coeff_monom in H0.
      destruct (Nat.eq_dec n n); [change (1 == 0) in H0; lra | congruence].
  - unfold qp_coeff, qp_monom; rewrite fp_coeff_monom.
    destruct (Nat.eq_dec n n); [reflexivity | congruence].
Qed.

Definition poly_xn_m1 (N : nat) : list Q := qp_sub (qp_monom N 1) [1].

Lemma poly_xn_m1_0 : qp_eq (poly_xn_m1 0) [].
Proof. intro i; destruct i as [|[|i']]; vm_compute; reflexivity. Qed.

Lemma poly_xn_m1_monic : forall N : nat, (1 <= N)%nat -> qp_monic (poly_xn_m1 N) N.
Proof.
  intros N HN; unfold poly_xn_m1.
  assert (Hhi : forall i, (S N <= i)%nat -> qp_coeff (qp_sub (qp_monom N 1) [1]) i == 0).
  { intros i Hi; unfold qp_coeff, qp_sub, fp_sub, qp_monom; rewrite fp_coeff_add, fp_coeff_opp, fp_coeff_monom.
    destruct (Nat.eq_dec i N); [lia |].
    destruct i as [|i']; [lia | simpl; destruct i'; simpl; change (0 + - 0 == 0); ring]. }
  assert (Htop : qp_coeff (qp_sub (qp_monom N 1) [1]) N == 1).
  { unfold qp_coeff, qp_sub, fp_sub, qp_monom; rewrite fp_coeff_add, fp_coeff_opp, fp_coeff_monom.
    destruct (Nat.eq_dec N N); [| congruence].
    destruct N as [|N']; [lia | simpl; destruct N'; simpl; change (1 + - 0 == 1); ring]. }
  split; [| exact Htop].
  apply Nat.le_antisymm.
  - apply qp_len_le_iff; exact Hhi.
  - destruct (Nat.le_gt_cases (S N) (qp_len (qp_sub (qp_monom N 1) [1]))) as [Hle | Hgt]; [exact Hle |].
    exfalso. pose proof (proj1 (qp_len_le_iff (qp_sub (qp_monom N 1) [1])
                          (qp_len (qp_sub (qp_monom N 1) [1]))) (Nat.le_refl _) N ltac:(lia)) as H0.
    rewrite Htop in H0; lra.
Qed.

Fixpoint geom_poly (step count : nat) : list Q :=
  match count with
  | 0%nat => []
  | S c' => qp_add (geom_poly step c') (qp_monom (step * c') 1)
  end.

Lemma geom_poly_telescope : forall step count : nat,
  qp_eq (qp_mul (poly_xn_m1 step) (geom_poly step count)) (poly_xn_m1 (step * count)).
Proof.
  intros step count; induction count as [|c' IH].
  - rewrite Nat.mul_0_r, poly_xn_m1_0; cbn [geom_poly]; ring.
  - cbn [geom_poly].
    transitivity (qp_add (qp_mul (poly_xn_m1 step) (geom_poly step c'))
                         (qp_mul (poly_xn_m1 step) (qp_monom (step * c') 1))); [ring |].
    rewrite IH. unfold poly_xn_m1.
    transitivity (qp_add (qp_sub (qp_monom (step * c') 1) [1])
                         (qp_sub (qp_mul (qp_monom step 1) (qp_monom (step * c') 1))
                                 (qp_monom (step * c') 1))); [ring |].
    rewrite qp_monom_add.
    replace (step + step * c')%nat with (step * S c')%nat by lia.
    ring.
Qed.

Lemma poly_xn_m1_div_mult : forall d k : nat,
  qp_divides (poly_xn_m1 d) (poly_xn_m1 (d * k)).
Proof.
  intros d k; exists (geom_poly d k).
  symmetry; transitivity (qp_mul (poly_xn_m1 d) (geom_poly d k));
    [ring | apply geom_poly_telescope].
Qed.

Lemma poly_xn_m1_add_split : forall r m : nat,
  qp_eq (poly_xn_m1 (r + m))
        (qp_add (qp_mul (qp_monom r 1) (poly_xn_m1 m)) (poly_xn_m1 r)).
Proof.
  intros r m; unfold poly_xn_m1.
  rewrite <- qp_monom_add; ring.
Qed.

(** Common divisors of (x^a - 1) and (x^b - 1) divide (x^gcd(a,b) - 1) *)
Lemma common_div_xn_m1_gcd : forall b a : nat, forall h : list Q,
  qp_divides h (poly_xn_m1 a) ->
  qp_divides h (poly_xn_m1 b) ->
  qp_divides h (poly_xn_m1 (Nat.gcd a b)).
Proof.
  intro b; induction b as [b IHb] using lt_wf_ind; intros a h Ha Hb.
  destruct (Nat.eq_dec b 0) as [-> | Hbnz].
  - rewrite Nat.gcd_0_r; exact Ha.
  - pose proof (Nat.div_mod_eq a b) as Hdm.
    pose proof (Nat.mod_upper_bound a b Hbnz) as Hlt.
    assert (Hm_div : qp_divides h (poly_xn_m1 (b * (a / b)))).
    { eapply qp_divides_trans; [exact Hb | apply poly_xn_m1_div_mult]. }
    assert (Hr_div : qp_divides h (poly_xn_m1 (a mod b))).
    { assert (Hsp : qp_eq (poly_xn_m1 a)
                          (qp_add (qp_mul (qp_monom (a mod b) 1) (poly_xn_m1 (b * (a / b))))
                                  (poly_xn_m1 (a mod b)))).
      { rewrite Nat.add_comm in Hdm; rewrite Hdm at 1; apply poly_xn_m1_add_split. }
      assert (Heq_r : qp_eq (poly_xn_m1 (a mod b))
                            (qp_sub (poly_xn_m1 a)
                                    (qp_mul (qp_monom (a mod b) 1) (poly_xn_m1 (b * (a / b))))))
        by (rewrite Hsp; ring).
      apply (proj2 (qp_divides_compat h h _ _ (reflexivity _) Heq_r)).
      apply qp_divides_sub; [exact Ha | apply qp_divides_mul_l; exact Hm_div]. }
    replace (Nat.gcd a b) with (Nat.gcd b (a mod b)).
    + apply (IHb (a mod b) Hlt b h Hb Hr_div).
    + rewrite (Nat.gcd_comm b (a mod b)), (Nat.Lcm0.gcd_mod a b); apply Nat.gcd_comm.
Qed.

(* ---- Formal Derivative & Squarefreeness of x^N - 1 over Q[x] ---- *)

Fixpoint qp_deriv_aux (idx : nat) (p : list Q) : list Q :=
  match p with
  | [] => []
  | a :: rest => (inject_Z (Z.of_nat idx) * a) :: qp_deriv_aux (S idx) rest
  end.

Definition qp_deriv (p : list Q) : list Q :=
  match p with
  | [] => []
  | _ :: rest => qp_deriv_aux 1 rest
  end.

Lemma qp_coeff_deriv : forall p i : nat, forall q : list Q,
  qp_coeff (qp_deriv q) i == inject_Z (Z.of_nat (S i)) * qp_coeff q (S i).
Proof.
  intros _ i q.
  assert (Hnil : forall n, qp_coeff [] n == 0) by (intro n; destruct n; reflexivity).
  assert (Haux : forall rest idx j,
    qp_coeff (qp_deriv_aux idx rest) j == inject_Z (Z.of_nat (idx + j)) * qp_coeff rest j).
  { induction rest as [|a rest' IH]; intros idx j; cbn [qp_deriv_aux].
    - rewrite !Hnil; ring.
    - destruct j as [|j']; simpl.
      + replace (idx + 0)%nat with idx by lia; reflexivity.
      + replace (idx + S j')%nat with (S idx + j')%nat by lia; apply IH. }
  destruct q as [|a0 rest]; cbn [qp_deriv].
  - rewrite !Hnil; ring.
  - exact (Haux rest 1%nat i).
Qed.

Lemma qp_deriv_compat : forall p q, qp_eq p q -> qp_eq (qp_deriv p) (qp_deriv q).
Proof.
  intros p q H i; change (qp_coeff (qp_deriv p) i == qp_coeff (qp_deriv q) i).
  rewrite !(qp_coeff_deriv 0 i); pose proof (H (S i)) as Hs; change (qp_coeff p (S i) == qp_coeff q (S i)) in Hs.
  rewrite Hs; reflexivity.
Qed.

#[local] Instance qp_deriv_proper : Proper (qp_eq ==> qp_eq) qp_deriv :=
  qp_deriv_compat.

Lemma qp_deriv_add : forall p q, qp_eq (qp_deriv (qp_add p q)) (qp_add (qp_deriv p) (qp_deriv q)).
Proof.
  intros p q i; unfold qp_add; rewrite fp_coeff_add.
  change (qp_coeff (qp_deriv (fp_add Q_field p q)) i == qp_coeff (qp_deriv p) i + qp_coeff (qp_deriv q) i).
  rewrite !(qp_coeff_deriv 0 i); unfold qp_coeff; rewrite fp_coeff_add.
  change (inject_Z (Z.of_nat (S i)) * (fp_coeff Q_field p (S i) + fp_coeff Q_field q (S i)) ==
          inject_Z (Z.of_nat (S i)) * fp_coeff Q_field p (S i) +
          inject_Z (Z.of_nat (S i)) * fp_coeff Q_field q (S i)); ring.
Qed.

Lemma qp_deriv_scale : forall c p, qp_eq (qp_deriv (qp_scale c p)) (qp_scale c (qp_deriv p)).
Proof.
  intros c p i.
  change (qp_coeff (qp_deriv (qp_scale c p)) i == fp_coeff Q_field (qp_scale c (qp_deriv p)) i).
  rewrite (qp_coeff_deriv 0 i); unfold qp_scale; rewrite !fp_coeff_scale.
  change (fp_coeff Q_field (qp_deriv p) i) with (qp_coeff (qp_deriv p) i).
  rewrite (qp_coeff_deriv 0 i); unfold qp_coeff; rewrite fp_coeff_scale.
  change (inject_Z (Z.of_nat (S i)) * (c * fp_coeff Q_field p (S i)) ==
          c * (inject_Z (Z.of_nat (S i)) * fp_coeff Q_field p (S i))); ring.
Qed.

#[local] Instance qp_shift_proper : Proper (qp_eq ==> qp_eq) (cons 0) :=
  fp_shift_compat Q_field.

Lemma qp_deriv_shift : forall q,
  qp_eq (qp_deriv (0 :: q)) (qp_add q (0 :: qp_deriv q)).
Proof.
  intros q i.
  change (qp_coeff (qp_deriv (0 :: q)) i == fp_coeff Q_field (qp_add q (0 :: qp_deriv q)) i).
  rewrite (qp_coeff_deriv 0 i); unfold qp_add; rewrite fp_coeff_add.
  destruct i as [|j].
  - change (inject_Z (Z.of_nat 1) * qp_coeff q 0 == qp_coeff q 0 + 0); simpl; ring.
  - change (fp_coeff Q_field (0 :: qp_deriv q) (S j)) with (qp_coeff (qp_deriv q) j).
    rewrite (qp_coeff_deriv 0 j).
    replace (Z.of_nat (S (S j))) with (1 + Z.of_nat (S j))%Z by lia.
    rewrite inject_Z_plus; change (inject_Z 1) with 1.
    change ((1 + inject_Z (Z.of_nat (S j))) * qp_coeff q (S j) ==
            qp_coeff q (S j) + inject_Z (Z.of_nat (S j)) * qp_coeff q (S j)); ring.
Qed.

Lemma qp_deriv_mul : forall p q,
  qp_eq (qp_deriv (qp_mul p q)) (qp_add (qp_mul (qp_deriv p) q) (qp_mul p (qp_deriv q))).
Proof.
  induction p as [|a p' IH]; intro q.
  - change (qp_deriv (qp_mul [] q)) with ([] : list Q); cbn [qp_deriv]; ring.
  - unfold qp_mul at 1; cbn [fp_mul]; change (fld_0 Q_field) with 0.
    fold (qp_scale a q); fold (qp_mul p' q); fold (qp_add (qp_scale a q) (0 :: qp_mul p' q)).
    rewrite qp_deriv_add, qp_deriv_scale, qp_deriv_shift, IH.
    assert (Hp_split : qp_eq (a :: p') (qp_add [a] (0 :: p'))).
    { intro i; unfold qp_add; rewrite fp_coeff_add; destruct i as [|j]; simpl;
        [change (a == a + 0); ring | change (qp_coeff p' j == 0 + qp_coeff p' j); ring]. }
    assert (Hdp : qp_eq (qp_deriv (a :: p')) (qp_add p' (0 :: qp_deriv p'))).
    { rewrite (qp_deriv_compat _ _ Hp_split), qp_deriv_add, qp_deriv_shift.
      cbn [qp_deriv qp_deriv_aux]; ring. }
    assert (Hsh_add : forall u v, qp_eq (0 :: qp_add u v) (qp_add (0 :: u) (0 :: v))).
    { intros u v [|j]; unfold qp_add; rewrite fp_coeff_add; simpl;
        [change (0 == 0 + 0); ring | exact (fp_coeff_add Q_field u v j)]. }
    assert (Hsh_mul : forall u v, qp_eq (0 :: qp_mul u v) (qp_mul (0 :: u) v)).
    { intros u v; symmetry; unfold qp_mul; change 0 with (fld_0 Q_field);
      rewrite fp_mul_comm, fp_mul_shift_r, fp_mul_comm; reflexivity. }
    rewrite Hdp, !qp_scale_as_mul, Hsh_add, !Hsh_mul, Hp_split; ring.
Qed.

Lemma qp_sq_div_imp_deriv : forall h P : list Q,
  qp_divides (qp_mul h h) P -> qp_divides h (qp_deriv P).
Proof.
  intros h P [k Hk].
  assert (HP : qp_eq P (qp_mul h (qp_mul k h))) by (rewrite Hk; ring).
  rewrite (qp_divides_compat h h _ _ (reflexivity _) (qp_deriv_compat _ _ HP)).
  rewrite qp_deriv_mul.
  apply qp_divides_add.
  - exists (qp_mul (qp_deriv h) k); ring.
  - exists (qp_deriv (qp_mul k h)); ring.
Qed.

Lemma qp_deriv_xn_m1 : forall N : nat,
  (1 <= N)%nat ->
  qp_eq (qp_deriv (poly_xn_m1 N)) (qp_monom (N - 1) (inject_Z (Z.of_nat N))).
Proof.
  intros N HN i; unfold qp_coeff.
  change (qp_coeff (qp_deriv (poly_xn_m1 N)) i == fp_coeff Q_field (qp_monom (N - 1) (inject_Z (Z.of_nat N))) i).
  rewrite (qp_coeff_deriv 0 i); unfold poly_xn_m1, qp_sub, fp_sub, qp_coeff, qp_monom.
  rewrite fp_coeff_add, fp_coeff_opp, !fp_coeff_monom.
  change (fp_coeff Q_field [1] (S i)) with 0.
  destruct (Nat.eq_dec (S i) N) as [He | Hne].
  - destruct (Nat.eq_dec i (N - 1)) as [_ | Hne2]; [| lia].
    rewrite He; change (inject_Z (Z.of_nat N) * (1 + - 0) == inject_Z (Z.of_nat N)); ring.
  - destruct (Nat.eq_dec i (N - 1)) as [He2 | _]; [lia |].
    change (inject_Z (Z.of_nat (S i)) * (0 + - 0) == 0); ring.
Qed.

(** Squarefreeness of x^N - 1 over Q[x]: any squared divisor has length 1 (constant) *)
Lemma xn_m1_squarefree : forall N : nat, forall h : list Q,
  (1 <= N)%nat ->
  qp_divides (qp_mul h h) (poly_xn_m1 N) ->
  qp_len h = 1%nat.
Proof.
  intros N h HN Hsq.
  assert (Hd1 : qp_divides h (poly_xn_m1 N)).
  { destruct Hsq as [k Hk]; exists (qp_mul k h); rewrite Hk; ring. }
  pose proof (qp_sq_div_imp_deriv h (poly_xn_m1 N) Hsq) as Hd2.
  set (Nq := inject_Z (Z.of_nat N)).
  assert (HNq_pos : 0 < Nq) by (unfold Nq; change 0 with (inject_Z 0); rewrite <- Zlt_Qlt; lia).
  assert (Hbez : qp_eq (qp_sub (qp_mul (qp_monom 1 (1 / Nq)) (qp_deriv (poly_xn_m1 N)))
                               (poly_xn_m1 N)) [1]).
  { rewrite (qp_deriv_xn_m1 N HN); fold Nq.
    assert (Hsc : forall k c, qp_eq (qp_monom k c) (qp_mul [c] (qp_monom k 1))).
    { intros k c; rewrite <- qp_scale_as_mul; intro j; unfold qp_scale, qp_monom.
      rewrite fp_coeff_scale, !fp_coeff_monom.
      destruct (Nat.eq_dec j k); [change (c == c * 1); ring | change (0 == c * 0); ring]. }
    rewrite (Hsc 1%nat (1 / Nq)), (Hsc (N - 1)%nat Nq).
    transitivity (qp_sub (qp_mul (qp_mul [1 / Nq] [Nq]) (qp_mul (qp_monom 1 1) (qp_monom (N - 1) 1)))
                         (poly_xn_m1 N)); [ring |].
    rewrite qp_monom_add; replace (1 + (N - 1))%nat with N by lia.
    assert (Hinv : qp_eq (qp_mul [1 / Nq] [Nq]) [1]).
    { intro j; unfold qp_mul; cbn [fp_mul]; destruct j as [|[|j']]; simpl;
        try (change (0 == 0); ring).
      change ((1 / Nq) * Nq + 0 == 1); field; lra. }
    rewrite Hinv; unfold poly_xn_m1; ring. }
  assert (Hd_one : qp_divides h [1]).
  { eapply (proj1 (qp_divides_compat h h _ _ (reflexivity _) Hbez)).
    apply qp_divides_sub; [apply qp_divides_mul_l; exact Hd2 | exact Hd1]. }
  destruct Hd_one as [k Hk].
  destruct (qp_len k) as [|dk] eqn:Hlk.
  - pose proof (proj1 (qp_len_zero_iff k) Hlk) as Hk0.
    assert (H10 : qp_eq [1] []) by (rewrite Hk, Hk0; ring).
    pose proof (H10 0%nat) as Hc; change (1 == 0) in Hc; lra.
  - destruct (qp_len h) as [|dh] eqn:Hlh.
    + pose proof (proj1 (qp_len_zero_iff h) Hlh) as Hh0.
      assert (H10 : qp_eq [1] []) by (rewrite Hk, Hh0; ring).
      pose proof (H10 0%nat) as Hc; change (1 == 0) in Hc; lra.
    + pose proof (qp_len_mul_nonzero k h dk dh Hlk Hlh) as Hlm.
      assert (Hl1 : qp_len [1] = 1%nat) by (vm_compute; reflexivity).
      rewrite <- (qp_len_compat _ _ Hk), Hl1 in Hlm; lia.
Qed.

(* Coprime polynomial helpers via fp_egcd *)
Definition qp_coprime (a b : list Q) : Prop :=
  exists u v : list Q, qp_eq (qp_add (qp_mul u a) (qp_mul v b)) [1].

Lemma qp_coprime_from_unit_gcd : forall a b : list Q,
  (1 <= qp_len a)%nat ->
  (forall h : list Q, qp_divides h a -> qp_divides h b -> qp_len h <= 1)%nat ->
  qp_coprime a b.
Proof.
  intros a b Ha Hunit.
  pose proof (fp_egcd_spec Q_field Qeq_dec a b) as Heg.
  change (fp_egcd Q_field Qeq_dec a b) with (qp_egcd a b) in Heg.
  destruct (qp_egcd a b) as [[g u] v].
  destruct Heg as [Hbez [Hda [Hdb Hpos]]].
  assert (Hg_pos : (1 <= qp_len g)%nat) by (apply Hpos; left; exact Ha).
  assert (Hg_le1 : (qp_len g <= 1)%nat) by (apply Hunit; assumption).
  assert (Hg1 : qp_len g = 1%nat) by lia.
  destruct (fp_len_1_is_const Q_field Qeq_dec g Hg1) as [Hc_nz Hg_c].
  change (~ qp_coeff g 0 == 0) in Hc_nz.
  set (ci := 1 / qp_coeff g 0).
  exists (qp_mul [ci] u), (qp_mul [ci] v).
  transitivity (qp_mul [ci] (qp_add (qp_mul u a) (qp_mul v b))); [ring |].
  rewrite Hbez, Hg_c.
  intro i; unfold qp_mul; cbn [fp_mul]; destruct i as [|[|i']]; simpl;
    try (change (0 == 0); ring).
  unfold ci, qp_coeff; change ((1 / fp_coeff Q_field g 0) * fp_coeff Q_field g 0 + 0 == 1);
    field; exact Hc_nz.
Qed.

Lemma qp_coprime_mul_r : forall a b c : list Q,
  qp_coprime a b -> qp_coprime a c -> qp_coprime a (qp_mul b c).
Proof.
  intros a b c [u1 [v1 H1]] [u2 [v2 H2]].
  exists (qp_add (qp_mul (qp_mul u1 u2) a)
                 (qp_add (qp_mul u1 (qp_mul v2 c)) (qp_mul u2 (qp_mul v1 b)))),
         (qp_mul v1 v2).
  transitivity (qp_mul (qp_add (qp_mul u1 a) (qp_mul v1 b))
                       (qp_add (qp_mul u2 a) (qp_mul v2 c))); [ring |].
  rewrite H1, H2; ring.
Qed.

Lemma qp_coprime_divides_mul : forall a b P : list Q,
  qp_coprime a b -> qp_divides a P -> qp_divides b P -> qp_divides (qp_mul a b) P.
Proof.
  intros a b P [u [v Hbez]] [qa Hqa] [qb Hqb].
  exists (qp_add (qp_mul u qb) (qp_mul v qa)).
  transitivity (qp_mul P (qp_add (qp_mul u a) (qp_mul v b)));
    [rewrite Hbez; ring |].
  transitivity (qp_add (qp_mul (qp_mul u a) P) (qp_mul (qp_mul v b) P)); [ring |].
  rewrite Hqb at 1; rewrite Hqa; ring.
Qed.

Lemma qp_prod_sublist_divides : forall (A : Type) (f : A -> list Q) (sub sup : list A),
  NoDup sub ->
  (forall x, In x sub -> In x sup) ->
  qp_divides (qp_prod (map f sub)) (qp_prod (map f sup)).
Proof.
  intros A f sub; induction sub as [|x xs IH]; intros sup Hnd Hsub.
  - cbn [map qp_prod]; exists (qp_prod (map f sup)); ring.
  - inversion Hnd as [|? ? Hnin Hnd']; subst.
    destruct (in_split x sup (Hsub x (or_introl eq_refl))) as [l1 [l2 Hsup]].
    subst sup.
    assert (Hxs_in : forall y, In y xs -> In y (l1 ++ l2)).
    { intros y Hy; pose proof (Hsub y (or_intror Hy)) as Hin.
      apply in_app_or in Hin; apply in_or_app; destruct Hin as [H1 | [-> | H2]];
        [left; exact H1 | contradiction | right; exact H2]. }
    destruct (IH (l1 ++ l2) Hnd' Hxs_in) as [k Hk].
    assert (Hprod_app : forall u v, qp_eq (qp_prod (u ++ v)) (qp_mul (qp_prod u) (qp_prod v))).
    { induction u as [|p u' IHu]; intro v; cbn [app qp_prod]; [ring | rewrite IHu; ring]. }
    exists k.
    rewrite map_app, Hprod_app; cbn [map qp_prod].
    rewrite map_app, Hprod_app in Hk.
    transitivity (qp_mul (f x) (qp_mul (qp_prod (map f l1)) (qp_prod (map f l2)))); [ring |].
    rewrite Hk; ring.
Qed.

Lemma qp_pairwise_coprime_prod_divides : forall (A : Type) (f : A -> list Q) (xs : list A) (P : list Q),
  NoDup xs ->
  (forall x, In x xs -> (1 <= qp_len (f x))%nat) ->
  (forall x y, In x xs -> In y xs -> x <> y -> qp_coprime (f x) (f y)) ->
  (forall x, In x xs -> qp_divides (f x) P) ->
  qp_divides (qp_prod (map f xs)) P.
Proof.
  intros A f xs P Hnd; induction Hnd as [|x xs' Hnin Hnd' IH]; intros Hlen Hcop Hdiv.
  - cbn [map qp_prod]; exists P; ring.
  - cbn [map qp_prod].
    assert (Hdiv_rest : qp_divides (qp_prod (map f xs')) P).
    { apply IH.
      - intros y Hy; apply Hlen; right; exact Hy.
      - intros y z Hy Hz; apply Hcop; right; assumption.
      - intros y Hy; apply Hdiv; right; exact Hy. }
    assert (Hcop_prod : qp_coprime (f x) (qp_prod (map f xs'))).
    { clear IH Hdiv_rest Hnd'.
      induction xs' as [|y ys IHy]; cbn [map qp_prod].
      - exists [], [1]; ring.
      - apply qp_coprime_mul_r.
        + apply Hcop; [left; reflexivity | right; left; reflexivity |].
          intro E; subst y; apply Hnin; left; reflexivity.
        + apply IHy.
          * intro H; apply Hnin; right; exact H.
          * intros z Hz; apply Hlen; destruct Hz as [<- | Hz];
              [left; reflexivity | right; right; exact Hz].
          * intros z1 z2 Hz1 Hz2; apply Hcop;
              [destruct Hz1 as [<- | Hz1]; [left; reflexivity | right; right; exact Hz1]
              |destruct Hz2 as [<- | Hz2]; [left; reflexivity | right; right; exact Hz2]].
          * intros z Hz; apply Hdiv; destruct Hz as [<- | Hz];
              [left; reflexivity | right; right; exact Hz]. }
    apply qp_coprime_divides_mul; [exact Hcop_prod | apply Hdiv; left; reflexivity | exact Hdiv_rest].
Qed.

(* ---- Recursive Cyclotomic Polynomial Phi_N(x) ---- *)

Fixpoint cyclotomic_fuel (fuel N : nat) : list Q :=
  match fuel with
  | 0%nat => [1]
  | S f' =>
      if (N =? 0)%nat then [1]
      else
        let Pprop := qp_prod (map (cyclotomic_fuel f') (proper_divisors N)) in
        fst (qp_divmod (poly_xn_m1 N) Pprop)
  end.

Lemma cyclotomic_fuel_indep : forall f1 f2 N : nat,
  (N < f1)%nat -> (N < f2)%nat ->
  cyclotomic_fuel f1 N = cyclotomic_fuel f2 N.
Proof.
  induction f1 as [|f1' IH1]; intros [|f2'] N Hf1 Hf2; try lia.
  cbn [cyclotomic_fuel].
  destruct (N =? 0)%nat eqn:HN0; [reflexivity |].
  assert (Hmap : map (cyclotomic_fuel f1') (proper_divisors N) =
                 map (cyclotomic_fuel f2') (proper_divisors N)).
  { apply map_ext_in; intros d Hd; apply proper_divisors_spec in Hd.
    apply IH1; lia. }
  rewrite Hmap; reflexivity.
Qed.

Definition cyclotomic (N : nat) : list Q := cyclotomic_fuel (S N) N.

Lemma cyclotomic_unfold : forall N : nat,
  (1 <= N)%nat ->
  cyclotomic N = fst (qp_divmod (poly_xn_m1 N) (qp_prod (map cyclotomic (proper_divisors N)))).
Proof.
  intros N HN; unfold cyclotomic at 1; cbn [cyclotomic_fuel].
  destruct (N =? 0)%nat eqn:HN0; [apply Nat.eqb_eq in HN0; lia |].
  assert (Hmap : map (cyclotomic_fuel N) (proper_divisors N) =
                 map cyclotomic (proper_divisors N)).
  { apply map_ext_in; intros d Hd; apply proper_divisors_spec in Hd.
    unfold cyclotomic; apply cyclotomic_fuel_indep; lia. }
  rewrite Hmap; reflexivity.
Qed.

Lemma qp_monic_prod_list : forall (A : Type) (f : A -> list Q) (deg : A -> nat) (xs : list A),
  (forall x, In x xs -> qp_monic (f x) (deg x)) ->
  qp_monic (qp_prod (map f xs)) (list_nat_sum (map deg xs)).
Proof.
  intros A f deg xs; induction xs as [|x xs' IH]; intro Hmon; simpl.
  - exact (qp_monic_monom 0).
  - apply qp_monic_mul; [apply Hmon; left; reflexivity | apply IH; intros y Hy; apply Hmon; right; exact Hy].
Qed.

Lemma qp_prod_app : forall u v : list (list Q),
  qp_eq (qp_prod (u ++ v)) (qp_mul (qp_prod u) (qp_prod v)).
Proof.
  induction u as [|p u' IH]; intro v; cbn [app qp_prod]; [ring | rewrite IH; ring].
Qed.

(** ★★ MASTER CONSTRUCTIVE SPECIFICATION OF Phi_N(x) FOR ALL N >= 1 *)
Theorem cyclotomic_master_spec : forall N : nat,
  (1 <= N)%nat ->
  qp_monic (cyclotomic N) (totient N) /\
  qp_eq (qp_mul (qp_prod (map cyclotomic (proper_divisors N))) (cyclotomic N)) (poly_xn_m1 N) /\
  qp_eq (qp_prod (map cyclotomic (divisors_of N))) (poly_xn_m1 N).
Proof.
  intro N; induction N as [N IH] using lt_wf_ind; intro HN.
  assert (IH_mon : forall d, (1 <= d)%nat -> (d < N)%nat -> qp_monic (cyclotomic d) (totient d))
    by (intros d Hd1 Hd2; exact (proj1 (IH d Hd2 Hd1))).
  assert (IH_div_all : forall d, (1 <= d)%nat -> (d < N)%nat ->
            qp_eq (qp_prod (map cyclotomic (divisors_of d))) (poly_xn_m1 d))
    by (intros d Hd1 Hd2; exact (proj2 (proj2 (IH d Hd2 Hd1)))).
  (* Every Phi_d (d < N) divides x^d - 1 *)
  assert (Hphi_div_xd : forall d, (1 <= d)%nat -> (d < N)%nat -> qp_divides (cyclotomic d) (poly_xn_m1 d)).
  { intros d Hd1 Hd2.
    destruct (IH d Hd2 Hd1) as [_ [Hpr _]].
    exists (qp_prod (map cyclotomic (proper_divisors d))); symmetry; exact Hpr. }
  (* Pairwise coprimality of Phi_d1 and Phi_d2 for 1 <= d1, d2 < N, d1 <> d2 *)
  assert (Hcop_lt : forall d1 d2,
    (1 <= d1)%nat -> (d1 < N)%nat -> (1 <= d2)%nat -> (d2 < N)%nat -> d1 <> d2 ->
    qp_coprime (cyclotomic d1) (cyclotomic d2)).
  { assert (Hord : forall a b,
      (1 <= a)%nat -> (a < b)%nat -> (b < N)%nat -> qp_coprime (cyclotomic a) (cyclotomic b)).
    { intros a b Ha1 Hab HbN.
      destruct (IH_mon a Ha1 ltac:(lia)) as [Hla _].
      apply qp_coprime_from_unit_gcd; [lia |].
      intros h Hha Hhb.
      assert (Hxa : qp_divides h (poly_xn_m1 a))
        by (eapply qp_divides_trans; [exact Hha | apply Hphi_div_xd; lia]).
      assert (Hxb : qp_divides h (poly_xn_m1 b))
        by (eapply qp_divides_trans; [exact Hhb | apply Hphi_div_xd; lia]).
      pose proof (common_div_xn_m1_gcd b a h Hxa Hxb) as Hxg.
      set (g := Nat.gcd a b) in *.
      assert (Hg_pos : (1 <= g)%nat).
      { destruct (Nat.eq_dec g 0) as [Hg0 | Hgnz]; [| lia].
        unfold g in Hg0; apply Nat.gcd_eq_0_l in Hg0; lia. }
      assert (Hg_le_a : (g <= a)%nat).
      { pose proof (Nat.gcd_divide_l a b) as [qa Hqa]; fold g in Hqa; destruct qa; lia. }
      assert (Hg_lt_b : (g < b)%nat) by lia.
      pose proof (Nat.gcd_divide_r a b) as [qb Hqb]; fold g in Hqb.
      (* x^g - 1 divides Pprop(b) because divisors_of g is a sublist of proper_divisors b *)
      assert (Hxg_pprop : qp_divides (poly_xn_m1 g) (qp_prod (map cyclotomic (proper_divisors b)))).
      { eapply (proj1 (qp_divides_compat _ _ _ _ (IH_div_all g Hg_pos ltac:(lia)) (reflexivity _))).
        apply qp_prod_sublist_divides; [apply divisors_of_nodup |].
        intros k Hk; apply (proj1 (divisors_of_spec g k Hg_pos)) in Hk.
        destruct Hk as [Hk1 [Hkg Hkmod]].
        apply proper_divisors_spec; split; [exact Hk1 | split; [lia |]].
        apply Nat.Lcm0.mod_divide in Hkmod; apply Nat.Lcm0.mod_divide.
        destruct Hkmod as [qk Hqk]; exists (qb * qk)%nat; nia. }
      assert (Hh_pprop : qp_divides h (qp_prod (map cyclotomic (proper_divisors b))))
        by (eapply qp_divides_trans; [exact Hxg | exact Hxg_pprop]).
      destruct Hh_pprop as [k1 Hk1]; destruct Hhb as [k2 Hk2].
      destruct (IH b HbN ltac:(lia)) as [_ [Hpb _]].
      assert (Hsq : qp_divides (qp_mul h h) (poly_xn_m1 b)).
      { exists (qp_mul k1 k2); rewrite <- Hpb, Hk1, Hk2; ring. }
      rewrite (xn_m1_squarefree b h ltac:(lia) Hsq); lia. }
    intros d1 d2 Hd1 Hd1N Hd2 Hd2N Hne.
    destruct (Nat.lt_trichotomy d1 d2) as [Hlt | [Heq | Hgt]]; [| congruence |].
    - exact (Hord d1 d2 Hd1 Hlt Hd2N).
    - destruct (Hord d2 d1 Hd2 Hgt Hd1N) as [u [v Huv]]; exists v, u; rewrite <- Huv; ring. }
  (* Now prove Pprop(N) divides x^N - 1 *)
  set (Pprop := qp_prod (map cyclotomic (proper_divisors N))).
  assert (HPprop_mon : qp_monic Pprop (list_nat_sum (map totient (proper_divisors N)))).
  { unfold Pprop; apply qp_monic_prod_list; intros d Hd; apply proper_divisors_spec in Hd.
    apply IH_mon; lia. }
  assert (HPprop_div : qp_divides Pprop (poly_xn_m1 N)).
  { unfold Pprop; apply qp_pairwise_coprime_prod_divides.
    - apply proper_divisors_nodup.
    - intros d Hd; apply proper_divisors_spec in Hd.
      destruct (IH_mon d ltac:(lia) ltac:(lia)) as [Hl _]; lia.
    - intros d1 d2 Hd1 Hd2 Hne; apply proper_divisors_spec in Hd1; apply proper_divisors_spec in Hd2.
      apply Hcop_lt; lia.
    - intros d Hd; apply proper_divisors_spec in Hd; destruct Hd as [Hd1 [HdN Hmod]].
      eapply qp_divides_trans; [apply Hphi_div_xd; lia |].
      apply Nat.Lcm0.mod_divide in Hmod; destruct Hmod as [qN HqN].
      rewrite HqN, Nat.mul_comm; apply poly_xn_m1_div_mult. }
  destruct HPprop_mon as [Hlen_P Htop_P].
  pose proof (fp_divmod_spec Q_field Qeq_dec (poly_xn_m1 N) Pprop ltac:(change (1 <= qp_len Pprop)%nat; lia)) as Hdm.
  change (fp_divmod Q_field Qeq_dec (poly_xn_m1 N) Pprop) with (qp_divmod (poly_xn_m1 N) Pprop) in Hdm.
  rewrite (cyclotomic_unfold N HN); fold Pprop.
  destruct (qp_divmod (poly_xn_m1 N) Pprop) as [q r] eqn:Edm; cbn [fst].
  destruct Hdm as [Hqr Hlen_r].
  (* Since Pprop divides poly_xn_m1 N, remainder r must be []! *)
  assert (Hr0 : qp_eq r []).
  { destruct HPprop_div as [k Hk].
    assert (Hr_mul : qp_eq r (qp_mul (qp_sub k q) Pprop)).
    { change (qp_eq (poly_xn_m1 N) (qp_add (qp_mul q Pprop) r)) in Hqr.
      rewrite Hqr in Hk.
      transitivity (qp_sub (qp_add (qp_mul q Pprop) r) (qp_mul q Pprop)); [ring | rewrite Hk; ring]. }
    destruct (Nat.eq_dec (qp_len (qp_sub k q)) 0) as [Hz | Hnz].
    - pose proof (proj1 (qp_len_zero_iff _) Hz) as H0.
      rewrite Hr_mul, H0; ring.
    - exfalso.
      destruct (qp_len (qp_sub k q)) as [|dk] eqn:Hdk; [lia |].
      pose proof (qp_len_mul_nonzero (qp_sub k q) Pprop dk _ Hdk Hlen_P) as Hlm.
      rewrite <- (qp_len_compat _ _ Hr_mul) in Hlm.
      change (qp_len r < qp_len Pprop)%nat in Hlen_r; lia. }
  assert (Hprod_eq : qp_eq (qp_mul Pprop q) (poly_xn_m1 N)).
  { change (qp_eq (poly_xn_m1 N) (qp_add (qp_mul q Pprop) r)) in Hqr.
    symmetry; rewrite Hqr, Hr0; ring. }
  (* Degree accounting via totient_divisor_sum! *)
  pose proof (totient_divisor_sum N HN) as Htot_sum.
  rewrite (divisors_of_split N HN), map_app in Htot_sum.
  assert (Hsum_app : forall a b, list_nat_sum (a ++ b) = (list_nat_sum a + list_nat_sum b)%nat).
  { induction a as [|x xs IHa]; intro b; simpl; [reflexivity | rewrite IHa; lia]. }
  rewrite Hsum_app in Htot_sum; cbn [map list_nat_sum] in Htot_sum.
  pose proof (totient_pos N HN) as Htot_pos.
  set (dp := list_nat_sum (map totient (proper_divisors N))) in *.
  destruct (poly_xn_m1_monic N HN) as [Hlen_xn Htop_xn].
  assert (Hq_mon : qp_monic q (totient N)).
  { destruct (qp_len q) as [|dq] eqn:Hlq.
    - exfalso; pose proof (proj1 (qp_len_zero_iff q) Hlq) as Hq0.
      assert (Hxn0 : qp_eq (poly_xn_m1 N) []) by (rewrite <- Hprod_eq, Hq0; ring).
      rewrite (qp_len_compat _ _ Hxn0) in Hlen_xn; change (qp_len []) with 0%nat in Hlen_xn; lia.
    - pose proof (qp_len_mul_nonzero Pprop q dp dq Hlen_P Hlq) as Hlm.
      rewrite (qp_len_compat _ _ Hprod_eq), Hlen_xn in Hlm.
      assert (Hdq : dq = totient N) by lia; subst dq.
      split; [exact Hlq |].
      destruct (qp_mul_coeff_top Pprop q dp (totient N) ltac:(lia) ltac:(lia)) as [Htop _].
      assert (Hc_eq : qp_coeff (qp_mul Pprop q) (dp + totient N) == qp_coeff (poly_xn_m1 N) N).
      { replace (dp + totient N)%nat with N by lia; exact (Hprod_eq N). }
      rewrite Htop, Htop_P, Htop_xn in Hc_eq.
      lra. }
  split; [exact Hq_mon | split; [exact Hprod_eq |]].
  rewrite (divisors_of_split N HN), map_app, qp_prod_app.
  fold Pprop; cbn [map]; rewrite (cyclotomic_unfold N HN); fold Pprop.
  rewrite Edm; cbn [qp_prod fst].
  transitivity (qp_mul Pprop q); [ring | exact Hprod_eq].
Qed.

Lemma cyclotomic_monic : forall N : nat,
  (1 <= N)%nat -> qp_monic (cyclotomic N) (totient N).
Proof. intros N HN; exact (proj1 (cyclotomic_master_spec N HN)). Qed.

Lemma cyclotomic_divisor_product : forall N : nat,
  (1 <= N)%nat -> qp_eq (qp_prod (map cyclotomic (divisors_of N))) (poly_xn_m1 N).
Proof. intros N HN; exact (proj2 (proj2 (cyclotomic_master_spec N HN))). Qed.

Lemma qp_mul_cancel_monic_l : forall p a b : list Q, forall dp : nat,
  qp_monic p dp -> qp_eq (qp_mul p a) (qp_mul p b) -> qp_eq a b.
Proof.
  intros p a b dp [Hlp _] Heq.
  assert (H0 : qp_eq (qp_mul p (qp_sub a b)) [])
    by (transitivity (qp_sub (qp_mul p a) (qp_mul p b)); [ring | rewrite Heq; ring]).
  destruct (qp_len (qp_sub a b)) as [|ds] eqn:Hls.
  - pose proof (proj1 (qp_len_zero_iff _) Hls) as Hs0.
    transitivity (qp_add (qp_sub a b) b); [ring | rewrite Hs0; ring].
  - exfalso.
    pose proof (qp_len_mul_nonzero p (qp_sub a b) dp ds Hlp Hls) as Hlm.
    rewrite (qp_len_compat _ _ H0) in Hlm; change (qp_len []) with 0%nat in Hlm; lia.
Qed.

(** Explicit power-of-two formula: Phi_{2^(k+1)}(x) = x^(2^k) + 1 for ALL k *)
Theorem cyclotomic_pow2_succ : forall k : nat,
  qp_eq (cyclotomic (pow2 (S k))) (qp_add (qp_monom (pow2 k) 1) [1]).
Proof.
  intro k.
  pose proof (pow2_pos k) as Hpk.
  assert (HN1 : (1 <= pow2 (S k))%nat) by (cbn [pow2]; lia).
  assert (Hpd_eq : proper_divisors (pow2 (S k)) = divisors_of (pow2 k)).
  { apply strongly_sorted_lt_eq.
    - unfold proper_divisors; apply filter_strongly_sorted, seq_strongly_sorted.
    - unfold divisors_of; apply filter_strongly_sorted, seq_strongly_sorted.
    - intro d; rewrite proper_divisors_spec, (divisors_of_spec (pow2 k) d ltac:(lia)).
      cbn [pow2]; split; intros [Hd1 [Hd2 Hmod]].
      + split; [exact Hd1 | split; [| ]].
        * (* If d | 2 * 2^k and d < 2 * 2^k, then d <= 2^k! *)
          apply Nat.Lcm0.mod_divide in Hmod; destruct Hmod as [q Hq].
          destruct q as [|[|q']]; lia.
        * (* Moreover d divides 2^k! Let's prove every divisor <= 2^k of 2^(k+1) divides 2^k by induction on k *)
          clear HN1 Hpk; revert d Hd1 Hd2 Hmod.
          induction k as [|k' IHk]; intros d Hd1 Hd2 Hmod.
          -- cbn [pow2] in *; assert (d = 1)%nat by lia; subst d; reflexivity.
          -- cbn [pow2] in *.
             destruct (Nat.Even_or_Odd d) as [[m Hm] | [m Hm]].
             ++ subst d; assert (Hm1 : (1 <= m)%nat) by lia.
                assert (Hm2 : (m < 2 * pow2 k')%nat) by lia.
                apply Nat.Lcm0.mod_divide in Hmod; destruct Hmod as [q Hq].
                assert (Hmod' : ((2 * pow2 k') mod m = 0)%nat)
                  by (apply Nat.Lcm0.mod_divide; exists q; nia).
                pose proof (IHk m Hm1 Hm2 Hmod') as Hmk.
                apply Nat.Lcm0.mod_divide in Hmk; destruct Hmk as [r Hr].
                apply Nat.Lcm0.mod_divide; exists r; nia.
             ++ (* Odd divisor of 2 * 2 * pow2 k' must be 1! *)
                apply Nat.Lcm0.mod_divide in Hmod; destruct Hmod as [q Hq].
                assert (Hd1_eq : d = 1%nat).
                { clear IHk Hd2; revert d m q Hd1 Hm Hq.
                  set (M := (2 * (2 * pow2 k'))%nat).
                  assert (HM_pow : exists e, M = pow2 e) by (exists (S (S k')); reflexivity).
                  destruct HM_pow as [e He]; rewrite He; clear He M.
                  induction e as [|e' IHe]; intros d m q Hd1 Hm Hq; cbn [pow2] in Hq.
                  - nia.
                  - (* q * (2m + 1) = 2 * pow2 e' => q must be even *)
                    destruct (Nat.Even_or_Odd q) as [[q' Hq'] | [q' Hq']]; [| nia].
                    apply (IHe d m q' Hd1 Hm); nia. }
                rewrite Hd1_eq; apply Nat.mod_1_r.
      + split; [exact Hd1 | split; [lia |]].
        apply Nat.Lcm0.mod_divide in Hmod; destruct Hmod as [q Hq].
        apply Nat.Lcm0.mod_divide; exists (2 * q)%nat; lia. }
  destruct (cyclotomic_master_spec (pow2 (S k)) HN1) as [_ [Hpr _]].
  rewrite Hpd_eq, (cyclotomic_divisor_product (pow2 k) ltac:(lia)) in Hpr.
  assert (Hdiff_sq : qp_eq (qp_mul (poly_xn_m1 (pow2 k)) (qp_add (qp_monom (pow2 k) 1) [1]))
                           (poly_xn_m1 (pow2 (S k)))).
  { unfold poly_xn_m1; cbn [pow2].
    transitivity (qp_sub (qp_mul (qp_monom (pow2 k) 1) (qp_monom (pow2 k) 1)) [1]); [ring |].
    rewrite qp_monom_add; replace (pow2 k + pow2 k)%nat with (2 * pow2 k)%nat by lia; reflexivity. }
  apply (qp_mul_cancel_monic_l (poly_xn_m1 (pow2 k)) _ _ (pow2 k)
           (poly_xn_m1_monic (pow2 k) ltac:(lia))).
  rewrite Hpr, Hdiff_sq; reflexivity.
Qed.

(** Concrete vm_compute verification of classical cyclotomic polynomials *)
Lemma cyclotomic_concrete_catalog :
  cyclotomic 1 = [- (1); 1] /\
  cyclotomic 2 = [1; 1] /\
  cyclotomic 3 = [1; 1; 1] /\
  cyclotomic 4 = [1; 0; 1] /\
  cyclotomic 5 = [1; 1; 1; 1; 1] /\
  cyclotomic 6 = [1; - (1); 1] /\
  cyclotomic 8 = [1; 0; 0; 0; 1] /\
  cyclotomic 12 = [1; 0; - (1); 0; 1].
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ---- Palindromicity of Phi_N (N >= 2) ---- *)

Fixpoint qp_rev_poly_aux (d k : nat) (p : list Q) : list Q :=
  match k with
  | 0%nat => []
  | S k' => qp_add (qp_rev_poly_aux d k' p) (qp_monom k' (qp_coeff p (d - k')))
  end.

Definition qp_rev_poly (d : nat) (p : list Q) : list Q := qp_rev_poly_aux d (S d) p.

Lemma qp_coeff_rev_poly : forall d p i,
  qp_coeff (qp_rev_poly d p) i == (if (i <=? d)%nat then qp_coeff p (d - i)%nat else 0).
Proof.
  intros d p i; unfold qp_rev_poly.
  assert (Haux : forall k, (k <= S d)%nat ->
    qp_coeff (qp_rev_poly_aux d k p) i ==
    (if (i <? k)%nat then qp_coeff p (d - i)%nat else 0)).
  { induction k as [|k' IH]; intro Hk.
    - cbn [qp_rev_poly_aux Nat.ltb]; unfold qp_coeff, fp_coeff; destruct i; reflexivity.
    - cbn [qp_rev_poly_aux]; unfold qp_coeff, qp_add, qp_monom.
      rewrite fp_coeff_add, fp_coeff_monom.
      change (fp_coeff Q_field (qp_rev_poly_aux d k' p) i) with (qp_coeff (qp_rev_poly_aux d k' p) i).
      rewrite (IH ltac:(lia)).
      destruct (Nat.eq_dec i k') as [-> | Hne].
      + assert (E1 : (k' <? k')%nat = false) by (apply Nat.ltb_irrefl).
        assert (E2 : (k' <=? d)%nat = true) by (apply Nat.leb_le; lia).
        assert (E3 : (k' <? S k')%nat = true) by (apply Nat.ltb_lt; lia).
        rewrite E1, E3; change (0 + qp_coeff p (d - k') == qp_coeff p (d - k')); ring.
      + destruct (i <? k')%nat eqn:Elt.
        * apply Nat.ltb_lt in Elt.
          assert (E3 : (i <? S k')%nat = true) by (apply Nat.ltb_lt; lia).
          rewrite E3; change (qp_coeff p (d - i) + 0 == qp_coeff p (d - i)); ring.
        * apply Nat.ltb_ge in Elt.
          assert (E3 : (i <? S k')%nat = false) by (apply Nat.ltb_ge; lia).
          rewrite E3; change (0 + 0 == 0); ring. }
  rewrite (Haux (S d) (Nat.le_refl _)).
  destruct (i <=? d)%nat eqn:Ele; [apply Nat.leb_le in Ele | apply Nat.leb_gt in Ele].
  - assert (E : (i <? S d)%nat = true) by (apply Nat.ltb_lt; lia); rewrite E; reflexivity.
  - assert (E : (i <? S d)%nat = false) by (apply Nat.ltb_ge; lia); rewrite E; reflexivity.
Qed.

Lemma qp_rev_poly_compat : forall d p q,
  qp_eq p q -> qp_eq (qp_rev_poly d p) (qp_rev_poly d q).
Proof.
  intros d p q Heq i.
  change (qp_coeff (qp_rev_poly d p) i == qp_coeff (qp_rev_poly d q) i).
  rewrite !qp_coeff_rev_poly; destruct (i <=? d)%nat; [exact (Heq (d - i)%nat) | reflexivity].
Qed.

#[local] Instance qp_rev_poly_proper (d : nat) :
  Proper (qp_eq ==> qp_eq) (qp_rev_poly d) := qp_rev_poly_compat d.

Lemma qp_rev_poly_add : forall d p q,
  qp_eq (qp_rev_poly d (qp_add p q)) (qp_add (qp_rev_poly d p) (qp_rev_poly d q)).
Proof.
  intros d p q i.
  change (qp_coeff (qp_rev_poly d (qp_add p q)) i ==
          fp_coeff Q_field (qp_add (qp_rev_poly d p) (qp_rev_poly d q)) i).
  unfold qp_add; rewrite fp_coeff_add.
  change (qp_coeff (qp_rev_poly d (fp_add Q_field p q)) i ==
          qp_coeff (qp_rev_poly d p) i + qp_coeff (qp_rev_poly d q) i).
  rewrite !qp_coeff_rev_poly.
  destruct (i <=? d)%nat;
    [unfold qp_coeff; rewrite fp_coeff_add; reflexivity | change (0 == 0 + 0); ring].
Qed.

Lemma qp_rev_poly_monom : forall d k c,
  (k <= d)%nat ->
  qp_eq (qp_rev_poly d (qp_monom k c)) (qp_monom (d - k) c).
Proof.
  intros d k c Hkd i.
  change (qp_coeff (qp_rev_poly d (qp_monom k c)) i ==
          fp_coeff Q_field (qp_monom (d - k) c) i).
  rewrite qp_coeff_rev_poly; unfold qp_monom; rewrite (fp_coeff_monom Q_field (d - k) c i).
  destruct (i <=? d)%nat eqn:E; [apply Nat.leb_le in E | apply Nat.leb_gt in E].
  - unfold qp_coeff; rewrite (fp_coeff_monom Q_field k c (d - i)).
    destruct (Nat.eq_dec (d - i) k) as [He1 | Hne1];
      destruct (Nat.eq_dec i (d - k)) as [He2 | Hne2]; try reflexivity; lia.
  - destruct (Nat.eq_dec i (d - k)) as [He | _]; [lia | reflexivity].
Qed.

Lemma qp_rev_poly_monom_mul : forall da db k c b,
  (k <= da)%nat -> (qp_len b <= S db)%nat ->
  qp_eq (qp_rev_poly (da + db) (qp_mul (qp_monom k c) b))
        (qp_mul (qp_monom (da - k) c) (qp_rev_poly db b)).
Proof.
  intros da db k c b Hka Hb i.
  pose proof (proj1 (qp_len_le_iff b (S db)) Hb) as Hb0.
  change (qp_coeff (qp_rev_poly (da + db) (qp_mul (qp_monom k c) b)) i ==
          fp_coeff Q_field (qp_mul (qp_monom (da - k) c) (qp_rev_poly db b)) i).
  rewrite qp_coeff_rev_poly; unfold qp_mul, qp_monom, qp_coeff.
  rewrite (fp_coeff_mul_monom Q_field (da - k) c (qp_rev_poly db b) i).
  destruct (i <=? da + db)%nat eqn:E1; [apply Nat.leb_le in E1 | apply Nat.leb_gt in E1].
  - rewrite (fp_coeff_mul_monom Q_field k c b (da + db - i)).
    destruct (i <? da - k)%nat eqn:E4; [apply Nat.ltb_lt in E4 | apply Nat.ltb_ge in E4].
    + destruct (da + db - i <? k)%nat eqn:E2; [reflexivity |].
      apply Nat.ltb_ge in E2.
      change (fp_coeff Q_field b (da + db - i - k)) with (qp_coeff b (da + db - i - k)).
      rewrite (Hb0 (da + db - i - k)%nat ltac:(lia)); change (c * 0 == 0); ring.
    + change (fp_coeff Q_field (qp_rev_poly db b) (i - (da - k)))
        with (qp_coeff (qp_rev_poly db b) (i - (da - k))).
      rewrite qp_coeff_rev_poly.
      destruct (da + db - i <? k)%nat eqn:E2; [apply Nat.ltb_lt in E2 | apply Nat.ltb_ge in E2].
      * assert (E3 : (i - (da - k) <=? db)%nat = false) by (apply Nat.leb_gt; lia).
        rewrite E3; change (0 == c * 0); ring.
      * assert (E3 : (i - (da - k) <=? db)%nat = true) by (apply Nat.leb_le; lia).
        rewrite E3; replace (da + db - i - k)%nat with (db - (i - (da - k)))%nat by lia.
        reflexivity.
  - assert (E4 : (i <? da - k)%nat = false) by (apply Nat.ltb_ge; lia).
    rewrite E4.
    change (fp_coeff Q_field (qp_rev_poly db b) (i - (da - k)))
      with (qp_coeff (qp_rev_poly db b) (i - (da - k))).
    rewrite qp_coeff_rev_poly.
    assert (E3 : (i - (da - k) <=? db)%nat = false) by (apply Nat.leb_gt; lia).
    rewrite E3; change (0 == c * 0); ring.
Qed.

Lemma qp_poly_monom_expand : forall d a,
  (qp_len a <= S d)%nat ->
  qp_eq a (qp_rev_poly d (qp_rev_poly d a)).
Proof.
  intros d a Ha i.
  pose proof (proj1 (qp_len_le_iff a (S d)) Ha) as Ha0.
  change (qp_coeff a i == qp_coeff (qp_rev_poly d (qp_rev_poly d a)) i).
  rewrite qp_coeff_rev_poly.
  destruct (i <=? d)%nat eqn:E; [apply Nat.leb_le in E | apply Nat.leb_gt in E].
  - rewrite qp_coeff_rev_poly.
    assert (E2 : (d - i <=? d)%nat = true) by (apply Nat.leb_le; lia).
    rewrite E2; replace (d - (d - i))%nat with i by lia; reflexivity.
  - exact (Ha0 i ltac:(lia)).
Qed.

Lemma qp_rev_poly_mul : forall da db a b,
  (qp_len a <= S da)%nat -> (qp_len b <= S db)%nat ->
  qp_eq (qp_rev_poly (da + db) (qp_mul a b)) (qp_mul (qp_rev_poly da a) (qp_rev_poly db b)).
Proof.
  intros da db a b Ha Hb.
  pose (ar := qp_rev_poly da a).
  assert (Ha_exp : qp_eq a (qp_rev_poly_aux da (S da) ar))
    by exact (qp_poly_monom_expand da a Ha).
  rewrite (qp_rev_poly_compat (da + db) _ _ (qp_mul_compat _ _ b b Ha_exp (reflexivity _))).
  rewrite (qp_mul_compat _ _ (qp_rev_poly db b) (qp_rev_poly db b)
             (qp_rev_poly_compat da _ _ Ha_exp) (reflexivity _)).
  assert (Hstep : forall m, (m <= S da)%nat ->
    qp_eq (qp_rev_poly (da + db) (qp_mul (qp_rev_poly_aux da m ar) b))
          (qp_mul (qp_rev_poly da (qp_rev_poly_aux da m ar)) (qp_rev_poly db b))).
  { induction m as [|m' IHm]; intro Hm; cbn [qp_rev_poly_aux].
    - transitivity (qp_rev_poly (da + db) []);
        [apply qp_rev_poly_compat; ring |].
      assert (Hr0 : forall d, qp_eq (qp_rev_poly d []) []).
      { intros d j; change (qp_coeff (qp_rev_poly d []) j == 0).
        rewrite qp_coeff_rev_poly; destruct (j <=? d)%nat;
          [unfold qp_coeff, fp_coeff; destruct (d - j)%nat; reflexivity | reflexivity]. }
      rewrite (Hr0 (da + db)%nat), (Hr0 da); ring.
    - transitivity (qp_rev_poly (da + db)
                     (qp_add (qp_mul (qp_rev_poly_aux da m' ar) b)
                             (qp_mul (qp_monom m' (qp_coeff ar (da - m'))) b)));
        [apply qp_rev_poly_compat; ring |].
      rewrite qp_rev_poly_add, (IHm ltac:(lia)).
      rewrite (qp_rev_poly_monom_mul da db m' (qp_coeff ar (da - m')) b ltac:(lia) Hb).
      rewrite qp_rev_poly_add, (qp_rev_poly_monom da m' (qp_coeff ar (da - m')) ltac:(lia)).
      ring. }
  exact (Hstep (S da) (Nat.le_refl _)).
Qed.

Lemma qp_rev_xn_m1 : forall N : nat,
  (1 <= N)%nat -> qp_eq (qp_rev_poly N (poly_xn_m1 N)) (qp_opp (poly_xn_m1 N)).
Proof.
  intros N HN i.
  change (qp_coeff (qp_rev_poly N (poly_xn_m1 N)) i ==
          fp_coeff Q_field (qp_opp (poly_xn_m1 N)) i).
  rewrite qp_coeff_rev_poly.
  destruct (i <=? N)%nat eqn:Ele; [apply Nat.leb_le in Ele | apply Nat.leb_gt in Ele];
  unfold qp_opp, poly_xn_m1, qp_sub, fp_sub, qp_coeff, qp_monom.
  - rewrite fp_coeff_opp, !fp_coeff_add, !fp_coeff_opp,
            (fp_coeff_monom Q_field N 1 (N - i)), (fp_coeff_monom Q_field N 1 i).
    destruct (Nat.eq_dec i 0) as [-> | Hi0].
    + rewrite Nat.sub_0_r; destruct (Nat.eq_dec N N); [| congruence]; destruct (Nat.eq_dec 0 N); [lia |].
      destruct N as [|N']; [lia |]; simpl; destruct N'; simpl;
      change (1 + - 0 == - (0 + - 1)); ring.
    + destruct (Nat.eq_dec i N) as [-> | HiN].
      * replace (N - N)%nat with 0%nat by lia.
        destruct (Nat.eq_dec 0 N); [lia |]; destruct (Nat.eq_dec N N); [| congruence].
        destruct N as [|N']; [lia |]; simpl; destruct N'; simpl;
        change (0 + - 1 == - (1 + - 0)); ring.
      * destruct (Nat.eq_dec (N - i) N); [lia |]; destruct (Nat.eq_dec i N); [congruence |].
        assert (Hni : (N - i)%nat <> 0%nat) by lia.
        destruct (N - i)%nat as [|ni']; [congruence |]; destruct i as [|i']; [congruence |];
        simpl; destruct ni'; destruct i'; simpl;
        change (0 + - 0 == - (0 + - 0)); ring.
  - rewrite fp_coeff_opp, fp_coeff_add, fp_coeff_opp, (fp_coeff_monom Q_field N 1 i).
    destruct (Nat.eq_dec i N); [lia |]; destruct i as [|i']; [lia |]; simpl; destruct i'; simpl;
    change (0 == - (0 + - 0)); ring.
Qed.

(** ★ PALINDROMICITY OF ALL CYCLOTOMIC POLYNOMIALS Phi_N (N >= 2) *)
Theorem cyclotomic_palindromic : forall N : nat,
  (2 <= N)%nat ->
  qp_eq (qp_rev_poly (totient N) (cyclotomic N)) (cyclotomic N).
Proof.
  intro N; induction N as [N IH] using lt_wf_ind; intro HN2.
  assert (H1_in : In 1%nat (proper_divisors N)).
  { apply proper_divisors_spec; split; [lia | split; [lia | apply Nat.mod_1_r]]. }
  assert (Hpd_split : proper_divisors N = 1%nat :: filter (fun d => (2 <=? d)%nat) (proper_divisors N)).
  { apply strongly_sorted_lt_eq.
    - unfold proper_divisors; apply filter_strongly_sorted, seq_strongly_sorted.
    - constructor.
      + apply filter_strongly_sorted; unfold proper_divisors; apply filter_strongly_sorted, seq_strongly_sorted.
      + rewrite Forall_forall; intros d Hd; apply filter_In in Hd; destruct Hd as [_ Hb];
        apply Nat.leb_le in Hb; lia.
    - intro d; cbn [In]; rewrite filter_In; split.
      + intro Hd; pose proof (proj1 (proper_divisors_spec N d) Hd) as [Hd1 _].
        destruct (Nat.eq_dec d 1) as [-> | Hne]; [left; reflexivity | right; split; [exact Hd | apply Nat.leb_le; lia]].
      + intros [<- | [Hd _]]; [exact H1_in | exact Hd]. }
  set (rest := filter (fun d => (2 <=? d)%nat) (proper_divisors N)).
  set (Prest := qp_prod (map cyclotomic rest)).
  set (drest := list_nat_sum (map totient rest)).
  assert (HPrest_mon : qp_monic Prest drest).
  { unfold Prest, drest; apply qp_monic_prod_list; intros d Hd; apply filter_In in Hd.
    destruct Hd as [Hd _]; apply proper_divisors_spec in Hd; apply cyclotomic_monic; lia. }
  assert (HPrest_pal : qp_eq (qp_rev_poly drest Prest) Prest).
  { unfold Prest, drest; clear Hpd_split HPrest_mon.
    assert (Hfa : Forall (fun d => (2 <= d)%nat /\ (d < N)%nat) rest).
    { apply Forall_forall; intros d Hd; unfold rest in Hd; rewrite filter_In in Hd.
      destruct Hd as [Hd Hb]; apply proper_divisors_spec in Hd; apply Nat.leb_le in Hb; lia. }
    induction Hfa as [|d ds [Hd2 HdN] Hfa' IHds]; simpl.
    - intro i; change (qp_coeff (qp_rev_poly 0 [1]) i == fp_coeff Q_field [1] i).
      rewrite qp_coeff_rev_poly; destruct i; simpl; reflexivity.
    - destruct (cyclotomic_monic d ltac:(lia)) as [Hld _].
      assert (Hmon_ds : qp_monic (qp_prod (map cyclotomic ds)) (list_nat_sum (map totient ds))).
      { apply qp_monic_prod_list; intros x Hx; rewrite Forall_forall in Hfa'.
        destruct (Hfa' x Hx) as [Hx2 _]; apply cyclotomic_monic; lia. }
      destruct Hmon_ds as [Hlds _].
      rewrite (qp_rev_poly_mul (totient d) (list_nat_sum (map totient ds))
                 (cyclotomic d) (qp_prod (map cyclotomic ds)) ltac:(lia) ltac:(lia)).
      rewrite (IH d HdN Hd2), IHds; reflexivity. }
  destruct (cyclotomic_master_spec N ltac:(lia)) as [[Hlen_phi _] [Hpr _]].
  rewrite Hpd_split in Hpr; cbn [map qp_prod] in Hpr; fold rest Prest in Hpr.
  (* Note: totient 1 + drest + totient N = N *)
  pose proof (totient_divisor_sum N ltac:(lia)) as Htot_sum.
  rewrite (divisors_of_split N ltac:(lia)), Hpd_split, map_app in Htot_sum.
  assert (Hsum_app : forall a b, list_nat_sum (a ++ b) = (list_nat_sum a + list_nat_sum b)%nat)
    by (induction a as [|x xs IHa]; intro b; simpl; [reflexivity | rewrite IHa; lia]).
  rewrite Hsum_app in Htot_sum; cbn [map list_nat_sum] in Htot_sum; fold rest drest in Htot_sum.
  assert (Ht1 : totient 1 = 1%nat) by reflexivity.
  rewrite Ht1 in Htot_sum.
  assert (Hc1 : qp_eq (cyclotomic 1) (poly_xn_m1 1)).
  { vm_compute; intro i; destruct i as [|[|i']]; reflexivity. }
  destruct HPrest_mon as [Hlen_Pr Htop_Pr].
  destruct (cyclotomic_monic 1 ltac:(lia)) as [Hlen_c1 _]; rewrite Ht1 in Hlen_c1.
  (* Apply qp_rev_poly N to Hpr: (cyclotomic 1 * Prest) * cyclotomic N == poly_xn_m1 N *)
  assert (Hrev_lhs :
    qp_eq (qp_rev_poly N (qp_mul (qp_mul (cyclotomic 1) Prest) (cyclotomic N)))
          (qp_rev_poly N (poly_xn_m1 N)))
    by (apply qp_rev_poly_compat; exact Hpr).
  replace N with ((1 + drest) + totient N)%nat in Hrev_lhs at 1 by lia.
  assert (Hlen_1P : qp_len (qp_mul (cyclotomic 1) Prest) = S (1 + drest))
    by exact (qp_len_mul_nonzero (cyclotomic 1) Prest 1 drest Hlen_c1 Hlen_Pr).
  rewrite (qp_rev_poly_mul (1 + drest) (totient N) (qp_mul (cyclotomic 1) Prest) (cyclotomic N) ltac:(lia) ltac:(lia)) in Hrev_lhs.
  rewrite (qp_rev_poly_mul 1 drest (cyclotomic 1) Prest ltac:(lia) ltac:(lia)) in Hrev_lhs.
  rewrite (qp_rev_poly_compat 1 _ _ Hc1), (qp_rev_xn_m1 1 ltac:(lia)), HPrest_pal in Hrev_lhs.
  rewrite (qp_rev_xn_m1 N ltac:(lia)), <- Hpr, Hc1 in Hrev_lhs.
  (* Hrev_lhs: ((- poly_xn_m1 1) * Prest) * rev(Phi_N) == - (((poly_xn_m1 1) * Prest) * Phi_N) *)
  assert (Heq_pos :
    qp_eq (qp_mul (qp_mul (poly_xn_m1 1) Prest) (qp_rev_poly (totient N) (cyclotomic N)))
          (qp_mul (qp_mul (poly_xn_m1 1) Prest) (cyclotomic N))).
  { transitivity (qp_opp (qp_mul (qp_mul (qp_opp (poly_xn_m1 1)) Prest)
                                 (qp_rev_poly (totient N) (cyclotomic N))));
      [ring | rewrite Hrev_lhs; ring]. }
  apply (qp_mul_cancel_monic_l (qp_mul (poly_xn_m1 1) Prest) _ _ (1 + drest)).
  - apply qp_monic_mul; [apply poly_xn_m1_monic; lia | exact (conj Hlen_Pr Htop_Pr)].
  - exact Heq_pos.
Qed.

(* ===================================================================== *)
(*  PART II: UNIVERSAL CYCLOTOMIC CARRIER Q[x]/(Phi_N(x)), HERMITIAN     *)
(*           CONJUGATION, ORTHOGONALITY, INVERSION, PLANCHEREL, &        *)
(*           CYCLIC CONVOLUTION FOR ALL N >= 1                           *)
(* ===================================================================== *)

Notation Cyclo := (list Q).

Definition cyclo_eq (N : nat) (a b : Cyclo) : Prop :=
  kron_eq Q_field (cyclotomic N) a b.

Definition zeta : Cyclo := [0; 1].

Fixpoint c_pow (a : Cyclo) (m : nat) : Cyclo :=
  match m with
  | 0%nat => [1]
  | S m' => qp_mul a (c_pow a m')
  end.

Fixpoint c_sum (f : nat -> Cyclo) (n : nat) : Cyclo :=
  match n with
  | 0%nat => []
  | S n' => qp_add (c_sum f n') (f n')
  end.

#[local] Instance cyclo_eq_equiv (N : nat) : Equivalence (cyclo_eq N) :=
  Build_Equivalence (cyclo_eq N)
    (kron_eq_refl Q_field (cyclotomic N))
    (kron_eq_sym Q_field (cyclotomic N))
    (kron_eq_trans Q_field (cyclotomic N)).

Lemma qp_eq_implies_cyclo : forall N a b, qp_eq a b -> cyclo_eq N a b.
Proof. intros N a b H; exact (fp_eq_implies_kron Q_field (cyclotomic N) a b H). Qed.

Lemma cyclo_add_compat : forall N a a' b b',
  cyclo_eq N a a' -> cyclo_eq N b b' -> cyclo_eq N (qp_add a b) (qp_add a' b').
Proof. intros N; exact (kron_add_compat Q_field (cyclotomic N)). Qed.

Lemma cyclo_opp_compat : forall N a a',
  cyclo_eq N a a' -> cyclo_eq N (qp_opp a) (qp_opp a').
Proof. intros N; exact (kron_opp_compat Q_field (cyclotomic N)). Qed.

Lemma cyclo_sub_compat : forall N a a' b b',
  cyclo_eq N a a' -> cyclo_eq N b b' -> cyclo_eq N (qp_sub a b) (qp_sub a' b').
Proof.
  intros N a a' b b' Ha Hb; unfold qp_sub, fp_sub.
  apply cyclo_add_compat; [exact Ha | apply cyclo_opp_compat; exact Hb].
Qed.

Lemma cyclo_mul_compat : forall N a a' b b',
  cyclo_eq N a a' -> cyclo_eq N b b' -> cyclo_eq N (qp_mul a b) (qp_mul a' b').
Proof. intros N; exact (kron_mul_compat Q_field (cyclotomic N)). Qed.

#[local] Instance cyclo_add_proper (N : nat) :
  Proper (cyclo_eq N ==> cyclo_eq N ==> cyclo_eq N) qp_add | 20.
Proof. intros a a' Ha b b' Hb; exact (cyclo_add_compat N a a' b b' Ha Hb). Qed.
#[local] Instance cyclo_opp_proper (N : nat) :
  Proper (cyclo_eq N ==> cyclo_eq N) qp_opp | 20 := cyclo_opp_compat N.
#[local] Instance cyclo_sub_proper (N : nat) :
  Proper (cyclo_eq N ==> cyclo_eq N ==> cyclo_eq N) qp_sub | 20.
Proof. intros a a' Ha b b' Hb; exact (cyclo_sub_compat N a a' b b' Ha Hb). Qed.
#[local] Instance cyclo_mul_proper (N : nat) :
  Proper (cyclo_eq N ==> cyclo_eq N ==> cyclo_eq N) qp_mul | 20.
Proof. intros a a' Ha b b' Hb; exact (cyclo_mul_compat N a a' b b' Ha Hb). Qed.

Lemma c_pow_compat : forall N a a' m,
  cyclo_eq N a a' -> cyclo_eq N (c_pow a m) (c_pow a' m).
Proof.
  intros N a a' m Ha; induction m as [|m' IH]; cbn [c_pow]; [reflexivity |].
  apply cyclo_mul_compat; [exact Ha | exact IH].
Qed.

#[local] Instance c_pow_proper (N : nat) :
  Proper (cyclo_eq N ==> eq ==> cyclo_eq N) c_pow | 20.
Proof. intros a a' Ha m m' <-; exact (c_pow_compat N a a' m Ha). Qed.

#[local] Instance c_pow_qp_proper :
  Proper (qp_eq ==> eq ==> qp_eq) c_pow.
Proof.
  intros a a' Ha m m' <-; induction m as [|k IH]; cbn [c_pow]; [reflexivity | apply qp_mul_compat; assumption].
Qed.

Lemma c_pow_add : forall a m n : nat, forall x : Cyclo,
  qp_eq (c_pow x (m + n)) (qp_mul (c_pow x m) (c_pow x n)).
Proof.
  intros _ m n x; induction m as [|m' IH]; cbn [Nat.add c_pow]; [ring | rewrite IH; ring].
Qed.

Lemma c_pow_mul : forall x : Cyclo, forall m n : nat,
  qp_eq (c_pow x (m * n)) (c_pow (c_pow x m) n).
Proof.
  intros x m n; induction n as [|n' IH]; simpl.
  - rewrite Nat.mul_0_r; reflexivity.
  - replace (m * S n')%nat with (m + m * n')%nat by lia.
    rewrite (c_pow_add 0 m (m * n') x), IH; reflexivity.
Qed.

Lemma zeta_pow_is_monom : forall m : nat,
  qp_eq (c_pow zeta m) (qp_monom m 1).
Proof.
  induction m as [|m' IH]; cbn [c_pow].
  - reflexivity.
  - rewrite IH; change zeta with (qp_monom 1 1).
    rewrite qp_monom_add; reflexivity.
Qed.

Lemma xn_m1_implies_cyclo : forall N : nat, forall a b : Cyclo,
  (1 <= N)%nat ->
  kron_eq Q_field (poly_xn_m1 N) a b ->
  cyclo_eq N a b.
Proof.
  intros N a b HN [k Hk].
  destruct (cyclotomic_master_spec N HN) as [_ [Hpr _]].
  exists (qp_mul k (qp_prod (map cyclotomic (proper_divisors N)))).
  change (qp_eq (qp_sub a b) (qp_mul k (poly_xn_m1 N))) in Hk.
  change (qp_eq (qp_sub a b)
                (qp_mul (qp_mul k (qp_prod (map cyclotomic (proper_divisors N)))) (cyclotomic N))).
  rewrite Hk, <- Hpr; ring.
Qed.

Lemma zeta_pow_N : forall N : nat,
  (1 <= N)%nat -> cyclo_eq N (c_pow zeta N) [1].
Proof.
  intros N HN; apply (xn_m1_implies_cyclo N _ _ HN).
  exists [1]; change (qp_eq (qp_sub (c_pow zeta N) [1]) (qp_mul [1] (poly_xn_m1 N))).
  rewrite zeta_pow_is_monom; unfold poly_xn_m1; ring.
Qed.

Lemma zeta_pow_mod : forall N m : nat,
  (1 <= N)%nat -> cyclo_eq N (c_pow zeta m) (c_pow zeta (m mod N)).
Proof.
  intros N m HN.
  pose proof (Nat.div_mod_eq m N) as Hdm.
  rewrite Hdm at 1.
  rewrite (qp_eq_implies_cyclo N _ _ (c_pow_add 0 (N * (m / N)) (m mod N) zeta)).
  rewrite (qp_eq_implies_cyclo N _ _
             (qp_mul_compat _ _ (c_pow zeta (m mod N)) (c_pow zeta (m mod N))
                (c_pow_mul zeta N (m / N)) (reflexivity _))).
  assert (H1 : cyclo_eq N (c_pow (c_pow zeta N) (m / N)) (c_pow [1] (m / N)))
    by (apply c_pow_compat, zeta_pow_N, HN).
  assert (Hones : forall k, qp_eq (c_pow [1] k) [1])
    by (induction k as [|k' IHk]; cbn [c_pow]; [reflexivity | rewrite IHk; ring]).
  rewrite H1, (qp_eq_implies_cyclo N _ _ (Hones (m / N)%nat)).
  apply qp_eq_implies_cyclo; ring.
Qed.

(** Scalar embedding q |-> [q] is injective in Q[x]/(Phi_N(x)) for ALL N >= 1 *)
Theorem cyclo_scalar_inj : forall N : nat, forall q1 q2 : Q,
  (1 <= N)%nat -> cyclo_eq N [q1] [q2] -> q1 == q2.
Proof.
  intros N q1 q2 HN [k Hk].
  change (qp_eq (qp_sub [q1] [q2]) (qp_mul k (cyclotomic N))) in Hk.
  destruct (Qeq_dec q1 q2) as [Heq | Hne]; [exact Heq | exfalso].
  destruct (cyclotomic_monic N HN) as [Hlen_phi _].
  pose proof (totient_pos N HN) as Htot.
  destruct (qp_len k) as [|dk] eqn:Hlk.
  - pose proof (proj1 (qp_len_zero_iff k) Hlk) as Hk0.
    assert (Hsub0 : qp_eq (qp_sub [q1] [q2]) []).
    { change (qp_eq (qp_sub [q1] [q2]) (qp_mul k (cyclotomic N))) in Hk.
      rewrite Hk, Hk0; ring. }
    pose proof (Hsub0 0%nat) as Hc; unfold qp_sub, fp_sub in Hc; rewrite fp_coeff_add, fp_coeff_opp in Hc.
    change (q1 + - q2 == 0) in Hc; apply Hne; lra.
  - pose proof (qp_len_mul_nonzero k (cyclotomic N) dk (totient N) Hlk Hlen_phi) as Hlm.
    assert (Hlen_sub : (qp_len (qp_sub [q1] [q2]) <= 1)%nat).
    { apply qp_len_le_iff; intros [|i] Hi; [lia |].
      unfold qp_sub, fp_sub, qp_coeff; rewrite fp_coeff_add, fp_coeff_opp; simpl; destruct i; simpl; change (0 + - 0 == 0); ring. }
    rewrite <- (qp_len_compat _ _ Hk) in Hlm; lia.
Qed.

(* ---- Finite Sums & Permutation Invariance over Cyclo ---- *)

Lemma c_sum_ext_bounded : forall N (f g : nat -> Cyclo) (n : nat),
  (forall i, (i < n)%nat -> cyclo_eq N (f i) (g i)) ->
  cyclo_eq N (c_sum f n) (c_sum g n).
Proof.
  intros N f g n; induction n as [|n' IH]; intro H; cbn [c_sum]; [reflexivity |].
  apply cyclo_add_compat; [apply IH; intros i Hi; apply H; lia | apply H; lia].
Qed.

Lemma c_sum_zero : forall N n, cyclo_eq N (c_sum (fun _ => []) n) [].
Proof.
  intros N n; induction n as [|n' IH]; cbn [c_sum]; [reflexivity |].
  rewrite IH; apply qp_eq_implies_cyclo; ring.
Qed.

Lemma c_sum_add : forall (f g : nat -> Cyclo) (n : nat),
  qp_eq (c_sum (fun i => qp_add (f i) (g i)) n) (qp_add (c_sum f n) (c_sum g n)).
Proof.
  intros f g n; induction n as [|n' IH]; cbn [c_sum]; [ring | rewrite IH; ring].
Qed.

Lemma c_sum_mul_l : forall (c : Cyclo) (f : nat -> Cyclo) (n : nat),
  qp_eq (c_sum (fun i => qp_mul c (f i)) n) (qp_mul c (c_sum f n)).
Proof.
  intros c f n; induction n as [|n' IH]; cbn [c_sum]; [ring | rewrite IH; ring].
Qed.

Lemma c_sum_mul_r : forall (f : nat -> Cyclo) (c : Cyclo) (n : nat),
  qp_eq (c_sum (fun i => qp_mul (f i) c) n) (qp_mul (c_sum f n) c).
Proof.
  intros f c n; induction n as [|n' IH]; cbn [c_sum]; [ring | rewrite IH; ring].
Qed.

Lemma c_sum_swap : forall (h : nat -> nat -> Cyclo) (m n : nat),
  qp_eq (c_sum (fun i => c_sum (fun j => h i j) n) m)
        (c_sum (fun j => c_sum (fun i => h i j) m) n).
Proof.
  intros h m; induction m as [|m' IHm]; intro n; cbn [c_sum].
  - symmetry; induction n as [|n' IHn]; cbn [c_sum]; [reflexivity | rewrite IHn; ring].
  - rewrite IHm, <- c_sum_add; reflexivity.
Qed.

Fixpoint list_c_sum (l : list Cyclo) : Cyclo :=
  match l with
  | [] => []
  | x :: xs => qp_add x (list_c_sum xs)
  end.

Lemma list_c_sum_perm : forall l1 l2 : list Cyclo,
  Permutation l1 l2 -> qp_eq (list_c_sum l1) (list_c_sum l2).
Proof.
  intros l1 l2 Hp; induction Hp; simpl.
  - reflexivity.
  - rewrite IHHp; reflexivity.
  - ring.
  - transitivity (list_c_sum l'); assumption.
Qed.

Lemma c_sum_as_list : forall (f : nat -> Cyclo) (n : nat),
  qp_eq (c_sum f n) (list_c_sum (map f (seq 0 n))).
Proof.
  intros f n; induction n as [|n' IH]; cbn [c_sum]; [reflexivity |].
  replace (seq 0 (S n')) with (seq 0 (n' + 1)) by (f_equal; lia).
  rewrite seq_app, map_app; cbn [seq map Nat.add].
  assert (Happ : forall a b, qp_eq (list_c_sum (a ++ b)) (qp_add (list_c_sum a) (list_c_sum b)))
    by (induction a as [|x xs IHa]; intro b; simpl; [ring | rewrite IHa; ring]).
  rewrite Happ; cbn [list_c_sum]; rewrite IH; ring.
Qed.

Lemma coprime_mul_mod_perm : forall u d : nat,
  (1 <= d)%nat ->
  Nat.gcd u d = 1%nat ->
  Permutation (map (fun r => (u * r) mod d)%nat (seq 0 d)) (seq 0 d).
Proof.
  intros u d Hd Hgcd.
  apply NoDup_Permutation_bis.
  - (* NoDup by Nat.gauss *)
    assert (Hinj : forall r1 r2,
      In r1 (seq 0 d) -> In r2 (seq 0 d) ->
      ((u * r1) mod d = (u * r2) mod d)%nat -> r1 = r2).
    { intros r1 r2 Hr1 Hr2 Hmod; apply in_seq in Hr1; apply in_seq in Hr2.
      assert (Hord : forall a b, (a < b)%nat -> (b < d)%nat ->
                ((u * a) mod d = (u * b) mod d)%nat -> False).
      { intros a b Hab Hbd Hmb.
        pose proof (Nat.div_mod_eq (u * a) d) as E1.
        pose proof (Nat.div_mod_eq (u * b) d) as E2.
        assert (Hdiv : Nat.divide d (u * (b - a))).
        { exists ((u * b) / d - (u * a) / d)%nat.
          assert (Hu_le : (u * a <= u * b)%nat) by nia.
          assert (Hq_le : ((u * a) / d <= (u * b) / d)%nat) by (apply Nat.Div0.div_le_mono; exact Hu_le).
          nia. }
        assert (Hgcd' : Nat.gcd d u = 1%nat) by (rewrite Nat.gcd_comm; exact Hgcd).
        pose proof (Nat.gauss d u (b - a) Hdiv Hgcd') as [k Hk]; destruct k; lia. }
      destruct (Nat.lt_trichotomy r1 r2) as [Hlt | [Heq | Hgt]];
        [exfalso; apply (Hord r1 r2 Hlt ltac:(lia) Hmod) | exact Heq |
         exfalso; apply (Hord r2 r1 Hgt ltac:(lia) ( eq_sym Hmod))]. }
    pose proof (seq_NoDup d 0) as Hnd.
    revert Hnd Hinj; generalize (seq 0 d) as l; intros l Hnd Hinj.
    induction Hnd as [|x xs Hnin Hnd' IH]; simpl; [constructor |].
    constructor.
    + intro Hin; apply in_map_iff in Hin; destruct Hin as [y [Hy Hiny]].
      assert (Hx_eq : y = x)
        by (apply Hinj; [right; exact Hiny | left; reflexivity | exact Hy]).
      subst y; contradiction.
    + apply IH; intros a b Ha Hb; apply Hinj; right; assumption.
  - rewrite length_map, length_seq; lia.
  - intros y Hy; apply in_map_iff in Hy; destruct Hy as [r [<- Hr]].
    apply in_seq; pose proof (Nat.mod_upper_bound (u * r) d ltac:(lia)); lia.
Qed.

(** ★★ VANISHING GEOMETRIC CHARACTER SUM IN Q[x]/(Phi_N(x)) FOR ALL N >= 2, 0 < m < N *)
Theorem cyclo_geom_sum_zero : forall N m : nat,
  (2 <= N)%nat -> (0 < m)%nat -> (m < N)%nat ->
  cyclo_eq N (c_sum (fun j => c_pow zeta (m * j)) N) [].
Proof.
  intros N m HN Hm0 HmN.
  set (g := Nat.gcd m N).
  assert (Hg1 : (1 <= g)%nat).
  { destruct (Nat.eq_dec g 0) as [Hg0 | Hgnz]; [| lia].
    unfold g in Hg0; apply Nat.gcd_eq_0_l in Hg0; lia. }
  pose proof (Nat.gcd_divide_l m N) as [u Hu]; fold g in Hu.
  pose proof (Nat.gcd_divide_r m N) as [d Hd]; fold g in Hd.
  assert (Hg_le_m : (g <= m)%nat) by (destruct u; lia).
  assert (Hg_lt_N : (g < N)%nat) by lia.
  assert (Hd2 : (2 <= d)%nat) by (destruct d as [|[|d']]; lia).
  assert (Hu1 : (1 <= u)%nat) by (destruct u; lia).
  assert (Hgcd_ud : Nat.gcd u d = 1%nat).
  { assert (E : Nat.gcd (g * u) (g * d) = g)
      by (replace (g * u)%nat with m by nia; replace (g * d)%nat with N by nia; reflexivity).
    rewrite Nat.gcd_mul_mono_l in E; destruct (Nat.gcd u d) as [|[|z]]; lia. }
  (* Step 1: Phi_N divides geom_poly g d = (x^N - 1) / (x^g - 1)! *)
  assert (Hgeom_zero : cyclo_eq N (geom_poly g d) []).
  { (* x^g - 1 divides Pprop(N) because divisors_of g is a sublist of proper_divisors N *)
    assert (Hxg_pprop : qp_divides (poly_xn_m1 g) (qp_prod (map cyclotomic (proper_divisors N)))).
    { eapply (proj1 (qp_divides_compat _ _ _ _ (cyclotomic_divisor_product g Hg1) (reflexivity _))).
      apply qp_prod_sublist_divides; [apply divisors_of_nodup |].
      intros k Hk; apply (proj1 (divisors_of_spec g k Hg1)) in Hk.
      destruct Hk as [Hk1 [Hkg Hkmod]].
      apply proper_divisors_spec; split; [exact Hk1 | split; [lia |]].
      apply Nat.Lcm0.mod_divide in Hkmod; apply Nat.Lcm0.mod_divide.
      destruct Hkmod as [qk Hqk]; exists (d * qk)%nat; nia. }
    destruct Hxg_pprop as [Qg HQg].
    destruct (cyclotomic_master_spec N ltac:(lia)) as [_ [Hpr _]].
    (* poly_xn_m1 g * (Qg * Phi_N) == poly_xn_m1 N == poly_xn_m1 g * geom_poly g d *)
    assert (Heq_mul : qp_eq (qp_mul (poly_xn_m1 g) (geom_poly g d))
                            (qp_mul (poly_xn_m1 g) (qp_mul Qg (cyclotomic N)))).
    { rewrite geom_poly_telescope; replace (g * d)%nat with N by nia.
      rewrite <- Hpr, HQg; ring. }
    pose proof (qp_mul_cancel_monic_l (poly_xn_m1 g) _ _ g (poly_xn_m1_monic g Hg1) Heq_mul) as Hdiv_phi.
    exists Qg; change (qp_eq (qp_sub (geom_poly g d) []) (qp_mul Qg (cyclotomic N))).
    transitivity (geom_poly g d); [ring | exact Hdiv_phi]. }
  (* Step 2: Sum_{r < d} zeta^(m * r) == geom_poly g d in Cyclo N! *)
  assert (Hblock_zero : cyclo_eq N (c_sum (fun r => c_pow zeta (m * r)) d) []).
  { assert (Hmod_step :
      cyclo_eq N (c_sum (fun r => c_pow zeta (m * r)) d)
                 (c_sum (fun r => c_pow zeta (g * ((u * r) mod d))) d)).
    { apply c_sum_ext_bounded; intros r Hr.
      rewrite (zeta_pow_mod N (m * r) ltac:(lia)), (zeta_pow_mod N (g * ((u * r) mod d)) ltac:(lia)).
      assert (Emod : ((m * r) mod N = (g * ((u * r) mod d)) mod N)%nat).
      { replace (m * r)%nat with (g * (u * r))%nat by nia.
        pose proof (Nat.div_mod_eq (u * r) d) as Hdm.
        rewrite Hdm at 1.
        replace (g * (d * ((u * r) / d) + (u * r) mod d))%nat
          with ((g * ((u * r) mod d)) + ((u * r) / d) * N)%nat by nia.
        rewrite Nat.Div0.mod_add; reflexivity. }
      rewrite Emod; reflexivity. }
    rewrite Hmod_step.
    assert (Hperm_sum :
      qp_eq (c_sum (fun r => c_pow zeta (g * ((u * r) mod d))) d)
            (c_sum (fun s => c_pow zeta (g * s)) d)).
    { rewrite !c_sum_as_list.
      rewrite <- (map_map (fun r => (u * r) mod d)%nat (fun s => c_pow zeta (g * s)) (seq 0 d)).
      apply list_c_sum_perm, Permutation_map, (coprime_mul_mod_perm u d ltac:(lia) Hgcd_ud). }
    rewrite (qp_eq_implies_cyclo N _ _ Hperm_sum).
    assert (Has_geom : qp_eq (c_sum (fun s => c_pow zeta (g * s)) d) (geom_poly g d)).
    { clear; induction d as [|d' IHd]; cbn [c_sum geom_poly]; [reflexivity |].
      rewrite IHd, zeta_pow_is_monom; reflexivity. }
    rewrite (qp_eq_implies_cyclo N _ _ Has_geom); exact Hgeom_zero. }
  (* Step 3: Split N = d * g into g blocks of length d *)
  assert (Hblocks : forall q : nat,
    cyclo_eq N (c_sum (fun j => c_pow zeta (m * j)) (q * d)) []).
  { induction q as [|q' IHq]; simpl; [reflexivity |].
    assert (Hsp : forall (f : nat -> Cyclo) a b,
      qp_eq (c_sum f (a + b)) (qp_add (c_sum f a) (c_sum (fun r => f (a + r)%nat) b))).
    { intros f a b; induction b as [|b' IHb]; [rewrite Nat.add_0_r; cbn [c_sum]; ring |].
      rewrite Nat.add_succ_r; cbn [c_sum]; rewrite IHb; ring. }
    replace (d + q' * d)%nat with (q' * d + d)%nat by lia.
    rewrite (qp_eq_implies_cyclo N _ _ (Hsp _ (q' * d)%nat d)), IHq.
    assert (Hshift : cyclo_eq N (c_sum (fun r => c_pow zeta (m * (q' * d + r))) d)
                                (c_sum (fun r => c_pow zeta (m * r)) d)).
    { apply c_sum_ext_bounded; intros r Hr.
      replace (m * (q' * d + r))%nat with ((u * q') * N + m * r)%nat by nia.
      rewrite (zeta_pow_mod N ((u * q') * N + m * r) ltac:(lia)), (zeta_pow_mod N (m * r) ltac:(lia)).
      replace ((u * q') * N + m * r)%nat with (m * r + (u * q') * N)%nat by lia.
      rewrite Nat.Div0.mod_add; reflexivity. }
    rewrite Hshift, Hblock_zero; apply qp_eq_implies_cyclo; ring. }
  replace N with (g * d)%nat at 2 by nia.
  exact (Hblocks g).
Qed.

(* ---- Polynomial Composition & Hermitian Conjugation a(x^(N-1)) ---- *)

Fixpoint qp_comp (a P : list Q) : list Q :=
  match a with
  | [] => []
  | c :: rest => qp_add [c] (qp_mul P (qp_comp rest P))
  end.

Lemma qp_comp_add : forall a b P,
  qp_eq (qp_comp (qp_add a b) P) (qp_add (qp_comp a P) (qp_comp b P)).
Proof.
  induction a as [|c a' IH]; intros [|d b'] P.
  - change (qp_comp (qp_add [] []) P) with ([] : list Q); cbn [qp_comp]; ring.
  - change (qp_add [] (d :: b')) with (d :: b'); change (qp_comp [] P) with ([] : list Q); ring.
  - change (qp_add (c :: a') []) with (c :: a'); change (qp_comp [] P) with ([] : list Q); ring.
  - change (qp_add (c :: a') (d :: b')) with (fld_add Q_field c d :: qp_add a' b').
    cbn [qp_comp]; rewrite IH.
    assert (Hcd : qp_eq [fld_add Q_field c d] (qp_add [c] [d])).
    { intro i; destruct i as [|[|i']]; simpl; reflexivity. }
    rewrite Hcd; ring.
Qed.

Lemma qp_comp_scale : forall c a P,
  qp_eq (qp_comp (qp_scale c a) P) (qp_mul [c] (qp_comp a P)).
Proof.
  intros c a P; induction a as [|d a' IH].
  - change (qp_comp (qp_scale c []) P) with ([] : list Q); cbn [qp_comp]; ring.
  - change (qp_scale c (d :: a')) with (fld_mul Q_field c d :: qp_scale c a').
    cbn [qp_comp]; rewrite IH.
    assert (Hcd : qp_eq [fld_mul Q_field c d] (qp_mul [c] [d])).
    { intro i; unfold qp_mul; cbn [fp_mul]; destruct i as [|[|i']]; simpl;
        [change (c * d == c * d + 0); ring | reflexivity | reflexivity]. }
    rewrite Hcd; ring.
Qed.

Lemma qp_comp_shift : forall a P,
  qp_eq (qp_comp (0 :: a) P) (qp_mul P (qp_comp a P)).
Proof.
  intros a P; cbn [qp_comp].
  assert (H0 : qp_eq [0] []) by (intro i; destruct i; reflexivity).
  rewrite H0; ring.
Qed.

Lemma qp_comp_opp : forall a P,
  qp_eq (qp_comp (qp_opp a) P) (qp_opp (qp_comp a P)).
Proof.
  induction a as [|c a' IH]; intro P.
  - change (qp_comp (qp_opp []) P) with ([] : list Q); cbn [qp_comp]; ring.
  - change (qp_opp (c :: a')) with (fld_opp Q_field c :: qp_opp a').
    cbn [qp_comp]; rewrite IH.
    assert (Hc : qp_eq [fld_opp Q_field c] (qp_opp [c])).
    { intro i; destruct i as [|[|i']]; simpl; reflexivity. }
    rewrite Hc; ring.
Qed.

Lemma qp_comp_mul : forall a b P,
  qp_eq (qp_comp (qp_mul a b) P) (qp_mul (qp_comp a P) (qp_comp b P)).
Proof.
  induction a as [|c a' IH]; intros b P.
  - change (qp_comp (qp_mul [] b) P) with ([] : list Q); cbn [qp_comp]; ring.
  - unfold qp_mul at 1; cbn [fp_mul]; change (fld_0 Q_field) with 0.
    fold (qp_scale c b); fold (qp_mul a' b); fold (qp_add (qp_scale c b) (0 :: qp_mul a' b)).
    change (qp_comp (c :: a') P) with (qp_add [c] (qp_mul P (qp_comp a' P))).
    rewrite qp_comp_add, qp_comp_scale, qp_comp_shift, IH; ring.
Qed.

Lemma qp_comp_compat_l : forall a a' P,
  qp_eq a a' -> qp_eq (qp_comp a P) (qp_comp a' P).
Proof.
  assert (H0 : forall a P, qp_eq a [] -> qp_eq (qp_comp a P) []).
  { induction a as [|c a' IH]; intros P Ha; cbn [qp_comp]; [reflexivity |].
    assert (Hc0 : qp_eq [c] []).
    { intro i; destruct i as [|j]; [exact (Ha 0%nat) | reflexivity]. }
    rewrite Hc0, (IH P (fun j => Ha (S j))); ring. }
  intros a a' P Heq.
  assert (Hsub : qp_eq (qp_sub a a') []) by (rewrite Heq; ring).
  pose proof (H0 (qp_sub a a') P Hsub) as Hc.
  change (qp_sub a a') with (qp_add a (qp_opp a')) in Hc; rewrite qp_comp_add, qp_comp_opp in Hc.
  transitivity (qp_add (qp_add (qp_comp a P) (qp_opp (qp_comp a' P))) (qp_comp a' P));
    [ring | rewrite Hc; ring].
Qed.

Lemma qp_comp_monom : forall r c P,
  qp_eq (qp_comp (qp_monom r c) P) (qp_mul [c] (c_pow P r)).
Proof.
  induction r as [|r' IH]; intros c P.
  - change (qp_monom 0 c) with [c]; cbn [c_pow qp_comp]; ring.
  - change (qp_monom (S r') c) with (0 :: qp_monom r' c); cbn [c_pow].
    rewrite qp_comp_shift, IH; ring.
Qed.

Definition cyclo_conj (N : nat) (a : Cyclo) : Cyclo :=
  qp_comp a (qp_monom (N - 1) 1).

Lemma cyclo_conj_zeta_pow : forall N m : nat,
  qp_eq (cyclo_conj N (c_pow zeta m)) (c_pow zeta ((N - 1) * m)).
Proof.
  intros N m; unfold cyclo_conj.
  rewrite (qp_comp_compat_l _ _ _ (zeta_pow_is_monom m)), qp_comp_monom.
  assert (Hm : qp_eq (c_pow (qp_monom (N - 1) 1) m) (c_pow zeta ((N - 1) * m))).
  { rewrite c_pow_mul; clear; induction m as [|m' IH]; cbn [c_pow]; [reflexivity |].
    rewrite IH, zeta_pow_is_monom; reflexivity. }
  rewrite Hm; ring.
Qed.

Lemma cyclo_conj_phi_zero : forall N : nat,
  (1 <= N)%nat -> cyclo_eq N (cyclo_conj N (cyclotomic N)) [].
Proof.
  intros N HN.
  destruct (Nat.eq_dec N 1) as [-> | HN2].
  - vm_compute; exists []; intro i; destruct i; reflexivity.
  - assert (H2 : (2 <= N)%nat) by lia.
    set (D := totient N).
    destruct (cyclotomic_monic N HN) as [Hlen_phi _].
    (* Expand Phi_N = qp_rev_poly D (qp_rev_poly D Phi_N) == qp_rev_poly D Phi_N *)
    pose proof (cyclotomic_palindromic N H2) as Hpal; fold D in Hpal.
    (* Show zeta^D * cyclo_conj N (rev_poly_aux D k Phi_N) == rev_poly D (rev_poly_aux D k Phi_N) *)
    assert (Haux : forall k : nat, (k <= S D)%nat ->
      cyclo_eq N (qp_mul (c_pow zeta D) (cyclo_conj N (qp_rev_poly_aux D k (cyclotomic N))))
                 (qp_rev_poly D (qp_rev_poly_aux D k (cyclotomic N)))).
    { induction k as [|k' IHk]; intro Hk; cbn [qp_rev_poly_aux].
      - unfold cyclo_conj; cbn [qp_comp]; apply qp_eq_implies_cyclo.
        assert (Hr0 : qp_eq (qp_rev_poly D []) []).
        { intro j; change (qp_coeff (qp_rev_poly D []) j == 0); rewrite qp_coeff_rev_poly.
          destruct (j <=? D)%nat; [unfold qp_coeff, fp_coeff; destruct (D - j)%nat; reflexivity | reflexivity]. }
        rewrite Hr0; ring.
      - set (ck := qp_coeff (cyclotomic N) (D - k')).
        assert (Hdist : qp_eq
          (qp_mul (c_pow zeta D)
                  (cyclo_conj N (qp_add (qp_rev_poly_aux D k' (cyclotomic N)) (qp_monom k' ck))))
          (qp_add (qp_mul (c_pow zeta D) (cyclo_conj N (qp_rev_poly_aux D k' (cyclotomic N))))
                  (qp_mul [ck] (qp_mul (c_pow zeta D) (c_pow (qp_monom (N - 1) 1) k'))))).
        { unfold cyclo_conj; rewrite qp_comp_add, qp_comp_monom; ring. }
        assert (Hrhs_split : qp_eq
          (qp_rev_poly D (qp_add (qp_rev_poly_aux D k' (cyclotomic N)) (qp_monom k' ck)))
          (qp_add (qp_rev_poly D (qp_rev_poly_aux D k' (cyclotomic N))) (qp_monom (D - k') ck))).
        { rewrite qp_rev_poly_add, (qp_rev_poly_monom D k' ck ltac:(lia)); reflexivity. }
        rewrite (qp_eq_implies_cyclo N _ _ Hdist), (qp_eq_implies_cyclo N _ _ Hrhs_split), (IHk ltac:(lia)).
        apply cyclo_add_compat; [reflexivity |].
        assert (Hpow_eq : qp_eq (c_pow (qp_monom (N - 1) 1) k') (c_pow zeta ((N - 1) * k'))).
        { rewrite c_pow_mul; clear; induction k' as [|m IHm]; cbn [c_pow]; [reflexivity |].
          rewrite IHm, zeta_pow_is_monom; reflexivity. }
        rewrite (qp_eq_implies_cyclo N _ _
                   (qp_mul_compat [ck] [ck] _ _ (reflexivity _)
                      (qp_mul_compat _ _ _ _ (reflexivity _) Hpow_eq))).
        rewrite <- (qp_eq_implies_cyclo N _ _
                      (qp_mul_compat [ck] [ck] _ _ (reflexivity _)
                         (c_pow_add 0 D ((N - 1) * k') zeta))).
        replace (D + (N - 1) * k')%nat with ((D - k') + k' * N)%nat by nia.
        rewrite (zeta_pow_mod N ((D - k') + k' * N) HN), Nat.Div0.mod_add.
        rewrite (Nat.mod_small (D - k') N) by
          (pose proof (totient_divisor_sum N HN) as Hs;
           rewrite (divisors_of_split N HN), map_app in Hs;
           assert (Hsa : forall a b, list_nat_sum (a ++ b) = (list_nat_sum a + list_nat_sum b)%nat)
             by (induction a as [|x xs IHa]; intro b; simpl; [reflexivity | rewrite IHa; lia]);
           rewrite Hsa in Hs; cbn [map list_nat_sum] in Hs;
           assert (H1in : In 1%nat (proper_divisors N))
             by (apply proper_divisors_spec; split; [lia | split; [lia | apply Nat.mod_1_r]]);
           destruct (in_split 1%nat (proper_divisors N) H1in) as [l1 [l2 Hl]];
           rewrite Hl, map_app, Hsa in Hs; cbn [map list_nat_sum] in Hs;
           change (totient 1) with 1%nat in Hs; unfold D in *; lia).
        apply qp_eq_implies_cyclo.
        rewrite zeta_pow_is_monom, <- qp_scale_as_mul; intro i; unfold qp_scale, qp_monom.
        rewrite fp_coeff_scale, !fp_coeff_monom.
        destruct (Nat.eq_dec i (D - k'));
          [change (ck * 1 == ck); ring | change (ck * 0 == 0); ring]. }
    pose proof (Haux (S D) (Nat.le_refl _)) as Hmul_pal.
    fold (qp_rev_poly D (cyclotomic N)) in Hmul_pal.
    assert (Hcj_pal : qp_eq (cyclo_conj N (qp_rev_poly D (cyclotomic N))) (cyclo_conj N (cyclotomic N)))
      by (unfold cyclo_conj; apply qp_comp_compat_l; exact Hpal).
    rewrite (qp_eq_implies_cyclo N _ _
               (qp_mul_compat (c_pow zeta D) (c_pow zeta D) _ _ (reflexivity _) Hcj_pal)) in Hmul_pal.
    rewrite (qp_eq_implies_cyclo N _ _ (qp_rev_poly_compat D _ _ Hpal)) in Hmul_pal.
    rewrite (qp_eq_implies_cyclo N _ _ Hpal) in Hmul_pal.
    assert (Hphi0 : cyclo_eq N (cyclotomic N) [])
      by (exists [1]; change (qp_eq (qp_sub (cyclotomic N) []) (qp_mul [1] (cyclotomic N))); ring).
    assert (Hmul_zero : cyclo_eq N (qp_mul (c_pow zeta D) (cyclo_conj N (cyclotomic N))) [])
      by (transitivity (cyclotomic N); [exact Hmul_pal | exact Hphi0]).
    (* Multiply Hmul_zero by c_pow zeta ((N - 1) * D): zeta^(N * D) == 1! *)
    assert (Hinv : cyclo_eq N (qp_mul (c_pow zeta ((N - 1) * D)) (c_pow zeta D)) [1]).
    { rewrite <- (qp_eq_implies_cyclo N _ _ (c_pow_add 0 ((N - 1) * D) D zeta)).
      replace ((N - 1) * D + D)%nat with (N * D)%nat by nia.
      rewrite (zeta_pow_mod N (N * D) HN), Nat.mul_comm, Nat.Div0.mod_mul; reflexivity. }
    transitivity (qp_mul [1] (cyclo_conj N (cyclotomic N)));
      [apply qp_eq_implies_cyclo; ring |].
    rewrite <- Hinv.
    transitivity (qp_mul (c_pow zeta ((N - 1) * D))
                         (qp_mul (c_pow zeta D) (cyclo_conj N (cyclotomic N))));
      [apply qp_eq_implies_cyclo; ring |].
    rewrite Hmul_zero; apply qp_eq_implies_cyclo; ring.
Qed.

Lemma cyclo_conj_compat : forall N : nat, forall a b : Cyclo,
  (1 <= N)%nat -> cyclo_eq N a b -> cyclo_eq N (cyclo_conj N a) (cyclo_conj N b).
Proof.
  intros N a b HN [k Hk].
  assert (Hsub : qp_eq (cyclo_conj N (qp_sub a b))
                       (qp_sub (cyclo_conj N a) (cyclo_conj N b))).
  { unfold cyclo_conj, qp_sub, fp_sub; rewrite qp_comp_add, qp_comp_opp; reflexivity. }
  assert (Hmul : qp_eq (cyclo_conj N (qp_mul k (cyclotomic N)))
                       (qp_mul (cyclo_conj N k) (cyclo_conj N (cyclotomic N))))
    by apply qp_comp_mul.
  assert (Heq : qp_eq (qp_sub (cyclo_conj N a) (cyclo_conj N b))
                      (qp_mul (cyclo_conj N k) (cyclo_conj N (cyclotomic N)))).
  { rewrite <- Hsub, <- Hmul; apply qp_comp_compat_l; exact Hk. }
  transitivity (qp_add (qp_sub (cyclo_conj N a) (cyclo_conj N b)) (cyclo_conj N b));
    [apply qp_eq_implies_cyclo; ring |].
  rewrite (qp_eq_implies_cyclo N _ _ Heq), (cyclo_conj_phi_zero N HN).
  apply qp_eq_implies_cyclo; ring.
Qed.

Lemma cyclo_conj_add : forall N a b,
  qp_eq (cyclo_conj N (qp_add a b)) (qp_add (cyclo_conj N a) (cyclo_conj N b)).
Proof. intros N a b; apply qp_comp_add. Qed.

Lemma cyclo_conj_mul : forall N a b,
  qp_eq (cyclo_conj N (qp_mul a b)) (qp_mul (cyclo_conj N a) (cyclo_conj N b)).
Proof. intros N a b; apply qp_comp_mul. Qed.

Lemma cyclo_conj_scalar : forall N q,
  qp_eq (cyclo_conj N [q]) [q].
Proof. intros N q; unfold cyclo_conj; cbn [qp_comp]; ring. Qed.

Lemma cyclo_conj_sum : forall N (f : nat -> Cyclo) (n : nat),
  qp_eq (cyclo_conj N (c_sum f n)) (c_sum (fun i => cyclo_conj N (f i)) n).
Proof.
  intros N f n; induction n as [|n' IH]; cbn [c_sum].
  - reflexivity.
  - rewrite cyclo_conj_add, IH; reflexivity.
Qed.

Lemma cyclo_conj_invol : forall N : nat, forall a : Cyclo,
  (1 <= N)%nat -> cyclo_eq N (cyclo_conj N (cyclo_conj N a)) a.
Proof.
  intros N a HN; induction a as [|c a' IH]; cbn [cyclo_conj qp_comp].
  - reflexivity.
  - unfold cyclo_conj in *.
    assert (Hstep_eq : qp_eq
      (qp_comp (qp_add [c] (qp_mul (qp_monom (N - 1) 1) (qp_comp a' (qp_monom (N - 1) 1))))
               (qp_monom (N - 1) 1))
      (qp_add [c]
              (qp_mul (qp_comp (qp_monom (N - 1) 1) (qp_monom (N - 1) 1))
                      (qp_comp (qp_comp a' (qp_monom (N - 1) 1)) (qp_monom (N - 1) 1))))).
    { rewrite qp_comp_add, qp_comp_mul; cbn [qp_comp]; ring. }
    assert (Hrhs_eq : qp_eq (c :: a') (qp_add [c] (qp_mul zeta a'))).
    { intro i; unfold qp_add, qp_mul; change zeta with (fp_monom Q_field 1 1).
      rewrite fp_coeff_add, fp_coeff_mul_monom.
      destruct i as [|j]; simpl;
        [change (c == c + 0); ring | rewrite Nat.sub_0_r; change (qp_coeff a' j == 0 + 1 * qp_coeff a' j); ring]. }
    rewrite (qp_eq_implies_cyclo N _ _ Hstep_eq), (qp_eq_implies_cyclo N _ _ Hrhs_eq).
    apply cyclo_add_compat; [reflexivity |].
    apply cyclo_mul_compat; [| exact IH].
    (* Show qp_comp (qp_monom (N-1) 1) (qp_monom (N-1) 1) == zeta in Cyclo N *)
    rewrite (qp_eq_implies_cyclo N _ _ (qp_comp_monom (N - 1) 1 (qp_monom (N - 1) 1))).
    assert (Hp : qp_eq (qp_mul [1] (c_pow (qp_monom (N - 1) 1) (N - 1)))
                       (c_pow zeta ((N - 1) * (N - 1)))).
    { rewrite c_pow_mul.
      assert (Hi : forall k, qp_eq (c_pow (qp_monom (N - 1) 1) k) (c_pow (c_pow zeta (N - 1)) k)).
      { induction k as [|k' IHk]; cbn [c_pow]; [reflexivity |].
        rewrite IHk, zeta_pow_is_monom; reflexivity. }
      rewrite Hi; ring. }
    rewrite (qp_eq_implies_cyclo N _ _ Hp).
    destruct (Nat.eq_dec N 1) as [-> | HN2].
    + simpl; transitivity (c_pow zeta 1);
        [symmetry; exact (zeta_pow_N 1 HN) | cbn [c_pow]; apply qp_eq_implies_cyclo; ring].
    + rewrite (zeta_pow_mod N ((N - 1) * (N - 1)) HN).
      replace ((N - 1) * (N - 1))%nat with (1 + (N - 2) * N)%nat by nia.
      rewrite Nat.Div0.mod_add, (Nat.mod_small 1 N ltac:(lia)); cbn [c_pow].
      apply qp_eq_implies_cyclo; ring.
Qed.

Lemma zeta_pow_unit_norm : forall N m : nat,
  (1 <= N)%nat ->
  cyclo_eq N (qp_mul (c_pow zeta m) (cyclo_conj N (c_pow zeta m))) [1].
Proof.
  intros N m HN.
  rewrite (qp_eq_implies_cyclo N _ _
             (qp_mul_compat _ _ _ _ (reflexivity _) (cyclo_conj_zeta_pow N m))).
  rewrite <- (qp_eq_implies_cyclo N _ _ (c_pow_add 0 m ((N - 1) * m) zeta)).
  replace (m + (N - 1) * m)%nat with (m * N)%nat by nia.
  rewrite (zeta_pow_mod N (m * N) HN), Nat.Div0.mod_mul; reflexivity.
Qed.

(* ---- Universal Cyclotomic Characters & DFT for ALL N >= 1 ---- *)

Definition chi_cyclo (k j : nat) : Cyclo := c_pow zeta (k * j).

(** Direct instantiation of ProcessDiscreteCharacters.discrete_orthogonality_gen for ALL N >= 2! *)
Theorem cyclo_instantiates_discrete_char_gen : forall N k k' : nat,
  (2 <= N)%nat -> (k + k' < N)%nat ->
  cyclo_eq N (r_sum Cyclo [] qp_add (fun j => qp_mul (chi_cyclo k j) (chi_cyclo k' j)) N)
             (if (k + k' =? 0)%nat then r_sum Cyclo [] qp_add (fun _ => [1]) N else []).
Proof.
  intros N k k' HN Hkk.
  apply (discrete_orthogonality_gen Cyclo (cyclo_eq N) [] [1] qp_add qp_mul
           (kron_eq_refl Q_field (cyclotomic N))
           (kron_eq_trans Q_field (cyclotomic N))
           (cyclo_add_compat N)
           N chi_cyclo).
  - intro j; unfold chi_cyclo; simpl; reflexivity.
  - intros a b j; unfold chi_cyclo; rewrite Nat.mul_add_distr_r.
    symmetry; apply qp_eq_implies_cyclo, c_pow_add; exact 0%nat.
  - intros m Hm1 Hm2.
    assert (Hrs : r_sum Cyclo [] qp_add (fun j => chi_cyclo m j) N =
                  c_sum (fun j => c_pow zeta (m * j)) N).
    { clear; induction N as [|n IH]; simpl; [reflexivity | rewrite IH; reflexivity]. }
    rewrite Hrs; exact (cyclo_geom_sum_zero N m HN Hm1 Hm2).
  - exact Hkk.
Qed.

Lemma c_sum_ones : forall n : nat,
  qp_eq (c_sum (fun _ => [1]) n) [inject_Z (Z.of_nat n)].
Proof.
  induction n as [|n' IH]; cbn [c_sum].
  - intro i; destruct i; reflexivity.
  - rewrite IH; intro i; unfold qp_add; rewrite fp_coeff_add.
    destruct i as [|j]; [| simpl; destruct j; simpl; change (0 + 0 == 0); ring].
    rewrite Nat2Z.inj_succ; unfold Z.succ; rewrite inject_Z_plus; simpl; reflexivity.
Qed.

(** ★★ FULL MODULAR HERMITIAN ORTHOGONALITY FOR ALL N >= 1 AND ALL k, k' < N *)
Theorem cyclo_dft_hermitian_orthogonality : forall N k k' : nat,
  (1 <= N)%nat -> (k < N)%nat -> (k' < N)%nat ->
  cyclo_eq N
    (c_sum (fun j => qp_mul (chi_cyclo k j) (cyclo_conj N (chi_cyclo k' j))) N)
    (if Nat.eqb k k' then [inject_Z (Z.of_nat N)] else []).
Proof.
  intros N k k' HN Hk Hk'.
  destruct (Nat.eqb_spec k k') as [-> | Hne].
  - transitivity (c_sum (fun _ => [1]) N).
    + apply c_sum_ext_bounded; intros j Hj; unfold chi_cyclo.
      exact (zeta_pow_unit_norm N (k' * j) HN).
    + apply qp_eq_implies_cyclo, c_sum_ones.
  - destruct (Nat.eq_dec N 1) as [-> | HN2]; [lia |].
    assert (H2 : (2 <= N)%nat) by lia.
    destruct (Nat.lt_trichotomy k' k) as [Hlt | [Heq | Hgt]]; [| congruence |].
    + (* k' < k => 0 < k - k' < N *)
      transitivity (c_sum (fun j => c_pow zeta ((k - k') * j)) N).
      * apply c_sum_ext_bounded; intros j Hj; unfold chi_cyclo.
        rewrite (qp_eq_implies_cyclo N _ _
                   (qp_mul_compat _ _ _ _ (reflexivity _) (cyclo_conj_zeta_pow N (k' * j)))).
        rewrite <- (qp_eq_implies_cyclo N _ _ (c_pow_add 0 (k * j) ((N - 1) * (k' * j)) zeta)).
        replace (k * j + (N - 1) * (k' * j))%nat with ((k - k') * j + (k' * j) * N)%nat by nia.
        rewrite (zeta_pow_mod N ((k - k') * j + (k' * j) * N) HN), Nat.Div0.mod_add.
        symmetry; exact (zeta_pow_mod N ((k - k') * j) HN).
      * apply cyclo_geom_sum_zero; lia.
    + (* k < k' => conjugate of the k' > k case! *)
      assert (Hswap :
        cyclo_eq N
          (c_sum (fun j => qp_mul (chi_cyclo k j) (cyclo_conj N (chi_cyclo k' j))) N)
          (cyclo_conj N (c_sum (fun j => c_pow zeta ((k' - k) * j)) N))).
      { rewrite (qp_eq_implies_cyclo N _ _ (cyclo_conj_sum N _ N)).
        apply c_sum_ext_bounded; intros j Hj; unfold chi_cyclo.
        rewrite (qp_eq_implies_cyclo N _ _ (cyclo_conj_zeta_pow N ((k' - k) * j))).
        rewrite (qp_eq_implies_cyclo N _ _
                   (qp_mul_compat _ _ _ _ (reflexivity _) (cyclo_conj_zeta_pow N (k' * j)))).
        rewrite <- (qp_eq_implies_cyclo N _ _ (c_pow_add 0 (k * j) ((N - 1) * (k' * j)) zeta)).
        rewrite (zeta_pow_mod N (k * j + (N - 1) * (k' * j)) HN),
                (zeta_pow_mod N ((N - 1) * ((k' - k) * j)) HN).
        assert (Em : ((k * j + (N - 1) * (k' * j)) mod N = ((N - 1) * ((k' - k) * j)) mod N)%nat).
        { replace (k * j + (N - 1) * (k' * j))%nat
            with ((N - 1) * ((k' - k) * j) + (k * j) * N)%nat by nia.
          rewrite Nat.Div0.mod_add; reflexivity. }
        rewrite Em; reflexivity. }
      rewrite Hswap.
      pose proof (cyclo_geom_sum_zero N (k' - k) H2 ltac:(lia) ltac:(lia)) as Hz0.
      transitivity (cyclo_conj N []); [apply (cyclo_conj_compat N _ _ HN Hz0) | reflexivity].
Qed.

(* Forward & Inverse N-point Cyclotomic DFT *)
Definition cyclo_dft (N : nat) (f : nat -> Cyclo) (k : nat) : Cyclo :=
  c_sum (fun j => qp_mul (f j) (cyclo_conj N (chi_cyclo k j))) N.

Definition cyclo_idft (N : nat) (Fhat : nat -> Cyclo) (j : nat) : Cyclo :=
  qp_mul [1 / inject_Z (Z.of_nat N)]
         (c_sum (fun k => qp_mul (Fhat k) (chi_cyclo k j)) N).

(** Dual orthogonality over frequency index k (by symmetry chi_cyclo k j = chi_cyclo j k!) *)
Lemma chi_cyclo_sym : forall k j : nat, chi_cyclo k j = chi_cyclo j k.
Proof. intros k j; unfold chi_cyclo; rewrite Nat.mul_comm; reflexivity. Qed.

Lemma c_sum_qp_ext : forall (f g : nat -> Cyclo) (n : nat),
  (forall i, (i < n)%nat -> qp_eq (f i) (g i)) ->
  qp_eq (c_sum f n) (c_sum g n).
Proof.
  intros f g n; induction n as [|n' IH]; intro H; cbn [c_sum]; [reflexivity |].
  rewrite (IH (fun i Hi => H i ltac:(lia))), (H n' ltac:(lia)); reflexivity.
Qed.

Lemma c_sum_delta : forall N (f : nat -> Cyclo) (m n : nat),
  (m < n)%nat ->
  cyclo_eq N (c_sum (fun j => if Nat.eqb m j then f j else []) n) (f m).
Proof.
  intros N f m n; induction n as [|n' IH]; intro Hm; [lia |].
  cbn [c_sum].
  destruct (Nat.eq_dec m n') as [-> | Hne].
  - rewrite Nat.eqb_refl.
    assert (Hz : cyclo_eq N (c_sum (fun j => if Nat.eqb n' j then f j else []) n') []).
    { transitivity (c_sum (fun _ => []) n'); [| apply c_sum_zero].
      apply c_sum_ext_bounded; intros j Hj.
      destruct (Nat.eqb_spec n' j); [lia | reflexivity]. }
    rewrite Hz; apply qp_eq_implies_cyclo; ring.
  - assert (E : Nat.eqb m n' = false) by (apply Nat.eqb_neq; exact Hne).
    rewrite E, (IH ltac:(lia)); apply qp_eq_implies_cyclo; ring.
Qed.

(** ★★ EXACT INVERSION OF THE N-POINT CYCLOTOMIC DFT FOR ALL N >= 1 *)
Theorem cyclo_dft_inversion : forall N : nat, forall f : nat -> Cyclo, forall m : nat,
  (1 <= N)%nat -> (m < N)%nat ->
  cyclo_eq N (cyclo_idft N (cyclo_dft N f) m) (f m).
Proof.
  intros N f m HN Hm; unfold cyclo_idft, cyclo_dft.
  set (Nq := inject_Z (Z.of_nat N)).
  assert (HNq_pos : 0 < Nq) by (unfold Nq; change 0 with (inject_Z 0); rewrite <- Zlt_Qlt; lia).
  assert (Hexp :
    qp_eq (c_sum (fun k => qp_mul (c_sum (fun j => qp_mul (f j) (cyclo_conj N (chi_cyclo k j))) N)
                                  (chi_cyclo k m)) N)
          (c_sum (fun j => qp_mul (f j)
                                  (c_sum (fun k => qp_mul (chi_cyclo m k) (cyclo_conj N (chi_cyclo j k))) N)) N)).
  { transitivity (c_sum (fun k => c_sum (fun j => qp_mul (f j) (qp_mul (chi_cyclo m k) (cyclo_conj N (chi_cyclo j k)))) N) N).
    - apply c_sum_qp_ext; intros k Hk.
      rewrite <- c_sum_mul_r; apply c_sum_qp_ext; intros j Hj.
      rewrite (chi_cyclo_sym k m), (chi_cyclo_sym k j); ring.
    - rewrite c_sum_swap; apply c_sum_qp_ext; intros j Hj.
      apply c_sum_mul_l. }
  rewrite (qp_eq_implies_cyclo N _ _
             (qp_mul_compat _ _ _ _ (reflexivity _) Hexp)).
  assert (Horth :
    cyclo_eq N
      (c_sum (fun j => qp_mul (f j)
                              (c_sum (fun k => qp_mul (chi_cyclo m k) (cyclo_conj N (chi_cyclo j k))) N)) N)
      (qp_mul [Nq] (f m))).
  { transitivity (c_sum (fun j => if Nat.eqb m j then qp_mul (f j) [Nq] else []) N).
    - apply c_sum_ext_bounded; intros j Hj.
      rewrite (cyclo_dft_hermitian_orthogonality N m j HN Hm Hj).
      destruct (Nat.eqb m j); [fold Nq; reflexivity | apply qp_eq_implies_cyclo; ring].
    - rewrite (c_sum_delta N (fun j => qp_mul (f j) [Nq]) m N Hm).
      apply qp_eq_implies_cyclo; ring. }
  rewrite Horth.
  transitivity (qp_mul (qp_mul [1 / Nq] [Nq]) (f m));
    [apply qp_eq_implies_cyclo; ring |].
  assert (Hinv : qp_eq (qp_mul [1 / Nq] [Nq]) [1]).
  { intro i; unfold qp_mul; cbn [fp_mul]; destruct i as [|[|i']]; simpl;
      try (change (0 == 0); ring).
    change ((1 / Nq) * Nq + 0 == 1); field; lra. }
  rewrite (qp_eq_implies_cyclo N _ _
             (qp_mul_compat _ _ _ _ Hinv (reflexivity _))).
  apply qp_eq_implies_cyclo; ring.
Qed.

(** ★★ HERMITIAN PLANCHEREL / PARSEVAL IDENTITY FOR ALL N >= 1 *)
Theorem cyclo_dft_plancherel : forall N : nat, forall f g : nat -> Cyclo,
  (1 <= N)%nat ->
  cyclo_eq N
    (c_sum (fun k => qp_mul (cyclo_dft N f k) (cyclo_conj N (cyclo_dft N g k))) N)
    (qp_mul [inject_Z (Z.of_nat N)]
            (c_sum (fun j => qp_mul (f j) (cyclo_conj N (g j))) N)).
Proof.
  intros N f g HN; unfold cyclo_dft.
  assert (Hrhs_conj : forall k : nat, (k < N)%nat ->
    cyclo_eq N (cyclo_conj N (c_sum (fun l => qp_mul (g l) (cyclo_conj N (chi_cyclo k l))) N))
               (c_sum (fun l => qp_mul (cyclo_conj N (g l)) (chi_cyclo k l)) N)).
  { intros k Hk.
    rewrite (qp_eq_implies_cyclo N _ _ (cyclo_conj_sum N _ N)).
    apply c_sum_ext_bounded; intros l Hl.
    rewrite (qp_eq_implies_cyclo N _ _ (cyclo_conj_mul N _ _)).
    apply cyclo_mul_compat; [reflexivity | apply cyclo_conj_invol; exact HN]. }
  transitivity
    (c_sum (fun k =>
       qp_mul (c_sum (fun j => qp_mul (f j) (cyclo_conj N (chi_cyclo k j))) N)
              (c_sum (fun l => qp_mul (cyclo_conj N (g l)) (chi_cyclo k l)) N)) N).
  { apply c_sum_ext_bounded; intros k Hk; apply cyclo_mul_compat; [reflexivity | exact (Hrhs_conj k Hk)]. }
  assert (Hswap :
    qp_eq
      (c_sum (fun k =>
         qp_mul (c_sum (fun j => qp_mul (f j) (cyclo_conj N (chi_cyclo k j))) N)
                (c_sum (fun l => qp_mul (cyclo_conj N (g l)) (chi_cyclo k l)) N)) N)
      (c_sum (fun j =>
         c_sum (fun l =>
           qp_mul (qp_mul (f j) (cyclo_conj N (g l)))
                  (c_sum (fun k => qp_mul (chi_cyclo l k) (cyclo_conj N (chi_cyclo j k))) N)) N) N)).
  { transitivity
      (c_sum (fun k =>
         c_sum (fun j =>
           c_sum (fun l =>
             qp_mul (qp_mul (f j) (cyclo_conj N (g l)))
                    (qp_mul (chi_cyclo l k) (cyclo_conj N (chi_cyclo j k)))) N) N) N).
    - apply c_sum_qp_ext; intros k Hk.
      rewrite <- c_sum_mul_r; apply c_sum_qp_ext; intros j Hj.
      rewrite <- c_sum_mul_l; apply c_sum_qp_ext; intros l Hl.
      rewrite (chi_cyclo_sym k l), (chi_cyclo_sym k j); ring.
    - rewrite c_sum_swap; apply c_sum_qp_ext; intros j Hj.
      rewrite c_sum_swap; apply c_sum_qp_ext; intros l Hl.
      apply c_sum_mul_l. }
  rewrite (qp_eq_implies_cyclo N _ _ Hswap).
  rewrite <- (qp_eq_implies_cyclo N _ _ (c_sum_mul_l [inject_Z (Z.of_nat N)] _ N)).
  apply c_sum_ext_bounded; intros j Hj.
  transitivity (c_sum (fun l => if Nat.eqb l j
                                then qp_mul (qp_mul (f j) (cyclo_conj N (g l))) [inject_Z (Z.of_nat N)]
                                else []) N).
  - apply c_sum_ext_bounded; intros l Hl.
    rewrite (cyclo_dft_hermitian_orthogonality N l j HN Hl Hj).
    destruct (Nat.eqb l j); [reflexivity | apply qp_eq_implies_cyclo; ring].
  - transitivity (c_sum (fun l => if Nat.eqb j l
                                  then qp_mul (qp_mul (f j) (cyclo_conj N (g l))) [inject_Z (Z.of_nat N)]
                                  else []) N).
    + apply c_sum_ext_bounded; intros l Hl; rewrite Nat.eqb_sym; reflexivity.
    + rewrite (c_sum_delta N (fun l => qp_mul (qp_mul (f j) (cyclo_conj N (g l))) [inject_Z (Z.of_nat N)]) j N Hj).
      apply qp_eq_implies_cyclo; ring.
Qed.

(* Cyclic Convolution over Z/NZ *)
Definition cyclo_conv (N : nat) (f g : nat -> Cyclo) (n : nat) : Cyclo :=
  c_sum (fun m => qp_mul (f m) (g ((n + N - (m mod N)) mod N))) N.

Lemma cyclic_shift_perm : forall N m : nat,
  (1 <= N)%nat -> (m < N)%nat ->
  Permutation (map (fun n => (n + N - m) mod N)%nat (seq 0 N)) (seq 0 N).
Proof.
  intros N m HN Hm.
  apply NoDup_Permutation_bis.
  - assert (Hinj : forall a b,
      In a (seq 0 N) -> In b (seq 0 N) ->
      ((a + N - m) mod N = (b + N - m) mod N)%nat -> a = b).
    { intros a b Ha Hb Hmod; apply in_seq in Ha; apply in_seq in Hb.
      assert (Hval : forall x, (x < N)%nat ->
        ((x + N - m) mod N)%nat = (if (x <? m)%nat then x + N - m else x - m)%nat).
      { intros x Hx; destruct (x <? m)%nat eqn:Ex;
          [apply Nat.ltb_lt in Ex; apply Nat.mod_small; lia |].
        apply Nat.ltb_ge in Ex.
        replace (x + N - m)%nat with ((x - m) + 1 * N)%nat by lia.
        rewrite Nat.Div0.mod_add; apply Nat.mod_small; lia. }
      rewrite (Hval a ltac:(lia)), (Hval b ltac:(lia)) in Hmod.
      destruct (a <? m)%nat eqn:Ea; destruct (b <? m)%nat eqn:Eb;
        try apply Nat.ltb_lt in Ea; try apply Nat.ltb_ge in Ea;
        try apply Nat.ltb_lt in Eb; try apply Nat.ltb_ge in Eb; lia. }
    pose proof (seq_NoDup N 0) as Hnd.
    revert Hnd Hinj; generalize (seq 0 N) as l; intros l Hnd Hinj.
    induction Hnd as [|x xs Hnin Hnd' IH]; simpl; [constructor |].
    constructor.
    + intro Hin; apply in_map_iff in Hin; destruct Hin as [y [Hy Hiny]].
      assert (y = x) by (apply Hinj; [right; exact Hiny | left; reflexivity | exact Hy]);
      subst y; contradiction.
    + apply IH; intros a b Ha Hb; apply Hinj; right; assumption.
  - rewrite length_map, length_seq; lia.
  - intros y Hy; apply in_map_iff in Hy; destruct Hy as [n [<- Hn]].
    apply in_seq; pose proof (Nat.mod_upper_bound (n + N - m) N ltac:(lia)); lia.
Qed.

(** ★★ UNIVERSAL CYCLIC CONVOLUTION THEOREM FOR ALL N >= 1:
       F_N(f *_N g)_k == (F_N f)_k * (F_N g)_k in Q[x]/(Phi_N(x))! *)
Theorem cyclo_cyclic_convolution : forall N : nat, forall f g : nat -> Cyclo, forall k : nat,
  (1 <= N)%nat -> (k < N)%nat ->
  cyclo_eq N (cyclo_dft N (cyclo_conv N f g) k)
             (qp_mul (cyclo_dft N f k) (cyclo_dft N g k)).
Proof.
  intros N f g k HN Hk; unfold cyclo_dft, cyclo_conv.
  assert (Hsw :
    qp_eq
      (c_sum (fun n => qp_mul (c_sum (fun m => qp_mul (f m) (g ((n + N - m mod N) mod N))) N)
                              (cyclo_conj N (chi_cyclo k n))) N)
      (c_sum (fun m => qp_mul (f m)
                              (c_sum (fun n => qp_mul (g ((n + N - m mod N) mod N))
                                                      (cyclo_conj N (chi_cyclo k n))) N)) N)).
  { transitivity
      (c_sum (fun n => c_sum (fun m => qp_mul (f m)
                                              (qp_mul (g ((n + N - m mod N) mod N))
                                                      (cyclo_conj N (chi_cyclo k n)))) N) N).
    - apply c_sum_qp_ext; intros n Hn.
      rewrite <- c_sum_mul_r; apply c_sum_qp_ext; intros m Hm; ring.
    - rewrite c_sum_swap; apply c_sum_qp_ext; intros m Hm.
      apply c_sum_mul_l. }
  rewrite (qp_eq_implies_cyclo N _ _ Hsw).
  rewrite <- (qp_eq_implies_cyclo N _ _
                (c_sum_mul_r (fun m => qp_mul (f m) (cyclo_conj N (chi_cyclo k m))) _ N)).
  apply c_sum_ext_bounded; intros m Hm.
  rewrite (Nat.mod_small m N Hm).
  transitivity
    (qp_mul (f m)
            (qp_mul (cyclo_conj N (chi_cyclo k m))
                    (c_sum (fun r => qp_mul (g r) (cyclo_conj N (chi_cyclo k r))) N)));
    [| apply qp_eq_implies_cyclo; ring].
  apply cyclo_mul_compat; [reflexivity |].
  rewrite <- (qp_eq_implies_cyclo N _ _ (c_sum_mul_l (cyclo_conj N (chi_cyclo k m)) _ N)).
  transitivity
    (c_sum (fun n =>
       let r := ((n + N - m) mod N)%nat in
       qp_mul (cyclo_conj N (chi_cyclo k m))
              (qp_mul (g r) (cyclo_conj N (chi_cyclo k r)))) N).
  - apply c_sum_ext_bounded; intros n Hn; cbn zeta.
    set (r := ((n + N - m) mod N)%nat).
    assert (Hr_lt : (r < N)%nat) by (unfold r; apply Nat.mod_upper_bound; lia).
    assert (Hnr : ((m + r) mod N = n)%nat).
    { unfold r.
      destruct (n <? m)%nat eqn:Enm; [apply Nat.ltb_lt in Enm | apply Nat.ltb_ge in Enm].
      - rewrite (Nat.mod_small (n + N - m) N ltac:(lia)).
        replace (m + (n + N - m))%nat with (n + 1 * N)%nat by lia.
        rewrite Nat.Div0.mod_add; apply Nat.mod_small; exact Hn.
      - replace (n + N - m)%nat with ((n - m) + 1 * N)%nat by lia.
        rewrite Nat.Div0.mod_add, (Nat.mod_small (n - m) N ltac:(lia)).
        replace (m + (n - m))%nat with n by lia.
        apply Nat.mod_small; exact Hn. }
    assert (Hchi_split :
      cyclo_eq N (cyclo_conj N (chi_cyclo k n))
                 (qp_mul (cyclo_conj N (chi_cyclo k m)) (cyclo_conj N (chi_cyclo k r)))).
    { unfold chi_cyclo; rewrite <- (qp_eq_implies_cyclo N _ _ (cyclo_conj_mul N _ _)).
      apply (cyclo_conj_compat N _ _ HN).
      rewrite <- (qp_eq_implies_cyclo N _ _ (c_pow_add 0 (k * m) (k * r) zeta)).
      replace (k * m + k * r)%nat with (k * (m + r))%nat by lia.
      rewrite (zeta_pow_mod N (k * n) HN), (zeta_pow_mod N (k * (m + r)) HN).
      assert (Em : ((k * n) mod N = (k * (m + r)) mod N)%nat).
      { rewrite <- Hnr at 1.
        pose proof (Nat.div_mod_eq (m + r) N) as Edm.
        rewrite Edm at 2.
        replace (k * (N * ((m + r) / N) + (m + r) mod N))%nat
          with (k * ((m + r) mod N) + (k * ((m + r) / N)) * N)%nat by nia.
        rewrite Nat.Div0.mod_add; reflexivity. }
      rewrite Em; reflexivity. }
    rewrite Hchi_split; apply qp_eq_implies_cyclo; ring.
  - apply qp_eq_implies_cyclo; cbn zeta.
    rewrite !c_sum_as_list.
    rewrite <- (map_map (fun n => (n + N - m) mod N)%nat
                  (fun r => qp_mul (cyclo_conj N (chi_cyclo k m))
                                   (qp_mul (g r) (cyclo_conj N (chi_cyclo k r))))
                  (seq 0 N)).
    apply list_c_sum_perm, Permutation_map, (cyclic_shift_perm N m HN Hm).
Qed.

(* ---- Normalized Executable Reduction in Q[x]/(Phi_N(x)) ---- *)

Definition qp_qred (p : list Q) : list Q := map Qred p.

Lemma qp_qred_eq : forall p : list Q, qp_eq (qp_qred p) p.
Proof.
  induction p as [|c rest IH]; intro i; unfold qp_qred; simpl.
  - reflexivity.
  - destruct i as [|j]; [exact (Qred_correct c) | exact (IH j)].
Qed.

Definition cyclo_norm (N : nat) (a : Cyclo) : Cyclo :=
  qp_qred (qp_rem (qp_qred a) (cyclotomic N)).

Lemma cyclo_norm_equiv : forall N : nat, forall a : Cyclo,
  (1 <= N)%nat -> cyclo_eq N (cyclo_norm N a) a.
Proof.
  intros N a HN; unfold cyclo_norm.
  rewrite (qp_eq_implies_cyclo N _ _ (qp_qred_eq _)).
  destruct (cyclotomic_monic N HN) as [Hlen _].
  pose proof (kron_rem_equiv Q_field Qeq_dec (cyclotomic N) (qp_qred a)
                ltac:(change (1 <= qp_len (cyclotomic N))%nat; lia)) as Hr.
  change (cyclo_eq N (qp_qred a) (qp_rem (qp_qred a) (cyclotomic N))) in Hr.
  transitivity (qp_qred a); [symmetry; exact Hr | apply qp_eq_implies_cyclo, qp_qred_eq].
Qed.

Definition cyclo_dft_exec (N : nat) (f : nat -> Cyclo) (k : nat) : Cyclo :=
  cyclo_norm N (c_sum (fun j => qp_mul (f j) (c_pow zeta (((N - (k mod N)) * j) mod N))) N).

Definition cyclo_idft_exec (N : nat) (Fhat : nat -> Cyclo) (m : nat) : Cyclo :=
  cyclo_norm N (qp_mul [1 / inject_Z (Z.of_nat N)]
                       (c_sum (fun k => qp_mul (Fhat k) (c_pow zeta ((k * m) mod N))) N)).

Lemma cyclo_dft_exec_equiv : forall N : nat, forall f : nat -> Cyclo, forall k : nat,
  (1 <= N)%nat -> (k < N)%nat ->
  cyclo_eq N (cyclo_dft_exec N f k) (cyclo_dft N f k).
Proof.
  intros N f k HN Hk; unfold cyclo_dft_exec, cyclo_dft.
  rewrite (cyclo_norm_equiv N _ HN).
  apply c_sum_ext_bounded; intros j Hj; apply cyclo_mul_compat; [reflexivity |].
  rewrite (Nat.mod_small k N Hk); unfold chi_cyclo.
  rewrite (qp_eq_implies_cyclo N _ _ (cyclo_conj_zeta_pow N (k * j))).
  rewrite (zeta_pow_mod N ((N - 1) * (k * j)) HN).
  destruct (Nat.eq_dec k 0) as [-> | Hk0].
  - rewrite Nat.sub_0_r, Nat.mul_0_l, Nat.mul_0_r, Nat.mul_comm, Nat.Div0.mod_mul, Nat.Div0.mod_0_l; reflexivity.
  - destruct k as [|k']; [congruence |].
    replace ((N - 1) * (S k' * j))%nat with ((N - S k') * j + (k' * j) * N)%nat by nia.
    rewrite Nat.Div0.mod_add; reflexivity.
Qed.

Lemma cyclo_idft_exec_equiv : forall N : nat, forall Fhat Ghat : nat -> Cyclo, forall m : nat,
  (1 <= N)%nat ->
  (forall k, (k < N)%nat -> cyclo_eq N (Fhat k) (Ghat k)) ->
  cyclo_eq N (cyclo_idft_exec N Fhat m) (cyclo_idft N Ghat m).
Proof.
  intros N Fhat Ghat m HN HF; unfold cyclo_idft_exec, cyclo_idft.
  rewrite (cyclo_norm_equiv N _ HN).
  apply cyclo_mul_compat; [reflexivity |].
  apply c_sum_ext_bounded; intros k Hk.
  apply cyclo_mul_compat; [exact (HF k Hk) |].
  unfold chi_cyclo; symmetry; exact (zeta_pow_mod N (k * m) HN).
Qed.

(** Concrete pentagonal (N = 5) cyclotomic DFT roundtrip on ALL 5 coordinates via vm_compute
    (impossible in ProcessDiscreteCharacters.v, which only handled N = 3, 4!) *)
Lemma cyclo_dft5_pentagonal_showcase :
  let sig5 := fun j : nat => [inject_Z (Z.of_nat (S j))] in
  map (cyclo_idft_exec 5 (cyclo_dft_exec 5 sig5)) [0%nat; 1%nat; 2%nat; 3%nat; 4%nat]
  = [[1]; [2]; [3]; [4]; [5]].
Proof. vm_compute; reflexivity. Qed.


(* ===================================================================== *)
(*  PART III: RADIX-2 COOLEY-TUKEY FAST FOURIER TRANSFORM OVER           *)
(*            Q[x]/(Phi_{2^k}(x)) WITH CERTIFIED BUTTERFLY COST          *)
(* ===================================================================== *)

Fixpoint evens {A : Type} (l : list A) : list A :=
  match l with
  | [] => []
  | [x] => [x]
  | x :: _ :: rest => x :: evens rest
  end.

Fixpoint odds {A : Type} (l : list A) : list A :=
  match l with
  | [] => []
  | [_] => []
  | _ :: y :: rest => y :: odds rest
  end.

Lemma evens_length_even : forall {A : Type} (n : nat) (l : list A),
  length l = (2 * n)%nat -> length (evens l) = n.
Proof.
  intros A n; induction n as [|n' IH]; intros l Hl.
  - destruct l; simpl in Hl; [reflexivity | lia].
  - destruct l as [|x [|y rest]]; simpl in Hl; try lia.
    simpl; f_equal; apply IH; lia.
Qed.

Lemma odds_length_even : forall {A : Type} (n : nat) (l : list A),
  length l = (2 * n)%nat -> length (odds l) = n.
Proof.
  intros A n; induction n as [|n' IH]; intros l Hl.
  - destruct l; simpl in Hl; [reflexivity | lia].
  - destruct l as [|x [|y rest]]; simpl in Hl; try lia.
    simpl; f_equal; apply IH; lia.
Qed.

Lemma nth_evens_even : forall {A : Type} (d : A) (n : nat) (l : list A) (r : nat),
  length l = (2 * n)%nat -> (r < n)%nat ->
  nth r (evens l) d = nth (2 * r) l d.
Proof.
  intros A d n; induction n as [|n' IH]; intros l r Hl Hr; [lia |].
  destruct l as [|x [|y rest]]; simpl in Hl; try lia.
  destruct r as [|r']; simpl; [reflexivity |].
  replace (r' + S (r' + 0))%nat with (S (2 * r'))%nat by lia; simpl.
  apply IH; lia.
Qed.

Lemma nth_odds_even : forall {A : Type} (d : A) (n : nat) (l : list A) (r : nat),
  length l = (2 * n)%nat -> (r < n)%nat ->
  nth r (odds l) d = nth (2 * r + 1) l d.
Proof.
  intros A d n; induction n as [|n' IH]; intros l r Hl Hr; [lia |].
  destruct l as [|x [|y rest]]; simpl in Hl; try lia.
  destruct r as [|r']; simpl; [reflexivity |].
  replace (r' + S (r' + 0) + 1)%nat with (S (2 * r' + 1))%nat by lia; simpl.
  apply IH; lia.
Qed.

Definition fft_top_half (N_top : nat) (w : Cyclo) (E O : list Cyclo) : list Cyclo :=
  map (fun r => cyclo_norm N_top (qp_add (nth r E []) (qp_mul (c_pow w r) (nth r O []))))
      (seq 0 (length E)).

Definition fft_bot_half (N_top : nat) (w : Cyclo) (E O : list Cyclo) : list Cyclo :=
  map (fun r => cyclo_norm N_top (qp_sub (nth r E []) (qp_mul (c_pow w r) (nth r O []))))
      (seq 0 (length E)).

(** Radix-2 Cooley-Tukey Decimation-in-Time FFT returning (spectrum, butterfly_count).
    Each butterfly computes E_r +/- w^r * O_r reduced modulo Phi_{N_top}. *)
Fixpoint fft_ct (k N_top : nat) (w : Cyclo) (l : list Cyclo) : list Cyclo * nat :=
  match k with
  | 0%nat => (map (cyclo_norm N_top) l, 0%nat)
  | S k' =>
      let w2 := cyclo_norm N_top (qp_mul w w) in
      let re := fft_ct k' N_top w2 (evens l) in
      let ro := fft_ct k' N_top w2 (odds l) in
      let top := fft_top_half N_top w (fst re) (fst ro) in
      let bot := fft_bot_half N_top w (fst re) (fst ro) in
      (top ++ bot, (snd re + snd ro + length (fst re))%nat)
  end.

Lemma fft_ct_length : forall k N_top w l,
  length l = pow2 k -> length (fst (fft_ct k N_top w l)) = pow2 k.
Proof.
  induction k as [|k' IH]; intros N_top w l Hl.
  - cbn [fft_ct fst]; rewrite length_map; exact Hl.
  - cbn [fft_ct fst]; cbn [pow2] in Hl.
    set (w2 := cyclo_norm N_top (qp_mul w w)).
    assert (He : length (evens l) = pow2 k') by (apply evens_length_even; exact Hl).
    assert (Ho : length (odds l) = pow2 k') by (apply odds_length_even; exact Hl).
    pose proof (IH N_top w2 (evens l) He) as Hfe.
    rewrite length_app; unfold fft_top_half, fft_bot_half.
    rewrite !length_map, !length_seq, Hfe; cbn [pow2]; lia.
Qed.

(** Certified butterfly count: 2 * B(k) = k * 2^k, i.e. B(k) = k * 2^(k-1) for k >= 1 *)
Theorem fft_ct_butterflies_double : forall k N_top w l,
  length l = pow2 k -> (2 * snd (fft_ct k N_top w l) = k * pow2 k)%nat.
Proof.
  induction k as [|k' IH]; intros N_top w l Hl.
  - reflexivity.
  - cbn [fft_ct snd]; cbn [pow2] in Hl.
    set (w2 := cyclo_norm N_top (qp_mul w w)).
    assert (He : length (evens l) = pow2 k') by (apply evens_length_even; exact Hl).
    assert (Ho : length (odds l) = pow2 k') by (apply odds_length_even; exact Hl).
    pose proof (IH N_top w2 (evens l) He) as Hbe.
    pose proof (IH N_top w2 (odds l) Ho) as Hbo.
    pose proof (fft_ct_length k' N_top w2 (evens l) He) as Hle.
    rewrite Hle; cbn [pow2]; lia.
Qed.

Theorem fft_ct_butterflies : forall k N_top w l,
  (1 <= k)%nat -> length l = pow2 k ->
  snd (fft_ct k N_top w l) = (k * pow2 (k - 1))%nat.
Proof.
  intros k N_top w l Hk Hl.
  pose proof (fft_ct_butterflies_double k N_top w l Hl) as Hd.
  destruct k as [|k']; [lia |].
  replace (S k' - 1)%nat with k' by lia.
  cbn [pow2] in Hd; nia.
Qed.

Definition dft_twiddle (f : nat -> Cyclo) (w : Cyclo) (M m : nat) : Cyclo :=
  c_sum (fun j => qp_mul (f j) (c_pow w (m * j))) M.

Definition is_radix2_twiddle (N_top k : nat) (w : Cyclo) : Prop :=
  match k with
  | 0%nat => True
  | S k' => cyclo_eq N_top (c_pow w (pow2 k')) [- (1)]
  end.

Lemma c_sum_even_odd_split : forall (g : nat -> Cyclo) (H : nat),
  qp_eq (c_sum g (2 * H))
        (qp_add (c_sum (fun q => g (2 * q)%nat) H)
                (c_sum (fun q => g (2 * q + 1)%nat) H)).
Proof.
  intros g H; induction H as [|H' IH].
  - cbn [Nat.mul Nat.add c_sum]; ring.
  - replace (2 * S H')%nat with (S (S (2 * H')))%nat by lia.
    cbn [c_sum]; rewrite IH.
    replace (2 * H' + 1)%nat with (S (2 * H'))%nat by lia; ring.
Qed.

Lemma dft_twiddle_ext_bounded : forall N_top (f g : nat -> Cyclo) w M m,
  (forall j, (j < M)%nat -> cyclo_eq N_top (f j) (g j)) ->
  cyclo_eq N_top (dft_twiddle f w M m) (dft_twiddle g w M m).
Proof.
  intros N_top f g w M m Hfg; unfold dft_twiddle.
  apply c_sum_ext_bounded; intros j Hj; apply cyclo_mul_compat; [exact (Hfg j Hj) | reflexivity].
Qed.

Lemma qp_mul_m1_m1 : qp_eq (qp_mul [- (1)] [- (1)]) [1].
Proof. intro i; destruct i as [|[|i']]; vm_compute; reflexivity. Qed.

Lemma qp_mul_m1_opp : forall a : Cyclo, qp_eq (qp_mul [- (1)] a) (qp_opp a).
Proof.
  intro a; rewrite <- qp_scale_as_mul.
  induction a as [|c rest IH]; intro i; simpl; [reflexivity |].
  destruct i as [|j]; simpl; [change ((- (1)) * c == - c); ring | exact (IH j)].
Qed.

(** General Radix-2 Cooley-Tukey correctness for any twiddle satisfying w^(2^(k-1)) == -1 *)
Theorem fft_ct_correct_gen : forall k N_top w l,
  (1 <= N_top)%nat ->
  length l = pow2 k ->
  is_radix2_twiddle N_top k w ->
  forall m : nat, (m < pow2 k)%nat ->
  cyclo_eq N_top (nth m (fst (fft_ct k N_top w l)) [])
                 (dft_twiddle (fun j => nth j l []) w (pow2 k) m).
Proof.
  induction k as [|k' IH]; intros N_top w l HN Hl Htw m Hm.
  - cbn [pow2] in Hm, Hl; assert (m = 0)%nat by lia; subst m.
    destruct l as [|x rest]; simpl in Hl; [lia |].
    destruct rest; simpl in Hl; [| lia].
    cbn [fft_ct fst nth dft_twiddle pow2 c_sum Nat.mul c_pow].
    rewrite (cyclo_norm_equiv N_top x HN); apply qp_eq_implies_cyclo; ring.
  - set (H := pow2 k') in *.
    change (pow2 (S k')) with (2 * H)%nat in Hl, Hm |- *.
    cbn [is_radix2_twiddle] in Htw; fold H in Htw.
    set (w2 := cyclo_norm N_top (qp_mul w w)).
    assert (Hw2_eq : cyclo_eq N_top w2 (c_pow w 2)).
    { unfold w2; rewrite (cyclo_norm_equiv N_top _ HN); cbn [c_pow]; apply qp_eq_implies_cyclo; ring. }
    assert (Htw2 : is_radix2_twiddle N_top k' w2).
    { destruct k' as [|k'']; simpl; [exact I |].
      rewrite (c_pow_compat N_top w2 (c_pow w 2) (pow2 k'') Hw2_eq).
      rewrite <- (qp_eq_implies_cyclo N_top _ _ (c_pow_mul w 2 (pow2 k''))).
      exact Htw. }
    assert (Hw2_H : cyclo_eq N_top (c_pow w2 H) [1]).
    { rewrite (c_pow_compat N_top w2 (c_pow w 2) H Hw2_eq).
      rewrite <- (qp_eq_implies_cyclo N_top _ _ (c_pow_mul w 2 H)).
      replace (2 * H)%nat with (H + H)%nat by lia.
      rewrite (qp_eq_implies_cyclo N_top _ _ (c_pow_add 0 H H w)).
      rewrite (cyclo_mul_compat N_top _ [- (1)] _ [- (1)] Htw Htw).
      apply qp_eq_implies_cyclo, qp_mul_m1_m1. }
    assert (He_len : length (evens l) = H) by (apply evens_length_even; exact Hl).
    assert (Ho_len : length (odds l) = H) by (apply odds_length_even; exact Hl).
    pose proof (fft_ct_length k' N_top w2 (evens l) He_len) as Hfe_len.
    pose proof (fft_ct_length k' N_top w2 (odds l) Ho_len) as Hfo_len.
    assert (HIHe : forall r, (r < H)%nat ->
      cyclo_eq N_top (nth r (fst (fft_ct k' N_top w2 (evens l))) [])
                     (dft_twiddle (fun q => nth (2 * q) l []) w2 H r)).
    { intros r Hr; rewrite (IH N_top w2 (evens l) HN He_len Htw2 r Hr).
      apply dft_twiddle_ext_bounded; intros q Hq.
      rewrite (nth_evens_even [] H l q Hl Hq); reflexivity. }
    assert (HIHo : forall r, (r < H)%nat ->
      cyclo_eq N_top (nth r (fst (fft_ct k' N_top w2 (odds l))) [])
                     (dft_twiddle (fun q => nth (2 * q + 1) l []) w2 H r)).
    { intros r Hr; rewrite (IH N_top w2 (odds l) HN Ho_len Htw2 r Hr).
      apply dft_twiddle_ext_bounded; intros q Hq.
      rewrite (nth_odds_even [] H l q Hl Hq); reflexivity. }
    assert (Hsplit_dft :
      cyclo_eq N_top (dft_twiddle (fun j => nth j l []) w (2 * H) m)
                     (qp_add (dft_twiddle (fun q => nth (2 * q) l []) w2 H m)
                             (qp_mul (c_pow w m)
                                     (dft_twiddle (fun q => nth (2 * q + 1) l []) w2 H m)))).
    { unfold dft_twiddle.
      rewrite (qp_eq_implies_cyclo N_top _ _
                 (c_sum_even_odd_split (fun j => qp_mul (nth j l []) (c_pow w (m * j))) H)).
      apply cyclo_add_compat.
      - apply c_sum_ext_bounded; intros q Hq; apply cyclo_mul_compat; [reflexivity |].
        replace (m * (2 * q))%nat with (2 * (m * q))%nat by lia.
        rewrite (qp_eq_implies_cyclo N_top _ _ (c_pow_mul w 2 (m * q))).
        symmetry; exact (c_pow_compat N_top w2 (c_pow w 2) (m * q) Hw2_eq).
      - rewrite <- (qp_eq_implies_cyclo N_top _ _ (c_sum_mul_l (c_pow w m) _ H)).
        apply c_sum_ext_bounded; intros q Hq.
        replace (m * (2 * q + 1))%nat with (m + 2 * (m * q))%nat by lia.
        rewrite (qp_eq_implies_cyclo N_top _ _
                   (qp_mul_compat (nth (2 * q + 1) l []) (nth (2 * q + 1) l []) _ _
                      (reflexivity _) (c_pow_add 0 m (2 * (m * q)) w))).
        rewrite (qp_eq_implies_cyclo N_top _ _
                   (qp_mul_compat (nth (2 * q + 1) l []) (nth (2 * q + 1) l []) _ _
                      (reflexivity _)
                      (qp_mul_compat (c_pow w m) (c_pow w m) _ _
                         (reflexivity _) (c_pow_mul w 2 (m * q))))).
        rewrite <- (c_pow_compat N_top w2 (c_pow w 2) (m * q) Hw2_eq).
        apply qp_eq_implies_cyclo; ring. }
    cbn [fft_ct fst]; fold w2.
    set (E := fst (fft_ct k' N_top w2 (evens l))) in *.
    set (O_list := fst (fft_ct k' N_top w2 (odds l))) in *.
    assert (Htop_len : length (fft_top_half N_top w E O_list) = H)
      by (unfold fft_top_half; rewrite length_map, length_seq; exact Hfe_len).
    destruct (Nat.lt_ge_cases m H) as [Hm_lo | Hm_hi].
    + (* Top half: m < H *)
      rewrite app_nth1 by lia.
      unfold fft_top_half.
      set (ftop := fun idx : nat => cyclo_norm N_top (qp_add (nth idx E []) (qp_mul (c_pow w idx) (nth idx O_list [])))).
      rewrite (nth_indep _ [] (ftop 0%nat)) by (rewrite length_map, length_seq; lia).
      rewrite (map_nth ftop), seq_nth by lia; unfold ftop; simpl Nat.add.
      rewrite (cyclo_norm_equiv N_top _ HN), Hsplit_dft.
      apply cyclo_add_compat; [exact (HIHe m Hm_lo) |].
      apply cyclo_mul_compat; [reflexivity | exact (HIHo m Hm_lo)].
    + (* Bottom half: m = H + r, r < H *)
      set (r := (m - H)%nat).
      assert (Hr_lt : (r < H)%nat) by lia.
      assert (Hm_eq : m = (H + r)%nat) by lia.
      rewrite app_nth2 by lia; rewrite Htop_len; fold r.
      unfold fft_bot_half.
      set (fbot := fun idx : nat => cyclo_norm N_top (qp_sub (nth idx E []) (qp_mul (c_pow w idx) (nth idx O_list [])))).
      rewrite (nth_indep _ [] (fbot 0%nat)) by (rewrite length_map, length_seq; lia).
      rewrite (map_nth fbot), seq_nth by lia; unfold fbot; simpl Nat.add.
      rewrite (cyclo_norm_equiv N_top _ HN), Hsplit_dft, Hm_eq.
      assert (Hper : forall g : nat -> Cyclo,
        cyclo_eq N_top (dft_twiddle g w2 H (H + r)) (dft_twiddle g w2 H r)).
      { intro g; unfold dft_twiddle; apply c_sum_ext_bounded; intros q Hq.
        apply cyclo_mul_compat; [reflexivity |].
        replace ((H + r) * q)%nat with (H * q + r * q)%nat by lia.
        rewrite (qp_eq_implies_cyclo N_top _ _ (c_pow_add 0 (H * q) (r * q) w2)).
        rewrite (qp_eq_implies_cyclo N_top _ _
                   (qp_mul_compat _ _ (c_pow w2 (r * q)) (c_pow w2 (r * q))
                      (c_pow_mul w2 H q) (reflexivity _))).
        rewrite (c_pow_compat N_top (c_pow w2 H) [1] q Hw2_H).
        assert (Hones : qp_eq (c_pow [1] q) [1])
          by (clear Hq; induction q as [|q' IHq]; cbn [c_pow]; [reflexivity | rewrite IHq; ring]).
        rewrite (qp_eq_implies_cyclo N_top _ _
                   (qp_mul_compat _ _ (c_pow w2 (r * q)) (c_pow w2 (r * q))
                      Hones (reflexivity _))).
        apply qp_eq_implies_cyclo; ring. }
      rewrite (Hper (fun q => nth (2 * q) l [])), (Hper (fun q => nth (2 * q + 1) l [])).
      assert (Hhalf : cyclo_eq N_top (c_pow w (H + r)) (qp_opp (c_pow w r))).
      { rewrite (qp_eq_implies_cyclo N_top _ _ (c_pow_add 0 H r w)).
        rewrite (cyclo_mul_compat N_top (c_pow w H) [- (1)] (c_pow w r) (c_pow w r) Htw (reflexivity _)).
        apply qp_eq_implies_cyclo, qp_mul_m1_opp. }
      rewrite Hhalf, (HIHe r Hr_lt), (HIHo r Hr_lt).
      apply qp_eq_implies_cyclo; ring.
Qed.

(** Canonical twiddle w = cyclo_conj (2^k) zeta satisfies w^(2^(k-1)) == -1 in Q[x]/(Phi_{2^k}(x)) *)
Lemma cyclo_pow2_twiddle_valid : forall k : nat,
  is_radix2_twiddle (pow2 k) k (cyclo_conj (pow2 k) zeta).
Proof.
  destruct k as [|k']; cbn [is_radix2_twiddle]; [exact I |].
  change (pow2 (S k')) with (2 * pow2 k')%nat.
  set (H := pow2 k').
  set (N := (2 * H)%nat).
  pose proof (pow2_pos k') as Hpos.
  assert (HN1 : (1 <= N)%nat) by lia.
  assert (Hpow_cj : forall m, qp_eq (c_pow (cyclo_conj N zeta) m) (cyclo_conj N (c_pow zeta m))).
  { clear; intro m; induction m as [|h IH]; cbn [c_pow]; [symmetry; apply cyclo_conj_scalar |].
    rewrite cyclo_conj_mul, IH; reflexivity. }
  rewrite (qp_eq_implies_cyclo N _ _ (Hpow_cj H)).
  rewrite (qp_eq_implies_cyclo N _ _ (cyclo_conj_zeta_pow N H)).
  rewrite (zeta_pow_mod N ((N - 1) * H) HN1).
  replace ((N - 1) * H)%nat with (H + (H - 1) * N)%nat by (unfold N; nia).
  rewrite Nat.Div0.mod_add, (Nat.mod_small H N ltac:(unfold N; lia)).
  rewrite (qp_eq_implies_cyclo N _ _ (zeta_pow_is_monom H)).
  pose proof (cyclotomic_pow2_succ k') as Hphi.
  change (pow2 (S k')) with N in Hphi; fold H in Hphi.
  exists [1].
  change (qp_eq (qp_sub (qp_monom H 1) [- (1)]) (qp_mul [1] (cyclotomic N))).
  rewrite Hphi.
  assert (Hpm1 : qp_eq (qp_sub (qp_monom H 1) [- (1)]) (qp_add (qp_monom H 1) [1])).
  { intro i; unfold qp_sub, fp_sub, qp_add; rewrite !fp_coeff_add, fp_coeff_opp.
    destruct i as [|j]; simpl; [lra | destruct j; simpl; lra]. }
  rewrite Hpm1; ring.
Qed.

(** ★★ MASTER RADIX-2 COOLEY-TUKEY FFT THEOREM FOR N = 2^k (k >= 1):
       Exact equality with cyclo_dft in Q[x]/(Phi_{2^k}(x)) + certified butterfly cost k * 2^(k-1)! *)
Theorem cyclo_fft_correct_and_cost : forall k : nat, forall l : list Cyclo,
  (1 <= k)%nat ->
  length l = pow2 k ->
  let N := pow2 k in
  let w := cyclo_conj N zeta in
  snd (fft_ct k N w l) = (k * pow2 (k - 1))%nat /\
  (forall m : nat, (m < N)%nat ->
     cyclo_eq N (nth m (fst (fft_ct k N w l)) [])
                (cyclo_dft N (fun j => nth j l []) m)).
Proof.
  intros k l Hk Hl N w.
  pose proof (pow2_pos k) as HN_pos.
  split.
  - exact (fft_ct_butterflies k N w l Hk Hl).
  - intros m Hm.
    unfold w, N; rewrite (fft_ct_correct_gen k (pow2 k) (cyclo_conj (pow2 k) zeta) l
                            ltac:(lia) Hl (cyclo_pow2_twiddle_valid k) m Hm).
    unfold dft_twiddle, cyclo_dft.
    apply c_sum_ext_bounded; intros j Hj; apply cyclo_mul_compat; [reflexivity |].
    unfold chi_cyclo; clear; generalize (m * j)%nat as p; intro p.
    apply qp_eq_implies_cyclo.
    induction p as [|p' IH]; cbn [c_pow]; [symmetry; apply cyclo_conj_scalar |].
    rewrite cyclo_conj_mul, IH; reflexivity.
Qed.

(** Concrete N = 8 (k = 3) Cooley-Tukey FFT showcase over Q[x]/(x^4 + 1):
    12 Radix-2 butterflies (vs 64 naive DFT multiplications), exact match on all 8 frequencies! *)
Lemma cyclo_fft_8_showcase :
  let sig8 := [[1]; [2]; [3]; [4]; [5]; [6]; [7]; [8]] in
  let res := fft_ct 3 8 (cyclo_conj 8 zeta) sig8 in
  snd res = 12%nat /\
  fst res = map (cyclo_dft_exec 8 (fun j => nth j sig8 [])) (seq 0 8).
Proof. vm_compute; split; reflexivity. Qed.

(* ===================================================================== *)
(*  PART IV: NONLINEAR BEST-K-TERM COMPRESSION, SHARP STECHKIN BOUND,    *)
(*           UNIVERSAL DELTA/2 QUANTIZED CODEC, & GRAY-CODE SEQUENCY     *)
(* ===================================================================== *)

(* ---- IV.1: Arbitrary Boolean Masks & Nonlinear Parseval Residual ---- *)

Fixpoint mask_weight (mask : nat -> bool) (N : nat) : nat :=
  match N with
  | 0%nat => 0%nat
  | S n' => ((if mask n' then 1%nat else 0%nat) + mask_weight mask n')%nat
  end.

Definition spec_mask (c : nat -> Q) (mask : nat -> bool) (i : nat) : Q :=
  if mask i then c i else 0.

Definition captured_mask (c : nat -> Q) (mask : nat -> bool) (N : nat) : Q :=
  q_sum (fun i => if mask i then c i * c i else 0) N.

Definition dropped_mask (c : nat -> Q) (mask : nat -> bool) (N : nat) : Q :=
  q_sum (fun i => if mask i then 0 else c i * c i) N.

Definition walsh_rec_mask (k : nat) (mask : nat -> bool) (f : nat -> Q) (m : nat) : Q :=
  op_apply (had k) (spec_mask (op_apply (had k) f (pow2 k)) mask) (pow2 k) m
  / inject_Z (Z.of_nat (pow2 k)).

Lemma captured_plus_dropped_mask : forall (c : nat -> Q) (mask : nat -> bool) (N : nat),
  captured_mask c mask N + dropped_mask c mask N == q_sum (fun i => c i * c i) N.
Proof.
  intros c mask N; unfold captured_mask, dropped_mask.
  induction N as [|n' IH]; cbn [q_sum]; [ring |].
  destruct (mask n'); lra.
Qed.

Lemma dropped_mask_as_inner : forall (c : nat -> Q) (mask : nat -> bool) (N : nat),
  seq_inner (fun i => c i - spec_mask c mask i) (fun i => c i - spec_mask c mask i) N
  == dropped_mask c mask N.
Proof.
  intros c mask N; unfold seq_inner, dropped_mask, spec_mask.
  apply q_sum_ext; intro i; destruct (mask i); ring.
Qed.

Lemma pow2_Q_pos : forall k : nat, 0 < inject_Z (Z.of_nat (pow2 k)).
Proof. intro k; pose proof (pow2_pos k); change 0 with (inject_Z 0); rewrite <- Zlt_Qlt; lia. Qed.

Lemma pow2_Q_neq0 : forall k : nat, ~ inject_Z (Z.of_nat (pow2 k)) == 0.
Proof. intro k; pose proof (pow2_Q_pos k); lra. Qed.

Lemma walsh_mask_resid_transform : forall k f mask m,
  (m < pow2 k)%nat ->
  f m - walsh_rec_mask k mask f m
  == op_apply (had k)
       (fun i => op_apply (had k) f (pow2 k) i - spec_mask (op_apply (had k) f (pow2 k)) mask i)
       (pow2 k) m / inject_Z (Z.of_nat (pow2 k)).
Proof.
  intros k f mask m Hm; unfold walsh_rec_mask.
  rewrite (op_apply_sub (had k) (op_apply (had k) f (pow2 k))
                        (spec_mask (op_apply (had k) f (pow2 k)) mask) (pow2 k) m).
  rewrite (walsh_HH k f m Hm).
  field; apply pow2_Q_neq0.
Qed.

Theorem walsh_mask_error_eq : forall k f mask,
  let Nq := inject_Z (Z.of_nat (pow2 k)) in
  let Hf := op_apply (had k) f (pow2 k) in
  Nq * seq_inner (fun m => f m - walsh_rec_mask k mask f m)
                 (fun m => f m - walsh_rec_mask k mask f m) (pow2 k)
  == dropped_mask Hf mask (pow2 k) /\
  dropped_mask Hf mask (pow2 k) == Nq * seq_inner f f (pow2 k) - captured_mask Hf mask (pow2 k).
Proof.
  intros k f mask Nq Hf.
  pose proof (pow2_Q_neq0 k) as Hnz.
  split.
  - set (d := fun i => Hf i - spec_mask Hf mask i).
    transitivity (Nq * seq_inner (fun m => op_apply (had k) d (pow2 k) m / Nq)
                                 (fun m => op_apply (had k) d (pow2 k) m / Nq) (pow2 k)).
    + apply Qmult_comp; [reflexivity |].
      apply seq_inner_ext_bounded; intros m Hm; exact (walsh_mask_resid_transform k f mask m Hm).
    + transitivity (Nq * ((1 / (Nq * Nq)) * seq_inner (op_apply (had k) d (pow2 k))
                                                      (op_apply (had k) d (pow2 k)) (pow2 k))).
      * apply Qmult_comp; [reflexivity |]; unfold seq_inner.
        rewrite <- (q_sum_scale (1 / (Nq * Nq))
                      (fun i => op_apply (had k) d (pow2 k) i * op_apply (had k) d (pow2 k) i) (pow2 k)).
        apply q_sum_ext; intro i; field; exact Hnz.
      * rewrite (parseval_walsh k d); unfold d; rewrite (dropped_mask_as_inner Hf mask (pow2 k)).
        unfold Nq; field; exact Hnz.
  - pose proof (captured_plus_dropped_mask Hf mask (pow2 k)) as Hcd.
    change (q_sum (fun i => Hf i * Hf i) (pow2 k)) with (seq_inner Hf Hf (pow2 k)) in Hcd.
    unfold Hf in Hcd at 3 4; rewrite (parseval_walsh k f) in Hcd; unfold Nq; lra.
Qed.

(* ---- IV.2: Insertion Sort by Non-Increasing Energy & Global Optimality of Best-K ---- *)

Fixpoint list_q_sum (l : list Q) : Q :=
  match l with
  | [] => 0
  | x :: xs => x + list_q_sum xs
  end.

Lemma list_q_sum_app : forall a b : list Q,
  list_q_sum (a ++ b) == list_q_sum a + list_q_sum b.
Proof.
  induction a as [|x xs IH]; intro b; simpl; [ring | rewrite IH; ring].
Qed.

Lemma list_q_sum_perm : forall l1 l2 : list Q,
  Permutation l1 l2 -> list_q_sum l1 == list_q_sum l2.
Proof.
  intros l1 l2 Hp; induction Hp; simpl; [reflexivity | lra | lra | lra].
Qed.

Lemma q_sum_as_list_q_sum : forall (g : nat -> Q) (N : nat),
  q_sum g N == list_q_sum (map g (seq 0 N)).
Proof.
  intros g N; induction N as [|n' IH]; cbn [q_sum]; [reflexivity |].
  replace (seq 0 (S n')) with (seq 0 (n' + 1)) by (f_equal; lia).
  rewrite seq_app, map_app, list_q_sum_app; cbn [seq map list_q_sum Nat.add].
  rewrite IH; ring.
Qed.

Fixpoint is_sorted_desc_by (w : nat -> Q) (l : list nat) : Prop :=
  match l with
  | [] => True
  | x :: xs => Forall (fun y => w y <= w x) xs /\ is_sorted_desc_by w xs
  end.

Fixpoint insert_desc (w : nat -> Q) (i : nat) (l : list nat) : list nat :=
  match l with
  | [] => [i]
  | j :: rest =>
      if Qle_bool (w j) (w i) then i :: j :: rest else j :: insert_desc w i rest
  end.

Definition sort_idx_desc (w : nat -> Q) (N : nat) : list nat :=
  fold_right (insert_desc w) [] (seq 0 N).

Lemma insert_desc_perm : forall w i l,
  Permutation (insert_desc w i l) (i :: l).
Proof.
  intros w i l; induction l as [|j rest IH]; simpl; [reflexivity |].
  destruct (Qle_bool (w j) (w i)); [reflexivity |].
  transitivity (j :: i :: rest); [constructor; exact IH | apply perm_swap].
Qed.

Lemma sort_idx_desc_perm : forall w N,
  Permutation (sort_idx_desc w N) (seq 0 N).
Proof.
  intros w N; unfold sort_idx_desc.
  generalize (seq 0 N) as s; induction s as [|i rest IH]; simpl; [reflexivity |].
  transitivity (i :: fold_right (insert_desc w) [] rest);
    [apply insert_desc_perm | constructor; exact IH].
Qed.

Lemma insert_desc_sorted : forall w i l,
  is_sorted_desc_by w l -> is_sorted_desc_by w (insert_desc w i l).
Proof.
  intros w i l; induction l as [|j rest IH]; simpl; intro Hs.
  - split; [constructor | exact I].
  - destruct Hs as [Hfj Hsr].
    destruct (Qle_bool (w j) (w i)) eqn:Eb.
    + apply Qle_bool_iff in Eb.
      simpl; split; [| split; [exact Hfj | exact Hsr]].
      constructor; [exact Eb |].
      rewrite Forall_forall in Hfj |- *; intros y Hy; pose proof (Hfj y Hy); lra.
    + assert (Hgt : w i <= w j).
      { destruct (Qlt_le_dec (w i) (w j)) as [Hlt | Hle]; [lra |].
        apply Qle_bool_iff in Hle; congruence. }
      simpl; split; [| exact (IH Hsr)].
      rewrite Forall_forall in Hfj |- *; intros y Hy.
      pose proof (Permutation_in y (insert_desc_perm w i rest) Hy) as [<- | Hin];
        [exact Hgt | exact (Hfj y Hin)].
Qed.

Lemma sort_idx_desc_sorted : forall w N,
  is_sorted_desc_by w (sort_idx_desc w N).
Proof.
  intros w N; unfold sort_idx_desc.
  generalize (seq 0 N) as s; induction s as [|i rest IH]; simpl; [exact I |].
  apply insert_desc_sorted, IH.
Qed.

Fixpoint count_true_list (mask : nat -> bool) (l : list nat) : nat :=
  match l with
  | [] => 0%nat
  | x :: xs => ((if mask x then 1%nat else 0%nat) + count_true_list mask xs)%nat
  end.

Lemma count_true_perm : forall mask l1 l2,
  Permutation l1 l2 -> count_true_list mask l1 = count_true_list mask l2.
Proof.
  intros mask l1 l2 Hp; induction Hp; simpl; lia.
Qed.

Lemma mask_weight_as_count_true : forall mask N,
  mask_weight mask N = count_true_list mask (seq 0 N).
Proof.
  intros mask N; induction N as [|n' IH]; cbn [mask_weight]; [reflexivity |].
  replace (seq 0 (S n')) with (seq 0 (n' + 1)) by (f_equal; lia).
  rewrite seq_app; simpl.
  assert (Happ : forall a b, count_true_list mask (a ++ b) = (count_true_list mask a + count_true_list mask b)%nat)
    by (induction a as [|x xs IHa]; intro b; simpl; [reflexivity | rewrite IHa; lia]).
  rewrite Happ; simpl; rewrite IH; lia.
Qed.

Lemma sorted_mask_sum_le_firstn : forall (w : nat -> Q) (s : list nat) (K : nat) (mask : nat -> bool),
  is_sorted_desc_by w s ->
  NoDup s ->
  (forall i, In i s -> 0 <= w i) ->
  (count_true_list mask s <= K)%nat ->
  list_q_sum (map (fun i => if mask i then w i else 0) s)
  <= list_q_sum (map w (firstn K s)).
Proof.
  intros w s; induction s as [|x xs IH]; intros K mask Hs Hnd Hnn Hcnt; simpl.
  - destruct K; simpl; lra.
  - inversion Hnd as [|? ? Hnin Hnd']; subst.
    destruct Hs as [Hfx Hsx].
    assert (Hnn_xs : forall i, In i xs -> 0 <= w i)
      by (intros i Hi; apply Hnn; right; exact Hi).
    assert (Hwx : 0 <= w x) by (apply Hnn; left; reflexivity).
    destruct K as [|K']; simpl in Hcnt |- *.
    + destruct (mask x) eqn:Emx; [simpl in Hcnt; lia |].
      assert (Hc0 : count_true_list mask xs = 0%nat) by (simpl in Hcnt; lia).
      assert (Hz : list_q_sum (map (fun i => if mask i then w i else 0) xs) == 0).
      { clear -Hc0; induction xs as [|y ys IHy]; simpl in *; [reflexivity |].
        destruct (mask y); [lia | rewrite (IHy ltac:(lia)); ring]. }
      lra.
    + destruct (mask x) eqn:Emx.
      * assert (Hc' : (count_true_list mask xs <= K')%nat) by (simpl in Hcnt; lia).
        pose proof (IH K' mask Hsx Hnd' Hnn_xs Hc') as Hrec; lra.
      * destruct (Nat.le_gt_cases (count_true_list mask xs) K') as [Hle | Hgt].
        -- pose proof (IH K' mask Hsx Hnd' Hnn_xs Hle) as Hrec; lra.
        -- assert (Hex : exists z, In z xs /\ mask z = true).
           { clear -Hgt; induction xs as [|y ys IHy]; simpl in Hgt; [lia |].
             destruct (mask y) eqn:Emy; [exists y; split; [left; reflexivity | exact Emy] |].
             destruct (IHy ltac:(lia)) as [z [Hz Emz]]; exists z; split; [right; exact Hz | exact Emz]. }
           destruct Hex as [z [Hz Emz]].
           set (mask' := fun i => if Nat.eqb i z then false else mask i).
           assert (Hsplit_z :
             count_true_list mask xs = S (count_true_list mask' xs) /\
             list_q_sum (map (fun i => if mask i then w i else 0) xs)
             == w z + list_q_sum (map (fun i => if mask' i then w i else 0) xs)).
           { clear -Hz Emz Hnd'; unfold mask'.
             induction xs as [|y ys IHy]; [contradiction |].
             inversion Hnd' as [|? ? Hny Hndy]; subst.
             destruct Hz as [<- | Hzy]; simpl.
             - rewrite Nat.eqb_refl, Emz.
               assert (Hsame : count_true_list (fun i => if Nat.eqb i y then false else mask i) ys =
                               count_true_list mask ys /\
                               list_q_sum (map (fun i => if (if Nat.eqb i y then false else mask i) then w i else 0) ys) ==
                               list_q_sum (map (fun i => if mask i then w i else 0) ys)).
               { clear -Hny; induction ys as [|u us IHu]; simpl; [split; reflexivity |].
                 assert (Hne : Nat.eqb u y = false)
                   by (apply Nat.eqb_neq; intro E; subst u; apply Hny; left; reflexivity).
                 destruct (IHu (fun H => Hny (or_intror H))) as [Hc Hs]; rewrite Hne, Hc, Hs; split; reflexivity. }
               destruct Hsame as [Hc Hs]; rewrite Hc, Hs; split; [lia | ring].
             - assert (Hne : Nat.eqb y z = false)
                 by (apply Nat.eqb_neq; intro E; subst y; contradiction).
               rewrite Hne; destruct (IHy Hndy Hzy) as [Hc Hs].
               rewrite Hc, Hs; destruct (mask y); split; try lia; lra. }
           destruct Hsplit_z as [Hcnt_z Hsum_z].
           assert (Hc' : (count_true_list mask' xs <= K')%nat) by (simpl in Hcnt; lia).
           pose proof (IH K' mask' Hsx Hnd' Hnn_xs Hc') as Hrec.
           rewrite Forall_forall in Hfx; pose proof (Hfx z Hz) as Hwz_le.
           lra.
Qed.

Definition best_K_list (c : nat -> Q) (N K : nat) : list nat :=
  firstn K (sort_idx_desc (fun i => c i * c i) N).

Definition best_K_mask (c : nat -> Q) (N K : nat) (i : nat) : bool :=
  existsb (Nat.eqb i) (best_K_list c N K).

Lemma existsb_eqb_iff : forall (i : nat) (l : list nat),
  existsb (Nat.eqb i) l = true <-> In i l.
Proof.
  intros i l; rewrite existsb_exists; split.
  - intros [x [Hx He]]; apply Nat.eqb_eq in He; subst x; exact Hx.
  - intro Hi; exists i; split; [exact Hi | apply Nat.eqb_refl].
Qed.

Lemma best_K_mask_captured_eq_firstn : forall (c : nat -> Q) (N K : nat),
  (K <= N)%nat ->
  captured_mask c (best_K_mask c N K) N
  == list_q_sum (map (fun i => c i * c i) (best_K_list c N K)) /\
  mask_weight (best_K_mask c N K) N = K.
Proof.
  intros c N K HK.
  set (w := fun i => c i * c i).
  set (s := sort_idx_desc w N).
  pose proof (sort_idx_desc_perm w N) as Hperm; fold s in Hperm.
  assert (Hnd : NoDup s) by (exact (Permutation_NoDup (Permutation_sym Hperm) (seq_NoDup N 0))).
  assert (Hlen : length s = N)
    by (rewrite (Permutation_length Hperm), length_seq; reflexivity).
  unfold captured_mask, best_K_mask, best_K_list; fold w s.
  rewrite q_sum_as_list_q_sum, mask_weight_as_count_true.
  rewrite <- (list_q_sum_perm _ _ (Permutation_map _ Hperm)).
  rewrite <- (count_true_perm _ _ _ Hperm).
  pose proof (firstn_skipn K s) as Hfs.
  rewrite <- Hfs in Hnd.
  set (u := firstn K s) in *; set (v := skipn K s) in *.
  assert (Hu_len : length u = K) by (unfold u; rewrite length_firstn; lia).
  assert (Hdisj : forall x, In x u -> In x v -> False).
  { clear -Hnd; induction u as [|a u' IH]; simpl; [contradiction |].
    inversion Hnd as [|? ? Hnin Hnd']; subst.
    intros x [<- | Hxu] Hxv; [apply Hnin, in_or_app; right; exact Hxv | exact (IH Hnd' x Hxu Hxv)]. }
  rewrite <- Hfs.
  rewrite map_app, list_q_sum_app.
  assert (Hcnt_app : forall a b m, count_true_list m (a ++ b) = (count_true_list m a + count_true_list m b)%nat)
    by (induction a as [|x xs IHa]; intros b m; simpl; [reflexivity | rewrite IHa; lia]).
  rewrite Hcnt_app.
  assert (Hu_true : forall x, In x u -> existsb (Nat.eqb x) u = true)
    by (intros x Hx; apply existsb_eqb_iff; exact Hx).
  assert (Hv_false : forall x, In x v -> existsb (Nat.eqb x) u = false).
  { intros x Hx; destruct (existsb (Nat.eqb x) u) eqn:E; [| reflexivity].
    apply existsb_eqb_iff in E; exfalso; exact (Hdisj x E Hx). }
  assert (Hmap_u : map (fun i => if existsb (Nat.eqb i) u then c i * c i else 0) u = map w u)
    by (apply map_ext_in; intros x Hx; rewrite (Hu_true x Hx); reflexivity).
  assert (Hsum_v : list_q_sum (map (fun i => if existsb (Nat.eqb i) u then c i * c i else 0) v) == 0).
  { clear -Hv_false; induction v as [|y ys IHy]; simpl; [reflexivity |].
    rewrite (Hv_false y (or_introl eq_refl)), (IHy (fun z Hz => Hv_false z (or_intror Hz))); ring. }
  assert (Hcnt_u : count_true_list (fun i => existsb (Nat.eqb i) u) u = length u).
  { assert (Hgen : forall w0, (forall x, In x w0 -> existsb (Nat.eqb x) u = true) ->
              count_true_list (fun i => existsb (Nat.eqb i) u) w0 = length w0).
    { induction w0 as [|y ys IHy]; intro Hw0; cbn [count_true_list length]; [reflexivity |].
      rewrite (Hw0 y (or_introl eq_refl)), (IHy (fun z Hz => Hw0 z (or_intror Hz))); reflexivity. }
    exact (Hgen u Hu_true). }
  assert (Hcnt_v : count_true_list (fun i => existsb (Nat.eqb i) u) v = 0%nat).
  { clear -Hv_false; induction v as [|y ys IHy]; simpl; [reflexivity |].
    rewrite (Hv_false y (or_introl eq_refl)), (IHy (fun z Hz => Hv_false z (or_intror Hz))); reflexivity. }
  split; [rewrite Hmap_u, Hsum_v; ring | rewrite Hcnt_u, Hcnt_v, Hu_len; lia].
Qed.

(** ★★ GLOBAL OPTIMALITY OF NONLINEAR BEST-K-TERM SELECTION OVER ALL MASKS OF WEIGHT <= K *)
Theorem best_K_global_optimality : forall (c : nat -> Q) (N K : nat) (mask : nat -> bool),
  (K <= N)%nat ->
  (mask_weight mask N <= K)%nat ->
  mask_weight (best_K_mask c N K) N = K /\
  captured_mask c mask N <= captured_mask c (best_K_mask c N K) N /\
  dropped_mask c (best_K_mask c N K) N <= dropped_mask c mask N.
Proof.
  intros c N K mask HK Hmw.
  destruct (best_K_mask_captured_eq_firstn c N K HK) as [Hbest_eq Hbest_wt].
  set (w := fun i => c i * c i).
  set (s := sort_idx_desc w N).
  pose proof (sort_idx_desc_perm w N) as Hperm; fold s in Hperm.
  pose proof (sort_idx_desc_sorted w N) as Hsort; fold s in Hsort.
  assert (Hnd : NoDup s) by (exact (Permutation_NoDup (Permutation_sym Hperm) (seq_NoDup N 0))).
  assert (Hcnt : (count_true_list mask s <= K)%nat).
  { rewrite (count_true_perm mask s (seq 0 N) Hperm), <- mask_weight_as_count_true; exact Hmw. }
  assert (Hcap_le : captured_mask c mask N <= captured_mask c (best_K_mask c N K) N).
  { rewrite Hbest_eq; unfold captured_mask, best_K_list; fold w s.
    rewrite q_sum_as_list_q_sum, <- (list_q_sum_perm _ _ (Permutation_map _ Hperm)).
    apply sorted_mask_sum_le_firstn; [exact Hsort | exact Hnd | intros i _; apply q_sq_nonneg | exact Hcnt]. }
  pose proof (captured_plus_dropped_mask c mask N) as Hcd1.
  pose proof (captured_plus_dropped_mask c (best_K_mask c N K) N) as Hcd2.
  split; [exact Hbest_wt | split; [exact Hcap_le | lra]].
Qed.

(** Walsh best-K reconstruction minimizes L2 squared error over ALL masks of weight <= K *)
Theorem walsh_best_K_minimal_error : forall (k K : nat) (f : nat -> Q) (mask : nat -> bool),
  (K <= pow2 k)%nat ->
  (mask_weight mask (pow2 k) <= K)%nat ->
  let Hf := op_apply (had k) f (pow2 k) in
  let best := best_K_mask Hf (pow2 k) K in
  seq_inner (fun m => f m - walsh_rec_mask k best f m)
            (fun m => f m - walsh_rec_mask k best f m) (pow2 k)
  <= seq_inner (fun m => f m - walsh_rec_mask k mask f m)
               (fun m => f m - walsh_rec_mask k mask f m) (pow2 k).
Proof.
  intros k K f mask HK Hmw Hf best.
  pose proof (pow2_Q_pos k) as Hpos.
  destruct (walsh_mask_error_eq k f best) as [Eb _].
  destruct (walsh_mask_error_eq k f mask) as [Em _].
  destruct (best_K_global_optimality Hf (pow2 k) K mask HK Hmw) as [_ [_ Hdrop]].
  fold Hf best in Eb, Hdrop; fold Hf in Em.
  apply (proj1 (Qmult_le_l _ _ (inject_Z (Z.of_nat (pow2 k))) Hpos)).
  lra.
Qed.

(** Concrete witness (N = 4, K = 1): on high-sequency signal f = had 2 3 = (1,-1,-1,1),
    linear first-K loses 100% of energy (error = 4), while nonlinear best-K is lossless (error = 0)! *)
Lemma best_K_strictly_beats_first_K :
  let f := had 2 3 in
  let Hf := op_apply (had 2) f 4 in
  let best1 := best_K_mask Hf 4 1 in
  seq_inner (fun m => f m - walsh_rec 2 1 f m)
            (fun m => f m - walsh_rec 2 1 f m) 4 == 4 /\
  seq_inner (fun m => f m - walsh_rec_mask 2 best1 f m)
            (fun m => f m - walsh_rec_mask 2 best1 f m) 4 == 0.
Proof. split; vm_compute; reflexivity. Qed.

(* ---- IV.3: Sharp Constructive Stechkin Theorem over Q ---- *)

Fixpoint is_sorted_Q_desc (l : list Q) : Prop :=
  match l with
  | [] => True
  | x :: xs => Forall (fun y => y <= x) xs /\ is_sorted_Q_desc xs
  end.

Lemma list_q_sum_nonneg : forall l : list Q,
  Forall (fun x => 0 <= x) l -> 0 <= list_q_sum l.
Proof.
  intros l Hfa; induction Hfa as [|x xs Hx _ IH]; simpl; lra.
Qed.

Lemma sorted_Q_desc_app : forall u v : list Q, forall b : Q,
  is_sorted_Q_desc (u ++ b :: v) ->
  Forall (fun x => b <= x) u /\ Forall (fun y => y <= b) (b :: v).
Proof.
  induction u as [|a u' IH]; intros v b Hs; simpl in Hs.
  - destruct Hs as [Hfb _]; split; [constructor | constructor; [lra | exact Hfb]].
  - destruct Hs as [Hfa Hsu].
    destruct (IH v b Hsu) as [Hu Hb].
    rewrite Forall_forall in Hfa.
    assert (Hba : b <= a) by (apply Hfa, in_or_app; right; left; reflexivity).
    split; [constructor; [exact Hba | exact Hu] | exact Hb].
Qed.

Lemma list_q_sum_ge_const : forall (u : list Q) (b : Q),
  Forall (fun x => b <= x) u ->
  inject_Z (Z.of_nat (length u)) * b <= list_q_sum u.
Proof.
  intros u b Hfa; induction Hfa as [|x xs Hbx _ IH]; cbn [length list_q_sum];
    [change (inject_Z (Z.of_nat 0)) with 0; lra |].
  rewrite Nat2Z.inj_succ; unfold Z.succ; rewrite inject_Z_plus; change (inject_Z 1) with 1; nra.
Qed.

Lemma list_sq_sum_le_max_l1 : forall (v : list Q) (b : Q),
  Forall (fun y => 0 <= y) v ->
  Forall (fun y => y <= b) v ->
  list_q_sum (map (fun y => y * y) v) <= b * list_q_sum v.
Proof.
  intros v b Hnn; induction Hnn as [|y ys Hy _ IH]; intro Hle; simpl; [lra |].
  inversion Hle as [|? ? Hyb Hley]; subst.
  pose proof (IH Hley) as Hrec; nra.
Qed.

(** Sharp elementary Stechkin inequality: for non-increasing a_0 >= ... >= a_{n-1} >= 0 and 1 <= K <= n,
    4 * K * Sum_{r >= K} a_r^2 <= (Sum_{r < n} a_r)^2 *)
Theorem stechkin_sorted_tail_bound : forall (l : list Q) (K : nat),
  is_sorted_Q_desc l ->
  Forall (fun x => 0 <= x) l ->
  (1 <= K)%nat -> (K <= length l)%nat ->
  4 * inject_Z (Z.of_nat K) * list_q_sum (map (fun x => x * x) (skipn K l))
  <= list_q_sum l * list_q_sum l.
Proof.
  intros l K Hsort Hnn HK1 HKlen.
  set (Kq := inject_Z (Z.of_nat K)).
  assert (HKq_pos : 0 < Kq) by (unfold Kq; change 0 with (inject_Z 0); rewrite <- Zlt_Qlt; lia).
  destruct (skipn K l) as [|b rest] eqn:Esk.
  - simpl; pose proof (q_sq_nonneg (list_q_sum l)); nra.
  - pose proof (firstn_skipn K l) as Hfs; rewrite Esk in Hfs.
    set (u := firstn K l) in *.
    assert (Hu_len : length u = K) by (unfold u; rewrite length_firstn; lia).
    rewrite <- Hfs in Hsort, Hnn |- *.
    destruct (sorted_Q_desc_app u rest b Hsort) as [Hu_ge Hv_le].
    apply Forall_app in Hnn; destruct Hnn as [Hu_nn Hv_nn].
    assert (Hb_nn : 0 <= b) by (inversion Hv_nn; assumption).
    pose proof (list_q_sum_ge_const u b Hu_ge) as HS1_ge; rewrite Hu_len in HS1_ge; fold Kq in HS1_ge.
    pose proof (list_sq_sum_le_max_l1 (b :: rest) b Hv_nn Hv_le) as Htail_le.
    pose proof (list_q_sum_nonneg (b :: rest) Hv_nn) as HS2_nn.
    rewrite list_q_sum_app.
    set (S1 := list_q_sum u) in *; set (S2 := list_q_sum (b :: rest)) in *.
    set (T := list_q_sum (map (fun x => x * x) (b :: rest))) in *.
    assert (Hstep1 : 4 * Kq * T <= 4 * (Kq * b) * S2) by nra.
    assert (Hstep2 : 4 * (Kq * b) * S2 <= 4 * S1 * S2) by nra.
    pose proof (q_sq_nonneg (S1 - S2)) as Hdiff; nra.
Qed.

Lemma qabs_sq : forall x : Q, Qabs x * Qabs x == x * x.
Proof.
  intro x; destruct (Qlt_le_dec x 0) as [Hlt | Hle].
  - rewrite (Qabs_neg x ltac:(lra)); ring.
  - rewrite (Qabs_pos x Hle); ring.
Qed.

Lemma sq_le_imp_qabs_le : forall x y : Q, x * x <= y * y -> Qabs x <= Qabs y.
Proof.
  intros x y Hsq.
  pose proof (Qabs_nonneg x) as Hx.
  pose proof (Qabs_nonneg y) as Hy.
  rewrite <- (qabs_sq x), <- (qabs_sq y) in Hsq.
  destruct (Qlt_le_dec (Qabs y) (Qabs x)) as [Hgt | Hle]; [| exact Hle].
  nra.
Qed.

(** ★★ SHARP CONSTRUCTIVE STECHKIN BOUND FOR BEST-K-TERM COMPRESSION:
       dropped_mask c (best_K_mask c N K) N <= ||c||_1^2 / (4 * K)! *)
Theorem stechkin_best_K_bound : forall (c : nat -> Q) (N K : nat),
  (1 <= K)%nat -> (K <= N)%nat ->
  let l1 := q_sum (fun i => Qabs (c i)) N in
  dropped_mask c (best_K_mask c N K) N
  <= (l1 * l1) / (4 * inject_Z (Z.of_nat K)).
Proof.
  intros c N K HK1 HKN l1.
  set (w := fun i => c i * c i).
  set (s := sort_idx_desc w N).
  pose proof (sort_idx_desc_perm w N) as Hperm; fold s in Hperm.
  pose proof (sort_idx_desc_sorted w N) as Hsort_idx; fold s in Hsort_idx.
  assert (Hs_len : length s = N) by (rewrite (Permutation_length Hperm), length_seq; reflexivity).
  set (mags := map (fun i => Qabs (c i)) s).
  assert (Hmags_len : length mags = N) by (unfold mags; rewrite length_map; exact Hs_len).
  assert (Hmags_sort : is_sorted_Q_desc mags).
  { unfold mags; clear -Hsort_idx.
    induction s as [|x xs IH]; simpl in *; [exact I |].
    destruct Hsort_idx as [Hfx Hsx]; split; [| exact (IH Hsx)].
    rewrite Forall_forall in Hfx |- *; intros a Ha.
    apply in_map_iff in Ha; destruct Ha as [y [<- Hy]].
    apply sq_le_imp_qabs_le, (Hfx y Hy). }
  assert (Hmags_nn : Forall (fun x => 0 <= x) mags).
  { unfold mags; apply Forall_forall; intros a Ha; apply in_map_iff in Ha.
    destruct Ha as [y [<- _]]; apply Qabs_nonneg. }
  assert (Hl1_eq : list_q_sum mags == l1).
  { unfold mags, l1; rewrite q_sum_as_list_q_sum.
    exact (list_q_sum_perm _ _ (Permutation_map (fun i => Qabs (c i)) Hperm)). }
  assert (Hdrop_eq : dropped_mask c (best_K_mask c N K) N
                     == list_q_sum (map (fun x => x * x) (skipn K mags))).
  { destruct (best_K_mask_captured_eq_firstn c N K HKN) as [Hcap _].
    pose proof (captured_plus_dropped_mask c (best_K_mask c N K) N) as Hcd.
    assert (Htot : q_sum w N == list_q_sum (map w (firstn K s)) + list_q_sum (map w (skipn K s))).
    { rewrite q_sum_as_list_q_sum, <- (list_q_sum_perm _ _ (Permutation_map w Hperm)).
      rewrite <- (firstn_skipn K s) at 1; rewrite map_app, list_q_sum_app; reflexivity. }
    assert (Hsk_eq : list_q_sum (map (fun x => x * x) (skipn K mags)) == list_q_sum (map w (skipn K s))).
    { unfold mags; rewrite skipn_map, map_map.
      clear; induction (skipn K s) as [|i rest IH]; simpl; [reflexivity |].
      rewrite qabs_sq, IH; unfold w; reflexivity. }
    unfold best_K_list, s, w in Hcap, Htot, Hsk_eq; lra. }
  pose proof (stechkin_sorted_tail_bound mags K Hmags_sort Hmags_nn HK1 ltac:(lia)) as Hst.
  rewrite Hl1_eq, <- Hdrop_eq in Hst.
  set (Kq := inject_Z (Z.of_nat K)) in *.
  assert (HKq_pos : 0 < 4 * Kq)
    by (assert (0 < Kq) by (unfold Kq; change 0 with (inject_Z 0); rewrite <- Zlt_Qlt; lia); lra).
  apply (proj1 (Qmult_le_l _ _ (4 * Kq) HKq_pos)).
  assert (Hdiv : (4 * Kq) * ((l1 * l1) / (4 * Kq)) == l1 * l1) by (field; lra).
  lra.
Qed.

(** ★★ WALSH STECHKIN COMPRESSION RATE:
       ||f - f_{M_K^*}||_2^2 <= ||H_k f||_1^2 / (4 * N * K) *)
Theorem walsh_stechkin_compression_rate : forall (k K : nat) (f : nat -> Q),
  (1 <= K)%nat -> (K <= pow2 k)%nat ->
  let Nq := inject_Z (Z.of_nat (pow2 k)) in
  let Hf := op_apply (had k) f (pow2 k) in
  let best := best_K_mask Hf (pow2 k) K in
  let l1 := q_sum (fun i => Qabs (Hf i)) (pow2 k) in
  seq_inner (fun m => f m - walsh_rec_mask k best f m)
            (fun m => f m - walsh_rec_mask k best f m) (pow2 k)
  <= (l1 * l1) / (4 * Nq * inject_Z (Z.of_nat K)).
Proof.
  intros k K f HK1 HKN Nq Hf best l1.
  pose proof (pow2_Q_pos k) as HN_pos; fold Nq in HN_pos.
  set (Kq := inject_Z (Z.of_nat K)).
  assert (HK_pos : 0 < Kq) by (unfold Kq; change 0 with (inject_Z 0); rewrite <- Zlt_Qlt; lia).
  destruct (walsh_mask_error_eq k f best) as [Eerr _]; fold Nq Hf in Eerr.
  pose proof (stechkin_best_K_bound Hf (pow2 k) K HK1 HKN) as Hst; fold best l1 Kq in Hst.
  apply (proj1 (Qmult_le_l _ _ Nq HN_pos)).
  assert (Hrhs : Nq * ((l1 * l1) / (4 * Nq * Kq)) == (l1 * l1) / (4 * Kq))
    by (field; split; lra).
  rewrite Eerr, Hrhs; exact Hst.
Qed.

(* ---- IV.4: Universal Delta/2 Quantization Bound & Quantized Walsh Codec ---- *)

Theorem q_floor_spec : forall y : Q,
  inject_Z (q_floor y) <= y /\ y < inject_Z (q_floor y) + 1.
Proof.
  intros [n d]; unfold q_floor.
  set (q := (n / Z.pos d)%Z); set (r := (n mod Z.pos d)%Z).
  pose proof (Z.div_mod n (Z.pos d) ltac:(lia)) as Hdm; fold q r in Hdm.
  pose proof (Z.mod_pos_bound n (Z.pos d) ltac:(lia)) as Hrb; fold r in Hrb.
  split.
  - unfold Qle, inject_Z; simpl; nia.
  - assert (Heq : inject_Z q + 1 == inject_Z (q + 1)%Z)
      by (rewrite inject_Z_plus; reflexivity).
    rewrite Heq; unfold Qlt, inject_Z; simpl; nia.
Qed.

(** Universal error bound lifting VerifiedQuantization.quant_error from concrete examples to ALL Q! *)
Theorem quant_error_le_half_step : forall x step : Q,
  0 < step -> quant_error x step <= step * (1 # 2).
Proof.
  intros x step Hstep; unfold quant_error, quantize, quantize_index.
  set (m := q_floor (x / step + (1 # 2))).
  destruct (q_floor_spec (x / step + (1 # 2))) as [Hlo Hhi]; fold m in Hlo, Hhi.
  assert (Hx : x == (x / step) * step) by (field; lra).
  assert (Hdiff_lo : - (step * (1 # 2)) <= x - inject_Z m * step) by (rewrite Hx; nra).
  assert (Hdiff_hi : x - inject_Z m * step <= step * (1 # 2)) by (rewrite Hx; nra).
  destruct (Qlt_le_dec (x - inject_Z m * step) 0) as [Hneg | Hpos].
  - rewrite (Qabs_neg (x - inject_Z m * step) ltac:(lra)); lra.
  - rewrite (Qabs_pos _ Hpos); lra.
Qed.

Definition spec_mask_quant (c : nat -> Q) (mask : nat -> bool) (step : Q) (i : nat) : Q :=
  if mask i then quantize (c i) step else 0.

Definition mask_quant_noise (c : nat -> Q) (mask : nat -> bool) (step : Q) (N : nat) : Q :=
  q_sum (fun i => if mask i
                  then (c i - quantize (c i) step) * (c i - quantize (c i) step)
                  else 0) N.

Definition walsh_quantized_rec (k : nat) (mask : nat -> bool) (step : Q) (f : nat -> Q) (m : nat) : Q :=
  op_apply (had k) (spec_mask_quant (op_apply (had k) f (pow2 k)) mask step) (pow2 k) m
  / inject_Z (Z.of_nat (pow2 k)).

Lemma spec_mask_quant_pythagoras_inner : forall (c : nat -> Q) (mask : nat -> bool) (step : Q) (N : nat),
  seq_inner (fun i => c i - spec_mask_quant c mask step i)
            (fun i => c i - spec_mask_quant c mask step i) N
  == dropped_mask c mask N + mask_quant_noise c mask step N.
Proof.
  intros c mask step N; unfold seq_inner, dropped_mask, mask_quant_noise, spec_mask_quant.
  induction N as [|n' IH]; cbn [q_sum]; [ring |].
  destruct (mask n'); [rewrite IH; ring | rewrite IH; ring].
Qed.

Lemma mask_quant_noise_bound : forall (c : nat -> Q) (mask : nat -> bool) (step : Q) (N : nat),
  0 < step ->
  mask_quant_noise c mask step N
  <= inject_Z (Z.of_nat (mask_weight mask N)) * (step * step) * (1 # 4).
Proof.
  intros c mask step N Hstep; unfold mask_quant_noise.
  induction N as [|n' IH]; cbn [q_sum mask_weight];
    [change (inject_Z (Z.of_nat 0)) with 0; lra |].
  destruct (mask n') eqn:Em.
  - simpl Nat.add; rewrite Nat2Z.inj_succ; unfold Z.succ; rewrite inject_Z_plus; change (inject_Z 1) with 1.
    pose proof (quant_error_le_half_step (c n') step Hstep) as Herr.
    pose proof (Qabs_nonneg (c n' - quantize (c n') step)) as Hnn.
    unfold quant_error in Herr.
    assert (Hsq : (c n' - quantize (c n') step) * (c n' - quantize (c n') step)
                  <= (step * step) * (1 # 4)).
    { rewrite <- (qabs_sq (c n' - quantize (c n') step)); nra. }
    nra.
  - simpl Nat.add; lra.
Qed.

(** Exact Pythagorean distortion decomposition of the quantized masked Walsh codec *)
Theorem walsh_quantized_codec_pythagoras : forall (k : nat) (mask : nat -> bool) (step : Q) (f : nat -> Q),
  let Nq := inject_Z (Z.of_nat (pow2 k)) in
  let Hf := op_apply (had k) f (pow2 k) in
  Nq * seq_inner (fun m => f m - walsh_quantized_rec k mask step f m)
                 (fun m => f m - walsh_quantized_rec k mask step f m) (pow2 k)
  == dropped_mask Hf mask (pow2 k) + mask_quant_noise Hf mask step (pow2 k).
Proof.
  intros k mask step f Nq Hf.
  pose proof (pow2_Q_neq0 k) as Hnz.
  set (d := fun i => Hf i - spec_mask_quant Hf mask step i).
  assert (Hres : forall m, (m < pow2 k)%nat ->
    f m - walsh_quantized_rec k mask step f m == op_apply (had k) d (pow2 k) m / Nq).
  { intros m Hm; unfold walsh_quantized_rec, d, Hf, Nq.
    rewrite (op_apply_sub (had k) (op_apply (had k) f (pow2 k))
                          (spec_mask_quant (op_apply (had k) f (pow2 k)) mask step) (pow2 k) m).
    rewrite (walsh_HH k f m Hm); field; exact Hnz. }
  transitivity (Nq * seq_inner (fun m => op_apply (had k) d (pow2 k) m / Nq)
                               (fun m => op_apply (had k) d (pow2 k) m / Nq) (pow2 k)).
  - apply Qmult_comp; [reflexivity |]; apply seq_inner_ext_bounded; intros m Hm; exact (Hres m Hm).
  - transitivity (Nq * ((1 / (Nq * Nq)) * seq_inner (op_apply (had k) d (pow2 k))
                                                    (op_apply (had k) d (pow2 k)) (pow2 k))).
    + apply Qmult_comp; [reflexivity |]; unfold seq_inner.
      rewrite <- (q_sum_scale (1 / (Nq * Nq))
                    (fun i => op_apply (had k) d (pow2 k) i * op_apply (had k) d (pow2 k) i) (pow2 k)).
      apply q_sum_ext; intro i; field; exact Hnz.
    + rewrite (parseval_walsh k d); unfold d; rewrite (spec_mask_quant_pythagoras_inner Hf mask step (pow2 k)).
      unfold Nq; field; exact Hnz.
Qed.

(** ★★ COMBINED STECHKIN + QUANTIZATION RATE-DISTORTION THEOREM:
       ||f - f_tilde_{K, Delta}||_2^2 <= ||H_k f||_1^2 / (4 * N * K) + K * Delta^2 / (4 * N)! *)
Theorem walsh_quantized_codec_rate_distortion : forall (k K : nat) (step : Q) (f : nat -> Q),
  (1 <= K)%nat -> (K <= pow2 k)%nat -> 0 < step ->
  let Nq := inject_Z (Z.of_nat (pow2 k)) in
  let Kq := inject_Z (Z.of_nat K) in
  let Hf := op_apply (had k) f (pow2 k) in
  let best := best_K_mask Hf (pow2 k) K in
  let l1 := q_sum (fun i => Qabs (Hf i)) (pow2 k) in
  seq_inner (fun m => f m - walsh_quantized_rec k best step f m)
            (fun m => f m - walsh_quantized_rec k best step f m) (pow2 k)
  <= (l1 * l1) / (4 * Nq * Kq) + (Kq * step * step) / (4 * Nq).
Proof.
  intros k K step f HK1 HKN Hstep Nq Kq Hf best l1.
  pose proof (pow2_Q_pos k) as HN_pos; fold Nq in HN_pos.
  assert (HK_pos : 0 < Kq) by (unfold Kq; change 0 with (inject_Z 0); rewrite <- Zlt_Qlt; lia).
  pose proof (walsh_quantized_codec_pythagoras k best step f) as Hpyth; fold Nq Hf in Hpyth.
  pose proof (stechkin_best_K_bound Hf (pow2 k) K HK1 HKN) as Hst; fold best l1 Kq in Hst.
  pose proof (mask_quant_noise_bound Hf best step (pow2 k) Hstep) as Hqn.
  destruct (best_K_mask_captured_eq_firstn Hf (pow2 k) K HKN) as [_ Hwt]; fold best in Hwt.
  rewrite Hwt in Hqn; fold Kq in Hqn.
  apply (proj1 (Qmult_le_l _ _ Nq HN_pos)).
  assert (Hrhs : Nq * ((l1 * l1) / (4 * Nq * Kq) + (Kq * step * step) / (4 * Nq))
                 == (l1 * l1) / (4 * Kq) + Kq * (step * step) * (1 # 4))
    by (field; split; lra).
  rewrite Hpyth, Hrhs; apply Qplus_le_compat; [exact Hst | exact Hqn].
Qed.

(* ---- IV.5: Walsh-Paley Sequency via Bit-Reversed Binary Gray Code ---- *)

Lemma nat_odd_double : forall q : nat, Nat.odd (2 * q) = false.
Proof.
  induction q as [|q' IH]; [reflexivity |].
  replace (2 * S q')%nat with (S (S (2 * q')))%nat by lia; simpl; exact IH.
Qed.

Lemma nat_odd_double_plus1 : forall q : nat, Nat.odd (2 * q + 1) = true.
Proof.
  induction q as [|q' IH]; [reflexivity |].
  replace (2 * S q' + 1)%nat with (S (S (2 * q' + 1)))%nat by lia; simpl; exact IH.
Qed.

Lemma nat_odd_div2_decomp : forall s : nat,
  s = (2 * (s / 2) + (if Nat.odd s then 1%nat else 0%nat))%nat.
Proof.
  intro s.
  pose proof (Nat.div_mod_eq s 2) as Hdm.
  pose proof (Nat.mod_upper_bound s 2 ltac:(lia)) as Hmb.
  destruct (s mod 2)%nat as [|[|r]]; try lia.
  - rewrite Nat.add_0_r in Hdm; replace (Nat.odd s) with (Nat.odd (2 * (s / 2))) by (f_equal; symmetry; exact Hdm);
    rewrite nat_odd_double; lia.
  - replace (Nat.odd s) with (Nat.odd (2 * (s / 2) + 1)) by (f_equal; symmetry; exact Hdm);
    rewrite nat_odd_double_plus1; lia.
Qed.

Lemma nat_div2_double_bit : forall (q : nat) (b : bool),
  ((2 * q + (if b then 1%nat else 0%nat)) / 2)%nat = q.
Proof.
  intros q [|].
  - replace (2 * q + 1)%nat with (1 + q * 2)%nat by lia.
    rewrite Nat.div_add by lia; simpl; lia.
  - rewrite Nat.add_0_r, Nat.mul_comm, Nat.div_mul by lia; reflexivity.
Qed.

Lemma nat_odd_double_bit : forall (q : nat) (b : bool),
  Nat.odd (2 * q + (if b then 1%nat else 0%nat)) = b.
Proof.
  intros q [|]; [apply nat_odd_double_plus1 | rewrite Nat.add_0_r; apply nat_odd_double].
Qed.

Definition gray_code (s : nat) : nat := Nat.lxor s (s / 2).

Fixpoint bit_rev (k x : nat) : nat :=
  match k with
  | 0%nat => 0%nat
  | S k' => ((if Nat.odd x then pow2 k' else 0%nat) + bit_rev k' (x / 2))%nat
  end.

Fixpoint seq_to_had (k s : nat) : nat :=
  match k with
  | 0%nat => 0%nat
  | S k' => ((if xorb (Nat.odd s) (Nat.odd (s / 2)) then pow2 k' else 0%nat)
             + seq_to_had k' (s / 2))%nat
  end.

Fixpoint had_to_seq (k i : nat) : nat :=
  match k with
  | 0%nat => 0%nat
  | S k' =>
      let s0 := had_to_seq k' (i mod pow2 k') in
      (2 * s0 + (if xorb (Nat.odd s0) (Nat.leb (pow2 k') i) then 1%nat else 0%nat))%nat
  end.

(** Exact closed-form identity: seq_to_had k s = bit_rev k (gray_code s)! *)
Theorem seq_to_had_eq_bitrev_gray : forall k s : nat,
  seq_to_had k s = bit_rev k (gray_code s).
Proof.
  induction k as [|k' IH]; intro s; cbn [seq_to_had bit_rev]; [reflexivity |].
  assert (Hodd : Nat.odd (gray_code s) = xorb (Nat.odd s) (Nat.odd (s / 2))).
  { rewrite <- !Nat.bit0_odd; unfold gray_code; apply Nat.lxor_spec. }
  assert (Hdiv : (gray_code s / 2)%nat = gray_code (s / 2)).
  { apply Nat.bits_inj; intro n; unfold gray_code.
    rewrite !Nat.div2_bits, !Nat.lxor_spec, !Nat.div2_bits; reflexivity. }
  rewrite Hodd, Hdiv, <- (IH (s / 2)%nat); reflexivity.
Qed.

Lemma seq_to_had_bound : forall k s : nat, (seq_to_had k s < pow2 k)%nat.
Proof.
  induction k as [|k' IH]; intro s; cbn [seq_to_had pow2]; [lia |].
  pose proof (IH (s / 2)%nat); destruct (xorb (Nat.odd s) (Nat.odd (s / 2))); lia.
Qed.

Lemma had_to_seq_bound : forall k i : nat, (had_to_seq k i < pow2 k)%nat.
Proof.
  induction k as [|k' IH]; intro i; cbn [had_to_seq pow2]; [lia |].
  pose proof (IH (i mod pow2 k')%nat);
  destruct (xorb (Nat.odd (had_to_seq k' (i mod pow2 k'))) (Nat.leb (pow2 k') i)); lia.
Qed.

(** Full constructive bijection between sequency s < 2^k and Hadamard row index i < 2^k *)
Theorem seq_to_had_bijection : forall k : nat,
  (forall s : nat, (s < pow2 k)%nat -> (seq_to_had k s < pow2 k)%nat /\ had_to_seq k (seq_to_had k s) = s) /\
  (forall i : nat, (i < pow2 k)%nat -> (had_to_seq k i < pow2 k)%nat /\ seq_to_had k (had_to_seq k i) = i).
Proof.
  induction k as [|k' [IHs IHi]]; split.
  - intros s Hs; cbn [pow2] in Hs; assert (s = 0)%nat by lia; subst s; simpl; split; [lia | reflexivity].
  - intros i Hi; cbn [pow2] in Hi; assert (i = 0)%nat by lia; subst i; simpl; split; [lia | reflexivity].
  - intros s Hs; split; [apply seq_to_had_bound |].
    cbn [seq_to_had had_to_seq]; cbn [pow2] in Hs.
    set (M := pow2 k') in *.
    set (b := xorb (Nat.odd s) (Nat.odd (s / 2))).
    set (i0 := seq_to_had k' (s / 2)).
    assert (Hs2 : (s / 2 < M)%nat) by (apply Nat.Div0.div_lt_upper_bound; lia).
    destruct (IHs (s / 2)%nat Hs2) as [Hi0_lt Hinv0]; fold i0 in Hi0_lt, Hinv0.
    assert (Hmod : (((if b then M else 0%nat) + i0) mod M = i0)%nat).
    { destruct b; [replace (M + i0)%nat with (i0 + 1 * M)%nat by lia; rewrite Nat.Div0.mod_add; apply Nat.mod_small; exact Hi0_lt
                  | simpl; apply Nat.mod_small; exact Hi0_lt]. }
    assert (Hleb : Nat.leb M ((if b then M else 0%nat) + i0) = b).
    { destruct b; [apply Nat.leb_le; lia | simpl; apply Nat.leb_gt; exact Hi0_lt]. }
    rewrite Hmod, Hleb, Hinv0.
    assert (Hxb : xorb (Nat.odd (s / 2)) b = Nat.odd s).
    { unfold b; destruct (Nat.odd s), (Nat.odd (s / 2)); reflexivity. }
    rewrite Hxb; symmetry; apply nat_odd_div2_decomp.
  - intros i Hi; split; [apply had_to_seq_bound |].
    cbn [had_to_seq seq_to_had]; cbn [pow2] in Hi.
    set (M := pow2 k') in *.
    pose proof (pow2_pos k') as HM_pos; fold M in HM_pos.
    assert (Hmi : (i mod M < M)%nat) by (apply Nat.mod_upper_bound; lia).
    destruct (IHi (i mod M)%nat Hmi) as [_ Hinv_i].
    set (s0 := had_to_seq k' (i mod M)) in *.
    set (bit := xorb (Nat.odd s0) (Nat.leb M i)).
    rewrite (nat_div2_double_bit s0 bit), (nat_odd_double_bit s0 bit), Hinv_i.
    assert (Hxbit : xorb bit (Nat.odd s0) = Nat.leb M i).
    { unfold bit; destruct (Nat.odd s0), (Nat.leb M i); reflexivity. }
    rewrite Hxbit.
    destruct (Nat.leb M i) eqn:E.
    + apply Nat.leb_le in E.
      assert (Hm : (i mod M = i - M)%nat).
      { replace i with ((i - M) + 1 * M)%nat at 1 by lia.
        rewrite Nat.Div0.mod_add; apply Nat.mod_small; lia. }
      rewrite Hm; lia.
    + apply Nat.leb_gt in E; rewrite (Nat.mod_small i M E); lia.
Qed.

Fixpoint sign_changes_from (g : nat -> Q) (start steps : nat) : nat :=
  match steps with
  | 0%nat => 0%nat
  | S st' =>
      ((if Qlt_le_dec (g start * g (S start)) 0 then 1%nat else 0%nat)
       + sign_changes_from g (S start) st')%nat
  end.

Definition sign_changes (g : nat -> Q) (n : nat) : nat :=
  sign_changes_from g 0 (n - 1).

Lemma sign_changes_from_add : forall (g : nat -> Q) (a s1 s2 : nat),
  sign_changes_from g a (s1 + s2)
  = (sign_changes_from g a s1 + sign_changes_from g (a + s1) s2)%nat.
Proof.
  intros g a s1; revert a; induction s1 as [|s1' IH]; intros a s2; simpl.
  - rewrite Nat.add_0_r; reflexivity.
  - rewrite (IH (S a) s2), Nat.add_succ_r, <- Nat.add_succ_l; lia.
Qed.

Lemma sign_changes_from_shift : forall (g : nat -> Q) (M j st : nat),
  sign_changes_from g (M + j) st
  = sign_changes_from (fun r => g (M + r)%nat) j st.
Proof.
  intros g M j st; revert j; induction st as [|st' IH]; intro j; simpl; [reflexivity |].
  replace (S (M + j))%nat with (M + S j)%nat by lia.
  rewrite (IH (S j)); reflexivity.
Qed.

Lemma sign_changes_from_ext : forall (g1 g2 : nat -> Q) (a st : nat),
  (forall j, (a <= j <= a + st)%nat -> g1 j == g2 j) ->
  sign_changes_from g1 a st = sign_changes_from g2 a st.
Proof.
  intros g1 g2 a st; revert a; induction st as [|st' IH]; intros a Heq; simpl; [reflexivity |].
  assert (H0 : g1 a == g2 a) by (apply Heq; lia).
  assert (H1 : g1 (S a) == g2 (S a)) by (apply Heq; lia).
  assert (Hprod : g1 a * g1 (S a) == g2 a * g2 (S a)) by (rewrite H0, H1; reflexivity).
  assert (Hif : (if Qlt_le_dec (g1 a * g1 (S a)) 0 then 1%nat else 0%nat)
                = (if Qlt_le_dec (g2 a * g2 (S a)) 0 then 1%nat else 0%nat)).
  { destruct (Qlt_le_dec (g1 a * g1 (S a)) 0); destruct (Qlt_le_dec (g2 a * g2 (S a)) 0);
      try reflexivity; lra. }
  rewrite Hif, (IH (S a) (fun j Hj => Heq j ltac:(lia))); reflexivity.
Qed.

Lemma sign_changes_from_pm1_scale : forall (g : nat -> Q) (b : bool) (a st : nat),
  sign_changes_from (fun j => (if b then - (1) else 1) * g j) a st
  = sign_changes_from g a st.
Proof.
  intros g b a st; revert a; induction st as [|st' IH]; intro a; simpl; [reflexivity |].
  assert (Hp : ((if b then - (1) else 1) * g a) * ((if b then - (1) else 1) * g (S a))
               == g a * g (S a)) by (destruct b; ring).
  assert (Hif : (if Qlt_le_dec (((if b then - (1) else 1) * g a) * ((if b then - (1) else 1) * g (S a))) 0
                 then 1%nat else 0%nat)
                = (if Qlt_le_dec (g a * g (S a)) 0 then 1%nat else 0%nat)).
  { destruct (Qlt_le_dec _ 0); destruct (Qlt_le_dec _ 0); try reflexivity; lra. }
  rewrite Hif, (IH (S a)); reflexivity.
Qed.

Lemma had_zero_right : forall k i : nat, had k i 0 == 1.
Proof.
  induction k as [|k' IH]; intro i; cbn [had]; [reflexivity |].
  assert (Hb : Nat.leb (pow2 k') 0 = false).
  { apply Nat.leb_gt, pow2_pos. }
  rewrite Hb, andb_false_r, Nat.Div0.mod_0_l, (IH (i mod pow2 k')%nat); ring.
Qed.

Lemma walsh_sequency_and_endpoint : forall k s : nat,
  (s < pow2 k)%nat ->
  had k (seq_to_had k s) (pow2 k - 1) == (if Nat.odd s then - (1) else 1) /\
  sign_changes (had k (seq_to_had k s)) (pow2 k) = s.
Proof.
  induction k as [|k' IH]; intros s Hs.
  - cbn [pow2] in Hs; assert (s = 0)%nat by lia; subst s; split; vm_compute; reflexivity.
  - cbn [seq_to_had]; cbn [pow2] in Hs |- *.
    set (M := pow2 k') in *.
    pose proof (pow2_pos k') as HM_pos; fold M in HM_pos.
    set (b := xorb (Nat.odd s) (Nat.odd (s / 2))).
    set (i0 := seq_to_had k' (s / 2)).
    set (i := ((if b then M else 0%nat) + i0)%nat).
    assert (Hs2 : (s / 2 < M)%nat) by (apply Nat.Div0.div_lt_upper_bound; lia).
    destruct (IH (s / 2)%nat Hs2) as [Hend0 Hseq0]; fold i0 in Hend0, Hseq0.
    pose proof (seq_to_had_bound k' (s / 2)) as Hi0_lt; fold M i0 in Hi0_lt.
    assert (Hmod : (i mod M = i0)%nat).
    { unfold i; destruct b;
        [replace (M + i0)%nat with (i0 + 1 * M)%nat by lia; rewrite Nat.Div0.mod_add; apply Nat.mod_small; exact Hi0_lt
        | simpl; apply Nat.mod_small; exact Hi0_lt]. }
    assert (Hleb : Nat.leb M i = b).
    { unfold i; destruct b; [apply Nat.leb_le; lia | simpl; apply Nat.leb_gt; exact Hi0_lt]. }
    assert (Hlo_M : forall j, (j < M)%nat -> had (S k') i j == had k' i0 j)
      by (intros j Hj; unfold M in Hj; rewrite (had_lo k' i j Hj); fold M; rewrite Hmod; reflexivity).
    assert (Hhi_M : forall j, (j < M)%nat ->
              had (S k') i (M + j)%nat == (if b then - (1) else 1) * had k' i0 j)
      by (intros j Hj; unfold M in Hj |- *; rewrite (had_hi k' i j Hj); fold M; rewrite Hleb, Hmod; reflexivity).
    split.
    + replace (2 * M - 1)%nat with (M + (M - 1))%nat by lia.
      rewrite (Hhi_M (M - 1)%nat ltac:(lia)), Hend0.
      unfold b; destruct (Nat.odd s), (Nat.odd (s / 2)); cbn [xorb]; ring.
    + unfold sign_changes.
      replace (2 * M - 1)%nat with ((M - 1) + (1 + (M - 1)))%nat by lia.
      rewrite sign_changes_from_add, sign_changes_from_add.
      replace (0 + (M - 1))%nat with (M - 1)%nat by lia.
      replace (M - 1 + 1)%nat with (M + 0)%nat by lia.
      (* Left half *)
      assert (HL : sign_changes_from (had (S k') i) 0 (M - 1) = (s / 2)%nat).
      { rewrite (sign_changes_from_ext (had (S k') i) (had k' i0) 0 (M - 1)).
        - exact Hseq0.
        - intros j Hj; apply Hlo_M; lia. }
      (* Middle boundary (M - 1, M) *)
      assert (HM : sign_changes_from (had (S k') i) (M - 1) 1
                   = (if Nat.odd s then 1%nat else 0%nat)).
      { cbn [sign_changes_from]; rewrite Nat.add_0_r.
        replace (S (M - 1))%nat with (M + 0)%nat by lia.
        assert (Hleft_end : had (S k') i (M - 1) == (if Nat.odd (s / 2) then - (1) else 1))
          by (rewrite (Hlo_M (M - 1)%nat ltac:(lia)); exact Hend0).
        assert (Hright_start : had (S k') i (M + 0) == (if b then - (1) else 1))
          by (rewrite (Hhi_M 0%nat ltac:(lia)), had_zero_right; ring).
        assert (Hprod : had (S k') i (M - 1) * had (S k') i (M + 0)
                        == (if Nat.odd s then - (1) else 1)).
        { rewrite Hleft_end, Hright_start; unfold b;
          destruct (Nat.odd s), (Nat.odd (s / 2)); cbn [xorb]; ring. }
        destruct (Nat.odd s);
          destruct (Qlt_le_dec (had (S k') i (M - 1) * had (S k') i (M + 0)) 0);
          try reflexivity; lra. }
      (* Right half *)
      assert (HR : sign_changes_from (had (S k') i) (M + 0) (M - 1) = (s / 2)%nat).
      { rewrite sign_changes_from_shift.
        rewrite (sign_changes_from_ext (fun r => had (S k') i (M + r)%nat)
                                       (fun r => (if b then - (1) else 1) * had k' i0 r)
                                       0 (M - 1)).
        - rewrite sign_changes_from_pm1_scale; exact Hseq0.
        - intros j Hj; apply Hhi_M; lia. }
      rewrite HL, HM, HR.
      pose proof (nat_odd_div2_decomp s) as Hs_eq; lia.
Qed.

(** ★★ EXACT WALSH-PALEY SEQUENCY THEOREM FOR ALL k AND ALL 0 <= s < 2^k
       (formalizing the Gray-code / bit-reversal remark of Chapter 7.2, lines 114-119!) *)
Theorem walsh_sequency_exact : forall k s : nat,
  (s < pow2 k)%nat ->
  sign_changes (had k (bit_rev k (gray_code s))) (pow2 k) = s.
Proof.
  intros k s Hs; rewrite <- seq_to_had_eq_bitrev_gray.
  exact (proj2 (walsh_sequency_and_endpoint k s Hs)).
Qed.

(** Concrete N = 8 Walsh-Paley sequency verification:
    bit_rev 3 (gray_code s) visits [0; 4; 6; 2; 3; 7; 5; 1] with sign changes [0; 1; 2; 3; 4; 5; 6; 7]! *)
Lemma walsh_sequency_8_showcase :
  map (fun s => bit_rev 3 (gray_code s)) (seq 0 8) = [0%nat; 4%nat; 6%nat; 2%nat; 3%nat; 7%nat; 5%nat; 1%nat] /\
  map (fun s => sign_changes (had 3 (bit_rev 3 (gray_code s))) 8) (seq 0 8) = seq 0 8.
Proof. split; vm_compute; reflexivity. Qed.

(* ===================================================================== *)
(*  GRAND SYNTHESIS: UNIVERSAL CYCLOTOMIC DFT, RADIX-2 COOLEY-TUKEY FFT, *)
(*  NONLINEAR BEST-K STECHKIN COMPRESSION, QUANTIZED CODEC, & SEQUENCY   *)
(* ===================================================================== *)

Theorem cyclotomic_fft_compression_synthesis :
  (* 1. Constructive Cyclotomic Polynomials & Divisor Sum for ALL N >= 1 *)
  (forall N : nat, (1 <= N)%nat ->
     list_nat_sum (map totient (divisors_of N)) = N /\
     qp_monic (cyclotomic N) (totient N) /\
     qp_eq (qp_prod (map cyclotomic (divisors_of N))) (poly_xn_m1 N)) /\
  (* 2. Universal Cyclotomic DFT Orthogonality, Inversion, Plancherel, & Convolution for ALL N >= 1 *)
  (forall N : nat, (1 <= N)%nat ->
     (forall k k', (k < N)%nat -> (k' < N)%nat ->
        cyclo_eq N (c_sum (fun j => qp_mul (chi_cyclo k j) (cyclo_conj N (chi_cyclo k' j))) N)
                   (if Nat.eqb k k' then [inject_Z (Z.of_nat N)] else [])) /\
     (forall f m, (m < N)%nat -> cyclo_eq N (cyclo_idft N (cyclo_dft N f) m) (f m)) /\
     (forall f g, cyclo_eq N
        (c_sum (fun k => qp_mul (cyclo_dft N f k) (cyclo_conj N (cyclo_dft N g k))) N)
        (qp_mul [inject_Z (Z.of_nat N)] (c_sum (fun j => qp_mul (f j) (cyclo_conj N (g j))) N))) /\
     (forall f g k, (k < N)%nat ->
        cyclo_eq N (cyclo_dft N (cyclo_conv N f g) k)
                   (qp_mul (cyclo_dft N f k) (cyclo_dft N g k)))) /\
  (* 3. Radix-2 Cooley-Tukey FFT with Certified Butterfly Cost k * 2^(k-1) *)
  (forall k : nat, forall l : list Cyclo,
     (1 <= k)%nat -> length l = pow2 k ->
     snd (fft_ct k (pow2 k) (cyclo_conj (pow2 k) zeta) l) = (k * pow2 (k - 1))%nat /\
     (forall m : nat, (m < pow2 k)%nat ->
        cyclo_eq (pow2 k) (nth m (fst (fft_ct k (pow2 k) (cyclo_conj (pow2 k) zeta) l)) [])
                          (cyclo_dft (pow2 k) (fun j => nth j l []) m))) /\
  (* 4. Nonlinear Best-K Global Optimality, Sharp Stechkin, & Quantized Rate-Distortion *)
  (forall (k K : nat) (step : Q) (f : nat -> Q),
     (1 <= K)%nat -> (K <= pow2 k)%nat -> 0 < step ->
     let Nq := inject_Z (Z.of_nat (pow2 k)) in
     let Kq := inject_Z (Z.of_nat K) in
     let Hf := op_apply (had k) f (pow2 k) in
     let best := best_K_mask Hf (pow2 k) K in
     let l1 := q_sum (fun i => Qabs (Hf i)) (pow2 k) in
     (forall mask, (mask_weight mask (pow2 k) <= K)%nat ->
        seq_inner (fun m => f m - walsh_rec_mask k best f m)
                  (fun m => f m - walsh_rec_mask k best f m) (pow2 k)
        <= seq_inner (fun m => f m - walsh_rec_mask k mask f m)
                     (fun m => f m - walsh_rec_mask k mask f m) (pow2 k)) /\
     seq_inner (fun m => f m - walsh_rec_mask k best f m)
               (fun m => f m - walsh_rec_mask k best f m) (pow2 k)
     <= (l1 * l1) / (4 * Nq * Kq) /\
     seq_inner (fun m => f m - walsh_quantized_rec k best step f m)
               (fun m => f m - walsh_quantized_rec k best step f m) (pow2 k)
     <= (l1 * l1) / (4 * Nq * Kq) + (Kq * step * step) / (4 * Nq)) /\
  (* 5. Exact Walsh-Paley Sequency via Bit-Reversed Binary Gray Code *)
  (forall k s : nat, (s < pow2 k)%nat ->
     sign_changes (had k (bit_rev k (gray_code s))) (pow2 k) = s).
Proof.
  split.
  - intros N HN; destruct (cyclotomic_master_spec N HN) as [Hm [_ Hp]].
    exact (conj (totient_divisor_sum N HN) (conj Hm Hp)).
  - split.
    + intros N HN; repeat split.
      * intros k k' Hk Hk'; exact (cyclo_dft_hermitian_orthogonality N k k' HN Hk Hk').
      * intros f m Hm; exact (cyclo_dft_inversion N f m HN Hm).
      * intros f g; exact (cyclo_dft_plancherel N f g HN).
      * intros f g k Hk; exact (cyclo_cyclic_convolution N f g k HN Hk).
    + split.
      * intros k l Hk Hl; exact (cyclo_fft_correct_and_cost k l Hk Hl).
      * split.
        -- intros k K step f HK1 HKN Hstep Nq Kq Hf best l1; split; [| split].
           ++ intros mask Hmw; exact (walsh_best_K_minimal_error k K f mask HKN Hmw).
           ++ exact (walsh_stechkin_compression_rate k K f HK1 HKN).
           ++ exact (walsh_quantized_codec_rate_distortion k K step f HK1 HKN Hstep).
        -- exact walsh_sequency_exact.
Qed.

