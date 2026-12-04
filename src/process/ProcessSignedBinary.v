(** * ProcessSignedBinary.v — Axiom-Free Binary Cauchy Bridge and Constructive
      Two-Way Signed Binary Equivalence {-1,0,+1}^N <-> [-1,1] & [0,1]
      (Closing Named Open Problem F-19, Part IV.5 & IV.6)

    Elements: unsigned streams b : BinProcess; signed digit streams s : SDStream;
              dyadic partial sums bin_to_real b, sdigit_to_real s
    Roles:    unsigned 2^N = non-injective quotient representation (blocked from
                extensional section by midpoint ambiguity 0.1000... == 0.0111... == 1/2);
              signed {-1,0,+1}^N = constructive Cauchy continuum representation
                with overlapping trisection decision thresholds +-1/(4*2^k)
    Rules:    (1) Axiom-free upgrade of ProcessBinReal: bin_to_real_is_Cauchy_0ax
                  proved with 0 axioms (removing classic/L3!);
              (2) Exact midpoint ambiguity 0.1000... ~~ 0.0111... ~~ 1/2 AND
                  impossibility of any ~~-extensional section RealProcess -> BinProcess;
              (3) Forward signed bridge: sdigit_to_real maps SDStream into [-1, 1]
                  and is Cauchy (0 axioms);
              (4) Reverse constructive encoder real_to_sdigit: for ANY Cauchy-modulated
                  process R in [-1, 1], sdigit_to_real (real_to_sdigit R mod) ~~ R
                  with explicit rate |R(m) - s_k| <= 1/2^k, plus induced two-way
                  constructive bridge for [0, 1] (closing F-19, 0 axioms!).

    STATUS: 18 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs ZArith Lia Lqa PeanoNat.
From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessArithmetic.
From ToS Require Import ProcessTypes.
From ToS Require Import process.ProcessBinReal.

Open Scope Q_scope.

(* ===================================================================== *)
(*  Part I: Axiom-Free Upgrade of ProcessBinReal & Midpoint Obstruction  *)
(* ===================================================================== *)

Lemma inv_two_pow_pos : forall n : nat, 0 < 1 / two_pow n.
Proof.
  intro n. unfold Qdiv. apply Qmult_lt_0_compat; [ lra | apply Qinv_lt_0_compat, two_pow_pos ].
Qed.

Lemma inv_two_pow_le : forall m n : nat,
  (m <= n)%nat -> 1 / two_pow n <= 1 / two_pow m.
Proof.
  intros m n Hmn.
  induction Hmn as [| k Hmk IH]; [ lra | ].
  pose proof (two_pow_half k) as Hh.
  pose proof (inv_two_pow_pos (S k)).
  lra.
Qed.

Lemma inv_two_pow_vanishes : forall eps : Q,
  0 < eps -> exists K : nat, 1 / two_pow K < eps.
Proof.
  intros eps Heps.
  destruct (q_archimedean 1 eps Heps) as [K HK].
  exists K.
  pose proof (two_pow_pos K) as Hp.
  apply Qmult_lt_l with (z := two_pow K); [ exact Hp | ].
  assert (Hl : two_pow K * (1 / two_pow K) == 1) by (field; lra).
  assert (Hge : inject_Z (Z.of_nat K) <= two_pow K).
  { unfold two_pow. pose proof (pow2_ge K) as G.
    assert (Hz : (Z.of_nat K <= Z.pos (pow2 K))%Z) by lia.
    revert Hz. generalize (Z.of_nat K) (Z.pos (pow2 K)); intros x y Hxy;
      unfold Qle, inject_Z; simpl; lia. }
  assert (inject_Z (Z.of_nat K) * eps <= two_pow K * eps)
    by (apply Qmult_le_compat_r; lra).
  lra.
Qed.

Lemma bin_tail_bound : forall (b : BinProcess) (m n : nat),
  (m <= n)%nat ->
  0 <= bin_partial b n - bin_partial b m /\
  bin_partial b n - bin_partial b m <= 1 / two_pow m - 1 / two_pow n.
Proof.
  intros b m n Hmn.
  induction Hmn as [| k Hmk [IH0 IH1]].
  - split; lra.
  - change (bin_partial b (S k))
      with (bin_partial b k + bit_val (b k) / two_pow (S k)).
    pose proof (term_nonneg b k) as Htnn.
    assert (Htle : bit_val (b k) / two_pow (S k) <= 1 / two_pow (S k)).
    { unfold Qdiv. apply Qmult_le_compat_r; [ apply bit_val_le_1 | ].
      apply Qlt_le_weak, Qinv_lt_0_compat, two_pow_pos. }
    pose proof (two_pow_half k) as Hh.
    split; lra.
Qed.

(** ★ 0-Axiom upgrade of ProcessBinReal.bin_to_real_is_Cauchy (removes classic/L3)! *)
Theorem bin_to_real_is_Cauchy_0ax : forall b : BinProcess,
  is_Cauchy (bin_to_real b).
Proof.
  intros b eps Heps.
  destruct (inv_two_pow_vanishes eps Heps) as [N HN].
  exists N. intros m n Hm Hn.
  unfold bin_to_real.
  destruct (Nat.le_gt_cases m n) as [Hmn | Hnm].
  - rewrite Qabs_Qminus.
    destruct (bin_tail_bound b m n Hmn) as [H0 Hhi].
    pose proof (inv_two_pow_pos n).
    pose proof (inv_two_pow_le N m Hm).
    rewrite Qabs_pos by lra. lra.
  - destruct (bin_tail_bound b n m ltac:(lia)) as [H0 Hhi].
    pose proof (inv_two_pow_pos m).
    pose proof (inv_two_pow_le N n Hn).
    rewrite Qabs_pos by lra. lra.
Qed.

(** Interior midpoint representatives: 0.1000... and 0.0111... both name 1/2! *)
Definition bin_half_upper : BinProcess :=
  fun k => match k with O => true | S _ => false end.

Definition bin_half_lower : BinProcess :=
  fun k => match k with O => false | S _ => true end.

Lemma bin_half_reps_distinct : ~ bp_eq bin_half_upper bin_half_lower.
Proof.
  intro Heq. specialize (Heq 0%nat). simpl in Heq. discriminate.
Qed.

Lemma bin_half_upper_val : forall n : nat,
  (1 <= n)%nat -> bin_partial bin_half_upper n == 1 # 2.
Proof.
  intros n Hn. induction Hn as [| k Hk IH].
  - vm_compute. reflexivity.
  - change (bin_partial bin_half_upper (S k))
      with (bin_partial bin_half_upper k + bit_val (bin_half_upper k) / two_pow (S k)).
    destruct k as [| k']; [ lia | ].
    change (bit_val (bin_half_upper (S k'))) with 0.
    unfold Qdiv. rewrite IH. ring.
Qed.

Lemma bin_half_lower_val : forall n : nat,
  (1 <= n)%nat -> bin_partial bin_half_lower n == (1 # 2) - 1 / two_pow n.
Proof.
  intros n Hn. induction Hn as [| k Hk IH].
  - vm_compute. reflexivity.
  - change (bin_partial bin_half_lower (S k))
      with (bin_partial bin_half_lower k + bit_val (bin_half_lower k) / two_pow (S k)).
    destruct k as [| k']; [ lia | ].
    change (bit_val (bin_half_lower (S k'))) with 1.
    pose proof (two_pow_half (S k')). lra.
Qed.

Theorem bin_midpoint_double_representation :
  ~ bp_eq bin_half_upper bin_half_lower /\
  bin_to_real bin_half_upper ~~ const_process (1 # 2) /\
  bin_to_real bin_half_lower ~~ const_process (1 # 2) /\
  bin_to_real bin_half_upper ~~ bin_to_real bin_half_lower.
Proof.
  split; [ exact bin_half_reps_distinct | ].
  assert (Hu : bin_to_real bin_half_upper ~~ const_process (1 # 2)).
  { intros eps Heps. exists 1%nat. intros n Hn.
    unfold bin_to_real, const_process.
    assert (E : bin_partial bin_half_upper n - (1 # 2) == 0)
      by (rewrite (bin_half_upper_val n Hn); ring).
    rewrite (Qabs_wd _ _ E).
    assert (Qabs 0 == 0) by (vm_compute; reflexivity). lra. }
  assert (Hl : bin_to_real bin_half_lower ~~ const_process (1 # 2)).
  { intros eps Heps.
    destruct (inv_two_pow_vanishes eps Heps) as [K HK].
    exists (Nat.max 1 K). intros n Hn.
    unfold bin_to_real, const_process.
    assert (E : bin_partial bin_half_lower n - (1 # 2) == - (1 / two_pow n))
      by (rewrite (bin_half_lower_val n ltac:(lia)); ring).
    rewrite (Qabs_wd _ _ E), Qabs_opp.
    pose proof (inv_two_pow_pos n).
    pose proof (inv_two_pow_le K n ltac:(lia)).
    rewrite Qabs_pos by lra. lra. }
  split; [ exact Hu | split; [ exact Hl | ] ].
  apply process_equiv_trans with (const_process (1 # 2)); [ exact Hu | ].
  apply process_equiv_sym, Hl.
Qed.

(** ★ Impossibility of an extensional section RealProcess -> BinProcess:
    No map enc : RealProcess -> BinProcess can simultaneously respect `~~`
    (send equivalent Cauchy processes to equal bitstreams) AND invert bin_to_real! *)
Theorem no_bp_eq_extensional_section :
  ~ exists enc : RealProcess -> BinProcess,
      (forall R1 R2, R1 ~~ R2 -> bp_eq (enc R1) (enc R2)) /\
      (forall b, bp_eq (enc (bin_to_real b)) b).
Proof.
  intros [enc [Hext Hsec]].
  destruct bin_midpoint_double_representation as [Hneq [_ [_ Heqv]]].
  apply Hneq.
  intro k.
  pose proof (Hsec bin_half_upper k) as H1.
  pose proof (Hsec bin_half_lower k) as H2.
  pose proof (Hext _ _ Heqv k) as H3.
  congruence.
Qed.

(* ===================================================================== *)
(*  Part II: Signed Redundant Binary Streams {-1, 0, +1}^N -> [-1, 1]     *)
(* ===================================================================== *)

Inductive SDigit : Type :=
  | SD_Neg : SDigit
  | SD_Zero : SDigit
  | SD_Pos : SDigit.

Definition SDStream : Type := nat -> SDigit.

Definition sdigit_val (d : SDigit) : Q :=
  match d with
  | SD_Neg => - (1)
  | SD_Zero => 0
  | SD_Pos => 1
  end.

Lemma sdigit_val_abs : forall d : SDigit, Qabs (sdigit_val d) <= 1.
Proof. destruct d; vm_compute; discriminate. Qed.

Fixpoint sdigit_partial (s : SDStream) (n : nat) : Q :=
  match n with
  | O => 0
  | S k => sdigit_partial s k + sdigit_val (s k) / two_pow (S k)
  end.

Definition sdigit_to_real (s : SDStream) : RealProcess :=
  sdigit_partial s.

Lemma sdigit_tail_bound : forall (s : SDStream) (m n : nat),
  (m <= n)%nat ->
  Qabs (sdigit_partial s n - sdigit_partial s m) <= 1 / two_pow m - 1 / two_pow n.
Proof.
  intros s m n Hmn.
  induction Hmn as [| k Hmk IH].
  - assert (sdigit_partial s m - sdigit_partial s m == 0) by ring.
    rewrite (Qabs_wd _ _ H).
    assert (Qabs 0 == 0) by (vm_compute; reflexivity). lra.
  - change (sdigit_partial s (S k))
      with (sdigit_partial s k + sdigit_val (s k) / two_pow (S k)).
    assert (Hdecomp :
      (sdigit_partial s k + sdigit_val (s k) / two_pow (S k)) - sdigit_partial s m ==
      (sdigit_partial s k - sdigit_partial s m) + sdigit_val (s k) / two_pow (S k))
      by ring.
    rewrite (Qabs_wd _ _ Hdecomp).
    apply Qle_trans with
      (Qabs (sdigit_partial s k - sdigit_partial s m) +
       Qabs (sdigit_val (s k) / two_pow (S k))).
    + apply Qabs_triangle.
    + assert (Hterm : Qabs (sdigit_val (s k) / two_pow (S k)) <= 1 / two_pow (S k)).
      { unfold Qdiv. rewrite Qabs_Qmult.
        pose proof (inv_two_pow_pos (S k)) as Hpos.
        unfold Qdiv in Hpos.
        assert (0 < / two_pow (S k)) by lra.
        rewrite (Qabs_pos (/ two_pow (S k))) by lra.
        apply Qmult_le_compat_r; [ apply sdigit_val_abs | lra ]. }
      pose proof (two_pow_half k). lra.
Qed.

Theorem sdigit_to_real_in_interval : forall s : SDStream,
  in_interval (- (1)) 1 (sdigit_to_real s).
Proof.
  intros s n. unfold sdigit_to_real.
  pose proof (sdigit_tail_bound s 0 n ltac:(lia)) as Hbd.
  cbn [sdigit_partial] in Hbd.
  assert (sdigit_partial s n - 0 == sdigit_partial s n) by ring.
  setoid_rewrite H in Hbd.
  assert (1 / two_pow 0 == 1) by (vm_compute; reflexivity).
  pose proof (inv_two_pow_pos n).
  pose proof (Qle_Qabs (sdigit_partial s n)).
  pose proof (Qle_Qabs (- sdigit_partial s n)).
  rewrite Qabs_opp in *. lra.
Qed.

Theorem sdigit_to_real_is_Cauchy : forall s : SDStream,
  is_Cauchy (sdigit_to_real s).
Proof.
  intros s eps Heps.
  destruct (inv_two_pow_vanishes eps Heps) as [N HN].
  exists N. intros m n Hm Hn.
  unfold sdigit_to_real.
  destruct (Nat.le_gt_cases m n) as [Hmn | Hnm].
  - rewrite Qabs_Qminus.
    pose proof (sdigit_tail_bound s m n Hmn).
    pose proof (inv_two_pow_pos n).
    pose proof (inv_two_pow_le N m Hm). lra.
  - pose proof (sdigit_tail_bound s n m ltac:(lia)).
    pose proof (inv_two_pow_pos m).
    pose proof (inv_two_pow_le N n Hn). lra.
Qed.

(* ===================================================================== *)
(*  Part III: Constructive Reverse Encoder [-1, 1] -> {-1, 0, +1}^N       *)
(* ===================================================================== *)

(** Constructive dyadic Cauchy modulus: at stage k, tail variations beyond
    `mod k` are bounded by 1 / 2^(k+2) = 1 / (4 * 2^k). *)
Definition has_dyadic_modulus (R : RealProcess) (mod_fn : nat -> nat) : Prop :=
  (forall k : nat, (mod_fn k <= mod_fn (S k))%nat) /\
  (forall (k m n : nat),
     (mod_fn k <= m)%nat -> (mod_fn k <= n)%nat ->
     Qabs (R m - R n) <= 1 / two_pow (S (S k))).

(** Overlapping-trisection digit choice at stage k around threshold +-1/2^(k+2): *)
Definition choose_sdigit (q : Q) (k : nat) : SDigit :=
  let thresh := 1 / two_pow (S (S k)) in
  if Qlt_le_dec thresh q then SD_Pos
  else if Qlt_le_dec q (- thresh) then SD_Neg
  else SD_Zero.

(** Simultaneous recursion computing (partial_sum_k, digit_stream) up to stage k. *)
Fixpoint encode_prefix_sum (R : RealProcess) (mod_fn : nat -> nat) (k : nat) : Q :=
  match k with
  | O => 0
  | S j =>
      let pj := encode_prefix_sum R mod_fn j in
      let dj := choose_sdigit (R (mod_fn j) - pj) j in
      pj + sdigit_val dj / two_pow (S j)
  end.

Definition real_to_sdigit (R : RealProcess) (mod_fn : nat -> nat) : SDStream :=
  fun k => choose_sdigit (R (mod_fn k) - encode_prefix_sum R mod_fn k) k.

Lemma sdigit_partial_real_to_sdigit : forall R mod_fn k,
  sdigit_partial (real_to_sdigit R mod_fn) k = encode_prefix_sum R mod_fn k.
Proof.
  intros R mod_fn k.
  induction k as [| j IH]; cbn [sdigit_partial encode_prefix_sum].
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

(** ★★ KEY OVERLAPPING-TRISECTION INVARIANT:
    For EVERY k and EVERY m >= mod_fn k,
      |R m - sdigit_partial (real_to_sdigit R mod_fn) k| <= 1 / 2^k! *)
Theorem real_to_sdigit_error_bound : forall (R : RealProcess) (mod_fn : nat -> nat),
  in_interval (- (1)) 1 R ->
  has_dyadic_modulus R mod_fn ->
  forall (k m : nat),
    (mod_fn k <= m)%nat ->
    Qabs (R m - sdigit_partial (real_to_sdigit R mod_fn) k) <= 1 / two_pow k.
Proof.
  intros R mod_fn Hint [Hmono Hmod] k.
  rewrite sdigit_partial_real_to_sdigit.
  induction k as [| j IH]; intros m Hm.
  - cbn [encode_prefix_sum].
    destruct (Hint m) as [Hlo Hhi].
    assert (1 / two_pow 0 == 1) by (vm_compute; reflexivity).
    assert (R m - 0 == R m) by ring.
    rewrite (Qabs_wd _ _ H0).
    apply Qabs_Qle_condition; split; lra.
  - cbn [encode_prefix_sum].
    set (pj := encode_prefix_sum R mod_fn j) in *.
    set (qk := R (mod_fn j) - pj).
    assert (Hmj : (mod_fn j <= m)%nat) by (pose proof (Hmono j); lia).
    pose proof (IH m Hmj) as HIH_m.
    pose proof (IH (mod_fn j) ltac:(lia)) as HIH_0.
    pose proof (Hmod j m (mod_fn j) Hmj ltac:(lia)) as Hvar.
    apply Qabs_Qle_condition in HIH_m.
    apply Qabs_Qle_condition in HIH_0.
    apply Qabs_Qle_condition in Hvar.
    fold qk in HIH_0.
    pose proof (two_pow_half j) as Hh1.
    pose proof (two_pow_half (S j)) as Hh2.
    (* Note: 1/two_pow j == 2 * (1/two_pow (S j)) and 1/two_pow (S j) == 2 * (1/two_pow (S (S j)))! *)
    set (w1 := 1 / two_pow (S j)) in *.
    set (w2 := 1 / two_pow (S (S j))) in *.
    assert (Hw0 : 1 / two_pow j == 2 * w1) by lra.
    assert (Hw1 : w1 == 2 * w2) by lra.
    unfold choose_sdigit. cbn zeta. fold w2.
    destruct (Qlt_le_dec w2 qk) as [Hpos | Hnpos].
    + (* Digit +1 *)
      change (sdigit_val SD_Pos / two_pow (S j)) with w1.
      apply Qabs_Qle_condition; unfold qk in *; split; lra.
    + destruct (Qlt_le_dec qk (- w2)) as [Hneg | Hmid].
      * (* Digit -1 *)
        assert (Eneg : sdigit_val SD_Neg / two_pow (S j) == - w1)
          by (unfold w1, sdigit_val, Qdiv; ring).
        assert (Ed : R m - (pj + sdigit_val SD_Neg / two_pow (S j)) == (R m - pj) + w1)
          by (rewrite Eneg; ring).
        rewrite (Qabs_wd _ _ Ed).
        apply Qabs_Qle_condition; unfold qk in *; split; lra.
      * (* Digit 0 *)
        assert (E0 : sdigit_val SD_Zero / two_pow (S j) == 0)
          by (unfold sdigit_val, Qdiv; ring).
        assert (Ed : R m - (pj + sdigit_val SD_Zero / two_pow (S j)) == R m - pj)
          by (rewrite E0; ring).
        rewrite (Qabs_wd _ _ Ed).
        apply Qabs_Qle_condition; unfold qk in *; split; lra.
Qed.

(** ★★ THEOREM (Roundtrip [-1, 1] -> SDStream -> [-1, 1], 0 axioms!): *)
Theorem real_to_sdigit_roundtrip : forall (R : RealProcess) (mod_fn : nat -> nat),
  in_interval (- (1)) 1 R ->
  has_dyadic_modulus R mod_fn ->
  sdigit_to_real (real_to_sdigit R mod_fn) ~~ R.
Proof.
  intros R mod_fn Hint Hmod eps Heps.
  destruct (inv_two_pow_vanishes (eps * (1 # 2)) ltac:(lra)) as [K HK].
  destruct Hmod as [Hmono Hmod_bd].
  exists (Nat.max K (mod_fn K)).
  intros n Hn.
  unfold sdigit_to_real.
  pose proof (real_to_sdigit_error_bound R mod_fn Hint (conj Hmono Hmod_bd)
                K n ltac:(lia)) as HerrK.
  pose proof (sdigit_tail_bound (real_to_sdigit R mod_fn) K n ltac:(lia)) as Htail.
  pose proof (inv_two_pow_pos n).
  assert (Hdecomp :
    sdigit_partial (real_to_sdigit R mod_fn) n - R n ==
    (sdigit_partial (real_to_sdigit R mod_fn) n -
     sdigit_partial (real_to_sdigit R mod_fn) K) +
    - (R n - sdigit_partial (real_to_sdigit R mod_fn) K)) by ring.
  rewrite (Qabs_wd _ _ Hdecomp).
  apply Qle_lt_trans with
    (Qabs (sdigit_partial (real_to_sdigit R mod_fn) n -
           sdigit_partial (real_to_sdigit R mod_fn) K) +
     Qabs (- (R n - sdigit_partial (real_to_sdigit R mod_fn) K))).
  - apply Qabs_triangle.
  - rewrite Qabs_opp. lra.
Qed.

(* ===================================================================== *)
(*  Part IV: Induced Two-Way Bridge for Unit Interval [0, 1] (Closing F-19) *)
(* ===================================================================== *)

Definition sdigit_to_unit_real (s : SDStream) : RealProcess :=
  fun n => (sdigit_to_real s n + 1) * (1 # 2).

Definition unit_real_to_sdigit (R : RealProcess) (mod_fn : nat -> nat) : SDStream :=
  real_to_sdigit (fun n => 2 * R n - 1) (fun k => mod_fn (S k)).

Theorem unit_interval_signed_binary_bridge :
  (* Forward: every SDStream names a Cauchy real in [0, 1] *)
  (forall s : SDStream,
     in_interval 0 1 (sdigit_to_unit_real s) /\
     is_Cauchy (sdigit_to_unit_real s)) /\
  (* Reverse: every modulated Cauchy real in [0, 1] is reconstructed up to ~~ *)
  (forall (R : RealProcess) (mod_fn : nat -> nat),
     in_interval 0 1 R ->
     has_dyadic_modulus R mod_fn ->
     sdigit_to_unit_real (unit_real_to_sdigit R mod_fn) ~~ R).
Proof.
  split.
  - intro s. split.
    + intro n. unfold sdigit_to_unit_real.
      destruct (sdigit_to_real_in_interval s n); split; lra.
    + intros eps Heps.
      destruct (sdigit_to_real_is_Cauchy s (2 * eps) ltac:(lra)) as [N HN].
      exists N. intros m n Hm Hn.
      unfold sdigit_to_unit_real.
      specialize (HN m n Hm Hn).
      assert (Ed : (sdigit_to_real s m + 1) * (1 # 2) -
                   (sdigit_to_real s n + 1) * (1 # 2) ==
                   (1 # 2) * (sdigit_to_real s m - sdigit_to_real s n)) by ring.
      rewrite (Qabs_wd _ _ Ed), Qabs_Qmult.
      assert (Qabs (1 # 2) == (1 # 2)) by (vm_compute; reflexivity).
      nra.
  - intros R mod_fn Hint [Hmono Hmod].
    set (Rpm := fun n => 2 * R n - 1).
    set (mod' := fun k => mod_fn (S k)).
    assert (Hint' : in_interval (- (1)) 1 Rpm).
    { intro n. unfold Rpm. destruct (Hint n); split; lra. }
    assert (Hmod' : has_dyadic_modulus Rpm mod').
    { unfold mod'. split.
      - intro k. apply Hmono.
      - intros k m n Hm Hn. unfold Rpm.
        pose proof (Hmod (S k) m n Hm Hn) as H1.
        assert (Ed : (2 * R m - 1) - (2 * R n - 1) == 2 * (R m - R n)) by ring.
        rewrite (Qabs_wd _ _ Ed), Qabs_Qmult.
        assert (Qabs 2 == 2) by (vm_compute; reflexivity).
        pose proof (two_pow_half (S (S k))). nra. }
    pose proof (real_to_sdigit_roundtrip Rpm mod' Hint' Hmod') as Hrt.
    intros eps Heps.
    destruct (Hrt (2 * eps) ltac:(lra)) as [N HN].
    exists N. intros n Hn.
    specialize (HN n Hn).
    unfold sdigit_to_unit_real, unit_real_to_sdigit.
    fold Rpm mod'.
    assert (Ed : (sdigit_to_real (real_to_sdigit Rpm mod') n + 1) * (1 # 2) - R n ==
                 (1 # 2) * (sdigit_to_real (real_to_sdigit Rpm mod') n - Rpm n))
      by (unfold Rpm; ring).
    rewrite (Qabs_wd _ _ Ed), Qabs_Qmult.
    assert (Qabs (1 # 2) == (1 # 2)) by (vm_compute; reflexivity).
    nra.
Qed.

