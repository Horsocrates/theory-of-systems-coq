(* ========================================================================= *)
(*        RG CONVERGENCE — Process of RG Maps Converges                    *)
(*                                                                          *)
(*  A correction process with two typed-in orders, constant from k = 2:      *)
(*    - k=0: linear map, k=1: quartic term, k≥2: quartic + sextic            *)
(*    - bounds 1/32 and 1/768: the second is 24 times smaller                *)
(*    - constant from k = 2 by definition, hence Cauchy                      *)
(*    - higher orders of the expansion: horizon                              *)
(*                                                                           *)
(*  STATUS: 12 Qed, 0 Admitted                                               *)
(*  AXIOMS: none                                                            *)
(*  Author: Horsocrates | Date: March 2026                                  *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith.Qabs List Lia ZArith.
From Stdlib Require Import Lqa.
Import ListNotations.
Open Scope Q_scope.

From ToS Require Import CauchyReal.
From ToS Require Import SeriesConvergence.
From ToS Require Import FixedPoint.
From ToS Require Import gauge.RGFlow.
From ToS Require Import gauge.CosineAction.
From ToS Require Import gauge.HigherOrderRG.
From ToS Require Import gauge.PerturbationRG.

(* ========================================================================= *)
(*  PART I: Correction process                                               *)
(* ========================================================================= *)

(** RG correction process: k ↦ total correction at order k *)
Definition correction_process (beta : Q) : nat -> Q :=
  fun k => match k with
  | O => 0
  | S O => rg_correction_quartic beta
  | S (S _) => rg_correction_quartic beta + rg_correction_sextic beta
  end.

(** Correction bound process: k ↦ delta_k *)
Definition correction_bound_process : nat -> Q :=
  fun k => match k with
  | O => 0
  | S O => delta_quartic
  | S (S _) => delta_quartic + delta_sextic
  end.

(* ========================================================================= *)
(*  PART II: Bounds on correction process                                    *)
(* ========================================================================= *)

(** Correction process bounded by correction bound process *)
Lemma correction_process_bounded : forall beta k,
  2 <= beta -> beta <= 4 ->
  Qabs (correction_process beta k) <= correction_bound_process k.
Proof.
  intros beta k Hb1 Hb2.
  destruct k as [|k'].
  - (* k=0: |0| ≤ 0 *)
    change (correction_process beta 0) with (0 : Q).
    change (correction_bound_process 0) with (0 : Q).
    unfold Qabs. simpl. unfold Qle. simpl. lia.
  - destruct k' as [|k''].
    + (* k=1: |quartic| ≤ delta_quartic *)
      change (correction_process beta 1) with (rg_correction_quartic beta).
      change (correction_bound_process 1) with delta_quartic.
      apply quartic_correction_bound; assumption.
    + (* k≥2: |quartic + sextic| ≤ delta_quartic + delta_sextic *)
      change (correction_process beta (S (S (S k''))))
        with (rg_correction_quartic beta + rg_correction_sextic beta).
      change (correction_bound_process (S (S (S k''))))
        with (delta_quartic + delta_sextic).
      apply Qle_trans with
        (Qabs (rg_correction_quartic beta) + Qabs (rg_correction_sextic beta)).
      { apply Qabs_triangle. }
      assert (Hq := quartic_correction_bound beta Hb1 Hb2).
      assert (Hs := sextic_correction_bound beta Hb1 Hb2).
      apply Qplus_le_compat; assumption.
Qed.

(** Correction bound is monotone *)
Lemma correction_bound_monotone : forall k,
  correction_bound_process k <= correction_bound_process (S k).
Proof.
  intros k. destruct k as [|[|k']]; simpl; unfold delta_quartic, delta_sextic; lra.
Qed.

(** The bound is below 1/10 at every k (its largest value is 25/768) *)
Lemma correction_total_bound : forall k,
  correction_bound_process k < 1#10.
Proof.
  intros k. destruct k as [|[|k']]; simpl; unfold delta_quartic, delta_sextic; lra.
Qed.

(** Correction process is eventually constant (hence Cauchy) *)
Lemma correction_process_eventually_constant : forall beta k,
  (2 <= k)%nat ->
  correction_process beta (S k) == correction_process beta k.
Proof.
  intros beta k Hk.
  destruct k as [|[|k']].
  - lia.
  - lia.
  - simpl. reflexivity.
Qed.

(** Correction process is Cauchy *)
Lemma correction_process_cauchy : forall beta,
  2 <= beta -> beta <= 4 ->
  is_cauchy (correction_process beta).
Proof.
  intros beta Hb1 Hb2.
  unfold is_cauchy.
  intros eps Heps.
  exists 2%nat.
  intros m n Hm Hn.
  assert (Hmeq : correction_process beta m == correction_process beta 2).
  { destruct m as [|[|m']]; try lia.
    - destruct m' as [|m'']; simpl; reflexivity.
  }
  assert (Hneq : correction_process beta n == correction_process beta 2).
  { destruct n as [|[|n']]; try lia.
    - destruct n' as [|n'']; simpl; reflexivity.
  }
  assert (Hdiff : correction_process beta m - correction_process beta n == 0).
  { lra. }
  rewrite (Qabs_wd _ _ Hdiff).
  rewrite Qabs_pos; lra.
Qed.

(* ========================================================================= *)
(*  PART III: RG process properties                                          *)
(* ========================================================================= *)

(** RG map at order k *)
Definition rg_process (beta : Q) (k : nat) : Q :=
  rg_map_linear beta + correction_process beta k.

(** RG process at β=3 stays near 3 *)
Lemma rg_process_at_3 : forall k,
  Qabs (rg_process 3 k - 3) <= 1#10.
Proof.
  intros k.
  unfold rg_process.
  assert (Hlin : rg_map_linear 3 == 3).
  { exact rg_linear_fixed_point. }
  assert (Heq : rg_map_linear 3 + correction_process 3 k - 3 ==
                correction_process 3 k) by lra.
  rewrite (Qabs_wd _ _ Heq).
  assert (Hbound := correction_process_bounded 3 k).
  assert (Htotal := correction_total_bound k).
  assert (H2 : (2 : Q) <= 3) by lra.
  assert (H4 : (3 : Q) <= 4) by lra.
  specialize (Hbound H2 H4).
  lra.
Qed.

(** RG process is Cauchy *)
Lemma rg_process_cauchy : forall beta,
  2 <= beta -> beta <= 4 ->
  is_cauchy (rg_process beta).
Proof.
  intros beta Hb1 Hb2.
  unfold is_cauchy.
  intros eps Heps.
  assert (Hcc := correction_process_cauchy beta Hb1 Hb2).
  unfold is_cauchy in Hcc.
  specialize (Hcc eps Heps).
  destruct Hcc as [N HN].
  exists N. intros m n Hm Hn.
  unfold rg_process.
  assert (Hdiff : rg_map_linear beta + correction_process beta m -
                  (rg_map_linear beta + correction_process beta n) ==
                  correction_process beta m - correction_process beta n) by ring.
  rewrite (Qabs_wd _ _ Hdiff).
  exact (HN m n Hm Hn).
Qed.

(** The sextic bound times 24 is at most the quartic bound: 24/768 = 1/32 *)
Lemma convergence_rate : delta_sextic * 24 <= delta_quartic.
Proof.
  unfold delta_quartic, delta_sextic. lra.
Qed.

(* ========================================================================= *)
(*  PART IV: P4 process interpretation                                       *)
(* ========================================================================= *)

(** P4 process interpretation: we compute at each order, never take
    completed limit. The corrections are a process, not an object. *)
Theorem p4_process_interpretation :
  (* Correction process is Cauchy *)
  (forall beta, 2 <= beta -> beta <= 4 ->
    is_cauchy (correction_process beta)) /\
  (* RG process is Cauchy *)
  (forall beta, 2 <= beta -> beta <= 4 ->
    is_cauchy (rg_process beta)) /\
  (* Eventually constant: no need for limit *)
  (forall beta k, (2 <= k)%nat ->
    correction_process beta (S k) == correction_process beta k).
Proof.
  split; [exact correction_process_cauchy |].
  split; [exact rg_process_cauchy |].
  exact correction_process_eventually_constant.
Qed.

(* ========================================================================= *)
(*  PART V: Summary                                                          *)
(* ========================================================================= *)

Theorem rg_convergence_main :
  (* Correction bounded *)
  (forall beta k, 2 <= beta -> beta <= 4 ->
    Qabs (correction_process beta k) <= correction_bound_process k) /\
  (* Total correction < 1/10 *)
  (forall k, correction_bound_process k < 1 # 10) /\
  (* RG process Cauchy *)
  (forall beta, 2 <= beta -> beta <= 4 ->
    is_cauchy (rg_process beta)) /\
  (* Convergence rate *)
  delta_sextic * 24 <= delta_quartic.
Proof.
  split; [exact correction_process_bounded |].
  split; [exact correction_total_bound |].
  split; [exact rg_process_cauchy |].
  exact convergence_rate.
Qed.

(** What is proved *)
Theorem convergence_what_is_proved :
  (* Taylor corrections bounded *)
  (forall beta, 2 <= beta -> beta <= 4 ->
    Qabs (rg_correction_quartic beta) <= delta_quartic) /\
  (* The second bound is 24 times smaller than the first *)
  delta_sextic * 24 <= delta_quartic /\
  (* Process Cauchy *)
  (forall beta, 2 <= beta -> beta <= 4 ->
    is_cauchy (rg_process beta)).
Proof.
  split; [exact quartic_correction_bound |].
  split; [exact convergence_rate |].
  exact rg_process_cauchy.
Qed.

(** The two maps differ; the full series of corrections: horizon *)
Theorem convergence_what_is_open :
  (* The map with the quartic correction is NOT the linear map *)
  ~ (forall beta, rg_map_linear beta == rg_map_quartic beta).
Proof.
  intro H.
  assert (H1 := H 1).
  unfold rg_map_linear, rg_map_quartic, rg_correction_quartic in H1.
  unfold Qeq in H1. simpl in H1. lia.
Qed.

(** End marker *)
(* June 2026: "total_count" tail-stamp deleted -- it was a self-equality/numerology sham or a duplicate alias; real content (if any) lives under its honest name in this file. *)

(* ========================================================================= *)
(*  SUMMARY                                                                  *)
(*  12 Qed, 0 Admitted                                                       *)
(*                                                                           *)
(*  Part II: correction_process_bounded, correction_bound_monotone,         *)
(*           correction_total_bound, correction_process_eventually_constant, *)
(*           correction_process_cauchy (5)                                   *)
(*  Part III: rg_process_at_3, rg_process_cauchy, convergence_rate (3)      *)
(*  Part IV: p4_process_interpretation (1)                                  *)
(*  Part V: rg_convergence_main, convergence_what_is_proved,                *)
(*          convergence_what_is_open                       *)
(* ========================================================================= *)
