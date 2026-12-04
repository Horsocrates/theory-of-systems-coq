(** * SturmClosureAlgebraic.v — Limit-Free Algebraic Processes, Euclidean Sturm
      Root Isolation, Resultant Subfield Arithmetic, and Zorn-Free Process
      Algebraic Closure Q-bar (Parts III & XI)

    Theory of Systems — Verified Mathematics Volume (Package 3, Sub-Package P2.3b:
      Directions III-A & XI-B; Chapters III.4, XI.2, XI.6)

    Elements: rational polynomials in Q[x] and Q[x, y], signed Euclidean Sturm
              chains, dyadic isolation boxes [a, b], rational Cauchy processes
              R : nat -> Q, simple number fields Q[x]/(M(x)), and canonical
              Qred-normalized elements of finite tower rungs Qbar_field n.
    Roles:    syntactic divided differences Delta_P(x, y) as slope witnesses;
              squarefree core sf(P) = P / gcd(P, P') as radical generator;
              Sturm sign-variation difference V(a) - V(b) as exact root counter;
              bivariate quotient annihilator c(G(x, y)) in (P(x), Q0(y)) as
              constructive resultant; Qbar_tower : ACP.AlgTower as process
              algebraic closure of Q.
    Rules:    1. Part I (Limit-Free Algebraic Process Theorem & Squarefree Core,
                 Chapters III.4 & XI.2):
                 P(x) - P(y) = (x - y) * Delta_P(x, y) (qp_eval_diff_factor),
                 Delta_P(x, x) = P'(x) (qp_div_diff_diag), characteristic-0
                 squarefree reduction qp_squarefree with univariate Hilbert
                 Nullstellensatz P | sf(P)^m (qp_divides_pow_squarefree) and
                 root equivalence gives_alg_root_iff_squarefree; WITHOUT assuming
                 is_Cauchy R, |P(R_n)| -> 0 on a slope-separated box [a, b]
                 automatically implies PC.is_Cauchy R (alg_root_auto_Cauchy) and
                 uniqueness of the process_equiv class (alg_root_unique_class),
                 generalizing Sqrt2Processes.pos_sqrt2_Cauchy / pos_sqrt2_unique
                 from x^2 - 2 to arbitrary polynomials of any degree d >= 1.
              2. Part II (Constructive Euclidean Sturm Theorem, 0 axioms,
                 Heine-Borel-free & classic-free):
                 signed Euclidean remainder chain sturm_chain, zero-filtered sign
                 variations sturm_var, explicit rational Bezout-Lipschitz step
                 sturm_step_delta > 0 avoiding compactness, executable root
                 isolator sturm_isolate_roots producing strictly ordered Cauchy
                 roots of exact length sturm_var P a - sturm_var P b covering
                 every Cauchy root in (a, b) up to process_equiv
                 (sturm_theorem_complete), plus 8 vm_compute certificates
                 (including casus irreducibilis x^3 - 3x + 1, Abel-Ruffini
                 quintic x^5 - 6x + 3, x^2 + 1, and multiple-root (x^2 - 2)^2).
              3. Part III (Constructive Resultants & Algebraic Real Subfield,
                 Chapters III.4 & XI.2):
                 Qred-normalized linear dependency solver min_dep_poly, bivariate
                 quotient annihilator biv_annihilator_spec (producing monic c in
                 Q[t] of degree <= deg P * deg Q0 and Bezout cofactors U, V with
                 c(G(x, y)) == U*P(x) + V*Q0(y)), vm_compute minimal-polynomial
                 certificates t^4 - 10t^2 + 1 for sqrt(2)+sqrt(3) and t^2 - 6 for
                 sqrt(2)*sqrt(3), Markov-free zero-or-apartness decidability
                 alg_real_proc_zero_or_apart, and full subfield closure
                 algebraic_real_subfield_closure under 0, 1, of_Q, +, -, opp, *, inv.
              4. Part IV (Kronecker Factorizer, Kronecker-Trager Splitting &
                 Executable Zorn-Free Process Algebraic Closure Qbar_tower,
                 closing Chapter XI.6 lines 81-85, 99, and footnote [^1]):
                 complete polynomial factorizer over Q[x] via Gauss primitive
                 reduction and Lagrange divisor interpolation (qp_find_factor_spec,
                 qp_irreducible_dec, qp_factor_spec, 3 vm_compute checks);
                 constructive Kronecker-Trager primitive-element root adjunction
                 and complete linear splitting over any SimpleNF = Q[x]/(M(x))
                 via double-quotient resultant elimination of bad shifts
                 (nf_adjoin_one_root, nf_split_linear); Cantor/Calkin-Wilf
                 enumeration encode_QPoly / decode_QPoly + Eisenstein t^(2D) - 2
                 dimension growth => concrete Qbar_tower : ACP.AlgTower whose
                 rungs Qbar_field n : Field split EVERY nonconstant polynomial
                 over Q (Qbar_splits_every_Q_poly) AND over EVERY finite rung m
                 (Qbar_algebraically_closed_tower, Qbar_process_closure_summary)
                 completely into linear factors at an explicit computable stage!
    P4 Ontology: Algebraic numbers and the algebraic closure Q-bar are NOT
              completed infinite set-theoretic objects (no Dedekind cuts, no
              maximal ideals via Zorn's Lemma / Axiom of Choice). Every real
              algebraic root is an open equivalence class of rational processes
              governed by a finite polynomial rule, and Q-bar is an explicit
              computable ascending tower of finite-dimensional Q-fields where
              every element and every splitting is sited at a finite stage.
    NOT claimed:
              - Complex analytic Fundamental Theorem of Algebra over C = R[i]
                with arbitrary Cauchy-real coefficients (Part IV splits algebraic
                polynomials over Q and over every finite rung Qbar_field m;
                see ProcessGaussFTA.v for complex lattice winding).
              - Polynomial-time LLL / van Hoeij factorization complexity bounds
                (qp_factor uses finite Kronecker divisor-interpolation search,
                which is complete and terminating for all Q[x] but exponential
                in degree).

    STATUS: 429 Qed, 9 Defined, 0 Admitted, 0 axioms (Closed under the global context)
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs QArith.Qreduction Lia ZArith Znumtheory List Bool PeanoNat.
From Stdlib Require Import Logic.Eqdep_dec.
From Stdlib Require Import Lqa Setoid Morphisms Ring Ring_theory.
From ToS Require Import stdlib.GroupTheory stdlib.RingField CauchyReal.
From ToS Require Import algebra.FieldExtension algebra.QuadraticExtension.
From ToS Require Import algebra.IrreducibilityQ algebra.QuadraticTower.
From ToS Require Import algebra.KroneckerTowerQuintic.
From ToS Require algebra.AlgebraicClosureProcess.
From ToS Require Countability_Q.
From ToS Require process.ProcessCore.
Import ListNotations.
Open Scope Q_scope.
#[local] Arguments Qeq _ _ : simpl never.
#[local] Arguments Qle _ _ : simpl never.
#[local] Arguments Qlt _ _ : simpl never.
#[local] Arguments Qplus _ _ : simpl never.
#[local] Arguments Qmult _ _ : simpl never.
#[local] Arguments Qopp _ : simpl never.
#[local] Arguments Qminus _ _ : simpl never.
#[local] Arguments Qabs _ : simpl never.

Module PC := ProcessCore.
Module ACP := AlgebraicClosureProcess.
Module CQ := Countability_Q.

(* ===================================================================== *)
(*  PART I: FORMAL DERIVATIVE, ALGEBRAIC DIVIDED DIFFERENCES,            *)
(*          SQUAREFREE REDUCTION, AND GENERAL LIMIT-FREE ALGEBRAIC       *)
(*          PROCESS THEOREM (DIRECTION III-A)                            *)
(* ===================================================================== *)

(* ---- 1A. Fast Q[x] wrappers over KroneckerTowerQuintic ---- *)

Notation QPoly := (list Q).

Definition qp_coeff : QPoly -> nat -> Q := fp_coeff Q_field.
Definition qp_eq : QPoly -> QPoly -> Prop := fp_eq Q_field.
Definition qp_trim : QPoly -> QPoly := fp_trim Q_field Qeq_dec.
Notation qp_len := (fp_len Q_field Qeq_dec).
Definition qp_deg (p : QPoly) : nat := pred (qp_len p).
Definition qp_add : QPoly -> QPoly -> QPoly := fp_add Q_field.
Definition qp_opp : QPoly -> QPoly := fp_opp Q_field.
Definition qp_sub : QPoly -> QPoly -> QPoly := fp_sub Q_field.
Definition qp_scale : Q -> QPoly -> QPoly := fp_scale Q_field.
Definition qp_mul : QPoly -> QPoly -> QPoly := fp_mul Q_field.
Notation qp_divmod := (fp_divmod Q_field Qeq_dec).
Definition qp_div (f g : QPoly) : QPoly := fst (qp_divmod f g).
Notation qp_rem := (fp_rem Q_field Qeq_dec).
Notation qp_egcd := (fp_egcd Q_field Qeq_dec).
Definition qp_gcd (a b : QPoly) : QPoly := fst (fst (qp_egcd a b)).
Notation qp_divides := (fp_divides Q_field).
Definition qp_qred (p : QPoly) : QPoly := map Qred p.

#[local] Instance qeq_equiv_inst : Equivalence Qeq := Q_Setoid.
#[local] Instance qplus_proper_inst : Proper (Qeq ==> Qeq ==> Qeq) Qplus := Qplus_comp.
#[local] Instance qmult_proper_inst : Proper (Qeq ==> Qeq ==> Qeq) Qmult := Qmult_comp.
#[local] Instance qopp_proper_inst : Proper (Qeq ==> Qeq) Qopp := Qopp_comp.
#[local] Instance qminus_proper_inst : Proper (Qeq ==> Qeq ==> Qeq) Qminus := Qminus_comp.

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
#[local] Instance qp_cons_proper : Proper (Qeq ==> qp_eq ==> qp_eq) (@cons Q).
Proof. intros a a' Ha p p' Hp [|i]; simpl; [exact Ha | exact (Hp i)]. Qed.
#[local] Instance qp_coeff_proper : Proper (qp_eq ==> eq ==> Qeq) qp_coeff.
Proof. intros p q Hpq i j ->. exact (Hpq j). Qed.
#[local] Instance qfp_eq_equiv : Equivalence (fp_eq Q_field) := fp_sth Q_field.
#[local] Instance qfp_add_proper :
  Proper (fp_eq Q_field ==> fp_eq Q_field ==> fp_eq Q_field) (fp_add Q_field) :=
  Radd_ext (fp_ext Q_field).
#[local] Instance qfp_mul_proper :
  Proper (fp_eq Q_field ==> fp_eq Q_field ==> fp_eq Q_field) (fp_mul Q_field) :=
  Rmul_ext (fp_ext Q_field).
#[local] Instance qfp_opp_proper :
  Proper (fp_eq Q_field ==> fp_eq Q_field) (fp_opp Q_field) :=
  Ropp_ext (fp_ext Q_field).
#[local] Instance qfp_sub_proper :
  Proper (fp_eq Q_field ==> fp_eq Q_field ==> fp_eq Q_field) (fp_sub Q_field) :=
  fp_sub_proper Q_field.

Lemma qp_sth : @Equivalence (list Q) qp_eq.
Proof. exact (fp_sth Q_field). Qed.

Lemma qp_ext : @ring_eq_ext (list Q) qp_add qp_mul qp_opp qp_eq.
Proof. exact (fp_ext Q_field). Qed.

Lemma qp_rth : @ring_theory (list Q) [] [1] qp_add qp_mul qp_sub qp_opp qp_eq.
Proof. exact (fp_rth Q_field). Qed.

Add Ring qp_poly_ring : qp_rth (setoid qp_sth qp_ext).

Lemma sca_qabs_wd : forall x y : Q, x == y -> Qabs x == Qabs y.
Proof. intros x y Hxy; rewrite Hxy; reflexivity. Qed.

Ltac sca_qabs_rw E := rewrite (sca_qabs_wd _ _ E).

Ltac qfld_norm :=
  try rewrite !(fp_coeff_nil Q_field);
  change (fld_car Q_field) with Q in *;
  change (fld_eq Q_field) with Qeq in *;
  change (fld_add Q_field) with Qplus in *;
  change (fld_mul Q_field) with Qmult in *;
  change (fld_opp Q_field) with Qopp in *;
  change (fld_0 Q_field) with 0 in *;
  change (fld_1 Q_field) with 1 in *.

Ltac qp_norm_hyps :=
  change (fld_car Q_field) with Q in *;
  change (fp_eq Q_field) with qp_eq in *;
  change (fp_add Q_field) with qp_add in *;
  change (fp_mul Q_field) with qp_mul in *;
  change (fp_sub Q_field) with qp_sub in *;
  change (fp_opp Q_field) with qp_opp in *;
  change (fld_1 Q_field) with 1 in *.

Ltac qp_ring := qp_norm_hyps; ring.

Ltac qring := first [ ring | qp_ring ].

Lemma qp_qred_eq : forall p : QPoly, qp_eq (qp_qred p) p.
Proof.
  induction p as [|a rest IH]; intro i; unfold qp_qred, qp_coeff in *; simpl.
  - destruct i; reflexivity.
  - destruct i as [|j]; [apply Qred_correct | exact (IH j)].
Qed.

Lemma qp_len_qred : forall p : QPoly, qp_len (qp_qred p) = qp_len p.
Proof. intro p. apply (fp_len_compat Q_field Qeq_dec), qp_qred_eq. Qed.

Fixpoint qp_eval (p : QPoly) (x : Q) : Q :=
  match p with
  | [] => 0
  | c :: rest => c + x * qp_eval rest x
  end.

Lemma qp_eval_wd_x : forall (p : QPoly) (x y : Q),
  x == y -> qp_eval p x == qp_eval p y.
Proof.
  induction p as [|c rest IH]; intros x y Hxy; cbn [qp_eval]; [reflexivity |].
  pose proof (IH x y Hxy); nra.
Qed.

Lemma qp_eval_nil_zero : forall (p : QPoly) (x : Q),
  (forall i : nat, qp_coeff p i == 0) -> qp_eval p x == 0.
Proof.
  induction p as [|c rest IH]; intros x Hall; cbn [qp_eval]; [reflexivity |].
  pose proof (Hall 0%nat) as H0; simpl in H0.
  pose proof (IH x (fun j => Hall (S j))); nra.
Qed.

Lemma qp_eval_compat : forall (p q : QPoly) (x y : Q),
  qp_eq p q -> x == y -> qp_eval p x == qp_eval q y.
Proof.
  induction p as [|a p' IHp]; intros [|b q'] x y Hpq Hxy.
  - reflexivity.
  - change (0 == qp_eval (b :: q') y); symmetry.
    apply qp_eval_nil_zero. intro i.
    symmetry. transitivity (qp_coeff [] i); [destruct i; reflexivity | exact (Hpq i)].
  - change (qp_eval (a :: p') x == 0).
    apply qp_eval_nil_zero. intro i.
    transitivity (qp_coeff [] i); [exact (Hpq i) | destruct i; reflexivity].
  - cbn [qp_eval]. pose proof (Hpq 0%nat) as H0; simpl in H0.
    pose proof (IHp q' x y (fun j => Hpq (S j)) Hxy) as Hrec.
    nra.
Qed.

#[local] Instance qp_eval_proper : Proper (qp_eq ==> Qeq ==> Qeq) qp_eval.
Proof. intros p q Hpq x y Hxy; exact (qp_eval_compat p q x y Hpq Hxy). Qed.

Lemma qp_eval_add : forall (p q : QPoly) (x : Q),
  qp_eval (qp_add p q) x == qp_eval p x + qp_eval q x.
Proof.
  induction p as [|a p' IH]; intros [|b q'] x; simpl; try ring.
  change (fld_add Q_field a b) with (a + b).
  unfold qp_add in IH; rewrite (IH q' x). qring.
Qed.

Lemma qp_eval_opp : forall (p : QPoly) (x : Q),
  qp_eval (qp_opp p) x == - qp_eval p x.
Proof.
  induction p as [|a p' IH]; intro x; simpl; [qring |].
  change (fld_opp Q_field a) with (- a).
  unfold qp_opp in IH; rewrite (IH x); qring.
Qed.

Lemma qp_eval_sub : forall (p q : QPoly) (x : Q),
  qp_eval (qp_sub p q) x == qp_eval p x - qp_eval q x.
Proof.
  intros p q x. unfold qp_sub, fp_sub.
  change (fp_add Q_field p (fp_opp Q_field q)) with (qp_add p (qp_opp q)).
  rewrite qp_eval_add, qp_eval_opp; qring.
Qed.

Lemma qp_eval_scale : forall (c : Q) (p : QPoly) (x : Q),
  qp_eval (qp_scale c p) x == c * qp_eval p x.
Proof.
  intros c p; induction p as [|a p' IH]; intro x; simpl; [qring |].
  change (fld_mul Q_field c a) with (c * a).
  unfold qp_scale in IH; rewrite (IH x); qring.
Qed.

Lemma qp_eval_mul : forall (p q : QPoly) (x : Q),
  qp_eval (qp_mul p q) x == qp_eval p x * qp_eval q x.
Proof.
  induction p as [|a p' IH]; intros q x.
  - change (0 == 0 * qp_eval q x); qring.
  - change (qp_mul (a :: p') q) with (qp_add (qp_scale a q) (0 :: qp_mul p' q)).
    rewrite qp_eval_add, qp_eval_scale.
    cbn [qp_eval]. rewrite (IH q x). qring.
Qed.

Lemma qp_eval_ext_Q : forall (p : QPoly) (x : Q),
  fp_eval_ext Q_field Q_field (fun q => q) p x == qp_eval p x.
Proof.
  induction p as [|a p' IH]; intro x; simpl; [reflexivity |].
  change (fld_add Q_field a (fld_mul Q_field x (fp_eval_ext Q_field Q_field (fun q => q) p' x)))
    with (a + x * fp_eval_ext Q_field Q_field (fun q => q) p' x).
  rewrite (IH x); reflexivity.
Qed.

(* ---- 1B. Formal derivative & syntactic divided differences ---- *)

Fixpoint qp_deriv (p : QPoly) : QPoly :=
  match p with
  | [] => []
  | _ :: p' => qp_add p' (0 :: qp_deriv p')
  end.

Fixpoint qp_div_diff (p : QPoly) (x y : Q) : Q :=
  match p with
  | [] => 0
  | _ :: p' => qp_eval p' x + y * qp_div_diff p' x y
  end.

(** ★ EXACT SYNTACTIC DIVIDED-DIFFERENCE IDENTITY IN Q[x, y]:
      P(x) - P(y) == (x - y) * Delta_P(x, y) — zero limits, zero calculus! *)
Theorem qp_eval_diff_factor : forall (p : QPoly) (x y : Q),
  qp_eval p x - qp_eval p y == (x - y) * qp_div_diff p x y.
Proof.
  induction p as [|c p' IH]; intros x y; simpl; [qring |].
  transitivity (x * qp_eval p' x - y * qp_eval p' y); [qring |].
  transitivity ((x - y) * qp_eval p' x + y * (qp_eval p' x - qp_eval p' y)); [qring |].
  rewrite (IH x y). qring.
Qed.

(** ★ DIAGONAL IDENTITY: Delta_P(x, x) == P'(x) *)
Theorem qp_div_diff_diag : forall (p : QPoly) (x : Q),
  qp_div_diff p x x == qp_eval (qp_deriv p) x.
Proof.
  induction p as [|c p' IH]; intro x; simpl; [reflexivity |].
  rewrite qp_eval_add. cbn [qp_eval].
  rewrite (IH x). qring.
Qed.

Lemma qp_div_diff_sym : forall (p : QPoly) (x y : Q),
  qp_div_diff p x y == qp_div_diff p y x.
Proof.
  induction p as [|c p' IH]; intros x y; simpl; [reflexivity |].
  pose proof (qp_eval_diff_factor p' x y) as Hd.
  pose proof (IH x y) as Hih.
  nra.
Qed.

Lemma qp_div_diff_zero_poly : forall (p : QPoly) (x y : Q),
  (forall i : nat, qp_coeff p i == 0) -> qp_div_diff p x y == 0.
Proof.
  induction p as [|a p' IH]; intros x y Hall; simpl; [reflexivity |].
  assert (Hp' : forall j : nat, qp_coeff p' j == 0) by (intro j; exact (Hall (S j))).
  rewrite (qp_eval_nil_zero p' x Hp'), (IH x y Hp'). qring.
Qed.

Lemma qp_div_diff_compat : forall (p q : QPoly) (x x' y y' : Q),
  qp_eq p q -> x == x' -> y == y' ->
  qp_div_diff p x y == qp_div_diff q x' y'.
Proof.
  induction p as [|a p' IH]; intros [|b q'] x x' y y' Hpq Hx Hy.
  - reflexivity.
  - change (0 == qp_div_diff (b :: q') x' y'); symmetry.
    cbn [qp_div_diff].
    assert (Hq'0 : forall i : nat, qp_coeff q' i == 0)
      by (intro i; symmetry; transitivity (qp_coeff [] (S i)); [reflexivity | exact (Hpq (S i))]).
    rewrite (qp_eval_nil_zero q' x' Hq'0), (qp_div_diff_zero_poly q' x' y' Hq'0); qring.
  - change (qp_div_diff (a :: p') x y == 0).
    cbn [qp_div_diff].
    assert (Hp'0 : forall i : nat, qp_coeff p' i == 0)
      by (intro i; transitivity (qp_coeff [] (S i)); [exact (Hpq (S i)) | reflexivity]).
    rewrite (qp_eval_nil_zero p' x Hp'0), (qp_div_diff_zero_poly p' x y Hp'0); qring.
  - cbn [qp_div_diff].
    assert (Hp'q' : qp_eq p' q') by (intro j; exact (Hpq (S j))).
    pose proof (qp_eval_compat p' q' x x' Hp'q' Hx) as Hev.
    pose proof (IH q' x x' y y' Hp'q' Hx Hy) as Hdd.
    nra.
Qed.

#[local] Instance qp_div_diff_proper : Proper (qp_eq ==> Qeq ==> Qeq ==> Qeq) qp_div_diff.
Proof. intros p q Hpq x x' Hx y y' Hy; exact (qp_div_diff_compat p q x x' y y' Hpq Hx Hy). Qed.

Lemma qp_coeff_deriv : forall (p : QPoly) (i : nat),
  qp_coeff (qp_deriv p) i == inject_Z (Z.of_nat (S i)) * qp_coeff p (S i).
Proof.
  induction p as [|a p' IH]; intro i.
  - simpl. unfold qp_coeff; simpl. destruct i; qring.
  - cbn [qp_deriv]. unfold qp_coeff at 1; rewrite (fp_coeff_add Q_field).
    destruct i as [|j].
    + simpl. change (fp_coeff Q_field p' 0 + 0 == (1#1) * fp_coeff Q_field p' 0); lra.
    + change (fp_coeff Q_field (0 :: qp_deriv p') (S j)) with (qp_coeff (qp_deriv p') j).
      change (fp_coeff Q_field p' (S j)) with (qp_coeff p' (S j)).
      change (qp_coeff (a :: p') (S (S j))) with (qp_coeff p' (S j)).
      rewrite (IH j).
      replace (Z.of_nat (S (S j))) with (1 + Z.of_nat (S j))%Z by lia.
      rewrite inject_Z_plus. change (inject_Z 1) with 1.
      change (fld_add Q_field) with Qplus; qring.
Qed.

#[local] Instance qp_deriv_proper : Proper (qp_eq ==> qp_eq) qp_deriv.
Proof.
  intros p q Hpq i. rewrite !qp_coeff_deriv, (Hpq (S i)). reflexivity.
Qed.

Lemma qp_deriv_add : forall p q : QPoly,
  qp_eq (qp_deriv (qp_add p q)) (qp_add (qp_deriv p) (qp_deriv q)).
Proof.
  intros p q i.
  unfold qp_coeff; rewrite (fp_coeff_add Q_field).
  change (fp_coeff Q_field (qp_deriv (qp_add p q)) i) with (qp_coeff (qp_deriv (qp_add p q)) i).
  change (fp_coeff Q_field (qp_deriv p) i) with (qp_coeff (qp_deriv p) i).
  change (fp_coeff Q_field (qp_deriv q) i) with (qp_coeff (qp_deriv q) i).
  rewrite !qp_coeff_deriv.
  unfold qp_coeff; rewrite (fp_coeff_add Q_field).
  qfld_norm; qring.
Qed.

Lemma qp_deriv_scale : forall (c : Q) (p : QPoly),
  qp_eq (qp_deriv (qp_scale c p)) (qp_scale c (qp_deriv p)).
Proof.
  intros c p i.
  unfold qp_coeff; rewrite (fp_coeff_scale Q_field).
  change (fp_coeff Q_field (qp_deriv (qp_scale c p)) i) with (qp_coeff (qp_deriv (qp_scale c p)) i).
  change (fp_coeff Q_field (qp_deriv p) i) with (qp_coeff (qp_deriv p) i).
  rewrite !qp_coeff_deriv.
  unfold qp_coeff; rewrite (fp_coeff_scale Q_field).
  qfld_norm; qring.
Qed.

Lemma qp_scale_eq_mul_const : forall (c : Q) (u : QPoly),
  qp_eq (qp_scale c u) (qp_mul [c] u).
Proof.
  intros c u i. unfold qp_coeff, qp_scale, qp_mul; cbn [fp_mul].
  rewrite (fp_coeff_add Q_field), !(fp_coeff_scale Q_field), (fp_coeff_shift Q_field).
  destruct i as [|j]; [qfld_norm; nra |].
  rewrite (fp_coeff_nil Q_field). qfld_norm; nra.
Qed.

Lemma qp_mul_const_const : forall a b : Q,
  qp_eq (qp_mul [a] [b]) [a * b].
Proof.
  intros a b [|[|j]]; unfold qp_coeff, qp_mul; cbn [fp_mul fp_scale fp_add fp_coeff]; qfld_norm; nra.
Qed.

Lemma qp_deriv_mul : forall p q : QPoly,
  qp_eq (qp_deriv (qp_mul p q))
        (qp_add (qp_mul (qp_deriv p) q) (qp_mul p (qp_deriv q))).
Proof.
  induction p as [|a p' IH]; intro q.
  - change (qp_eq [] (qp_add [] [])); reflexivity.
  - change (qp_mul (a :: p') q) with (qp_add (qp_scale a q) (0 :: qp_mul p' q)).
    rewrite qp_deriv_add, qp_deriv_scale.
    cbn [qp_deriv].
    rewrite (IH q).
    assert (Hsh : forall u : QPoly, qp_eq (0 :: u) (qp_mul [0; 1] u)).
    { intro u. unfold qp_mul.
      transitivity (fp_mul Q_field u (fld_0 Q_field :: [fld_1 Q_field]));
        [| apply (fp_mul_comm Q_field)].
      rewrite (fp_mul_shift_r Q_field u [fld_1 Q_field]).
      apply (fp_shift_compat Q_field).
      rewrite (fp_mul_comm Q_field u [fld_1 Q_field]).
      symmetry; apply (fp_mul_1_l Q_field). }
    assert (Hcons : forall c u, qp_eq (c :: u) (qp_add [c] (qp_mul [0; 1] u))).
    { intros c u. rewrite <- (Hsh u).
      intros [|j]; [unfold qp_eq, fp_eq, qp_add, fp_coeff; simpl; lra | reflexivity]. }
    rewrite (Hcons a p'),
      (Hsh (qp_add (qp_mul (qp_deriv p') q) (qp_mul p' (qp_deriv q)))),
      (Hsh (qp_deriv p')),
      !qp_scale_eq_mul_const.
    ring.
Qed.

(** Characteristic 0 degree law: if qp_len p = S (S d) (i.e. deg p = S d >= 1),
    then qp_len (qp_deriv p) = S d (deg p' = d, nonzero!) *)
Lemma qp_len_deriv : forall (p : QPoly) (d : nat),
  qp_len p = S (S d) -> qp_len (qp_deriv p) = S d.
Proof.
  intros p d Hlen.
  apply Nat.le_antisymm.
  - apply (fp_len_le_iff Q_field Qeq_dec). intros i Hi.
    change (fp_coeff Q_field (qp_deriv p) i == 0).
    rewrite qp_coeff_deriv.
    pose proof (proj1 (fp_len_le_iff Q_field Qeq_dec p (S (S d))) (ltac:(lia)) (S i) (ltac:(lia))) as H0.
    change (qp_coeff p (S i) == 0) in H0. rewrite H0; qring.
  - destruct (Nat.le_gt_cases (S d) (qp_len (qp_deriv p))) as [Hge | Hlt]; [exact Hge |].
    exfalso.
    pose proof (fp_coeff_last_nz Q_field Qeq_dec p (S d) Hlen) as Hnz.
    apply Hnz.
    pose proof (proj1 (fp_len_le_iff Q_field Qeq_dec (qp_deriv p) d) (ltac:(lia)) d (Nat.le_refl _)) as Hd0.
    change (qp_coeff (qp_deriv p) d == 0) in Hd0.
    rewrite qp_coeff_deriv in Hd0.
    assert (Hpos : 0 < inject_Z (Z.of_nat (S d)))
      by (change 0 with (inject_Z 0); rewrite <- Zlt_Qlt; lia).
    change (qp_coeff p (S d) == 0). nra.
Qed.

(* ---- 1C. Explicit rational box bounds & 2nd-order slope Lipschitz bounds ---- *)

Fixpoint qp_box_bound (p : QPoly) (M : Q) : Q :=
  match p with
  | [] => 0
  | c :: rest => Qabs c + M * qp_box_bound rest M
  end.

Lemma qp_box_bound_nonneg : forall (p : QPoly) (M : Q),
  0 <= M -> 0 <= qp_box_bound p M.
Proof.
  induction p as [|c rest IH]; intros M HM; simpl; [lra |].
  pose proof (Qabs_nonneg c); pose proof (IH M HM); nra.
Qed.

Lemma qp_eval_le_box_bound : forall (p : QPoly) (M x : Q),
  0 <= M -> Qabs x <= M -> Qabs (qp_eval p x) <= qp_box_bound p M.
Proof.
  induction p as [|c rest IH]; intros M x HM Hx; simpl.
  - rewrite Qabs_pos; lra.
  - eapply Qle_trans; [apply Qabs_triangle |].
    rewrite Qabs_Qmult.
    pose proof (IH M x HM Hx) as Hrest.
    pose proof (Qabs_nonneg x); pose proof (Qabs_nonneg (qp_eval rest x)).
    nra.
Qed.

Fixpoint qp_div_diff_bound (p : QPoly) (M : Q) : Q :=
  match p with
  | [] => 0
  | _ :: p' => qp_box_bound p' M + M * qp_div_diff_bound p' M
  end.

Lemma qp_div_diff_bound_nonneg : forall (p : QPoly) (M : Q),
  0 <= M -> 0 <= qp_div_diff_bound p M.
Proof.
  induction p as [|c p' IH]; intros M HM; simpl; [lra |].
  pose proof (qp_box_bound_nonneg p' M HM); pose proof (IH M HM); nra.
Qed.

Lemma qp_div_diff_le_bound : forall (p : QPoly) (M x y : Q),
  0 <= M -> Qabs x <= M -> Qabs y <= M ->
  Qabs (qp_div_diff p x y) <= qp_div_diff_bound p M.
Proof.
  induction p as [|c p' IH]; intros M x y HM Hx Hy; simpl.
  - rewrite Qabs_pos; lra.
  - eapply Qle_trans; [apply Qabs_triangle |].
    rewrite Qabs_Qmult.
    pose proof (qp_eval_le_box_bound p' M x HM Hx).
    pose proof (IH M x y HM Hx Hy).
    pose proof (Qabs_nonneg y); pose proof (Qabs_nonneg (qp_div_diff p' x y)).
    nra.
Qed.

(** Explicit Lipschitz bound |P(x) - P(y)| <= qp_lip_const P M * |x - y| on [-M, M] *)
Definition qp_lip_const (p : QPoly) (M : Q) : Q := 1 + qp_div_diff_bound p M.

Lemma qp_lip_const_pos : forall (p : QPoly) (M : Q),
  0 <= M -> 1 <= qp_lip_const p M.
Proof.
  intros p M HM. unfold qp_lip_const.
  pose proof (qp_div_diff_bound_nonneg p M HM); lra.
Qed.

Lemma qp_eval_lipschitz : forall (p : QPoly) (M x y : Q),
  0 <= M -> Qabs x <= M -> Qabs y <= M ->
  Qabs (qp_eval p x - qp_eval p y) <= qp_lip_const p M * Qabs (x - y).
Proof.
  intros p M x y HM Hx Hy.
  sca_qabs_rw (qp_eval_diff_factor p x y).
  rewrite Qabs_Qmult.
  pose proof (qp_div_diff_le_bound p M x y HM Hx Hy) as Hdd.
  pose proof (Qabs_nonneg (x - y)).
  unfold qp_lip_const. nra.
Qed.

(** Second-order Lipschitz bound on qp_div_diff:
    |Delta_P(x, y) - Delta_P(u, v)| <= qp_slope_lip P M * (|x - u| + |y - v|) *)
Fixpoint qp_slope_lip (p : QPoly) (M : Q) : Q :=
  match p with
  | [] => 0
  | _ :: p' =>
      qp_div_diff_bound p' M + qp_div_diff_bound p' M + M * qp_slope_lip p' M
  end.

Lemma qp_slope_lip_nonneg : forall (p : QPoly) (M : Q),
  0 <= M -> 0 <= qp_slope_lip p M.
Proof.
  induction p as [|c p' IH]; intros M HM; simpl; [lra |].
  pose proof (qp_div_diff_bound_nonneg p' M HM); pose proof (IH M HM); nra.
Qed.

Lemma qp_div_diff_lipschitz : forall (p : QPoly) (M x y u v : Q),
  0 <= M -> Qabs x <= M -> Qabs y <= M -> Qabs u <= M -> Qabs v <= M ->
  Qabs (qp_div_diff p x y - qp_div_diff p u v) <=
  qp_slope_lip p M * (Qabs (x - u) + Qabs (y - v)).
Proof.
  induction p as [|c p' IH]; intros M x y u v HM Hx Hy Hu Hv; simpl.
  - assert (E : (0 - 0 : Q) == 0) by qring; sca_qabs_rw E; rewrite Qabs_pos;
      pose proof (Qabs_nonneg (x - u)); pose proof (Qabs_nonneg (y - v)); nra.
  - assert (E : (qp_eval p' x + y * qp_div_diff p' x y) -
                (qp_eval p' u + v * qp_div_diff p' u v) ==
                (qp_eval p' x - qp_eval p' u) +
                ((y - v) * qp_div_diff p' x y + v * (qp_div_diff p' x y - qp_div_diff p' u v)))
      by qring.
    sca_qabs_rw E.
    pose proof (Qabs_triangle (qp_eval p' x - qp_eval p' u)
      ((y - v) * qp_div_diff p' x y + v * (qp_div_diff p' x y - qp_div_diff p' u v))) as T1.
    pose proof (Qabs_triangle ((y - v) * qp_div_diff p' x y)
      (v * (qp_div_diff p' x y - qp_div_diff p' u v))) as T2.
    rewrite !Qabs_Qmult in T2.
    assert (Hev : Qabs (qp_eval p' x - qp_eval p' u) <= qp_div_diff_bound p' M * Qabs (x - u)).
    { sca_qabs_rw (qp_eval_diff_factor p' x u); rewrite Qabs_Qmult.
      pose proof (qp_div_diff_le_bound p' M x u HM Hx Hu);
      pose proof (Qabs_nonneg (x - u)); nra. }
    pose proof (qp_div_diff_le_bound p' M x y HM Hx Hy) as Hdd.
    pose proof (IH M x y u v HM Hx Hy Hu Hv) as Hih.
    pose proof (qp_div_diff_bound_nonneg p' M HM).
    pose proof (qp_slope_lip_nonneg p' M HM).
    pose proof (Qabs_nonneg (x - u)); pose proof (Qabs_nonneg (y - v)).
    pose proof (Qabs_nonneg v); pose proof (Qabs_nonneg (qp_div_diff p' x y - qp_div_diff p' u v)).
    nra.
Qed.

(** Consequence around any anchor x0 in [-M, M]:
    |Delta_P(x, y) - P'(x0)| <= qp_slope_lip P M * (|x - x0| + |y - x0|) *)
Lemma qp_div_diff_near_deriv : forall (p : QPoly) (M x0 x y : Q),
  0 <= M -> Qabs x0 <= M -> Qabs x <= M -> Qabs y <= M ->
  Qabs (qp_div_diff p x y - qp_eval (qp_deriv p) x0) <=
  qp_slope_lip p M * (Qabs (x - x0) + Qabs (y - x0)).
Proof.
  intros p M x0 x y HM Hx0 Hx Hy.
  assert (E : qp_div_diff p x y - qp_eval (qp_deriv p) x0 ==
              qp_div_diff p x y - qp_div_diff p x0 x0)
    by (rewrite qp_div_diff_diag; qring).
  sca_qabs_rw E.
  exact (qp_div_diff_lipschitz p M x y x0 x0 HM Hx Hy Hx0 Hx0).
Qed.

Definition box_radius (a b : Q) : Q := Qabs a + Qabs b + 1.

Lemma box_radius_pos : forall a b : Q, 1 <= box_radius a b.
Proof. intros a b; unfold box_radius; pose proof (Qabs_nonneg a); pose proof (Qabs_nonneg b); lra. Qed.

Lemma in_interval_abs_le_radius : forall a b x : Q,
  a <= x -> x <= b -> Qabs x <= box_radius a b.
Proof.
  intros a b x Hax Hxb. unfold box_radius.
  apply Qabs_Qle_condition.
  pose proof (Qle_Qabs a); pose proof (Qle_Qabs (- a)); rewrite Qabs_opp in *.
  pose proof (Qle_Qabs b); pose proof (Qle_Qabs (- b)); rewrite Qabs_opp in *.
  lra.
Qed.

(* ---- 1D. General Limit-Free Algebraic Process Theorem (Direction III-A) ---- *)

(** ★ LIMIT-FREE ALGEBRAIC ROOT PREDICATE (generalizing Sqrt2Processes.gives_pos_sqrt2):
    Notice [PC.is_Cauchy R] is NOT assumed — only box containment [a <= R n <= b]
    and vanishing rational residual [|P(R n)| -> 0]! *)
Definition gives_alg_root (p : QPoly) (a b : Q) (R : PC.RealProcess) : Prop :=
  (forall n : nat, a <= R n /\ R n <= b) /\
  (forall eps : Q, 0 < eps ->
    exists N : nat, forall n : nat, (N <= n)%nat -> Qabs (qp_eval p (R n)) < eps).

(** Slope separation on [a, b]: |Delta_P(x, y)| >= m > 0 for all x, y in [a, b] *)
Definition sep_slope (p : QPoly) (a b m : Q) : Prop :=
  0 < m /\
  forall x y : Q, a <= x -> x <= b -> a <= y -> y <= b ->
    m <= Qabs (qp_div_diff p x y).

(** Rational certificate for [sep_slope]: if |P'(a)| > 2 * L2 * (b - a),
    then [sep_slope] holds with explicit modulus |P'(a)| - 2 * L2 * (b - a) > 0! *)
Lemma sep_slope_from_deriv_at_left : forall (p : QPoly) (a b : Q),
  a <= b ->
  2 * qp_slope_lip p (box_radius a b) * (b - a) < Qabs (qp_eval (qp_deriv p) a) ->
  sep_slope p a b (Qabs (qp_eval (qp_deriv p) a) - 2 * qp_slope_lip p (box_radius a b) * (b - a)).
Proof.
  intros p a b Hab Hsep.
  set (M := box_radius a b) in *.
  set (L2 := qp_slope_lip p M) in *.
  split; [lra |].
  intros x y Hax Hxb Hay Hyb.
  assert (HM : 0 <= M) by (unfold M; pose proof (box_radius_pos a b); lra).
  pose proof (in_interval_abs_le_radius a b a (Qle_refl a) Hab) as HaM.
  pose proof (in_interval_abs_le_radius a b x Hax Hxb) as HxM.
  pose proof (in_interval_abs_le_radius a b y Hay Hyb) as HyM.
  pose proof (qp_div_diff_near_deriv p M a x y HM HaM HxM HyM) as Hnear.
  fold L2 in Hnear.
  rewrite (Qabs_pos (x - a)) in Hnear by lra.
  rewrite (Qabs_pos (y - a)) in Hnear by lra.
  assert (Htri : Qabs (qp_eval (qp_deriv p) a) <=
                 Qabs (qp_div_diff p x y - qp_eval (qp_deriv p) a) + Qabs (qp_div_diff p x y)).
  { assert (E : qp_eval (qp_deriv p) a ==
                - (qp_div_diff p x y - qp_eval (qp_deriv p) a) + qp_div_diff p x y) by qring.
    sca_qabs_rw E.
    eapply Qle_trans; [apply Qabs_triangle |].
    rewrite Qabs_opp; lra. }
  pose proof (qp_slope_lip_nonneg p M HM) as HL2_nn; fold L2 in HL2_nn.
  nra.
Qed.

Lemma sep_slope_stability : forall (p : QPoly) (a b m x y : Q),
  sep_slope p a b m ->
  a <= x -> x <= b -> a <= y -> y <= b ->
  m * Qabs (x - y) <= Qabs (qp_eval p x) + Qabs (qp_eval p y).
Proof.
  intros p a b m x y [Hm Hsl] Hax Hxb Hay Hyb.
  pose proof (Hsl x y Hax Hxb Hay Hyb) as Hge.
  assert (Hprod : m * Qabs (x - y) <= Qabs (qp_eval p x - qp_eval p y)).
  { sca_qabs_rw (qp_eval_diff_factor p x y).
    rewrite Qabs_Qmult, Qmult_comm.
    pose proof (Qabs_nonneg (x - y)); nra. }
  assert (Htri : Qabs (qp_eval p x - qp_eval p y) <= Qabs (qp_eval p x) + Qabs (qp_eval p y)).
  { assert (E : qp_eval p x - qp_eval p y == qp_eval p x + - qp_eval p y) by qring.
    sca_qabs_rw E.
    eapply Qle_trans; [apply Qabs_triangle |].
    rewrite Qabs_opp; lra. }
  lra.
Qed.

(** ★★ GENERAL LIMIT-FREE AUTOMATIC CAUCHY THEOREM (III-A):
    On any separated-slope box [a, b], |P(R n)| -> 0 AUTOMATICALLY implies [is_Cauchy R]! *)
Theorem alg_root_auto_Cauchy : forall (p : QPoly) (a b m : Q) (R : PC.RealProcess),
  sep_slope p a b m ->
  gives_alg_root p a b R ->
  PC.is_Cauchy R.
Proof.
  intros p a b m R Hsep [Hbox Hres] eps Heps.
  destruct Hsep as [Hm Hsl].
  assert (Heps' : 0 < m * eps * (1#2)) by nra.
  destruct (Hres (m * eps * (1#2)) Heps') as [N HN].
  exists N. intros k l Hk Hl.
  destruct (Hbox k) as [Hak Hkb]; destruct (Hbox l) as [Hal Hlb].
  pose proof (sep_slope_stability p a b m (R k) (R l) (conj Hm Hsl) Hak Hkb Hal Hlb) as Hstab.
  pose proof (HN k Hk) as Hrk.
  pose proof (HN l Hl) as Hrl.
  pose proof (Qabs_nonneg (R k - R l)).
  nra.
Qed.

(** ★★ GENERAL LIMIT-FREE UNIQUENESS OF PROCESS CLASS (III-A):
    Any two processes in [a, b] whose polynomial residuals tend to 0 are [process_equiv]! *)
Theorem alg_root_unique_class : forall (p : QPoly) (a b m : Q) (R S : PC.RealProcess),
  sep_slope p a b m ->
  gives_alg_root p a b R ->
  gives_alg_root p a b S ->
  PC.process_equiv R S.
Proof.
  intros p a b m R S Hsep [HboxR HresR] [HboxS HresS] eps Heps.
  destruct Hsep as [Hm Hsl].
  assert (Heps' : 0 < m * eps * (1#2)) by nra.
  destruct (HresR (m * eps * (1#2)) Heps') as [NR HNR].
  destruct (HresS (m * eps * (1#2)) Heps') as [NS HNS].
  exists (Nat.max NR NS). intros n Hn.
  destruct (HboxR n) as [Har Hrb]; destruct (HboxS n) as [Has Hsb].
  pose proof (sep_slope_stability p a b m (R n) (S n) (conj Hm Hsl) Har Hrb Has Hsb) as Hstab.
  pose proof (HNR n (ltac:(lia))) as Hrn.
  pose proof (HNS n (ltac:(lia))) as Hsn.
  pose proof (Qabs_nonneg (R n - S n)).
  nra.
Qed.

(** Certified rational bisection process for ANY polynomial P with P(a)*P(b) <= 0 *)
Definition alg_bisect (p : QPoly) (a b : Q) : PC.RealProcess :=
  if Qeq_bool (qp_eval p a) 0 then PC.const_process a
  else if Qeq_bool (qp_eval p b) 0 then PC.const_process b
  else if q_nonpos (qp_eval p a)
  then bisect_seq (qp_eval p) a b
  else bisect_seq (fun x => - qp_eval p x) a b.

Theorem alg_bisect_gives_root : forall (p : QPoly) (a b : Q),
  a <= b ->
  qp_eval p a * qp_eval p b <= 0 ->
  PC.is_Cauchy (alg_bisect p a b) /\
  gives_alg_root p a b (alg_bisect p a b).
Proof.
  intros p a b Hab Hopp.
  set (M := box_radius a b).
  assert (HM : 0 <= M) by (unfold M; pose proof (box_radius_pos a b); lra).
  set (L := qp_lip_const p M).
  assert (HL : 0 < L) by (unfold L; pose proof (qp_lip_const_pos p M HM); lra).
  assert (Hlip : forall x y : Q, a <= x -> x <= b -> a <= y -> y <= b ->
                   Qabs (qp_eval p y - qp_eval p x) <= L * Qabs (y - x)).
  { intros x y Hx1 Hx2 Hy1 Hy2.
    exact (qp_eval_lipschitz p M y x HM
      (in_interval_abs_le_radius a b y Hy1 Hy2)
      (in_interval_abs_le_radius a b x Hx1 Hx2)). }
  unfold alg_bisect.
  destruct (Qeq_bool (qp_eval p a) 0) eqn:Ha0.
  - apply Qeq_bool_iff in Ha0.
    split; [apply PC.const_is_Cauchy | split].
    + intro n; unfold PC.const_process; lra.
    + intros eps Heps; exists 0%nat; intros n _; unfold PC.const_process.
      sca_qabs_rw Ha0; rewrite Qabs_pos; lra.
  - apply Qeq_bool_neq in Ha0.
    destruct (Qeq_bool (qp_eval p b) 0) eqn:Hb0.
    + apply Qeq_bool_iff in Hb0.
      split; [apply PC.const_is_Cauchy | split].
      * intro n; unfold PC.const_process; lra.
      * intros eps Heps; exists 0%nat; intros n _; unfold PC.const_process.
        sca_qabs_rw Hb0; rewrite Qabs_pos; lra.
    + apply Qeq_bool_neq in Hb0.
      destruct (q_nonpos (qp_eval p a)) eqn:Hqa.
      * apply q_nonpos_iff in Hqa.
        assert (Hfa_lt : qp_eval p a < 0) by lra.
        assert (Hfb : 0 <= qp_eval p b)
          by (destruct (Qlt_le_dec (qp_eval p b) 0); [nra | assumption]).
        split.
        -- exact (bisect_seq_is_cauchy (qp_eval p) a b Hab Hqa Hfb).
        -- split.
           ++ intro n. unfold bisect_seq.
              pose proof (bisect_iv_inv (qp_eval p) a b n Hab Hqa Hfb) as Hinv.
              destruct (bisect_iv (qp_eval p) a b n) as [ln rn];
              cbv beta iota zeta in Hinv; cbn [fst]; lra.
           ++ exact (bisect_seq_root_limit (qp_eval p) a b L Hab Hqa Hfb HL Hlip).
      * assert (Hfa_pos : 0 < qp_eval p a).
        { destruct (Qlt_le_dec 0 (qp_eval p a)) as [Hp | Hle]; [exact Hp |].
          apply q_nonpos_iff in Hle; rewrite Hle in Hqa; discriminate. }
        assert (Hfb_neg : qp_eval p b <= 0)
          by (destruct (Qlt_le_dec 0 (qp_eval p b)); [nra | assumption]).
        set (fn := fun x : Q => - qp_eval p x).
        assert (Hfna : fn a <= 0) by (unfold fn; lra).
        assert (Hfnb : 0 <= fn b) by (unfold fn; lra).
        assert (Hlip_n : forall x y : Q, a <= x -> x <= b -> a <= y -> y <= b ->
                           Qabs (fn y - fn x) <= L * Qabs (y - x)).
        { intros x y Hx1 Hx2 Hy1 Hy2. unfold fn.
          assert (E : - qp_eval p y - - qp_eval p x == - (qp_eval p y - qp_eval p x)) by qring.
          sca_qabs_rw E; rewrite Qabs_opp; apply Hlip; assumption. }
        split.
        -- exact (bisect_seq_is_cauchy fn a b Hab Hfna Hfnb).
        -- split.
           ++ intro n. unfold bisect_seq.
              pose proof (bisect_iv_inv fn a b n Hab Hfna Hfnb) as Hinv.
              destruct (bisect_iv fn a b n) as [ln rn];
              cbv beta iota zeta in Hinv; cbn [fst]; lra.
           ++ intros eps Heps.
              destruct (bisect_seq_root_limit fn a b L Hab Hfna Hfnb HL Hlip_n eps Heps) as [N HN].
              exists N. intros n Hn.
              pose proof (HN n Hn) as Hfn. unfold fn in Hfn; rewrite Qabs_opp in Hfn; exact Hfn.
Qed.

(* ---- 1E. Squarefree reduction sf(P) = P / gcd(P, P') in Q[x] ---- *)

Definition qp_is_squarefree (p : QPoly) : Prop :=
  (2 <= qp_len p)%nat /\ qp_len (qp_gcd p (qp_deriv p)) = 1%nat.

Definition qp_squarefree (p : QPoly) : QPoly :=
  qp_qred (qp_div p (qp_gcd p (qp_deriv p))).

Lemma qp_squarefree_bezout : forall p : QPoly,
  qp_is_squarefree p ->
  exists u v : QPoly, qp_eq (qp_add (qp_mul u p) (qp_mul v (qp_deriv p))) [1].
Proof.
  intros p [Hp2 Hg1].
  unfold qp_gcd in Hg1.
  pose proof (fp_egcd_spec Q_field Qeq_dec p (qp_deriv p)) as Heg.
  destruct (fp_egcd Q_field Qeq_dec p (qp_deriv p)) as [[g u] v]; cbn [fst] in Hg1.
  destruct Heg as [Hbez _].
  destruct (fp_len_1_is_const Q_field Qeq_dec g Hg1) as [Hc_nz Hg_c].
  set (ci := / qp_coeff g 0).
  exists (qp_scale ci u), (qp_scale ci v).
  rewrite !qp_scale_eq_mul_const.
  transitivity (qp_mul [ci] (qp_add (qp_mul u p) (qp_mul v (qp_deriv p)))); [qring |].
  rewrite Hbez, Hg_c, qp_mul_const_const.
  intros [|j]; [cbn [qp_coeff fp_coeff nth]; unfold ci, qp_coeff in *; qfld_norm; field; exact Hc_nz | reflexivity].
Qed.

(** Every irreducible polynomial in Q[x] is automatically squarefree! *)
Lemma irreducible_is_squarefree : forall p : QPoly,
  fp_irreducible Q_field Qeq_dec p -> qp_is_squarefree p.
Proof.
  intros p [Hp2 Hirr].
  split; [change (2 <= qp_len p)%nat in Hp2; exact Hp2 |].
  unfold qp_gcd.
  pose proof (fp_egcd_spec Q_field Qeq_dec p (qp_deriv p)) as Heg.
  destruct (fp_egcd Q_field Qeq_dec p (qp_deriv p)) as [[g u] v]; cbn [fst].
  destruct Heg as [_ [[kp Hkp] [[kd Hkd] Hpos]]].
  destruct (Hirr kp g Hkp) as [Hkp1 | Hg1]; [| exact Hg1].
  (* Impossible: if len kp = 1, deg g = deg p > deg p' while g | p' *)
  exfalso.
  destruct (qp_len p) as [|[|dp]] eqn:Hlp; [lia | lia |].
  pose proof (qp_len_deriv p dp Hlp) as Hld.
  destruct (fp_len_1_is_const Q_field Qeq_dec kp Hkp1) as [Hkp_nz Hkp_c].
  destruct (qp_len g) as [|dg] eqn:Hlg.
  - pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec g) Hlg) as Hg0.
    assert (Hp0 : qp_eq p []) by (rewrite Hkp, Hg0; qring).
    pose proof (proj2 (fp_len_zero_iff Q_field Qeq_dec p) Hp0); lia.
  - pose proof (fp_len_mul_nonzero Q_field Qeq_dec kp g 0 dg Hkp1 Hlg) as Hmul_p.
    rewrite <- (fp_len_compat Q_field Qeq_dec _ _ Hkp) in Hmul_p.
    assert (Hdg : dg = S dp) by lia.
    destruct (qp_len kd) as [|dkd] eqn:Hlkd.
    + pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec kd) Hlkd) as Hkd0.
      assert (Hd0 : qp_eq (qp_deriv p) []) by (rewrite Hkd, Hkd0; qring).
      pose proof (proj2 (fp_len_zero_iff Q_field Qeq_dec (qp_deriv p)) Hd0); lia.
    + pose proof (fp_len_mul_nonzero Q_field Qeq_dec kd g dkd dg Hlkd Hlg) as Hmul_d.
      rewrite <- (fp_len_compat Q_field Qeq_dec _ _ Hkd) in Hmul_d.
      lia.
Qed.

(** Squarefree Bezout separation: at any Cauchy-real root R of a squarefree P,
    |P'(R n)| is uniformly bounded away from 0 for all sufficiently large n! *)
Theorem squarefree_root_deriv_separated : forall (p : QPoly) (a b : Q) (R : PC.RealProcess),
  qp_is_squarefree p ->
  gives_alg_root p a b R ->
  exists (eta : Q) (N : nat),
    0 < eta /\ forall n : nat, (N <= n)%nat -> eta <= Qabs (qp_eval (qp_deriv p) (R n)).
Proof.
  intros p a b R Hsf [Hbox Hres].
  destruct (qp_squarefree_bezout p Hsf) as [u [v Hbez]].
  set (M := box_radius a b).
  assert (HM : 0 <= M) by (unfold M; pose proof (box_radius_pos a b); lra).
  set (MU := 1 + qp_box_bound u M).
  set (MV := 1 + qp_box_bound v M).
  assert (HMU : 1 <= MU) by (unfold MU; pose proof (qp_box_bound_nonneg u M HM); lra).
  assert (HMV : 1 <= MV) by (unfold MV; pose proof (qp_box_bound_nonneg v M HM); lra).
  destruct (Hres ((1#2) / MU) ltac:(apply Qlt_shift_div_l; lra)) as [N HN].
  exists ((1#2) / MV), N. split; [apply Qlt_shift_div_l; lra |].
  intros n Hn.
  destruct (Hbox n) as [Han Hnb].
  pose proof (in_interval_abs_le_radius a b (R n) Han Hnb) as HrnM.
  pose proof (qp_eval_compat _ _ (R n) (R n) Hbez (Qeq_refl _)) as Hev1.
  rewrite qp_eval_add, !qp_eval_mul in Hev1.
  cbn [qp_eval] in Hev1.
  assert (H1 : 1 <= Qabs (qp_eval u (R n) * qp_eval p (R n) +
                          qp_eval v (R n) * qp_eval (qp_deriv p) (R n))).
  { sca_qabs_rw Hev1; rewrite Qabs_pos; lra. }
  pose proof (Qabs_triangle (qp_eval u (R n) * qp_eval p (R n))
                            (qp_eval v (R n) * qp_eval (qp_deriv p) (R n))) as Htri.
  rewrite !Qabs_Qmult in Htri.
  pose proof (qp_eval_le_box_bound u M (R n) HM HrnM) as Hu_bd.
  pose proof (qp_eval_le_box_bound v M (R n) HM HrnM) as Hv_bd.
  pose proof (HN n Hn) as Hp_sm.
  assert (Hu_prod : Qabs (qp_eval u (R n)) * Qabs (qp_eval p (R n)) <= 1#2).
  { assert (Hlt_div : MU * Qabs (qp_eval p (R n)) < 1#2).
    { apply (qdiv_lt_mul (Qabs (qp_eval p (R n))) (1#2) MU); lra. }
    pose proof (Qabs_nonneg (qp_eval p (R n))); unfold MU in *; nra. }
  assert (Hv_prod : (1#2) <= MV * Qabs (qp_eval (qp_deriv p) (R n))).
  { pose proof (Qabs_nonneg (qp_eval (qp_deriv p) (R n))); unfold MV in *; nra. }
  apply Qle_shift_div_r; [lra |].
  rewrite Qmult_comm; exact Hv_prod.
Qed.

(* Euclid's Lemma & cancellation in Q[x] for squarefree reduction *)

Lemma qp_mul_cancel_r : forall a b g : QPoly,
  (1 <= qp_len g)%nat -> qp_eq (qp_mul a g) (qp_mul b g) -> qp_eq a b.
Proof.
  intros a b g Hg Hab.
  destruct (qp_len g) as [|dg] eqn:Hlg; [lia |].
  assert (Hsub0 : qp_eq (qp_mul (qp_sub a b) g) [])
    by (transitivity (qp_sub (qp_mul a g) (qp_mul b g)); [qring | rewrite Hab; qring]).
  destruct (qp_len (qp_sub a b)) as [|ds] eqn:Hls.
  - pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec (qp_sub a b)) Hls) as Hs0.
    transitivity (qp_add (qp_sub a b) b); [qring |].
    rewrite Hs0; qring.
  - exfalso.
    pose proof (fp_len_mul_nonzero Q_field Qeq_dec (qp_sub a b) g ds dg Hls Hlg) as Hlm.
    change (qp_len (qp_mul (qp_sub a b) g) = S (ds + dg)) in Hlm.
    rewrite (fp_len_compat Q_field Qeq_dec _ [] Hsub0) in Hlm.
    unfold fp_len in Hlm; simpl in Hlm; lia.
Qed.

Lemma qp_coprime_bezout : forall a b : QPoly,
  qp_len (qp_gcd a b) = 1%nat ->
  exists u v : QPoly, qp_eq (qp_add (qp_mul u a) (qp_mul v b)) [1].
Proof.
  intros a b Hg1. unfold qp_gcd in Hg1.
  pose proof (fp_egcd_spec Q_field Qeq_dec a b) as Heg.
  destruct (fp_egcd Q_field Qeq_dec a b) as [[g u] v]; cbn [fst] in Hg1.
  destruct Heg as [Hbez _].
  destruct (fp_len_1_is_const Q_field Qeq_dec g Hg1) as [Hc_nz Hg_c].
  set (ci := / qp_coeff g 0).
  exists (qp_scale ci u), (qp_scale ci v).
  rewrite !qp_scale_eq_mul_const.
  transitivity (qp_mul [ci] (qp_add (qp_mul u a) (qp_mul v b))); [qring |].
  rewrite Hbez, Hg_c, qp_mul_const_const.
  intros [|j]; [cbn [qp_coeff fp_coeff nth]; unfold ci, qp_coeff in *; qfld_norm; field; exact Hc_nz | reflexivity].
Qed.

Lemma qp_bezout_coprime : forall a b u v : QPoly,
  qp_eq (qp_add (qp_mul u a) (qp_mul v b)) [1] ->
  qp_len (qp_gcd a b) = 1%nat.
Proof.
  intros a b u v Hbez. unfold qp_gcd.
  pose proof (fp_egcd_spec Q_field Qeq_dec a b) as Heg.
  destruct (fp_egcd Q_field Qeq_dec a b) as [[g u0] v0]; cbn [fst].
  destruct Heg as [_ [[ka Hka] [[kb Hkb] _]]].
  assert (Hg1 : qp_divides g [1]).
  { exists (qp_add (qp_mul u ka) (qp_mul v kb)).
    rewrite <- Hbez, Hka, Hkb; qring. }
  destruct Hg1 as [k Hk].
  destruct (qp_len g) as [|dg] eqn:Hlg.
  - pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec g) Hlg) as Hg0.
    assert (H10 : qp_eq [1] []) by (rewrite Hk, Hg0; qring).
    exfalso; pose proof (H10 0%nat) as Hc; simpl in Hc; lra.
  - destruct (qp_len k) as [|dk] eqn:Hlk.
    + pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec k) Hlk) as Hk0.
      assert (H10 : qp_eq [1] []) by (rewrite Hk, Hk0; qring).
      exfalso; pose proof (H10 0%nat) as Hc; simpl in Hc; lra.
    + pose proof (fp_len_mul_nonzero Q_field Qeq_dec k g dk dg Hlk Hlg) as Hlm.
      rewrite <- (fp_len_compat Q_field Qeq_dec _ _ Hk) in Hlm.
      assert (Hl1 : qp_len [1] = 1%nat).
      { unfold fp_len; simpl.
        destruct (Qeq_dec 1 0) as [H10 | _]; [lra | reflexivity]. }
      rewrite Hl1 in Hlm; lia.
Qed.

Lemma qp_gauss : forall q a b : QPoly,
  qp_len (qp_gcd q a) = 1%nat ->
  qp_divides q (qp_mul a b) ->
  qp_divides q b.
Proof.
  intros q a b Hcop [k Hk].
  destruct (qp_coprime_bezout q a Hcop) as [u [v Hbez]].
  exists (qp_add (qp_mul u b) (qp_mul v k)).
  transitivity (qp_mul [1] b); [qring |].
  rewrite <- Hbez.
  transitivity (qp_add (qp_mul (qp_mul u b) q) (qp_mul v (qp_mul a b))); [qring |].
  rewrite Hk; qring.
Qed.

Lemma qp_div_exact_of_divides : forall f g : QPoly,
  (1 <= qp_len g)%nat -> qp_divides g f ->
  qp_eq f (qp_mul (qp_div f g) g) /\ qp_eq (qp_rem f g) [].
Proof.
  intros f g Hg [k Hk].
  pose proof (fp_divmod_spec Q_field Qeq_dec f g Hg) as Hdm.
  unfold qp_div, fp_rem.
  destruct (fp_divmod Q_field Qeq_dec f g) as [q r]; cbn [fst snd] in *.
  destruct Hdm as [Hqr Hlenr].
  assert (Hr0 : qp_eq r []).
  { assert (Hrmul : qp_eq r (qp_mul (qp_sub k q) g))
      by (transitivity (qp_sub f (qp_mul q g)); [rewrite Hqr; qring | rewrite Hk; qring]).
    destruct (qp_len (qp_sub k q)) as [|ds] eqn:Hls.
    - pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec (qp_sub k q)) Hls) as Hs0.
      rewrite Hrmul, Hs0; qring.
    - exfalso. destruct (qp_len g) as [|dg] eqn:Hlg; [lia |].
      pose proof (fp_len_mul_nonzero Q_field Qeq_dec (qp_sub k q) g ds dg Hls Hlg) as Hlm.
      change (qp_len (qp_mul (qp_sub k q) g) = S (ds + dg)) in Hlm.
      rewrite <- (fp_len_compat Q_field Qeq_dec _ _ Hrmul) in Hlm; lia. }
  split; [rewrite Hqr, Hr0; qring | exact Hr0].
Qed.

Lemma qp_divides_len_le : forall g f : QPoly,
  (1 <= qp_len f)%nat -> qp_divides g f -> (qp_len g <= qp_len f)%nat.
Proof.
  intros g f Hf [k Hk].
  destruct (qp_len g) as [|dg] eqn:Hlg; [lia |].
  destruct (qp_len k) as [|dk] eqn:Hlk.
  - pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec k) Hlk) as Hk0.
    assert (Hf0 : qp_eq f []) by (rewrite Hk, Hk0; qring).
    pose proof (proj2 (fp_len_zero_iff Q_field Qeq_dec f) Hf0); lia.
  - pose proof (fp_len_mul_nonzero Q_field Qeq_dec k g dk dg Hlk Hlg) as Hlm.
    rewrite <- (fp_len_compat Q_field Qeq_dec _ _ Hk) in Hlm; lia.
Qed.

Fixpoint qp_pow (q : QPoly) (k : nat) : QPoly :=
  match k with
  | 0%nat => [1]
  | S k' => qp_mul q (qp_pow q k')
  end.

#[local] Instance qp_pow_proper : Proper (qp_eq ==> eq ==> qp_eq) qp_pow.
Proof.
  intros p q Hpq k _ <-.
  induction k as [|k' IH]; simpl; [reflexivity | rewrite IH, Hpq; reflexivity].
Qed.

Lemma qp_deriv_pow : forall (q : QPoly) (k : nat),
  (1 <= k)%nat ->
  qp_eq (qp_deriv (qp_pow q k))
        (qp_mul [inject_Z (Z.of_nat k)] (qp_mul (qp_pow q (k - 1)%nat) (qp_deriv q))).
Proof.
  intros q k Hk.
  induction k as [|k' IH]; [lia |].
  destruct k' as [|k''].
  - replace (Z.of_nat 1) with 1%Z by lia.
    replace (1 - 1)%nat with 0%nat by lia.
    cbn [qp_pow]. rewrite qp_deriv_mul.
    assert (Hd1 : qp_eq (qp_deriv [1]) []) by (intros [|i]; reflexivity).
    rewrite Hd1; change (inject_Z 1) with 1; qring.
  - assert (Hk' : (1 <= S k'')%nat) by lia.
    cbn [qp_pow]. rewrite qp_deriv_mul, (IH Hk').
    replace (S (S k'') - 1)%nat with (S k'') by lia.
    replace (S k'' - 1)%nat with k'' by lia.
    cbn [qp_pow].
    replace (Z.of_nat (S (S k''))) with (1 + Z.of_nat (S k''))%Z by lia.
    rewrite inject_Z_plus; change (inject_Z 1) with 1.
    assert (Hadd1 : qp_eq [1 + inject_Z (Z.of_nat (S k''))]
                          (qp_add [1] [inject_Z (Z.of_nat (S k''))])).
    { intros [|[|j]]; [unfold qp_eq, fp_eq, qp_add, fp_coeff; simpl; lra | reflexivity | reflexivity]. }
    rewrite Hadd1. qring.
Qed.

(** Every polynomial h with deg h >= 1 has a squarefree nonconstant divisor q0 | h! *)
Lemma exists_squarefree_divisor : forall (n : nat) (h : QPoly),
  (qp_len h <= n)%nat -> (2 <= qp_len h)%nat ->
  exists q0 : QPoly, (2 <= qp_len q0)%nat /\ qp_is_squarefree q0 /\ qp_divides q0 h.
Proof.
  induction n as [|n' IH]; intros h Hle H2; [lia |].
  destruct (Nat.eq_dec (qp_len (qp_gcd h (qp_deriv h))) 1) as [Hg1 | Hgnz].
  - exists h. repeat split; [exact H2 | exact H2 | exact Hg1 | exists [1]; qring].
  - set (g := qp_gcd h (qp_deriv h)).
    pose proof (fp_egcd_spec Q_field Qeq_dec h (qp_deriv h)) as Heg.
    unfold g, qp_gcd in *; destruct (fp_egcd Q_field Qeq_dec h (qp_deriv h)) as [[g0 u] v]; cbn [fst] in *.
    destruct Heg as [_ [Hgh [Hgd Hpos]]].
    assert (Hg_ge1 : (1 <= qp_len g0)%nat) by (apply Hpos; left; lia).
    assert (Hg_ge2 : (2 <= qp_len g0)%nat) by lia.
    destruct (qp_len h) as [|[|dh]] eqn:Hlh; [lia | lia |].
    pose proof (qp_len_deriv h dh Hlh) as Hld.
    assert (Hlen_g : (qp_len g0 <= S dh)%nat)
      by (rewrite <- Hld; apply qp_divides_len_le; [lia | exact Hgd]).
    destruct (IH g0 (ltac:(lia)) Hg_ge2) as [q0 [Hq2 [Hsf Hdiv]]].
    exists q0. split; [exact Hq2 | split; [exact Hsf |]].
    destruct Hdiv as [k1 Hk1]; destruct Hgh as [k2 Hk2].
    exists (qp_mul k2 k1); rewrite Hk2, Hk1; qring.
Qed.

(** Exact coprime power extraction: given q0 with deg q0 >= 1 and any nonzero g,
    there is a divisor q1 | q0 with deg q1 >= 1, qp_is_squarefree q1, and g = q1^k * g_star
    with gcd(q1, g_star) = 1! *)
Lemma extract_coprime_power : forall (m : nat) (q0 g : QPoly),
  (qp_len q0 + qp_len g <= m)%nat ->
  qp_is_squarefree q0 ->
  (1 <= qp_len g)%nat ->
  qp_divides q0 g ->
  exists (q1 g_star : QPoly) (k : nat),
    qp_is_squarefree q1 /\
    qp_divides q1 q0 /\
    (1 <= k)%nat /\
    qp_eq g (qp_mul (qp_pow q1 k) g_star) /\
    qp_len (qp_gcd q1 g_star) = 1%nat.
Proof.
  induction m as [|m' IH]; intros q0 g Hsum Hsf Hg1 [g0 Hg0]; [lia |].
  assert (Hq2 : (2 <= qp_len q0)%nat) by exact (proj1 Hsf).
  assert (Hg0_pos : (1 <= qp_len g0)%nat).
  { destruct (qp_len g0) as [|dg0] eqn:Hlg0; [| lia].
    pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec g0) Hlg0) as Hg0_0.
    assert (Hg_z : qp_eq g []) by (rewrite Hg0, Hg0_0; qring).
    pose proof (proj2 (fp_len_zero_iff Q_field Qeq_dec g) Hg_z); lia. }
  assert (Hlen_g0 : (qp_len g0 < qp_len g)%nat).
  { destruct (qp_len g0) as [|dg0] eqn:Hlg0; [lia |].
    destruct (qp_len q0) as [|dq0] eqn:Hlq0; [lia |].
    pose proof (fp_len_mul_nonzero Q_field Qeq_dec g0 q0 dg0 dq0 Hlg0 Hlq0) as Hlm.
    rewrite <- (fp_len_compat Q_field Qeq_dec _ _ Hg0) in Hlm; lia. }
  set (r := qp_gcd q0 g0).
  destruct (Nat.eq_dec (qp_len r) 1) as [Hr1 | Hr_gt1].
  - exists q0, g0, 1%nat.
    repeat split; [exact (proj1 Hsf) | exact (proj2 Hsf) | exists [1]; qring | lia | | exact Hr1].
    cbn [qp_pow]; rewrite Hg0; qring.
  - (* deg r >= 1 and r | q0, r | g0 *)
    unfold r, qp_gcd in Hr_gt1; pose proof (fp_egcd_spec Q_field Qeq_dec q0 g0) as Heg.
    destruct (fp_egcd Q_field Qeq_dec q0 g0) as [[r0 u] v]; cbn [fst] in *.
    destruct Heg as [_ [Hr_q0 [Hr_g0 Hr_pos]]].
    assert (Hr_ge1 : (1 <= qp_len r0)%nat) by (apply Hr_pos; left; lia).
    assert (Hr_ge2 : (2 <= qp_len r0)%nat) by lia.
    (* Since q0 is squarefree and r0 | q0, r0 is ALSO squarefree! *)
    assert (Hr_sf : qp_is_squarefree r0).
    { split; [exact Hr_ge2 |].
      destruct Hr_q0 as [kq Hkq].
      destruct (qp_squarefree_bezout q0 Hsf) as [uq [vq Hbezq]].
      apply (qp_bezout_coprime r0 (qp_deriv r0)
               (qp_add (qp_mul uq kq) (qp_mul vq (qp_deriv kq)))
               (qp_mul vq kq)).
      rewrite Hkq, qp_deriv_mul in Hbezq.
      transitivity (qp_add (qp_mul uq (qp_mul kq r0))
                           (qp_mul vq (qp_add (qp_mul (qp_deriv kq) r0) (qp_mul kq (qp_deriv r0)))));
        [qring | exact Hbezq]. }
    assert (Hr_le_q0 : (qp_len r0 <= qp_len q0)%nat)
      by (apply qp_divides_len_le; [lia | exact Hr_q0]).
    destruct (IH r0 g0 (ltac:(lia)) Hr_sf Hg0_pos Hr_g0)
      as [q1 [g_star [k [Hq1_sf [Hq1_r0 [Hk1 [Hg0_eq Hcop]]]]]]].
    assert (Hq1_q0 : qp_divides q1 q0).
    { destruct Hq1_r0 as [c1 Hc1]; destruct Hr_q0 as [c2 Hc2].
      exists (qp_mul c2 c1); rewrite Hc2, Hc1; qring. }
    destruct (Hq1_q0) as [cq Hcq].
    assert (Hcop_cq : qp_len (qp_gcd q1 cq) = 1%nat).
    { destruct (qp_squarefree_bezout q0 Hsf) as [uq [vq Hbezq]].
      rewrite Hcq, qp_deriv_mul in Hbezq.
      apply (qp_bezout_coprime q1 cq
               (qp_add (qp_mul uq cq) (qp_mul vq (qp_deriv cq)))
               (qp_mul vq (qp_deriv q1))).
      transitivity (qp_add (qp_mul uq (qp_mul cq q1))
                           (qp_mul vq (qp_add (qp_mul (qp_deriv cq) q1) (qp_mul cq (qp_deriv q1)))));
        [qring | exact Hbezq]. }
    exists q1, (qp_mul g_star cq), (S k).
    repeat split; [exact (proj1 Hq1_sf) | exact (proj2 Hq1_sf) | exists cq; exact Hcq | lia | |].
    + cbn [qp_pow]. rewrite Hg0, Hg0_eq, Hcq; qring.
    + destruct (qp_coprime_bezout q1 g_star Hcop) as [u1 [v1 Hb1]].
      destruct (qp_coprime_bezout q1 cq Hcop_cq) as [u2 [v2 Hb2]].
      apply (qp_bezout_coprime q1 (qp_mul g_star cq)
               (qp_add (qp_mul u1 (qp_add (qp_mul u2 q1) (qp_mul v2 cq)))
                       (qp_mul (qp_mul v1 g_star) u2))
               (qp_mul v1 v2)).
      transitivity (qp_mul (qp_add (qp_mul u1 q1) (qp_mul v1 g_star))
                           (qp_add (qp_mul u2 q1) (qp_mul v2 cq))); [qring |].
      rewrite Hb1, Hb2; qring.
Qed.

(** ★★ SQUAREFREE REDUCTION THEOREM:
    For EVERY nonconstant polynomial P in Q[x] (2 <= qp_len P),
    sf(P) := P / gcd(P, P') is squarefree (deg >= 1, gcd(sf, sf') = 1)
    AND has the EXACT SAME roots as P! *)
Theorem qp_squarefree_is_squarefree : forall p : QPoly,
  (2 <= qp_len p)%nat ->
  qp_is_squarefree (qp_squarefree p) /\
  (forall x : Q, qp_eval p x == 0 <-> qp_eval (qp_squarefree p) x == 0).
Proof.
  intros p Hp2.
  unfold qp_squarefree.
  pose proof (fp_egcd_spec Q_field Qeq_dec p (qp_deriv p)) as Heg.
  unfold qp_gcd.
  destruct (fp_egcd Q_field Qeq_dec p (qp_deriv p)) as [[g u0] v0]; cbn [fst].
  destruct Heg as [Hbez [[s0 Hs0] [[d0 Hd0] Hg_pos_imp]]].
  qp_norm_hyps.
  assert (Hg1 : (1 <= qp_len g)%nat) by (apply Hg_pos_imp; left; lia).
  destruct (qp_div_exact_of_divides p g Hg1 (ex_intro _ s0 Hs0)) as [Hp_sg _].
  set (s := qp_div p g) in *.
  assert (Hs_eq_s0 : qp_eq s s0) by (apply qp_mul_cancel_r with g; [exact Hg1 | rewrite <- Hp_sg; exact Hs0]).
  (* First show u*s + v*d0 == [1] (scaled Bezout!) *)
  assert (Hcop_sd : qp_eq (qp_add (qp_mul u0 s) (qp_mul v0 d0)) [1]).
  { apply qp_mul_cancel_r with g; [exact Hg1 |].
    transitivity (qp_add (qp_mul u0 (qp_mul s g)) (qp_mul v0 (qp_mul d0 g))); [qring |].
    rewrite <- Hp_sg, <- Hd0, Hbez; qring. }
  (* 2 <= qp_len s because deg g <= deg p' = deg p - 1 < deg p *)
  assert (Hs2 : (2 <= qp_len s)%nat).
  { destruct (qp_len p) as [|[|dp]] eqn:Hlp; [lia | lia |].
    pose proof (qp_len_deriv p dp Hlp) as Hld.
    assert (Hg_le : (qp_len g <= S dp)%nat)
      by (rewrite <- Hld; apply qp_divides_len_le; [lia | exists d0; exact Hd0]).
    destruct (qp_len s) as [|ds] eqn:Hls.
    - pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec s) Hls) as Hs_z.
      assert (Hp_z : qp_eq p []) by (rewrite Hp_sg, Hs_z; qring).
      pose proof (proj2 (fp_len_zero_iff Q_field Qeq_dec p) Hp_z); lia.
    - destruct (qp_len g) as [|dg] eqn:Hlg; [lia |].
      pose proof (fp_len_mul_nonzero Q_field Qeq_dec s g ds dg Hls Hlg) as Hlm.
      change (qp_len (qp_mul s g) = S (ds + dg)) in Hlm.
      rewrite <- (fp_len_compat Q_field Qeq_dec _ _ Hp_sg) in Hlm; lia. }
  (* Key relation: (d0 - s') * g == s * g' *)
  assert (Hrel_dg : qp_eq (qp_mul (qp_sub d0 (qp_deriv s)) g) (qp_mul s (qp_deriv g))).
  { assert (Hp' : qp_eq (qp_mul d0 g) (qp_add (qp_mul (qp_deriv s) g) (qp_mul s (qp_deriv g))))
      by (rewrite <- Hd0, Hp_sg, qp_deriv_mul; reflexivity).
    transitivity (qp_sub (qp_mul d0 g) (qp_mul (qp_deriv s) g)); [qring | rewrite Hp'; qring]. }
  (* Show gcd(s, s') has length 1 *)
  assert (Hsf_s : qp_is_squarefree s).
  { split; [exact Hs2 |].
    set (h := qp_gcd s (qp_deriv s)).
    pose proof (fp_egcd_spec Q_field Qeq_dec s (qp_deriv s)) as Hegh.
    unfold h, qp_gcd in *; destruct (fp_egcd Q_field Qeq_dec s (qp_deriv s)) as [[h0 uh] vh]; cbn [fst] in *.
    destruct Hegh as [_ [Hh_s [Hh_ds Hh_pos]]].
    assert (Hh1 : (1 <= qp_len h0)%nat) by (apply Hh_pos; left; lia).
    destruct (Nat.eq_dec (qp_len h0) 1) as [Heq1 | Hgt1]; [exact Heq1 |].
    exfalso.
    destruct (exists_squarefree_divisor (qp_len h0) h0 (Nat.le_refl _) (ltac:(lia)))
      as [q0 [Hq0_2 [Hq0_sf Hq0_h]]].
    assert (Hq0_s : qp_divides q0 s)
      by (destruct Hq0_h as [c1 H1]; destruct Hh_s as [c2 H2]; exists (qp_mul c2 c1); rewrite H2, H1; qring).
    assert (Hq0_ds : qp_divides q0 (qp_deriv s))
      by (destruct Hq0_h as [c1 H1]; destruct Hh_ds as [c2 H2]; exists (qp_mul c2 c1); rewrite H2, H1; qring).
    assert (Hq0_cop_dms : qp_len (qp_gcd q0 (qp_sub d0 (qp_deriv s))) = 1%nat).
    { destruct Hq0_s as [cs Hcs]; destruct Hq0_ds as [cds Hcds].
      qp_norm_hyps.
      apply (qp_bezout_coprime q0 (qp_sub d0 (qp_deriv s))
               (qp_add (qp_mul u0 cs) (qp_mul v0 cds)) v0).
      transitivity (qp_add (qp_mul u0 (qp_mul cs q0))
                           (qp_add (qp_mul v0 (qp_mul cds q0))
                                   (qp_mul v0 (qp_sub d0 (qp_deriv s))))); [qring |].
      rewrite <- Hcs, <- Hcds.
      transitivity (qp_add (qp_mul u0 s) (qp_mul v0 d0)); [qring | exact Hcop_sd]. }
    assert (Hq0_div_g : qp_divides q0 g).
    { apply (qp_gauss q0 (qp_sub d0 (qp_deriv s)) g Hq0_cop_dms).
      destruct Hq0_s as [cs Hcs].
      exists (qp_mul cs (qp_deriv g)).
      rewrite Hrel_dg, Hcs; qring. }
    destruct (extract_coprime_power (qp_len q0 + qp_len g) q0 g (Nat.le_refl _) Hq0_sf Hg1 Hq0_div_g)
      as [q1 [g_star [k [Hq1_sf [Hq1_q0 [Hk1 [Hg_eq Hcop_gs]]]]]]].
    (* Since q1 | q0 | h0, q1 | s and q1 | s', and since q1 is squarefree, q1^2 | s! *)
    assert (Hq1_s : qp_divides q1 s)
      by (destruct Hq1_q0 as [c1 H1]; destruct Hq0_s as [c2 H2]; exists (qp_mul c2 c1); rewrite H2, H1; qring).
    assert (Hq1_ds : qp_divides q1 (qp_deriv s))
      by (destruct Hq1_q0 as [c1 H1]; destruct Hq0_ds as [c2 H2]; exists (qp_mul c2 c1); rewrite H2, H1; qring).
    destruct Hq1_s as [s_star Hs_star].
    assert (Hq1_sstar : qp_divides q1 s_star).
    { destruct Hq1_ds as [cds Hcds].
      rewrite Hs_star, qp_deriv_mul in Hcds.
      assert (Hq1_div_term : qp_divides q1 (qp_mul s_star (qp_deriv q1))).
      { qp_norm_hyps; exists (qp_sub cds (qp_deriv s_star)).
        transitivity (qp_sub (qp_mul cds q1) (qp_mul (qp_deriv s_star) q1));
          [rewrite <- Hcds; qring | qring]. }
      assert (Hcop_q1_dq1 : qp_len (qp_gcd q1 (qp_deriv q1)) = 1%nat) by exact (proj2 Hq1_sf).
      apply (qp_gauss q1 (qp_deriv q1) s_star Hcop_q1_dq1).
      destruct Hq1_div_term as [kt Hkt]; exists kt;
        transitivity (qp_mul s_star (qp_deriv q1)); [qring | exact Hkt]. }
    destruct Hq1_sstar as [s2 Hs2_eq].
    (* Substitute g = q1^k * g_star and s = s2 * q1 * q1 into (d0 - s') * g == s * g' *)
    assert (Hg'_eq : qp_eq (qp_deriv g)
      (qp_mul (qp_pow q1 (k - 1)%nat)
              (qp_add (qp_mul [inject_Z (Z.of_nat k)] (qp_mul (qp_deriv q1) g_star))
                      (qp_mul q1 (qp_deriv g_star))))).
    { rewrite Hg_eq, qp_deriv_mul, (qp_deriv_pow q1 k Hk1).
      assert (Hpow_split : qp_eq (qp_pow q1 k) (qp_mul q1 (qp_pow q1 (k - 1)%nat))).
      { destruct k as [|k']; [lia | simpl; replace (k' - 0)%nat with k' by lia; reflexivity]. }
      rewrite Hpow_split; qring. }
    assert (Hpow_split : qp_eq (qp_pow q1 k) (qp_mul q1 (qp_pow q1 (k - 1)%nat))).
    { destruct k as [|k']; [lia | simpl; replace (k' - 0)%nat with k' by lia; reflexivity]. }
    assert (Hpow_pos : (1 <= qp_len (qp_pow q1 k))%nat).
    { assert (Hgen : forall m0 : nat, (1 <= qp_len (qp_pow q1 m0))%nat).
      { destruct Hq1_sf as [Hq2_q1 _].
        induction m0 as [|k' IHk']; cbn [qp_pow];
          [unfold fp_len; simpl; destruct (Qeq_dec 1 0); [lra | lia] |].
        destruct (qp_len q1) as [|dq1] eqn:H1; [lia |].
        destruct (qp_len (qp_pow q1 k')) as [|dpk] eqn:H2; [lia |].
        pose proof (fp_len_mul_nonzero Q_field Qeq_dec q1 (qp_pow q1 k') dq1 dpk H1 H2) as Hlm.
        change (qp_len (qp_mul q1 (qp_pow q1 k')) = S (dq1 + dpk)) in Hlm; lia. }
      exact (Hgen k). }
    assert (Hcan : qp_eq (qp_mul (qp_sub d0 (qp_deriv s)) g_star)
      (qp_mul q1 (qp_mul s2 (qp_add (qp_mul [inject_Z (Z.of_nat k)] (qp_mul (qp_deriv q1) g_star))
                                    (qp_mul q1 (qp_deriv g_star)))))).
    { apply qp_mul_cancel_r with (qp_pow q1 k); [exact Hpow_pos |].
      transitivity (qp_mul (qp_sub d0 (qp_deriv s)) (qp_mul (qp_pow q1 k) g_star)); [qring |].
      rewrite <- Hg_eq, Hrel_dg, Hs_star, Hs2_eq, Hg'_eq.
      rewrite Hpow_split. qring. }
    (* Hence q1 divides (d0 - s') * g_star, while gcd(q1, d0 - s') = 1 and gcd(q1, g_star) = 1! *)
    assert (Hq1_cop_dms : qp_len (qp_gcd q1 (qp_sub d0 (qp_deriv s))) = 1%nat).
    { destruct (qp_coprime_bezout q0 (qp_sub d0 (qp_deriv s)) Hq0_cop_dms) as [uq [vq Hbq]].
      destruct Hq1_q0 as [cq Hcq]; rewrite Hcq in Hbq.
      apply (qp_bezout_coprime q1 (qp_sub d0 (qp_deriv s)) (qp_mul uq cq) vq).
      transitivity (qp_add (qp_mul uq (qp_mul cq q1)) (qp_mul vq (qp_sub d0 (qp_deriv s))));
        [qring | exact Hbq]. }
    assert (Hq1_div_gs : qp_divides q1 g_star).
    { apply (qp_gauss q1 (qp_sub d0 (qp_deriv s)) g_star Hq1_cop_dms).
      exists (qp_mul s2 (qp_add (qp_mul [inject_Z (Z.of_nat k)] (qp_mul (qp_deriv q1) g_star))
                                (qp_mul q1 (qp_deriv g_star)))).
      rewrite Hcan. qring. }
    destruct Hq1_div_gs as [kgs Hkgs].
    destruct (qp_coprime_bezout q1 g_star Hcop_gs) as [u1 [v1 Hb1]].
    rewrite Hkgs in Hb1.
    assert (Hq1_1 : qp_divides q1 [1])
      by (exists (qp_add u1 (qp_mul v1 kgs)); rewrite <- Hb1; qring).
    assert (Hl1 : qp_len [1] = 1%nat)
      by (unfold fp_len; simpl; destruct (Qeq_dec 1 0); [lra | reflexivity]).
    pose proof (qp_divides_len_le q1 [1] (ltac:(lia)) Hq1_1) as Hle1.
    destruct Hq1_sf as [Hq1_2 _]; lia. }
  split.
  - split.
    + rewrite qp_len_qred; exact (proj1 Hsf_s).
    + assert (Heq_gcd : qp_len (qp_gcd (qp_qred s) (qp_deriv (qp_qred s))) =
                        qp_len (qp_gcd s (qp_deriv s))).
      { destruct (qp_squarefree_bezout s Hsf_s) as [us [vs Hbs]].
        rewrite (proj2 Hsf_s).
        apply (qp_bezout_coprime (qp_qred s) (qp_deriv (qp_qred s)) us vs).
        rewrite qp_qred_eq; exact Hbs. }
      rewrite Heq_gcd; exact (proj2 Hsf_s).
  - (* Same rational roots: P(x) == 0 <-> sf(P)(x) == 0!
       Forward by strong induction on deg g: if s(x) != 0 and p(x)=0 => g(x)=0 => p'(x)=d0(x)*g(x)=0 => ... *)
    intro x. rewrite (qp_eval_compat (qp_qred s) s x x (qp_qred_eq s) (Qeq_refl x)).
    split.
    + (* Suppose P(x) == 0. Factor out exact multiplicity of (t - x) from P! *)
      intro Hpx0.
      assert (Hmult : forall (n : nat) (f : QPoly),
        (qp_len f <= S n)%nat -> (1 <= qp_len f)%nat -> qp_eval f x == 0 ->
        exists (m : nat) (h : QPoly),
          (1 <= m)%nat /\ qp_eq f (qp_mul (qp_pow [-(x); 1] m) h) /\ ~ qp_eval h x == 0).
      { induction n as [|n' IHn']; intros f Hle Hpos Hfx0.
        - (* qp_len f = 1 => constant != 0, impossible! *)
          destruct (fp_len_1_is_const Q_field Qeq_dec f (ltac:(lia))) as [Hc_nz Hf_c].
          exfalso. apply Hc_nz.
          pose proof (qp_eval_compat f [qp_coeff f 0] x x Hf_c (Qeq_refl x)) as Hev.
          cbn [qp_eval] in Hev. change (qp_coeff f 0 == 0); lra.
        - assert (Hlin_len : qp_len [-(x); 1] = 2%nat).
          { unfold fp_len; simpl.
            destruct (Qeq_dec 1 0) as [H10 | _]; [lra | reflexivity]. }
          pose proof (fp_divmod_spec Q_field Qeq_dec f [-(x); 1] (ltac:(lia))) as Hdm.
          destruct (fp_divmod Q_field Qeq_dec f [-(x); 1]) as [q r].
          destruct Hdm as [Hqr Hlr]. qp_norm_hyps.
          assert (Hr0 : qp_eq r []).
          { destruct (Nat.eq_dec (qp_len r) 0) as [Hz | Hnz].
            - exact (proj1 (fp_len_zero_iff Q_field Qeq_dec r) Hz).
            - destruct (fp_len_1_is_const Q_field Qeq_dec r (ltac:(lia))) as [Hc_nz Hr_c].
              exfalso; apply Hc_nz.
              pose proof (qp_eval_compat _ _ x x Hqr (Qeq_refl x)) as Hev.
              rewrite qp_eval_add, qp_eval_mul,
                (qp_eval_compat r [qp_coeff r 0] x x Hr_c (Qeq_refl x)) in Hev.
              cbn [qp_eval] in Hev. change (qp_coeff r 0 == 0); lra. }
          assert (Hf_ql : qp_eq f (qp_mul q [-(x); 1])) by (rewrite Hqr, Hr0; qring).
          assert (Hq_pos : (1 <= qp_len q)%nat).
          { destruct (qp_len q) as [|dq] eqn:Hlq; [| lia].
            pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec q) Hlq) as Hq0.
            assert (Hf0 : qp_eq f []) by (rewrite Hf_ql, Hq0; qring).
            pose proof (proj2 (fp_len_zero_iff Q_field Qeq_dec f) Hf0); lia. }
          assert (Hq_len : (qp_len q <= S n')%nat).
          { destruct (qp_len q) as [|dq] eqn:Hlq; [lia |].
            pose proof (fp_len_mul_nonzero Q_field Qeq_dec q [-(x); 1] dq 1 Hlq Hlin_len) as Hlm.
            change (qp_len (qp_mul q [-(x); 1]) = S (dq + 1)) in Hlm.
            rewrite <- (fp_len_compat Q_field Qeq_dec _ _ Hf_ql) in Hlm; lia. }
          destruct (Qeq_dec (qp_eval q x) 0) as [Hqx0 | Hqx_nz].
          + destruct (IHn' q Hq_len Hq_pos Hqx0) as [m [h [Hm1 [Hq_eq Hhx_nz]]]].
            exists (S m), h. repeat split; [lia | | exact Hhx_nz].
            cbn [qp_pow]; rewrite Hf_ql, Hq_eq; qring.
          + exists 1%nat, q. repeat split; [lia | cbn [qp_pow]; rewrite Hf_ql; qring | exact Hqx_nz]. }
      destruct (Hmult (qp_len p) p (ltac:(lia)) (ltac:(lia)) Hpx0) as [m [h [Hm1 [Hp_mh Hhx_nz]]]].
      destruct (Qeq_dec (qp_eval s x) 0) as [Hsx0 | Hsx_nz]; [exact Hsx0 |].
      (* Impossible: if s(x) != 0, then (t-x)^m divides g, so (t-x)^m divides p' while exact power in p' is m-1! *)
      exfalso.
      assert (Hpow_eval : forall k, qp_eval (qp_pow [-(x); 1] (S k)) x == 0).
      { intro k; cbn [qp_pow]; rewrite qp_eval_mul; cbn [qp_eval]; qring. }
      (* (t - x)^m divides s * g, and gcd((t-x)^m, s) = 1 since s(x) != 0 *)
      assert (Hcop_pow_s : forall k, qp_len (qp_gcd (qp_pow [-(x); 1] k) s) = 1%nat).
      { induction k as [|k' IHk].
        - simpl; apply (qp_bezout_coprime [1] s [1] []); qring.
        - assert (Hcop1 : qp_len (qp_gcd [-(x); 1] s) = 1%nat).
          { assert (Hlin_len : qp_len [-(x); 1] = 2%nat)
              by (unfold fp_len; simpl; destruct (Qeq_dec 1 0); [lra | reflexivity]).
            pose proof (fp_divmod_spec Q_field Qeq_dec s [-(x); 1] (ltac:(lia))) as Hdm.
            destruct (fp_divmod Q_field Qeq_dec s [-(x); 1]) as [qs rs].
            destruct Hdm as [Hqr Hlr]. qp_norm_hyps. qp_norm_hyps.
            assert (Hrs1 : qp_len rs = 1%nat).
            { destruct (Nat.eq_dec (qp_len rs) 0) as [Hz | Hnz]; [| lia].
              exfalso; apply Hsx_nz.
              pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec rs) Hz) as Hrs0.
              pose proof (qp_eval_compat _ _ x x Hqr (Qeq_refl x)) as Hev.
              rewrite qp_eval_add, qp_eval_mul, (qp_eval_compat rs [] x x Hrs0 (Qeq_refl x)) in Hev.
              cbn [qp_eval] in Hev; lra. }
            destruct (fp_len_1_is_const Q_field Qeq_dec rs Hrs1) as [Hc_nz Hrs_c].
            set (ci := / qp_coeff rs 0).
            apply (qp_bezout_coprime [-(x); 1] s (qp_opp (qp_mul [ci] qs)) [ci]).
            assert (H1 : qp_eq (qp_mul [ci] rs) [1]).
            { rewrite Hrs_c, qp_mul_const_const.
              intros [|j]; [cbn [qp_coeff fp_coeff nth]; unfold ci, qp_coeff in *; qfld_norm; field; exact Hc_nz | reflexivity]. }
            transitivity (qp_mul [ci] (qp_sub s (qp_mul qs [-(x); 1]))); [qring |].
            rewrite Hqr. transitivity (qp_mul [ci] rs); [qring | exact H1]. }
          destruct (qp_coprime_bezout [-(x); 1] s Hcop1) as [u1 [v1 Hb1]].
          destruct (qp_coprime_bezout (qp_pow [-(x); 1] k') s IHk) as [u2 [v2 Hb2]].
          cbn [qp_pow].
          apply (qp_bezout_coprime (qp_mul [-(x); 1] (qp_pow [-(x); 1] k')) s
                   (qp_mul u1 u2)
                   (qp_add (qp_mul (qp_mul u1 [-(x); 1]) v2) (qp_mul v1 [1]))).
          transitivity (qp_add (qp_mul (qp_mul u1 [-(x); 1])
                                       (qp_add (qp_mul u2 (qp_pow [-(x); 1] k')) (qp_mul v2 s)))
                               (qp_mul v1 s)); [qring |].
          rewrite Hb2; transitivity (qp_add (qp_mul u1 [-(x); 1]) (qp_mul v1 s)); [qring | exact Hb1]. }
      assert (Hpow_div_g : qp_divides (qp_pow [-(x); 1] m) g).
      { apply (qp_gauss (qp_pow [-(x); 1] m) s g (Hcop_pow_s m)).
        exists h. qp_norm_hyps.
        transitivity p; [rewrite Hp_sg; qring | rewrite Hp_mh; qring]. }
      assert (Hpow_div_dp : qp_divides (qp_pow [-(x); 1] m) (qp_deriv p)).
      { destruct Hpow_div_g as [kg Hkg]. exists (qp_mul d0 kg); rewrite Hd0, Hkg; qring. }
      destruct Hpow_div_dp as [kdp Hkdp]. qp_norm_hyps.
      rewrite Hp_mh, qp_deriv_mul, (qp_deriv_pow [-(x); 1] m Hm1) in Hkdp.
      assert (Hlin_d : qp_eq (qp_deriv [-(x); 1]) [1])
        by (intros [|[|j]]; [unfold qp_eq, fp_eq, qp_deriv, fp_coeff; simpl; lra | reflexivity | reflexivity]).
      rewrite Hlin_d in Hkdp.
      assert (Hpow_split : qp_eq (qp_pow [-(x); 1] m) (qp_mul [-(x); 1] (qp_pow [-(x); 1] (m - 1)%nat))).
      { destruct m as [|m']; [lia | simpl; replace (m' - 0)%nat with m' by lia; reflexivity]. }
      assert (Hpow_m1_pos : (1 <= qp_len (qp_pow [-(x); 1%Q] (m - 1)%nat))%nat).
      { assert (Hgen : forall m0 : nat, (1 <= qp_len (qp_pow [-(x); 1%Q] m0))%nat).
        { induction m0 as [|km IHkm]; cbn [qp_pow].
          - unfold fp_len; simpl; destruct (Qeq_dec 1 0); [lra | lia].
          - assert (Hl : qp_len [-(x); 1%Q] = 2%nat)
              by (unfold fp_len; simpl; destruct (Qeq_dec 1 0); [lra | reflexivity]).
            destruct (qp_len (qp_pow [-(x); 1%Q] km)) as [|dk] eqn:Hk; [lia |].
            pose proof (fp_len_mul_nonzero Q_field Qeq_dec [-(x); 1%Q] (qp_pow [-(x); 1%Q] km) 1 dk Hl Hk) as Hlm.
            change (qp_len (qp_mul [-(x); 1%Q] (qp_pow [-(x); 1%Q] km)) = S (1 + dk)) in Hlm; lia. }
        exact (Hgen (m - 1)%nat). }
      assert (Hcan_m : qp_eq (qp_add (qp_mul [inject_Z (Z.of_nat m)] h)
                                     (qp_mul [-(x); 1] (qp_deriv h)))
                             (qp_mul kdp [-(x); 1])).
      { apply qp_mul_cancel_r with (qp_pow [-(x); 1] (m - 1)%nat); [exact Hpow_m1_pos |].
        transitivity (qp_add (qp_mul (qp_mul [inject_Z (Z.of_nat m)]
                                             (qp_mul (qp_pow [-(x); 1] (m - 1)%nat) [1])) h)
                             (qp_mul (qp_mul [-(x); 1] (qp_pow [-(x); 1] (m - 1)%nat)) (qp_deriv h)));
          [qring |].
        rewrite <- Hpow_split, Hkdp.
        rewrite Hpow_split at 1; qring. }
      pose proof (qp_eval_compat _ _ x x Hcan_m (Qeq_refl x)) as Hev_m.
      rewrite qp_eval_add, !qp_eval_mul in Hev_m.
      cbn [qp_eval] in Hev_m.
      assert (Hm_pos : 0 < inject_Z (Z.of_nat m))
        by (change 0 with (inject_Z 0); rewrite <- Zlt_Qlt; lia).
      apply Hhx_nz; nra.
    + (* Converse: sf(P)(x) == 0 -> P(x) == 0 *)
      intro Hsx0.
      pose proof (qp_eval_compat _ _ x x Hp_sg (Qeq_refl x)) as Hev.
      rewrite qp_eval_mul, Hsx0 in Hev; lra.
Qed.



(* ===================================================================== *)
(*  PART II: CONSTRUCTIVE EUCLIDEAN STURM CHAINS, ROOT COUNTING,         *)
(*           AND ROOT ISOLATION (DIRECTIONS III-A & XI-B)                *)
(* ===================================================================== *)

(* ---- 2A. Univariate Nullstellensatz: P | sf(P)^m & multiplicity-free roots ---- *)

Lemma qp_pow_divides_compat : forall a b : QPoly,
  qp_divides a b -> forall m : nat, qp_divides (qp_pow a m) (qp_pow b m).
Proof.
  intros a b [k Hk]; qp_norm_hyps.
  induction m as [|m' [km Hkm]]; qp_norm_hyps.
  - exists [1]; cbn [qp_pow]; qring.
  - exists (qp_mul k km); cbn [qp_pow]; qp_norm_hyps; rewrite Hkm, Hk; qring.
Qed.

Lemma qp_pow_add : forall (a : QPoly) (m n : nat),
  qp_eq (qp_pow a (m + n)%nat) (qp_mul (qp_pow a m) (qp_pow a n)).
Proof.
  intros a m n; induction m as [|m' IH]; cbn [qp_pow Nat.add]; [qring | rewrite IH; qring].
Qed.

(** Key radical inclusion: for any nonconstant P, if g = gcd(P, P') has deg >= 1,
    then sf(g) divides sf(P)! *)
Lemma qp_sfg_divides_sfp : forall p : QPoly,
  (2 <= qp_len p)%nat ->
  (2 <= qp_len (qp_gcd p (qp_deriv p)))%nat ->
  qp_divides (qp_squarefree (qp_gcd p (qp_deriv p))) (qp_squarefree p).
Proof.
  intros p Hp2 Hg2.
  pose proof (proj1 (qp_squarefree_is_squarefree p Hp2)) as Hsf_p.
  set (sp := qp_squarefree p) in *.
  pose proof (fp_egcd_spec Q_field Qeq_dec p (qp_deriv p)) as Heg.
  unfold qp_gcd in Hg2 |- *.
  destruct (fp_egcd Q_field Qeq_dec p (qp_deriv p)) as [[g0 u0] v0] eqn:Eeg.
  cbn [fst] in Hg2 |- *.
  pose proof (proj1 (qp_squarefree_is_squarefree g0 Hg2)) as Hsf_g.
  set (sg := qp_squarefree g0) in *.
  destruct Heg as [Hbez [[s0 Hs0] [[d0 Hd0] _]]]; qp_norm_hyps.
  assert (Hg1 : (1 <= qp_len g0)%nat) by lia.
  destruct (qp_div_exact_of_divides p g0 Hg1 (ex_intro _ s0 Hs0)) as [Hp_sg _].
  set (s := qp_div p g0) in *.
  assert (Hsp_s : qp_eq sp s)
    by (unfold sp, qp_squarefree, qp_gcd; rewrite Eeg; cbn [fst]; exact (qp_qred_eq s)).
  assert (Hcop_sd : qp_eq (qp_add (qp_mul u0 s) (qp_mul v0 d0)) [1]).
  { apply qp_mul_cancel_r with g0; [exact Hg1 |].
    transitivity (qp_add (qp_mul u0 (qp_mul s g0)) (qp_mul v0 (qp_mul d0 g0))); [qring |].
    rewrite <- Hp_sg, <- Hd0, Hbez; qring. }
  assert (Hrel_dg : qp_eq (qp_mul (qp_sub d0 (qp_deriv s)) g0) (qp_mul s (qp_deriv g0))).
  { assert (Hp' : qp_eq (qp_mul d0 g0) (qp_add (qp_mul (qp_deriv s) g0) (qp_mul s (qp_deriv g0))))
      by (rewrite <- Hd0, Hp_sg, qp_deriv_mul; reflexivity).
    transitivity (qp_sub (qp_mul d0 g0) (qp_mul (qp_deriv s) g0)); [qring | rewrite Hp'; qring]. }
  (* Unpack sg | g0 *)
  assert (Hsg_div_g : qp_divides sg g0).
  { unfold sg, qp_squarefree.
    pose proof (fp_egcd_spec Q_field Qeq_dec g0 (qp_deriv g0)) as Hegg.
    unfold qp_gcd.
    destruct (fp_egcd Q_field Qeq_dec g0 (qp_deriv g0)) as [[gg ug] vg]; cbn [fst].
    destruct Hegg as [_ [[kg Hkg] [_ Hgg_pos]]]; qp_norm_hyps.
    assert (Hgg1 : (1 <= qp_len gg)%nat) by (apply Hgg_pos; left; lia).
    destruct (qp_div_exact_of_divides g0 gg Hgg1 (ex_intro _ kg Hkg)) as [Hg_div _].
    exists gg. qp_norm_hyps. rewrite qp_qred_eq.
    transitivity (qp_mul (qp_div g0 gg) gg); [exact Hg_div | qring]. }
  (* Consider h := gcd(sg, s) and r := sg / h; show qp_len r = 1! *)
  pose proof (fp_egcd_spec Q_field Qeq_dec sg s) as Hegh.
  destruct (fp_egcd Q_field Qeq_dec sg s) as [[h uh] vh].
  destruct Hegh as [Hbezh [[r0 Hr0] [[ks Hks] Hh_pos]]]; qp_norm_hyps.
  assert (Hh1 : (1 <= qp_len h)%nat) by (apply Hh_pos; left; destruct Hsf_g; lia).
  destruct (Nat.eq_dec (qp_len r0) 1) as [Hr1 | Hr_ne1].
  - (* r0 is a nonzero constant => sg | s == sp! *)
    destruct (fp_len_1_is_const Q_field Qeq_dec r0 Hr1) as [Hc_nz Hr_c].
    set (ci := / qp_coeff r0 0).
    exists (qp_mul ks [ci]). qp_norm_hyps.
    assert (H1 : qp_eq (qp_mul [ci] r0) [1]).
    { rewrite Hr_c, qp_mul_const_const.
      intros [|j]; [cbn [qp_coeff fp_coeff nth]; unfold ci, qp_coeff in *; qfld_norm; field; exact Hc_nz | reflexivity]. }
    rewrite Hsp_s, Hks.
    transitivity (qp_mul ks (qp_mul [1] h)); [qring |].
    rewrite <- H1.
    transitivity (qp_mul (qp_mul ks [ci]) (qp_mul r0 h)); [qring | rewrite <- Hr0; qring].
  - exfalso.
    assert (Hr_pos : (1 <= qp_len r0)%nat).
    { destruct (qp_len r0) as [|dr] eqn:Hlr; [| lia].
      pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec r0) Hlr) as Hrz.
      assert (Hsgz : qp_eq sg []) by (rewrite Hr0, Hrz; qring).
      pose proof (proj2 (fp_len_zero_iff Q_field Qeq_dec sg) Hsgz) as Hlsg.
      destruct Hsf_g; lia. }
    assert (Hr2 : (2 <= qp_len r0)%nat) by lia.
    (* Since sg = r0 * h is squarefree, r0 is squarefree AND coprime to s! *)
    assert (Hr_sf : qp_is_squarefree r0).
    { split; [exact Hr2 |].
      destruct (qp_squarefree_bezout sg Hsf_g) as [usg [vsg Hbsg]].
      rewrite Hr0, qp_deriv_mul in Hbsg.
      apply (qp_bezout_coprime r0 (qp_deriv r0)
               (qp_add (qp_mul usg h) (qp_mul vsg (qp_deriv h)))
               (qp_mul vsg h)).
      transitivity (qp_add (qp_mul usg (qp_mul r0 h))
                           (qp_mul vsg (qp_add (qp_mul (qp_deriv r0) h) (qp_mul r0 (qp_deriv h)))));
        [qring | exact Hbsg]. }
    assert (Hcop_rh : qp_len (qp_gcd r0 h) = 1%nat).
    { destruct (qp_squarefree_bezout sg Hsf_g) as [usg [vsg Hbsg]].
      rewrite Hr0, qp_deriv_mul in Hbsg.
      apply (qp_bezout_coprime r0 h
               (qp_add (qp_mul usg h) (qp_mul vsg (qp_deriv h)))
               (qp_mul vsg (qp_deriv r0))).
      transitivity (qp_add (qp_mul usg (qp_mul r0 h))
                           (qp_mul vsg (qp_add (qp_mul (qp_deriv r0) h) (qp_mul r0 (qp_deriv h)))));
        [qring | exact Hbsg]. }
    assert (Hcop_r_ks : qp_len (qp_gcd r0 ks) = 1%nat).
    { apply (qp_bezout_coprime r0 ks uh vh).
      apply qp_mul_cancel_r with h; [exact Hh1 |].
      transitivity (qp_add (qp_mul uh (qp_mul r0 h)) (qp_mul vh (qp_mul ks h))); [qring |].
      rewrite <- Hr0, <- Hks, Hbezh; qring. }
    assert (Hcop_rs : qp_len (qp_gcd r0 s) = 1%nat).
    { destruct (qp_coprime_bezout r0 ks Hcop_r_ks) as [u1 [v1 Hb1]].
      destruct (qp_coprime_bezout r0 h Hcop_rh) as [u2 [v2 Hb2]].
      apply (qp_bezout_coprime r0 s
               (qp_add (qp_mul u1 (qp_add (qp_mul u2 r0) (qp_mul v2 h)))
                       (qp_mul (qp_mul v1 ks) u2))
               (qp_mul v1 v2)).
      rewrite Hks.
      transitivity (qp_mul (qp_add (qp_mul u1 r0) (qp_mul v1 ks))
                           (qp_add (qp_mul u2 r0) (qp_mul v2 h))); [qring |].
      rewrite Hb1, Hb2; qring. }
    (* r0 | sg | g0, so extract coprime power of r0 from g0! *)
    assert (Hr_div_g : qp_divides r0 g0).
    { destruct Hsg_div_g as [cg Hcg]; qp_norm_hyps.
      exists (qp_mul cg h); qp_norm_hyps; rewrite Hcg, Hr0; qring. }
    destruct (extract_coprime_power (qp_len r0 + qp_len g0) r0 g0 (Nat.le_refl _) Hr_sf Hg1 Hr_div_g)
      as [q1 [g_star [k [Hq1_sf [Hq1_r0 [Hk1 [Hg_eq Hcop_gs]]]]]]].
    assert (Hcop_q1_s : qp_len (qp_gcd q1 s) = 1%nat).
    { destruct (qp_coprime_bezout r0 s Hcop_rs) as [ur [vr Hbr]].
      destruct Hq1_r0 as [cr Hcr]; qp_norm_hyps.
      apply (qp_bezout_coprime q1 s (qp_mul ur cr) vr).
      transitivity (qp_add (qp_mul ur (qp_mul cr q1)) (qp_mul vr s)); [qring | rewrite <- Hcr; exact Hbr]. }
    assert (Hpow_split : qp_eq (qp_pow q1 k) (qp_mul q1 (qp_pow q1 (k - 1)%nat)))
      by (destruct k as [|k']; [lia | simpl; replace (k' - 0)%nat with k' by lia; reflexivity]).
    assert (Hg'_eq : qp_eq (qp_deriv g0)
      (qp_mul (qp_pow q1 (k - 1)%nat)
              (qp_add (qp_mul [inject_Z (Z.of_nat k)] (qp_mul (qp_deriv q1) g_star))
                      (qp_mul q1 (qp_deriv g_star)))))
      by (rewrite Hg_eq, qp_deriv_mul, (qp_deriv_pow q1 k Hk1), Hpow_split; qring).
    assert (Hpow_m1_pos : (1 <= qp_len (qp_pow q1 (k - 1)%nat))%nat).
    { assert (Hgen : forall m0 : nat, (1 <= qp_len (qp_pow q1 m0))%nat).
      { destruct Hq1_sf as [Hq2_q1 _].
        induction m0 as [|m0' IHm0]; cbn [qp_pow];
          [unfold fp_len; simpl; destruct (Qeq_dec 1 0); [lra | lia] |].
        destruct (qp_len q1) as [|dq1] eqn:H1; [lia |].
        destruct (qp_len (qp_pow q1 m0')) as [|dpk] eqn:H2; [lia |].
        pose proof (fp_len_mul_nonzero Q_field Qeq_dec q1 (qp_pow q1 m0') dq1 dpk H1 H2) as Hlm.
        change (qp_len (qp_mul q1 (qp_pow q1 m0')) = S (dq1 + dpk)) in Hlm; lia. }
      exact (Hgen (k - 1)%nat). }
    assert (Hcan : qp_eq (qp_mul (qp_mul (qp_sub d0 (qp_deriv s)) g_star) q1)
      (qp_mul s (qp_add (qp_mul [inject_Z (Z.of_nat k)] (qp_mul (qp_deriv q1) g_star))
                        (qp_mul q1 (qp_deriv g_star))))).
    { apply qp_mul_cancel_r with (qp_pow q1 (k - 1)%nat); [exact Hpow_m1_pos |].
      transitivity (qp_mul (qp_sub d0 (qp_deriv s)) (qp_mul (qp_mul q1 (qp_pow q1 (k - 1)%nat)) g_star));
        [qring |].
      rewrite <- Hpow_split, <- Hg_eq, Hrel_dg, Hg'_eq. qring. }
    assert (Hq1_div_prod : qp_divides q1 (qp_mul [inject_Z (Z.of_nat k)] (qp_mul (qp_deriv q1) g_star))).
    { assert (Hq1_div_sum : qp_divides q1
        (qp_add (qp_mul [inject_Z (Z.of_nat k)] (qp_mul (qp_deriv q1) g_star))
                (qp_mul q1 (qp_deriv g_star)))).
      { apply (qp_gauss q1 s _ Hcop_q1_s).
        exists (qp_mul (qp_sub d0 (qp_deriv s)) g_star); symmetry; exact Hcan. }
      destruct Hq1_div_sum as [ksum Hksum]; qp_norm_hyps.
      exists (qp_sub ksum (qp_deriv g_star)); qp_norm_hyps.
      transitivity (qp_sub (qp_mul ksum q1) (qp_mul q1 (qp_deriv g_star)));
        [rewrite <- Hksum; qring | qring]. }
    assert (Hq1_div_dqgs : qp_divides q1 (qp_mul (qp_deriv q1) g_star)).
    { destruct Hq1_div_prod as [kp Hkp]; qp_norm_hyps.
      assert (Hk_nz : ~ inject_Z (Z.of_nat k) == 0)
        by (intro Hz; assert (0 < inject_Z (Z.of_nat k)) by (change 0 with (inject_Z 0); rewrite <- Zlt_Qlt; lia); lra).
      set (ki := / inject_Z (Z.of_nat k)).
      assert (Hki : qp_eq (qp_mul [ki] [inject_Z (Z.of_nat k)]) [1]).
      { rewrite qp_mul_const_const.
        intros [|j]; [cbn [qp_coeff fp_coeff nth]; unfold ki; qfld_norm; field; exact Hk_nz | reflexivity]. }
      exists (qp_mul [ki] kp); qp_norm_hyps.
      transitivity (qp_mul [1] (qp_mul (qp_deriv q1) g_star)); [qring |].
      rewrite <- Hki.
      transitivity (qp_mul [ki] (qp_mul [inject_Z (Z.of_nat k)] (qp_mul (qp_deriv q1) g_star)));
        [qring | rewrite Hkp; qring]. }
    assert (Hq1_div_gs : qp_divides q1 g_star)
      by (apply (qp_gauss q1 (qp_deriv q1) g_star (proj2 Hq1_sf)); exact Hq1_div_dqgs).
    destruct Hq1_div_gs as [kgs Hkgs]; qp_norm_hyps.
    destruct (qp_coprime_bezout q1 g_star Hcop_gs) as [u1 [v1 Hb1]].
    rewrite Hkgs in Hb1.
    assert (Hq1_1 : qp_divides q1 [1])
      by (exists (qp_add u1 (qp_mul v1 kgs)); qp_norm_hyps; rewrite <- Hb1; qring).
    assert (Hl1 : qp_len [1] = 1%nat)
      by (unfold fp_len; simpl; destruct (Qeq_dec 1 0); [lra | reflexivity]).
    pose proof (qp_divides_len_le q1 [1] (ltac:(lia)) Hq1_1) as Hle1.
    destruct Hq1_sf; lia.
Qed.

(** ★★ UNIVARIATE HILBERT NULLSTELLENSATZ IN Q[x]:
    Every nonconstant polynomial P divides an explicit power sf(P)^m of its squarefree part! *)
Theorem qp_divides_pow_squarefree : forall p : QPoly,
  (2 <= qp_len p)%nat ->
  exists m : nat, (1 <= m)%nat /\ qp_divides p (qp_pow (qp_squarefree p) m).
Proof.
  assert (Hgen : forall (n : nat) (p : QPoly),
    (qp_len p <= n)%nat -> (2 <= qp_len p)%nat ->
    exists m : nat, (1 <= m)%nat /\ qp_divides p (qp_pow (qp_squarefree p) m)).
  { induction n as [|n' IH]; intros p Hle Hp2; [lia |].
    pose proof (fp_egcd_spec Q_field Qeq_dec p (qp_deriv p)) as Heg.
    destruct (fp_egcd Q_field Qeq_dec p (qp_deriv p)) as [[g0 u0] v0] eqn:Eeg.
    destruct Heg as [_ [[s0 Hs0] [[d0 Hd0] Hg_pos]]]; qp_norm_hyps.
    assert (Hg1 : (1 <= qp_len g0)%nat) by (apply Hg_pos; left; lia).
    destruct (qp_div_exact_of_divides p g0 Hg1 (ex_intro _ s0 Hs0)) as [Hp_sg _].
    assert (Hsp : qp_eq (qp_squarefree p) (qp_div p g0))
      by (unfold qp_squarefree, qp_gcd; rewrite Eeg; cbn [fst]; apply qp_qred_eq).
    destruct (Nat.eq_dec (qp_len g0) 1) as [Hg_c1 | Hg_gt1].
    - (* g0 is a nonzero constant => p divides sf(p)^1! *)
      exists 1%nat. split; [lia |].
      destruct (fp_len_1_is_const Q_field Qeq_dec g0 Hg_c1) as [Hc_nz Hg_c].
      set (ci := / qp_coeff g0 0).
      assert (H1 : qp_eq (qp_mul [ci] g0) [1]).
      { rewrite Hg_c, qp_mul_const_const.
        intros [|j]; [cbn [qp_coeff fp_coeff nth]; unfold ci, qp_coeff in *; qfld_norm; field; exact Hc_nz | reflexivity]. }
      exists [ci]; cbn [qp_pow]; qp_norm_hyps; rewrite Hsp.
      transitivity (qp_mul (qp_div p g0) (qp_mul [ci] g0)); [rewrite H1; qring |].
      transitivity (qp_mul [ci] (qp_mul (qp_div p g0) g0)); [qring | rewrite <- Hp_sg; qring].
    - assert (Hg2 : (2 <= qp_len g0)%nat) by lia.
      destruct (qp_len p) as [|[|dp]] eqn:Hlp; [lia | lia |].
      pose proof (qp_len_deriv p dp Hlp) as Hld.
      assert (Hg_lt : (qp_len g0 <= S dp)%nat)
        by (rewrite <- Hld; apply qp_divides_len_le; [lia | exists d0; exact Hd0]).
      destruct (IH g0 (ltac:(lia)) Hg2) as [mg [Hmg1 Hdiv_g]].
      assert (Hsfg_sfp : qp_divides (qp_squarefree g0) (qp_squarefree p)).
      { pose proof (qp_sfg_divides_sfp p ltac:(lia)) as Hinc.
        unfold qp_gcd in Hinc at 1 2; rewrite Eeg in Hinc; cbn [fst] in Hinc.
        exact (Hinc Hg2). }
      pose proof (qp_pow_divides_compat _ _ Hsfg_sfp mg) as [kpw Hkpw]; qp_norm_hyps.
      destruct Hdiv_g as [kg Hkg]; qp_norm_hyps.
      exists (S mg); split; [lia |].
      exists (qp_mul kpw kg); cbn [qp_pow]; qp_norm_hyps.
      rewrite Hkpw, Hkg, Hsp.
      transitivity (qp_mul (qp_mul kpw kg) (qp_mul (qp_div p g0) g0));
        [qring | rewrite <- Hp_sg; qring]. }
  intros p Hp2; exact (Hgen (qp_len p) p (Nat.le_refl _) Hp2).
Qed.

Fixpoint qpow (x : Q) (m : nat) : Q :=
  match m with
  | 0%nat => 1
  | S m' => x * qpow x m'
  end.

Lemma qp_eval_pow : forall (p : QPoly) (m : nat) (x : Q),
  qp_eval (qp_pow p m) x == qpow (qp_eval p x) m.
Proof.
  intros p m x; induction m as [|m' IH]; cbn [qp_pow qpow].
  - cbn [qp_eval]; qring.
  - rewrite qp_eval_mul, IH; reflexivity.
Qed.

Lemma qabs_qpow : forall (x : Q) (m : nat),
  Qabs (qpow x m) == qpow (Qabs x) m.
Proof.
  intros x m; induction m as [|m' IH]; cbn [qpow].
  - rewrite Qabs_pos; lra.
  - rewrite Qabs_Qmult, IH; reflexivity.
Qed.

Lemma qpow_pos : forall (x : Q) (m : nat), 0 < x -> 0 < qpow x m.
Proof.
  intros x m Hx; induction m as [|m' IH]; cbn [qpow]; [lra | nra].
Qed.

Lemma qpow_nonneg : forall (x : Q) (m : nat), 0 <= x -> 0 <= qpow x m.
Proof.
  intros x m Hx; induction m as [|m' IH]; cbn [qpow]; [lra | nra].
Qed.

Lemma qpow_mono_le : forall (x y : Q) (m : nat),
  0 <= x -> x <= y -> qpow x m <= qpow y m.
Proof.
  intros x y m Hx Hxy; induction m as [|m' IH]; cbn [qpow]; [lra |].
  pose proof (qpow_nonneg x m' Hx); pose proof (qpow_nonneg y m' ltac:(lra)); nra.
Qed.

Lemma qpow_reflect_lt : forall (x y : Q) (m : nat),
  (1 <= m)%nat -> 0 <= x -> 0 < y -> qpow x m < qpow y m -> x < y.
Proof.
  intros x y m Hm Hx Hy Hlt.
  destruct (Qlt_le_dec x y) as [Hxy | Hyx]; [exact Hxy |].
  pose proof (qpow_mono_le y x m ltac:(lra) Hyx); lra.
Qed.

(** ★★ MULTIPLICITY-FREE EQUIVALENCE FOR ALGEBRAIC ROOT PROCESSES:
    For ANY nonconstant polynomial P in Q[x] (even with multiple roots!),
    [gives_alg_root P a b R <-> gives_alg_root (qp_squarefree P) a b R]! *)
Theorem gives_alg_root_iff_squarefree : forall (p : QPoly) (a b : Q) (R : PC.RealProcess),
  (2 <= qp_len p)%nat ->
  (gives_alg_root p a b R <-> gives_alg_root (qp_squarefree p) a b R).
Proof.
  intros p a b R Hp2.
  set (M := box_radius a b).
  assert (HM : 0 <= M) by (unfold M; pose proof (box_radius_pos a b); lra).
  split.
  - intros [Hbox Hres]. split; [exact Hbox |].
    destruct (qp_divides_pow_squarefree p Hp2) as [m [Hm1 [k Hk]]]; qp_norm_hyps.
    set (MK := 1 + qp_box_bound k M).
    assert (HMK : 1 <= MK) by (unfold MK; pose proof (qp_box_bound_nonneg k M HM); lra).
    intros eps Heps.
    pose proof (qpow_pos eps m Heps) as Hepsm.
    destruct (Hres (qpow eps m / MK) ltac:(apply Qlt_shift_div_l; lra)) as [N HN].
    exists N. intros n Hn.
    destruct (Hbox n) as [Han Hnb].
    pose proof (in_interval_abs_le_radius a b (R n) Han Hnb) as HrnM.
    pose proof (qp_eval_compat _ _ (R n) (R n) Hk (Qeq_refl _)) as Hev.
    rewrite qp_eval_pow, qp_eval_mul in Hev.
    assert (Habs_pow : qpow (Qabs (qp_eval (qp_squarefree p) (R n))) m <=
                       MK * Qabs (qp_eval p (R n))).
    { rewrite <- qabs_qpow.
      sca_qabs_rw Hev; rewrite Qabs_Qmult.
      pose proof (qp_eval_le_box_bound k M (R n) HM HrnM).
      pose proof (Qabs_nonneg (qp_eval p (R n))); unfold MK; nra. }
    pose proof (HN n Hn) as Hprn.
    assert (Hlt_m : MK * Qabs (qp_eval p (R n)) < qpow eps m)
      by (apply (qdiv_lt_mul (Qabs (qp_eval p (R n))) (qpow eps m) MK); lra).
    apply (qpow_reflect_lt _ eps m Hm1 (Qabs_nonneg _) Heps); lra.
  - intros [Hbox Hres]. split; [exact Hbox |].
    pose proof (fp_egcd_spec Q_field Qeq_dec p (qp_deriv p)) as Heg.
    destruct (fp_egcd Q_field Qeq_dec p (qp_deriv p)) as [[g0 u0] v0] eqn:Eeg.
    destruct Heg as [_ [[s0 Hs0] [_ Hg_pos]]]; qp_norm_hyps.
    assert (Hg1 : (1 <= qp_len g0)%nat) by (apply Hg_pos; left; lia).
    destruct (qp_div_exact_of_divides p g0 Hg1 (ex_intro _ s0 Hs0)) as [Hp_sg _].
    assert (Hp_sp : qp_eq p (qp_mul (qp_squarefree p) g0)).
    { unfold qp_squarefree, qp_gcd; rewrite Eeg; cbn [fst].
      rewrite qp_qred_eq; exact Hp_sg. }
    set (MG := 1 + qp_box_bound g0 M).
    assert (HMG : 1 <= MG) by (unfold MG; pose proof (qp_box_bound_nonneg g0 M HM); lra).
    intros eps Heps.
    destruct (Hres (eps / MG) ltac:(apply Qlt_shift_div_l; lra)) as [N HN].
    exists N. intros n Hn.
    destruct (Hbox n) as [Han Hnb].
    pose proof (in_interval_abs_le_radius a b (R n) Han Hnb) as HrnM.
    pose proof (qp_eval_compat _ _ (R n) (R n) Hp_sp (Qeq_refl _)) as Hev.
    rewrite qp_eval_mul in Hev.
    sca_qabs_rw Hev; rewrite Qabs_Qmult.
    pose proof (qp_eval_le_box_bound g0 M (R n) HM HrnM).
    pose proof (HN n Hn) as Hsrn.
    assert (Hlt_g : MG * Qabs (qp_eval (qp_squarefree p) (R n)) < eps)
      by (apply (qdiv_lt_mul _ eps MG); lra).
    pose proof (Qabs_nonneg (qp_eval (qp_squarefree p) (R n))); unfold MG in *; nra.
Qed.

(* ---- 2B. Sign variations, parity law, and 2-step firm-chain invariance ---- *)

Definition q_sgn (x : Q) : Z :=
  if Qeq_bool x 0 then 0%Z
  else if q_nonpos x then (-1)%Z
  else 1%Z.

Lemma q_sgn_zero_iff : forall x : Q, q_sgn x = 0%Z <-> x == 0.
Proof.
  intro x; unfold q_sgn.
  destruct (Qeq_bool x 0) eqn:E.
  - apply Qeq_bool_iff in E; split; [intro; exact E | intro; reflexivity].
  - apply Qeq_bool_neq in E; split; [destruct (q_nonpos x); lia | intro H; contradiction].
Qed.

Lemma q_sgn_neg_iff : forall x : Q, q_sgn x = (-1)%Z <-> x < 0.
Proof.
  intro x; unfold q_sgn.
  destruct (Qeq_bool x 0) eqn:E.
  - apply Qeq_bool_iff in E; split; [lia | lra].
  - apply Qeq_bool_neq in E.
    destruct (q_nonpos x) eqn:En.
    + apply q_nonpos_iff in En; split; [intro; lra | intro; reflexivity].
    + split; [lia | intro Hlt; assert (x <= 0) as Hle by lra;
                    apply q_nonpos_iff in Hle; rewrite Hle in En; discriminate].
Qed.

Lemma q_sgn_pos_iff : forall x : Q, q_sgn x = 1%Z <-> 0 < x.
Proof.
  intro x; unfold q_sgn.
  destruct (Qeq_bool x 0) eqn:E.
  - apply Qeq_bool_iff in E; split; [lia | lra].
  - apply Qeq_bool_neq in E.
    destruct (q_nonpos x) eqn:En.
    + apply q_nonpos_iff in En; split; [lia | lra].
    + split; [intro; destruct (Qlt_le_dec 0 x) as [Hp | Hle];
                [exact Hp | apply q_nonpos_iff in Hle; rewrite Hle in En; discriminate]
             | intro; reflexivity].
Qed.

Lemma q_sgn_pm1_of_nz : forall x : Q,
  ~ x == 0 -> q_sgn x = 1%Z \/ q_sgn x = (-1)%Z.
Proof.
  intros x Hnz; unfold q_sgn.
  destruct (Qeq_bool x 0) eqn:E; [apply Qeq_bool_iff in E; contradiction |].
  destruct (q_nonpos x); [right | left]; reflexivity.
Qed.

Lemma q_sgn_wd : forall x y : Q, x == y -> q_sgn x = q_sgn y.
Proof.
  intros x y Hxy.
  destruct (Qeq_dec x 0) as [Hx0 | Hxnz].
  - assert (Hy0 : y == 0) by lra.
    rewrite (proj2 (q_sgn_zero_iff x) Hx0), (proj2 (q_sgn_zero_iff y) Hy0); reflexivity.
  - destruct (q_sgn_pm1_of_nz x Hxnz) as [Hp | Hn].
    + pose proof (proj1 (q_sgn_pos_iff x) Hp); rewrite (proj2 (q_sgn_pos_iff y) ltac:(lra)); exact Hp.
    + pose proof (proj1 (q_sgn_neg_iff x) Hn); rewrite (proj2 (q_sgn_neg_iff y) ltac:(lra)); exact Hn.
Qed.

Lemma q_sgn_same_of_near : forall (x y eps : Q),
  0 < eps -> eps <= Qabs x -> Qabs (y - x) <= (1#2) * eps ->
  ~ x == 0 /\ ~ y == 0 /\ q_sgn x = q_sgn y.
Proof.
  intros x y eps Heps Hx Hnear.
  apply Qabs_Qle_condition in Hnear.
  destruct (Qlt_le_dec x 0) as [Hneg | Hnonneg].
  - assert (Hx_abs : Qabs x == - x) by (rewrite <- Qabs_opp, Qabs_pos by lra; qring).
    assert (Hx_hi : x <= - eps) by lra.
    assert (Hy_hi : y < 0) by lra.
    repeat split; [lra | lra |].
    rewrite (proj2 (q_sgn_neg_iff x) Hneg), (proj2 (q_sgn_neg_iff y) Hy_hi); reflexivity.
  - rewrite (Qabs_pos x Hnonneg) in Hx.
    assert (Hx_lo : 0 < x) by lra.
    assert (Hy_lo : 0 < y) by lra.
    repeat split; [lra | lra |].
    rewrite (proj2 (q_sgn_pos_iff x) Hx_lo), (proj2 (q_sgn_pos_iff y) Hy_lo); reflexivity.
Qed.

Fixpoint filter_nz_sgn (xs : list Q) : list Z :=
  match xs with
  | [] => []
  | x :: rest =>
      let s := q_sgn x in
      if Z.eqb s 0 then filter_nz_sgn rest
      else s :: filter_nz_sgn rest
  end.

Fixpoint count_sign_changes (ss : list Z) : nat :=
  match ss with
  | [] => 0%nat
  | [_] => 0%nat
  | s1 :: ((s2 :: _) as rest) =>
      ((if (s1 * s2 <? 0)%Z then 1%nat else 0%nat) + count_sign_changes rest)%nat
  end.

Definition sign_variations (xs : list Q) : nat :=
  count_sign_changes (filter_nz_sgn xs).

Definition sturm_eval_list (cs : list QPoly) (x : Q) : list Q :=
  map (fun p => qp_eval p x) cs.

Definition sturm_var_chain (cs : list QPoly) (x : Q) : nat :=
  sign_variations (sturm_eval_list cs x).

Lemma filter_nz_sgn_all_pm1 : forall xs : list Q,
  Forall (fun s : Z => s = 1%Z \/ s = (-1)%Z) (filter_nz_sgn xs).
Proof.
  induction xs as [|x rest IH]; simpl; [constructor |].
  destruct (Z.eqb (q_sgn x) 0) eqn:Ez; [exact IH |].
  constructor; [| exact IH].
  apply q_sgn_pm1_of_nz. intro H0.
  rewrite (proj2 (q_sgn_zero_iff x) H0) in Ez; simpl in Ez; discriminate.
Qed.

(** Parity theorem for ±1 sign lists:
    (hd * last) == +1 iff count_sign_changes is even! *)
Lemma count_sign_changes_cons2 : forall (s1 s2 : Z) (rest : list Z),
  count_sign_changes (s1 :: s2 :: rest) =
  ((if (s1 * s2 <? 0)%Z then 1%nat else 0%nat) + count_sign_changes (s2 :: rest))%nat.
Proof. reflexivity. Qed.

Lemma parity_sign_changes : forall ss : list Z,
  ss <> [] ->
  Forall (fun s : Z => s = 1%Z \/ s = (-1)%Z) ss ->
  (hd 1%Z ss * last ss 1%Z)%Z =
  (if Nat.even (count_sign_changes ss) then 1%Z else (-1)%Z).
Proof.
  induction ss as [|s1 rest IH]; intros Hne Hall; [congruence |].
  inversion Hall as [|? ? Hs1 Hrest]; subst.
  destruct rest as [|s2 rest'].
  - simpl. destruct Hs1 as [-> | ->]; reflexivity.
  - rewrite count_sign_changes_cons2; cbn [hd].
    change (last (s1 :: s2 :: rest') 1%Z) with (last (s2 :: rest') 1%Z).
    pose proof (IH ltac:(discriminate) Hrest) as Hrec.
    cbn [hd] in Hrec.
    inversion Hrest as [|? ? Hs2 _]; subst.
    remember (count_sign_changes (s2 :: rest')) as c eqn:Ec.
    assert (E11 : (1 * 1 <? 0)%Z = false) by reflexivity.
    assert (E1n : (1 * (-1) <? 0)%Z = true) by reflexivity.
    assert (En1 : ((-1) * 1 <? 0)%Z = true) by reflexivity.
    assert (Enn : ((-1) * (-1) <? 0)%Z = false) by reflexivity.
    destruct Hs1 as [-> | ->]; destruct Hs2 as [-> | ->];
      rewrite ?E11, ?E1n, ?En1, ?Enn; simpl Nat.add;
      rewrite ?Nat.even_succ, <- ?Nat.negb_even;
      destruct (Nat.even c); cbn [negb] in *; cbv iota in *; lia.
Qed.

(** Triple sign-absorption lemma: if s_left = ±1 and s_right = - s_left,
    then for ANY middle value m in Q, filtering [left, m, right] ++ tail
    gives 1 + count_sign_changes (s_right :: filter_nz_sgn tail)! *)
Lemma triple_opposite_var : forall (l m r : Q) (tail : list Q),
  ~ l == 0 -> ~ r == 0 -> q_sgn r = (- q_sgn l)%Z ->
  count_sign_changes (filter_nz_sgn (l :: m :: r :: tail)) =
  S (count_sign_changes (q_sgn r :: filter_nz_sgn tail)).
Proof.
  intros l m r tail Hl Hr Hopp.
  assert (Hstep : forall (sl sr : Z) (tl : list Z),
    (sl = 1%Z /\ sr = (-1)%Z \/ sl = (-1)%Z /\ sr = 1%Z) ->
    count_sign_changes (sl :: sr :: tl) = S (count_sign_changes (sr :: tl)) /\
    count_sign_changes (sl :: 1%Z :: sr :: tl) = S (count_sign_changes (sr :: tl)) /\
    count_sign_changes (sl :: (-1)%Z :: sr :: tl) = S (count_sign_changes (sr :: tl))).
  { intros sl sr tl [[-> ->] | [-> ->]];
    rewrite !count_sign_changes_cons2;
    change (1 * -1 <? 0)%Z with true;
    change (-1 * 1 <? 0)%Z with true;
    change (1 * 1 <? 0)%Z with false;
    change (-1 * -1 <? 0)%Z with false;
    simpl Nat.add; repeat split; reflexivity. }
  pose proof (Hstep (q_sgn l) (q_sgn r) (filter_nz_sgn tail)) as Hinst;
  destruct (q_sgn_pm1_of_nz l Hl) as [Hsl | Hsl];
  [assert (Hsr : q_sgn r = (-1)%Z) by lia | assert (Hsr : q_sgn r = 1%Z) by lia];
  specialize (Hinst ltac:(auto)); destruct Hinst as [H0 [H1 H2]];
  cbn [filter_nz_sgn]; rewrite Hsl, Hsr in *;
  change (Z.eqb 1 0) with false; change (Z.eqb (-1) 0) with false; cbv iota;
  (destruct (Qeq_dec m 0) as [Hm0 | Hmnz];
   [rewrite (proj2 (q_sgn_zero_iff m) Hm0); change (Z.eqb 0 0) with true; cbv iota; exact H0
   | destruct (q_sgn_pm1_of_nz m Hmnz) as [Hsm | Hsm]; rewrite Hsm;
     change (Z.eqb 1 0) with false; change (Z.eqb (-1) 0) with false; cbv iota;
     first [ exact H1 | exact H2 ]]).
Qed.

(** ★ 2-STEP FIRM-CHAIN INVARIANCE LEMMA (Heine-Borel-free heart of Sturm!):
    If on (x, y), a polynomial list cs has:
      (1) firm head: ~ f(x)==0 /\ ~ f(y)==0 /\ q_sgn(f x) = q_sgn(f y),
      (2) firm last element,
      (3) no two adjacent non-firm elements,
      (4) every interior non-firm element g between f and h has h firm AND q_sgn(h x) = - q_sgn(f x),
    then [sturm_var_chain cs x = sturm_var_chain cs y]! *)
Section FirmChainInvariance.
  Variable x y : Q.
  Definition is_firm_poly (p : QPoly) : Prop :=
    ~ qp_eval p x == 0 /\ ~ qp_eval p y == 0 /\
    q_sgn (qp_eval p x) = q_sgn (qp_eval p y).

  Inductive well_separated_chain : list QPoly -> Prop :=
  | wsc_single : forall f,
      is_firm_poly f -> well_separated_chain [f]
  | wsc_step_firm : forall f g rest,
      is_firm_poly f ->
      well_separated_chain (g :: rest) ->
      well_separated_chain (f :: g :: rest)
  | wsc_step_tiny : forall f g h rest,
      is_firm_poly f ->
      q_sgn (qp_eval h x) = (- q_sgn (qp_eval f x))%Z ->
      well_separated_chain (h :: rest) ->
      well_separated_chain (f :: g :: h :: rest).

  Lemma wsc_head_firm : forall cs : list QPoly,
    well_separated_chain cs ->
    match cs with
    | [] => False
    | f :: _ => is_firm_poly f
    end.
  Proof. intros cs H; inversion H; assumption. Qed.

  Lemma firm_head_filter_cons : forall (f : QPoly) (rest : list QPoly) (z : Q),
    ~ qp_eval f z == 0 ->
    filter_nz_sgn (sturm_eval_list (f :: rest) z) =
    q_sgn (qp_eval f z) :: filter_nz_sgn (sturm_eval_list rest z).
  Proof.
    intros f rest z Hnz. cbn [sturm_eval_list map filter_nz_sgn].
    destruct (Z.eqb (q_sgn (qp_eval f z)) 0) eqn:Ez; [| reflexivity].
    apply Z.eqb_eq in Ez; apply q_sgn_zero_iff in Ez; contradiction.
  Qed.

  Theorem firm_chain_var_eq : forall cs : list QPoly,
    well_separated_chain cs ->
    sturm_var_chain cs x = sturm_var_chain cs y.
  Proof.
    intros cs Hwsc. unfold sturm_var_chain, sign_variations.
    induction Hwsc as [f Hf | f g rest Hf Hw IH | f g h rest Hf Hopp Hw IH].
    - destruct Hf as [Hfx [Hfy Hsgn]].
      rewrite (firm_head_filter_cons f [] x Hfx), (firm_head_filter_cons f [] y Hfy).
      simpl; reflexivity.
    - pose proof (wsc_head_firm _ Hw) as Hg.
      destruct Hf as [Hfx [Hfy Hsgnf]]; destruct Hg as [Hgx [Hgy Hsgng]].
      rewrite (firm_head_filter_cons f (g :: rest) x Hfx),
              (firm_head_filter_cons g rest x Hgx),
              (firm_head_filter_cons f (g :: rest) y Hfy),
              (firm_head_filter_cons g rest y Hgy).
      rewrite !count_sign_changes_cons2.
      rewrite (firm_head_filter_cons g rest x Hgx),
              (firm_head_filter_cons g rest y Hgy) in IH.
      rewrite IH, Hsgnf, Hsgng; reflexivity.
    - pose proof (wsc_head_firm _ Hw) as Hh.
      destruct Hf as [Hfx [Hfy Hsgnf]]; destruct Hh as [Hhx [Hhy Hsgnh]].
      assert (Hoppy : q_sgn (qp_eval h y) = (- q_sgn (qp_eval f y))%Z)
        by (rewrite <- Hsgnh, <- Hsgnf; exact Hopp).
      change (sturm_eval_list (f :: g :: h :: rest) x)
        with (qp_eval f x :: qp_eval g x :: qp_eval h x :: sturm_eval_list rest x).
      change (sturm_eval_list (f :: g :: h :: rest) y)
        with (qp_eval f y :: qp_eval g y :: qp_eval h y :: sturm_eval_list rest y).
      rewrite (triple_opposite_var (qp_eval f x) (qp_eval g x) (qp_eval h x)
                (sturm_eval_list rest x) Hfx Hhx Hopp).
      rewrite (triple_opposite_var (qp_eval f y) (qp_eval g y) (qp_eval h y)
                (sturm_eval_list rest y) Hfy Hhy Hoppy).
      rewrite (firm_head_filter_cons h rest x Hhx),
              (firm_head_filter_cons h rest y Hhy) in IH.
      f_equal; exact IH.
  Qed.
End FirmChainInvariance.


(* ---- 2C. Signed Euclidean Sturm chain, uniform step delta, & local dichotomy ---- *)

Fixpoint sturm_tail (fuel : nat) (a b : QPoly) : list QPoly :=
  match fuel with
  | 0%nat => []
  | S fuel' =>
      if (qp_len b <=? 1)%nat then []
      else
        let r := qp_qred (qp_opp (qp_rem a b)) in
        if (qp_len r =? 0)%nat then []
        else r :: sturm_tail fuel' b r
  end.

Definition sturm_chain_sf (s : QPoly) : list QPoly :=
  let ds := qp_qred (qp_deriv s) in
  s :: ds :: sturm_tail (qp_len ds) s ds.

Definition sturm_chain (p : QPoly) : list QPoly :=
  sturm_chain_sf (qp_squarefree p).

Definition sturm_var (p : QPoly) (x : Q) : nat :=
  sturm_var_chain (sturm_chain p) x.

Definition sturm_root_count (p : QPoly) (a b : Q) : nat :=
  (sturm_var p a - sturm_var p b)%nat.

Inductive adj_coprime : list QPoly -> Prop :=
| adj_cop_nil : adj_coprime []
| adj_cop_one : forall f, adj_coprime [f]
| adj_cop_cons : forall f g rest,
    qp_len (qp_gcd f g) = 1%nat ->
    adj_coprime (g :: rest) ->
    adj_coprime (f :: g :: rest).

Inductive sturm_triples : list QPoly -> Prop :=
| st_nil : sturm_triples []
| st_one : forall f, sturm_triples [f]
| st_two : forall f g, sturm_triples [f; g]
| st_cons : forall f g h rest,
    qp_eq f (qp_sub (qp_mul (qp_div f g) g) h) ->
    sturm_triples (g :: h :: rest) ->
    sturm_triples (f :: g :: h :: rest).

Lemma sturm_tail_invariants : forall (fuel : nat) (a b : QPoly),
  (1 <= qp_len b)%nat ->
  (qp_len b <= fuel)%nat ->
  qp_len (qp_gcd a b) = 1%nat ->
  let cs := a :: b :: sturm_tail fuel a b in
  adj_coprime cs /\
  sturm_triples cs /\
  qp_len (last cs []) = 1%nat.
Proof.
  induction fuel as [|fuel' IH]; intros a b Hb1 Hbf Hcop; [lia |].
  cbn [sturm_tail].
  destruct (qp_len b <=? 1)%nat eqn:Elen1.
  - apply Nat.leb_le in Elen1.
    assert (Hlb1 : qp_len b = 1%nat) by lia.
    repeat split.
    + apply adj_cop_cons; [exact Hcop | constructor].
    + constructor.
    + simpl; exact Hlb1.
  - apply Nat.leb_gt in Elen1.
    set (r := qp_qred (qp_opp (qp_rem a b))).
    pose proof (fp_divmod_spec Q_field Qeq_dec a b (ltac:(lia))) as Hdm.
    assert (Hqr : qp_eq a (qp_add (qp_mul (qp_div a b) b) (qp_rem a b))).
    { unfold qp_div, qp_rem.
      destruct (fp_divmod Q_field Qeq_dec a b) as [q0 r0]; cbn [fst snd] in *.
      exact (proj1 Hdm). }
    assert (Hrem_lt : (qp_len (qp_rem a b) < qp_len b)%nat).
    { unfold qp_rem.
      destruct (fp_divmod Q_field Qeq_dec a b) as [q0 r0]; cbn [snd] in *.
      exact (proj2 Hdm). }
    assert (Hr_eq : qp_eq r (qp_opp (qp_rem a b))) by (unfold r; apply qp_qred_eq).
    assert (Htrip : qp_eq a (qp_sub (qp_mul (qp_div a b) b) r))
      by (rewrite Hr_eq; transitivity (qp_add (qp_mul (qp_div a b) b) (qp_rem a b));
          [exact Hqr | qring]).
    assert (Hcop_br : qp_len (qp_gcd b r) = 1%nat).
    { destruct (qp_coprime_bezout a b Hcop) as [u [v Hbez]].
      apply (qp_bezout_coprime b r (qp_add (qp_mul u (qp_div a b)) v) (qp_opp u)).
      transitivity (qp_add (qp_mul u (qp_sub (qp_mul (qp_div a b) b) r)) (qp_mul v b));
        [qring | rewrite <- Htrip; exact Hbez]. }
    assert (Hr_pos : (1 <= qp_len r)%nat).
    { destruct (qp_len r) as [|dr] eqn:Hlr; [| lia].
      exfalso.
      pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec r) Hlr) as Hr0.
      destruct (qp_coprime_bezout b r Hcop_br) as [ub [vb Hbr]].
      rewrite Hr0 in Hbr.
      assert (Hb_div_1 : qp_divides b [1])
        by (exists ub; qp_norm_hyps; rewrite <- Hbr; qring).
      assert (Hl1 : qp_len [1%Q] = 1%nat)
        by (unfold fp_len; simpl; destruct (Qeq_dec 1 0); [lra | reflexivity]).
      pose proof (qp_divides_len_le b [1%Q] (ltac:(lia)) Hb_div_1); lia. }
    assert (Hr_lt : (qp_len r < qp_len b)%nat).
    { unfold r. rewrite qp_len_qred, (fp_len_opp Q_field Qeq_dec). exact Hrem_lt. }
    destruct (qp_len r =? 0)%nat eqn:Er0; [apply Nat.eqb_eq in Er0; lia |].
    destruct (IH b r Hr_pos (ltac:(lia)) Hcop_br) as [Hadj' [Htr' Hlast']].
    repeat split.
    + apply adj_cop_cons; [exact Hcop | exact Hadj'].
    + apply st_cons; [exact Htrip | exact Htr'].
    + change (last (a :: b :: r :: sturm_tail fuel' b r) [])
        with (last (b :: r :: sturm_tail fuel' b r) []).
      exact Hlast'.
Qed.

Lemma sturm_chain_sf_invariants : forall s : QPoly,
  qp_is_squarefree s ->
  let cs := sturm_chain_sf s in
  adj_coprime cs /\
  sturm_triples cs /\
  qp_len (last cs []) = 1%nat.
Proof.
  intros s [Hs2 Hcop].
  unfold sturm_chain_sf.
  set (ds := qp_qred (qp_deriv s)).
  assert (Hds_pos : (1 <= qp_len ds)%nat).
  { unfold ds. rewrite qp_len_qred.
    destruct (qp_len s) as [|[|d0]] eqn:Hls; [lia | lia |].
    pose proof (qp_len_deriv s d0 Hls); lia. }
  assert (Hcop_ds : qp_len (qp_gcd s ds) = 1%nat).
  { destruct (qp_coprime_bezout s (qp_deriv s) Hcop) as [u [v Hb]].
    apply (qp_bezout_coprime s ds u v).
    unfold ds; rewrite qp_qred_eq; exact Hb. }
  exact (sturm_tail_invariants (qp_len ds) s ds Hds_pos (Nat.le_refl _) Hcop_ds).
Qed.

(* Explicit rational bounds for uniform Sturm step delta *)

Definition q_min (a b : Q) : Q := if q_nonpos (a - b) then a else b.
Definition q_max (a b : Q) : Q := if q_nonpos (a - b) then b else a.

Lemma q_min_le_l : forall a b : Q, q_min a b <= a.
Proof.
  intros a b; unfold q_min; destruct (q_nonpos (a - b)) eqn:E; [lra |].
  destruct (Qlt_le_dec b a) as [Hlt | Hle]; [lra |].
  assert (a - b <= 0) as Hnp by lra; apply q_nonpos_iff in Hnp; rewrite Hnp in E; discriminate.
Qed.

Lemma q_min_le_r : forall a b : Q, q_min a b <= b.
Proof.
  intros a b; unfold q_min; destruct (q_nonpos (a - b)) eqn:E; [apply q_nonpos_iff in E; lra | lra].
Qed.

Lemma q_min_pos : forall a b : Q, 0 < a -> 0 < b -> 0 < q_min a b.
Proof.
  intros a b Ha Hb; unfold q_min; destruct (q_nonpos (a - b)); assumption.
Qed.

Lemma q_max_ge_l : forall a b : Q, a <= q_max a b.
Proof.
  intros a b; unfold q_max; destruct (q_nonpos (a - b)) eqn:E; [apply q_nonpos_iff in E; lra | lra].
Qed.

Lemma q_max_ge_r : forall a b : Q, b <= q_max a b.
Proof.
  intros a b; unfold q_max; destruct (q_nonpos (a - b)) eqn:E; [lra |].
  destruct (Qlt_le_dec b a) as [Hlt | Hle]; [lra |].
  assert (a - b <= 0) as Hnp by lra; apply q_nonpos_iff in Hnp; rewrite Hnp in E; discriminate.
Qed.

Lemma qdiv_exact : forall a b : Q, 0 < b -> b * (a / b) == a.
Proof. intros a b Hb; field; lra. Qed.

Lemma qabs_pos_of_nz : forall x : Q, ~ x == 0 -> 0 < Qabs x.
Proof.
  intros x Hnz.
  destruct (Qlt_le_dec x 0) as [Hn | Hp].
  - rewrite <- Qabs_opp, (Qabs_pos (- x) ltac:(lra)); lra.
  - rewrite (Qabs_pos x Hp); lra.
Qed.

Definition pair_bezout_eta (M : Q) (f g : QPoly) : Q :=
  let '((d, u), v) := qp_egcd f g in
  let c := Qabs (qp_coeff d 0) in
  (c * (1#3)) / (1 + qp_box_bound u M + qp_box_bound v M).

Lemma pair_bezout_eta_spec : forall (M : Q) (f g : QPoly),
  0 <= M ->
  qp_len (qp_gcd f g) = 1%nat ->
  0 < pair_bezout_eta M f g /\
  (forall z : Q, Qabs z <= M ->
    pair_bezout_eta M f g <= Qabs (qp_eval f z) \/
    pair_bezout_eta M f g <= Qabs (qp_eval g z)).
Proof.
  intros M f g HM Hcop.
  unfold pair_bezout_eta, qp_gcd in *.
  pose proof (fp_egcd_spec Q_field Qeq_dec f g) as Heg.
  destruct (fp_egcd Q_field Qeq_dec f g) as [[d u] v]; cbn [fst] in Hcop.
  destruct Heg as [Hbez _]; qp_norm_hyps.
  destruct (fp_len_1_is_const Q_field Qeq_dec d Hcop) as [Hc_nz Hd_c].
  change (~ qp_coeff d 0 == 0) in Hc_nz.
  set (c := Qabs (qp_coeff d 0)).
  pose proof (qabs_pos_of_nz (qp_coeff d 0) Hc_nz) as Hc_pos; fold c in Hc_pos.
  set (B := 1 + qp_box_bound u M + qp_box_bound v M).
  pose proof (qp_box_bound_nonneg u M HM) as Hu0.
  pose proof (qp_box_bound_nonneg v M HM) as Hv0.
  assert (HB : 1 <= B) by (unfold B; lra).
  pose proof (qdiv_exact (c * (1#3)) B ltac:(lra)) as Hdiv.
  set (eta := (c * (1#3)) / B) in *.
  split; [nra |].
  intros z Hz.
  destruct (Qlt_le_dec (Qabs (qp_eval f z)) eta) as [Hflt | Hfge]; [| left; exact Hfge].
  destruct (Qlt_le_dec (Qabs (qp_eval g z)) eta) as [Hglt | Hgge]; [| right; exact Hgge].
  exfalso.
  pose proof (qp_eval_compat _ _ z z Hbez (Qeq_refl z)) as Hev.
  rewrite qp_eval_add, !qp_eval_mul, (qp_eval_compat d [qp_coeff d 0] z z Hd_c (Qeq_refl z)) in Hev.
  cbn [qp_eval] in Hev.
  assert (Hc_eq : c == Qabs (qp_eval u z * qp_eval f z + qp_eval v z * qp_eval g z)).
  { unfold c. symmetry.
    assert (E : qp_eval u z * qp_eval f z + qp_eval v z * qp_eval g z == qp_coeff d 0) by lra.
    sca_qabs_rw E; reflexivity. }
  pose proof (Qabs_triangle (qp_eval u z * qp_eval f z) (qp_eval v z * qp_eval g z)) as Htri.
  rewrite !Qabs_Qmult in Htri.
  pose proof (qp_eval_le_box_bound u M z HM Hz) as Hub.
  pose proof (qp_eval_le_box_bound v M z HM Hz) as Hvb.
  pose proof (Qabs_nonneg (qp_eval u z)); pose proof (Qabs_nonneg (qp_eval v z)).
  pose proof (Qabs_nonneg (qp_eval f z)); pose proof (Qabs_nonneg (qp_eval g z)).
  unfold B in *; nra.
Qed.

Fixpoint chain_pair_eta (M : Q) (cs : list QPoly) : Q :=
  match cs with
  | f :: ((g :: _) as rest) => q_min (pair_bezout_eta M f g) (chain_pair_eta M rest)
  | _ => 1
  end.

Definition chain_eta_min (M : Q) (cs : list QPoly) : Q :=
  q_min (chain_pair_eta M cs) ((1#2) * Qabs (qp_coeff (last cs [1]) 0)).

Fixpoint chain_quot_max (M : Q) (cs : list QPoly) : Q :=
  match cs with
  | f :: ((g :: _ :: _) as rest) =>
      q_max (1 + qp_box_bound (qp_div f g) M) (chain_quot_max M rest)
  | _ => 1
  end.

Fixpoint chain_lip_max (M : Q) (cs : list QPoly) : Q :=
  match cs with
  | [] => 1
  | f :: rest => q_max (qp_lip_const f M) (chain_lip_max M rest)
  end.

Inductive adj_in (f0 g0 : QPoly) : list QPoly -> Prop :=
| adj_in_head : forall rest, adj_in f0 g0 (f0 :: g0 :: rest)
| adj_in_tail : forall h rest, adj_in f0 g0 rest -> adj_in f0 g0 (h :: rest).

Inductive triple_in (f0 g0 h0 : QPoly) : list QPoly -> Prop :=
| triple_in_head : forall rest, triple_in f0 g0 h0 (f0 :: g0 :: h0 :: rest)
| triple_in_tail : forall k rest, triple_in f0 g0 h0 rest -> triple_in f0 g0 h0 (k :: rest).

Lemma chain_pair_eta_spec : forall (M : Q) (cs : list QPoly),
  0 <= M ->
  adj_coprime cs ->
  0 < chain_pair_eta M cs /\
  (forall f g z, adj_in f g cs -> Qabs z <= M ->
    chain_pair_eta M cs <= Qabs (qp_eval f z) \/
    chain_pair_eta M cs <= Qabs (qp_eval g z)).
Proof.
  intros M cs HM Hadj.
  induction Hadj as [|f | f g rest Hcop Hadj' IH].
  - cbn [chain_pair_eta]; split; [lra | intros f g z H; inversion H].
  - cbn [chain_pair_eta]; split; [lra | intros f0 g0 z H; inversion H as [|? ? Hsub]; subst; inversion Hsub].
  - change (chain_pair_eta M (f :: g :: rest))
      with (q_min (pair_bezout_eta M f g) (chain_pair_eta M (g :: rest))).
    destruct (pair_bezout_eta_spec M f g HM Hcop) as [Hp_pos Hp_or].
    destruct IH as [Hih_pos Hih_or].
    split; [apply q_min_pos; assumption |].
    intros f0 g0 z Hin Hz.
    pose proof (q_min_le_l (pair_bezout_eta M f g) (chain_pair_eta M (g :: rest))).
    pose proof (q_min_le_r (pair_bezout_eta M f g) (chain_pair_eta M (g :: rest))).
    inversion Hin as [? | ? ? Hsub]; subst.
    + destruct (Hp_or z Hz); [left | right]; lra.
    + destruct (Hih_or f0 g0 z Hsub Hz); [left | right]; lra.
Qed.

Lemma chain_quot_max_spec : forall (M : Q) (cs : list QPoly),
  0 <= M ->
  sturm_triples cs ->
  1 <= chain_quot_max M cs /\
  (forall f g h z, triple_in f g h cs -> Qabs z <= M ->
    Qabs (qp_eval f z + qp_eval h z) <= chain_quot_max M cs * Qabs (qp_eval g z)).
Proof.
  intros M cs HM Htr.
  induction Htr as [|f | f g | f g h rest Hfg Htr' IH].
  - cbn [chain_quot_max]; split; [lra | intros ? ? ? ? H; inversion H].
  - cbn [chain_quot_max]; split; [lra | intros ? ? ? ? H; inversion H as [|? ? Hsub]; subst; inversion Hsub].
  - cbn [chain_quot_max]; split; [lra | intros ? ? ? ? H; inversion H as [|? ? Hsub]; subst; inversion Hsub as [|? ? Hsub2]; subst; inversion Hsub2].
  - change (chain_quot_max M (f :: g :: h :: rest))
      with (q_max (1 + qp_box_bound (qp_div f g) M) (chain_quot_max M (g :: h :: rest))).
    destruct IH as [Hih1 Hih_bd].
    pose proof (q_max_ge_l (1 + qp_box_bound (qp_div f g) M) (chain_quot_max M (g :: h :: rest))).
    pose proof (q_max_ge_r (1 + qp_box_bound (qp_div f g) M) (chain_quot_max M (g :: h :: rest))).
    split; [lra |].
    intros f0 g0 h0 z Hin Hz.
    inversion Hin as [? | ? ? Hsub]; subst.
    + pose proof (qp_eval_compat _ _ z z Hfg (Qeq_refl z)) as Hev.
      rewrite qp_eval_sub, qp_eval_mul in Hev.
      assert (E : qp_eval f z + qp_eval h z == qp_eval (qp_div f g) z * qp_eval g z) by lra.
      sca_qabs_rw E; rewrite Qabs_Qmult.
      pose proof (qp_eval_le_box_bound (qp_div f g) M z HM Hz).
      pose proof (qp_box_bound_nonneg (qp_div f g) M HM).
      pose proof (Qabs_nonneg (qp_eval g z)).
      nra.
    + pose proof (Hih_bd f0 g0 h0 z Hsub Hz).
      pose proof (Qabs_nonneg (qp_eval g0 z)); nra.
Qed.

Lemma chain_lip_max_spec : forall (M : Q) (cs : list QPoly),
  0 <= M ->
  1 <= chain_lip_max M cs /\
  (forall f : QPoly, In f cs -> qp_lip_const f M <= chain_lip_max M cs).
Proof.
  intros M cs HM.
  induction cs as [|f rest [H1 Hbd]]; simpl.
  - split; [lra | intros _ []].
  - pose proof (q_max_ge_l (qp_lip_const f M) (chain_lip_max M rest)).
    pose proof (q_max_ge_r (qp_lip_const f M) (chain_lip_max M rest)).
    split; [lra |].
    intros g [<- | Hin]; [lra | specialize (Hbd g Hin); lra].
Qed.

Definition sturm_step_delta (p : QPoly) (a b : Q) : Q :=
  let s := qp_squarefree p in
  let cs := sturm_chain_sf s in
  let M := box_radius a b in
  let eta := chain_eta_min M cs in
  let Qm := chain_quot_max M cs in
  let eps_s := eta / (4 * Qm) in
  let Lm := q_max (chain_lip_max M cs) (1 + 2 * qp_slope_lip s M) in
  Qred (eps_s / (2 * Lm)).

(** Key suffix builder: any suffix starting at an element >= eps_s is a [well_separated_chain]! *)
Lemma sturm_suffix_well_separated :
  forall (n : nat) (tl : list QPoly) (x y eta Qm eps_s : Q),
    (length tl <= n)%nat ->
    tl <> [] ->
    0 < eta ->
    1 <= Qm ->
    eps_s == eta / (4 * Qm) ->
    (forall f g, adj_in f g tl -> eta <= Qabs (qp_eval f x) \/ eta <= Qabs (qp_eval g x)) ->
    (forall f g h, triple_in f g h tl -> Qabs (qp_eval f x + qp_eval h x) <= Qm * Qabs (qp_eval g x)) ->
    eta <= Qabs (qp_eval (last tl []) x) ->
    (forall f, In f tl -> Qabs (qp_eval f y - qp_eval f x) <= (1#2) * eps_s) ->
    eps_s <= Qabs (qp_eval (hd [] tl) x) ->
    well_separated_chain x y tl.
Proof.
  induction n as [|n' IH]; intros tl x y eta Qm eps_s Hlen Hne Heta HQm Heps Hadj Htr Hlast Hlip Hhd.
  - destruct tl; [congruence | simpl in Hlen; lia].
  - pose proof (qdiv_exact eta (4 * Qm) ltac:(lra)) as Hdiv.
    assert (Heps_pos : 0 < eps_s) by nra.
    assert (Heps_le : eps_s <= (1#4) * eta) by nra.
    destruct tl as [|f rest]; [congruence |].
    cbn [hd] in Hhd.
    assert (Hf_firm : is_firm_poly x y f).
    { unfold is_firm_poly.
      apply (q_sgn_same_of_near (qp_eval f x) (qp_eval f y) eps_s Heps_pos Hhd).
      exact (Hlip f (or_introl eq_refl)). }
    destruct rest as [|g rest'].
    + exact (wsc_single x y f Hf_firm).
    + destruct (Qlt_le_dec (Qabs (qp_eval g x)) eps_s) as [Hg_sm | Hg_lg].
      * (* g is tiny at x: rest' cannot be empty, and next element h is large with opposite sign! *)
        destruct rest' as [|h rest''].
        -- exfalso. change (last [f; g] []) with g in Hlast. lra.
        -- assert (Hf_eta : eta <= Qabs (qp_eval f x)).
           { destruct (Hadj f g (adj_in_head f g (h :: rest''))) as [Hfe | Hge]; [exact Hfe | lra]. }
           pose proof (Htr f g h (triple_in_head f g h rest'')) as Hsum.
           assert (Hsum_bd : Qabs (qp_eval f x + qp_eval h x) <= (1#4) * eta)
             by (pose proof (Qabs_nonneg (qp_eval g x)); nra).
           apply Qabs_Qle_condition in Hsum_bd.
           assert (Hh_and_opp : eps_s <= Qabs (qp_eval h x) /\
                                q_sgn (qp_eval h x) = (- q_sgn (qp_eval f x))%Z).
           { destruct (Qlt_le_dec (qp_eval f x) 0) as [Hf_neg | Hf_nn].
             - assert (Hfx_hi : qp_eval f x <= - eta)
                 by (rewrite <- Qabs_opp, (Qabs_pos (- qp_eval f x) ltac:(lra)) in Hf_eta; lra).
               assert (Hhx_lo : (3#4) * eta <= qp_eval h x) by lra.
               split.
               + rewrite (Qabs_pos (qp_eval h x) ltac:(lra)); lra.
               + rewrite (proj2 (q_sgn_neg_iff (qp_eval f x)) Hf_neg),
                         (proj2 (q_sgn_pos_iff (qp_eval h x)) ltac:(lra)); reflexivity.
             - rewrite (Qabs_pos (qp_eval f x) Hf_nn) in Hf_eta.
               assert (Hhx_hi : qp_eval h x <= - ((3#4) * eta)) by lra.
               split.
               + rewrite <- Qabs_opp, (Qabs_pos (- qp_eval h x) ltac:(lra)); lra.
               + rewrite (proj2 (q_sgn_pos_iff (qp_eval f x)) ltac:(lra)),
                         (proj2 (q_sgn_neg_iff (qp_eval h x)) ltac:(lra)); reflexivity. }
           destruct Hh_and_opp as [Hh_lg Hopp].
           apply (wsc_step_tiny x y f g h rest'' Hf_firm Hopp).
           apply (IH (h :: rest'') x y eta Qm eps_s
                    ltac:(simpl in Hlen |- *; lia) ltac:(discriminate) Heta HQm Heps).
           ++ intros f0 g0 H0; apply Hadj, adj_in_tail, adj_in_tail, H0.
           ++ intros f0 g0 h0 H0; apply Htr, triple_in_tail, triple_in_tail, H0.
           ++ exact Hlast.
           ++ intros f0 H0; apply Hlip; right; right; exact H0.
           ++ exact Hh_lg.
      * apply (wsc_step_firm x y f g rest' Hf_firm).
        apply (IH (g :: rest') x y eta Qm eps_s
                 ltac:(simpl in Hlen |- *; lia) ltac:(discriminate) Heta HQm Heps).
        -- intros f0 g0 H0; apply Hadj, adj_in_tail, H0.
        -- intros f0 g0 h0 H0; apply Htr, triple_in_tail, H0.
        -- exact Hlast.
        -- intros f0 H0; apply Hlip; right; exact H0.
        -- exact Hg_lg.
Qed.

Lemma last_nonempty_irrel : forall (A : Type) (l : list A) (d1 d2 : A),
  l <> [] -> last l d1 = last l d2.
Proof.
  intros A l d1 d2 Hne.
  destruct l as [|x xs]; [congruence | clear Hne].
  revert x; induction xs as [|y ys IH]; intro x; [reflexivity |].
  change (last (x :: y :: ys) d1) with (last (y :: ys) d1).
  change (last (x :: y :: ys) d2) with (last (y :: ys) d2).
  exact (IH y).
Qed.

Lemma sturm_params_spec : forall (p : QPoly) (a b : Q),
  (2 <= qp_len p)%nat ->
  let s := qp_squarefree p in
  let cs := sturm_chain_sf s in
  let M := box_radius a b in
  let eta := chain_eta_min M cs in
  let Qm := chain_quot_max M cs in
  let eps_s := eta / (4 * Qm) in
  let Lm := q_max (chain_lip_max M cs) (1 + 2 * qp_slope_lip s M) in
  let delta := sturm_step_delta p a b in
  0 < eta /\ 1 <= Qm /\ 0 < eps_s /\ 1 <= Lm /\ 0 < delta /\
  delta == eps_s / (2 * Lm) /\
  (forall f g z, adj_in f g cs -> Qabs z <= M ->
    eta <= Qabs (qp_eval f z) \/ eta <= Qabs (qp_eval g z)) /\
  (forall f g h z, triple_in f g h cs -> Qabs z <= M ->
    Qabs (qp_eval f z + qp_eval h z) <= Qm * Qabs (qp_eval g z)) /\
  (forall z, eta <= Qabs (qp_eval (last cs []) z)) /\
  (forall f, In f cs -> qp_lip_const f M <= Lm) /\
  1 + 2 * qp_slope_lip s M <= Lm.
Proof.
  intros p a b Hp2; cbv zeta.
  set (s := qp_squarefree p).
  set (cs := sturm_chain_sf s).
  set (M := box_radius a b).
  set (eta := chain_eta_min M cs).
  set (Qm := chain_quot_max M cs).
  set (eps_s := eta / (4 * Qm)).
  set (Lm := q_max (chain_lip_max M cs) (1 + 2 * qp_slope_lip s M)).
  set (delta := sturm_step_delta p a b).
  pose proof (proj1 (qp_squarefree_is_squarefree p Hp2)) as Hsf; fold s in Hsf.
  destruct (sturm_chain_sf_invariants s Hsf) as [Hadj [Htr Hlast]].
  fold cs in Hadj, Htr, Hlast.
  assert (HM : 0 <= M) by (unfold M; pose proof (box_radius_pos a b); lra).
  destruct (chain_pair_eta_spec M cs HM Hadj) as [Hpe_pos Hpe_or].
  destruct (chain_quot_max_spec M cs HM Htr) as [HQm1 HQm_bd]; fold Qm in HQm1, HQm_bd.
  destruct (chain_lip_max_spec M cs HM) as [HLm1 HLm_bd].
  assert (Hcs_ne : cs <> []) by (unfold cs, sturm_chain_sf; discriminate).
  pose proof (last_nonempty_irrel QPoly cs [1] [] Hcs_ne) as Hlast_eq.
  destruct (fp_len_1_is_const Q_field Qeq_dec (last cs []) Hlast) as [Hc_nz Hc_const].
  change (~ qp_coeff (last cs []) 0 == 0) in Hc_nz.
  set (c0 := Qabs (qp_coeff (last cs []) 0)).
  pose proof (qabs_pos_of_nz (qp_coeff (last cs []) 0) Hc_nz) as Hc0_pos; fold c0 in Hc0_pos.
  assert (Heta_pos : 0 < eta).
  { unfold eta, chain_eta_min; rewrite Hlast_eq; fold c0.
    apply q_min_pos; [exact Hpe_pos | lra]. }
  assert (Heta_le1 : eta <= chain_pair_eta M cs)
    by (unfold eta, chain_eta_min; apply q_min_le_l).
  assert (Heta_le2 : eta <= (1#2) * c0)
    by (unfold eta, chain_eta_min; rewrite Hlast_eq; fold c0; apply q_min_le_r).
  pose proof (qdiv_exact eta (4 * Qm) ltac:(lra)) as Heps_div; fold eps_s in Heps_div.
  assert (Heps_pos : 0 < eps_s) by nra.
  pose proof (q_max_ge_l (chain_lip_max M cs) (1 + 2 * qp_slope_lip s M)) as HLm_l; fold Lm in HLm_l.
  pose proof (q_max_ge_r (chain_lip_max M cs) (1 + 2 * qp_slope_lip s M)) as HLm_r; fold Lm in HLm_r.
  assert (HLm_ge1 : 1 <= Lm) by lra.
  assert (Hdelta_eq : delta == eps_s / (2 * Lm))
    by (unfold delta, sturm_step_delta; fold s cs M eta Qm eps_s Lm; apply Qred_correct).
  pose proof (qdiv_exact eps_s (2 * Lm) ltac:(lra)) as Hdel_div.
  assert (Hdelta_pos : 0 < delta) by nra.
  repeat split; try assumption.
  - intros f g z Hin Hz; destruct (Hpe_or f g z Hin Hz); [left | right]; lra.
  - intro z.
    pose proof (qp_eval_compat (last cs []) [qp_coeff (last cs []) 0] z z Hc_const (Qeq_refl z)) as Hev.
    cbn [qp_eval] in Hev.
    assert (E : qp_eval (last cs []) z == qp_coeff (last cs []) 0) by lra.
    sca_qabs_rw E; fold c0; lra.
  - intros f Hin; specialize (HLm_bd f Hin); lra.
Qed.

Lemma sturm_step_delta_pos : forall (p : QPoly) (a b : Q),
  (2 <= qp_len p)%nat ->
  0 < sturm_step_delta p a b.
Proof.
  intros p a b Hp2.
  pose proof (sturm_params_spec p a b Hp2) as Hsp; cbv zeta in Hsp.
  destruct Hsp as [_ [_ [_ [_ [Hd _]]]]]; exact Hd.
Qed.

(** Double-zero impossibility on [a, b] within distance <= sturm_step_delta:
    if x < y in [a, b] with y - x <= sturm_step_delta p a b and sf(p)(x) == 0,
    then sf(p)(y) CANNOT be 0! *)
Lemma sturm_non_double_zero : forall (p : QPoly) (a b x y : Q),
  (2 <= qp_len p)%nat ->
  a <= x -> x < y -> y <= b ->
  y - x <= sturm_step_delta p a b ->
  qp_eval (qp_squarefree p) x == 0 ->
  ~ qp_eval (qp_squarefree p) y == 0.
Proof.
  intros p a b x y Hp2 Hax Hxy Hyb Hstep Hsx0 Hsy0.
  pose proof (sturm_params_spec p a b Hp2) as Hpar; cbv zeta in Hpar.
  set (s := qp_squarefree p) in *.
  set (cs := sturm_chain_sf s) in *.
  set (M := box_radius a b) in *.
  set (eta := chain_eta_min M cs) in *.
  set (Qm := chain_quot_max M cs) in *.
  set (eps_s := eta / (4 * Qm)) in *.
  set (Lm := q_max (chain_lip_max M cs) (1 + 2 * qp_slope_lip s M)) in *.
  set (delta := sturm_step_delta p a b) in *.
  destruct Hpar as [Heta [HQm [Heps [HLm [Hdel [Hdel_eq [Hadj [_ [_ [_ Hsl_le]]]]]]]]]].
  assert (HM : 0 <= M) by (unfold M; pose proof (box_radius_pos a b); lra).
  pose proof (in_interval_abs_le_radius a b x Hax ltac:(lra)) as HxM.
  pose proof (in_interval_abs_le_radius a b y ltac:(lra) Hyb) as HyM.
  set (ds := qp_qred (qp_deriv s)).
  assert (Hadj_sds : adj_in s ds cs)
    by (unfold cs, sturm_chain_sf; fold ds; apply adj_in_head).
  assert (Hsx_abs0 : Qabs (qp_eval s x) == 0)
    by (sca_qabs_rw Hsx0; rewrite Qabs_pos; lra).
  assert (Hds_eta : eta <= Qabs (qp_eval (qp_deriv s) x)).
  { destruct (Hadj s ds x Hadj_sds HxM) as [Hse | Hdse]; [lra |].
    unfold ds in Hdse.
    rewrite (qp_eval_compat _ _ x x (qp_qred_eq (qp_deriv s)) (Qeq_refl x)) in Hdse.
    exact Hdse. }
  pose proof (qp_div_diff_near_deriv s M x y x HM HxM HyM HxM) as Hnear.
  rewrite (Qabs_pos (y - x)) in Hnear by lra.
  assert (Hxx0 : Qabs (x - x) == 0)
    by (assert (Ex : x - x == 0) by qring; sca_qabs_rw Ex; rewrite Qabs_pos; lra).
  rewrite Hxx0 in Hnear.
  pose proof (qdiv_exact eta (4 * Qm) ltac:(lra)) as Heps_div; fold eps_s in Heps_div.
  pose proof (qdiv_exact eps_s (2 * Lm) ltac:(lra)) as Hdel_div.
  pose proof (qp_slope_lip_nonneg s M HM) as Hsl0.
  assert (Hnear_bd : Qabs (qp_div_diff s y x - qp_eval (qp_deriv s) x) <= (1#2) * eta) by nra.
  assert (Htri : Qabs (qp_eval (qp_deriv s) x) <=
                 Qabs (qp_div_diff s y x - qp_eval (qp_deriv s) x) + Qabs (qp_div_diff s y x)).
  { assert (E : qp_eval (qp_deriv s) x ==
                - (qp_div_diff s y x - qp_eval (qp_deriv s) x) + qp_div_diff s y x) by qring.
    sca_qabs_rw E; eapply Qle_trans; [apply Qabs_triangle | rewrite Qabs_opp; lra]. }
  assert (Hdd_pos : (1#2) * eta <= Qabs (qp_div_diff s y x)) by lra.
  pose proof (qp_eval_diff_factor s y x) as Hfac.
  rewrite Hsx0, Hsy0 in Hfac.
  assert (Hzprod : Qabs ((y - x) * qp_div_diff s y x) == 0)
    by (assert (Ez : (y - x) * qp_div_diff s y x == 0) by lra;
        sca_qabs_rw Ez; rewrite Qabs_pos; lra).
  rewrite Qabs_Qmult, (Qabs_pos (y - x) ltac:(lra)) in Hzprod.
  nra.
Qed.

(** ★★ LOCAL STURM DICHOTOMY ON ANY SUBINTERVAL [x, y] <= sturm_step_delta:
    (1) Same sign sf(p)(x)*sf(p)(y) > 0 => V(x) = V(y) and NO root of p on [x, y];
    (2) Opposite sign sf(p)(x)*sf(p)(y) < 0 => V(x) = S (V(y)) and [alg_bisect (sf p) x y]
        is the UNIQUE (up to [process_equiv]) root of p on [x, y], strictly inside (x, y)! *)
Theorem sturm_local_dichotomy : forall (p : QPoly) (a b x y : Q),
  (2 <= qp_len p)%nat ->
  a <= x -> x < y -> y <= b ->
  y - x <= sturm_step_delta p a b ->
  ~ qp_eval (qp_squarefree p) x == 0 ->
  ~ qp_eval (qp_squarefree p) y == 0 ->
  let s := qp_squarefree p in
  (0 < qp_eval s x * qp_eval s y ->
     sturm_var p x = sturm_var p y /\
     (forall R : PC.RealProcess, ~ gives_alg_root p x y R)) /\
  (qp_eval s x * qp_eval s y < 0 ->
     sturm_var p x = S (sturm_var p y) /\
     PC.is_Cauchy (alg_bisect s x y) /\
     gives_alg_root p x y (alg_bisect s x y) /\
     (exists (gap : Q) (N : nat),
        0 < gap /\ forall n : nat, (N <= n)%nat ->
          x + gap <= alg_bisect s x y n /\ alg_bisect s x y n <= y - gap) /\
     (forall R : PC.RealProcess,
        gives_alg_root p x y R ->
        PC.is_Cauchy R /\ PC.process_equiv R (alg_bisect s x y))).
Proof.
  intros p a b x y Hp2 Hax Hxy Hyb Hstep Hsx_nz Hsy_nz; cbv zeta.
  pose proof (sturm_params_spec p a b Hp2) as Hpar; cbv zeta in Hpar.
  set (s := qp_squarefree p) in *.
  set (cs := sturm_chain_sf s) in *.
  set (M := box_radius a b) in *.
  set (eta := chain_eta_min M cs) in *.
  set (Qm := chain_quot_max M cs) in *.
  set (eps_s := eta / (4 * Qm)) in *.
  set (Lm := q_max (chain_lip_max M cs) (1 + 2 * qp_slope_lip s M)) in *.
  set (delta := sturm_step_delta p a b) in *.
  destruct Hpar as [Heta [HQm [Heps [HLm [Hdel [Hdel_eq [Hadj [Htr [Hlast [Hlip_cs Hsl_le]]]]]]]]]].
  assert (HM : 0 <= M) by (unfold M; pose proof (box_radius_pos a b); lra).
  pose proof (in_interval_abs_le_radius a b x Hax ltac:(lra)) as HxM.
  pose proof (in_interval_abs_le_radius a b y ltac:(lra) Hyb) as HyM.
  pose proof (qdiv_exact eta (4 * Qm) ltac:(lra)) as Heps_div; fold eps_s in Heps_div.
  pose proof (qdiv_exact eps_s (2 * Lm) ltac:(lra)) as Hdel_div.
  assert (Hlip_step : forall f : QPoly, In f cs ->
    Qabs (qp_eval f y - qp_eval f x) <= (1#2) * eps_s).
  { intros f Hin.
    pose proof (qp_eval_lipschitz f M y x HM HyM HxM) as Hlf.
    rewrite (Qabs_pos (y - x) ltac:(lra)) in Hlf.
    pose proof (Hlip_cs f Hin); nra. }
  set (ds := qp_qred (qp_deriv s)).
  set (tl := sturm_tail (qp_len ds) s ds).
  assert (Hcs_def : cs = s :: ds :: tl) by reflexivity.
  (* Case split on |s(x)| >= eps_s vs |s(x)| < eps_s *)
  destruct (Qlt_le_dec (Qabs (qp_eval s x)) eps_s) as [Hsx_sm | Hsx_lg].
  - (* Case B: |s(x)| < eps_s => |ds(x)| >= eta, sep_slope holds on [x, y], ds::tl is firm-chain! *)
    assert (Hds_eta : eta <= Qabs (qp_eval ds x)).
    { destruct (Hadj s ds x ltac:(rewrite Hcs_def; apply adj_in_head) HxM) as [Hse | Hdse];
        [nra | exact Hdse]. }
    assert (Hderiv_eta : eta <= Qabs (qp_eval (qp_deriv s) x)).
    { unfold ds in Hds_eta.
      rewrite (qp_eval_compat _ _ x x (qp_qred_eq (qp_deriv s)) (Qeq_refl x)) in Hds_eta.
      exact Hds_eta. }
    assert (Hwsc_tail : well_separated_chain x y (ds :: tl)).
    { apply (sturm_suffix_well_separated (length (ds :: tl)) (ds :: tl) x y eta Qm eps_s
               (Nat.le_refl _) ltac:(discriminate) Heta HQm (Qeq_refl _)).
      - intros f0 g0 H0; apply (Hadj f0 g0 x); [rewrite Hcs_def; apply adj_in_tail, H0 | exact HxM].
      - intros f0 g0 h0 H0; apply (Htr f0 g0 h0 x); [rewrite Hcs_def; apply triple_in_tail, H0 | exact HxM].
      - assert (El : last (ds :: tl) [] = last cs []) by (rewrite Hcs_def; reflexivity).
        rewrite El; apply Hlast.
      - intros f0 H0; apply Hlip_step; rewrite Hcs_def; right; exact H0.
      - cbn [hd]; nra. }
    pose proof (firm_chain_var_eq x y (ds :: tl) Hwsc_tail) as Hvar_tail.
    pose proof (wsc_head_firm x y (ds :: tl) Hwsc_tail) as [Hdsx_nz [Hdsy_nz Hds_sgn]].
    (* Uniform slope control & sign alignment with ds(x) across ALL u, v in [x, y] *)
    assert (Hdd_ctrl : forall u v : Q,
      x <= u -> u <= y -> x <= v -> v <= y ->
      (1#2) * eta <= Qabs (qp_div_diff s u v) /\
      q_sgn (qp_div_diff s u v) = q_sgn (qp_eval ds x)).
    { intros u v Hxu Huy Hxv Hvy.
      pose proof (in_interval_abs_le_radius a b u ltac:(lra) ltac:(lra)) as HuM.
      pose proof (in_interval_abs_le_radius a b v ltac:(lra) ltac:(lra)) as HvM.
      pose proof (qp_div_diff_near_deriv s M x u v HM HxM HuM HvM) as Hnear.
      rewrite (Qabs_pos (u - x) ltac:(lra)), (Qabs_pos (v - x) ltac:(lra)) in Hnear.
      pose proof (qp_slope_lip_nonneg s M HM) as Hsl0.
      assert (Hnear_eta : Qabs (qp_div_diff s u v - qp_eval (qp_deriv s) x) <= (1#2) * eta) by nra.
      assert (Htri : Qabs (qp_eval (qp_deriv s) x) <=
                     Qabs (qp_div_diff s u v - qp_eval (qp_deriv s) x) + Qabs (qp_div_diff s u v)).
      { assert (E : qp_eval (qp_deriv s) x ==
                    - (qp_div_diff s u v - qp_eval (qp_deriv s) x) + qp_div_diff s u v) by qring.
        sca_qabs_rw E; eapply Qle_trans; [apply Qabs_triangle | rewrite Qabs_opp; lra]. }
      split; [lra |].
      destruct (q_sgn_same_of_near (qp_eval (qp_deriv s) x) (qp_div_diff s u v) eta Heta Hderiv_eta Hnear_eta)
        as [_ [_ Hsgn_dd]].
      rewrite <- Hsgn_dd.
      symmetry; apply q_sgn_wd; unfold ds; apply qp_eval_compat; [apply qp_qred_eq | reflexivity]. }
    assert (Hsep_xy : sep_slope s x y ((1#2) * eta)).
    { split; [lra | intros u v Hxu Huy Hxv Hvy; exact (proj1 (Hdd_ctrl u v Hxu Huy Hxv Hvy))]. }
    (* Unfold sturm_var p at x and y via head s and ds *)
    assert (Hvar_expand : forall z : Q,
      ~ qp_eval s z == 0 -> ~ qp_eval ds z == 0 ->
      sturm_var p z =
      ((if (q_sgn (qp_eval s z) * q_sgn (qp_eval ds z) <? 0)%Z then 1%nat else 0%nat) +
       sturm_var_chain (ds :: tl) z)%nat).
    { intros z Hsz Hdsz.
      unfold sturm_var, sturm_chain, sturm_var_chain, sign_variations.
      fold s ds tl; fold cs; rewrite Hcs_def.
      rewrite (firm_head_filter_cons s (ds :: tl) z Hsz),
              (firm_head_filter_cons ds tl z Hdsz),
              count_sign_changes_cons2.
      reflexivity. }
    split.
    + (* Same sign s(x)*s(y) > 0 *)
      intro Hsame.
      assert (Hs_sgn : q_sgn (qp_eval s x) = q_sgn (qp_eval s y)).
      { destruct (Qlt_le_dec 0 (qp_eval s x)) as [Hsxp | Hsxn].
        - assert (0 < qp_eval s y) by nra.
          rewrite (proj2 (q_sgn_pos_iff (qp_eval s x)) Hsxp),
                  (proj2 (q_sgn_pos_iff (qp_eval s y)) ltac:(lra)); reflexivity.
        - assert (qp_eval s x < 0) by lra.
          assert (qp_eval s y < 0) by nra.
          rewrite (proj2 (q_sgn_neg_iff (qp_eval s x)) ltac:(lra)),
                  (proj2 (q_sgn_neg_iff (qp_eval s y)) ltac:(lra)); reflexivity. }
      split.
      * rewrite (Hvar_expand x Hsx_nz Hdsx_nz), (Hvar_expand y Hsy_nz Hdsy_nz).
        rewrite Hs_sgn, Hds_sgn, Hvar_tail; reflexivity.
      * (* No root on [x, y] by strict monotonicity between s(x) and s(y)! *)
        intros R Hroot.
        apply (gives_alg_root_iff_squarefree p x y R Hp2) in Hroot; fold s in Hroot.
        destruct Hroot as [Hbox Hres].
        set (m_end := q_min (Qabs (qp_eval s x)) (Qabs (qp_eval s y))).
        pose proof (qabs_pos_of_nz (qp_eval s x) Hsx_nz) as Hsx_pos.
        pose proof (qabs_pos_of_nz (qp_eval s y) Hsy_nz) as Hsy_pos.
        assert (Hm_end : 0 < m_end) by (unfold m_end; apply q_min_pos; assumption).
        destruct (Hres m_end Hm_end) as [N HN].
        pose proof (HN N (Nat.le_refl N)) as Hrn_lt.
        destruct (Hbox N) as [Hxrn Hrny].
        pose proof (qp_eval_diff_factor s (R N) x) as Hfx.
        pose proof (qp_eval_diff_factor s y (R N)) as Hfy.
        pose proof (proj2 (Hdd_ctrl (R N) x Hxrn Hrny (Qle_refl x) ltac:(lra))) as Hsg1.
        pose proof (proj2 (Hdd_ctrl y (R N) ltac:(lra) (Qle_refl y) Hxrn Hrny)) as Hsg2.
        pose proof (q_min_le_l (Qabs (qp_eval s x)) (Qabs (qp_eval s y))) as Hml; fold m_end in Hml.
        pose proof (q_min_le_r (Qabs (qp_eval s x)) (Qabs (qp_eval s y))) as Hmr; fold m_end in Hmr.
        destruct (q_sgn_pm1_of_nz (qp_eval ds x) Hdsx_nz) as [Hdsp | Hdsn].
        -- rewrite Hdsp in Hsg1, Hsg2.
           pose proof (proj1 (q_sgn_pos_iff _) Hsg1) as Hd1.
           pose proof (proj1 (q_sgn_pos_iff _) Hsg2) as Hd2.
           assert (Hmono : qp_eval s x <= qp_eval s (R N) /\ qp_eval s (R N) <= qp_eval s y) by nra.
           destruct (Qlt_le_dec 0 (qp_eval s x)) as [Hp0 | Hn0].
           ++ rewrite (Qabs_pos (qp_eval s x) ltac:(lra)) in Hml.
              rewrite (Qabs_pos (qp_eval s (R N)) ltac:(lra)) in Hrn_lt; lra.
           ++ assert (qp_eval s y < 0) by nra.
              rewrite <- Qabs_opp, (Qabs_pos (- qp_eval s y) ltac:(lra)) in Hmr.
              rewrite <- Qabs_opp, (Qabs_pos (- qp_eval s (R N)) ltac:(lra)) in Hrn_lt; lra.
        -- rewrite Hdsn in Hsg1, Hsg2.
           pose proof (proj1 (q_sgn_neg_iff _) Hsg1) as Hd1.
           pose proof (proj1 (q_sgn_neg_iff _) Hsg2) as Hd2.
           assert (Hmono : qp_eval s y <= qp_eval s (R N) /\ qp_eval s (R N) <= qp_eval s x) by nra.
           destruct (Qlt_le_dec 0 (qp_eval s x)) as [Hp0 | Hn0].
           ++ assert (0 < qp_eval s y) by nra.
              rewrite (Qabs_pos (qp_eval s y) ltac:(lra)) in Hmr.
              rewrite (Qabs_pos (qp_eval s (R N)) ltac:(lra)) in Hrn_lt; lra.
           ++ rewrite <- Qabs_opp, (Qabs_pos (- qp_eval s x) ltac:(lra)) in Hml.
              rewrite <- Qabs_opp, (Qabs_pos (- qp_eval s (R N)) ltac:(lra)) in Hrn_lt; lra.
    + (* Opposite sign s(x)*s(y) < 0 *)
      intro Hopp.
      assert (Hvar_drop : sturm_var p x = S (sturm_var p y)).
      { rewrite (Hvar_expand x Hsx_nz Hdsx_nz), (Hvar_expand y Hsy_nz Hdsy_nz), Hvar_tail, <- Hds_sgn.
        pose proof (qp_eval_diff_factor s y x) as Hfac.
        pose proof (proj2 (Hdd_ctrl y x ltac:(lra) (Qle_refl y) (Qle_refl x) ltac:(lra))) as Hsg_yx.
        destruct (q_sgn_pm1_of_nz (qp_eval ds x) Hdsx_nz) as [Hdsp | Hdsn].
        - rewrite Hdsp in Hsg_yx |- *.
          pose proof (proj1 (q_sgn_pos_iff _) Hsg_yx) as Hdd_pos.
          assert (Hs_inc : qp_eval s x < qp_eval s y) by nra.
          assert (Hsx_neg : qp_eval s x < 0) by nra.
          assert (Hsy_pos : 0 < qp_eval s y) by nra.
          rewrite (proj2 (q_sgn_neg_iff (qp_eval s x)) Hsx_neg),
                  (proj2 (q_sgn_pos_iff (qp_eval s y)) Hsy_pos).
          change ((-1) * 1 <? 0)%Z with true; change (1 * 1 <? 0)%Z with false; simpl; reflexivity.
        - rewrite Hdsn in Hsg_yx |- *.
          pose proof (proj1 (q_sgn_neg_iff _) Hsg_yx) as Hdd_neg.
          assert (Hs_dec : qp_eval s y < qp_eval s x) by nra.
          assert (Hsx_pos : 0 < qp_eval s x) by nra.
          assert (Hsy_neg : qp_eval s y < 0) by nra.
          rewrite (proj2 (q_sgn_pos_iff (qp_eval s x)) Hsx_pos),
                  (proj2 (q_sgn_neg_iff (qp_eval s y)) Hsy_neg).
          change (1 * (-1) <? 0)%Z with true; change ((-1) * (-1) <? 0)%Z with false; simpl; reflexivity. }
      destruct (alg_bisect_gives_root s x y ltac:(lra) ltac:(lra)) as [Hbc Hbr_s].
      pose proof (proj2 (gives_alg_root_iff_squarefree p x y (alg_bisect s x y) Hp2) Hbr_s) as Hbr_p.
      split; [exact Hvar_drop | split; [exact Hbc | split; [exact Hbr_p | split]]].
      * (* Interior gap from endpoints x and y *)
        destruct Hbr_s as [HboxR HresR].
        pose proof (qabs_pos_of_nz (qp_eval s x) Hsx_nz) as Hsx_pos.
        pose proof (qabs_pos_of_nz (qp_eval s y) Hsy_nz) as Hsy_pos.
        set (c_end := (1#2) * q_min (Qabs (qp_eval s x)) (Qabs (qp_eval s y))).
        assert (Hc_pos : 0 < c_end)
          by (unfold c_end; pose proof (q_min_pos _ _ Hsx_pos Hsy_pos); lra).
        set (gap := c_end / Lm).
        pose proof (qdiv_exact c_end Lm ltac:(lra)) as Hgap_div; fold gap in Hgap_div.
        assert (Hgap_pos : 0 < gap) by nra.
        destruct (HresR c_end Hc_pos) as [N HN].
        exists gap, N; split; [exact Hgap_pos |].
        intros n Hn.
        destruct (HboxR n) as [Hxrn Hrny].
        pose proof (in_interval_abs_le_radius a b (alg_bisect s x y n) ltac:(lra) ltac:(lra)) as HrnM.
        pose proof (HN n Hn) as Hrn_sm.
        assert (Hs_in_cs : In s cs) by (rewrite Hcs_def; left; reflexivity).
        pose proof (Hlip_cs s Hs_in_cs) as Hls_le.
        pose proof (qp_eval_lipschitz s M (alg_bisect s x y n) x HM HrnM HxM) as Hlx.
        pose proof (qp_eval_lipschitz s M y (alg_bisect s x y n) HM HyM HrnM) as Hly.
        rewrite (Qabs_pos (alg_bisect s x y n - x) ltac:(lra)) in Hlx.
        rewrite (Qabs_pos (y - alg_bisect s x y n) ltac:(lra)) in Hly.
        assert (Htri_x : Qabs (qp_eval s x) <=
                         Qabs (qp_eval s (alg_bisect s x y n) - qp_eval s x) +
                         Qabs (qp_eval s (alg_bisect s x y n))).
        { assert (Ex : qp_eval s x ==
                       - (qp_eval s (alg_bisect s x y n) - qp_eval s x) +
                       qp_eval s (alg_bisect s x y n)) by qring.
          sca_qabs_rw Ex; eapply Qle_trans; [apply Qabs_triangle | rewrite Qabs_opp; lra]. }
        assert (Htri_y : Qabs (qp_eval s y) <=
                         Qabs (qp_eval s y - qp_eval s (alg_bisect s x y n)) +
                         Qabs (qp_eval s (alg_bisect s x y n))).
        { assert (Ey : qp_eval s y ==
                       (qp_eval s y - qp_eval s (alg_bisect s x y n)) +
                       qp_eval s (alg_bisect s x y n)) by qring.
          sca_qabs_rw Ey; apply Qabs_triangle. }
        pose proof (q_min_le_l (Qabs (qp_eval s x)) (Qabs (qp_eval s y))) as Hminl.
        pose proof (q_min_le_r (Qabs (qp_eval s x)) (Qabs (qp_eval s y))) as Hminr.
        assert (Hc_le_x : 2 * c_end <= Qabs (qp_eval s x)) by (unfold c_end; lra).
        assert (Hc_le_y : 2 * c_end <= Qabs (qp_eval s y)) by (unfold c_end; lra).
        clearbody c_end gap Lm M s; clear -HLm Hgap_div Hgap_pos Hxrn Hrny Hrn_sm Hls_le Hlx Hly Htri_x Htri_y Hc_le_x Hc_le_y.
        nra.
      * (* Automatic Cauchy & uniqueness for ANY process R with gives_alg_root p x y R *)
        intros R Hrp.
        apply (gives_alg_root_iff_squarefree p x y R Hp2) in Hrp; fold s in Hrp.
        split.
        -- exact (alg_root_auto_Cauchy s x y ((1#2) * eta) R Hsep_xy Hrp).
        -- exact (alg_root_unique_class s x y ((1#2) * eta) R (alg_bisect s x y) Hsep_xy Hrp Hbr_s).
  - (* Case A: eps_s <= |s(x)| => whole cs is firm-chain, s(x)*s(y) > 0, no roots on [x, y]! *)
    assert (Hwsc_cs : well_separated_chain x y cs).
    { apply (sturm_suffix_well_separated (length cs) cs x y eta Qm eps_s
               (Nat.le_refl _) ltac:(rewrite Hcs_def; discriminate) Heta HQm (Qeq_refl _)).
      - intros f0 g0 H0; exact (Hadj f0 g0 x H0 HxM).
      - intros f0 g0 h0 H0; exact (Htr f0 g0 h0 x H0 HxM).
      - apply Hlast.
      - exact Hlip_step.
      - rewrite Hcs_def; cbn [hd]; exact Hsx_lg. }
    pose proof (firm_chain_var_eq x y cs Hwsc_cs) as Hvar_eq.
    assert (Hs_firm : is_firm_poly x y s)
      by (pose proof (wsc_head_firm x y cs Hwsc_cs) as Hh; rewrite Hcs_def in Hh; exact Hh).
    destruct Hs_firm as [_ [_ Hs_sgn]].
    assert (Hs_same_prod : 0 < qp_eval s x * qp_eval s y).
    { destruct (q_sgn_pm1_of_nz (qp_eval s x) Hsx_nz) as [Hp0 | Hn0].
      - pose proof (proj1 (q_sgn_pos_iff _) Hp0).
        rewrite Hp0 in Hs_sgn; symmetry in Hs_sgn; pose proof (proj1 (q_sgn_pos_iff _) Hs_sgn); nra.
      - pose proof (proj1 (q_sgn_neg_iff _) Hn0).
        rewrite Hn0 in Hs_sgn; symmetry in Hs_sgn; pose proof (proj1 (q_sgn_neg_iff _) Hs_sgn); nra. }
    split.
    + intros _. split.
      * unfold sturm_var, sturm_chain; fold s cs; exact Hvar_eq.
      * intros R Hrp.
        apply (gives_alg_root_iff_squarefree p x y R Hp2) in Hrp; fold s in Hrp.
        destruct Hrp as [Hbox Hres].
        destruct (Hres ((1#2) * eps_s) ltac:(lra)) as [N HN].
        pose proof (HN N (Nat.le_refl N)) as HsmN.
        destruct (Hbox N) as [Hxrn Hrny].
        pose proof (in_interval_abs_le_radius a b (R N) ltac:(lra) ltac:(lra)) as HrnM.
        assert (Hs_in_cs : In s cs) by (rewrite Hcs_def; left; reflexivity).
        pose proof (Hlip_cs s Hs_in_cs) as Hls_le.
        pose proof (qp_eval_lipschitz s M (R N) x HM HrnM HxM) as Hlx.
        rewrite (Qabs_pos (R N - x) ltac:(lra)) in Hlx.
        assert (Hrn_x_le : R N - x <= delta) by lra.
        assert (Htri : Qabs (qp_eval s x) <=
                       Qabs (qp_eval s (R N) - qp_eval s x) + Qabs (qp_eval s (R N))).
        { assert (E : qp_eval s x == - (qp_eval s (R N) - qp_eval s x) + qp_eval s (R N)) by qring.
          sca_qabs_rw E; eapply Qle_trans; [apply Qabs_triangle | rewrite Qabs_opp; lra]. }
        nra.
    + intro Hopp; lra.
Qed.


(* ---- 2D. Executable Sturm mesh, root isolator, global theorem, & vm_compute counts ---- *)

Definition q_ceil_nat (r : Q) : nat :=
  Z.to_nat (Qnum r / Z.pos (Qden r) + 2)%Z.

Lemma q_ceil_nat_gt : forall r : Q,
  r < inject_Z (Z.of_nat (q_ceil_nat r)).
Proof.
  intro r. unfold q_ceil_nat.
  destruct r as [rn rd]; simpl Qnum; simpl Qden.
  pose proof (Z.div_mod rn (Z.pos rd) ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound rn (Z.pos rd) ltac:(lia)) as Hmod.
  set (q := (rn / Z.pos rd)%Z) in *.
  set (rm := (rn mod Z.pos rd)%Z) in *.
  unfold inject_Z, Qlt; simpl.
  destruct (Z_le_gt_dec 0 (q + 2)) as [Hnn | Hneg].
  - rewrite Z2Nat.id by exact Hnn. nia.
  - replace (Z.to_nat (q + 2)) with 0%nat by lia. simpl; nia.
Qed.

Fixpoint sturm_partition_aux (fuel : nat) (s : QPoly) (delta x b : Q) : list (Q * Q) :=
  match fuel with
  | 0%nat => [(x, b)]
  | S fuel' =>
      if q_nonpos (b - x - delta) then [(x, b)]
      else
        let m1 := Qred (x + (1#2) * delta) in
        let m2 := Qred (x + (3#4) * delta) in
        let c := if Qeq_bool (qp_eval s m1) 0 then m2 else m1 in
        (x, c) :: sturm_partition_aux fuel' s delta c b
  end.

Definition sturm_partition (p : QPoly) (a b : Q) : list (Q * Q) :=
  let s := qp_squarefree p in
  let delta := sturm_step_delta p a b in
  let fuel := q_ceil_nat ((b - a) / ((1#2) * delta)) in
  sturm_partition_aux fuel s delta a b.

Fixpoint sturm_roots_from_boxes (s : QPoly) (ivs : list (Q * Q)) : list PC.RealProcess :=
  match ivs with
  | [] => []
  | (x, y) :: rest =>
      if q_nonpos (qp_eval s x * qp_eval s y)
      then alg_bisect s x y :: sturm_roots_from_boxes s rest
      else sturm_roots_from_boxes s rest
  end.

Definition sturm_isolate_roots (p : QPoly) (a b : Q) : list PC.RealProcess :=
  sturm_roots_from_boxes (qp_squarefree p) (sturm_partition p a b).

Definition proc_strictly_lt (R1 R2 : PC.RealProcess) : Prop :=
  exists (gap : Q) (N : nat),
    0 < gap /\ forall n : nat, (N <= n)%nat -> R1 n + gap <= R2 n.

Inductive strictly_ordered_procs : list PC.RealProcess -> Prop :=
| sop_nil : strictly_ordered_procs []
| sop_cons : forall R rest,
    Forall (proc_strictly_lt R) rest ->
    strictly_ordered_procs rest ->
    strictly_ordered_procs (R :: rest).

Inductive valid_sturm_mesh (p : QPoly) (a b : Q) : Q -> Q -> list (Q * Q) -> Prop :=
| vsm_single : forall x y,
    a <= x -> x < y -> y <= b ->
    y - x <= sturm_step_delta p a b ->
    ~ qp_eval (qp_squarefree p) x == 0 ->
    ~ qp_eval (qp_squarefree p) y == 0 ->
    valid_sturm_mesh p a b x y [(x, y)]
| vsm_cons : forall x c y rest,
    a <= x -> x < c -> c < y -> y <= b ->
    c - x <= sturm_step_delta p a b ->
    ~ qp_eval (qp_squarefree p) x == 0 ->
    ~ qp_eval (qp_squarefree p) c == 0 ->
    valid_sturm_mesh p a b c y rest ->
    valid_sturm_mesh p a b x y ((x, c) :: rest).

Lemma sturm_partition_aux_valid :
  forall (fuel : nat) (p : QPoly) (a b x : Q),
    (2 <= qp_len p)%nat ->
    a <= x -> x < b ->
    b - x <= ((1#2) * sturm_step_delta p a b) * inject_Z (Z.of_nat fuel) ->
    ~ qp_eval (qp_squarefree p) x == 0 ->
    ~ qp_eval (qp_squarefree p) b == 0 ->
    valid_sturm_mesh p a b x b
      (sturm_partition_aux fuel (qp_squarefree p) (sturm_step_delta p a b) x b).
Proof.
  induction fuel as [|fuel' IH]; intros p a b x Hp2 Hax Hxb Hfuel Hsx Hsb.
  - pose proof (sturm_step_delta_pos p a b Hp2) as Hdel.
    simpl Z.of_nat in Hfuel; change (inject_Z 0) with 0 in Hfuel.
    exfalso; nra.
  - pose proof (sturm_step_delta_pos p a b Hp2) as Hdel.
    set (s := qp_squarefree p) in *.
    set (delta := sturm_step_delta p a b) in *.
    cbn [sturm_partition_aux].
    destruct (q_nonpos (b - x - delta)) eqn:Estop.
    + apply q_nonpos_iff in Estop.
      apply vsm_single; [exact Hax | exact Hxb | lra | fold delta; lra | exact Hsx | exact Hsb].
    + assert (Hgt_del : delta < b - x).
      { destruct (Qlt_le_dec delta (b - x)) as [Hgt | Hle]; [exact Hgt |].
        assert (Hnp : b - x - delta <= 0) by lra.
        apply q_nonpos_iff in Hnp; rewrite Hnp in Estop; discriminate. }
      set (m1 := Qred (x + (1#2) * delta)).
      set (m2 := Qred (x + (3#4) * delta)).
      assert (Hm1_eq : m1 == x + (1#2) * delta) by (unfold m1; apply Qred_correct).
      assert (Hm2_eq : m2 == x + (3#4) * delta) by (unfold m2; apply Qred_correct).
      assert (HS_inj : inject_Z (Z.of_nat (S fuel')) == 1 + inject_Z (Z.of_nat fuel'))
        by (rewrite Nat2Z.inj_succ, <- Z.add_1_l, inject_Z_plus; reflexivity).
      rewrite HS_inj in Hfuel.
      destruct (Qeq_bool (qp_eval s m1) 0) eqn:Em1.
      * apply Qeq_bool_iff in Em1.
        assert (Hm2_nz : ~ qp_eval s m2 == 0).
        { apply (sturm_non_double_zero p a b m1 m2 Hp2);
            [lra | lra | lra | fold delta; lra | exact Em1]. }
        apply (vsm_cons p a b x m2 b);
          [exact Hax | lra | lra | lra | fold delta; lra | exact Hsx | exact Hm2_nz |].
        apply (IH p a b m2 Hp2 ltac:(lra) ltac:(lra));
          [fold delta; clearbody delta s m1 m2; nra | exact Hm2_nz | exact Hsb].
      * apply Qeq_bool_neq in Em1.
        apply (vsm_cons p a b x m1 b);
          [exact Hax | lra | lra | lra | fold delta; lra | exact Hsx | exact Em1 |].
        apply (IH p a b m1 Hp2 ltac:(lra) ltac:(lra));
          [fold delta; clearbody delta s m1 m2; nra | exact Em1 | exact Hsb].
Qed.

Lemma sturm_partition_valid : forall (p : QPoly) (a b : Q),
  (2 <= qp_len p)%nat ->
  a < b ->
  ~ qp_eval p a == 0 ->
  ~ qp_eval p b == 0 ->
  valid_sturm_mesh p a b a b (sturm_partition p a b).
Proof.
  intros p a b Hp2 Hab Hpa Hpb.
  pose proof (proj2 (qp_squarefree_is_squarefree p Hp2) a) as Hiff_a.
  pose proof (proj2 (qp_squarefree_is_squarefree p Hp2) b) as Hiff_b.
  assert (Hsa : ~ qp_eval (qp_squarefree p) a == 0) by tauto.
  assert (Hsb : ~ qp_eval (qp_squarefree p) b == 0) by tauto.
  pose proof (sturm_step_delta_pos p a b Hp2) as Hdel.
  set (delta := sturm_step_delta p a b) in *.
  unfold sturm_partition; fold delta.
  set (r := (b - a) / ((1#2) * delta)).
  pose proof (q_ceil_nat_gt r) as Hgt.
  pose proof (qdiv_exact (b - a) ((1#2) * delta) ltac:(lra)) as Hdiv; fold r in Hdiv.
  apply (sturm_partition_aux_valid (q_ceil_nat r) p a b a Hp2 (Qle_refl a) Hab);
    [fold delta; clearbody delta r; nra | exact Hsa | exact Hsb].
Qed.

Lemma gives_alg_root_widen : forall (p : QPoly) (a1 b1 a2 b2 : Q) (R : PC.RealProcess),
  a2 <= a1 -> b1 <= b2 ->
  gives_alg_root p a1 b1 R ->
  gives_alg_root p a2 b2 R.
Proof.
  intros p a1 b1 a2 b2 R Ha Hb [Hbox Hres].
  split; [intro n; specialize (Hbox n); lra | exact Hres].
Qed.

Lemma proc_equiv_sym : forall R1 R2 : PC.RealProcess,
  PC.process_equiv R1 R2 -> PC.process_equiv R2 R1.
Proof.
  intros R1 R2 Heq eps Heps.
  destruct (Heq eps Heps) as [N HN]; exists N; intros n Hn.
  assert (E : R2 n - R1 n == - (R1 n - R2 n)) by qring.
  sca_qabs_rw E; rewrite Qabs_opp; exact (HN n Hn).
Qed.

Lemma proc_equiv_trans : forall R1 R2 R3 : PC.RealProcess,
  PC.process_equiv R1 R2 -> PC.process_equiv R2 R3 -> PC.process_equiv R1 R3.
Proof.
  intros R1 R2 R3 H12 H23 eps Heps.
  destruct (H12 ((1#2) * eps) ltac:(lra)) as [N1 HN1].
  destruct (H23 ((1#2) * eps) ltac:(lra)) as [N2 HN2].
  exists (Nat.max N1 N2); intros n Hn.
  pose proof (HN1 n ltac:(lia)); pose proof (HN2 n ltac:(lia)).
  assert (E : R1 n - R3 n == (R1 n - R2 n) + (R2 n - R3 n)) by qring.
  sca_qabs_rw E; pose proof (Qabs_triangle (R1 n - R2 n) (R2 n - R3 n)); lra.
Qed.

(** Constructive splitting of any Cauchy root process across a non-root cut point c *)
Lemma cauchy_root_split_at_nonroot : forall (p : QPoly) (x c y : Q) (R : PC.RealProcess),
  (2 <= qp_len p)%nat ->
  x < c -> c < y ->
  ~ qp_eval (qp_squarefree p) c == 0 ->
  PC.is_Cauchy R ->
  gives_alg_root p x y R ->
  (exists Rl : PC.RealProcess,
     PC.is_Cauchy Rl /\ gives_alg_root p x c Rl /\ PC.process_equiv R Rl) \/
  (exists Rr : PC.RealProcess,
     PC.is_Cauchy Rr /\ gives_alg_root p c y Rr /\ PC.process_equiv R Rr).
Proof.
  intros p x c y R Hp2 Hxc Hcy Hsc_nz Hcau Hrp.
  set (s := qp_squarefree p) in *.
  pose proof (proj1 (gives_alg_root_iff_squarefree p x y R Hp2) Hrp) as [Hbox Hres]; fold s in Hres.
  set (M := box_radius x y).
  assert (HM : 0 <= M) by (unfold M; pose proof (box_radius_pos x y); lra).
  pose proof (in_interval_abs_le_radius x y c ltac:(lra) ltac:(lra)) as HcM.
  set (L := qp_lip_const s M).
  pose proof (qp_lip_const_pos s M HM) as HL1; fold L in HL1.
  pose proof (qabs_pos_of_nz (qp_eval s c) Hsc_nz) as Hsc_pos.
  set (eta_c := (1#2) * Qabs (qp_eval s c)).
  assert (Heta_c : 0 < eta_c) by (unfold eta_c; lra).
  set (rad := eta_c / L).
  pose proof (qdiv_exact eta_c L ltac:(lra)) as Hrad_div; fold rad in Hrad_div.
  assert (Hrad_pos : 0 < rad) by (clearbody L rad eta_c; nra).
  destruct (Hres eta_c Heta_c) as [N1 HN1].
  destruct (Hcau rad Hrad_pos) as [N2 HN2].
  set (N0 := Nat.max N1 N2).
  assert (Haway : forall n : nat, (N0 <= n)%nat -> rad <= Qabs (R n - c)).
  { intros n Hn.
    destruct (Hbox n) as [Hxn Hny].
    pose proof (in_interval_abs_le_radius x y (R n) Hxn Hny) as HrnM.
    pose proof (qp_eval_lipschitz s M (R n) c HM HrnM HcM) as Hlip; fold L in Hlip.
    pose proof (HN1 n ltac:(unfold N0 in Hn; lia)) as Hsm.
    assert (Htri : Qabs (qp_eval s c) <=
                   Qabs (qp_eval s (R n) - qp_eval s c) + Qabs (qp_eval s (R n))).
    { assert (E : qp_eval s c == - (qp_eval s (R n) - qp_eval s c) + qp_eval s (R n)) by qring.
      sca_qabs_rw E; eapply Qle_trans; [apply Qabs_triangle | rewrite Qabs_opp; lra]. }
    assert (Hge_eta : eta_c <= Qabs (qp_eval s (R n) - qp_eval s c)) by (unfold eta_c in *; lra).
    clearbody L rad eta_c M s; nra. }
  pose proof (Haway N0 (Nat.le_refl N0)) as H0_away.
  destruct (Qlt_le_dec (R N0) c) as [Hleft | Hright].
  - left.
    assert (HR0_hi : R N0 <= c - rad)
      by (rewrite <- Qabs_opp, (Qabs_pos (- (R N0 - c)) ltac:(lra)) in H0_away; lra).
    assert (Hall_l : forall n : nat, (N0 <= n)%nat -> R n <= c).
    { intros n Hn.
      pose proof (HN2 n N0 ltac:(unfold N0 in Hn; lia) ltac:(unfold N0; lia)) as Hnear.
      apply Qlt_le_weak in Hnear; apply Qabs_Qle_condition in Hnear; lra. }
    set (Rl := fun n : nat => if q_nonpos (R n - c) then R n else c).
    assert (HRl_eq : forall n : nat, (N0 <= n)%nat -> Rl n == R n).
    { intros n Hn; unfold Rl.
      assert (Hnp : R n - c <= 0) by (pose proof (Hall_l n Hn); lra).
      apply q_nonpos_iff in Hnp; rewrite Hnp; reflexivity. }
    exists Rl. split; [| split].
    + intros eps Heps.
      destruct (Hcau eps Heps) as [Nc HNc].
      exists (Nat.max N0 Nc); intros k l Hk Hl.
      assert (E : Rl k - Rl l == R k - R l)
        by (rewrite (HRl_eq k ltac:(lia)), (HRl_eq l ltac:(lia)); reflexivity).
      sca_qabs_rw E; apply HNc; lia.
    + apply (proj2 (gives_alg_root_iff_squarefree p x c Rl Hp2)); fold s.
      split.
      * intro n; unfold Rl; destruct (Hbox n) as [Hxn Hny].
        destruct (q_nonpos (R n - c)) eqn:Enp; [apply q_nonpos_iff in Enp; lra | lra].
      * intros eps Heps; destruct (Hres eps Heps) as [Nr HNr].
        exists (Nat.max N0 Nr); intros n Hn.
        assert (E : qp_eval s (Rl n) == qp_eval s (R n))
          by (apply qp_eval_wd_x, HRl_eq; lia).
        sca_qabs_rw E; apply HNr; lia.
    + intros eps Heps; exists N0; intros n Hn.
      assert (E : R n - Rl n == 0) by (rewrite (HRl_eq n Hn); qring).
      sca_qabs_rw E; rewrite Qabs_pos; lra.
  - right.
    assert (HR0_lo : c + rad <= R N0)
      by (rewrite (Qabs_pos (R N0 - c) ltac:(lra)) in H0_away; lra).
    assert (Hall_r : forall n : nat, (N0 <= n)%nat -> c <= R n).
    { intros n Hn.
      pose proof (HN2 n N0 ltac:(unfold N0 in Hn; lia) ltac:(unfold N0; lia)) as Hnear.
      apply Qlt_le_weak in Hnear; apply Qabs_Qle_condition in Hnear; lra. }
    set (Rr := fun n : nat => if q_nonpos (c - R n) then R n else c).
    assert (HRr_eq : forall n : nat, (N0 <= n)%nat -> Rr n == R n).
    { intros n Hn; unfold Rr.
      assert (Hnp : c - R n <= 0) by (pose proof (Hall_r n Hn); lra).
      apply q_nonpos_iff in Hnp; rewrite Hnp; reflexivity. }
    exists Rr. split; [| split].
    + intros eps Heps.
      destruct (Hcau eps Heps) as [Nc HNc].
      exists (Nat.max N0 Nc); intros k l Hk Hl.
      assert (E : Rr k - Rr l == R k - R l)
        by (rewrite (HRr_eq k ltac:(lia)), (HRr_eq l ltac:(lia)); reflexivity).
      sca_qabs_rw E; apply HNc; lia.
    + apply (proj2 (gives_alg_root_iff_squarefree p c y Rr Hp2)); fold s.
      split.
      * intro n; unfold Rr; destruct (Hbox n) as [Hxn Hny].
        destruct (q_nonpos (c - R n)) eqn:Enp; [apply q_nonpos_iff in Enp; lra | lra].
      * intros eps Heps; destruct (Hres eps Heps) as [Nr HNr].
        exists (Nat.max N0 Nr); intros n Hn.
        assert (E : qp_eval s (Rr n) == qp_eval s (R n))
          by (apply qp_eval_wd_x, HRr_eq; lia).
        sca_qabs_rw E; apply HNr; lia.
    + intros eps Heps; exists N0; intros n Hn.
      assert (E : R n - Rr n == 0) by (rewrite (HRr_eq n Hn); qring).
      sca_qabs_rw E; rewrite Qabs_pos; lra.
Qed.

(** Unified induction over any [valid_sturm_mesh] *)
Lemma sturm_mesh_master :
  forall (p : QPoly) (a b x y : Q) (ivs : list (Q * Q)),
    (2 <= qp_len p)%nat ->
    valid_sturm_mesh p a b x y ivs ->
    let s := qp_squarefree p in
    let roots := sturm_roots_from_boxes s ivs in
    (sturm_var p y <= sturm_var p x)%nat /\
    length roots = (sturm_var p x - sturm_var p y)%nat /\
    Forall (fun R =>
      PC.is_Cauchy R /\
      gives_alg_root p x y R /\
      (exists (gap : Q) (N : nat),
         0 < gap /\ forall n : nat, (N <= n)%nat -> x + gap <= R n /\ R n <= y - gap)) roots /\
    strictly_ordered_procs roots /\
    (forall R : PC.RealProcess,
       PC.is_Cauchy R -> gives_alg_root p x y R ->
       exists R0 : PC.RealProcess, In R0 roots /\ PC.process_equiv R R0).
Proof.
  intros p a b x y ivs Hp2 Hmesh; cbv zeta.
  set (s := qp_squarefree p).
  induction Hmesh as [x y Hax Hxy Hyb Hstep Hsx Hsy
                    | x c y rest Hax Hxc Hcy Hyb Hstep Hsx Hsc Hmesh' IH].
  - cbn [sturm_roots_from_boxes].
    pose proof (sturm_local_dichotomy p a b x y Hp2 Hax Hxy Hyb Hstep Hsx Hsy) as Hloc.
    cbv zeta in Hloc; fold s in Hloc, Hsx, Hsy.
    destruct Hloc as [Hsame Hopp].
    destruct (q_nonpos (qp_eval s x * qp_eval s y)) eqn:Esign.
    + apply q_nonpos_iff in Esign.
      assert (Hlt0 : qp_eval s x * qp_eval s y < 0).
      { destruct (Qlt_le_dec (qp_eval s x * qp_eval s y) 0) as [Hl | Hg]; [exact Hl |].
        exfalso; assert (qp_eval s x * qp_eval s y == 0) as H0 by lra.
        destruct (Qmult_integral _ _ H0); contradiction. }
      destruct (Hopp Hlt0) as [Hvar [Hcau [Hrp [Hgap Huniq]]]].
      split; [lia | split; [simpl; lia | split; [| split]]].
      * constructor; [exact (conj Hcau (conj Hrp Hgap)) | constructor].
      * constructor; [constructor | constructor].
      * intros R _ HR.
        exists (alg_bisect s x y); split; [left; reflexivity | exact (proj2 (Huniq R HR))].
    + assert (Hgt0 : 0 < qp_eval s x * qp_eval s y).
      { destruct (Qlt_le_dec 0 (qp_eval s x * qp_eval s y)) as [Hg | Hl]; [exact Hg |].
        apply q_nonpos_iff in Hl; rewrite Hl in Esign; discriminate. }
      destruct (Hsame Hgt0) as [Hvar Hnoroot].
      split; [lia | split; [simpl; lia | split; [constructor | split; [constructor |]]]].
      intros R _ HR; exfalso; exact (Hnoroot R HR).
  - cbn [sturm_roots_from_boxes].
    pose proof (sturm_local_dichotomy p a b x c Hp2 Hax Hxc ltac:(lra) Hstep Hsx Hsc) as Hloc.
    cbv zeta in Hloc; fold s in Hloc, Hsx, Hsc.
    destruct Hloc as [Hsame Hopp].
    destruct IH as [Hvy_c [Hlen_r [Hall_r [Hord_r Hcomp_r]]]].
    set (r_rest := sturm_roots_from_boxes s rest) in *.
    assert (Hall_widen : Forall (fun R =>
      PC.is_Cauchy R /\
      gives_alg_root p x y R /\
      (exists (gap : Q) (N : nat),
         0 < gap /\ forall n : nat, (N <= n)%nat -> x + gap <= R n /\ R n <= y - gap)) r_rest).
    { eapply Forall_impl; [| exact Hall_r].
      intros R [HcR [HrR [g2 [N2 [Hg2 HN2]]]]]; split; [exact HcR | split].
      - exact (gives_alg_root_widen p c y x y R ltac:(lra) (Qle_refl y) HrR).
      - exists g2, N2; split; [exact Hg2 | intros n Hn; specialize (HN2 n Hn); lra]. }
    destruct (q_nonpos (qp_eval s x * qp_eval s c)) eqn:Esign.
    + apply q_nonpos_iff in Esign.
      assert (Hlt0 : qp_eval s x * qp_eval s c < 0).
      { destruct (Qlt_le_dec (qp_eval s x * qp_eval s c) 0) as [Hl | Hg]; [exact Hl |].
        exfalso; assert (qp_eval s x * qp_eval s c == 0) as H0 by lra.
        destruct (Qmult_integral _ _ H0); contradiction. }
      destruct (Hopp Hlt0) as [Hvar [Hcau1 [Hrp1 [[g1 [N1 [Hg1 HN1]]] Huniq1]]]].
      split; [lia | split; [simpl; lia | split; [| split]]].
      * constructor; [| exact Hall_widen].
        split; [exact Hcau1 | split; [exact (gives_alg_root_widen p x c x y _ (Qle_refl x) ltac:(lra) Hrp1) |]].
        exists g1, N1; split; [exact Hg1 | intros n Hn; specialize (HN1 n Hn); lra].
      * constructor; [| exact Hord_r].
        eapply Forall_impl; [| exact Hall_r].
        intros R2 [_ [_ [g2 [N2 [Hg2 HN2]]]]].
        exists (g1 + g2), (Nat.max N1 N2); split; [lra |].
        intros n Hn; pose proof (HN1 n ltac:(lia)); pose proof (HN2 n ltac:(lia)); lra.
      * intros R HcR HrR.
        destruct (cauchy_root_split_at_nonroot p x c y R Hp2 Hxc Hcy Hsc HcR HrR)
          as [[Rl [HcRl [HrRl HeqRl]]] | [Rr [HcRr [HrRr HeqRr]]]].
        -- exists (alg_bisect s x c); split; [left; reflexivity |].
           exact (proc_equiv_trans R Rl (alg_bisect s x c) HeqRl (proj2 (Huniq1 Rl HrRl))).
        -- destruct (Hcomp_r Rr HcRr HrRr) as [R0 [Hin0 Heq0]].
           exists R0; split; [right; exact Hin0 | exact (proc_equiv_trans R Rr R0 HeqRr Heq0)].
    + assert (Hgt0 : 0 < qp_eval s x * qp_eval s c).
      { destruct (Qlt_le_dec 0 (qp_eval s x * qp_eval s c)) as [Hg | Hl]; [exact Hg |].
        apply q_nonpos_iff in Hl; rewrite Hl in Esign; discriminate. }
      destruct (Hsame Hgt0) as [Hvar Hnoroot].
      split; [lia | split; [lia | split; [exact Hall_widen | split; [exact Hord_r |]]]].
      intros R HcR HrR.
      destruct (cauchy_root_split_at_nonroot p x c y R Hp2 Hxc Hcy Hsc HcR HrR)
        as [[Rl [_ [HrRl _]]] | [Rr [HcRr [HrRr HeqRr]]]].
      * exfalso; exact (Hnoroot Rl HrRl).
      * destruct (Hcomp_r Rr HcRr HrRr) as [R0 [Hin0 Heq0]].
        exists R0; split; [exact Hin0 | exact (proc_equiv_trans R Rr R0 HeqRr Heq0)].
Qed.

(** ★★★ CONSTRUCTIVE EUCLIDEAN STURM ROOT-COUNTING & ISOLATION THEOREM (III-A & XI-B):
    For ANY nonconstant polynomial P in Q[x] (even with multiple roots!) and ANY
    rational interval [a, b] (a < b) with P(a) != 0 and P(b) != 0:
      (1) V(b) <= V(a);
      (2) [sturm_isolate_roots P a b] returns EXACTLY V(a) - V(b) processes;
      (3) Every returned process is Cauchy and converges to a root of P in [a, b];
      (4) Returned processes are strictly ordered with uniform rational Cauchy gaps;
      (5) EVERY Cauchy root process of P on [a, b] is [process_equiv] to one of them! *)
Theorem sturm_theorem_complete : forall (p : QPoly) (a b : Q),
  (2 <= qp_len p)%nat ->
  a < b ->
  ~ qp_eval p a == 0 ->
  ~ qp_eval p b == 0 ->
  (sturm_var p b <= sturm_var p a)%nat /\
  length (sturm_isolate_roots p a b) = sturm_root_count p a b /\
  Forall (fun R => PC.is_Cauchy R /\ gives_alg_root p a b R) (sturm_isolate_roots p a b) /\
  strictly_ordered_procs (sturm_isolate_roots p a b) /\
  (forall R : PC.RealProcess,
     PC.is_Cauchy R ->
     gives_alg_root p a b R ->
     exists R0 : PC.RealProcess,
       In R0 (sturm_isolate_roots p a b) /\ PC.process_equiv R R0).
Proof.
  intros p a b Hp2 Hab Hpa Hpb.
  pose proof (sturm_partition_valid p a b Hp2 Hab Hpa Hpb) as Hmesh.
  pose proof (sturm_mesh_master p a b a b (sturm_partition p a b) Hp2 Hmesh) as Hmas.
  cbv zeta in Hmas.
  unfold sturm_isolate_roots, sturm_root_count.
  destruct Hmas as [Hle [Hlen [Hall [Hord Hcomp]]]].
  split; [exact Hle | split; [exact Hlen | split; [| split; [exact Hord | exact Hcomp]]]].
  eapply Forall_impl; [| exact Hall].
  intros R [Hc [Hr _]]; exact (conj Hc Hr).
Qed.

(* Concrete executable vm_compute Sturm root-count verifications *)

(** 1. x^2 - 2 on [-3, 3]: exactly 2 real roots (-sqrt 2 and +sqrt 2) *)
Example sturm_count_sqrt2_all :
  sturm_root_count [-(2); 0; 1] (-(3)) 3 = 2%nat.
Proof. vm_compute. reflexivity. Qed.

(** 2. x^2 - 2 on [0, 3]: unique positive root +sqrt 2 *)
Example sturm_count_sqrt2_pos :
  sturm_root_count [-(2); 0; 1] 0 3 = 1%nat.
Proof. vm_compute. reflexivity. Qed.

(** 3. Golden ratio polynomial x^2 - x - 1 on [-2, 2]: 2 real roots *)
Example sturm_count_golden :
  sturm_root_count [-(1); -(1); 1] (-(2)) 2 = 2%nat.
Proof. vm_compute. reflexivity. Qed.

(** 4. Cube root of 2 polynomial x^3 - 2 on [-3, 3]: unique real root cbrt(2) *)
Example sturm_count_cbrt2 :
  sturm_root_count [-(2); 0; 0; 1] (-(3)) 3 = 1%nat.
Proof. vm_compute. reflexivity. Qed.

(** 5. Casus irreducibilis x^3 - 3x + 1 on [-3, 3]: all 3 roots real! *)
Example sturm_count_casus_irreducibilis :
  sturm_root_count [1; -(3); 0; 1] (-(3)) 3 = 3%nat.
Proof. vm_compute. reflexivity. Qed.

(** 6. Abel-Ruffini quintic x^5 - 6x + 3 on [-3, 3]: exactly 3 real roots! *)
Example sturm_count_quintic_x5m6x3 :
  sturm_root_count [3; -(6); 0; 0; 0; 1] (-(3)) 3 = 3%nat.
Proof. vm_compute. reflexivity. Qed.

(** 7. Purely imaginary roots x^2 + 1 on [-10, 10]: 0 real roots *)
Example sturm_count_x2_plus_1 :
  sturm_root_count [1; 0; 1] (-(10)) 10 = 0%nat.
Proof. vm_compute. reflexivity. Qed.

(** 8. Multiple-root polynomial (x^2 - 2)^2 = x^4 - 4x^2 + 4 on [-3, 3]:
       2 distinct real roots (multiplicity-free via squarefree reduction)! *)
Example sturm_count_multiple_x2m2_sq :
  sturm_root_count [4; 0; -(4); 0; 1] (-(3)) 3 = 2%nat.
Proof. vm_compute. reflexivity. Qed.


(* ===================================================================== *)
(*  PART III: CONSTRUCTIVE RESULTANTS / BIVARIATE QUOTIENT ANNIHILATION  *)
(*            AND SUBFIELD CLOSURE OF ALGEBRAIC REAL PROCESSES           *)
(*            (DIRECTIONS III-A & XI-B)                                  *)
(* ===================================================================== *)

(* ---- 3A. Qred-normalized linear dependence solver over Q^D ---- *)

Definition qv_nth (v : list Q) (i : nat) : Q := nth i v 0.

Fixpoint qv_lin_comb (cs : QPoly) (vs : list (list Q)) (i : nat) : Q :=
  match cs, vs with
  | c :: cs', v :: vs' => c * qv_nth v i + qv_lin_comb cs' vs' i
  | _, _ => 0
  end.

Fixpoint qv_dot (u v : list Q) : Q :=
  match u, v with
  | a :: u', b :: v' => a * b + qv_dot u' v'
  | _, _ => 0
  end.

Definition qv_elim_vec (D : nat) (vp : list Q) (alpha : Q) (w : list Q) : list Q :=
  map (fun i => Qred (qv_nth w i - alpha * qv_nth vp i)) (seq 0 D).

Lemma qv_nth_map_seq : forall (f : nat -> Q) (k start i : nat),
  (i < k)%nat ->
  nth i (map f (seq start k)) 0 == f (start + i)%nat.
Proof.
  intros f k; induction k as [|k' IH]; intros start i Hi; [lia |].
  cbn [seq map]. destruct i as [|i'].
  - simpl; replace (start + 0)%nat with start by lia; reflexivity.
  - cbn [nth]. rewrite (IH (S start) i' ltac:(lia)).
    replace (S start + i')%nat with (start + S i')%nat by lia; reflexivity.
Qed.

Lemma qv_elim_vec_nth : forall (D : nat) (vp : list Q) (alpha : Q) (w : list Q) (i : nat),
  (i < D)%nat ->
  qv_nth (qv_elim_vec D vp alpha w) i == qv_nth w i - alpha * qv_nth vp i.
Proof.
  intros D vp alpha w i Hi.
  unfold qv_nth, qv_elim_vec.
  rewrite (qv_nth_map_seq (fun j => Qred (nth j w 0 - alpha * nth j vp 0)) D 0 i Hi).
  simpl Nat.add; apply Qred_correct.
Qed.

Lemma sca_firstn_len_exact : forall (A : Type) (n : nat) (l : list A),
  (n <= length l)%nat -> length (firstn n l) = n.
Proof.
  intros A n; induction n as [|n' IH]; intros [|x xs] Hle; simpl in *; try lia; auto.
  f_equal; apply IH; lia.
Qed.

Lemma sca_firstn_len_le : forall (A : Type) (n : nat) (l : list A),
  (length (firstn n l) <= n)%nat.
Proof.
  intros A n; induction n as [|n' IH]; intros [|x xs]; simpl; try lia.
  pose proof (IH xs); lia.
Qed.

Lemma sca_firstn_app_rem : forall (A : Type) (n : nat) (l : list A),
  l = firstn n l ++ skipn n l.
Proof.
  intros A n; induction n as [|n' IH]; intros [|x xs]; simpl; try reflexivity.
  f_equal; apply IH.
Qed.

Lemma sca_skipn_len : forall (A : Type) (n : nat) (l : list A),
  length (skipn n l) = (length l - n)%nat.
Proof.
  intros A n; induction n as [|n' IH]; intros [|x xs]; simpl; try lia; apply IH.
Qed.

Lemma qv_lin_comb_app_prefix : forall (cs : QPoly) (vs1 vs2 : list (list Q)) (i : nat),
  (length cs <= length vs1)%nat ->
  qv_lin_comb cs (vs1 ++ vs2) i == qv_lin_comb cs vs1 i.
Proof.
  induction cs as [|c cs' IH]; intros [|v vs1'] vs2 i Hlen; simpl in *;
    [reflexivity | reflexivity | lia |].
  pose proof (IH vs1' vs2 i ltac:(lia)); lra.
Qed.

Lemma qv_lin_comb_app_exact : forall (cs1 cs2 : QPoly) (vs1 vs2 : list (list Q)) (i : nat),
  length cs1 = length vs1 ->
  qv_lin_comb (cs1 ++ cs2) (vs1 ++ vs2) i ==
  qv_lin_comb cs1 vs1 i + qv_lin_comb cs2 vs2 i.
Proof.
  induction cs1 as [|c cs1' IH]; intros cs2 [|v vs1'] vs2 i Hlen; simpl in *;
    try discriminate; [qring |].
  injection Hlen as Hlen'.
  pose proof (IH cs2 vs1' vs2 i Hlen'); lra.
Qed.

Lemma qv_lin_comb_all_zero : forall (cs : QPoly) (vs : list (list Q)) (i : nat),
  (forall v, In v vs -> qv_nth v i == 0) ->
  qv_lin_comb cs vs i == 0.
Proof.
  induction cs as [|c cs' IH]; intros [|v vs'] i Hall; simpl; try reflexivity.
  pose proof (Hall v (or_introl eq_refl)) as Hv0.
  pose proof (IH vs' i (fun w Hw => Hall w (or_intror Hw))) as Hrest.
  nra.
Qed.

(** Structural pivot extractor: inspects the first [cnt] vectors of [vs]
    (where [S cnt <= length vs]) for the first vector with nonzero [coord]. *)
Fixpoint extract_pivot (cnt coord : nat) (vs : list (list Q))
  : option (list (list Q) * list Q * list (list Q)) :=
  match cnt, vs with
  | 0%nat, _ => None
  | S cnt', [] => None
  | S cnt', v :: rest =>
      if Qeq_bool (qv_nth v coord) 0 then
        match extract_pivot cnt' coord rest with
        | None => None
        | Some (before, vp, after) => Some (v :: before, vp, after)
        end
      else
        Some ([], v, firstn (S cnt') rest)
  end.

Lemma extract_pivot_spec : forall (cnt coord : nat) (vs : list (list Q)),
  (S cnt <= length vs)%nat ->
  match extract_pivot cnt coord vs with
  | None =>
      forall v, In v (firstn cnt vs) -> qv_nth v coord == 0
  | Some (before, vp, after) =>
      (length before + length after = cnt)%nat /\
      (exists rem, vs = before ++ [vp] ++ after ++ rem) /\
      ~ qv_nth vp coord == 0 /\
      (forall v, In v before -> qv_nth v coord == 0)
  end.
Proof.
  induction cnt as [|cnt' IH]; intros coord vs Hlen.
  - simpl; intros v []; contradiction.
  - destruct vs as [|v rest]; [simpl in Hlen; lia |].
    cbn [extract_pivot].
    destruct (Qeq_bool (qv_nth v coord) 0) eqn:Ev0.
    + apply Qeq_bool_iff in Ev0.
      assert (Hlen' : (S cnt' <= length rest)%nat) by (simpl in Hlen; lia).
      pose proof (IH coord rest Hlen') as Hrec.
      destruct (extract_pivot cnt' coord rest) as [[[before vp] after] |].
      * destruct Hrec as [Hsum [[rem Hrem] [Hvp Hbef]]].
        split; [simpl; lia | split; [| split; [exact Hvp |]]].
        -- exists rem; simpl; f_equal; exact Hrem.
        -- intros w [<- | Hw]; [exact Ev0 | exact (Hbef w Hw)].
      * intros w [<- | Hw]; [exact Ev0 | exact (Hrec w Hw)].
    + apply Qeq_bool_neq in Ev0.
      assert (Hr_le : (S cnt' <= length rest)%nat) by (simpl in Hlen; lia).
      split; [rewrite Nat.add_0_l; apply sca_firstn_len_exact; exact Hr_le |].
      split; [exists (skipn (S cnt') rest); change ([] ++ [v] ++ firstn (S cnt') rest ++ skipn (S cnt') rest) with (v :: (firstn (S cnt') rest ++ skipn (S cnt') rest)); f_equal; apply sca_firstn_app_rem |].
      split; [exact Ev0 | intros w []].
Qed.

(** ★ EXECUTABLE MONIC LINEAR DEPENDENCE SOLVER OVER Q^D:
    Given D+1 (or more) vectors vs in Q^D, returns a monic polynomial c of
    length 1 <= length c <= D + 1 annihilating vs on all coordinates 0 .. D-1! *)
Fixpoint min_dep_poly (D : nat) (vs : list (list Q)) : QPoly :=
  match D with
  | 0%nat => [1]
  | S D' =>
      match extract_pivot (S D') D' vs with
      | None => min_dep_poly D' (firstn (S D') vs)
      | Some (before, vp, after) =>
          let piv := qv_nth vp D' in
          let alphas := map (fun w => Qred (qv_nth w D' / piv)) after in
          let after_elim := map (fun w => qv_elim_vec (S D') vp (Qred (qv_nth w D' / piv)) w) after in
          let ws := before ++ after_elim in
          let d := min_dep_poly D' ws in
          if (length d <=? length before)%nat then d
          else
            let d_lo := firstn (length before) d in
            let d_hi := skipn (length before) d in
            let cp := Qred (- qv_dot d_hi alphas) in
            d_lo ++ [cp] ++ d_hi
      end
  end.

Lemma last_app_nonempty : forall (A : Type) (l1 l2 : list A) (def : A),
  l2 <> [] -> last (l1 ++ l2) def = last l2 def.
Proof.
  induction l1 as [|x xs IH]; intros l2 def Hne; [reflexivity |].
  simpl app. destruct (xs ++ l2) as [|y ys] eqn:E.
  - apply app_eq_nil in E; destruct E; congruence.
  - change (last (x :: y :: ys) def) with (last (y :: ys) def); rewrite <- E; exact (IH l2 def Hne).
Qed.

Lemma qv_elim_lin_comb : forall (after : list (list Q)) (d_hi : QPoly)
  (D : nat) (vp : list Q) (piv : Q) (rem : list (list Q)) (i : nat),
  (length d_hi <= length after)%nat ->
  (i < D)%nat ->
  let alphas := map (fun w => Qred (qv_nth w (pred D) / piv)) after in
  let after_elim := map (fun w => qv_elim_vec D vp (Qred (qv_nth w (pred D) / piv)) w) after in
  (- qv_dot d_hi alphas) * qv_nth vp i + qv_lin_comb d_hi (after ++ rem) i ==
  qv_lin_comb d_hi after_elim i.
Proof.
  induction after as [|w after' IH]; intros [|c d_hi'] D vp piv rem i Hlen Hi;
    cbv zeta; simpl in Hlen.
  - simpl; qring.
  - lia.
  - simpl; qring.
  - cbn [map qv_dot qv_lin_comb app].
    set (al := Qred (qv_nth w (pred D) / piv)).
    pose proof (qv_elim_vec_nth D vp al w i Hi) as Hel.
    pose proof (IH d_hi' D vp piv rem i ltac:(lia) Hi) as Hrec; cbv zeta in Hrec.
    fold al in Hrec; clearbody al; nra.
Qed.

Theorem min_dep_poly_spec : forall (D : nat) (vs : list (list Q)),
  (S D <= length vs)%nat ->
  let c := min_dep_poly D vs in
  (1 <= length c)%nat /\
  (length c <= S D)%nat /\
  last c 0 == 1 /\
  (forall i : nat, (i < D)%nat -> qv_lin_comb c vs i == 0).
Proof.
  induction D as [|D' IH]; intros vs Hlen; cbv zeta.
  - cbn [min_dep_poly last]; split; [simpl; lia | split; [simpl; lia | split; [lra | intros i Hi; lia]]].
  - cbn [min_dep_poly].
    pose proof (extract_pivot_spec (S D') D' vs Hlen) as Hex.
    destruct (extract_pivot (S D') D' vs) as [[[before vp] after] |].
    + destruct Hex as [Hsum [[rem Hvs_eq] [Hpiv_nz Hbef0]]].
      set (piv := qv_nth vp D') in *.
      set (alphas := map (fun w => Qred (qv_nth w D' / piv)) after).
      set (after_elim := map (fun w => qv_elim_vec (S D') vp (Qred (qv_nth w D' / piv)) w) after).
      set (ws := before ++ after_elim).
      assert (Hlen_ws : length ws = S D')
        by (unfold ws, after_elim; rewrite length_app, length_map; lia).
      destruct (IH ws ltac:(lia)) as [Hd1 [Hd_le [Hd_last Hd_ann]]].
      set (d := min_dep_poly D' ws) in *.
      (* Note: EVERY vector in ws ALSO has coordinate D' equal to 0! *)
      assert (Hws_D'0 : forall u, In u ws -> qv_nth u D' == 0).
      { intros u Hu; unfold ws in Hu; apply in_app_or in Hu.
        destruct Hu as [Hbu | Hau].
        - exact (Hbef0 u Hbu).
        - unfold after_elim in Hau; apply in_map_iff in Hau.
          destruct Hau as [w [<- Hw]].
          rewrite (qv_elim_vec_nth (S D') vp (Qred (qv_nth w D' / piv)) w D' ltac:(lia)).
          fold piv; rewrite Qred_correct; field; exact Hpiv_nz. }
      assert (Hd_all : forall i : nat, (i < S D')%nat -> qv_lin_comb d ws i == 0).
      { intros i Hi.
        destruct (Nat.eq_dec i D') as [-> | Hne].
        - exact (qv_lin_comb_all_zero d ws D' Hws_D'0).
        - apply Hd_ann; lia. }
      destruct (length d <=? length before)%nat eqn:Eshort.
      * apply Nat.leb_le in Eshort.
        split; [exact Hd1 | split; [lia | split; [exact Hd_last |]]].
        intros i Hi.
        rewrite Hvs_eq.
        rewrite (qv_lin_comb_app_prefix d before ([vp] ++ after ++ rem) i Eshort).
        unfold ws in Hd_all.
        rewrite <- (qv_lin_comb_app_prefix d before after_elim i Eshort).
        exact (Hd_all i Hi).
      * apply Nat.leb_gt in Eshort.
        set (d_lo := firstn (length before) d).
        set (d_hi := skipn (length before) d).
        set (cp := Qred (- qv_dot d_hi alphas)).
        assert (Hd_split : d = d_lo ++ d_hi) by (apply sca_firstn_app_rem).
        assert (Hlen_lo : length d_lo = length before)
          by (unfold d_lo; apply sca_firstn_len_exact; lia).
        assert (Hlen_hi : length d_hi = (length d - length before)%nat)
          by (unfold d_hi; apply sca_skipn_len).
        assert (Hhi_ne : d_hi <> []) by (intro E0; rewrite E0 in Hlen_hi; simpl in Hlen_hi; lia).
        split; [rewrite !length_app; simpl; lia |].
        split; [rewrite !length_app; simpl; lia |].
        split.
        -- rewrite (last_app_nonempty Q d_lo ([cp] ++ d_hi) 0 ltac:(discriminate)).
           rewrite (last_app_nonempty Q [cp] d_hi 0 Hhi_ne).
           rewrite Hd_split, (last_app_nonempty Q d_lo d_hi 0 Hhi_ne) in Hd_last.
           exact Hd_last.
        -- intros i Hi.
           rewrite Hvs_eq.
           rewrite (qv_lin_comb_app_exact d_lo ([cp] ++ d_hi) before ([vp] ++ after ++ rem) i Hlen_lo).
           cbn [app qv_lin_comb].
           assert (Hcp_eq : cp == - qv_dot d_hi alphas) by (unfold cp; apply Qred_correct).
           rewrite Hcp_eq.
           pose proof (qv_elim_lin_comb after d_hi (S D') vp piv rem i ltac:(lia) Hi) as Helim.
           cbv zeta in Helim; simpl pred in Helim; fold alphas after_elim in Helim.
           transitivity (qv_lin_comb d_lo before i + qv_lin_comb d_hi after_elim i); [lra |].
           pose proof (qv_lin_comb_app_exact d_lo d_hi before after_elim i Hlen_lo) as Hws_comb.
           rewrite <- Hd_split in Hws_comb; fold ws in Hws_comb.
           rewrite <- Hws_comb; exact (Hd_all i Hi).
    + (* None: coordinate D' vanishes on all of firstn (S D') vs! *)
      assert (Hfn_len : length (firstn (S D') vs) = S D')
        by (apply sca_firstn_len_exact; lia).
      destruct (IH (firstn (S D') vs) ltac:(lia)) as [Hc1 [Hc_le [Hc_last Hc_ann]]].
      set (c := min_dep_poly D' (firstn (S D') vs)) in *.
      split; [exact Hc1 | split; [lia | split; [exact Hc_last |]]].
      intros i Hi.
      rewrite (sca_firstn_app_rem _ (S D') vs).
      rewrite (qv_lin_comb_app_prefix c (firstn (S D') vs) (skipn (S D') vs) i ltac:(lia)).
      destruct (Nat.eq_dec i D') as [-> | Hne].
      * exact (qv_lin_comb_all_zero c (firstn (S D') vs) D' Hex).
      * apply Hc_ann; lia.
Qed.

(** Corollary: if the initial vector v0 = hd [] vs has ANY nonzero entry in 0..D-1,
    then [min_dep_poly D vs] is monic of degree 1 <= deg <= D! *)
Corollary min_dep_poly_nonconst : forall (D : nat) (v0 : list Q) (rest : list (list Q)),
  (D <= length rest)%nat ->
  (exists i0 : nat, (i0 < D)%nat /\ ~ qv_nth v0 i0 == 0) ->
  let c := min_dep_poly D (v0 :: rest) in
  (2 <= qp_len c)%nat /\
  (qp_deg c <= D)%nat /\
  qp_coeff c (qp_deg c) == 1 /\
  (forall i : nat, (i < D)%nat -> qv_lin_comb c (v0 :: rest) i == 0).
Proof.
  intros D v0 rest Hlen [i0 [Hi0 Hnz0]]; cbv zeta.
  destruct (min_dep_poly_spec D (v0 :: rest) ltac:(simpl; lia))
    as [Hc1 [Hc_le [Hc_last Hc_ann]]].
  set (c := min_dep_poly D (v0 :: rest)) in *.
  destruct (length c) as [|k] eqn:Hlc; [lia |].
  assert (Hcoeff_k : qp_coeff c k == 1).
  { assert (Hnth_last : qp_coeff c k = last c 0).
    { clearbody c; clear -Hlc. revert k Hlc.
      induction c as [|x xs IH]; intros k Hlc; simpl in Hlc; [lia |].
      destruct xs as [|y ys]; [simpl in Hlc; assert (k = 0)%nat by lia; subst k; reflexivity |].
      destruct k as [|k']; [simpl in Hlc; lia |].
      change (last (x :: y :: ys) 0) with (last (y :: ys) 0).
      exact (IH k' ltac:(simpl in Hlc |- *; lia)). }
    rewrite Hnth_last; exact Hc_last. }
  assert (Hqp_len : qp_len c = S k).
  { apply Nat.le_antisymm.
    - apply (fp_len_le_iff Q_field Qeq_dec). intros j Hj.
      apply (fp_coeff_ge_len Q_field); change (@length (fld_car Q_field) c) with (length c); lia.
    - destruct (Nat.le_gt_cases (S k) (qp_len c)) as [Hle | Hgt]; [exact Hle |].
      exfalso.
      pose proof (proj1 (fp_len_le_iff Q_field Qeq_dec c (qp_len c)) (Nat.le_refl _) k ltac:(lia)) as Hk0.
      change (qp_coeff c k == 0) in Hk0; lra. }
  assert (Hk_pos : (1 <= k)%nat).
  { destruct k as [|k']; [| lia].
    exfalso. destruct c as [|c0 [|? ?]]; try (simpl in Hlc; lia).
    simpl in Hcoeff_k.
    pose proof (Hc_ann i0 Hi0) as Ha0; cbn [qv_lin_comb] in Ha0.
    apply Hnz0; nra. }
  unfold qp_deg; rewrite Hqp_len; simpl pred.
  split; [lia | split; [lia | split; [exact Hcoeff_k | exact Hc_ann]]].
Qed.

(* ---- 3B. Bivariate polynomial reduction & resultant annihilator ---- *)

Notation BivPoly := (list QPoly).

Fixpoint bp_eval (H : BivPoly) (x y : Q) : Q :=
  match H with
  | [] => 0
  | row :: rest => qp_eval row x + y * bp_eval rest x y
  end.

Fixpoint bp_add (A B : BivPoly) : BivPoly :=
  match A, B with
  | [], _ => B
  | _, [] => A
  | a :: A', b :: B' => qp_qred (qp_add a b) :: bp_add A' B'
  end.

Definition bp_opp (A : BivPoly) : BivPoly :=
  map (fun row => qp_qred (qp_opp row)) A.

Definition bp_sub (A B : BivPoly) : BivPoly := bp_add A (bp_opp B).

Definition bp_scale_x (c : QPoly) (A : BivPoly) : BivPoly :=
  map (fun row => qp_qred (qp_mul c row)) A.

Fixpoint bp_mul (A B : BivPoly) : BivPoly :=
  match A with
  | [] => []
  | c :: A' => bp_add (bp_scale_x c B) ([] :: bp_mul A' B)
  end.

Fixpoint bp_pow (G : BivPoly) (m : nat) : BivPoly :=
  match m with
  | 0%nat => [[1]]
  | S m' => bp_mul G (bp_pow G m')
  end.

Definition bp_of_y (q : QPoly) : BivPoly := map (fun c => [c]) q.

Lemma bp_eval_add : forall (A B : BivPoly) (x y : Q),
  bp_eval (bp_add A B) x y == bp_eval A x y + bp_eval B x y.
Proof.
  induction A as [|a A' IH]; intros [|b B'] x y; cbn [bp_add bp_eval]; try qring.
  rewrite (qp_eval_compat _ _ x x (qp_qred_eq _) (Qeq_refl x)), qp_eval_add, (IH B' x y); qring.
Qed.

Lemma bp_eval_opp : forall (A : BivPoly) (x y : Q),
  bp_eval (bp_opp A) x y == - bp_eval A x y.
Proof.
  induction A as [|a A' IH]; intros x y; cbn [bp_opp map bp_eval]; [qring |].
  rewrite (qp_eval_compat _ _ x x (qp_qred_eq _) (Qeq_refl x)), qp_eval_opp, (IH x y); qring.
Qed.

Lemma bp_eval_sub : forall (A B : BivPoly) (x y : Q),
  bp_eval (bp_sub A B) x y == bp_eval A x y - bp_eval B x y.
Proof.
  intros A B x y; unfold bp_sub; rewrite bp_eval_add, bp_eval_opp; qring.
Qed.

Lemma bp_eval_scale_x : forall (c : QPoly) (A : BivPoly) (x y : Q),
  bp_eval (bp_scale_x c A) x y == qp_eval c x * bp_eval A x y.
Proof.
  intros c A; induction A as [|a A' IH]; intros x y; cbn [bp_scale_x map bp_eval]; [qring |].
  rewrite (qp_eval_compat _ _ x x (qp_qred_eq _) (Qeq_refl x)), qp_eval_mul, (IH x y); qring.
Qed.

Lemma bp_eval_mul : forall (A B : BivPoly) (x y : Q),
  bp_eval (bp_mul A B) x y == bp_eval A x y * bp_eval B x y.
Proof.
  induction A as [|c A' IH]; intros B x y; cbn [bp_mul bp_eval]; [qring |].
  rewrite bp_eval_add, bp_eval_scale_x; cbn [bp_eval qp_eval]; rewrite (IH B x y); qring.
Qed.

Lemma bp_eval_pow : forall (G : BivPoly) (m : nat) (x y : Q),
  bp_eval (bp_pow G m) x y == qpow (bp_eval G x y) m.
Proof.
  intros G m x y; induction m as [|m' IH]; cbn [bp_pow qpow].
  - cbn [bp_eval qp_eval]; qring.
  - rewrite bp_eval_mul, IH; reflexivity.
Qed.

Lemma bp_eval_of_y : forall (q : QPoly) (x y : Q),
  bp_eval (bp_of_y q) x y == qp_eval q y.
Proof.
  induction q as [|c q' IH]; intros x y; cbn [bp_of_y map bp_eval qp_eval]; [reflexivity |].
  rewrite (IH x y); qring.
Qed.

(** Horner division in y by Q(y) (with leading index dQ) *)
Fixpoint bp_divmod_y (H : BivPoly) (Qt : QPoly) (dQ : nat) : BivPoly * BivPoly :=
  match H with
  | [] => ([], [])
  | row0 :: H_tail =>
      let '(Vt, Rt) := bp_divmod_y H_tail Qt dQ in
      let R1 := row0 :: Rt in
      if (length R1 <=? dQ)%nat then
        ([] :: Vt, R1)
      else
        let c_top := qp_qred (qp_scale (Qred (/ qp_coeff Qt dQ)) (nth dQ R1 [])) in
        let R_next := firstn dQ (bp_sub R1 (bp_scale_x c_top (bp_of_y Qt))) in
        (bp_add [c_top] ([] :: Vt), R_next)
  end.

Lemma qp_eval_firstn_len : forall (q : QPoly) (n : nat) (y : Q),
  (qp_len q <= n)%nat ->
  qp_eval (firstn n q) y == qp_eval q y.
Proof.
  intros q n y Hlen.
  apply qp_eval_compat; [| reflexivity].
  intro i. destruct (Nat.lt_ge_cases i n) as [Hlt | Hge].
  - revert q Hlen i Hlt; induction n as [|n' IH]; intros [|a q'] Hlen i Hlt; [lia | lia | |].
    + simpl; destruct i; reflexivity.
    + destruct i as [|i']; [reflexivity |].
      cbn [firstn qp_coeff fp_coeff].
      apply IH; [| lia].
      apply (fp_len_le_iff Q_field Qeq_dec); intros j Hj.
      exact (proj1 (fp_len_le_iff Q_field Qeq_dec (a :: q') (S n')) Hlen (S j) ltac:(lia)).
  - transitivity (0 : Q).
    + apply (fp_coeff_ge_len Q_field).
      change (@length (fld_car Q_field) (firstn n q)) with (length (firstn n q)).
      pose proof (sca_firstn_len_le Q n q); lia.
    + symmetry; exact (proj1 (fp_len_le_iff Q_field Qeq_dec q n) Hlen i Hge).
Qed.

Lemma bp_eval_drop_last_zero : forall (B : BivPoly) (d : nat) (x y : Q),
  (length B <= S d)%nat ->
  qp_eval (nth d B []) x == 0 ->
  bp_eval (firstn d B) x y == bp_eval B x y.
Proof.
  intros B d; revert B; induction d as [|d' IH]; intros [|r0 B'] x y Hlen H0; simpl in Hlen.
  - reflexivity.
  - simpl in H0; cbn [firstn bp_eval].
    destruct B'; [cbn [bp_eval]; lra | simpl in Hlen; lia].
  - reflexivity.
  - cbn [firstn bp_eval]; cbn [nth] in H0.
    pose proof (IH B' x y ltac:(lia) H0); nra.
Qed.

Lemma bp_nth_add : forall (A B : BivPoly) (j : nat) (x : Q),
  qp_eval (nth j (bp_add A B) []) x == qp_eval (nth j A []) x + qp_eval (nth j B []) x.
Proof.
  induction A as [|a A' IH]; intros [|b B'] j x.
  - destruct j; cbn [bp_add nth qp_eval]; qring.
  - destruct j; cbn [bp_add nth qp_eval]; qring.
  - destruct j; cbn [bp_add nth qp_eval]; qring.
  - destruct j as [|j']; cbn [bp_add nth].
    + rewrite (qp_eval_compat _ _ x x (qp_qred_eq _) (Qeq_refl x)), qp_eval_add; reflexivity.
    + exact (IH B' j' x).
Qed.

Lemma bp_nth_opp : forall (A : BivPoly) (j : nat) (x : Q),
  qp_eval (nth j (bp_opp A) []) x == - qp_eval (nth j A []) x.
Proof.
  induction A as [|a A' IH]; intros [|j'] x; cbn [bp_opp map nth qp_eval]; try qring.
  - rewrite (qp_eval_compat _ _ x x (qp_qred_eq _) (Qeq_refl x)), qp_eval_opp; reflexivity.
  - exact (IH j' x).
Qed.

Lemma bp_nth_scale_of_y : forall (c : QPoly) (Qt : QPoly) (j : nat) (x : Q),
  qp_eval (nth j (bp_scale_x c (bp_of_y Qt)) []) x == qp_eval c x * qp_coeff Qt j.
Proof.
  intros c Qt; induction Qt as [|q Qt' IH]; intros [|j'] x.
  - unfold qp_coeff, fp_coeff; cbn [bp_of_y map bp_scale_x nth qp_eval]; change (fld_0 Q_field) with 0; lra.
  - unfold qp_coeff, fp_coeff; cbn [bp_of_y map bp_scale_x nth qp_eval]; change (fld_0 Q_field) with 0; lra.
  - cbn [bp_of_y map bp_scale_x nth qp_coeff fp_coeff].
    rewrite (qp_eval_compat _ _ x x (qp_qred_eq _) (Qeq_refl x)), qp_eval_mul.
    cbn [qp_eval]; qring.
  - cbn [bp_of_y map bp_scale_x nth qp_coeff fp_coeff]; exact (IH j' x).
Qed.

Lemma bp_length_add : forall A B : BivPoly,
  length (bp_add A B) = Nat.max (length A) (length B).
Proof.
  induction A as [|a A' IH]; intros [|b B']; simpl; try lia.
  rewrite IH; lia.
Qed.

Lemma bp_divmod_y_spec : forall (H : BivPoly) (Q0 : QPoly) (dQ : nat),
  qp_len Q0 = S dQ ->
  let Qt := firstn (S dQ) Q0 in
  let '(V, R) := bp_divmod_y H Qt dQ in
  (length R <= dQ)%nat /\
  (forall x y : Q,
    bp_eval H x y == bp_eval V x y * qp_eval Q0 y + bp_eval R x y).
Proof.
  intros H Q0 dQ HlenQ; cbv zeta.
  set (Qt := firstn (S dQ) Q0).
  assert (HQt_eval : forall y : Q, qp_eval Qt y == qp_eval Q0 y)
    by (intro y; unfold Qt; apply qp_eval_firstn_len; lia).
  assert (HQt_dQ : qp_coeff Qt dQ == qp_coeff Q0 dQ).
  { unfold Qt; clear.
    revert Q0; induction dQ as [|d' IH]; intros [|a Q'];
      [reflexivity | reflexivity | reflexivity | cbn [firstn qp_coeff fp_coeff]; exact (IH Q')]. }
  pose proof (fp_coeff_last_nz Q_field Qeq_dec Q0 dQ HlenQ) as Hq_nz.
  change (~ qp_coeff Q0 dQ == 0) in Hq_nz.
  assert (HQt_nz : ~ qp_coeff Qt dQ == 0) by lra.
  induction H as [|row0 H_tail IH]; cbn [bp_divmod_y].
  - split; [simpl; lia | intros x y; cbn [bp_eval]; qring].
  - destruct (bp_divmod_y H_tail Qt dQ) as [Vt Rt].
    destruct IH as [Hlen_Rt Heq_Rt].
    set (R1 := row0 :: Rt).
    destruct (length R1 <=? dQ)%nat eqn:Eshort.
    + apply Nat.leb_le in Eshort.
      split; [exact Eshort |].
      intros x y; unfold R1; cbn [bp_eval qp_eval]; rewrite (Heq_Rt x y); qring.
    + apply Nat.leb_gt in Eshort.
      assert (Hlen_R1 : length R1 = S dQ) by (unfold R1 in *; simpl in *; lia).
      set (c_top := qp_qred (qp_scale (Qred (/ qp_coeff Qt dQ)) (nth dQ R1 []))).
      set (D1 := bp_sub R1 (bp_scale_x c_top (bp_of_y Qt))).
      split; [apply sca_firstn_len_le |].
      intros x y.
      assert (Hlen_D1 : (length D1 <= S dQ)%nat).
      { unfold D1, bp_sub. rewrite bp_length_add, Hlen_R1.
        unfold bp_opp, bp_scale_x, bp_of_y; rewrite !length_map.
        pose proof (sca_firstn_len_le Q (S dQ) Q0) as HQt_le; fold Qt in HQt_le; lia. }
      assert (HD1_top0 : qp_eval (nth dQ D1 []) x == 0).
      { unfold D1, bp_sub.
        rewrite bp_nth_add, bp_nth_opp, bp_nth_scale_of_y.
        unfold c_top.
        rewrite (qp_eval_compat _ _ x x (qp_qred_eq _) (Qeq_refl x)), qp_eval_scale, Qred_correct.
        field; exact HQt_nz. }
      rewrite (bp_eval_drop_last_zero D1 dQ x y Hlen_D1 HD1_top0).
      unfold D1; rewrite bp_eval_sub, bp_eval_scale_x, bp_eval_of_y, HQt_eval.
      rewrite bp_eval_add; cbn [bp_eval qp_eval]; unfold R1; cbn [bp_eval]; rewrite (Heq_Rt x y).
      qring.
Qed.

(** Full bivariate reduction modulo (P(x), Q(y)) *)
Definition biv_divmod (P Q0 : QPoly) (H : BivPoly) : BivPoly * BivPoly * BivPoly :=
  let dQ := qp_deg Q0 in
  let Qt := firstn (S dQ) Q0 in
  let '(V, Ry) := bp_divmod_y H Qt dQ in
  let U := map (fun row => qp_qred (qp_div row P)) Ry in
  let R := map (fun row => qp_qred (qp_rem row P)) Ry in
  (U, V, R).

Definition biv_red (P Q0 : QPoly) (H : BivPoly) : BivPoly :=
  snd (biv_divmod P Q0 H).

Definition biv_flatten (dP dQ : nat) (R : BivPoly) : list Q :=
  concat (map (fun j => map (fun i => qp_coeff (nth j R []) i) (seq 0 dP)) (seq 0 dQ)).

Lemma biv_divmod_spec : forall (P Q0 : QPoly) (H : BivPoly),
  (2 <= qp_len P)%nat ->
  (2 <= qp_len Q0)%nat ->
  let '(U, V, R) := biv_divmod P Q0 H in
  (length R <= qp_deg Q0)%nat /\
  (forall j : nat, (qp_len (nth j R []) <= qp_deg P)%nat) /\
  (forall x y : Q,
    bp_eval H x y ==
    bp_eval U x y * qp_eval P x + bp_eval V x y * qp_eval Q0 y + bp_eval R x y).
Proof.
  intros P Q0 H HP2 HQ2; cbv zeta.
  unfold biv_divmod, qp_deg.
  destruct (qp_len P) as [|[|dP']] eqn:HlP; [lia | lia | simpl pred].
  destruct (qp_len Q0) as [|[|dQ']] eqn:HlQ; [lia | lia | simpl pred].
  set (dP := S dP') in *; set (dQ := S dQ') in *.
  pose proof (bp_divmod_y_spec H Q0 dQ HlQ) as Hdy; cbv zeta in Hdy.
  destruct (bp_divmod_y H (firstn (S dQ) Q0) dQ) as [V Ry].
  destruct Hdy as [Hlen_Ry Heq_Ry].
  split; [rewrite length_map; exact Hlen_Ry |].
  split.
  - intro j.
    clear -HlP; revert j; induction Ry as [|r Ry' IHR]; intros [|j'].
    + unfold fp_len; simpl; lia.
    + unfold fp_len; simpl; lia.
    + cbn [map nth]; rewrite qp_len_qred.
      pose proof (fp_divmod_spec Q_field Qeq_dec r P ltac:(lia)) as Hdm.
      unfold qp_rem; destruct (fp_divmod Q_field Qeq_dec r P) as [q0 r0]; cbn [snd] in *.
      destruct Hdm as [_ Hrem_lt]; lia.
    + cbn [map nth]; exact (IHR j').
  - intros x y.
    rewrite (Heq_Ry x y).
    assert (Hrow_split : forall rows : BivPoly,
      bp_eval rows x y ==
      bp_eval (map (fun row => qp_qred (qp_div row P)) rows) x y * qp_eval P x +
      bp_eval (map (fun row => qp_qred (qp_rem row P)) rows) x y).
    { induction rows as [|r rows' IHr]; cbn [map bp_eval]; [qring |].
      rewrite !(qp_eval_compat _ _ x x (qp_qred_eq _) (Qeq_refl x)), (IHr).
      pose proof (fp_divmod_spec Q_field Qeq_dec r P ltac:(lia)) as Hdm.
      unfold qp_div, qp_rem.
      destruct (fp_divmod Q_field Qeq_dec r P) as [qr rr]; cbn [fst snd] in *.
      pose proof (qp_eval_compat _ _ x x (proj1 Hdm) (Qeq_refl x)) as Hevr.
      rewrite qp_eval_add, qp_eval_mul in Hevr; nra. }
    rewrite (Hrow_split Ry); qring.
Qed.

Lemma nth_concat_blocks : forall (m k : nat) (f : nat -> nat -> Q) (j i : nat),
  (j < m)%nat -> (i < k)%nat ->
  nth (j * k + i)
    (concat (map (fun j0 => map (f j0) (seq 0 k)) (seq 0 m))) 0 ==
  f j i.
Proof.
  assert (Hgen : forall (m k s : nat) (f : nat -> nat -> Q) (j i : nat),
    (j < m)%nat -> (i < k)%nat ->
    nth (j * k + i)
      (concat (map (fun j0 => map (f j0) (seq 0 k)) (seq s m))) 0 ==
    f (s + j)%nat i).
  { induction m as [|m' IH]; intros k s f j i Hj Hi; [lia |].
    cbn [seq map concat].
    destruct j as [|j'].
    - simpl Nat.mul; simpl Nat.add.
      rewrite app_nth1 by (rewrite length_map, length_seq; exact Hi).
      rewrite (qv_nth_map_seq (f s) k 0 i Hi).
      replace (s + 0)%nat with s by lia; reflexivity.
    - replace (S j' * k + i)%nat with (k + (j' * k + i))%nat by lia.
      rewrite app_nth2 by (rewrite length_map, length_seq; lia).
      rewrite length_map, length_seq.
      replace (k + (j' * k + i) - k)%nat with (j' * k + i)%nat by lia.
      rewrite (IH k (S s) f j' i ltac:(lia) Hi).
      replace (S s + j')%nat with (s + S j')%nat by lia; reflexivity. }
  intros m k f j i Hj Hi; exact (Hgen m k 0%nat f j i Hj Hi).
Qed.

Lemma biv_flatten_nth : forall (dP dQ : nat) (R : BivPoly) (j i : nat),
  (j < dQ)%nat -> (i < dP)%nat ->
  qv_nth (biv_flatten dP dQ R) (j * dP + i) == qp_coeff (nth j R []) i.
Proof.
  intros dP dQ R j i Hj Hi.
  unfold qv_nth, biv_flatten.
  exact (nth_concat_blocks dQ dP (fun j0 i0 => qp_coeff (nth j0 R []) i0) j i Hj Hi).
Qed.

Fixpoint horner_sum_idx (idx k : nat) (f : nat -> Q) (x : Q) : Q :=
  match k with
  | 0%nat => 0
  | S k' => f idx + x * horner_sum_idx (S idx) k' f x
  end.

Lemma horner_sum_zero : forall (idx k : nat) (f : nat -> Q) (x : Q),
  (forall i : nat, (idx <= i)%nat -> (i < idx + k)%nat -> f i == 0) ->
  horner_sum_idx idx k f x == 0.
Proof.
  intros idx k; revert idx; induction k as [|k' IH]; intros idx f x Hall; simpl; [reflexivity |].
  pose proof (Hall idx (Nat.le_refl _) ltac:(lia)) as H0.
  pose proof (IH (S idx) f x (fun i Hi1 Hi2 => Hall i ltac:(lia) ltac:(lia))) as Hrest.
  nra.
Qed.

Lemma qp_eval_as_horner : forall (r : QPoly) (dP : nat) (x : Q),
  (qp_len r <= dP)%nat ->
  qp_eval r x == horner_sum_idx 0 dP (qp_coeff r) x.
Proof.
  assert (Hgen : forall (dP : nat) (r : QPoly) (x : Q),
    (qp_len r <= dP)%nat ->
    qp_eval r x == horner_sum_idx 0 dP (qp_coeff r) x).
  { induction dP as [|d' IH]; intros r x Hlen.
    - assert (Hr0 : qp_eq r [])
        by (apply (proj1 (fp_len_zero_iff Q_field Qeq_dec r)); lia).
      rewrite (qp_eval_compat r [] x x Hr0 (Qeq_refl x)); reflexivity.
    - destruct r as [|a r'].
      + cbn [qp_eval]; symmetry; apply horner_sum_zero; intros i _ _; apply (fp_coeff_nil Q_field).
      + assert (Hr' : (qp_len r' <= d')%nat).
        { apply (fp_len_le_iff Q_field Qeq_dec); intros j Hj.
          exact (proj1 (fp_len_le_iff Q_field Qeq_dec (a :: r') (S d')) Hlen (S j) ltac:(lia)). }
        cbn [qp_eval horner_sum_idx].
        assert (Hshift : forall (idx k : nat),
          horner_sum_idx (S idx) k (qp_coeff (a :: r')) x ==
          horner_sum_idx idx k (qp_coeff r') x).
        { intros idx k; revert idx; induction k as [|k' IHk]; intro idx; cbn [horner_sum_idx]; [reflexivity |].
          change (qp_coeff (a :: r') (S idx)) with (qp_coeff r' idx).
          pose proof (IHk (S idx)); nra. }
        change (qp_coeff (a :: r') 0) with a.
        rewrite (Hshift 0%nat d'), <- (IH r' x Hr'); reflexivity. }
  intros r dP x Hlen; exact (Hgen dP r x Hlen).
Qed.

Lemma bp_eval_as_horner : forall (R : BivPoly) (dP dQ : nat) (x y : Q),
  (length R <= dQ)%nat ->
  (forall j : nat, (qp_len (nth j R []) <= dP)%nat) ->
  bp_eval R x y ==
  horner_sum_idx 0 dQ (fun j => horner_sum_idx 0 dP (qp_coeff (nth j R [])) x) y.
Proof.
  assert (Hgen : forall (dQ : nat) (R : BivPoly) (dP : nat) (x y : Q),
    (length R <= dQ)%nat ->
    (forall j : nat, (qp_len (nth j R []) <= dP)%nat) ->
    bp_eval R x y ==
    horner_sum_idx 0 dQ (fun j => horner_sum_idx 0 dP (qp_coeff (nth j R [])) x) y).
  { induction dQ as [|dQ' IH]; intros [|r0 R'] dP x y Hlen Hrows; simpl in Hlen.
    - reflexivity.
    - lia.
    - cbn [bp_eval]; symmetry; apply horner_sum_zero; intros j _ _.
      destruct j; cbn [nth]; apply horner_sum_zero; intros i _ _; apply (fp_coeff_nil Q_field).
    - cbn [bp_eval horner_sum_idx nth].
      rewrite <- (qp_eval_as_horner r0 dP x (Hrows 0%nat)).
      assert (Hsh : forall (idx k : nat),
        horner_sum_idx (S idx) k (fun j => horner_sum_idx 0 dP (qp_coeff (nth j (r0 :: R') [])) x) y ==
        horner_sum_idx idx k (fun j => horner_sum_idx 0 dP (qp_coeff (nth j R' [])) x) y).
      { intros idx k; revert idx; induction k as [|k' IHk]; intro idx; cbn [horner_sum_idx]; [reflexivity |].
        change (nth (S idx) (r0 :: R') []) with (nth idx R' []).
        pose proof (IHk (S idx)); nra. }
      rewrite (Hsh 0%nat dQ'), <- (IH R' dP x y ltac:(lia) (fun j => Hrows (S j))); reflexivity. }
  intros R dP dQ x y Hlen Hrows; exact (Hgen dQ R dP x y Hlen Hrows).
Qed.

Fixpoint bp_lin_comb_eval (cs : QPoly) (Rs : list BivPoly) (x y : Q) : Q :=
  match cs, Rs with
  | c :: cs', R :: Rs' => c * bp_eval R x y + bp_lin_comb_eval cs' Rs' x y
  | _, _ => 0
  end.

Lemma bp_lin_comb_reduced_zero : forall (cs : QPoly) (Rs : list BivPoly) (dP dQ : nat) (x y : Q),
  Forall (fun R => (length R <= dQ)%nat /\ (forall j : nat, (qp_len (nth j R []) <= dP)%nat)) Rs ->
  (forall k : nat, (k < dP * dQ)%nat ->
    qv_lin_comb cs (map (biv_flatten dP dQ) Rs) k == 0) ->
  bp_lin_comb_eval cs Rs x y == 0.
Proof.
  intros cs Rs dP dQ x y Hall Hcomb.
  (* Express bp_lin_comb_eval via double horner_sum_idx of linear combinations of coefficients *)
  assert (Hcoeff0 : forall j i : nat, (j < dQ)%nat -> (i < dP)%nat ->
    qv_lin_comb cs (map (fun R => map (qp_coeff (nth j R [])) (seq 0 dP)) Rs) i == 0).
  { intros j i Hj Hi.
    assert (Hk_lt : (j * dP + i < dP * dQ)%nat) by nia.
    pose proof (Hcomb (j * dP + i)%nat Hk_lt) as Hk0.
    assert (Heq_lc :
      qv_lin_comb cs (map (fun R => map (qp_coeff (nth j R [])) (seq 0 dP)) Rs) i ==
      qv_lin_comb cs (map (biv_flatten dP dQ) Rs) (j * dP + i)).
    { clear -Hj Hi; revert Rs; induction cs as [|c cs' IHc]; intros [|R Rs']; simpl; try reflexivity.
      unfold qv_nth at 1; rewrite (qv_nth_map_seq (qp_coeff (nth j R [])) dP 0 i Hi); simpl Nat.add.
      rewrite (biv_flatten_nth dP dQ R j i Hj Hi), (IHc Rs'); reflexivity. }
    lra. }
  (* Linearity of horner_sum_idx along (cs, Rs) *)
  assert (Hlin :
    bp_lin_comb_eval cs Rs x y ==
    horner_sum_idx 0 dQ (fun j =>
      horner_sum_idx 0 dP (fun i =>
        qv_lin_comb cs (map (fun R => map (qp_coeff (nth j R [])) (seq 0 dP)) Rs) i) x) y).
  { clear Hcomb Hcoeff0.
    revert Rs Hall; induction cs as [|c cs' IHc]; intros [|R Rs'] Hall; cbn [bp_lin_comb_eval map].
    - symmetry; apply horner_sum_zero; intros j _ _; apply horner_sum_zero; intros i _ _; reflexivity.
    - symmetry; apply horner_sum_zero; intros j _ _; apply horner_sum_zero; intros i _ _; reflexivity.
    - symmetry; apply horner_sum_zero; intros j _ _; apply horner_sum_zero; intros i _ _; reflexivity.
    - inversion Hall as [|? ? [HlenR HrowR] Hall']; subst.
      rewrite (bp_eval_as_horner R dP dQ x y HlenR HrowR), (IHc Rs' Hall').
      assert (Hadd_h : forall (idx k : nat) (g1 g2 g3 : nat -> Q) (z : Q),
        (forall m, (idx <= m)%nat -> (m < idx + k)%nat -> g3 m == c * g1 m + g2 m) ->
        c * horner_sum_idx idx k g1 z + horner_sum_idx idx k g2 z == horner_sum_idx idx k g3 z).
      { intros idx k; revert idx; induction k as [|k' IHk]; intros idx g1 g2 g3 z Hg; simpl; [qring |].
        pose proof (Hg idx (Nat.le_refl _) ltac:(lia)).
        pose proof (IHk (S idx) g1 g2 g3 z (fun m Hm1 Hm2 => Hg m ltac:(lia) ltac:(lia))); nra. }
      apply Hadd_h; intros j _ Hj_lt.
      symmetry; apply Hadd_h; intros i _ Hi_lt.
      cbn [qv_lin_comb]; unfold qv_nth at 1.
      rewrite (qv_nth_map_seq (qp_coeff (nth j R [])) dP 0 i ltac:(lia)); simpl Nat.add; reflexivity. }
  rewrite Hlin.
  apply horner_sum_zero; intros j _ Hj_lt.
  apply horner_sum_zero; intros i _ Hi_lt.
  exact (Hcoeff0 j i ltac:(lia) ltac:(lia)).
Qed.

Fixpoint bp_lin_comb_poly (cs : QPoly) (Bs : list BivPoly) : BivPoly :=
  match cs, Bs with
  | c :: cs', B :: Bs' => bp_add (bp_scale_x [c] B) (bp_lin_comb_poly cs' Bs')
  | _, _ => []
  end.

Lemma bp_eval_lin_comb_poly : forall (cs : QPoly) (Bs : list BivPoly) (x y : Q),
  bp_eval (bp_lin_comb_poly cs Bs) x y == bp_lin_comb_eval cs Bs x y.
Proof.
  induction cs as [|c cs' IH]; intros [|B Bs'] x y; cbn [bp_lin_comb_poly bp_lin_comb_eval bp_eval];
    try reflexivity.
  rewrite bp_eval_add, bp_eval_scale_x; cbn [qp_eval]; rewrite (IH Bs' x y); qring.
Qed.

(** ★★ CONSTRUCTIVE BIVARIATE ANNIHILATOR & RESULTANT CERTIFICATE:
    Computes monic polynomial R in Q[t] (1 <= deg R <= deg P * deg Q) AND explicit
    cofactors (U, V) in Q[x, y] such that R(G(x, y)) == U(x, y)*P(x) + V(x, y)*Q(y)! *)
Definition biv_annihilator_cert (P Q0 : QPoly) (G : BivPoly)
  : QPoly * BivPoly * BivPoly :=
  let D := (qp_deg P * qp_deg Q0)%nat in
  let dms := map (fun m => biv_divmod P Q0 (bp_pow G m)) (seq 0 (S D)) in
  let Us := map (fun t => fst (fst t)) dms in
  let Vs := map (fun t => snd (fst t)) dms in
  let Rs := map snd dms in
  let vecs := map (biv_flatten (qp_deg P) (qp_deg Q0)) Rs in
  let c := min_dep_poly D vecs in
  (c, bp_lin_comb_poly c Us, bp_lin_comb_poly c Vs).

Definition biv_annihilator (P Q0 : QPoly) (G : BivPoly) : QPoly :=
  fst (fst (biv_annihilator_cert P Q0 G)).

Lemma biv_red_one_entry00 : forall P Q0 : QPoly,
  (2 <= qp_len P)%nat ->
  (2 <= qp_len Q0)%nat ->
  qp_coeff (nth 0 (biv_red P Q0 [[1]]) []) 0 == 1.
Proof.
  intros P Q0 HP2 HQ2.
  unfold biv_red, biv_divmod, qp_deg.
  destruct (qp_len P) as [|[|dP']] eqn:HlP; [lia | lia | simpl pred].
  destruct (qp_len Q0) as [|[|dQ']] eqn:HlQ; [lia | lia | simpl pred].
  cbn [bp_divmod_y length Nat.leb map nth].
  rewrite (qp_qred_eq (qp_rem [1] P) 0%nat).
  pose proof (fp_divmod_spec Q_field Qeq_dec [1] P ltac:(lia)) as Hdm.
  unfold qp_rem; destruct (fp_divmod Q_field Qeq_dec [1] P) as [q0 r0]; cbn [snd] in *.
  destruct Hdm as [Hqr Hrlt]; qp_norm_hyps.
  destruct (qp_len q0) as [|dq0] eqn:Hlq0.
  - pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec q0) Hlq0) as Hq0z.
    rewrite Hq0z in Hqr.
    assert (Hr1 : qp_eq [1] r0) by (rewrite Hqr; qring).
    symmetry; exact (Hr1 0%nat).
  - exfalso.
    pose proof (fp_len_mul_nonzero Q_field Qeq_dec q0 P dq0 (S dP') Hlq0 HlP) as Hlm.
    change (qp_len (qp_mul q0 P) = S (dq0 + S dP')) in Hlm.
    assert (Hr_eq : qp_eq (qp_mul q0 P) (qp_sub [1] r0)) by (rewrite Hqr; qring).
    pose proof (fp_len_compat Q_field Qeq_dec _ _ Hr_eq) as Hlc.
    assert (Hl1 : qp_len [1%Q] = 1%nat)
      by (unfold fp_len; simpl; destruct (Qeq_dec 1 0); [lra | reflexivity]).
    pose proof (fp_len_add_le Q_field Qeq_dec [1%Q] (qp_opp r0)) as Hsub_le.
    change (qp_len (qp_sub [1%Q] r0) <= Nat.max (qp_len [1%Q]) (qp_len (qp_opp r0)))%nat in Hsub_le.
    rewrite (fp_len_opp Q_field Qeq_dec) in Hsub_le.
    lia.
Qed.

Lemma qp_eval_lin_comb_pows : forall (cs : QPoly) (s0 : nat) (k : nat) (z : Q),
  (length cs <= k)%nat ->
  bp_lin_comb_eval cs (map (fun m => [[qpow z m]]) (seq s0 k)) 0 0 ==
  qpow z s0 * qp_eval cs z.
Proof.
  induction cs as [|c cs' IH]; intros s0 [|k'] z Hlen; simpl in Hlen;
    [cbn [bp_lin_comb_eval qp_eval]; qring
    | cbn [seq map bp_lin_comb_eval qp_eval]; qring
    | lia |].
  cbn [seq map bp_lin_comb_eval bp_eval qp_eval].
  pose proof (IH (S s0) k' z ltac:(lia)) as Hrec.
  cbn [qpow] in Hrec; nra.
Qed.

(** ★★★ CONSTRUCTIVE RESULTANT / BIVARIATE ANNIHILATION THEOREM (III-A & XI-B):
    For ANY nonconstant P, Q0 in Q[t] and ANY bivariate polynomial G(x, y) in Q[x, y],
    [biv_annihilator_cert P Q0 G = (c, U, V)] produces a MONIC polynomial c in Q[t] of
    degree 1 <= deg c <= deg P * deg Q0 and explicit cofactors U, V in Q[x, y] such that
    for ALL x, y in Q:
      qp_eval c (bp_eval G x y) == bp_eval U x y * qp_eval P x + bp_eval V x y * qp_eval Q0 y! *)
Theorem biv_annihilator_spec : forall (P Q0 : QPoly) (G : BivPoly),
  (2 <= qp_len P)%nat ->
  (2 <= qp_len Q0)%nat ->
  let '(c, U, V) := biv_annihilator_cert P Q0 G in
  (2 <= qp_len c)%nat /\
  (qp_deg c <= qp_deg P * qp_deg Q0)%nat /\
  qp_coeff c (qp_deg c) == 1 /\
  (forall x y : Q,
    qp_eval c (bp_eval G x y) ==
    bp_eval U x y * qp_eval P x + bp_eval V x y * qp_eval Q0 y).
Proof.
  intros P Q0 G HP2 HQ2; cbv zeta.
  unfold biv_annihilator_cert.
  set (dP := qp_deg P); set (dQ := qp_deg Q0).
  assert (HdP_pos : (1 <= dP)%nat) by (unfold dP, qp_deg; lia).
  assert (HdQ_pos : (1 <= dQ)%nat) by (unfold dQ, qp_deg; lia).
  set (D := (dP * dQ)%nat).
  set (dms := map (fun m => biv_divmod P Q0 (bp_pow G m)) (seq 0 (S D))).
  set (Us := map (fun t => fst (fst t)) dms).
  set (Vs := map (fun t => snd (fst t)) dms).
  set (Rs := map snd dms).
  set (vecs := map (biv_flatten dP dQ) Rs).
  (* Head vector v0 corresponds to G^0 = [[1]] *)
  assert (Hvecs_cons : vecs =
    biv_flatten dP dQ (biv_red P Q0 [[1]]) ::
    map (biv_flatten dP dQ) (map (fun m => biv_red P Q0 (bp_pow G m)) (seq 1 D))).
  { unfold vecs, Rs, dms, biv_red; cbn [seq map]; f_equal.
    rewrite !map_map; reflexivity. }
  assert (Hv0_nz : exists i0 : nat,
    (i0 < D)%nat /\ ~ qv_nth (biv_flatten dP dQ (biv_red P Q0 [[1]])) i0 == 0).
  { exists 0%nat; split; [unfold D; nia |].
    pose proof (biv_flatten_nth dP dQ (biv_red P Q0 [[1]]) 0%nat 0%nat HdQ_pos HdP_pos) as Hf00.
    simpl Nat.mul in Hf00; simpl Nat.add in Hf00.
    rewrite Hf00, (biv_red_one_entry00 P Q0 HP2 HQ2); lra. }
  set (v0 := biv_flatten dP dQ (biv_red P Q0 [[1]])).
  set (vrest := map (biv_flatten dP dQ) (map (fun m => biv_red P Q0 (bp_pow G m)) (seq 1 D))).
  assert (Hvrest_len : (D <= length vrest)%nat)
    by (unfold vrest; rewrite !length_map, length_seq; lia).
  pose proof (min_dep_poly_nonconst D v0 vrest Hvrest_len Hv0_nz) as Hdep; cbv zeta in Hdep.
  unfold v0, vrest in Hdep; rewrite <- Hvecs_cons in Hdep.
  set (c := min_dep_poly D vecs) in *.
  destruct Hdep as [Hc2 [Hdeg_le [Hmonic Hann]]].
  assert (Hvecs_len : (S D <= length vecs)%nat)
    by (unfold vecs, Rs, dms; rewrite !length_map, length_seq; lia).
  pose proof (min_dep_poly_spec D vecs Hvecs_len)
    as [_ [Hlen_c _]].
  fold c in Hlen_c.
  split; [exact Hc2 | split; [exact Hdeg_le | split; [exact Hmonic |]]].
  intros x y.
  rewrite !bp_eval_lin_comb_poly.
  (* All Rs satisfy reduced bounds *)
  assert (Hall_Rs : Forall (fun R =>
    (length R <= dQ)%nat /\ (forall j : nat, (qp_len (nth j R []) <= dP)%nat)) Rs).
  { unfold Rs, dms. apply Forall_forall. intros R HR.
    apply in_map_iff in HR; destruct HR as [t [<- Ht]].
    apply in_map_iff in Ht; destruct Ht as [m [<- _]].
    pose proof (biv_divmod_spec P Q0 (bp_pow G m) HP2 HQ2) as Hbs; cbv zeta in Hbs.
    destruct (biv_divmod P Q0 (bp_pow G m)) as [[Um Vm] Rm]; cbn [snd].
    exact (conj (proj1 Hbs) (proj1 (proj2 Hbs))). }
  pose proof (bp_lin_comb_reduced_zero c Rs dP dQ x y Hall_Rs Hann) as HRs0.
  (* Sum the identity G^m(x, y) == U_m*P(x) + V_m*Q0(y) + R_m(x, y) along (c, seq 0 (S D)) *)
  assert (Hsum_id : forall (cs : QPoly) (s0 k : nat),
    (length cs <= k)%nat ->
    qpow (bp_eval G x y) s0 * qp_eval cs (bp_eval G x y) ==
    bp_lin_comb_eval cs (map (fun m => fst (fst (biv_divmod P Q0 (bp_pow G m)))) (seq s0 k)) x y * qp_eval P x +
    bp_lin_comb_eval cs (map (fun m => snd (fst (biv_divmod P Q0 (bp_pow G m)))) (seq s0 k)) x y * qp_eval Q0 y +
    bp_lin_comb_eval cs (map (fun m => snd (biv_divmod P Q0 (bp_pow G m))) (seq s0 k)) x y).
  { clear -HP2 HQ2; induction cs as [|a cs' IH]; intros s0 [|k'] Hlk; simpl in Hlk;
      [cbn [qp_eval bp_lin_comb_eval]; qring
      | cbn [seq map qp_eval bp_lin_comb_eval]; qring
      | lia |].
    cbn [seq map qp_eval bp_lin_comb_eval].
    pose proof (biv_divmod_spec P Q0 (bp_pow G s0) HP2 HQ2) as Hdm; cbv zeta in Hdm.
    destruct (biv_divmod P Q0 (bp_pow G s0)) as [[U0 V0] R0]; cbn [fst snd].
    destruct Hdm as [_ [_ Heq0]].
    pose proof (Heq0 x y) as Hxy0; rewrite bp_eval_pow in Hxy0.
    pose proof (IH (S s0) k' ltac:(lia)) as Hrec; cbn [qpow] in Hrec.
    nra. }
  pose proof (Hsum_id c 0%nat (S D) Hlen_c) as Hmain.
  cbn [qpow] in Hmain.
  assert (EUs : Us = map (fun m => fst (fst (biv_divmod P Q0 (bp_pow G m)))) (seq 0 (S D)))
    by (unfold Us, dms; rewrite map_map; reflexivity).
  assert (EVs : Vs = map (fun m => snd (fst (biv_divmod P Q0 (bp_pow G m)))) (seq 0 (S D)))
    by (unfold Vs, dms; rewrite map_map; reflexivity).
  assert (ERs : Rs = map (fun m => snd (biv_divmod P Q0 (bp_pow G m))) (seq 0 (S D)))
    by (unfold Rs, dms; rewrite map_map; reflexivity).
  rewrite <- EUs, <- EVs, <- ERs, HRs0 in Hmain; lra.
Qed.

(* Canonical bivariate expressions for x + y, x - y, and x * y *)
Definition bp_x_plus_y : BivPoly := [[0; 1]; [1]].
Definition bp_x_minus_y : BivPoly := [[0; 1]; [-(1)]].
Definition bp_x_mul_y : BivPoly := [[]; [0; 1]].

Lemma bp_eval_x_plus_y : forall x y : Q, bp_eval bp_x_plus_y x y == x + y.
Proof. intros x y; unfold bp_x_plus_y; cbn [bp_eval qp_eval]; qring. Qed.

Lemma bp_eval_x_minus_y : forall x y : Q, bp_eval bp_x_minus_y x y == x - y.
Proof. intros x y; unfold bp_x_minus_y; cbn [bp_eval qp_eval]; qring. Qed.

Lemma bp_eval_x_mul_y : forall x y : Q, bp_eval bp_x_mul_y x y == x * y.
Proof. intros x y; unfold bp_x_mul_y; cbn [bp_eval qp_eval]; qring. Qed.

(** ★ EXECUTABLE vm_compute ANNIHILATOR CERTIFICATES:
    1. Minimal polynomial of sqrt(2) + sqrt(3) is t^4 - 10*t^2 + 1!
    2. Minimal polynomial of sqrt(2) * sqrt(3) = sqrt(6) is t^2 - 6! *)
Example biv_annihilator_sqrt2_plus_sqrt3 :
  biv_annihilator [-(2); 0; 1] [-(3); 0; 1] bp_x_plus_y = [1; 0; -(10); 0; 1].
Proof. vm_compute. reflexivity. Qed.

Example biv_annihilator_sqrt2_mul_sqrt3 :
  biv_annihilator [-(2); 0; 1] [-(3); 0; 1] bp_x_mul_y = [-(6); 0; 1].
Proof. vm_compute. reflexivity. Qed.

(* ---- 3C. Algebraic RealProcess Subfield Closure (+, -, opp, *, inv) ---- *)

Definition proc_zero : PC.RealProcess := PC.const_process 0.
Definition proc_one : PC.RealProcess := PC.const_process 1.
Definition proc_of_Q (q : Q) : PC.RealProcess := PC.const_process q.
Definition proc_add (R1 R2 : PC.RealProcess) : PC.RealProcess := fun n => R1 n + R2 n.
Definition proc_opp (R : PC.RealProcess) : PC.RealProcess := fun n => - R n.
Definition proc_sub (R1 R2 : PC.RealProcess) : PC.RealProcess := fun n => R1 n - R2 n.
Definition proc_mul (R1 R2 : PC.RealProcess) : PC.RealProcess := fun n => R1 n * R2 n.
Definition proc_inv (R : PC.RealProcess) : PC.RealProcess := fun n => / R n.

Definition proc_apart_zero (R : PC.RealProcess) : Prop :=
  exists (eta : Q) (N : nat),
    0 < eta /\ forall n : nat, (N <= n)%nat -> eta <= Qabs (R n).

(** Predicate of algebraic Cauchy-real processes (III-A & XI-B) *)
Definition is_alg_real_proc (R : PC.RealProcess) : Prop :=
  PC.is_Cauchy R /\
  exists (p : QPoly) (a b : Q),
    (2 <= qp_len p)%nat /\ gives_alg_root p a b R.

Fixpoint bp_box_bound (B : BivPoly) (M : Q) : Q :=
  match B with
  | [] => 0
  | row :: rest => qp_box_bound row M + M * bp_box_bound rest M
  end.

Lemma bp_box_bound_nonneg : forall (B : BivPoly) (M : Q),
  0 <= M -> 0 <= bp_box_bound B M.
Proof.
  induction B as [|row rest IH]; intros M HM; simpl; [lra |].
  pose proof (qp_box_bound_nonneg row M HM); pose proof (IH M HM); nra.
Qed.

Lemma bp_eval_le_box_bound : forall (B : BivPoly) (M x y : Q),
  0 <= M -> Qabs x <= M -> Qabs y <= M ->
  Qabs (bp_eval B x y) <= bp_box_bound B M.
Proof.
  induction B as [|row rest IH]; intros M x y HM Hx Hy; cbn [bp_eval bp_box_bound].
  - rewrite Qabs_pos; lra.
  - pose proof (Qabs_triangle (qp_eval row x) (y * bp_eval rest x y)) as Htri.
    rewrite Qabs_Qmult in Htri.
    pose proof (qp_eval_le_box_bound row M x HM Hx).
    pose proof (IH M x y HM Hx Hy).
    pose proof (Qabs_nonneg y); pose proof (Qabs_nonneg (bp_eval rest x y)).
    nra.
Qed.

(** General bivariate transfer: if R1, R2 are roots of P, Q0, then
    n => bp_eval G (R1 n) (R2 n) is a root of [biv_annihilator P Q0 G]! *)
Lemma biv_annihilator_gives_root :
  forall (P Q0 : QPoly) (G : BivPoly) (a1 b1 a2 b2 : Q) (R1 R2 : PC.RealProcess),
    (2 <= qp_len P)%nat ->
    (2 <= qp_len Q0)%nat ->
    gives_alg_root P a1 b1 R1 ->
    gives_alg_root Q0 a2 b2 R2 ->
    let c := biv_annihilator P Q0 G in
    let M := q_max (box_radius a1 b1) (box_radius a2 b2) in
    let BG := bp_box_bound G M in
    (2 <= qp_len c)%nat /\
    gives_alg_root c (- BG) BG (fun n => bp_eval G (R1 n) (R2 n)).
Proof.
  intros P Q0 G a1 b1 a2 b2 R1 R2 HP2 HQ2 [Hbox1 Hres1] [Hbox2 Hres2]; cbv zeta.
  pose proof (biv_annihilator_spec P Q0 G HP2 HQ2) as Hspec; cbv zeta in Hspec.
  unfold biv_annihilator.
  destruct (biv_annihilator_cert P Q0 G) as [[c U] V]; cbn [fst].
  destruct Hspec as [Hc2 [_ [_ Hid]]].
  set (M := q_max (box_radius a1 b1) (box_radius a2 b2)).
  assert (HM1 : box_radius a1 b1 <= M) by (unfold M; apply q_max_ge_l).
  assert (HM2 : box_radius a2 b2 <= M) by (unfold M; apply q_max_ge_r).
  assert (HM_pos : 0 <= M) by (pose proof (box_radius_pos a1 b1); lra).
  set (BG := bp_box_bound G M).
  split; [exact Hc2 | split].
  - intro n.
    destruct (Hbox1 n) as [Hl1 Hr1]; destruct (Hbox2 n) as [Hl2 Hr2].
    pose proof (in_interval_abs_le_radius a1 b1 (R1 n) Hl1 Hr1) as H1M.
    pose proof (in_interval_abs_le_radius a2 b2 (R2 n) Hl2 Hr2) as H2M.
    pose proof (bp_eval_le_box_bound G M (R1 n) (R2 n) HM_pos ltac:(lra) ltac:(lra)) as Hbd.
    apply Qabs_Qle_condition; exact Hbd.
  - intros eps Heps.
    set (BU := 1 + bp_box_bound U M).
    set (BV := 1 + bp_box_bound V M).
    assert (HBU : 1 <= BU) by (unfold BU; pose proof (bp_box_bound_nonneg U M HM_pos); lra).
    assert (HBV : 1 <= BV) by (unfold BV; pose proof (bp_box_bound_nonneg V M HM_pos); lra).
    pose proof (qdiv_exact ((1#2) * eps) BU ltac:(lra)) as HdU.
    pose proof (qdiv_exact ((1#2) * eps) BV ltac:(lra)) as HdV.
    destruct (Hres1 (((1#2) * eps) / BU) ltac:(clearbody BU; nra)) as [N1 HN1].
    destruct (Hres2 (((1#2) * eps) / BV) ltac:(clearbody BV; nra)) as [N2 HN2].
    exists (Nat.max N1 N2); intros n Hn.
    destruct (Hbox1 n) as [Hl1 Hr1]; destruct (Hbox2 n) as [Hl2 Hr2].
    pose proof (in_interval_abs_le_radius a1 b1 (R1 n) Hl1 Hr1) as H1M.
    pose proof (in_interval_abs_le_radius a2 b2 (R2 n) Hl2 Hr2) as H2M.
    pose proof (bp_eval_le_box_bound U M (R1 n) (R2 n) HM_pos ltac:(lra) ltac:(lra)) as HU_bd.
    pose proof (bp_eval_le_box_bound V M (R1 n) (R2 n) HM_pos ltac:(lra) ltac:(lra)) as HV_bd.
    pose proof (HN1 n ltac:(lia)) as Hp1.
    pose proof (HN2 n ltac:(lia)) as Hp2.
    sca_qabs_rw (Hid (R1 n) (R2 n)).
    pose proof (Qabs_triangle (bp_eval U (R1 n) (R2 n) * qp_eval P (R1 n))
                              (bp_eval V (R1 n) (R2 n) * qp_eval Q0 (R2 n))) as Htri.
    rewrite !Qabs_Qmult in Htri.
    pose proof (Qabs_nonneg (qp_eval P (R1 n))); pose proof (Qabs_nonneg (qp_eval Q0 (R2 n))).
    pose proof (Qabs_nonneg (bp_eval U (R1 n) (R2 n))); pose proof (Qabs_nonneg (bp_eval V (R1 n) (R2 n))).
    assert (HU1 : Qabs (bp_eval U (R1 n) (R2 n)) <= BU) by (unfold BU; lra).
    assert (HV1 : Qabs (bp_eval V (R1 n) (R2 n)) <= BV) by (unfold BV; lra).
    clearbody BU BV M BG; nra.
Qed.

Lemma proc_of_Q_is_alg : forall q : Q, is_alg_real_proc (proc_of_Q q).
Proof.
  intro q. split; [apply PC.const_is_Cauchy |].
  exists [-(q); 1], q, q.
  split.
  - unfold fp_len; simpl; destruct (Qeq_dec 1 0); [lra | lia].
  - split.
    + intro n; unfold proc_of_Q, PC.const_process; lra.
    + intros eps Heps; exists 0%nat; intros n _.
      unfold proc_of_Q, PC.const_process; cbn [qp_eval].
      assert (E : -(q) + q * (1 + q * 0) == 0) by qring.
      sca_qabs_rw E; rewrite Qabs_pos; lra.
Qed.

Lemma proc_zero_is_alg : is_alg_real_proc proc_zero.
Proof. exact (proc_of_Q_is_alg 0). Qed.

Lemma proc_one_is_alg : is_alg_real_proc proc_one.
Proof. exact (proc_of_Q_is_alg 1). Qed.

Lemma proc_add_is_Cauchy : forall R1 R2 : PC.RealProcess,
  PC.is_Cauchy R1 -> PC.is_Cauchy R2 -> PC.is_Cauchy (proc_add R1 R2).
Proof.
  intros R1 R2 H1 H2 eps Heps.
  destruct (H1 ((1#2) * eps) ltac:(lra)) as [N1 HN1].
  destruct (H2 ((1#2) * eps) ltac:(lra)) as [N2 HN2].
  exists (Nat.max N1 N2); intros m n Hm Hn.
  unfold proc_add.
  assert (E : (R1 m + R2 m) - (R1 n + R2 n) == (R1 m - R1 n) + (R2 m - R2 n)) by qring.
  sca_qabs_rw E.
  pose proof (Qabs_triangle (R1 m - R1 n) (R2 m - R2 n)).
  pose proof (HN1 m n ltac:(lia) ltac:(lia)); pose proof (HN2 m n ltac:(lia) ltac:(lia)); lra.
Qed.

Lemma proc_opp_is_Cauchy : forall R : PC.RealProcess,
  PC.is_Cauchy R -> PC.is_Cauchy (proc_opp R).
Proof.
  intros R H eps Heps.
  destruct (H eps Heps) as [N HN]; exists N; intros m n Hm Hn.
  unfold proc_opp.
  assert (E : - R m - - R n == - (R m - R n)) by qring.
  sca_qabs_rw E; rewrite Qabs_opp; exact (HN m n Hm Hn).
Qed.

Lemma proc_sub_is_Cauchy : forall R1 R2 : PC.RealProcess,
  PC.is_Cauchy R1 -> PC.is_Cauchy R2 -> PC.is_Cauchy (proc_sub R1 R2).
Proof.
  intros R1 R2 H1 H2 eps Heps.
  destruct (H1 ((1#2) * eps) ltac:(lra)) as [N1 HN1].
  destruct (H2 ((1#2) * eps) ltac:(lra)) as [N2 HN2].
  exists (Nat.max N1 N2); intros m n Hm Hn.
  unfold proc_sub.
  assert (E : (R1 m - R2 m) - (R1 n - R2 n) == (R1 m - R1 n) + - (R2 m - R2 n)) by qring.
  sca_qabs_rw E.
  pose proof (Qabs_triangle (R1 m - R1 n) (- (R2 m - R2 n))).
  rewrite Qabs_opp in H; pose proof (HN1 m n ltac:(lia) ltac:(lia));
  pose proof (HN2 m n ltac:(lia) ltac:(lia)); lra.
Qed.

Lemma proc_mul_bounded_Cauchy : forall (R1 R2 : PC.RealProcess) (a1 b1 a2 b2 : Q),
  (forall n : nat, a1 <= R1 n /\ R1 n <= b1) ->
  (forall n : nat, a2 <= R2 n /\ R2 n <= b2) ->
  PC.is_Cauchy R1 -> PC.is_Cauchy R2 ->
  PC.is_Cauchy (proc_mul R1 R2).
Proof.
  intros R1 R2 a1 b1 a2 b2 Hb1 Hb2 Hc1 Hc2 eps Heps.
  set (M := q_max (box_radius a1 b1) (box_radius a2 b2)).
  assert (HM1 : box_radius a1 b1 <= M) by (unfold M; apply q_max_ge_l).
  assert (HM2 : box_radius a2 b2 <= M) by (unfold M; apply q_max_ge_r).
  assert (HM_pos : 1 <= M) by (pose proof (box_radius_pos a1 b1); lra).
  pose proof (qdiv_exact ((1#2) * eps) M ltac:(lra)) as Hdiv.
  destruct (Hc1 (((1#2) * eps) / M) ltac:(clearbody M; nra)) as [N1 HN1].
  destruct (Hc2 (((1#2) * eps) / M) ltac:(clearbody M; nra)) as [N2 HN2].
  exists (Nat.max N1 N2); intros m n Hm Hn; unfold proc_mul.
  assert (E : R1 m * R2 m - R1 n * R2 n == R2 m * (R1 m - R1 n) + R1 n * (R2 m - R2 n)) by qring.
  sca_qabs_rw E.
  pose proof (Qabs_triangle (R2 m * (R1 m - R1 n)) (R1 n * (R2 m - R2 n))) as Htri.
  rewrite !Qabs_Qmult in Htri.
  destruct (Hb2 m) as [H2l H2r]; destruct (Hb1 n) as [H1l H1r].
  pose proof (in_interval_abs_le_radius a2 b2 (R2 m) H2l H2r) as HR2M.
  pose proof (in_interval_abs_le_radius a1 b1 (R1 n) H1l H1r) as HR1M.
  pose proof (HN1 m n ltac:(lia) ltac:(lia)); pose proof (HN2 m n ltac:(lia) ltac:(lia)).
  pose proof (Qabs_nonneg (R1 m - R1 n)); pose proof (Qabs_nonneg (R2 m - R2 n)).
  pose proof (Qabs_nonneg (R2 m)); pose proof (Qabs_nonneg (R1 n)).
  assert (Qabs (R2 m) <= M) by lra; assert (Qabs (R1 n) <= M) by lra.
  clearbody M; nra.
Qed.

Lemma gives_alg_root_ext_eq : forall (p : QPoly) (a b : Q) (R1 R2 : PC.RealProcess),
  (forall n : nat, R1 n == R2 n) ->
  (forall n : nat, a <= R2 n /\ R2 n <= b) ->
  gives_alg_root p a b R1 ->
  gives_alg_root p a b R2.
Proof.
  intros p a b R1 R2 Heq Hbox2 [_ Hres1].
  split; [exact Hbox2 |].
  intros eps Heps; destruct (Hres1 eps Heps) as [N HN]; exists N; intros n Hn.
  assert (E : qp_eval p (R2 n) == qp_eval p (R1 n)) by (apply qp_eval_wd_x; symmetry; apply Heq).
  sca_qabs_rw E; exact (HN n Hn).
Qed.

Theorem alg_real_proc_add : forall R1 R2 : PC.RealProcess,
  is_alg_real_proc R1 -> is_alg_real_proc R2 -> is_alg_real_proc (proc_add R1 R2).
Proof.
  intros R1 R2 [Hc1 [p1 [a1 [b1 [Hp1 Hr1]]]]] [Hc2 [p2 [a2 [b2 [Hp2 Hr2]]]]].
  split; [exact (proc_add_is_Cauchy R1 R2 Hc1 Hc2) |].
  pose proof (biv_annihilator_gives_root p1 p2 bp_x_plus_y a1 b1 a2 b2 R1 R2 Hp1 Hp2 Hr1 Hr2) as Hb;
    cbv zeta in Hb.
  destruct Hb as [Hc_len [HboxG HresG]].
  set (c := biv_annihilator p1 p2 bp_x_plus_y) in *.
  set (BG := bp_box_bound bp_x_plus_y (q_max (box_radius a1 b1) (box_radius a2 b2))) in *.
  exists c, (- BG), BG; split; [exact Hc_len |].
  apply (gives_alg_root_ext_eq c (- BG) BG (fun n => bp_eval bp_x_plus_y (R1 n) (R2 n)) (proc_add R1 R2)).
  - intro n; unfold proc_add; apply bp_eval_x_plus_y.
  - intro n; pose proof (HboxG n) as Hbn; pose proof (bp_eval_x_plus_y (R1 n) (R2 n)); unfold proc_add; lra.
  - exact (conj HboxG HresG).
Qed.

Theorem alg_real_proc_sub : forall R1 R2 : PC.RealProcess,
  is_alg_real_proc R1 -> is_alg_real_proc R2 -> is_alg_real_proc (proc_sub R1 R2).
Proof.
  intros R1 R2 [Hc1 [p1 [a1 [b1 [Hp1 Hr1]]]]] [Hc2 [p2 [a2 [b2 [Hp2 Hr2]]]]].
  split; [exact (proc_sub_is_Cauchy R1 R2 Hc1 Hc2) |].
  pose proof (biv_annihilator_gives_root p1 p2 bp_x_minus_y a1 b1 a2 b2 R1 R2 Hp1 Hp2 Hr1 Hr2) as Hb;
    cbv zeta in Hb.
  destruct Hb as [Hc_len [HboxG HresG]].
  set (c := biv_annihilator p1 p2 bp_x_minus_y) in *.
  set (BG := bp_box_bound bp_x_minus_y (q_max (box_radius a1 b1) (box_radius a2 b2))) in *.
  exists c, (- BG), BG; split; [exact Hc_len |].
  apply (gives_alg_root_ext_eq c (- BG) BG (fun n => bp_eval bp_x_minus_y (R1 n) (R2 n)) (proc_sub R1 R2)).
  - intro n; unfold proc_sub; apply bp_eval_x_minus_y.
  - intro n; pose proof (HboxG n) as Hbn; pose proof (bp_eval_x_minus_y (R1 n) (R2 n)); unfold proc_sub; lra.
  - exact (conj HboxG HresG).
Qed.

Theorem alg_real_proc_opp : forall R : PC.RealProcess,
  is_alg_real_proc R -> is_alg_real_proc (proc_opp R).
Proof.
  intros R HR.
  pose proof (alg_real_proc_sub proc_zero R proc_zero_is_alg HR) as [Hc [p [a [b [Hp2 Hr]]]]].
  split; [exact (proc_opp_is_Cauchy R (proj1 HR)) |].
  exists p, a, b; split; [exact Hp2 |].
  apply (gives_alg_root_ext_eq p a b (proc_sub proc_zero R) (proc_opp R)).
  - intro n; unfold proc_sub, proc_zero, PC.const_process, proc_opp; qring.
  - intro n; destruct (proj1 Hr n); unfold proc_sub, proc_zero, PC.const_process, proc_opp in *; lra.
  - exact Hr.
Qed.

Theorem alg_real_proc_mul : forall R1 R2 : PC.RealProcess,
  is_alg_real_proc R1 -> is_alg_real_proc R2 -> is_alg_real_proc (proc_mul R1 R2).
Proof.
  intros R1 R2 [Hc1 [p1 [a1 [b1 [Hp1 Hr1]]]]] [Hc2 [p2 [a2 [b2 [Hp2 Hr2]]]]].
  split; [exact (proc_mul_bounded_Cauchy R1 R2 a1 b1 a2 b2 (proj1 Hr1) (proj1 Hr2) Hc1 Hc2) |].
  pose proof (biv_annihilator_gives_root p1 p2 bp_x_mul_y a1 b1 a2 b2 R1 R2 Hp1 Hp2 Hr1 Hr2) as Hb;
    cbv zeta in Hb.
  destruct Hb as [Hc_len [HboxG HresG]].
  set (c := biv_annihilator p1 p2 bp_x_mul_y) in *.
  set (BG := bp_box_bound bp_x_mul_y (q_max (box_radius a1 b1) (box_radius a2 b2))) in *.
  exists c, (- BG), BG; split; [exact Hc_len |].
  apply (gives_alg_root_ext_eq c (- BG) BG (fun n => bp_eval bp_x_mul_y (R1 n) (R2 n)) (proc_mul R1 R2)).
  - intro n; unfold proc_mul; apply bp_eval_x_mul_y.
  - intro n; pose proof (HboxG n) as Hbn; pose proof (bp_eval_x_mul_y (R1 n) (R2 n)); unfold proc_mul; lra.
  - exact (conj HboxG HresG).
Qed.

(** ★ CONSTRUCTIVE ZERO-OR-APARTNESS THEOREM FOR ALGEBRAIC REAL PROCESSES:
    Unlike general Cauchy reals (where [~ R ~~ 0 -> R # 0] requires Markov's Principle),
    EVERY algebraic real process constructively satisfies
      [proc_apart_zero R \/ PC.process_equiv R proc_zero]! *)
Theorem alg_real_proc_zero_or_apart : forall R : PC.RealProcess,
  is_alg_real_proc R ->
  proc_apart_zero R \/ PC.process_equiv R proc_zero.
Proof.
  intros R [Hcau [p [a [b [Hp2 Hrp]]]]].
  pose proof (proj1 (qp_squarefree_is_squarefree p Hp2)) as Hsf.
  pose proof (proj1 (gives_alg_root_iff_squarefree p a b R Hp2) Hrp) as [Hbox Hres].
  set (s := qp_squarefree p) in *.
  destruct (Qeq_dec (qp_eval s 0) 0) as [Hs0 | Hs0_nz].
  - (* s(0) == 0 and s is squarefree => s'(0) != 0, so 0 is an isolated root of s! *)
    assert (Hds0_nz : ~ qp_eval (qp_deriv s) 0 == 0).
    { intro Hds0.
      destruct (qp_squarefree_bezout s Hsf) as [u [v Hbez]].
      pose proof (qp_eval_compat _ _ 0 0 Hbez (Qeq_refl 0)) as Hev.
      rewrite qp_eval_add, !qp_eval_mul, Hs0, Hds0 in Hev; cbn [qp_eval] in Hev; lra. }
    pose proof (qabs_pos_of_nz (qp_eval (qp_deriv s) 0) Hds0_nz) as Hds0_pos.
    set (d0 := Qabs (qp_eval (qp_deriv s) 0)).
    fold d0 in Hds0_pos.
    set (M1 := 2 : Q).
    set (L2 := 1 + qp_slope_lip s M1).
    assert (HL2_pos : 1 <= L2) by (unfold L2, M1; pose proof (qp_slope_lip_nonneg s 2 ltac:(lra)); lra).
    set (r0 := q_min (1#2) (d0 / (8 * L2))).
    pose proof (qdiv_exact d0 (8 * L2) ltac:(lra)) as Hr0_div.
    assert (Hr0_pos : 0 < r0)
      by (unfold r0; apply q_min_pos; [lra | clearbody L2 d0; nra]).
    assert (Hr0_le_half : r0 <= 1#2) by (unfold r0; apply q_min_le_l).
    assert (Hr0_le_d : r0 <= d0 / (8 * L2)) by (unfold r0; apply q_min_le_r).
    (* Check sep_slope s (-r0) r0 ((1#2) * d0) *)
    assert (Hsep0 : sep_slope s (- r0) r0 ((1#2) * d0)).
    { split; [lra |].
      intros x y Hx1 Hx2 Hy1 Hy2.
      assert (HxM1 : Qabs x <= M1) by (unfold M1; apply Qabs_Qle_condition; lra).
      assert (HyM1 : Qabs y <= M1) by (unfold M1; apply Qabs_Qle_condition; lra).
      assert (H0M1 : Qabs 0 <= M1) by (unfold M1; rewrite Qabs_pos; lra).
      pose proof (qp_div_diff_near_deriv s M1 0 x y ltac:(unfold M1; lra) H0M1 HxM1 HyM1) as Hnear.
      assert (Ex0 : Qabs (x - 0) <= r0)
        by (assert (E1 : x - 0 == x) by qring; sca_qabs_rw E1; apply Qabs_Qle_condition; lra).
      assert (Ey0 : Qabs (y - 0) <= r0)
        by (assert (E2 : y - 0 == y) by qring; sca_qabs_rw E2; apply Qabs_Qle_condition; lra).
      pose proof (qp_slope_lip_nonneg s M1 ltac:(unfold M1; lra)) as Hsl0.
      assert (Htri : d0 <= Qabs (qp_div_diff s x y - qp_eval (qp_deriv s) 0) + Qabs (qp_div_diff s x y)).
      { unfold d0.
        assert (E3 : qp_eval (qp_deriv s) 0 ==
                     - (qp_div_diff s x y - qp_eval (qp_deriv s) 0) + qp_div_diff s x y) by qring.
        sca_qabs_rw E3; eapply Qle_trans; [apply Qabs_triangle | rewrite Qabs_opp; lra]. }
      assert (Hsl_le : qp_slope_lip s M1 <= L2) by (unfold L2; lra).
      clearbody d0 L2 r0 M1 s; nra. }
    destruct (Hcau ((1#3) * r0) ltac:(lra)) as [Nc HNc].
    destruct (Qlt_le_dec (Qabs (R Nc)) ((2#3) * r0)) as [Hclose | Hfar].
    + right.
      (* For all n >= Nc, |R n| <= r0; clamp R to [-r0, r0] and apply alg_root_unique_class! *)
      assert (Hall_in : forall n : nat, (Nc <= n)%nat -> - r0 <= R n /\ R n <= r0).
      { intros n Hn.
        pose proof (HNc n Nc Hn (Nat.le_refl Nc)) as Hdiff.
        apply Qlt_le_weak in Hdiff; apply Qabs_Qle_condition in Hdiff.
        pose proof (proj1 (Qabs_Qle_condition (R Nc) ((2#3) * r0)) ltac:(lra)); lra. }
      set (Rcl := fun n : nat =>
        if q_nonpos (R n - (- r0)) then - r0
        else if q_nonpos (r0 - R n) then r0
        else R n).
      assert (HRcl_eq : forall n : nat, (Nc <= n)%nat -> Rcl n == R n).
      { intros n Hn; unfold Rcl; destruct (Hall_in n Hn) as [Hlo Hhi].
        destruct (q_nonpos (R n - - r0)) eqn:E1; [apply q_nonpos_iff in E1; lra |].
        destruct (q_nonpos (r0 - R n)) eqn:E2; [apply q_nonpos_iff in E2; lra | reflexivity]. }
      assert (HRcl_root : gives_alg_root s (- r0) r0 Rcl).
      { split.
        - intro n; unfold Rcl.
          destruct (q_nonpos (R n - - r0)) eqn:E1; [lra |].
          destruct (q_nonpos (r0 - R n)) eqn:E2; [lra |].
          assert (- r0 < R n)
            by (destruct (Qlt_le_dec (- r0) (R n)); [assumption | assert (R n - - r0 <= 0) as Hnp by lra; apply q_nonpos_iff in Hnp; rewrite Hnp in E1; discriminate]).
          assert (R n < r0)
            by (destruct (Qlt_le_dec (R n) r0); [assumption | assert (r0 - R n <= 0) as Hnp by lra; apply q_nonpos_iff in Hnp; rewrite Hnp in E2; discriminate]).
          lra.
        - intros eps Heps; destruct (Hres eps Heps) as [Nr HNr].
          exists (Nat.max Nc Nr); intros n Hn.
          assert (E : qp_eval s (Rcl n) == qp_eval s (R n))
            by (apply qp_eval_wd_x, HRcl_eq; lia).
          sca_qabs_rw E; apply HNr; lia. }
      assert (Hzero_root : gives_alg_root s (- r0) r0 proc_zero).
      { split; [intro n; unfold proc_zero, PC.const_process; lra |].
        intros eps Heps; exists 0%nat; intros n _.
        unfold proc_zero, PC.const_process; sca_qabs_rw Hs0; rewrite Qabs_pos; lra. }
      pose proof (alg_root_unique_class s (- r0) r0 ((1#2) * d0) Rcl proc_zero Hsep0 HRcl_root Hzero_root)
        as Heq_cl.
      apply (proc_equiv_trans R Rcl proc_zero); [| exact Heq_cl].
      intros eps Heps; exists Nc; intros n Hn.
      assert (E : R n - Rcl n == 0) by (rewrite (HRcl_eq n Hn); qring).
      sca_qabs_rw E; rewrite Qabs_pos; lra.
    + left.
      exists ((1#3) * r0), Nc; split; [lra |].
      intros n Hn.
      pose proof (HNc n Nc Hn (Nat.le_refl Nc)) as Hdiff.
      assert (Htri : Qabs (R Nc) <= Qabs (R Nc - R n) + Qabs (R n)).
      { assert (E : R Nc == (R Nc - R n) + R n) by qring.
        sca_qabs_rw E; apply Qabs_triangle. }
      assert (Eopp : Qabs (R Nc - R n) == Qabs (R n - R Nc))
        by (assert (Eo : R Nc - R n == - (R n - R Nc)) by qring; sca_qabs_rw Eo; apply Qabs_opp).
      lra.
  - (* ~ s(0) == 0 => R is bounded away from 0 directly by Lipschitz continuity of s! *)
    left.
    set (M := q_max (box_radius a b) 1).
    assert (HM1 : box_radius a b <= M) by (unfold M; apply q_max_ge_l).
    assert (HM_ge1 : 1 <= M) by (unfold M; apply q_max_ge_r).
    set (L := qp_lip_const s M).
    pose proof (qp_lip_const_pos s M ltac:(lra)) as HL1; fold L in HL1.
    pose proof (qabs_pos_of_nz (qp_eval s 0) Hs0_nz) as Hs0_pos.
    set (c0 := (1#2) * Qabs (qp_eval s 0)).
    set (eta := c0 / L).
    pose proof (qdiv_exact c0 L ltac:(lra)) as Hdiv; fold eta in Hdiv.
    assert (Heta_pos : 0 < eta) by (unfold c0 in *; clearbody L eta; nra).
    destruct (Hres c0 ltac:(unfold c0; lra)) as [N HN].
    exists eta, N; split; [exact Heta_pos |].
    intros n Hn.
    destruct (Hbox n) as [Han Hnb].
    pose proof (in_interval_abs_le_radius a b (R n) Han Hnb) as Hrn_ab.
    assert (H0M : Qabs 0 <= M) by (rewrite Qabs_pos; lra).
    pose proof (qp_eval_lipschitz s M (R n) 0 ltac:(lra) ltac:(lra) H0M) as Hlip; fold L in Hlip.
    assert (Ern : Qabs (R n - 0) == Qabs (R n))
      by (assert (E0 : R n - 0 == R n) by qring; sca_qabs_rw E0; reflexivity).
    rewrite Ern in Hlip.
    pose proof (HN n Hn) as Hsm.
    assert (Htri : Qabs (qp_eval s 0) <=
                   Qabs (qp_eval s (R n) - qp_eval s 0) + Qabs (qp_eval s (R n))).
    { assert (E : qp_eval s 0 == - (qp_eval s (R n) - qp_eval s 0) + qp_eval s (R n)) by qring.
      sca_qabs_rw E; eapply Qle_trans; [apply Qabs_triangle | rewrite Qabs_opp; lra]. }
    assert (Hc0_le : c0 <= Qabs (qp_eval s (R n) - qp_eval s 0)) by (unfold c0 in *; lra).
    clearbody L eta c0 M s; nra.
Qed.

Corollary alg_real_proc_apart_iff_not_zero : forall R : PC.RealProcess,
  is_alg_real_proc R ->
  (~ PC.process_equiv R proc_zero <-> proc_apart_zero R).
Proof.
  intros R Hal. split.
  - intro Hnot0.
    destruct (alg_real_proc_zero_or_apart R Hal) as [Hap | Hz]; [exact Hap | contradiction].
  - intros [eta [N [Heta HN]]] Hz.
    destruct (Hz ((1#2) * eta) ltac:(lra)) as [Nz HNz].
    pose proof (HN (Nat.max N Nz) ltac:(lia)) as Hge.
    pose proof (HNz (Nat.max N Nz) ltac:(lia)) as Hlt.
    unfold proc_zero, PC.const_process in Hlt.
    assert (E : R (Nat.max N Nz) - 0 == R (Nat.max N Nz)) by qring.
    pose proof (Qabs_wd _ _ E) as Ea; lra.
Qed.

(* Strip factors of x from P so that constant term is nonzero, then reverse! *)
Fixpoint qp_strip_zero_roots (fuel : nat) (p : QPoly) : QPoly :=
  match fuel, p with
  | 0%nat, _ => p
  | S fuel', [] => []
  | S fuel', c :: rest =>
      if Qeq_bool c 0 then qp_strip_zero_roots fuel' rest
      else c :: rest
  end.

Definition qp_reciprocal_annihilator (p : QPoly) : QPoly :=
  let t := qp_trim p in
  let u := qp_strip_zero_roots (length t) t in
  rev u.

Lemma qp_eval_app : forall (u w : QPoly) (z : Q),
  qp_eval (u ++ w) z == qp_eval u z + qpow z (length u) * qp_eval w z.
Proof.
  induction u as [|c u' IH]; intros w z; cbn [app length qp_eval qpow]; [qring |].
  rewrite (IH w z); qring.
Qed.

Lemma qpow_inv_cancel : forall (x : Q) (m : nat),
  ~ x == 0 -> qpow x m * qpow (/ x) m == 1.
Proof.
  intros x m Hnz; induction m as [|m' IH]; cbn [qpow]; [qring |].
  transitivity ((x * / x) * (qpow x m' * qpow (/ x) m')); [qring |].
  rewrite IH; field; exact Hnz.
Qed.

Lemma qp_eval_rev_reciprocal : forall (u : QPoly) (x : Q),
  ~ x == 0 ->
  qpow x (length u) * qp_eval (rev u) (/ x) == x * qp_eval u x.
Proof.
  induction u as [|c u' IH]; intros x Hnz; cbn [rev length qp_eval qpow]; [qring |].
  rewrite qp_eval_app, length_rev; cbn [qp_eval].
  transitivity (x * (qpow x (length u') * qp_eval (rev u') (/ x)) +
                x * (qpow x (length u') * qpow (/ x) (length u')) * (c + / x * 0));
    [qring |].
  rewrite (IH x Hnz), (qpow_inv_cancel x (length u') Hnz).
  qring.
Qed.

Lemma qp_strip_zero_roots_spec : forall (fuel : nat) (t : QPoly),
  (length t <= fuel)%nat ->
  t <> [] ->
  ~ last t 0 == 0 ->
  let u := qp_strip_zero_roots fuel t in
  (1 <= length u)%nat /\
  (length u <= length t)%nat /\
  ~ hd 0 u == 0 /\
  ~ last u 0 == 0 /\
  (exists k : nat, forall x : Q, qp_eval t x == qpow x k * qp_eval u x).
Proof.
  induction fuel as [|fuel' IH]; intros t Hle Hne Hlast; [destruct t; [congruence | simpl in Hle; lia] |].
  destruct t as [|c rest]; [congruence |]; cbv zeta; cbn [qp_strip_zero_roots].
  destruct (Qeq_bool c 0) eqn:Ec0.
  - apply Qeq_bool_iff in Ec0.
    assert (Hrest_ne : rest <> []).
    { intro E0; subst rest; simpl in Hlast; contradiction. }
    assert (Hlast_r : ~ last rest 0 == 0)
      by (destruct rest; [congruence | exact Hlast]).
    destruct (IH rest ltac:(simpl in Hle; lia) Hrest_ne Hlast_r)
      as [Hu1 [Hu_le [Hhd_u [Hlast_u [k Hk]]]]].
    set (u := qp_strip_zero_roots fuel' rest) in *.
    split; [exact Hu1 | split; [simpl; lia | split; [exact Hhd_u | split; [exact Hlast_u |]]]].
    exists (S k); intro x; cbn [qp_eval qpow]; rewrite Ec0, (Hk x); qring.
  - apply Qeq_bool_neq in Ec0.
    split; [simpl; lia | split; [lia | split; [simpl; exact Ec0 | split; [exact Hlast |]]]].
    exists 0%nat; intro x; cbn [qpow]; qring.
Qed.

Fixpoint prefix_max_abs (R : PC.RealProcess) (n : nat) : Q :=
  match n with
  | 0%nat => 0
  | S n' => q_max (Qabs (R n')) (prefix_max_abs R n')
  end.

Lemma prefix_max_abs_ge : forall (R : PC.RealProcess) (N n : nat),
  (n < N)%nat -> Qabs (R n) <= prefix_max_abs R N.
Proof.
  intros R N; induction N as [|N' IH]; intros n Hlt; [lia |].
  cbn [prefix_max_abs].
  pose proof (q_max_ge_l (Qabs (R N')) (prefix_max_abs R N')).
  pose proof (q_max_ge_r (Qabs (R N')) (prefix_max_abs R N')).
  destruct (Nat.eq_dec n N') as [-> | Hne]; [lra | specialize (IH n ltac:(lia)); lra].
Qed.

Lemma prefix_max_abs_nonneg : forall (R : PC.RealProcess) (N : nat),
  0 <= prefix_max_abs R N.
Proof.
  intros R N; induction N as [|N' IH]; cbn [prefix_max_abs]; [lra |].
  pose proof (q_max_ge_r (Qabs (R N')) (prefix_max_abs R N')); lra.
Qed.

(** ★★ RECIPROCAL CLOSURE OF ALGEBRAIC REAL PROCESSES:
    If R is an algebraic real process with ~ (R ~~ 0), then [proc_inv R = fun n => / R n]
    is ALSO an algebraic real process AND [R * proc_inv R ~~ 1]! *)
Theorem alg_real_proc_inv : forall R : PC.RealProcess,
  is_alg_real_proc R ->
  ~ PC.process_equiv R proc_zero ->
  is_alg_real_proc (proc_inv R) /\
  PC.process_equiv (proc_mul R (proc_inv R)) proc_one.
Proof.
  intros R Hal Hnot0.
  pose proof (proj1 (alg_real_proc_apart_iff_not_zero R Hal) Hnot0) as [eta [N0 [Heta HN0]]].
  destruct Hal as [Hcau [p [a [b [Hp2 [Hbox Hres]]]]]].
  assert (HR_nz : forall n : nat, (N0 <= n)%nat -> ~ R n == 0).
  { intros n Hn Hz; pose proof (HN0 n Hn) as Hge.
    assert (Hz_le : Qabs (R n) <= 0) by (apply Qabs_Qle_condition; lra).
    lra. }
  assert (Hinv_bd_tail : forall n : nat, (N0 <= n)%nat -> Qabs (/ R n) <= 1 / eta).
  { intros n Hn.
    pose proof (HN0 n Hn) as Hge.
    assert (Hprod1 : Qabs (R n) * Qabs (/ R n) == 1).
    { rewrite <- Qabs_Qmult.
      assert (E : R n * / R n == 1) by (field; exact (HR_nz n Hn)).
      sca_qabs_rw E; rewrite Qabs_pos; lra. }
    pose proof (qdiv_exact 1 eta Heta) as Hdiv.
    pose proof (Qabs_nonneg (/ R n)); nra. }
  (* 1. R * proc_inv R ~~ 1 *)
  assert (Hmul_inv : PC.process_equiv (proc_mul R (proc_inv R)) proc_one).
  { intros eps Heps; exists N0; intros n Hn.
    unfold proc_mul, proc_inv, proc_one, PC.const_process.
    assert (E : R n * / R n - 1 == 0) by (field; exact (HR_nz n Hn)).
    sca_qabs_rw E; rewrite Qabs_pos; lra. }
  (* 2. proc_inv R is Cauchy *)
  assert (Hcau_inv : PC.is_Cauchy (proc_inv R)).
  { intros eps Heps.
    set (e2 := eta * eta).
    assert (He2 : 0 < e2) by (unfold e2; nra).
    destruct (Hcau (eps * e2) ltac:(nra)) as [Nc HNc].
    exists (Nat.max N0 Nc); intros m n Hm Hn; unfold proc_inv.
    pose proof (HR_nz m ltac:(lia)) as Hmz; pose proof (HR_nz n ltac:(lia)) as Hnz.
    assert (E : / R m - / R n == - (R m - R n) * (/ R m * / R n))
      by (field; split; assumption).
    sca_qabs_rw E; rewrite !Qabs_Qmult, Qabs_opp.
    pose proof (Hinv_bd_tail m ltac:(lia)) as Hbm.
    pose proof (Hinv_bd_tail n ltac:(lia)) as Hbn.
    pose proof (HNc m n ltac:(lia) ltac:(lia)) as Hdiff.
    pose proof (qdiv_exact 1 eta Heta) as Hd1.
    assert (Hi2 : ((1 / eta) * (1 / eta)) * e2 == 1)
      by (unfold e2; field; lra).
    pose proof (Qabs_nonneg (R m - R n)); pose proof (Qabs_nonneg (/ R m)); pose proof (Qabs_nonneg (/ R n)).
    assert (Hbc : Qabs (/ R m) * Qabs (/ R n) <= (1 / eta) * (1 / eta)) by nra.
    set (Pbc := Qabs (/ R m) * Qabs (/ R n)) in *.
    set (I2 := (1 / eta) * (1 / eta)) in *.
    set (Ee2 := eps * e2) in *.
    assert (HPbc0 : 0 <= Pbc) by (unfold Pbc; nra).
    assert (HI2_pos : 0 < I2) by (unfold I2; nra).
    assert (Heps1 : Ee2 * I2 == eps)
      by (unfold Ee2; transitivity (eps * (I2 * e2)); [qring | rewrite Hi2; qring]).
    clearbody e2 Pbc I2 Ee2; nra. }
  (* 3. Reciprocal polynomial qp_reciprocal_annihilator p annihilates proc_inv R *)
  set (t := qp_trim p).
  assert (Ht_len : length t = qp_len p) by reflexivity.
  assert (Ht_ne : t <> []) by (intro E0; rewrite E0 in Ht_len; simpl in Ht_len; lia).
  assert (Ht_last : ~ last t 0 == 0).
  { destruct (fp_trim_last_nz Q_field Qeq_dec p) as [Hnil | Hnz];
      [change (t = []) in Hnil; congruence
      | change (~ last t 0 == 0) in Hnz; exact Hnz]. }
  destruct (qp_strip_zero_roots_spec (length t) t (Nat.le_refl _) Ht_ne Ht_last)
    as [Hu1 [Hu_le [Hu_hd [Hu_last [kz Hkz]]]]].
  set (u := qp_strip_zero_roots (length t) t) in *.
  (* Note: length u >= 2! If length u = 1, u = [c0] with c0 != 0, impossible since (R n)^kz * c0 == p(R n) -> 0 while |R n| >= eta! *)
  assert (Hu2 : (2 <= length u)%nat).
  { destruct (Nat.le_gt_cases 2 (length u)) as [Hge2 | Hlt2]; [exact Hge2 |].
    exfalso.
    destruct u as [|c0 [|? ?]]; [simpl in Hu1; lia | | simpl in Hlt2; lia].
    cbn [hd] in Hu_hd.
    pose proof (qabs_pos_of_nz c0 Hu_hd) as Hc0_pos.
    pose proof (qpow_pos eta kz Heta) as Hpk_pos.
    destruct (Hres ((1#2) * (qpow eta kz * Qabs c0)) ltac:(nra)) as [Nr HNr].
    set (n1 := Nat.max N0 Nr).
    pose proof (HN0 n1 ltac:(unfold n1; lia)) as Hrn_ge.
    pose proof (HNr n1 ltac:(unfold n1; lia)) as Hprn_lt.
    assert (Hev_tp : qp_eval p (R n1) == qp_eval t (R n1))
      by (symmetry; apply qp_eval_compat; [apply (fp_trim_eq Q_field Qeq_dec) | reflexivity]).
    rewrite Hev_tp, (Hkz (R n1)) in Hprn_lt.
    cbn [qp_eval] in Hprn_lt.
    assert (Hge_abs : qpow eta kz * Qabs c0 <= Qabs (qpow (R n1) kz * (c0 + R n1 * 0))).
    { assert (E : qpow (R n1) kz * (c0 + R n1 * 0) == qpow (R n1) kz * c0) by qring.
      sca_qabs_rw E; rewrite Qabs_Qmult, qabs_qpow.
      pose proof (qpow_mono_le eta (Qabs (R n1)) kz ltac:(lra) Hrn_ge) as Hpm.
      pose proof (Qabs_nonneg c0); nra. }
    nra. }
  set (rp := qp_reciprocal_annihilator p).
  assert (Hrp_def : rp = rev u) by reflexivity.
  assert (Hrp_len : qp_len rp = length u).
  { rewrite Hrp_def.
    assert (Hlr : length (rev u) = length u) by apply length_rev.
    destruct (length u) as [|du] eqn:Hlu; [lia |].
    assert (Htop_rp : qp_coeff (rev u) du == hd 0 u).
    { clearbody u; clear -Hlu.
      assert (Hrev_last : last (rev u) 0 = hd 0 u)
        by (destruct u as [|x xs]; [simpl in Hlu; lia | cbn [rev hd]; rewrite (last_app_nonempty Q (rev xs) [x] 0 ltac:(discriminate)); reflexivity]).
      rewrite <- Hrev_last.
      assert (Hnth : forall (w : QPoly) (d : nat), length w = S d -> qp_coeff w d = last w 0).
      { intros w; induction w as [|x xs IH]; intros d Hlw; simpl in Hlw; [lia |].
        destruct xs as [|y ys]; [simpl in Hlw; assert (d = 0)%nat by lia; subst d; reflexivity |].
        destruct d as [|d']; [simpl in Hlw; lia |].
        change (last (x :: y :: ys) 0) with (last (y :: ys) 0).
        exact (IH d' ltac:(simpl in Hlw |- *; lia)). }
      rewrite (Hnth (rev u) du ltac:(rewrite length_rev; exact Hlu)); reflexivity. }
    apply Nat.le_antisymm.
    - apply (fp_len_le_iff Q_field Qeq_dec); intros i Hi; apply (fp_coeff_ge_len Q_field);
      change (@length (fld_car Q_field) (rev u)) with (length (rev u)); rewrite length_rev; lia.
    - destruct (Nat.le_gt_cases (S du) (qp_len (rev u))) as [Hge | Hlt]; [exact Hge |].
      exfalso; apply Hu_hd.
      pose proof (proj1 (fp_len_le_iff Q_field Qeq_dec (rev u) (qp_len (rev u))) (Nat.le_refl _) du ltac:(lia)) as H0.
      change (qp_coeff (rev u) du == 0) in H0; lra. }
  (* Bound proc_inv R across all n : nat *)
  set (Binv := q_max (1 / eta) (prefix_max_abs (proc_inv R) N0)).
  assert (HBinv1 : 1 / eta <= Binv) by (unfold Binv; apply q_max_ge_l).
  assert (HBinv2 : prefix_max_abs (proc_inv R) N0 <= Binv) by (unfold Binv; apply q_max_ge_r).
  split; [| exact Hmul_inv].
  split; [exact Hcau_inv |].
  exists rp, (- Binv), Binv.
  split; [lia | split].
  - intro n. apply Qabs_Qle_condition.
    destruct (Nat.lt_ge_cases n N0) as [Hlt | Hge].
    + pose proof (prefix_max_abs_ge (proc_inv R) N0 n Hlt); lra.
    + unfold proc_inv; pose proof (Hinv_bd_tail n Hge); lra.
  - intros eps Heps.
    set (Kinv := qpow (1 / eta) (pred (length u) + kz)).
    pose proof (qdiv_exact 1 eta Heta) as Hd1.
    assert (HK_pos : 0 < Kinv) by (unfold Kinv; apply qpow_pos; nra).
    pose proof (qdiv_exact eps Kinv HK_pos) as HdK.
    destruct (Hres (eps / Kinv) ltac:(clearbody Kinv; nra)) as [Nr HNr].
    exists (Nat.max N0 Nr); intros n Hn.
    pose proof (HR_nz n ltac:(lia)) as Hnz.
    pose proof (Hinv_bd_tail n ltac:(lia)) as Hinv_le.
    pose proof (HNr n ltac:(lia)) as Hpn_lt.
    unfold proc_inv.
    rewrite Hrp_def.
    (* Express qp_eval (rev u) (/ R n) via qp_eval p (R n)! *)
    pose proof (qp_eval_rev_reciprocal u (R n) Hnz) as Hrec_u.
    assert (Hev_tp : qp_eval p (R n) == qp_eval t (R n))
      by (symmetry; apply qp_eval_compat; [apply (fp_trim_eq Q_field Qeq_dec) | reflexivity]).
    assert (Hu_from_p : qp_eval (rev u) (/ R n) ==
      qpow (/ R n) (pred (length u) + kz) * qp_eval p (R n)).
    { destruct (length u) as [|du] eqn:Hlu; [lia | simpl pred].
      assert (Hpow_nz : ~ qpow (R n) (S du + kz) == 0).
      { intro Hz0.
        pose proof (qabs_qpow (R n) (S du + kz)) as Haq.
        assert (Ha0 : Qabs (qpow (R n) (S du + kz)) <= 0) by (apply Qabs_Qle_condition; lra).
        pose proof (qpow_pos (Qabs (R n)) (S du + kz) (qabs_pos_of_nz (R n) Hnz)); lra. }
      assert (Hsplit_pow : forall (z : Q) (m1 m2 : nat),
        qpow z (m1 + m2) == qpow z m1 * qpow z m2)
        by (clear; intros z m1 m2; induction m1 as [|m1' IH]; cbn [qpow Nat.add]; [qring | rewrite IH; qring]).
      assert (Hlhs_mul : qpow (R n) (S du + kz) * qp_eval (rev u) (/ R n) == R n * qp_eval p (R n)).
      { rewrite (Hsplit_pow (R n) (S du) kz).
        transitivity ((qpow (R n) (S du) * qp_eval (rev u) (/ R n)) * qpow (R n) kz); [qring |].
        rewrite Hrec_u, Hev_tp, (Hkz (R n)); qring. }
      assert (Hrhs_mul : qpow (R n) (S du + kz) * (qpow (/ R n) (du + kz) * qp_eval p (R n)) ==
                         R n * qp_eval p (R n)).
      { change (S du + kz)%nat with (S (du + kz)); cbn [qpow].
        transitivity (R n * (qpow (R n) (du + kz) * qpow (/ R n) (du + kz)) * qp_eval p (R n)); [qring |].
        rewrite (qpow_inv_cancel (R n) (du + kz) Hnz); qring. }
      nra. }
    sca_qabs_rw Hu_from_p; rewrite Qabs_Qmult, qabs_qpow.
    pose proof (qpow_mono_le (Qabs (/ R n)) (1 / eta) (pred (length u) + kz) (Qabs_nonneg _) Hinv_le) as Hpm.
    fold Kinv in Hpm.
    pose proof (Qabs_nonneg (qp_eval p (R n))); pose proof (qpow_nonneg (Qabs (/ R n)) (pred (length u) + kz) (Qabs_nonneg _)).
    clearbody Kinv Binv rp u t; nra.
Qed.

(** ★★★ ALGEBRAIC REAL SUBFIELD SUMMARY THEOREM (III-A & XI-B):
    The algebraic Cauchy-real processes [is_alg_real_proc] contain Q and form a
    constructive subfield closed under 0, 1, +, -, opp, *, and reciprocal
    (with constructive zero-or-apartness decidability)! *)
Theorem algebraic_real_subfield_closure :
  is_alg_real_proc proc_zero /\
  is_alg_real_proc proc_one /\
  (forall q : Q, is_alg_real_proc (proc_of_Q q)) /\
  (forall R1 R2, is_alg_real_proc R1 -> is_alg_real_proc R2 -> is_alg_real_proc (proc_add R1 R2)) /\
  (forall R, is_alg_real_proc R -> is_alg_real_proc (proc_opp R)) /\
  (forall R1 R2, is_alg_real_proc R1 -> is_alg_real_proc R2 -> is_alg_real_proc (proc_sub R1 R2)) /\
  (forall R1 R2, is_alg_real_proc R1 -> is_alg_real_proc R2 -> is_alg_real_proc (proc_mul R1 R2)) /\
  (forall R, is_alg_real_proc R -> proc_apart_zero R \/ PC.process_equiv R proc_zero) /\
  (forall R, is_alg_real_proc R -> ~ PC.process_equiv R proc_zero ->
     is_alg_real_proc (proc_inv R) /\ PC.process_equiv (proc_mul R (proc_inv R)) proc_one).
Proof.
  exact (conj proc_zero_is_alg
        (conj proc_one_is_alg
        (conj proc_of_Q_is_alg
        (conj alg_real_proc_add
        (conj alg_real_proc_opp
        (conj alg_real_proc_sub
        (conj alg_real_proc_mul
        (conj alg_real_proc_zero_or_apart
              alg_real_proc_inv)))))))).
Qed.



(* ===================================================================== *)
(*  PART IV: CONSTRUCTIVE KRONECKER FACTORIZATION, NUMBER-FIELD          *)
(*           SPLITTING, AND ZORN-FREE PROCESS ALGEBRAIC CLOSURE Q-bar    *)
(*           (DIRECTION XI-B)                                            *)
(* ===================================================================== *)

(* ---- 4A. Constructive Kronecker Polynomial Factorizer over Q[x] ---- *)

Ltac qfld_norm ::=
  try rewrite !(fp_coeff_nil Q_field);
  change (fld_car Q_field) with Q in *;
  change (fp_coeff Q_field) with qp_coeff in *;
  change (fp_scale Q_field) with qp_scale in *;
  change (fp_add Q_field) with qp_add in *;
  change (fp_mul Q_field) with qp_mul in *;
  change (fp_sub Q_field) with qp_sub in *;
  change (fp_opp Q_field) with qp_opp in *;
  change (fld_eq Q_field) with Qeq in *;
  change (fld_add Q_field) with Qplus in *;
  change (fld_mul Q_field) with Qmult in *;
  change (fld_opp Q_field) with Qopp in *;
  change (fld_0 Q_field) with 0 in *;
  change (fld_1 Q_field) with 1 in *.
Ltac qp_norm_hyps ::=
  change (list (fld_car Q_field)) with QPoly in *;
  change (fld_car Q_field) with Q in *;
  change (fp_eq Q_field) with qp_eq in *;
  change (fp_add Q_field) with qp_add in *;
  change (fp_mul Q_field) with qp_mul in *;
  change (fp_sub Q_field) with qp_sub in *;
  change (fp_opp Q_field) with qp_opp in *;
  change (fld_1 Q_field) with 1 in *.

(* Constructive existence of a prime divisor for any integer m >= 2 *)
Fixpoint smallest_div_from (d fuel : nat) (m : Z) : Z :=
  match fuel with
  | 0%nat => m
  | S fuel' =>
      let dz := Z.of_nat d in
      if Z.eq_dec (Z.rem m dz) 0%Z then dz
      else smallest_div_from (S d) fuel' m
  end.

Lemma smallest_div_from_spec : forall (fuel d : nat) (m : Z),
  (2 <= d)%nat ->
  (Z.of_nat d + Z.of_nat fuel = m)%Z ->
  (forall k : Z, (2 <= k < Z.of_nat d)%Z -> ~ (k | m)%Z) ->
  let p := smallest_div_from d fuel m in
  (2 <= p <= m)%Z /\ (p | m)%Z /\ (forall k : Z, (2 <= k < p)%Z -> ~ (k | m)%Z).
Proof.
  induction fuel as [|fuel' IH]; intros d m Hd Hsum Hnodiv; cbn [smallest_div_from].
  - assert (Hm : m = Z.of_nat d) by lia.
    split; [lia | split; [apply Z.divide_refl | intros k Hk; apply Hnodiv; lia]].
  - set (dz := Z.of_nat d).
    destruct (Z.eq_dec (Z.rem m dz) 0%Z) as [Hr0 | Hrn0].
    + assert (Hdiv : (dz | m)%Z) by (apply Z_rem_0_iff_div; [unfold dz; lia | exact Hr0]).
      split; [unfold dz; lia | split; [exact Hdiv | exact Hnodiv]].
    + apply IH; [lia | lia |].
      intros k Hk Hkm.
      destruct (Z.eq_dec k dz) as [-> | Hne].
      * apply Hrn0, Z_rem_0_iff_div; [unfold dz; lia | exact Hkm].
      * apply (Hnodiv k); [lia | exact Hkm].
Qed.

Lemma exists_prime_divisor_Z : forall m : Z,
  (2 <= m)%Z -> exists p : Z, prime p /\ (p | m)%Z.
Proof.
  intros m Hm.
  pose proof (smallest_div_from_spec (Z.to_nat (m - 2)) 2%nat m ltac:(lia) ltac:(lia)
                (fun k Hk => ltac:(lia))) as Hspec; cbv zeta in Hspec.
  set (p := smallest_div_from 2 (Z.to_nat (m - 2)) m) in *.
  destruct Hspec as [Hp_bd [Hp_div Hp_min]].
  exists p; split; [| exact Hp_div].
  apply prime_intro; [lia |].
  intros n Hn.
  apply Zis_gcd_intro; [apply Z.divide_1_l | apply Z.divide_1_l |].
  intros x Hxn Hxp.
  destruct (Z.le_gt_cases (Z.abs x) 1) as [Hle1 | Hgt1].
  - assert (x = 1 \/ x = -1 \/ x = 0)%Z as [-> | [-> | ->]] by lia.
    + apply Z.divide_refl.
    + exists (-1)%Z; lia.
    + destruct Hxn as [u Hu]; lia.
  - exfalso.
    assert (Habs_p : (Z.abs x | p)%Z) by (destruct Hxp as [u ->]; exists (Z.sgn x * u)%Z; nia).
    assert (Habs_n : (Z.abs x | n)%Z) by (destruct Hxn as [u ->]; exists (Z.sgn x * u)%Z; nia).
    assert (Habs_le_n : (Z.abs x <= n)%Z)
      by (destruct Habs_n as [u Hu]; assert (0 < u)%Z by nia; nia).
    apply (Hp_min (Z.abs x) ltac:(lia)).
    exact (Z.divide_trans _ p m Habs_p Hp_div).
Qed.

(* Evaluation of Z[x] *)
Fixpoint zp_eval (zs : list Z) (x : Z) : Z :=
  match zs with
  | [] => 0%Z
  | a :: rest => (a + x * zp_eval rest x)%Z
  end.

Lemma zp_eval_to_Q : forall (zs : list Z) (x : Z),
  qp_eval (zp_to_Q zs) (inject_Z x) == inject_Z (zp_eval zs x).
Proof.
  induction zs as [|a rest IH]; intro x; cbn [zp_to_Q map qp_eval zp_eval]; [reflexivity |].
  rewrite (IH x), <- inject_Z_mult, <- inject_Z_plus; reflexivity.
Qed.

Lemma zp_eval_add : forall (u v : list Z) (x : Z),
  zp_eval (zp_add u v) x = (zp_eval u x + zp_eval v x)%Z.
Proof.
  induction u as [|a u' IH]; intros [|b v'] x; simpl; try lia.
  rewrite (IH v' x); ring.
Qed.

Lemma zp_eval_scale : forall (c : Z) (u : list Z) (x : Z),
  zp_eval (zp_scale c u) x = (c * zp_eval u x)%Z.
Proof.
  intros c u; induction u as [|a u' IH]; intro x; cbn [zp_scale map zp_eval]; [lia |].
  fold (zp_scale c u'); rewrite (IH x); ring.
Qed.

Lemma zp_eval_mul : forall (fz gz : list Z) (x : Z),
  zp_eval (zp_mul fz gz) x = (zp_eval fz x * zp_eval gz x)%Z.
Proof.
  induction fz as [|a fz' IH]; intros gz x; cbn [zp_mul zp_eval]; [lia |].
  rewrite zp_eval_add, zp_eval_scale; cbn [zp_eval]; rewrite (IH gz x); ring.
Qed.

(* Primitive integer representative of any QPoly *)
Definition qp_to_prim_Z (p : QPoly) : list Z :=
  zp_prim_part (snd (clear_den (qp_trim p))).

Lemma qp_to_prim_Z_spec : forall p : QPoly,
  (1 <= qp_len p)%nat ->
  let fz := qp_to_prim_Z p in
  length fz = qp_len p /\
  (exists c : Q, 0 < c /\ qp_eq (qp_scale c p) (zp_to_Q fz)) /\
  (forall pr : Z, prime pr -> exists r : nat,
    (r < length fz)%nat /\
    (forall i : nat, (i < r)%nat -> (pr | zp_coeff fz i)%Z) /\
    ~ (pr | zp_coeff fz r)%Z).
Proof.
  intros p Hp1; cbv zeta.
  set (t := qp_trim p).
  assert (Ht_eq : qp_eq t p) by apply (fp_trim_eq Q_field Qeq_dec).
  assert (Ht_len : length t = qp_len p) by reflexivity.
  assert (Ht_ne : t <> []) by (intro E; rewrite E in Ht_len; simpl in Ht_len; lia).
  assert (Ht_last : ~ last t 0 == 0).
  { destruct (fp_trim_last_nz Q_field Qeq_dec p) as [Hnil | Hnz];
      [change (t = []) in Hnil; congruence | change (~ last t 0 == 0) in Hnz; exact Hnz]. }
  pose proof (clear_den_spec t) as Hcd.
  unfold qp_to_prim_Z; fold t.
  destruct (clear_den t) as [d_pos zs]; cbn [snd].
  destruct Hcd as [Hzs_len Hzs_eq].
  assert (Hzs_nz : exists i : nat, zp_coeff zs i <> 0%Z).
  { exists (pred (length t)); intro H0.
    apply Ht_last.
    pose proof (Hzs_eq (pred (length t))) as Hi.
    rewrite fp_coeff_scale, zp_coeff_to_Q, H0 in Hi.
    assert (Hnth : fp_coeff Q_field t (pred (length t)) = last t 0).
    { clear -Ht_ne; destruct t as [|x xs]; [congruence | clear Ht_ne; simpl pred].
      revert x; induction xs as [|y ys IH]; intro x; [reflexivity | simpl; exact (IH y)]. }
    rewrite Hnth in Hi.
    change (inject_Z (Z.pos d_pos) * last t 0 == 0) in Hi.
    assert (0 < inject_Z (Z.pos d_pos)) by (unfold inject_Z, Qlt; simpl; lia).
    nra. }
  destruct (zp_prim_part_spec zs Hzs_nz) as [Hg_pos [Hfz_len [Hzs_sc Hfz_prim]]].
  set (fz := zp_prim_part zs) in *.
  split; [lia | split; [| exact Hfz_prim]].
  set (g := zp_gcd zs) in *.
  set (c := inject_Z (Z.pos d_pos) / inject_Z g).
  assert (Hg_qpos : 0 < inject_Z g) by (unfold inject_Z, Qlt; simpl; lia).
  assert (Hd_qpos : 0 < inject_Z (Z.pos d_pos)) by (unfold inject_Z, Qlt; simpl; lia).
  pose proof (qdiv_exact (inject_Z (Z.pos d_pos)) (inject_Z g) Hg_qpos) as Hc_div.
  fold c in Hc_div.
  exists c; split; [clearbody c; nra |].
  intro i.
  rewrite (fp_coeff_scale Q_field c p i).
  change (c * qp_coeff p i == qp_coeff (zp_to_Q fz) i).
  pose proof (Ht_eq i) as Hti; change (qp_coeff t i == qp_coeff p i) in Hti.
  rewrite <- Hti.
  pose proof (Hzs_eq i) as Hzi.
  rewrite fp_coeff_scale, Hzs_sc, zp_coeff_to_Q, zp_coeff_scale, inject_Z_mult in Hzi.
  change (inject_Z (Z.pos d_pos) * qp_coeff t i == inject_Z g * inject_Z (zp_coeff fz i)) in Hzi.
  rewrite zp_coeff_to_Q.
  clearbody c; nra.
Qed.

(** Gauss's Primitive Factorization Theorem:
    If [p == fq * gq] in Q[x] with [1 <= qp_len fq] and [1 <= qp_len gq],
    their positive primitive integer parts satisfy [az_k = (fz * gz)_k] for all [k]! *)
Lemma gauss_primitive_factorization : forall (p fq gq : QPoly),
  (1 <= qp_len fq)%nat ->
  (1 <= qp_len gq)%nat ->
  qp_eq p (qp_mul fq gq) ->
  let az := qp_to_prim_Z p in
  let fz := qp_to_prim_Z fq in
  let gz := qp_to_prim_Z gq in
  (forall k : nat, zp_coeff az k = zp_coeff (zp_mul fz gz) k) /\
  (forall x : Z, zp_eval az x = (zp_eval fz x * zp_eval gz x)%Z).
Proof.
  intros p fq gq Hfq1 Hgq1 Hfac; cbv zeta.
  assert (Hp1 : (1 <= qp_len p)%nat).
  { destruct (qp_len fq) as [|df] eqn:Ef; [lia |].
    destruct (qp_len gq) as [|dg] eqn:Eg; [lia |].
    pose proof (fp_len_mul_nonzero Q_field Qeq_dec fq gq df dg Ef Eg) as Hlm.
    pose proof (fp_len_compat Q_field Qeq_dec _ _ Hfac); unfold qp_mul in *; lia. }
  destruct (qp_to_prim_Z_spec p Hp1) as [HLaz [[ca [Hca_pos Ha_eq]] Ha_prim]].
  destruct (qp_to_prim_Z_spec fq Hfq1) as [HLfz [[cf [Hcf_pos Hf_eq]] Hf_prim]].
  destruct (qp_to_prim_Z_spec gq Hgq1) as [HLgz [[cg [Hcg_pos Hg_eq]] Hg_prim]].
  set (az := qp_to_prim_Z p) in *; set (fz := qp_to_prim_Z fq) in *; set (gz := qp_to_prim_Z gq) in *.
  (* Note: (cf * cg) * p == (cf * fq) * (cg * gq) == fz * gz, and ca * p == az,
     so (cf * cg) * az == ca * (fz * gz)! *)
  set (cfg := cf * cg).
  set (alpha := cfg / ca).
  pose proof (qdiv_exact cfg ca Hca_pos) as Hal_div; fold alpha in Hal_div.
  assert (Hal_pos : 0 < alpha) by (unfold cfg in *; clearbody alpha cfg; nra).
  assert (Hal_eq : forall k : nat,
    alpha * inject_Z (zp_coeff az k) == inject_Z (zp_coeff (zp_mul fz gz) k)).
  { intro k.
    rewrite <- !zp_coeff_to_Q, (zp_to_Q_mul fz gz k).
    assert (Hfg_prod : qp_eq (qp_mul (zp_to_Q fz) (zp_to_Q gz))
                             (qp_scale cfg (qp_mul fq gq))).
    { unfold cfg; rewrite <- Hf_eq, <- Hg_eq.
      transitivity (qp_scale cf (qp_mul fq (qp_scale cg gq))).
      - apply (fp_scale_mul_l Q_field).
      - transitivity (qp_scale cf (qp_scale cg (qp_mul fq gq))).
        + apply (fp_scale_compat Q_field); [reflexivity |].
          rewrite (fp_mul_comm Q_field fq _), (fp_scale_mul_l Q_field).
          apply (fp_scale_compat Q_field); [reflexivity | apply fp_mul_comm].
        + intro i; rewrite !fp_coeff_scale; qfld_norm; ring. }
    pose proof (Hfg_prod k) as Hpk.
    rewrite fp_coeff_scale in Hpk.
    pose proof (Hfac k) as Hfk.
    pose proof (Ha_eq k) as Hak; rewrite fp_coeff_scale in Hak.
    unfold qp_coeff, qp_mul, qp_scale in *; qfld_norm.
    rewrite Hpk, <- Hfk.
    clearbody alpha cfg; nra. }
  (* Express Qred alpha as Z.pos num_a # den_a with gcd(num_a, den_a) = 1 *)
  set (ar := Qred alpha).
  assert (Har_eq : ar == alpha) by apply Qred_correct.
  assert (Har_pos : 0 < ar) by lra.
  pose proof (CQ.Qred_coprime alpha) as Hcop_raw; fold ar in Hcop_raw.
  destruct ar as [num_a den_a].
  assert (Hnum_pos : (0 < num_a)%Z) by (unfold Qlt in Har_pos; simpl in Har_pos; lia).
  cbn [Qnum Qden] in Hcop_raw.
  assert (HZ_eq : forall k : nat,
    (num_a * zp_coeff az k = Z.pos den_a * zp_coeff (zp_mul fz gz) k)%Z).
  { intro k.
    assert (Hq : (num_a # den_a) * inject_Z (zp_coeff az k) ==
                 inject_Z (zp_coeff (zp_mul fz gz) k))
      by (rewrite Har_eq; exact (Hal_eq k)).
    unfold inject_Z, Qmult, Qeq in Hq; simpl in Hq; lia. }
  (* Show den_a = 1 (no prime divides Z.pos den_a) *)
  assert (Hden1 : Z.pos den_a = 1%Z).
  { destruct (Z.le_gt_cases 2 (Z.pos den_a)) as [Hge2 | Hlt2]; [| lia].
    exfalso.
    destruct (exists_prime_divisor_Z (Z.pos den_a) Hge2) as [pr [Hpr Hpr_div]].
    destruct (Hf_prim pr Hpr) as [r [Hr_lt [Hr_low Hr_not]]].
    destruct (Hg_prim pr Hpr) as [s [Hs_lt [Hs_low Hs_not]]].
    pose proof (gauss_zp_mul_not_div (r + s) pr r s fz gz eq_refl Hpr Hr_low Hr_not Hs_low Hs_not)
      as Hnot_prod.
    assert (Hpr_lhs : (pr | num_a * zp_coeff az (r + s)%nat)%Z).
    { rewrite HZ_eq. apply Z.divide_trans with (Z.pos den_a); [exact Hpr_div | apply Z.divide_factor_l]. }
    destruct (prime_mult pr Hpr num_a (zp_coeff az (r + s)%nat) Hpr_lhs) as [Hpr_num | Hpr_az].
    - assert (Hpr_gcd : (pr | Z.gcd num_a (Z.pos den_a))%Z)
        by (apply Z.gcd_greatest; assumption).
      rewrite Hcop_raw in Hpr_gcd; destruct Hpr_gcd as [u Hu].
      pose proof (prime_ge_2 pr Hpr); assert (u <= 0 \/ 1 <= u)%Z as [?|?] by lia; nia.
    - (* Wait: pr divides num_a? No, here pr divides zp_coeff az (r+s), wait: check ALL k! *)
      (* Wait: pr | Z.pos den_a => for EVERY k, pr | num_a * az_k! Since gcd(pr, num_a) = 1, pr | az_k for ALL k! *)
      destruct (Ha_prim pr Hpr) as [ra [_ [_ Hra_not]]].
      assert (Hpr_num_not : ~ (pr | num_a)%Z).
      { intro Hpn.
        assert (Hg1 : (pr | Z.gcd num_a (Z.pos den_a))%Z) by (apply Z.gcd_greatest; assumption).
        rewrite Hcop_raw in Hg1; destruct Hg1 as [u Hu]; pose proof (prime_ge_2 pr Hpr);
        assert (u <= 0 \/ 1 <= u)%Z as [?|?] by lia; nia. }
      assert (Hpr_ra : (pr | num_a * zp_coeff az ra)%Z)
        by (rewrite HZ_eq; apply Z.divide_trans with (Z.pos den_a); [exact Hpr_div | apply Z.divide_factor_l]).
      destruct (prime_mult pr Hpr num_a (zp_coeff az ra) Hpr_ra); contradiction. }
  (* Show num_a = 1 (no prime divides num_a) *)
  assert (Hnum1 : num_a = 1%Z).
  { destruct (Z.le_gt_cases 2 num_a) as [Hge2 | Hlt2]; [| lia].
    exfalso.
    destruct (exists_prime_divisor_Z num_a Hge2) as [pr [Hpr Hpr_div]].
    destruct (Hf_prim pr Hpr) as [r [Hr_lt [Hr_low Hr_not]]].
    destruct (Hg_prim pr Hpr) as [s [Hs_lt [Hs_low Hs_not]]].
    apply (gauss_zp_mul_not_div (r + s) pr r s fz gz eq_refl Hpr Hr_low Hr_not Hs_low Hs_not).
    assert (Hrhs : zp_coeff (zp_mul fz gz) (r + s)%nat = (num_a * zp_coeff az (r + s)%nat)%Z)
      by (pose proof (HZ_eq (r + s)%nat); lia).
    rewrite Hrhs; apply Z.divide_mul_l; exact Hpr_div. }
  assert (Hcoeff_eq : forall k : nat, zp_coeff az k = zp_coeff (zp_mul fz gz) k)
    by (intro k; pose proof (HZ_eq k); lia).
  split; [exact Hcoeff_eq |].
  intro x; rewrite <- zp_eval_mul.
  (* Equal zp_coeff at all k and finite lengths => equal zp_eval! *)
  assert (Hev_eq : forall (u v : list Z),
    (forall k : nat, zp_coeff u k = zp_coeff v k) -> zp_eval u x = zp_eval v x).
  { clear; induction u as [|a u' IH]; intros v Hc.
    - revert Hc; induction v as [|b v' IHv]; intro Hc; [reflexivity |].
      pose proof (Hc 0%nat) as H0; simpl in H0; subst b.
      assert (Ev' : zp_eval v' x = 0%Z) by (symmetry; exact (IHv (fun k => Hc (S k)))).
      simpl; rewrite Ev'; lia.
    - destruct v as [|b v'].
      + pose proof (Hc 0%nat) as H0; simpl in H0; subst a.
        simpl; rewrite (IH [] (fun k => Hc (S k))); simpl; lia.
      + pose proof (Hc 0%nat) as H0; simpl in H0; subst b.
        simpl; rewrite (IH v' (fun k => Hc (S k))); reflexivity. }
  exact (Hev_eq az (zp_mul fz gz) Hcoeff_eq).
Qed.

(* Complete integer divisor enumeration *)
Definition z_divisors (n : Z) : list Z :=
  let m := Z.to_nat (Z.abs n) in
  flat_map (fun k =>
    let dz := Z.of_nat (S k) in
    if Z.eq_dec (Z.rem n dz) 0%Z then [dz; (- dz)%Z] else []) (seq 0 m).

Lemma z_divisors_complete : forall n d : Z,
  n <> 0%Z -> (d | n)%Z -> In d (z_divisors n).
Proof.
  intros n d Hn [q Hq].
  assert (Hd_nz : d <> 0%Z) by (intro E; subst d; lia).
  set (ad := Z.abs d).
  assert (Had_pos : (1 <= ad)%Z) by (unfold ad; lia).
  assert (Had_le : (ad <= Z.abs n)%Z)
    by (unfold ad; assert (Z.abs n = Z.abs q * Z.abs d)%Z by (rewrite Hq; apply Z.abs_mul);
        assert (1 <= Z.abs q)%Z by lia; nia).
  assert (Had_div : (ad | n)%Z)
    by (unfold ad; exists (q * Z.sgn d)%Z; rewrite Hq; nia).
  unfold z_divisors.
  apply in_flat_map.
  set (k := Z.to_nat (ad - 1)).
  exists k; split.
  - apply in_seq; unfold k; lia.
  - assert (Edz : Z.of_nat (S k) = ad) by (unfold k; lia).
    rewrite Edz.
    destruct (Z.eq_dec (Z.rem n ad) 0%Z) as [_ | Hnot].
    + unfold ad; simpl; assert (d = Z.abs d \/ d = - Z.abs d)%Z as [<- | <-] by lia; auto.
    + exfalso; apply Hnot; apply Z_rem_0_iff_div; [lia | exact Had_div].
Qed.

(* Cartesian product of integer candidate lists *)
Fixpoint z_tuples (ls : list (list Z)) : list (list Z) :=
  match ls with
  | [] => [[]]
  | xs :: rest =>
      let ts := z_tuples rest in
      flat_map (fun x => map (cons x) ts) xs
  end.

Lemma z_tuples_complete : forall (ds : list Z) (ls : list (list Z)),
  Forall2 (@In Z) ds ls -> In ds (z_tuples ls).
Proof.
  intros ds ls H; induction H as [|d xs ds' rest Hd _ IH]; simpl; [left; reflexivity |].
  apply in_flat_map; exists d; split; [exact Hd | apply in_map; exact IH].
Qed.

(* Newton/Horner rational interpolation on distinct rational abscissas *)
Fixpoint qp_interp_pts_fuel (fuel : nat) (pts : list (Q * Q)) : QPoly :=
  match fuel, pts with
  | 0%nat, _ => []
  | S _, [] => []
  | S fuel', (x0, y0) :: rest =>
      let rest' := map (fun pr => (fst pr, Qred ((snd pr - y0) / (fst pr - x0)))) rest in
      let q := qp_interp_pts_fuel fuel' rest' in
      qp_qred (qp_add [y0] (qp_mul [-(x0); 1] q))
  end.

Definition qp_interp_pts (pts : list (Q * Q)) : QPoly :=
  qp_interp_pts_fuel (length pts) pts.

Lemma qp_interp_pts_spec : forall pts : list (Q * Q),
  (forall i j : nat, (i < j)%nat -> (j < length pts)%nat ->
     ~ fst (nth i pts (0, 0)) == fst (nth j pts (0, 0))) ->
  (qp_len (qp_interp_pts pts) <= length pts)%nat /\
  (forall k : nat, (k < length pts)%nat ->
     qp_eval (qp_interp_pts pts) (fst (nth k pts (0, 0))) == snd (nth k pts (0, 0))).
Proof.
  unfold qp_interp_pts.
  assert (Hgen : forall (fuel : nat) (pts : list (Q * Q)),
    length pts = fuel ->
    (forall i j : nat, (i < j)%nat -> (j < length pts)%nat ->
       ~ fst (nth i pts (0, 0)) == fst (nth j pts (0, 0))) ->
    (qp_len (qp_interp_pts_fuel fuel pts) <= length pts)%nat /\
    (forall k : nat, (k < length pts)%nat ->
       qp_eval (qp_interp_pts_fuel fuel pts) (fst (nth k pts (0, 0))) == snd (nth k pts (0, 0)))).
  { induction fuel as [|fuel' IH]; intros pts HL Hdist.
    - destruct pts; [split; [unfold fp_len; simpl; lia | intros k Hk; simpl in Hk; lia] | simpl in HL; lia].
    - destruct pts as [|[x0 y0] rest]; [simpl in HL; lia |].
      cbn [qp_interp_pts_fuel].
      set (rest' := map (fun pr => (fst pr, Qred ((snd pr - y0) / (fst pr - x0)))) rest).
      assert (Hlen_r' : length rest' = length rest) by (unfold rest'; apply length_map).
      assert (Hnth_r' : forall i : nat, (i < length rest)%nat ->
        nth i rest' (0, 0) =
        (fst (nth i rest (0, 0)),
         Qred ((snd (nth i rest (0, 0)) - y0) / (fst (nth i rest (0, 0)) - x0)))).
      { intros i Hi; unfold rest'.
        rewrite (nth_indep _ (0, 0) (fst (0, 0), Qred ((snd (0, 0) - y0) / (fst (0, 0) - x0))))
          by (rewrite length_map; exact Hi).
        exact (map_nth (fun pr : Q * Q => (fst pr, Qred ((snd pr - y0) / (fst pr - x0)))) rest (0, 0) i). }
      assert (Hdist' : forall i j : nat, (i < j)%nat -> (j < length rest')%nat ->
        ~ fst (nth i rest' (0, 0)) == fst (nth j rest' (0, 0))).
      { intros i j Hij Hj. rewrite Hlen_r' in Hj.
        rewrite (Hnth_r' i ltac:(lia)), (Hnth_r' j Hj); cbn [fst].
        exact (Hdist (S i) (S j) ltac:(lia) ltac:(simpl; lia)). }
      destruct (IH rest' ltac:(simpl in HL; rewrite Hlen_r'; lia) Hdist') as [Hlen_q Hev_q].
      set (q := qp_interp_pts_fuel fuel' rest') in *.
      set (res := qp_qred (qp_add [y0] (qp_mul [-(x0); 1] q))).
      assert (Hres_eq : qp_eq res (qp_add [y0] (qp_mul [-(x0); 1] q)))
        by (unfold res; apply qp_qred_eq).
      split.
      + rewrite (fp_len_compat Q_field Qeq_dec _ _ Hres_eq).
        apply (fp_len_le_iff Q_field Qeq_dec).
        intros m Hm.
        rewrite fp_coeff_add.
        assert (Hy0_m : qp_coeff [y0] m == 0)
          by (destruct m as [|m']; [simpl in Hm; lia | simpl; destruct m'; reflexivity]).
        assert (Hmul_len : (qp_len (qp_mul ([-(x0); 1])%Q q) <= S (length rest))%nat).
        { destruct (qp_len q) as [|dq] eqn:Eq.
          - pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec q) Eq) as Hq0.
            assert (Hm0 : qp_eq (qp_mul [-(x0); 1] q) [])
              by (rewrite Hq0; qp_ring).
            rewrite (fp_len_compat Q_field Qeq_dec _ _ Hm0); unfold fp_len; simpl; lia.
          - assert (Hlin_len : qp_len [-(x0); 1] = 2%nat).
            { apply Nat.le_antisymm.
              - apply (fp_len_le_iff Q_field Qeq_dec); intros [|[|r]] Hr; try lia; simpl; destruct r; reflexivity.
              - destruct (qp_len [-(x0); 1]) as [|[|r]] eqn:El; [| | lia].
                + pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec [-(x0); 1]) El 1%nat) as H1; simpl in H1; lra.
                + pose proof (proj1 (fp_len_le_iff Q_field Qeq_dec [-(x0); 1] 1) ltac:(lia) 1%nat (Nat.le_refl _)) as H1; simpl in H1; lra. }
            pose proof (fp_len_mul_nonzero Q_field Qeq_dec [-(x0); 1] q 1%nat dq Hlin_len Eq) as Hml.
            unfold qp_mul in *; lia. }
        pose proof (proj1 (fp_len_le_iff Q_field Qeq_dec (qp_mul [-(x0); 1] q) (S (length rest))) Hmul_len m ltac:(simpl in Hm; lia)) as H0m.
        unfold qp_coeff, qp_add, qp_mul in *; qfld_norm; rewrite Hy0_m, H0m; ring.
      + intros [|k'] Hk; cbn [nth fst snd].
        * rewrite (qp_eval_compat _ _ x0 x0 Hres_eq (Qeq_refl _)), qp_eval_add, qp_eval_mul.
          cbn [qp_eval]; qring.
        * assert (Hk' : (k' < length rest)%nat) by (simpl in Hk; lia).
          set (xk := fst (nth k' rest (0, 0))).
          set (yk := snd (nth k' rest (0, 0))).
          pose proof (Hdist 0%nat (S k') ltac:(lia) Hk) as Hneq0; cbn [nth fst] in Hneq0.
          fold xk in Hneq0.
          pose proof (Hev_q k' ltac:(lia)) as Hqk.
          rewrite (Hnth_r' k' Hk') in Hqk; cbn [fst snd] in Hqk; fold xk yk in Hqk.
          rewrite Qred_correct in Hqk.
          rewrite (qp_eval_compat _ _ xk xk Hres_eq (Qeq_refl _)), qp_eval_add, qp_eval_mul.
          rewrite Hqk; cbn [qp_eval].
          field; lra. }
  intros pts Hdist; exact (Hgen (length pts) pts eq_refl Hdist).
Qed.

Lemma qp_len_linear : forall r : Q, qp_len [-(r); 1] = 2%nat.
Proof.
  intro r. apply Nat.le_antisymm.
  - apply (fp_len_le_iff Q_field Qeq_dec); intros [|[|m]] Hm; try lia; simpl; destruct m; reflexivity.
  - destruct (qp_len [-(r); 1]) as [|[|m]] eqn:El; [| | lia].
    + pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec [-(r); 1]) El 1%nat) as H1; simpl in H1; lra.
    + pose proof (proj1 (fp_len_le_iff Q_field Qeq_dec [-(r); 1] 1) ltac:(lia) 1%nat (Nat.le_refl _)) as H1;
      simpl in H1; lra.
Qed.

(* Factor Theorem over Q[x]: if h(r) == 0, then [-(r); 1] divides h *)
Lemma qp_factor_root : forall (h : QPoly) (r : Q),
  qp_eval h r == 0 ->
  let q := qp_div h [-(r); 1] in
  qp_eq h (qp_mul [-(r); 1] q) /\
  (forall k : nat, (qp_len h <= S k)%nat -> (qp_len q <= k)%nat).
Proof.
  intros h r Hr0; cbv zeta.
  pose proof (qp_len_linear r) as Hlin2.
  pose proof (fp_divmod_spec Q_field Qeq_dec h [-(r); 1] ltac:(lia)) as Hdm.
  unfold qp_div; destruct (qp_divmod h [-(r); 1]) as [q rem]; cbn [fst].
  destruct Hdm as [Heq Hrem_lt].
  rewrite Hlin2 in Hrem_lt.
  (* Since qp_len rem <= 1, rem == [qp_coeff rem 0] *)
  assert (Hrem_c : qp_eq rem [qp_coeff rem 0]).
  { intros [|i]; [reflexivity | simpl; destruct i; apply (proj1 (fp_len_le_iff Q_field Qeq_dec rem 1) ltac:(lia)); lia]. }
  assert (Hc0 : qp_coeff rem 0 == 0).
  { pose proof (qp_eval_compat _ _ r r Heq (Qeq_refl r)) as Hev.
    rewrite Hr0, qp_eval_add, qp_eval_mul, (qp_eval_compat _ _ r r Hrem_c (Qeq_refl r)) in Hev.
    cbn [qp_eval] in Hev; lra. }
  assert (Hrem0 : qp_eq rem [])
    by (rewrite Hrem_c; intros [|i]; simpl; [exact Hc0 | destruct i; reflexivity]).
  assert (Hfac : qp_eq h (qp_mul [-(r); 1] q))
    by (rewrite Heq, Hrem0; qp_ring).
  split; [exact Hfac |].
  intros k Hlen_h.
  destruct (qp_len q) as [|dq] eqn:Eq; [lia |].
  pose proof (fp_len_mul_nonzero Q_field Qeq_dec [-(r); 1] q 1%nat dq Hlin2 Eq) as Hml.
  pose proof (fp_len_compat Q_field Qeq_dec _ _ Hfac); unfold qp_mul in *; lia.
Qed.

(** Polynomial identity theorem on k distinct rational points *)
Lemma qp_zero_of_roots : forall (k : nat) (xs : list Q) (h : QPoly),
  length xs = k ->
  (forall i j : nat, (i < j)%nat -> (j < length xs)%nat -> ~ nth i xs 0 == nth j xs 0) ->
  (qp_len h <= k)%nat ->
  (forall i : nat, (i < k)%nat -> qp_eval h (nth i xs 0) == 0) ->
  qp_eq h [].
Proof.
  induction k as [|k' IH]; intros xs h HLxs Hdist Hlen Hroots.
  - exact (proj1 (fp_len_zero_iff Q_field Qeq_dec h) ltac:(lia)).
  - destruct xs as [|x0 rest]; [simpl in HLxs; lia |].
    pose proof (Hroots 0%nat ltac:(lia)) as Hr0; cbn [nth] in Hr0.
    destruct (qp_factor_root h x0 Hr0) as [Hfac Hq_len].
    set (q := qp_div h [-(x0); 1]) in *.
    assert (Hq_l : (qp_len q <= k')%nat) by (apply Hq_len; exact Hlen).
    assert (Hdist' : forall i j : nat, (i < j)%nat -> (j < length rest)%nat ->
      ~ nth i rest 0 == nth j rest 0)
      by (intros i j Hij Hj; exact (Hdist (S i) (S j) ltac:(lia) ltac:(simpl in *; lia))).
    assert (Hq_roots : forall i : nat, (i < k')%nat -> qp_eval q (nth i rest 0) == 0).
    { intros i Hi.
      pose proof (Hroots (S i) ltac:(lia)) as Hri; cbn [nth] in Hri.
      rewrite (qp_eval_compat _ _ _ _ Hfac (Qeq_refl _)), qp_eval_mul in Hri.
      cbn [qp_eval] in Hri.
      pose proof (Hdist 0%nat (S i) ltac:(lia) ltac:(simpl in *; lia)) as Hne; cbn [nth] in Hne.
      nra. }
    pose proof (IH rest q ltac:(simpl in HLxs; lia) Hdist' Hq_l Hq_roots) as Hq0.
    rewrite Hfac, Hq0; qp_ring.
Qed.

Lemma qp_eq_of_agree_nat : forall (k : nat) (f g : QPoly),
  (qp_len f <= k)%nat ->
  (qp_len g <= k)%nat ->
  (forall m : nat, (m < k)%nat -> qp_eval f (inject_Z (Z.of_nat m)) == qp_eval g (inject_Z (Z.of_nat m))) ->
  qp_eq f g.
Proof.
  intros k f g Hf Hg Hagree.
  set (h := qp_sub f g).
  assert (Hh_len : (qp_len h <= k)%nat).
  { apply (fp_len_le_iff Q_field Qeq_dec); intros i Hi.
    unfold h, qp_sub, fp_sub; rewrite fp_coeff_add, fp_coeff_opp.
    pose proof (proj1 (fp_len_le_iff Q_field Qeq_dec f k) Hf i Hi) as Hf0.
    pose proof (proj1 (fp_len_le_iff Q_field Qeq_dec g k) Hg i Hi) as Hg0.
    qfld_norm; rewrite Hf0, Hg0; ring. }
  set (xs := map (fun m => inject_Z (Z.of_nat m)) (seq 0 k)).
  assert (HLxs : length xs = k) by (unfold xs; rewrite length_map, length_seq; reflexivity).
  assert (Hnth_xs : forall m : nat, (m < k)%nat -> nth m xs 0 = inject_Z (Z.of_nat m)).
  { intros m Hm; unfold xs.
    rewrite (nth_indep _ 0 (inject_Z (Z.of_nat 0))) by (rewrite length_map, length_seq; exact Hm).
    rewrite (map_nth (fun n => inject_Z (Z.of_nat n))), seq_nth by exact Hm; simpl; reflexivity. }
  assert (Hdist : forall i j : nat, (i < j)%nat -> (j < length xs)%nat -> ~ nth i xs 0 == nth j xs 0).
  { intros i j Hij Hj; rewrite HLxs in Hj.
    rewrite (Hnth_xs i ltac:(lia)), (Hnth_xs j Hj).
    unfold inject_Z, Qeq; simpl; lia. }
  assert (Hroots : forall m : nat, (m < k)%nat -> qp_eval h (nth m xs 0) == 0).
  { intros m Hm; rewrite (Hnth_xs m Hm); unfold h; rewrite qp_eval_sub, (Hagree m Hm); ring. }
  pose proof (qp_zero_of_roots k xs h HLxs Hdist Hh_len Hroots) as Hh0.
  transitivity (qp_add (qp_sub f g) g); [qp_ring | unfold h in Hh0; rewrite Hh0; qp_ring].
Qed.

(* Interpolate integer values [y_0; y_1; ...; y_{r-1}] at 0, 1, ..., r - 1 *)
Definition qp_interp_nat (ys : list Z) : QPoly :=
  qp_interp_pts (map (fun pr => (inject_Z (Z.of_nat (fst pr)), inject_Z (snd pr)))
                     (combine (seq 0 (length ys)) ys)).

Lemma qp_interp_nat_recover : forall (u : list Z) (r : nat),
  (qp_len (zp_to_Q u) <= r)%nat ->
  qp_eq (qp_interp_nat (map (fun m => zp_eval u (Z.of_nat m)) (seq 0 r)))
        (zp_to_Q u).
Proof.
  intros u r Hu_len.
  set (ys := map (fun m => zp_eval u (Z.of_nat m)) (seq 0 r)).
  assert (HLys : length ys = r) by (unfold ys; rewrite length_map, length_seq; reflexivity).
  set (pts := map (fun pr => (inject_Z (Z.of_nat (fst pr)), inject_Z (snd pr)))
                  (combine (seq 0 (length ys)) ys)).
  assert (HLpts : length pts = r)
    by (unfold pts; rewrite length_map, length_combine, length_seq, HLys; lia).
  assert (Hnth_pts : forall m : nat, (m < r)%nat ->
    nth m pts (0, 0) = (inject_Z (Z.of_nat m), inject_Z (zp_eval u (Z.of_nat m)))).
  { intros m Hm.
    rewrite (nth_indep pts (0, 0) (inject_Z (Z.of_nat (fst (0%nat, 0%Z))), inject_Z (snd (0%nat, 0%Z))))
      by (rewrite HLpts; exact Hm).
    unfold pts.
    rewrite (map_nth (fun pr : nat * Z => (inject_Z (Z.of_nat (fst pr)), inject_Z (snd pr)))),
            combine_nth by (rewrite length_seq, HLys; reflexivity).
    rewrite seq_nth by (rewrite HLys; exact Hm); simpl fst; simpl snd; simpl Nat.add.
    unfold ys.
    rewrite (nth_indep _ 0%Z (zp_eval u (Z.of_nat 0))) by (rewrite length_map, length_seq; exact Hm).
    rewrite (map_nth (fun n => zp_eval u (Z.of_nat n))), seq_nth by exact Hm; simpl; reflexivity. }
  assert (Hdist : forall i j : nat, (i < j)%nat -> (j < length pts)%nat ->
    ~ fst (nth i pts (0, 0)) == fst (nth j pts (0, 0))).
  { intros i j Hij Hj; rewrite HLpts in Hj.
    rewrite (Hnth_pts i ltac:(lia)), (Hnth_pts j Hj); cbn [fst].
    unfold inject_Z, Qeq; simpl; lia. }
  destruct (qp_interp_pts_spec pts Hdist) as [Hlen_ip Hev_ip].
  rewrite HLpts in Hlen_ip, Hev_ip.
  unfold qp_interp_nat; fold ys pts.
  apply (qp_eq_of_agree_nat r (qp_interp_pts pts) (zp_to_Q u) Hlen_ip Hu_len).
  intros m Hm.
  pose proof (Hev_ip m Hm) as Hevm; rewrite (Hnth_pts m Hm) in Hevm; cbn [fst snd] in Hevm.
  rewrite Hevm, zp_eval_to_Q; reflexivity.
Qed.

(* Make any nonzero QPoly monic *)
Definition qp_monic (p : QPoly) : QPoly :=
  let n := qp_len p in
  match n with
  | 0%nat => []
  | S d => qp_qred (qp_scale (/ qp_coeff p d) (qp_trim p))
  end.

Lemma qp_monic_spec : forall p : QPoly,
  (1 <= qp_len p)%nat ->
  let mp := qp_monic p in
  qp_len mp = qp_len p /\
  qp_coeff mp (pred (qp_len p)) == 1 /\
  exists c : Q, ~ c == 0 /\ qp_eq p (qp_scale c mp).
Proof.
  intros p Hp1; cbv zeta.
  unfold qp_monic.
  destruct (qp_len p) as [|d] eqn:Hlp; [lia |]; simpl pred.
  pose proof (fp_coeff_last_nz Q_field Qeq_dec p d Hlp) as Hld_nz.
  change (~ qp_coeff p d == 0) in Hld_nz.
  set (ld := qp_coeff p d) in *.
  set (mp := qp_qred (qp_scale (/ ld) (qp_trim p))).
  assert (Hmp_eq : qp_eq mp (qp_scale (/ ld) p)).
  { unfold mp; rewrite qp_qred_eq.
    apply (fp_scale_compat Q_field); [reflexivity | apply (fp_trim_eq Q_field Qeq_dec)]. }
  assert (Hmp_d : qp_coeff mp d == 1).
  { pose proof (Hmp_eq d) as Hd; rewrite fp_coeff_scale in Hd.
    unfold ld in *; qfld_norm; rewrite Hd; field; exact Hld_nz. }
  assert (Hmp_len : qp_len mp = S d).
  { apply Nat.le_antisymm.
    - apply (fp_len_le_iff Q_field Qeq_dec); intros i Hi.
      pose proof (Hmp_eq i) as Hmi; rewrite fp_coeff_scale in Hmi.
      pose proof (proj1 (fp_len_le_iff Q_field Qeq_dec p (S d)) ltac:(lia) i Hi) as Hp0.
      qfld_norm; nra.
    - destruct (Nat.le_gt_cases (S d) (qp_len mp)) as [Hge | Hlt]; [exact Hge |].
      exfalso.
      pose proof (proj1 (fp_len_le_iff Q_field Qeq_dec mp (qp_len mp)) (Nat.le_refl _) d ltac:(lia)) as H0.
      qfld_norm; lra. }
  split; [exact Hmp_len | split; [exact Hmp_d |]].
  exists ld; split; [exact Hld_nz |].
  intro i; pose proof (Hmp_eq i) as Hmi; rewrite !fp_coeff_scale in *; qfld_norm.
  rewrite Hmi; field; exact Hld_nz.
Qed.

(* Search integer points 0 .. k for an integer root of p *)
Fixpoint qp_find_nat_root (p : QPoly) (m cnt : nat) : option nat :=
  match cnt with
  | 0%nat => None
  | S cnt' =>
      if Qeq_bool (qp_eval p (inject_Z (Z.of_nat m))) 0 then Some m
      else qp_find_nat_root p (S m) cnt'
  end.

Lemma qp_find_nat_root_spec : forall (p : QPoly) (cnt m : nat),
  match qp_find_nat_root p m cnt with
  | Some r => qp_eval p (inject_Z (Z.of_nat r)) == 0
  | None => forall j : nat, (m <= j < m + cnt)%nat -> ~ qp_eval p (inject_Z (Z.of_nat j)) == 0
  end.
Proof.
  intros p cnt; induction cnt as [|cnt' IH]; intro m; cbn [qp_find_nat_root].
  - intros j Hj; lia.
  - destruct (Qeq_bool (qp_eval p (inject_Z (Z.of_nat m))) 0) eqn:Em.
    + apply Qeq_bool_iff; exact Em.
    + apply Qeq_bool_neq in Em.
      pose proof (IH (S m)) as Hrec.
      destruct (qp_find_nat_root p (S m) cnt') as [r |]; [exact Hrec |].
      intros j Hj; destruct (Nat.eq_dec j m) as [-> | Hne]; [exact Em | apply Hrec; lia].
Qed.

(* Search candidate value-tuples for a proper divisor of p *)
Fixpoint qp_search_candidates (p : QPoly) (cands : list (list Z)) : option QPoly :=
  match cands with
  | [] => None
  | ys :: rest =>
      let g := qp_interp_nat ys in
      let lg := qp_len g in
      if ((2 <=? lg)%nat && (lg <? qp_len p)%nat && (qp_len (qp_rem p g) =? 0)%nat)%bool
      then Some (qp_monic g)
      else qp_search_candidates p rest
  end.

Lemma qp_search_candidates_spec : forall (p : QPoly) (cands : list (list Z)),
  match qp_search_candidates p cands with
  | Some g =>
      (2 <= qp_len g)%nat /\
      (qp_len g < qp_len p)%nat /\
      qp_coeff g (pred (qp_len g)) == 1 /\
      qp_divides g p
  | None =>
      forall ys : list Z, In ys cands ->
        let g := qp_interp_nat ys in
        ~ ((2 <= qp_len g)%nat /\ (qp_len g < qp_len p)%nat /\ qp_eq (qp_rem p g) [])
  end.
Proof.
  intros p cands; induction cands as [|ys rest IH]; cbn [qp_search_candidates].
  - intros ys []; contradiction.
  - set (g := qp_interp_nat ys).
    set (lg := qp_len g).
    destruct (((2 <=? lg)%nat && (lg <? qp_len p)%nat && (qp_len (qp_rem p g) =? 0)%nat)%bool) eqn:Etest.
    + apply andb_true_iff in Etest; destruct Etest as [E12 E3].
      apply andb_true_iff in E12; destruct E12 as [E1 E2].
      apply Nat.leb_le in E1; apply Nat.ltb_lt in E2; apply Nat.eqb_eq in E3.
      unfold lg in *.
      destruct (qp_monic_spec g ltac:(lia)) as [Hml [Hmc [cg [Hcg_nz Hg_sc]]]].
      set (mg := qp_monic g) in *.
      split; [lia | split; [lia | split; [rewrite Hml; exact Hmc |]]].
      (* qp_rem p g == [] => g divides p => mg divides p *)
      pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec (qp_rem p g)) E3) as Hrem0.
      pose proof (fp_divmod_spec Q_field Qeq_dec p g ltac:(lia)) as Hdm.
      unfold qp_rem in Hrem0; destruct (qp_divmod p g) as [q r]; cbn [snd] in Hrem0.
      destruct Hdm as [Hp_qr _].
      exists (qp_scale cg q).
      assert (Hsc_mul : qp_eq (qp_mul (qp_scale cg q) mg) (qp_mul q (qp_scale cg mg))).
      { transitivity (qp_scale cg (qp_mul q mg)).
        - apply (fp_scale_mul_l Q_field).
        - rewrite (fp_mul_comm Q_field q mg), <- (fp_scale_mul_l Q_field); apply fp_mul_comm. }
      rewrite Hsc_mul, <- Hg_sc, Hp_qr, Hrem0; qp_ring.
    + destruct (qp_search_candidates p rest) as [g0 |]; [exact IH |].
      intros ys0 [<- | Hin]; [| exact (IH ys0 Hin)].
      cbv zeta; fold g; intros [H2 [Hlt Hr0]].
      pose proof (proj2 (fp_len_zero_iff Q_field Qeq_dec (qp_rem p g)) Hr0) as El0.
      assert (Et : ((2 <=? lg)%nat && (lg <? qp_len p)%nat && (qp_len (qp_rem p g) =? 0)%nat)%bool = true).
      { unfold lg; repeat (apply andb_true_iff; split);
          [apply Nat.leb_le; lia | apply Nat.ltb_lt; lia | apply Nat.eqb_eq; exact El0]. }
      congruence.
Qed.

(** ★ EXECUTABLE KRONECKER FACTOR FINDER OVER Q[x]:
    Returns [Some (g, h)] with [p == g * h], [2 <= qp_len g], [2 <= qp_len h], and [g] monic,
    OR [None] when [p] is irreducible over Q! *)
Definition qp_find_factor (p : QPoly) : option (QPoly * QPoly) :=
  let lp := qp_len p in
  if (lp <=? 2)%nat then None
  else
    let n := pred lp in
    let k := Nat.div2 n in
    match qp_find_nat_root p 0 (S k) with
    | Some r =>
        let g := [-(inject_Z (Z.of_nat r)); 1] in
        Some (g, qp_qred (qp_div p g))
    | None =>
        let az := qp_to_prim_Z p in
        let div_lists := map (fun m => z_divisors (zp_eval az (Z.of_nat m))) (seq 0 (S k)) in
        match qp_search_candidates p (z_tuples div_lists) with
        | Some g => Some (g, qp_qred (qp_div p g))
        | None => None
        end
    end.

(** ★★ SOUNDNESS & COMPLETENESS OF KRONECKER FACTORIZATION OVER Q[x] *)
Theorem qp_find_factor_spec : forall p : QPoly,
  (2 <= qp_len p)%nat ->
  match qp_find_factor p with
  | Some (g, h) =>
      (2 <= qp_len g)%nat /\
      (2 <= qp_len h)%nat /\
      (qp_len g + qp_len h = S (qp_len p))%nat /\
      qp_coeff g (pred (qp_len g)) == 1 /\
      qp_eq p (qp_mul g h)
  | None =>
      fp_irreducible Q_field Qeq_dec p
  end.
Proof.
  intros p Hp2. unfold qp_find_factor.
  set (lp := qp_len p).
  destruct ((lp <=? 2)%nat) eqn:Elp2.
  - (* Degree 1: automatically irreducible! *)
    apply Nat.leb_le in Elp2.
    assert (Hlp_eq : qp_len p = 2%nat) by (unfold lp in *; lia).
    split; [exact Hp2 |].
    intros f g Hfg.
    destruct (qp_len f) as [|df] eqn:Ef.
    { exfalso; pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec f) Ef) as Hf0.
      assert (Hp0 : qp_eq p []) by (rewrite Hfg, Hf0; qp_ring).
      pose proof (proj2 (fp_len_zero_iff Q_field Qeq_dec p) Hp0); lia. }
    destruct (qp_len g) as [|dg] eqn:Eg.
    { exfalso; pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec g) Eg) as Hg0.
      assert (Hp0 : qp_eq p []) by (rewrite Hfg, Hg0; qp_ring).
      pose proof (proj2 (fp_len_zero_iff Q_field Qeq_dec p) Hp0); lia. }
    pose proof (fp_len_mul_nonzero Q_field Qeq_dec f g df dg Ef Eg) as Hml.
    rewrite <- (fp_len_compat Q_field Qeq_dec _ _ Hfg) in Hml; lia.
  - apply Nat.leb_gt in Elp2; unfold lp in *.
    set (n := pred (qp_len p)).
    set (k := Nat.div2 n).
    assert (Hk_ge1 : (1 <= k)%nat)
      by (pose proof (Nat.div2_odd n); destruct (Nat.odd n); cbn [Nat.b2n] in *; unfold k, n in *; lia).
    assert (Hk_lt_n : (k < n)%nat)
      by (pose proof (Nat.div2_odd n); destruct (Nat.odd n); cbn [Nat.b2n] in *; unfold k, n in *; lia).
    pose proof (qp_find_nat_root_spec p (S k) 0%nat) as Hnr.
    destruct (qp_find_nat_root p 0 (S k)) as [r |].
    + (* Found integer root r *)
      set (g := [-(inject_Z (Z.of_nat r)); 1]).
      set (h := qp_qred (qp_div p g)).
      destruct (qp_factor_root p (inject_Z (Z.of_nat r)) Hnr) as [Hfac _].
      fold g in Hfac.
      assert (Hh_eq : qp_eq h (qp_div p g)) by (unfold h; apply qp_qred_eq).
      assert (Hfac_h : qp_eq p (qp_mul g h)) by (rewrite Hh_eq; exact Hfac).
      pose proof (qp_len_linear (inject_Z (Z.of_nat r))) as Hg2; fold g in Hg2.
      destruct (qp_len h) as [|dh] eqn:Eh.
      { exfalso; pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec h) Eh) as Hh0.
        assert (Hp0 : qp_eq p []) by (rewrite Hfac_h, Hh0; qp_ring).
        pose proof (proj2 (fp_len_zero_iff Q_field Qeq_dec p) Hp0); lia. }
      pose proof (fp_len_mul_nonzero Q_field Qeq_dec g h 1%nat dh Hg2 Eh) as Hml.
      pose proof (fp_len_compat Q_field Qeq_dec _ _ Hfac_h); unfold qp_mul in *.
      split; [lia | split; [lia | split; [lia | split; [rewrite Hg2; simpl; reflexivity | exact Hfac_h]]]].
    + (* No integer root in 0 .. k *)
      set (az := qp_to_prim_Z p).
      set (div_lists := map (fun m => z_divisors (zp_eval az (Z.of_nat m))) (seq 0 (S k))).
      pose proof (qp_search_candidates_spec p (z_tuples div_lists)) as Hsc.
      destruct (qp_search_candidates p (z_tuples div_lists)) as [g |].
      * (* Candidate divisor g succeeded! *)
        destruct Hsc as [Hg2 [Hg_lt [Hg_mon [q Hq]]]].
        set (h := qp_qred (qp_div p g)).
        pose proof (fp_divmod_spec Q_field Qeq_dec p g ltac:(lia)) as Hdm.
        assert (Hrem0 : qp_eq (qp_rem p g) []).
        { apply (proj1 (kron_zero_iff_rem_zero Q_field Qeq_dec g p ltac:(lia))).
          exists q; transitivity p; [qp_ring | exact Hq]. }
        unfold qp_div in h; unfold qp_rem in Hrem0.
        destruct (qp_divmod p g) as [qd rd]; cbn [fst snd] in *.
        destruct Hdm as [Hp_qd _].
        assert (Hh_qd : qp_eq h qd) by (unfold h; apply qp_qred_eq).
        assert (Hfac_gh : qp_eq p (qp_mul g h))
          by (rewrite Hh_qd, Hp_qd, Hrem0; apply fp_eq_trans with (qp_mul qd g); [qp_ring | apply fp_mul_comm]).
        destruct (qp_len g) as [|dg] eqn:Eg; [lia |].
        destruct (qp_len h) as [|dh] eqn:Eh.
        { exfalso; pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec h) Eh) as Hh0.
          assert (Hp0 : qp_eq p []) by (rewrite Hfac_gh, Hh0; qp_ring).
          pose proof (proj2 (fp_len_zero_iff Q_field Qeq_dec p) Hp0); lia. }
        pose proof (fp_len_mul_nonzero Q_field Qeq_dec g h dg dh Eg Eh) as Hml.
        pose proof (fp_len_compat Q_field Qeq_dec _ _ Hfac_gh); unfold qp_mul in *.
        split; [lia | split; [lia | split; [lia | split; [exact Hg_mon | exact Hfac_gh]]]].
      * (* No candidate succeeded => prove p is irreducible over Q! *)
        split; [exact Hp2 |].
        intros f1 f2 Hfg.
        destruct (qp_len f1) as [|df1] eqn:Ef1.
        { exfalso; pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec f1) Ef1) as H0.
          assert (Hp0 : qp_eq p []) by (rewrite Hfg, H0; qp_ring).
          pose proof (proj2 (fp_len_zero_iff Q_field Qeq_dec p) Hp0); lia. }
        destruct (qp_len f2) as [|df2] eqn:Ef2.
        { exfalso; pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec f2) Ef2) as H0.
          assert (Hp0 : qp_eq p []) by (rewrite Hfg, H0; qp_ring).
          pose proof (proj2 (fp_len_zero_iff Q_field Qeq_dec p) Hp0); lia. }
        destruct (Nat.eq_dec df1 0) as [-> | Hdf1]; [left; reflexivity |].
        destruct (Nat.eq_dec df2 0) as [-> | Hdf2]; [right; reflexivity |].
        exfalso.
        pose proof (fp_len_mul_nonzero Q_field Qeq_dec f1 f2 df1 df2 Ef1 Ef2) as Hml.
        rewrite <- (fp_len_compat Q_field Qeq_dec _ _ Hfg) in Hml.
        (* Either df1 <= k or df2 <= k! *)
        assert (Hex_small : exists fq gq : QPoly,
          (2 <= qp_len fq)%nat /\ (qp_len fq <= S k)%nat /\ (1 <= qp_len gq)%nat /\
          qp_eq p (qp_mul fq gq)).
        { assert (df1 <= k \/ df2 <= k)%nat as [Hle1 | Hle2]
            by (pose proof (Nat.div2_odd n); destruct (Nat.odd n); cbn [Nat.b2n] in *; unfold k, n in *; lia).
          - exists f1, f2; rewrite Ef1, Ef2; repeat split; try lia; exact Hfg.
          - exists f2, f1; rewrite Ef1, Ef2; repeat split; try lia.
            rewrite Hfg; apply fp_mul_comm. }
        destruct Hex_small as [fq [gq [Hfq2 [Hfq_le [Hgq1 Hfac_fg]]]]].
        destruct (gauss_primitive_factorization p fq gq ltac:(lia) Hgq1 Hfac_fg)
          as [_ Heval_mul].
        fold az in Heval_mul.
        set (fz := qp_to_prim_Z fq) in *.
        destruct (qp_to_prim_Z_spec fq ltac:(lia)) as [HLfz [[cf [Hcf_pos Hfz_eq]] _]].
        destruct (qp_to_prim_Z_spec p ltac:(lia)) as [_ [[ca [Hca_pos Haz_eq]] _]].
        fold az in Haz_eq; fold fz in HLfz, Hfz_eq.
        set (ys := map (fun m => zp_eval fz (Z.of_nat m)) (seq 0 (S k))).
        (* Show ys is in z_tuples div_lists *)
        assert (Hin_ys : In ys (z_tuples div_lists)).
        { apply z_tuples_complete.
          unfold ys, div_lists.
          assert (Hforall_seq : forall cnt s0 : nat,
            (s0 + cnt <= S k)%nat ->
            Forall2 (@In Z)
              (map (fun m => zp_eval fz (Z.of_nat m)) (seq s0 cnt))
              (map (fun m => z_divisors (zp_eval az (Z.of_nat m))) (seq s0 cnt))).
          { induction cnt as [|cnt' IHc]; intros s0 Hs; simpl; [constructor |].
            constructor; [| apply IHc; lia].
            apply z_divisors_complete.
            - intro Haz0.
              apply (Hnr s0 ltac:(lia)).
              pose proof (qp_eval_compat _ _ (inject_Z (Z.of_nat s0)) (inject_Z (Z.of_nat s0))
                            Haz_eq (Qeq_refl _)) as Hev_a.
              rewrite zp_eval_to_Q, Haz0 in Hev_a.
              assert (Hsc_ev : forall u0 : QPoly,
                qp_eval (qp_scale ca u0) (inject_Z (Z.of_nat s0)) ==
                ca * qp_eval u0 (inject_Z (Z.of_nat s0))).
              { induction u0 as [|c0 u0' IHu0]; cbn [qp_scale fp_scale qp_eval]; [qring |].
                fold (qp_scale ca u0'); rewrite IHu0; qfld_norm; ring. }
              rewrite (Hsc_ev p) in Hev_a; change (inject_Z 0) with 0 in Hev_a; nra.
            - exists (zp_eval (qp_to_prim_Z gq) (Z.of_nat s0)).
              rewrite (Heval_mul (Z.of_nat s0)); nia. }
          exact (Hforall_seq (S k) 0%nat ltac:(lia)). }
        (* Show qp_interp_nat ys == zp_to_Q fz == cf * fq, which divides p! *)
        assert (Hfz_qlen : qp_len (zp_to_Q fz) = qp_len fq).
        { rewrite <- (fp_len_compat Q_field Qeq_dec _ _ Hfz_eq).
          apply Nat.le_antisymm.
          - apply (fp_len_le_iff Q_field Qeq_dec); intros i Hi; rewrite fp_coeff_scale.
            pose proof (proj1 (fp_len_le_iff Q_field Qeq_dec fq (qp_len fq)) (Nat.le_refl _) i Hi) as H0.
            qfld_norm; nra.
          - destruct (Nat.le_gt_cases (qp_len fq) (qp_len (qp_scale cf fq))) as [Hge | Hlt]; [exact Hge |].
            exfalso.
            destruct (qp_len fq) as [|dfq] eqn:Efq; [lia |].
            pose proof (fp_coeff_last_nz Q_field Qeq_dec fq dfq Efq) as Hnz_fq; qfld_norm.
            pose proof (proj1 (fp_len_le_iff Q_field Qeq_dec (qp_scale cf fq) (qp_len (qp_scale cf fq)))
                          (Nat.le_refl _) dfq ltac:(lia)) as H0.
            rewrite fp_coeff_scale in H0; qfld_norm; nra. }
        pose proof (qp_interp_nat_recover fz (S k) ltac:(lia)) as Hrec_ip.
        fold ys in Hrec_ip.
        apply (Hsc ys Hin_ys).
        rewrite (fp_len_compat Q_field Qeq_dec _ _ Hrec_ip), Hfz_qlen.
        split; [exact Hfq2 | split; [unfold n in *; lia |]].
        apply (proj1 (kron_zero_iff_rem_zero Q_field Qeq_dec (qp_interp_nat ys) p
                        ltac:(rewrite (fp_len_compat Q_field Qeq_dec _ _ Hrec_ip), Hfz_qlen; lia))).
        exists (qp_scale (/ cf) gq).
        transitivity p; [qp_ring |].
        rewrite Hrec_ip, <- Hfz_eq, Hfac_fg.
        assert (Hcancel : qp_eq (qp_mul (qp_scale (/ cf) gq) (qp_scale cf fq)) (qp_mul fq gq)).
        { transitivity (qp_scale (/ cf) (qp_mul gq (qp_scale cf fq))); [apply fp_scale_mul_l |].
          transitivity (qp_scale (/ cf) (qp_scale cf (qp_mul fq gq))).
          - apply fp_scale_compat; [reflexivity |].
            rewrite (fp_mul_comm Q_field gq _); apply fp_scale_mul_l.
          - intro i; rewrite !fp_coeff_scale; qfld_norm; field; lra. }
        symmetry; exact Hcancel.
Qed.

(** Decidable irreducibility over Q[x] in Type/sumbool! *)
Corollary qp_irreducible_dec : forall p : QPoly,
  (2 <= qp_len p)%nat ->
  {fp_irreducible Q_field Qeq_dec p} +
  {exists g h : QPoly, (2 <= qp_len g)%nat /\ (2 <= qp_len h)%nat /\ qp_eq p (qp_mul g h)}.
Proof.
  intros p Hp2.
  pose proof (qp_find_factor_spec p Hp2) as Hspec.
  destruct (qp_find_factor p) as [[g h] |].
  - right; destruct Hspec as [Hg2 [Hh2 [_ [_ Hfac]]]]; exists g, h; auto.
  - left; exact Hspec.
Defined.

(* Complete monic irreducible factorization of any nonconstant polynomial in Q[x] *)
Fixpoint qp_factor_fuel (fuel : nat) (p : QPoly) : list QPoly :=
  let mp := qp_monic p in
  if (qp_len mp <? 2)%nat then []
  else match fuel with
       | 0%nat => [mp]
       | S fuel' =>
           match qp_find_factor mp with
           | None => [mp]
           | Some (g, h) => qp_factor_fuel fuel' g ++ qp_factor_fuel fuel' h
           end
       end.

Definition qp_factor (p : QPoly) : list QPoly :=
  qp_factor_fuel (qp_len p) p.

Fixpoint qp_prod_list (fs : list QPoly) : QPoly :=
  match fs with
  | [] => [1]
  | f :: rest => qp_mul f (qp_prod_list rest)
  end.

Lemma qp_prod_list_app : forall l1 l2 : list QPoly,
  qp_eq (qp_prod_list (l1 ++ l2)) (qp_mul (qp_prod_list l1) (qp_prod_list l2)).
Proof.
  induction l1 as [|f l1' IH]; intro l2; cbn [app qp_prod_list]; [qp_ring |].
  rewrite (IH l2); qp_ring.
Qed.

Theorem qp_factor_spec : forall p : QPoly,
  (2 <= qp_len p)%nat ->
  let fs := qp_factor p in
  fs <> [] /\
  Forall (fun q => fp_irreducible Q_field Qeq_dec q /\ qp_coeff q (pred (qp_len q)) == 1) fs /\
  qp_eq (qp_monic p) (qp_prod_list fs).
Proof.
  intros p Hp2; cbv zeta; unfold qp_factor.
  assert (Hfuel : forall (fuel : nat) (u : QPoly),
    (2 <= qp_len u)%nat ->
    (qp_len u <= fuel)%nat ->
    let fs := qp_factor_fuel fuel u in
    fs <> [] /\
    Forall (fun q => fp_irreducible Q_field Qeq_dec q /\ qp_coeff q (pred (qp_len q)) == 1) fs /\
    qp_eq (qp_monic u) (qp_prod_list fs)).
  { induction fuel as [|fuel' IH]; intros u Hu2 Hle; [lia |]; cbv zeta.
    cbn [qp_factor_fuel].
    destruct (qp_monic_spec u ltac:(lia)) as [Hmu_len [Hmu_mon _]].
    set (mu := qp_monic u) in *.
    destruct ((qp_len mu <? 2)%nat) eqn:Emu2; [apply Nat.ltb_lt in Emu2; lia |].
    pose proof (qp_find_factor_spec mu ltac:(lia)) as Hff.
    destruct (qp_find_factor mu) as [[g h] |].
    - destruct Hff as [Hg2 [Hh2 [Hsum [Hg_mon Hfac]]]].
      destruct (IH g Hg2 ltac:(lia)) as [Hg_ne [Hg_all Hg_eq]].
      destruct (IH h Hh2 ltac:(lia)) as [Hh_ne [Hh_all Hh_eq]].
      split; [intro E; apply app_eq_nil in E; destruct E; congruence |].
      split; [apply Forall_app; split; assumption |].
      rewrite qp_prod_list_app, <- Hg_eq, <- Hh_eq.
      (* Both mu and g are monic, so h is also monic up to qp_monic! *)
      destruct (qp_monic_spec g ltac:(lia)) as [Hmg_l [Hmg_m [cg [Hcg_nz Hg_c]]]].
      destruct (qp_monic_spec h ltac:(lia)) as [Hmh_l [Hmh_m [ch [Hch_nz Hh_c]]]].
      assert (Hcg1 : cg == 1).
      { pose proof (Hg_c (pred (qp_len g))) as Hd; rewrite fp_coeff_scale in Hd; qfld_norm; nra. }
      assert (Hch1 : ch == 1).
      { destruct (qp_len g) as [|dg] eqn:Eg; [lia |].
        destruct (qp_len h) as [|dh] eqn:Eh; [lia |].
        pose proof (Hfac (dg + dh)%nat) as Htop.
        assert (Hmu_top : qp_coeff mu (dg + dh) == 1)
          by (replace (dg + dh)%nat with (pred (qp_len u)) by lia; exact Hmu_mon).
        (* Leading coeff of g * h is g_dg * h_dh = 1 * ch *)
        pose proof (fp_len_mul_nonzero Q_field Qeq_dec g h dg dh Eg Eh) as Hml.
        pose proof (proj1 (fp_mul_coeff_top Q_field Qeq_dec g h dg dh ltac:(lia) ltac:(lia))) as Hmt.
        simpl pred in *.
        pose proof (Hh_c dh) as Hhd; rewrite fp_coeff_scale in Hhd; qfld_norm; nra. }
      assert (Eg1 : qp_eq (qp_monic g) g)
        by (symmetry; transitivity (qp_scale cg (qp_monic g)); [exact Hg_c | rewrite Hcg1; intro i; rewrite fp_coeff_scale; qfld_norm; ring]).
      assert (Eh1 : qp_eq (qp_monic h) h)
        by (symmetry; transitivity (qp_scale ch (qp_monic h)); [exact Hh_c | rewrite Hch1; intro i; rewrite fp_coeff_scale; qfld_norm; ring]).
      rewrite Eg1, Eh1; exact Hfac.
    - split; [discriminate | split].
      + constructor; [split; [exact Hff | rewrite Hmu_len; exact Hmu_mon] | constructor].
      + cbn [qp_prod_list]; qp_ring. }
  exact (Hfuel (qp_len p) p Hp2 (Nat.le_refl _)).
Qed.

(** ★ EXECUTABLE vm_compute FACTORIZATION & IRREDUCIBILITY CERTIFICATES OVER Q[x]:
    1. x^4 - 5x^2 + 6 = (x^2 - 2)(x^2 - 3) (2 monic irreducible factors)
    2. x^4 - 10x^2 + 1 (minimal poly of sqrt(2)+sqrt(3)): irreducible (1 factor)
    3. x^5 - 6x + 3 (Abel-Ruffini quintic): irreducible (1 factor) *)
Example qp_factor_biquad_2_3 :
  length (qp_factor [6; 0; -(5); 0; 1]) = 2%nat.
Proof. vm_compute. reflexivity. Qed.

Example qp_factor_sqrt2_plus_sqrt3_irr :
  qp_find_factor [1; 0; -(10); 0; 1] = None.
Proof. vm_compute. reflexivity. Qed.

Example qp_factor_quintic_irr :
  qp_find_factor [3; -(6); 0; 0; 0; 1] = None.
Proof. vm_compute. reflexivity. Qed.



(* ---- 4B. Simple Number Fields, Commutative Q-Algebra Identities,
            and Constructive Kronecker-Trager Splitting ---- *)

(* 4B.1: Simple Number Field Q[x]/(M(x)) *)
Record SimpleNF : Type := mkSimpleNF {
  nf_poly  : QPoly;
  nf_irr   : fp_irreducible Q_field Qeq_dec nf_poly;
  nf_monic : qp_coeff nf_poly (pred (qp_len nf_poly)) == 1
}.

Definition nf_field (K : SimpleNF) : Field :=
  KronExt Q_field Qeq_dec (nf_poly K) (nf_irr K).

Definition nf_dim (K : SimpleNF) : nat :=
  pred (qp_len (nf_poly K)).

Lemma nf_dim_pos : forall K : SimpleNF, (1 <= nf_dim K)%nat.
Proof.
  intro K; unfold nf_dim; pose proof (proj1 (nf_irr K)); lia.
Qed.

Lemma nf_eq_dec : forall (K : SimpleNF) (x y : fld_car (nf_field K)),
  {fld_eq (nf_field K) x y} + {~ fld_eq (nf_field K) x y}.
Proof.
  intros K x y.
  exact (kron_eq_dec Q_field Qeq_dec (nf_poly K) x y
           (kron_p_pos Q_field Qeq_dec (nf_poly K) (nf_irr K))).
Defined.

Definition nf_iota_Q (K : SimpleNF) : Q -> fld_car (nf_field K) :=
  kron_of Q_field.

Lemma nf_iota_is_hom : forall K : SimpleNF,
  is_field_hom Q_field (nf_field K) (nf_iota_Q K).
Proof.
  intro K; exact (kron_of_is_field_hom Q_field Qeq_dec (nf_poly K) (nf_irr K)).
Qed.

Lemma nf_nontrivial : forall K : SimpleNF,
  ~ fld_eq (nf_field K) (fld_1 (nf_field K)) (fld_0 (nf_field K)).
Proof.
  intro K; exact (kron_nontrivial Q_field Qeq_dec (nf_poly K) (nf_irr K)).
Qed.

Lemma qp_x_irreducible : fp_irreducible Q_field Qeq_dec [0; 1].
Proof.
  pose proof (qp_len_linear 0) as Hlen.
  assert (Heq0 : qp_eq [0; 1] [-(0); 1])
    by (intros [|[|i]]; simpl; [ring | ring | destruct i; reflexivity]).
  rewrite <- (fp_len_compat Q_field Qeq_dec _ _ Heq0) in Hlen.
  split; [lia |].
  intros f g Hfg.
  destruct (qp_len f) as [|df] eqn:Ef.
  { exfalso; pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec f) Ef) as H0.
    assert (Hp0 : qp_eq [0; 1] []) by (rewrite Hfg, H0; qp_ring).
    pose proof (proj2 (fp_len_zero_iff Q_field Qeq_dec [0; 1]) Hp0); lia. }
  destruct (qp_len g) as [|dg] eqn:Eg.
  { exfalso; pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec g) Eg) as H0.
    assert (Hp0 : qp_eq [0; 1] []) by (rewrite Hfg, H0; qp_ring).
    pose proof (proj2 (fp_len_zero_iff Q_field Qeq_dec [0; 1]) Hp0); lia. }
  pose proof (fp_len_mul_nonzero Q_field Qeq_dec f g df dg Ef Eg) as Hml.
  rewrite <- (fp_len_compat Q_field Qeq_dec _ _ Hfg) in Hml; lia.
Qed.

Lemma qp_x_monic : qp_coeff [0; 1] (pred (qp_len [0; 1])) == 1.
Proof.
  pose proof (qp_len_linear 0) as Hlen.
  assert (Heq0 : qp_eq [0; 1] [-(0); 1])
    by (intros [|[|i]]; simpl; [ring | ring | destruct i; reflexivity]).
  rewrite <- (fp_len_compat Q_field Qeq_dec _ _ Heq0) in Hlen.
  rewrite Hlen; simpl; reflexivity.
Qed.

(** Base simple number field Q[x]/(x) = Q (dimension 1) *)
Definition nf_Q : SimpleNF := mkSimpleNF [0; 1] qp_x_irreducible qp_x_monic.

(* 4B.2: Commutative Ring helpers, Q-algebra evaluation & Bivariate Identity Transfer *)

Section CommRingHelpers.
  Variable R : Ring.
  Local Notation CR := (g_carrier (r_add_group R)).
  Local Notation req := (g_eq (r_add_group R)).
  Local Notation radd := (g_op (r_add_group R)).
  Local Notation r0 := (g_id (r_add_group R)).
  Local Notation ropp := (g_inv (r_add_group R)).
  Local Notation rmul := (r_mul R).
  Local Notation r1 := (r_one R).

  Definition rsub (a b : CR) : CR := radd a (ropp b).

  Lemma cr_sth : Equivalence req.
  Proof.
    constructor.
    - exact (g_eq_refl (r_add_group R)).
    - exact (g_eq_sym (r_add_group R)).
    - exact (g_eq_trans (r_add_group R)).
  Qed.

  Lemma cr_ext : ring_eq_ext radd rmul ropp req.
  Proof.
    constructor.
    - intros x1 x2 Hx y1 y2 Hy; exact (g_op_compat (r_add_group R) x1 x2 y1 y2 Hx Hy).
    - intros x1 x2 Hx y1 y2 Hy; exact (r_mul_compat R x1 x2 y1 y2 Hx Hy).
    - intros x1 x2 Hx; exact (g_inv_compat (r_add_group R) x1 x2 Hx).
  Qed.

  Lemma cr_add_comm : forall x y : CR, req (radd x y) (radd y x).
  Proof.
    pose proof cr_sth as ER.
    assert (Hop : Proper (req ==> req ==> req) radd)
      by (intros a1 a2 Ha b1 b2 Hb; exact (g_op_compat (r_add_group R) a1 a2 b1 b2 Ha Hb)).
    assert (Hmul_p : Proper (req ==> req ==> req) rmul)
      by (intros a1 a2 Ha b1 b2 Hb; exact (r_mul_compat R a1 a2 b1 b2 Ha Hb)).
    assert (Hdbl : forall z : CR, req (rmul (radd r1 r1) z) (radd z z)).
    { intro z; rewrite (r_distrib_r R r1 r1 z), (r_mul_one_l R z); reflexivity. }
    intros x y.
    assert (H1 : req (rmul (radd r1 r1) (radd x y)) (radd (radd x y) (radd x y))) by apply Hdbl.
    assert (H2 : req (rmul (radd r1 r1) (radd x y)) (radd (radd x x) (radd y y))).
    { rewrite (r_distrib_l R (radd r1 r1) x y), (Hdbl x), (Hdbl y); reflexivity. }
    rewrite H1 in H2.
    rewrite (g_assoc (r_add_group R) x y (radd x y)),
            (g_assoc (r_add_group R) x x (radd y y)) in H2.
    apply (g_cancel_l (r_add_group R)) in H2.
    rewrite <- (g_assoc (r_add_group R) y x y),
            <- (g_assoc (r_add_group R) x y y) in H2.
    apply (g_cancel_r (r_add_group R)) in H2.
    symmetry; exact H2.
  Qed.

  Lemma cr_rth : ring_theory r0 r1 radd rmul rsub ropp req.
  Proof.
    constructor.
    - exact (g_id_l (r_add_group R)).
    - exact cr_add_comm.
    - intros x y z; apply (g_eq_sym (r_add_group R)), (g_assoc (r_add_group R)).
    - exact (r_mul_one_l R).
    - exact (r_mul_comm R).
    - intros x y z; apply (g_eq_sym (r_add_group R)), (r_mul_assoc R).
    - exact (r_distrib_r R).
    - intros x y; apply (g_eq_refl (r_add_group R)).
    - intro x; apply (g_eq_trans (r_add_group R)) with (radd (ropp x) x);
        [apply cr_add_comm | apply (g_inv_l (r_add_group R))].
  Qed.
End CommRingHelpers.

(* Unital ring homomorphism Q -> R *)
Definition is_q_ring_hom (R : Ring) (phi : Q -> g_carrier (r_add_group R)) : Prop :=
  let G := r_add_group R in
  (forall a b : Q, a == b -> g_eq G (phi a) (phi b)) /\
  (forall a b : Q, g_eq G (phi (a + b)) (g_op G (phi a) (phi b))) /\
  (forall a b : Q, g_eq G (phi (a * b)) (r_mul R (phi a) (phi b))) /\
  g_eq G (phi 0) (g_id G) /\
  g_eq G (phi 1) (r_one R).

Lemma q_ring_hom_inj : forall (R : Ring) (phi : Q -> g_carrier (r_add_group R)),
  is_q_ring_hom R phi ->
  ~ g_eq (r_add_group R) (r_one R) (g_id (r_add_group R)) ->
  forall q : Q, g_eq (r_add_group R) (phi q) (g_id (r_add_group R)) -> q == 0.
Proof.
  intros R phi [Hwd [Hadd [Hmul [H0 H1]]]] Hnt q Hq0.
  destruct (Qeq_dec q 0) as [Hz | Hnz]; [exact Hz |].
  exfalso; apply Hnt.
  pose proof (cr_sth R) as ER; pose proof (cr_ext R) as ExtR; pose proof (cr_rth R) as RthR.
  assert (Hqinv : q * / q == 1) by (field; exact Hnz).
  pose proof (Hwd _ _ Hqinv) as Heq1.
  (* 1_R = phi 1 = phi (q * / q) = phi q * phi (/ q) = 0 * phi (/ q) = 0_R *)
  apply (g_eq_trans (r_add_group R)) with (phi 1); [apply (g_eq_sym _), H1 |].
  apply (g_eq_trans (r_add_group R)) with (phi (q * / q)); [apply (g_eq_sym _), Heq1 |].
  apply (g_eq_trans (r_add_group R)) with (r_mul R (phi q) (phi (/ q))); [apply Hmul |].
  apply (g_eq_trans (r_add_group R)) with (r_mul R (g_id (r_add_group R)) (phi (/ q))).
  - apply (r_mul_compat R); [exact Hq0 | apply (g_eq_refl _)].
  - apply r_mul_zero_l.
Qed.

Fixpoint qp_eval_ring (R : Ring) (phi : Q -> g_carrier (r_add_group R))
                      (p : QPoly) (x : g_carrier (r_add_group R))
  : g_carrier (r_add_group R) :=
  match p with
  | [] => g_id (r_add_group R)
  | c :: rest => g_op (r_add_group R) (phi c) (r_mul R x (qp_eval_ring R phi rest x))
  end.

Fixpoint bp_eval_ring (R : Ring) (phi : Q -> g_carrier (r_add_group R))
                      (B : BivPoly) (x y : g_carrier (r_add_group R))
  : g_carrier (r_add_group R) :=
  match B with
  | [] => g_id (r_add_group R)
  | row :: rest =>
      g_op (r_add_group R) (qp_eval_ring R phi row x)
                           (r_mul R y (bp_eval_ring R phi rest x y))
  end.

(* Syntactic bivariate operations for lifting identities from Q x Q to any Q-algebra *)
Definition bp_eq (A B : BivPoly) : Prop :=
  forall j : nat, qp_eq (nth j A []) (nth j B []).

Fixpoint bp_comp_uni (c : QPoly) (G : BivPoly) : BivPoly :=
  match c with
  | [] => []
  | a :: rest => bp_add [[a]] (bp_mul G (bp_comp_uni rest G))
  end.

Definition bp_of_x (P : QPoly) : BivPoly := [P].
Definition bp_lift_y (Q0 : QPoly) : BivPoly := map (fun a => [a]) Q0.

Lemma bp_eval_of_x : forall (P : QPoly) (x y : Q),
  bp_eval (bp_of_x P) x y == qp_eval P x.
Proof. intros P x y; unfold bp_of_x; cbn [bp_eval]; qring. Qed.

Lemma bp_eval_lift_y : forall (Q0 : QPoly) (x y : Q),
  bp_eval (bp_lift_y Q0) x y == qp_eval Q0 y.
Proof.
  induction Q0 as [|a rest IH]; intros x y; unfold bp_lift_y in *; cbn [map bp_eval qp_eval]; [qring |].
  rewrite (IH x y); qring.
Qed.

Lemma bp_eval_comp_uni : forall (c : QPoly) (G : BivPoly) (x y : Q),
  bp_eval (bp_comp_uni c G) x y == qp_eval c (bp_eval G x y).
Proof.
  induction c as [|a rest IH]; intros G x y; cbn [bp_comp_uni bp_eval qp_eval]; [qring |].
  rewrite bp_eval_add, bp_eval_mul, (IH G x y); cbn [bp_eval qp_eval]; qring.
Qed.

(** Identity Theorem for Q[x] and Q[x, y]: agreement at all rationals => syntactic equality! *)
Lemma qp_eq_of_eval_all_Q : forall f g : QPoly,
  (forall x : Q, qp_eval f x == qp_eval g x) -> qp_eq f g.
Proof.
  intros f g Hall.
  set (k := Nat.max (qp_len f) (qp_len g)).
  apply (qp_eq_of_agree_nat k f g ltac:(unfold k; lia) ltac:(unfold k; lia)).
  intros m _; apply Hall.
Qed.

Lemma bp_eval_as_poly_y : forall (A : BivPoly) (x y : Q),
  bp_eval A x y == qp_eval (map (fun row => qp_eval row x) A) y.
Proof.
  induction A as [|row rest IH]; intros x y; cbn [map bp_eval qp_eval]; [reflexivity |].
  rewrite (IH x y); reflexivity.
Qed.

Lemma bp_eq_of_eval_all_Q : forall A B : BivPoly,
  (forall x y : Q, bp_eval A x y == bp_eval B x y) -> bp_eq A B.
Proof.
  intros A B Hall j.
  apply qp_eq_of_eval_all_Q; intro x.
  assert (Hy : qp_eq (map (fun row => qp_eval row x) A)
                     (map (fun row => qp_eval row x) B)).
  { apply qp_eq_of_eval_all_Q; intro y.
    rewrite <- !bp_eval_as_poly_y; apply Hall. }
  pose proof (Hy j) as Hj; qfld_norm.
  assert (Hnth_ev : forall (C : BivPoly),
    qp_coeff (map (fun row => qp_eval row x) C) j == qp_eval (nth j C []) x).
  { clear; intro C; revert j; induction C as [|row rest IH]; intros [|j']; simpl;
      [reflexivity | reflexivity | reflexivity | exact (IH j')]. }
  rewrite !Hnth_ev in Hj; exact Hj.
Qed.

Fixpoint qp_div_diff_biv (p : QPoly) : BivPoly :=
  match p with
  | [] => []
  | _ :: p' => p' :: qp_div_diff_biv p'
  end.

Lemma bp_eval_div_diff_biv : forall (p : QPoly) (x y : Q),
  bp_eval (qp_div_diff_biv p) x y == qp_div_diff p x y.
Proof.
  induction p as [|c p' IH]; intros x y; cbn [qp_div_diff_biv bp_eval qp_div_diff]; [reflexivity |].
  rewrite (IH x y); reflexivity.
Qed.

(* Diagonal evaluation B(x, x) as a univariate polynomial in Q[x] *)
Fixpoint bp_diag_poly (B : BivPoly) : QPoly :=
  match B with
  | [] => []
  | row :: rest => qp_qred (qp_add row (0 :: bp_diag_poly rest))
  end.

Lemma qp_eval_bp_diag : forall (B : BivPoly) (x : Q),
  qp_eval (bp_diag_poly B) x == bp_eval B x x.
Proof.
  induction B as [|row rest IH]; intro x; cbn [bp_diag_poly bp_eval qp_eval]; [reflexivity |].
  rewrite (qp_eval_compat _ _ x x (qp_qred_eq _) (Qeq_refl x)), qp_eval_add; cbn [qp_eval].
  rewrite (IH x); qring.
Qed.

(* Second divided difference W_B(x, y) satisfying B(x, x) - B(x, y) == (x - y) * W_B(x, y) *)
Fixpoint bp_div_diff_diag_y (B : BivPoly) : BivPoly :=
  match B with
  | [] => []
  | _ :: rest => bp_add [bp_diag_poly rest] ([] :: bp_div_diff_diag_y rest)
  end.

Lemma bp_eval_div_diff_diag_y : forall (B : BivPoly) (x y : Q),
  bp_eval B x x - bp_eval B x y == (x - y) * bp_eval (bp_div_diff_diag_y B) x y.
Proof.
  induction B as [|row rest IH]; intros x y; cbn [bp_div_diff_diag_y bp_eval]; [qring |].
  rewrite bp_eval_add; cbn [bp_eval qp_eval].
  rewrite (qp_eval_bp_diag rest x).
  transitivity ((x - y) * bp_eval rest x x + y * (bp_eval rest x x - bp_eval rest x y)); [qring |].
  rewrite (IH x y); qring.
Qed.

Definition qp_second_div_diff_biv (P : QPoly) : BivPoly :=
  bp_div_diff_diag_y (qp_div_diff_biv P).

Lemma qp_eval_second_div_diff : forall (P : QPoly) (x y : Q),
  qp_eval (qp_deriv P) x - qp_div_diff P x y ==
  (x - y) * bp_eval (qp_second_div_diff_biv P) x y.
Proof.
  intros P x y; unfold qp_second_div_diff_biv.
  rewrite <- qp_div_diff_diag, <- !bp_eval_div_diff_biv.
  apply bp_eval_div_diff_diag_y.
Qed.

Section RingEvalProps.
  Variable R : Ring.
  Variable phi : Q -> g_carrier (r_add_group R).
  Hypothesis Hphi : is_q_ring_hom R phi.

  Local Notation CR := (g_carrier (r_add_group R)).
  Local Notation req := (g_eq (r_add_group R)).
  Local Notation radd := (g_op (r_add_group R)).
  Local Notation r0 := (g_id (r_add_group R)).
  Local Notation ropp := (g_inv (r_add_group R)).
  Local Notation rmul := (r_mul R).
  Local Notation r1 := (r_one R).

  #[local] Instance rep_eq : Equivalence req := cr_sth R.
  #[local] Instance rep_add : Proper (req ==> req ==> req) radd :=
    fun x1 x2 Hx y1 y2 Hy => g_op_compat (r_add_group R) x1 x2 y1 y2 Hx Hy.
  #[local] Instance rep_mul : Proper (req ==> req ==> req) rmul :=
    fun x1 x2 Hx y1 y2 Hy => r_mul_compat R x1 x2 y1 y2 Hx Hy.
  #[local] Instance rep_opp : Proper (req ==> req) ropp :=
    fun x1 x2 Hx => g_inv_compat (r_add_group R) x1 x2 Hx.
  Add Ring rep_ring : (cr_rth R) (setoid (cr_sth R) (cr_ext R)).

  Lemma qp_eval_ring_wd : forall (f g : QPoly) (x y : CR),
    qp_eq f g -> req x y -> req (qp_eval_ring R phi f x) (qp_eval_ring R phi g y).
  Proof.
    destruct Hphi as [Hwd [Hadd [Hmul [H0 H1]]]].
    assert (Hnil : forall (h : QPoly) (z : CR), qp_eq h [] -> req (qp_eval_ring R phi h z) r0).
    { induction h as [|c h' IHh]; intros z Hh; cbn [qp_eval_ring]; [reflexivity |].
      pose proof (Hh 0%nat) as Hc0; qfld_norm; simpl in Hc0.
      rewrite (Hwd _ _ Hc0), H0, (IHh z (fun k => Hh (S k))); ring. }
    induction f as [|a f' IH]; intros [|b g'] x y Hfg Hxy.
    - reflexivity.
    - symmetry; apply Hnil; symmetry; exact Hfg.
    - apply Hnil; exact Hfg.
    - cbn [qp_eval_ring].
      pose proof (Hfg 0%nat) as Hab; qfld_norm; simpl in Hab.
      apply (g_op_compat (r_add_group R));
        [exact (Hwd _ _ Hab) | apply (r_mul_compat R); [exact Hxy | exact (IH g' x y (fun k => Hfg (S k)) Hxy)]].
  Qed.

  Lemma qp_eval_ring_add : forall (f g : QPoly) (x : CR),
    req (qp_eval_ring R phi (qp_add f g) x)
        (radd (qp_eval_ring R phi f x) (qp_eval_ring R phi g x)).
  Proof.
    destruct Hphi as [_ [Hadd [_ [H0 _]]]].
    induction f as [|a f' IH]; intros [|b g'] x; cbn [qp_add fp_add qp_eval_ring];
      try ring.
    fold (qp_add f' g').
    change (fld_add Q_field a b) with (a + b).
    rewrite Hadd, (IH g' x); ring.
  Qed.

  Lemma qp_eval_ring_scale : forall (c : Q) (f : QPoly) (x : CR),
    req (qp_eval_ring R phi (qp_scale c f) x)
        (rmul (phi c) (qp_eval_ring R phi f x)).
  Proof.
    destruct Hphi as [_ [_ [Hmul [_ _]]]].
    intros c f; induction f as [|a f' IH]; intro x; cbn [qp_scale fp_scale qp_eval_ring]; [ring |].
    fold (qp_scale c f'); change (fld_mul Q_field c a) with (c * a).
    rewrite Hmul, (IH x); ring.
  Qed.

  Lemma qp_eval_ring_mul : forall (f g : QPoly) (x : CR),
    req (qp_eval_ring R phi (qp_mul f g) x)
        (rmul (qp_eval_ring R phi f x) (qp_eval_ring R phi g x)).
  Proof.
    destruct Hphi as [_ [_ [_ [H0 _]]]].
    induction f as [|a f' IH]; intros g x; cbn [qp_mul fp_mul qp_eval_ring]; [ring |].
    change (fp_add Q_field) with qp_add; change (fp_scale Q_field) with qp_scale;
    change (fp_mul Q_field) with qp_mul; change (fld_0 Q_field) with 0.
    rewrite qp_eval_ring_add, qp_eval_ring_scale; cbn [qp_eval_ring].
    rewrite H0, (IH g x); ring.
  Qed.

  Lemma bp_eval_ring_wd : forall (A B : BivPoly) (x1 x2 y1 y2 : CR),
    bp_eq A B -> req x1 x2 -> req y1 y2 ->
    req (bp_eval_ring R phi A x1 y1) (bp_eval_ring R phi B x2 y2).
  Proof.
    assert (Hnil : forall (C : BivPoly) (u v : CR), bp_eq C [] -> req (bp_eval_ring R phi C u v) r0).
    { induction C as [|row rest IHC]; intros u v HC; cbn [bp_eval_ring]; [reflexivity |].
      pose proof (HC 0%nat) as Hr0; simpl in Hr0.
      assert (HC' : bp_eq rest [])
        by (intro j; pose proof (HC (S j)) as Hj; simpl in Hj; destruct j; exact Hj).
      rewrite (qp_eval_ring_wd row [] u u Hr0 (reflexivity u)),
              (IHC u v HC'); simpl; ring. }
    induction A as [|ra A' IH]; intros [|rb B'] x1 x2 y1 y2 HAB Hx Hy.
    - reflexivity.
    - symmetry; apply Hnil; intro j; symmetry; exact (HAB j).
    - apply Hnil; exact HAB.
    - cbn [bp_eval_ring].
      apply (g_op_compat (r_add_group R));
        [exact (qp_eval_ring_wd ra rb x1 x2 (HAB 0%nat) Hx)
        | apply (r_mul_compat R); [exact Hy | exact (IH B' x1 x2 y1 y2 (fun j => HAB (S j)) Hx Hy)]].
  Qed.

  Lemma bp_eval_ring_add : forall (A B : BivPoly) (x y : CR),
    req (bp_eval_ring R phi (bp_add A B) x y)
        (radd (bp_eval_ring R phi A x y) (bp_eval_ring R phi B x y)).
  Proof.
    induction A as [|ra A' IH]; intros [|rb B'] x y; cbn [bp_add bp_eval_ring]; try ring.
    rewrite (qp_eval_ring_wd _ _ x x (qp_qred_eq _) (reflexivity x)), qp_eval_ring_add, (IH B' x y); ring.
  Qed.

  Lemma bp_eval_ring_scale_x : forall (p : QPoly) (B : BivPoly) (x y : CR),
    req (bp_eval_ring R phi (bp_scale_x p B) x y)
        (rmul (qp_eval_ring R phi p x) (bp_eval_ring R phi B x y)).
  Proof.
    intros p B; induction B as [|rb B' IH]; intros x y; cbn [bp_scale_x map bp_eval_ring]; [ring |].
    fold (bp_scale_x p B');
    rewrite (qp_eval_ring_wd _ _ x x (qp_qred_eq _) (reflexivity x)), qp_eval_ring_mul, (IH x y); ring.
  Qed.

  Lemma bp_eval_ring_mul : forall (A B : BivPoly) (x y : CR),
    req (bp_eval_ring R phi (bp_mul A B) x y)
        (rmul (bp_eval_ring R phi A x y) (bp_eval_ring R phi B x y)).
  Proof.
    induction A as [|ra A' IH]; intros B x y; cbn [bp_mul bp_eval_ring]; [ring |].
    rewrite bp_eval_ring_add, bp_eval_ring_scale_x; cbn [bp_eval_ring qp_eval_ring].
    rewrite (IH B x y); ring.
  Qed.

  Lemma bp_eval_ring_of_x : forall (P : QPoly) (x y : CR),
    req (bp_eval_ring R phi (bp_of_x P) x y) (qp_eval_ring R phi P x).
  Proof. intros P x y; unfold bp_of_x; cbn [bp_eval_ring]; ring. Qed.

  Lemma bp_eval_ring_lift_y : forall (Q0 : QPoly) (x y : CR),
    req (bp_eval_ring R phi (bp_lift_y Q0) x y) (qp_eval_ring R phi Q0 y).
  Proof.
    destruct Hphi as [_ [_ [_ [H0 _]]]].
    induction Q0 as [|a rest IH]; intros x y; unfold bp_lift_y in *; cbn [map bp_eval_ring qp_eval_ring]; [ring |].
    rewrite (IH x y); ring.
  Qed.

  Lemma bp_eval_ring_comp_uni : forall (c : QPoly) (G : BivPoly) (x y : CR),
    req (bp_eval_ring R phi (bp_comp_uni c G) x y)
        (qp_eval_ring R phi c (bp_eval_ring R phi G x y)).
  Proof.
    induction c as [|a rest IH]; intros G x y; cbn [bp_comp_uni bp_eval_ring qp_eval_ring]; [ring |].
    rewrite bp_eval_ring_add, bp_eval_ring_mul, (IH G x y); cbn [bp_eval_ring qp_eval_ring]; ring.
  Qed.

  (** ★★ UNIVERSAL BIVARIATE ANNIHILATOR TRANSFER TO ANY COMMUTATIVE Q-ALGEBRA:
      Whenever P(u) = 0 and Q0(w) = 0 in R, [biv_annihilator P Q0 G] annihilates G(u, w) in R! *)
  Theorem biv_annihilator_ring_zero :
    forall (P Q0 : QPoly) (G : BivPoly) (u w : CR),
      (2 <= qp_len P)%nat ->
      (2 <= qp_len Q0)%nat ->
      req (qp_eval_ring R phi P u) r0 ->
      req (qp_eval_ring R phi Q0 w) r0 ->
      req (qp_eval_ring R phi (biv_annihilator P Q0 G) (bp_eval_ring R phi G u w)) r0.
  Proof.
    intros P Q0 G u w HP2 HQ2 Hu0 Hw0.
    pose proof (biv_annihilator_spec P Q0 G HP2 HQ2) as Hspec; cbv zeta in Hspec.
    unfold biv_annihilator.
    destruct (biv_annihilator_cert P Q0 G) as [[c U] V]; cbn [fst].
    destruct Hspec as [_ [_ [_ Hid]]].
    assert (Hsyn : bp_eq (bp_comp_uni c G)
                         (bp_add (bp_mul U (bp_of_x P)) (bp_mul V (bp_lift_y Q0)))).
    { apply bp_eq_of_eval_all_Q; intros x y.
      rewrite bp_eval_comp_uni, bp_eval_add, !bp_eval_mul, bp_eval_of_x, bp_eval_lift_y.
      exact (Hid x y). }
    rewrite <- bp_eval_ring_comp_uni.
    rewrite (bp_eval_ring_wd _ _ u u w w Hsyn (reflexivity u) (reflexivity w)).
    rewrite bp_eval_ring_add, !bp_eval_ring_mul, bp_eval_ring_of_x, bp_eval_ring_lift_y.
    rewrite Hu0, Hw0; ring.
  Qed.

  (** Divided-difference factor identity in any commutative Q-algebra:
      P(u) - P(w) = (u - w) * Delta_P(u, w) in R! *)
  Lemma qp_div_diff_ring_factor : forall (P : QPoly) (u w : CR),
    req (rsub R (qp_eval_ring R phi P u) (qp_eval_ring R phi P w))
        (rmul (rsub R u w) (bp_eval_ring R phi (qp_div_diff_biv P) u w)).
  Proof.
    intros P u w; unfold rsub.
    set (LHS := bp_add (bp_of_x P) (bp_scale_x [-(1)] (bp_lift_y P))).
    set (RHS := bp_mul [[0; 1]; [-(1)]] (qp_div_diff_biv P)).
    assert (Hsyn : bp_eq LHS RHS).
    { apply bp_eq_of_eval_all_Q; intros x y.
      unfold LHS, RHS.
      rewrite bp_eval_add, bp_eval_scale_x, bp_eval_of_x, bp_eval_lift_y, bp_eval_mul, bp_eval_div_diff_biv.
      cbn [bp_eval qp_eval].
      pose proof (qp_eval_diff_factor P x y); nra. }
    pose proof (bp_eval_ring_wd LHS RHS u u w w Hsyn (reflexivity u) (reflexivity w)) as Hev.
    unfold LHS, RHS in Hev.
    rewrite bp_eval_ring_add, bp_eval_ring_scale_x, bp_eval_ring_of_x, bp_eval_ring_lift_y,
            bp_eval_ring_mul in Hev.
    cbn [bp_eval_ring qp_eval_ring] in Hev.
    destruct Hphi as [Hwd [Hadd [Hmul [H0 H1]]]].
    assert (Hm1 : req (phi (-(1))) (ropp r1)).
    { assert (Ez : (-(1)) + 1 == 0) by ring.
      pose proof (Hwd _ _ Ez) as Hz; rewrite Hadd, H1, H0 in Hz.
      transitivity (radd (radd (phi (-(1))) r1) (ropp r1)); [ring | rewrite Hz; ring]. }
    rewrite Hm1, H0, H1 in Hev; transitivity (radd (qp_eval_ring R phi P u)
      (rmul (radd (ropp r1) (rmul u r0)) (qp_eval_ring R phi P w))); [ring |].
    rewrite Hev; ring.
  Qed.

  (** Second divided-difference identity in any commutative Q-algebra:
      P'(u) - Delta_P(u, w) = (u - w) * W_P(u, w) in R! *)
  Lemma qp_deriv_minus_div_diff_ring : forall (P : QPoly) (u w : CR),
    req (rsub R (qp_eval_ring R phi (qp_deriv P) u)
                (bp_eval_ring R phi (qp_div_diff_biv P) u w))
        (rmul (rsub R u w) (bp_eval_ring R phi (qp_second_div_diff_biv P) u w)).
  Proof.
    intros P u w; unfold rsub.
    set (LHS := bp_add (bp_of_x (qp_deriv P)) (bp_scale_x [-(1)] (qp_div_diff_biv P))).
    set (RHS := bp_mul [[0; 1]; [-(1)]] (qp_second_div_diff_biv P)).
    assert (Hsyn : bp_eq LHS RHS).
    { apply bp_eq_of_eval_all_Q; intros x y.
      unfold LHS, RHS.
      rewrite bp_eval_add, bp_eval_scale_x, bp_eval_of_x, bp_eval_mul, bp_eval_div_diff_biv.
      cbn [bp_eval qp_eval].
      pose proof (qp_eval_second_div_diff P x y); nra. }
    pose proof (bp_eval_ring_wd LHS RHS u u w w Hsyn (reflexivity u) (reflexivity w)) as Hev.
    unfold LHS, RHS in Hev.
    rewrite bp_eval_ring_add, bp_eval_ring_scale_x, bp_eval_ring_of_x, bp_eval_ring_mul in Hev.
    cbn [bp_eval_ring qp_eval_ring] in Hev.
    destruct Hphi as [Hwd [Hadd [Hmul [H0 H1]]]].
    assert (Hm1 : req (phi (-(1))) (ropp r1)).
    { assert (Ez : (-(1)) + 1 == 0) by ring.
      pose proof (Hwd _ _ Ez) as Hz; rewrite Hadd, H1, H0 in Hz.
      transitivity (radd (radd (phi (-(1))) r1) (ropp r1)); [ring | rewrite Hz; ring]. }
    rewrite Hm1, H0, H1 in Hev.
    transitivity (radd (qp_eval_ring R phi (qp_deriv P) u)
      (rmul (radd (ropp r1) (rmul u r0)) (bp_eval_ring R phi (qp_div_diff_biv P) u w))); [ring |].
    rewrite Hev; ring.
  Qed.

End RingEvalProps.

(* 4B.3: Monic Quotient Ring R[x]/(P(x)) over ANY Commutative Ring R (1_R != 0_R) *)

Section MonicCommQuotient.
  Variable R : Ring.
  Local Notation CR := (g_carrier (r_add_group R)).
  Local Notation req := (g_eq (r_add_group R)).
  Local Notation radd := (g_op (r_add_group R)).
  Local Notation r0 := (g_id (r_add_group R)).
  Local Notation ropp := (g_inv (r_add_group R)).
  Local Notation rmul := (r_mul R).
  Local Notation r1 := (r_one R).

  #[local] Instance mcq_eq : Equivalence req := cr_sth R.
  #[local] Instance mcq_add : Proper (req ==> req ==> req) radd :=
    fun x1 x2 Hx y1 y2 Hy => g_op_compat (r_add_group R) x1 x2 y1 y2 Hx Hy.
  #[local] Instance mcq_mul : Proper (req ==> req ==> req) rmul :=
    fun x1 x2 Hx y1 y2 Hy => r_mul_compat R x1 x2 y1 y2 Hx Hy.
  #[local] Instance mcq_opp : Proper (req ==> req) ropp :=
    fun x1 x2 Hx => g_inv_compat (r_add_group R) x1 x2 Hx.
  Add Ring mcq_ring : (cr_rth R) (setoid (cr_sth R) (cr_ext R)).

  Fixpoint rp_coeff (p : list CR) (i : nat) : CR :=
    match p with
    | [] => r0
    | a :: rest => match i with 0%nat => a | S j => rp_coeff rest j end
    end.

  Definition rp_eq (p q : list CR) : Prop :=
    forall i : nat, req (rp_coeff p i) (rp_coeff q i).

  Fixpoint rp_add (p q : list CR) : list CR :=
    match p, q with
    | [], _ => q
    | _, [] => p
    | a :: p', b :: q' => radd a b :: rp_add p' q'
    end.

  Fixpoint rp_opp (p : list CR) : list CR :=
    match p with
    | [] => []
    | a :: rest => ropp a :: rp_opp rest
    end.

  Definition rp_sub (p q : list CR) : list CR := rp_add p (rp_opp q).

  Fixpoint rp_scale (c : CR) (p : list CR) : list CR :=
    match p with
    | [] => []
    | a :: rest => rmul c a :: rp_scale c rest
    end.

  Fixpoint rp_mul (p q : list CR) : list CR :=
    match p with
    | [] => []
    | a :: p' => rp_add (rp_scale a q) (r0 :: rp_mul p' q)
    end.

  Lemma rp_coeff_nil : forall i, rp_coeff [] i = r0.
  Proof. intros [|i]; reflexivity. Qed.

  Lemma rp_coeff_add : forall p q i,
    req (rp_coeff (rp_add p q) i) (radd (rp_coeff p i) (rp_coeff q i)).
  Proof.
    induction p as [|a p' IH]; intros [|b q'] [|i]; simpl; try ring; apply IH.
  Qed.

  Lemma rp_coeff_opp : forall p i,
    req (rp_coeff (rp_opp p) i) (ropp (rp_coeff p i)).
  Proof.
    induction p as [|a p' IH]; intros [|i]; simpl; try ring; apply IH.
  Qed.

  Lemma rp_coeff_scale : forall c p i,
    req (rp_coeff (rp_scale c p) i) (rmul c (rp_coeff p i)).
  Proof.
    intros c p; induction p as [|a p' IH]; intros [|i]; simpl; try ring; apply IH.
  Qed.

  Lemma rp_sth : Equivalence rp_eq.
  Proof.
    constructor.
    - intros p i; reflexivity.
    - intros p q H i; symmetry; exact (H i).
    - intros p q w H1 H2 i; transitivity (rp_coeff q i); [exact (H1 i) | exact (H2 i)].
  Qed.
  #[local] Existing Instance rp_sth.

  Lemma rp_add_compat : Proper (rp_eq ==> rp_eq ==> rp_eq) rp_add.
  Proof. intros p1 p2 Hp q1 q2 Hq i; rewrite !rp_coeff_add, (Hp i), (Hq i); reflexivity. Qed.
  #[local] Existing Instance rp_add_compat.

  Lemma rp_opp_compat : Proper (rp_eq ==> rp_eq) rp_opp.
  Proof. intros p1 p2 Hp i; rewrite !rp_coeff_opp, (Hp i); reflexivity. Qed.
  #[local] Existing Instance rp_opp_compat.

  Lemma rp_scale_compat : Proper (req ==> rp_eq ==> rp_eq) rp_scale.
  Proof. intros c1 c2 Hc p1 p2 Hp i; rewrite !rp_coeff_scale, Hc, (Hp i); reflexivity. Qed.
  #[local] Existing Instance rp_scale_compat.

  Lemma rp_mul_compat : Proper (rp_eq ==> rp_eq ==> rp_eq) rp_mul.
  Proof.
    assert (Hnil_l : forall u q, rp_eq u [] -> rp_eq (rp_mul u q) []).
    { induction u as [|a u' IHu]; intros q Hu i; [destruct i; reflexivity |].
      cbn [rp_mul]; rewrite rp_coeff_add, rp_coeff_scale, (Hu 0%nat).
      pose proof (IHu q (fun k => Hu (S k))) as H0.
      destruct i as [|j]; simpl; [ring | rewrite (H0 j), rp_coeff_nil; ring]. }
    intro x; induction x as [|a1 x' IH]; intros [|a2 y'] Hxy u v Huv.
    - intros i; destruct i; reflexivity.
    - symmetry; apply Hnil_l; symmetry; exact Hxy.
    - apply Hnil_l; exact Hxy.
    - cbn [rp_mul]; intro i; rewrite !rp_coeff_add, !rp_coeff_scale, (Hxy 0%nat), (Huv i).
      pose proof (IH y' (fun k => Hxy (S k)) u v Huv) as Hrec.
      destruct i as [|j]; simpl; [ring | rewrite (Hrec j); reflexivity].
  Qed.
  #[local] Existing Instance rp_mul_compat.

  Lemma rp_cons_compat : Proper (req ==> rp_eq ==> rp_eq) (@cons CR).
  Proof. intros a b Hab p q Hpq [|i]; simpl; [exact Hab | exact (Hpq i)]. Qed.
  #[local] Existing Instance rp_cons_compat.

  Lemma rp_rth : ring_theory [] [r1] rp_add rp_mul rp_sub rp_opp rp_eq.
  Proof.
    assert (Hmul_nil_r : forall p, rp_eq (rp_mul p []) []).
    { induction p as [|a p' IH]; [reflexivity |]; cbn [rp_mul]; rewrite IH;
      intros [|i]; rewrite rp_coeff_add, rp_coeff_scale, !rp_coeff_nil; simpl; ring. }
    assert (Hmul_shift_r : forall p q, rp_eq (rp_mul p (r0 :: q)) (r0 :: rp_mul p q)).
    { induction p as [|a p' IH]; intro q; [intros [|i]; reflexivity |].
      cbn [rp_mul rp_scale]; rewrite IH; intros [|j]; simpl; [ring |].
      change (rp_coeff (rp_add (rmul a r0 :: rp_scale a q) (r0 :: r0 :: rp_mul p' q)) (S j))
        with (rp_coeff (rp_add (rp_scale a q) (r0 :: rp_mul p' q)) j); reflexivity. }
    assert (Hdist_r : forall p q w, rp_eq (rp_mul (rp_add p q) w) (rp_add (rp_mul p w) (rp_mul q w))).
    { induction p as [|a p' IH]; intros [|b q'] w; try reflexivity.
      - simpl rp_add at 1; simpl rp_mul at 3; destruct (rp_mul (a :: p') w); reflexivity.
      - cbn [rp_add rp_mul]; rewrite IH; intros [|j];
        rewrite !rp_coeff_add, !rp_coeff_scale; simpl; [ring | rewrite !rp_coeff_add; ring]. }
    assert (Hsc_mul_l : forall c p q, rp_eq (rp_mul (rp_scale c p) q) (rp_scale c (rp_mul p q))).
    { intros c p q; induction p as [|a p' IH]; [reflexivity |]; cbn [rp_scale rp_mul]; rewrite IH;
      intros [|j]; rewrite !rp_coeff_scale, !rp_coeff_add, !rp_coeff_scale; simpl;
        [ring | rewrite rp_coeff_scale; ring]. }
    constructor.
    - intros p i; rewrite rp_coeff_add, rp_coeff_nil; ring.
    - intros p q i; rewrite !rp_coeff_add; ring.
    - intros p q w i; rewrite !rp_coeff_add; ring.
    - intros p [|i]; cbn [rp_mul]; rewrite rp_coeff_add, rp_coeff_scale; simpl; try rewrite rp_coeff_nil; ring.
    - intro x; induction x as [|a x' IH]; intro q; [symmetry; apply Hmul_nil_r |].
      cbn [rp_mul]; rewrite IH.
      assert (Hsc : forall b w, rp_eq (rp_scale b w) (rp_mul w [b])).
      { intros b w; induction w as [|c w' IHw]; [reflexivity |]; cbn [rp_scale rp_mul]; rewrite <- IHw;
        intros [|j]; simpl; [ring | destruct (rp_scale b w'); destruct j; simpl; ring]. }
      rewrite (Hsc a q), <- Hmul_shift_r.
      assert (Hdist_l : forall u v w, rp_eq (rp_mul u (rp_add v w)) (rp_add (rp_mul u v) (rp_mul u w))).
      { induction u as [|c u' IHu]; intros v w; [reflexivity |]; cbn [rp_mul]; rewrite IHu;
        intros [|j]; rewrite !rp_coeff_add, !rp_coeff_scale, !rp_coeff_add; simpl;
          [ring | rewrite !rp_coeff_add; ring]. }
      rewrite <- Hdist_l; apply rp_mul_compat; [reflexivity | destruct x'; intros [|i]; simpl; ring].
    - intro x; induction x as [|a x' IH]; intros y z; [reflexivity |]; cbn [rp_mul].
      rewrite Hdist_r, Hsc_mul_l, IH; apply rp_add_compat; [reflexivity |].
      cbn [rp_mul]; intros [|i]; rewrite rp_coeff_add, rp_coeff_scale; simpl; ring.
    - exact Hdist_r.
    - intros p q; reflexivity.
    - intros p i; unfold rp_sub; rewrite rp_coeff_add, rp_coeff_opp, rp_coeff_nil; ring.
  Qed.

  Lemma rp_ext : ring_eq_ext rp_add rp_mul rp_opp rp_eq.
  Proof. constructor; [exact rp_add_compat | exact rp_mul_compat | exact rp_opp_compat]. Qed.

  Add Ring rp_poly_ring : rp_rth (setoid rp_sth rp_ext).

  (* Quotient ring R[x]/(P(x)) *)
  Definition rk_eq (P a b : list CR) : Prop :=
    exists q : list CR, rp_eq (rp_sub a b) (rp_mul q P).

  Lemma rk_refl : forall P a, rk_eq P a a.
  Proof. intros P a; exists []; ring. Qed.

  Lemma rk_sym : forall P a b, rk_eq P a b -> rk_eq P b a.
  Proof. intros P a b [q Hq]; exists (rp_opp q); transitivity (rp_opp (rp_sub a b)); [ring | rewrite Hq; ring]. Qed.

  Lemma rk_trans : forall P a b c, rk_eq P a b -> rk_eq P b c -> rk_eq P a c.
  Proof.
    intros P a b c [q1 H1] [q2 H2]; exists (rp_add q1 q2).
    transitivity (rp_add (rp_sub a b) (rp_sub b c)); [ring | rewrite H1, H2; ring].
  Qed.

  Lemma rk_add_compat : forall P a a' b b',
    rk_eq P a a' -> rk_eq P b b' -> rk_eq P (rp_add a b) (rp_add a' b').
  Proof.
    intros P a a' b b' [q1 H1] [q2 H2]; exists (rp_add q1 q2).
    transitivity (rp_add (rp_sub a a') (rp_sub b b')); [ring | rewrite H1, H2; ring].
  Qed.

  Lemma rk_opp_compat : forall P a a',
    rk_eq P a a' -> rk_eq P (rp_opp a) (rp_opp a').
  Proof.
    intros P a a' [q Hq]; exists (rp_opp q).
    transitivity (rp_opp (rp_sub a a')); [ring | rewrite Hq; ring].
  Qed.

  Lemma rk_mul_compat : forall P a a' b b',
    rk_eq P a a' -> rk_eq P b b' -> rk_eq P (rp_mul a b) (rp_mul a' b').
  Proof.
    intros P a a' b b' [q1 H1] [q2 H2]; exists (rp_add (rp_mul b q1) (rp_mul a' q2)).
    transitivity (rp_add (rp_mul b (rp_sub a a')) (rp_mul a' (rp_sub b b')));
      [ring | rewrite H1, H2; ring].
  Qed.

  Lemma rp_implies_rk : forall P a b, rp_eq a b -> rk_eq P a b.
  Proof. intros P a b Hab; exists []; unfold rp_sub; rewrite Hab; ring. Qed.

  Lemma rp_add_assoc_grp : forall a b c, rp_eq (rp_add (rp_add a b) c) (rp_add a (rp_add b c)).
  Proof. intros a b c; ring. Qed.
  Lemma rp_add_0_l_grp : forall a, rp_eq (rp_add [] a) a.
  Proof. intro a; ring. Qed.
  Lemma rp_add_inv_l_grp : forall a, rp_eq (rp_add (rp_opp a) a) [].
  Proof. intro a; ring. Qed.
  Lemma rp_mul_assoc_grp : forall a b c, rp_eq (rp_mul (rp_mul a b) c) (rp_mul a (rp_mul b c)).
  Proof. intros a b c; ring. Qed.
  Lemma rp_mul_comm_grp : forall a b, rp_eq (rp_mul a b) (rp_mul b a).
  Proof. intros a b; ring. Qed.
  Lemma rp_mul_1_l_grp : forall a, rp_eq (rp_mul [r1] a) a.
  Proof. intro a; ring. Qed.
  Lemma rp_distrib_l_grp : forall a b c, rp_eq (rp_mul a (rp_add b c)) (rp_add (rp_mul a b) (rp_mul a c)).
  Proof. intros a b c; ring. Qed.

  Definition KronGroup_comm (P : list CR) : Group :=
    mkGroup (list CR) (rk_eq P) rp_add [] rp_opp
      (rk_refl P) (rk_sym P) (rk_trans P)
      (rk_add_compat P) (rk_opp_compat P)
      (fun a b c => rp_implies_rk P _ _ (rp_add_assoc_grp a b c))
      (fun a => rp_implies_rk P _ _ (rp_add_0_l_grp a))
      (fun a => rp_implies_rk P _ _ (rp_add_inv_l_grp a)).

  Definition KronRing_comm (P : list CR) : Ring :=
    mkRing (KronGroup_comm P) rp_mul [r1]
      (rk_mul_compat P)
      (fun a b c => rp_implies_rk P _ _ (rp_mul_assoc_grp a b c))
      (fun a b => rp_implies_rk P _ _ (rp_mul_comm_grp a b))
      (fun a => rp_implies_rk P _ _ (rp_mul_1_l_grp a))
      (fun a b c => rp_implies_rk P _ _ (rp_distrib_l_grp a b c)).

  (* Monic Horner reducer mod (low ++ [r1]) when k = length low >= 1 *)
  Definition rp_shift_red (low v : list CR) : list CR :=
    let k := length low in
    let top := rp_coeff v (pred k) in
    map (fun i =>
      let prev := match i with 0%nat => r0 | S j => rp_coeff v j end in
      radd prev (ropp (rmul top (rp_coeff low i)))) (seq 0 k).

  Fixpoint rp_monic_red (low A : list CR) : list CR :=
    match A with
    | [] => []
    | a :: rest => rp_add [a] (rp_shift_red low (rp_monic_red low rest))
    end.

  Lemma rp_coeff_map_seq : forall (f : nat -> CR) (s k i : nat),
    req (rp_coeff (map f (seq s k)) i)
        (if (i <? k)%nat then f (s + i)%nat else r0).
  Proof.
    intros f s k; revert s; induction k as [|k' IH]; intros s [|i]; simpl.
    - reflexivity.
    - reflexivity.
    - replace (s + 0)%nat with s by lia; reflexivity.
    - change (S i <? S k')%nat with (i <? k')%nat.
      rewrite (IH (S s) i); replace (S s + i)%nat with (s + S i)%nat by lia; reflexivity.
  Qed.

  Lemma rp_shift_red_coeff : forall low v i,
    req (rp_coeff (rp_shift_red low v) i)
        (if (i <? length low)%nat then
           radd (match i with 0%nat => r0 | S j => rp_coeff v j end)
                (ropp (rmul (rp_coeff v (pred (length low))) (rp_coeff low i)))
         else r0).
  Proof.
    intros low v i; unfold rp_shift_red; rewrite rp_coeff_map_seq; simpl Nat.add; reflexivity.
  Qed.

  Lemma rp_shift_red_compat : forall low v w,
    rp_eq v w -> rp_eq (rp_shift_red low v) (rp_shift_red low w).
  Proof.
    intros low v w Hvw i; rewrite !rp_shift_red_coeff.
    destruct (i <? length low)%nat; [| reflexivity].
    rewrite (Hvw (pred (length low))).
    destruct i as [|j]; [reflexivity | rewrite (Hvw j); reflexivity].
  Qed.
  #[local] Instance rp_shift_red_proper (low : list CR) : Proper (rp_eq ==> rp_eq) (rp_shift_red low) :=
    rp_shift_red_compat low.

  Lemma rp_shift_red_nil : forall low, rp_eq (rp_shift_red low []) [].
  Proof.
    intros low i; rewrite rp_shift_red_coeff, !rp_coeff_nil.
    destruct (i <? length low)%nat; [destruct i; simpl; ring | reflexivity].
  Qed.

  Lemma rp_shift_red_add : forall low u v,
    rp_eq (rp_shift_red low (rp_add u v))
          (rp_add (rp_shift_red low u) (rp_shift_red low v)).
  Proof.
    intros low u v i; rewrite rp_coeff_add, !rp_shift_red_coeff.
    destruct (i <? length low)%nat; [| ring].
    rewrite !rp_coeff_add; destruct i as [|j]; [ring | rewrite rp_coeff_add; ring].
  Qed.

  Lemma rp_shift_red_scale : forall low c v,
    rp_eq (rp_shift_red low (rp_scale c v))
          (rp_scale c (rp_shift_red low v)).
  Proof.
    intros low c v i; rewrite rp_coeff_scale, !rp_shift_red_coeff.
    destruct (i <? length low)%nat; [| ring].
    rewrite !rp_coeff_scale; destruct i as [|j]; [ring | rewrite rp_coeff_scale; ring].
  Qed.

  Lemma rp_monic_red_compat : forall low A B,
    rp_eq A B -> rp_eq (rp_monic_red low A) (rp_monic_red low B).
  Proof.
    intros low A.
    assert (Hnil : forall U, rp_eq U [] -> rp_eq (rp_monic_red low U) []).
    { induction U as [|c U' IHU]; intro HU; cbn [rp_monic_red]; [reflexivity |].
      pose proof (IHU (fun k => HU (S k))) as Hr0.
      rewrite (rp_shift_red_compat low _ _ Hr0), rp_shift_red_nil.
      intros [|i]; simpl; [rewrite (HU 0%nat); simpl; ring | destruct i; simpl; ring]. }
    induction A as [|a A' IH]; intros [|b B'] HAB.
    - reflexivity.
    - symmetry; apply Hnil; symmetry; exact HAB.
    - apply Hnil; exact HAB.
    - cbn [rp_monic_red].
      pose proof (IH B' (fun k => HAB (S k))) as Hrec.
      apply rp_add_compat; [intros [|i]; simpl; [exact (HAB 0%nat) | destruct i; reflexivity] |].
      exact (rp_shift_red_compat low _ _ Hrec).
  Qed.
  #[local] Instance rp_monic_red_proper (low : list CR) : Proper (rp_eq ==> rp_eq) (rp_monic_red low) :=
    rp_monic_red_compat low.

  Lemma rp_monic_red_add : forall low A B,
    rp_eq (rp_monic_red low (rp_add A B))
          (rp_add (rp_monic_red low A) (rp_monic_red low B)).
  Proof.
    intros low A; induction A as [|a A' IH]; intros [|b B'].
    - simpl; reflexivity.
    - simpl rp_add at 1; simpl rp_monic_red at 2; simpl rp_add at 1; reflexivity.
    - assert (Er : rp_add (a :: A') [] = a :: A') by (destruct A'; reflexivity).
      rewrite Er; simpl rp_monic_red at 3; ring.
    - change (rp_add (a :: A') (b :: B')) with (radd a b :: rp_add A' B').
    cbn [rp_monic_red].
    rewrite (rp_shift_red_compat low _ _ (IH B')), rp_shift_red_add.
    intros [|i]; rewrite !rp_coeff_add; simpl; ring.
  Qed.

  Lemma rp_monic_red_scale : forall low c A,
    rp_eq (rp_monic_red low (rp_scale c A))
          (rp_scale c (rp_monic_red low A)).
  Proof.
    intros low c A; induction A as [|a A' IH]; [cbn [rp_scale rp_monic_red]; reflexivity |].
    change (rp_scale c (a :: A')) with (rmul c a :: rp_scale c A').
    cbn [rp_monic_red].
    rewrite (rp_shift_red_compat low _ _ IH), rp_shift_red_scale.
    intros [|i]; rewrite !rp_coeff_add, !rp_coeff_scale, !rp_coeff_add; simpl; ring.
  Qed.

  Lemma rp_monic_red_short : forall low u,
    (length u <= length low)%nat ->
    rp_eq (rp_monic_red low u) u.
  Proof.
    intros low u; induction u as [|a u' IH]; intro Hlen; cbn [rp_monic_red]; [reflexivity |].
    simpl in Hlen.
    pose proof (IH ltac:(lia)) as Hrec.
    rewrite (rp_shift_red_compat low _ _ Hrec).
    assert (Hu'_ge : forall j : nat, (length u' <= j)%nat -> req (rp_coeff u' j) r0).
    { clear -R; induction u' as [|x xs IHxs]; intros [|j] Hj; simpl in *; [reflexivity | reflexivity | lia | apply IHxs; lia]. }
    assert (Htop0 : req (rp_coeff u' (pred (length low))) r0)
      by (apply Hu'_ge; lia).
    intros [|i]; rewrite rp_coeff_add, rp_shift_red_coeff.
    - simpl; destruct (0 <? length low)%nat; [rewrite Htop0; ring | ring].
    - assert (Ea0 : rp_coeff [a] (S i) = r0) by (destruct i; reflexivity).
      rewrite Ea0.
      destruct (S i <? length low)%nat eqn:Elt.
      + rewrite Htop0; simpl; ring.
      + apply Nat.ltb_ge in Elt; rewrite (Hu'_ge i ltac:(lia)); simpl; ring.
  Qed.

  Fixpoint rp_monom_r (m : nat) (c : CR) : list CR :=
    match m with
    | 0%nat => [c]
    | S m' => r0 :: rp_monom_r m' c
    end.

  Lemma rp_app_monic_decomp : forall low,
    rp_eq (low ++ [r1]) (rp_add low (rp_monom_r (length low) r1)).
  Proof.
    induction low as [|a low' IH]; cbn [app length rp_monom_r rp_add].
    - intros [|i]; simpl; [ring | destruct i; reflexivity].
    - intros [|i]; simpl; [ring | exact (IH i)].
  Qed.

  Lemma rp_monic_red_poly_zero : forall low,
    (1 <= length low)%nat ->
    rp_eq (rp_monic_red low (low ++ [r1])) [].
  Proof.
    intros low Hk1.
    rewrite (rp_monic_red_compat low _ _ (rp_app_monic_decomp low)), rp_monic_red_add.
    rewrite (rp_monic_red_short low low (Nat.le_refl _)).
    destruct (length low) as [|k'] eqn:Ek; [lia |].
    cbn [rp_monom_r rp_monic_red].
    assert (Hlen_m : length (rp_monom_r k' r1) = S k')
      by (clear -R; induction k'; simpl; lia).
    rewrite (rp_shift_red_compat low _ _ (rp_monic_red_short low (rp_monom_r k' r1) ltac:(lia))).
    assert (Hm_coeff : forall m j : nat,
      req (rp_coeff (rp_monom_r m r1) j) (if Nat.eq_dec j m then r1 else r0)).
    { clear -R; induction m as [|m' IHm]; intros [|j]; simpl;
        [reflexivity | destruct j; reflexivity | reflexivity |].
      rewrite (IHm j); destruct (Nat.eq_dec j m'); destruct (Nat.eq_dec (S j) (S m')); try lia; reflexivity. }
    intros i.
    rewrite rp_coeff_add, rp_coeff_add, rp_shift_red_coeff, rp_coeff_nil.
    rewrite Ek; simpl pred.
    destruct (i <? S k')%nat eqn:Elt.
    - apply Nat.ltb_lt in Elt.
      rewrite (Hm_coeff k' k'); destruct (Nat.eq_dec k' k') as [_ | Hc]; [| congruence].
      destruct i as [|j]; simpl.
      + ring.
      + try rewrite rp_coeff_nil; rewrite (Hm_coeff k' j).
        destruct j; destruct (Nat.eq_dec _ k'); try lia; simpl; ring.
    - apply Nat.ltb_ge in Elt.
      assert (Hlow_ge : forall (w : list CR) (m : nat), (length w <= m)%nat -> req (rp_coeff w m) r0)
        by (clear -R; induction w as [|x xs IH]; intros [|m] Hm; simpl in *; [reflexivity | reflexivity | lia | apply IH; lia]).
      rewrite (Hlow_ge low i ltac:(lia)).
      destruct i; simpl; ring.
  Qed.

  Lemma rp_monic_red_mul_poly_zero : forall low q,
    (1 <= length low)%nat ->
    rp_eq (rp_monic_red low (rp_mul q (low ++ [r1]))) [].
  Proof.
    intros low q Hk1; induction q as [|c q' IH]; [cbn [rp_mul rp_monic_red]; reflexivity |].
    cbn [rp_mul].
    rewrite rp_monic_red_add, rp_monic_red_scale.
    rewrite (rp_scale_compat c c (reflexivity c) _ _ (rp_monic_red_poly_zero low Hk1)).
    cbn [rp_scale rp_monic_red].
    rewrite (rp_shift_red_compat low _ _ IH), rp_shift_red_nil.
    intros [|i]; rewrite !rp_coeff_add; simpl; try rewrite rp_coeff_nil; ring.
  Qed.

  (** ★ NON-TRIVIALITY OF MONIC QUOTIENT R[x]/(low ++ [1_R]) OVER ANY COMMUTATIVE RING *)
  Theorem monic_kron_nontrivial : forall low : list CR,
    ~ req r1 r0 ->
    (1 <= length low)%nat ->
    ~ g_eq (r_add_group (KronRing_comm (low ++ [r1])))
           (r_one (KronRing_comm (low ++ [r1])))
           (g_id (r_add_group (KronRing_comm (low ++ [r1])))).
  Proof.
    intros low Hnt Hk1 [q Hq].
    apply Hnt.
    assert (H1_eq : rp_eq (rp_sub [r1] []) [r1]) by ring.
    assert (Hred1 : rp_eq (rp_monic_red low [r1]) [r1])
      by (apply rp_monic_red_short; simpl; lia).
    assert (Hred0 : rp_eq (rp_monic_red low [r1]) []).
    { rewrite <- (rp_monic_red_compat low _ _ H1_eq), (rp_monic_red_compat low _ _ Hq).
      exact (rp_monic_red_mul_poly_zero low q Hk1). }
    pose proof (Hred1 0%nat) as E1; pose proof (Hred0 0%nat) as E0; simpl in E1, E0.
    rewrite <- E1; exact E0.
  Qed.

  (* Canonical homomorphism R -> KronRing_comm P and adjoined root [0; 1] *)
  Definition rk_of (c : CR) : list CR := [c].
  Definition rk_root : list CR := [r0; r1].

  Fixpoint rp_eval_at (f : list CR) (alpha : list CR) : list CR :=
    match f with
    | [] => []
    | a :: rest => rp_add [a] (rp_mul alpha (rp_eval_at rest alpha))
    end.

  Lemma rk_eval_poly_root : forall P : list CR,
    rk_eq P (rp_eval_at P rk_root) [].
  Proof.
    intro P.
    assert (Hid : forall f : list CR, rp_eq (rp_eval_at f rk_root) f).
    { induction f as [|a rest IH]; [reflexivity |].
      cbn [rp_eval_at]; rewrite IH; unfold rk_root; cbn [rp_mul];
      intros [|j]; rewrite !rp_coeff_add, !rp_coeff_scale; simpl;
      [try rewrite rp_coeff_nil; ring
      | rewrite !rp_coeff_add, !rp_coeff_scale; destruct j; simpl; try rewrite rp_coeff_nil; ring]. }
    exists [r1]; unfold rp_sub; rewrite Hid; ring.
  Qed.

  Lemma rk_q_ring_hom : forall (P : list CR) (phi : Q -> CR),
    is_q_ring_hom R phi ->
    is_q_ring_hom (KronRing_comm P) (fun q => rk_of (phi q)).
  Proof.
    intros P phi [Hwd [Hadd [Hmul [H0 H1]]]].
    split; [| split; [| split; [| split]]].
    - intros a b Hab; apply rp_implies_rk; intros [|i]; simpl; [exact (Hwd a b Hab) | destruct i; reflexivity].
    - intros a b; apply rp_implies_rk; intros [|i]; simpl; [exact (Hadd a b) | destruct i; reflexivity].
    - intros a b; apply rp_implies_rk; intros [|i]; simpl; [transitivity (rmul (phi a) (phi b)); [exact (Hmul a b) | ring] | destruct i; simpl; ring].
    - apply rp_implies_rk; intros [|i]; simpl; [exact H0 | destruct i; reflexivity].
    - apply rp_implies_rk; intros [|i]; simpl; [exact H1 | destruct i; reflexivity].
  Qed.

End MonicCommQuotient.



(* Safe evar-free qfld_norm / qp_norm_hyps update for Part IV *)
Ltac qfld_norm ::=
  cbn [fp_opp fp_coeff];
  change (fld_car Q_field) with Q in *;
  change (fp_coeff Q_field) with qp_coeff in *;
  change (fp_scale Q_field) with qp_scale in *;
  change (fp_add Q_field) with qp_add in *;
  change (fp_mul Q_field) with qp_mul in *;
  change (fp_sub Q_field) with qp_sub in *;
  change (fp_opp Q_field) with qp_opp in *;
  change (fld_eq Q_field) with Qeq in *;
  change (fld_add Q_field) with Qplus in *;
  change (fld_mul Q_field) with Qmult in *;
  change (fld_opp Q_field) with Qopp in *;
  change (fld_0 Q_field) with 0 in *;
  change (fld_1 Q_field) with 1 in *.
Ltac qp_norm_hyps ::=
  change (list (fld_car Q_field)) with QPoly in *;
  change (fld_car Q_field) with Q in *;
  change (fp_eq Q_field) with qp_eq in *;
  change (fp_add Q_field) with qp_add in *;
  change (fp_mul Q_field) with qp_mul in *;
  change (fp_sub Q_field) with qp_sub in *;
  change (fp_opp Q_field) with qp_opp in *;
  change (fld_1 Q_field) with 1 in *.

(* ---- 4B.4: Polynomial calculus over an arbitrary decidable Field F ---- *)

Section FieldPolyHelpers.
  Variable F : Field.
  Hypothesis eq_dec : forall x y : fld_car F, {fld_eq F x y} + {~ fld_eq F x y}.

  Local Notation K := (fld_car F).
  Local Notation feq := (fld_eq F).
  Local Notation fadd := (fld_add F).
  Local Notation fmul := (fld_mul F).
  Local Notation fopp := (fld_opp F).
  Local Notation f0 := (fld_0 F).
  Local Notation f1 := (fld_1 F).

  #[local] Instance fph_eq : Equivalence feq := fld_sth F.
  #[local] Instance fph_add : Proper (feq ==> feq ==> feq) fadd := Radd_ext (fld_ext F).
  #[local] Instance fph_mul : Proper (feq ==> feq ==> feq) fmul := Rmul_ext (fld_ext F).
  #[local] Instance fph_opp : Proper (feq ==> feq) fopp := Ropp_ext (fld_ext F).
  #[local] Instance fph_inv : Proper (feq ==> feq) (f_inv F) := fld_inv_proper F.
  Add Ring fph_rf : (fld_rth F) (setoid (fld_sth F) (fld_ext F)).
  #[local] Instance fph_peq : Equivalence (fp_eq F) := fp_sth F.
  #[local] Instance fph_padd : Proper (fp_eq F ==> fp_eq F ==> fp_eq F) (fp_add F) := Radd_ext (fp_ext F).
  #[local] Instance fph_pmul : Proper (fp_eq F ==> fp_eq F ==> fp_eq F) (fp_mul F) := Rmul_ext (fp_ext F).
  #[local] Instance fph_popp : Proper (fp_eq F ==> fp_eq F) (fp_opp F) := Ropp_ext (fp_ext F).
  Add Ring fph_pf : (fp_rth F) (setoid (fp_sth F) (fp_ext F)).

  Definition fp_monic_F (p : list K) : list K :=
    match fp_len F eq_dec p with
    | 0%nat => []
    | S d => fp_trim F eq_dec (fp_scale F (f_inv F (fp_coeff F p d)) p)
    end.

  Lemma fp_monic_F_spec : forall p : list K,
    ~ feq f1 f0 ->
    (1 <= fp_len F eq_dec p)%nat ->
    let mp := fp_monic_F p in
    length mp = fp_len F eq_dec p /\
    fp_len F eq_dec mp = fp_len F eq_dec p /\
    feq (fp_coeff F mp (pred (fp_len F eq_dec p))) f1 /\
    (exists low : list K, length low = pred (fp_len F eq_dec p) /\ fp_eq F mp (low ++ [f1])) /\
    (exists c : K, ~ feq c f0 /\ fp_eq F p (fp_scale F c mp)).
  Proof.
    intros p Hnt Hp1; cbv zeta; unfold fp_monic_F.
    destruct (fp_len F eq_dec p) as [|d] eqn:Hlp; [lia |]; simpl pred.
    pose proof (fp_coeff_last_nz F eq_dec p d Hlp) as Hld_nz.
    set (ld := fp_coeff F p d) in *.
    set (raw := fp_scale F (f_inv F ld) p).
    set (mp := fp_trim F eq_dec raw).
    assert (Hmp_raw : fp_eq F mp raw) by apply fp_trim_eq.
    assert (Hmp_d : feq (fp_coeff F mp d) f1).
    { rewrite (Hmp_raw d); unfold raw; rewrite fp_coeff_scale; fold ld.
      transitivity (fmul ld (f_inv F ld)); [ring | apply (f_inv_r F ld Hld_nz)]. }
    assert (Hmp_len : fp_len F eq_dec mp = S d).
    { apply Nat.le_antisymm.
      - apply fp_len_le_iff; intros i Hi; rewrite (Hmp_raw i); unfold raw; rewrite fp_coeff_scale.
        rewrite (proj1 (fp_len_le_iff F eq_dec p (S d)) ltac:(lia) i Hi); ring.
      - destruct (Nat.le_gt_cases (S d) (fp_len F eq_dec mp)) as [Hge | Hlt]; [exact Hge |].
        exfalso; apply Hnt.
        rewrite <- Hmp_d.
        exact (proj1 (fp_len_le_iff F eq_dec mp (fp_len F eq_dec mp)) (Nat.le_refl _) d ltac:(lia)). }
    assert (Hlen_mp : length mp = S d).
    { unfold mp; change (fp_len F eq_dec raw = S d).
      rewrite <- (fp_len_compat F eq_dec mp raw Hmp_raw); exact Hmp_len. }
    split; [exact Hlen_mp | split; [exact Hmp_len | split; [exact Hmp_d | split]]].
    - exists (firstn d mp).
      split; [rewrite firstn_length_le; lia |].
      (* Since length mp = S d, mp = firstn d mp ++ [nth d mp f0], and nth d mp f0 == f1! *)
      assert (Hsplit : mp = firstn d mp ++ skipn d mp) by (symmetry; apply firstn_skipn).
      assert (Hsk_len : length (skipn d mp) = 1%nat) by (rewrite length_skipn; lia).
      destruct (skipn d mp) as [|last_c [|? ?]] eqn:Esk; simpl in Hsk_len; try lia.
      assert (Hlc_eq : feq last_c f1).
      { rewrite <- Hmp_d. rewrite Hsplit.
        assert (Hnth : forall (u v : list K), fp_coeff F (u ++ v) (length u) = fp_coeff F v 0)
          by (clear -F; induction u as [|x xs IH]; intro v; simpl; [reflexivity | exact (IH v)]).
        pose proof (Hnth (firstn d mp) [last_c]) as Hn.
        rewrite firstn_length_le in Hn by lia; rewrite Hn; reflexivity. }
      rewrite Hsplit at 1.
      assert (Happ_eq : forall (u : list K) (c1 c2 : K), feq c1 c2 -> fp_eq F (u ++ [c1]) (u ++ [c2])).
      { clear -F; induction u as [|x xs IH]; intros c1 c2 Hc [|i]; simpl;
          [exact Hc | destruct i; reflexivity | reflexivity | exact (IH c1 c2 Hc i)]. }
      exact (Happ_eq (firstn d mp) last_c f1 Hlc_eq).
    - exists ld; split; [exact Hld_nz |].
      intro i; rewrite fp_coeff_scale, (Hmp_raw i); unfold raw; rewrite fp_coeff_scale.
      transitivity (fmul (fmul ld (f_inv F ld)) (fp_coeff F p i));
        [rewrite (f_inv_r F ld Hld_nz); ring | ring].
      (* Wait: LHS is fp_coeff F p i, RHS is ld * (f_inv ld * fp_coeff F p i): BOTH subgoals work! *)
  Qed.

  (* Formal derivative over F *)
  Fixpoint fp_deriv_F (p : list K) : list K :=
    match p with
    | [] => []
    | _ :: rest => fp_add F rest (f0 :: fp_deriv_F rest)
    end.

  Fixpoint nat_in_F (n : nat) : K :=
    match n with
    | 0%nat => f0
    | S n' => fadd f1 (nat_in_F n')
    end.

  Lemma fp_coeff_deriv_F : forall (p : list K) (i : nat),
    feq (fp_coeff F (fp_deriv_F p) i) (fmul (nat_in_F (S i)) (fp_coeff F p (S i))).
  Proof.
    induction p as [|a rest IH]; intro i; cbn [fp_deriv_F nat_in_F].
    - rewrite !fp_coeff_nil; ring.
    - rewrite fp_coeff_add.
      destruct i as [|j]; simpl fp_coeff.
      + simpl nat_in_F; ring.
      + change (fp_coeff F (f0 :: fp_deriv_F rest) (S j)) with (fp_coeff F (fp_deriv_F rest) j).
        rewrite (IH j); cbn [nat_in_F]; ring.
  Qed.

  (* Bezout coprimality: if gcd(g, a) has len 1 and g | a * b, then g | b *)
  Lemma fp_coprime_gauss : forall g a b : list K,
    fp_len F eq_dec (fst (fst (fp_egcd F eq_dec g a))) = 1%nat ->
    fp_divides F g (fp_mul F a b) ->
    fp_divides F g b.
  Proof.
    intros g a b Hg1 [q Hq].
    pose proof (fp_egcd_spec F eq_dec g a) as Heg.
    destruct (fp_egcd F eq_dec g a) as [[d u] v]; cbn [fst] in Hg1.
    destruct Heg as [Hbez _].
    destruct (fp_len_1_is_const F eq_dec d Hg1) as [Hd_nz Hd_c].
    set (di := f_inv F (fp_coeff F d 0)).
    assert (Hdi_d : fp_eq F (fp_mul F [di] d) [f1]).
    { rewrite Hd_c; intros [|i]; cbn [fp_mul]; rewrite fp_coeff_add, fp_coeff_scale, fp_coeff_shift.
      - simpl; unfold di; transitivity (fmul (fp_coeff F d 0) (f_inv F (fp_coeff F d 0)));
          [ring | rewrite (f_inv_r F _ Hd_nz); ring].
      - destruct i; simpl; ring. }
    exists (fp_mul F [di] (fp_add F (fp_mul F u b) (fp_mul F v q))).
    transitivity (fp_mul F (fp_mul F [di] d) b); [rewrite Hdi_d; ring |].
    rewrite <- Hbez.
    transitivity (fp_add F (fp_mul F [di] (fp_mul F (fp_mul F u b) g))
                           (fp_mul F [di] (fp_mul F v (fp_mul F a b)))); [ring |].
    rewrite Hq; ring.
  Qed.

  (* Same-length divisor: if u | g and fp_len u = fp_len g >= 1, then g | u! *)
  Lemma fp_divides_same_len : forall u g : list K,
    ~ feq f1 f0 ->
    (1 <= fp_len F eq_dec g)%nat ->
    fp_len F eq_dec u = fp_len F eq_dec g ->
    fp_divides F u g ->
    fp_divides F g u.
  Proof.
    intros u g Hnt Hg1 Hlen_eq [q Hq].
    destruct (fp_len F eq_dec g) as [|dg] eqn:Eg; [lia |].
    assert (Eu : fp_len F eq_dec u = S dg) by lia.
    destruct (fp_len F eq_dec q) as [|dq] eqn:Eq.
    { exfalso; pose proof (proj1 (fp_len_zero_iff F eq_dec q) Eq) as Hq0.
      assert (Hg0 : fp_eq F g []) by (rewrite Hq, Hq0; ring).
      pose proof (proj2 (fp_len_zero_iff F eq_dec g) Hg0); lia. }
    pose proof (fp_len_mul_nonzero F eq_dec q u dq dg Eq Eu) as Hml.
    rewrite <- (fp_len_compat F eq_dec _ _ Hq) in Hml.
    assert (Hdq0 : dq = 0%nat) by lia; subst dq.
    destruct (fp_len_1_is_const F eq_dec q Eq) as [Hq_nz Hq_c].
    set (c0 := fp_coeff F q 0) in *.
    exists [f_inv F c0].
    rewrite Hq, Hq_c.
    assert (H1 : fp_eq F (fp_mul F [f_inv F c0] [c0]) [f1]).
    { intros [|i]; cbn [fp_mul]; rewrite fp_coeff_add, fp_coeff_scale, fp_coeff_shift.
      - simpl; transitivity (fmul c0 (f_inv F c0));
          [ring | rewrite (f_inv_r F c0 Hq_nz); ring].
      - destruct i; simpl; ring. }
    transitivity (fp_mul F (fp_mul F [f_inv F c0] [c0]) u);
      [symmetry; rewrite H1; ring | ring].
  Qed.

  (* Factor theorem over F: if f(alpha) = 0 in F, then [-alpha; 1] divides f! *)
  Lemma fp_factor_root_F : forall (f : list K) (alpha : K),
    ~ feq f1 f0 ->
    feq (fp_eval_ext F F (fun x => x) f alpha) f0 ->
    let lin := [fopp alpha; f1] in
    let q := fst (fp_divmod F eq_dec f lin) in
    fp_len F eq_dec lin = 2%nat /\
    fp_eq F f (fp_mul F q lin) /\
    (forall m : nat, fp_len F eq_dec f = S m -> (1 <= m)%nat -> fp_len F eq_dec q = m).
  Proof.
    intros f alpha Hnt Hroot; cbv zeta.
    set (lin := [fopp alpha; f1]).
    assert (Hlin2 : fp_len F eq_dec lin = 2%nat).
    { apply Nat.le_antisymm.
      - apply fp_len_le_iff; intros [|[|i]] Hi; try lia; simpl; destruct i; reflexivity.
      - destruct (fp_len F eq_dec lin) as [|[|r]] eqn:El; [| | lia].
        + exfalso; apply Hnt; exact (proj1 (fp_len_zero_iff F eq_dec lin) El 1%nat).
        + exfalso; apply Hnt; exact (proj1 (fp_len_le_iff F eq_dec lin 1) ltac:(lia) 1%nat (Nat.le_refl _)). }
    pose proof (fp_divmod_spec F eq_dec f lin ltac:(lia)) as Hdm.
    destruct (fp_divmod F eq_dec f lin) as [q rem]; cbn [fst].
    destruct Hdm as [Heq Hrem_lt]; rewrite Hlin2 in Hrem_lt.
    assert (Hrem_c : fp_eq F rem [fp_coeff F rem 0]).
    { intros [|i]; [reflexivity | simpl; destruct i; apply (proj1 (fp_len_le_iff F eq_dec rem 1) ltac:(lia)); lia]. }
    (* Evaluate f(alpha) = q(alpha) * lin(alpha) + rem(alpha) *)
    assert (Hev_add : forall u v : list K,
      feq (fp_eval_ext F F (fun x => x) (fp_add F u v) alpha)
          (fadd (fp_eval_ext F F (fun x => x) u alpha) (fp_eval_ext F F (fun x => x) v alpha))).
    { clear -F alpha; induction u as [|a u' IHu]; intros [|b v']; cbn [fp_add fp_eval_ext]; try ring.
      rewrite IHu; ring. }
    assert (Hev_sc : forall (c : K) (u : list K),
      feq (fp_eval_ext F F (fun x => x) (fp_scale F c u) alpha)
          (fmul c (fp_eval_ext F F (fun x => x) u alpha))).
    { clear -F alpha; intros c u; induction u as [|a u' IHu]; cbn [fp_scale fp_eval_ext]; [ring | rewrite IHu; ring]. }
    assert (Hev_mul : forall u v : list K,
      feq (fp_eval_ext F F (fun x => x) (fp_mul F u v) alpha)
          (fmul (fp_eval_ext F F (fun x => x) u alpha) (fp_eval_ext F F (fun x => x) v alpha))).
    { induction u as [|a u' IHu]; intro v; cbn [fp_mul fp_eval_ext]; [ring |].
      rewrite Hev_add, Hev_sc; cbn [fp_eval_ext]; rewrite IHu; ring. }
    assert (Hev_wd : forall u v : list K, fp_eq F u v ->
      feq (fp_eval_ext F F (fun x => x) u alpha) (fp_eval_ext F F (fun x => x) v alpha)).
    { assert (Hnil : forall h : list K, fp_eq F h [] -> feq (fp_eval_ext F F (fun x => x) h alpha) f0).
      { induction h as [|a h' IHh]; intro Hh; cbn [fp_eval_ext]; [reflexivity |].
        pose proof (Hh 0%nat) as Ha0; simpl in Ha0; rewrite Ha0, (IHh (fun k => Hh (S k))); ring. }
      induction u as [|a u' IHu]; intros [|b v'] Huv;
        [reflexivity | symmetry; apply Hnil; symmetry; exact Huv | apply Hnil; exact Huv |].
      cbn [fp_eval_ext]; pose proof (Huv 0%nat) as Hab; simpl in Hab;
      rewrite Hab, (IHu v' (fun k => Huv (S k))); reflexivity. }
    set (rc0 := fp_coeff F rem 0) in *.
    assert (Hc0 : feq rc0 f0).
    { pose proof (Hev_wd _ _ Heq) as Hev.
      rewrite Hroot, Hev_add, Hev_mul, (Hev_wd _ _ Hrem_c) in Hev.
      unfold lin in Hev; cbn [fp_eval_ext] in Hev.
      transitivity (fadd (fmul (fp_eval_ext F F (fun x => x) q alpha)
                               (fadd (fopp alpha) (fmul alpha (fadd f1 (fmul alpha f0)))))
                         (fadd rc0 (fmul alpha f0))); [ring | symmetry; exact Hev]. }
    assert (Hrem0 : fp_eq F rem [])
      by (rewrite Hrem_c; intros [|i]; simpl; [exact Hc0 | destruct i; reflexivity]).
    assert (Hfac : fp_eq F f (fp_mul F q lin)) by (rewrite Heq, Hrem0; ring).
    split; [exact Hlin2 | split; [exact Hfac |]].
    intros m Hfm Hm1.
    destruct (fp_len F eq_dec q) as [|dq] eqn:Eq.
    { exfalso; pose proof (proj1 (fp_len_zero_iff F eq_dec q) Eq) as Hq0.
      assert (Hf0 : fp_eq F f []) by (rewrite Hfac, Hq0; ring).
      pose proof (proj2 (fp_len_zero_iff F eq_dec f) Hf0); lia. }
    pose proof (fp_len_mul_nonzero F eq_dec q lin dq 1%nat Eq Hlin2) as Hml.
    rewrite <- (fp_len_compat F eq_dec _ _ Hfac) in Hml; lia.
  Qed.

End FieldPolyHelpers.


(* ---- 4B.5: Horner division & monic linear cancellation over any commutative Ring ---- *)

Section CommHornerDiv.
  Variable R : Ring.
  Local Notation CR := (g_carrier (r_add_group R)).
  Local Notation req := (g_eq (r_add_group R)).
  Local Notation radd := (g_op (r_add_group R)).
  Local Notation r0 := (g_id (r_add_group R)).
  Local Notation ropp := (g_inv (r_add_group R)).
  Local Notation rmul := (r_mul R).
  Local Notation r1 := (r_one R).

  #[local] Instance chd_eq : Equivalence req := cr_sth R.
  #[local] Instance chd_add : Proper (req ==> req ==> req) radd :=
    fun x1 x2 Hx y1 y2 Hy => g_op_compat (r_add_group R) x1 x2 y1 y2 Hx Hy.
  #[local] Instance chd_mul : Proper (req ==> req ==> req) rmul :=
    fun x1 x2 Hx y1 y2 Hy => r_mul_compat R x1 x2 y1 y2 Hx Hy.
  #[local] Instance chd_opp : Proper (req ==> req) ropp :=
    fun x1 x2 Hx => g_inv_compat (r_add_group R) x1 x2 Hx.
  Add Ring chd_ring : (cr_rth R) (setoid (cr_sth R) (cr_ext R)).
  #[local] Instance chd_peq : Equivalence (rp_eq R) := rp_sth R.
  #[local] Instance chd_padd : Proper (rp_eq R ==> rp_eq R ==> rp_eq R) (rp_add R) := rp_add_compat R.
  #[local] Instance chd_pmul : Proper (rp_eq R ==> rp_eq R ==> rp_eq R) (rp_mul R) := rp_mul_compat R.
  #[local] Instance chd_popp : Proper (rp_eq R ==> rp_eq R) (rp_opp R) := rp_opp_compat R.
  #[local] Instance chd_pcons : Proper (req ==> rp_eq R ==> rp_eq R) (@cons CR) := rp_cons_compat R.
  Add Ring chd_pring : (rp_rth R) (setoid (rp_sth R) (rp_ext R)).

  Fixpoint rp_horner_div (P : list CR) (a : CR) : list CR * CR :=
    match P with
    | [] => ([], r0)
    | c :: rest =>
        let '(q, rem) := rp_horner_div rest a in
        match rest with
        | [] => ([], c)
        | _ => (rem :: q, radd c (rmul a rem))
        end
    end.

  Lemma rp_horner_div_spec : forall (P : list CR) (a : CR),
    let '(q, rem) := rp_horner_div P a in
    rp_eq R P (rp_add R (rp_mul R [ropp a; r1] q) [rem]) /\
    rp_eq R [rem] (rp_eval_at R P [a]).
  Proof.
    assert (Er0 : rp_eq R [r0] [])
      by (intros [|i]; simpl; [reflexivity | destruct i; reflexivity]).
    assert (Hcons_x : forall (u0 : CR) (us : list CR),
      rp_eq R (u0 :: us) (rp_add R [u0] (rp_mul R [r0; r1] us))).
    { intros u0 us [|i]; cbn [rp_mul].
      - rewrite !rp_coeff_add, !rp_coeff_scale; simpl; repeat rewrite rp_coeff_nil; ring.
      - rewrite !rp_coeff_add, !rp_coeff_scale; simpl rp_coeff;
        rewrite !rp_coeff_add, !rp_coeff_scale; destruct i; simpl; repeat rewrite rp_coeff_nil; ring. }
    induction P as [|c rest IH]; intro a0; cbn [rp_horner_div rp_eval_at].
    - split; [rewrite Er0; ring | exact Er0].
    - destruct rest as [|b rest'].
      + cbn [rp_eval_at]; split; [ring | ring].
      + remember (b :: rest') as rest1 eqn:Erest.
        specialize (IH a0).
        destruct (rp_horner_div rest1 a0) as [q rem].
        destruct IH as [Heq_r Hev_r].
        assert (Hconst_a0 : rp_eq R [radd c (rmul a0 rem)] (rp_add R [c] (rp_mul R [a0] [rem]))).
        { intros [|i]; cbn [rp_mul].
          - rewrite !rp_coeff_add, !rp_coeff_scale; simpl; repeat rewrite rp_coeff_nil; ring.
          - rewrite !rp_coeff_add, !rp_coeff_scale; destruct i; simpl; repeat rewrite rp_coeff_nil; ring. }
        assert (Hlin_a0 : rp_eq R [ropp a0; r1] (rp_add R (rp_opp R [a0]) [r0; r1]))
          by (intros [|i]; [simpl; ring | destruct i as [|j]; simpl; [ring | destruct j; reflexivity]]).
        split.
        * rewrite (Hcons_x c rest1), Heq_r, (Hcons_x rem q), Hconst_a0, Hlin_a0; ring.
        * rewrite Hconst_a0, <- Hev_r; ring.
  Qed.

  Lemma rp_horner_div_monic : forall (low : list CR) (a : CR),
    (1 <= length low)%nat ->
    exists low_q : list CR,
      length low_q = pred (length low) /\
      fst (rp_horner_div (low ++ [r1]) a) = low_q ++ [r1] /\
      snd (rp_horner_div (low ++ [r1]) a) =
        radd (hd r0 low) (rmul a (snd (rp_horner_div (tl low ++ [r1]) a))).
  Proof.
    induction low as [|c low' IH]; intros a Hlen; [simpl in Hlen; lia |].
    destruct low' as [|b low''].
    - (* low = [c] *)
      cbn [app rp_horner_div fst snd hd tl]; exists []; repeat split; ring || reflexivity.
    - remember (b :: low'') as rest eqn:Er.
      assert (Hr1 : (1 <= length rest)%nat) by (subst rest; simpl; lia).
      destruct (IH a Hr1) as [lq [HLlq [Efst Esnd]]].
      change ((c :: rest) ++ [r1]) with (c :: (rest ++ [r1])).
      assert (Hne : rest ++ [r1] <> []) by (subst rest; discriminate).
      cbn [rp_horner_div hd tl].
      destruct (rp_horner_div (rest ++ [r1]) a) as [qr remr] eqn:Ehr.
      cbn [fst snd] in Efst, Esnd.
      destruct (rest ++ [r1]) eqn:Eapp; [congruence |].
      cbn [fst snd].
      exists (remr :: lq); split; [simpl; subst rest; simpl in HLlq |- *; lia |].
      split; [simpl; f_equal; exact Efst | reflexivity].
  Qed.

  (* Cancellation of monic linear factor [-a; 1] in R[x] *)
  Lemma rp_cancel_monic_linear : forall (a : CR) (D : list CR),
    rp_eq R (rp_mul R [ropp a; r1] D) [] -> rp_eq R D [].
  Proof.
    intros a D H0.
    (* By downward induction from length D: for j >= length D, coeff is r0;
       if coeff (S j) == r0, then coeff (S j) of ([-a; 1] * D) is -a * D_(S j) + 1 * D_j == 0 => D_j == 0! *)
    assert (Hge : forall m j : nat, (length D <= j + m)%nat -> req (rp_coeff R D j) r0).
    { induction m as [|m' IHm]; intros j Hj.
      - clear -R Hj; revert j Hj; induction D as [|x xs IH]; intros [|j] Hj; simpl in *;
          [reflexivity | reflexivity | lia | apply IH; lia].
      - pose proof (IHm (S j) ltac:(lia)) as HSj.
        pose proof (H0 (S j)) as Hmul_Sj.
        cbn [rp_mul] in Hmul_Sj; rewrite !rp_coeff_add, !rp_coeff_scale in Hmul_Sj.
        change (rp_coeff R (r0 :: rp_add R (rp_scale R r1 D) (r0 :: [])) (S j))
          with (rp_coeff R (rp_add R (rp_scale R r1 D) [r0]) j) in Hmul_Sj.
        rewrite rp_coeff_add, rp_coeff_scale in Hmul_Sj.
        assert (Enil : req (rp_coeff R [r0] j) r0) by (destruct j; [reflexivity | destruct j; reflexivity]).
        rewrite Enil, HSj in Hmul_Sj; simpl rp_coeff in Hmul_Sj.
        transitivity (radd (rmul (ropp a) r0) (radd (rmul r1 (rp_coeff R D j)) r0));
          [ring | exact Hmul_Sj]. }
    intro i; destruct (Nat.lt_ge_cases i (length D)) as [Hlt | Hge_i].
    - exact (Hge (length D - i)%nat i ltac:(lia)).
    - exact (Hge 0%nat i ltac:(lia)).
  Qed.

End CommHornerDiv.

(* ---- 4B.6: Quotient Algebra A = K[t]/(g1(t)), Vector Flattening & Root Adjunction ---- *)

Record NFExtData : Type := mkNFExtData {
  nfe_poly  : QPoly;
  nfe_theta : QPoly;
  nfe_root  : QPoly
}.

Definition qp_rem_q (f g : QPoly) : QPoly := qp_rem f g.

(* Canonical vector representation of u in K[t]/(g1(t)) as Q^(d * m) *)
Definition alg_vec (K : SimpleNF) (g1 u : list (fld_car (nf_field K))) : list Q :=
  let F := nf_field K in
  let d := nf_dim K in
  let m := pred (fp_len F (nf_eq_dec K) g1) in
  let rt := fp_rem F (nf_eq_dec K) u g1 in
  biv_flatten d m (map (fun j => qp_rem_q (fp_coeff F rt j) (nf_poly K)) (seq 0 m)).

Lemma fp_rem_len_lt : forall (F : Field)
  (eq_dec : forall x y : fld_car F, {fld_eq F x y} + {~ fld_eq F x y})
  (u M : list (fld_car F)),
  (1 <= fp_len F eq_dec M)%nat ->
  (fp_len F eq_dec (fp_rem F eq_dec u M) < fp_len F eq_dec M)%nat.
Proof.
  intros F eq_dec u M HM1.
  pose proof (fp_divmod_spec F eq_dec u M HM1) as Hdm.
  unfold fp_rem; destruct (fp_divmod F eq_dec u M) as [q r]; cbn [snd]; exact (proj2 Hdm).
Qed.

Lemma qp_rem_linear : forall (M a b : QPoly) (q : Q) (i : nat),
  (1 <= qp_len M)%nat ->
  qp_coeff (qp_rem (qp_add a b) M) i == qp_coeff (qp_rem a M) i + qp_coeff (qp_rem b M) i /\
  qp_coeff (qp_rem (qp_scale q a) M) i == q * qp_coeff (qp_rem a M) i.
Proof.
  intros M a b q i HM1.
  assert (Huniq : forall u r : QPoly,
    kron_eq Q_field M u r -> (qp_len r < qp_len M)%nat -> qp_eq (qp_rem u M) r).
  { intros u r Hkr Hr_lt.
    pose proof (kron_rem_equiv Q_field Qeq_dec M u HM1) as Hru.
    assert (Hrr : kron_eq Q_field M (qp_rem u M) r)
      by (apply (kron_eq_trans Q_field M) with u; [apply kron_eq_sym; exact Hru | exact Hkr]).
    destruct Hrr as [k Hk].
    pose proof (fp_rem_len_lt Q_field Qeq_dec u M HM1) as Hrem_lt.
    assert (Hsub_lt : (qp_len (fp_sub Q_field (qp_rem u M) r) < qp_len M)%nat).
    { eapply Nat.le_lt_trans; [apply fp_len_add_le | rewrite fp_len_opp; lia]. }
    destruct (qp_len k) as [|dk] eqn:Ek.
    - pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec k) Ek) as Hk0.
      assert (Hz : qp_eq (fp_sub Q_field (qp_rem u M) r) [])
        by (rewrite Hk, Hk0; reflexivity).
      intro s; pose proof (Hz s) as Hzs; unfold fp_sub in Hzs;
      rewrite fp_coeff_add, fp_coeff_opp, fp_coeff_nil in Hzs; qfld_norm; lra.
    - exfalso; destruct (qp_len M) as [|dM] eqn:EM; [lia |].
      pose proof (fp_len_mul_nonzero Q_field Qeq_dec k M dk dM Ek EM) as Hml.
      rewrite <- (fp_len_compat Q_field Qeq_dec _ _ Hk) in Hml; lia. }
  pose proof (kron_rem_equiv Q_field Qeq_dec M a HM1) as Hra.
  pose proof (kron_rem_equiv Q_field Qeq_dec M b HM1) as Hrb.
  pose proof (fp_rem_len_lt Q_field Qeq_dec a M HM1) as Hla.
  pose proof (fp_rem_len_lt Q_field Qeq_dec b M HM1) as Hlb.
  split.
  - assert (Hadd_eq : qp_eq (qp_rem (qp_add a b) M) (qp_add (qp_rem a M) (qp_rem b M))).
    { apply Huniq.
      - apply kron_add_compat; assumption.
      - eapply Nat.le_lt_trans; [apply fp_len_add_le | lia]. }
    pose proof (Hadd_eq i) as Hi; rewrite fp_coeff_add in Hi; qfld_norm; exact Hi.
  - assert (Hsc_eq : qp_eq (qp_rem (qp_scale q a) M) (qp_scale q (qp_rem a M))).
    { apply Huniq.
      - destruct Hra as [ka Hka]; exists (qp_scale q ka).
        transitivity (qp_scale q (fp_sub Q_field a (qp_rem a M))).
        + intro j; unfold qp_scale, fp_sub; rewrite !fp_coeff_scale, !fp_coeff_add, !fp_coeff_opp, !fp_coeff_scale; qfld_norm; nra.
        + rewrite Hka; symmetry; apply (fp_scale_mul_l Q_field).
      - apply Nat.le_lt_trans with (qp_len (qp_rem a M)); [| exact Hla].
        apply (fp_len_le_iff Q_field Qeq_dec); intros j Hj; rewrite fp_coeff_scale.
        pose proof (proj1 (fp_len_le_iff Q_field Qeq_dec (qp_rem a M) (qp_len (qp_rem a M))) (Nat.le_refl _) j Hj) as H0.
        qfld_norm; nra. }
    pose proof (Hsc_eq i) as Hi; rewrite fp_coeff_scale in Hi; qfld_norm; exact Hi.
Qed.

Lemma alg_vec_zero_iff : forall (K : SimpleNF) (g1 u : list (fld_car (nf_field K))),
  let F := nf_field K in
  (2 <= fp_len F (nf_eq_dec K) g1)%nat ->
  (kron_eq F g1 u [] <->
   forall idx : nat, (idx < nf_dim K * pred (fp_len F (nf_eq_dec K) g1))%nat ->
     qv_nth (alg_vec K g1 u) idx == 0).
Proof.
  intros K g1 u F Hg2.
  set (d := nf_dim K).
  set (m := pred (fp_len F (nf_eq_dec K) g1)).
  assert (Hd1 : (1 <= d)%nat) by apply nf_dim_pos.
  assert (Hm1 : (1 <= m)%nat) by (unfold m; lia).
  assert (HM1 : (1 <= qp_len (nf_poly K))%nat) by (pose proof (proj1 (nf_irr K)); lia).
  set (rt := fp_rem F (nf_eq_dec K) u g1).
  pose proof (fp_rem_len_lt F (nf_eq_dec K) u g1 ltac:(lia)) as Hrt_lt; fold rt in Hrt_lt.
  set (rows := map (fun j => qp_rem_q (fp_coeff F rt j) (nf_poly K)) (seq 0 m)).
  assert (Hnth_rows : forall j : nat, (j < m)%nat ->
    nth j rows [] = qp_rem_q (fp_coeff F rt j) (nf_poly K)).
  { intros j Hj; unfold rows.
    rewrite (nth_indep _ [] (qp_rem_q (fp_coeff F rt 0) (nf_poly K))) by (rewrite length_map, length_seq; exact Hj).
    rewrite (map_nth (fun r => qp_rem_q (fp_coeff F rt r) (nf_poly K))), seq_nth by exact Hj; simpl; reflexivity. }
  split.
  - intros Hu0 idx Hidx.
    pose proof (proj1 (kron_zero_iff_rem_zero F (nf_eq_dec K) g1 u ltac:(lia)) Hu0) as Hrt0.
    fold rt in Hrt0.
    (* Express idx = j * d + r0 via Nat.div / Nat.modulo *)
    set (j := Nat.div idx d).
    set (r0 := Nat.modulo idx d).
    assert (Hmod : (r0 < d)%nat) by (unfold r0; apply Nat.mod_upper_bound; lia).
    assert (Hdiv_eq : idx = (j * d + r0)%nat)
      by (unfold j, r0; rewrite Nat.mul_comm; apply Nat.div_mod; lia).
    assert (Hj_lt : (j < m)%nat) by nia.
    unfold alg_vec; cbv zeta; fold F d m rt rows.
    rewrite Hdiv_eq, (biv_flatten_nth d m rows j r0 Hj_lt Hmod), (Hnth_rows j Hj_lt).
    pose proof (Hrt0 j) as Hrt_j; change (kron_eq Q_field (nf_poly K) (fp_coeff F rt j) []) in Hrt_j.
    pose proof (proj1 (kron_zero_iff_rem_zero Q_field Qeq_dec (nf_poly K) (fp_coeff F rt j) HM1) Hrt_j r0) as Hr00.
    exact (Qeq_trans _ _ _ Hr00 (fp_coeff_nil Q_field r0)).
  - intro Hall0.
    apply (proj2 (kron_zero_iff_rem_zero F (nf_eq_dec K) g1 u ltac:(lia))).
    fold rt; intro j.
    destruct (Nat.lt_ge_cases j m) as [Hj_lt | Hj_ge].
    + change (kron_eq Q_field (nf_poly K) (fp_coeff F rt j) []).
      apply (proj2 (kron_zero_iff_rem_zero Q_field Qeq_dec (nf_poly K) (fp_coeff F rt j) HM1)).
      intro r0.
      pose proof (fp_rem_len_lt Q_field Qeq_dec (fp_coeff F rt j) (nf_poly K) HM1) as Hrem_M.
      destruct (Nat.lt_ge_cases r0 d) as [Hr_lt | Hr_ge].
      * pose proof (Hall0 (j * d + r0)%nat ltac:(nia)) as Hidx0.
        unfold alg_vec in Hidx0; cbv zeta in Hidx0; fold F d m rt rows in Hidx0.
        rewrite (biv_flatten_nth d m rows j r0 Hj_lt Hr_lt), (Hnth_rows j Hj_lt) in Hidx0.
        exact (Qeq_trans _ _ _ Hidx0 (Qeq_sym _ _ (fp_coeff_nil Q_field r0))).
      * pose proof (proj1 (fp_len_le_iff Q_field Qeq_dec (qp_rem (fp_coeff F rt j) (nf_poly K)) d)
                      ltac:(unfold d, nf_dim; lia) r0 Hr_ge) as Hr0.
        exact (Qeq_trans _ _ _ Hr0 (Qeq_sym _ _ (fp_coeff_nil Q_field r0))).
    + pose proof (proj1 (fp_len_le_iff F (nf_eq_dec K) rt m) ltac:(unfold m; lia) j Hj_ge) as Hj0.
      pose proof (fp_coeff_nil F j) as EnF.
      exact (g_eq_trans (r_add_group (f_ring F)) _ _ _ Hj0 (g_eq_sym (r_add_group (f_ring F)) _ _ EnF)).
Qed.

Section AlgVecProps.
  Variable K : SimpleNF.
  Local Notation F := (nf_field K).
  Local Notation M := (nf_poly K).
  Local Notation d := (nf_dim K).
  Variable g1 : list (fld_car F).
  Hypothesis Hg2 : (2 <= fp_len F (nf_eq_dec K) g1)%nat.
  Local Notation m := (pred (fp_len F (nf_eq_dec K) g1)).

  #[local] Instance av_feq : Equivalence (fld_eq F) := fld_sth F.
  #[local] Instance av_fadd : Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_add F) := Radd_ext (fld_ext F).
  #[local] Instance av_fmul : Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_mul F) := Rmul_ext (fld_ext F).
  #[local] Instance av_fopp : Proper (fld_eq F ==> fld_eq F) (fld_opp F) := Ropp_ext (fld_ext F).
  Add Ring av_rf : (fld_rth F) (setoid (fld_sth F) (fld_ext F)).
  #[local] Instance av_peq : Equivalence (fp_eq F) := fp_sth F.
  #[local] Instance av_padd : Proper (fp_eq F ==> fp_eq F ==> fp_eq F) (fp_add F) := Radd_ext (fp_ext F).
  #[local] Instance av_pmul : Proper (fp_eq F ==> fp_eq F ==> fp_eq F) (fp_mul F) := Rmul_ext (fp_ext F).
  #[local] Instance av_popp : Proper (fp_eq F ==> fp_eq F) (fp_opp F) := Ropp_ext (fp_ext F).
  #[local] Instance av_pscale : Proper (fld_eq F ==> fp_eq F ==> fp_eq F) (fp_scale F) := fp_scale_proper F.
  Add Ring av_pf : (fp_rth F) (setoid (fp_sth F) (fp_ext F)).

  Lemma fp_rem_unique_F : forall a r : list (fld_car F),
    kron_eq F g1 a r ->
    (fp_len F (nf_eq_dec K) r < fp_len F (nf_eq_dec K) g1)%nat ->
    fp_eq F (fp_rem F (nf_eq_dec K) a g1) r.
  Proof.
    intros a r Hkr Hr_lt.
    pose proof (kron_rem_equiv F (nf_eq_dec K) g1 a ltac:(lia)) as Hra.
    assert (Hrr : kron_eq F g1 (fp_rem F (nf_eq_dec K) a g1) r)
      by (apply (kron_eq_trans F g1) with a; [apply kron_eq_sym; exact Hra | exact Hkr]).
    destruct Hrr as [k Hk].
    pose proof (fp_rem_len_lt F (nf_eq_dec K) a g1 ltac:(lia)) as Hrem_lt.
    assert (Hsub_lt : (fp_len F (nf_eq_dec K) (fp_sub F (fp_rem F (nf_eq_dec K) a g1) r) < fp_len F (nf_eq_dec K) g1)%nat)
      by (eapply Nat.le_lt_trans; [apply fp_len_add_le | rewrite fp_len_opp; lia]).
    destruct (fp_len F (nf_eq_dec K) k) as [|dk] eqn:Ek.
    - pose proof (proj1 (fp_len_zero_iff F (nf_eq_dec K) k) Ek) as Hk0.
      assert (Hz : fp_eq F (fp_sub F (fp_rem F (nf_eq_dec K) a g1) r) [])
        by (rewrite Hk, Hk0; ring).
      transitivity (fp_add F (fp_sub F (fp_rem F (nf_eq_dec K) a g1) r) r); [ring | rewrite Hz; ring].
    - exfalso; destruct (fp_len F (nf_eq_dec K) g1) as [|dg] eqn:Eg; [lia |].
      pose proof (fp_len_mul_nonzero F (nf_eq_dec K) k g1 dk dg Ek Eg) as Hml.
      rewrite <- (fp_len_compat F (nf_eq_dec K) _ _ Hk) in Hml; lia.
  Qed.

  Lemma alg_vec_entry : forall (u : list (fld_car F)) (j r0 : nat),
    (j < m)%nat -> (r0 < d)%nat ->
    qv_nth (alg_vec K g1 u) (j * d + r0) ==
    qp_coeff (qp_rem (fp_coeff F (fp_rem F (nf_eq_dec K) u g1) j) M) r0.
  Proof.
    intros u j r0 Hj Hr.
    set (rt := fp_rem F (nf_eq_dec K) u g1).
    set (rows := map (fun t => qp_rem_q (fp_coeff F rt t) M) (seq 0 m)).
    assert (Hnth : nth j rows [] = qp_rem_q (fp_coeff F rt j) M).
    { unfold rows; rewrite (nth_indep _ [] (qp_rem_q (fp_coeff F rt 0) M)) by (rewrite length_map, length_seq; exact Hj).
      rewrite (map_nth (fun t => qp_rem_q (fp_coeff F rt t) M)), seq_nth by exact Hj; reflexivity. }
    pose proof (biv_flatten_nth d m rows j r0 Hj Hr) as Hbf.
    rewrite Hnth in Hbf; exact Hbf.
  Qed.

  Lemma qp_rem_compat_M : forall (a1 a2 : QPoly) (r0 : nat),
    kron_eq Q_field M a1 a2 ->
    qp_coeff (qp_rem a1 M) r0 == qp_coeff (qp_rem a2 M) r0.
  Proof.
    intros a1 a2 r0 [qk Hqk].
    assert (HM1 : (1 <= qp_len M)%nat) by (pose proof (proj1 (nf_irr K)); lia).
    assert (Hs0 : kron_eq Q_field M (qp_add a1 (qp_scale (-(1)) a2)) []).
    { exists qk; transitivity (fp_sub Q_field a1 a2); [| exact Hqk].
      intro s; unfold qp_add, qp_scale, fp_sub; rewrite !fp_coeff_add, !fp_coeff_opp, !fp_coeff_scale; qfld_norm; nra. }
    pose proof (proj1 (kron_zero_iff_rem_zero Q_field Qeq_dec M _ HM1) Hs0 r0) as Hd0.
    pose proof (Qeq_trans _ _ _ Hd0 (fp_coeff_nil Q_field r0)) as Hd00.
    qfld_norm.
    destruct (qp_rem_linear M a1 (qp_scale (-(1)) a2) (-(1)) r0 HM1) as [Ha _].
    destruct (qp_rem_linear M a2 [] (-(1)) r0 HM1) as [_ Hs].
    rewrite Ha, Hs in Hd00; lra.
  Qed.

  Lemma alg_vec_compat : forall u v idx,
    kron_eq F g1 u v ->
    (idx < d * m)%nat ->
    qv_nth (alg_vec K g1 u) idx == qv_nth (alg_vec K g1 v) idx.
  Proof.
    intros u v idx Huv Hidx.
    assert (Hd1 : (1 <= d)%nat) by apply nf_dim_pos.
    pose proof (kron_rem_equiv F (nf_eq_dec K) g1 v ltac:(lia)) as Hrv.
    pose proof (fp_rem_len_lt F (nf_eq_dec K) v g1 ltac:(lia)) as Hlv.
    assert (Hurv : kron_eq F g1 u (fp_rem F (nf_eq_dec K) v g1))
      by (apply (kron_eq_trans F g1) with v; assumption).
    pose proof (fp_rem_unique_F u (fp_rem F (nf_eq_dec K) v g1) Hurv Hlv) as Heq_r.
    set (j := Nat.div idx d); set (r0 := Nat.modulo idx d).
    assert (Hmod : (r0 < d)%nat) by (unfold r0; apply Nat.mod_upper_bound; lia).
    assert (Hdiv_eq : idx = (j * d + r0)%nat) by (unfold j, r0; rewrite Nat.mul_comm; apply Nat.div_mod; lia).
    assert (Hj_lt : (j < m)%nat) by nia.
    rewrite Hdiv_eq, (alg_vec_entry u j r0 Hj_lt Hmod), (alg_vec_entry v j r0 Hj_lt Hmod).
    pose proof (Heq_r j) as Hj_eq.
    pose proof (fp_rem_unique_F (fp_rem F (nf_eq_dec K) v g1) (fp_rem F (nf_eq_dec K) v g1) (kron_eq_refl F g1 _) Hlv j) as Hvj.
    apply qp_rem_compat_M; exact Hj_eq.
  Qed.

  Lemma alg_vec_linear : forall u v q idx,
    (idx < d * m)%nat ->
    qv_nth (alg_vec K g1 (fp_add F u v)) idx == qv_nth (alg_vec K g1 u) idx + qv_nth (alg_vec K g1 v) idx /\
    qv_nth (alg_vec K g1 (fp_scale F (nf_iota_Q K q) u)) idx == q * qv_nth (alg_vec K g1 u) idx.
  Proof.
    intros u v q idx Hidx.
    assert (Hd1 : (1 <= d)%nat) by apply nf_dim_pos.
    assert (HM1 : (1 <= qp_len M)%nat) by (pose proof (proj1 (nf_irr K)); lia).
    set (ru := fp_rem F (nf_eq_dec K) u g1); set (rv := fp_rem F (nf_eq_dec K) v g1).
    pose proof (kron_rem_equiv F (nf_eq_dec K) g1 u ltac:(lia)) as Hru; fold ru in Hru.
    pose proof (kron_rem_equiv F (nf_eq_dec K) g1 v ltac:(lia)) as Hrv; fold rv in Hrv.
    pose proof (fp_rem_len_lt F (nf_eq_dec K) u g1 ltac:(lia)) as Hlu; fold ru in Hlu.
    pose proof (fp_rem_len_lt F (nf_eq_dec K) v g1 ltac:(lia)) as Hlv; fold rv in Hlv.
    set (j := Nat.div idx d); set (r0 := Nat.modulo idx d).
    assert (Hmod : (r0 < d)%nat) by (unfold r0; apply Nat.mod_upper_bound; lia).
    assert (Hdiv_eq : idx = (j * d + r0)%nat) by (unfold j, r0; rewrite Nat.mul_comm; apply Nat.div_mod; lia).
    assert (Hj_lt : (j < m)%nat) by nia.
    split.
    - pose proof (alg_vec_compat (fp_add F u v) (fp_add F ru rv) idx (kron_add_compat F g1 _ _ _ _ Hru Hrv) Hidx) as Hc1.
      rewrite Hc1, Hdiv_eq, (alg_vec_entry (fp_add F ru rv) j r0 Hj_lt Hmod),
              (alg_vec_entry u j r0 Hj_lt Hmod), (alg_vec_entry v j r0 Hj_lt Hmod); fold ru rv.
      assert (Hr_id : fp_eq F (fp_rem F (nf_eq_dec K) (fp_add F ru rv) g1) (fp_add F ru rv))
        by (apply fp_rem_unique_F; [apply kron_eq_refl | eapply Nat.le_lt_trans; [apply fp_len_add_le | lia]]).
      pose proof (Hr_id j) as Hrj; rewrite fp_coeff_add in Hrj.
      rewrite (qp_rem_compat_M _ _ r0 Hrj).
      change (fld_add F (fp_coeff F ru j) (fp_coeff F rv j)) with (qp_add (fp_coeff F ru j) (fp_coeff F rv j)).
      exact (proj1 (qp_rem_linear M (fp_coeff F ru j) (fp_coeff F rv j) 0 r0 HM1)).
    - assert (Hsc_kr : kron_eq F g1 (fp_scale F (nf_iota_Q K q) u) (fp_scale F (nf_iota_Q K q) ru)).
      { destruct Hru as [ku Hku]; exists (fp_scale F (nf_iota_Q K q) ku).
        transitivity (fp_scale F (nf_iota_Q K q) (fp_sub F u ru)).
        - intro s; unfold fp_sub; rewrite !fp_coeff_scale, !fp_coeff_add, !fp_coeff_opp, !fp_coeff_scale; ring.
        - rewrite Hku; symmetry; apply fp_scale_mul_l. }
      assert (Hsc_lt : (fp_len F (nf_eq_dec K) (fp_scale F (nf_iota_Q K q) ru) < fp_len F (nf_eq_dec K) g1)%nat).
      { apply Nat.le_lt_trans with (fp_len F (nf_eq_dec K) ru); [| exact Hlu].
        apply fp_len_le_iff; intros s Hs; rewrite fp_coeff_scale, (proj1 (fp_len_le_iff F (nf_eq_dec K) ru _) (Nat.le_refl _) s Hs); ring. }
      pose proof (alg_vec_compat _ _ idx Hsc_kr Hidx) as Hc2.
      rewrite Hc2, Hdiv_eq, (alg_vec_entry (fp_scale F (nf_iota_Q K q) ru) j r0 Hj_lt Hmod),
              (alg_vec_entry u j r0 Hj_lt Hmod); fold ru.
      pose proof (fp_rem_unique_F (fp_scale F (nf_iota_Q K q) ru) (fp_scale F (nf_iota_Q K q) ru) (kron_eq_refl F g1 _) Hsc_lt j) as Hsj.
      rewrite fp_coeff_scale in Hsj.
      rewrite (qp_rem_compat_M _ _ r0 Hsj).
      assert (Hiota_sc : kron_eq Q_field M (fld_mul F (nf_iota_Q K q) (fp_coeff F ru j))
                                           (qp_scale q (fp_coeff F ru j))).
      { apply fp_eq_implies_kron; intro s; unfold nf_iota_Q, kron_of, qp_scale.
        change (fld_mul F) with (fp_mul Q_field); cbn [fp_mul].
        rewrite fp_coeff_add, !fp_coeff_scale; destruct s; cbn [fp_coeff]; qfld_norm; nra. }
      rewrite (qp_rem_compat_M _ _ r0 Hiota_sc).
      exact (proj2 (qp_rem_linear M (fp_coeff F ru j) [] q r0 HM1)).
  Qed.

  Lemma alg_vec_one_entry0 : qv_nth (alg_vec K g1 [fld_1 F]) 0%nat == 1.
  Proof.
    assert (Hd1 : (1 <= d)%nat) by apply nf_dim_pos.
    assert (Hm1 : (1 <= m)%nat) by lia.
    assert (HM2 : (2 <= qp_len M)%nat) by exact (proj1 (nf_irr K)).
    assert (Hr1 : fp_eq F (fp_rem F (nf_eq_dec K) [fld_1 F] g1) [fld_1 F]).
    { apply fp_rem_unique_F; [apply kron_eq_refl |].
      eapply Nat.le_lt_trans; [| exact Hg2].
      apply fp_len_le_iff; intros [|i] Hi; [lia | simpl; destruct i; reflexivity]. }
    replace 0%nat with (0 * d + 0)%nat at 1 by lia.
    rewrite (alg_vec_entry [fld_1 F] 0%nat 0%nat Hm1 Hd1).
    pose proof (Hr1 0%nat) as Hr10; simpl fp_coeff in Hr10.
    rewrite (qp_rem_compat_M _ [1] 0%nat Hr10).
    pose proof (kron_rem_equiv Q_field Qeq_dec M [1] ltac:(lia)) as [qk Hqk].
    pose proof (fp_rem_len_lt Q_field Qeq_dec [1] M ltac:(lia)) as HltM.
    assert (Hl1 : (qp_len [1%Q] <= 1)%nat)
      by (apply (fp_len_le_iff Q_field Qeq_dec); intros [|s] Hs; [lia | simpl; destruct s; reflexivity]).
    assert (Hsub : (qp_len (fp_sub Q_field [1%Q] (qp_rem [1%Q] M)) < qp_len M)%nat)
      by (eapply Nat.le_lt_trans; [apply fp_len_add_le | rewrite fp_len_opp; lia]).
    destruct (qp_len qk) as [|dqk] eqn:Eqk.
    - pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec qk) Eqk) as Hqk0.
      assert (Hz : qp_eq (fp_sub Q_field [1] (qp_rem [1] M)) []) by (rewrite Hqk, Hqk0; reflexivity).
      pose proof (Hz 0%nat) as Hz0; unfold fp_sub in Hz0;
      rewrite fp_coeff_add, fp_coeff_opp in Hz0; cbn [fp_coeff] in Hz0; qfld_norm; lra.
    - exfalso; destruct (qp_len M) as [|dM] eqn:EM; [lia |].
      pose proof (fp_len_mul_nonzero Q_field Qeq_dec qk M dqk dM Eqk EM) as Hml.
      rewrite <- (fp_len_compat Q_field Qeq_dec _ _ Hqk) in Hml; lia.
  Qed.

End AlgVecProps.


(* ---- 4B.7: Universal Polynomial Evaluation from Field F1 into Ring R ---- *)

Definition is_fld_to_ring_hom (F1 : Field) (R : Ring)
  (phi : fld_car F1 -> g_carrier (r_add_group R)) : Prop :=
  let G := r_add_group R in
  (forall a b : fld_car F1, fld_eq F1 a b -> g_eq G (phi a) (phi b)) /\
  (forall a b : fld_car F1, g_eq G (phi (fld_add F1 a b)) (g_op G (phi a) (phi b))) /\
  (forall a b : fld_car F1, g_eq G (phi (fld_mul F1 a b)) (r_mul R (phi a) (phi b))) /\
  g_eq G (phi (fld_0 F1)) (g_id G) /\
  g_eq G (phi (fld_1 F1)) (r_one R).

Fixpoint fp_eval_in_ring (F1 : Field) (R : Ring)
  (phi : fld_car F1 -> g_carrier (r_add_group R))
  (p : list (fld_car F1)) (x : g_carrier (r_add_group R))
  : g_carrier (r_add_group R) :=
  match p with
  | [] => g_id (r_add_group R)
  | a :: rest => g_op (r_add_group R) (phi a) (r_mul R x (fp_eval_in_ring F1 R phi rest x))
  end.

Section PolyHomEval.
  Variable F1 : Field.
  Variable R : Ring.
  Variable phi : fld_car F1 -> g_carrier (r_add_group R).
  Hypothesis Hphi : is_fld_to_ring_hom F1 R phi.

  Local Notation CR := (g_carrier (r_add_group R)).
  Local Notation req := (g_eq (r_add_group R)).
  Local Notation radd := (g_op (r_add_group R)).
  Local Notation r0 := (g_id (r_add_group R)).
  Local Notation ropp := (g_inv (r_add_group R)).
  Local Notation rmul := (r_mul R).
  Local Notation r1 := (r_one R).

  #[local] Instance phe_feq : Equivalence (fld_eq F1) := fld_sth F1.
  #[local] Instance phe_peq : Equivalence (fp_eq F1) := fp_sth F1.
  #[local] Instance phe_fadd : Proper (fld_eq F1 ==> fld_eq F1 ==> fld_eq F1) (fld_add F1) := Radd_ext (fld_ext F1).
  #[local] Instance phe_fmul : Proper (fld_eq F1 ==> fld_eq F1 ==> fld_eq F1) (fld_mul F1) := Rmul_ext (fld_ext F1).
  #[local] Instance phe_fopp : Proper (fld_eq F1 ==> fld_eq F1) (fld_opp F1) := Ropp_ext (fld_ext F1).
  #[local] Instance phe_req : Equivalence req := cr_sth R.
  #[local] Instance phe_radd : Proper (req ==> req ==> req) radd :=
    fun x1 x2 Hx y1 y2 Hy => g_op_compat (r_add_group R) x1 x2 y1 y2 Hx Hy.
  #[local] Instance phe_rmul : Proper (req ==> req ==> req) rmul :=
    fun x1 x2 Hx y1 y2 Hy => r_mul_compat R x1 x2 y1 y2 Hx Hy.
  #[local] Instance phe_ropp : Proper (req ==> req) ropp :=
    fun x1 x2 Hx => g_inv_compat (r_add_group R) x1 x2 Hx.
  Add Ring phe_rr : (cr_rth R) (setoid (cr_sth R) (cr_ext R)).
  Add Ring phe_fr : (fld_rth F1) (setoid (fld_sth F1) (fld_ext F1)).

  Lemma phi_opp_hom : forall a : fld_car F1, req (phi (fld_opp F1 a)) (ropp (phi a)).
  Proof.
    intro a; destruct Hphi as [Hwd [Hadd [_ [H0 _]]]].
    assert (Ez : fld_eq F1 (fld_add F1 (fld_opp F1 a) a) (fld_0 F1)) by ring.
    pose proof (Hwd _ _ Ez) as Hz; rewrite Hadd, H0 in Hz.
    transitivity (radd (radd (phi (fld_opp F1 a)) (phi a)) (ropp (phi a)));
      [ring | rewrite Hz; ring].
  Qed.

  Lemma fld_to_ring_hom_inj : forall
    (eq_dec1 : forall x y : fld_car F1, {fld_eq F1 x y} + {~ fld_eq F1 x y}),
    ~ req r1 r0 ->
    forall a b : fld_car F1, req (phi a) (phi b) -> fld_eq F1 a b.
  Proof.
    intros eq_dec1 Hnt a b Hab.
    destruct Hphi as [Hwd [Hadd [Hmul [H0 H1]]]].
    destruct (eq_dec1 (fld_add F1 a (fld_opp F1 b)) (fld_0 F1)) as [Hz | Hnz].
    - transitivity (fld_add F1 (fld_add F1 a (fld_opp F1 b)) b); [ring | rewrite Hz; ring].
    - exfalso; apply Hnt.
      set (d := fld_add F1 a (fld_opp F1 b)) in *.
      assert (Hd0 : req (phi d) r0)
        by (unfold d; rewrite Hadd, phi_opp_hom, Hab; ring).
      pose proof (Hwd _ _ (f_inv_r F1 d Hnz)) as H1_eq.
      rewrite Hmul, Hd0, H1 in H1_eq; transitivity (rmul r0 (phi (f_inv F1 d))); [symmetry; exact H1_eq | ring].
  Qed.

  Lemma fp_eval_in_ring_wd : forall (f g : list (fld_car F1)) (x y : CR),
    fp_eq F1 f g -> req x y ->
    req (fp_eval_in_ring F1 R phi f x) (fp_eval_in_ring F1 R phi g y).
  Proof.
    destruct Hphi as [Hwd [_ [_ [H0 _]]]].
    assert (Hnil : forall h z, fp_eq F1 h [] -> req (fp_eval_in_ring F1 R phi h z) r0).
    { induction h as [|a h' IH]; intros z Hh; cbn [fp_eval_in_ring]; [reflexivity |].
      pose proof (Hh 0%nat) as Ha0; simpl in Ha0.
      rewrite (Hwd _ _ Ha0), H0, (IH z (fun k => Hh (S k))); ring. }
    induction f as [|a f' IH]; intros [|b g'] x y Hfg Hxy.
    - reflexivity.
    - symmetry; apply Hnil; symmetry; exact Hfg.
    - apply Hnil; exact Hfg.
    - cbn [fp_eval_in_ring].
      apply (g_op_compat (r_add_group R));
        [exact (Hwd _ _ (Hfg 0%nat))
        | apply (r_mul_compat R); [exact Hxy | exact (IH g' x y (fun k => Hfg (S k)) Hxy)]].
  Qed.

  Lemma fp_eval_in_ring_add : forall f g x,
    req (fp_eval_in_ring F1 R phi (fp_add F1 f g) x)
        (radd (fp_eval_in_ring F1 R phi f x) (fp_eval_in_ring F1 R phi g x)).
  Proof.
    destruct Hphi as [_ [Hadd [_ [H0 _]]]].
    induction f as [|a f' IH]; intros [|b g'] x; cbn [fp_add fp_eval_in_ring]; try ring.
    rewrite Hadd, (IH g' x); ring.
  Qed.

  Lemma fp_eval_in_ring_opp : forall f x,
    req (fp_eval_in_ring F1 R phi (fp_opp F1 f) x)
        (ropp (fp_eval_in_ring F1 R phi f x)).
  Proof.
    induction f as [|a f' IH]; intro x; cbn [fp_opp fp_eval_in_ring]; [ring |].
    rewrite phi_opp_hom, (IH x); ring.
  Qed.

  Lemma fp_eval_in_ring_scale : forall c f x,
    req (fp_eval_in_ring F1 R phi (fp_scale F1 c f) x)
        (rmul (phi c) (fp_eval_in_ring F1 R phi f x)).
  Proof.
    destruct Hphi as [_ [_ [Hmul [_ _]]]].
    intros c f; induction f as [|a f' IH]; intro x; cbn [fp_scale fp_eval_in_ring]; [ring |].
    rewrite Hmul, (IH x); ring.
  Qed.

  Lemma fp_eval_in_ring_mul : forall f g x,
    req (fp_eval_in_ring F1 R phi (fp_mul F1 f g) x)
        (rmul (fp_eval_in_ring F1 R phi f x) (fp_eval_in_ring F1 R phi g x)).
  Proof.
    destruct Hphi as [_ [_ [_ [H0 _]]]].
    induction f as [|a f' IH]; intros g x; cbn [fp_mul fp_eval_in_ring]; [ring |].
    rewrite fp_eval_in_ring_add, fp_eval_in_ring_scale; cbn [fp_eval_in_ring].
    rewrite H0, (IH g x); ring.
  Qed.

  Lemma root_in_ring_induces_hom : forall (P : list (fld_car F1))
    (eq_dec1 : forall u v : fld_car F1, {fld_eq F1 u v} + {~ fld_eq F1 u v})
    (Hirr : fp_irreducible F1 eq_dec1 P) (gamma : CR),
    req (fp_eval_in_ring F1 R phi P gamma) r0 ->
    is_fld_to_ring_hom (KronExt F1 eq_dec1 P Hirr) R
      (fun f => fp_eval_in_ring F1 R phi f gamma).
  Proof.
    intros P eq_dec1 Hirr gamma Hroot.
    destruct Hphi as [Hwd [Hadd [Hmul [H0 H1]]]].
    repeat split.
    - intros f g [q Hq].
      assert (Hsub : req (fp_eval_in_ring F1 R phi (fp_sub F1 f g) gamma) r0).
      { rewrite (fp_eval_in_ring_wd _ _ gamma gamma Hq (reflexivity gamma)),
                fp_eval_in_ring_mul, Hroot; ring. }
      unfold fp_sub in Hsub; rewrite fp_eval_in_ring_add, fp_eval_in_ring_opp in Hsub.
      transitivity (radd (radd (fp_eval_in_ring F1 R phi f gamma)
                               (ropp (fp_eval_in_ring F1 R phi g gamma)))
                         (fp_eval_in_ring F1 R phi g gamma)); [ring | rewrite Hsub; ring].
    - intros f g; apply fp_eval_in_ring_add.
    - intros f g; apply fp_eval_in_ring_mul.
    - reflexivity.
    - change (fld_1 (KronExt F1 eq_dec1 P Hirr)) with [fld_1 F1]; cbn [fp_eval_in_ring]; rewrite H1; ring.
  Qed.

End PolyHomEval.

Lemma q_ring_hom_iff_fld : forall (R : Ring) (phi : Q -> g_carrier (r_add_group R)),
  is_q_ring_hom R phi <-> is_fld_to_ring_hom Q_field R phi.
Proof. intros R phi; unfold is_q_ring_hom, is_fld_to_ring_hom; tauto. Qed.

Lemma qp_eval_ring_eq_fp : forall (R : Ring) (phi : Q -> g_carrier (r_add_group R))
  (p : QPoly) (x : g_carrier (r_add_group R)),
  qp_eval_ring R phi p x = fp_eval_in_ring Q_field R phi p x.
Proof.
  intros R phi p x; induction p as [|a p' IH]; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

(* ---- 4B.8: Quotient Algebra A = K[t]/(g1(t)) Powers & Preimage Extraction ---- *)

Definition alg_ring (K : SimpleNF) (g1 : list (fld_car (nf_field K))) : Ring :=
  KronRing (nf_field K) g1.

Definition alg_q_hom (K : SimpleNF) : Q -> list (fld_car (nf_field K)) :=
  fun q => [nf_iota_Q K q].

Fixpoint pows_from_A (K : SimpleNF) (g1 cur gamma : list (fld_car (nf_field K))) (cnt : nat)
  : list (list (fld_car (nf_field K))) :=
  match cnt with
  | 0%nat => []
  | S cnt' =>
      cur :: pows_from_A K g1
               (fp_rem (nf_field K) (nf_eq_dec K) (fp_mul (nf_field K) gamma cur) g1)
               gamma cnt'
  end.

Definition pows_in_A (K : SimpleNF) (g1 gamma : list (fld_car (nf_field K))) (cnt : nat)
  : list (list (fld_car (nf_field K))) :=
  pows_from_A K g1 [fld_1 (nf_field K)] gamma cnt.

Lemma length_pows_from_A : forall K g1 cur gamma cnt,
  length (pows_from_A K g1 cur gamma cnt) = cnt.
Proof.
  intros K g1 cur gamma cnt; revert cur; induction cnt as [|cnt' IH]; intro cur; simpl; [reflexivity | f_equal; apply IH].
Qed.

Section AlgRingProps.
  Variable K : SimpleNF.
  Local Notation F := (nf_field K).
  #[local] Instance arp_feq : Equivalence (fld_eq F) := fld_sth F.
  #[local] Instance arp_fadd : Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_add F) := Radd_ext (fld_ext F).
  #[local] Instance arp_fmul : Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_mul F) := Rmul_ext (fld_ext F).
  #[local] Instance arp_fopp : Proper (fld_eq F ==> fld_eq F) (fld_opp F) := Ropp_ext (fld_ext F).
  Add Ring arp_fr : (fld_rth F) (setoid (fld_sth F) (fld_ext F)).
  #[local] Instance arp_peq : Equivalence (fp_eq F) := fp_sth F.
  #[local] Instance arp_padd : Proper (fp_eq F ==> fp_eq F ==> fp_eq F) (fp_add F) := Radd_ext (fp_ext F).
  #[local] Instance arp_pmul : Proper (fp_eq F ==> fp_eq F ==> fp_eq F) (fp_mul F) := Rmul_ext (fp_ext F).
  #[local] Instance arp_popp : Proper (fp_eq F ==> fp_eq F) (fp_opp F) := Ropp_ext (fp_ext F).
  Add Ring arp_pr : (fp_rth F) (setoid (fp_sth F) (fp_ext F)).

  Lemma alg_q_hom_spec : forall g1 : list (fld_car F),
    is_q_ring_hom (alg_ring K g1) (alg_q_hom K).
  Proof.
    intro g1.
    destruct (nf_iota_is_hom K) as [Hwd [Hadd [Hmul [H0 [H1 _]]]]].
    repeat split.
    - intros a b Hab; apply fp_eq_implies_kron; intros [|i]; simpl; [exact (Hwd a b Hab) | destruct i; reflexivity].
    - intros a b; apply fp_eq_implies_kron; intros [|i]; simpl; [exact (Hadd a b) | destruct i; reflexivity].
    - intros a b; apply fp_eq_implies_kron; unfold alg_ring, alg_q_hom;
      cbn [r_mul KronRing fp_mul fp_scale fp_add]; intros [|i]; cbn [fp_coeff];
      [rewrite (Hmul a b); ring | destruct i; cbn [fp_coeff]; reflexivity].
    - apply fp_eq_implies_kron; intros [|i]; simpl; [exact H0 | destruct i; reflexivity].
    - apply fp_eq_implies_kron; intros [|i]; simpl; [exact H1 | destruct i; reflexivity].
  Qed.

  Lemma alg_ring_nontrivial : forall g1 : list (fld_car F),
    (2 <= fp_len F (nf_eq_dec K) g1)%nat ->
    ~ g_eq (r_add_group (alg_ring K g1))
           (r_one (alg_ring K g1))
           (g_id (r_add_group (alg_ring K g1))).
  Proof.
    intros g1 Hg2 H10.
    change (kron_eq F g1 [fld_1 F] []) in H10.
    assert (Hdm_pos : (0 < nf_dim K * pred (fp_len F (nf_eq_dec K) g1))%nat)
      by (pose proof (nf_dim_pos K); nia).
    pose proof (proj1 (alg_vec_zero_iff K g1 [fld_1 F] Hg2) H10 0%nat Hdm_pos) as Hz0.
    pose proof (alg_vec_one_entry0 K g1 Hg2) as Ho0.
    lra.
  Qed.

  Lemma alg_vec_lin_comb_eval : forall
    (g1 gamma : list (fld_car F)) (c : QPoly) (cnt idx : nat),
    (2 <= fp_len F (nf_eq_dec K) g1)%nat ->
    (length c <= cnt)%nat ->
    (idx < nf_dim K * pred (fp_len F (nf_eq_dec K) g1))%nat ->
    qv_lin_comb c (map (alg_vec K g1) (pows_in_A K g1 gamma cnt)) idx ==
    qv_nth (alg_vec K g1 (qp_eval_ring (alg_ring K g1) (alg_q_hom K) c gamma)) idx.
  Proof.
    intros g1 gamma c cnt idx Hg2 Hlen Hidx.
    assert (Hgen : forall (cs : QPoly) (cur : list (fld_car F)) (k : nat),
      (length cs <= k)%nat ->
      qv_lin_comb cs (map (alg_vec K g1) (pows_from_A K g1 cur gamma k)) idx ==
      qv_nth (alg_vec K g1 (fp_mul F cur (qp_eval_ring (alg_ring K g1) (alg_q_hom K) cs gamma))) idx).
    { induction cs as [|a cs' IH]; intros cur k Hlk.
      - cbn [qv_lin_comb qp_eval_ring]; simpl.
        assert (Hz0 : kron_eq F g1 (fp_mul F cur []) []) by (exists []; ring).
        symmetry; exact (proj1 (alg_vec_zero_iff K g1 _ Hg2) Hz0 idx Hidx).
      - destruct k as [|k']; [simpl in Hlk; lia |].
        cbn [pows_from_A map qv_lin_comb qp_eval_ring].
        set (nxt := fp_rem F (nf_eq_dec K) (fp_mul F gamma cur) g1).
        rewrite (IH nxt k' ltac:(simpl in Hlk; lia)).
        pose proof (kron_rem_equiv F (nf_eq_dec K) g1 (fp_mul F gamma cur) ltac:(lia)) as Hrem_eq.
        fold nxt in Hrem_eq.
        set (ev := qp_eval_ring (alg_ring K g1) (alg_q_hom K) cs' gamma).
        assert (Hkr : kron_eq F g1
          (fp_mul F cur (fp_add F [nf_iota_Q K a] (fp_mul F gamma ev)))
          (fp_add F (fp_scale F (nf_iota_Q K a) cur) (fp_mul F nxt ev))).
        { apply (kron_eq_trans F g1) with (fp_add F (fp_mul F cur [nf_iota_Q K a]) (fp_mul F (fp_mul F gamma cur) ev)).
          - apply fp_eq_implies_kron; ring.
          - apply kron_add_compat.
            + apply fp_eq_implies_kron; rewrite fp_mul_comm; intro s; cbn [fp_mul];
              rewrite fp_coeff_add, !fp_coeff_scale; destruct s; cbn [fp_coeff]; ring.
            + exact (kron_mul_compat F g1 _ _ ev ev Hrem_eq (kron_eq_refl F g1 ev)). }
        rewrite (alg_vec_compat K g1 Hg2 _ _ idx Hkr Hidx).
        destruct (alg_vec_linear K g1 Hg2 (fp_scale F (nf_iota_Q K a) cur) (fp_mul F nxt ev) a idx Hidx) as [Hadd _].
        destruct (alg_vec_linear K g1 Hg2 cur [] a idx Hidx) as [_ Hsc].
        rewrite Hadd, Hsc; reflexivity. }
    unfold pows_in_A; rewrite (Hgen c [fld_1 F] cnt Hlen).
    apply (alg_vec_compat K g1 Hg2); [apply fp_eq_implies_kron; ring | exact Hidx].
  Qed.

End AlgRingProps.

(* ---- 4B.9: Trager Annihilator, Factor Scan & Primitive Element Extraction ---- *)

Definition alg_mu (K : SimpleNF) (g1 gamma : list (fld_car (nf_field K))) : QPoly :=
  let D := (nf_dim K * pred (fp_len (nf_field K) (nf_eq_dec K) g1))%nat in
  min_dep_poly D (map (alg_vec K g1) (pows_in_A K g1 gamma (S D))).

Lemma alg_mu_annihilates : forall (K : SimpleNF) (g1 gamma : list (fld_car (nf_field K))),
  let F := nf_field K in
  let D := (nf_dim K * pred (fp_len F (nf_eq_dec K) g1))%nat in
  (2 <= fp_len F (nf_eq_dec K) g1)%nat ->
  let mu := alg_mu K g1 gamma in
  (2 <= qp_len mu)%nat /\
  (qp_deg mu <= D)%nat /\
  qp_coeff mu (qp_deg mu) == 1 /\
  kron_eq F g1 (qp_eval_ring (alg_ring K g1) (alg_q_hom K) mu gamma) [].
Proof.
  intros K g1 gamma F D Hg2 mu.
  assert (HD_pos : (0 < D)%nat) by (unfold D; pose proof (nf_dim_pos K); nia).
  unfold mu, alg_mu; fold F D.
  cbn [pows_in_A pows_from_A map].
  set (rest := map (alg_vec K g1)
    (pows_from_A K g1 (fp_rem F (nf_eq_dec K) (fp_mul F gamma [fld_1 F]) g1) gamma D)).
  assert (Hlen_rest : (D <= length rest)%nat)
    by (unfold rest; rewrite length_map, length_pows_from_A; lia).
  assert (Hnz0 : exists i0 : nat, (i0 < D)%nat /\ ~ qv_nth (alg_vec K g1 [fld_1 F]) i0 == 0).
  { exists 0%nat; split; [exact HD_pos | unfold F; pose proof (alg_vec_one_entry0 K g1 Hg2); lra]. }
  destruct (min_dep_poly_nonconst D (alg_vec K g1 [fld_1 F]) rest Hlen_rest Hnz0)
    as [H2 [Hdeg [Hmon Hann]]].
  set (c := min_dep_poly D (alg_vec K g1 [fld_1 F] :: rest)) in *.
  destruct (min_dep_poly_spec D (alg_vec K g1 [fld_1 F] :: rest) ltac:(cbn [length]; lia))
    as [_ [Hlen_c _]].
  fold c in Hlen_c.
  split; [exact H2 | split; [exact Hdeg | split; [exact Hmon |]]].
  apply (proj2 (alg_vec_zero_iff K g1 _ Hg2)).
  intros idx Hidx; fold F D in Hidx.
  pose proof (alg_vec_lin_comb_eval K g1 gamma c (S D) idx Hg2 Hlen_c Hidx) as Hlc.
  exact (Qeq_trans _ _ _ (Qeq_sym _ _ Hlc) (Hann idx Hidx)).
Qed.

Inductive FactorScanResult (T : Type) : Type :=
| FSR_ProperSplit : T -> FactorScanResult T
| FSR_IrredRoot   : QPoly -> FactorScanResult T
| FSR_Fallback    : FactorScanResult T.
Arguments FSR_ProperSplit {_} _.
Arguments FSR_IrredRoot {_} _.
Arguments FSR_Fallback {_}.

Fixpoint alg_scan_factors (K : SimpleNF)
  (g1 gamma : list (fld_car (nf_field K))) (qs : list QPoly)
  : FactorScanResult (list (fld_car (nf_field K))) :=
  let F := nf_field K in
  let lg := fp_len F (nf_eq_dec K) g1 in
  match qs with
  | [] => FSR_Fallback
  | Qj :: qs' =>
      let Sj := qp_eval_ring (alg_ring K g1) (alg_q_hom K) Qj gamma in
      let ug := fp_monic_F F (nf_eq_dec K) (fst (fst (fp_egcd F (nf_eq_dec K) g1 Sj))) in
      let lu := fp_len F (nf_eq_dec K) ug in
      if ((2 <=? lu)%nat && (lu <? lg)%nat)%bool then FSR_ProperSplit ug
      else if (lu =? lg)%nat then FSR_IrredRoot Qj
      else alg_scan_factors K g1 gamma qs'
  end.

Lemma qp_deg_prod_list_ge : forall (Qj : QPoly) (qs : list QPoly),
  In Qj qs ->
  Forall (fun q => fp_irreducible Q_field Qeq_dec q /\ qp_coeff q (pred (qp_len q)) == 1) qs ->
  (qp_len Qj <= qp_len (qp_prod_list qs))%nat.
Proof.
  intros Qj qs HIn Hall.
  assert (Hpos_prod : forall l : list QPoly,
    Forall (fun q => fp_irreducible Q_field Qeq_dec q /\ qp_coeff q (pred (qp_len q)) == 1) l ->
    (1 <= qp_len (qp_prod_list l))%nat).
  { induction l as [|f l' IH]; intro Hl; cbn [qp_prod_list].
    - assert (Hl1 : qp_len [1%Q] = 1%nat).
      { apply Nat.le_antisymm.
        - apply (fp_len_le_iff Q_field Qeq_dec); intros [|i] Hi; [lia | simpl; destruct i; reflexivity].
        - destruct (qp_len [1%Q]) as [|d] eqn:E; [| lia].
          pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec [1%Q]) E 0%nat) as H0; simpl in H0; qfld_norm; lra. }
      lia.
    - inversion Hl as [|? ? [Hf_irr _] Hl']; subst.
      pose proof (proj1 Hf_irr) as Hf2; pose proof (IH Hl') as Hp1.
      destruct (qp_len f) as [|df] eqn:Ef; [lia |].
      destruct (qp_len (qp_prod_list l')) as [|dp] eqn:Ep; [lia |].
      pose proof (fp_len_mul_nonzero Q_field Qeq_dec f (qp_prod_list l') df dp Ef Ep) as Hml.
      change (fp_mul Q_field) with qp_mul in Hml; lia. }
  induction qs as [|f qs' IH]; [inversion HIn |].
  inversion Hall as [|? ? [Hf_irr _] Hqs']; subst.
  pose proof (proj1 Hf_irr) as Hf2; pose proof (Hpos_prod qs' Hqs') as Hpr1.
  cbn [qp_prod_list].
  destruct (qp_len f) as [|df] eqn:Ef; [lia |].
  destruct (qp_len (qp_prod_list qs')) as [|dp] eqn:Ep; [lia |].
  pose proof (fp_len_mul_nonzero Q_field Qeq_dec f (qp_prod_list qs') df dp Ef Ep) as Hml.
  change (fp_mul Q_field) with qp_mul in Hml.
  destruct HIn as [<- | HIn']; [lia | pose proof (IH HIn' Hqs'); lia].
Qed.

Section ScanSpec.
  Variable K : SimpleNF.
  Local Notation F := (nf_field K).
  #[local] Instance ssp_feq : Equivalence (fld_eq F) := fld_sth F.
  #[local] Instance ssp_fadd : Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_add F) := Radd_ext (fld_ext F).
  #[local] Instance ssp_fmul : Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_mul F) := Rmul_ext (fld_ext F).
  #[local] Instance ssp_fopp : Proper (fld_eq F ==> fld_eq F) (fld_opp F) := Ropp_ext (fld_ext F).
  Add Ring ssp_fr : (fld_rth F) (setoid (fld_sth F) (fld_ext F)).
  #[local] Instance ssp_peq : Equivalence (fp_eq F) := fp_sth F.
  #[local] Instance ssp_padd : Proper (fp_eq F ==> fp_eq F ==> fp_eq F) (fp_add F) := Radd_ext (fp_ext F).
  #[local] Instance ssp_pmul : Proper (fp_eq F ==> fp_eq F ==> fp_eq F) (fp_mul F) := Rmul_ext (fp_ext F).
  #[local] Instance ssp_popp : Proper (fp_eq F ==> fp_eq F) (fp_opp F) := Ropp_ext (fp_ext F).
  #[local] Instance ssp_pscale : Proper (fld_eq F ==> fp_eq F ==> fp_eq F) (fp_scale F) := fp_scale_proper F.
  Add Ring ssp_pr : (fp_rth F) (setoid (fp_sth F) (fp_ext F)).

  Lemma alg_scan_factors_spec : forall
    (g1 gamma : list (fld_car F)) (qs : list QPoly),
    (2 <= fp_len F (nf_eq_dec K) g1)%nat ->
    Forall (fun q => fp_irreducible Q_field Qeq_dec q /\ qp_coeff q (pred (qp_len q)) == 1) qs ->
    kron_eq F g1 (qp_eval_ring (alg_ring K g1) (alg_q_hom K) (qp_prod_list qs) gamma) [] ->
    match alg_scan_factors K g1 gamma qs with
    | FSR_ProperSplit ug =>
        (2 <= fp_len F (nf_eq_dec K) ug)%nat /\
        (fp_len F (nf_eq_dec K) ug < fp_len F (nf_eq_dec K) g1)%nat /\
        fp_divides F ug g1
    | FSR_IrredRoot Ps =>
        In Ps qs /\
        fp_irreducible Q_field Qeq_dec Ps /\
        qp_coeff Ps (pred (qp_len Ps)) == 1 /\
        kron_eq F g1 (qp_eval_ring (alg_ring K g1) (alg_q_hom K) Ps gamma) []
    | FSR_Fallback => False
    end.
  Proof.
    intros g1 gamma qs Hg2 Hall Hprod.
    pose proof (alg_q_hom_spec K g1) as Hqhom.
    pose proof (nf_nontrivial K) as HntF.
    induction qs as [|Qj qs' IH]; cbn [alg_scan_factors qp_prod_list] in *.
    - apply (alg_ring_nontrivial K g1 Hg2).
      cbn [qp_eval_ring] in Hprod; unfold alg_ring in Hprod |- *; cbn [r_add_group g_eq g_op r_mul r_one g_id KronRing KronGroup] in Hprod |- *.
      apply (kron_eq_trans F g1) with (fp_add F (alg_q_hom K 1) (fp_mul F gamma [])); [| exact Hprod].
      apply fp_eq_implies_kron; transitivity (alg_q_hom K 1);
      [unfold alg_q_hom, nf_iota_Q, kron_of; reflexivity | ring].
    - inversion Hall as [|? ? [HQj_irr HQj_mon] Hqs']; subst.
      set (Sj := qp_eval_ring (alg_ring K g1) (alg_q_hom K) Qj gamma : list (fld_car F)).
      pose proof (fp_egcd_spec F (nf_eq_dec K) g1 Sj) as Heg.
      destruct (fp_egcd F (nf_eq_dec K) g1 Sj) as [[g0 u0] v0] eqn:Eeg; cbn [fst].
      destruct Heg as [Hbez [Hdiv_g1 [Hdiv_Sj Hpos_g0]]].
      assert (Hg0_pos : (1 <= fp_len F (nf_eq_dec K) g0)%nat) by (apply Hpos_g0; left; lia).
      destruct (fp_monic_F_spec F (nf_eq_dec K) g0 HntF Hg0_pos)
        as [_ [Hug_len [_ [_ [cg [Hcg_nz Hg0_sc]]]]]].
      set (ug := fp_monic_F F (nf_eq_dec K) g0) in *.
      assert (Hug_div_g1 : fp_divides F ug g1).
      { destruct Hdiv_g1 as [kg Hkg]; exists (fp_scale F cg kg).
        rewrite Hkg, Hg0_sc, (fp_mul_comm F kg (fp_scale F cg ug)),
                fp_scale_mul_l, (fp_mul_comm F ug kg), <- fp_scale_mul_l; reflexivity. }
      assert (Hug_le_g1 : (fp_len F (nf_eq_dec K) ug <= fp_len F (nf_eq_dec K) g1)%nat).
      { destruct Hug_div_g1 as [ku Hku].
        destruct (fp_len F (nf_eq_dec K) ku) as [|dku] eqn:Eku.
        - exfalso; pose proof (proj1 (fp_len_zero_iff F (nf_eq_dec K) ku) Eku) as Hku0.
          assert (Hg10 : fp_eq F g1 []) by (rewrite Hku, Hku0; ring).
          pose proof (proj2 (fp_len_zero_iff F (nf_eq_dec K) g1) Hg10); lia.
        - destruct (fp_len F (nf_eq_dec K) ug) as [|dug] eqn:Eug; [lia |].
          pose proof (fp_len_mul_nonzero F (nf_eq_dec K) ku ug dku dug Eku Eug) as Hml.
          rewrite <- (fp_len_compat F (nf_eq_dec K) _ _ Hku) in Hml; lia. }
      destruct (((2 <=? fp_len F (nf_eq_dec K) ug)%nat &&
                 (fp_len F (nf_eq_dec K) ug <? fp_len F (nf_eq_dec K) g1)%nat)%bool) eqn:Eprop.
      + apply andb_true_iff in Eprop; destruct Eprop as [E2 Elt].
        apply Nat.leb_le in E2; apply Nat.ltb_lt in Elt; repeat split; assumption.
      + destruct ((fp_len F (nf_eq_dec K) ug =? fp_len F (nf_eq_dec K) g1)%nat) eqn:Eeq.
        * apply Nat.eqb_eq in Eeq.
          split; [left; reflexivity | split; [exact HQj_irr | split; [exact HQj_mon |]]].
          assert (Hg0_len : fp_len F (nf_eq_dec K) g0 = fp_len F (nf_eq_dec K) g1) by lia.
          pose proof (fp_divides_same_len F (nf_eq_dec K) g0 g1 HntF ltac:(lia) Hg0_len Hdiv_g1) as [k1 Hk1].
          destruct Hdiv_Sj as [k2 Hk2]; fold Sj; exists (fp_mul F k2 k1).
          transitivity Sj; [ring | rewrite Hk2, Hk1; ring].
        * apply andb_false_iff in Eprop; apply Nat.eqb_neq in Eeq.
          assert (Hg0_1 : fp_len F (nf_eq_dec K) g0 = 1%nat)
            by (destruct Eprop as [E2 | Elt]; [apply Nat.leb_gt in E2 | apply Nat.ltb_ge in Elt]; lia).
          assert (Hrest0 : kron_eq F g1 (qp_eval_ring (alg_ring K g1) (alg_q_hom K) (qp_prod_list qs') gamma) []).
          { pose proof (qp_eval_ring_mul (alg_ring K g1) (alg_q_hom K) Hqhom Qj (qp_prod_list qs') gamma) as Hmul_ev.
            change (g_eq (r_add_group (alg_ring K g1))) with (kron_eq F g1) in Hmul_ev.
            change (r_mul (alg_ring K g1)) with (fp_mul F) in Hmul_ev.
            set (Rest := qp_eval_ring (alg_ring K g1) (alg_q_hom K) (qp_prod_list qs') gamma : list (fld_car F)) in *.
            assert (Hdiv_prod : fp_divides F g1 (fp_mul F Sj Rest)).
            { assert (Hz : kron_eq F g1 (fp_mul F Sj Rest) [])
                by (apply (kron_eq_trans F g1) with (qp_eval_ring (alg_ring K g1) (alg_q_hom K) (qp_mul Qj (qp_prod_list qs')) gamma);
                    [apply kron_eq_sym; exact Hmul_ev | exact Hprod]).
              destruct Hz as [qp Hqp]; exists qp.
              transitivity (fp_sub F (fp_mul F Sj Rest) []); [ring | exact Hqp]. }
            assert (Heg1 : fp_len F (nf_eq_dec K) (fst (fst (fp_egcd F (nf_eq_dec K) g1 Sj))) = 1%nat)
              by (rewrite Eeg; cbn [fst]; exact Hg0_1).
            destruct (fp_coprime_gauss F (nf_eq_dec K) g1 Sj Rest Heg1 Hdiv_prod) as [qr Hqr].
            fold Rest; exists qr; transitivity Rest; [ring | exact Hqr]. }
          specialize (IH Hqs' Hrest0).
          destruct (alg_scan_factors K g1 gamma qs') as [ug' | Ps |]; [exact IH | | exact IH].
          destruct IH as [HIn' Hrest']; split; [right; exact HIn' | exact Hrest'].
  Qed.

End ScanSpec.

(* ---- 4B.10: Good-Shift Preimage Extraction & Bad-Shift Non-Surjectivity ---- *)

Definition shift_gamma (K : SimpleNF) (s : nat) : list (fld_car (nf_field K)) :=
  [qp_scale (- inject_Z (Z.of_nat s)) [0; 1]; [1]].

Section ShiftAnalysis.
  Variable K : SimpleNF.
  Local Notation F := (nf_field K).
  Local Notation M := (nf_poly K).
  Local Notation d := (nf_dim K).
  Variable g1 : list (fld_car F).
  Hypothesis Hg2 : (2 <= fp_len F (nf_eq_dec K) g1)%nat.
  Local Notation m := (pred (fp_len F (nf_eq_dec K) g1)).
  Local Notation D := (d * m)%nat.
  Local Notation A := (alg_ring K g1).

  Variable s : nat.
  Local Notation gamma_s := (shift_gamma K s).
  Local Notation theta_A := ([[0; 1%Q]] : list (fld_car F)).
  Local Notation t_A := ([fld_0 F; fld_1 F] : list (fld_car F)).

  Variable Ps : QPoly.
  Hypothesis HPs_irr : fp_irreducible Q_field Qeq_dec Ps.
  Hypothesis HPs_mon : qp_coeff Ps (pred (qp_len Ps)) == 1.
  Hypothesis HPs_root : kron_eq F g1 (qp_eval_ring A (alg_q_hom K) Ps gamma_s) [].

  Definition Ks_nf : SimpleNF := mkSimpleNF Ps HPs_irr HPs_mon.
  Local Notation Fs := (nf_field Ks_nf).
  Local Notation ks := (pred (qp_len Ps)).
  Definition phi_s (u : fld_car Fs) : list (fld_car F) :=
    qp_eval_ring A (alg_q_hom K) u gamma_s.

  #[local] Instance sa_feq : Equivalence (fld_eq F) := fld_sth F.
  #[local] Instance sa_fadd : Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_add F) := Radd_ext (fld_ext F).
  #[local] Instance sa_fmul : Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_mul F) := Rmul_ext (fld_ext F).
  #[local] Instance sa_fopp : Proper (fld_eq F ==> fld_eq F) (fld_opp F) := Ropp_ext (fld_ext F).
  Add Ring sa_fr : (fld_rth F) (setoid (fld_sth F) (fld_ext F)).
  #[local] Instance sa_peq : Equivalence (fp_eq F) := fp_sth F.
  #[local] Instance sa_padd : Proper (fp_eq F ==> fp_eq F ==> fp_eq F) (fp_add F) := Radd_ext (fp_ext F).
  #[local] Instance sa_pmul : Proper (fp_eq F ==> fp_eq F ==> fp_eq F) (fp_mul F) := Rmul_ext (fp_ext F).
  #[local] Instance sa_popp : Proper (fp_eq F ==> fp_eq F) (fp_opp F) := Ropp_ext (fp_ext F).
  #[local] Instance sa_pscale : Proper (fld_eq F ==> fp_eq F ==> fp_eq F) (fp_scale F) := fp_scale_proper F.
  Add Ring sa_pr : (fp_rth F) (setoid (fp_sth F) (fp_ext F)).

  #[local] Instance sa_fseq : Equivalence (fld_eq Fs) := fld_sth Fs.
  #[local] Instance sa_fsadd : Proper (fld_eq Fs ==> fld_eq Fs ==> fld_eq Fs) (fld_add Fs) := Radd_ext (fld_ext Fs).
  #[local] Instance sa_fsmul : Proper (fld_eq Fs ==> fld_eq Fs ==> fld_eq Fs) (fld_mul Fs) := Rmul_ext (fld_ext Fs).
  #[local] Instance sa_fsopp : Proper (fld_eq Fs ==> fld_eq Fs) (fld_opp Fs) := Ropp_ext (fld_ext Fs).
  Add Ring sa_fsr : (fld_rth Fs) (setoid (fld_sth Fs) (fld_ext Fs)).

  #[local] Instance sa_aeq : Equivalence (kron_eq F g1) := cr_sth A.
  #[local] Instance sa_aadd : Proper (kron_eq F g1 ==> kron_eq F g1 ==> kron_eq F g1) (fp_add F) :=
    fun x1 x2 Hx y1 y2 Hy => kron_add_compat F g1 x1 x2 y1 y2 Hx Hy.
  #[local] Instance sa_amul : Proper (kron_eq F g1 ==> kron_eq F g1 ==> kron_eq F g1) (fp_mul F) :=
    fun x1 x2 Hx y1 y2 Hy => kron_mul_compat F g1 x1 x2 y1 y2 Hx Hy.
  #[local] Instance sa_aopp : Proper (kron_eq F g1 ==> kron_eq F g1) (fp_opp F) :=
    fun x1 x2 Hx => kron_opp_compat F g1 x1 x2 Hx.
  Add Ring sa_ar : (cr_rth A) (setoid (cr_sth A) (cr_ext A)).

  Lemma phi_s_is_hom : is_fld_to_ring_hom Fs A phi_s.
  Proof.
    pose proof (proj1 (q_ring_hom_iff_fld A (alg_q_hom K)) (alg_q_hom_spec K g1)) as Hqh.
    assert (Hr : g_eq (r_add_group A) (fp_eval_in_ring Q_field A (alg_q_hom K) Ps gamma_s) (g_id (r_add_group A))).
    { rewrite <- qp_eval_ring_eq_fp; exact HPs_root. }
    pose proof (root_in_ring_induces_hom Q_field A (alg_q_hom K) Hqh Ps Qeq_dec HPs_irr gamma_s Hr) as Hhom.
    unfold Fs, Ks_nf, nf_field, phi_s; simpl nf_poly.
    destruct Hhom as [Hwd [Hadd [Hmul [H0 H1]]]].
    repeat split; intros; rewrite ?qp_eval_ring_eq_fp; auto.
  Qed.

  Lemma phi_s_inj : forall u v : fld_car Fs,
    kron_eq F g1 (phi_s u) (phi_s v) -> fld_eq Fs u v.
  Proof.
    intros u v Huv.
    exact (fld_to_ring_hom_inj Fs A phi_s phi_s_is_hom (nf_eq_dec Ks_nf)
             (alg_ring_nontrivial K g1 Hg2) u v Huv).
  Qed.

  Lemma phi_s_q : forall q : Q, kron_eq F g1 (phi_s (nf_iota_Q Ks_nf q)) (alg_q_hom K q).
  Proof.
    intro q; unfold phi_s, nf_iota_Q, kron_of; cbn [qp_eval_ring].
    change (g_op (r_add_group A)) with (fp_add F); change (r_mul A) with (fp_mul F);
    change (g_id (r_add_group A)) with (@nil (fld_car F)); apply fp_eq_implies_kron; ring.
  Qed.

  Lemma phi_s_x : kron_eq F g1 (phi_s [0; 1]) gamma_s.
  Proof.
    unfold phi_s; cbn [qp_eval_ring].
    change (g_op (r_add_group A)) with (fp_add F); change (r_mul A) with (fp_mul F);
    change (g_id (r_add_group A)) with (@nil (fld_car F));
    change (r_one A) with [fld_1 F].
    destruct (alg_q_hom_spec K g1) as [_ [_ [_ [H0 H1]]]].
    change (g_eq (r_add_group A)) with (kron_eq F g1) in H0, H1.
    change (g_id (r_add_group A)) with (@nil (fld_car F)) in H0.
    change (r_one A) with [fld_1 F] in H1.
    rewrite H0, H1; apply fp_eq_implies_kron; ring.
  Qed.

  Lemma phi_s_eval_Q : forall (p : QPoly) (u : fld_car Fs),
    kron_eq F g1 (phi_s (fp_eval_ext Q_field Fs (nf_iota_Q Ks_nf) p u))
                 (qp_eval_ring A (alg_q_hom K) p (phi_s u)).
  Proof.
    induction p as [|a p' IH]; intro u; cbn [fp_eval_ext qp_eval_ring]; [reflexivity |].
    destruct phi_s_is_hom as [_ [Hadd [Hmul _]]].
    change (g_eq (r_add_group A)) with (kron_eq F g1) in Hadd, Hmul.
    change (g_op (r_add_group A)) with (fp_add F) in *;
    change (r_mul A) with (fp_mul F) in *.
    rewrite Hadd, Hmul, phi_s_q, (IH u); reflexivity.
  Qed.

  Lemma qp_eval_theta_A : forall f : QPoly,
    kron_eq F g1 (qp_eval_ring A (alg_q_hom K) f theta_A) [f].
  Proof.
    induction f as [|a f' IH]; cbn [qp_eval_ring].
    - apply fp_eq_implies_kron; intros [|i]; cbn [fp_coeff]; reflexivity.
    - change (g_op (r_add_group A)) with (fp_add F); change (r_mul A) with (fp_mul F).
      rewrite IH; apply fp_eq_implies_kron.
      unfold alg_q_hom, nf_iota_Q, kron_of; cbn [fp_mul fp_scale fp_add].
      intros [|i]; cbn [fp_coeff].
      + change (fld_add F) with (fp_add Q_field); change (fld_mul F) with (fp_mul Q_field);
        change (fld_0 F) with (@nil (fld_car Q_field)).
        apply fp_eq_implies_kron; intro j; cbn [fp_mul];
        rewrite !fp_coeff_add, !fp_coeff_scale; destruct j as [|j']; cbn [fp_coeff];
        [qfld_norm; nra
        | rewrite !fp_coeff_add, !fp_coeff_scale; destruct j'; cbn [fp_coeff]; qfld_norm; nra].
      + destruct i; cbn [fp_coeff]; reflexivity.
  Qed.

  Lemma fp_eval_t_A_id : forall h : list (fld_car F),
    kron_eq F g1 (fp_eval_in_ring F A (kron_of F) h t_A) h.
  Proof.
    induction h as [|c h' IH]; cbn [fp_eval_in_ring]; [reflexivity |].
    change (g_op (r_add_group A)) with (fp_add F); change (r_mul A) with (fp_mul F).
    rewrite IH; apply fp_eq_implies_kron.
    unfold kron_of; cbn [fp_mul]; intros [|i]; rewrite !fp_coeff_add, !fp_coeff_scale; cbn [fp_coeff].
    - ring.
    - rewrite !fp_coeff_add, !fp_coeff_scale; destruct i; cbn [fp_coeff]; ring.
  Qed.

  Lemma gamma_plus_s_theta : forall u0 : fld_car Fs,
    kron_eq F g1 (phi_s u0) theta_A ->
    kron_eq F g1 (phi_s (qp_add [0; 1] (qp_scale (inject_Z (Z.of_nat s)) u0))) t_A.
  Proof.
    intros u0 Hu0.
    destruct phi_s_is_hom as [Hwd [Hadd [Hmul _]]].
    change (g_eq (r_add_group A)) with (kron_eq F g1) in Hwd, Hadd, Hmul.
    change (g_op (r_add_group A)) with (fp_add F) in *; change (r_mul A) with (fp_mul F) in *.
    assert (Hsc_eq : fld_eq Fs (qp_scale (inject_Z (Z.of_nat s)) u0)
                               (fld_mul Fs (nf_iota_Q Ks_nf (inject_Z (Z.of_nat s))) u0)).
    { apply fp_eq_implies_kron; intro i; unfold nf_iota_Q, kron_of, qp_scale;
      change (fld_mul Fs) with (fp_mul Q_field); cbn [fp_mul];
      rewrite fp_coeff_add, !fp_coeff_scale; destruct i; cbn [fp_coeff]; qfld_norm; nra. }
    change qp_add with (fld_add Fs).
    rewrite Hadd, phi_s_x, (Hwd _ _ Hsc_eq), Hmul, phi_s_q, Hu0.
    apply fp_eq_implies_kron; unfold shift_gamma, alg_q_hom, nf_iota_Q, kron_of, qp_scale.
    intros [|[|i]]; cbn [fp_add fp_mul fp_scale fp_coeff];
      change (fld_add F) with (fp_add Q_field); change (fld_mul F) with (fp_mul Q_field);
      change (fld_0 F) with (@nil (fld_car Q_field)); change (fld_1 F) with [1%Q].
    - apply fp_eq_implies_kron; intros [|[|j]]; cbn [fp_add fp_mul fp_scale fp_coeff]; qfld_norm; try nra;
      destruct j; cbn [fp_coeff]; qfld_norm; nra.
    - apply fp_eq_implies_kron; intros [|j]; cbn [fp_add fp_mul fp_scale fp_coeff]; qfld_norm;
      [nra | destruct j; cbn [fp_coeff]; qfld_norm; nra].
    - destruct i; cbn [fp_coeff]; reflexivity.
  Qed.

  (** ★ GOOD SHIFT EXTRACTION (when deg Ps = d * m):
      Produces theta' and alpha' in Fs embedding K -> Fs and solving g1(alpha') = 0! *)
  Theorem alg_good_shift_extract :
    ks = D ->
    let c_th := min_dep_poly D (alg_vec K g1 (fp_opp F theta_A) :: map (alg_vec K g1) (pows_in_A K g1 gamma_s D)) in
    let theta' := qp_qred (qp_scale (/ hd 0 c_th) (tl c_th)) in
    let alpha' := qp_qred (qp_add [0; 1] (qp_scale (inject_Z (Z.of_nat s)) theta')) in
    let kappa := fun f : fld_car F => fp_eval_ext Q_field Fs (nf_iota_Q Ks_nf) f theta' in
    is_field_hom F Fs kappa /\
    fld_eq Fs (fp_eval_ext F Fs kappa g1 alpha') (fld_0 Fs).
  Proof.
    intros Hks_eq; cbv zeta.
    assert (HD_pos : (1 <= D)%nat) by (pose proof (nf_dim_pos K); nia).
    set (vs := alg_vec K g1 (fp_opp F theta_A) :: map (alg_vec K g1) (pows_in_A K g1 gamma_s D)).
    assert (Hlen_vs : (S D <= length vs)%nat)
      by (unfold vs, pows_in_A; cbn [length]; rewrite length_map, length_pows_from_A; lia).
    set (c_th := min_dep_poly D vs).
    destruct (min_dep_poly_spec D vs Hlen_vs) as [Hc1 [Hc_le [Hc_last Hc_ann]]].
    fold c_th in Hc1, Hc_le, Hc_last, Hc_ann; clearbody c_th.
    destruct c_th as [|c0 ctl]; [simpl in Hc1; lia |]; cbn [hd tl] in *.
    set (theta' := qp_qred (qp_scale (/ c0) ctl)).
    set (alpha' := qp_qred (qp_add [0; 1] (qp_scale (inject_Z (Z.of_nat s)) theta'))).
    set (kappa := fun f : fld_car F => fp_eval_ext Q_field Fs (nf_iota_Q Ks_nf) f theta').
    (* Relation in A: c0 * (-theta_A) + phi_s ctl =_A 0 *)
    assert (Hrel_A : kron_eq F g1 (fp_add F (fp_scale F (nf_iota_Q K c0) (fp_opp F theta_A)) (phi_s ctl)) []).
    { apply (proj2 (alg_vec_zero_iff K g1 _ Hg2)); intros idx Hidx.
      destruct (alg_vec_linear K g1 Hg2 (fp_scale F (nf_iota_Q K c0) (fp_opp F theta_A)) (phi_s ctl) c0 idx Hidx) as [Hadd _].
      destruct (alg_vec_linear K g1 Hg2 (fp_opp F theta_A) [] c0 idx Hidx) as [_ Hsc].
      rewrite Hadd, Hsc.
      unfold phi_s; rewrite <- (alg_vec_lin_comb_eval K g1 gamma_s ctl D idx Hg2 ltac:(simpl in Hc_le; lia) Hidx).
      pose proof (Hc_ann idx Hidx) as Ha0; unfold vs in Ha0; cbn [qv_lin_comb] in Ha0; exact Ha0. }
    (* Prove ~ c0 == 0 via injectivity of phi_s and deg ctl < deg Ps! *)
    assert (Hc0_nz : ~ c0 == 0).
    { intro Hc0_0.
      assert (Hctl_ne : ctl <> [])
        by (intro E; subst ctl; simpl in Hc_last; lra).
      assert (Hlast_ctl : last ctl 0 == 1)
        by (destruct ctl; [congruence | exact Hc_last]).
      assert (Hsc0 : kron_eq F g1 (fp_scale F (nf_iota_Q K c0) (fp_opp F theta_A)) []).
      { destruct (nf_iota_is_hom K) as [Hiwd [_ [_ [Hi0 _]]]].
        assert (Hz : fld_eq F (nf_iota_Q K c0) (fld_0 F))
          by (transitivity (nf_iota_Q K 0); [exact (Hiwd _ _ Hc0_0) | exact Hi0]).
        apply fp_eq_implies_kron; rewrite (fp_scale_proper F _ _ Hz _ _ (fp_eq_refl F _));
        intros [|[|i]]; cbn [fp_opp fp_scale fp_coeff]; ring. }
      assert (Hphi_ctl0 : kron_eq F g1 (phi_s ctl) (phi_s [])).
      { unfold phi_s at 2; cbn [qp_eval_ring]; change (g_id (r_add_group A)) with (@nil (fld_car F)).
        transitivity (fp_add F (fp_scale F (nf_iota_Q K c0) (fp_opp F theta_A)) (phi_s ctl));
          [rewrite Hsc0; apply fp_eq_implies_kron; ring | exact Hrel_A]. }
      pose proof (phi_s_inj ctl [] Hphi_ctl0) as Hctl_fs0.
      change (kron_eq Q_field Ps ctl []) in Hctl_fs0.
      (* ctl has length <= D = ks < qp_len Ps AND last ctl 0 == 1 => 1 <= qp_len ctl < qp_len Ps! *)
      assert (Hctl_len_le : (qp_len ctl <= D)%nat).
      { apply (fp_len_le_iff Q_field Qeq_dec); intros i Hi.
        apply (fp_coeff_ge_len Q_field); change (@length (fld_car Q_field) ctl) with (length ctl); simpl in Hc_le; lia. }
      assert (Hctl_pos : (1 <= qp_len ctl)%nat).
      { destruct (qp_len ctl) as [|dctl] eqn:Ectl; [| lia].
        exfalso; destruct (length ctl) as [|l'] eqn:Elc; [destruct ctl; simpl in *; congruence |].
        assert (Hnth_last : qp_coeff ctl l' = last ctl 0).
        { clear -Elc; revert l' Elc; induction ctl as [|x xs IH]; intros l' Elc; simpl in Elc; [lia |].
          destruct xs as [|y ys]; [simpl in Elc; assert (l' = 0)%nat by lia; subst l'; reflexivity |].
          destruct l' as [|l'']; [simpl in Elc; lia | exact (IH l'' ltac:(simpl in *; lia))]. }
        pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec ctl) Ectl l') as Hzl.
        cbn [fp_coeff] in Hzl; qfld_norm; rewrite Hnth_last in Hzl; lra. }
      destruct Hctl_fs0 as [q0 Hq0].
      destruct (qp_len q0) as [|dq0] eqn:Eq0.
      - pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec q0) Eq0) as Hq0z.
        assert (Hz : qp_eq ctl []) by (transitivity (fp_sub Q_field ctl []); [qp_ring | rewrite Hq0, Hq0z; qp_ring]).
        pose proof (proj2 (fp_len_zero_iff Q_field Qeq_dec ctl) Hz); lia.
      - set (lPs := qp_len Ps); assert (EPs : qp_len Ps = lPs) by reflexivity; clearbody lPs.
        destruct lPs as [|dPs]; [pose proof (proj1 HPs_irr); lia |].
        pose proof (fp_len_mul_nonzero Q_field Qeq_dec q0 Ps dq0 dPs Eq0 EPs) as Hml.
        assert (Hsub_eq : qp_len (fp_sub Q_field ctl []) = qp_len ctl)
          by (apply (fp_len_compat Q_field Qeq_dec); qp_ring).
        rewrite <- (fp_len_compat Q_field Qeq_dec _ _ Hq0), Hsub_eq in Hml; rewrite EPs in Hks_eq; simpl pred in Hks_eq; lia. }
    (* Now phi_s theta' =_A theta_A! *)
    assert (Hth_eq : kron_eq F g1 (phi_s theta') theta_A).
    { pose proof (alg_q_hom_spec K g1) as Hqh.
      assert (Hth_qred : fld_eq Fs theta' (qp_scale (/ c0) ctl))
        by (apply fp_eq_implies_kron, qp_qred_eq).
      destruct phi_s_is_hom as [Hwd _].
      change (g_eq (r_add_group A)) with (kron_eq F g1) in Hwd.
      rewrite (Hwd _ _ Hth_qred); unfold phi_s.
      rewrite (qp_eval_ring_scale A (alg_q_hom K) Hqh (/ c0) ctl gamma_s).
      change (r_mul A) with (fp_mul F); fold (phi_s ctl).
      assert (Hctl_eq : kron_eq F g1 (phi_s ctl) (fp_scale F (nf_iota_Q K c0) theta_A)).
      { transitivity (fp_add F (fp_add F (fp_scale F (nf_iota_Q K c0) (fp_opp F theta_A)) (phi_s ctl))
                               (fp_scale F (nf_iota_Q K c0) theta_A)).
        - apply fp_eq_implies_kron; intro i; rewrite !fp_coeff_add, !fp_coeff_scale; destruct i as [|[|i']]; cbn [fp_opp fp_coeff]; ring.
        - rewrite Hrel_A; apply fp_eq_implies_kron; ring. }
      rewrite Hctl_eq.
      apply fp_eq_implies_kron; unfold alg_q_hom, nf_iota_Q, kron_of.
      intros [|i]; cbn [fp_mul fp_scale fp_add fp_coeff];
        change (fld_add F) with (fp_add Q_field); change (fld_mul F) with (fp_mul Q_field);
        change (fld_0 F) with (@nil (fld_car Q_field)).
      - apply fp_eq_implies_kron; intros [|[|j]]; cbn [fp_add fp_mul fp_scale fp_coeff]; qfld_norm;
        [field; exact Hc0_nz | field; exact Hc0_nz | destruct j; cbn [fp_coeff]; qfld_norm; field; exact Hc0_nz].
      - destruct i; cbn [fp_coeff]; reflexivity. }
    (* And phi_s alpha' =_A t_A! *)
    assert (Hal_eq : kron_eq F g1 (phi_s alpha') t_A).
    { destruct phi_s_is_hom as [Hwd _]; change (g_eq (r_add_group A)) with (kron_eq F g1) in Hwd.
      assert (Hal_qred : fld_eq Fs alpha' (qp_add [0; 1] (qp_scale (inject_Z (Z.of_nat s)) theta')))
        by (apply fp_eq_implies_kron, qp_qred_eq).
      rewrite (Hwd _ _ Hal_qred); exact (gamma_plus_s_theta theta' Hth_eq). }
    (* M(theta') = 0 in Fs via phi_s_inj! *)
    assert (HM_th : fld_eq Fs (fp_eval_ext Q_field Fs (nf_iota_Q Ks_nf) M theta') (fld_0 Fs)).
    { apply phi_s_inj.
      rewrite phi_s_eval_Q, (qp_eval_ring_wd A (alg_q_hom K) (alg_q_hom_spec K g1) M M _ _ (fp_eq_refl Q_field M) Hth_eq),
              qp_eval_theta_A.
      change (fld_0 Fs) with (@nil Q); unfold phi_s; cbn [qp_eval_ring];
      change (g_id (r_add_group A)) with (@nil (fld_car F)).
      apply fp_eq_implies_kron; intros [|i]; cbn [fp_coeff];
      [change (fld_0 F) with (@nil (fld_car Q_field)); exists [1%Q]; qp_ring
      | destruct i; cbn [fp_coeff]; reflexivity]. }
    destruct (root_induces_kron_hom Fs (nf_iota_Q Ks_nf) (nf_iota_is_hom Ks_nf) (nf_nontrivial Ks_nf)
                M (nf_irr K) theta' HM_th) as [Hkappa_hom _].
    fold kappa in Hkappa_hom; split; [exact Hkappa_hom |].
    (* Show phi_s (kappa f) =_A [f] for all f : fld_car F, hence phi_s (eval kappa g1 alpha') =_A g1 =_A 0! *)
    assert (Hphi_kap : forall f : fld_car F, kron_eq F g1 (phi_s (kappa f)) [f]).
    { intro f; unfold kappa; rewrite phi_s_eval_Q,
        (qp_eval_ring_wd A (alg_q_hom K) (alg_q_hom_spec K g1) f f _ _ (fp_eq_refl Q_field f) Hth_eq).
      exact (qp_eval_theta_A f). }
    apply phi_s_inj.
    assert (Hev_g : forall h : list (fld_car F),
      kron_eq F g1 (phi_s (fp_eval_ext F Fs kappa h alpha'))
                   (fp_eval_in_ring F A (kron_of F) h (phi_s alpha'))).
    { induction h as [|a h' IH]; cbn [fp_eval_ext fp_eval_in_ring]; [reflexivity |].
      destruct phi_s_is_hom as [_ [Hadd [Hmul _]]].
      change (g_eq (r_add_group A)) with (kron_eq F g1) in Hadd, Hmul;
      change (g_op (r_add_group A)) with (fp_add F) in *; change (r_mul A) with (fp_mul F) in *.
      rewrite Hadd, Hmul, (Hphi_kap a), IH; reflexivity. }
    assert (Hkron_hom : is_fld_to_ring_hom F A (kron_of F)).
    { unfold is_fld_to_ring_hom; cbv zeta;
      change (g_eq (r_add_group A)) with (kron_eq F g1);
      change (g_op (r_add_group A)) with (fp_add F);
      change (r_mul A) with (fp_mul F);
      change (g_id (r_add_group A)) with (@nil (fld_car F));
      change (r_one A) with [fld_1 F];
      repeat split; intros; apply fp_eq_implies_kron; unfold kron_of; intros [|i];
      cbn [fp_add fp_mul fp_scale fp_coeff]; try ring; try assumption; destruct i; cbn [fp_coeff]; reflexivity. }
    rewrite (Hev_g g1),
            (fp_eval_in_ring_wd F A (kron_of F) Hkron_hom g1 g1 _ _ (fp_eq_refl F g1) Hal_eq),
            fp_eval_t_A_id.
    change (fld_0 Fs) with (@nil Q); unfold phi_s; cbn [qp_eval_ring];
    change (g_id (r_add_group A)) with (@nil (fld_car F)); exists [fld_1 F]; ring.
  Qed.

End ShiftAnalysis.

(* ---- 4B.11: Bad-Shift Non-Surjectivity (ks < d * m => theta_A not in im phi_s) ---- *)

Section BadShiftNonSurj.
  Variable K : SimpleNF.
  Local Notation F := (nf_field K).
  Local Notation M := (nf_poly K).
  Local Notation d := (nf_dim K).
  Variable g1 : list (fld_car F).
  Hypothesis Hg2 : (2 <= fp_len F (nf_eq_dec K) g1)%nat.
  Local Notation m := (pred (fp_len F (nf_eq_dec K) g1)).
  Local Notation D := (d * m)%nat.
  Local Notation A := (alg_ring K g1).

  Variable s : nat.
  Local Notation gamma_s := (shift_gamma K s).
  Local Notation theta_A := ([[0; 1%Q]] : list (fld_car F)).
  Local Notation t_A := ([fld_0 F; fld_1 F] : list (fld_car F)).

  Variable Ps : QPoly.
  Hypothesis HPs_irr : fp_irreducible Q_field Qeq_dec Ps.
  Hypothesis HPs_mon : qp_coeff Ps (pred (qp_len Ps)) == 1.
  Hypothesis HPs_root : kron_eq F g1 (qp_eval_ring A (alg_q_hom K) Ps gamma_s) [].

  Local Notation Ks := (Ks_nf Ps HPs_irr HPs_mon).
  Local Notation Fs := (nf_field Ks).
  Local Notation ks := (pred (qp_len Ps)).
  Local Notation phis := (phi_s K g1 s Ps HPs_irr HPs_mon).

  #[local] Instance bs_feq : Equivalence (fld_eq F) := fld_sth F.
  #[local] Instance bs_fadd : Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_add F) := Radd_ext (fld_ext F).
  #[local] Instance bs_fmul : Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_mul F) := Rmul_ext (fld_ext F).
  #[local] Instance bs_fopp : Proper (fld_eq F ==> fld_eq F) (fld_opp F) := Ropp_ext (fld_ext F).
  Add Ring bs_fr : (fld_rth F) (setoid (fld_sth F) (fld_ext F)).
  #[local] Instance bs_peq : Equivalence (fp_eq F) := fp_sth F.
  #[local] Instance bs_padd : Proper (fp_eq F ==> fp_eq F ==> fp_eq F) (fp_add F) := Radd_ext (fp_ext F).
  #[local] Instance bs_pmul : Proper (fp_eq F ==> fp_eq F ==> fp_eq F) (fp_mul F) := Rmul_ext (fp_ext F).
  #[local] Instance bs_popp : Proper (fp_eq F ==> fp_eq F) (fp_opp F) := Ropp_ext (fp_ext F).
  #[local] Instance bs_pscale : Proper (fld_eq F ==> fp_eq F ==> fp_eq F) (fp_scale F) := fp_scale_proper F.
  Add Ring bs_pr : (fp_rth F) (setoid (fp_sth F) (fp_ext F)).

  #[local] Instance bs_fseq : Equivalence (fld_eq Fs) := fld_sth Fs.
  #[local] Instance bs_fsadd : Proper (fld_eq Fs ==> fld_eq Fs ==> fld_eq Fs) (fld_add Fs) := Radd_ext (fld_ext Fs).
  #[local] Instance bs_fsmul : Proper (fld_eq Fs ==> fld_eq Fs ==> fld_eq Fs) (fld_mul Fs) := Rmul_ext (fld_ext Fs).
  #[local] Instance bs_fsopp : Proper (fld_eq Fs ==> fld_eq Fs) (fld_opp Fs) := Ropp_ext (fld_ext Fs).
  Add Ring bs_fsr : (fld_rth Fs) (setoid (fld_sth Fs) (fld_ext Fs)).

  #[local] Instance bs_aeq : Equivalence (kron_eq F g1) := cr_sth A.
  #[local] Instance bs_aadd : Proper (kron_eq F g1 ==> kron_eq F g1 ==> kron_eq F g1) (fp_add F) :=
    fun x1 x2 Hx y1 y2 Hy => kron_add_compat F g1 x1 x2 y1 y2 Hx Hy.
  #[local] Instance bs_amul : Proper (kron_eq F g1 ==> kron_eq F g1 ==> kron_eq F g1) (fp_mul F) :=
    fun x1 x2 Hx y1 y2 Hy => kron_mul_compat F g1 x1 x2 y1 y2 Hx Hy.
  #[local] Instance bs_aopp : Proper (kron_eq F g1 ==> kron_eq F g1) (fp_opp F) :=
    fun x1 x2 Hx => kron_opp_compat F g1 x1 x2 Hx.

  Fixpoint fs_pow (x : fld_car Fs) (n : nat) : fld_car Fs :=
    match n with
    | 0%nat => fld_1 Fs
    | S n' => fld_mul Fs x (fs_pow x n')
    end.

  Definition q_monom (r0 : nat) : QPoly := repeat 0 r0 ++ [1].
  Definition kt_monom (j r0 : nat) : list (fld_car F) :=
    repeat ([] : fld_car F) j ++ [q_monom r0].

  Lemma phis_pow_u0 : forall (u0 : fld_car Fs) (r0 : nat),
    kron_eq F g1 (phis u0) theta_A ->
    kron_eq F g1 (phis (fs_pow u0 r0)) [q_monom r0].
  Proof.
    intros u0 r0 Hu0.
    destruct (phi_s_is_hom K g1 s Ps HPs_irr HPs_mon HPs_root) as [_ [_ [Hmul [_ H1]]]].
    change (g_eq (r_add_group A)) with (kron_eq F g1) in Hmul, H1;
    change (r_mul A) with (fp_mul F) in Hmul; change (r_one A) with [fld_1 F] in H1.
    induction r0 as [|r0' IH]; cbn [fs_pow].
    - cbn [q_monom repeat app]; exact H1.
    - change (q_monom (S r0')) with (0 :: q_monom r0').
      rewrite Hmul, Hu0, IH.
      apply fp_eq_implies_kron; intros [|i]; cbn [fp_mul fp_scale fp_add fp_coeff].
      + change (fld_add F) with (fp_add Q_field); change (fld_mul F) with (fp_mul Q_field);
        change (fld_0 F) with (@nil (fld_car Q_field)).
        apply fp_eq_implies_kron; intro k; cbn [fp_mul];
        rewrite !fp_coeff_add, !fp_coeff_scale; destruct k as [|k']; cbn [fp_coeff];
        [qfld_norm; nra | rewrite !fp_coeff_add, !fp_coeff_scale; destruct k'; cbn [fp_coeff]; qfld_norm; nra].
      + destruct i; cbn [fp_coeff]; reflexivity.
  Qed.

  Lemma phis_kt_monom : forall (u0 : fld_car Fs) (j r0 : nat),
    kron_eq F g1 (phis u0) theta_A ->
    let t0 := qp_add [0; 1] (qp_scale (inject_Z (Z.of_nat s)) u0) in
    kron_eq F g1 (phis (fld_mul Fs (fs_pow t0 j) (fs_pow u0 r0))) (kt_monom j r0).
  Proof.
    intros u0 j r0 Hu0 t0.
    pose proof (gamma_plus_s_theta K g1 s Ps HPs_irr HPs_mon HPs_root u0 Hu0) as Ht0; fold t0 in Ht0.
    destruct (phi_s_is_hom K g1 s Ps HPs_irr HPs_mon HPs_root) as [_ [_ [Hmul [_ H1]]]].
    change (g_eq (r_add_group A)) with (kron_eq F g1) in Hmul, H1;
    change (r_mul A) with (fp_mul F) in Hmul; change (r_one A) with [fld_1 F] in H1.
    assert (Ht_pow : forall k : nat,
      kron_eq F g1 (fp_mul F (phis (fs_pow t0 k)) [q_monom r0]) (kt_monom k r0)).
    { induction k as [|k' IH]; cbn [fs_pow].
      - cbn [kt_monom repeat app]; rewrite H1; apply fp_eq_implies_kron; ring.
      - change (kt_monom (S k') r0) with (fld_0 F :: kt_monom k' r0).
        rewrite Hmul, Ht0.
        transitivity (fp_mul F t_A (kt_monom k' r0)).
        + transitivity (fp_mul F t_A (fp_mul F (phis (fs_pow t0 k')) [q_monom r0]));
            [apply fp_eq_implies_kron; ring | exact (kron_mul_compat F g1 _ _ _ _ (kron_eq_refl F g1 _) IH)].
        + apply fp_eq_implies_kron; cbn [fp_mul]; intro i;
          rewrite !fp_coeff_add, !fp_coeff_scale; destruct i as [|i']; cbn [fp_coeff];
          [ring | rewrite !fp_coeff_add, !fp_coeff_scale; destruct i'; cbn [fp_coeff]; ring]. }
    rewrite Hmul, (phis_pow_u0 u0 r0 Hu0); exact (Ht_pow j).
  Qed.

  Lemma alg_vec_kt_monom : forall (j r0 idx' : nat),
    (j < m)%nat -> (r0 < d)%nat -> (idx' < D)%nat ->
    qv_nth (alg_vec K g1 (kt_monom j r0)) idx' ==
    (if Nat.eq_dec idx' (j * d + r0) then 1 else 0).
  Proof.
    intros j r0 idx' Hj Hr0 Hidx'.
    assert (Hd1 : (1 <= d)%nat) by apply nf_dim_pos.
    assert (HM1 : (1 <= qp_len M)%nat) by (pose proof (proj1 (nf_irr K)); lia).
    set (j' := Nat.div idx' d); set (r0' := Nat.modulo idx' d).
    assert (Hmod' : (r0' < d)%nat) by (unfold r0'; apply Nat.mod_upper_bound; lia).
    assert (Hdiv' : idx' = (j' * d + r0')%nat) by (unfold j', r0'; rewrite Nat.mul_comm; apply Nat.div_mod; lia).
    assert (Hj'_lt : (j' < m)%nat) by nia.
    rewrite Hdiv', (alg_vec_entry K g1 (kt_monom j r0) j' r0' Hj'_lt Hmod').
    assert (Hkt_len : (fp_len F (nf_eq_dec K) (kt_monom j r0) < fp_len F (nf_eq_dec K) g1)%nat).
    { apply Nat.le_lt_trans with (S j); [| lia].
      apply fp_len_le_iff; intros i Hi; apply fp_coeff_ge_len;
      unfold kt_monom; rewrite length_app, repeat_length; simpl; lia. }
    pose proof (fp_rem_unique_F K g1 Hg2 (kt_monom j r0) (kt_monom j r0) (kron_eq_refl F g1 _) Hkt_len j') as Hrem_j'.
    rewrite (qp_rem_compat_M K g1 Hg2 _ _ r0' Hrem_j').
    assert (Hkt_c : fp_coeff F (kt_monom j r0) j' = (if Nat.eq_dec j' j then q_monom r0 else [])).
    { clearbody j'; clear -K; unfold kt_monom; revert j'; induction j as [|j0 IH]; intros [|j']; cbn [repeat app fp_coeff];
        [reflexivity | destruct j'; reflexivity | reflexivity |].
      rewrite (IH j'); destruct (Nat.eq_dec j' j0); destruct (Nat.eq_dec (S j') (S j0)); try lia; reflexivity. }
    rewrite Hkt_c; clearbody j'.
    destruct (Nat.eq_dec j' j) as [Ej | Hnj].
    - subst j'.
      (* qp_rem (q_monom r0) M == q_monom r0 since length (q_monom r0) = S r0 <= d < qp_len M! *)
      assert (Hqm_lt : (qp_len (q_monom r0) < qp_len M)%nat).
      { apply Nat.le_lt_trans with (S r0); [| unfold d, nf_dim in Hr0; lia].
        apply (fp_len_le_iff Q_field Qeq_dec); intros i Hi; apply (fp_coeff_ge_len Q_field);
        change (@length (fld_car Q_field) (q_monom r0)) with (length (q_monom r0));
        unfold q_monom; rewrite length_app, repeat_length; simpl; lia. }
      pose proof (kron_rem_equiv Q_field Qeq_dec M (q_monom r0) HM1) as [qk Hqk].
      pose proof (fp_rem_len_lt Q_field Qeq_dec (q_monom r0) M HM1) as HremM_lt.
      assert (HsubM : (qp_len (fp_sub Q_field (q_monom r0) (qp_rem (q_monom r0) M)) < qp_len M)%nat)
        by (eapply Nat.le_lt_trans; [apply fp_len_add_le | rewrite fp_len_opp; lia]).
      assert (Hqm_rem : qp_eq (qp_rem (q_monom r0) M) (q_monom r0)).
      { destruct (qp_len qk) as [|dqk] eqn:Eqk.
        - pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec qk) Eqk) as Hqk0.
          assert (Hz : qp_eq (fp_sub Q_field (q_monom r0) (qp_rem (q_monom r0) M)) [])
            by (rewrite Hqk, Hqk0; qp_ring).
          symmetry; transitivity (fp_add Q_field (fp_sub Q_field (q_monom r0) (qp_rem (q_monom r0) M))
                                                 (qp_rem (q_monom r0) M)); [qp_ring | rewrite Hz; qp_ring].
        - exfalso; set (lM := qp_len M); assert (EM : qp_len M = lM) by reflexivity; clearbody lM;
          destruct lM as [|dM]; [lia |].
          pose proof (fp_len_mul_nonzero Q_field Qeq_dec qk M dqk dM Eqk EM) as Hml.
          rewrite <- (fp_len_compat Q_field Qeq_dec _ _ Hqk) in Hml; lia. }
      rewrite (Hqm_rem r0').
      assert (Hqm_c : qp_coeff (q_monom r0) r0' = (if Nat.eq_dec r0' r0 then 1 else 0)).
      { clearbody r0'; clear -K; unfold q_monom, qp_coeff; revert r0'; induction r0 as [|r1 IH]; intros [|r0']; cbn [repeat app fp_coeff];
          [reflexivity | destruct r0'; reflexivity | reflexivity |].
        rewrite (IH r0'); destruct (Nat.eq_dec r0' r1); destruct (Nat.eq_dec (S r0') (S r1)); try lia; reflexivity. }
      change (fp_coeff Q_field) with qp_coeff; rewrite Hqm_c.
      destruct (Nat.eq_dec r0' r0); destruct (Nat.eq_dec (j * d + r0') (j * d + r0)); try lia; reflexivity.
    - destruct (Nat.eq_dec (j' * d + r0') (j * d + r0)) as [Ebad | _]; [nia |].
      destruct (qp_rem_linear M [] [] 0 r0' HM1) as [_ Hsc0].
      assert (En0 : qp_scale 0 (@nil Q) = []) by reflexivity.
      rewrite <- En0 at 1; rewrite Hsc0; lra.
  Qed.

  Fixpoint fs_lin_comb (cs : QPoly) (ws : list (fld_car Fs)) : fld_car Fs :=
    match cs, ws with
    | c :: cs', w :: ws' => fld_add Fs (qp_scale c w) (fs_lin_comb cs' ws')
    | _, _ => fld_0 Fs
    end.

  Theorem theta_not_in_im_of_lt_dim :
    (ks < D)%nat ->
    ~ (exists u0 : fld_car Fs, kron_eq F g1 (phis u0) theta_A).
  Proof.
    intros Hlt [u0 Hu0].
    assert (Hd1 : (1 <= d)%nat) by apply nf_dim_pos.
    assert (HPs1 : (1 <= qp_len Ps)%nat) by (pose proof (proj1 HPs_irr); lia).
    set (t0 := qp_add [0; 1] (qp_scale (inject_Z (Z.of_nat s)) u0)).
    set (w := fun idx : nat => fld_mul Fs (fs_pow t0 (Nat.div idx d)) (fs_pow u0 (Nat.modulo idx d))).
    set (fs_vec := fun u : fld_car Fs => map (qp_coeff (qp_rem u Ps)) (seq 0 ks)).
    set (ws := map w (seq 0 (S ks))).
    assert (Hlen_fsv : (S ks <= length (map fs_vec ws))%nat)
      by (unfold ws; rewrite !length_map, length_seq; lia).
    destruct (min_dep_poly_spec ks (map fs_vec ws) Hlen_fsv) as [Hc1 [Hc_le [Hc_last Hc_ann]]].
    set (c := min_dep_poly ks (map fs_vec ws)) in *; clearbody c.
    (* Step 1: fs_lin_comb c ws = 0 in Fs! *)
    assert (Hlc_fs : forall (cs : QPoly) (us : list (fld_car Fs)) (r : nat),
      (r < ks)%nat ->
      qv_lin_comb cs (map fs_vec us) r == qp_coeff (qp_rem (fs_lin_comb cs us) Ps) r).
    { induction cs as [|a cs' IH]; intros [|u us'] r Hr; cbn [qv_lin_comb map fs_lin_comb].
      - destruct (qp_rem_linear Ps [] [] 0 r HPs1) as [_ Hs0]; cbn [qp_scale fp_scale] in Hs0; symmetry; rewrite Hs0; lra.
      - destruct (qp_rem_linear Ps [] [] 0 r HPs1) as [_ Hs0]; cbn [qp_scale fp_scale] in Hs0; symmetry; rewrite Hs0; lra.
      - destruct (qp_rem_linear Ps [] [] 0 r HPs1) as [_ Hs0]; cbn [qp_scale fp_scale] in Hs0; symmetry; rewrite Hs0; lra.
      - unfold fs_vec at 1; unfold qv_nth at 1; rewrite (qv_nth_map_seq (qp_coeff (qp_rem u Ps)) ks 0 r Hr); simpl Nat.add.
        rewrite (IH us' r Hr).
        change (fld_add Fs) with qp_add.
        destruct (qp_rem_linear Ps (qp_scale a u) (fs_lin_comb cs' us') a r HPs1) as [Hadd _].
        destruct (qp_rem_linear Ps u [] a r HPs1) as [_ Hsc].
        rewrite Hadd, Hsc; lra. }
    assert (Hfs0 : fld_eq Fs (fs_lin_comb c ws) (fld_0 Fs)).
    { change (kron_eq Q_field Ps (fs_lin_comb c ws) []).
      apply (proj2 (kron_zero_iff_rem_zero Q_field Qeq_dec Ps _ HPs1)).
      intro r; cbn [fp_coeff]; qfld_norm.
      destruct (Nat.lt_ge_cases r ks) as [Hr_lt | Hr_ge].
      - rewrite <- (Hlc_fs c ws r Hr_lt); exact (Hc_ann r Hr_lt).
      - pose proof (fp_rem_len_lt Q_field Qeq_dec (fs_lin_comb c ws) Ps HPs1) as Hrl.
        exact (proj1 (fp_len_le_iff Q_field Qeq_dec (qp_rem (fs_lin_comb c ws) Ps) ks)
                 ltac:(lia) r Hr_ge). }
    (* Step 2: Apply phis and evaluate alg_vec at idx0 = pred (length c) < S ks <= D! *)
    destruct (length c) as [|idx0] eqn:Elc; [lia |].
    assert (Hidx0_lt : (idx0 < D)%nat) by lia.
    destruct (phi_s_is_hom K g1 s Ps HPs_irr HPs_mon HPs_root) as [Hwd [Hadd [Hmul [H0 _]]]].
    change (g_eq (r_add_group A)) with (kron_eq F g1) in Hwd, Hadd, Hmul, H0;
    change (g_op (r_add_group A)) with (fp_add F) in *; change (r_mul A) with (fp_mul F) in *;
    change (g_id (r_add_group A)) with (@nil (fld_car F)) in H0.
    assert (Hphis0 : kron_eq F g1 (phis (fs_lin_comb c ws)) [])
      by (rewrite (Hwd _ _ Hfs0); exact H0).
    pose proof (proj1 (alg_vec_zero_iff K g1 _ Hg2) Hphis0 idx0 Hidx0_lt) as Hz_idx0.
    (* Compute qv_nth (alg_vec K g1 (phis (fs_lin_comb c ws))) idx0 = qp_coeff c idx0 = last c 0 == 1! *)
    assert (Hvec_sum : forall (cs : QPoly) (start cnt : nat),
      (length cs <= cnt)%nat -> (start + cnt <= D)%nat ->
      qv_nth (alg_vec K g1 (phis (fs_lin_comb cs (map w (seq start cnt))))) idx0 ==
      (if ((start <=? idx0)%nat && (idx0 <? start + cnt)%nat)%bool
       then qp_coeff cs (idx0 - start)%nat else 0)).
    { induction cs as [|a cs' IH]; intros start cnt Hcs_cnt Hst_D.
      - cbn [fs_lin_comb].
        pose proof (proj1 (alg_vec_zero_iff K g1 _ Hg2) H0 idx0 Hidx0_lt) as Hz.
        rewrite Hz; destruct ((start <=? idx0)%nat && (idx0 <? start + cnt)%nat)%bool;
        [destruct (idx0 - start)%nat; reflexivity | reflexivity].
      - destruct cnt as [|cnt']; [simpl in Hcs_cnt; lia |].
        cbn [seq map fs_lin_comb].
        assert (Hsc_w : fld_eq Fs (qp_scale a (w start)) (fld_mul Fs (nf_iota_Q Ks a) (w start))).
        { apply fp_eq_implies_kron; intro i; unfold nf_iota_Q, kron_of, qp_scale;
          change (fld_mul Fs) with (fp_mul Q_field); cbn [fp_mul];
          rewrite fp_coeff_add, !fp_coeff_scale; destruct i; cbn [fp_coeff]; qfld_norm; nra. }
        assert (Hterm : kron_eq F g1 (phis (fld_add Fs (qp_scale a (w start))
                                                       (fs_lin_comb cs' (map w (seq (S start) cnt')))))
          (fp_add F (fp_scale F (nf_iota_Q K a) (kt_monom (Nat.div start d) (Nat.modulo start d)))
                    (phis (fs_lin_comb cs' (map w (seq (S start) cnt')))))).
        { rewrite Hadd, (Hwd _ _ Hsc_w), Hmul, (phi_s_q K g1 s Ps HPs_irr HPs_mon a).
          apply kron_add_compat; [| reflexivity].
          unfold w, t0; rewrite (phis_kt_monom u0 (Nat.div start d) (Nat.modulo start d) Hu0).
          apply fp_eq_implies_kron; intro i; unfold alg_q_hom; cbn [fp_mul];
          rewrite fp_coeff_add, !fp_coeff_scale; destruct i; cbn [fp_coeff]; ring. }
        rewrite (alg_vec_compat K g1 Hg2 _ _ idx0 Hterm Hidx0_lt).
        destruct (alg_vec_linear K g1 Hg2
                    (fp_scale F (nf_iota_Q K a) (kt_monom (Nat.div start d) (Nat.modulo start d)))
                    (phis (fs_lin_comb cs' (map w (seq (S start) cnt')))) a idx0 Hidx0_lt) as [Hva _].
        destruct (alg_vec_linear K g1 Hg2
                    (kt_monom (Nat.div start d) (Nat.modulo start d)) [] a idx0 Hidx0_lt) as [_ Hvs].
        rewrite Hva, Hvs, (IH (S start) cnt' ltac:(simpl in Hcs_cnt; lia) ltac:(lia)).
        assert (Hst_lt : (start < D)%nat) by lia.
        assert (Hrmod : (Nat.modulo start d < d)%nat) by (apply Nat.mod_upper_bound; lia).
        assert (Hjdiv : (Nat.div start d < m)%nat)
          by (pose proof (Nat.div_mod start d ltac:(lia)); nia).
        rewrite (alg_vec_kt_monom (Nat.div start d) (Nat.modulo start d) idx0 Hjdiv Hrmod Hidx0_lt).
        replace (Nat.div start d * d + Nat.modulo start d)%nat with start
          by (rewrite Nat.mul_comm; apply Nat.div_mod; lia).
        destruct (Nat.eq_dec idx0 start) as [Est | Hnst].
        + assert (Es0 : (S start <=? idx0)%nat = false) by (apply Nat.leb_gt; lia).
          assert (El0 : (start <=? idx0)%nat = true) by (apply Nat.leb_le; lia).
          assert (Et0 : (idx0 <? start + S cnt')%nat = true) by (apply Nat.ltb_lt; lia).
          rewrite Es0, El0, Et0; subst idx0; replace (start - start)%nat with 0%nat by lia; cbn [andb qp_coeff fp_coeff]; nra.
        + destruct (start <=? idx0)%nat eqn:E1; cbn [andb].
          * apply Nat.leb_le in E1.
            assert (Es1 : (S start <=? idx0)%nat = true) by (apply Nat.leb_le; lia); rewrite Es1.
            assert (Et_eq : (idx0 <? S start + cnt')%nat = (idx0 <? start + S cnt')%nat)
              by (f_equal; lia); rewrite Et_eq.
            destruct (idx0 <? start + S cnt')%nat; cbn [andb]; [| nra].
            replace (idx0 - start)%nat with (S (idx0 - S start))%nat by lia; cbn [qp_coeff fp_coeff]; nra.
          * apply Nat.leb_gt in E1.
            assert (Es2 : (S start <=? idx0)%nat = false) by (apply Nat.leb_gt; lia); rewrite Es2; cbn [andb]; nra. }
    pose proof (Hvec_sum c 0%nat (S ks) ltac:(lia) ltac:(lia)) as Hvs0.
    fold ws in Hvs0.
    replace ((0 <=? idx0)%nat && (idx0 <? 0 + S ks)%nat)%bool with true in Hvs0
      by (symmetry; apply andb_true_iff; split; [apply Nat.leb_le; lia | apply Nat.ltb_lt; lia]).
    replace (idx0 - 0)%nat with idx0 in Hvs0 by lia.
    assert (Hnth_last : qp_coeff c idx0 = last c 0).
    { clear -Elc; revert idx0 Elc; induction c as [|x xs IH]; intros idx0 Elc; simpl in Elc; [lia |].
      destruct xs as [|y ys]; [simpl in Elc; assert (idx0 = 0)%nat by lia; subst idx0; reflexivity |].
      destruct idx0 as [|idx1]; [simpl in Elc; lia | exact (IH idx1 ltac:(simpl in *; lia))]. }
    rewrite Hnth_last in Hvs0.
    exact (Qlt_not_eq 0 1 eq_refl (Qeq_trans _ _ _ (Qeq_sym _ _ Hz_idx0) (Qeq_trans _ _ _ Hvs0 Hc_last))).
  Qed.

End BadShiftNonSurj.

(* ---- 4B.12: Separability Bezout of SimpleNF & Bad-Shift Polynomial R_bad ---- *)

Definition nf_sep_cofactors (K : SimpleNF) : QPoly * QPoly :=
  let M := nf_poly K in
  let '(gM, uM, vM) := qp_egcd M (qp_deriv M) in
  let inv_c := / qp_coeff gM 0 in
  (qp_qred (qp_scale inv_c uM), qp_qred (qp_scale inv_c vM)).

Lemma nf_sep_bezout : forall K : SimpleNF,
  let M := nf_poly K in
  let '(u0, v0) := nf_sep_cofactors K in
  qp_eq (qp_add (qp_mul u0 M) (qp_mul v0 (qp_deriv M))) [1].
Proof.
  intro K; cbv zeta; unfold nf_sep_cofactors.
  set (M := nf_poly K).
  pose proof (nf_irr K) as [HM2 Hirr_M].
  pose proof (nf_monic K) as Hmon_M; fold M in HM2, Hirr_M, Hmon_M.
  set (lM := qp_len M); assert (ElM : qp_len M = lM) by reflexivity; clearbody lM.
  destruct lM as [|[|d']]; [lia | lia |]; rewrite ElM in Hmon_M; simpl pred in Hmon_M.
  (* 1 <= qp_len (qp_deriv M) <= S d' < S (S d') *)
  assert (HdM_pos : (1 <= qp_len (qp_deriv M))%nat).
  { destruct (qp_len (qp_deriv M)) as [|dd] eqn:Edd; [| lia].
    exfalso.
    pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec (qp_deriv M)) Edd d') as Hz.
    cbn [fp_coeff] in Hz; qfld_norm.
    pose proof (qp_coeff_deriv M d') as Hcd.
    rewrite Hmon_M in Hcd.
    assert (Hpos_z : 0 < inject_Z (Z.of_nat (S d')))
      by (unfold Qlt; simpl; lia).
    nra. }
  assert (HdM_lt : (qp_len (qp_deriv M) < S (S d'))%nat).
  { apply Nat.le_lt_trans with (S d'); [| lia].
    apply (fp_len_le_iff Q_field Qeq_dec); intros i Hi; qfld_norm.
    rewrite qp_coeff_deriv.
    pose proof (proj1 (fp_len_le_iff Q_field Qeq_dec M (S (S d'))) ltac:(lia) (S i) ltac:(lia)) as H0.
    qfld_norm; nra. }
  pose proof (fp_egcd_spec Q_field Qeq_dec M (qp_deriv M)) as Heg.
  destruct (qp_egcd M (qp_deriv M)) as [[gM uM] vM].
  destruct Heg as [Hbez [[kM HkM] [[kd Hkd] Hpos_g]]].
  assert (Hg1 : qp_len gM = 1%nat).
  { destruct (Hirr_M kM gM HkM) as [Hk1 | Hg1]; [| exact Hg1].
    exfalso.
    destruct (qp_len gM) as [|dg] eqn:Eg.
    { pose proof (Hpos_g (or_introl ltac:(lia))); lia. }
    pose proof (fp_len_mul_nonzero Q_field Qeq_dec kM gM 0 dg Hk1 Eg) as Hml1.
    rewrite <- (fp_len_compat Q_field Qeq_dec _ _ HkM) in Hml1.
    destruct (qp_len kd) as [|dkd] eqn:Ekd.
    { pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec kd) Ekd) as Hkd0.
      assert (Hz : qp_eq (qp_deriv M) []) by (rewrite Hkd, Hkd0; qp_ring).
      pose proof (proj2 (fp_len_zero_iff Q_field Qeq_dec (qp_deriv M)) Hz); lia. }
    pose proof (fp_len_mul_nonzero Q_field Qeq_dec kd gM dkd dg Ekd Eg) as Hml2.
    rewrite <- (fp_len_compat Q_field Qeq_dec _ _ Hkd) in Hml2; lia. }
  destruct (fp_len_1_is_const Q_field Qeq_dec gM Hg1) as [Hc_nz Hc_eq]; qfld_norm.
  set (c0 := qp_coeff gM 0) in *.
  rewrite !(qp_mul_proper _ _ (qp_qred_eq _) _ _ (fp_eq_refl Q_field _)).
  transitivity (qp_scale (/ c0) (qp_add (qp_mul uM M) (qp_mul vM (qp_deriv M)))).
  - rewrite !(qp_scale_eq_mul_const (/ c0)); qp_ring.
  - change (fp_add Q_field) with qp_add in Hbez; change (fp_mul Q_field) with qp_mul in Hbez;
    change (fp_eq Q_field) with qp_eq in Hbez, Hc_eq.
    rewrite Hbez, Hc_eq; intros [|i]; cbn [qp_scale fp_scale fp_coeff]; qfld_norm;
    [field; exact Hc_nz | destruct i; reflexivity].
Qed.

Definition R_bad (K : SimpleNF) (g1 : list (fld_car (nf_field K))) : QPoly :=
  let M := nf_poly K in
  let F := nf_field K in
  let mu_0 := alg_mu K g1 [fld_0 F; fld_1 F] in
  let v_M0 := snd (nf_sep_cofactors K) in
  let P_omega := biv_annihilator M M (bp_scale_x v_M0 (qp_second_div_diff_biv M)) in
  let P_delta := biv_annihilator mu_0 mu_0 bp_x_minus_y in
  biv_annihilator P_delta P_omega bp_x_mul_y.

Lemma R_bad_spec : forall (K : SimpleNF) (g1 : list (fld_car (nf_field K))),
  let F := nf_field K in
  let d := nf_dim K in
  let m := pred (fp_len F (nf_eq_dec K) g1) in
  (2 <= fp_len F (nf_eq_dec K) g1)%nat ->
  (2 <= qp_len (R_bad K g1))%nat /\
  (qp_deg (R_bad K g1) <= ((d * m) * (d * m)) * (d * d))%nat.
Proof.
  intros K g1 F d m Hg2.
  unfold R_bad.
  set (M := nf_poly K).
  pose proof (proj1 (nf_irr K)) as HM2; fold M in HM2.
  set (mu_0 := alg_mu K g1 [fld_0 F; fld_1 F]).
  destruct (alg_mu_annihilates K g1 [fld_0 F; fld_1 F] Hg2) as [Hmu2 [Hmu_deg _]].
  fold F m mu_0 in Hmu2, Hmu_deg; fold d in Hmu_deg.
  set (v_M0 := snd (nf_sep_cofactors K)).
  set (P_omega := biv_annihilator M M (bp_scale_x v_M0 (qp_second_div_diff_biv M))).
  set (P_delta := biv_annihilator mu_0 mu_0 bp_x_minus_y).
  destruct (biv_annihilator_spec M M (bp_scale_x v_M0 (qp_second_div_diff_biv M)) HM2 HM2)
    as [HPo2 [HPo_deg _]].
  change (fst (fst (biv_annihilator_cert M M (bp_scale_x v_M0 (qp_second_div_diff_biv M))))) with P_omega in HPo2, HPo_deg.
  destruct (biv_annihilator_spec mu_0 mu_0 bp_x_minus_y Hmu2 Hmu2)
    as [HPd2 [HPd_deg _]].
  change (fst (fst (biv_annihilator_cert mu_0 mu_0 bp_x_minus_y))) with P_delta in HPd2, HPd_deg.
  destruct (biv_annihilator_spec P_delta P_omega bp_x_mul_y HPd2 HPo2)
    as [HR2 [HR_deg _]].
  change (fst (fst (biv_annihilator_cert P_delta P_omega bp_x_mul_y)))
    with (biv_annihilator P_delta P_omega bp_x_mul_y) in HR2, HR_deg.
  split; [exact HR2 |].
  change (qp_deg M) with d in HPo_deg.
  assert (HPd_le : (qp_deg P_delta <= (d * m) * (d * m))%nat)
    by (eapply Nat.le_trans; [exact HPd_deg | apply Nat.mul_le_mono; exact Hmu_deg]).
  eapply Nat.le_trans; [exact HR_deg | apply Nat.mul_le_mono; [exact HPd_le | exact HPo_deg]].
Qed.

Section RingBridgeLemmas.
  Variable R : Ring.
  Local Notation CR := (g_carrier (r_add_group R)).
  Local Notation req := (g_eq (r_add_group R)).
  Local Notation radd := (g_op (r_add_group R)).
  Local Notation r0 := (g_id (r_add_group R)).
  Local Notation ropp := (g_inv (r_add_group R)).
  Local Notation rmul := (r_mul R).
  Local Notation r1 := (r_one R).

  #[local] Instance rbl_eq : Equivalence req := cr_sth R.
  #[local] Instance rbl_add : Proper (req ==> req ==> req) radd :=
    fun x1 x2 Hx y1 y2 Hy => g_op_compat (r_add_group R) x1 x2 y1 y2 Hx Hy.
  #[local] Instance rbl_mul : Proper (req ==> req ==> req) rmul :=
    fun x1 x2 Hx y1 y2 Hy => r_mul_compat R x1 x2 y1 y2 Hx Hy.
  #[local] Instance rbl_opp : Proper (req ==> req) ropp :=
    fun x1 x2 Hx => g_inv_compat (r_add_group R) x1 x2 Hx.
  Add Ring rbl_rr : (cr_rth R) (setoid (cr_sth R) (cr_ext R)).
  #[local] Instance rbl_peq : Equivalence (rp_eq R) := rp_sth R.
  #[local] Instance rbl_padd : Proper (rp_eq R ==> rp_eq R ==> rp_eq R) (rp_add R) := rp_add_compat R.
  #[local] Instance rbl_pmul : Proper (rp_eq R ==> rp_eq R ==> rp_eq R) (rp_mul R) := rp_mul_compat R.
  #[local] Instance rbl_popp : Proper (rp_eq R ==> rp_eq R) (rp_opp R) := rp_opp_compat R.
  #[local] Instance rbl_pcons : Proper (req ==> rp_eq R ==> rp_eq R) (@cons CR) := rp_cons_compat R.
  Add Ring rbl_pr : (rp_rth R) (setoid (rp_sth R) (rp_ext R)).

  Lemma cr_add_0_l : forall x : CR, req (radd r0 x) x. Proof. intro x; ring. Qed.
  Lemma cr_add_0_r : forall x : CR, req (radd x r0) x. Proof. intro x; ring. Qed.
  Lemma cr_mul_0_r : forall x : CR, req (rmul x r0) r0. Proof. intro x; ring. Qed.
  Lemma cr_opp_0   : req (ropp r0) r0. Proof. ring. Qed.
  Lemma rp_mul_assoc_l : forall X Y Z : list CR, rp_eq R (rp_mul R (rp_mul R X Y) Z) (rp_mul R X (rp_mul R Y Z)).
  Proof. intros X Y Z; ring. Qed.
  Lemma rp_mul_swap_l : forall X Y Z : list CR, rp_eq R (rp_mul R X (rp_mul R Y Z)) (rp_mul R Y (rp_mul R X Z)).
  Proof. intros X Y Z; ring. Qed.

  Lemma rsub_root_const : forall a : CR,
    rp_eq R (rp_add R (rk_root R) (rp_opp R [a])) [ropp a; r1].
  Proof.
    intro a; intros [|[|i]]; simpl; [ring | ring | destruct i; ring].
  Qed.

  Lemma rp_eq_implies_rk_eq : forall (P X Y : list CR),
    rp_eq R X Y -> rk_eq R P X Y.
  Proof.
    intros P X Y HXY; exists []; cbn [rp_mul]; unfold rp_sub.
    intro k; rewrite rp_coeff_add, rp_coeff_opp, rp_coeff_nil, (HXY k); ring.
  Qed.

  Lemma rp_eval_at_lift_rk : forall (P : list CR) (f : list CR) (a : list CR),
    rp_eq (KronRing_comm R P)
      (rp_eval_at (KronRing_comm R P) (map (rk_of R) f) [a])
      [rp_eval_at R f a].
  Proof.
    intros P f a; induction f as [|c f' IH]; cbn [map].
    - cbn [rp_eval_at]; intros [|i]; simpl;
        [apply rp_eq_implies_rk_eq; reflexivity | destruct i; apply rp_eq_implies_rk_eq; reflexivity].
    - pose proof (cr_sth (KronRing_comm R P)); pose proof (rp_sth (KronRing_comm R P));
      pose proof (rp_add_compat (KronRing_comm R P)); pose proof (rp_mul_compat (KronRing_comm R P)).
      change (rp_eval_at (KronRing_comm R P) (rk_of R c :: map (rk_of R) f') [a])
        with (rp_add (KronRing_comm R P) [rk_of R c]
                     (rp_mul (KronRing_comm R P) [a] (rp_eval_at (KronRing_comm R P) (map (rk_of R) f') [a]))).
      change (rp_eval_at R (c :: f') a) with (rp_add R [c] (rp_mul R a (rp_eval_at R f' a))).
      set (rhs0 := rp_add R [c] (rp_mul R a (rp_eval_at R f' a))).
      rewrite IH; intros [|i]; cbn [rp_mul rp_scale map rp_add rp_coeff];
      [apply rp_eq_implies_rk_eq;
       unfold rhs0, rk_of; cbn [g_op g_id r_mul r_add_group KronRing_comm KronGroup_comm];
       intro k; repeat rewrite rp_coeff_add; repeat rewrite rp_coeff_nil; ring
      | destruct i; cbn [rp_coeff]; apply rp_eq_implies_rk_eq; reflexivity].
  Qed.

  Lemma rp_eval_at_rk_root_id : forall f : list CR,
    rp_eq R (rp_eval_at R f (rk_root R)) f.
  Proof.
    induction f as [|a rest IH]; [reflexivity |].
    cbn [rp_eval_at]; rewrite IH; unfold rk_root; cbn [rp_mul].
    intros [|j]; rewrite !rp_coeff_add, !rp_coeff_scale; simpl;
      [try rewrite rp_coeff_nil; ring
      | rewrite !rp_coeff_add, !rp_coeff_scale; destruct j; simpl; try rewrite rp_coeff_nil; ring].
  Qed.

  Lemma qp_eval_ring_lift_const : forall (phi : Q -> CR) (p : QPoly) (a : CR),
    rp_eq R (qp_eval_ring (KronRing_comm R []) (fun q => [phi q]) p [a])
            [qp_eval_ring R phi p a].
  Proof.
    intros phi p a; induction p as [|c p' IH]; cbn [qp_eval_ring].
    - intros [|i]; simpl; [reflexivity | destruct i; reflexivity].
    - change (g_op (r_add_group (KronRing_comm R []))) with (rp_add R);
      change (r_mul (KronRing_comm R [])) with (rp_mul R).
      rewrite IH; intros [|i]; cbn [rp_mul];
      [rewrite !rp_coeff_add, !rp_coeff_scale; simpl; repeat rewrite rp_coeff_nil; ring
      | rewrite !rp_coeff_add, !rp_coeff_scale; destruct i; simpl; repeat rewrite rp_coeff_nil; ring].
  Qed.

  Lemma rk_compose_fld_hom : forall (F1 : Field) (P : list CR) (psi : fld_car F1 -> CR),
    is_fld_to_ring_hom F1 R psi ->
    is_fld_to_ring_hom F1 (KronRing_comm R P) (fun c => rk_of R (psi c)).
  Proof.
    intros F1 P psi [Hwd [Hadd [Hmul [H0 H1]]]].
    unfold is_fld_to_ring_hom; cbv zeta;
    change (g_eq (r_add_group (KronRing_comm R P))) with (rk_eq R P);
    change (g_op (r_add_group (KronRing_comm R P))) with (rp_add R);
    change (r_mul (KronRing_comm R P)) with (rp_mul R);
    change (g_id (r_add_group (KronRing_comm R P))) with (@nil CR);
    change (r_one (KronRing_comm R P)) with [r1].
    repeat split.
    - intros a b Hab; apply rp_implies_rk; intros [|i]; cbn [rk_of rp_coeff]; [exact (Hwd a b Hab) | destruct i; reflexivity].
    - intros a b; apply rp_implies_rk; intros [|i]; cbn [rk_of rp_add rp_coeff]; [exact (Hadd a b) | destruct i; reflexivity].
    - intros a b; apply rp_implies_rk; intros [|i]; cbn [rk_of rp_mul rp_scale rp_add rp_coeff]; [rewrite (Hmul a b); ring | destruct i; cbn [rp_coeff]; reflexivity].
    - apply rp_implies_rk; intros [|i]; cbn [rk_of rp_coeff]; [exact H0 | destruct i; reflexivity].
    - apply rp_implies_rk; intros [|i]; cbn [rk_of rp_coeff]; [exact H1 | destruct i; reflexivity].
  Qed.

  Lemma rk_of_compat : forall (P : list CR) (a b : CR),
    req a b -> rk_eq R P (rk_of R a) (rk_of R b).
  Proof.
    intros P a b Hab; apply rp_implies_rk; intros [|i]; cbn [rk_of rp_coeff]; [exact Hab | destruct i; reflexivity].
  Qed.

  Lemma rk_of_zero : forall P : list CR, rk_eq R P (rk_of R r0) [].
  Proof.
    intro P; apply rp_implies_rk; intros [|i]; cbn [rk_of rp_coeff]; [reflexivity | destruct i; reflexivity].
  Qed.

  Lemma rk_of_eval_lift : forall (F1 : Field) (P : list CR) (psi : fld_car F1 -> CR)
    (f : list (fld_car F1)) (a : CR),
    rk_eq R P
      (fp_eval_in_ring F1 (KronRing_comm R P) (fun c => rk_of R (psi c)) f (rk_of R a))
      (rk_of R (fp_eval_in_ring F1 R psi f a)).
  Proof.
    intros F1 P psi f a; induction f as [|c f' IH]; cbn [fp_eval_in_ring].
    - apply rk_sym, rk_of_zero.
    - change (g_op (r_add_group (KronRing_comm R P))) with (rp_add R);
      change (r_mul (KronRing_comm R P)) with (rp_mul R).
      apply (rk_trans R P) with (rp_add R (rk_of R (psi c))
        (rp_mul R (rk_of R a) (rk_of R (fp_eval_in_ring F1 R psi f' a)))).
      + exact (rk_add_compat R P _ _ _ _
                 (rk_refl R P _) (rk_mul_compat R P _ _ _ _ (rk_refl R P _) IH)).
      + apply rp_implies_rk; intros [|i]; cbn [rk_of rp_add rp_mul rp_scale rp_coeff];
        [ring | destruct i; cbn [rp_coeff]; reflexivity].
  Qed.

  Lemma rk_nil_implies_rp_eq : forall X Y : list CR,
    rk_eq R [] X Y -> rp_eq R X Y.
  Proof.
    intros X Y [qz Hqz]; transitivity (rp_add R (rp_sub R X Y) Y); [ring | rewrite Hqz; ring].
  Qed.

  Lemma rp_cancel_prep : forall L A0 B0 : list CR,
    rp_eq R (rp_add R (rp_mul R L A0) (rp_opp R [])) (rp_mul R L B0) ->
    rp_eq R (rp_mul R L (rp_sub R B0 A0)) [].
  Proof.
    intros L A0 B0 Heq.
    assert (Heq2 : rp_eq R (rp_mul R L A0) (rp_mul R L B0))
      by (transitivity (rp_add R (rp_mul R L A0) (rp_opp R [])); [cbn [rp_opp]; ring | exact Heq]).
    transitivity (rp_add R (rp_mul R L B0) (rp_opp R (rp_mul R L A0))); [ring | rewrite Heq2; ring].
  Qed.

  Lemma rp_sub_zero_to_rk : forall D0 P0 U0 : list CR,
    rp_eq R (rp_sub R D0 (rp_mul R U0 P0)) [] ->
    rk_eq R P0 D0 [].
  Proof.
    intros D0 P0 U0 H0; exists U0.
    transitivity (rp_add R (rp_sub R D0 (rp_mul R U0 P0)) (rp_mul R U0 P0));
      [cbn [rp_sub rp_opp]; ring | rewrite H0; ring].
  Qed.

  Lemma qp_eval_ring_at_phi : forall (phi : Q -> CR)
    (Hphi : is_q_ring_hom R phi) (p : QPoly) (q : Q),
    req (qp_eval_ring R phi p (phi q)) (phi (qp_eval p q)).
  Proof.
    intros phi [Hwd [Hadd [Hmul [H0 _]]]] p q.
    induction p as [|a p' IH]; cbn [qp_eval_ring qp_eval].
    - symmetry; exact H0.
    - rewrite Hadd, Hmul, IH; reflexivity.
  Qed.

  Lemma annihilator_chain_in_R : forall (phi : Q -> CR) (Hphi : is_q_ring_hom R phi)
    (Hnt : ~ req r1 r0) (K : SimpleNF) (g1 : list (fld_car (nf_field K)))
    (Hg2 : (2 <= fp_len (nf_field K) (nf_eq_dec K) g1)%nat)
    (qs_val : Q) (zs a1 a2 : CR),
    let M := nf_poly K in
    let b1 := radd zs (rmul (phi qs_val) a1) in
    let b2 := radd zs (rmul (phi qs_val) a2) in
    req (qp_eval_ring R phi M a1) r0 ->
    req (qp_eval_ring R phi M a2) r0 ->
    req (bp_eval_ring R phi (qp_div_diff_biv M) a2 a1) r0 ->
    req (bp_eval_ring R phi g1 a1 b1) r0 ->
    req (bp_eval_ring R phi g1 a2 b2) r0 ->
    qp_eval (R_bad K g1) qs_val == 0.
  Proof.
    intros phi Hphi Hnt K g1 Hg2 qs_val zs a1 a2 M b1 b2 Ha1 Ha2 Hdd Hb1 Hb2.
    set (F := nf_field K).
    pose proof (proj1 (nf_irr K)) as HM2; fold M in HM2.
    set (mu_0 := alg_mu K g1 [fld_0 F; fld_1 F]).
    destruct (alg_mu_annihilates K g1 [fld_0 F; fld_1 F] Hg2) as [Hmu2 [_ [_ Hmu_ann]]].
    fold F mu_0 in Hmu2, Hmu_ann.
    (* 1. Show mu_0(b1) = 0 and mu_0(b2) = 0 in R via root_in_ring_induces_hom! *)
    assert (Hmu_b : forall (ai bi : CR),
      req (qp_eval_ring R phi M ai) r0 ->
      req (bp_eval_ring R phi g1 ai bi) r0 ->
      req (qp_eval_ring R phi mu_0 bi) r0).
    { intros ai bi Hai Hbi.
      pose proof (proj1 (q_ring_hom_iff_fld R phi) Hphi) as Hphi_fld.
      assert (Hai_fp : req (fp_eval_in_ring Q_field R phi M ai) r0)
        by (rewrite <- qp_eval_ring_eq_fp; exact Hai).
      pose proof (root_in_ring_induces_hom Q_field R phi Hphi_fld M Qeq_dec (nf_irr K) ai Hai_fp) as Hpsi_ai.
      fold F in Hpsi_ai.
      set (psi_ai := fun f : fld_car F => fp_eval_in_ring Q_field R phi f ai) in *.
      destruct Hmu_ann as [q_mu Hq_mu].
      pose proof (fp_eval_in_ring_wd F R psi_ai Hpsi_ai _ _ bi bi Hq_mu (reflexivity bi)) as Hev_mu.
      unfold fp_sub in Hev_mu.
      rewrite (fp_eval_in_ring_add F R psi_ai Hpsi_ai),
              (fp_eval_in_ring_opp F R psi_ai Hpsi_ai),
              (fp_eval_in_ring_mul F R psi_ai Hpsi_ai) in Hev_mu.
      cbn [fp_eval_in_ring] in Hev_mu.
      assert (Hg1_eq : req (fp_eval_in_ring F R psi_ai g1 bi) (bp_eval_ring R phi g1 ai bi)).
      { generalize g1; intro B; induction B as [|row rest IH]; cbn [fp_eval_in_ring bp_eval_ring]; [reflexivity |].
        unfold psi_ai at 1; rewrite <- qp_eval_ring_eq_fp, IH; reflexivity. }
      rewrite Hg1_eq, Hbi in Hev_mu.
      assert (Hlhs_mu : req (fp_eval_in_ring F R psi_ai
                              (qp_eval_ring (alg_ring K g1) (alg_q_hom K) mu_0 [fld_0 F; fld_1 F]) bi)
                            (qp_eval_ring R phi mu_0 bi)).
      { destruct Hpsi_ai as [Pwd [Padd [Pmul [P0 P1]]]]; fold F in P0, P1.
        assert (Ht_bi : req (fp_eval_in_ring F R psi_ai [fld_0 F; fld_1 F] bi) bi)
          by (destruct Hphi as [_ [_ [_ [_ Q1]]]]; cbn [fp_eval_in_ring]; unfold psi_ai; cbn [fp_eval_in_ring];
              change (fld_0 F) with (@nil (fld_car Q_field)); change (fld_1 F) with [1%Q]; cbn [fp_eval_in_ring]; rewrite Q1; ring).
        generalize mu_0; intro p_mu; induction p_mu as [|c rest IHm]; cbn [qp_eval_ring fp_eval_in_ring]; [reflexivity |].
        change (g_op (r_add_group (alg_ring K g1))) with (fp_add F);
        change (r_mul (alg_ring K g1)) with (fp_mul F).
        rewrite (fp_eval_in_ring_add F R psi_ai (conj Pwd (conj Padd (conj Pmul (conj P0 P1))))),
                (fp_eval_in_ring_mul F R psi_ai (conj Pwd (conj Padd (conj Pmul (conj P0 P1))))).
        unfold alg_q_hom, nf_iota_Q, kron_of; cbn [fp_eval_in_ring]; unfold psi_ai at 1; cbn [fp_eval_in_ring].
        rewrite Ht_bi, IHm; ring. }
      transitivity (radd (fp_eval_in_ring F R psi_ai
                           (qp_eval_ring (alg_ring K g1) (alg_q_hom K) mu_0 [fld_0 F; fld_1 F]) bi)
                         (ropp r0));
        [rewrite Hlhs_mu; ring | rewrite Hev_mu; ring]. }
    pose proof (Hmu_b a1 b1 Ha1 Hb1) as Hmu_b1.
    pose proof (Hmu_b a2 b2 Ha2 Hb2) as Hmu_b2.
    (* 2. Separability identity: (a2 - a1) * omega2 == 1, hence (b2 - b1) * omega2 == phi qs_val! *)
    pose proof (nf_sep_bezout K) as Hsep; cbv zeta in Hsep; fold M in Hsep.
    set (u_M0 := fst (nf_sep_cofactors K)); set (v_M0 := snd (nf_sep_cofactors K)).
    assert (Hsep_eq : qp_eq (qp_add (qp_mul u_M0 M) (qp_mul v_M0 (qp_deriv M))) [1])
      by (unfold u_M0, v_M0; destruct (nf_sep_cofactors K); exact Hsep).
    pose proof (qp_eval_ring_wd R phi Hphi _ _ a2 a2 Hsep_eq (reflexivity a2)) as Hsep_a2.
    rewrite (qp_eval_ring_add R phi Hphi), !(qp_eval_ring_mul R phi Hphi), Ha2 in Hsep_a2.
    cbn [qp_eval_ring] in Hsep_a2.
    destruct Hphi as [Qwd [Qadd [Qmul [Q0 Q1]]]]; rewrite Q1 in Hsep_a2.
    assert (HvM_dM : req (rmul (qp_eval_ring R phi v_M0 a2) (qp_eval_ring R phi (qp_deriv M) a2)) r1)
      by (transitivity (radd (rmul (qp_eval_ring R phi u_M0 a2) r0)
                             (rmul (qp_eval_ring R phi v_M0 a2) (qp_eval_ring R phi (qp_deriv M) a2)));
          [ring | transitivity (radd r1 (rmul a2 r0)); [exact Hsep_a2 | ring]]).
    pose proof (qp_deriv_minus_div_diff_ring R phi (conj Qwd (conj Qadd (conj Qmul (conj Q0 Q1)))) M a2 a1) as Hsec.
    unfold rsub in Hsec; rewrite Hdd in Hsec.
    set (B_om := bp_scale_x v_M0 (qp_second_div_diff_biv M)).
    set (omega2 := bp_eval_ring R phi B_om a2 a1).
    assert (Hom_val : req omega2
      (rmul (qp_eval_ring R phi v_M0 a2) (bp_eval_ring R phi (qp_second_div_diff_biv M) a2 a1)))
      by (unfold omega2, B_om; apply (bp_eval_ring_scale_x R phi (conj Qwd (conj Qadd (conj Qmul (conj Q0 Q1)))))).
    assert (Ha_om1 : req (rmul (radd a2 (ropp a1)) omega2) r1).
    { rewrite Hom_val.
      transitivity (rmul (qp_eval_ring R phi v_M0 a2)
                     (rmul (radd a2 (ropp a1)) (bp_eval_ring R phi (qp_second_div_diff_biv M) a2 a1))); [ring |].
      rewrite <- Hsec; transitivity (rmul (qp_eval_ring R phi v_M0 a2) (qp_eval_ring R phi (qp_deriv M) a2));
        [ring | exact HvM_dM]. }
    assert (Hb_om_s : req (rmul (radd b2 (ropp b1)) omega2) (phi qs_val)).
    { transitivity (rmul (phi qs_val) (rmul (radd a2 (ropp a1)) omega2));
        [unfold b1, b2; ring | rewrite Ha_om1; ring]. }
    (* 3. Three applications of biv_annihilator_ring_zero! *)
    set (Hphi_full := conj Qwd (conj Qadd (conj Qmul (conj Q0 Q1))) : is_q_ring_hom R phi).
    set (P_omega := biv_annihilator M M B_om).
    set (P_delta := biv_annihilator mu_0 mu_0 bp_x_minus_y).
    destruct (biv_annihilator_spec M M B_om HM2 HM2) as [HPo2 _];
      change (fst (fst (biv_annihilator_cert M M B_om))) with P_omega in HPo2.
    destruct (biv_annihilator_spec mu_0 mu_0 bp_x_minus_y Hmu2 Hmu2) as [HPd2 _];
      change (fst (fst (biv_annihilator_cert mu_0 mu_0 bp_x_minus_y))) with P_delta in HPd2.
    pose proof (biv_annihilator_ring_zero R phi Hphi_full M M B_om a2 a1 HM2 HM2 Ha2 Ha1) as HPo0.
    fold P_omega omega2 in HPo0.
    pose proof (biv_annihilator_ring_zero R phi Hphi_full mu_0 mu_0 bp_x_minus_y b2 b1 Hmu2 Hmu2 Hmu_b2 Hmu_b1) as HPd0.
    fold P_delta in HPd0.
    assert (Hb_sub_eq : req (bp_eval_ring R phi bp_x_minus_y b2 b1) (radd b2 (ropp b1))).
    { unfold bp_x_minus_y; cbn [bp_eval_ring qp_eval_ring].
      assert (Hm1 : req (phi (-(1))) (ropp r1)).
      { assert (Ez : (-(1)) + 1 == 0) by ring.
        pose proof (Qwd _ _ Ez) as Hz; rewrite Qadd, Q1, Q0 in Hz.
        transitivity (radd (radd (phi (-(1))) r1) (ropp r1)); [ring | rewrite Hz; ring]. }
      rewrite Q0, Q1, Hm1; ring. }
    rewrite (qp_eval_ring_wd R phi Hphi_full P_delta P_delta _ _ (fp_eq_refl Q_field _) Hb_sub_eq) in HPd0.
    pose proof (biv_annihilator_ring_zero R phi Hphi_full P_delta P_omega bp_x_mul_y
                  (radd b2 (ropp b1)) omega2 HPd2 HPo2 HPd0 HPo0) as HR0.
    assert (Hmul_xy : req (bp_eval_ring R phi bp_x_mul_y (radd b2 (ropp b1)) omega2) (phi qs_val)).
    { unfold bp_x_mul_y; cbn [bp_eval_ring qp_eval_ring]; rewrite Q0, Q1.
      transitivity (rmul (radd b2 (ropp b1)) omega2); [ring | exact Hb_om_s]. }
    change (biv_annihilator P_delta P_omega bp_x_mul_y) with (R_bad K g1) in HR0.
    rewrite (qp_eval_ring_wd R phi Hphi_full (R_bad K g1) (R_bad K g1) _ _ (fp_eq_refl Q_field _) Hmul_xy),
            (qp_eval_ring_at_phi phi Hphi_full (R_bad K g1) qs_val) in HR0.
    exact (q_ring_hom_inj R phi Hphi_full Hnt _ HR0).
  Qed.

  Lemma eval_biv_via_poly_ring : forall (Ks : SimpleNF)
    (psi : fld_car (nf_field Ks) -> CR)
    (phi : Q -> CR)
    (Hpsi : is_fld_to_ring_hom (nf_field Ks) R psi)
    (Hcompat : forall q : Q, req (psi (nf_iota_Q Ks q)) (phi q))
    (B : BivPoly) (Y : list (fld_car (nf_field Ks)))
    (alpha : CR),
    let Fs := nf_field Ks in
    req
      (fp_eval_in_ring Fs R psi
        (bp_eval_ring (KronRing Fs []) (fun q => [nf_iota_Q Ks q]) B [fld_0 Fs; fld_1 Fs] Y)
        alpha)
      (bp_eval_ring R phi B alpha (fp_eval_in_ring Fs R psi Y alpha)).
  Proof.
    intros Ks psi phi Hpsi Hcompat B Y alpha Fs.
    destruct Hpsi as [Hwd [Hadd [Hmul [H0 H1]]]]; fold Fs in H0, H1.
    assert (Hex : req (fp_eval_in_ring Fs R psi [fld_0 Fs; fld_1 Fs] alpha) alpha)
      by (cbn [fp_eval_in_ring]; rewrite H0, H1; ring).
    assert (Hrow : forall row : QPoly,
      req (fp_eval_in_ring Fs R psi
            (qp_eval_ring (KronRing Fs []) (fun q => [nf_iota_Q Ks q]) row [fld_0 Fs; fld_1 Fs])
            alpha)
          (qp_eval_ring R phi row alpha)).
    { induction row as [|c row' IHr]; cbn [qp_eval_ring fp_eval_in_ring]; [reflexivity |].
      change (g_op (r_add_group (KronRing Fs []))) with (fp_add Fs);
      change (r_mul (KronRing Fs [])) with (fp_mul Fs).
      rewrite (fp_eval_in_ring_add Fs R psi (conj Hwd (conj Hadd (conj Hmul (conj H0 H1))))),
              (fp_eval_in_ring_mul Fs R psi (conj Hwd (conj Hadd (conj Hmul (conj H0 H1))))).
      cbn [fp_eval_in_ring]; rewrite (Hcompat c), Hex, IHr; ring. }
    induction B as [|row B' IHB]; cbn [bp_eval_ring fp_eval_in_ring]; [reflexivity |].
    change (g_op (r_add_group (KronRing Fs []))) with (fp_add Fs);
    change (r_mul (KronRing Fs [])) with (fp_mul Fs).
    rewrite (fp_eval_in_ring_add Fs R psi (conj Hwd (conj Hadd (conj Hmul (conj H0 H1))))),
            (fp_eval_in_ring_mul Fs R psi (conj Hwd (conj Hadd (conj Hmul (conj H0 H1))))).
    rewrite (Hrow row), IHB; reflexivity.
  Qed.
End RingBridgeLemmas.

Section KronNilLemma.
  Variable F1 : Field.
  #[local] Instance knl_feq : Equivalence (fld_eq F1) := fld_sth F1.
  #[local] Instance knl_fadd : Proper (fld_eq F1 ==> fld_eq F1 ==> fld_eq F1) (fld_add F1) := Radd_ext (fld_ext F1).
  #[local] Instance knl_fmul : Proper (fld_eq F1 ==> fld_eq F1 ==> fld_eq F1) (fld_mul F1) := Rmul_ext (fld_ext F1).
  #[local] Instance knl_fopp : Proper (fld_eq F1 ==> fld_eq F1) (fld_opp F1) := Ropp_ext (fld_ext F1).
  Add Ring knl_fr : (fld_rth F1) (setoid (fld_sth F1) (fld_ext F1)).
  #[local] Instance knl_peq : Equivalence (fp_eq F1) := fp_sth F1.
  #[local] Instance knl_padd : Proper (fp_eq F1 ==> fp_eq F1 ==> fp_eq F1) (fp_add F1) := Radd_ext (fp_ext F1).
  #[local] Instance knl_pmul : Proper (fp_eq F1 ==> fp_eq F1 ==> fp_eq F1) (fp_mul F1) := Rmul_ext (fp_ext F1).
  #[local] Instance knl_popp : Proper (fp_eq F1 ==> fp_eq F1) (fp_opp F1) := Ropp_ext (fp_ext F1).
  Add Ring knl_pr : (fp_rth F1) (setoid (fp_sth F1) (fp_ext F1)).

  Lemma kron_nil_iff : forall a b : list (fld_car F1),
    kron_eq F1 [] a b <-> fp_eq F1 a b.
  Proof.
    intros a b; split.
    - intros [q Hq]; transitivity (fp_add F1 (fp_sub F1 a b) b); [ring | rewrite Hq; ring].
    - intro Hab; apply fp_eq_implies_kron; exact Hab.
  Qed.
End KronNilLemma.

(* ---- 4B.13: Every Bad Shift Is a Root of R_bad (Double Quotient R1 -> R2) ---- *)

Section BadShiftVanishes.
  Variable K : SimpleNF.
  Local Notation F := (nf_field K).
  Local Notation M := (nf_poly K).
  Local Notation d := (nf_dim K).
  Variable g1 : list (fld_car F).
  Hypothesis Hg2 : (2 <= fp_len F (nf_eq_dec K) g1)%nat.
  Local Notation m := (pred (fp_len F (nf_eq_dec K) g1)).
  Local Notation D := (d * m)%nat.
  Local Notation A := (alg_ring K g1).

  Variable s : nat.
  Local Notation gamma_s := (shift_gamma K s).
  Local Notation theta_A := ([[0; 1%Q]] : list (fld_car F)).
  Local Notation t_A := ([fld_0 F; fld_1 F] : list (fld_car F)).

  Variable Ps : QPoly.
  Hypothesis HPs_irr : fp_irreducible Q_field Qeq_dec Ps.
  Hypothesis HPs_mon : qp_coeff Ps (pred (qp_len Ps)) == 1.
  Hypothesis HPs_root : kron_eq F g1 (qp_eval_ring A (alg_q_hom K) Ps gamma_s) [].
  Hypothesis Hks_lt : (pred (qp_len Ps) < D)%nat.

  Local Notation Ks := (Ks_nf Ps HPs_irr HPs_mon).
  Local Notation Fs := (nf_field Ks).
  Local Notation phis := (phi_s K g1 s Ps HPs_irr HPs_mon).

  #[local] Instance bsv_feq : Equivalence (fld_eq F) := fld_sth F.
  #[local] Instance bsv_fadd : Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_add F) := Radd_ext (fld_ext F).
  #[local] Instance bsv_fmul : Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_mul F) := Rmul_ext (fld_ext F).
  #[local] Instance bsv_fopp : Proper (fld_eq F ==> fld_eq F) (fld_opp F) := Ropp_ext (fld_ext F).
  Add Ring bsv_fr : (fld_rth F) (setoid (fld_sth F) (fld_ext F)).
  #[local] Instance bsv_peq : Equivalence (fp_eq F) := fp_sth F.
  #[local] Instance bsv_padd : Proper (fp_eq F ==> fp_eq F ==> fp_eq F) (fp_add F) := Radd_ext (fp_ext F).
  #[local] Instance bsv_pmul : Proper (fp_eq F ==> fp_eq F ==> fp_eq F) (fp_mul F) := Rmul_ext (fp_ext F).
  #[local] Instance bsv_popp : Proper (fp_eq F ==> fp_eq F) (fp_opp F) := Ropp_ext (fp_ext F).
  Add Ring bsv_pr : (fp_rth F) (setoid (fp_sth F) (fp_ext F)).

  #[local] Instance bsv_fseq : Equivalence (fld_eq Fs) := fld_sth Fs.
  #[local] Instance bsv_fsadd : Proper (fld_eq Fs ==> fld_eq Fs ==> fld_eq Fs) (fld_add Fs) := Radd_ext (fld_ext Fs).
  #[local] Instance bsv_fsmul : Proper (fld_eq Fs ==> fld_eq Fs ==> fld_eq Fs) (fld_mul Fs) := Rmul_ext (fld_ext Fs).
  #[local] Instance bsv_fsopp : Proper (fld_eq Fs ==> fld_eq Fs) (fld_opp Fs) := Ropp_ext (fld_ext Fs).
  #[local] Instance bsv_fsinv : Proper (fld_eq Fs ==> fld_eq Fs) (f_inv Fs) := fld_inv_proper Fs.
  Add Ring bsv_fsr : (fld_rth Fs) (setoid (fld_sth Fs) (fld_ext Fs)).
  #[local] Instance bsv_fpeq : Equivalence (fp_eq Fs) := fp_sth Fs.
  #[local] Instance bsv_fpadd : Proper (fp_eq Fs ==> fp_eq Fs ==> fp_eq Fs) (fp_add Fs) := Radd_ext (fp_ext Fs).
  #[local] Instance bsv_fpmul : Proper (fp_eq Fs ==> fp_eq Fs ==> fp_eq Fs) (fp_mul Fs) := Rmul_ext (fp_ext Fs).
  #[local] Instance bsv_fpopp : Proper (fp_eq Fs ==> fp_eq Fs) (fp_opp Fs) := Ropp_ext (fp_ext Fs).
  #[local] Instance bsv_fpscale : Proper (fld_eq Fs ==> fp_eq Fs ==> fp_eq Fs) (fp_scale Fs) := fp_scale_proper Fs.
  Add Ring bsv_fpr : (fp_rth Fs) (setoid (fp_sth Fs) (fp_ext Fs)).

  #[local] Instance bsv_aeq : Equivalence (kron_eq F g1) := cr_sth A.
  #[local] Instance bsv_aadd : Proper (kron_eq F g1 ==> kron_eq F g1 ==> kron_eq F g1) (fp_add F) :=
    fun x1 x2 Hx y1 y2 Hy => kron_add_compat F g1 x1 x2 y1 y2 Hx Hy.
  #[local] Instance bsv_amul : Proper (kron_eq F g1 ==> kron_eq F g1 ==> kron_eq F g1) (fp_mul F) :=
    fun x1 x2 Hx y1 y2 Hy => kron_mul_compat F g1 x1 x2 y1 y2 Hx Hy.
  #[local] Instance bsv_aopp : Proper (kron_eq F g1 ==> kron_eq F g1) (fp_opp F) :=
    fun x1 x2 Hx => kron_opp_compat F g1 x1 x2 Hx.

  Lemma eval_map_iota_Ks : forall (R : Ring)
    (psi : fld_car Fs -> g_carrier (r_add_group R))
    (phi : Q -> g_carrier (r_add_group R))
    (Hcompat : forall q : Q, g_eq (r_add_group R) (psi (nf_iota_Q Ks q)) (phi q))
    (p : QPoly) (alpha : g_carrier (r_add_group R)),
    g_eq (r_add_group R)
      (fp_eval_in_ring Fs R psi (map (nf_iota_Q Ks) p) alpha)
      (qp_eval_ring R phi p alpha).
  Proof.
    intros R psi phi Hcompat p alpha.
    induction p as [|c p' IH]; cbn [map fp_eval_in_ring qp_eval_ring]; [apply (g_eq_refl _) |].
    exact (g_op_compat (r_add_group R) _ _ _ _ (Hcompat c)
            (r_mul_compat R _ _ _ _ (g_eq_refl (r_add_group R) alpha) IH)).
  Qed.

  Theorem nf_bad_shift_eval_zero :
    qp_eval (R_bad K g1) (inject_Z (Z.of_nat s)) == 0.
  Proof.
    pose proof (phi_s_is_hom K g1 s Ps HPs_irr HPs_mon HPs_root) as Hphis.
    pose proof (nf_nontrivial Ks) as Hnt_Fs.
    pose proof (proj1 (nf_irr K)) as HM2.
    set (qs_val := inject_Z (Z.of_nat s)).
    set (M_Fs := map (nf_iota_Q Ks) M).
    set (Ys := ([[0; 1%Q]; [qs_val]] : list (fld_car Fs))).
    set (Bs := bp_eval_ring (KronRing Fs []) (fun q => [nf_iota_Q Ks q]) g1 [fld_0 Fs; fld_1 Fs] Ys).
    (* Step 1: 1 <= fp_len Fs M_Fs, so Hs = monic gcd(M_Fs, Bs) is well-defined and vanishes at theta_A! *)
    assert (HMFs_pos : (1 <= fp_len Fs (nf_eq_dec Ks) M_Fs)%nat).
    { destruct (fp_len Fs (nf_eq_dec Ks) M_Fs) as [|dm] eqn:Edm; [| lia].
      exfalso; apply Hnt_Fs.
      assert (HcM : forall p : QPoly, forall i : nat,
        fld_eq Fs (fp_coeff Fs (map (nf_iota_Q Ks) p) i) (nf_iota_Q Ks (qp_coeff p i))).
      { induction p as [|a p' IH]; intros [|i]; cbn [map qp_coeff fp_coeff];
        [symmetry; exact (proj1 (proj2 (proj2 (proj2 (nf_iota_is_hom Ks)))))
        | symmetry; exact (proj1 (proj2 (proj2 (proj2 (nf_iota_is_hom Ks)))))
        | reflexivity | exact (IH i)]. }
      pose proof (proj1 (fp_len_zero_iff Fs (nf_eq_dec Ks) M_Fs) Edm d) as Hd0; cbn [fp_coeff] in Hd0.
      unfold M_Fs in Hd0; rewrite (HcM M d) in Hd0.
      destruct (nf_iota_is_hom Ks) as [Hiwd [_ [_ [_ [Hi1 _]]]]].
      rewrite (Hiwd _ _ (nf_monic K)), Hi1 in Hd0; exact Hd0. }
    pose proof (fp_egcd_spec Fs (nf_eq_dec Ks) M_Fs Bs) as Heg.
    destruct (fp_egcd Fs (nf_eq_dec Ks) M_Fs Bs) as [[g_eg u_eg] v_eg].
    destruct Heg as [Hbez_eg [[UM0 HUM0] [[UB0 HUB0] Hpos_eg]]].
    assert (Hgeg_pos : (1 <= fp_len Fs (nf_eq_dec Ks) g_eg)%nat) by (apply Hpos_eg; left; exact HMFs_pos).
    destruct (fp_monic_F_spec Fs (nf_eq_dec Ks) g_eg Hnt_Fs Hgeg_pos)
      as [_ [HHs_len [_ [[low1 [Hlen_low1 HHs_mon]] [cg [Hcg_nz Hgeg_sc]]]]]].
    set (Hs := fp_monic_F Fs (nf_eq_dec Ks) g_eg) in *.
    set (H_mon := low1 ++ [fld_1 Fs]) in *.
    assert (HM_div : exists UM1 : list (fld_car Fs), fp_eq Fs M_Fs (fp_mul Fs UM1 H_mon)).
    { exists (fp_scale Fs cg UM0); rewrite HUM0, Hgeg_sc, HHs_mon,
      (fp_mul_comm Fs UM0 _), fp_scale_mul_l, (fp_mul_comm Fs H_mon UM0), <- fp_scale_mul_l; reflexivity. }
    assert (HB_div : exists UB1 : list (fld_car Fs), fp_eq Fs Bs (fp_mul Fs UB1 H_mon)).
    { exists (fp_scale Fs cg UB0); rewrite HUB0, Hgeg_sc, HHs_mon,
      (fp_mul_comm Fs UB0 _), fp_scale_mul_l, (fp_mul_comm Fs H_mon UB0), <- fp_scale_mul_l; reflexivity. }
    (* Evaluate M_Fs and Bs at theta_A in A along phis -> H_mon(theta_A) =_A 0 -> 2 <= length low1! *)
    assert (HM_thA : kron_eq F g1 (fp_eval_in_ring Fs A phis M_Fs theta_A) []).
    { unfold M_Fs; rewrite (eval_map_iota_Ks A phis (alg_q_hom K) (phi_s_q K g1 s Ps HPs_irr HPs_mon) M theta_A),
              (qp_eval_theta_A K g1 M).
      apply fp_eq_implies_kron; intros [|i]; cbn [fp_coeff];
      [change (fld_0 F) with (@nil (fld_car Q_field)); exists [1%Q]; qp_ring | destruct i; cbn [fp_coeff]; reflexivity]. }
    assert (HB_thA : kron_eq F g1 (fp_eval_in_ring Fs A phis Bs theta_A) []).
    { unfold Bs; rewrite (eval_biv_via_poly_ring A Ks phis (alg_q_hom K) Hphis (phi_s_q K g1 s Ps HPs_irr HPs_mon) g1 Ys theta_A).
      assert (HYs_th : kron_eq F g1 (fp_eval_in_ring Fs A phis Ys theta_A) t_A).
      { unfold Ys; cbn [fp_eval_in_ring];
        change (g_op (r_add_group A)) with (fp_add F); change (r_mul A) with (fp_mul F);
        change (g_id (r_add_group A)) with (@nil (fld_car F)).
        rewrite (phi_s_x K g1 s Ps HPs_irr HPs_mon),
                (phi_s_q K g1 s Ps HPs_irr HPs_mon qs_val).
        apply fp_eq_implies_kron; unfold shift_gamma, alg_q_hom, nf_iota_Q, kron_of, qs_val, qp_scale.
        intros [|[|i]]; cbn [fp_add fp_mul fp_scale fp_coeff];
          change (fld_add F) with (fp_add Q_field); change (fld_mul F) with (fp_mul Q_field);
          change (fld_0 F) with (@nil (fld_car Q_field)); change (fld_1 F) with [1%Q].
        - apply fp_eq_implies_kron; intros [|[|j]]; cbn [fp_add fp_mul fp_scale fp_coeff]; qfld_norm; try nra;
          destruct j; cbn [fp_coeff]; qfld_norm; nra.
        - apply fp_eq_implies_kron; intros [|j]; cbn [fp_add fp_mul fp_scale fp_coeff]; qfld_norm;
          [nra | destruct j; cbn [fp_coeff]; qfld_norm; nra].
        - destruct i; cbn [fp_coeff]; reflexivity. }
      rewrite (bp_eval_ring_wd A (alg_q_hom K) (alg_q_hom_spec K g1) g1 g1 theta_A theta_A _ _
                 (fun j => fp_eq_refl Q_field _) (kron_eq_refl F g1 theta_A) HYs_th).
      assert (Hg1_id : forall B : list (fld_car F),
        kron_eq F g1 (bp_eval_ring A (alg_q_hom K) B theta_A t_A)
                     (fp_eval_in_ring F A (kron_of F) B t_A)).
      { induction B as [|row B' IHB]; cbn [bp_eval_ring fp_eval_in_ring]; [reflexivity |].
        change (g_op (r_add_group A)) with (fp_add F); change (r_mul A) with (fp_mul F).
        rewrite (qp_eval_theta_A K g1 row), IHB; reflexivity. }
      rewrite (Hg1_id g1), (fp_eval_t_A_id K g1); exists [fld_1 F]; ring. }
    assert (HH_thA : kron_eq F g1 (fp_eval_in_ring Fs A phis H_mon theta_A) []).
    { assert (Hgeg_0 : kron_eq F g1 (fp_eval_in_ring Fs A phis g_eg theta_A) []).
      { rewrite <- (fp_eval_in_ring_wd Fs A phis Hphis _ _ theta_A theta_A Hbez_eg (kron_eq_refl F g1 theta_A)),
                (fp_eval_in_ring_add Fs A phis Hphis), !(fp_eval_in_ring_mul Fs A phis Hphis).
        change (g_op (r_add_group A)) with (fp_add F); change (r_mul A) with (fp_mul F).
        rewrite HM_thA, HB_thA; apply fp_eq_implies_kron; ring. }
      assert (HHs_eq : fp_eq Fs H_mon (fp_scale Fs (f_inv Fs cg) g_eg)).
      { rewrite Hgeg_sc, <- HHs_mon; intro i; rewrite !fp_coeff_scale;
        transitivity (fld_mul Fs (fld_mul Fs cg (f_inv Fs cg)) (fp_coeff Fs Hs i));
        [rewrite (f_inv_r Fs cg Hcg_nz); ring | ring]. }
      rewrite (fp_eval_in_ring_wd Fs A phis Hphis _ _ theta_A theta_A HHs_eq (kron_eq_refl F g1 theta_A)),
              (fp_eval_in_ring_scale Fs A phis Hphis); change (r_mul A) with (fp_mul F).
      rewrite Hgeg_0; apply fp_eq_implies_kron; ring. }
    assert (Hlow1_ge2 : (2 <= length low1)%nat).
    { unfold H_mon in HH_thA; destruct low1 as [|c0 [|c1 low1']]; [| | cbn [length]; lia].
      - (* low1 = [] => [1] =_A 0, impossible! *)
        exfalso; apply (alg_ring_nontrivial K g1 Hg2).
        cbn [app fp_eval_in_ring] in HH_thA.
        destruct Hphis as [_ [_ [_ [_ Hp1]]]].
        change (g_eq (r_add_group A)) with (kron_eq F g1) in Hp1;
        change (g_op (r_add_group A)) with (fp_add F) in *; change (r_mul A) with (fp_mul F) in *;
        change (g_id (r_add_group A)) with (@nil (fld_car F)) in *; change (r_one A) with [fld_1 F] in *.
        transitivity (fp_add F (phis (fld_1 Fs)) (fp_mul F theta_A []));
          [rewrite Hp1; apply fp_eq_implies_kron; ring | exact HH_thA].
      - (* low1 = [c0] => phis (-c0) =_A theta_A, contradicting theta_not_in_im_of_lt_dim! *)
        exfalso; apply (theta_not_in_im_of_lt_dim K g1 Hg2 s Ps HPs_irr HPs_mon HPs_root Hks_lt).
        exists (fld_opp Fs c0).
        cbn [app fp_eval_in_ring] in HH_thA.
        pose proof (phi_opp_hom Fs A phis Hphis c0) as Hopp_c0.
        destruct Hphis as [_ [_ [_ [_ Hp1]]]].
        change (g_eq (r_add_group A)) with (kron_eq F g1) in Hp1, Hopp_c0;
        change (g_op (r_add_group A)) with (fp_add F) in *; change (r_mul A) with (fp_mul F) in *;
        change (g_inv (r_add_group A)) with (fp_opp F) in *;
        change (g_id (r_add_group A)) with (@nil (fld_car F)) in *; change (r_one A) with [fld_1 F] in *.
        rewrite Hp1 in HH_thA.
        rewrite Hopp_c0.
        transitivity (fp_add F (fp_opp F (phis c0))
                               (fp_add F (phis c0) (fp_mul F theta_A (fp_add F [fld_1 F] (fp_mul F theta_A []))))).
        + rewrite HH_thA; apply fp_eq_implies_kron; ring.
        + apply fp_eq_implies_kron; ring. }

    (* Step 2: Stack R1 = Fs[X]/(H_mon) and R2 = R1[Y]/(QH) with 1_{R2} <> 0_{R2}! *)
    set (R1 := KronRing_comm (f_ring Fs) H_mon).
    assert (Hnt_R1 : ~ g_eq (r_add_group R1) (r_one R1) (g_id (r_add_group R1)))
      by (apply (monic_kron_nontrivial (f_ring Fs) low1 Hnt_Fs); lia).
    set (a1_R1 := rk_root (f_ring Fs)).
    set (low1_R1 := map (rk_of (f_ring Fs)) low1).
    set (H_R1 := map (rk_of (f_ring Fs)) H_mon).
    assert (EH_R1 : H_R1 = low1_R1 ++ [r_one R1])
      by (unfold H_R1, H_mon, low1_R1; rewrite map_app; reflexivity).
    assert (Hlen_l1R1 : (2 <= length low1_R1)%nat)
      by (unfold low1_R1; rewrite length_map; exact Hlow1_ge2).
    destruct (rp_horner_div_monic R1 low1_R1 a1_R1 (Nat.le_trans 1 2 _ (Nat.le_succ_diag_r 1) Hlen_l1R1))
      as [low2 [Hlen_low2 [EQH _]]].
    set (QH := fst (rp_horner_div R1 H_R1 a1_R1)).
    assert (EQH_mon : QH = low2 ++ [r_one R1])
      by (unfold QH; rewrite EH_R1; exact EQH).
    assert (Hlow2_pos : (1 <= length low2)%nat)
      by (rewrite Hlen_low2; change (@length (g_carrier (r_add_group R1)) low1_R1) with (length low1_R1); clearbody low1_R1; lia).
    set (R2 := KronRing_comm R1 QH).
    assert (Hnt_R2 : ~ g_eq (r_add_group R2) (r_one R2) (g_id (r_add_group R2)))
      by (unfold R2; rewrite EQH_mon; exact (monic_kron_nontrivial R1 low2 Hnt_R1 Hlow2_pos)).
    pose proof (rbl_eq R1); pose proof (rbl_add R1); pose proof (rbl_mul R1); pose proof (rbl_opp R1).
    pose proof (rbl_peq R1); pose proof (rbl_padd R1); pose proof (rbl_pmul R1); pose proof (rbl_popp R1).
    pose proof (rbl_eq R2); pose proof (rbl_add R2); pose proof (rbl_mul R2); pose proof (rbl_opp R2).

    (* Factor H_R1 = [-a1_R1; 1_{R1}] * QH in R1[Y] *)
    assert (HH_R1_fac : rp_eq R1 H_R1 (rp_mul R1 [g_inv (r_add_group R1) a1_R1; r_one R1] QH)).
    { pose proof (rp_horner_div_spec R1 H_R1 a1_R1) as Hhd; cbv zeta in Hhd.
      unfold QH; destruct (rp_horner_div R1 H_R1 a1_R1) as [qh remh]; cbn [fst].
      destruct Hhd as [Hhd_eq Hhd_ev].
      assert (Hev_lift : rp_eq R1 (rp_eval_at R1 H_R1 [a1_R1]) [rp_eval_at (f_ring Fs) H_mon a1_R1])
        by (exact (rp_eval_at_lift_rk (f_ring Fs) H_mon H_mon a1_R1)).
      pose proof (rk_eval_poly_root (f_ring Fs) H_mon) as Hroot1.
      assert (Hrem0 : g_eq (r_add_group R1) remh (g_id (r_add_group R1))).
      { pose proof (Hhd_ev 0%nat) as E0; pose proof (Hev_lift 0%nat) as E1; cbn [rp_coeff] in E0, E1.
        exact (g_eq_trans (r_add_group R1) _ _ _ E0 (g_eq_trans (r_add_group R1) _ _ _ E1 Hroot1)). }
      assert (Hrem_nil : rp_eq R1 [remh] [])
        by (intros [|i]; cbn [rp_coeff]; [exact Hrem0 | destruct i; apply (g_eq_refl (r_add_group R1))]).
      pose proof (rp_sth R1); pose proof (rp_add_compat R1).
      transitivity (rp_add R1 (rp_mul R1 [g_inv (r_add_group R1) a1_R1; r_one R1] qh) [remh]);
        [exact Hhd_eq | rewrite Hrem_nil; intro i; rewrite rp_coeff_add, rp_coeff_nil; exact (cr_add_0_r R1 _)]. }

    (* Step 3: Homomorphisms Fs -> R1 -> R2 and vanishings at alpha1, alpha2 *)
    set (psi1 := rk_of (f_ring Fs) : fld_car Fs -> g_carrier (r_add_group R1)).
    set (phi1 := (fun q : Q => psi1 (nf_iota_Q Ks q)) : Q -> g_carrier (r_add_group R1)).
    set (psi2 := (fun c : fld_car Fs => rk_of R1 (psi1 c)) : fld_car Fs -> g_carrier (r_add_group R2)).
    set (phi2 := (fun q : Q => rk_of R1 (phi1 q)) : Q -> g_carrier (r_add_group R2)).
    assert (Hid_Fs : is_fld_to_ring_hom Fs (f_ring Fs) (fun x => x))
      by (repeat split; intros; auto; reflexivity).
    assert (Hpsi1 : is_fld_to_ring_hom Fs R1 psi1)
      by (exact (rk_compose_fld_hom (f_ring Fs) Fs H_mon (fun x => x) Hid_Fs)).
    assert (Hphi1 : is_q_ring_hom R1 phi1).
    { apply (rk_q_ring_hom (f_ring Fs) H_mon (nf_iota_Q Ks)).
      destruct (nf_iota_is_hom Ks) as [I1 [I2 [I3 [I4 [I5 _]]]]]; repeat split; assumption. }
    assert (Hpsi2 : is_fld_to_ring_hom Fs R2 psi2)
      by (exact (rk_compose_fld_hom R1 Fs QH psi1 Hpsi1)).
    assert (Hphi2 : is_q_ring_hom R2 phi2)
      by (exact (rk_q_ring_hom R1 QH phi1 Hphi1)).

    set (alpha1 := rk_of R1 a1_R1 : g_carrier (r_add_group R2)).
    set (alpha2 := rk_root R1 : g_carrier (r_add_group R2)).
    assert (Hev_a2_eq : forall (f : list (fld_car Fs)),
      fp_eval_in_ring Fs R2 psi2 f alpha2 = rp_eval_at R1 (map (rk_of (f_ring Fs)) f) alpha2)
      by (induction f as [|c f' IHf]; cbn [map fp_eval_in_ring rp_eval_at]; [reflexivity | rewrite IHf; reflexivity]).
    assert (Hev_a1_eq : forall (f : list (fld_car Fs)),
      fp_eval_in_ring Fs R1 psi1 f a1_R1 = rp_eval_at (f_ring Fs) f a1_R1)
      by (induction f as [|c f' IHf]; cbn [fp_eval_in_ring rp_eval_at]; [reflexivity | rewrite IHf; reflexivity]).
    assert (HH_a1_R1 : g_eq (r_add_group R1) (fp_eval_in_ring Fs R1 psi1 H_mon a1_R1) (g_id (r_add_group R1)))
      by (rewrite (Hev_a1_eq H_mon); exact (rk_eval_poly_root (f_ring Fs) H_mon)).
    assert (HH_a1 : g_eq (r_add_group R2) (fp_eval_in_ring Fs R2 psi2 H_mon alpha1) (g_id (r_add_group R2))).
    { apply (rk_trans R1 QH) with (rk_of R1 (fp_eval_in_ring Fs R1 psi1 H_mon a1_R1));
        [exact (rk_of_eval_lift R1 Fs QH psi1 H_mon a1_R1)
        | apply (rk_trans R1 QH) with (rk_of R1 (g_id (r_add_group R1)));
            [exact (rk_of_compat R1 QH _ _ HH_a1_R1) | exact (rk_of_zero R1 QH)]]. }
    assert (HH_a2 : g_eq (r_add_group R2) (fp_eval_in_ring Fs R2 psi2 H_mon alpha2) (g_id (r_add_group R2))).
    { rewrite (Hev_a2_eq H_mon); fold H_R1.
      exists [g_inv (r_add_group R1) a1_R1; r_one R1].
      pose proof (rp_sth R1); pose proof (rp_rth R1); pose proof (rp_ext R1);
      pose proof (rp_add_compat R1); pose proof (rp_mul_compat R1); pose proof (rp_opp_compat R1).
      transitivity H_R1; [| exact HH_R1_fac].
      transitivity (rp_eval_at R1 H_R1 alpha2);
        [intro i; unfold rp_sub; rewrite rp_coeff_add, rp_coeff_opp, rp_coeff_nil;
         exact (g_eq_trans (r_add_group R1) _ _ _
                 (g_op_compat (r_add_group R1) _ _ _ _ (g_eq_refl _ _) (cr_opp_0 R1))
                 (cr_add_0_r R1 _))
        | exact (rp_eval_at_rk_root_id R1 H_R1)]. }

    (* Deduce M(alpha1) = M(alpha2) = 0 and g1(alpha1, beta1) = g1(alpha2, beta2) = 0 in R2! *)
    destruct HM_div as [UM1 HUM1]; destruct HB_div as [UB1 HUB1].
    assert (HM_a1 : g_eq (r_add_group R2) (qp_eval_ring R2 phi2 M alpha1) (g_id (r_add_group R2))).
    { pose proof (rbl_eq R2); pose proof (rbl_mul R2).
      rewrite <- (eval_map_iota_Ks R2 psi2 phi2 (fun q => rk_refl R1 QH _) M alpha1); fold M_Fs.
      rewrite (fp_eval_in_ring_wd Fs R2 psi2 Hpsi2 _ _ alpha1 alpha1 HUM1 (rk_refl R1 QH _)),
              (fp_eval_in_ring_mul Fs R2 psi2 Hpsi2), HH_a1; exact (cr_mul_0_r R2 _). }
    assert (HM_a2 : g_eq (r_add_group R2) (qp_eval_ring R2 phi2 M alpha2) (g_id (r_add_group R2))).
    { pose proof (rbl_eq R2); pose proof (rbl_mul R2).
      rewrite <- (eval_map_iota_Ks R2 psi2 phi2 (fun q => rk_refl R1 QH _) M alpha2); fold M_Fs.
      rewrite (fp_eval_in_ring_wd Fs R2 psi2 Hpsi2 _ _ alpha2 alpha2 HUM1 (rk_refl R1 QH _)),
              (fp_eval_in_ring_mul Fs R2 psi2 Hpsi2), HH_a2; exact (cr_mul_0_r R2 _). }
    set (zs := psi2 [0; 1%Q]).
    set (b1 := g_op (r_add_group R2) zs (r_mul R2 (phi2 qs_val) alpha1)).
    set (b2 := g_op (r_add_group R2) zs (r_mul R2 (phi2 qs_val) alpha2)).
    assert (HYs_ev : forall al : g_carrier (r_add_group R2),
      g_eq (r_add_group R2) (fp_eval_in_ring Fs R2 psi2 Ys al)
        (g_op (r_add_group R2) zs (r_mul R2 (phi2 qs_val) al))).
    { intro al; unfold Ys; cbn [fp_eval_in_ring]; fold zs.
      pose proof (rbl_eq R2); pose proof (rbl_add R2); pose proof (rbl_mul R2).
      change (psi2 [qs_val]) with (phi2 qs_val).
      rewrite (cr_mul_0_r R2 _), (cr_add_0_r R2 _), (r_mul_comm R2 al (phi2 qs_val)); reflexivity. }
    assert (Hg1_b1 : g_eq (r_add_group R2) (bp_eval_ring R2 phi2 g1 alpha1 b1) (g_id (r_add_group R2))).
    { pose proof (rbl_eq R2); pose proof (rbl_mul R2).
      unfold b1; rewrite <- (bp_eval_ring_wd R2 phi2 Hphi2 g1 g1 alpha1 alpha1 _ _
                              (fun j => fp_eq_refl Q_field _) (rk_refl R1 QH _) (HYs_ev alpha1)),
                        <- (eval_biv_via_poly_ring R2 Ks psi2 phi2 Hpsi2 (fun q => rk_refl R1 QH _) g1 Ys alpha1); fold Bs.
      rewrite (fp_eval_in_ring_wd Fs R2 psi2 Hpsi2 _ _ alpha1 alpha1 HUB1 (rk_refl R1 QH _)),
              (fp_eval_in_ring_mul Fs R2 psi2 Hpsi2), HH_a1; exact (cr_mul_0_r R2 _). }
    assert (Hg1_b2 : g_eq (r_add_group R2) (bp_eval_ring R2 phi2 g1 alpha2 b2) (g_id (r_add_group R2))).
    { pose proof (rbl_eq R2); pose proof (rbl_mul R2).
      unfold b2; rewrite <- (bp_eval_ring_wd R2 phi2 Hphi2 g1 g1 alpha2 alpha2 _ _
                              (fun j => fp_eq_refl Q_field _) (rk_refl R1 QH _) (HYs_ev alpha2)),
                        <- (eval_biv_via_poly_ring R2 Ks psi2 phi2 Hpsi2 (fun q => rk_refl R1 QH _) g1 Ys alpha2); fold Bs.
      rewrite (fp_eval_in_ring_wd Fs R2 psi2 Hpsi2 _ _ alpha2 alpha2 HUB1 (rk_refl R1 QH _)),
              (fp_eval_in_ring_mul Fs R2 psi2 Hpsi2), HH_a2; exact (cr_mul_0_r R2 _). }

    (* Step 4: Cancel [-a1_R1; 1_{R1}] in R1[Y] to prove Delta_M(alpha2, alpha1) =_{R2} 0! *)
    assert (Hdd_0 : g_eq (r_add_group R2) (bp_eval_ring R2 phi2 (qp_div_diff_biv M) alpha2 alpha1) (g_id (r_add_group R2))).
    { set (R1Y := KronRing_comm R1 []).
      assert (Hphi1Y : is_q_ring_hom R1Y phi2) by (exact (rk_q_ring_hom R1 [] phi1 Hphi1)).
      assert (Hpsi1Y : is_fld_to_ring_hom Fs R1Y psi2) by (exact (rk_compose_fld_hom R1 Fs [] psi1 Hpsi1)).
      pose proof (rk_nil_implies_rp_eq R1 _ _
                    (qp_div_diff_ring_factor R1Y phi2 Hphi1Y M alpha2 alpha1)) as Hfac_Y.
      (* In R1Y, M(alpha1) == [M(a1_R1)] == [] *)
      assert (HM_a1_R1 : g_eq (r_add_group R1) (qp_eval_ring R1 phi1 M a1_R1) (g_id (r_add_group R1))).
      { pose proof (rbl_eq R1); pose proof (rbl_mul R1).
        rewrite <- (eval_map_iota_Ks R1 psi1 phi1 (fun q => rk_refl (f_ring Fs) H_mon _) M a1_R1); fold M_Fs.
        rewrite (fp_eval_in_ring_wd Fs R1 psi1 Hpsi1 _ _ a1_R1 a1_R1 HUM1 (rk_refl (f_ring Fs) H_mon _)),
                (fp_eval_in_ring_mul Fs R1 psi1 Hpsi1), HH_a1_R1; exact (cr_mul_0_r R1 _). }
      assert (HM_a1_Y : rp_eq R1 (qp_eval_ring R1Y phi2 M alpha1) []).
      { pose proof (rbl_peq R1);
        transitivity [qp_eval_ring R1 phi1 M a1_R1];
          [exact (qp_eval_ring_lift_const R1 phi1 M a1_R1)
          | intros [|i]; cbn [rp_coeff]; [exact HM_a1_R1 | destruct i; apply (g_eq_refl (r_add_group R1))]]. }
      (* In R1Y, M(alpha2) == UM1_Y * H_R1 == [-a1_R1; 1] * (UM1_Y * QH) *)
      set (UM1_Y := fp_eval_in_ring Fs R1Y psi2 UM1 alpha2).
      assert (HM_a2_Y : rp_eq R1 (qp_eval_ring R1Y phi2 M alpha2)
                                 (rp_mul R1 [g_inv (r_add_group R1) a1_R1; r_one R1] (rp_mul R1 UM1_Y QH))).
      { pose proof (rbl_peq R1); pose proof (rbl_pmul R1).
        pose proof (rk_nil_implies_rp_eq R1 _ _
          (eval_map_iota_Ks R1Y psi2 phi2 (fun q => rk_refl R1 [] _) M alpha2)) as Em1; fold M_Fs in Em1.
        pose proof (rk_nil_implies_rp_eq R1 _ _
          (fp_eval_in_ring_wd Fs R1Y psi2 Hpsi1Y _ _ alpha2 alpha2 HUM1 (rk_refl R1 [] _))) as Em2.
        pose proof (rk_nil_implies_rp_eq R1 _ _
          (fp_eval_in_ring_mul Fs R1Y psi2 Hpsi1Y UM1 H_mon alpha2)) as Em3.
        change (r_mul R1Y) with (rp_mul R1) in Em3; fold UM1_Y in Em3.
        assert (EH_Y : rp_eq R1 (fp_eval_in_ring Fs R1Y psi2 H_mon alpha2) H_R1).
        { assert (Hev_Y_eq : forall f : list (fld_car Fs),
            fp_eval_in_ring Fs R1Y psi2 f alpha2 = rp_eval_at R1 (map (rk_of (f_ring Fs)) f) alpha2)
            by (induction f as [|c f' IHf]; cbn [map fp_eval_in_ring rp_eval_at]; [reflexivity | rewrite IHf; reflexivity]).
          rewrite (Hev_Y_eq H_mon); fold H_R1; exact (rp_eval_at_rk_root_id R1 H_R1). }
        rewrite <- Em1, Em2, Em3, EH_Y, HH_R1_fac; apply (rp_mul_swap_l R1). }
      assert (Hlin_Y : rp_eq R1 (rsub R1Y alpha2 alpha1) [g_inv (r_add_group R1) a1_R1; r_one R1])
        by (exact (rsub_root_const R1 a1_R1)).
      set (DD_Y := bp_eval_ring R1Y phi2 (qp_div_diff_biv M) alpha2 alpha1) in *.
      assert (Hcan0 : rp_eq R1 (rp_mul R1 [g_inv (r_add_group R1) a1_R1; r_one R1]
                                          (rp_sub R1 DD_Y (rp_mul R1 UM1_Y QH))) []).
      { pose proof (rbl_eq R1); pose proof (rbl_add R1); pose proof (rbl_mul R1); pose proof (rbl_opp R1);
        pose proof (rbl_peq R1); pose proof (rbl_padd R1); pose proof (rbl_pmul R1); pose proof (rbl_popp R1).
        unfold rsub in Hfac_Y; change (g_op (r_add_group R1Y)) with (rp_add R1) in Hfac_Y;
        change (g_inv (r_add_group R1Y)) with (rp_opp R1) in Hfac_Y;
        change (r_mul R1Y) with (rp_mul R1) in Hfac_Y.
        change (rsub R1Y alpha2 alpha1) with (rp_add R1 alpha2 (rp_opp R1 alpha1)) in Hlin_Y.
        rewrite HM_a2_Y, HM_a1_Y, Hlin_Y in Hfac_Y.
        exact (rp_cancel_prep R1 _ _ _ Hfac_Y). }
      pose proof (rp_cancel_monic_linear R1 a1_R1 _ Hcan0) as Hsub_qh.
      assert (Hqp_Y2 : forall p0 x0, qp_eval_ring R1Y phi2 p0 x0 = qp_eval_ring R2 phi2 p0 x0)
        by (intros p0 x0; induction p0 as [|c0 p0' IHp0]; cbn [qp_eval_ring]; [reflexivity | rewrite IHp0; reflexivity]).
      assert (Hbp_Y2 : forall B0 x0 y0, bp_eval_ring R1Y phi2 B0 x0 y0 = bp_eval_ring R2 phi2 B0 x0 y0)
        by (intros B0 x0 y0; induction B0 as [|row0 B0' IHB0]; cbn [bp_eval_ring]; [reflexivity | rewrite Hqp_Y2, IHB0; reflexivity]).
      unfold DD_Y in Hsub_qh; rewrite Hbp_Y2 in Hsub_qh.
      exact (rp_sub_zero_to_rk R1 _ QH UM1_Y Hsub_qh). }

    (* Step 5: Apply annihilator_chain_in_R to R2! *)
    exact (annihilator_chain_in_R R2 phi2 Hphi2 Hnt_R2 K g1 Hg2 qs_val zs alpha1 alpha2
             HM_a1 HM_a2 Hdd_0 Hg1_b1 Hg1_b2).
  Qed.

End BadShiftVanishes.


#[local] Arguments Qinv : simpl never.
#[local] Arguments Qdiv : simpl never.
#[local] Arguments inject_Z : simpl never.
#[local] Arguments Nat.leb : simpl never.
#[local] Arguments Nat.ltb : simpl never.
#[local] Arguments Nat.eqb : simpl never.

(* ---- 4B.14: Polynomial Homomorphism Transport, Linear Products & Root Adjunction ---- *)

Definition fp_linear_prod (F : Field) (rs : list (fld_car F)) : list (fld_car F) :=
  fold_right (fun r acc => fp_mul F [fld_opp F r; fld_1 F] acc) [fld_1 F] rs.

Section EvalAndHomTransport.
  Variable F1 F2 : Field.
  Variable kappa : fld_car F1 -> fld_car F2.
  Hypothesis Hkap : is_field_hom F1 F2 kappa.

  #[local] Instance eht_eq1 : Equivalence (fld_eq F1) := fld_sth F1.
  #[local] Instance eht_add1 : Proper (fld_eq F1 ==> fld_eq F1 ==> fld_eq F1) (fld_add F1) := Radd_ext (fld_ext F1).
  #[local] Instance eht_mul1 : Proper (fld_eq F1 ==> fld_eq F1 ==> fld_eq F1) (fld_mul F1) := Rmul_ext (fld_ext F1).
  #[local] Instance eht_opp1 : Proper (fld_eq F1 ==> fld_eq F1) (fld_opp F1) := Ropp_ext (fld_ext F1).
  Add Ring eht_r1 : (fld_rth F1) (setoid (fld_sth F1) (fld_ext F1)).
  #[local] Instance eht_peq1 : Equivalence (fp_eq F1) := fp_sth F1.

  #[local] Instance eht_eq2 : Equivalence (fld_eq F2) := fld_sth F2.
  #[local] Instance eht_add2 : Proper (fld_eq F2 ==> fld_eq F2 ==> fld_eq F2) (fld_add F2) := Radd_ext (fld_ext F2).
  #[local] Instance eht_mul2 : Proper (fld_eq F2 ==> fld_eq F2 ==> fld_eq F2) (fld_mul F2) := Rmul_ext (fld_ext F2).
  #[local] Instance eht_opp2 : Proper (fld_eq F2 ==> fld_eq F2) (fld_opp F2) := Ropp_ext (fld_ext F2).
  Add Ring eht_r2 : (fld_rth F2) (setoid (fld_sth F2) (fld_ext F2)).
  #[local] Instance eht_peq2 : Equivalence (fp_eq F2) := fp_sth F2.
  #[local] Instance eht_padd2 : Proper (fp_eq F2 ==> fp_eq F2 ==> fp_eq F2) (fp_add F2) := Radd_ext (fp_ext F2).
  #[local] Instance eht_pmul2 : Proper (fp_eq F2 ==> fp_eq F2 ==> fp_eq F2) (fp_mul F2) := Rmul_ext (fp_ext F2).
  #[local] Instance eht_pscale2 : Proper (fld_eq F2 ==> fp_eq F2 ==> fp_eq F2) (fp_scale F2) := fp_scale_proper F2.
  #[local] Instance eht_kap_proper : Proper (fld_eq F1 ==> fld_eq F2) kappa :=
    fun x y Hxy => proj1 Hkap x y Hxy.
  Add Ring eht_pr2 : (fp_rth F2) (setoid (fp_sth F2) (fp_ext F2)).

  Lemma kap_opp : forall a : fld_car F1, fld_eq F2 (kappa (fld_opp F1 a)) (fld_opp F2 (kappa a)).
  Proof.
    intro a; destruct Hkap as [Hwd [Hadd [_ [H0 _]]]].
    assert (Hs : fld_eq F2 (fld_add F2 (kappa a) (kappa (fld_opp F1 a))) (fld_0 F2)).
    { rewrite <- Hadd, <- H0; apply Hwd; ring. }
    transitivity (fld_add F2 (fld_opp F2 (kappa a)) (fld_add F2 (kappa a) (kappa (fld_opp F1 a))));
      [ring | rewrite Hs; ring].
  Qed.

  Lemma fp_coeff_map_hom : forall (p : list (fld_car F1)) (i : nat),
    fld_eq F2 (fp_coeff F2 (map kappa p) i) (kappa (fp_coeff F1 p i)).
  Proof.
    induction p as [|a p' IH]; intros [|i]; simpl.
    - symmetry; exact (proj1 (proj2 (proj2 (proj2 Hkap)))).
    - symmetry; exact (proj1 (proj2 (proj2 (proj2 Hkap)))).
    - reflexivity.
    - exact (IH i).
  Qed.

  Lemma fp_map_hom_wd : forall p q : list (fld_car F1),
    fp_eq F1 p q -> fp_eq F2 (map kappa p) (map kappa q).
  Proof.
    intros p q Hpq i; rewrite !fp_coeff_map_hom; exact (proj1 Hkap _ _ (Hpq i)).
  Qed.

  Lemma fp_map_hom_add : forall p q : list (fld_car F1),
    fp_eq F2 (map kappa (fp_add F1 p q)) (fp_add F2 (map kappa p) (map kappa q)).
  Proof.
    intros p q i; rewrite fp_coeff_map_hom, !fp_coeff_add, !fp_coeff_map_hom.
    exact (proj1 (proj2 Hkap) _ _).
  Qed.

  Lemma fp_map_hom_scale : forall (c : fld_car F1) (p : list (fld_car F1)),
    fp_eq F2 (map kappa (fp_scale F1 c p)) (fp_scale F2 (kappa c) (map kappa p)).
  Proof.
    intros c p i; rewrite fp_coeff_map_hom, !fp_coeff_scale, fp_coeff_map_hom.
    exact (proj1 (proj2 (proj2 Hkap)) _ _).
  Qed.

  Lemma fp_map_hom_mul : forall p q : list (fld_car F1),
    fp_eq F2 (map kappa (fp_mul F1 p q)) (fp_mul F2 (map kappa p) (map kappa q)).
  Proof.
    induction p as [|a p' IH]; intro q; cbn [fp_mul map]; [reflexivity |].
    rewrite fp_map_hom_add, fp_map_hom_scale; cbn [map].
    destruct Hkap as [_ [_ [_ [H0 _]]]].
    intro i; rewrite !fp_coeff_add; destruct i as [|j]; cbn [fp_coeff].
    - rewrite H0; ring.
    - rewrite (IH q j); reflexivity.
  Qed.

  Lemma fp_map_hom_divides : forall u v : list (fld_car F1),
    fp_divides F1 u v -> fp_divides F2 (map kappa u) (map kappa v).
  Proof.
    intros u v [q Hq]; exists (map kappa q).
    rewrite (fp_map_hom_wd _ _ Hq); apply fp_map_hom_mul.
  Qed.

  Lemma fp_map_hom_len :
    forall (eq1 : forall x y : fld_car F1, {fld_eq F1 x y} + {~ fld_eq F1 x y})
           (eq2 : forall x y : fld_car F2, {fld_eq F2 x y} + {~ fld_eq F2 x y}),
      (forall p : list (fld_car F1),
        fp_len F2 eq2 (map kappa p) = fp_len F1 eq1 p).
  Proof.
    intros eq1 eq2 p.
    destruct Hkap as [Hwd [Hadd [_ [H0 [_ Hinj]]]]].
    destruct (fp_len F1 eq1 p) as [|d] eqn:Ep.
    - apply (proj2 (fp_len_zero_iff F2 eq2 _)); intro i.
      rewrite fp_coeff_map_hom, (Hwd _ _ (proj1 (fp_len_zero_iff F1 eq1 p) Ep i)); exact H0.
    - apply Nat.le_antisymm.
      + apply fp_len_le_iff; intros i Hi.
        rewrite fp_coeff_map_hom, (Hwd _ _ (proj1 (fp_len_le_iff F1 eq1 p (S d)) ltac:(lia) i Hi)); exact H0.
      + destruct (Nat.le_gt_cases (S d) (fp_len F2 eq2 (map kappa p))) as [Hge | Hlt]; [exact Hge |].
        exfalso; apply (fp_coeff_last_nz F1 eq1 p d Ep), Hinj.
        rewrite <- fp_coeff_map_hom.
        exact (proj1 (fp_len_le_iff F2 eq2 (map kappa p) _) (Nat.le_refl _) d ltac:(lia)).
  Qed.

  Lemma fp_map_hom_linear_prod : forall rs : list (fld_car F1),
    fp_eq F2 (map kappa (fp_linear_prod F1 rs)) (fp_linear_prod F2 (map kappa rs)).
  Proof.
    induction rs as [|r rs' IH]; cbn [fp_linear_prod fold_right map].
    - destruct Hkap as [_ [_ [_ [_ [H1 _]]]]]; intros [|i]; simpl; [exact H1 | destruct i; reflexivity].
    - rewrite fp_map_hom_mul, IH.
      assert (Hlin : fp_eq F2 [kappa (fld_opp F1 r); kappa (fld_1 F1)] [fld_opp F2 (kappa r); fld_1 F2]).
      { destruct Hkap as [_ [_ [_ [_ [H1 _]]]]].
        intros [|[|i]]; simpl; [apply kap_opp | exact H1 | destruct i; reflexivity]. }
      rewrite Hlin; reflexivity.
  Qed.

  Lemma fp_eval_ext_eq_map_id : forall (p : list (fld_car F1)) (x : fld_car F2),
    fp_eval_ext F1 F2 kappa p x = fp_eval_ext F2 F2 (fun y => y) (map kappa p) x.
  Proof.
    induction p as [|a p' IH]; intro x; cbn [map fp_eval_ext]; [reflexivity | rewrite IH; reflexivity].
  Qed.

  Lemma fp_eval_ext_scale_gen : forall (c : fld_car F1) (p : list (fld_car F1)) (x : fld_car F2),
    fld_eq F2 (fp_eval_ext F1 F2 kappa (fp_scale F1 c p) x)
              (fld_mul F2 (kappa c) (fp_eval_ext F1 F2 kappa p x)).
  Proof.
    intros c p x; induction p as [|a p' IH]; cbn [fp_scale fp_eval_ext].
    - ring.
    - destruct Hkap as [_ [_ [Hmul _]]]; rewrite Hmul, IH; ring.
  Qed.

  Lemma fp_eval_ext_add_gen : forall (p q : list (fld_car F1)) (x : fld_car F2),
    fld_eq F2 (fp_eval_ext F1 F2 kappa (fp_add F1 p q) x)
              (fld_add F2 (fp_eval_ext F1 F2 kappa p x) (fp_eval_ext F1 F2 kappa q x)).
  Proof.
    induction p as [|a p' IH]; intros [|b q'] x; cbn [fp_add fp_eval_ext]; try ring.
    destruct Hkap as [_ [Hadd _]]; rewrite Hadd, (IH q' x); ring.
  Qed.

  Lemma fp_eval_ext_mul_gen : forall (p q : list (fld_car F1)) (x : fld_car F2),
    fld_eq F2 (fp_eval_ext F1 F2 kappa (fp_mul F1 p q) x)
              (fld_mul F2 (fp_eval_ext F1 F2 kappa p x) (fp_eval_ext F1 F2 kappa q x)).
  Proof.
    induction p as [|a p' IH]; intros q x; cbn [fp_mul fp_eval_ext]; [ring |].
    rewrite fp_eval_ext_add_gen, fp_eval_ext_scale_gen; cbn [fp_eval_ext].
    destruct Hkap as [_ [_ [_ [H0 _]]]]; rewrite H0, (IH q x); ring.
  Qed.

  Lemma fp_eval_ext_wd_gen : forall (p q : list (fld_car F1)) (x y : fld_car F2),
    fp_eq F1 p q -> fld_eq F2 x y ->
    fld_eq F2 (fp_eval_ext F1 F2 kappa p x) (fp_eval_ext F1 F2 kappa q y).
  Proof.
    assert (Hnil : forall (h : list (fld_car F1)) (z : fld_car F2),
      fp_eq F1 h [] -> fld_eq F2 (fp_eval_ext F1 F2 kappa h z) (fld_0 F2)).
    { induction h as [|a h' IHh]; intros z Hh; cbn [fp_eval_ext]; [reflexivity |].
      pose proof (Hh 0%nat) as Ha0; simpl in Ha0.
      destruct Hkap as [Hwd [_ [_ [H0 _]]]].
      rewrite (Hwd _ _ Ha0), H0, (IHh z (fun k => Hh (S k))); ring. }
    induction p as [|a p' IH]; intros [|b q'] x y Hpq Hxy.
    - reflexivity.
    - symmetry; apply Hnil; symmetry; exact Hpq.
    - apply Hnil; exact Hpq.
    - cbn [fp_eval_ext]; pose proof (Hpq 0%nat) as Hab; simpl in Hab.
      rewrite (proj1 Hkap _ _ Hab), (IH q' x y (fun k => Hpq (S k)) Hxy), Hxy; reflexivity.
  Qed.

End EvalAndHomTransport.

(* Any monic divisor of a product of monic linear factors splits into linear factors *)
Section DivisorOfLinearProd.
  Variable F : Field.
  Hypothesis eq_dec : forall x y : fld_car F, {fld_eq F x y} + {~ fld_eq F x y}.
  Hypothesis Hnt : ~ fld_eq F (fld_1 F) (fld_0 F).

  #[local] Instance dlp_eq : Equivalence (fld_eq F) := fld_sth F.
  #[local] Instance dlp_add : Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_add F) := Radd_ext (fld_ext F).
  #[local] Instance dlp_mul : Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_mul F) := Rmul_ext (fld_ext F).
  #[local] Instance dlp_opp : Proper (fld_eq F ==> fld_eq F) (fld_opp F) := Ropp_ext (fld_ext F).
  Add Ring dlp_rf : (fld_rth F) (setoid (fld_sth F) (fld_ext F)).
  #[local] Instance dlp_peq : Equivalence (fp_eq F) := fp_sth F.
  #[local] Instance dlp_padd : Proper (fp_eq F ==> fp_eq F ==> fp_eq F) (fp_add F) := Radd_ext (fp_ext F).
  #[local] Instance dlp_pmul : Proper (fp_eq F ==> fp_eq F ==> fp_eq F) (fp_mul F) := Rmul_ext (fp_ext F).
  #[local] Instance dlp_popp : Proper (fp_eq F ==> fp_eq F) (fp_opp F) := Ropp_ext (fp_ext F).
  Add Ring dlp_pf : (fp_rth F) (setoid (fp_sth F) (fp_ext F)).

  Lemma fp_len_monic_lin_F : forall r : fld_car F,
    fp_len F eq_dec [fld_opp F r; fld_1 F] = 2%nat.
  Proof.
    intro r; apply Nat.le_antisymm.
    - apply fp_len_le_iff; intros [|[|i]] Hi; try lia; simpl; destruct i; reflexivity.
    - destruct (fp_len F eq_dec [fld_opp F r; fld_1 F]) as [|[|k]] eqn:El; [| | lia].
      + exfalso; apply Hnt; exact (proj1 (fp_len_zero_iff F eq_dec [fld_opp F r; fld_1 F]) El 1%nat).
      + exfalso; apply Hnt; exact (proj1 (fp_len_le_iff F eq_dec [fld_opp F r; fld_1 F] 1) ltac:(lia) 1%nat (Nat.le_refl _)).
  Qed.

  Lemma fp_len_linear_prod_F : forall rs : list (fld_car F),
    fp_len F eq_dec (fp_linear_prod F rs) = S (length rs).
  Proof.
    induction rs as [|r rs' IH]; cbn [fp_linear_prod fold_right length].
    - apply Nat.le_antisymm.
      + apply fp_len_le_iff; intros [|i] Hi; [lia | simpl; destruct i; reflexivity].
      + destruct (fp_len F eq_dec [fld_1 F]) as [|k] eqn:El; [| lia].
        exfalso; apply Hnt; exact (proj1 (fp_len_zero_iff F eq_dec [fld_1 F]) El 0%nat).
    - pose proof (fp_len_monic_lin_F r) as Hlin.
      exact (fp_len_mul_nonzero F eq_dec [fld_opp F r; fld_1 F] (fp_linear_prod F rs') 1%nat (length rs') Hlin IH).
  Qed.

  Theorem fp_divisor_of_linear_prod_splits : forall (rs : list (fld_car F)) (u : list (fld_car F)),
    (1 <= fp_len F eq_dec u)%nat ->
    fld_eq F (fp_coeff F u (pred (fp_len F eq_dec u))) (fld_1 F) ->
    fp_divides F u (fp_linear_prod F rs) ->
    exists sub_rs : list (fld_car F),
      length sub_rs = pred (fp_len F eq_dec u) /\
      fp_eq F u (fp_linear_prod F sub_rs).
  Proof.
    induction rs as [|r rs' IH]; intros u Hu1 Hu_mon Hdiv.
    - (* u divides [1_F] => fp_len u = 1 => u == [1_F] *)
      destruct Hdiv as [ku Hku].
      pose proof (fp_len_linear_prod_F []) as Hlen1; cbn [length] in Hlen1.
      assert (Hu_len1 : fp_len F eq_dec u = 1%nat).
      { destruct (fp_len F eq_dec ku) as [|dku] eqn:Eku.
        - exfalso; pose proof (proj1 (fp_len_zero_iff F eq_dec ku) Eku) as Hku0.
          assert (Hz : fp_eq F (fp_linear_prod F []) []) by (rewrite Hku, Hku0; ring).
          pose proof (proj2 (fp_len_zero_iff F eq_dec _) Hz); lia.
        - destruct (fp_len F eq_dec u) as [|du] eqn:Eu; [lia |].
          pose proof (fp_len_mul_nonzero F eq_dec ku u dku du Eku Eu) as Hml.
          rewrite <- (fp_len_compat F eq_dec _ _ Hku), Hlen1 in Hml; lia. }
      exists []; split; [rewrite Hu_len1; reflexivity |].
      destruct (fp_len_1_is_const F eq_dec u Hu_len1) as [_ Hu_c].
      rewrite Hu_len1 in Hu_mon; simpl pred in Hu_mon.
      rewrite Hu_c; cbn [fp_linear_prod fold_right]; intros [|i]; simpl; [exact Hu_mon | destruct i; reflexivity].
    - (* rs = r :: rs' *)
      destruct (Nat.eq_dec (fp_len F eq_dec u) 1%nat) as [Hu_len1 | Hu_ge2].
      + exists []; split; [rewrite Hu_len1; reflexivity |].
        destruct (fp_len_1_is_const F eq_dec u Hu_len1) as [_ Hu_c].
        rewrite Hu_len1 in Hu_mon; simpl pred in Hu_mon.
        rewrite Hu_c; cbn [fp_linear_prod fold_right]; intros [|i]; simpl; [exact Hu_mon | destruct i; reflexivity].
      + assert (Hu2 : (2 <= fp_len F eq_dec u)%nat) by lia.
        set (lin := [fld_opp F r; fld_1 F]).
        set (P' := fp_linear_prod F rs').
        change (fp_divides F u (fp_mul F lin P')) in Hdiv.
        pose proof (fp_len_monic_lin_F r) as Hlin2; fold lin in Hlin2.
        pose proof (fp_egcd_spec F eq_dec u lin) as Heg.
        destruct (fp_egcd F eq_dec u lin) as [[g0 u0] v0] eqn:Eeg.
        destruct Heg as [Hbez [Hg0_u [Hg0_lin Hpos]]].
        assert (Hg0_pos : (1 <= fp_len F eq_dec g0)%nat) by (apply Hpos; left; lia).
        assert (Hg0_le2 : (fp_len F eq_dec g0 <= 2)%nat).
        { destruct Hg0_lin as [kl Hkl].
          destruct (fp_len F eq_dec kl) as [|dkl] eqn:Ekl.
          - exfalso; pose proof (proj1 (fp_len_zero_iff F eq_dec kl) Ekl) as Hkl0.
            assert (Hz : fp_eq F lin []) by (rewrite Hkl, Hkl0; ring).
            pose proof (proj2 (fp_len_zero_iff F eq_dec lin) Hz); lia.
          - destruct (fp_len F eq_dec g0) as [|dg0] eqn:Eg0; [lia |].
            pose proof (fp_len_mul_nonzero F eq_dec kl g0 dkl dg0 Ekl Eg0) as Hml.
            rewrite <- (fp_len_compat F eq_dec _ _ Hkl), Hlin2 in Hml; lia. }
        destruct (Nat.eq_dec (fp_len F eq_dec g0) 1%nat) as [Hg0_1 | Hg0_2].
        * assert (Heg1 : fp_len F eq_dec (fst (fst (fp_egcd F eq_dec u lin))) = 1%nat)
            by (rewrite Eeg; exact Hg0_1).
          exact (IH u Hu1 Hu_mon (fp_coprime_gauss F eq_dec u lin P' Heg1 Hdiv)).
        * assert (Hg0_eq2 : fp_len F eq_dec g0 = fp_len F eq_dec lin) by lia.
          destruct (fp_divides_same_len F eq_dec g0 lin Hnt ltac:(lia) Hg0_eq2 Hg0_lin) as [k1 Hk1].
          destruct Hg0_u as [k2 Hk2].
          set (q := fp_mul F k2 k1).
          assert (Hu_fac : fp_eq F u (fp_mul F q lin))
            by (unfold q; rewrite Hk2, Hk1; ring).
          assert (Hq_len : fp_len F eq_dec q = pred (fp_len F eq_dec u)).
          { destruct (fp_len F eq_dec q) as [|dq] eqn:Eq.
            - exfalso; pose proof (proj1 (fp_len_zero_iff F eq_dec q) Eq) as Hq0.
              assert (Hz : fp_eq F u []) by (rewrite Hu_fac, Hq0; ring).
              pose proof (proj2 (fp_len_zero_iff F eq_dec u) Hz); lia.
            - pose proof (fp_len_mul_nonzero F eq_dec q lin dq 1%nat Eq Hlin2) as Hml.
              rewrite <- (fp_len_compat F eq_dec _ _ Hu_fac) in Hml; lia. }
          assert (Hq1 : (1 <= fp_len F eq_dec q)%nat) by lia.
          assert (Hq_mon : fld_eq F (fp_coeff F q (pred (fp_len F eq_dec q))) (fld_1 F)).
          { destruct (fp_len F eq_dec q) as [|dq] eqn:Eq; [lia |]; simpl pred.
            pose proof (proj1 (fp_mul_coeff_top F eq_dec q lin dq 1%nat ltac:(lia) ltac:(lia))) as Hmt.
            assert (Hu_top : fld_eq F (fp_coeff F u (dq + 1)%nat) (fld_1 F))
              by (replace (dq + 1)%nat with (pred (fp_len F eq_dec u)) by lia; exact Hu_mon).
            pose proof (Hu_fac (dq + 1)%nat) as Huf; rewrite Hu_top, Hmt in Huf.
            unfold lin in Huf; simpl fp_coeff in Huf.
            transitivity (fld_mul F (fp_coeff F q dq) (fld_1 F)); [ring | symmetry; exact Huf]. }
          (* Cancel lin from lin * P' == ku * (q * lin) via rp_cancel_monic_linear (f_ring F)! *)
          assert (Hq_div : fp_divides F q P').
          { destruct Hdiv as [ku Hku]; exists ku.
            assert (Hcan : rp_eq (f_ring F)
              (rp_mul (f_ring F) [g_inv (r_add_group (f_ring F)) r; r_one (f_ring F)]
                      (rp_sub (f_ring F) P' (fp_mul F ku q))) []).
            { change (rp_eq (f_ring F)) with (fp_eq F);
              change (rp_mul (f_ring F)) with (fp_mul F);
              change (rp_sub (f_ring F)) with (fp_sub F);
              change (g_inv (r_add_group (f_ring F))) with (fld_opp F);
              change (r_one (f_ring F)) with (fld_1 F); fold lin.
              transitivity (fp_sub F (fp_mul F lin P') (fp_mul F ku (fp_mul F q lin)));
                [unfold fp_sub; ring | unfold fp_sub; rewrite Hku, <- Hu_fac; ring]. }
            pose proof (rp_cancel_monic_linear (f_ring F) r _ Hcan) as Hsub0.
            change (fp_eq F (fp_sub F P' (fp_mul F ku q)) []) in Hsub0.
            transitivity (fp_add F (fp_sub F P' (fp_mul F ku q)) (fp_mul F ku q));
              [unfold fp_sub; ring | rewrite Hsub0; ring]. }
          destruct (IH q Hq1 Hq_mon Hq_div) as [sub_q [HLsub Hq_eq]].
          exists (r :: sub_q); split; [simpl; lia |].
          change (fp_linear_prod F (r :: sub_q)) with (fp_mul F lin (fp_linear_prod F sub_q)).
          rewrite Hu_fac, Hq_eq; ring.
  Qed.

End DivisorOfLinearProd.

(* ---- 4B.15: Executable Root Adjunction & Linear Splitting over SimpleNF ---- *)

Fixpoint nf_shift_loop (K : SimpleNF) (g1 : list (fld_car (nf_field K)))
  (adjoin_rec : list (fld_car (nf_field K)) -> NFExtData)
  (s rem_shifts : nat) : NFExtData :=
  let F := nf_field K in
  let d := nf_dim K in
  let m := pred (fp_len F (nf_eq_dec K) g1) in
  let D := (d * m)%nat in
  match rem_shifts with
  | 0%nat => mkNFExtData (nf_poly K) [0; 1] []
  | S rem' =>
      let gamma_s := shift_gamma K s in
      let mu_s := alg_mu K g1 gamma_s in
      let qs := qp_factor mu_s in
      match alg_scan_factors K g1 gamma_s qs with
      | FSR_ProperSplit ug => adjoin_rec ug
      | FSR_IrredRoot Ps =>
          if (pred (qp_len Ps) =? D)%nat then
            let c_th := min_dep_poly D
              (alg_vec K g1 (fp_opp F [[0; 1%Q]]) ::
               map (alg_vec K g1) (pows_in_A K g1 gamma_s D)) in
            let theta' := qp_qred (qp_scale (/ hd 0 c_th) (tl c_th)) in
            let alpha' := qp_qred (qp_add [0; 1] (qp_scale (inject_Z (Z.of_nat s)) theta')) in
            mkNFExtData Ps theta' alpha'
          else
            nf_shift_loop K g1 adjoin_rec (S s) rem'
      | FSR_Fallback => mkNFExtData (nf_poly K) [0; 1] []
      end
  end.

Fixpoint nf_adjoin_raw (fuel : nat) (K : SimpleNF)
  (g : list (fld_car (nf_field K))) : NFExtData :=
  let F := nf_field K in
  match fuel with
  | 0%nat => mkNFExtData (nf_poly K) [0; 1] []
  | S fuel' =>
      if (fp_len F (nf_eq_dec K) g <=? 2)%nat then
        let g1 := fp_monic_F F (nf_eq_dec K) g in
        mkNFExtData (nf_poly K) [0; 1] (fp_opp Q_field (fp_coeff F g1 0))
      else
        let g1 := fp_monic_F F (nf_eq_dec K) g in
        let d := nf_dim K in
        let m := pred (fp_len F (nf_eq_dec K) g1) in
        let B := (((d * m) * (d * m)) * (d * d))%nat in
        nf_shift_loop K g1 (nf_adjoin_raw fuel' K) 0%nat (S B)
  end.

Section FieldRingHelpers.
  Variable F0 : Field.
  #[local] Instance frh_eq : Equivalence (fld_eq F0) := fld_sth F0.
  #[local] Instance frh_add : Proper (fld_eq F0 ==> fld_eq F0 ==> fld_eq F0) (fld_add F0) := Radd_ext (fld_ext F0).
  #[local] Instance frh_mul : Proper (fld_eq F0 ==> fld_eq F0 ==> fld_eq F0) (fld_mul F0) := Rmul_ext (fld_ext F0).
  #[local] Instance frh_opp : Proper (fld_eq F0 ==> fld_eq F0) (fld_opp F0) := Ropp_ext (fld_ext F0).
  Add Ring frh_rf : (fld_rth F0) (setoid (fld_sth F0) (fld_ext F0)).

  Lemma fld_mul_0_r_F : forall x : fld_car F0, fld_eq F0 (fld_mul F0 x (fld_0 F0)) (fld_0 F0).
  Proof. intro x; ring. Qed.

  Lemma fld_mul_1_r_F : forall x : fld_car F0, fld_eq F0 x (fld_mul F0 x (fld_1 F0)).
  Proof. intro x; ring. Qed.

  Lemma fld_lin_root_0_F : forall c : fld_car F0,
    fld_eq F0 (fld_add F0 c (fld_mul F0 (fld_opp F0 c)
                (fld_add F0 (fld_1 F0) (fld_mul F0 (fld_opp F0 c) (fld_0 F0))))) (fld_0 F0).
  Proof. intro c; ring. Qed.
End FieldRingHelpers.

Lemma nf_eval_at_gen_id : forall (K : SimpleNF) (f : fld_car (nf_field K)),
  fld_eq (nf_field K) (fp_eval_ext Q_field (nf_field K) (nf_iota_Q K) f [0; 1]) f.
Proof.
  intros K f; set (F := nf_field K).
  pose proof (fld_sth F); pose proof (fld_ext F); pose proof (fld_rth F).
  induction f as [|c f' IH]; cbn [fp_eval_ext].
  - apply (g_eq_refl (r_add_group (f_ring F))).
  - apply (g_eq_trans (r_add_group (f_ring F))) with
      (fld_add F (nf_iota_Q K c) (fld_mul F [0; 1] f')).
    + apply (g_op_compat (r_add_group (f_ring F))); [apply (g_eq_refl _) |].
      apply (r_mul_compat (f_ring F)); [apply (g_eq_refl _) | exact IH].
    + apply fp_eq_implies_kron; unfold nf_iota_Q, kron_of.
      change (fld_add F) with (fp_add Q_field); change (fld_mul F) with (fp_mul Q_field).
      intros [|i]; cbn [fp_mul]; rewrite !fp_coeff_add, !fp_coeff_scale; cbn [fp_coeff];
      [qfld_norm; ring | rewrite !fp_coeff_add, !fp_coeff_scale; destruct i; cbn [fp_coeff]; qfld_norm; ring].
Qed.

Lemma nf_adjoin_raw_spec : forall (fuel : nat) (K : SimpleNF)
  (g : list (fld_car (nf_field K))),
  let F := nf_field K in
  (2 <= fp_len F (nf_eq_dec K) g)%nat ->
  (fp_len F (nf_eq_dec K) g <= fuel)%nat ->
  let res := nf_adjoin_raw fuel K g in
  exists (Hirr : fp_irreducible Q_field Qeq_dec (nfe_poly res))
         (Hmon : qp_coeff (nfe_poly res) (pred (qp_len (nfe_poly res))) == 1),
    let K' := mkSimpleNF (nfe_poly res) Hirr Hmon in
    let kappa := fun f : fld_car F =>
      fp_eval_ext Q_field (nf_field K') (nf_iota_Q K') f (nfe_theta res) in
    is_field_hom F (nf_field K') kappa /\
    fld_eq (nf_field K')
           (fp_eval_ext F (nf_field K') kappa g (nfe_root res))
           (fld_0 (nf_field K')).
Proof.
  induction fuel as [|fuel' IH]; intros K g F Hg2 Hle; [lia |]; cbv zeta.
  cbn [nf_adjoin_raw]; fold F.
  pose proof (nf_nontrivial K) as HntF; fold F in HntF.
  destruct (fp_monic_F_spec F (nf_eq_dec K) g HntF ltac:(lia))
    as [Hg1_len_l [Hg1_len [Hg1_mon [_ [ld [Hld_nz Hg_sc]]]]]].
  set (g1 := fp_monic_F F (nf_eq_dec K) g) in *.
  destruct ((fp_len F (nf_eq_dec K) g <=? 2)%nat) eqn:Ele2.
  - (* Linear case: fp_len g = 2 *)
    apply Nat.leb_le in Ele2.
    assert (Hg1_2 : fp_len F (nf_eq_dec K) g1 = 2%nat) by lia.
    exists (nf_irr K), (nf_monic K); cbv zeta; cbn [nfe_poly nfe_theta nfe_root].
    set (K' := mkSimpleNF (nf_poly K) (nf_irr K) (nf_monic K)).
    set (F' := nf_field K').
    (* Note F' and F are definitionally KronExt Q_field Qeq_dec (nf_poly K) (nf_irr K)! *)
    change F' with F; change (nf_iota_Q K') with (nf_iota_Q K).
    set (kappa := fun f : fld_car F => fp_eval_ext Q_field F (nf_iota_Q K) f [0; 1]).
    pose proof (fld_sth F) as EF; pose proof (fld_ext F) as ExtF; pose proof (fld_rth F) as RthF.
    assert (Hkap_id : forall f : fld_car F, fld_eq F (kappa f) f) by exact (nf_eval_at_gen_id K).
    assert (Hkap_hom : is_field_hom F F kappa).
    { repeat split.
      - intros a b Hab; transitivity a; [exact (Hkap_id a) | transitivity b; [exact Hab | symmetry; exact (Hkap_id b)]].
      - intros a b; transitivity (fld_add F a b);
          [exact (Hkap_id _) | symmetry; exact (Radd_ext ExtF _ _ (Hkap_id a) _ _ (Hkap_id b))].
      - intros a b; transitivity (fld_mul F a b);
          [exact (Hkap_id _) | symmetry; exact (Rmul_ext ExtF _ _ (Hkap_id a) _ _ (Hkap_id b))].
      - exact (Hkap_id _).
      - exact (Hkap_id _).
      - intros a Ha0; transitivity (kappa a); [symmetry; exact (Hkap_id a) | exact Ha0]. }
    split; [exact Hkap_hom |].
    set (alpha := fp_opp Q_field (fp_coeff F g1 0) : fld_car F).
    assert (Hg1_form : fp_eq F g1 [fp_coeff F g1 0; fld_1 F]).
    { assert (Hg_2 : fp_len F (nf_eq_dec K) g = 2%nat) by lia.
      rewrite Hg_2 in Hg1_mon; simpl pred in Hg1_mon.
      intros [|[|i]]; [reflexivity | exact Hg1_mon |].
      simpl fp_coeff at 2; destruct i;
      apply (proj1 (fp_len_le_iff F (nf_eq_dec K) g1 2) ltac:(lia)); lia. }
    pose proof (Rmul_ext ExtF) as Mp; pose proof (Radd_ext ExtF) as Ap.
    rewrite (fp_eval_ext_wd_gen F F kappa Hkap_hom _ _ alpha alpha Hg_sc (g_eq_refl (r_add_group (f_ring F)) _)),
            (fp_eval_ext_scale_gen F F kappa Hkap_hom ld g1 alpha),
            (fp_eval_ext_wd_gen F F kappa Hkap_hom _ _ alpha alpha Hg1_form (g_eq_refl (r_add_group (f_ring F)) _)).
    cbn [fp_eval_ext].
    rewrite (Hkap_id (fp_coeff F g1 0)), (Hkap_id (fld_1 F)).
    change alpha with (fld_opp F (fp_coeff F g1 0)).
    rewrite (fld_lin_root_0_F F (fp_coeff F g1 0)); apply (fld_mul_0_r_F F).
  - (* Degree >= 2 case: shift loop over s = 0 .. B *)
    apply Nat.leb_gt in Ele2.
    assert (Hg1_ge3 : (3 <= fp_len F (nf_eq_dec K) g1)%nat) by lia.
    assert (Hg1_2_nf : (2 <= fp_len (nf_field K) (nf_eq_dec K) g1)%nat) by (unfold F in Hg1_ge3; lia).
    set (d := nf_dim K).
    set (m := pred (fp_len F (nf_eq_dec K) g1)).
    set (D := (d * m)%nat).
    set (B := (((d * m) * (d * m)) * (d * d))%nat).
    assert (Hloop : forall (rem s : nat),
      (s + rem = S B)%nat ->
      (forall j : nat, (j < s)%nat -> qp_eval (R_bad K g1) (inject_Z (Z.of_nat j)) == 0) ->
      let res := nf_shift_loop K g1 (nf_adjoin_raw fuel' K) s rem in
      exists (Hirr : fp_irreducible Q_field Qeq_dec (nfe_poly res))
             (Hmon : qp_coeff (nfe_poly res) (pred (qp_len (nfe_poly res))) == 1),
        let K' := mkSimpleNF (nfe_poly res) Hirr Hmon in
        let kappa := fun f : fld_car F =>
          fp_eval_ext Q_field (nf_field K') (nf_iota_Q K') f (nfe_theta res) in
        is_field_hom F (nf_field K') kappa /\
        fld_eq (nf_field K')
               (fp_eval_ext F (nf_field K') kappa g (nfe_root res))
               (fld_0 (nf_field K'))).
    { induction rem as [|rem' IHr]; intros s Hs_sum Hbad_prev; cbv zeta.
      - (* All S B shifts were bad => R_bad K g1 vanishes at 0 .. B, contradiction! *)
        exfalso.
        destruct (R_bad_spec K g1 Hg1_2_nf) as [HR2 HR_deg].
        fold F d m in HR_deg; fold B in HR_deg.
        assert (Hs_eq : s = S B) by lia.
        assert (HR_len : (qp_len (R_bad K g1) <= S B)%nat) by (unfold qp_deg in HR_deg; lia).
        assert (HR0 : qp_eq (R_bad K g1) []).
        { apply (qp_eq_of_agree_nat (S B) (R_bad K g1) [] HR_len ltac:(cbn [qp_len fp_len fp_trim length]; lia)).
          intros j Hj; cbn [qp_eval]; apply Hbad_prev; lia. }
        pose proof (proj2 (fp_len_zero_iff Q_field Qeq_dec (R_bad K g1)) HR0); lia.
      - cbn [nf_shift_loop]; fold F d m D.
        set (gamma_s := shift_gamma K s).
        set (mu_s := alg_mu K g1 gamma_s).
        destruct (alg_mu_annihilates K g1 gamma_s Hg1_2_nf)
          as [Hmu2 [Hmu_deg [Hmu_mon Hmu_ann]]]; fold F mu_s in Hmu2, Hmu_deg, Hmu_mon, Hmu_ann; fold d m D in Hmu_deg.
        set (qs := qp_factor mu_s).
        destruct (qp_factor_spec mu_s Hmu2) as [_ [Hqs_all Hqs_prod]]; fold qs in Hqs_all, Hqs_prod.
        (* Since mu_s is monic, qp_monic mu_s == mu_s == qp_prod_list qs *)
        assert (Hmu_prod : qp_eq mu_s (qp_prod_list qs)).
        { destruct (qp_monic_spec mu_s ltac:(lia)) as [Hml [Hmm [cm [Hcm_nz Hcm_eq]]]].
          assert (Hcm1 : cm == 1).
          { pose proof (Hcm_eq (qp_deg mu_s)) as Hd; rewrite fp_coeff_scale in Hd;
            unfold qp_deg in *; qfld_norm; nra. }
          rewrite Hcm_eq, Hcm1, <- Hqs_prod; intro i; rewrite fp_coeff_scale; qfld_norm; ring. }
        assert (Hprod_ann : kron_eq F g1 (qp_eval_ring (alg_ring K g1) (alg_q_hom K) (qp_prod_list qs) gamma_s) []).
        { apply (kron_eq_trans F g1) with (qp_eval_ring (alg_ring K g1) (alg_q_hom K) mu_s gamma_s);
            [| exact Hmu_ann].
          exact (qp_eval_ring_wd (alg_ring K g1) (alg_q_hom K) (alg_q_hom_spec K g1)
                   _ _ gamma_s gamma_s (fp_eq_sym Q_field _ _ Hmu_prod) (kron_eq_refl F g1 _)). }
        pose proof (alg_scan_factors_spec K g1 gamma_s qs Hg1_2_nf Hqs_all Hprod_ann) as Hscan.
        destruct (alg_scan_factors K g1 gamma_s qs) as [ug | Ps |]; [| | contradiction].
        + (* ProperSplit ug: recurse on ug with fuel'! *)
          destruct Hscan as [Hug2 [Hug_lt [ku Hku]]].
          destruct (IH K ug Hug2 ltac:(unfold F in *; lia)) as [Hirr [Hmon [Hkap Hug_root]]].
          exists Hirr, Hmon; cbv zeta.
          set (K' := mkSimpleNF (nfe_poly (nf_adjoin_raw fuel' K ug)) Hirr Hmon) in *.
          set (F' := nf_field K') in *.
          set (kappa := fun f : fld_car F => fp_eval_ext Q_field F' (nf_iota_Q K') f (nfe_theta (nf_adjoin_raw fuel' K ug))) in *.
          set (alpha := nfe_root (nf_adjoin_raw fuel' K ug)) in *.
          split; [exact Hkap |].
          pose proof (fld_sth F'); pose proof (fld_ext F'); pose proof (fld_rth F');
          pose proof (Rmul_ext (fld_ext F')); fold F in Hku, Hug_root; fold kappa alpha in Hug_root.
          rewrite (fp_eval_ext_wd_gen F F' kappa Hkap _ _ alpha alpha Hg_sc (g_eq_refl (r_add_group (f_ring F')) _)),
                  (fp_eval_ext_scale_gen F F' kappa Hkap ld g1 alpha),
                  (fp_eval_ext_wd_gen F F' kappa Hkap _ _ alpha alpha Hku (g_eq_refl (r_add_group (f_ring F')) _)),
                  (fp_eval_ext_mul_gen F F' kappa Hkap ku ug alpha),
                  Hug_root, (fld_mul_0_r_F F' _); apply (fld_mul_0_r_F F').
        + (* IrredRoot Ps: check pred (qp_len Ps) =? D *)
          destruct Hscan as [HIn_Ps [HPs_irr [HPs_mon HPs_root]]].
          pose proof (qp_deg_prod_list_ge Ps qs HIn_Ps Hqs_all) as HPs_le_prod.
          rewrite <- (fp_len_compat Q_field Qeq_dec _ _ Hmu_prod) in HPs_le_prod.
          assert (HPs_deg_le : (pred (qp_len Ps) <= D)%nat) by (unfold qp_deg in Hmu_deg; lia).
          destruct ((pred (qp_len Ps) =? D)%nat) eqn:Edeg.
          * (* GOOD SHIFT: alg_good_shift_extract! *)
            apply Nat.eqb_eq in Edeg.
            exists HPs_irr, HPs_mon; cbv zeta; cbn [nfe_poly nfe_theta nfe_root].
            destruct (alg_good_shift_extract K g1 Hg1_2_nf s Ps HPs_irr HPs_mon HPs_root Edeg)
              as [Hkap Hg1_root].
            match goal with
            | |- is_field_hom _ ?Fk ?kap /\ fld_eq _ (fp_eval_ext _ _ _ _ ?alp) _ =>
                split; [exact Hkap |];
                apply (g_eq_trans (r_add_group (f_ring Fk))) with
                  (fld_mul Fk (kap ld) (fp_eval_ext F Fk kap g1 alp));
                [apply (g_eq_trans (r_add_group (f_ring Fk))) with
                   (fp_eval_ext F Fk kap (fp_scale F ld g1) alp);
                 [exact (fp_eval_ext_wd_gen F Fk kap Hkap g (fp_scale F ld g1) alp alp
                           Hg_sc (g_eq_refl (r_add_group (f_ring Fk)) alp))
                 | exact (fp_eval_ext_scale_gen F Fk kap Hkap ld g1 alp)]
                | apply (g_eq_trans (r_add_group (f_ring Fk))) with
                    (fld_mul Fk (kap ld) (fld_0 Fk));
                  [exact (r_mul_compat (f_ring Fk) _ _ _ _ (g_eq_refl _ _) Hg1_root)
                  | exact (fld_mul_0_r_F Fk _)]]
            end.
          * (* BAD SHIFT: nf_bad_shift_eval_zero gives (R_bad K g1)(s) == 0! *)
            apply Nat.eqb_neq in Edeg.
            assert (Hks_lt : (pred (qp_len Ps) < D)%nat) by lia.
            pose proof (nf_bad_shift_eval_zero K g1 Hg1_2_nf s Ps HPs_irr HPs_mon HPs_root Hks_lt) as Hrs0.
            apply (IHr (S s) ltac:(lia)).
            intros j Hj; destruct (Nat.eq_dec j s) as [-> | Hne];
              [exact Hrs0 | apply Hbad_prev; lia]. }
    exact (Hloop (S B) 0%nat eq_refl (fun j Hj => ltac:(lia))).
Qed.

(** ★★ CONSTRUCTIVE KRONECKER–TRAGER ROOT ADJUNCTION OVER ANY SimpleNF:
    Every nonconstant polynomial g over K = Q[x]/(M(x)) acquires a root in a
    computable simple extension K' = Q[x]/(M'(x)) via an injective field embedding! *)
Theorem nf_adjoin_one_root : forall (K : SimpleNF)
  (g : list (fld_car (nf_field K))),
  (2 <= fp_len (nf_field K) (nf_eq_dec K) g)%nat ->
  exists (K' : SimpleNF)
         (kappa : fld_car (nf_field K) -> fld_car (nf_field K'))
         (alpha : fld_car (nf_field K')),
    is_field_hom (nf_field K) (nf_field K') kappa /\
    fld_eq (nf_field K')
           (fp_eval_ext (nf_field K) (nf_field K') kappa g alpha)
           (fld_0 (nf_field K')).
Proof.
  intros K g Hg2.
  destruct (nf_adjoin_raw_spec (fp_len (nf_field K) (nf_eq_dec K) g) K g Hg2 (Nat.le_refl _))
    as [Hirr [Hmon [Hkap Hroot]]].
  set (res := nf_adjoin_raw (fp_len (nf_field K) (nf_eq_dec K) g) K g) in *.
  exists (mkSimpleNF (nfe_poly res) Hirr Hmon),
         (fun f => fp_eval_ext Q_field (nf_field (mkSimpleNF (nfe_poly res) Hirr Hmon))
                               (nf_iota_Q (mkSimpleNF (nfe_poly res) Hirr Hmon)) f (nfe_theta res)),
         (nfe_root res).
  split; assumption.
Qed.

Lemma nf_split_linear_monic : forall (deg : nat) (K : SimpleNF)
  (g1 : list (fld_car (nf_field K))),
  fp_len (nf_field K) (nf_eq_dec K) g1 = S deg ->
  fld_eq (nf_field K) (fp_coeff (nf_field K) g1 deg) (fld_1 (nf_field K)) ->
  exists (K' : SimpleNF)
         (kappa : fld_car (nf_field K) -> fld_car (nf_field K'))
         (roots : list (fld_car (nf_field K'))),
    is_field_hom (nf_field K) (nf_field K') kappa /\
    length roots = deg /\
    fp_eq (nf_field K') (map kappa g1) (fp_linear_prod (nf_field K') roots).
Proof.
  induction deg as [|deg' IH]; intros K g1 Hlen Hmon.
  - (* deg = 0: g1 == [1_K] *)
    set (F := nf_field K).
    assert (Hid : is_field_hom F F (fun x => x)).
    { repeat split; intros; auto; apply (g_eq_refl (r_add_group (f_ring F))). }
    exists K, (fun x => x), []; split; [exact Hid | split; [reflexivity |]].
    destruct (fp_len_1_is_const F (nf_eq_dec K) g1 Hlen) as [_ Hg1_c].
    rewrite map_id; cbn [fp_linear_prod fold_right].
    pose proof (fp_sth F); transitivity [fp_coeff F g1 0]; [exact Hg1_c |].
    intros [|i]; simpl; [exact Hmon | destruct i; apply (g_eq_refl (r_add_group (f_ring F)))].
  - (* deg = S deg' >= 1: adjoin one root r1, factor out (t - r1), recurse! *)
    set (F := nf_field K) in *.
    destruct (nf_adjoin_one_root K g1 ltac:(unfold F in Hlen; lia)) as [K1 [kappa1 [r1 [Hkap1 Hroot1]]]].
    set (F1 := nf_field K1) in *.
    pose proof (nf_nontrivial K1) as Hnt1; fold F1 in Hnt1.
    pose proof (fld_sth F1); pose proof (fld_ext F1); pose proof (fld_rth F1);
    pose proof (fp_sth F1); pose proof (fp_ext F1); pose proof (fp_rth F1);
    pose proof (Radd_ext (fld_ext F1)); pose proof (Rmul_ext (fld_ext F1)); pose proof (Ropp_ext (fld_ext F1));
    pose proof (Radd_ext (fp_ext F1)); pose proof (Rmul_ext (fp_ext F1)); pose proof (Ropp_ext (fp_ext F1)).
    set (g1_F1 := map kappa1 g1).
    assert (Hg1F1_len : fp_len F1 (nf_eq_dec K1) g1_F1 = S (S deg'))
      by (unfold g1_F1; rewrite (fp_map_hom_len F F1 kappa1 Hkap1 (nf_eq_dec K) (nf_eq_dec K1)); exact Hlen).
    assert (Hg1F1_root : fld_eq F1 (fp_eval_ext F1 F1 (fun x => x) g1_F1 r1) (fld_0 F1))
      by (unfold g1_F1, F1; rewrite <- (fp_eval_ext_eq_map_id (nf_field K) (nf_field K1) kappa1 g1 r1); exact Hroot1).
    destruct (fp_factor_root_F F1 (nf_eq_dec K1) g1_F1 r1 Hnt1 Hg1F1_root)
      as [Hlin2 [Hfac1 Hq1_len_fn]].
    set (lin1 := [fld_opp F1 r1; fld_1 F1]) in *.
    set (q1 := fst (fp_divmod F1 (nf_eq_dec K1) g1_F1 lin1)) in *.
    assert (Hq1_len : fp_len F1 (nf_eq_dec K1) q1 = S deg')
      by (apply Hq1_len_fn; [exact Hg1F1_len | lia]).
    assert (Hq1_mon : fld_eq F1 (fp_coeff F1 q1 deg') (fld_1 F1)).
    { pose proof (proj1 (fp_mul_coeff_top F1 (nf_eq_dec K1) q1 lin1 deg' 1%nat ltac:(lia) ltac:(lia))) as Hmt.
      pose proof (Hfac1 (deg' + 1)%nat) as Htop.
      rewrite Hmt in Htop; unfold lin1 in Htop; simpl fp_coeff in Htop.
      assert (Hg1F1_top : fld_eq F1 (fp_coeff F1 g1_F1 (deg' + 1)%nat) (fld_1 F1)).
      { replace (deg' + 1)%nat with (S deg') by lia.
        unfold g1_F1, F1; unfold F in Hmon;
        rewrite (fp_coeff_map_hom (nf_field K) (nf_field K1) kappa1 Hkap1), (proj1 Hkap1 _ _ Hmon).
        exact (proj1 (proj2 (proj2 (proj2 (proj2 Hkap1))))). }
      rewrite Hg1F1_top in Htop.
      transitivity (fld_mul F1 (fp_coeff F1 q1 deg') (fld_1 F1));
        [apply (fld_mul_1_r_F F1) | symmetry; exact Htop]. }
    destruct (IH K1 q1 Hq1_len Hq1_mon) as [K2 [kappa2 [rs' [Hkap2 [HLrs' Hq1_split]]]]].
    set (F2 := nf_field K2) in *.
    pose proof (fp_sth F2); pose proof (fp_ext F2); pose proof (fp_rth F2);
    pose proof (Radd_ext (fp_ext F2)); pose proof (Rmul_ext (fp_ext F2)); pose proof (Ropp_ext (fp_ext F2));
    pose proof (fld_sth F2); pose proof (fld_ext F2); pose proof (fld_rth F2);
    pose proof (Radd_ext (fld_ext F2)); pose proof (Rmul_ext (fld_ext F2)); pose proof (Ropp_ext (fld_ext F2)).
    exists K2, (fun x : fld_car (nf_field K) => kappa2 (kappa1 x)), (kappa2 r1 :: rs').
    split; [exact (field_hom_comp F F1 F2 kappa1 kappa2 Hkap1 Hkap2) |].
    split; [simpl; f_equal; exact HLrs' |].
    rewrite <- map_map.
    transitivity (map kappa2 (fp_mul F1 q1 lin1));
      [exact (fp_map_hom_wd F1 F2 kappa2 Hkap2 _ _ Hfac1) |].
    transitivity (fp_mul F2 (map kappa2 q1) (map kappa2 lin1));
      [exact (fp_map_hom_mul F1 F2 kappa2 Hkap2 q1 lin1) |].
    change (fp_linear_prod F2 (kappa2 r1 :: rs'))
      with (fp_mul F2 [fld_opp F2 (kappa2 r1); fld_1 F2] (fp_linear_prod F2 rs')).
    assert (Hlin_k2 : fp_eq F2 (map kappa2 lin1) [fld_opp F2 (kappa2 r1); fld_1 F2]).
    { unfold lin1; cbn [map]; intros [|[|i]]; simpl;
      [exact (kap_opp F1 F2 kappa2 Hkap2 r1)
      | exact (proj1 (proj2 (proj2 (proj2 (proj2 Hkap2)))))
      | destruct i; reflexivity]. }
    transitivity (fp_mul F2 (fp_linear_prod F2 rs') [fld_opp F2 (kappa2 r1); fld_1 F2]);
      [exact (fp_mul_compat F2 _ _ _ _ Hq1_split Hlin_k2) | apply (fp_mul_comm F2)].
Qed.

(** ★★ COMPLETE LINEAR SPLITTING OVER ANY SimpleNF:
    Every nonzero polynomial g over K = Q[x]/(M(x)) factors completely into linear
    factors c_lead * prod_i (t - r_i) in an explicit computable simple extension K'! *)
Theorem nf_split_linear : forall (K : SimpleNF) (g : list (fld_car (nf_field K))),
  (1 <= fp_len (nf_field K) (nf_eq_dec K) g)%nat ->
  exists (K' : SimpleNF)
         (kappa : fld_car (nf_field K) -> fld_car (nf_field K'))
         (c_lead : fld_car (nf_field K))
         (roots : list (fld_car (nf_field K'))),
    is_field_hom (nf_field K) (nf_field K') kappa /\
    ~ fld_eq (nf_field K) c_lead (fld_0 (nf_field K)) /\
    length roots = pred (fp_len (nf_field K) (nf_eq_dec K) g) /\
    fp_eq (nf_field K') (map kappa g)
          (fp_scale (nf_field K') (kappa c_lead) (fp_linear_prod (nf_field K') roots)).
Proof.
  intros K g Hg1.
  set (F := nf_field K) in *.
  destruct (fp_monic_F_spec F (nf_eq_dec K) g (nf_nontrivial K) Hg1)
    as [_ [Hg1_len [Hg1_mon [_ [c_lead [Hc_nz Hg_sc]]]]]].
  set (g1 := fp_monic_F F (nf_eq_dec K) g) in *.
  assert (Hlen_S : fp_len F (nf_eq_dec K) g1 = S (pred (fp_len F (nf_eq_dec K) g))) by lia.
  destruct (nf_split_linear_monic (pred (fp_len F (nf_eq_dec K) g)) K g1 Hlen_S Hg1_mon)
    as [K' [kappa [roots [Hkap [HLr Hsplit]]]]].
  set (F' := nf_field K') in *.
  exists K', kappa, c_lead, roots.
  split; [exact Hkap | split; [exact Hc_nz | split; [exact HLr |]]].
  pose proof (fp_sth F').
  transitivity (map kappa (fp_scale F c_lead g1));
    [exact (fp_map_hom_wd F F' kappa Hkap _ _ Hg_sc) |].
  transitivity (fp_scale F' (kappa c_lead) (map kappa g1));
    [exact (fp_map_hom_scale F F' kappa Hkap c_lead g1) |].
  exact (fp_scale_proper F' _ _ (g_eq_refl (r_add_group (f_ring F')) _) _ _ Hsplit).
Qed.

(* ===================================================================== *)
(*  SECTION 4C: EXECUTABLE ZORN-FREE PROCESS ALGEBRAIC CLOSURE Qbar_tower *)
(* ===================================================================== *)

(* ---- 4C.1: Cantor Pairing & Computable Enumeration of Q[x] via Countability_Q ---- *)

Fixpoint tri_nat (n : nat) : nat :=
  match n with
  | 0%nat => 0%nat
  | S n' => (S n' + tri_nat n')%nat
  end.

Lemma tri_nat_ge_arg : forall n : nat, (n <= tri_nat n)%nat.
Proof. destruct n; simpl; lia. Qed.

Definition pair_nat (a b : nat) : nat := (tri_nat (a + b) + a)%nat.

Fixpoint unpair_walk (k a b : nat) : nat * nat :=
  match k with
  | 0%nat => (a, b)
  | S k' =>
      match b with
      | 0%nat => unpair_walk k' 0%nat (S a)
      | S b' => unpair_walk k' (S a) b'
      end
  end.

Definition unpair_nat (n : nat) : nat * nat := unpair_walk n 0%nat 0%nat.

Lemma unpair_walk_shift : forall (b0 a0 rem : nat),
  unpair_walk (rem + b0) a0 b0 = unpair_walk rem (a0 + b0) 0%nat.
Proof.
  induction b0 as [|b' IHb]; intros a0 rem.
  - replace (rem + 0)%nat with rem by lia; replace (a0 + 0)%nat with a0 by lia; reflexivity.
  - replace (rem + S b')%nat with (S (rem + b')) by lia; cbn [unpair_walk].
    rewrite (IHb (S a0) rem); replace (S a0 + b')%nat with (a0 + S b')%nat by lia; reflexivity.
Qed.

Lemma unpair_walk_tri : forall (s rem : nat),
  unpair_walk (rem + tri_nat s) 0%nat 0%nat = unpair_walk rem 0%nat s.
Proof.
  induction s as [|s' IHs]; intro rem.
  - cbn [tri_nat]; replace (rem + 0)%nat with rem by lia; reflexivity.
  - cbn [tri_nat]; replace (rem + (S s' + tri_nat s'))%nat with ((S rem + s') + tri_nat s')%nat by lia.
    rewrite IHs, (unpair_walk_shift s' 0%nat (S rem)); simpl; reflexivity.
Qed.

Lemma unpair_walk_diag : forall (k c b : nat),
  unpair_walk k c (k + b) = ((c + k)%nat, b).
Proof.
  induction k as [|k' IHk]; intros c b.
  - simpl; replace (c + 0)%nat with c by lia; reflexivity.
  - replace (S k' + b)%nat with (S (k' + b)) by lia; cbn [unpair_walk].
    rewrite IHk; replace (S c + k')%nat with (c + S k')%nat by lia; reflexivity.
Qed.

Lemma unpair_pair_nat : forall a b : nat, unpair_nat (pair_nat a b) = (a, b).
Proof.
  intros a b; unfold unpair_nat, pair_nat.
  replace (tri_nat (a + b) + a)%nat with (a + tri_nat (a + b))%nat by lia.
  rewrite unpair_walk_tri, unpair_walk_diag; simpl; reflexivity.
Qed.

Lemma pair_nat_ge_snd : forall a b : nat, (b <= pair_nat a b)%nat.
Proof.
  intros a b; unfold pair_nat; pose proof (tri_nat_ge_arg (a + b)); lia.
Qed.

Fixpoint encode_nat_list (l : list nat) : nat :=
  match l with
  | [] => 0%nat
  | h :: t => S (pair_nat h (encode_nat_list t))
  end.

Fixpoint decode_nat_list_fuel (fuel code : nat) : list nat :=
  match fuel, code with
  | 0%nat, _ => []
  | _, 0%nat => []
  | S fuel', S m =>
      let '(h, t_code) := unpair_nat m in
      h :: decode_nat_list_fuel fuel' t_code
  end.

Definition decode_nat_list (code : nat) : list nat :=
  decode_nat_list_fuel code code.

Lemma decode_encode_nat_list : forall l : list nat,
  decode_nat_list (encode_nat_list l) = l.
Proof.
  assert (Hgen : forall (fuel : nat) (l : list nat),
    (encode_nat_list l <= fuel)%nat ->
    decode_nat_list_fuel fuel (encode_nat_list l) = l).
  { induction fuel as [|fuel' IH]; intros [|h t] Hle; cbn [encode_nat_list] in *;
      [reflexivity | lia | reflexivity |].
    cbn [decode_nat_list_fuel]; rewrite unpair_pair_nat; f_equal.
    apply IH; pose proof (pair_nat_ge_snd h (encode_nat_list t)); lia. }
  intro l; exact (Hgen (encode_nat_list l) l (Nat.le_refl _)).
Qed.

Definition encode_QPoly (p : QPoly) : nat :=
  encode_nat_list (map CQ.index_of_Q p).

Definition decode_QPoly (code : nat) : QPoly :=
  map CQ.enum_Q (decode_nat_list code).

Lemma decode_encode_QPoly : forall p : QPoly,
  qp_eq (decode_QPoly (encode_QPoly p)) p.
Proof.
  intro p; unfold decode_QPoly, encode_QPoly; rewrite decode_encode_nat_list, map_map.
  induction p as [|c p' IH]; intro i;
    [reflexivity | destruct i as [|j]; simpl; [apply CQ.enum_Q_index_id | exact (IH j)]].
Qed.

(* ---- 4C.2: Eisenstein Polynomial t^(2D) - 2 & Strict Dimension Growth ---- *)

Lemma prime_2 : prime 2%Z.
Proof.
  apply prime_intro; [lia |].
  intros n Hn; assert (n = 1)%Z by lia; subst n.
  apply rel_prime_1.
Qed.

Definition eisenstein_az (D : nat) : list Z :=
  (-2)%Z :: repeat 0%Z (pred (2 * D)) ++ [1%Z].

Definition eisenstein_Q (D : nat) : QPoly :=
  zp_to_Q (eisenstein_az D).

Lemma eisenstein_Q_irr_and_len : forall D : nat,
  (1 <= D)%nat ->
  fp_irreducible Q_field Qeq_dec (eisenstein_Q D) /\
  fp_len Q_field Qeq_dec (eisenstein_Q D) = S (2 * D).
Proof.
  intros D HD1.
  set (az := eisenstein_az D).
  assert (HLaz : length az = S (2 * D))
    by (unfold az, eisenstein_az; cbn [length]; rewrite length_app, repeat_length; simpl; lia).
  assert (Hlast : last az 0%Z = 1%Z).
  { unfold az, eisenstein_az.
    assert (Hlast_app : forall (k : nat), last ((-2)%Z :: repeat 0%Z k ++ [1%Z]) 0%Z = 1%Z).
    { induction k as [|k' IHk]; simpl; [reflexivity |].
      destruct (repeat 0%Z k' ++ [1%Z]) eqn:E; [destruct k'; simpl in E; discriminate | exact IHk]. }
    apply Hlast_app. }
  assert (HirrQ : irreducible_Q (eisenstein_Q D)).
  { unfold eisenstein_Q; apply (eisenstein_irreducible_Q az 2%Z prime_2).
    - lia.
    - rewrite Hlast; lia.
    - rewrite Hlast; intros [k Hk]; assert (k <= 0 \/ 1 <= k)%Z as [?|?] by lia; nia.
    - intros [|j] Hi.
      + unfold az, eisenstein_az; simpl; exists (-1)%Z; lia.
      + unfold az, eisenstein_az; cbn [zp_coeff].
        assert (Hz : forall (k m : nat), (m < k)%nat -> zp_coeff (repeat 0%Z k ++ [1%Z]) m = 0%Z)
          by (induction k as [|k' IHk]; intros [|m] Hm; simpl; try lia; apply IHk; lia).
        rewrite (Hz (pred (2 * D)) j ltac:(lia)); apply Z.divide_0_r.
    - unfold az, eisenstein_az; cbn [zp_coeff].
      intros [k Hk]; assert (k <= -1 \/ k = 0 \/ 1 <= k)%Z as [?|[?|?]] by lia; nia. }
  destruct (irreducible_Q_to_fp (eisenstein_Q D) HirrQ) as [Hirr Hlen].
  unfold poly_degree in Hlen;
  assert (HLq : length (eisenstein_Q D) = S (2 * D))
    by (unfold eisenstein_Q, zp_to_Q; fold az; rewrite length_map; exact HLaz).
  rewrite HLq in Hlen; split; [exact Hirr | lia].
Qed.

Lemma eisenstein_root_dim_bound : forall (D : nat) (K' : SimpleNF)
  (alpha : fld_car (nf_field K')),
  (1 <= D)%nat ->
  fld_eq (nf_field K') (fp_eval_ext Q_field (nf_field K') (nf_iota_Q K') (eisenstein_Q D) alpha)
         (fld_0 (nf_field K')) ->
  (2 * D <= nf_dim K')%nat.
Proof.
  intros D K' alpha HD1 Hroot.
  destruct (eisenstein_Q_irr_and_len D HD1) as [Hirr_E Hlen_E].
  set (KE := KronExt Q_field Qeq_dec (eisenstein_Q D) Hirr_E).
  set (F' := nf_field K').
  destruct (root_induces_kron_hom F' (nf_iota_Q K') (nf_iota_is_hom K') (nf_nontrivial K')
              (eisenstein_Q D) Hirr_E alpha Hroot) as [Hpsi Hpsi_q].
  set (psi := fun f : fld_car KE => fp_eval_ext Q_field F' (nf_iota_Q K') f alpha) in *.
  destruct (kron_power_basis Q_field Qeq_dec (eisenstein_Q D) Hirr_E) as [[_ Hind_E] Hlen_BE].
  rewrite Hlen_E in Hind_E, Hlen_BE; simpl pred in Hind_E, Hlen_BE.
  set (BE := kron_pows Q_field (2 * D)) in *.
  destruct (kron_power_basis Q_field Qeq_dec (nf_poly K') (nf_irr K')) as [[Hsp_K' _] Hlen_BK'].
  change (pred (fp_len Q_field Qeq_dec (nf_poly K'))) with (nf_dim K') in Hsp_K', Hlen_BK'.
  set (BK' := kron_pows Q_field (nf_dim K')) in *.
  (* Map BE via psi into F': linearly independent of length 2 * D! *)
  assert (Hlen_map : length (map psi BE) = (2 * D)%nat)
    by (rewrite length_map; exact Hlen_BE).
  assert (Hlc_psi : forall (cs : list (fld_car Q_field)) (vs : list (fld_car KE)),
    length cs = length vs ->
    fld_eq F' (lin_comb Q_field F' (nf_iota_Q K') cs (map psi vs))
              (psi (lin_comb Q_field KE (kron_of Q_field) cs vs))).
  { pose proof (fld_sth F'); pose proof (Radd_ext (fld_ext F')); pose proof (Rmul_ext (fld_ext F')).
    induction cs as [|c cs' IHc]; intros [|v vs'] HL; cbn [length map lin_comb] in *; try lia.
    - symmetry; exact (proj1 (proj2 (proj2 (proj2 Hpsi)))).
    - destruct Hpsi as [Hwd [Hadd [Hmul _]]]; fold KE in Hadd, Hmul.
      unfold psi in *; rewrite Hadd, Hmul, <- (IHc vs' ltac:(lia)), (Hpsi_q c); reflexivity. }
  assert (Hind_map : lin_indep Q_field F' (nf_iota_Q K') (map psi BE)).
  { intros cs HLcs Hrel.
    rewrite length_map in HLcs.
    pose proof (Hlc_psi cs BE HLcs) as Hlc.
    destruct Hpsi as [_ [_ [_ [_ [_ Hinj]]]]].
    apply (Hind_E cs HLcs), Hinj.
    exact (g_eq_trans (r_add_group (f_ring F')) _ _ _
             (g_eq_sym (r_add_group (f_ring F')) _ _ Hlc) Hrel). }
  assert (Hsp_in : Forall (in_span Q_field F' (nf_iota_Q K') BK') (map psi BE)).
  { clear -Hsp_K'; induction (map psi BE) as [|x xs IH]; constructor; [apply Hsp_K' | exact IH]. }
  rewrite <- Hlen_map, <- Hlen_BK'.
  exact (steinitz_bound Q_field F' (nf_iota_Q K') (nf_iota_is_hom K') Qeq_dec Q_field_nontrivial
           (2 * D)%nat (map psi BE) BK' Hlen_map Hind_map Hsp_in).
Qed.

(* ---- 4C.3: Type-Level Root Adjunction & Linear Splitting Steps ---- *)

Lemma nf_adjoin_raw_irr : forall (K : SimpleNF) (g : list (fld_car (nf_field K))),
  (2 <= fp_len (nf_field K) (nf_eq_dec K) g)%nat ->
  fp_irreducible Q_field Qeq_dec (nfe_poly (nf_adjoin_raw (fp_len (nf_field K) (nf_eq_dec K) g) K g)).
Proof.
  intros K g Hg2; destruct (nf_adjoin_raw_spec (fp_len (nf_field K) (nf_eq_dec K) g) K g Hg2 (Nat.le_refl _))
    as [Hirr _]; exact Hirr.
Qed.

Lemma nf_adjoin_raw_monic : forall (K : SimpleNF) (g : list (fld_car (nf_field K))),
  (2 <= fp_len (nf_field K) (nf_eq_dec K) g)%nat ->
  qp_coeff (nfe_poly (nf_adjoin_raw (fp_len (nf_field K) (nf_eq_dec K) g) K g))
           (pred (qp_len (nfe_poly (nf_adjoin_raw (fp_len (nf_field K) (nf_eq_dec K) g) K g)))) == 1.
Proof.
  intros K g Hg2; destruct (nf_adjoin_raw_spec (fp_len (nf_field K) (nf_eq_dec K) g) K g Hg2 (Nat.le_refl _))
    as [_ [Hmon _]]; exact Hmon.
Qed.

Definition nf_adjoin_nf (K : SimpleNF) (g : list (fld_car (nf_field K)))
  (Hg2 : (2 <= fp_len (nf_field K) (nf_eq_dec K) g)%nat) : SimpleNF :=
  let res := nf_adjoin_raw (fp_len (nf_field K) (nf_eq_dec K) g) K g in
  mkSimpleNF (nfe_poly res) (nf_adjoin_raw_irr K g Hg2) (nf_adjoin_raw_monic K g Hg2).

Definition nf_adjoin_hom (K : SimpleNF) (g : list (fld_car (nf_field K)))
  (Hg2 : (2 <= fp_len (nf_field K) (nf_eq_dec K) g)%nat)
  : fld_car (nf_field K) -> fld_car (nf_field (nf_adjoin_nf K g Hg2)) :=
  let res := nf_adjoin_raw (fp_len (nf_field K) (nf_eq_dec K) g) K g in
  let K' := nf_adjoin_nf K g Hg2 in
  fun f => fp_eval_ext Q_field (nf_field K') (nf_iota_Q K') f (nfe_theta res).

Definition nf_adjoin_root (K : SimpleNF) (g : list (fld_car (nf_field K)))
  (Hg2 : (2 <= fp_len (nf_field K) (nf_eq_dec K) g)%nat)
  : fld_car (nf_field (nf_adjoin_nf K g Hg2)) :=
  nfe_root (nf_adjoin_raw (fp_len (nf_field K) (nf_eq_dec K) g) K g).

Lemma nf_adjoin_step_spec : forall (K : SimpleNF) (g : list (fld_car (nf_field K)))
  (Hg2 : (2 <= fp_len (nf_field K) (nf_eq_dec K) g)%nat),
  let K' := nf_adjoin_nf K g Hg2 in
  let kappa := nf_adjoin_hom K g Hg2 in
  let alpha := nf_adjoin_root K g Hg2 in
  is_field_hom (nf_field K) (nf_field K') kappa /\
  fld_eq (nf_field K') (fp_eval_ext (nf_field K) (nf_field K') kappa g alpha) (fld_0 (nf_field K')).
Proof.
  intros K g Hg2; cbv zeta.
  destruct (nf_adjoin_raw_spec (fp_len (nf_field K) (nf_eq_dec K) g) K g Hg2 (Nat.le_refl _))
    as [Hirr [Hmon [Hkap Hroot]]].
  set (res := nf_adjoin_raw (fp_len (nf_field K) (nf_eq_dec K) g) K g) in *.
  set (P := nfe_poly res).
  set (Hirr2 := nf_adjoin_raw_irr K g Hg2).
  assert (Hkap_eq : forall f : fld_car (nf_field K),
    nf_adjoin_hom K g Hg2 f =
    fp_eval_ext Q_field (KronExt Q_field Qeq_dec P Hirr) (kron_of Q_field) f (nfe_theta res)).
  { intro f; unfold nf_adjoin_hom, nf_adjoin_nf, nf_field, nf_iota_Q; fold res P Hirr2; cbn [nf_poly nf_irr].
    induction f as [|c f' IHf]; cbn [fp_eval_ext]; [reflexivity | rewrite IHf; reflexivity]. }
  assert (Hev_eq : forall h : list (fld_car (nf_field K)),
    fp_eval_ext (nf_field K) (nf_field (nf_adjoin_nf K g Hg2)) (nf_adjoin_hom K g Hg2) h (nf_adjoin_root K g Hg2) =
    fp_eval_ext (nf_field K) (KronExt Q_field Qeq_dec P Hirr)
      (fun f => fp_eval_ext Q_field (KronExt Q_field Qeq_dec P Hirr) (kron_of Q_field) f (nfe_theta res))
      h (nfe_root res)).
  { intro h; unfold nf_adjoin_root, nf_adjoin_nf; unfold nf_field at 2 4; fold res P Hirr2; cbn [nf_poly nf_irr].
    induction h as [|a h' IHh]; cbn [fp_eval_ext]; [reflexivity | rewrite (Hkap_eq a), IHh; reflexivity]. }
  destruct Hkap as [A1 [A2 [A3 [A4 [A5 A6]]]]].
  split.
  - unfold is_field_hom, nf_adjoin_nf; unfold nf_field at 2; fold res P Hirr2; cbn [nf_poly nf_irr].
    repeat split; intros; rewrite !Hkap_eq in *;
      [exact (A1 _ _ H) | exact (A2 _ _) | exact (A3 _ _) | exact A4 | exact A5 | exact (A6 _ H)].
  - rewrite (Hev_eq g); exact Hroot.
Qed.

Record SplitPack (K : SimpleNF) (g1 : list (fld_car (nf_field K))) : Type := mkSplitPack {
  sp_nf    : SimpleNF;
  sp_hom   : fld_car (nf_field K) -> fld_car (nf_field sp_nf);
  sp_roots : list (fld_car (nf_field sp_nf));
  sp_hom_ok : is_field_hom (nf_field K) (nf_field sp_nf) sp_hom;
  sp_len_ok : length sp_roots = pred (fp_len (nf_field K) (nf_eq_dec K) g1);
  sp_eq_ok  : fp_eq (nf_field sp_nf) (map sp_hom g1) (fp_linear_prod (nf_field sp_nf) sp_roots)
}.
Arguments sp_nf {_ _} _.
Arguments sp_hom {_ _} _.
Arguments sp_roots {_ _} _.
Arguments sp_hom_ok {_ _} _.
Arguments sp_len_ok {_ _} _.
Arguments sp_eq_ok {_ _} _.

Fixpoint nf_build_split_monic (deg : nat) :
  forall (K : SimpleNF) (g1 : list (fld_car (nf_field K))),
    fp_len (nf_field K) (nf_eq_dec K) g1 = S deg ->
    fld_eq (nf_field K) (fp_coeff (nf_field K) g1 deg) (fld_1 (nf_field K)) ->
    SplitPack K g1.
Proof.
  destruct deg as [|deg'].
  - intros K g1 Hlen Hmon.
    refine (mkSplitPack K g1 K (fun x => x) [] _ _ _).
    + repeat split; intros; auto; apply (g_eq_refl (r_add_group (f_ring (nf_field K)))).
    + rewrite Hlen; reflexivity.
    + destruct (fp_len_1_is_const (nf_field K) (nf_eq_dec K) g1 Hlen) as [_ Hg1_c].
      rewrite map_id; cbn [fp_linear_prod fold_right].
      pose proof (fp_sth (nf_field K)); transitivity [fp_coeff (nf_field K) g1 0]; [exact Hg1_c |].
      intros [|i]; simpl; [exact Hmon | destruct i; apply (g_eq_refl (r_add_group (f_ring (nf_field K))))].
  - intros K g1 Hlen Hmon.
    assert (Hg2 : (2 <= fp_len (nf_field K) (nf_eq_dec K) g1)%nat) by lia.
    set (K1 := nf_adjoin_nf K g1 Hg2).
    set (kappa1 := (nf_adjoin_hom K g1 Hg2 : fld_car (nf_field K) -> fld_car (nf_field K1))).
    set (r1 := (nf_adjoin_root K g1 Hg2 : fld_car (nf_field K1))).
    set (lin1 := [fld_opp (nf_field K1) r1; fld_1 (nf_field K1)]).
    set (q1 := fst (fp_divmod (nf_field K1) (nf_eq_dec K1) (map kappa1 g1) lin1)).
    assert (Hq1_facts :
      is_field_hom (nf_field K) (nf_field K1) kappa1 /\
      fp_eq (nf_field K1) (map kappa1 g1) (fp_mul (nf_field K1) q1 lin1) /\
      fp_len (nf_field K1) (nf_eq_dec K1) q1 = S deg' /\
      fld_eq (nf_field K1) (fp_coeff (nf_field K1) q1 deg') (fld_1 (nf_field K1))).
    { destruct (nf_adjoin_step_spec K g1 Hg2) as [Hkap1 Hroot1]; fold K1 kappa1 r1 in Hkap1, Hroot1.
      assert (Hg1F1_len : fp_len (nf_field K1) (nf_eq_dec K1) (map kappa1 g1) = S (S deg'))
        by (rewrite (fp_map_hom_len (nf_field K) (nf_field K1) kappa1 Hkap1 (nf_eq_dec K) (nf_eq_dec K1)); exact Hlen).
      assert (Hg1F1_root : fld_eq (nf_field K1) (fp_eval_ext (nf_field K1) (nf_field K1) (fun x => x) (map kappa1 g1) r1) (fld_0 (nf_field K1)))
        by (rewrite <- (fp_eval_ext_eq_map_id (nf_field K) (nf_field K1) kappa1 g1 r1); exact Hroot1).
      destruct (fp_factor_root_F (nf_field K1) (nf_eq_dec K1) (map kappa1 g1) r1 (nf_nontrivial K1) Hg1F1_root)
        as [Hlin2 [Hfac1 Hq1_len_fn]]; fold lin1 q1 in Hlin2, Hfac1, Hq1_len_fn.
      assert (Hq1_l : fp_len (nf_field K1) (nf_eq_dec K1) q1 = S deg')
        by (apply Hq1_len_fn; [exact Hg1F1_len | lia]).
      split; [exact Hkap1 | split; [exact Hfac1 | split; [exact Hq1_l |]]].
      pose proof (fld_sth (nf_field K1));
      pose proof (proj1 (fp_mul_coeff_top (nf_field K1) (nf_eq_dec K1) q1 lin1 deg' 1%nat ltac:(lia) ltac:(lia))) as Hmt.
      pose proof (Hfac1 (deg' + 1)%nat) as Htop.
      rewrite Hmt in Htop; unfold lin1 in Htop; simpl fp_coeff in Htop.
      assert (Hg1_top : fld_eq (nf_field K1) (fp_coeff (nf_field K1) (map kappa1 g1) (deg' + 1)%nat) (fld_1 (nf_field K1))).
      { replace (deg' + 1)%nat with (S deg') by lia.
        rewrite (fp_coeff_map_hom (nf_field K) (nf_field K1) kappa1 Hkap1), (proj1 Hkap1 _ _ Hmon).
        exact (proj1 (proj2 (proj2 (proj2 (proj2 Hkap1))))). }
      rewrite Hg1_top in Htop.
      transitivity (fld_mul (nf_field K1) (fp_coeff (nf_field K1) q1 deg') (fld_1 (nf_field K1)));
        [apply (fld_mul_1_r_F (nf_field K1)) | symmetry; exact Htop]. }
    set (sp' := nf_build_split_monic deg' K1 q1 (proj1 (proj2 (proj2 Hq1_facts))) (proj2 (proj2 (proj2 Hq1_facts)))).
    refine (mkSplitPack K g1 (sp_nf sp') (fun x => sp_hom sp' (kappa1 x)) (sp_hom sp' r1 :: sp_roots sp') _ _ _).
    + exact (field_hom_comp (nf_field K) (nf_field K1) (nf_field (sp_nf sp')) kappa1 (sp_hom sp') (proj1 Hq1_facts) (sp_hom_ok sp')).
    + rewrite Hlen; simpl; f_equal; exact (eq_trans (sp_len_ok sp') (f_equal pred (proj1 (proj2 (proj2 Hq1_facts))))).
    + pose proof Hq1_facts as [Hkap1 [Hfac1 _]].
      pose proof (sp_hom_ok sp') as Hkap2; pose proof (sp_eq_ok sp') as Hq1_split.
      set (F2 := nf_field (sp_nf sp')).
      pose proof (fp_sth F2).
      rewrite <- map_map.
      transitivity (map (sp_hom sp') (fp_mul (nf_field K1) q1 lin1));
        [exact (fp_map_hom_wd (nf_field K1) F2 (sp_hom sp') Hkap2 _ _ Hfac1) |].
      transitivity (fp_mul F2 (map (sp_hom sp') q1) (map (sp_hom sp') lin1));
        [exact (fp_map_hom_mul (nf_field K1) F2 (sp_hom sp') Hkap2 q1 lin1) |].
      change (fp_linear_prod F2 (sp_hom sp' r1 :: sp_roots sp'))
        with (fp_mul F2 [fld_opp F2 (sp_hom sp' r1); fld_1 F2] (fp_linear_prod F2 (sp_roots sp'))).
      assert (Hlin_k2 : fp_eq F2 (map (sp_hom sp') lin1) [fld_opp F2 (sp_hom sp' r1); fld_1 F2]).
      { unfold lin1; cbn [map]; intros [|[|i]]; simpl;
        [exact (kap_opp (nf_field K1) F2 (sp_hom sp') Hkap2 r1)
        | exact (proj1 (proj2 (proj2 (proj2 (proj2 Hkap2)))))
        | destruct i; apply (g_eq_refl (r_add_group (f_ring F2)))]. }
      transitivity (fp_mul F2 (fp_linear_prod F2 (sp_roots sp')) [fld_opp F2 (sp_hom sp' r1); fld_1 F2]);
        [exact (fp_mul_compat F2 _ _ _ _ Hq1_split Hlin_k2) | apply (fp_mul_comm F2)].
Defined.

(* ---- 4C.4: Canonical Qred-Normalized Field Structure on SimpleNF ---- *)

Lemma Q_leibniz_eq_dec : forall p q : Q, {p = q} + {p <> q}.
Proof.
  intros [n1 d1] [n2 d2].
  destruct (Z.eq_dec n1 n2) as [-> | Hn];
    [destruct (Pos.eq_dec d1 d2) as [-> | Hd]; [left; reflexivity | right; congruence]
    | right; congruence].
Defined.

Definition nf_canon (K : SimpleNF) (v : QPoly) : QPoly :=
  qp_qred (qp_trim (qp_rem v (nf_poly K))).

Lemma qp_qred_trim_unique : forall u v : QPoly,
  qp_eq u v -> qp_qred (qp_trim u) = qp_qred (qp_trim v).
Proof.
  intros u v Huv.
  pose proof (fp_len_compat Q_field Qeq_dec u v Huv) as Hlen.
  change (length (qp_trim u) = length (qp_trim v)) in Hlen.
  assert (Htc : forall i : nat, qp_coeff (qp_trim u) i == qp_coeff (qp_trim v) i)
    by (intro i; pose proof (fp_trim_eq Q_field Qeq_dec u i) as Eu;
        pose proof (fp_trim_eq Q_field Qeq_dec v i) as Ev; qfld_norm; rewrite Eu, Ev; exact (Huv i)).
  revert Hlen Htc; generalize (qp_trim u) (qp_trim v); intros lu lv.
  revert lv; induction lu as [|a lu' IH]; intros [|b lv'] Hlen Htc; simpl in *; try lia; [reflexivity |].
  f_equal.
  - apply Qred_complete; exact (Htc 0%nat).
  - apply IH; [lia | intro j; exact (Htc (S j))].
Qed.

Lemma nf_canon_equiv : forall (K : SimpleNF) (v : fld_car (nf_field K)),
  fld_eq (nf_field K) (nf_canon K v) v.
Proof.
  intros K v; unfold nf_canon.
  assert (HM1 : (1 <= qp_len (nf_poly K))%nat) by (pose proof (proj1 (nf_irr K)); lia).
  apply (kron_eq_trans Q_field (nf_poly K)) with (qp_trim (qp_rem v (nf_poly K)));
    [apply fp_eq_implies_kron, qp_qred_eq |].
  apply (kron_eq_trans Q_field (nf_poly K)) with (qp_rem v (nf_poly K));
    [apply fp_eq_implies_kron, (fp_trim_eq Q_field Qeq_dec) |].
  apply kron_eq_sym, (kron_rem_equiv Q_field Qeq_dec (nf_poly K) v HM1).
Qed.

Lemma nf_canon_unique : forall (K : SimpleNF) (u v : fld_car (nf_field K)),
  fld_eq (nf_field K) u v <-> nf_canon K u = nf_canon K v.
Proof.
  intros K u v; split.
  - intro Huv; unfold nf_canon; apply qp_qred_trim_unique; intro r0.
    pose proof (fp_len_monic_lin_F (nf_field K) (nf_eq_dec K) (nf_nontrivial K) (fld_0 (nf_field K))) as Hl2.
    exact (qp_rem_compat_M K [fld_opp (nf_field K) (fld_0 (nf_field K)); fld_1 (nf_field K)] ltac:(lia) u v r0 Huv).
  - intro Heq; apply (kron_eq_trans Q_field (nf_poly K)) with (nf_canon K u);
      [apply kron_eq_sym, nf_canon_equiv | rewrite Heq; apply nf_canon_equiv].
Qed.

Lemma nf_canon_idem : forall (K : SimpleNF) (v : QPoly),
  nf_canon K (nf_canon K v) = nf_canon K v.
Proof.
  intros K v; exact (proj1 (nf_canon_unique K (nf_canon K v) v) (nf_canon_equiv K v)).
Qed.

Definition nf_canon_car (K : SimpleNF) : Type :=
  { v : QPoly | nf_canon K v = v }.

Definition nf_to_canon (K : SimpleNF) (u : fld_car (nf_field K)) : nf_canon_car K :=
  exist _ (nf_canon K u) (nf_canon_idem K u).

Definition nf_from_canon (K : SimpleNF) (x : nf_canon_car K) : fld_car (nf_field K) :=
  proj1_sig x.

Lemma nf_canon_car_eq_iff : forall (K : SimpleNF) (x y : nf_canon_car K),
  x = y <-> fld_eq (nf_field K) (nf_from_canon K x) (nf_from_canon K y).
Proof.
  intros K [vx Hvx] [vy Hvy]; unfold nf_from_canon; cbn [proj1_sig]; split.
  - intro Heq; injection Heq as ->; apply (g_eq_refl (r_add_group (f_ring (nf_field K)))).
  - intro Huv; pose proof (proj1 (nf_canon_unique K vx vy) Huv) as Hc.
    rewrite Hvx, Hvy in Hc; subst vy.
    f_equal; apply (UIP_dec (list_eq_dec Q_leibniz_eq_dec)).
Qed.

Lemma nf_canon_car_eq_dec : forall (K : SimpleNF) (x y : nf_canon_car K),
  {x = y} + {x <> y}.
Proof.
  intros K x y.
  destruct (nf_eq_dec K (nf_from_canon K x) (nf_from_canon K y)) as [Heq | Hne].
  - left; exact (proj2 (nf_canon_car_eq_iff K x y) Heq).
  - right; intro E; apply Hne, (proj1 (nf_canon_car_eq_iff K x y) E).
Defined.

Section CanonFieldBuild.
  Variable K : SimpleNF.
  Local Notation F := (nf_field K).
  Local Notation C := (nf_canon_car K).
  Local Notation tc := (nf_to_canon K).
  Local Notation fc := (nf_from_canon K).

  #[local] Instance cfb_eq : Equivalence (fld_eq F) := fld_sth F.
  #[local] Instance cfb_add : Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_add F) := Radd_ext (fld_ext F).
  #[local] Instance cfb_mul : Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_mul F) := Rmul_ext (fld_ext F).
  #[local] Instance cfb_opp : Proper (fld_eq F ==> fld_eq F) (fld_opp F) := Ropp_ext (fld_ext F).
  Add Ring cfb_rf : (fld_rth F) (setoid (fld_sth F) (fld_ext F)).

  Lemma fc_tc_equiv : forall u : fld_car F, fld_eq F (fc (tc u)) u.
  Proof. intro u; exact (nf_canon_equiv K u). Qed.

  Definition nf_canon_add (x y : C) : C := tc (fld_add F (fc x) (fc y)).
  Definition nf_canon_0   : C := tc (fld_0 F).
  Definition nf_canon_opp (x : C) : C := tc (fld_opp F (fc x)).
  Definition nf_canon_mul (x y : C) : C := tc (fld_mul F (fc x) (fc y)).
  Definition nf_canon_1   : C := tc (fld_1 F).
  Definition nf_canon_inv (x : C) : C := tc (f_inv F (fc x)).

  Definition nf_canon_group : Group.
  Proof.
    refine (mkGroup C (@eq C) nf_canon_add nf_canon_0 nf_canon_opp
              (@eq_refl C) (@eq_sym C) (@eq_trans C) _ _ _ _ _);
      intros; try congruence; apply nf_canon_car_eq_iff; unfold nf_canon_add, nf_canon_0, nf_canon_opp;
      repeat rewrite fc_tc_equiv; ring.
  Defined.

  Definition nf_canon_ring : Ring.
  Proof.
    refine (mkRing nf_canon_group nf_canon_mul nf_canon_1 _ _ _ _ _);
      intros; try congruence; apply nf_canon_car_eq_iff; cbn [g_op r_add_group nf_canon_group];
      unfold nf_canon_add, nf_canon_mul, nf_canon_1; repeat rewrite fc_tc_equiv; ring.
  Defined.

  Definition nf_canon_field : Field.
  Proof.
    refine (mkField nf_canon_ring nf_canon_inv _ _).
    - intros x x' Hxx'; congruence.
    - intros x Hx; apply nf_canon_car_eq_iff.
      assert (Hfc_nz : ~ fld_eq F (fc x) (fld_0 F)).
      { intro Hz; apply Hx, nf_canon_car_eq_iff; cbn [r_add_group g_id nf_canon_ring nf_canon_group];
        unfold nf_canon_0; rewrite fc_tc_equiv; exact Hz. }
      cbn [r_mul r_one nf_canon_ring]; unfold nf_canon_mul, nf_canon_inv, nf_canon_1; repeat rewrite fc_tc_equiv.
      transitivity (fld_mul F (fc x) (f_inv F (fc x)));
        [reflexivity | apply (f_inv_r F (fc x) Hfc_nz)].
  Defined.

  Lemma nf_canon_nontrivial : ~ fld_eq nf_canon_field (fld_1 nf_canon_field) (fld_0 nf_canon_field).
  Proof.
    intro H10; apply (nf_nontrivial K).
    pose proof (proj1 (nf_canon_car_eq_iff K nf_canon_1 nf_canon_0) H10) as H;
    unfold nf_canon_1, nf_canon_0 in H; rewrite !fc_tc_equiv in H; exact H.
  Qed.

  Lemma nf_to_canon_is_hom : is_field_hom F nf_canon_field tc.
  Proof.
    repeat split; intros;
      try (apply nf_canon_car_eq_iff;
           cbn [fld_add fld_mul fld_0 fld_1 f_ring nf_canon_field r_add_group r_mul r_one g_op g_id nf_canon_ring nf_canon_group];
           unfold nf_canon_add, nf_canon_mul, nf_canon_0, nf_canon_1; repeat rewrite fc_tc_equiv; try ring; try assumption).
    pose proof (proj1 (nf_canon_car_eq_iff K _ _) H) as H0.
    cbn [fld_0 f_ring nf_canon_field r_add_group g_id nf_canon_ring nf_canon_group] in H0.
    unfold nf_canon_0 in H0; rewrite !fc_tc_equiv in H0; exact H0.
  Qed.

  Lemma nf_from_canon_is_hom : is_field_hom nf_canon_field F fc.
  Proof.
    repeat split; intros;
      cbn [fld_eq fld_add fld_mul fld_0 fld_1 f_ring nf_canon_field r_add_group r_mul r_one g_eq g_op g_id nf_canon_ring nf_canon_group] in *;
      unfold nf_canon_add, nf_canon_mul, nf_canon_0, nf_canon_1 in *;
      try (subst; reflexivity); try (rewrite fc_tc_equiv; reflexivity).
    apply nf_canon_car_eq_iff; rewrite fc_tc_equiv; exact H.
  Qed.

  Lemma tc_fc_id : forall x : C, tc (fc x) = x.
  Proof. intro x; apply nf_canon_car_eq_iff; apply fc_tc_equiv. Qed.

End CanonFieldBuild.

Definition nf_canon_lift_hom (K1 K2 : SimpleNF)
  (kappa : fld_car (nf_field K1) -> fld_car (nf_field K2))
  (x : nf_canon_car K1) : nf_canon_car K2 :=
  nf_to_canon K2 (kappa (nf_from_canon K1 x)).

Lemma nf_canon_lift_is_hom : forall (K1 K2 : SimpleNF)
  (kappa : fld_car (nf_field K1) -> fld_car (nf_field K2)),
  is_field_hom (nf_field K1) (nf_field K2) kappa ->
  is_field_hom (nf_canon_field K1) (nf_canon_field K2) (nf_canon_lift_hom K1 K2 kappa).
Proof.
  intros K1 K2 kappa Hkap.
  exact (field_hom_comp (nf_canon_field K1) (nf_field K1) (nf_canon_field K2)
           (nf_from_canon K1) (fun u => nf_to_canon K2 (kappa u))
           (nf_from_canon_is_hom K1)
           (field_hom_comp (nf_field K1) (nf_field K2) (nf_canon_field K2)
              kappa (nf_to_canon K2) Hkap (nf_to_canon_is_hom K2))).
Qed.

Lemma nf_canon_lift_inj : forall (K1 K2 : SimpleNF)
  (kappa : fld_car (nf_field K1) -> fld_car (nf_field K2)),
  is_field_hom (nf_field K1) (nf_field K2) kappa ->
  forall x y : nf_canon_car K1,
    nf_canon_lift_hom K1 K2 kappa x = nf_canon_lift_hom K1 K2 kappa y -> x = y.
Proof.
  intros K1 K2 kappa Hkap x y Heq.
  pose proof (nf_canon_lift_is_hom K1 K2 kappa Hkap) as Hlh.
  destruct Hlh as [_ [Hadd [_ [_ [_ Hinj]]]]].
  (* Since fld_eq (nf_canon_field K) IS Leibniz =, x - y = 0 => x = y! *)
  apply nf_canon_car_eq_iff.
  pose proof (fld_sth (nf_field K2));
  pose proof (proj1 (nf_canon_car_eq_iff K2 _ _) Heq) as H2.
  unfold nf_canon_lift_hom in H2; rewrite !(fc_tc_equiv K2) in H2.
  destruct Hkap as [A1 [A2 [A3 [A4 [A5 _]]]]].
  exact (fld_to_ring_hom_inj (nf_field K1) (f_ring (nf_field K2)) kappa
           (conj A1 (conj A2 (conj A3 (conj A4 A5))))
           (nf_eq_dec K1) (nf_nontrivial K2) _ _ H2).
Qed.

(* ---- 4C.5: Step-by-Step Construction of Qbar_rung and Qbar_tower ---- *)

Definition enum_target_QPoly (n : nat) : QPoly :=
  let p := decode_QPoly n in
  if (2 <=? qp_len p)%nat then qp_monic p else [0; 1].

Lemma enum_target_QPoly_spec : forall n : nat,
  (2 <= qp_len (enum_target_QPoly n))%nat /\
  qp_coeff (enum_target_QPoly n) (pred (qp_len (enum_target_QPoly n))) == 1.
Proof.
  intro n; unfold enum_target_QPoly.
  set (p := decode_QPoly n).
  destruct ((2 <=? qp_len p)%nat) eqn:E2.
  - apply Nat.leb_le in E2.
    destruct (qp_monic_spec p ltac:(lia)) as [Hlen [Hmon _]].
    split; [lia | rewrite Hlen; exact Hmon].
  - assert (Hlen01 : qp_len [0; 1] = 2%nat).
    { apply Nat.le_antisymm.
      - apply (fp_len_le_iff Q_field Qeq_dec); intros [|[|i]] Hi; try lia; simpl; destruct i; reflexivity.
      - destruct (qp_len [0; 1]) as [|[|k]] eqn:El; [| | lia].
        + pose proof (proj1 (fp_len_zero_iff Q_field Qeq_dec [0; 1]) El 1%nat) as H1; simpl in H1; qfld_norm; lra.
        + pose proof (proj1 (fp_len_le_iff Q_field Qeq_dec [0; 1] 1) ltac:(lia) 1%nat (Nat.le_refl _)) as H1; simpl in H1; qfld_norm; lra. }
    rewrite Hlen01; simpl; split; [lia | reflexivity].
Qed.

Record RungStep (K : SimpleNF) (n : nat) : Type := mkRungStep {
  rs_nf       : SimpleNF;
  rs_hom      : fld_car (nf_field K) -> fld_car (nf_field rs_nf);
  rs_roots    : list (fld_car (nf_field rs_nf));
  rs_hom_ok   : is_field_hom (nf_field K) (nf_field rs_nf) rs_hom;
  rs_dim_gt   : (nf_dim K < nf_dim rs_nf)%nat;
  rs_split_ok : fp_eq (nf_field rs_nf)
                      (map (nf_iota_Q rs_nf) (enum_target_QPoly n))
                      (fp_linear_prod (nf_field rs_nf) rs_roots)
}.
Arguments rs_nf {_ _} _.
Arguments rs_hom {_ _} _.
Arguments rs_roots {_ _} _.

Lemma hom_commutes_iota_Q : forall (K1 K2 : SimpleNF)
  (kappa : fld_car (nf_field K1) -> fld_car (nf_field K2)),
  is_field_hom (nf_field K1) (nf_field K2) kappa ->
  forall q : Q, fld_eq (nf_field K2) (kappa (nf_iota_Q K1 q)) (nf_iota_Q K2 q).
Proof.
  (* Every unital field hom K1 -> K2 in characteristic 0 fixes Q! *)
  intros K1 K2 kappa Hkap q.
  set (F1 := nf_field K1); set (F2 := nf_field K2).
  pose proof (fld_sth F1); pose proof (fld_ext F1); pose proof (fld_rth F1);
  pose proof (Radd_ext (fld_ext F1)); pose proof (Rmul_ext (fld_ext F1)); pose proof (Ropp_ext (fld_ext F1));
  pose proof (fld_sth F2); pose proof (fld_ext F2); pose proof (fld_rth F2);
  pose proof (Radd_ext (fld_ext F2)); pose proof (Rmul_ext (fld_ext F2)); pose proof (Ropp_ext (fld_ext F2)).
  destruct (nf_iota_is_hom K1) as [I1_wd [I1_add [I1_mul [I1_0 [I1_1 _]]]]].
  destruct (nf_iota_is_hom K2) as [I2_wd [I2_add [I2_mul [I2_0 [I2_1 I2_inj]]]]].
  pose proof Hkap as [K_wd [K_add [K_mul [K_0 [K_1 _]]]]].
  assert (Hnat : forall m : nat,
    fld_eq F2 (kappa (nf_iota_Q K1 (inject_Z (Z.of_nat m)))) (nf_iota_Q K2 (inject_Z (Z.of_nat m)))).
  { induction m as [|m' IHm].
    - simpl Z.of_nat; change (inject_Z 0) with 0.
      transitivity (kappa (fld_0 F1)); [exact (K_wd _ _ I1_0) | transitivity (fld_0 F2); [exact K_0 | symmetry; exact I2_0]].
    - replace (Z.of_nat (S m')) with (Z.of_nat m' + 1)%Z by lia.
      rewrite !inject_Z_plus; change (inject_Z 1) with 1.
      rewrite (K_wd _ _ (I1_add _ _)), K_add, IHm, (I2_add _ _).
      apply (Radd_ext (fld_ext F2)); [reflexivity |].
      transitivity (kappa (fld_1 F1)); [exact (K_wd _ _ I1_1) | transitivity (fld_1 F2); [exact K_1 | symmetry; exact I2_1]]. }
  assert (Hiota_opp : forall (Ka : SimpleNF) (x : Q),
    fld_eq (nf_field Ka) (nf_iota_Q Ka (- x)) (fld_opp (nf_field Ka) (nf_iota_Q Ka x))).
  { intros Ka x; apply fp_eq_implies_kron; intros [|i]; simpl; [reflexivity | destruct i; reflexivity]. }
  assert (HZ : forall z : Z,
    fld_eq F2 (kappa (nf_iota_Q K1 (inject_Z z))) (nf_iota_Q K2 (inject_Z z))).
  { intro z; destruct (Z.le_gt_cases 0 z) as [Hge | Hlt].
    - replace z with (Z.of_nat (Z.to_nat z)) by lia; apply Hnat.
    - assert (Ez : inject_Z z == - inject_Z (Z.of_nat (Z.to_nat (- z)))).
      { unfold inject_Z, Qopp, Qeq; simpl; lia. }
      rewrite (K_wd _ _ (I1_wd _ _ Ez)), (I2_wd _ _ Ez),
              (K_wd _ _ (Hiota_opp K1 _)), (Hiota_opp K2 _),
              (kap_opp (nf_field K1) F2 kappa Hkap _), Hnat; reflexivity. }
  destruct q as [num den].
  set (dz := inject_Z (Z.pos den)).
  assert (Hdz_nz_Q : ~ dz == 0) by (unfold dz, inject_Z, Qeq; simpl; lia).
  assert (Hdz_nz_F2 : ~ fld_eq F2 (nf_iota_Q K2 dz) (fld_0 F2))
    by (intro Hz; apply Hdz_nz_Q, I2_inj, Hz).
  assert (Hqd : (num # den) * dz == inject_Z num)
    by (unfold dz, inject_Z, Qmult, Qeq; simpl; lia).
  (* Multiply by nf_iota_Q K2 dz and cancel using f_inv_r F2! *)
  assert (Hmul_eq : fld_eq F2
    (fld_mul F2 (kappa (nf_iota_Q K1 (num # den))) (nf_iota_Q K2 dz))
    (fld_mul F2 (nf_iota_Q K2 (num # den)) (nf_iota_Q K2 dz))).
  { transitivity (fld_mul F2 (kappa (nf_iota_Q K1 (num # den))) (kappa (nf_iota_Q K1 dz)));
      [apply (Rmul_ext (fld_ext F2)); [reflexivity | symmetry; unfold dz; exact (HZ (Z.pos den))] |].
    unfold F2; rewrite <- K_mul, <- (K_wd _ _ (I1_mul _ _)), (K_wd _ _ (I1_wd _ _ Hqd)),
            (HZ num), <- (I2_wd _ _ Hqd), (I2_mul _ _); reflexivity. }
  set (inv_d := f_inv F2 (nf_iota_Q K2 dz)).
  pose proof (f_inv_r F2 (nf_iota_Q K2 dz) Hdz_nz_F2) as Hinv_r; fold inv_d in Hinv_r.
  transitivity (fld_mul F2 (kappa (nf_iota_Q K1 (num # den))) (fld_mul F2 (nf_iota_Q K2 dz) inv_d));
    [rewrite Hinv_r; apply (fld_mul_1_r_F F2) |].
  transitivity (fld_mul F2 (fld_mul F2 (kappa (nf_iota_Q K1 (num # den))) (nf_iota_Q K2 dz)) inv_d);
    [symmetry; apply (r_mul_assoc (f_ring F2)) |].
  rewrite Hmul_eq.
  transitivity (fld_mul F2 (nf_iota_Q K2 (num # den)) (fld_mul F2 (nf_iota_Q K2 dz) inv_d));
    [apply (r_mul_assoc (f_ring F2)) | rewrite Hinv_r; symmetry; apply (fld_mul_1_r_F F2)].
Qed.

Lemma map_hom_iota_Q : forall (K1 K2 : SimpleNF)
  (kappa : fld_car (nf_field K1) -> fld_car (nf_field K2))
  (p : QPoly),
  is_field_hom (nf_field K1) (nf_field K2) kappa ->
  fp_eq (nf_field K2) (map kappa (map (nf_iota_Q K1) p)) (map (nf_iota_Q K2) p).
Proof.
  intros K1 K2 kappa p Hkap.
  pose proof (fld_sth (nf_field K2)).
  induction p as [|c p' IH]; intro i;
    [reflexivity | destruct i as [|j]; cbn [map fp_coeff]; [exact (hom_commutes_iota_Q K1 K2 kappa Hkap c) | exact (IH j)]].
Qed.

Lemma eval_ext_hom_iota_Q : forall (K1 K2 : SimpleNF)
  (kappa : fld_car (nf_field K1) -> fld_car (nf_field K2))
  (p : QPoly) (alpha : fld_car (nf_field K2)),
  is_field_hom (nf_field K1) (nf_field K2) kappa ->
  fld_eq (nf_field K2)
    (fp_eval_ext (nf_field K1) (nf_field K2) kappa (map (nf_iota_Q K1) p) alpha)
    (fp_eval_ext Q_field (nf_field K2) (nf_iota_Q K2) p alpha).
Proof.
  intros K1 K2 kappa p alpha Hkap.
  set (F2 := nf_field K2).
  pose proof (fld_sth F2); pose proof (Radd_ext (fld_ext F2)); pose proof (Rmul_ext (fld_ext F2)).
  induction p as [|c p' IH]; cbn [map fp_eval_ext]; [reflexivity |].
  rewrite (hom_commutes_iota_Q K1 K2 kappa Hkap c), IH; reflexivity.
Qed.

Definition build_rung_step (K : SimpleNF) (n : nat) : RungStep K n.
Proof.
  set (pt := enum_target_QPoly n).
  set (deg_p := pred (qp_len pt)).
  set (pt_K := map (nf_iota_Q K) pt).
  assert (Hpt_facts :
    fp_len (nf_field K) (nf_eq_dec K) pt_K = S deg_p /\
    fld_eq (nf_field K) (fp_coeff (nf_field K) pt_K deg_p) (fld_1 (nf_field K))).
  { destruct (enum_target_QPoly_spec n) as [Hpt2 Hpt_mon]; fold pt in Hpt2, Hpt_mon; fold deg_p in Hpt_mon.
    pose proof (nf_iota_is_hom K) as Hiota.
    assert (Hl : fp_len (nf_field K) (nf_eq_dec K) pt_K = qp_len pt)
      by (unfold pt_K; exact (fp_map_hom_len Q_field (nf_field K) (nf_iota_Q K) Hiota Qeq_dec (nf_eq_dec K) pt)).
    split; [unfold deg_p; lia |].
    unfold pt_K; pose proof (fld_sth (nf_field K)).
    rewrite (fp_coeff_map_hom Q_field (nf_field K) (nf_iota_Q K) Hiota pt deg_p),
            (proj1 Hiota _ _ Hpt_mon).
    exact (proj1 (proj2 (proj2 (proj2 (proj2 Hiota))))). }
  set (sp := nf_build_split_monic deg_p K pt_K (proj1 Hpt_facts) (proj2 Hpt_facts)).
  set (K_mid := sp_nf sp).
  set (kap1 := sp_hom sp).
  set (rs1 := sp_roots sp).
  set (D_grow := Nat.max (nf_dim K) (nf_dim K_mid)).
  set (eg_mid := map (nf_iota_Q K_mid) (eisenstein_Q D_grow)).
  assert (Heg2 : (2 <= fp_len (nf_field K_mid) (nf_eq_dec K_mid) eg_mid)%nat).
  { assert (HD1 : (1 <= D_grow)%nat) by (unfold D_grow; pose proof (nf_dim_pos K); lia).
    destruct (eisenstein_Q_irr_and_len D_grow HD1) as [_ Hlen_E].
    unfold eg_mid; rewrite (fp_map_hom_len Q_field (nf_field K_mid) (nf_iota_Q K_mid) (nf_iota_is_hom K_mid) Qeq_dec (nf_eq_dec K_mid)).
    lia. }
  set (K_next := nf_adjoin_nf K_mid eg_mid Heg2).
  set (kap2 := nf_adjoin_hom K_mid eg_mid Heg2).
  set (al_eg := nf_adjoin_root K_mid eg_mid Heg2).
  refine (mkRungStep K n K_next (fun x => kap2 (kap1 x)) (map kap2 rs1) _ _ _).
  - destruct (nf_adjoin_step_spec K_mid eg_mid Heg2) as [Hkap2 _]; fold K_next kap2 in Hkap2.
    exact (field_hom_comp (nf_field K) (nf_field K_mid) (nf_field K_next) kap1 kap2 (sp_hom_ok sp) Hkap2).
  - destruct (nf_adjoin_step_spec K_mid eg_mid Heg2) as [Hkap2 Hroot_eg]; fold K_next kap2 al_eg in Hkap2, Hroot_eg.
    assert (HD1 : (1 <= D_grow)%nat) by (unfold D_grow; pose proof (nf_dim_pos K); lia).
    assert (Hroot_Q : fld_eq (nf_field K_next)
      (fp_eval_ext Q_field (nf_field K_next) (nf_iota_Q K_next) (eisenstein_Q D_grow) al_eg)
      (fld_0 (nf_field K_next))).
    { apply (g_eq_trans (r_add_group (f_ring (nf_field K_next)))) with
        (fp_eval_ext (nf_field K_mid) (nf_field K_next) kap2 eg_mid al_eg);
        [apply (g_eq_sym _); unfold eg_mid; exact (eval_ext_hom_iota_Q K_mid K_next kap2 (eisenstein_Q D_grow) al_eg Hkap2)
        | exact Hroot_eg]. }
    pose proof (eisenstein_root_dim_bound D_grow K_next al_eg HD1 Hroot_Q) as Hbd.
    unfold D_grow in Hbd; pose proof (nf_dim_pos K); lia.
  - destruct (nf_adjoin_step_spec K_mid eg_mid Heg2) as [Hkap2 _]; fold K_next kap2 in Hkap2.
    pose proof (sp_hom_ok sp) as Hkap1; fold K_mid kap1 in Hkap1.
    pose proof (sp_eq_ok sp) as Hsp_eq; fold K_mid kap1 rs1 in Hsp_eq.
    pose proof (fp_sth (nf_field K_next)).
    transitivity (map kap2 (map (nf_iota_Q K_mid) pt));
      [symmetry; exact (map_hom_iota_Q K_mid K_next kap2 pt Hkap2) |].
    transitivity (map kap2 (map kap1 pt_K)).
    + apply (fp_map_hom_wd (nf_field K_mid) (nf_field K_next) kap2 Hkap2).
      apply (fp_eq_sym (nf_field K_mid)); unfold pt_K; exact (map_hom_iota_Q K K_mid kap1 pt Hkap1).
    + transitivity (map kap2 (fp_linear_prod (nf_field K_mid) rs1));
        [exact (fp_map_hom_wd (nf_field K_mid) (nf_field K_next) kap2 Hkap2 _ _ Hsp_eq)
        | exact (fp_map_hom_linear_prod (nf_field K_mid) (nf_field K_next) kap2 Hkap2 rs1)].
Defined.

#[local] Opaque nf_adjoin_raw nf_build_split_monic build_rung_step.

Fixpoint Qbar_rung (n : nat) : SimpleNF :=
  match n with
  | 0%nat => nf_Q
  | S n' => rs_nf (build_rung_step (Qbar_rung n') n')
  end.

Definition Qbar_step_pack (n : nat) : RungStep (Qbar_rung n) n :=
  build_rung_step (Qbar_rung n) n.

Definition Qbar_field (n : nat) : Field :=
  nf_canon_field (Qbar_rung n).

Definition Qbar_eq_dec (n : nat) :
  forall x y : fld_car (Qbar_field n), {fld_eq (Qbar_field n) x y} + {~ fld_eq (Qbar_field n) x y} :=
  nf_canon_car_eq_dec (Qbar_rung n).

Definition Qbar_cemb (n : nat) : fld_car (Qbar_field n) -> fld_car (Qbar_field (S n)) :=
  nf_canon_lift_hom (Qbar_rung n) (Qbar_rung (S n)) (rs_hom (Qbar_step_pack n)).

(** ★★ CONCRETE EXECUTABLE ALGEBRAIC CLOSURE TOWER (ACP.AlgTower):
    Every rung n carries the genuine constructive field Qbar_field n of strictly
    growing Q-dimension, with faithful field-homomorphism inclusions! *)
Definition Qbar_tower : ACP.AlgTower :=
  {| ACP.carrier    := fun n => fld_car (Qbar_field n);
     ACP.cdim       := fun n => nf_dim (Qbar_rung n);
     ACP.cemb       := Qbar_cemb;
     ACP.cemb_inj   := fun n =>
       nf_canon_lift_inj (Qbar_rung n) (Qbar_rung (S n))
         (rs_hom (Qbar_step_pack n)) (rs_hom_ok _ _ (Qbar_step_pack n));
     ACP.cdim_grows := fun n => rs_dim_gt _ _ (Qbar_step_pack n) |}.

Theorem Qbar_cemb_is_field_hom : forall n : nat,
  is_field_hom (Qbar_field n) (Qbar_field (S n)) (ACP.cemb Qbar_tower n).
Proof.
  intro n; exact (nf_canon_lift_is_hom (Qbar_rung n) (Qbar_rung (S n))
                    (rs_hom (Qbar_step_pack n)) (rs_hom_ok _ _ (Qbar_step_pack n))).
Qed.

Definition Qbar_iota_Q (n : nat) (q : Q) : fld_car (Qbar_field n) :=
  nf_to_canon (Qbar_rung n) (nf_iota_Q (Qbar_rung n) q).

Lemma Qbar_iota_Q_is_hom : forall n : nat,
  is_field_hom Q_field (Qbar_field n) (Qbar_iota_Q n).
Proof.
  intro n; exact (field_hom_comp Q_field (nf_field (Qbar_rung n)) (Qbar_field n)
                    (nf_iota_Q (Qbar_rung n)) (nf_to_canon (Qbar_rung n))
                    (nf_iota_is_hom (Qbar_rung n)) (nf_to_canon_is_hom (Qbar_rung n))).
Qed.

Fixpoint Qbar_emb_shift (k m : nat)
  : fld_car (Qbar_field m) -> fld_car (Qbar_field (k + m)) :=
  match k return fld_car (Qbar_field m) -> fld_car (Qbar_field (k + m)) with
  | 0%nat => fun x => x
  | S k' => fun x => ACP.cemb Qbar_tower (k' + m) (Qbar_emb_shift k' m x)
  end.

Lemma Qbar_emb_shift_is_field_hom : forall k m : nat,
  is_field_hom (Qbar_field m) (Qbar_field (k + m)) (Qbar_emb_shift k m).
Proof.
  induction k as [|k' IH]; intro m; cbn [Qbar_emb_shift].
  - repeat split; intros; auto.
  - exact (field_hom_comp (Qbar_field m) (Qbar_field (k' + m)) (Qbar_field (S (k' + m)))
             (Qbar_emb_shift k' m) (ACP.cemb Qbar_tower (k' + m))
             (IH m) (Qbar_cemb_is_field_hom (k' + m))).
Qed.

Lemma Qbar_rung_splits_target_from : forall (n0 N : nat),
  (S n0 <= N)%nat ->
  exists rs : list (fld_car (nf_field (Qbar_rung N))),
    fp_eq (nf_field (Qbar_rung N))
          (map (nf_iota_Q (Qbar_rung N)) (enum_target_QPoly n0))
          (fp_linear_prod (nf_field (Qbar_rung N)) rs).
Proof.
  intros n0 N; induction N as [|N' IH]; intro Hle; [lia |].
  destruct (Nat.eq_dec N' n0) as [-> | Hne].
  - exists (rs_roots (Qbar_step_pack n0)); exact (rs_split_ok _ _ (Qbar_step_pack n0)).
  - destruct (IH ltac:(lia)) as [rs0 Hrs0].
    set (kap := rs_hom (Qbar_step_pack N')).
    pose proof (rs_hom_ok _ _ (Qbar_step_pack N')) as Hkap.
    exists (map kap rs0).
    pose proof (fp_sth (nf_field (Qbar_rung (S N')))).
    transitivity (map kap (map (nf_iota_Q (Qbar_rung N')) (enum_target_QPoly n0)));
      [symmetry; exact (map_hom_iota_Q (Qbar_rung N') (Qbar_rung (S N')) kap _ Hkap) |].
    transitivity (map kap (fp_linear_prod (nf_field (Qbar_rung N')) rs0));
      [exact (fp_map_hom_wd (nf_field (Qbar_rung N')) (nf_field (Qbar_rung (S N'))) kap Hkap _ _ Hrs0)
      | exact (fp_map_hom_linear_prod (nf_field (Qbar_rung N')) (nf_field (Qbar_rung (S N'))) kap Hkap rs0)].
Qed.

(** ★★ SPLITTING OF EVERY NONCONSTANT RATIONAL POLYNOMIAL AT COMPUTABLE STAGE:
    For EVERY nonconstant polynomial p in Q[x], at the explicit computable finite
    rung N = S (encode_QPoly p), p splits completely into linear factors over Qbar_field N! *)
Theorem Qbar_splits_every_Q_poly : forall p : QPoly,
  (2 <= qp_len p)%nat ->
  let N := S (encode_QPoly p) in
  exists (c_lead : Q) (roots : list (fld_car (Qbar_field N))),
    ~ c_lead == 0 /\
    length roots = qp_deg p /\
    fp_eq (Qbar_field N) (map (Qbar_iota_Q N) p)
          (fp_scale (Qbar_field N) (Qbar_iota_Q N c_lead)
                    (fp_linear_prod (Qbar_field N) roots)).
Proof.
  intros p Hp2; cbv zeta.
  set (code := encode_QPoly p).
  set (N := S code).
  pose proof (decode_encode_QPoly p) as Hdec; fold code in Hdec.
  pose proof (fp_len_compat Q_field Qeq_dec _ _ Hdec) as Hlen_dec.
  destruct (qp_monic_spec p ltac:(lia)) as [Hmp_len [Hmp_mon [c_lead [Hc_nz Hp_sc]]]].
  (* Show enum_target_QPoly code == qp_monic p *)
  assert (Htarget_eq : qp_eq (enum_target_QPoly code) (qp_monic p)).
  { unfold enum_target_QPoly.
    assert (E2 : (2 <=? qp_len (decode_QPoly code))%nat = true)
      by (apply Nat.leb_le; lia).
    rewrite E2.
    destruct (qp_monic_spec (decode_QPoly code) ltac:(lia)) as [Hmd_len [Hmd_mon [cd [Hcd_nz Hdec_sc]]]].
    assert (Hratio : qp_eq (qp_scale cd (qp_monic (decode_QPoly code)))
                           (qp_scale c_lead (qp_monic p)))
      by (rewrite <- Hdec_sc, Hdec, <- Hp_sc; reflexivity).
    assert (Hcd_eq : cd == c_lead).
    { pose proof (Hratio (pred (qp_len p))) as Htop.
      rewrite !fp_coeff_scale in Htop.
      assert (Hmd_top : qp_coeff (qp_monic (decode_QPoly code)) (pred (qp_len p)) == 1)
        by (replace (pred (qp_len p)) with (pred (qp_len (decode_QPoly code))) by lia; exact Hmd_mon).
      qfld_norm; rewrite Hmd_top, Hmp_mon in Htop; lra. }
    intro i; pose proof (Hratio i) as Hi; rewrite !fp_coeff_scale, Hcd_eq in Hi; qfld_norm.
    (* c_lead * a == c_lead * b and ~ c_lead == 0 => a == b *)
    apply (Qmult_inj_l _ _ c_lead Hc_nz); exact Hi. }
  destruct (Qbar_rung_splits_target_from code N (Nat.le_refl N)) as [rs_nf0 Hrs_nf0].
  set (KN := Qbar_rung N) in *.
  set (FN := nf_field KN) in *.
  set (roots := map (nf_to_canon KN) rs_nf0).
  (* Compute length roots = qp_deg p via fp_len_linear_prod_F! *)
  assert (HLroots : length roots = qp_deg p).
  { unfold roots; rewrite length_map.
    pose proof (fp_len_linear_prod_F FN (nf_eq_dec KN) (nf_nontrivial KN) rs_nf0) as Hlp.
    pose proof (fp_len_compat FN (nf_eq_dec KN) _ _ Hrs_nf0) as Hlc.
    rewrite (fp_map_hom_len Q_field FN (nf_iota_Q KN) (nf_iota_is_hom KN) Qeq_dec (nf_eq_dec KN)) in Hlc.
    pose proof (fp_len_compat Q_field Qeq_dec _ _ Htarget_eq) as Hlt.
    change (fp_len Q_field Qeq_dec) with qp_len in Hlc, Hlt.
    rewrite Hlp, Hlt, Hmp_len in Hlc; unfold qp_deg; rewrite Hlc; reflexivity. }
  exists c_lead, roots; split; [exact Hc_nz | split; [exact HLroots |]].
  pose proof (fp_sth (Qbar_field N)); pose proof (Qbar_iota_Q_is_hom N) as HiotaN;
  pose proof (nf_to_canon_is_hom KN) as HtcN; pose proof (fp_scale_proper (Qbar_field N)).
  transitivity (map (Qbar_iota_Q N) (qp_scale c_lead (qp_monic p)));
    [exact (fp_map_hom_wd Q_field (Qbar_field N) (Qbar_iota_Q N) HiotaN _ _ Hp_sc) |].
  transitivity (fp_scale (Qbar_field N) (Qbar_iota_Q N c_lead) (map (Qbar_iota_Q N) (qp_monic p)));
    [exact (fp_map_hom_scale Q_field (Qbar_field N) (Qbar_iota_Q N) HiotaN c_lead (qp_monic p)) |].
  apply (fp_scale_proper (Qbar_field N)); [reflexivity |].
  transitivity (map (Qbar_iota_Q N) (enum_target_QPoly code));
    [exact (fp_map_hom_wd Q_field (Qbar_field N) (Qbar_iota_Q N) HiotaN _ _ (fp_eq_sym Q_field _ _ Htarget_eq)) |].
  assert (Hcomp_iota : map (Qbar_iota_Q N) (enum_target_QPoly code) =
                       map (nf_to_canon KN) (map (nf_iota_Q KN) (enum_target_QPoly code)))
    by (unfold Qbar_iota_Q; fold KN; symmetry; apply map_map).
  rewrite Hcomp_iota.
  transitivity (map (nf_to_canon KN) (fp_linear_prod FN rs_nf0));
    [exact (fp_map_hom_wd FN (Qbar_field N) (nf_to_canon KN) HtcN _ _ Hrs_nf0)
    | unfold roots; exact (fp_map_hom_linear_prod FN (Qbar_field N) (nf_to_canon KN) HtcN rs_nf0)].
Qed.

Section EvalAtTA.
  Variable K : SimpleNF.
  Local Notation F := (nf_field K).
  #[local] Instance eat_eq : Equivalence (fld_eq F) := fld_sth F.
  #[local] Instance eat_add : Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_add F) := Radd_ext (fld_ext F).
  #[local] Instance eat_mul : Proper (fld_eq F ==> fld_eq F ==> fld_eq F) (fld_mul F) := Rmul_ext (fld_ext F).
  #[local] Instance eat_opp : Proper (fld_eq F ==> fld_eq F) (fld_opp F) := Ropp_ext (fld_ext F).
  Add Ring eat_rf : (fld_rth F) (setoid (fld_sth F) (fld_ext F)).
  #[local] Instance eat_peq : Equivalence (fp_eq F) := fp_sth F.
  #[local] Instance eat_padd : Proper (fp_eq F ==> fp_eq F ==> fp_eq F) (fp_add F) := Radd_ext (fp_ext F).
  #[local] Instance eat_pmul : Proper (fp_eq F ==> fp_eq F ==> fp_eq F) (fp_mul F) := Rmul_ext (fp_ext F).
  #[local] Instance eat_popp : Proper (fp_eq F ==> fp_eq F) (fp_opp F) := Ropp_ext (fp_ext F).

  Lemma fp_sub_nil_r_nf : forall P : list (fld_car F), fp_eq F P (fp_sub F P []).
  Proof.
    intros P i; unfold fp_sub; rewrite fp_coeff_add, fp_coeff_opp, fp_coeff_nil; ring.
  Qed.

  Lemma qp_eval_ring_at_t_A_eq_map : forall (g1 : list (fld_car F)) (mu : QPoly),
    fp_eq F
          (qp_eval_ring (alg_ring K g1) (alg_q_hom K) mu [fld_0 F; fld_1 F])
          (map (nf_iota_Q K) mu).
  Proof.
    intros g1; induction mu as [|c mu' IH]; cbn [qp_eval_ring map].
    - reflexivity.
    - change (g_op (r_add_group (alg_ring K g1))) with (fp_add F);
      change (r_mul (alg_ring K g1)) with (fp_mul F);
      unfold alg_q_hom, kron_of.
      rewrite IH; intros [|i]; cbn [fp_mul];
      [repeat rewrite fp_coeff_add; repeat rewrite fp_coeff_scale; cbn [fp_coeff]; repeat rewrite fp_coeff_nil; ring
      | repeat rewrite fp_coeff_add; repeat rewrite fp_coeff_scale; cbn [fp_coeff];
        repeat rewrite fp_coeff_add; repeat rewrite fp_coeff_scale; destruct i; cbn [fp_coeff]; repeat rewrite fp_coeff_nil; ring].
  Qed.
End EvalAtTA.

(** ★★★ ALGEBRAIC CLOSURE OF THE PROCESS TOWER Qbar_tower:
    Every nonconstant polynomial g over ANY rung Qbar_field m splits completely
    into linear factors at an explicit computable finite stage k + m along the
    iterated tower embedding Qbar_emb_shift k m! *)
Theorem Qbar_algebraically_closed_tower : forall (m : nat)
  (g : list (fld_car (Qbar_field m))),
  (2 <= fp_len (Qbar_field m) (Qbar_eq_dec m) g)%nat ->
  exists (k : nat)
         (c_lead : fld_car (Qbar_field m))
         (roots : list (fld_car (Qbar_field (k + m)))),
    ~ fld_eq (Qbar_field m) c_lead (fld_0 (Qbar_field m)) /\
    length roots = pred (fp_len (Qbar_field m) (Qbar_eq_dec m) g) /\
    fp_eq (Qbar_field (k + m))
          (map (Qbar_emb_shift k m) g)
          (fp_scale (Qbar_field (k + m))
                    (Qbar_emb_shift k m c_lead)
                    (fp_linear_prod (Qbar_field (k + m)) roots)).
Proof.
  intros m g Hg2.
  set (Km := Qbar_rung m).
  set (Fm := nf_field Km).
  pose proof (nf_from_canon_is_hom Km) as Hfc_m.
  (* Pull g to nf_field Km *)
  set (g_nf := map (nf_from_canon Km) g).
  assert (Hg_nf_len : fp_len Fm (nf_eq_dec Km) g_nf = fp_len (Qbar_field m) (Qbar_eq_dec m) g)
    by (unfold g_nf, Fm; exact (fp_map_hom_len (Qbar_field m) (nf_field Km) (nf_from_canon Km) Hfc_m (Qbar_eq_dec m) (nf_eq_dec Km) g)).
  destruct (fp_monic_F_spec Fm (nf_eq_dec Km) g_nf (nf_nontrivial Km) ltac:(lia))
    as [_ [Hg1_len [Hg1_mon [_ [cm_nf [Hcm_nz Hg_nf_sc]]]]]].
  set (g1 := fp_monic_F Fm (nf_eq_dec Km) g_nf) in *.
  assert (Hg1_2 : (2 <= fp_len (nf_field Km) (nf_eq_dec Km) g1)%nat) by (unfold Fm in *; lia).
  (* Trager annihilator mu_0 of t_A in Km[t]/(g1(t)) is divisible by g1 ALREADY over Km! *)
  set (mu_0 := alg_mu Km g1 [fld_0 Fm; fld_1 Fm]).
  destruct (alg_mu_annihilates Km g1 [fld_0 Fm; fld_1 Fm] Hg1_2)
    as [Hmu2 [_ [Hmu_mon Hmu_ann]]]; fold mu_0 in Hmu2, Hmu_mon, Hmu_ann.
  assert (Hg1_div_mu_m : fp_divides Fm g1 (map (nf_iota_Q Km) mu_0)).
  { pose proof (qp_eval_ring_at_t_A_eq_map Km g1 mu_0) as Hev_map; fold Fm in Hev_map.
    destruct Hmu_ann as [q0 Hq0]; exists q0.
    pose proof (fp_sth Fm); pose proof (fld_sth Fm); pose proof (fld_rth Fm); pose proof (fld_ext Fm).
    transitivity (qp_eval_ring (alg_ring Km g1) (alg_q_hom Km) mu_0 [fld_0 Fm; fld_1 Fm]);
      [symmetry; exact Hev_map |].
    transitivity (fp_sub Fm (qp_eval_ring (alg_ring Km g1) (alg_q_hom Km) mu_0 [fld_0 Fm; fld_1 Fm]) []);
      [apply (fp_sub_nil_r_nf Km) | exact Hq0]. }
  (* Push g1 | mu_0 back to Qbar_field m, then up to Qbar_field (k + m) where k := S (encode_QPoly mu_0)! *)
  set (k := S (encode_QPoly mu_0)).
  set (N := (k + m)%nat).
  assert (Hk_le_N : (S (encode_QPoly mu_0) <= N)%nat) by (unfold N, k; lia).
  (* Obtain linear splitting of mu_0 at stage k, then push to N? Even better:
     Qbar_splits_every_Q_poly splits mu_0 at k, and Qbar_emb_shift? Wait: k + m = m + k up to Qbar_rung_splits_target_from! *)
  destruct (Qbar_rung_splits_target_from (encode_QPoly mu_0) N Hk_le_N) as [rs_mu_nf Hrs_mu_nf].
  (* Also enum_target_QPoly (encode_QPoly mu_0) == mu_0 since mu_0 is ALREADY monic with 2 <= qp_len mu_0! *)
  assert (Htarget_mu0 : qp_eq (enum_target_QPoly (encode_QPoly mu_0)) mu_0).
  { set (code := encode_QPoly mu_0).
    pose proof (decode_encode_QPoly mu_0) as Hdec; fold code in Hdec.
    pose proof (fp_len_compat Q_field Qeq_dec _ _ Hdec) as Hld.
    unfold enum_target_QPoly; fold code.
    assert (E2 : (2 <=? qp_len (decode_QPoly code))%nat = true) by (apply Nat.leb_le; lia).
    rewrite E2.
    destruct (qp_monic_spec (decode_QPoly code) ltac:(lia)) as [Hmd_len [Hmd_mon [cd [Hcd_nz Hdec_sc]]]].
    assert (Hcd1 : cd == 1).
    { pose proof (Hdec (qp_deg mu_0)) as Htop.
      pose proof (Hdec_sc (qp_deg mu_0)) as Hsc_top; rewrite fp_coeff_scale in Hsc_top.
      assert (Hmd_t : qp_coeff (qp_monic (decode_QPoly code)) (qp_deg mu_0) == 1)
        by (unfold qp_deg in *; replace (pred (qp_len mu_0)) with (pred (qp_len (decode_QPoly code))) by lia; exact Hmd_mon).
      qfld_norm; rewrite Hmd_t in Hsc_top; rewrite Hmu_mon in Htop; lra. }
    intro i; pose proof (Hdec i) as Hi; pose proof (Hdec_sc i) as Hsci;
    rewrite fp_coeff_scale in Hsci; qfld_norm; rewrite Hcd1 in Hsci; lra. }
  (* Lift mu_0 splitting to Qbar_field N *)
  set (KN := Qbar_rung N) in *.
  set (FN := nf_field KN) in *.
  set (rs_mu_Qbar := map (nf_to_canon KN) rs_mu_nf).
  assert (Hmu_splits_N : fp_eq (Qbar_field N) (map (Qbar_iota_Q N) mu_0) (fp_linear_prod (Qbar_field N) rs_mu_Qbar)).
  { pose proof (fp_sth (Qbar_field N)); pose proof (Qbar_iota_Q_is_hom N) as HiotaN;
    pose proof (nf_to_canon_is_hom KN) as HtcN.
    transitivity (map (Qbar_iota_Q N) (enum_target_QPoly (encode_QPoly mu_0)));
      [exact (fp_map_hom_wd Q_field (Qbar_field N) (Qbar_iota_Q N) HiotaN _ _ (fp_eq_sym Q_field _ _ Htarget_mu0)) |].
    assert (Hc : map (Qbar_iota_Q N) (enum_target_QPoly (encode_QPoly mu_0)) =
                 map (nf_to_canon KN) (map (nf_iota_Q KN) (enum_target_QPoly (encode_QPoly mu_0))))
      by (unfold Qbar_iota_Q; fold KN; symmetry; apply map_map).
    rewrite Hc.
    transitivity (map (nf_to_canon KN) (fp_linear_prod FN rs_mu_nf));
      [exact (fp_map_hom_wd FN (Qbar_field N) (nf_to_canon KN) HtcN _ _ Hrs_mu_nf)
      | unfold rs_mu_Qbar; exact (fp_map_hom_linear_prod FN (Qbar_field N) (nf_to_canon KN) HtcN rs_mu_nf)]. }
  (* Push g1 to Qbar_field m via nf_to_canon Km, then to Qbar_field N via emb := Qbar_emb_shift k m! *)
  set (emb := Qbar_emb_shift k m).
  pose proof (Qbar_emb_shift_is_field_hom k m) as Hemb.
  pose proof (nf_to_canon_is_hom Km) as Htc_m.
  set (g1_m := map (nf_to_canon Km) g1).
  set (g1_N := map emb g1_m).
  (* Show g1_m divides map (Qbar_iota_Q m) mu_0 in Qbar_field m, hence g1_N divides map (Qbar_iota_Q N) mu_0 in Qbar_field N! *)
  assert (Hemb_iota : forall q : Q, fld_eq (Qbar_field N) (emb (Qbar_iota_Q m q)) (Qbar_iota_Q N q)).
  { intro q.
    (* emb_nf x := nf_from_canon KN (emb (nf_to_canon Km x)) is a field_hom Fm -> FN, so commutes with nf_iota_Q! *)
    set (emb_nf := fun u : fld_car Fm => nf_from_canon KN (emb (nf_to_canon Km u))).
    assert (Hemb_nf : is_field_hom Fm FN emb_nf)
      by (exact (field_hom_comp Fm (Qbar_field m) FN (nf_to_canon Km)
                   (fun y => nf_from_canon KN (emb y)) Htc_m
                   (field_hom_comp (Qbar_field m) (Qbar_field N) FN emb (nf_from_canon KN) Hemb (nf_from_canon_is_hom KN)))).
    pose proof (hom_commutes_iota_Q Km KN emb_nf Hemb_nf q) as Hcomm.
    pose proof (fld_sth (nf_field KN)).
    apply (nf_canon_car_eq_iff KN); unfold emb_nf in Hcomm; unfold Qbar_iota_Q; fold Km KN.
    rewrite (fc_tc_equiv KN); exact Hcomm. }
  assert (Hg1N_div_lin : fp_divides (Qbar_field N) g1_N (fp_linear_prod (Qbar_field N) rs_mu_Qbar)).
  { assert (Hg1m_div : fp_divides (Qbar_field m) g1_m (map (Qbar_iota_Q m) mu_0)).
    { pose proof (fp_map_hom_divides Fm (Qbar_field m) (nf_to_canon Km) Htc_m _ _ Hg1_div_mu_m) as [qm Hqm].
      exists qm; fold g1_m in Hqm.
      assert (Hcm : map (nf_to_canon Km) (map (nf_iota_Q Km) mu_0) = map (Qbar_iota_Q m) mu_0)
        by (unfold Qbar_iota_Q; fold Km; apply map_map).
      rewrite <- Hcm; exact Hqm. }
    pose proof (fp_map_hom_divides (Qbar_field m) (Qbar_field N) emb Hemb _ _ Hg1m_div) as [qN HqN].
    exists qN; fold g1_N in HqN.
    pose proof (fp_sth (Qbar_field N)).
    transitivity (map (Qbar_iota_Q N) mu_0); [symmetry; exact Hmu_splits_N |].
    transitivity (map emb (map (Qbar_iota_Q m) mu_0)); [| exact HqN].
    generalize mu_0; intro p0; clear -N emb Hemb_iota; pose proof (fld_sth (Qbar_field N));
    induction p0 as [|a r IHr]; intro i;
      [reflexivity | destruct i as [|j]; simpl; [symmetry; exact (Hemb_iota a) | exact (IHr j)]]. }
  (* g1_N is monic of fp_len = fp_len g >= 2, so fp_divisor_of_linear_prod_splits splits g1_N! *)
  assert (Hg1m_len : fp_len (Qbar_field m) (Qbar_eq_dec m) g1_m = fp_len (Qbar_field m) (Qbar_eq_dec m) g).
  { unfold g1_m; rewrite (fp_map_hom_len Fm (Qbar_field m) (nf_to_canon Km) Htc_m (nf_eq_dec Km) (Qbar_eq_dec m)); lia. }
  assert (Hg1N_len : fp_len (Qbar_field N) (Qbar_eq_dec N) g1_N = fp_len (Qbar_field m) (Qbar_eq_dec m) g).
  { unfold g1_N; rewrite (fp_map_hom_len (Qbar_field m) (Qbar_field N) emb Hemb (Qbar_eq_dec m) (Qbar_eq_dec N)); exact Hg1m_len. }
  assert (Hg1N_mon : fld_eq (Qbar_field N) (fp_coeff (Qbar_field N) g1_N (pred (fp_len (Qbar_field N) (Qbar_eq_dec N) g1_N))) (fld_1 (Qbar_field N))).
  { rewrite Hg1N_len; set (dg := pred (fp_len (Qbar_field m) (Qbar_eq_dec m) g)).
    assert (Hg1_dg : fld_eq Fm (fp_coeff Fm g1 dg) (fld_1 Fm))
      by (unfold dg; rewrite <- Hg_nf_len; exact Hg1_mon).
    unfold g1_N, g1_m.
    pose proof (fld_sth (Qbar_field N)).
    transitivity (emb (fp_coeff (Qbar_field m) (map (nf_to_canon Km) g1) dg));
      [exact (fp_coeff_map_hom (Qbar_field m) (Qbar_field N) emb Hemb _ dg) |].
    transitivity (emb (nf_to_canon Km (fp_coeff Fm g1 dg)));
      [exact (proj1 Hemb _ _ (fp_coeff_map_hom Fm (Qbar_field m) (nf_to_canon Km) Htc_m g1 dg)) |].
    transitivity (emb (nf_to_canon Km (fld_1 Fm)));
      [exact (proj1 Hemb _ _ (proj1 Htc_m _ _ Hg1_dg)) |].
    transitivity (emb (fld_1 (Qbar_field m)));
      [exact (proj1 Hemb _ _ (proj1 (proj2 (proj2 (proj2 (proj2 Htc_m))))))
      | exact (proj1 (proj2 (proj2 (proj2 (proj2 Hemb)))))]. }
  destruct (fp_divisor_of_linear_prod_splits (Qbar_field N) (Qbar_eq_dec N) (nf_canon_nontrivial KN)
              rs_mu_Qbar g1_N ltac:(lia) Hg1N_mon Hg1N_div_lin) as [roots [HLroots Hg1N_split]].
  set (c_lead := nf_to_canon Km cm_nf).
  assert (Hc_nz_m : ~ fld_eq (Qbar_field m) c_lead (fld_0 (Qbar_field m))).
  { intro Hz; apply Hcm_nz.
    pose proof (fld_sth (nf_field Km));
    pose proof (proj1 (nf_canon_car_eq_iff Km _ _) Hz) as H0.
    unfold c_lead in H0; cbn [fld_0 f_ring Qbar_field nf_canon_field r_add_group g_id nf_canon_ring nf_canon_group] in H0.
    unfold nf_canon_0 in H0; fold Km in H0; rewrite !(fc_tc_equiv Km) in H0; exact H0. }
  exists k, c_lead, roots.
  split; [exact Hc_nz_m | split; [exact (eq_trans HLroots (f_equal pred Hg1N_len)) |]].
  (* Relate g = map (tc_m o fc_m) g = map tc_m g_nf == fp_scale c_lead g1_m, then map emb! *)
  assert (Hg_m_sc : fp_eq (Qbar_field m) g (fp_scale (Qbar_field m) c_lead g1_m)).
  { assert (Hid_g : map (nf_to_canon Km) g_nf = g).
    { unfold g_nf; rewrite map_map.
      clear -Km; induction g as [|x xs IH]; simpl; [reflexivity | rewrite (tc_fc_id Km x), IH; reflexivity]. }
    rewrite <- Hid_g; unfold c_lead, g1_m.
    pose proof (fp_sth (Qbar_field m)).
    transitivity (map (nf_to_canon Km) (fp_scale Fm cm_nf g1));
      [exact (fp_map_hom_wd Fm (Qbar_field m) (nf_to_canon Km) Htc_m _ _ Hg_nf_sc)
      | exact (fp_map_hom_scale Fm (Qbar_field m) (nf_to_canon Km) Htc_m cm_nf g1)]. }
  fold N emb; pose proof (fp_sth (Qbar_field N)).
  transitivity (map emb (fp_scale (Qbar_field m) c_lead g1_m));
    [exact (fp_map_hom_wd (Qbar_field m) (Qbar_field N) emb Hemb _ _ Hg_m_sc) |].
  transitivity (fp_scale (Qbar_field N) (emb c_lead) g1_N);
    [exact (fp_map_hom_scale (Qbar_field m) (Qbar_field N) emb Hemb c_lead g1_m) |].
  exact (fp_scale_proper (Qbar_field N) _ _ (eq_refl _) _ _ Hg1N_split).
Qed.


(** ★★★ PROCESS ALGEBRAIC CLOSURE MASTER CAPSTONE (CHAPTER XI.6):
    Combines the abstract process-ontology properties of [ACP.AlgTower]
    (no maximal rung, unbounded dimension, finite siting of every germ)
    with genuine constructive field structure, field-homomorphism inclusions,
    complete linear splitting of every rational polynomial, and algebraic
    closure over EVERY finite rung of [Qbar_tower]! *)
Theorem Qbar_process_closure_summary :
  ((forall n : nat, exists m : nat, (ACP.cdim Qbar_tower n < ACP.cdim Qbar_tower m)%nat) /\
   (forall b : nat, exists n : nat, (b < ACP.cdim Qbar_tower n)%nat) /\
   (forall g : ACP.Germ Qbar_tower,
      exists (n : nat) (x : ACP.carrier Qbar_tower n), g = ACP.germ_of Qbar_tower n x)) /\
  (forall n : nat, is_field_hom (Qbar_field n) (Qbar_field (S n)) (ACP.cemb Qbar_tower n)) /\
  (forall p : QPoly, (2 <= qp_len p)%nat ->
     let N := S (encode_QPoly p) in
     exists (c_lead : Q) (roots : list (fld_car (Qbar_field N))),
       ~ c_lead == 0 /\
       length roots = qp_deg p /\
       fp_eq (Qbar_field N) (map (Qbar_iota_Q N) p)
             (fp_scale (Qbar_field N) (Qbar_iota_Q N c_lead)
                       (fp_linear_prod (Qbar_field N) roots))) /\
  (forall (m : nat) (g : list (fld_car (Qbar_field m))),
     (2 <= fp_len (Qbar_field m) (Qbar_eq_dec m) g)%nat ->
     exists (k : nat) (c_lead : fld_car (Qbar_field m))
            (roots : list (fld_car (Qbar_field (k + m)))),
       ~ fld_eq (Qbar_field m) c_lead (fld_0 (Qbar_field m)) /\
       length roots = pred (fp_len (Qbar_field m) (Qbar_eq_dec m) g) /\
       fp_eq (Qbar_field (k + m)) (map (Qbar_emb_shift k m) g)
             (fp_scale (Qbar_field (k + m)) (Qbar_emb_shift k m c_lead)
                       (fp_linear_prod (Qbar_field (k + m)) roots))).
Proof.
  exact (conj (ACP.closure_is_a_process Qbar_tower)
        (conj Qbar_cemb_is_field_hom
        (conj Qbar_splits_every_Q_poly
              Qbar_algebraically_closed_tower))).
Qed.
