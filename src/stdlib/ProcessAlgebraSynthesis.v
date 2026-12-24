(* ProcessAlgebraSynthesis.v — Summary of process algebra *)
From Stdlib Require Import QArith QArith_base Lia.
From Stdlib Require Import Lqa.
From ToS Require Import process.ProcessCore.
From ToS Require Import stdlib.ProcessRing.
From ToS Require Import stdlib.ProcessSubring.
From ToS Require Import stdlib.ProcessModule.
Open Scope Q_scope.

(** ALGEBRA OF PROCESSES (intended picture; what is proved is said on the right):

    RealProcess = nat → Q
      ↓ (pointwise ops)               the ring laws are lemmas of ProcessRing.v
    CommutativeRing(RealProcess, +, ×, 0, 1)
      ↓ (Cauchy condition)            proved: constants are Cauchy, negation keeps Cauchy
    CauchySubring ⊂ ProcessRing       closure under + and × is not proved in ProcessSubring.v
      ↓ (vanishing ideal)             proved: 0 vanishes, negation keeps vanishing
    CauchySubring / vanishing_ideal   the quotient is not built; the relation is defined
      ↓ (constant embedding)
    Q ↪ ProcessReals                  proved: different fractions are not equivalent

    Modules: ProcessVec n (process-valued vectors); some laws in ProcessModule.v
    Matrices: ProcessMat n m (process-valued); zero and identity only

    All values are fractions; a process is a rule nat → Q (P4).
    The ring laws hold step by step because they hold in Q.
*)

Theorem process_algebra_complete :
  (* Addition of processes is commutative *)
  (forall f g K, process_add f g K == process_add g f K) /\
  (* Constant processes are Cauchy *)
  (forall q, is_Cauchy (const_process q)) /\
  (* The zero process vanishes *)
  process_vanishing process_zero /\
  (* Q embeds faithfully *)
  (forall p q : Q, ~ (p == q) ->
    ~ process_real_equiv (const_process p) (const_process q)) /\
  (* Addition of vectors of processes is commutative *)
  (forall n (v w : ProcessVec n) i K,
    pvec_add v w i K == pvec_add w v i K).
Proof.
  split; [|split; [|split; [|split]]].
  - exact process_add_comm.
  - exact const_is_cauchy.
  - exact zero_vanishes.
  - exact Q_embeds_in_quotient.
  - intros. apply pvec_add_comm.
Qed.

Definition algebra_synthesis_count := 1%nat.
