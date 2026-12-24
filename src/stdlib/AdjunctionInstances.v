(* AdjunctionInstances.v — The identity adjunction as an instance *)
From Stdlib Require Import QArith QArith_base Lia.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.Category.
From ToS Require Import stdlib.Functor.
From ToS Require Import stdlib.Adjunction.
Open Scope Q_scope.

(** This file states three facts about ONE adjunction, the identity one.
    The other instances of the Adjunction record are built elsewhere:
    1. Level, embed -| forget, on the forgettable systems:
       LevelAdj (LevelForgetFunctor.v);
    2. Galois correspondence of Q[sqrt2, sqrt3]:
       q23_galois_adjunction (category/EquivalenceAndGalois.v);
    3. link defect and effective length:
       defect_length_galois_adjunction (category/EquivalenceAndGalois.v).
    The geometry <-> gauge pair itself is not such an instance: F does not
    preserve the order when the graph changes
    (F_obj_not_monotone_on_geom_coarser, same file). *)

(** 1. Identity adjunction — already defined *)
Theorem identity_is_adj : forall C, is_adjunction (id_adjunction C).
Proof. exact id_is_adjunction. Qed.

(** 2. Level adjunction — structural *)
(** embed : System(L) -> System(L+1) adds one layer *)
(** forget : System(L+1) -> System(L) removes top layer *)
(** Unit: system -> forget(embed(system)) = system (embed then strip) *)
(** Counit: embed(forget(system)) -> system (add then strip) *)

(** 3. Geom<->Gauge — a pair of maps, not an instance of the record *)
(** F: geometric config -> gauge config (deficit -> Wilson loop) *)
(** G: gauge config -> geometric config (loop -> deficit) *)
(** From ProcessGGAdjProcess: adj_defect_unit is defined *)

(** The statement below repeats identity_is_adj; the name is kept. *)

Theorem all_adjunctions_use_same_def :
  forall C, is_adjunction (id_adjunction C).
Proof. exact id_is_adjunction. Qed.

(** Adjunction composition: if F1-|G1 and F2-|G2 then F2.F1 -| G1.G2 *)
(** Proved in category/AdjunctionCompleteness.v (compose_adjunction_valid). *)
(** A numerical defect and its behaviour under composition are not defined
    here: adj_defect_type is is_adjunction itself. *)

Theorem id_adj_defect : forall C, adj_defect_type (id_adjunction C).
Proof. exact id_is_adjunction. Qed.

(* 24.12.2026: the counter adj_instances_count := 4 was removed: it did not equal the number of statements proved in this file (3). *)
