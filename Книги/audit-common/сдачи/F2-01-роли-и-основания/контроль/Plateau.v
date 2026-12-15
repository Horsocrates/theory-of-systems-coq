From Stdlib Require Import List QArith.
From ToS Require Import EVT_idx.
Import ListNotations.
Example plateau_check :
  argmax_idx (fun _ => 0%Q) [0%Q; 1%Q] 0%Q = 1%nat.
Proof. reflexivity. Qed.
Print Assumptions plateau_check.
