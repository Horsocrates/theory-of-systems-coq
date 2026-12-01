(** * PermutationGroups.v — S3 complete and closed; the solvability engine without
      the decidability premise; S5 and A5 as groups: A5 is perfect, hence not
      solvable; the derived subgroup of S5 is A5; S5 is not solvable
      (Part XI, chapter 5: "the Galois group ... and the unsolvable quintic")

    Elements: permutations of three points as functions (algebra/GaloisGroup.v);
              permutations of five points as quintuples of images; the lists of
              all 120 permutations and of the 60 even ones.
    Roles:    composition = role-group law; commutator a b a^-1 b^-1 = role-measure
              of non-commutativity; derived subgroup = role-what the commutators
              generate; a perfect group = a group equal to its derived subgroup;
              the derived series = role-descent, which a solvable group finishes
              at the trivial subgroup.
    Rules:    a perfect non-trivial group never descends; every even permutation
              of five points IS a commutator of two even ones (so A5 is perfect);
              every commutator of two permutations is even (so the derived
              subgroup of S5 is A5).

    ============ E/R/R разбор ============
      Rules (L5): совершенная нетривиальная группа не спускается по производному
                  ряду; всякая чётная перестановка пяти точек есть коммутатор двух
                  чётных; всякий коммутатор двух перестановок чётен. Отсюда: A5
                  совершенна, производная подгруппа S5 есть A5, S5 не разрешима.
      Roles (L4): коммутатор — роль-мера некоммутативности; производная
                  подгруппа — роль-порождённое коммутаторами; производный ряд —
                  роль-спуск; A5 — роль-дно спуска, с которого спуск не идёт.
      Elements  : пятёрки образов пяти точек — 120 перестановок и 60 чётных,
                  предъявленных списками (L1 + P4).
    ДИАГНОСТИКА P4: группы S5 и A5 предъявлены целиком — конечными списками без
    повторений; утверждения о них проверены перебором, а общие теоремы движка
    (algebra/SolvableGroup.v) применены к этим предъявленным группам. Посылка
    движка тем самым выполнена на примере, а не принята.

    PROVED (all closed under the global context):
      - S3: the six permutations of algebra/GaloisGroup.v give six distinct
        arrangements of three points, every arrangement is among them, the
        product of any two is one of the six, and [s3_order] is the length of
        the list ([s3_six_distinct], [s3_arrangements_complete], [s3_closed],
        [s3_order_is_length]);
      - the engine: a derived subgroup always exists ([derived_exists]); a
        perfect non-abelian group is not solvable WITHOUT the premise that
        equality is decidable ([perfect_nonabelian_not_solvable_nodec]); if the
        derived subgroup of H is perfect and non-trivial, H is not solvable
        ([derived_perfect_not_solvable]); perfection alone is not enough: the
        trivial group is perfect and solvable ([perfect_and_solvable_exists]);
      - S5 and A5 as records [GroupStr] ([S5], [A5]) with exactly 120 and 60
        elements ([S5_has_120_elements], [A5_has_60_elements]);
      - A5 is perfect ([A5_perfect]), non-abelian ([A5_nonabelian]), not
        solvable ([A5_not_solvable]);
      - the derived subgroup of S5 is A5 ([S5_derived_is_A5]); S5 is not
        solvable ([S5_not_solvable]) and not perfect ([S5_not_perfect]);
      - summary: [quintic_group_engine].

    NOT claimed: that the Galois group of the general quintic (or of a
    particular quintic polynomial) is S5; the equivalence "solvable by radicals
    iff the group is solvable"; simplicity of A5 (perfection suffices for the
    engine); solvability of S4; normality and quotient groups.

    STATUS: 49 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import List Lia PeanoNat Bool Eqdep_dec.
From ToS Require Import algebra.SolvableGroup.
From ToS Require algebra.GaloisGroup.
Import ListNotations.

Local Open Scope nat_scope.

(* ===================================================================== *)
(*  1. S3: шесть перестановок — все, и они замкнуты                        *)
(* ===================================================================== *)

Definition s3_all : list GaloisGroup.Perm :=
  [GaloisGroup.s3_id; GaloisGroup.s3_12; GaloisGroup.s3_13;
   GaloisGroup.s3_23; GaloisGroup.s3_123; GaloisGroup.s3_132].

(* расстановка точек 1, 2, 3 под перестановкой *)
Definition s3_image (p : GaloisGroup.Perm) : nat * nat * nat := (p 1, p 2, p 3).

Lemma s3_images :
  map s3_image s3_all = [(1,2,3); (2,1,3); (3,2,1); (1,3,2); (2,3,1); (3,1,2)].
Proof. reflexivity. Qed.

(* шесть перестановок дают шесть РАЗНЫХ расстановок *)
Lemma s3_six_distinct : NoDup (map s3_image s3_all).
Proof.
  rewrite s3_images.
  repeat (constructor; [ intro H; simpl in H; intuition discriminate | ]).
  constructor.
Qed.

(* других расстановок нет *)
Lemma s3_arrangements_complete : forall a b c : nat,
  1 <= a <= 3 -> 1 <= b <= 3 -> 1 <= c <= 3 ->
  a <> b -> a <> c -> b <> c ->
  In (a, b, c) (map s3_image s3_all).
Proof.
  intros a b c Ha Hb Hc Hab Hac Hbc. rewrite s3_images.
  assert (a = 1 \/ a = 2 \/ a = 3) as Ea by lia.
  assert (b = 1 \/ b = 2 \/ b = 3) as Eb by lia.
  assert (c = 1 \/ c = 2 \/ c = 3) as Ec by lia.
  destruct Ea as [->|[->| ->]]; destruct Eb as [->|[->| ->]]; destruct Ec as [->|[->| ->]];
    try (exfalso; lia); simpl; auto 10.
Qed.

Local Ltac pick3 r :=
  exists r; split;
  [ simpl; auto 10
  | let k := fresh "k" in intro k; destruct k as [|[|[|[|?]]]]; reflexivity ].

Local Ltac try_all :=
  first [ pick3 GaloisGroup.s3_id | pick3 GaloisGroup.s3_12 | pick3 GaloisGroup.s3_13
        | pick3 GaloisGroup.s3_23 | pick3 GaloisGroup.s3_123 | pick3 GaloisGroup.s3_132 ].

(* замкнутость: произведение любых двух из шести есть одна из шести — во всех точках *)
Theorem s3_closed : forall p q, In p s3_all -> In q s3_all ->
  exists r, In r s3_all /\ forall n, GaloisGroup.perm_compose p q n = r n.
Proof.
  intros p q Hp Hq. simpl in Hp, Hq.
  destruct Hp as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
  destruct Hq as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]; try_all.
Qed.

(* число 6 привязано к списку *)
Lemma s3_order_is_length : GaloisGroup.s3_order = length s3_all.
Proof. reflexivity. Qed.

(* ===================================================================== *)
(*  2. Движок разрешимости: общие дополнения                               *)
(* ===================================================================== *)

Section Engine.
Variable G : GroupStr.

Lemma comm_closed : forall (H : SubGrp G) a b,
  mem G H a -> mem G H b -> mem G H (comm G a b).
Proof.
  intros H a b Ha Hb. unfold comm.
  apply (sub_op G H).
  - apply (sub_op G H); assumption.
  - apply (sub_op G H); apply (sub_inv G H); assumption.
Qed.

(* производная подгруппа: пересечение всех подгрупп, содержащих коммутаторы *)
Definition derivedS (H : SubGrp G) : SubGrp G.
Proof.
  refine {| mem := fun x => forall K : SubGrp G, contains_comms G H K -> mem G K x |}.
  - intros K _. apply (sub_id G K).
  - intros a b Ha Hb K HK. apply (sub_op G K); [ apply Ha | apply Hb ]; exact HK.
  - intros a Ha K HK. apply (sub_inv G K). apply Ha; exact HK.
Defined.

(* производная подгруппа существует у всякой подгруппы: шаг ряда всегда есть *)
Theorem derived_exists : forall H : SubGrp G, IsDerived G H (derivedS H).
Proof.
  intros H. split; [ | split ].
  - intros x Hx. apply (Hx H). intros a b Ha Hb. apply comm_closed; assumption.
  - intros a b Ha Hb K HK. apply HK; assumption.
  - intros K HK x Hx. apply Hx. exact HK.
Qed.

(* ★ совершенная неабелева группа не разрешима — без посылки о разрешимости
     равенства (в algebra/SolvableGroup.v эта посылка стоит и не нужна) *)
Theorem perfect_nonabelian_not_solvable_nodec :
  Perfect G -> NonAbelianFull G -> ~ Solvable G.
Proof.
  intros Hperf [a [b Hab]] Hsolv.
  assert (Ht : forall x, mem G (fullS G) x -> x = gid G)
    by (apply (perfect_solvable_trivial G (fullS G) Hsolv Hperf)).
  apply Hab. rewrite (Ht a I), (Ht b I). reflexivity.
Qed.

(* ★ шаг от совершенной производной к самой группе: если D = [H, H], D
     совершенна и нетривиальна, то H не разрешима *)
Theorem derived_perfect_not_solvable : forall H D : SubGrp G,
  IsDerived G H D -> IsDerived G D D ->
  (exists x, mem G D x /\ x <> gid G) -> ~ SolvableFrom G H.
Proof.
  intros H D HD Hperf [x [Hx Hne]] Hsolv.
  inversion Hsolv as [H0 Htriv | H0 D' HD' HsD']; subst.
  - apply Hne. apply Htriv. apply (proj1 HD). exact Hx.
  - apply (perfect_nontrivial_not_solvable G D Hperf).
    + exists x. split; assumption.
    + apply (SolvableFrom_transport G D' D); [ | exact HsD' ].
      apply (derived_unique G H D' D HD' HD).
Qed.

End Engine.

(* одной совершенности мало: тривиальная группа совершенна и разрешима *)
Definition unitGroup : GroupStr.
Proof.
  refine {| gT := unit; gop := fun _ _ => tt; gid := tt; ginv := fun _ => tt |};
    intros; repeat match goal with x : unit |- _ => destruct x end; reflexivity.
Defined.

Lemma unit_perfect : Perfect unitGroup.
Proof.
  split; [ | split ].
  - intros x Hx; exact Hx.
  - intros a b _ _. exact I.
  - intros K HK x _. destruct x. apply (sub_id unitGroup K).
Qed.

Lemma unit_solvable : Solvable unitGroup.
Proof. apply solv_triv. intros x _. destruct x. reflexivity. Qed.

Theorem perfect_and_solvable_exists : exists G : GroupStr, Perfect G /\ Solvable G.
Proof. exists unitGroup. split; [ exact unit_perfect | exact unit_solvable ]. Qed.

(* ===================================================================== *)
(*  3. Перестановки пяти точек                                             *)
(* ===================================================================== *)

Inductive Pt5 : Set := f0 | f1 | f2 | f3 | f4.

Definition eqF (a b : Pt5) : bool :=
  match a, b with
  | f0, f0 | f1, f1 | f2, f2 | f3, f3 | f4, f4 => true
  | _, _ => false
  end.

Lemma eqF_true : forall a b, eqF a b = true -> a = b.
Proof. intros a b; destruct a, b; simpl; intro H; (reflexivity || discriminate). Qed.

Lemma eqF_refl : forall a, eqF a a = true.
Proof. destruct a; reflexivity. Qed.

(* перестановка пяти точек — пятёрка образов *)
Record Perm5 : Set := mkP { p0 : Pt5; p1 : Pt5; p2 : Pt5; p3 : Pt5; p4 : Pt5 }.

Definition eqP (p q : Perm5) : bool :=
  eqF (p0 p) (p0 q) && eqF (p1 p) (p1 q) && eqF (p2 p) (p2 q)
  && eqF (p3 p) (p3 q) && eqF (p4 p) (p4 q).

Lemma eqP_true : forall p q, eqP p q = true -> p = q.
Proof.
  intros [a b c d e] [a' b' c' d' e']; unfold eqP; simpl; intro H.
  apply andb_true_iff in H; destruct H as [H H4].
  apply andb_true_iff in H; destruct H as [H H3].
  apply andb_true_iff in H; destruct H as [H H2].
  apply andb_true_iff in H; destruct H as [H0 H1].
  apply eqF_true in H0, H1, H2, H3, H4. subst. reflexivity.
Qed.

Lemma eqP_refl : forall p, eqP p p = true.
Proof. intros [a b c d e]; unfold eqP; simpl. rewrite !eqF_refl. reflexivity. Qed.

Definition ap (p : Perm5) (i : Pt5) : Pt5 :=
  match i with f0 => p0 p | f1 => p1 p | f2 => p2 p | f3 => p3 p | f4 => p4 p end.

(* (p ∘ q)(i) = p (q i) *)
Definition cmp (p q : Perm5) : Perm5 :=
  mkP (ap p (p0 q)) (ap p (p1 q)) (ap p (p2 q)) (ap p (p3 q)) (ap p (p4 q)).

Definition idP : Perm5 := mkP f0 f1 f2 f3 f4.

Definition pre (p : Perm5) (j : Pt5) : Pt5 :=
  if eqF (p0 p) j then f0 else if eqF (p1 p) j then f1 else
  if eqF (p2 p) j then f2 else if eqF (p3 p) j then f3 else f4.

Definition invP (p : Perm5) : Perm5 :=
  mkP (pre p f0) (pre p f1) (pre p f2) (pre p f3) (pre p f4).

Definition commP (a b : Perm5) : Perm5 := cmp (cmp a b) (cmp (invP a) (invP b)).

Lemma ap_cmp : forall p q i, ap (cmp p q) i = ap p (ap q i).
Proof. intros p q i; destruct i; reflexivity. Qed.

Lemma ap_id : forall i, ap idP i = i.
Proof. destruct i; reflexivity. Qed.

Lemma cmp_assoc : forall p q r, cmp p (cmp q r) = cmp (cmp p q) r.
Proof.
  intros p q [a b c d e]. unfold cmp at 1 2 3. simpl.
  rewrite !ap_cmp. reflexivity.
Qed.

Lemma cmp_id_l : forall p, cmp idP p = p.
Proof. intros [a b c d e]. unfold cmp; simpl. rewrite !ap_id. reflexivity. Qed.

Lemma cmp_id_r : forall p, cmp p idP = p.
Proof. intros [a b c d e]. reflexivity. Qed.

(* перестановка: образы попарно различны *)
Definition isperm (p : Perm5) : bool :=
  negb (eqF (p0 p) (p1 p)) && negb (eqF (p0 p) (p2 p)) && negb (eqF (p0 p) (p3 p))
  && negb (eqF (p0 p) (p4 p)) && negb (eqF (p1 p) (p2 p)) && negb (eqF (p1 p) (p3 p))
  && negb (eqF (p1 p) (p4 p)) && negb (eqF (p2 p) (p3 p)) && negb (eqF (p2 p) (p4 p))
  && negb (eqF (p3 p) (p4 p)).

(* чётность: чётное число инверсий *)
Definition nF (a : Pt5) : nat :=
  match a with f0 => 0 | f1 => 1 | f2 => 2 | f3 => 3 | f4 => 4 end.
Definition gtF (a b : Pt5) : bool := Nat.ltb (nF b) (nF a).
Definition oddp (p : Perm5) : bool :=
  xorb (gtF (p0 p) (p1 p)) (xorb (gtF (p0 p) (p2 p)) (xorb (gtF (p0 p) (p3 p))
  (xorb (gtF (p0 p) (p4 p)) (xorb (gtF (p1 p) (p2 p)) (xorb (gtF (p1 p) (p3 p))
  (xorb (gtF (p1 p) (p4 p)) (xorb (gtF (p2 p) (p3 p)) (xorb (gtF (p2 p) (p4 p))
  (gtF (p3 p) (p4 p)))))))))).
Definition evenperm (p : Perm5) : bool := isperm p && negb (oddp p).

Definition allF : list Pt5 := [f0; f1; f2; f3; f4].
Definition allP : list Perm5 :=
  flat_map (fun a => flat_map (fun b => flat_map (fun c => flat_map (fun d =>
    map (fun e => mkP a b c d e) allF) allF) allF) allF) allF.

Lemma In_allF : forall a, In a allF.
Proof. destruct a; simpl; auto 10. Qed.

Lemma In_allP : forall p, In p allP.
Proof.
  intros [a b c d e]. unfold allP.
  apply in_flat_map; exists a; split; [ apply In_allF | ].
  apply in_flat_map; exists b; split; [ apply In_allF | ].
  apply in_flat_map; exists c; split; [ apply In_allF | ].
  apply in_flat_map; exists d; split; [ apply In_allF | ].
  apply in_map_iff. exists e. split; [ reflexivity | apply In_allF ].
Qed.

(* список без повторений — булева проверка и её смысл *)
Fixpoint nodup_b (l : list Perm5) : bool :=
  match l with
  | [] => true
  | x :: r => negb (existsb (eqP x) r) && nodup_b r
  end.

Lemma nodup_b_NoDup : forall l, nodup_b l = true -> NoDup l.
Proof.
  induction l as [ | x r IH ]; intro H; [ constructor | ].
  simpl in H. apply andb_true_iff in H. destruct H as [H1 H2].
  constructor; [ | apply IH; exact H2 ].
  intro Hin. apply negb_true_iff in H1.
  assert (E : existsb (eqP x) r = true).
  { apply existsb_exists. exists x. split; [ exact Hin | apply eqP_refl ]. }
  rewrite E in H1. discriminate H1.
Qed.

(* ---- группа перестановок, заданная булевым признаком ---- *)
Section PermGroup.
Variable ok : Perm5 -> bool.
Definition okl : list Perm5 := filter ok allP.

Lemma ok_in : forall p, ok p = true -> In p okl.
Proof. intros p H. apply filter_In. split; [ apply In_allP | exact H ]. Qed.

Lemma in_ok : forall p, In p okl -> ok p = true.
Proof. intros p H. apply filter_In in H. exact (proj2 H). Qed.

Hypothesis Hid : ok idP = true.
Hypothesis Hcl : forallb (fun p => forallb (fun q => ok (cmp p q)) okl) okl = true.
Hypothesis Hinv : forallb (fun p => ok (invP p) && eqP (cmp (invP p) p) idP
                                    && eqP (cmp p (invP p)) idP) okl = true.

Lemma ok_cmp : forall p q, ok p = true -> ok q = true -> ok (cmp p q) = true.
Proof.
  intros p q Hp Hq.
  pose proof (proj1 (forallb_forall _ _) Hcl p (ok_in p Hp)) as H1.
  exact (proj1 (forallb_forall _ _) H1 q (ok_in q Hq)).
Qed.

Lemma inv_facts : forall p, ok p = true ->
  ok (invP p) = true /\ cmp (invP p) p = idP /\ cmp p (invP p) = idP.
Proof.
  intros p Hp.
  pose proof (proj1 (forallb_forall _ _) Hinv p (ok_in p Hp)) as H.
  apply andb_true_iff in H; destruct H as [H H3].
  apply andb_true_iff in H; destruct H as [H1 H2].
  split; [ exact H1 | split; apply eqP_true; assumption ].
Qed.

Definition PermT : Set := { p : Perm5 | ok p = true }.

Lemma PermT_ext : forall x y : PermT, proj1_sig x = proj1_sig y -> x = y.
Proof.
  intros [p hp] [q hq]; simpl; intro E. subst q. f_equal.
  apply UIP_dec. apply bool_dec.
Qed.

Definition Top (x y : PermT) : PermT :=
  exist _ (cmp (proj1_sig x) (proj1_sig y)) (ok_cmp _ _ (proj2_sig x) (proj2_sig y)).
Definition Tid : PermT := exist _ idP Hid.
Definition Tinv (x : PermT) : PermT :=
  exist _ (invP (proj1_sig x)) (proj1 (inv_facts _ (proj2_sig x))).

Definition PG : GroupStr.
Proof.
  refine {| gT := PermT; gop := Top; gid := Tid; ginv := Tinv |}.
  - intros a b c. apply PermT_ext. simpl. apply cmp_assoc.
  - intros a. apply PermT_ext. simpl. apply cmp_id_l.
  - intros a. apply PermT_ext. simpl. apply cmp_id_r.
  - intros a. apply PermT_ext. simpl. exact (proj1 (proj2 (inv_facts _ (proj2_sig a)))).
  - intros a. apply PermT_ext. simpl. exact (proj2 (proj2 (inv_facts _ (proj2_sig a)))).
Defined.

End PermGroup.

(* ===================================================================== *)
(*  4. S5 и A5 как группы                                                  *)
(* ===================================================================== *)

Lemma S5_cl :
  forallb (fun p => forallb (fun q => isperm (cmp p q)) (okl isperm)) (okl isperm) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma S5_inv : forallb (fun p => isperm (invP p) && eqP (cmp (invP p) p) idP
                                 && eqP (cmp p (invP p)) idP) (okl isperm) = true.
Proof. vm_compute. reflexivity. Qed.

Definition S5 : GroupStr := PG isperm eq_refl S5_cl S5_inv.

Lemma A5_cl :
  forallb (fun p => forallb (fun q => evenperm (cmp p q)) (okl evenperm)) (okl evenperm) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma A5_inv : forallb (fun p => evenperm (invP p) && eqP (cmp (invP p) p) idP
                                 && eqP (cmp p (invP p)) idP) (okl evenperm) = true.
Proof. vm_compute. reflexivity. Qed.

Definition A5 : GroupStr := PG evenperm eq_refl A5_cl A5_inv.

(* ★ в S5 ровно 120 элементов: список всех перестановок полон, без повторений,
     длины 120 *)
Theorem S5_has_120_elements :
  (forall x : gT S5, In (proj1_sig x) (okl isperm))
  /\ NoDup (okl isperm) /\ length (okl isperm) = 120.
Proof.
  split; [ intro x; apply ok_in; exact (proj2_sig x) | ].
  split; [ apply nodup_b_NoDup; vm_compute; reflexivity | vm_compute; reflexivity ].
Qed.

(* ★ в A5 ровно 60 элементов *)
Theorem A5_has_60_elements :
  (forall x : gT A5, In (proj1_sig x) (okl evenperm))
  /\ NoDup (okl evenperm) /\ length (okl evenperm) = 60.
Proof.
  split; [ intro x; apply ok_in; exact (proj2_sig x) | ].
  split; [ apply nodup_b_NoDup; vm_compute; reflexivity | vm_compute; reflexivity ].
Qed.

(* всякая чётная перестановка есть коммутатор двух чётных *)
Lemma A5_all_commutators :
  forallb (fun x => existsb (fun a => existsb (fun b => eqP (commP a b) x) (okl evenperm))
                            (okl evenperm)) (okl evenperm) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma even_is_commutator : forall x, evenperm x = true ->
  exists a b, evenperm a = true /\ evenperm b = true /\ commP a b = x.
Proof.
  intros x Hx.
  pose proof (proj1 (forallb_forall _ _) A5_all_commutators x (ok_in evenperm x Hx)) as H.
  apply existsb_exists in H. destruct H as [a [Ha H]].
  apply existsb_exists in H. destruct H as [b [Hb H]].
  exists a, b.
  split; [ exact (in_ok _ _ Ha) | split; [ exact (in_ok _ _ Hb) | apply eqP_true; exact H ] ].
Qed.

(* ★ A5 совершенна: она совпадает со своей производной подгруппой *)
Theorem A5_perfect : Perfect A5.
Proof.
  split; [ | split ].
  - intros x Hx; exact Hx.
  - intros a b _ _. exact I.
  - intros K HK x _.
    destruct (even_is_commutator (proj1_sig x) (proj2_sig x)) as [a [b [Ha [Hb E]]]].
    assert (Ex : comm A5 (exist _ a Ha) (exist _ b Hb) = x).
    { apply (PermT_ext evenperm). simpl. exact E. }
    rewrite <- Ex. apply HK; exact I.
Qed.

Definition c012 : Perm5 := mkP f1 f2 f0 f3 f4.   (* цикл (0 1 2) *)
Definition c013 : Perm5 := mkP f1 f3 f2 f0 f4.   (* цикл (0 1 3) *)
Definition t01  : Perm5 := mkP f1 f0 f2 f3 f4.   (* транспозиция (0 1) *)

Definition mkA (p : Perm5) (h : evenperm p = true) : gT A5 :=
  exist (fun q => evenperm q = true) p h.
Definition mkS (p : Perm5) (h : isperm p = true) : gT S5 :=
  exist (fun q => isperm q = true) p h.

Theorem A5_nonabelian : NonAbelianFull A5.
Proof.
  exists (mkA c012 eq_refl), (mkA c013 eq_refl).
  intro H. apply (f_equal (@proj1_sig _ _)) in H. vm_compute in H. discriminate.
Qed.

(* ★ A5 не разрешима: посылки движка выполнены на предъявленной группе *)
Theorem A5_not_solvable : ~ Solvable A5.
Proof.
  apply (perfect_nonabelian_not_solvable_nodec A5).
  - exact A5_perfect.
  - exact A5_nonabelian.
Qed.

(* ---- A5 внутри S5 ---- *)

Lemma evenperm_isperm : forall p, evenperm p = true -> isperm p = true.
Proof. intros p H. unfold evenperm in H. apply andb_true_iff in H. exact (proj1 H). Qed.

Definition A5sub : SubGrp S5.
Proof.
  refine {| mem := fun x : gT S5 => evenperm (proj1_sig x) = true |}.
  - reflexivity.
  - intros a b Ha Hb. simpl. apply (ok_cmp evenperm A5_cl); assumption.
  - intros a Ha. simpl. exact (proj1 (inv_facts evenperm A5_inv _ Ha)).
Defined.

(* коммутатор любых двух перестановок чётен *)
Lemma S5_comm_even :
  forallb (fun a => forallb (fun b => evenperm (commP a b)) (okl isperm)) (okl isperm) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma lift_comm : forall K : SubGrp S5, forall x : gT S5,
  mem S5 A5sub x ->
  (forall a b : gT S5, mem S5 A5sub a -> mem S5 A5sub b -> mem S5 K (comm S5 a b)) ->
  mem S5 K x.
Proof.
  intros K x Hx HK.
  destruct (even_is_commutator (proj1_sig x) Hx) as [a [b [Ha [Hb E]]]].
  assert (Ex : comm S5 (exist _ a (evenperm_isperm a Ha)) (exist _ b (evenperm_isperm b Hb)) = x).
  { apply (PermT_ext isperm). simpl. exact E. }
  rewrite <- Ex. apply HK; simpl; assumption.
Qed.

(* A5 как подгруппа S5 совпадает со своей производной *)
Theorem A5sub_perfect : IsDerived S5 A5sub A5sub.
Proof.
  split; [ | split ].
  - intros x Hx; exact Hx.
  - intros a b Ha Hb. apply comm_closed; assumption.
  - intros K HK x Hx. apply (lift_comm K x Hx). exact HK.
Qed.

(* ★ производная подгруппа S5 есть A5 *)
Theorem S5_derived_is_A5 : IsDerived S5 (fullS S5) A5sub.
Proof.
  split; [ | split ].
  - intros x _. exact I.
  - intros a b _ _.
    pose proof (proj1 (forallb_forall _ _) S5_comm_even (proj1_sig a)
                      (ok_in isperm _ (proj2_sig a))) as H1.
    exact (proj1 (forallb_forall _ _) H1 (proj1_sig b) (ok_in isperm _ (proj2_sig b))).
  - intros K HK x Hx. apply (lift_comm K x Hx).
    intros a b _ _. apply HK; exact I.
Qed.

Lemma A5sub_nontrivial : exists x, mem S5 A5sub x /\ x <> gid S5.
Proof.
  exists (mkS c012 eq_refl). split.
  - reflexivity.
  - intro H. apply (f_equal (@proj1_sig _ _)) in H. vm_compute in H. discriminate.
Qed.

(* ★ S5 не разрешима: её производный ряд останавливается на A5 *)
Theorem S5_not_solvable : ~ Solvable S5.
Proof.
  apply (derived_perfect_not_solvable S5 (fullS S5) A5sub).
  - exact S5_derived_is_A5.
  - exact A5sub_perfect.
  - exact A5sub_nontrivial.
Qed.

(* S5 не совершенна: транспозиция в производную подгруппу не входит *)
Theorem S5_not_perfect : ~ Perfect S5.
Proof.
  intro Hp.
  pose proof (derived_unique S5 (fullS S5) (fullS S5) A5sub Hp S5_derived_is_A5) as Heq.
  pose proof (proj1 (Heq (mkS t01 eq_refl)) I) as H.
  vm_compute in H. discriminate.
Qed.

(* ===================================================================== *)
(*  5. Свод                                                               *)
(* ===================================================================== *)

Theorem quintic_group_engine :
  (* движок без лишней посылки *)
  (forall G : GroupStr, Perfect G -> NonAbelianFull G -> ~ Solvable G)
  (* его посылки выполнены на A5 *)
  /\ Perfect A5 /\ NonAbelianFull A5 /\ ~ Solvable A5
  (* спуск S5: производная подгруппа — A5, дальше спуск не идёт *)
  /\ IsDerived S5 (fullS S5) A5sub /\ IsDerived S5 A5sub A5sub
  /\ ~ Solvable S5 /\ ~ Perfect S5
  (* порядки *)
  /\ length (okl isperm) = 120 /\ length (okl evenperm) = 60.
Proof.
  split; [ exact perfect_nonabelian_not_solvable_nodec | ].
  split; [ exact A5_perfect | ].
  split; [ exact A5_nonabelian | ].
  split; [ exact A5_not_solvable | ].
  split; [ exact S5_derived_is_A5 | ].
  split; [ exact A5sub_perfect | ].
  split; [ exact S5_not_solvable | ].
  split; [ exact S5_not_perfect | ].
  split; [ exact (proj2 (proj2 S5_has_120_elements))
         | exact (proj2 (proj2 A5_has_60_elements)) ].
Qed.
