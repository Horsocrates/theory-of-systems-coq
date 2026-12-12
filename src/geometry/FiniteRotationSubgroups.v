(** * FiniteRotationSubgroups.v — Finite subgroups of the rotation groups over Q:
      the quaternion group and the 24 Hurwitz units; their images — the Klein
      four-group and the rotations of the tetrahedron; the 24 rotations of the
      cube, which the rational unit quaternions do NOT cover
      (Part XII, chapters 3 and 6: "finite subgroups")

    Elements: a finite list of rational unit quaternions; a finite list of
              rational rotation matrices.
    Roles:    a list closed under the product and the inverse = role-finite
              subgroup; the map q -> Rq q = role-passage from the quaternion
              to the rotation; the pair {q, -q} = role-fibre over a rotation.
    Rules:    a subgroup contains the identity, the product of any two of its
              elements and the inverse of each; the inverse of a unit
              quaternion is its conjugate, the inverse of a rotation matrix is
              its transpose.

    ============ E/R/R разбор ============
      Rules (L5): подгруппа содержит единицу, произведение любых двух своих
                  элементов и обратный к каждому; обратный единичного
                  кватерниона — сопряжённый, обратный поворота —
                  транспонированная матрица.
      Roles (L4): замкнутый список — роль-конечная подгруппа; отображение
                  q ↦ Rq q — роль-переход от кватерниона к повороту; пара
                  {q, −q} — роль-слой над одним поворотом.
      Elements  : конечные списки рациональных кватернионов и рациональных
                  матриц (L1 + P4); замкнутость проверяется счётом.
    ДИАГНОСТИКА P4: слова «конечные подгруппы» в прежних файлах опирались на
    отдельные элементы порядка 3. Здесь подгруппа — сам конечный список, и
    замкнутость проверена на всех парах его элементов. Граница Q видна на
    самих группах: 24 поворота куба лежат в SO(3,Q) (это целочисленные
    матрицы), но рациональные единичные кватернионы накрывают только 12 из
    них — повороты тетраэдра; четверть оборота потребовала бы корня из двух.
    Поворотов порядка 5 над Q нет, поэтому группы икосаэдра над Q нет.

    PROVED (all closed under the global context):
      - the quaternion group Q8 and the 24 Hurwitz units are finite subgroups
        of the unit quaternions; the 24 are pairwise distinct
        ([Q8_is_a_finite_subgroup], [Hurwitz24_is_a_finite_subgroup],
        [Hurwitz24_distinct]);
      - ★ the image under q -> Rq q of ANY finite subgroup of unit quaternions
        is a finite subgroup of SO(3,Q) ([image_of_unit_subgroup]);
      - the cyclic group of order 3, the Klein four-group (the image of Q8)
        and the 12 rotations of the tetrahedron (the image of the Hurwitz
        units) are finite subgroups with pairwise distinct elements
        ([cyc3_is_a_rotation_subgroup], [klein4_is_a_rotation_subgroup],
        [tetra12_is_a_rotation_subgroup]); every rotation of the tetrahedron
        comes from exactly two of the 24 units ([Hurwitz24_covers_tetra12_twice]);
      - ★ the 24 rotations of the cube are a finite subgroup of SO(3,Q)
        ([cube24_is_a_rotation_subgroup]); it contains the 12 rotations of the
        tetrahedron and the quarter turn ([tetra12_inside_cube24],
        [cube24_contains_quarter_turn]); the rational unit quaternions do not
        cover it ([cube24_not_covered]);
      - no finite subgroup of SO(3,Q) contains an element of order 5
        ([no_order_5_in_rotation_subgroup]).

    NOT claimed: the classification of the finite subgroups of SO(3,Q) or of
    the rational unit quaternions; that the listed groups are the rotation
    groups of geometric solids with given vertices (the names are the
    classical ones); that every element of a finite subgroup has order 1, 2,
    3, 4 or 6 (this needs the finiteness argument and is left to the horizon).

    STATUS: 21 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith ZArith Lia Lqa List Bool.
Import ListNotations.
From ToS Require Import geometry.QuaternionRotation.
From ToS Require Import geometry.RationalSO3.
From ToS Require Import algebra.NormTowerUnits.
From ToS Require Import geometry.RotationGroupsOverQ.
Open Scope Q_scope.

(* ===================================================================== *)
(*  1. Конечные подгруппы единичных кватернионов                           *)
(* ===================================================================== *)

Definition Heqb (a b : H) : bool :=
  Qeq_bool (hw a) (hw b) && Qeq_bool (hx a) (hx b) &&
  Qeq_bool (hy a) (hy b) && Qeq_bool (hz a) (hz b).

Lemma Heqb_sound : forall a b, Heqb a b = true -> Heq a b.
Proof.
  intros a b Hb. unfold Heqb in Hb.
  apply andb_prop in Hb. destruct Hb as [Hb H4].
  apply andb_prop in Hb. destruct Hb as [Hb H3].
  apply andb_prop in Hb. destruct Hb as [H1 H2].
  unfold Heq. repeat split; apply Qeq_bool_iff; assumption.
Qed.

(* a finite set of quaternions: contains 1, consists of units, is closed under
   the product and under the conjugation (the inverse of a unit) *)
Definition finite_unit_subgroup (l : list H) : Prop :=
  In Hone l /\
  (forall a, In a l -> Hnorm2 a == 1) /\
  (forall a b, In a l -> In b l -> exists c, In c l /\ Heq (Hmul a b) c) /\
  (forall a, In a l -> exists c, In c l /\ Heq (Hconj a) c).

Definition h_closedb (l : list H) : bool :=
  forallb (fun a => forallb (fun b => existsb (Heqb (Hmul a b)) l) l) l.
Definition h_conjb (l : list H) : bool :=
  forallb (fun a => existsb (Heqb (Hconj a)) l) l.
Definition h_unitsb (l : list H) : bool :=
  forallb (fun a => Qeq_bool (Hnorm2 a) 1) l.

Lemma finite_unit_subgroup_check : forall l,
  In Hone l -> h_unitsb l = true -> h_closedb l = true -> h_conjb l = true ->
  finite_unit_subgroup l.
Proof.
  intros l H1 Hu Hc Hj. split; [ exact H1 | ]. split; [ | split ].
  - intros a Ha. unfold h_unitsb in Hu. rewrite forallb_forall in Hu.
    apply Qeq_bool_iff. apply Hu. exact Ha.
  - intros a b Ha Hb. unfold h_closedb in Hc. rewrite forallb_forall in Hc.
    specialize (Hc a Ha). rewrite forallb_forall in Hc. specialize (Hc b Hb).
    apply existsb_exists in Hc. destruct Hc as [c [Hin Hcc]].
    exists c. split; [ exact Hin | apply Heqb_sound; exact Hcc ].
  - intros a Ha. unfold h_conjb in Hj. rewrite forallb_forall in Hj.
    specialize (Hj a Ha). apply existsb_exists in Hj. destruct Hj as [c [Hin Hcc]].
    exists c. split; [ exact Hin | apply Heqb_sound; exact Hcc ].
Qed.

Fixpoint h_distinctb (l : list H) : bool :=
  match l with
  | [] => true
  | a :: t => negb (existsb (Heqb a) t) && h_distinctb t
  end.

(* the quaternion group Q8 = {1, -1, i, -i, j, -j, k, -k} *)
Definition Q8 : list H :=
  [ Hone; Hneg Hone; qi; Hneg qi; qj; Hneg qj; qk; Hneg qk ].

Theorem Q8_is_a_finite_subgroup :
  finite_unit_subgroup Q8 /\ length Q8 = 8%nat /\ h_distinctb Q8 = true.
Proof.
  split; [ | split; [ reflexivity | vm_compute; reflexivity ] ].
  apply finite_unit_subgroup_check; [ left; reflexivity | | | ]; vm_compute; reflexivity.
Qed.

(* the 24 Hurwitz units: Q8 and the sixteen (±1/2, ±1/2, ±1/2, ±1/2) *)
Definition hurwitz_signs : list Q := [ 1 # 2; - (1 # 2) ].
Definition hurwitz_halves : list H :=
  flat_map (fun w => flat_map (fun x => flat_map (fun y =>
    map (fun z => mkH w x y z) hurwitz_signs) hurwitz_signs) hurwitz_signs) hurwitz_signs.
Definition Hurwitz24 : list H := Q8 ++ hurwitz_halves.

Theorem Hurwitz24_is_a_finite_subgroup :
  finite_unit_subgroup Hurwitz24 /\ length Hurwitz24 = 24%nat /\ In qhalf Hurwitz24.
Proof.
  split; [ | split ].
  - apply finite_unit_subgroup_check; [ left; reflexivity | | | ]; vm_compute; reflexivity.
  - reflexivity.
  - unfold Hurwitz24, Q8, hurwitz_halves, hurwitz_signs, qhalf. simpl.
    do 8 right. left. reflexivity.
Qed.

Theorem Hurwitz24_distinct : h_distinctb Hurwitz24 = true.
Proof. vm_compute. reflexivity. Qed.

(* ===================================================================== *)
(*  2. Конечные подгруппы поворотов; образ подгруппы кватернионов          *)
(* ===================================================================== *)

Definition Meqb (A B : M3) : bool :=
  Qeq_bool (a11 A) (a11 B) && Qeq_bool (a12 A) (a12 B) && Qeq_bool (a13 A) (a13 B) &&
  Qeq_bool (a21 A) (a21 B) && Qeq_bool (a22 A) (a22 B) && Qeq_bool (a23 A) (a23 B) &&
  Qeq_bool (a31 A) (a31 B) && Qeq_bool (a32 A) (a32 B) && Qeq_bool (a33 A) (a33 B).

Lemma Meqb_sound : forall A B, Meqb A B = true -> Meq A B.
Proof.
  intros A B Hb. unfold Meqb in Hb.
  apply andb_prop in Hb. destruct Hb as [Hb E9].
  apply andb_prop in Hb. destruct Hb as [Hb E8].
  apply andb_prop in Hb. destruct Hb as [Hb E7].
  apply andb_prop in Hb. destruct Hb as [Hb E6].
  apply andb_prop in Hb. destruct Hb as [Hb E5].
  apply andb_prop in Hb. destruct Hb as [Hb E4].
  apply andb_prop in Hb. destruct Hb as [Hb E3].
  apply andb_prop in Hb. destruct Hb as [E1 E2].
  unfold Meq. repeat split; apply Qeq_bool_iff; assumption.
Qed.

Definition so3qb (A : M3) : bool :=
  Meqb (Mmul (Mtrans A) A) Mid && Qeq_bool (Mdet A) 1.

Lemma so3qb_sound : forall A, so3qb A = true -> SO3Q A.
Proof.
  intros A Hb. unfold so3qb in Hb. apply andb_prop in Hb. destruct Hb as [H1 H2].
  split; [ unfold orthogonal; apply Meqb_sound; exact H1 | apply Qeq_bool_iff; exact H2 ].
Qed.

(* a finite set of rotations: contains the identity, consists of elements of
   SO(3,Q), is closed under the product and under the transpose (the inverse) *)
Definition finite_rotation_subgroup (L : list M3) : Prop :=
  (exists E, In E L /\ Meq E Mid) /\
  (forall A, In A L -> SO3Q A) /\
  (forall A B, In A L -> In B L -> exists C, In C L /\ Meq (Mmul A B) C) /\
  (forall A, In A L -> exists C, In C L /\ Meq (Mtrans A) C).

Definition m_idb (L : list M3) : bool := existsb (fun E => Meqb E Mid) L.
Definition m_so3b (L : list M3) : bool := forallb so3qb L.
Definition m_closedb (L : list M3) : bool :=
  forallb (fun A => forallb (fun B => existsb (Meqb (Mmul A B)) L) L) L.
Definition m_invb (L : list M3) : bool :=
  forallb (fun A => existsb (Meqb (Mtrans A)) L) L.

Lemma finite_rotation_subgroup_check : forall L,
  m_idb L = true -> m_so3b L = true -> m_closedb L = true -> m_invb L = true ->
  finite_rotation_subgroup L.
Proof.
  intros L Hi Hs Hc Hv. split; [ | split; [ | split ] ].
  - unfold m_idb in Hi. apply existsb_exists in Hi. destruct Hi as [E [Hin HE]].
    exists E. split; [ exact Hin | apply Meqb_sound; exact HE ].
  - intros A HA. unfold m_so3b in Hs. rewrite forallb_forall in Hs.
    apply so3qb_sound. apply Hs. exact HA.
  - intros A B HA HB. unfold m_closedb in Hc. rewrite forallb_forall in Hc.
    specialize (Hc A HA). rewrite forallb_forall in Hc. specialize (Hc B HB).
    apply existsb_exists in Hc. destruct Hc as [C [Hin HC]].
    exists C. split; [ exact Hin | apply Meqb_sound; exact HC ].
  - intros A HA. unfold m_invb in Hv. rewrite forallb_forall in Hv.
    specialize (Hv A HA). apply existsb_exists in Hv. destruct Hv as [C [Hin HC]].
    exists C. split; [ exact Hin | apply Meqb_sound; exact HC ].
Qed.

(* ★ the image of a finite subgroup of unit quaternions under q -> Rq q is a
   finite subgroup of SO(3,Q) *)
Theorem image_of_unit_subgroup : forall l : list H,
  finite_unit_subgroup l -> finite_rotation_subgroup (map Rq l).
Proof.
  intros l (H1 & Hu & Hc & Hj). split; [ | split; [ | split ] ].
  - exists (Rq Hone). split; [ apply in_map; exact H1 | exact Rq_one ].
  - intros A HA. apply in_map_iff in HA. destruct HA as [a [E Ha]]. subst A.
    apply Rq_SO3Q. unfold Hunit. exact (Hu a Ha).
  - intros A B HA HB. apply in_map_iff in HA. destruct HA as [a [E Ha]]. subst A.
    apply in_map_iff in HB. destruct HB as [b [E Hb]]. subst B.
    destruct (Hc a b Ha Hb) as [c [Hin Hcc]].
    exists (Rq c). split; [ apply in_map; exact Hin | ].
    apply (Meq_trans _ (Rq (Hmul a b)));
      [ apply Meq_sym; apply Rq_mul | apply Rq_compat; exact Hcc ].
  - intros A HA. apply in_map_iff in HA. destruct HA as [a [E Ha]]. subst A.
    destruct (Hj a Ha) as [c [Hin Hcc]].
    exists (Rq c). split; [ apply in_map; exact Hin | ].
    apply (Meq_trans _ (Rq (Hconj a)));
      [ apply Meq_sym; apply Rq_conj | apply Rq_compat; exact Hcc ].
Qed.

(* the list without repetitions (up to Meq) *)
Fixpoint m_dedup (L : list M3) : list M3 :=
  match L with
  | [] => []
  | A :: T => if existsb (Meqb A) T then m_dedup T else A :: m_dedup T
  end.

Fixpoint m_distinctb (L : list M3) : bool :=
  match L with
  | [] => true
  | A :: T => negb (existsb (Meqb A) T) && m_distinctb T
  end.

(* ===================================================================== *)
(*  3. Примеры: порядки 3, 4, 12                                            *)
(* ===================================================================== *)

(* the cyclic group of order 3: {I, cyc, cyc^2} *)
Definition cyc3 : list M3 := [ Mid; cyc; Mmul cyc cyc ].

Theorem cyc3_is_a_rotation_subgroup :
  finite_rotation_subgroup cyc3 /\ length cyc3 = 3%nat /\ m_distinctb cyc3 = true.
Proof.
  split; [ apply finite_rotation_subgroup_check; vm_compute; reflexivity | ].
  split; [ reflexivity | vm_compute; reflexivity ].
Qed.

(* the Klein four-group: the image of Q8 (the three half-turns about the axes) *)
Definition klein4 : list M3 := m_dedup (map Rq Q8).

Theorem klein4_is_a_rotation_subgroup :
  finite_rotation_subgroup klein4 /\ length klein4 = 4%nat /\ m_distinctb klein4 = true.
Proof.
  split; [ apply finite_rotation_subgroup_check; vm_compute; reflexivity | ].
  split; vm_compute; reflexivity.
Qed.

(* the 12 rotations of the tetrahedron: the image of the 24 Hurwitz units *)
Definition tetra12 : list M3 := m_dedup (map Rq Hurwitz24).

Theorem tetra12_is_a_rotation_subgroup :
  finite_rotation_subgroup tetra12 /\ length tetra12 = 12%nat /\ m_distinctb tetra12 = true.
Proof.
  split; [ apply finite_rotation_subgroup_check; vm_compute; reflexivity | ].
  split; vm_compute; reflexivity.
Qed.

(* the same subgroup with repetitions, by the general theorem *)
Corollary Hurwitz24_image_is_a_rotation_subgroup :
  finite_rotation_subgroup (map Rq Hurwitz24).
Proof. apply image_of_unit_subgroup. exact (proj1 Hurwitz24_is_a_finite_subgroup). Qed.

(* ★ two to one, on the group itself: every rotation of the tetrahedron comes
   from exactly two of the 24 units *)
Theorem Hurwitz24_covers_tetra12_twice :
  forallb (fun A => Nat.eqb (length (filter (fun q => Meqb (Rq q) A) Hurwitz24)) 2) tetra12
  = true.
Proof. vm_compute. reflexivity. Qed.

(* ===================================================================== *)
(*  4. 24 поворота куба: подгруппа SO(3,Q), не накрытая кватернионами        *)
(* ===================================================================== *)

(* the six permutation patterns with signs s1, s2, s3 in the rows *)
Definition perm_mats (s1 s2 s3 : Q) : list M3 :=
  [ mkM3 s1 0 0  0 s2 0  0 0 s3;
    mkM3 s1 0 0  0 0 s2  0 s3 0;
    mkM3 0 s1 0  s2 0 0  0 0 s3;
    mkM3 0 s1 0  0 0 s2  s3 0 0;
    mkM3 0 0 s1  s2 0 0  0 s3 0;
    mkM3 0 0 s1  0 s2 0  s3 0 0 ].

Definition cube_signs : list Q := [ 1; - (1) ].

(* the 48 signed permutation matrices *)
Definition signed_perms : list M3 :=
  flat_map (fun s1 => flat_map (fun s2 => flat_map (fun s3 => perm_mats s1 s2 s3)
    cube_signs) cube_signs) cube_signs.

(* those of determinant 1: the 24 rotations of the cube *)
Definition cube24 : list M3 := filter (fun A => Qeq_bool (Mdet A) 1) signed_perms.

Theorem cube24_is_a_rotation_subgroup :
  finite_rotation_subgroup cube24 /\ length cube24 = 24%nat /\ m_distinctb cube24 = true.
Proof.
  split; [ apply finite_rotation_subgroup_check; vm_compute; reflexivity | ].
  split; vm_compute; reflexivity.
Qed.

Lemma existsb_Meq : forall (A : M3) (L : list M3),
  existsb (Meqb A) L = true -> exists B, In B L /\ Meq A B.
Proof.
  intros A L H. apply existsb_exists in H. destruct H as [B [Hin HB]].
  exists B. split; [ exact Hin | apply Meqb_sound; exact HB ].
Qed.

(* it contains the quarter turn about the z axis ... *)
Theorem cube24_contains_quarter_turn : exists B, In B cube24 /\ Meq (rot_z 0 1) B.
Proof. apply existsb_Meq. vm_compute. reflexivity. Qed.

(* ... and the 12 rotations of the tetrahedron *)
Theorem tetra12_inside_cube24 : forall A, In A tetra12 -> exists B, In B cube24 /\ Meq A B.
Proof.
  assert (H : forallb (fun A => existsb (Meqb A) cube24) tetra12 = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in H. intros A HA. apply existsb_Meq. apply H. exact HA.
Qed.

(* ★ the rational unit quaternions do not cover the rotations of the cube *)
Theorem cube24_not_covered :
  ~ (forall B, In B cube24 -> exists q : H, Hunit q /\ Meq (Rq q) B).
Proof.
  intro Hall. destruct cube24_contains_quarter_turn as [B [Hin HB]].
  destruct (Hall B Hin) as [q [Hq HR]].
  apply quarter_turn_not_covered. exists q. split; [ exact Hq | ].
  apply (Meq_trans _ B); [ exact HR | apply Meq_sym; exact HB ].
Qed.

(* ===================================================================== *)
(*  5. Порядка 5 нет                                                        *)
(* ===================================================================== *)

(* no finite subgroup of SO(3,Q) contains an element of order 5: there is no
   rational rotation of order 5 at all *)
Theorem no_order_5_in_rotation_subgroup : forall L : list M3,
  finite_rotation_subgroup L -> forall A, In A L -> ~ Morder A 5.
Proof.
  intros L (_ & Hs & _) A HA Ho. apply SO3Q_no_order_5. exists A.
  split; [ apply Hs; exact HA | exact Ho ].
Qed.

(* ★ finite subgroups of the rotations over Q: orders 3, 4, 12 and 24 *)
Theorem finite_rotation_subgroups_over_Q :
  (finite_rotation_subgroup cyc3 /\ length cyc3 = 3%nat) /\
  (finite_rotation_subgroup klein4 /\ length klein4 = 4%nat) /\
  (finite_rotation_subgroup tetra12 /\ length tetra12 = 12%nat) /\
  (finite_rotation_subgroup cube24 /\ length cube24 = 24%nat).
Proof.
  split; [ split; [ exact (proj1 cyc3_is_a_rotation_subgroup)
                  | exact (proj1 (proj2 cyc3_is_a_rotation_subgroup)) ] | ].
  split; [ split; [ exact (proj1 klein4_is_a_rotation_subgroup)
                  | exact (proj1 (proj2 klein4_is_a_rotation_subgroup)) ] | ].
  split; [ split; [ exact (proj1 tetra12_is_a_rotation_subgroup)
                  | exact (proj1 (proj2 tetra12_is_a_rotation_subgroup)) ]
         | split; [ exact (proj1 cube24_is_a_rotation_subgroup)
                  | exact (proj1 (proj2 cube24_is_a_rotation_subgroup)) ] ].
Qed.
