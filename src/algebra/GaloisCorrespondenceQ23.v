(** * GaloisCorrespondenceQ23.v — The Galois correspondence for Q[sqrt2, sqrt3] over Q
      as theorems: the group is V4, it has exactly five subgroups, the fixed sets
      are fields, the table reads in both directions, inclusion is reversed, and
      the intermediate fields are exactly five
      (Part XI, chapter 5: "the Galois group: a concrete correspondence")

    Elements: the records E = (c0, c1, c2, c3) of four rationals
              (algebra/GaloisQ23.v); the four maps id, sigma, tau, sigma tau as the
              four-element type V4; subsets of V4 as boolean functions.
    Roles:    V4 = role-group of symmetries; a subgroup = role-chosen symmetries;
              Fix S (what the chosen symmetries leave in place) = role-fixed
              field; Stab K (which symmetries leave K in place) = role-group of
              a field; a subalgebra K between Q and E = role-intermediate field.
    Rules:    a symmetry of E over Q is one of the four maps; more symmetries fix
              less; Stab (Fix S) = S for a subgroup S; a subalgebra between Q and
              E is determined by which of sqrt2, sqrt3, sqrt6 it contains.

    ============ E/R/R разбор ============
      Rules (L5): симметрия E над ℚ есть одно из четырёх отображений
                  (FieldQ23.galois_group_exactly_four); чем больше симметрий, тем
                  меньше неподвижных элементов; для подгруппы S группа
                  неподвижного множества возвращает S; промежуточная подалгебра
                  определена тем, какие из корней √2, √3, √6 в ней лежат.
      Roles (L4): V4 — роль-группа симметрий; подгруппа — роль-выбранные
                  симметрии; Fix S — роль-неподвижное поле; Stab K — роль-группа
                  поля; подалгебра между ℚ и E — роль-промежуточное поле.
      Elements  : четвёрки рациональных чисел; четыре отображения; шестнадцать
                  булевых подмножеств четырёхэлементного множества (L1 + P4).
    ДИАГНОСТИКА P4: решётка подгрупп предъявлена перебором конечного множества;
    «все промежуточные поля» не взяты завершённым множеством подмножеств E:
    теорема говорит о всякой подалгебре K и требует как посылку, чтобы о трёх
    элементах √2, √3, √6 было решено, лежат ли они в K (три вопроса, не
    бесконечно много). Без этой посылки понадобился бы закон исключённого
    третьего; здесь он не используется.

    PROVED (all closed under the global context):
      - V4 as a type with multiplication; the action is a homomorphism
        ([act_mul]), faithful ([act_faithful]); every map of E into itself
        preserving sums, products and Q is the action of exactly one element of
        V4 ([galois_group_is_V4]);
      - V4 has exactly five subgroups ([v4_subgroups_exactly_five]);
      - the fixed sets in coordinates ([Fix_H_id] ... [Fix_H_all]); every fixed
        set is a subalgebra closed under inverses — a subfield
        ([Fix_is_subfield]);
      - the table in the other direction: for a subgroup S the symmetries fixing
        every element of Fix S are exactly S ([Stab_Fix]);
      - inclusion is reversed, in both directions, for ALL pairs of subgroups
        ([galois_inclusion_reversing]); the map S |-> Fix S is injective
        ([galois_map_injective]); the six links are strict
        ([galois_links_strict]);
      - a subalgebra K between Q and E, for which it is decided whether sqrt2,
        sqrt3, sqrt6 lie in it, is the fixed set of exactly one of the five
        subgroups ([intermediate_classification]); hence it is a field and
        Fix (Stab K) = K ([intermediate_closed]);
      - summary: [galois_correspondence_Q23].

    NOT claimed: the fundamental theorem of Galois theory for an arbitrary
    extension; the classification of intermediate fields WITHOUT the premise
    that membership of the three roots is decided; normality of subgroups and
    quotient groups; that E is a Galois extension in a general sense (only this
    concrete field is treated).

    STATUS: 51 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Lqa Setoid Morphisms Bool.
From ToS Require Import stdlib.GroupTheory stdlib.RingField.
From ToS Require Import algebra.QuadraticExtension algebra.QuadraticFieldsQ.
From ToS Require Import algebra.GaloisQ23 algebra.GaloisDegreeQ23 algebra.IndependenceQ23.
From ToS Require Import algebra.FieldQ23.
From ToS Require Import analysis.Sqrt2Irrational analysis.Sqrt3Irrational.
Local Open Scope Q_scope.

Local Ltac split4 := split; [ | split; [ | split ] ].
(* равенство двух выражений в E по координатам *)
Local Ltac coords :=
  unfold Eeq, Eadd, Emul, Eneg, Eofq, r6, r2, r3; simpl; split4; ring.

(* ===================================================================== *)
(*  1. Группа V4 как тип; её действие на E                                 *)
(* ===================================================================== *)

Inductive V4 : Set := v_id | v_sig | v_tau | v_st.

Definition act (g : V4) : E -> E :=
  match g with v_id => a_id | v_sig => a_sig | v_tau => a_tau | v_st => a_st end.

Definition v4_mul (g h : V4) : V4 :=
  match g, h with
  | v_id, v_id => v_id | v_id, v_sig => v_sig | v_id, v_tau => v_tau | v_id, v_st => v_st
  | v_sig, v_id => v_sig | v_sig, v_sig => v_id | v_sig, v_tau => v_st | v_sig, v_st => v_tau
  | v_tau, v_id => v_tau | v_tau, v_sig => v_st | v_tau, v_tau => v_id | v_tau, v_st => v_sig
  | v_st, v_id => v_st | v_st, v_sig => v_tau | v_st, v_tau => v_sig | v_st, v_st => v_id
  end.

(* законы группы Клейна: ассоциативность, единица, всякий элемент обратен себе,
   коммутативность *)
Lemma v4_group_laws :
  (forall g h k : V4, v4_mul (v4_mul g h) k = v4_mul g (v4_mul h k)) /\
  (forall g : V4, v4_mul v_id g = g) /\ (forall g : V4, v4_mul g v_id = g) /\
  (forall g : V4, v4_mul g g = v_id) /\ (forall g h : V4, v4_mul g h = v4_mul h g).
Proof.
  split; [ intros [] [] []; reflexivity | ].
  split; [ intros []; reflexivity | ].
  split; [ intros []; reflexivity | ].
  split; [ intros []; reflexivity | intros [] []; reflexivity ].
Qed.

(* действие согласовано с умножением: (g h) u = g (h u) *)
Lemma act_mul : forall (g h : V4) (u : E), Eeq (act (v4_mul g h) u) (act g (act h u)).
Proof.
  intros g h [a b c k].
  destruct g, h; unfold Eeq, act, v4_mul, a_id, a_sig, a_tau, a_st; simpl; split4; ring.
Qed.

Lemma act_endo : forall g : V4, Q_alg_endo (act g).
Proof.
  destruct four_are_endo as [H1 [H2 [H3 H4]]]. intros []; simpl; assumption.
Qed.

(* действие точное: разные элементы V4 действуют по-разному *)
Lemma act_faithful : forall g h : V4, (forall u, Eeq (act g u) (act h u)) -> g = h.
Proof.
  intros g h H.
  pose proof (H r2) as H2. pose proof (H r3) as H3.
  destruct g, h; try reflexivity; exfalso;
    unfold Eeq, act, a_id, a_sig, a_tau, a_st, r2, r3 in H2, H3; simpl in H2, H3;
    destruct H2 as [_ [A _]]; destruct H3 as [_ [_ [B _]]]; lra.
Qed.

(* ★ группа симметрий E над ℚ есть V4: всякое отображение, сохраняющее
     сложение, умножение и ℚ, есть действие ровно одного элемента V4 *)
Theorem galois_group_is_V4 : forall f : E -> E, Q_alg_endo f ->
  exists g : V4, (forall u, Eeq (f u) (act g u))
                 /\ forall g' : V4, (forall u, Eeq (f u) (act g' u)) -> g' = g.
Proof.
  intros f Hf.
  destruct (galois_group_exactly_four f Hf) as [H | [H | [H | H]]];
    [ exists v_id | exists v_sig | exists v_tau | exists v_st ];
    (split; [ exact H
            | intros g' Hg'; apply act_faithful; intro u;
              transitivity (f u); [ symmetry; apply Hg' | apply H ] ]).
Qed.

(* ===================================================================== *)
(*  2. Подгруппы V4: их ровно пять                                         *)
(* ===================================================================== *)

(* подмножество V4 — булева функция; подгруппа содержит единицу и замкнута
   (обратный каждого элемента — он сам) *)
Definition is_subgroup (S : V4 -> bool) : Prop :=
  S v_id = true /\ forall g h : V4, S g = true -> S h = true -> S (v4_mul g h) = true.

Definition H_id  (g : V4) : bool := match g with v_id => true | _ => false end.
Definition H_sig (g : V4) : bool := match g with v_id | v_sig => true | _ => false end.
Definition H_tau (g : V4) : bool := match g with v_id | v_tau => true | _ => false end.
Definition H_st  (g : V4) : bool := match g with v_id | v_st => true | _ => false end.
Definition H_all (g : V4) : bool := true.

Definition same (S T : V4 -> bool) : Prop := forall g : V4, S g = T g.

Lemma five_are_subgroups :
  is_subgroup H_id /\ is_subgroup H_sig /\ is_subgroup H_tau /\ is_subgroup H_st
  /\ is_subgroup H_all.
Proof.
  unfold is_subgroup.
  split; [ | split; [ | split; [ | split ] ] ];
    (split; [ reflexivity | intros [] []; simpl; intros; (reflexivity || discriminate) ]).
Qed.

Lemma subgroup_same : forall S T : V4 -> bool, same S T -> is_subgroup T -> is_subgroup S.
Proof.
  intros S T HE [H1 H2]. split.
  - rewrite (HE v_id). exact H1.
  - intros g h Hg Hh. rewrite (HE (v4_mul g h)). apply H2.
    + rewrite <- (HE g). exact Hg.
    + rewrite <- (HE h). exact Hh.
Qed.

(* ★ подгрупп V4 ровно пять *)
Theorem v4_subgroups_exactly_five : forall S : V4 -> bool,
  is_subgroup S <->
  (same S H_id \/ same S H_sig \/ same S H_tau \/ same S H_st \/ same S H_all).
Proof.
  intro S. split.
  - intros [H1 H2].
    destruct (S v_sig) eqn:Es; destruct (S v_tau) eqn:Et; destruct (S v_st) eqn:Est.
    + right; right; right; right. intros []; simpl; assumption.
    + exfalso. pose proof (H2 v_sig v_tau Es Et) as X. simpl in X. rewrite Est in X. discriminate X.
    + exfalso. pose proof (H2 v_sig v_st Es Est) as X. simpl in X. rewrite Et in X. discriminate X.
    + right; left. intros []; simpl; assumption.
    + exfalso. pose proof (H2 v_tau v_st Et Est) as X. simpl in X. rewrite Es in X. discriminate X.
    + right; right; left. intros []; simpl; assumption.
    + right; right; right; left. intros []; simpl; assumption.
    + left. intros []; simpl; assumption.
  - destruct five_are_subgroups as [A [B [C [D F]]]].
    intros [X | [X | [X | [X | X]]]]; eapply subgroup_same; eassumption.
Qed.

(* ===================================================================== *)
(*  3. Неподвижные множества и группа множества                            *)
(* ===================================================================== *)

(* Fix S — что оставляют на месте все симметрии из S *)
Definition Fix (S : V4 -> bool) (u : E) : Prop :=
  forall g : V4, S g = true -> fixed_by (act g) u.

(* то же для множества симметрий, заданного свойством *)
Definition FixP (S : V4 -> Prop) (u : E) : Prop :=
  forall g : V4, S g -> fixed_by (act g) u.

(* Stab K — какие симметрии оставляют на месте каждый элемент K *)
Definition Stab (K : E -> Prop) (g : V4) : Prop :=
  forall u : E, K u -> fixed_by (act g) u.

(* пять множеств в координатах *)
Definition P_E  (u : E) : Prop := True.                               (* E *)
Definition P_Q3 (u : E) : Prop := c1 u == 0 /\ c3 u == 0.              (* ℚ[√3] *)
Definition P_Q2 (u : E) : Prop := c2 u == 0 /\ c3 u == 0.              (* ℚ[√2] *)
Definition P_Q6 (u : E) : Prop := c1 u == 0 /\ c2 u == 0.              (* ℚ[√6] *)
Definition P_Q  (u : E) : Prop := c1 u == 0 /\ c2 u == 0 /\ c3 u == 0. (* ℚ *)

Lemma Fix_same : forall S T : V4 -> bool, same S T -> forall u, Fix S u <-> Fix T u.
Proof.
  intros S T HE u. unfold Fix. split; intros H g Hg; apply H.
  - rewrite (HE g). exact Hg.
  - rewrite <- (HE g). exact Hg.
Qed.

Lemma fixed_id : forall u : E, fixed_by (act v_id) u.
Proof. intro u. unfold fixed_by, act, a_id. apply Eeq_refl. Qed.

Lemma Fix_H_id : forall u, Fix H_id u <-> P_E u.
Proof.
  intro u. split; [ intros _; exact I | ].
  intros _ [] Hg; simpl in Hg; try discriminate Hg. apply fixed_id.
Qed.

Lemma Fix_H_sig : forall u, Fix H_sig u <-> P_Q3 u.
Proof.
  intro u. unfold P_Q3. split.
  - intro H. apply (proj1 (fix_sig_iff u)). exact (H v_sig eq_refl).
  - intros H [] Hg; simpl in Hg; try discriminate Hg.
    + apply fixed_id.
    + exact (proj2 (fix_sig_iff u) H).
Qed.

Lemma Fix_H_tau : forall u, Fix H_tau u <-> P_Q2 u.
Proof.
  intro u. unfold P_Q2. split.
  - intro H. apply (proj1 (fix_tau_iff u)). exact (H v_tau eq_refl).
  - intros H [] Hg; simpl in Hg; try discriminate Hg.
    + apply fixed_id.
    + exact (proj2 (fix_tau_iff u) H).
Qed.

Lemma Fix_H_st : forall u, Fix H_st u <-> P_Q6 u.
Proof.
  intro u. unfold P_Q6. split.
  - intro H. apply (proj1 (fix_st_iff u)). exact (H v_st eq_refl).
  - intros H [] Hg; simpl in Hg; try discriminate Hg.
    + apply fixed_id.
    + exact (proj2 (fix_st_iff u) H).
Qed.

Lemma Fix_H_all : forall u, Fix H_all u <-> P_Q u.
Proof.
  intro u. unfold P_Q. split.
  - intro H. apply (proj1 (fix_V4_iff u)).
    split; [ exact (H v_sig eq_refl) | exact (H v_tau eq_refl) ].
  - intros [H1 [H2 H3]] [] _.
    + apply fixed_id.
    + exact (proj2 (fix_sig_iff u) (conj H1 H3)).
    + exact (proj2 (fix_tau_iff u) (conj H2 H3)).
    + exact (proj2 (fix_st_iff u) (conj H1 H2)).
Qed.

(* общий закон: чем больше симметрий, тем меньше неподвижных элементов *)
Lemma Fix_antitone : forall S S' : V4 -> bool,
  (forall g, S g = true -> S' g = true) -> forall u, Fix S' u -> Fix S u.
Proof. intros S S' Hs u Hu g Hg. apply Hu. apply Hs. exact Hg. Qed.

(* свидетели: кто какой корень двигает *)
Local Ltac moved :=
  unfold fixed_by, Eeq, a_sig, a_tau, a_st, r6, Emul, r2, r3; simpl;
  intros [M0 [M1 [M2 M3]]]; lra.

Lemma sig_moves_r2 : ~ fixed_by a_sig r2. Proof. moved. Qed.
Lemma st_moves_r2  : ~ fixed_by a_st r2.  Proof. moved. Qed.
Lemma tau_moves_r3 : ~ fixed_by a_tau r3. Proof. moved. Qed.
Lemma st_moves_r3  : ~ fixed_by a_st r3.  Proof. moved. Qed.
Lemma sig_moves_r6 : ~ fixed_by a_sig r6. Proof. moved. Qed.
Lemma tau_moves_r6 : ~ fixed_by a_tau r6. Proof. moved. Qed.

Lemma r3_in_Q3 : P_Q3 r3. Proof. unfold P_Q3, r3; simpl. split; reflexivity. Qed.
Lemma r2_in_Q2 : P_Q2 r2. Proof. unfold P_Q2, r2; simpl. split; reflexivity. Qed.
Lemma r6_in_Q6 : P_Q6 r6. Proof. unfold P_Q6, r6, Emul, r2, r3; simpl. split; ring. Qed.

(* ★ обратное направление таблицы: для подгруппы S симметрии, оставляющие на
     месте каждый элемент Fix S, суть в точности S *)
Theorem Stab_Fix : forall S : V4 -> bool, is_subgroup S ->
  forall g : V4, Stab (Fix S) g <-> S g = true.
Proof.
  intros S HS g. split.
  - intro Hst. destruct (S g) eqn:Eg; [ reflexivity | exfalso ].
    apply (proj1 (v4_subgroups_exactly_five S)) in HS.
    destruct HS as [X | [X | [X | [X | X]]]]; rewrite (X g) in Eg.
    + assert (W : forall w : E, fixed_by (act g) w).
      { intro w. apply Hst. apply (proj2 (Fix_same S H_id X w)).
        apply (proj2 (Fix_H_id w)). exact I. }
      destruct g; simpl in Eg; try discriminate Eg.
      * exact (sig_moves_r2 (W r2)).
      * exact (tau_moves_r3 (W r3)).
      * exact (st_moves_r2 (W r2)).
    + assert (W : fixed_by (act g) r3).
      { apply Hst. apply (proj2 (Fix_same S H_sig X r3)).
        apply (proj2 (Fix_H_sig r3)). exact r3_in_Q3. }
      destruct g; simpl in Eg; try discriminate Eg.
      * exact (tau_moves_r3 W).
      * exact (st_moves_r3 W).
    + assert (W : fixed_by (act g) r2).
      { apply Hst. apply (proj2 (Fix_same S H_tau X r2)).
        apply (proj2 (Fix_H_tau r2)). exact r2_in_Q2. }
      destruct g; simpl in Eg; try discriminate Eg.
      * exact (sig_moves_r2 W).
      * exact (st_moves_r2 W).
    + assert (W : fixed_by (act g) r6).
      { apply Hst. apply (proj2 (Fix_same S H_st X r6)).
        apply (proj2 (Fix_H_st r6)). exact r6_in_Q6. }
      destruct g; simpl in Eg; try discriminate Eg.
      * exact (sig_moves_r6 W).
      * exact (tau_moves_r6 W).
    + discriminate Eg.
  - intros Hg u Hu. apply Hu. exact Hg.
Qed.

(* ★ обращение включения — для ВСЕХ пар подгрупп и в обе стороны *)
Theorem galois_inclusion_reversing : forall S S' : V4 -> bool,
  is_subgroup S -> is_subgroup S' ->
  ((forall g, S g = true -> S' g = true) <-> (forall u, Fix S' u -> Fix S u)).
Proof.
  intros S S' HS HS'. split.
  - apply Fix_antitone.
  - intros Hinc g Hg. apply (proj1 (Stab_Fix S' HS' g)). intros u Hu.
    apply (proj2 (Stab_Fix S HS g) Hg). apply Hinc. exact Hu.
Qed.

(* разным подгруппам отвечают разные неподвижные множества *)
Corollary galois_map_injective : forall S S' : V4 -> bool,
  is_subgroup S -> is_subgroup S' ->
  (forall u, Fix S u <-> Fix S' u) -> same S S'.
Proof.
  intros S S' HS HS' HF g.
  pose proof (proj2 (galois_inclusion_reversing S S' HS HS') (fun u => proj2 (HF u))) as A.
  pose proof (proj2 (galois_inclusion_reversing S' S HS' HS) (fun u => proj1 (HF u))) as B.
  destruct (S g) eqn:E1; destruct (S' g) eqn:E2; try reflexivity.
  - rewrite (A g E1) in E2. discriminate E2.
  - rewrite (B g E2) in E1. discriminate E1.
Qed.

(* шесть звеньев решётки строгие: свидетели √2, √3, √6 *)
Theorem galois_links_strict :
  (Fix H_id r2 /\ ~ Fix H_sig r2) /\ (Fix H_id r3 /\ ~ Fix H_tau r3)
  /\ (Fix H_id r2 /\ ~ Fix H_st r2) /\ (Fix H_sig r3 /\ ~ Fix H_all r3)
  /\ (Fix H_tau r2 /\ ~ Fix H_all r2) /\ (Fix H_st r6 /\ ~ Fix H_all r6).
Proof.
  split; [ split; [ apply (proj2 (Fix_H_id r2)); exact I
                  | intro H; exact (sig_moves_r2 (H v_sig eq_refl)) ] | ].
  split; [ split; [ apply (proj2 (Fix_H_id r3)); exact I
                  | intro H; exact (tau_moves_r3 (H v_tau eq_refl)) ] | ].
  split; [ split; [ apply (proj2 (Fix_H_id r2)); exact I
                  | intro H; exact (st_moves_r2 (H v_st eq_refl)) ] | ].
  split; [ split; [ apply (proj2 (Fix_H_sig r3)); exact r3_in_Q3
                  | intro H; exact (tau_moves_r3 (H v_tau eq_refl)) ] | ].
  split; [ split; [ apply (proj2 (Fix_H_tau r2)); exact r2_in_Q2
                  | intro H; exact (sig_moves_r2 (H v_sig eq_refl)) ]
         | split; [ apply (proj2 (Fix_H_st r6)); exact r6_in_Q6
                  | intro H; exact (sig_moves_r6 (H v_sig eq_refl)) ] ].
Qed.

(* ===================================================================== *)
(*  4. Неподвижные множества — подполя                                     *)
(* ===================================================================== *)

(* подалгебра между ℚ и E: согласована с равенством, содержит ℚ, замкнута
   относительно сложения и умножения *)
Definition Q_subalgebra (K : E -> Prop) : Prop :=
  (forall u v : E, Eeq u v -> K u -> K v) /\ (forall a : Q, K (Eofq a)) /\
  (forall u v : E, K u -> K v -> K (Eadd u v)) /\
  (forall u v : E, K u -> K v -> K (Emul u v)).

Lemma fixed_by_endo_subalgebra : forall f : E -> E,
  Q_alg_endo f -> Q_subalgebra (fixed_by f).
Proof.
  intros f [Hc [Ha [Hm Hb]]]. unfold fixed_by. split4.
  - intros u v HE H. transitivity (f u); [ apply Hc; symmetry; exact HE | ].
    transitivity u; assumption.
  - exact Hb.
  - intros u v Hu Hv. rewrite Ha, Hu, Hv. reflexivity.
  - intros u v Hu Hv. rewrite Hm, Hu, Hv. reflexivity.
Qed.

(* гомоморфизм над ℚ переводит обратный в обратный; поэтому обратный к
   неподвижному элементу неподвижен *)
Lemma fixed_by_inv : forall f : E -> E, Q_alg_endo f ->
  forall u : E, ~ Eeq u Ezero -> fixed_by f u -> fixed_by f (Einv u).
Proof.
  intros f [Hc [Ha [Hm Hb]]] u Hu Hf. unfold fixed_by in *.
  assert (H1 : Eeq (Emul u (f (Einv u))) Eone).
  { transitivity (Emul (f u) (f (Einv u))).
    - rewrite Hf. reflexivity.
    - rewrite <- Hm. transitivity (f Eone).
      + apply Hc. apply Einv_r. exact Hu.
      + exact (Hb 1). }
  transitivity (Emul Eone (f (Einv u))).
  - symmetry. apply Emul_1_l.
  - rewrite <- (Einv_r u Hu) at 1.
    rewrite (Emul_comm u (Einv u)), Emul_assoc, H1.
    rewrite Emul_comm. apply Emul_1_l.
Qed.

(* ★ всякое неподвижное множество — подполе: подалгебра, замкнутая
     относительно обратного *)
Theorem Fix_is_subfield : forall S : V4 -> bool,
  Q_subalgebra (Fix S)
  /\ (forall u : E, ~ Eeq u Ezero -> Fix S u -> Fix S (Einv u)).
Proof.
  intro S. split; [ split4 | ].
  - intros u v HE Hu g Hg.
    exact (proj1 (fixed_by_endo_subalgebra (act g) (act_endo g)) u v HE (Hu g Hg)).
  - intros a g _.
    exact (proj1 (proj2 (fixed_by_endo_subalgebra (act g) (act_endo g))) a).
  - intros u v Hu Hv g Hg.
    exact (proj1 (proj2 (proj2 (fixed_by_endo_subalgebra (act g) (act_endo g))))
                 u v (Hu g Hg) (Hv g Hg)).
  - intros u v Hu Hv g Hg.
    exact (proj2 (proj2 (proj2 (fixed_by_endo_subalgebra (act g) (act_endo g))))
                 u v (Hu g Hg) (Hv g Hg)).
  - intros u Hu HF g Hg. exact (fixed_by_inv (act g) (act_endo g) u Hu (HF g Hg)).
Qed.

(* ===================================================================== *)
(*  5. Промежуточных полей ровно пять                                      *)
(* ===================================================================== *)

Section Intermediate.
  Variable K : E -> Prop.
  Hypothesis HK : Q_subalgebra K.

  Let K_eq  : forall u v : E, Eeq u v -> K u -> K v := proj1 HK.
  Let K_Q   : forall a : Q, K (Eofq a) := proj1 (proj2 HK).
  Let K_add : forall u v : E, K u -> K v -> K (Eadd u v) := proj1 (proj2 (proj2 HK)).
  Let K_mul : forall u v : E, K u -> K v -> K (Emul u v) := proj2 (proj2 (proj2 HK)).

  (* деление на ненулевое рациональное число *)
  Lemma K_unscale : forall (n : Q) (u : E), ~ n == 0 -> K (Emul (Eofq n) u) -> K u.
  Proof.
    intros n [a b c k] Hn H.
    assert (Hq : / n * n == 1) by (rewrite Qmult_comm; apply Qmult_inv_r; exact Hn).
    apply K_eq with (Emul (Eofq (/ n)) (Emul (Eofq n) (mkE a b c k))).
    - unfold Eeq, Emul, Eofq; simpl. split4.
      + apply Qeq_trans with ((/ n * n) * a); [ ring | rewrite Hq; ring ].
      + apply Qeq_trans with ((/ n * n) * b); [ ring | rewrite Hq; ring ].
      + apply Qeq_trans with ((/ n * n) * c); [ ring | rewrite Hq; ring ].
      + apply Qeq_trans with ((/ n * n) * k); [ ring | rewrite Hq; ring ].
    - apply K_mul; [ apply K_Q | exact H ].
  Qed.

  (* два корня дают всё поле *)
  Lemma K_all : K r2 -> K r3 -> forall u : E, K u.
  Proof.
    intros H2 H3 u.
    apply K_eq with (combo4 (c0 u) (c1 u) (c2 u) (c3 u)).
    - symmetry. apply (proj1 E_basis_over_Q).
    - unfold combo4, r6.
      apply K_add; [ apply K_Q | ].
      apply K_add; [ apply K_mul; [ apply K_Q | exact H2 ] | ].
      apply K_add; [ apply K_mul; [ apply K_Q | exact H3 ] | ].
      apply K_mul; [ apply K_Q | apply K_mul; assumption ].
  Qed.

  Lemma K_r6 : K r2 -> K r3 -> K r6.
  Proof. intros H2 H3. unfold r6. apply K_mul; assumption. Qed.

  (* √3 = (1/2) √2 √6 *)
  Lemma K_r3_from : K r2 -> K r6 -> K r3.
  Proof.
    intros H2 H6. apply (K_unscale 2 r3); [ lra | ].
    apply K_eq with (Emul r2 r6); [ coords | apply K_mul; assumption ].
  Qed.

  (* √2 = (1/3) √3 √6 *)
  Lemma K_r2_from : K r3 -> K r6 -> K r2.
  Proof.
    intros H3 H6. apply (K_unscale 3 r2); [ lra | ].
    apply K_eq with (Emul r3 r6); [ coords | apply K_mul; assumption ].
  Qed.

  (* в K лежит √2, но не √3: K внутри ℚ[√2] *)
  Lemma K_only2 : K r2 -> ~ K r3 -> forall u : E, K u -> P_Q2 u.
  Proof.
    intros H2 N3 [a b c k] Hu. unfold P_Q2; simpl.
    assert (Hv : K (mkE 0 0 c k)).
    { apply K_eq with (Eadd (mkE a b c k) (Eadd (Eofq (- a)) (Emul (Eofq (- b)) r2))).
      - coords.
      - apply K_add; [ exact Hu | ].
        apply K_add; [ apply K_Q | apply K_mul; [ apply K_Q | exact H2 ] ]. }
    assert (Hw : K (mkE c (- k) 0 0)).
    { apply K_eq with (Eadd (Eofq c) (Emul (Eofq (- k)) r2)).
      - coords.
      - apply K_add; [ apply K_Q | apply K_mul; [ apply K_Q | exact H2 ] ]. }
    assert (Hp : K (Emul (Eofq (c * c - 2 * (k * k))) r3)).
    { apply K_eq with (Emul (mkE 0 0 c k) (mkE c (- k) 0 0)).
      - coords.
      - apply K_mul; assumption. }
    destruct (Qeq_dec (c * c - 2 * (k * k)) 0) as [Z | NZ].
    - exact (QD_norm_zero 2 no_rational_sqrt2 c k Z).
    - exfalso. apply N3. exact (K_unscale _ r3 NZ Hp).
  Qed.

  (* в K лежит √3, но не √2: K внутри ℚ[√3] *)
  Lemma K_only3 : K r3 -> ~ K r2 -> forall u : E, K u -> P_Q3 u.
  Proof.
    intros H3 N2 [a b c k] Hu. unfold P_Q3; simpl.
    assert (Hv : K (mkE 0 b 0 k)).
    { apply K_eq with (Eadd (mkE a b c k) (Eadd (Eofq (- a)) (Emul (Eofq (- c)) r3))).
      - coords.
      - apply K_add; [ exact Hu | ].
        apply K_add; [ apply K_Q | apply K_mul; [ apply K_Q | exact H3 ] ]. }
    assert (Hw : K (mkE b 0 (- k) 0)).
    { apply K_eq with (Eadd (Eofq b) (Emul (Eofq (- k)) r3)).
      - coords.
      - apply K_add; [ apply K_Q | apply K_mul; [ apply K_Q | exact H3 ] ]. }
    assert (Hp : K (Emul (Eofq (b * b - 3 * (k * k))) r2)).
    { apply K_eq with (Emul (mkE 0 b 0 k) (mkE b 0 (- k) 0)).
      - coords.
      - apply K_mul; assumption. }
    destruct (Qeq_dec (b * b - 3 * (k * k)) 0) as [Z | NZ].
    - exact (QD_norm_zero 3 no_rational_sqrt3 b k Z).
    - exfalso. apply N2. exact (K_unscale _ r2 NZ Hp).
  Qed.

  (* в K лежит √6, но не √2: K внутри ℚ[√6] *)
  Lemma K_only6 : K r6 -> ~ K r2 -> forall u : E, K u -> P_Q6 u.
  Proof.
    intros H6 N2 [a b c k] Hu. unfold P_Q6; simpl.
    assert (Hv : K (mkE 0 b c 0)).
    { apply K_eq with (Eadd (mkE a b c k) (Eadd (Eofq (- a)) (Emul (Eofq (- k)) r6))).
      - coords.
      - apply K_add; [ exact Hu | ].
        apply K_add; [ apply K_Q | apply K_mul; [ apply K_Q | exact H6 ] ]. }
    assert (Hw : K (mkE (2 * b) 0 0 (- c))).
    { apply K_eq with (Eadd (Eofq (2 * b)) (Emul (Eofq (- c)) r6)).
      - coords.
      - apply K_add; [ apply K_Q | apply K_mul; [ apply K_Q | exact H6 ] ]. }
    assert (Hp : K (Emul (Eofq (2 * (b * b) - 3 * (c * c))) r2)).
    { apply K_eq with (Emul (mkE 0 b c 0) (mkE (2 * b) 0 0 (- c))).
      - coords.
      - apply K_mul; assumption. }
    destruct (Qeq_dec (2 * (b * b) - 3 * (c * c)) 0) as [Z | NZ].
    - assert (Z' : (2 * b) * (2 * b) - 6 * (c * c) == 0).
      { apply Qeq_trans with (2 * (2 * (b * b) - 3 * (c * c))); [ ring | rewrite Z; ring ]. }
      destruct (QD_norm_zero 6 no_sq_6 (2 * b) c Z') as [B C]. split; [ lra | exact C ].
    - exfalso. apply N2. exact (K_unscale _ r2 NZ Hp).
  Qed.

  (* из элемента с двумя ненулевыми «иррациональными» координатами — третий корень *)
  Lemma K_pair_23 : forall b c : Q, ~ b == 0 -> ~ c == 0 -> K (mkE 0 b c 0) -> K r6.
  Proof.
    intros b c Hb Hc H.
    apply (K_unscale (2 * (b * c)) r6).
    - intro Z. destruct (Qmult_integral _ _ Z) as [Z1 | Z1]; [ lra | ].
      destruct (Qmult_integral _ _ Z1); contradiction.
    - apply K_eq with (Eadd (Emul (mkE 0 b c 0) (mkE 0 b c 0))
                            (Eofq (- (2 * (b * b) + 3 * (c * c))))).
      + coords.
      + apply K_add; [ apply K_mul; assumption | apply K_Q ].
  Qed.

  Lemma K_pair_26 : forall b k : Q, ~ b == 0 -> ~ k == 0 -> K (mkE 0 b 0 k) -> K r3.
  Proof.
    intros b k Hb Hk H.
    apply (K_unscale (4 * (b * k)) r3).
    - intro Z. destruct (Qmult_integral _ _ Z) as [Z1 | Z1]; [ lra | ].
      destruct (Qmult_integral _ _ Z1); contradiction.
    - apply K_eq with (Eadd (Emul (mkE 0 b 0 k) (mkE 0 b 0 k))
                            (Eofq (- (2 * (b * b) + 6 * (k * k))))).
      + coords.
      + apply K_add; [ apply K_mul; assumption | apply K_Q ].
  Qed.

  Lemma K_pair_36 : forall c k : Q, ~ c == 0 -> ~ k == 0 -> K (mkE 0 0 c k) -> K r2.
  Proof.
    intros c k Hc Hk H.
    apply (K_unscale (6 * (c * k)) r2).
    - intro Z. destruct (Qmult_integral _ _ Z) as [Z1 | Z1]; [ lra | ].
      destruct (Qmult_integral _ _ Z1); contradiction.
    - apply K_eq with (Eadd (Emul (mkE 0 0 c k) (mkE 0 0 c k))
                            (Eofq (- (3 * (c * c) + 6 * (k * k))))).
      + coords.
      + apply K_add; [ apply K_mul; assumption | apply K_Q ].
  Qed.

  (* ни одного из трёх корней в K нет: K = ℚ *)
  Lemma K_none : ~ K r2 -> ~ K r3 -> ~ K r6 -> forall u : E, K u -> P_Q u.
  Proof.
    intros N2 N3 N6 [a b c k] Hu. unfold P_Q; simpl.
    assert (Hv : K (mkE 0 b c k)).
    { apply K_eq with (Eadd (mkE a b c k) (Eofq (- a))).
      - coords.
      - apply K_add; [ exact Hu | apply K_Q ]. }
    destruct (Qeq_dec b 0) as [Hb | Hb];
    destruct (Qeq_dec c 0) as [Hc | Hc];
    destruct (Qeq_dec k 0) as [Hk | Hk].
    - split; [ exact Hb | split; assumption ].
    - (* только k *) exfalso. apply N6. apply (K_unscale k r6 Hk).
      apply K_eq with (mkE 0 b c k); [ | exact Hv ].
      unfold Eeq, Emul, Eofq, r6, r2, r3; simpl. split4; lra.
    - (* только c *) exfalso. apply N3. apply (K_unscale c r3 Hc).
      apply K_eq with (mkE 0 b c k); [ | exact Hv ].
      unfold Eeq, Emul, Eofq, r3; simpl. split4; lra.
    - (* c и k *) exfalso. apply N2. apply (K_pair_36 c k Hc Hk).
      apply K_eq with (mkE 0 b c k); [ | exact Hv ].
      unfold Eeq; simpl. split4; lra.
    - (* только b *) exfalso. apply N2. apply (K_unscale b r2 Hb).
      apply K_eq with (mkE 0 b c k); [ | exact Hv ].
      unfold Eeq, Emul, Eofq, r2; simpl. split4; lra.
    - (* b и k *) exfalso. apply N3. apply (K_pair_26 b k Hb Hk).
      apply K_eq with (mkE 0 b c k); [ | exact Hv ].
      unfold Eeq; simpl. split4; lra.
    - (* b и c *) exfalso. apply N6. apply (K_pair_23 b c Hb Hc).
      apply K_eq with (mkE 0 b c k); [ | exact Hv ].
      unfold Eeq; simpl. split4; lra.
    - (* все три ненулевые: из v и v² собирается элемент без √2-координаты *)
      exfalso. apply N2.
      apply (K_pair_36 (2 * k * (3 * (c * c) - 2 * (b * b)))
                       (2 * c * (3 * (k * k) - b * b))).
      + intro Z. destruct (Qmult_integral _ _ Z) as [Z1 | Z1].
        * destruct (Qmult_integral _ _ Z1) as [Z2 | Z2]; [ lra | contradiction ].
        * assert (Z' : (3 * c) * (3 * c) - 6 * (b * b) == 0).
          { apply Qeq_trans with (3 * (3 * (c * c) - 2 * (b * b))); [ ring | rewrite Z1; ring ]. }
          destruct (QD_norm_zero 6 no_sq_6 (3 * c) b Z') as [_ B]. contradiction.
      + intro Z. destruct (Qmult_integral _ _ Z) as [Z1 | Z1].
        * destruct (Qmult_integral _ _ Z1) as [Z2 | Z2]; [ lra | contradiction ].
        * assert (Z' : b * b - 3 * (k * k) == 0).
          { apply Qeq_trans with (- (3 * (k * k) - b * b)); [ ring | rewrite Z1; ring ]. }
          destruct (QD_norm_zero 3 no_rational_sqrt3 b k Z') as [B _]. contradiction.
      + apply K_eq with
          (Eadd (Emul (Eofq (6 * (c * k))) (mkE 0 b c k))
                (Emul (Eofq (- b))
                      (Eadd (Emul (mkE 0 b c k) (mkE 0 b c k))
                            (Eofq (- (2 * (b * b) + 3 * (c * c) + 6 * (k * k))))))).
        * coords.
        * apply K_add; [ apply K_mul; [ apply K_Q | exact Hv ] | ].
          apply K_mul; [ apply K_Q | ].
          apply K_add; [ apply K_mul; assumption | apply K_Q ].
  Qed.

  (* обратные включения: подалгебра содержит всё, что порождают её корни *)
  Lemma K_has_Q2 : K r2 -> forall u : E, P_Q2 u -> K u.
  Proof.
    intros H2 [a b c k] [Z2 Z3]. simpl in Z2, Z3.
    apply K_eq with (Eadd (Eofq a) (Emul (Eofq b) r2)).
    - unfold Eeq, Eadd, Emul, Eofq, r2; simpl. split4; lra.
    - apply K_add; [ apply K_Q | apply K_mul; [ apply K_Q | exact H2 ] ].
  Qed.

  Lemma K_has_Q3 : K r3 -> forall u : E, P_Q3 u -> K u.
  Proof.
    intros H3 [a b c k] [Z1 Z3]. simpl in Z1, Z3.
    apply K_eq with (Eadd (Eofq a) (Emul (Eofq c) r3)).
    - unfold Eeq, Eadd, Emul, Eofq, r3; simpl. split4; lra.
    - apply K_add; [ apply K_Q | apply K_mul; [ apply K_Q | exact H3 ] ].
  Qed.

  Lemma K_has_Q6 : K r6 -> forall u : E, P_Q6 u -> K u.
  Proof.
    intros H6 [a b c k] [Z1 Z2]. simpl in Z1, Z2.
    apply K_eq with (Eadd (Eofq a) (Emul (Eofq k) r6)).
    - unfold Eeq, Eadd, Emul, Eofq, r6, r2, r3; simpl. split4; lra.
    - apply K_add; [ apply K_Q | apply K_mul; [ apply K_Q | exact H6 ] ].
  Qed.

  Lemma K_has_Q : forall u : E, P_Q u -> K u.
  Proof.
    intros [a b c k] [Z1 [Z2 Z3]]. simpl in Z1, Z2, Z3.
    apply K_eq with (Eofq a); [ | apply K_Q ].
    unfold Eeq, Eofq; simpl. split4; lra.
  Qed.

  (* ★ промежуточная подалгебра, для которой решено, лежат ли в ней √2, √3, √6,
       есть неподвижное множество одной из пяти подгрупп *)
  Theorem intermediate_classification :
    (K r2 \/ ~ K r2) -> (K r3 \/ ~ K r3) -> (K r6 \/ ~ K r6) ->
    (forall u, K u <-> Fix H_id u) \/ (forall u, K u <-> Fix H_sig u)
    \/ (forall u, K u <-> Fix H_tau u) \/ (forall u, K u <-> Fix H_st u)
    \/ (forall u, K u <-> Fix H_all u).
  Proof.
    intros [H2 | N2] [H3 | N3] D6.
    - left. intro u. split; [ intros _; apply (proj2 (Fix_H_id u)); exact I
                            | intros _; apply K_all; assumption ].
    - right; right; left. intro u. split.
      + intro Hu. apply (proj2 (Fix_H_tau u)). exact (K_only2 H2 N3 u Hu).
      + intro Hu. apply (K_has_Q2 H2). exact (proj1 (Fix_H_tau u) Hu).
    - right; left. intro u. split.
      + intro Hu. apply (proj2 (Fix_H_sig u)). exact (K_only3 H3 N2 u Hu).
      + intro Hu. apply (K_has_Q3 H3). exact (proj1 (Fix_H_sig u) Hu).
    - destruct D6 as [H6 | N6].
      + right; right; right; left. intro u. split.
        * intro Hu. apply (proj2 (Fix_H_st u)). exact (K_only6 H6 N2 u Hu).
        * intro Hu. apply (K_has_Q6 H6). exact (proj1 (Fix_H_st u) Hu).
      + right; right; right; right. intro u. split.
        * intro Hu. apply (proj2 (Fix_H_all u)). exact (K_none N2 N3 N6 u Hu).
        * intro Hu. apply K_has_Q. exact (proj1 (Fix_H_all u) Hu).
  Qed.

End Intermediate.

(* ★ такая подалгебра — поле, и она восстанавливается по своей группе:
     Fix (Stab K) = K *)
Theorem intermediate_closed : forall K : E -> Prop, Q_subalgebra K ->
  (K r2 \/ ~ K r2) -> (K r3 \/ ~ K r3) -> (K r6 \/ ~ K r6) ->
  (forall u : E, ~ Eeq u Ezero -> K u -> K (Einv u))
  /\ (forall u : E, K u <-> FixP (Stab K) u).
Proof.
  intros K HK D2 D3 D6.
  assert (HS : exists S : V4 -> bool, is_subgroup S /\ forall u, K u <-> Fix S u).
  { destruct five_are_subgroups as [A [B [C [D F]]]].
    destruct (intermediate_classification K HK D2 D3 D6) as [X | [X | [X | [X | X]]]];
      [ exists H_id | exists H_sig | exists H_tau | exists H_st | exists H_all ];
      (split; assumption). }
  destruct HS as [S [HSg HKS]]. split.
  - intros u Hu Hk. apply (proj2 (HKS (Einv u))).
    apply (proj2 (Fix_is_subfield S) u Hu). exact (proj1 (HKS u) Hk).
  - intro u. split.
    + intros Hk g Hg. exact (Hg u Hk).
    + intro HF. apply (proj2 (HKS u)). intros g Hg. apply HF.
      intros w Hw. exact (proj1 (HKS w) Hw g Hg).
Qed.

(* ===================================================================== *)
(*  6. Свод: соответствие Галуа для ℚ[√2, √3] над ℚ                        *)
(* ===================================================================== *)

Theorem galois_correspondence_Q23 :
  (* (1) группа симметрий есть V4 *)
  (forall f : E -> E, Q_alg_endo f -> exists g : V4, forall u, Eeq (f u) (act g u))
  (* (2) её подгрупп ровно пять *)
  /\ (forall S : V4 -> bool, is_subgroup S <->
        (same S H_id \/ same S H_sig \/ same S H_tau \/ same S H_st \/ same S H_all))
  (* (3) неподвижное множество подгруппы — подполе *)
  /\ (forall S : V4 -> bool, Q_subalgebra (Fix S)
        /\ forall u : E, ~ Eeq u Ezero -> Fix S u -> Fix S (Einv u))
  (* (4) подгруппа восстанавливается по своему неподвижному полю *)
  /\ (forall S : V4 -> bool, is_subgroup S -> forall g : V4, Stab (Fix S) g <-> S g = true)
  (* (5) включение обращается, в обе стороны *)
  /\ (forall S S' : V4 -> bool, is_subgroup S -> is_subgroup S' ->
        ((forall g, S g = true -> S' g = true) <-> (forall u, Fix S' u -> Fix S u)))
  (* (6) промежуточная подалгебра, для которой решена принадлежность трёх
         корней, есть неподвижное множество одной из пяти подгрупп *)
  /\ (forall K : E -> Prop, Q_subalgebra K ->
        (K r2 \/ ~ K r2) -> (K r3 \/ ~ K r3) -> (K r6 \/ ~ K r6) ->
        (forall u, K u <-> Fix H_id u) \/ (forall u, K u <-> Fix H_sig u)
        \/ (forall u, K u <-> Fix H_tau u) \/ (forall u, K u <-> Fix H_st u)
        \/ (forall u, K u <-> Fix H_all u)).
Proof.
  split.
  { intros f Hf. destruct (galois_group_is_V4 f Hf) as [g [Hg _]]. exists g. exact Hg. }
  split; [ exact v4_subgroups_exactly_five | ].
  split; [ exact Fix_is_subfield | ].
  split; [ exact Stab_Fix | ].
  split; [ exact galois_inclusion_reversing | exact intermediate_classification ].
Qed.
