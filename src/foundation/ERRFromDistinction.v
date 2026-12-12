(** * ERRFromDistinction.v — E/R/R derived from distinction structure
    Elements: Elements, Roles, Rules as three aspects of distinction
    Roles:    E=substrate, R=separation, R=laws governing
    Rules:    distinction_gives_ERR (closing section), complete_foundation
    Status:   Foundation File 4 of 4; what the formulas hold -- the closing note at the end of the file
    STATUS: 21 Qed, 0 Admitted, 0 new axioms (classic stands under complete_foundation only, through distinction_of)
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import List.
Import ListNotations.
From Stdlib Require Import Lia.
From ToS Require Import foundation.Binarity foundation.DistinctionSideRole.
From ToS Require Import foundation.Distinction.
From ToS Require Import foundation.LawsFromDistinction.
From ToS Require Import TheoryOfSystems_Core_ERR.

(** ★★★ E/R/R: THREE ASPECTS OF ANY DISTINCTION ★★★

  From Preprint_ERR_Addendum:
  Any act of distinction necessarily involves:
  E (Elements): WHAT is distinguished — the substrate
  R (Roles):    HOW it's organized — the act of separation
  R (Rules):    WHY this way — the laws governing the distinction

  These are not three PARTS but three ASPECTS of ONE act. *)

(* ================================================================== *)
(*  ERR STRUCTURE FROM DISTINCTION                                   *)
(* ================================================================== *)

(** Given a Distinction D:
    Elements = the Props being distinguished (positive D, negative D)
    Roles = the positions in the distinction (distinguished vs background)
    Rules = the constraints (exclusive, exhaustive) *)

(** ★ NOTE ON THE THIRD ASPECT (Rules):
    Rules are not merely constraints on the pair (A, ¬A).
    They are what makes the distinction a RECOGNIZED distinction:
    exclusive = the two sides are genuinely different,
    exhaustive = the distinction is complete (nothing escapes).
    Without Rules, Elements and Roles are two unrelated propositions.
    Rules make A|¬A a DISTINCTION rather than merely two Props.

    The E/R/R of distinction is thus:
    E = {A, ¬A} — what is co-constituted
    R = {positive, negative} — how organized (structurally asymmetric)
    R = {exclusive, exhaustive} — why this IS a distinction *)

(** Number of elements in a primary distinction: the constant 2 (D is not read) *)
Definition err_element_count (D : Distinction) : nat := 2.

(** Number of roles in a primary distinction: the constant 2; its ground -- roles_are_exactly_two (closing section) *)
Definition err_role_count (D : Distinction) : nat := 2.

(** Number of rules from L2+L3: the constant 2; the two rules as a formula -- rules_iff_exactly_one_role *)
Definition err_rule_count (D : Distinction) : nat := 2.

(** The elements of a Distinction *)
Definition err_elements (D : Distinction) : list Prop :=
  [positive D; negative D].

(** The list of elements of a Distinction has two members *)
Theorem distinction_has_two_elements : forall D : Distinction,
  length (err_elements D) = 2%nat.
Proof. reflexivity. Qed.

(** The constant of roles is 2, by its definition (that the roles ARE two: roles_are_exactly_two) *)
Theorem distinction_has_two_roles : forall D : Distinction,
  err_role_count D = 2%nat.
Proof. reflexivity. Qed.

(** ★ N_roles ≥ 2: FROM PRIMARY DISTINCTION (the formula below is 2 <= 2 for the constant) *)
(** Primary distinction A|¬A has EXACTLY 2 roles: as a statement about the type of roles --
    roles_are_exactly_two (closing section).  Further distinctions: NestedDistinction.v. *)

Theorem minimum_two_roles : forall D : Distinction,
  (2 <= err_role_count D)%nat.
Proof. intro D. unfold err_role_count. lia. Qed.

(* ================================================================== *)
(*  LAWS → ERR PROPERTIES                                            *)
(* ================================================================== *)

(** ★ FROM L1 (reading: Elements preserve identity).  The formula: x = x twice (L1_stability, L1_negative_stable) *)
Theorem L1_for_elements : forall D : Distinction,
  positive D = positive D /\ negative D = negative D.
Proof. intro D. split; reflexivity. Qed.

(** ★ FROM L2 (reading: Roles don't overlap).  The formula: L2_exclusivity under another name *)
Theorem L2_for_roles : forall D : Distinction,
  ~ (positive D /\ negative D).
Proof. exact L2_exclusivity. Qed.

(** ★ FROM L3 (reading: every Element has a Role).  The formula: L3_totality under another name *)
Theorem L3_for_completeness : forall D : Distinction,
  positive D \/ negative D.
Proof. exact L3_totality. Qed.

(** ★ FROM L4 (reading: Rules ground Roles).  The formula: L4_self_grounding under another name *)
Theorem L4_rules_ground_roles : forall D : Distinction,
  positive D -> ~ negative D.
Proof. exact L4_self_grounding. Qed.

(** ★ FROM L5 (reading): Rules > Roles > Elements (hierarchy) *)
(** Reading: Rules constrain Roles, Roles organize Elements.  The formula below: three levels of the
    type Level in ascending order (L5_chain); no formula of this file assigns the triad to the levels. *)
Theorem L5_err_hierarchy :
  (* three levels in ascending order *)
  L1 << L2 /\ L2 << L3.
Proof. exact L5_chain. Qed.

(* ================================================================== *)
(*  EXTENDED DISTINCTIONS                                            *)
(* ================================================================== *)

(** Reading: distinguish A into A₁, A₂, ..., A_n: n roles → SU(n) gauge group.
    SM: SU(3)×SU(2)×U(1) = [3,2,1] roles = three levels of distinction within the distinguished.
    The formulas of this section are arithmetic of number literals; no group is a formula of this file. *)

Definition extended_roles (decomposition : list nat) : nat :=
  fold_left Nat.add decomposition 0.

Lemma sm_roles : extended_roles [3; 2; 1] = 6%nat.
Proof. reflexivity. Qed.

(** The constant of roles is 2 (the same formula as distinction_has_two_roles) *)
Lemma su2_from_distinction : forall D : Distinction,
  err_role_count D = 2%nat.
Proof. reflexivity. Qed.

(** 2 * 2 - 1 = 3 (reading: dim SU(2) = N²-1 generators) *)
Lemma su2_generators : 2 * 2 - 1 = 3%nat.
Proof. reflexivity. Qed.

(** 3 * 3 - 1 = 8 (reading: dim SU(3) generators) *)
Lemma su3_generators : 3 * 3 - 1 = 8%nat.
Proof. reflexivity. Qed.

(** Reading: 2 roles → SU(2) → 3 generators → weak force *)
(** Reading: this is why the Standard Model starts with SU(2).  In the formulas of this file the step
    from two roles to a group is not made: it is a horizon, not a theorem proved here. *)

(* ================================================================== *)
(*  COMPLETE FOUNDATION                                              *)
(* ================================================================== *)

(** ★ THE COMPLETE CHAIN (the reading; the theorem below holds four independent facts, see the closing note):
    A = exists                          (first principle)
    → distinction A|¬A                 (first consequence)
    → L1-L5 (aspects of distinction)  (five_laws_from_distinction)
    → P1-P4 (from L1-L5)              (four_principles_from_five_laws)
    → E/R/R (aspects of distinction)  (distinction_gives_ERR)
    → N_roles ≥ 2                      (minimum_two_roles)
    → SU(2)                            (a reading: the horizon, no formula here)
    → gauge theory → SM → GR → QG     (rest of the project; no formula here) *)

Theorem complete_foundation :
  (* From any Prop, we get a Distinction *)
  (forall P, exists D : Distinction, Distinction.positive D = P) /\
  (* From Distinction, L2+L3 hold *)
  (forall D, ~ (Distinction.positive D /\ negative D) /\
             (Distinction.positive D \/ negative D)) /\
  (* 2 <= 2: the constant of roles *)
  (forall D, (2 <= err_role_count D)%nat) /\
  (* No level is below itself *)
  (forall l : Level, ~ (l << l)).
Proof.
  split; [|split; [|split]].
  - intro P. exists (distinction_of P). reflexivity.
  - intro D. split; [exact (exclusive D) | exact (exhaustive D)].
  - intro D. unfold err_role_count. lia.
  - exact level_lt_irrefl.
Qed.

(** ★ WHAT REMAINS PHILOSOPHICAL (and this is correct):
    "A = exists → Distinction" is pre-formal.
    The first principle is self-presenting: denying it presupposes it.
    This CANNOT be formalized in Coq without circularity.
    The philosophical gap is intentional and philosophically necessary. *)

(** ★ WHAT THE FORMULAS HOLD (see the closing note):
    Distinction → L1-L4 as formulas over the record (Distinction.v, LawsFromDistinction.v)
    L1-L5 → P1-P4: the files PrinciplesFromLaws.v, PrinciplesFromLawsDerived.v (no statement here)
    Distinction → E/R/R: distinction_gives_ERR (closing section)
    E/R/R → gauge structure: a reading, the horizon; no formula here *)

(** ERR is well-formed for any Distinction: the elements are what fills the two roles, one per role *)
Theorem err_well_formed : forall D : Distinction,
  err_elements D = map (side_holds D) [Marked; Unmarked].
Proof. reflexivity. Qed.

(** 2 = 2: the constant of elements and the constant of roles *)
Theorem err_balanced : forall D : Distinction,
  err_element_count D = err_role_count D.
Proof. reflexivity. Qed.

(** 2 + 2 = 4: the constant of roles and the constant of rules *)
Theorem err_complete_spec : forall D : Distinction,
  err_role_count D + err_rule_count D = 4%nat.
Proof. reflexivity. Qed.

(** ★ SUMMARY: four independent facts in one statement (see the closing note) *)
Theorem foundation_summary :
  (* 1. Distinction exists *)
  (exists D : Distinction, True) /\
  (* 2. Four formulas for every Distinction (five_properties_of_distinction); the first is x = x *)
  (forall D : Distinction,
    Distinction.positive D = Distinction.positive D /\
    ~ (Distinction.positive D /\ negative D) /\
    (Distinction.positive D \/ negative D) /\
    (Distinction.positive D -> ~ negative D)) /\
  (* 3. 2 <= 2: the constant of roles *)
  (forall D : Distinction, (2 <= err_role_count D)%nat) /\
  (* 4. No level is below itself *)
  (forall l : Level, ~ (l << l)).
Proof.
  split; [|split; [|split]].
  - exists (mkDistinction True False (fun H => proj2 H) (or_introl I)). exact I.
  - intro D. exact (five_properties_of_distinction D).
  - intro D. unfold err_role_count. lia.
  - exact level_lt_irrefl.
Qed.

Definition err_distinction_theorem_count := 21%nat.

(* ================================================================== *)
(*  THE TRIAD OF THE ACT AS FORMULAS: ROLES, ELEMENTS, RULES          *)
(* ================================================================== *)

(** (December 2026.)  Above, the triad stands as three constants equal to
    two.  Here it stands as formulas.

    ROLES are the two positions of the act.  Their type already exists:
    Side := Marked | Unmarked (Binarity.v), read as the type of roles in
    DistinctionSideRole.v. *)
Definition err_roles : list DistinctionSide := [Marked; Unmarked].

(** The roles are exactly two: the list holds every role, without repeats. *)
Theorem roles_are_exactly_two :
  (forall s : DistinctionSide, In s err_roles) /\
  NoDup err_roles /\
  length err_roles = 2%nat.
Proof.
  split; [ | split ].
  - intros [ | ]; simpl; [ left | right; left ]; reflexivity.
  - constructor.
    + simpl. intros [H | []]. discriminate H.
    + constructor; [ intros [] | constructor ].
  - reflexivity.
Qed.

(** The constant of roles is the number of roles of the type. *)
Theorem role_count_is_number_of_roles : forall D : Distinction,
  err_role_count D = length err_roles.
Proof. reflexivity. Qed.

(** RULES.  The two rules of the record, taken together, say exactly that
    ONE of the two roles is held: for any pair of propositions. *)
Theorem rules_iff_exactly_one_role : forall p n : Prop,
  (~ (p /\ n) /\ (p \/ n)) <-> ((p /\ ~ n) \/ (n /\ ~ p)).
Proof.
  intros p n. split.
  - intros [ex [hp | hn]].
    + left. split; [ exact hp | intro hn; exact (ex (conj hp hn)) ].
    + right. split; [ exact hn | intro hp; exact (ex (conj hp hn)) ].
  - intros [[hp nn] | [hn np]].
    + split; [ intros [_ hn]; exact (nn hn) | left; exact hp ].
    + split; [ intros [hp _]; exact (np hp) | right; exact hn ].
Qed.

(** ★ DISTINCTION GIVES E/R/R.  For every distinction:
    Roles    -- two, listed without repeats;
    Elements -- what fills the roles, one proposition per role;
    Rules    -- exactly one role is held.
    Three aspects of one act: the Elements are indexed by the Roles, and
    the Rules speak about the Elements through the Roles. *)
Theorem distinction_gives_ERR : forall D : Distinction,
  ((forall s : DistinctionSide, In s err_roles) /\ NoDup err_roles) /\
  err_elements D = map (side_holds D) err_roles /\
  (exists s : DistinctionSide,
     side_holds D s /\ forall s' : DistinctionSide, side_holds D s' -> s' = s).
Proof.
  intro D. split; [ | split ].
  - split; [ exact (proj1 roles_are_exactly_two)
           | exact (proj1 (proj2 roles_are_exactly_two)) ].
  - reflexivity.
  - exact (exactly_one_side_holds D).
Qed.

(* ================================================================== *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                 *)
(* ================================================================== *)

(** (The notes stand at the end so that the lines above keep their
    numbers: the tome cites them.)

    1. err_element_count, err_role_count, err_rule_count are constants
       equal to 2: they do not read D.  distinction_has_two_roles,
       su2_from_distinction, minimum_two_roles, err_balanced,
       err_complete_spec are arithmetic of these constants (2 = 2,
       2 <= 2, 2 + 2 = 4).  What stands behind the number two:
       roles_are_exactly_two, role_count_is_number_of_roles.  That the
       two elements are distinct, and that any labelling of the sides
       needs two positions: PrinciplesFromLawsDerived.v
       (two_distinct_elements, two_positions_needed).

    2. The triad as formulas: distinction_gives_ERR, err_well_formed,
       rules_iff_exactly_one_role.  This is the triad of ONE act of
       distinction.  The general E/R/R of a system (Roles.v:
       RoleAssignment, ERR_WellFormed) is another construction; no
       formula of this file connects the two.

    3. L1_for_elements, L2_for_roles, L3_for_completeness,
       L4_rules_ground_roles are L1_stability, L2_exclusivity,
       L3_totality, L4_self_grounding under other names; the words
       "elements", "roles", "rules" in their names are readings.
       L5_err_hierarchy is the ascending order of three levels of the
       type Level; the triad is not assigned to the levels by a formula.

    4. sm_roles, su2_generators, su3_generators are arithmetic of number
       literals (3 + 2 + 1 = 6, 2 * 2 - 1 = 3, 3 * 3 - 1 = 8).  Groups,
       gauge structure and the Standard Model are readings here: the
       horizon, not theorems of this file.

    5. complete_foundation and foundation_summary hold four independent
       facts each; the arrows of "the complete chain" are a reading.

    PRICE (by Print Assumptions).  The compiler names the axiom classic
    under complete_foundation only (through distinction_of); every other
    statement of the file is closed under the global context. *)
