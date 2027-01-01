# Database - cluster `category`

_Generated from `category.json` by `generate.ps1` - do not edit by hand; edit the JSON._

**21 files / 264 Qed.** Score distribution: s5=0 / s4=0 / s3=0 / s2=12 / s1=9 / s0=0

---

## #70 - `src/category/EquivalenceOfCategories.v` - score 2 (methods)

**Equivalence of categories: CatEquiv, fully-faithful + essentially-surjective**

- **Topic.** The CatEquiv record (functors both ways with natural-iso unit/counit), components are isos, F and G essentially surjective, F preserves isos, and equivalence is symmetric.
- **Role.** Constructive (setoid) category theory: equivalence. Builds on the setoid category core.  Imports note (hand-written, moved from the imports field 2026-12-23): ToS category core (Category/Functor/NaturalIso).
- **Counts.** Qed 7 / Admitted 0 / axioms 0
- **Imports.** ToS: stdlib.Category; ToS: stdlib.Functor; ToS: category.FunctorCategory; ToS: category.NaturalIsomorphism
- **E/R/R.** _Elements:_ категории C,D; функторы F,G; естественные изоморфизмы unit/counit. _Roles:_ эквивалентность как роль-двусторонняя-обратимость; ess-surjective/full/faithful как роли функтора. _Rules:_ CatEquiv = F,G + natural iso unit/counit; компоненты — изо. _P4:_ эквивалентность конструктивна (setoid-равенство), без классических аксиом.
- **Classical counterpart.** Equivalence of categories and its characterization (fully faithful + essentially surjective) are classical; NEW: nothing — a setoid-based constructive formalization (CatEquiv record, unit/counit natural isos, F essentially surjective).
- **Tags.** category-theory, equivalence, setoid, constructive, methods

**Lemmas (7):**

| name | kind | role |
|---|---|---|
| `CatEquiv` | Record | эквивалентность: функторы обе стороны + natural iso unit/counit |
| `ce_unit_is_nat_iso/ce_counit_is_nat_iso` | Lemma | unit/counit — естественные изоморфизмы |
| `is_ess_surjective/is_faithful/is_full` | Definition | существенно сюръективный/верный/полный функтор |
| `equiv_counit_components_iso/equiv_unit_components_iso` | Lemma | компоненты — изоморфизмы |
| `equiv_F_ess_surjective/equiv_G_ess_surjective` | Lemma | ★ F,G существенно сюръективны |
| `equiv_sym` | Definition | симметрия эквивалентности |
| `equiv_F_preserves_iso` | Lemma | F сохраняет изоморфизмы |

**Key lemmas (deep):**

- **`equiv_F_ess_surjective`** - Из эквивалентности следует существенная сюръективность F — половина характеризации «эквивалентность ⟺ fully faithful + ess. surjective». Конструктивно над setoid-категориями, без выбора/классики. _(equivalence, essentially-surjective)_
- **`equiv_sym`** - Эквивалентность симметрична (меняем F↔G, unit↔counit) — делает её отношением эквивалентности на категориях. Структурная аккуратность setoid-подхода. _(symmetry, equivalence)_

**Uniqueness - score 2 (methods).** Эквивалентность категорий конструктивно над setoid-категориями: CatEquiv, естественные изо unit/counit, существенная сюръективность.
> _Caveat:_ Эквивалентность категорий — стандартная теория; вклад — setoid/конструктивное исполнение, не новый результат.

---

## #71 - `src/category/FunctorCategory.v` - score 1 (exposition)

**The functor category [C,D]**

- **Topic.** Natural-transformation equality, the functor category FunctorCat C D as a Category, morphism-equality iff componentwise, identity/composition components, and componentwise iso characterization.
- **Role.** Constructive category theory: functor categories. Setoid-based.
- **Counts.** Qed 4 / Admitted 0 / axioms 0
- **Imports.** ToS: stdlib.Category; ToS: stdlib.Functor
- **E/R/R.** _Elements:_ функторы C→D (объекты); естественные преобразования (морфизмы). _Roles:_ [C,D] как категория функторов; компонентное равенство как роль. _Rules:_ nt_eq покомпонентно; FunctorCat — категория; изо покомпонентно. _P4:_ функторная категория конструктивна (setoid-равенство преобразований).
- **Classical counterpart.** The functor category [C,D] (functors as objects, natural transformations as morphisms) is classical; NEW: nothing — its setoid-based construction with componentwise iso characterization.
- **Tags.** category-theory, functor-category, setoid, exposition

**Lemmas (5):**

| name | kind | role |
|---|---|---|
| `nt_eq` | Definition | равенство естественных преобразований (покомпонентно) |
| `FunctorCat` | Definition | ★ категория функторов [C,D] |
| `FunctorCat_mor_eq_iff` | Lemma | равенство морфизмов ⟺ покомпонентно |
| `FunctorCat_id_component/comp_component` | Lemma | компоненты id и композиции |
| `FunctorCat_iso_componentwise` | Lemma | ★ изо в [C,D] ⟺ покомпонентно изо |

**Key lemmas (deep):**

- **`FunctorCat`** - [C,D] как настоящая Category (функторы-объекты, естественные преобразования-морфизмы) над setoid-равенством — фундамент для Йонеды и пределов в функторных категориях. _(functor-category, construction)_
- **`FunctorCat_iso_componentwise`** - Изоморфизм в [C,D] ⟺ покомпонентный изоморфизм (естественный изо) — ключевая характеризация, используемая в эквивалентностях/Йонеде. _(iso, componentwise)_

**Uniqueness - score 1 (exposition).** Функторная категория [C,D] конструктивно над setoid: построение + покомпонентная характеризация изоморфизмов.
> _Caveat:_ Стандартная конструкция; ценность инфраструктурная (под Йонеду/пределы).

---

## #72 - `src/category/IdentityEquivalence.v` - score 1 (exposition)

**The identity equivalence C ~ C**

- **Topic.** Natural transformations between the identity functor and its self-composition, the identity equivalence id_equiv as a CatEquiv, its unit components, and its essential surjectivity.
- **Role.** Constructive category theory: a base CatEquiv instance. Setoid-based.
- **Counts.** Qed 2 / Admitted 0 / axioms 0
- **Imports.** ToS: stdlib.Category; ToS: stdlib.Functor; ToS: category.FunctorCategory; ToS: category.NaturalIsomorphism; ToS: category.EquivalenceOfCategories
- **E/R/R.** _Elements:_ тождественный функтор и его самокомпозиция; естественные преобразования между ними. _Roles:_ id_equiv как базовая эквивалентность C~C. _Rules:_ nt между Id и Id∘Id; id_equiv — CatEquiv. _P4:_ тождественная эквивалентность конструктивна (базовый инстанс).
- **Classical counterpart.** That a category is equivalent to itself (the identity equivalence) is trivial classical category theory; NEW: nothing — the explicit setoid construction of id_equiv as a CatEquiv.
- **Tags.** category-theory, equivalence, identity, setoid, exposition

**Lemmas (4):**

| name | kind | role |
|---|---|---|
| `nt_id_to_comp/nt_comp_to_id` | Definition | преобразования Id ↔ Id∘Id |
| `id_equiv` | Definition | ★ тождественная эквивалентность C~C |
| `id_equiv_unit_components` | Lemma | компоненты unit тождественны |
| `id_equiv_ess_surjective` | Lemma | тождественный функтор существенно сюръективен |

**Key lemmas (deep):**

- **`id_equiv`** - Тождественная эквивалентность C~C как явный CatEquiv — база рефлексивности отношения эквивалентности категорий (с equiv_sym/трансзитивностью даёт setoid на категориях). _(identity, equivalence, base-case)_

**Uniqueness - score 1 (exposition).** Тождественная эквивалентность C~C как явный CatEquiv — база рефлексивности эквивалентности категорий.
> _Caveat:_ Тривиальная классика; ценность — базовый конструктивный инстанс.

---

## #73 - `src/category/NaturalIsomorphism.v` - score 1 (exposition)

**Natural isomorphisms: the groupoid of functors**

- **Topic.** NaturalIso between functors, identity/symmetry/transitivity, component characterization, components mono and epi, and that the componentwise inverse is itself natural.
- **Role.** Constructive category theory: natural isos. Setoid-based. Used by equivalence/Yoneda.
- **Counts.** Qed 7 / Admitted 0 / axioms 0
- **Imports.** ToS: stdlib.Category; ToS: stdlib.Functor; ToS: category.FunctorCategory
- **E/R/R.** _Elements:_ функторы F,G,H; естественные преобразования и их компоненты. _Roles:_ естественный изоморфизм как роль-обратимость в [C,D]; группоид функторов. _Rules:_ NaturalIso рефлексивен/симметричен/транзитивен; обратное естественно. _P4:_ естественные изо образуют группоид конструктивно (setoid).
- **Classical counterpart.** Natural isomorphisms (componentwise-iso natural transformations) and their groupoid structure are classical; NEW: nothing — a setoid formalization (refl/sym/trans, mono/epi components, natural inverse is natural).
- **Tags.** category-theory, natural-isomorphism, groupoid, setoid, exposition

**Lemmas (5):**

| name | kind | role |
|---|---|---|
| `NaturalIso` | Definition | естественный изоморфизм функторов |
| `nat_iso_id/sym/trans` | Lemma | ★ группоидная структура (refl/sym/trans) |
| `nat_iso_components` | Lemma | характеризация через компоненты |
| `nat_iso_component_mono/epi` | Lemma | компоненты — моно и эпи |
| `natural_inverse_is_natural` | Lemma | ★ покомпонентное обратное естественно |

**Key lemmas (deep):**

- **`natural_inverse_is_natural`** - Покомпонентное обратное естественного изоморфизма само естественно — нетривиальный факт, делающий NaturalIso настоящей обратимостью в [C,D] (а не просто покомпонентной). Несущий для эквивалентностей. _(natural-inverse, naturality)_
- **`nat_iso_trans`** - Транзитивность естественных изо — вместе с refl/sym даёт группоид функторов, на котором стоит понятие эквивалентности категорий. _(groupoid, transitivity)_

**Uniqueness - score 1 (exposition).** Естественные изоморфизмы как группоид функторов конструктивно (refl/sym/trans, естественность обратного).
> _Caveat:_ Стандартная классика; ценность инфраструктурная (под эквивалентность/Йонеду).

---

## #74 - `src/category/RightAdjointPreservesLimits.v` - score 2 (methods)

**Right adjoint preserves limits (terminal-object fragment)**

- **Topic.** Adjunction unit naturality, the transpose roundtrip, and the proven fragment: a right adjoint preserves the terminal object.
- **Role.** Constructive category theory: an RAPL fragment. Setoid-based.  Imports note (hand-written, moved from the imports field 2026-12-23): ToS category core (Adjunction).
- **Counts.** Qed 3 / Admitted 0 / axioms 0
- **Imports.** ToS: stdlib.Category; ToS: stdlib.Functor; ToS: stdlib.Adjunction
- **E/R/R.** _Elements:_ сопряжение C⊣D; unit/transpose; терминальный объект. _Roles:_ правый сопряжённый как сохраняющий пределы (здесь — терминал). _Rules:_ unit_natural; transpose roundtrip; правый сопряжённый сохраняет терминал. _P4:_ доказан фрагмент RAPL (терминал); общий RAPL для всех пределов — role-limit, не здесь.
- **Classical counterpart.** RAPL (right adjoints preserve limits) is classical; NEW: only a fragment — right adjoint preserves the terminal object, via adjunction transpose roundtrip, setoid-based.
- **Tags.** category-theory, adjunction, RAPL, terminal, methods

**Lemmas (4):**

| name | kind | role |
|---|---|---|
| `unit_natural` | Definition | естественность unit сопряжения |
| `id_adjunction_unit_natural` | Lemma | unit тождественного сопряжения естественен |
| `right_adjoint_transpose_roundtrip` | Lemma | транспонирование туда-обратно = id |
| `right_adjoint_preserves_terminal` | Theorem | ★ правый сопряжённый сохраняет терминал |

**Key lemmas (deep):**

- **`right_adjoint_preserves_terminal`** - Фрагмент RAPL: правый сопряжённый сохраняет терминальный объект — доказано через roundtrip транспонирования сопряжения. Element-сторона теоремы RAPL; общий случай (все пределы) остаётся role-limit. _(RAPL, terminal, adjunction)_

**Uniqueness - score 2 (methods).** Фрагмент RAPL (правый сопряжённый сохраняет терминал) через roundtrip транспонирования, конструктивно.
> _Caveat:_ RAPL классична; доказан лишь терминальный фрагмент, общий случай не собран.

---

## #75 - `src/category/SetoidCategory.v` - score 2 (methods)

**The category of setoids (the cluster's base category)**

- **Topic.** Setoid (carrier + equivalence), SetoidMor (equality-respecting maps), identity/composition, morphism equality, SetoidCat as a Category, and the discrete-setoid embedding of types.
- **Role.** Foundational base of the whole category cluster (a constructive set-like topos). By the code on 2026-12-26: imports stdlib.Category.
- **Counts.** Qed 3 / Admitted 0 / axioms 0
- **Imports.** ToS: stdlib.Category
- **E/R/R.** _Elements:_ сетоиды (носитель + эквивалентность); сетоид-морфизмы. _Roles:_ SetoidCat как базовая категория множеств-с-равенством; дискретный сетоид как роль-вложение типов. _Rules:_ setoid_id/comp; SetoidMorEq покомпонентно; SetoidCat — категория. _P4:_ сетоид-равенство = конструктивная интенсиональная идентичность (ToS); основа без классики.
- **Classical counterpart.** The category of setoids (sets-with-equivalence and equality-respecting maps) is classical constructive mathematics; NEW: nothing — the base SetoidCat construction the whole cluster builds on.
- **Tags.** category-theory, setoid, base-category, constructive, methods

**Lemmas (6):**

| name | kind | role |
|---|---|---|
| `Setoid` | Record | носитель + отношение эквивалентности |
| `SetoidMor` | Record | отображение, уважающее равенство |
| `setoid_id/setoid_comp/SetoidMorEq` | Definition | тождество, композиция, равенство морфизмов |
| `SetoidCat` | Definition | ★ категория сетоидов |
| `SetoidCat_mor_eq_iff/comp_map/id_map` | Lemma | свойства равенства/композиции/тождества |
| `discrete_setoid/discrete_mor` | Definition | дискретный сетоид типа и его морфизм |

**Key lemmas (deep):**

- **`SetoidCat`** - Категория сетоидов SetoidCat — базовый «конструктивный аналог Set», на котором строится весь кластер (классификатор, ДКЗ, (ко)пределы, Йонеда). Сетоид-равенство = интенсиональная идентичность ToS, без классических аксиом. _(setoid-category, base, constructive-set)_

**Uniqueness - score 2 (methods).** Категория сетоидов SetoidCat как конструктивная база-«Set» всего кластера (равенство = интенсиональная идентичность ToS).
> _Caveat:_ Сетоиды и их категория — стандартный конструктивизм; ценность — база топос-структуры, не новый результат.

---

## #76 - `src/category/SetoidClassifier.v` - score 2 (methods)

**The subobject classifier Omega in the setoid topos**

- **Topic.** The Prop-valued omega_setoid, the true arrow, the characteristic map char of a predicate, the sub-setoid and inclusion, the classifier commuting square and the subobject universal property (mediator unique).
- **Role.** Constructive topos ingredient (classifier). Builds on SetoidCategory.
- **Counts.** Qed 4 / Admitted 0 / axioms 0
- **Imports.** ToS: stdlib.Category; ToS: category.SetoidCategory; ToS: category.SetoidProducts
- **E/R/R.** _Elements:_ omega-сетоид (Prop); предикаты на сетоиде; подсетоиды. _Roles:_ Omega как классификатор подобъектов; характеристическая функция char как роль. _Rules:_ char P; подсетоид + включение; квадрат классификатора коммутирует; медиатор единствен. _P4:_ субобъект-классификатор Omega конструктивен (Prop-сетоид) — ингредиент setoid-топоса без классики.
- **Classical counterpart.** The subobject classifier Omega and the subobject pullback square in a topos are classical; NEW: only its explicit setoid construction (Omega as a Prop-setoid, char map, subobject universal property), one ingredient of a constructive Setoid topos.
- **Tags.** category-theory, topos, subobject-classifier, setoid, methods

**Lemmas (6):**

| name | kind | role |
|---|---|---|
| `omega_setoid/setoid_true` | Definition | Omega=Prop-сетоид; стрелка true |
| `char` | Definition | характеристическая функция предиката |
| `char_self` | Lemma | char согласован с самим классификатором |
| `sub_setoid/sub_incl` | Definition | подсетоид по предикату и включение |
| `subobject_commute` | Lemma | ★ квадрат классификатора коммутирует |
| `subobject_mediator/subobject_univ/subobject_unique` | Definition/Lemma | ★ универсальное свойство (медиатор единствен) |

**Key lemmas (deep):**

- **`subobject_univ`** - Универсальное свойство классификатора подобъектов: всякий подобъект однозначно классифицируется характеристической стрелкой в Omega (медиатор существует и единствен). Ключевой ингредиент конструктивного setoid-ТОПОСА (вместе с CCC и (ко)пределами кластера). _(subobject-classifier, universal-property, topos)_
- **`subobject_commute`** - Квадрат классификатора коммутирует (подобъект = pullback true вдоль char) — определяющее свойство Omega, конструктивно над Prop-сетоидом. _(pullback, classifier)_

**Uniqueness - score 2 (methods).** Субобъект-классификатор Omega в setoid-топосе конструктивно (Prop-сетоид, char, универсальное свойство) — один ингредиент конструктивного топоса.
> _Caveat:_ Классификатор подобъектов — стандартная топос-теория; вклад — явная setoid-конструкция, не новый результат.

---

## #77 - `src/category/SetoidCoproducts.v` - score 1 (exposition)

**Coproducts and initial object in the setoid topos**

- **Topic.** The empty setoid (initial), the sum setoid with its relation, the two injections, the copairing mediator, and the coproduct universal property (beta laws + uniqueness).
- **Role.** Constructive topos ingredient (coproducts/initial). Builds on SetoidCategory.
- **Counts.** Qed 4 / Admitted 0 / axioms 0
- **Imports.** ToS: stdlib.Category; ToS: category.SetoidCategory
- **E/R/R.** _Elements:_ пустой сетоид; сумма сетоидов; инъекции. _Roles:_ копроизведение/инициальный объект как универсальные роли. _Rules:_ inl/inr; copair-медиатор; beta-законы + единственность. _P4:_ копроизведения и инициальный объект конструктивны (setoid).
- **Classical counterpart.** Coproducts and the initial object in the category of setoids are classical; NEW: nothing — explicit setoid coproduct (sum), initial (empty), injections and the copairing universal property.
- **Tags.** category-theory, coproduct, initial, setoid, exposition

**Lemmas (5):**

| name | kind | role |
|---|---|---|
| `empty_setoid/setoid_initial` | Definition/Lemma | ★ пустой сетоид инициален |
| `sum_rel/sum_setoid` | Definition | отношение и сетоид суммы |
| `inl_mor/inr_mor` | Definition | инъекции в сумму |
| `sum_copair` | Definition | копарный медиатор |
| `coprod_beta1/beta2/coprod_unique` | Lemma | ★ универсальное свойство копроизведения |

**Key lemmas (deep):**

- **`coprod_unique`** - Универсальное свойство копроизведения: медиатор из суммы единствен (beta1/beta2 + uniqueness). Конструктивный ингредиент (ко)полноты setoid-топоса. _(coproduct, universal-property)_
- **`setoid_initial`** - Пустой сетоид инициален (единственный морфизм из него куда угодно) — нижний (ко)предел, дополняющий терминал из SetoidProducts. _(initial, colimit)_

**Uniqueness - score 1 (exposition).** Копроизведения (сумма) и инициальный объект (пустой) в setoid-топосе с универсальным свойством.
> _Caveat:_ Стандартная конструкция; ингредиент (ко)полноты топоса.

---

## #78 - `src/category/SetoidEqualizers.v` - score 1 (exposition)

**Equalizers in the setoid topos**

- **Topic.** The equalizer setoid (points where f=g), its inclusion, the mediator from any equalizing map, that it equalizes, and the universal property (uniqueness).
- **Role.** Constructive topos ingredient (equalizers => limits). Builds on SetoidCategory.
- **Counts.** Qed 3 / Admitted 0 / axioms 0
- **Imports.** ToS: stdlib.Category; ToS: category.SetoidCategory
- **E/R/R.** _Elements:_ сетоиды A,B; пара морфизмов f,g; уравнитель (где f=g). _Roles:_ уравнитель как универсальный предел пары стрелок. _Rules:_ eq_setoid = {x: f x = g x}; включение; медиатор; единственность. _P4:_ уравнители конструктивны (подсетоид), дают конечные пределы топоса.
- **Classical counterpart.** Equalizers in the category of setoids are classical; NEW: nothing — the explicit setoid equalizer (sub-setoid where f=g), inclusion, mediator and universal property.
- **Tags.** category-theory, equalizer, limit, setoid, exposition

**Lemmas (4):**

| name | kind | role |
|---|---|---|
| `eq_setoid/eq_incl` | Definition | сетоид-уравнитель и его включение |
| `eq_mediator` | Definition | медиатор из уравнивающего морфизма |
| `eq_equalizes` | Lemma | включение уравнивает f,g |
| `eq_univ/eq_unique` | Lemma | ★ универсальное свойство (единственность) |

**Key lemmas (deep):**

- **`eq_univ`** - Универсальное свойство уравнителя: любой уравнивающий морфизм пропускается единственно через включение. Вместе с произведениями (SetoidProducts) даёт ВСЕ конечные пределы setoid-топоса. _(equalizer, limit, universal-property)_

**Uniqueness - score 1 (exposition).** Уравнители в setoid-топосе (подсетоид f=g) с универсальным свойством — с произведениями дают конечные пределы.
> _Caveat:_ Стандартная конструкция; ингредиент полноты топоса.

---

## #79 - `src/category/SetoidExponential.v` - score 2 (methods)

**Exponentials in the setoid topos (cartesian closure)**

- **Topic.** The exponential setoid of morphisms A->B, evaluation, currying of a map from C*A, and the exponential beta law and uniqueness (the CCC structure).
- **Role.** Constructive topos ingredient (cartesian closure). Builds on SetoidProducts.
- **Counts.** Qed 2 / Admitted 0 / axioms 0
- **Imports.** ToS: stdlib.Category; ToS: category.SetoidCategory; ToS: category.SetoidProducts
- **E/R/R.** _Elements:_ сетоид экспоненты B^A; вычисление eval; каррирование. _Roles:_ экспонента как роль-внутренний-hom; CCC-структура. _Rules:_ setoid_eval; setoid_curry; beta + единственность. _P4:_ декартова замкнутость конструктивна (setoid-экспонента).
- **Classical counterpart.** Exponential objects (cartesian closure) in the category of setoids are classical; NEW: nothing — the explicit exponential setoid B^A, evaluation, currying and the beta/uniqueness laws.
- **Tags.** category-theory, exponential, CCC, setoid, methods

**Lemmas (5):**

| name | kind | role |
|---|---|---|
| `exp_setoid` | Definition | сетоид морфизмов A→B (экспонента) |
| `setoid_eval` | Definition | вычисление eval: B^A × A → B |
| `curry_app/setoid_curry` | Definition | каррирование морфизма из C×A |
| `exp_beta` | Lemma | ★ beta-закон экспоненты |
| `exp_unique` | Lemma | ★ единственность каррирования (CCC) |

**Key lemmas (deep):**

- **`exp_unique`** - Единственность каррирования (вместе с beta) — определяющее свойство экспоненциального объекта, делающее setoid-топос ДЕКАРТОВО ЗАМКНУТЫМ (CCC). Внутренний hom для интерпретации функциональных типов конструктивно. _(exponential, CCC, universal-property)_

**Uniqueness - score 2 (methods).** Экспоненты B^A в setoid-топосе (eval, curry, beta, единственность) — декартова замкнутость конструктивно.
> _Caveat:_ CCC-структура сетоидов стандартна; вклад — явная конструкция, ингредиент топоса.

---

## #80 - `src/category/SetoidProducts.v` - score 1 (exposition)

**Products and terminal object in the setoid topos**

- **Topic.** The unit setoid (terminal), the product setoid, the two projections, the pairing mediator, and the product universal property (beta laws + uniqueness).
- **Role.** Constructive topos ingredient (products/terminal => with equalizers, all finite limits). Builds on SetoidCategory.
- **Counts.** Qed 4 / Admitted 0 / axioms 0
- **Imports.** ToS: stdlib.Category; ToS: category.SetoidCategory
- **E/R/R.** _Elements:_ unit-сетоид; произведение сетоидов; проекции. _Roles:_ произведение/терминальный объект как универсальные роли. _Rules:_ fst/snd; pair-медиатор; beta-законы + единственность. _P4:_ произведения и терминал конструктивны; с уравнителями — все конечные пределы.
- **Classical counterpart.** Products and the terminal object in the category of setoids are classical; NEW: nothing — explicit product setoid, terminal (unit), projections and the pairing universal property.
- **Tags.** category-theory, product, terminal, setoid, exposition

**Lemmas (5):**

| name | kind | role |
|---|---|---|
| `unit_setoid/setoid_terminal` | Definition/Lemma | ★ unit-сетоид терминален |
| `prod_setoid` | Definition | произведение сетоидов |
| `setoid_fst/setoid_snd` | Definition | проекции |
| `setoid_pair` | Definition | парный медиатор |
| `setoid_prod_beta1/beta2/prod_unique` | Lemma | ★ универсальное свойство произведения |

**Key lemmas (deep):**

- **`setoid_prod_unique`** - Универсальное свойство произведения: медиатор в произведение единствен (beta1/beta2 + uniqueness). С уравнителями (SetoidEqualizers) даёт ВСЕ конечные пределы setoid-топоса. _(product, limit, universal-property)_
- **`setoid_terminal`** - Unit-сетоид терминален — вершина конечных пределов, дополняющая инициальный из SetoidCoproducts. _(terminal, limit)_

**Uniqueness - score 1 (exposition).** Произведения и терминал в setoid-топосе с универсальным свойством — с уравнителями дают все конечные пределы.
> _Caveat:_ Стандартная конструкция; ингредиент полноты топоса.

---

## #81 - `src/category/YonedaEmbedding.v` - score 2 (methods)

**The Yoneda embedding is fully faithful**

- **Topic.** The Yoneda embedding on morphisms, its component description, and that it is faithful and full.
- **Role.** Constructive category theory: Yoneda embedding. Builds on YonedaLemma/representables.
- **Counts.** Qed 3 / Admitted 0 / axioms 0
- **Imports.** ToS: stdlib.Category; ToS: stdlib.Functor; ToS: category.SetoidCategory; ToS: category.YonedaLemma
- **E/R/R.** _Elements:_ объекты категории; представимые функторы; морфизмы. _Roles:_ вложение Йонеды как полно-верный функтор C↪[C^op,Set]. _Rules:_ yoneda_embed_mor; верность и полнота. _P4:_ вложение Йонеды конструктивно полно-верно (setoid).
- **Classical counterpart.** The Yoneda embedding and its full faithfulness are classical; NEW: nothing — the setoid formalization (the embedding on morphisms, faithful and full).
- **Tags.** category-theory, yoneda, embedding, fully-faithful, setoid, methods

**Lemmas (4):**

| name | kind | role |
|---|---|---|
| `yoneda_embed_mor` | Definition | вложение Йонеды на морфизмах |
| `yoneda_embed_mor_component` | Lemma | компонентное описание вложения |
| `yoneda_faithful` | Lemma | ★ вложение Йонеды верно |
| `yoneda_full` | Lemma | ★ вложение Йонеды полно |

**Key lemmas (deep):**

- **`yoneda_full`** - Вложение Йонеды полно (всякое естественное преобразование представимых = образ морфизма) — вместе с верностью даёт полно-верность C↪[C^op,Set], конструктивно над сетоидами. Структурное ядро «объекты познаются по морфизмам в них». _(yoneda, full, embedding)_

**Uniqueness - score 2 (methods).** Вложение Йонеды полно-верно конструктивно над сетоидами (верность + полнота).
> _Caveat:_ Полно-верность Йонеды — фундаментальная классика; вклад — setoid-формализация, не новый результат.

---

## #82 - `src/category/YonedaLemma.v` - score 2 (methods)

**The Yoneda lemma over setoids**

- **Topic.** The hom-setoid, the representable functor, the two Yoneda transposes (to/from F x), the roundtrip isomorphisms and uniqueness.
- **Role.** Constructive category theory: the Yoneda lemma. Builds on SetoidCategory and stdlib Category/Functor; FunctorCategory is not imported.
- **Counts.** Qed 3 / Admitted 0 / axioms 0
- **Imports.** ToS: stdlib.Category; ToS: stdlib.Functor; ToS: category.SetoidCategory
- **E/R/R.** _Elements:_ hom-сетоид Hom(x,a); представимый функтор; элементы F x. _Roles:_ лемма Йонеды как естественный изоморфизм Nat(Hom(x,−),F) ≅ F x. _Rules:_ yoneda_to/from; roundtrip = id; единственность. _P4:_ лемма Йонеды конструктивна (setoid), естественный изоморфизм без классики.
- **Classical counterpart.** The Yoneda lemma (Nat(Hom(x,-),F) ~ F x) is classical; NEW: nothing — the setoid formalization (representable functor, the two transposes, roundtrips and uniqueness).
- **Tags.** category-theory, yoneda, representable, setoid, methods

**Lemmas (5):**

| name | kind | role |
|---|---|---|
| `hom_setoid` | Definition | сетоид морфизмов Hom(x,a) |
| `representable` | Definition | представимый функтор Hom(x,−) |
| `yoneda_to/yoneda_from` | Definition | две стороны изоморфизма Йонеды |
| `yoneda_to_from/yoneda_from_to` | Lemma | ★ roundtrip = id (изоморфизм) |
| `yoneda_unique` | Lemma | единственность |

**Key lemmas (deep):**

- **`yoneda_to_from`** - Roundtrip yoneda_to∘yoneda_from=id (и обратно) — устанавливает естественный изоморфизм Nat(Hom(x,−),F)≅F x, сердце леммы Йонеды, конструктивно над сетоидами. Фундамент представимости и вложения Йонеды. _(yoneda-lemma, isomorphism, representable)_

**Uniqueness - score 2 (methods).** Лемма Йонеды (Nat(Hom(x,−),F)≅F x) конструктивно над сетоидами через два транспонирования и roundtrip.
> _Caveat:_ Лемма Йонеды — фундаментальная классика; вклад — setoid-формализация, не новый результат.

---

## #2174 - `src/category/LevelEmbeddingEquivalence.v` - score 2 (methods)

**Neighbouring levels: embed is full, faithful and (above the bottom) essentially surjective; the P1 obstruction lives at identity of the witness**

- **Topic.** embed is full and faithful at every level; the total way down that replaces the witness (RewitnessFunctor); the two round trips are isomorphisms; CatEquiv between Sys(LS L) and Sys(LS (LS L)); no system and no equivalence at the bottom level; an unforgettable system is isomorphic to an embedded one and equal to none; up to identity the image of embed is exactly the forgettable part.
- **Role.** Part XIV, step 1 of the audit (author decision 79-a): replaces the page claim «the level adjunction is not an equivalence because embed is not essentially surjective» by what the formalization proves. Imports note (hand-written, moved from the imports field 2026-12-23): LevelFunctors.v (embed, forget, P1 obstruction) | category/EquivalenceOfCategories.v (CatEquiv, is_full, is_faithful, is_ess_surjective).
- **Counts.** Qed 20 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Eqdep_dec; ToS: TheoryOfSystems_Core_ERR; ToS: SystemMorphism; ToS: UniversePolymorphism; ToS: stdlib.Category; ToS: stdlib.Functor; ToS: SystemCategory; ToS: LevelFunctors; ToS: category.EquivalenceOfCategories
- **E/R/R.** _Elements:_ системы двух соседних уровней; свидетель уровня в критерии системы; морфизмы систем. _Roles:_ embed поднимает систему и сохраняет свидетеля; смена свидетеля (rewitness) опускает систему и ставит свидетелем уровень под ней; изоморфизм сравнивает носитель и предикат; тождество сравнивает ещё и свидетеля. _Rules:_ морфизм — отображение носителей, сохраняющее предикат; свидетель в нём не участвует; у вложенной системы свидетель строго ниже нижнего уровня (P1). _P4:_ свидетель — свободная метка системы (любой уровень ниже); носитель и предикат морфизм обязан уважать; поэтому свидетеля видит тождество и не видит изоморфизм.
- **Classical counterpart.** A full, faithful and essentially surjective functor is an equivalence of categories — classical. NEW: nothing in category theory; the content concerns the ToS level hierarchy: a morphism of systems does not mention the level witness, so neighbouring levels above the bottom are equivalent categories, and the P1 obstruction to forgetting holds at the level of identity of the witness.
- **Tags.** category-theory, levels, equivalence, P1, P3, methods

**Lemmas (16):**

| name | kind | role |
|---|---|---|
| `embed_full/embed_faithful_functor` | Theorem | embed полон и верен на каждом уровне |
| `rewitness_obj/rewitness_mor/RewitnessFunctor` | Definition | спуск со сменой свидетеля, определён на всех системах верхнего уровня |
| `rewitness_obj_elem_eq` | Lemma |  |
| `rewitness_obj_witness` | Lemma |  |
| `up_down_mor` | Definition |  |
| `up_down_inv` | Definition |  |
| `embed_rewitness_iso/rewitness_embed_iso` | Theorem | оба круговых пути — изоморфизмы |
| `down_up_mor` | Definition |  |
| `down_up_inv` | Definition |  |
| `embed_ess_surjective_above_bottom/rewitness_ess_surjective` | Theorem | ★ над дном embed достигает каждой системы с точностью до изоморфизма |
| `level_equiv_above_bottom` | Definition | ★ CatEquiv соседних уровней над дном, с явными обратными |
| `no_system_at_bottom/embed_not_ess_surjective_at_bottom/no_equivalence_at_bottom` | Theorem | на дне систем нет и эквивалентности нет |
| `embed_obj_witness/embed_never_equals_unforgettable/embed_misses_witness_system` | Lemma/Theorem | незабываемая система не равна ни одной вложенной |
| `level_lt_proof_unique/embed_forget_obj_eq/embed_image_is_forgettable_part` | Lemma/Theorem | доказательство порядка уровней единственно; вниз-и-вверх возвращает забываемую систему саму (равенство Лейбница); образ embed с точностью до тождества — ровно забываемая часть |
| `forgettable_not_iso_invariant/P1_obstruction_is_identity_level` | Theorem | ★ забываемость меняется при изоморфизме; обструкция P1 стоит на уровне тождества |
| `level_embedding_synthesis` | Theorem | свод: полон, верен, над дном существенно сюръективен, на дне — нет |

**Key lemmas (deep):**

- **`level_equiv_above_bottom`** - Соседние уровни над дном — эквивалентные категории: embed и спуск со сменой свидетеля образуют CatEquiv, все компоненты — тождественные отображения носителей. Следует из того, что морфизм систем свидетеля не упоминает. _(equivalence, levels)_
- **`P1_obstruction_is_identity_level`** - Система, свидетель которой равен нижнему уровню, незабываема, не равна ни одной вложенной системе и изоморфна вложенной. Обструкция P1 различима тождеством и неразличима изоморфизмом — то же разделение, что P3_strictly_stronger_than_iso, между уровнями. _(P1, P3, identity-vs-isomorphism)_
- **`no_equivalence_at_bottom`** - Между дном и следующим уровнем эквивалентности нет никакой: обратный функтор дал бы систему уровня L1, а таких систем нет. _(bottom-level)_

**Uniqueness - score 2 (methods).** Точная картина сопряжения уровней: над дном соседние уровни эквивалентны как категории; с точностью до тождества образ embed — ровно забываемая часть; частичность forget — свойство тождества свидетеля, изоморфизм его не различает.
> _Caveat:_ Внутреннее уточнение иерархии ToS, не результат теории категорий: всё следует из определения морфизма систем (носитель и предикат без свидетеля). [05.12.2026, Часть XIV, шаг 1, решение автора 79-а: файл создан взамен утверждения страницы 14.4 «сопряжение не эквивалентность: embed не существенно сюръективен»; все утверждения замкнуты по компилятору.]

---

## #2176 - `src/category/ERRCategoryRecord.v` - score 1 (exposition)

**E/R/R as an instance of the record Category: arrows between different objects, the forced bound, rigidity of the seeds and symmetry inside one role**

- **Topic.** ERRArrow A B (a map that lands in the carrier of B and preserves roles and rules), arrow_eq (agreement on the carrier of the source), arrow_id, arrow_comp; ERRCat : Category; the bound is forced: two role-preserving maps without it whose composite breaks the roles; the bounded endomorphisms of foundation/ERRCategory.v are the endomorphism monoid of an object of ERRCat, the automorphisms of foundation/ERRAutomorphism.v are its isomorphisms A -> A; arrows between the seeds: reflexive -> primary -> ternary and none back; roles_distinct gives uniqueness of arrows into the object and rigidity; every nd_to_err object has distinct roles; swap of two elements of one role is a non-identity involutive arrow.
- **Role.** Part XIV, step 3 of the audit (author decision 81-a): gives content to the page claim «E/R/R itself is a category» (foundation/ERRCategory.v had a monoid of bounded endomorphisms per object and two attempts at composition between objects ended by Abort). Also the fact needed for decision 82-a: the number N * N - 1 is not read off from the automorphisms of the seeds.
- **Counts.** Qed 44 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List, PeanoNat, Lia, Bool; ToS: stdlib.Category; ToS: foundation.ERRCategory; ToS: foundation.ERRAutomorphism; ToS: foundation.NestedDistinction
- **E/R/R.** _Elements:_ объекты E/R/R (конечный носитель, назначение ролей, таблица правил); отображения индексов nat -> nat. _Roles:_ стрелка A -> B — отображение, которое попадает в носитель B и сохраняет роли и правила; тождество и композиция; равенство стрелок — совпадение на носителе источника; автоморфизм — обратимая стрелка A -> A. _Rules:_ граница: стрелка попадает в носитель цели — это правило делает композицию возможной; законы категории выполняются с точностью до равенства на носителе. _P4:_ значения отображения вне конечного носителя свободны, поэтому равенство стрелок читает только носитель; попадание в носитель вынуждено — без него композиция двух сохраняющих роли отображений роли нарушает. Есть ли у объекта симметрии, решает назначение ролей: элементы, различённые ролями, переставить нельзя, элементы одной роли — можно.
- **Classical counterpart.** The category of finite labelled (coloured) structures with label-preserving maps; a structure whose points carry pairwise distinct labels is rigid; automorphisms permute points inside one label class — all classical. NEW: nothing in category theory; the content is that E/R/R is now an instance of the record Category with arrows between different objects, that the bound on arrows is forced by a counterexample, and that the automorphisms of the three seed objects, and of every object built from a nested distinction, are trivial.
- **Tags.** category, E/R/R, automorphism, rigidity, exposition
- **Notes.** 24.12.2026 (ответ автора на вопрос 595-А): определение `nd_to_err` перенесено сюда из `src/foundation/ERRGaugeFunctorSynthesis.v` без изменений; файл больше не подключает файл физики. 01.01.2027: файл ERRGaugeFunctorSynthesis.v, названный в этой записи, снят из хранилища 01.01.2027 (второй шаг после снятия ветки физики).

**Lemmas (35):**

| name | kind | role |
|---|---|---|
| `ERRArrow` | Record |  |
| `arrow_eq` | Definition |  |
| `arrow_id` | Definition |  |
| `arrow_comp` | Definition |  |
| `arrow_id_map/arrow_comp_map` | Lemma | отображения тождества и композиции |
| `arrow_eq_refl/_sym/_trans` | Lemma | равенство стрелок — отношение эквивалентности |
| `arrow_comp_compat/arrow_comp_assoc/arrow_id_left/arrow_id_right` | Lemma | композиция уважает равенство; ассоциативность; единичные законы |
| `ERRCat` | Definition | ★ E/R/R — экземпляр записи Category со стрелками между любыми двумя объектами |
| `morphism_of_arrow` | Definition |  |
| `cx_one` | Definition |  |
| `cx_two_roles` | Definition |  |
| `cx_out` | Definition |  |
| `cx_incl` | Definition |  |
| `unbounded_composite_breaks_roles/unbounded_morphisms_do_not_compose` | Theorem | ★ граница вынуждена: два морфизма без границы, композиция которых не является морфизмом |
| `arrow_of_bmor` | Definition |  |
| `bmor_of_arrow` | Definition |  |
| `arrow_of_bmor_map/bmor_of_arrow_map/endo_round_trip_bmor/endo_round_trip_arrow` | Lemma | ограниченные эндоморфизмы прежнего файла и стрелки A -> A — одно и то же |
| `endo_id_agrees/endo_compose_agrees` | Theorem | моноид ограниченных эндоморфизмов — моноид эндоморфизмов объекта в ERRCat |
| `automorphism_is_iso/iso_gives_automorphism` | Theorem | автоморфизмы прежнего файла — в точности изоморфизмы A -> A категории |
| `automorphism_of_iso` | Definition |  |
| `reflexive_into_primary` | Definition |  |
| `primary_into_ternary` | Definition |  |
| `reflexive_into_ternary_map/no_arrow_primary_to_reflexive/no_arrow_ternary_to_primary/seeds_ordered_by_arrows` | Lemma/Theorem | стрелки между семенами: reflexive -> primary -> ternary, обратных нет |
| `roles_distinct` | Definition |  |
| `arrows_into_distinct_roles_unique/distinct_roles_rigid` | Theorem | ★ в объект с попарно различными ролями ведёт не более одной стрелки; такой объект жёсток |
| `primary_roles_distinct/ternary_roles_distinct/reflexive_roles_distinct/seed_automorphisms_trivial` | Lemma/Theorem | у трёх семян роли различны; всякий их автоморфизм — тождество на носителе |
| `identity_roles_distinct/objects_from_distinction_roles_distinct/objects_from_distinction_rigid/automorphisms_of_objects_from_distinction_trivial` | Lemma/Theorem | ★ всякий объект, построенный из вложенного различения (nd_to_err), назначает каждому элементу свою роль; он жёсток, и всякий его автоморфизм тождествен на носителе |
| `nd_to_err` | Definition |  |
| `swap` | Definition |  |
| `generator_count_not_read_from_seed_automorphisms` | Theorem | aut_generator_count 3 = 8 по определению, а автоморфизмы тернарного семени тождественны |
| `swap_left/swap_right/swap_other/swap_involutive/swap_bounded/swap_role` | Lemma | перестановка двух индексов |
| `swap_arrow` | Definition |  |
| `shared_role_gives_symmetry/uniform_pair_has_symmetry/symmetry_stays_within_a_role` | Theorem | ★ два элемента одной роли дают симметрию — нетождественную стрелку, обратную самой себе; симметрия не выходит за пределы роли |
| `err_uniform` | Definition |  |
| `err_category_record_synthesis` | Theorem | свод |

**Key lemmas (deep):**

- **`ERRCat`** - Экземпляр записи Category: объекты — ERRObject, стрелки A -> B — отображения, попадающие в носитель B и сохраняющие роли и правила, равенство — совпадение на носителе источника. Композиция между разными объектами определена, потому что граница первой стрелки помещает её значения в носитель, на котором вторая стрелка сохраняет роли и правила. _(category, E/R/R)_
- **`unbounded_morphisms_do_not_compose`** - Существуют два морфизма без границы (ERRMorphism прежнего файла), композиция отображений которых не является отображением никакого морфизма: первое выводит элемент за носитель, где второе ролей не сохраняет. Граница — вынужденное правило, а не техническая оговорка. _(boundary, counterexample)_
- **`distinct_roles_rigid`** - Если роли элементов носителя попарно различны, всякая стрелка A -> A равна тождественной. Следствия: группы автоморфизмов err_primary, err_ternary, err_reflexive тривиальны (seed_automorphisms_trivial), и тривиальна группа автоморфизмов всякого объекта, построенного из вложенного различения (automorphisms_of_objects_from_distinction_trivial), так что число N * N - 1 из них не считывается. _(rigidity, automorphism)_
- **`shared_role_gives_symmetry`** - Два разных элемента одной роли при правилах, допускающих все пары, дают стрелку, меняющую их местами: она обратна самой себе и не равна тождественной. Симметрия объекта живёт внутри роли. _(symmetry, role)_

**Uniqueness - score 1 (exposition).** E/R/R как экземпляр записи Category со стрелками между разными объектами; вынужденность границы; жёсткость объекта с различными ролями и симметрия внутри одной роли.
> _Caveat:_ Математика классическая (категория конечных размеченных структур; жёсткость при различных метках). Файл закрывает расхождение страницы 14.7 с формализацией: прежний файл давал моноид ограниченных эндоморфизмов на каждом объекте, а не категорию. Группа автоморфизмов семян и всякого объекта, построенного из вложенного различения, тривиальна; связи между группой автоморфизмов и числом N * N - 1 в формализации нет — горизонт. [05.12.2026, Часть XIV, шаг 3, решение автора 81-а; все 63 объявления замкнуты по компилятору.]

---

## #2177 - `src/category/UniverseWall.v` - score 1 (exposition)

**The universe wall of the record Category: functor categories and hom-setoids exclude each other at one pair of levels; with explicit levels the Yoneda embedding is one functor, its target one level up**

- **Topic.** Session of FunctorCat: copresheaf_cat (the functor category into setoids is an object of the record); objects_at_arrow_level, arrows_at_object_level, setoids_at_object_level (the level constraints read off as typings); Fail: the body of hom_setoid of YonedaLemma.v is refused (Cannot enforce Category.u1 <= Setoid.u0 because Setoid.u0 < Category.u1); control: WideSetoid of a fresh level accepts the same body (hom_wide_setoid); Fail: wide setoids as an object level; Fail: all categories as an object level. Explicit levels (universe-polymorphic records LCat, LSet, LFun, LNat, LFunCat, LOp, lhom, lrep; data only): lyoneda — the Yoneda embedding as one functor; lyoneda_two_levels accepted, the same term at one level refused; functor categories alone and hom-setoids alone fit in one level, the category of the receiving setoids does not.
- **Role.** Part XIV, step 4 of the audit (place П5): the page claims about the universe wall (14.2, 14.7) rested on the memory of a deleted file; now the refusal of the compiler is fixed by Fail with controls, and its exact place is named.
- **Counts.** Qed 7 / Admitted 0 / axioms 0
- **Imports.** stdlib.Category (Category); stdlib.Functor (Functor, NatTrans); category.SetoidCategory (Setoid, SetoidCat); category.FunctorCategory (FunctorCat)
- **E/R/R.** _Elements:_ уровни (вселенные) записи Category — уровень объектов и уровень стрелок — и уровень носителей записи Setoid. _Roles:_ три конструкции, каждая связывает эти уровни: SetoidCat (сетоиды — объекты категории), FunctorCat (функторы — объекты, естественные преобразования — стрелки), hom_setoid (стрелки между двумя объектами образуют сетоид). _Rules:_ SetoidCat: уровень носителей сетоидов строго ниже уровня объектов; FunctorCat: уровень стрелок равен уровню объектов; hom_setoid: уровень стрелок не выше уровня носителей сетоидов. Вместе три правила решения не имеют. _P4:_ при одной паре уровней на все категории иначе быть не может — отказ принадлежит компилятору. С уровнями у каждой категории конструкции совместны, и цель вложения Йонеды стоит уровнем выше hom-множеств источника. Стена — цена одного уровня на все категории сразу, то есть совокупности категорий, взятой как одна завершённая. Законы категории живут в Prop и в уровни не входят; полная запись с законами и уровнями — горизонт.
- **Classical counterpart.** Size issues of category theory: the presheaf category of a locally small category is large; there is no category of all categories at its own size; in proof assistants — universe levels and universe polymorphism. All classical. NEW: nothing in category theory; the content is a compiler witness of where exactly the wall of the monomorphic record Category stands, with controls, and a data-level check that explicit levels pass it.
- **Tags.** category, universe, Yoneda, size, exposition

**Lemmas (9):**

| name | kind | role |
|---|---|---|
| `copresheaf_cat/copresheaf_cat_objects/copresheaf_cat_arrows` | Definition/Lemma | в сеансе FunctorCat категория функторов в сетоиды — объект записи Category; её объекты — функторы, стрелки — естественные преобразования |
| `objects_at_arrow_level/arrows_at_object_level/setoids_at_object_level` | Definition | ограничения уровней, прочитанные как типизации |
| `Fail hom_setoid_refused` | Fail | ★ стена: тело hom_setoid из YonedaLemma.v дословно — отказ компилятора (несовместимость уровней) |
| `WideSetoid/hom_wide_setoid/hom_wide_setoid_eq` | Record/Definition/Lemma | контроль: запись собственного уровня то же тело принимает |
| `Fail wide_setoids_at_object_level; Fail categories_at_object_level; categories_one_level_up` | Fail/Definition | сетоиды, принявшие hom-множества, — не объекты категории; совокупность всех категорий — не уровень объектов |
| `LCat/LSet/LSetMor/LSetCat/LFun/LNat/LFunCat/LOp/lhom/lrep` | Record/Definition | записи с выписанными уровнями (данные: объекты, стрелки, равенство стрелок, тождество, композиция) |
| `lyoneda/lyoneda_on_objects/lyoneda_on_arrows` | Definition/Lemma | ★ вложение Йонеды как один функтор C^op -> [C, Set] на данных; что он делает с объектом и со стрелкой |
| `lyoneda_two_levels/lyoneda_two_levels_on_objects; Fail lyoneda_one_level` | Definition/Lemma/Fail | ★ с двумя уровнями принято, с одним — отказ |
| `functor_cat_one_level/hom_one_level/hom_one_level_carrier; Fail setoid_cat_one_level; setoid_cat_two_levels; Fail categories_at_own_level` | Definition/Lemma/Fail | каждое требование порознь умещается в один уровень; категория принимающих сетоидов — нет; совокупность категорий стоит уровнем выше |

**Key lemmas (deep):**

- **`Fail hom_setoid_refused`** - В сеансе, где есть FunctorCat, определение hom-сетоида (тело из YonedaLemma.v) отвергается: «Cannot enforce Category.u1 <= Setoid.u0 because Setoid.u0 < Category.u1». Источники ограничений называет сам компилятор: Setoid.u0 < Category.u0 от SetoidCat, Category.u1 = Category.u0 от FunctorCat. Контроль hom_wide_setoid показывает, что препятствие — только уровень записи Setoid. _(universe, wall, Fail)_
- **`lyoneda`** - С уровнями, выписанными у каждой категории, вложение Йонеды собирается в один функтор (на данных). Его ограничения: v < t <= w — объекты цели стоят строго выше hom-множеств источника. _(universe, Yoneda, levels)_
- **`Fail lyoneda_one_level`** - Тот же терм, у которого все уровни совпадают, отвергается; с двумя уровнями (lyoneda_two_levels) принимается. Точное место отказа — категория сетоидов, принимающих hom-множества (Fail setoid_cat_one_level). _(universe, boundary)_

**Uniqueness - score 1 (exposition).** Свидетель компилятора: стена вселенных мономорфной записи Category стоит между категорией функторов и hom-сетоидами; с выписанными уровнями вложение Йонеды — один функтор (на данных).
> _Caveat:_ Явление классическое (размеры в теории категорий; уровни и полиморфизм по вселенным). Часть II держит только данные — объекты, стрелки, тождество, композицию; законы функтора для вложения с уровнями не доказаны — горизонт. Утверждение «файлы FunctorCategory.v и YonedaLemma.v вместе не загружаются» — запись опыта (05.12.2026), в файле закреплено дословное повторение тела под Fail. [05.12.2026, Часть XIV, шаг 4; все 29 объявлений замкнуты по компилятору; каждый из 6 отказов — несовместимость уровней, проверено снятием Fail.] [06.12.2026: полная запись с законами и уровнями построена — category/YonedaEmbeddingLevels.v, карточка № 2178.]

---

## #2178 - `src/category/YonedaEmbeddingLevels.v` - score 1 (exposition)

**The Yoneda embedding as one law-carrying functor with levels written out: C^op -> [C, Set_v], full and faithful; its target stands one level above the hom-sets of the source**

- **Topic.** Universe-polymorphic copies of the corpus records with their laws: UCat@{u v}, UOp, USetoid@{s}, USetoidMor, USetCat@{s t} (a category with all laws; s < t), UFunctor, UNat, un_eq, un_id, un_vcomp, UFunCat@{u v u' v' w x} (a category with all laws). uhom (hom-setoid at the level of arrows), upost, urep@{u v t} (Hom(x,-) as a functor with laws), upre, uy_mor (precomposition as a natural transformation; naturality = associativity), uyoneda@{u v t w x} — ONE functor UOp C -> UFunCat C USetCat with fmor_compat (uy_compat), identity (uy_id: unit law) and composition (uy_comp: associativity). The Yoneda lemma with levels: uyl_to, uyl_from, uyl_to_from, uyl_from_to, uyl_unique. uyoneda_faithful, uyoneda_full, uyoneda_fully_faithful. Levels: uyoneda_two_levels accepted; Fail: the same term at one level; Fail: urep with its target at the level of arrows. Corpus: of_Category (record Category -> UCat at Category.u0, Category.u1), corpus_yoneda, corpus_yoneda_on_arrows (= cat_comp C y x a g h), corpus_yoneda_fully_faithful; systems_yoneda, systems_yoneda_fully_faithful for SystemCat L.
- **Role.** Part XIV, step by the author's decision 88-b (place П5): category/UniverseWall.v showed the embedding with levels on data only; this file carries the laws. The pages 14.2 and 14.7 named the full law-carrying record a horizon.
- **Counts.** Qed 23 / Admitted 0 / axioms 0
- **Imports.** TheoryOfSystems_Core_ERR (Level, System); stdlib.Category (Category); SystemCategory (SystemCat)
- **E/R/R.** _Elements:_ категория, несущая два своих уровня (объекты, стрелки) вместе с законами; сетоиды данного уровня; функторы; естественные преобразования; категория функторов. _Roles:_ uhom — стрелки из x в a как сетоид уровня стрелок; urep — Hom(x,-), объект категории функторов; uy_mor — предкомпозиция со стрелкой, стрелка категории функторов; uyoneda — один функтор C^op -> [C, Set_v], несущий тождество и композицию. _Rules:_ уровни: v < t <= w — сетоиды, принимающие hom-множества, стоят как объекты строго выше стрелок источника, категория функторов — на этой высоте или выше. Законы: естественность предкомпозиции есть ассоциативность; образ тождества — тождество по закону единицы; образ композиции — композиция по ассоциативности; полнота и верность — вычислением в тождестве (лемма Йонеды). _P4:_ с одним уровнем на все категории вложение отвергается компилятором (Fail). С уровнями у каждой категории оно принимается, и цель стоит ступенью выше источника: «все функторы во все множества» — лестница уровней (процесс), каждая ступень которой — завершённая категория с законами.
- **Classical counterpart.** The Yoneda embedding y : C^op -> [C, Set] is a full and faithful functor (Mac Lane, CWM III.2); size: for a locally small C the functor category into small sets is large. In proof assistants the same is done with universe polymorphism (for example in the category-theory libraries of Coq and Lean). All classical. NEW: nothing in category theory; the content is the law-carrying construction inside this corpus beside its monomorphic record Category, with the level constraints named by the compiler and the refusals fixed by Fail, and the transport to every category of the corpus, the category of systems Sys(L) among them.
- **Tags.** category, universe, Yoneda, functor, levels, exposition

**Lemmas (15):**

| name | kind | role |
|---|---|---|
| `UCat/UOp/USetoid/USetoidMor/USetCat` | Record/Definition | категория и сетоид с уровнями и законами; категория сетоидов уровня s — объекты на уровне t > s |
| `uset_id` | Definition |  |
| `uset_comp` | Definition |  |
| `uset_mor_eq` | Definition |  |
| `UFunctor/UNat/un_eq/un_id/un_vcomp/UFunCat` | Record/Definition | функтор и естественное преобразование с законами; категория функторов с полным набором законов |
| `un_id_natural/un_vcomp_natural` | Lemma | естественность тождественного преобразования и вертикальной композиции |
| `uhom/upost/urep; urep_compat/urep_id/urep_comp` | Definition/Lemma | hom-сетоид; Hom(x,-) как функтор с тремя законами |
| `upre/uy_mor; uy_natural` | Definition/Lemma | предкомпозиция как естественное преобразование; естественность = ассоциативность |
| `uy_compat/uy_id/uy_comp` | Lemma | три закона функтора для вложения: согласованность с равенством, тождество, композиция |
| `uyoneda` | Definition | ★ вложение Йонеды как ОДИН функтор C^op -> [C, Set_v] со всеми законами |
| `uyl_to/uyl_from; uyl_from_natural/uyl_to_from/uyl_from_to/uyl_unique/uy_mor_is_uyl_from` | Definition/Lemma | лемма Йонеды с уровнями: два отображения взаимно обратны; преобразование определено значением в тождестве |
| `uyoneda_faithful/uyoneda_full/uyoneda_fully_faithful` | Theorem | ★ вложение верно и полно |
| `uyoneda_on_objects/uyoneda_two_levels/uyoneda_two_levels_on_arrows; Fail uyoneda_one_level; Fail urep_at_arrow_level` | Lemma/Definition/Fail | ★ с двумя уровнями принято; с одним — отказ; место отказа — цель Hom(x,-) на уровне самих стрелок |
| `of_Category/corpus_yoneda/corpus_yoneda_on_arrows/corpus_yoneda_fully_faithful` | Definition/Lemma/Theorem | перенос на каждую категорию корпуса (запись Category): на стрелках — cat_comp C y x a g h |
| `systems_yoneda/systems_yoneda_on_objects/systems_yoneda_fully_faithful` | Definition/Lemma/Theorem | категория систем Sys(L) каждого уровня: стрелки T -> S и естественные преобразования Hom(S,-) => Hom(T,-) соответствуют друг другу |

**Key lemmas (deep):**

- **`uyoneda`** - Один функтор UOp C -> UFunCat C USetCat. Ограничения уровней, названные компилятором: v < t, t <= w, u <= w, v <= w, u <= x, v <= x. Законы функтора — отдельные леммы: uy_compat, uy_id (закон единицы), uy_comp (ассоциативность); естественность компонент — uy_natural (ассоциативность). _(Yoneda, functor, universe, levels)_
- **`uyoneda_fully_faithful`** - Стрелки y -> x и естественные преобразования Hom(x,-) => Hom(y,-) соответствуют друг другу с точностью до равенств двух категорий. Доказательство — лемма Йонеды с уровнями (uyl_to_from, uyl_from_to): прообраз преобразования — его значение в тождестве. _(Yoneda, full, faithful)_
- **`Fail uyoneda_one_level`** - Тот же терм с одним уровнем отвергается: «Cannot enforce u < u». Точное место — urep с целью на уровне стрелок (Fail urep_at_arrow_level: «Cannot enforce v < v»). _(universe, boundary, Fail)_
- **`systems_yoneda_fully_faithful`** - Экземпляр для SystemCat L: система определена стрелками из неё. Получено подстановкой категории систем в corpus_yoneda_fully_faithful; для L = L1 утверждение пусто (систем на дне нет). _(systems, Yoneda, instance)_

**Uniqueness - score 1 (exposition).** Вложение Йонеды собрано как один функтор с законами и уровнями рядом с мономорфной записью Category корпуса; ограничения уровней названы компилятором, отказы закреплены командой Fail; результат перенесён на каждую категорию корпуса и на категорию систем каждого уровня.
> _Caveat:_ Математика классическая (вложение Йонеды полно и верно; категория предпучков велика); в библиотеках теории категорий для систем доказательств то же делается полиморфизмом по вселенным. Записи файла — собственные копии с уровнями; общий Record Category корпуса остался мономорфным, и для него стена стоит по-прежнему (category/UniverseWall.v). Совпадение на стрелках с yoneda_embed_mor корпуса (reflexivity) и загрузка файла рядом с каждой из двух сторон стены — записи опыта (06.12.2026), в файле их нет. Естественность вложения по C и бикатегория категорий с уровнями — горизонт. [06.12.2026, Часть XIV, шаг по решению автора 88-б; все объявления замкнуты по компилятору; оба отказа — несовместимость уровней, проверено снятием Fail.]

---

## #2192 - `src/category/AdjunctionCompleteness.v` - score 2 (methods)

**Complete constructive adjunction theory: Hom-bijection equivalence, uniqueness of adjoints up to NaturalIso, composition, full finite RAPL/LAPL, and the monad induced by an adjunction**

- **Topic.** is_natural_adjunction (triangles + unit_natural + counit_natural), equivalence with HomAdjBijection, uniqueness of right and left adjoints up to unique unit-compatible NaturalIso (right_adjoint_unique_up_to_nat_iso, left_adjoint_unique_up_to_nat_iso), composition of adjunctions, non-trivial corpus instance level_adj_is_natural_adjunction (from LevelForgetFunctor.v), RAPL for binary products and equalizers and LAPL for initial objects and binary coproducts, CatMonad and monad_of_adjunction with stdlib.Monad bridge on TypeCat.
- **Role.** Closes four explicit horizons of Part XIV Chapters 14.4 and 14.5 (uniqueness of right adjoints up to NaturalIso; general finite RAPL beyond terminal objects; every adjunction induces a monad; non-trivial corpus Adjunction witness via LevelAdj L).
- **Counts.** Qed 38 / Admitted 0 / axioms 0
- **Imports.** TheoryOfSystems_Core_ERR, SystemCategory, LevelFunctors, LevelForgetFunctor; stdlib.Category, stdlib.Functor, stdlib.Adjunction, stdlib.Monad; category.FunctorCategory, category.NaturalIsomorphism, category.RightAdjointPreservesLimits; category.SetoidCategory, category.SetoidProducts, category.SetoidCoproducts, category.SetoidEqualizers
- **E/R/R.** _Elements:_ категории C, D, E; функторы F, G; естественные преобразования единицы и коединицы; биекции транспонирования phi и psi; конусы произведений и уравнителей; категорные монады (T, eta, mu). _Roles:_ левый сопряжённый F — сохраняющий копределы; правый сопряжённый G — сохраняющий пределы; сопряжённый переход theta — канонический естественный изоморфизм единственности; T = G . F — эндофунктор индуцированной монады. _Rules:_ треугольные тождества + естественность единицы и коединицы равносильны естественной биекции Hom_D(F c, d) ~ Hom_C(c, G d); правый и левый сопряжённые единственны с точностью до NaturalIso; правые сопряжённые сохраняют произведения и уравнители, левые — инициальные объекты и копроизведения; всякое естественное сопряжение индуцирует CatMonad. _P4:_ все универсальные медиаторы и переходы между сопряжёнными выписаны конечными композициями над сетоидным равенством стрелок cat_mor_eq без аксиом выбора, исключённого третьего и функциональной экстенсиональности (все 58 объявлений замкнуты).
- **Classical counterpart.** Equivalence of unit-counit adjunctions and natural Hom-set bijections, uniqueness of right and left adjoints up to canonical natural isomorphism, composition of adjunctions, general preservation of limits by right adjoints (RAPL: products, equalizers) and colimits by left adjoints (LAPL: initial objects, coproducts), and the monad (G . F, eta, G eps F) induced by an adjunction (Mac Lane, CWM Ch. IV, VI) are classical category theory. NEW: constructive setoid-category formalization over the corpus Record Category / Record Adjunction with 0 axioms, bridging LevelForgetFunctor.LevelAdj L and stdlib/Monad.v.
- **Tags.** category-theory, adjunction, RAPL, monad, natural-isomorphism, methods

**Lemmas (58):**

| name | kind | role |
|---|---|---|
| `counit_natural` | Definition | естественность коединицы сопряжения eps : F . G => id_D |
| `is_natural_adjunction` | Definition | полное категорное сопряжение: треугольные тождества и естественность единицы и коединицы |
| `id_adjunction_counit_natural` | Lemma | коединица тождественного сопряжения естественна |
| `id_is_natural_adjunction` | Theorem | тождественное сопряжение удовлетворяет is_natural_adjunction |
| `adj_unit_nt` | Definition | упаковка естественной единицы сопряжения в запись NatTrans |
| `adj_counit_nt` | Definition | упаковка естественной коединицы сопряжения в запись NatTrans |
| `adj_phi` | Definition | правое транспонирование Hom_D(F c, d) -> Hom_C(c, G d) |
| `adj_psi` | Definition | левое транспонирование Hom_C(c, G d) -> Hom_D(F c, d) |
| `adj_phi_compat` | Lemma | правое транспонирование уважает равенство морфизмов cat_mor_eq |
| `adj_psi_compat` | Lemma | левое транспонирование уважает равенство морфизмов cat_mor_eq |
| `adj_phi_psi` | Lemma | круговой обход phi (psi g) == g из естественности единицы и правого треугольника |
| `adj_psi_phi` | Lemma | двойственный круговой обход psi (phi f) == f из естественности коединицы и левого треугольника |
| `adj_phi_natural_left` | Lemma | естественность правого транспонирования по левому аргументу c |
| `adj_phi_natural_right` | Lemma | естественность правого транспонирования по правому аргументу d |
| `adj_psi_natural_right` | Lemma | естественность левого транспонирования по правому аргументу d |
| `adj_psi_natural_left` | Lemma | естественность левого транспонирования по левому аргументу c |
| `HomAdjBijection` | Record | запись естественной биекции Hom-множеств Hom_D(F c, d) ~ Hom_C(c, G d) |
| `hom_bijection_of_adj` | Definition | построение естественной биекции Hom-множеств по естественному сопряжению |
| `adj_from_hom_bijection` | Definition | восстановление записи Adjunction по естественной биекции Hom-множеств |
| `hab_phi_as_unit` | Lemma | представление правого транспонирования через единицу G f . eta_c |
| `hab_psi_as_counit` | Lemma | представление левого транспонирования через коединицу eps_d . F g |
| `adj_from_hom_bijection_valid` | Theorem | ★ эквивалентность двух определений сопряжения: биекция Hom-множеств даёт is_natural_adjunction |
| `right_adj_mate_comp` | Definition | компонента канонического сопряжённого перехода G1 d -> G2 d между двумя правыми сопряжёнными |
| `right_adj_mate_natural` | Lemma | естественность канонического перехода между двумя правыми сопряжёнными к F |
| `right_adj_mate_left_inv` | Lemma | взаимная обратимость канонических переходов между двумя правыми сопряжёнными |
| `right_adj_mate_compat_unit` | Lemma | согласованность канонического изоморфизма правых сопряжённых с единицами eta1 и eta2 |
| `right_adjoint_unique_up_to_nat_iso` | Theorem | ★ единственность правого сопряжённого с точностью до единственного естественного изоморфизма, согласованного с единицами |
| `left_adj_mate_comp` | Definition | компонента канонического перехода F1 c -> F2 c между двумя левыми сопряжёнными к G |
| `left_adj_mate_natural` | Lemma | естественность канонического перехода между двумя левыми сопряжёнными |
| `left_adj_mate_left_inv` | Lemma | взаимная обратимость канонических переходов между двумя левыми сопряжёнными |
| `left_adjoint_unique_up_to_nat_iso` | Theorem | ★ единственность левого сопряжённого с точностью до естественного изоморфизма |
| `compose_hom_bijection` | Definition | композиция естественных биекций Hom-множеств для последовательных пар функторов |
| `compose_adjunction` | Definition | композиция двух естественных сопряжений (F2 . F1) -\| (G1 . G2) |
| `compose_adjunction_valid` | Theorem | ★ композиция двух естественных сопряжений снова есть естественное сопряжение |
| `level_adj_is_natural_adjunction` | Theorem | ★ нетривиальный экземпляр корпуса: межуровневое сопряжение LevelAdj L удовлетворяет is_natural_adjunction |
| `forget_functor_preserves_terminal` | Corollary | функтор забывания уровня ForgetFunctor L сохраняет терминальные объекты |
| `is_binary_product` | Definition | общекатегорное универсальное свойство бинарного произведения |
| `is_equalizer` | Definition | общекатегорное универсальное свойство уравнителя параллельной пары стрелок |
| `is_binary_coproduct` | Definition | общекатегорное универсальное свойство бинарного копроизведения |
| `setoid_has_binary_products` | Lemma | бинарные произведения в SetoidCat удовлетворяют общему определению is_binary_product |
| `setoid_has_equalizers` | Lemma | уравнители в SetoidCat удовлетворяют общему определению is_equalizer |
| `setoid_has_binary_coproducts` | Lemma | бинарные копроизведения в SetoidCat удовлетворяют общему определению is_binary_coproduct |
| `right_adjoint_preserves_products` | Theorem | ★ RAPL для произведений: всякий правый сопряжённый сохраняет бинарные произведения |
| `right_adjoint_preserves_equalizers` | Theorem | ★ RAPL для уравнителей: всякий правый сопряжённый сохраняет уравнители |
| `left_adjoint_preserves_initial` | Theorem | ★ LAPL для инициальных объектов: всякий левый сопряжённый сохраняет инициальные объекты |
| `left_adjoint_preserves_coproducts` | Theorem | ★ LAPL для копроизведений: всякий левый сопряжённый сохраняет бинарные копроизведения |
| `embed_to_forgettable_preserves_initial` | Corollary | функтор вложения в забываемую подкатегорию сохраняет инициальные системы |
| `CatMonad` | Record | запись категорной монады (эндофунктор T, единица eta, умножение mu и три закона монады) на произвольной категории |
| `adj_monad_mu_natural` | Lemma | естественность умножения mu_c = G(eps_{F c}) индуцированной монады |
| `adj_monad_left_unit` | Lemma | закон левой единицы mu_c . eta_{T c} == id_{T c} из правого треугольника сопряжения |
| `adj_monad_right_unit` | Lemma | закон правой единицы mu_c . T(eta_c) == id_{T c} из левого треугольника сопряжения |
| `adj_monad_assoc` | Lemma | ассоциативность умножения mu_c . T(mu_c) == mu_c . mu_{T c} из естественности коединицы |
| `monad_of_adjunction` | Definition | ★ всякое естественное сопряжение индуцирует категорную монаду (G . F, eta, G eps F) |
| `level_system_monad` | Definition | конкретная категорная монада на SystemCat L, индуцированная сопряжением LevelAdj L |
| `level_system_monad_on_objects` | Theorem | индуцированная уровневая монада тождественна на объектах SystemCat L |
| `stdlib_monad_of_typecat_monad` | Definition | перевод всякой категорной монады на TypeCat в вычислительную запись Monad (return/bind) из stdlib/Monad.v |
| `adjunction_on_typecat_yields_stdlib_monad` | Theorem | всякое естественное сопряжение с базой TypeCat порождает экземпляр stdlib.Monad |
| `adjunction_completeness_synthesis` | Theorem | сводная теорема полноты теории сопряжений, RAPL и индуцированных монад |

**Key lemmas (deep):**

- **`right_adjoint_unique_up_to_nat_iso`** - Любые два правых сопряжённых G1, G2 к одному функтору F канонически естественно изоморфны в категории функторов [D, C], причём изоморфизм единствен при условии согласованности с единицами сопряжений. Закрывает горизонт сноски 1 Главы 14.5. _(adjunction, uniqueness, natural-isomorphism)_
- **`right_adjoint_preserves_products`** - Всякий правый сопряжённый при естественных единице и коединице сохраняет бинарные произведения (а вместе с right_adjoint_preserves_equalizers и терминалом из RightAdjointPreservesLimits.v — весь базис конечных пределов). Закрывает горизонт общего RAPL Главы 14.5. _(RAPL, products, limits)_
- **`monad_of_adjunction`** - Всякое естественное сопряжение F -\| G на произвольной категории C индуцирует категорную монаду (G . F, eta, G eps F) со всеми тремя законами; на TypeCat она переводится в запись stdlib.Monad без функциональной экстенсиональности. Закрывает горизонт раздела 14.5.3. _(monad, adjunction, kleisli)_
- **`level_adj_is_natural_adjunction`** - Межуровневое сопряжение LevelAdj L : EmbedToForgettable L -\| ForgetFunctor L из LevelForgetFunctor.v удовлетворяет полному набору условий is_natural_adjunction, давая нетривиальный экземпляр для RAPL, LAPL и индуцированной монады уровней. _(levels, adjunction, instance)_

**Uniqueness - score 2 (methods).** Новое в корпусе: замкнута конструктивная теория сопряжений над сетоид-категориями — эквивалентность с биекцией Hom-множеств, единственность правого и левого сопряжённых с точностью до NaturalIso, композиция, общий конечный RAPL/LAPL и вывод категорной и вычислительной монады из произвольного сопряжения с инстанцированием на LevelAdj L.
> _Caveat:_ Теоремы классической теории категорий (Маклейн, CWM IV и VI). Запись stdlib.Adjunction корпуса оставлена без изменений для обратной совместимости; естественность единицы и коединицы выражена явным предикатом is_natural_adjunction. Все 58 объявлений замкнуты по Print Assumptions (0 аксиом). Приёмка 15.12.2026 (311-а): монада сопряжения LevelAdj на объектах тождественна (level_system_monad_on_objects); заключение adjunction_on_typecat_yields_stdlib_monad называет только конструктор типов монады, связь операций с сопряжением в формулировку не входит.

---

## #2193 - `src/category/EquivalenceAndGalois.v` - score 2 (methods)

**Interchange law, transitivity of CatEquiv (multi-step ToS level tower), and genuine Adjunction instances for Galois correspondences**

- **Topic.** whisker_left/right, horiz_comp_nat_trans, nat_trans_interchange; equiv_F_faithful, equiv_F_full, equiv_trans; iter_LS, level_tower_equiv, any_two_nonbottom_levels_equivalent, bottom_isolated_from_entire_tower; PreorderCat, GaloisConnection, preorder_adjunction_iff_galois; q23_galois_adjunction with iso characterization on the 5 V4-subgroups and intermediate subfields; counterexamples F_obj_not_monotone_on_geom_coarser / geom_coarser_GF_fails_for_length_one and repaired defect_length_galois_adjunction.
- **Role.** Closes three explicit horizons of Part XIV Chapters 14.4 and 14.5 (transitivity of CatEquiv; packaging the Q[sqrt 2, sqrt 3]/Q Galois correspondence as an Adjunction record; diagnosing and completing the Geometry-Gauge order adjunction).
- **Counts.** Qed 31 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Lqa, Lia, List, Bool; TheoryOfSystems_Core_ERR, SystemCategory, LevelFunctors; stdlib.Category, stdlib.Functor, stdlib.Adjunction; category.FunctorCategory, category.NaturalIsomorphism, category.RightAdjointPreservesLimits, category.EquivalenceOfCategories, category.IdentityEquivalence, category.LevelEmbeddingEquivalence, category.AdjunctionCompleteness; algebra.GaloisQ23, algebra.FieldQ23, algebra.GaloisCorrespondenceQ23; process.ProcessGeomCategory, process.ProcessGaugeCategory, process.ProcessGeomGaugeFunctor, process.ProcessGGGalois
- **E/R/R.** _Elements:_ естественные преобразования; эквивалентности категорий CatEquiv; башня уровней iter_LS k (LS L); предпорядки подмножеств поля Q[sqrt 2, sqrt 3] и группы V4; рациональные дефекты калибровки d >= 0 и пороги эффективной длины 0 < w <= 1. _Roles:_ horiz_comp_nat_trans — двумерная склейка преобразований; equiv_trans — транзитивная склейка эквивалентностей; PreorderCat — тонкая категория порядка; q23_galois_adjunction и defect_length_galois_adjunction — связи Галуа как записи Adjunction. _Rules:_ закон обмена вертикальной и горизонтальной композиций; всякий функтор CatEquiv полон, верен и существенно сюръективен; CatEquiv транзитивно, поэтому все наддонные уровни Sys(LS^k(LS L)) попарно эквивалентны, а дно L1 изолировано; связь Галуа равносильна сопряжению между PreorderCat. _P4:_ эквивалентность уровней проводится индукцией на любое конечное число шагов k без образования завершённого предела по всем уровням; в PreorderCat равенство параллельных стрелок несёт само отношение порядка po_le (без литерала True), и все 59 объявлений замкнуты за 0 аксиом.
- **Classical counterpart.** Whiskering, horizontal composition and the 2-categorical interchange law of natural transformations; fullness, faithfulness and transitivity of category equivalences; thin preorder categories and the correspondence between monotone Galois connections and categorical adjunctions (Mac Lane, CWM II.5, IV.4, IV.5) are classical. NEW: multi-step constructive equivalence across the entire non-bottom ToS level tower Sys(LS L) ~= Sys(LS^k(LS L)), explicit Adjunction packaging of the Q[sqrt 2, sqrt 3]/Q Galois correspondence from Part XI, and machine-checked counterexamples + scalar Galois repair for ProcessGGGalois.v.
- **Tags.** category-theory, equivalence, Galois-connection, adjunction, levels, methods

**Lemmas (59):**

| name | kind | role |
|---|---|---|
| `whisker_left` | Definition | левый вискеринг естественного преобразования функтором H |
| `whisker_right` | Definition | правый вискеринг естественного преобразования предкомпозицией с функтором F |
| `horiz_comp_nat_trans` | Definition | горизонтальная композиция естественных преобразований beta * alpha |
| `horiz_comp_alt` | Lemma | эквивалентная запись горизонтальной композиции в противоположном порядке обхода квадрата |
| `horiz_comp_id` | Lemma | горизонтальная композиция тождественных преобразований равна тождественному |
| `nat_trans_interchange` | Theorem | ★ двумерный закон обмена между вертикальной и горизонтальной композициями естественных преобразований |
| `equiv_unit_retract_mor` | Lemma | восстановление стрелки f через единицу эквивалентности: eta_inv_b . G(F f) . eta_a == f |
| `equiv_F_faithful` | Theorem | прямой функтор всякой эквивалентности категорий CatEquiv верен |
| `equiv_G_faithful` | Lemma | обратный функтор всякой эквивалентности категорий CatEquiv верен |
| `equiv_F_full` | Theorem | прямой функтор всякой эквивалентности категорий CatEquiv полон |
| `equiv_F_full_faithful_ess_surj` | Theorem | ★ всякий функтор эквивалентности CatEquiv одновременно полон, верен и существенно сюръективен |
| `equiv_trans_unit` | Definition | единица композиции двух эквивалентностей категорий |
| `equiv_trans_unit_inv` | Definition | обратное естественное преобразование к единице композиции эквивалентностей |
| `equiv_trans_unit_sect` | Lemma | первое круговое тождество единицы склеенной эквивалентности |
| `equiv_trans_unit_retr` | Lemma | второе круговое тождество единицы склеенной эквивалентности |
| `equiv_trans` | Definition | ★ транзитивность (склейка) эквивалентностей категорий CatEquiv C D -> CatEquiv D K -> CatEquiv C K |
| `iter_LS` | Fixpoint | конечная итерация конструктора уровней LS^k L |
| `level_tower_equiv` | Definition | ★ конструктивная эквивалентность категорий Sys(LS L) и Sys(LS^k(LS L)) для любого числа шагов k |
| `any_two_nonbottom_levels_equivalent` | Theorem | любые два наддонных уровня иерархии систем ToS эквивалентны как категории |
| `bottom_isolated_from_entire_tower` | Theorem | донный уровень Sys(L1) не эквивалентен ни одному наддонному уровню иерархии |
| `Preorder` | Record | запись предпорядка (носитель, рефлексивность и транзитивность отношения po_le) |
| `op_preorder` | Definition | двойственный предпорядок с обращённым направлением неравенства |
| `PreorderCat` | Definition | тонкая категория предпорядка с равенством параллельных стрелок po_le |
| `PreorderFunctor` | Definition | функтор между категориями предпорядков из монотонного отображения |
| `preorder_iso_iff` | Lemma | изоморфизм в PreorderCat равносилен двустороннему неравенству x <= y и y <= x |
| `GaloisConnection` | Record | запись монотонной связи Галуа f x <= y <-> x <= g y между предпорядками |
| `galois_unit` | Lemma | неравенство единицы связи Галуа x <= g(f x) |
| `galois_counit` | Lemma | неравенство коединицы связи Галуа f(g y) <= y |
| `galois_left_monotone` | Lemma | вывод монотонности левого отображения из эквивалентности Галуа |
| `galois_right_monotone` | Lemma | вывод монотонности правого отображения из эквивалентности Галуа |
| `galois_to_adjunction` | Definition | упаковка произвольной связи Галуа в запись Adjunction между PreorderCat |
| `galois_to_adjunction_valid` | Theorem | всякая связь Галуа даёт полное естественное сопряжение is_natural_adjunction |
| `adjunction_to_galois` | Definition | извлечение связи Галуа из произвольного сопряжения между категориями предпорядков |
| `preorder_adjunction_iff_galois` | Theorem | ★ двусторонняя эквивалентность: связь Галуа между предпорядками <-> запись Adjunction |
| `FieldPredPreorder` | Definition | предпорядок подмножеств поля Q[sqrt 2, sqrt 3] по теоретико-множественному включению |
| `GroupPredOpPreorder` | Definition | двойственный предпорядок подмножеств группы Клейна V4 по обратному включению |
| `q23_galois_connection` | Definition | связь Галуа Stab -\| FixP для биквадратичного расширения Q[sqrt 2, sqrt 3]/Q |
| `q23_galois_adjunction` | Definition | ★ соответствие Галуа Q[sqrt 2, sqrt 3]/Q, упакованное в экземпляр записи Adjunction |
| `q23_galois_is_natural_adjunction` | Theorem | сопряжение Галуа q23_galois_adjunction удовлетворяет is_natural_adjunction |
| `q23_counit_iso_on_subgroups` | Theorem | на всех пяти подгруппах V4 коединица сопряжения Галуа является категорным изоморфизмом |
| `q23_unit_iso_on_subfields` | Theorem | на промежуточных подалгебрах с решённой принадлежностью sqrt 2, sqrt 3, sqrt 6 единица сопряжения Галуа — изоморфизм |
| `F_obj_not_monotone_on_geom_coarser` | Theorem | ★ контрпример: F_obj из ProcessGGGalois.v не монотонен из geom_coarser в gauge_more_trivial при смене числа вершин |
| `one_self_loop_geom` | Definition | одновершинная геометрия с одной петлей заданной положительной длины |
| `one_pos_Q` | Lemma | положительность рациональной единицы 0 < 1 |
| `F_obj_not_monotone_same_vertices` | Theorem | контрпример немонотонности F_obj при фиксированном числе вершин и добавлении ребра |
| `geom_coarser_GF_fails_for_length_one` | Theorem | опровержение буквального неравенства geom_coarser G (G_obj (F_obj G)) при длине ребра 1 <> 1/2 |
| `QDefect` | Definition | тип неотрицательных рациональных дефектов калибровочной связи d >= 0 |
| `QEffScale` | Definition | тип рациональных порогов эффективной длины ребра 0 < w <= 1 |
| `DefectPreorder` | Definition | предпорядок дефектов калибровки (меньший дефект = более тривиальная калибровка) |
| `EffScaleOpPreorder` | Definition | обратный предпорядок порогов эффективной длины (большая длина = более плоский масштаб) |
| `eff_length_of_defect_bounds` | Lemma | оценка эффективной длины 0 < 1/(1+d) <= 1 при d >= 0 |
| `defect_of_scale_nonneg` | Lemma | неотрицательность обратного дефекта (1-w)/w >= 0 при 0 < w <= 1 |
| `defect_to_scale` | Definition | отображение эффективной длины d \|-> 1/(1+d) на QDefect -> QEffScale |
| `scale_to_defect` | Definition | обратное пороговое отображение w \|-> (1-w)/w на QEffScale -> QDefect |
| `defect_scale_galois_iff` | Lemma | закон связи Галуа w <= 1/(1+d) <-> d <= (1-w)/w над Q |
| `defect_length_galois_connection` | Definition | невырожденная связь Галуа между дефектом калибровки и порогом эффективной длины |
| `defect_length_galois_adjunction` | Definition | ★ геометро-калибровочная пара «дефект — эффективная длина» как экземпляр записи Adjunction |
| `defect_length_galois_is_natural_adjunction` | Theorem | сопряжение defect_length_galois_adjunction удовлетворяет is_natural_adjunction |
| `equivalence_and_galois_synthesis` | Theorem | сводная теорема о склейке эквивалентностей, башне уровней и сопряжениях Галуа |

**Key lemmas (deep):**

- **`equiv_trans`** - Конструктивная склейка двух эквивалентностей CatEquiv C D и CatEquiv D K с явно выписанными обратными преобразованиями единицы и коединицы. Закрывает горизонт сноски 8 Главы 14.4. _(equivalence, transitivity, constructive)_
- **`any_two_nonbottom_levels_equivalent`** - Следствие equiv_trans и level_equiv_above_bottom: любые два наддонных уровня иерархии систем Sys(LS^m(LS L)) и Sys(LS^n(LS L)) эквивалентны как категории, тогда как донный уровень Sys(L1) не эквивалентен ни одному из них (bottom_isolated_from_entire_tower). _(levels, tower, equivalence)_
- **`q23_galois_adjunction`** - Соответствие Галуа Stab -\| FixP для биквадратичного поля Q[sqrt 2, sqrt 3]/Q из Части XI оформлено как экземпляр записи Adjunction (is_natural_adjunction), единица и коединица которого становятся изоморфизмами на 5 подгруппах V4 и 5 промежуточных подполях. Закрывает горизонт Главы 14.5. _(Galois, adjunction, V4, poset)_
- **`F_obj_not_monotone_on_geom_coarser`** - Машинно проверенная диагностика ProcessGGGalois.v: функтор F_obj не монотонен из geom_coarser в gauge_more_trivial при изменении графа, а geom_coarser G (G_obj (F_obj G)) нарушается при длине ребра 1 <> 1/2; рядом построено точное монотонное сопряжение Галуа defect_length_galois_adjunction для закона эффективной длины 1/(1+d). _(geometry-gauge, Galois, counterexample, calibration)_

**Uniqueness - score 2 (methods).** Новое в корпусе: доказаны закон обмена естественных преобразований, полнота/верность и транзитивность CatEquiv со сквозной эквивалентностью всех наддонных уровней Sys(LS^k(LS L)), построены категории предпорядков и экземпляры Adjunction для соответствия Галуа Q[sqrt 2, sqrt 3]/Q и пары «калибровочный дефект — эффективная длина» (с контрпримерами немонотонности F_obj при меняющемся графе).
> _Caveat:_ Общая теория склейки эквивалентностей и связей Галуа как сопряжений между предпорядками классическая. В теореме q23_unit_iso_on_subfields посылки разрешимости принадлежности корней r2, r3, r6 передаются явно (как и в GaloisCorrespondenceQ23.intermediate_closed), чтобы не привлекать закон исключённого третьего. Все 59 объявлений замкнуты по Print Assumptions (0 аксиом). Приёмка 15.12.2026 (311-а): geom_coarser_GF_fails_for_length_one — о петле длины 1; общий случай (длина ребра, отличная от 1/2) не сформулирован. Пара «дефект — эффективная длина» — сопряжение предпорядков рациональных чисел, а не категорий QGeometry и GaugeConfig.

---

## #2194 - `src/category/SetoidToposCalibration.v` - score 2 (methods)

**Pullbacks, 0-axiom epi / regular-mono image factorization, classification of regular monomorphisms by Omega, and exact Unique-Choice balance calibration of SetoidCat**

- **Topic.** is_pullback, pullback_from_product_and_equalizer, setoid_has_pullbacks, classifier_square_is_pullback; setoid_mono_iff_reflects_eq, setoid_epi_iff_surj (via omega_setoid, 0 axioms); im_setoid, im_factorization_commutes, im_surj_is_epi, im_incl_is_regular_mono; regular_mono_iff_classified_by_omega; is_balanced, SetoidUniqueChoice (local Prop premise), setoid_balanced_iff_unique_choice, unique_choice_classifies_all_monos.
- **Role.** Closes the finite-limit pullback horizon of Chapter 14.6 and replaces the inaccurate "missing image factorization" explanation in Chapters 14.6 and 14.7 with a precise 0-axiom theorem calibration.
- **Counts.** Qed 26 / Admitted 0 / axioms 0
- **Imports.** stdlib.Category; category.SetoidCategory, category.SetoidProducts, category.SetoidEqualizers, category.SetoidClassifier, category.AdjunctionCompleteness
- **E/R/R.** _Elements:_ коспаны f : A -> D, g : B -> D и декартовы квадраты; мономорфизмы, эпиморфизмы, регулярные мономорфизмы и биморфизмы в SetoidCat; подсетоиды-образы im_setoid; функциональные отношения R. _Roles:_ setoid_pullback — расслоённое произведение; im_setoid — канонический безаксиомный образ стрелки; omega_setoid — классификатор регулярных подобъектов; SetoidUniqueChoice — локальная посылка извлечения морфизма-свидетеля. _Rules:_ бинарные произведения и уравнители дают все декартовы квадраты; в SetoidCat за 0 аксиом всякая стрелка факторизуется в эпиморфизм и регулярный мономорфизм, а omega_setoid классифицирует в точности регулярные мономорфизмы; сбалансированность SetoidCat равносильна посылке SetoidUniqueChoice. _P4:_ вырезание образа {a : A \| exists x, f x ~ a} происходит на уровне Prop и не требует аксиом; обращение биморфизма M ->> Im(m) требует перехода от единственного существования в Prop к функции носителей в Type — ровно граница извлечения свидетеля (все 40 объявлений замкнуты за 0 глобальных аксиом).
- **Classical counterpart.** Construction of pullbacks from binary products and equalizers, image factorization, characterization of regular monomorphisms via the subobject classifier, and the equivalence between internal unique choice and balance / full subobject classification in setoid pretoposes/toposes (Hofmann 1995; Palmgren & Wilander 2014) are known in category theory and constructive type theory. NEW: explicit 0-axiom formalization in the corpus SetoidCat sharpening the boundary diagnosis of Chapters 14.6 and 14.7.
- **Tags.** category-theory, topos, setoid, pullback, image-factorization, unique-choice, methods

**Lemmas (44):**

| name | kind | role |
|---|---|---|
| `is_pullback` | Definition | общекатегорное универсальное свойство декартова квадрата (pullback) |
| `pullback_from_product_and_equalizer` | Theorem | ★ в произвольной категории бинарное произведение и уравнитель склеиваются в декартов квадрат |
| `pullback_of_mono_is_mono` | Lemma | устойчивость мономорфизмов при взятии декартова квадрата в произвольной категории |
| `setoid_pullback` | Definition | конструктивный декартов квадрат в SetoidCat через произведение и уравнитель |
| `setoid_pullback_fst` | Definition | первая проекция декартова квадрата в SetoidCat |
| `setoid_pullback_snd` | Definition | вторая проекция декартова квадрата в SetoidCat |
| `setoid_has_pullbacks` | Theorem | ★ существование всех декартовых квадратов в категории сетоидов SetoidCat |
| `to_unit` | Definition | канонический морфизм сетоида в терминальный единичный сетоид unit_setoid |
| `to_unit_any_eq` | Lemma | единственность морфизма в unit_setoid с точностью до равенства морфизмов SetoidCat |
| `setoid_true_holds` | Lemma | свидетель истинности стрелки setoid_true в точке tt без использования литерала True |
| `classifier_square_is_pullback` | Theorem | ★ квадрат подсетоида sub_setoid A P из SetoidClassifier.v есть буквальный категорный pullback |
| `reflects_eq` | Definition | отражение сетоидного равенства отображением (инъективность с точностью до st_eq) |
| `is_setoid_surj` | Definition | сюръективность морфизма сетоидов с точностью до эквивалентности цели st_eq |
| `point_mor` | Definition | точечный морфизм unit_setoid -> A, выбирающий заданный элемент носителя |
| `setoid_mono_iff_reflects_eq` | Theorem | мономорфизмы в SetoidCat суть в точности отображения, отражающие сетоидное равенство |
| `im_pred` | Definition | предикат теоретико-сетоидного образа морфизма exists x, f x ~ a |
| `im_pred_respects` | Lemma | автоматическая инвариантность предиката образа относительно st_eq без аксиом |
| `setoid_epi_iff_surj` | Theorem | ★ безаксиомная характеризация эпиморфизмов в SetoidCat: is_epi <-> сюръективность с точностью до st_eq (через omega_setoid, без classic) |
| `is_regular_mono` | Definition | определение регулярного мономорфизма как уравнителя некоторой параллельной пары стрелок |
| `regular_mono_is_mono` | Lemma | всякий регулярный мономорфизм в произвольной категории является мономорфизмом |
| `sub_incl_is_regular_mono` | Theorem | всякое включение подсетоида по уважающему предикату есть регулярный мономорфизм в SetoidCat |
| `im_setoid` | Definition | канонический сетоид-образ морфизма f : M -> A |
| `im_incl` | Definition | регулярно-мономорфное включение образа im_setoid в цель A |
| `im_surj` | Definition | эпиморфное коограничение морфизма f на свой сетоид-образ im_setoid |
| `im_factorization_commutes` | Theorem | ★ безаксиомная каноническая факторизация всякой стрелки SetoidCat через её образ |
| `im_surj_is_epi` | Theorem | коограничение на сетоид-образ является эпиморфизмом в SetoidCat за 0 аксиом |
| `im_incl_is_regular_mono` | Theorem | включение сетоид-образа является регулярным мономорфизмом в SetoidCat за 0 аксиом |
| `mono_corestriction_is_bimorphism` | Theorem | для мономорфизма m его коограничение M -> Im(m) есть биморфизм (одновременно моно и эпи) |
| `classified_by_omega` | Definition | классифицируемость стрелки m : M -> A единственной характеристической картой в omega_setoid через pullback |
| `equalizer_pred_respects` | Lemma | условие совпадения двух морфизмов st_eq (f a) (g a) уважает эквивалентность на источнике |
| `omega_pullback_iff_in_image` | Lemma | всякий pullback стрелки setoid_true вдоль chi характеризует chi a как принадлежность образу m |
| `regular_mono_iff_classified_by_omega` | Theorem | ★ точная область классификатора за 0 аксиом: omega_setoid классифицирует в точности регулярные мономорфизмы SetoidCat |
| `is_balanced` | Definition | сбалансированность категории: всякий биморфизм (mono + epi) обратим (is_iso) |
| `SetoidUniqueChoice` | Definition | локальная посылка единственного выбора на сетоидах (извлечение SetoidMor из функционального отношения в Prop; глобально не постулируется) |
| `setoid_balanced_iff_unique_choice` | Theorem | ★ теорема обратной математики (0 аксиом): SetoidCat сбалансирована тогда и только тогда, когда выполнена посылка SetoidUniqueChoice |
| `indiscrete_bool_setoid` | Definition | двухэлементный сетоид с неразличимыми точками (антидискретное отношение b1 = b1) |
| `pick_true_mor` | Definition | морфизм выбора точки unit_setoid -> indiscrete_bool_setoid |
| `pick_true_is_bimorphism` | Lemma | конкретный пример биморфизма над фактор-сетоидом с нетривиальными классами эквивалентности |
| `unique_choice_classifies_all_monos` | Theorem | следствие при локальной посылке SetoidUniqueChoice: всякий мономорфизм в SetoidCat регулярен и классифицируется omega_setoid |
| `all_monos_regular_gives_balanced` | Lemma | Если всякий мономорфизм регулярен, SetoidCat сбалансирована. |
| `all_monos_regular_iff_unique_choice` | Theorem | Регулярность всех мономорфизмов равносильна SetoidUniqueChoice. |
| `all_monos_classified_iff_unique_choice` | Theorem | Классификация всех мономорфизмов через omega_setoid равносильна SetoidUniqueChoice. |
| `witness_extraction_gives_unique_choice` | Theorem | Извлечение свидетеля (формулировка L4_witness, взятая посылкой) даёт SetoidUniqueChoice. |
| `setoid_topos_calibration_synthesis` | Theorem | сводная теорема о декартовых квадратах, факторизации образа, классификации регулярных моно и балансе SetoidCat |

**Key lemmas (deep):**

- **`pullback_from_product_and_equalizer`** - В произвольной категории C бинарное произведение и уравнитель собирают декартов квадрат любой пары стрелок с общей целью; подстановка SetoidCat даёт setoid_has_pullbacks, а classifier_square_is_pullback доказывает, что квадрат из SetoidClassifier.v — буквальный pullback. _(pullback, finite-limits, setoid)_
- **`im_factorization_commutes`** - Всякий морфизм f : M -> A в SetoidCat за 0 аксиом разлагается в композицию эпиморфизма im_surj (im_surj_is_epi) и регулярного мономорфизма im_incl (im_incl_is_regular_mono), показывая, что конструктивное препятствие к полному топосу лежит не в отсутствии факторизации образа. _(image-factorization, epi-mono, constructive)_
- **`regular_mono_iff_classified_by_omega`** - За 0 аксиом стрелка m : M -> A в SetoidCat классифицируется единственной характеристической картой в omega_setoid = (Prop, <->) тогда и только тогда, когда m — регулярный мономорфизм (уравнитель). _(subobject-classifier, regular-mono, topos)_
- **`setoid_balanced_iff_unique_choice`** - Двусторонняя калибровка без глобальных аксиом: категория SetoidCat сбалансирована (всякий mono + epi есть iso) тогда и только тогда, когда выполнена посылка единственного выбора на сетоидах SetoidUniqueChoice; при этой посылке всякий мономорфизм регулярен и классифицируется omega_setoid. _(balanced-category, unique-choice, reverse-mathematics)_

**Uniqueness - score 2 (methods).** Новое в корпусе: в SetoidCat за 0 аксиом построены все декартовы квадраты и каноническая эпи–регулярно-моно факторизация образа, доказано, что omega_setoid классифицирует в точности регулярные мономорфизмы, и установлена точная двусторонняя эквивалентность сбалансированности SetoidCat локальной посылке единственного выбора SetoidUniqueChoice.
> _Caveat:_ Связь предтопоса сетоидов, регулярных подобъектов и аксиомы единственного выбора известна в конструктивной теории типов. Предикат SetoidUniqueChoice в файле — локальная посылка (тип Prop) в теоремах setoid_balanced_iff_unique_choice и unique_choice_classifies_all_monos, глобально он нигде не постулируется; без посылки экземпляр его не построен. Все 44 объявления замкнуты по Print Assumptions (0 аксиом). Приёмка 15.12.2026 (311-а, 312-а): добавлены обратное направление и цена посылки — регулярность всех мономорфизмов и их классификация равносильны SetoidUniqueChoice, а сам SetoidUniqueChoice следует из извлечения свидетеля, взятого посылкой. Записи топоса в файле нет.

---

## #2195 - `src/category/ProcessAndERRSynthesis.v` - score 2 (methods)

**Genuine Category instances for Cauchy processes, categorical colimit universal property of chain_diagonal, and non-abelian S3 symmetry of err_uniform 3 in ERRCat**

- **Topic.** ProcSpace, ProcSpaceCat, pair_process_cauchy_iff_components, proc_space_unit_terminal, proc_space_has_binary_products; CauchyProcessCat, cauchy_cat_iso_iff_process_equiv, DirectedProcessDiagram, ProcessCocone, coherent_monotone_diagonal_is_categorical_colimit, directed_colimit_unique_up_to_process_equiv; uniform_iso_iff_bounded_bijection, s3_all_six_are_isos, err_uniform_3_aut_nonabelian, err_uniform_3_aut_exactly_six, s3_six_pairwise_distinct; FinOrdCat, UniformERRFunctor, uniform_err_functor_full_and_faithful.
- **Role.** Closes the process-category gap and directed-colimit universal-property horizon of Chapter 14.6, and complements the rigidity theorems of Chapter 14.7 (ERRCategoryRecord.v) with a complete non-abelian automorphism group S3 on shared-role objects.
- **Counts.** Qed 26 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, Lia, PeanoNat, Bool, List; stdlib.Category, stdlib.Functor, foundation.ERRCategory; category.EquivalenceOfCategories, category.ERRCategoryRecord, category.AdjunctionCompleteness; process.ProcessCore, process.ProcessLimitColimit, process.ProcessChainLimit
- **E/R/R.** _Elements:_ метрические пространства стадий процессов (unit_ps, Q_ps, prod_ps); индивидуальные процессы Коши CauchyObj; направленные монотонные диаграммы процессов; однородно-ролевые объекты err_uniform n и 6 стрелок перестановок на err_uniform 3. _Roles:_ ProcSpaceCat — категория пространств процессов Коши; CauchyProcessCat — категория индивидуальных процессов Коши с асимптотическим порядком proc_le; chain_diagonal — вершина универсального коконуса (копредел); ролевая разметка — правило нарушения симметрии от S3 к тривиальной группе. _Rules:_ процесс пар Коши в prod_ps Q_ps Q_ps <-> обе его проекции Коши; изоморфизм в CauchyProcessCat совпадает с process_equiv, а диагональ согласованной монотонной цепи есть её категорный копредел; на 3 элементах 3 различные роли дают \|Aut(err_ternary)\| = 1, а 1 общая роль даёт неабелеву группу S3 из ровно 6 автоморфизмов. _P4:_ объекты и копределы CauchyProcessCat остаются постадийными рациональными процессами nat -> Q без введения завершённого вещественного предела; симметрии E/R/R полностью определяются конечной проверкой ролей на носителе {0,1,2} за 0 аксиом (все 61 объявление замкнуто).
- **Classical counterpart.** Categories of metric/Cauchy spaces, directed suprema/colimits in poset-enriched categories, and the symmetric group S_3 of permutations of a 3-element unlabeled finite set are classical mathematics. NEW: genuine Record Category instances for the corpus Cauchy processes (closing the gap between Chapter 14.6 prose and ProcessCategory.v), categorical colimit universal property for chain_diagonal, and exhaustive 6-element non-abelian S_3 automorphism classification on err_uniform 3 contrasting rigid err_ternary in ERRCat.
- **Tags.** category-theory, process, directed-colimit, E/R/R, S3, symmetry, methods

**Lemmas (61):**

| name | kind | role |
|---|---|---|
| `ProcSpace` | Record | запись метрического пространства стадий процессов со значением расстояния в Q |
| `is_ps_cauchy` | Definition | обобщённое условие Коши для процесса nat -> ps_stage X |
| `ps_equiv` | Definition | асимптотическая эквивалентность двух процессов в метрическом пространстве стадий X |
| `ps_equiv_refl` | Lemma | рефлексивность асимптотической эквивалентности процессов ps_equiv |
| `ps_equiv_sym` | Lemma | симметричность асимптотической эквивалентности процессов ps_equiv |
| `ps_equiv_trans` | Lemma | транзитивность асимптотической эквивалентности процессов ps_equiv |
| `ProcSpaceMor` | Record | морфизм пространств процессов: отображение, сохраняющее условие Коши и уважающее ps_equiv |
| `psm_eq` | Definition | равенство морфизмов пространств процессов на всех входах Коши с точностью до ps_equiv |
| `psm_id` | Definition | тождественный морфизм пространства процессов |
| `psm_comp` | Definition | композиция морфизмов пространств процессов |
| `ProcSpaceCat` | Definition | ★ категория пространств процессов Коши как экземпляр записи Category |
| `unit_ps` | Definition | одноточечное терминальное пространство стадий процессов с нулевой метрикой |
| `Q_ps` | Definition | пространство рациональных процессов RealProcess с метрикой \|a - b\| |
| `prod_ps` | Definition | произведение двух пространств процессов с суммарной манхэттенской метрикой стадий |
| `Q_ps_cauchy_iff` | Lemma | совпадение условия Коши в Q_ps с ProcessCore.is_Cauchy |
| `pair_process_cauchy_iff_components` | Theorem | ★ собственное условие Коши на процессе пар nat -> Q * Q равносильно сходимости обеих проекций |
| `proc_space_unit_terminal` | Lemma | пространство unit_ps терминально в категории ProcSpaceCat |
| `psm_fst` | Definition | морфизм первой проекции произведения пространств процессов |
| `psm_snd` | Definition | морфизм второй проекции произведения пространств процессов |
| `psm_pair` | Definition | универсальный спаривающий морфизм в произведение пространств процессов |
| `proc_space_has_binary_products` | Theorem | ★ категориальное универсальное свойство бинарных произведений в ProcSpaceCat |
| `CauchyObj` | Definition | объект индивидуального вещественного процесса Коши {R : RealProcess \| is_Cauchy R} |
| `proc_le` | Definition | асимптотическая стрелка порядка между процессами: вдали R1(n) <= R2(n) + eps для всякого eps > 0 |
| `proc_le_refl` | Lemma | рефлексивность асимптотического порядка процессов proc_le |
| `proc_le_trans` | Lemma | транзитивность асимптотического порядка процессов proc_le |
| `CauchyProcessCat` | Definition | ★ категория индивидуальных процессов Коши со стрелками асимптотического порядка |
| `cauchy_cat_iso_iff_process_equiv` | Theorem | ★ изоморфизм в категории CauchyProcessCat в точности совпадает с эквивалентностью процессов R1 ~~ R2 |
| `DirectedProcessDiagram` | Record | запись направленной цепной диаграммы P_0 -> P_1 -> P_2 -> ... со стрелками переходов в CauchyProcessCat |
| `ProcessCocone` | Record | запись коконуса над направленной цепной диаграммой процессов с вершиной Q |
| `is_directed_colimit` | Definition | категорное универсальное свойство направленного копредела диаграммы процессов |
| `raw_chain_of_diagram` | Definition | извлечение последовательности носителей nat -> RealProcess из диаграммы CauchyProcessCat |
| `stagewise_monotone` | Definition | постадийная монотонность членов цепи P_k(n) <= P_{k+1}(n) |
| `stagewise_monotone_le` | Lemma | монотонность постадийно возрастающей цепи для произвольных индексов j <= k |
| `stagewise_monotone_gives_step` | Lemma | постадийная монотонность порождает стрелки переходов в CauchyProcessCat |
| `diagonal_cauchy_obj` | Definition | диагональ согласованной диаграммы как объект категории CauchyProcessCat |
| `diagonal_cocone_leg` | Lemma | канонические рёбра коконуса из членов монотонной согласованной цепи в её диагональ |
| `diagonal_cocone` | Definition | коконус диагонали над монотонной согласованной направленной диаграммой |
| `coherent_monotone_diagonal_is_categorical_colimit` | Theorem | ★ категорное универсальное свойство копредела для диагонали согласованной монотонной цепи в CauchyProcessCat |
| `directed_colimit_unique_up_to_process_equiv` | Theorem | единственность категорного копредела направленной диаграммы с точностью до эквивалентности процессов |
| `uniform_iso_iff_bounded_bijection` | Theorem | характеризация автоморфизмов однородно-ролевого объекта err_uniform n в ERRCat как биекций на {0,...,n-1} |
| `uniform_iso_injective` | Lemma | инъективность всякого автоморфизма err_uniform n на конечном носителе {0,...,n-1} |
| `mk_u3_arrow` | Definition | конструктор стрелок на трёхэлементном однородно-ролевом объекте err_uniform 3 |
| `lt03` | Lemma | арифметическая оценка индекса 0 < 3 |
| `lt13` | Lemma | арифметическая оценка индекса 1 < 3 |
| `lt23` | Lemma | арифметическая оценка индекса 2 < 3 |
| `s3_id` | Definition | тождественный автоморфизм (0,1,2) объекта err_uniform 3 |
| `s3_swap01` | Definition | транспозиция (1,0,2) первых двух элементов одной роли в err_uniform 3 |
| `s3_swap12` | Definition | транспозиция (0,2,1) второго и третьего элементов одной роли в err_uniform 3 |
| `s3_swap02` | Definition | транспозиция (2,1,0) крайних элементов одной роли в err_uniform 3 |
| `s3_cycle012` | Definition | трёхцикл (1,2,0) на объекте err_uniform 3 |
| `s3_cycle021` | Definition | обратный трёхцикл (2,0,1) на объекте err_uniform 3 |
| `s3_all_six_are_isos` | Theorem | все шесть перестановок S3 являются изоморфизмами объекта err_uniform 3 в категории ERRCat |
| `err_uniform_3_aut_nonabelian` | Theorem | ★ неабелевость группы Aut(err_uniform 3): соседние транспозиции порождают 3-циклы и не коммутируют |
| `err_uniform_3_aut_exactly_six` | Theorem | ★ исчерпывающая классификация: всякий автоморфизм err_uniform 3 в ERRCat равен одной из 6 перестановок S3 (в контраст с \|Aut(err_ternary)\| = 1) |
| `s3_six_pairwise_distinct` | Theorem | попарная различность всех шести автоморфизмов err_uniform 3 по отношению arrow_eq |
| `FinOrdMor` | Record | запись ограниченного отображения между конечными ординалами {0,...,m-1} -> {0,...,n-1} |
| `fom_eq` | Definition | равенство морфизмов конечных ординалов на носителе источника |
| `FinOrdCat` | Definition | категория конечных ординалов и ограниченных отображений |
| `UniformERRFunctor` | Definition | функтор однородной ролевой разметки FinOrdCat -> ERRCat (n \|-> err_uniform n) |
| `uniform_err_functor_full_and_faithful` | Theorem | ★ функтор однородно-ролевых объектов FinOrdCat -> ERRCat полон и верен |
| `process_and_err_synthesis` | Theorem | сводная теорема о категориях процессов, копределе диагонали и группе симметрий S3 на err_uniform 3 |

**Key lemmas (deep):**

- **`ProcSpaceCat`** - Настоящий экземпляр записи Category для пространств процессов Коши и отображений, сохраняющих сходимость и уважающих эквивалентность, с терминальным объектом unit_ps и бинарными произведениями prod_ps (proc_space_has_binary_products) и собственным критерием Коши на парах pair_process_cauchy_iff_components. _(process-category, Cauchy, products)_
- **`coherent_monotone_diagonal_is_categorical_colimit`** - В категории индивидуальных процессов Коши CauchyProcessCat (где is_iso совпадает с эквивалентностью процессов R1 ~~ R2) для всякой согласованной постадийно монотонной направленной диаграммы со стрелками переходов диагональный процесс chain_diagonal образует универсальный коконус (категорный копредел). Закрывает горизонт Главы 14.6. _(directed-colimit, diagonal, P4, universal-property)_
- **`err_uniform_3_aut_exactly_six`** - Исчерпывающая классификация автоморфизмов трёхэлементного объекта одной роли err_uniform 3 в ERRCat: их ровно шесть, они попарно различны (s3_six_pairwise_distinct) и образуют неабелеву группу S3, порождённую соседними транспозициями (err_uniform_3_aut_nonabelian) — прямой контраст с тривиальностью автоморфизмов трёхэлементного семени err_ternary с различными ролями. _(E/R/R, automorphism, S3, symmetry-breaking)_
- **`uniform_err_functor_full_and_faithful`** - Сопоставление n \|-> err_uniform n задаёт полный и верный функтор из категории конечных ординалов FinOrdCat в ERRCat, отождествляя категорию конечных неразмеченных множеств с однородно-ролевой полной подкатегорией E/R/R. _(functor, fully-faithful, E/R/R)_

**Uniqueness - score 2 (methods).** Новое в корпусе: построены экземпляры записи Category для пространств процессов Коши и индивидуальных процессов Коши, доказано категорное универсальное свойство копредела для диагонали согласованной монотонной цепи и дана исчерпывающая классификация неабелевой группы S3 из шести автоморфизмов err_uniform 3 в ERRCat.
> _Caveat:_ Математика классическая (копределы как точные верхние грани в категориях порядка; группа перестановок S3 трёхэлементного множества). Категорный копредел цепи доказан в CauchyProcessCat для согласованных постадийно монотонных цепей со стрелками асимптотического порядка proc_le; вывод числа 3^2 - 1 = 8 образующих SU(3) из дискретных автоморфизмов по-прежнему остаётся континуальным горизонтом. Все 61 объявление замкнуто по Print Assumptions (0 аксиом). Приёмка 15.12.2026 (311-а): доказаны полный перечень шести автоморфизмов, их попарное различие и неперестановочность соседних перестановок; имя S3 — прочтение, изоморфизма с отвлечённой группой нет. Копредел — в тонкой категории: между двумя процессами не больше одной стрелки, так что это точная верхняя грань по асимптотическому порядку.

