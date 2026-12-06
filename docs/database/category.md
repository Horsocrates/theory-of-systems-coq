# Database - cluster `category`

_Generated from `category.json` by `generate.ps1` - do not edit by hand; edit the JSON._

**17 files / 143 Qed.** Score distribution: s5=0 / s4=0 / s3=0 / s2=8 / s1=9 / s0=0

---

## #70 - `src/category/EquivalenceOfCategories.v` - score 2 (methods)

**Equivalence of categories: CatEquiv, fully-faithful + essentially-surjective**

- **Topic.** The CatEquiv record (functors both ways with natural-iso unit/counit), components are isos, F and G essentially surjective, F preserves isos, and equivalence is symmetric.
- **Role.** Constructive (setoid) category theory: equivalence. Builds on the setoid category core. 
- **Counts.** Qed 7 / Admitted 0 / axioms 0
- **Imports.** ToS category core (Category/Functor/NaturalIso)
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
- **Imports.** ToS category core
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
- **Imports.** ToS category core, EquivalenceOfCategories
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
- **Imports.** ToS category core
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
- **Role.** Constructive category theory: an RAPL fragment. Setoid-based. 
- **Counts.** Qed 3 / Admitted 0 / axioms 0
- **Imports.** ToS category core (Adjunction)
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
- **Role.** Foundational base of the whole category cluster (a constructive set-like topos). Self-contained.
- **Counts.** Qed 3 / Admitted 0 / axioms 0
- **Imports.** Stdlib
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
- **Imports.** ToS SetoidCategory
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
- **Imports.** ToS SetoidCategory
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
- **Imports.** ToS SetoidCategory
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
- **Imports.** ToS SetoidCategory, SetoidProducts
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
- **Imports.** ToS SetoidCategory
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
- **Imports.** ToS category core, YonedaLemma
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
- **Role.** Constructive category theory: the Yoneda lemma. Builds on FunctorCategory/SetoidCategory.
- **Counts.** Qed 3 / Admitted 0 / axioms 0
- **Imports.** ToS category core, FunctorCategory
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
- **Role.** Part XIV, step 1 of the audit (author decision 79-a): replaces the page claim «the level adjunction is not an equivalence because embed is not essentially surjective» by what the formalization proves.
- **Counts.** Qed 20 / Admitted 0 / axioms 0
- **Imports.** LevelFunctors.v (embed, forget, P1 obstruction); SystemCategory.v; category/EquivalenceOfCategories.v (CatEquiv, is_full, is_faithful, is_ess_surjective)
- **E/R/R.** _Elements:_ системы двух соседних уровней; свидетель уровня в критерии системы; морфизмы систем. _Roles:_ embed поднимает систему и сохраняет свидетеля; смена свидетеля (rewitness) опускает систему и ставит свидетелем уровень под ней; изоморфизм сравнивает носитель и предикат; тождество сравнивает ещё и свидетеля. _Rules:_ морфизм — отображение носителей, сохраняющее предикат; свидетель в нём не участвует; у вложенной системы свидетель строго ниже нижнего уровня (P1). _P4:_ свидетель — свободная метка системы (любой уровень ниже); носитель и предикат морфизм обязан уважать; поэтому свидетеля видит тождество и не видит изоморфизм.
- **Classical counterpart.** A full, faithful and essentially surjective functor is an equivalence of categories — classical. NEW: nothing in category theory; the content concerns the ToS level hierarchy: a morphism of systems does not mention the level witness, so neighbouring levels above the bottom are equivalent categories, and the P1 obstruction to forgetting holds at the level of identity of the witness.
- **Tags.** category-theory, levels, equivalence, P1, P3, methods

**Lemmas (10):**

| name | kind | role |
|---|---|---|
| `embed_full/embed_faithful_functor` | Theorem | embed полон и верен на каждом уровне |
| `rewitness_obj/rewitness_mor/RewitnessFunctor` | Definition | спуск со сменой свидетеля, определён на всех системах верхнего уровня |
| `embed_rewitness_iso/rewitness_embed_iso` | Theorem | оба круговых пути — изоморфизмы |
| `embed_ess_surjective_above_bottom/rewitness_ess_surjective` | Theorem | ★ над дном embed достигает каждой системы с точностью до изоморфизма |
| `level_equiv_above_bottom` | Definition | ★ CatEquiv соседних уровней над дном, с явными обратными |
| `no_system_at_bottom/embed_not_ess_surjective_at_bottom/no_equivalence_at_bottom` | Theorem | на дне систем нет и эквивалентности нет |
| `embed_obj_witness/embed_never_equals_unforgettable/embed_misses_witness_system` | Theorem | незабываемая система не равна ни одной вложенной |
| `level_lt_proof_unique/embed_forget_obj_eq/embed_image_is_forgettable_part` | Theorem | доказательство порядка уровней единственно; вниз-и-вверх возвращает забываемую систему саму (равенство Лейбница); образ embed с точностью до тождества — ровно забываемая часть |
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
- **Imports.** Stdlib: List PeanoNat Lia Bool; stdlib.Category (Category, is_iso); foundation.ERRCategory (ERRObject, ERRMorphism, ERRBMorphism, err_primary, err_ternary, err_reflexive); foundation.ERRAutomorphism (ERRAutomorphism, aut_generator_count); foundation.NestedDistinction (NestedDistinction); foundation.ERRGaugeFunctorSynthesis (nd_to_err)
- **E/R/R.** _Elements:_ объекты E/R/R (конечный носитель, назначение ролей, таблица правил); отображения индексов nat -> nat. _Roles:_ стрелка A -> B — отображение, которое попадает в носитель B и сохраняет роли и правила; тождество и композиция; равенство стрелок — совпадение на носителе источника; автоморфизм — обратимая стрелка A -> A. _Rules:_ граница: стрелка попадает в носитель цели — это правило делает композицию возможной; законы категории выполняются с точностью до равенства на носителе. _P4:_ значения отображения вне конечного носителя свободны, поэтому равенство стрелок читает только носитель; попадание в носитель вынуждено — без него композиция двух сохраняющих роли отображений роли нарушает. Есть ли у объекта симметрии, решает назначение ролей: элементы, различённые ролями, переставить нельзя, элементы одной роли — можно.
- **Classical counterpart.** The category of finite labelled (coloured) structures with label-preserving maps; a structure whose points carry pairwise distinct labels is rigid; automorphisms permute points inside one label class — all classical. NEW: nothing in category theory; the content is that E/R/R is now an instance of the record Category with arrows between different objects, that the bound on arrows is forced by a counterexample, and that the automorphisms of the three seed objects, and of every object built from a nested distinction, are trivial.
- **Tags.** category, E/R/R, automorphism, rigidity, exposition

**Lemmas (16):**

| name | kind | role |
|---|---|---|
| `arrow_id_map/arrow_comp_map` | Lemma | отображения тождества и композиции |
| `arrow_eq_refl/_sym/_trans` | Lemma | равенство стрелок — отношение эквивалентности |
| `arrow_comp_compat/arrow_comp_assoc/arrow_id_left/arrow_id_right` | Lemma | композиция уважает равенство; ассоциативность; единичные законы |
| `ERRCat` | Definition | ★ E/R/R — экземпляр записи Category со стрелками между любыми двумя объектами |
| `unbounded_composite_breaks_roles/unbounded_morphisms_do_not_compose` | Theorem | ★ граница вынуждена: два морфизма без границы, композиция которых не является морфизмом |
| `arrow_of_bmor_map/bmor_of_arrow_map/endo_round_trip_bmor/endo_round_trip_arrow` | Lemma | ограниченные эндоморфизмы прежнего файла и стрелки A -> A — одно и то же |
| `endo_id_agrees/endo_compose_agrees` | Theorem | моноид ограниченных эндоморфизмов — моноид эндоморфизмов объекта в ERRCat |
| `automorphism_is_iso/iso_gives_automorphism` | Theorem | автоморфизмы прежнего файла — в точности изоморфизмы A -> A категории |
| `reflexive_into_ternary_map/no_arrow_primary_to_reflexive/no_arrow_ternary_to_primary/seeds_ordered_by_arrows` | Theorem | стрелки между семенами: reflexive -> primary -> ternary, обратных нет |
| `arrows_into_distinct_roles_unique/distinct_roles_rigid` | Theorem | ★ в объект с попарно различными ролями ведёт не более одной стрелки; такой объект жёсток |
| `primary_roles_distinct/ternary_roles_distinct/reflexive_roles_distinct/seed_automorphisms_trivial` | Theorem | у трёх семян роли различны; всякий их автоморфизм — тождество на носителе |
| `identity_roles_distinct/objects_from_distinction_roles_distinct/objects_from_distinction_rigid/automorphisms_of_objects_from_distinction_trivial` | Theorem | ★ всякий объект, построенный из вложенного различения (nd_to_err), назначает каждому элементу свою роль; он жёсток, и всякий его автоморфизм тождествен на носителе |
| `generator_count_not_read_from_seed_automorphisms` | Theorem | aut_generator_count 3 = 8 по определению, а автоморфизмы тернарного семени тождественны |
| `swap_left/swap_right/swap_other/swap_involutive/swap_bounded/swap_role` | Lemma | перестановка двух индексов |
| `shared_role_gives_symmetry/uniform_pair_has_symmetry/symmetry_stays_within_a_role` | Theorem | ★ два элемента одной роли дают симметрию — нетождественную стрелку, обратную самой себе; симметрия не выходит за пределы роли |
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
| `copresheaf_cat/copresheaf_cat_objects/copresheaf_cat_arrows` | Lemma | в сеансе FunctorCat категория функторов в сетоиды — объект записи Category; её объекты — функторы, стрелки — естественные преобразования |
| `objects_at_arrow_level/arrows_at_object_level/setoids_at_object_level` | Definition | ограничения уровней, прочитанные как типизации |
| `Fail hom_setoid_refused` | Fail | ★ стена: тело hom_setoid из YonedaLemma.v дословно — отказ компилятора (несовместимость уровней) |
| `WideSetoid/hom_wide_setoid/hom_wide_setoid_eq` | Lemma | контроль: запись собственного уровня то же тело принимает |
| `Fail wide_setoids_at_object_level; Fail categories_at_object_level; categories_one_level_up` | Fail | сетоиды, принявшие hom-множества, — не объекты категории; совокупность всех категорий — не уровень объектов |
| `LCat/LSet/LSetMor/LSetCat/LFun/LNat/LFunCat/LOp/lhom/lrep` | Definition | записи с выписанными уровнями (данные: объекты, стрелки, равенство стрелок, тождество, композиция) |
| `lyoneda/lyoneda_on_objects/lyoneda_on_arrows` | Lemma | ★ вложение Йонеды как один функтор C^op -> [C, Set] на данных; что он делает с объектом и со стрелкой |
| `lyoneda_two_levels/lyoneda_two_levels_on_objects; Fail lyoneda_one_level` | Fail | ★ с двумя уровнями принято, с одним — отказ |
| `functor_cat_one_level/hom_one_level/hom_one_level_carrier; Fail setoid_cat_one_level; setoid_cat_two_levels; Fail categories_at_own_level` | Fail | каждое требование порознь умещается в один уровень; категория принимающих сетоидов — нет; совокупность категорий стоит уровнем выше |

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

**Lemmas (12):**

| name | kind | role |
|---|---|---|
| `UCat/UOp/USetoid/USetoidMor/USetCat` | Definition | категория и сетоид с уровнями и законами; категория сетоидов уровня s — объекты на уровне t > s |
| `UFunctor/UNat/un_eq/un_id/un_vcomp/UFunCat` | Definition | функтор и естественное преобразование с законами; категория функторов с полным набором законов |
| `un_id_natural/un_vcomp_natural` | Lemma | естественность тождественного преобразования и вертикальной композиции |
| `uhom/upost/urep; urep_compat/urep_id/urep_comp` | Lemma | hom-сетоид; Hom(x,-) как функтор с тремя законами |
| `upre/uy_mor; uy_natural` | Lemma | предкомпозиция как естественное преобразование; естественность = ассоциативность |
| `uy_compat/uy_id/uy_comp` | Lemma | три закона функтора для вложения: согласованность с равенством, тождество, композиция |
| `uyoneda` | Definition | ★ вложение Йонеды как ОДИН функтор C^op -> [C, Set_v] со всеми законами |
| `uyl_to/uyl_from; uyl_from_natural/uyl_to_from/uyl_from_to/uyl_unique/uy_mor_is_uyl_from` | Lemma | лемма Йонеды с уровнями: два отображения взаимно обратны; преобразование определено значением в тождестве |
| `uyoneda_faithful/uyoneda_full/uyoneda_fully_faithful` | Theorem | ★ вложение верно и полно |
| `uyoneda_on_objects/uyoneda_two_levels/uyoneda_two_levels_on_arrows; Fail uyoneda_one_level; Fail urep_at_arrow_level` | Fail | ★ с двумя уровнями принято; с одним — отказ; место отказа — цель Hom(x,-) на уровне самих стрелок |
| `of_Category/corpus_yoneda/corpus_yoneda_on_arrows/corpus_yoneda_fully_faithful` | Theorem | перенос на каждую категорию корпуса (запись Category): на стрелках — cat_comp C y x a g h |
| `systems_yoneda/systems_yoneda_on_objects/systems_yoneda_fully_faithful` | Theorem | категория систем Sys(L) каждого уровня: стрелки T -> S и естественные преобразования Hom(S,-) => Hom(T,-) соответствуют друг другу |

**Key lemmas (deep):**

- **`uyoneda`** - Один функтор UOp C -> UFunCat C USetCat. Ограничения уровней, названные компилятором: v < t, t <= w, u <= w, v <= w, u <= x, v <= x. Законы функтора — отдельные леммы: uy_compat, uy_id (закон единицы), uy_comp (ассоциативность); естественность компонент — uy_natural (ассоциативность). _(Yoneda, functor, universe, levels)_
- **`uyoneda_fully_faithful`** - Стрелки y -> x и естественные преобразования Hom(x,-) => Hom(y,-) соответствуют друг другу с точностью до равенств двух категорий. Доказательство — лемма Йонеды с уровнями (uyl_to_from, uyl_from_to): прообраз преобразования — его значение в тождестве. _(Yoneda, full, faithful)_
- **`Fail uyoneda_one_level`** - Тот же терм с одним уровнем отвергается: «Cannot enforce u < u». Точное место — urep с целью на уровне стрелок (Fail urep_at_arrow_level: «Cannot enforce v < v»). _(universe, boundary, Fail)_
- **`systems_yoneda_fully_faithful`** - Экземпляр для SystemCat L: система определена стрелками из неё. Получено подстановкой категории систем в corpus_yoneda_fully_faithful; для L = L1 утверждение пусто (систем на дне нет). _(systems, Yoneda, instance)_

**Uniqueness - score 1 (exposition).** Вложение Йонеды собрано как один функтор с законами и уровнями рядом с мономорфной записью Category корпуса; ограничения уровней названы компилятором, отказы закреплены командой Fail; результат перенесён на каждую категорию корпуса и на категорию систем каждого уровня.
> _Caveat:_ Математика классическая (вложение Йонеды полно и верно; категория предпучков велика); в библиотеках теории категорий для систем доказательств то же делается полиморфизмом по вселенным. Записи файла — собственные копии с уровнями; общий Record Category корпуса остался мономорфным, и для него стена стоит по-прежнему (category/UniverseWall.v). Совпадение на стрелках с yoneda_embed_mor корпуса (reflexivity) и загрузка файла рядом с каждой из двух сторон стены — записи опыта (06.12.2026), в файле их нет. Естественность вложения по C и бикатегория категорий с уровнями — горизонт. [06.12.2026, Часть XIV, шаг по решению автора 88-б; все объявления замкнуты по компилятору; оба отказа — несовместимость уровней, проверено снятием Fail.]

