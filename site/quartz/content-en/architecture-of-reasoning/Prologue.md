---
title: Prologue
lang: en
translationOf: "architecture-of-reasoning/Пролог.md"
sourceBlob: 657a125012efb0629dc1379d6bfe8c4bfc84980f
translated: 2026-12-01
status: draft
---

What does it mean to reason rightly?

The answer seems familiar: “logically.” Yet what does “logically” mean? Not contradicting oneself? Having one statement follow from another? Having the conclusion withstand a check? Those answers are not wrong—only superficial. Behind each of them stands a question that is seldom asked: where do the rules come from? If they are a human invention, like traffic regulations, a committee can rewrite them. If they are the structure of reality itself, within which thinking works, they cannot be rewritten. One can only keep them—or, by breaking them in thinking, ruin one’s own reasoning.

What is [[logic/index|logic]]—convention or law? Where does its force come from? Why does our deliberation obey it—or fail to obey it? What must be present in reasoning—what steps, what sequence, what structure—for its result to earn the name of [[epistemology/index|knowledge]] rather than a mere opinion convenient for its bearer? Does reasoning have an **architecture**—a structure independent of whoever conducts it, yet determining whether it works?

That is the subject of the “[[architecture-of-reasoning/index|Architecture of Reasoning]].”

Here is a simple test. Look at the five objects[^1]:

<figure style="margin: 1.4rem auto; max-width: 580px;">
  <svg viewBox="0 0 620 164" role="img" aria-label="Five geometric objects numbered 1 through 5" style="display: block; width: 100%; height: auto;">
    <rect x="0.5" y="0.5" width="619" height="163" rx="4" fill="#f7f3ea" stroke="#ded5c1" stroke-width="1"/>
    <g font-family="PT Sans, Segoe UI, system-ui, sans-serif" font-size="22" font-weight="700" fill="#1c1914" text-anchor="middle">
      <text x="74" y="40">1</text>
      <text x="192" y="40">2</text>
      <text x="310" y="40">3</text>
      <text x="428" y="40">4</text>
      <text x="546" y="40">5</text>
    </g>
    <rect x="36" y="64" width="76" height="76" fill="#141310"/>
    <rect x="47" y="75" width="54" height="54" fill="#dc2626"/>
    <rect x="154" y="64" width="76" height="76" fill="#dc2626"/>
    <circle cx="310" cy="102" r="39" fill="#141310"/>
    <circle cx="310" cy="102" r="28" fill="#dc2626"/>
    <rect x="390" y="64" width="76" height="76" fill="#141310"/>
    <rect x="401" y="75" width="54" height="54" fill="#22a63a"/>
    <rect x="522" y="78" width="48" height="48" fill="#141310"/>
    <rect x="532" y="88" width="28" height="28" fill="#dc2626"/>
  </svg>
</figure>

Task: choose the odd one out.

Before reading further—stop. Write down not only your answer, but each thought as it appears: how the mind moves from observation to conclusion. Note also which answer came [[Intuition|intuitively]], prior to analysis. By the end of this page you will be able to compare your own course of reasoning with what the architecture of reasoning sets out. The difference will be plain to see.

## Solution

What does it mean to reason rightly? It means following the natural order through which consciousness grasps reality, rather than reaching a preferred conclusion by a clever argument. Then the conclusion opens of itself.

Imagine that before you are organisms rather than geometric shapes, and that you are analyzing their DNA. Before comparing cell shapes, you would ask how much genetic information is available for each. An organism with half as much data differs fundamentally—at a level prior to every other comparison. The same principle applies here.

Let us walk through the six [[Domains|domains]] deliberately.

**First: [[1 Recognition|recognition]].**

What do we actually see? Five objects. Each has three qualities: color, shape, size.

Look closer. For objects 1, 3, 4, and 5 we see color, shape, size, and again—color, shape, size: two sets of characteristics. For object 2 there is only one set: color, shape, size.

At this step we only record what is present, without interpretation.

**Second: [[2 Clarification|clarification]].**

Now we ask: what exactly are we seeing?

Objects 1, 3, 4, and 5 have two sets of characteristics. Are these two separate shapes, or a single object? Here a crucial question arises: what is the black part—a border, or a separate shape?

Consider the system as a whole. Its colors are minimal—red, black, green. Its shapes are elementary—squares and circles. Its sizes show basic variation. A simple system holds simple elements; therefore the system is simple.

A “border” is a complex, dependent, functional element. Introducing it into a simple system adds complexity without sufficient reason.

Consequently, the black parts are separate shapes. Objects 1, 3, 4, and 5 each hold two shapes; object 2 holds one shape. That brings out one more quality—the front and back layer of an object. For clarity, let us arrange the information in a table:

| Object | Shape | Color | Form | Size | Layer |
| :---: | :---: | :--- | :--- | :---: | :--- |
| 1 | A | Red | Square | *N* | Front |
| 1 | B | Black | Square | *N* + 1 | Back |
| 2 | A | Red | Square | *N* + 1 | Front |
| 3 | A | Red | Circle | *N* | Front |
| 3 | B | Black | Circle | *N* + 1 | Back |
| 4 | A | Green | Square | *N* | Front |
| 4 | B | Black | Square | *N* + 1 | Back |
| 5 | A | Red | Square | *N* − 3 | Front |
| 5 | B | Black | Square | *N* − 2 | Back |

**Third: [[3 Framework Selection|framework selection]].**

How do we select a framework for comparison? Here we need to grasp the hierarchy of what we are working with.

Consciousness encounters *data*. Once read and made sense of, data become *information*. Information discloses *qualities*: color, shape, size, layer. Qualities disclose *characteristics*: red, square, large.

This is a **hierarchy**: data become information, information discloses qualities, qualities disclose characteristics.

Right reasoning **requires** addressing the highest level first—a manifestation of the [[Order|Law of Order]]. The upper level governs the lower ones: one cannot rightly judge whether “green” is a distinguishing feature (the level of characteristics) before establishing what information is available for evaluation at all (the level of information).

Our criterion of comparison is therefore informational completeness. It is the highest level at which the objects differ, and it must be examined first ([[Order|Law of Order]]).

**Fourth: [[4 Comparison|comparison]].**

We apply the chosen criterion—the amount of available information.

To display the volume of information for each object, let us encode what we have recognized:

- Colors: red (`1`), black (`2`), green (`3`).
- Shapes: square (`S`), circle (`C`).
- Size: *N*, *N* + 1, *N* − 3, *N* − 2.[^2]
- Layer: front (`F`), back (`B`).

We obtain:

- Object 1: `1S(N)F; 2S(N+1)B`—two sets of data—two shapes.
- Object 2: `1S(N+1)F`—one set of data—one shape.
- Object 3: `1C(N)F; 2C(N+1)B`—two sets of data—two shapes.
- Object 4: `3S(N)F; 2S(N+1)B`—two sets of data—two shapes.
- Object 5: `1S(N-3)F; 2S(N-2)B`—two sets of data—two shapes.

Four objects provide two sets of data each. One object—the second—provides a single set: half as much *information*.

This is a comparison at the level of information—the foundation on which every comparison of color, shape, or size rests.

**Fifth: [[5 Inference|inference]].**

Object 2 is the odd one out.

Not “probably” or “most likely,” but *necessarily*—as a consequence of the logical analysis carried out. It differs from the rest at the most fundamental level: it provides half as much information as any other object.

The answers “the green square, because it is the only green one” and “the circle, because it has no corners” began at the level of characteristics, skipping a higher level of the hierarchy; the answer “the first object, because it is the only one that is not odd” passed off a result of comparison as a property of the object. Both kinds picked a conclusion first and then fitted the reasoning to it.

**Sixth: [[6 Reflection|reflection]].**

Our conclusion is drawn, yet reflection opens new questions.

What if object 2 holds two shapes—both red, one behind the other? From our current vantage point we do not see that. Yet we know that every other object holds two shapes and that color varies across the system.

That is a testable hypothesis: change the viewing angle, and you will see.

<figure style="margin: 1.4rem auto; max-width: 600px;">
  <svg viewBox="0 0 660 308" role="img" aria-label="Decomposition of the five objects into front and back layers, with a hypothesis for object 2" style="display: block; width: 100%; height: auto;">
    <rect x="0.5" y="0.5" width="659" height="307" rx="4" fill="#f7f3ea" stroke="#ded5c1" stroke-width="1"/>
    <g font-family="PT Sans, Segoe UI, system-ui, sans-serif" font-size="12" fill="#6e6759">
      <text x="18" y="84">View</text>
      <text x="18" y="176">Front</text>
      <text x="18" y="264">Back</text>
    </g>
    <g font-family="PT Sans, Segoe UI, system-ui, sans-serif" font-size="20" font-weight="700" fill="#1c1914" text-anchor="middle">
      <text x="138" y="34">1</text>
      <text x="246" y="34">2</text>
      <text x="354" y="34">3</text>
      <text x="462" y="34">4</text>
      <text x="570" y="34">5</text>
    </g>
    <rect x="106" y="48" width="64" height="64" fill="#141310"/>
    <rect x="116" y="58" width="44" height="44" fill="#dc2626"/>
    <rect x="214" y="48" width="64" height="64" fill="#dc2626"/>
    <circle cx="354" cy="80" r="33" fill="#141310"/>
    <circle cx="354" cy="80" r="23" fill="#dc2626"/>
    <rect x="430" y="48" width="64" height="64" fill="#141310"/>
    <rect x="440" y="58" width="44" height="44" fill="#22a63a"/>
    <rect x="550" y="60" width="40" height="40" fill="#141310"/>
    <rect x="558" y="68" width="24" height="24" fill="#dc2626"/>
    <line x1="18" y1="128" x2="642" y2="128" stroke="#ded5c1" stroke-width="1" stroke-dasharray="4 3"/>
    <rect x="116" y="150" width="44" height="44" fill="#dc2626"/>
    <rect x="224" y="150" width="44" height="44" fill="#dc2626"/>
    <text x="246" y="180" font-family="PT Sans, Segoe UI, system-ui, sans-serif" font-size="24" font-weight="700" fill="#141310" text-anchor="middle">?</text>
    <circle cx="354" cy="172" r="23" fill="#dc2626"/>
    <rect x="440" y="150" width="44" height="44" fill="#22a63a"/>
    <rect x="558" y="160" width="24" height="24" fill="#dc2626"/>
    <rect x="106" y="228" width="64" height="64" fill="#141310"/>
    <rect x="214" y="228" width="64" height="64" fill="#dc2626"/>
    <circle cx="354" cy="260" r="33" fill="#141310"/>
    <rect x="430" y="228" width="64" height="64" fill="#141310"/>
    <rect x="550" y="240" width="40" height="40" fill="#141310"/>
  </svg>
</figure>

Yet that possibility does not overturn the conclusion. On the available information, object 2 remains structurally distinct. That is precisely what logical analysis establishes—truth within the limits of the available data.

We also record our assumptions: we worked with a two-dimensional representation, took what is visible as the full data, and assumed that the puzzle supplies all relevant information. Those limits do not devalue the conclusion—they define its scope.

Here a misunderstanding should be forestalled. A reader may object: “The author simply chose one framework of comparison—informational completeness—and declared it the only right one. Why is that any better than choosing color or shape?”

The answer lies in the *order* in which a framework is selected, rather than in its *content*.

Those who chose color or shape started with characteristics—the lowest level of the hierarchy. They leaped past the levels of information and qualities straight to a conclusion. Their error is not that color is “worse” than structure as a criterion, but that *order* was broken: they picked a conclusion first and then tailored “reasoning” to fit it ([[03 Sequence Violations|reverse movement]]).

We began with the question: what *is* before us? And we found that four objects carry two sets of data each, while one carries a single set. That difference lies at the level of *information*—above the level of characteristics.

Had all objects been equal at the level of information, we would have stepped down to the level of qualities; had they been equal there too, to characteristics. [[Order]] determines which criterion to apply *first*, rather than which criterion is “better” in the abstract.

The conclusion about object 2 is the outcome of keeping **order**, not an arbitrary choice among equal alternatives.

When the puzzle entered wide circulation, something telling came to light: the variety of answers formed a typology of violations of the architecture of reasoning. Each wrong answer arose from its own kind of departure from order.

Many chose the “green square”: green is unique among the colors, so object 4 stands out. That answer arises at the level of characteristics: a striking visual contrast is noticed, a conclusion is drawn at once, and the higher level of informational completeness is skipped. The logic of surface contrast fires faster than the logic of structural comparison. The answers “object 3” and “object 5” repeat the same move, substituting shape or size for color.

The answer “object 1, because it is the only one that is *not* odd” inverts the move: “having nothing special” is declared special, and absence becomes presence. In doing so, an *observation* about relations among the shapes is mistaken for an intrinsic *property* of one of them. Yet “being odd or not odd” is a relation among the objects, not a property of one of them: an object taken by itself does not have it; comparison with the rest brings it out.

## Absence as a Pseudo-Property

What does “object 2 lacks a black border” mean?

Look at object 2 on its own, prior to any comparison with the others. What do we see? One red square. That is what is there: its present property.

“The absence of a black border” is a result of comparison, rather than a property of object 2. To state an absence, one must:

1. Recognize that the other objects have black elements.
2. Compare object 2 with them.
3. State that object 2 does not have this.

“Absence” is an *inference* from comparison rather than an initial characteristic. It belongs not to domain 1 ([[1 Recognition|recognition]]), but to domain 4 ([[4 Comparison|comparison]]).

Attributing the property “no border” to object 2 passes off a result of comparison as initial data. That breaks the basic rule of recognition (the Principle of Presence): record what *is*, rather than what *is not*.

Why, then, is “the absence of a border” so readily taken for a property?

Because in formal systems such a move is admissible. A formal construction allows definitions by stipulation—for instance, positing that “the absence of property *X* is the presence of property ‘non-*X*.’” Within such a system, the deduction is consistent.

Yet internal consistency is not the same as *truth* ([[logic/index|Logic]], [[Truth and Absolute Truth]]).

A formal system is a set of mutually consistent rules; consistency alone does not yet mean correspondence with reality. One can build a consistent construction in which absence is declared presence. That very move—turning absence into presence by definition—underlies far larger theoretical constructions.[^3]

The puzzle of the five objects brings out three fundamental points at once:

1. **Perception is organized by a filter.** What we see is an already organized picture rather than “raw reality”: the black shapes are read as “borders” (background), the green color catches the eye, and the structural level—the count of elements—goes unnoticed.
2. **The sequence of operations is not arbitrary.** One cannot feed a result of comparison back in as input to recognition, and one cannot pick a framework of comparison to suit a preselected conclusion: reverse movement from conclusion to premises creates only a semblance of grounding.
3. **Internal consistency is not enough.** By tailoring definitions, one can make rules consistent with any desired conclusion, yet consistency among rules is not yet agreement with what is.

In the “[[architecture-of-reasoning/index|Architecture of Reasoning]],” this puzzle serves as a recurring miniature: it shows how easily a result of comparison is mistaken for a present property, how quietly a conclusion dictates the framework, and how surface elegance masks a structural failure.

The six steps we walked through—[[1 Recognition|recognition]], [[2 Clarification|clarification]], [[3 Framework Selection|framework selection]], [[4 Comparison|comparison]], [[5 Inference|inference]], [[6 Reflection|reflection]]—are the natural [[Domains|domains]] through which thought passes on the way to a grounded answer. Their dependence cannot be skipped, reversed, or arbitrarily compressed without distorting the outcome: this architecture is rooted in the very arrangement of how consciousness interacts with reality.

Now return to your notes. How did you reason? At which level did you begin—characteristics or information? Did you pick an answer before clarification? Did you pass through all six steps, or leap ahead?

Errors in themselves are a way of learning. The trouble lies elsewhere: erring without noticing the error—and repeating the same structural violations with growing ingenuity, yet without growth in wisdom. The same failures recur in scientific debates and public disputes, in personal decisions and collective judgments; the structure of the violation is one—only the scale changes.

What is that structure, and where does genuine reasoning begin when consciousness moves from not-knowing to knowing? With what sets reasoning in motion in the first place—a [[Question|question]].

## Summary

1. **The rules of reasoning are rooted in reality:** the laws of [[logic/index|logic]] are the structure of being itself rather than a convention; breaking the order of reasoning in thinking ruins the reasoning itself.
2. **The hierarchy of material sets criterion precedence:** data → information → qualities → characteristics; by the [[Order|Law of Order]], comparison begins at the highest level where a difference is present—informational completeness.
3. **The odd object—the second—is determined necessarily:** it carries one set of data against two in each of the other four objects.
4. **Popular wrong answers reproduce a typology of architectural failures:** choosing by color, shape, or size leaps down to characteristics (the skipped stage and reverse movement); choosing the first object passes off a relation from the domain of comparison as an intrinsic property of the object (level confusion).
5. **Absence is a conclusion from comparison rather than a present property:** turning absence into presence by definition can be formally consistent, yet internal consistency of rules is not yet truth.
6. **The six domains are the natural structure of thought:** recognition, clarification, framework selection, comparison, inference, and reflection link the path from a [[Question|question]] to a grounded answer and its limits.

---

Navigation: ← [[architecture-of-reasoning/index|Branch overview]] · [[Question]] →

[^1]: This puzzle was devised by Tanya Khovanova, a mathematician at the Massachusetts Institute of Technology (MIT), and published on her blog on 4 October 2009; by her own account, it is a retelling from memory of a puzzle by Tom Ransom from a book by Martin Gardner. Drawing unusually wide attention, the puzzle highlighted the very problem of a “right answer” in logic puzzles. The best-known answer became object 1, on the grounds that it alone lacks a unique property (while for object 2 that unique property is declared to be the absence of a border). Khovanova herself does not name an answer directly; in her 2010 paper she writes that she did not intend a puzzle with no odd one out—for that she would have removed the first figure. As shown here, such a solution is an instance of reverse movement and level confusion: a result of comparison is passed off as an initial property of the object, and premises are fitted to a preselected answer. Analyzing a puzzle whose best-known answer exemplifies an architectural failure is deliberate: it shows that structural violations occur not only in everyday reasoning, but among professional thinkers as well.

[^2]: *N* is the base size of the inner shape in objects 1, 3, and 4.

[^3]: On constructions that turn absence or an uncompleted process into a present object, see [[What Is Not and Cannot Be]] and [[math/index|Mathematics]].
