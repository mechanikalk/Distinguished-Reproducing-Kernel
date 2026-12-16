# Which parts of the kernel pair are forced?

The marked return law selects both formulas. It leaves open which scalar values occur. The new [comparison theorem](ReturnCompletionClass.lean#L50) proves that **at most one class of full tables** can pass a restricted completeness test. The test is a conditional result. It has **no existence proof** here, and the two previously constructed solutions both [fail it](ReturnCompletionRecord.lean#L55). All results use the existing return law unchanged.

## The earlier selection result

For a fixed incidence and admissible unit, write \(h\) for the recovered pairing. The signed observations give

\[
 K_+(x,y)=(1+h(x,y))^3,\qquad
 K_-(x,y)=\operatorname{inv}_0((1-h(x,y))^3),\qquad
 \operatorname{inv}_0(0)=0.
\]

The final equality states the table convention at the pole. A projective measurement with a zero denominator still has its own domain restriction. The earlier theorem `rf_signed` proves existence of an admissible response and characterizes the observations exactly. On a nonzero diagonal and the corresponding opposite point, `rf_degree` permits the two natural powers to vary independently and forces \((3,3)\). The rule measures a response and then its joint change in the same units. A factor \(t\) from the response and \(t^2\) from the simultaneous scaling give the cubic. This uses several constraints together, including incidence, motions, calibration and an observation rule. The necessity of that entire rule from preservation, growth and a consistent unit remains open.

The previous [proof archive](ReturnTriangles.zip) contains the earlier results. In `ReturnTriangleRecord.lean`, `tg_distinct` gives two solutions with the formulas above. In one, some compact entry equals the doubled unit. In the other, none does. Both have the doubled unit in their arithmetic. Asking if the compact table ever returns it asks whether the corresponding cube root exists. The earlier `tn_one` proves that a relation covering both point sets preserves and reflects one table exactly if it does so for the other. Hence neither whole table matches across the two examples. Agreement of units across evaluations cannot distinguish these examples.

## What suffices to compare entire solutions?

Fix a presentation of the incidence recovered from the compact table. Use the line of scalars fixed by the adjoint. The order \(a\le b\) means that \(b=a+d\) for a represented norm \(d\). Write \(G\) for the scalars generated from zero and one by addition, negation, multiplication, nonzero inversion and nonnegative square roots.

The [restricted test](ReturnCompletionDecided.lean#L48) asks for a least upper bound on the fixed line for every inhabited, bounded subset \(U\) of \(G\) satisfying

\[
 \forall g\in G,\qquad U(g)\lor\neg U(g).
\]

This is a proposition at each generated scalar. It requires no program for deciding membership. The bound may lie outside \(G\). The [test on the compact table](ReturnCompletionPreserve.lean#L49) asks for such a presentation, and the [invariance theorem](ReturnCompletionPreserve.lean#L88) proves that any presentation gives the same answer.

1. [Density](ReturnCompletionDensity.lean#L152) means a strict interval cannot exclude every generated scalar. This negative formulation supplies no witness by choice.
2. Compare a scalar with every generated scalar below it. On lines with that density property, [equality of the realized cuts](ReturnCompletionSelection.lean#L70) in both directions is necessary and sufficient for agreement of both whole kernels, given a matching of the generated lines. This criterion does not assume completeness.
3. With the restricted test in both planes, [transfer bounded cuts](ReturnCompletionBounded.lean#L49), then use [inversion and negation](ReturnCompletionLift.lean#L49). Comparison with a fixed scalar is decidable at generated scalars. The resulting relation preserves [sums](ReturnCompletionAdd.lean#L135), [squares](ReturnCompletionSquare.lean#L137) and [products](ReturnCompletionProduct.lean#L48).
4. The [arithmetic correspondence](ReturnCompletionRigid.lean#L96) between the two fixed lines is unique up to pointwise equivalence. The [plane result](ReturnCompletionClass.lean#L50) gives a correspondence that preserves the unit, operations, both kernels, both quadrances and both spreads. There can be symmetries of the plane and repeated names for a point. Plane correspondences need not be unique. Given one passing reference, agreement of [the compact kernel alone](ReturnCompletionClass.lean#L79) characterizes passage of the test among solutions.

## What is the logical cost?

[Compact radial quadrances](ReturnCompletionRadial.lean#L96) fill exactly \([0,1)\) in the recovered line. The [unrestricted test](ReturnCompletionWindow.lean#L58) takes arbitrary inhabited subsets of these readings and allows 1 as an upper endpoint. It [recovers](ReturnCompletionTable.lean#L60) the ordinary least upper bound property for the entire fixed line through [normalization](ReturnCompletionInterval.lean#L124). For accepted solutions the [precise relation](ReturnCompletionClass.lean#L71) is

\[
 \text{unrestricted test}\quad\Longleftrightarrow\quad
 \text{restricted test}\ \land\ (\forall P:\mathrm{Prop},\ \neg P\lor\neg\neg P).
\]

For example, take zero and include a fixed positive reading just when \(P\) holds. [Existence of the supremum](ReturnCompletionLogic.lean#L60) is equivalent to weak excluded middle for \(P\). Requiring [a maximum in this set](ReturnCompletionLogic.lean#L86) is equivalent to \(P\lor\neg P\). The comparison proof uses the restricted test alone. The equivalence does not establish logical independence of these principles.

## Growth and exhaustiveness

A sequence of finite states that eventually contains every point [rules out even the restricted test](ReturnCompletionDecGap.lean#L134). The proof also covers repeated names. At each stage, the [refinement](ReturnCompletionAvoid.lean#L48) keeps the middle third of a gap avoiding the batch of compact readings. [Finite traces](ReturnCompletionNest.lean#L67) determine both endpoints without choosing an infinite sequence of witnesses. If every reading is eventually listed, each one falls strictly to one side of the resulting cut. Under the density conclusion this gives a [bounded subset of generated readings with decided membership and no supremum](ReturnCompletionDecGap.lean#L71).

With unrestricted completeness, the [stronger conclusion](ReturnCompletionGap.lean#L75) produces a single realized reading missed by the whole sequence, on both tables. Under the stated marked return hypotheses, [one legal successor](ReturnCompletionGrowth.lean#L64) can include a missed reading. This proves that such a step is permitted. It does not force a particular evolution to take that step. Continual growth alone does not require an exhaustive sequence.

## Audit and remaining work

[Finite recording](ReturnCompletionRecord.lean#L65) includes the selected formulas, comparison criterion, logical split, obstruction to exhaustion and the recording rules. Each conditional theorem retains its hypotheses. The replay checks Lean proof terms and the project's recording statements. It does not derive Lean's inference rules from a physical datum.

The [inventory](completion-inventory.md) contains 118 new theorems and 14 definitions in 32 modules. The [inputs](completion-inputs.md) expose the restricted test down to its primitive dependencies. Each new declaration has an empty axiom list. The [kernel replay](completion-replay.log) checked 9,322 submitted declarations including 7,095 theorems, plus 102 generated recursors, from an empty environment at trust level zero. A deliberately corrupted proof was rejected. The checked closure excludes Mathlib, opaque declarations, quotient primitives, classical choice, propositional extensionality and placeholders. No classification by families enters the proofs.

The [audit](completion-audit.json) gives the full signatures and overlapping dependency sets.

| Key | Count | Scope |
| --- | ---: | --- |
| basis | 25 | Restricted least upper bound test |
| plain | 68 | Unrestricted test on readings |
| direct | 7,316 | Proofs and definitions for 124 new declarations independent of concrete field models |
| weak | 7,179 | Density, comparison of cuts and arithmetic |
| chain | 7,219 | Logical split, gaps and possible continuation |
| readings | 7,999 | Conditional classification, using the earlier common generated line |
| operators | 9,171 | Counterexamples and finite recording |

The [historical ledger](completion-history.json) retains 4,908 of 7,343 statements. The new results leave 2,435 historical statements unresolved. Proving the restricted test for an intended solution, justifying which cuts reproduction realizes, and identifying an analytic CH²/CP² model remain open. Any argument forcing completeness would need to distinguish the two counterexamples or change what is being required of the state.

Run the offline inventory and archive checks with

~~~sh
python3 -B check_completion.py
~~~

Fresh elaboration uses the local Lean 4.29.1 toolchain and compiled predecessors on the [recorded search path](lean_path.txt). Kernel replay starts from an empty environment.

~~~sh
ulimit -s 65520
python3 -B replay_completion.py
~~~
