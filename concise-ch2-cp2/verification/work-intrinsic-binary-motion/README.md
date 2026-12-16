# From incidence to the comparison table

[Binary.criterion](BinaryTable.lean#L69) proves the following equivalence on the original point type \(X\), for a binary relation \(Q\) and marks \(e,f,o\).

\[
 \mathrm{Binary.Law}(Q,e,f,o)
 \quad\longleftrightarrow\quad
 \exists K,\quad Q\equiv\mathrm{Links}(K)
 \ \land\ \mathrm{Repeat.Law}(K,e,f,o).
\]

Here \(K(x,y,z)\) means that comparing \(x\) and \(y\) gives \(z\). Agreement means an equivalence at every tuple. [The input](proofs/Datum.lean#L441) contains no comparison table, field, list of geometries, commutation law, prescribed cubic, or chosen stream of point values. The [earlier reproduction law](proofs/Datum.lean#L432) is recovered in full, including its orbit equation. No exhaustiveness theorem for four families is needed.

## What the binary test asks for

* The [plane tests](proofs/Datum.lean#L275) require an origin, symmetric incidence, [thinness](proofs/Datum.lean#L50), [two sections](proofs/Datum.lean#L267), [exchange of axes](proofs/Datum.lean#L122), [a sweep](proofs/Datum.lean#L55), and a slide with a contact. Thinness means that equal rows preclude provable inequality of the points.
* One incidence correspondence \(D\) preserves each ray. It has \(e\mathrel D i\mathrel D y\) with \(Q(e,y)\). A [correspondence](proofs/Datum.lean#L42) covers both sides and preserves and reflects every incidence. The contact after the second step [forces the half-turn at the unit](BinaryContact.lean#L53).
* With that same \(i\), every [printed expression graph](proofs/Datum.lean#L201) meeting the [rate condition](proofs/Datum.lean#L182) has exactly one [intersection](proofs/Datum.lean#L215). This is a statement about the prescribed incidence neighbourhoods.
* Every nonzero point on the marked axis either occurs as such an intersection or is incident with one.

The marks are parameters. [Binary.unmarked](BinaryTable.lean#L98) also gives the existential version. The tests use projective constructions for addition, multiplication, adjunction, and inverse in the expression and neighbourhood language. Those constructions unfold to incidence predicates. Their algebraic laws still require proof.

## Why the constraints work together

[Binary.density](BinaryFix.lean#L73) uses a weaker premise for the algebraic step. The point \(i\) need only lie on the axis and be an image of \(e\) under a correspondence. For each nonzero axial point one may use a different printed graph with a unique intersection. This step has no rate condition and no demand that all graphs converge.

1. Any incidence correspondence fixing \(e,i\) fixes the printed values. It takes an intersection of the graph to an intersection of the same graph. Uniqueness fixes that endpoint. Uniqueness of its axial neighbour covers the other case. This [fixes the axis](BinaryFix.lean#L54).
2. Compose two motions agreeing at the marks, reversing the second. Applying the previous step to the composite gives [agreement on the ray](BinaryForce.lean#L51).
3. The image of the unit has unit norm. The resulting rigidity forces unit factors to commute. The [Cayley transform and decomposition into trace and skew parts](BinaryNormal.lean#L52) extend commutation to all axial factors. Thus the earlier dilation test and [commutation laws](BinaryFix.lean#L82) follow.

The dependency closure of the density proof has 935 declarations including 686 theorems. It contains no comparison kernel, half-turn, phase-image definition, or fast-graph predicate.

For the full equivalence, [reorientation](BinaryOrient.lean#L53) shows that all admissible choices of phase print the same rapid graphs. [Binary.start](BinaryLaw.lean#L97) identifies the law with the earlier Start and the [intersection and coverage condition](BinaryInput.lean#L53). The [report equivalence](BinaryReports.lean#L110) recovers the old in-place reports and reproduction test from these observations under local return.

## Exactly what is selected

[Binary.select](BinarySelection.lean#L65) constructs \(K=\mathrm{Dual}(Q,e,\mathrm{true})\), the [compact cubic](../work-native-projective-closure/NativeSeedCube.lean#L17). Its recovered incidence agrees with \(Q\). At the same marks [every solution agrees with this table](BinaryTable.lean#L87). If the marks vary while \(Q\) stays fixed, the origin is unchanged, the tables agree exactly when the units agree, and [all correspondences between them](BinaryTable.lean#L78) are precisely the incidence correspondences carrying one unit to the other.

The recovered table reproduces itself, has whole comparison and no pole. The unique partner up to agreement is the opposite sign and has a pole. The [intrinsic chart](../work-native-intrinsic-bits/NativeIntrinsicBitsEntry.lean#L27) includes quadrance, spread, arithmetic, inverses and point logic. Applying the [previous selection theorem](../work-intrinsic-reproduced-motion/RepeatSelection.lean#L79) gives the scale, perpendicular directions, conjugate phases and four readings up to row equality. The [fold](BinarySelection.lean#L51) records the input law, its reproduction on the recovered incidence, and the equivalence itself.

## What remains open

The result determines a table **given a passing incidence and unit**. It does not establish existence or uniqueness of such an incidence from bare reproduction, or identification with the standard analytic CH²/CP² spaces. The two sections, exchange and slide remain substantive geometric inputs. The plane tests alone do not specify a complex phase.

There is an [explicit countable example](BinaryEntry.lean#L30) satisfying Start, the required two-step motion, axial coverage, and uniqueness whenever an intersection exists. It refutes total convergence for that motion. This is a proof of failure of a universal statement. It does not exhibit a particular missing intersection. A positive existence proof would also have to account for the [earlier decision consequence](../work-intrinsic-reproduced-motion/RepeatDecision.lean#L190) for every binary sequence.

## Verification

* The [input inventory](Inputs.md) counts 55 project declarations reachable from the binary law, compared with 97 from the prior law. These counts include generated declarations and measure dependencies, not independent assumptions. The complete [standalone equivalence](proofs/Datum.lean#L454) uses 110 project declarations and 14 Lean declarations. No theorem occurs inside the input formula.
* The [declaration inventory](Declarations.md) covers 30 theorems and two definitions in 13 modules. The [full graph](probes/declarations.jsonl) records types and immediate dependencies. The [audit](foundation-progress.json) compares two fresh builds, checks axiom lists and separates selection, equivalence, the example, and the combined proof.
* The source build imports earlier verified work. All [37 historical classification modules](forbidden.txt) are on that import path. Their declarations are rejected throughout the exported proof closures. The similarly named [clock calculation](../work-native-complete-sweep/NativeCompleteFamily.lean) varies run length on one geometry. The [four historical controls](probes/Scope.log) show the three standard Lean axioms outside the new proof closures.
* The [direct export](proofs/Direct.log) contains 3,986 proofs. The [combined export](proofs/Binary.log) includes 9,556 underlying proofs and their recordings in a constructed table and in every full realization. Both exports replay from empty environments at trust level zero, without axioms or quotient primitives. No Mathlib declarations enter the source build or either export.
* The [standalone checker](proofs/Check.lean#L68) compares the independently compiled statement and its definitions, then derives \(P\to(\mathrm{Binary.Law}(Q,e,f,o)\to\mathrm{VerifiedBit}(\mathrm{Dual}(Q,e,\mathrm{true}),P))\). It checks the rule on every theorem and on itself, giving 3,987 and 28,669 checks respectively. Recording requires a proof of \(P\). It cannot supply the missing proof of the input law. Lean type theory and kernel checking remain the foundation.
* [Seven mutation tests](proofs/negative.py) change the second contact, endpoint uniqueness, coverage, plane tests, and three parts of the previous law. The checker must reject each changed definition.

Run from this directory. The standalone checks use only the proof bundle and Lean 4.29.1. Set BINARY_LEAN_ROOT if needed.

```sh
python3 -B check_entrypoint.py
python3 -B probes/query.py Binary.select --to Binary.density
python3 -B probes/query.py Binary.density --to Binary.normal_commutes
python3 -B proofs/recheck.py
python3 -B proofs/negative.py
python3 -B check_entrypoint.py --rebuild
```
