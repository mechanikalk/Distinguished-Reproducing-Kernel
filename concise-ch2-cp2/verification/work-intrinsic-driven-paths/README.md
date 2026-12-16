# Selection by reuse of a comparison

[Driven.select](PathSelection.lean#L49) starts with a ternary relation K on an arbitrary type and three marks e, f, o. It derives the compact cubic and constructs the signed pair on the plane of flags. No candidate list or exhaustiveness theorem occurs in the proof.

## What the datum asks for

Write K(x,y,z) for “the comparison of x and y gives z”. [Links](proofs/Datum.lean#L239) is the incidence derived from K. A [script](proofs/Datum.lean#L448) is a graph of values of printed expressions, with a starting phase recognized by incidence and a bound on the rate of approach. The [response](proofs/Datum.lean#L396) compares the images that persist through the successive finite tests.

The [four conditions](proofs/Datum.lean#L451) apply together to the same K and marks.

1. [Focus](proofs/Datum.lean#L442) requires a probe symmetry taking each point to a reported value and leaving an already aligned point there. Reports still use [traces with paired point emissions](proofs/Datum.lean#L402).
2. [RawSwap](proofs/Datum.lean#L271) requires a probe symmetry interchanging e and f.
3. [OrbitEquation](proofs/Datum.lean#L369) requires agreement with the joint reading after the allowed changes of inputs. This is a substantive constraint on the entire table.
4. For each script U, let S be its response. Somewhere in S there must be an output that S can use again, in either input position.

\[
  \exists x,y,z,a,b,\quad S(x,y,z)\ \land\ \big(S(z,a,b)\lor S(a,z,b)\big).
\]

Only the fourth requirement changes from the [earlier test, Active](../work-intrinsic-action-frame/ActionCriterion.lean#L50). It now checks every fast printed graph, even when no function emitting all of its points has been given. It asks for two composable entries, possibly the same entry twice. The [input index](Inputs.md) lists the underlying definitions. They include projective operations defined by incidence and an expression language. Bare invariance of a relation under its symmetries has yet to yield these conditions.

## What follows

* [Reuse](PathReuse.lean#L54) gives a common intersection of the tests. If the first input is the origin, the output must be the unit, so the next use supplies a nonzero input. Otherwise the first comparison already does. The same proof works in either orientation.
* [Lifting and descent](PathPull.lean#L52) transfer scripts and their intersections between points and flags. A [flag](proofs/Datum.lean#L215) carries a point and a partner related by the intrinsic adjoint. At any one marked time the printed expression has a value. [Individual samples suffice](PathLimit.lean#L48) to equate a common intersection with a limiting point and prove its uniqueness. The proof never assembles the witnesses at every mark into a function.
* [Completion](PathFinish.lean#L57) and [the converse](PathReturn.lean#L47) give the [equivalence with the full flag solution](PathSelection.lean#L88). Under the first three requirements, reuse per script, one surviving incidence per script, and [one cell S(x,y,y) per script](PathReuse.lean#L92) are equivalent. Each forces **every comparison with its exact label** to be restored. This concerns agreement at every triple.
* [Iteration](PathIterate.lean#L68) proves that the returned table satisfies the same four conditions. Each stage verifies those conditions and the rule that allows the next return. A [sequence of tables](PathIterate.lean#L90) repeating a given script is explicitly constructed.
* [Selection](PathSelection.lean#L49) gives a total, single-valued comparison in the sense of existence and uniqueness, the intrinsic chart and point logic. On flags both signs give closed tables with the same incidence. Precisely the compact sign satisfies whole comparison. The other sign has a pole. The crossing constructions recover addition, multiplication, quadrance and spread for the indicated signs. Any two passing tables admit a correspondence in both directions preserving the two arguments and the output.
* [Closure on the original carrier](PathSelection.lean#L91) has a separate test for a nontrivial incidence relabeling fixing the two frame marks. Feedback alone gives full closure on the flag carrier. No pointwise bijection of all original carriers has been assumed.

## Relation to the older test

[Driven.graphs](PathBridge.lean#L75) proves equivalence with Active for every function graph. For an arbitrary relation with Active, [one particular path suffices](PathBridge.lean#L50). Its starting point and three comparison inputs are obtained before the path is requested. Both inputs and their partners use [the same path](PathDiagonal.lean#L48).

The [schedule](PathSchedule.lean#L90) visits every finite word. In the recovered real interval the three steps take the form \((1-cu)^3\), with \(c\) equal to \(1/6,1/4,5/18\). Two consecutive steps with \(c=1/6\) put every starting value in \([0,1]\) inside \([1/2,3/4]\). The [mesh estimate](PathMesh.lean#L70) then works independently of the earlier path. [Density](PathDense.lean#L49) allows a search over natural indices for each approximation. The schedule is an existence argument and its index bounds grow very quickly.

[Every finite segment](PathRun.lean#L72) exists under Active. [The infinite path](PathRun.lean#L82) is equivalent to having those segments available simultaneously as one sequence. Deriving that sequence or the general upgrade from Active alone remains open. Neither the schedule nor a supplied infinite comparison path occurs in the direct selection proof.

## Scope

[The countable cubic example](PathEntry.lean#L29) passes the first three tests and has every driven path. On one script each finite cutoff returns the original table. The limiting response verifies every proved proposition but has no incidence. No choice of marks makes this example satisfy Feedback. Recording the truth of proved statements alone cannot establish this selection condition.

[Existence](PathSelection.lean#L98) is equivalent to existence of a closed whole table. No unconditional witness has been constructed. [Feedback implies WLPO](PathSelection.lean#L105), the assertion that for every Boolean stream, either all entries are false or it is impossible that all entries are false. The results concern the intrinsic signed geometry. Identification with the standard analytic spaces CH² and CP² is open.

## Verification

```sh
python3 -B check_entrypoint.py
python3 -B proofs/recheck.py
python3 -B probes/query.py Driven.select --to Driven.reuse_hit
python3 -B probes/query.py Driven.graphs --to Driven.universal
python3 -B check_entrypoint.py --rebuild
```

The first command checks both recorded builds and inherited inputs. The second checks the two standalone exports. The queries trace individual proof dependencies. The last command repeats compilation and replay.

Two clean builds produced identical audit reports and byte-identical compressed proof exports.

* [The independent statement](proofs/Datum.lean#L460) has just the implicit Init import. [The checker](proofs/Check.lean#L68) compares its formula and all 114 project declarations among its 128 dependencies. In a separate negative test, changing “either input” to “both inputs” caused the checker to reject the changed definition of Feedback.
* [The declaration index](Declarations.md) covers 49 theorems and 13 written definitions across 15 modules. Lean generated three additional helpers. [The complete graph](probes/declarations.jsonl) records owners, types and direct dependencies for 13,117 declarations.
* [The selection export](proofs/Direct.log) contains 11,619 declarations including 8,333 proofs. No field model, function table, path schedule or classification theorem from the [37 excluded modules](forbidden.txt) supplies any part of this proof. Ordinary source elaboration still loads those modules transitively. The historical theorem named `family_closed` concerns justification at all depths of a predicate indexed by natural numbers. It contains no list of geometries.
* [The combined export](proofs/Path.log) contains 32,438 declarations including 28,605 proofs. The [membership audit](PathReplay.lean#L181) checks the original 9,535 proofs first and then checks 9,535 recordings in the constructed table and 9,535 conditional recordings for every whole realization. Each recorded statement retains its hypotheses.
* The [audit](path-audit.json) rejects axiom declarations, quotient primitives, partial and unsafe dependencies. Both exports replay from empty Lean 4.29.1 kernel environments at trust level zero with no imports. Ordinary elaboration uses neither Mathlib nor Drk. Four [older control theorems](probes/Scope.log) still report all three standard axioms. These checks concern proof terms relative to Lean’s logic and kernel.
