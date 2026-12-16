# Recovering zero and comparing units

[Shorter return condition](ReturnExcReturn.lean#L39) · [Isolation](ReturnExcIsolation.lean#L40) · [Tests for agreement](ReturnExcGates.lean#L62) · [All statements](exc-inventory.md) · [Expanded inputs](exc-inputs.md)

## What changed

The preceding [package](ReturnTrans.zip) required three facts together as **tr_mark**. The new [equivalence](ReturnExcReturn.lean#L79) removes all three for the same binary relation \(Q\), reference \(e\), candidate origin \(o\) and motion \(M\). It leaves the other conditions unchanged.

| Deleted input | Where Lean recovers it |
| --- | --- |
| \(o\) is radial to \(e\) | [The unreachable point is on the axis](ReturnExcCoverage.lean#L65) |
| \(Q(e,e)\) is false | [Recovery of the calibration](ReturnExcReturn.lean#L74) |
| Some \(a\) satisfies \(M(a,o)\) and \(Q(a,e)\) | [Predecessor at the silent point](ReturnExcReturn.lean#L43) |

The two names still occur as parameters. The theorem derives their distinctness and shows that \(o\) is uniquely determined by incidence. Two admissible presentations can still choose opposite units. A [closed example](ReturnExcModels.lean#L60) exhibits this on an enumerable carrier.

## Why the omitted point must be zero

Write \(x\sim y\) when \(Q(x,t)\leftrightarrow Q(y,t)\) for every \(t\). The axis of \(k\) consists of \(k\) and the points sharing no neighbor with it. A point is quiet relative to \(k\) if it has no contact with that axis. A projection records all contacts with one axis.

The [isolation theorem](ReturnExcIsolation.lean#L40) uses a weaker set of hypotheses than the full return theorem.

* Incidence is symmetric. A total, onto **parallel** motion preserves and reflects equality of projections in every live direction. It takes \(o\) to \(e\). For each step \(x\mapsto y\), either \(Q(x,e)\) holds or \(y\) has a contact on the axis of \(e\). See [ex_shift](ReturnExcProjection.lean#L37).
* A positive iteration of quiet directions returns to the reference and lies within its axis up to rows. Every radial target is either \(o\) or accessible from \(e\) by a paired motion. The two components preserve alignment, and applying them to the two ends of a comparison preserves incidence both ways.
* An incidence-preserving correspondence can take each point into alignment with \(e\).

These conditions do not request the three calibration facts, uniqueness of names, a surviving transverse comparison, crossed comparisons, arithmetic or a kernel formula. The argument has three steps.

1. [The motion sends the neighbors of \(e\) precisely to the quiet projection class](ReturnExcProjection.lean#L65). If all radial targets were accessible, then quiet directions would be reciprocal. [Two quiet steps](ReturnExcPaths.lean#L54) would return to the initial direction. The [projection intersection argument](ReturnExcProjection.lean#L79) contradicts this putative [complete coverage](ReturnExcCoverage.lean#L39). Only \(o\) can be missing. All paired motions fix its row.
2. Suppose every paired motion also fixed the reference row. Every point could then be taken to one of the two marks, up to rows. [Angular return bounds the quiet class](ReturnExcBound.lean#L71) by two distinct rows. The motion transfers that [bound on neighbors](ReturnExcNeighbors.lean#L57) to \(e\), and to \(o\) if it has a loop. A common neighbor of \(e\) and a quiet image of \(e\) [cannot be turned to either mark](ReturnExcStationary.lean#L39). The argument uses the defining alternative for radial points and needs no choice of a common neighbor.
3. Since the reference moves, [a contact at the exceptional point is impossible](ReturnExcMoving.lean#L39). Lean proves, on the original point names,
   \[
   x=o\ \Longleftrightarrow\ (\forall t,\neg Q(x,t))
       \ \Longleftrightarrow\ \text{every paired motion fixes the row of }x .
   \]
   [Every other point has a contact](ReturnExcIsolation.lean#L48). The [fixed row result](ReturnExcIsolation.lean#L69) concerns paired motions. The displacement itself [fixes no row](ReturnExcArithmetic.lean#L56) under the full return law.

## Two uses of this result

**Kernel selection.** The [plane test](ReturnExcPlane.lean#L38) uses weak separation of names, uniqueness for live radial targets, turns preserving the paired readings, and one surviving transverse comparison. Given the crossed comparison for each pair of paired motions, [every full reply](ReturnExcPlane.lean#L85) to the sparse seed selects the same compact cubic, reciprocal partner and consistent unit. The seed keeps the zero output on incidence and the unit output on the origin row. A [closed example](ReturnExcModels.lean#L69) satisfies this test but has no simultaneous return of the stronger kind.

**Simultaneous return.** The [new condition](ReturnExcReturn.lean#L39) asks for symmetry, the motion with one surviving transverse comparison, walks in which a radial target and the returning direction are attained together, and crossed comparisons for the walks and turns. It permits duplicate point names. It is equivalent to the earlier [marked return](ReturnExcReturn.lean#L82) and gives the [reconstruction from the binary relation](ReturnExcReturn.lean#L85) with existential marks. The additional calibration facts are conclusions in both versions.

## A common unit tests the entire comparison

On the stronger condition, the observed motion is [intrinsic addition by the unit](ReturnExcArithmetic.lean#L38) up to incidence rows. On the axis the relation is [exactly \(x\mapsto 1+x\)](ReturnExcArithmetic.lean#L65) on point names. The direct proof passes through a separated presentation and carries the result back. [An explicit model](ReturnExcModels.lean#L39) demonstrates that the conclusions also apply when **Thin** fails.

Take two such solutions, possibly on different point types, and a total, onto correspondence \(G\) that preserves and reflects their incidence. It need not be a function. Match one input across \(G\). Perform the two unit motions, and compare the transported output to the other output by rows. The [comparison theorem](ReturnExcCompare.lean#L43) and [combined tests](ReturnExcGates.lean#L62) show that each condition below is equivalent to the others.

* The two output rows agree for this one input.
* \(G\) matches the two unit points.
* \(G\) carries every entry of the compact table. Carrying every entry of the reciprocal table is independently equivalent.
* A compact diagonal spread reading in one presentation matches one in the other. The two measurement locations can be arbitrary.
* \(G\) carries the recovered multiplication relation, the AND relation or the OR relation. Each works separately.

The proof identifies the projective bits by \(x^2=x\). Their only possible values are the origin and the unit. The unit is the only one with a contact, so a correspondence preserving either truth table [must carry it](ReturnExcGates.lean#L44). This yields preservation of addition, subtraction, multiplication, exponentiation, both logical operations and the inverse relation, as well as projective quadrance and spread for both signs. This concerns the derived point operations within two admissible solutions. It gives no construction of the starting relation from Boolean logic alone.

## What the recording and audit establish

[Recording at every finite depth](ReturnExcRecord.lean#L39) includes the reconstructed clauses, arithmetic, readings, exact retention of previous observations and a new diagonal observation outside the previous radial closure. [The recovery rules themselves](ReturnExcRecord.lean#L67) are also recorded. Reading back a conditional statement preserves its hypotheses. This does not eliminate Lean's underlying type theory, establish analytic completion of CH² and CP², or derive the remaining motion and walk tests from equality of successive tables alone.

Lean 4.29.1 checked 61 new theorems and four definitions in 19 modules. All 65 axiom lists are empty. The [log](exc-replay.log) records 8,429 submitted declarations including 6,388 proofs, plus 102 generated recursors. A fresh Lean kernel with zero imports and trust level zero checked 8,531 declarations. It rejected a deliberately corrupted proof. All 6,388 submitted proofs passed the project's membership and recording checks. A second run from a fresh directory produced byte-identical [input](exc-input.txt), log and [audit](exc-audit.json).

The audit excludes Mathlib, quotient primitives, opaque declarations, placeholders, propositional extensionality, classical choice and quotient soundness from the checked dependencies. The abstract results reach 5,782 declarations without the example fields. The isolated proof of zero reaches 134 declarations, and the classification and fixed-row results together reach 137. The expanded input for **ex_joint** contains 14 project definitions, two structures, their constructors and 13 logical declarations. An empty axiom list leaves a theorem's explicit assumptions in place.

The [historical inventory](exc-history.json) remains at 4,908 of 7,343 statements. These results do not claim exact replacements for the remaining 2,435.

Run the offline source, inventory, hash and predecessor checks with

~~~sh
python3 -B check_exc.py
~~~

For a new kernel replay using the local Lean 4.29.1 installation and the compiled predecessors listed in [lean_path.txt](lean_path.txt), run

~~~sh
ulimit -s 65520
python3 -B replay_exc.py
~~~

The compiled modules supply the elaboration environment. The replay submits the transitive proof dependencies separately to an empty kernel environment.
