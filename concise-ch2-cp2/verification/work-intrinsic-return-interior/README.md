# Interior comparisons and growth

For a returning compact table, **the two-step motion law is equivalent to equality of two sets of attainable values inside the unit ball**. The proof works on the recovered incidence geometry. No classification by families, chosen phase or completeness principle enters it.

## The comparison

Write K(x,y) for a label obtained by comparing x and y. The formal relation K(x,y,z) means that z is an output. On returning tables the output is unique. Let U be the unit interior of the incident geometry. Compare the following sets.

| Independent inputs | One pair in opposite orders |
| --- | --- |
| Take u = K(x,y) and v = K(z,w) in U. | Take s = K(a,h) and t = K(h,a) in U. |
| Collect every value K(u,v). | Collect every value K(s,t). |

The right side is always included in the left. The [test](ReturnInteriorPatch.lean#L44) asks for equality. The points generating the labels may be anywhere in the original carrier. Only the two intermediate labels on each side must be inside U. The final value need not be interior.

[With a returning table](ReturnInteriorPatch.lean#L106), this one equality is necessary and sufficient for full finite growth. [Following the earlier one-cell experiment](ReturnInteriorFixed.lean#L72), it is also equivalent to reaching every axial target other than the origin by two applications of a single paired motion. The motion may depend on the target.

Even a single smaller open ball around the origin suffices, provided its radius is nonzero and bounded by the unit. This [local equivalence](ReturnInteriorPatch.lean#L98) has no limiting argument. On the independent side one can even [fix one column](ReturnInteriorColumn.lean#L102) at a nonzero mutual output v at or below the unit, vary the other mutual output through an arbitrarily small neighborhood below v, and only rule out a strictly exterior first output on the reverse side.

## Why the unit boundary matters

Write N for squared radius, d for a self-adjoint output inside the ball, and 1 for the unit. A reversed pair of cells has labels s and its adjoint t. Their pairing j equals s². The raw match K(s,t) = K(d,1) gives (1 + j)³ = (1 + d)³. The cubic by itself allows an ambiguity.

* If j differs from d, the earlier surplus identity gives N(j) = d² + 3(1 + d) = 1 + (1 + d)(2 + d). [Lean proves strict exteriority](ReturnInteriorEscape.lean#L84) in the represented order, using 2(1 + d) = (1 + d)² + (1 − d²). [Squaring preserves and reflects the boundary](ReturnInteriorBall.lean#L90). Excluding exterior s therefore [forces s² = d](ReturnInteriorEscape.lean#L100).
* To recover a square root for a self-adjoint scalar x, take d = x³ and multiply d by the sixth power of 1/(1 + d²). [The product lies inside](ReturnInteriorShrink.lean#L36). A root there yields a root of x by division, handling zero separately. [A second contraction](ReturnInteriorLocal.lean#L97) works for any nonzero represented bound.
* The unit itself is on the boundary. The proof [moves the comparison](ReturnInteriorScale.lean#L86) to an interior output v. Matching the old pair dv and v forces a root of dv². Division by v recovers the original root. [Such a live v exists](ReturnInteriorLocal.lean#L82) in every allowed neighborhood.
* Conversely, the full growth law supplies reversed outputs with the same comparison probes. [Their radii satisfy](ReturnInteriorMean.lean#L39) N(s)² = N(u)N(v). Both [stay within every common bound](ReturnInteriorColumn.lean#L72), with strictness when one old radius is strictly below it.

There is no assumption that all radii are comparable. The [alternative test](ReturnInteriorRead.lean#L66) uses just the ternary table and the five-entry comparison of radii. Its [complete expansion](interior-inputs.md) contains no named unit or square root. The [equivalence](ReturnInteriorColumn.lean#L95) requires an already returning table.

## Relation to the original datum

There are two entry points.

1. [On one compact table](ReturnInteriorFixed.lean#L41), require a full reply preserving the old observations with fresh diagonal outputs, and the equality on U. [The result](ReturnInteriorFixed.lean#L69) is equivalent to separated names and a successful observation starting at the table’s own incidence. The full reply still uses the geometric evaluation procedure.
2. [On a binary input](ReturnInteriorTrial.lean#L41), start with the previous sparse seed and trial. Require a nonempty incidence reproduced exactly. For each old state consisting of the reference and two other points, possibly repeated, ask for a finite successor [retaining the old points and outputs](ReturnInteriorStep.lean#L43). Every comparison between two of those interior outputs must recur through a single reversed pair whose outputs are interior. The witnesses and reproduced value must be in the successor. No size increase, fresh storage assignment, common contact, or measured unit is supplied. [Lean recovers](ReturnInteriorTrial.lean#L78) the uniform unit, the two-step motion, total single-valued comparison and strict growth of every inhabited finite state with storage for all ordered output pairs.

[Allowing row correspondences and either input polarity](ReturnInteriorRun.lean#L40) gives existence exactly on the previous joint geometric condition. At fixed admissible incidence and unit, [the two tables are determined](ReturnInteriorRun.lean#L56) by the recovered pairing h. They are (1 + h)³ and (1 − h)⁻³, with the zero label assigned at the reciprocal pole. [Both output incidences](ReturnInteriorRun.lean#L61) can be used for the next observation. They have the same quadrance and spread readings.

## Examples and limits

* [The positive example](ReturnInteriorExamples.lean#L42) has a single sequence of finite states covering every finite batch eventually and permanently. It meets every open-ball test at every step. The [construction](ReturnInteriorHistory.lean#L79) takes every second stage of an earlier exhaustive history so the enclosing state contains the reproduced output as well as its witnesses.
* [The negative example](ReturnInteriorExamples.lean#L70) satisfies ordinary expansion, the common unit through evaluations, both kernel formulas and extension of every singleton. For each nonzero bound at or below the unit, local equality fails and no exhaustive sequence can meet the corresponding step rule. These are negations of universal or existential statements. They do not name an individual missing label.
* [The finite records](ReturnInteriorFixed.lean#L81) contain the condition, its interpretation by the two kernels, the motion criterion and the readback rule. Recording still uses a proof of what is recorded.

The negative example rules out deriving equality of the two sets from ordinary expansion and a uniform unit alone. Whether the intended operation on the whole state entails this restriction, whether every successful incidence lies in one equivalence class, and how to force analytic completeness all remain open.

## Verification

The [inventory](interior-inventory.md) covers 60 theorem statements and nine definitions across 16 modules. All 69 have empty Lean axiom lists. The [log](interior-replay.log) records an initially empty kernel at trust level zero checking 8,786 submitted declarations including 6,685 proofs and 102 additional generated recursors, for a total of 8,888 declarations. The corrupted proof was rejected. The membership checks in the log concern proof verification results.

The [dependency audit](interior-audit.json) excludes Mathlib, the three standard Lean axioms, quotient primitives, opaque declarations and placeholders from this proof closure. The abstract results use 6,476 declarations. Only the two model theorems require concrete model constructions. The one-table condition has 80 dependencies and the binary observation has 93. Proofs of consequences use additional results. Empty axiom lists leave all theorem arguments intact and rely on Lean’s proof rules and kernel.

The [historical ledger](interior-history.json) retains 4,908 of 7,343 statements with 2,435 open. There is no automatic historical credit for new equivalences.

Run the offline inventory and integrity check, which includes the [preceding package](ReturnForced.zip), with

~~~sh
python3 -B check_interior.py
~~~

For a fresh combined replay using the local Lean 4.29.1 installation and compiled predecessors in [lean_path.txt](lean_path.txt), run

~~~sh
ulimit -s 65520
python3 -B replay_interior.py
~~~

The elaborator uses the local libraries. The fresh kernel starts with zero imports and rechecks the declarations required for these proofs.
