# What fixes the two kernels?

**For a fixed incidence and unit satisfying the geometric conditions, every successful evaluation gives the same two kernels.** The [existence and formula theorem](ReturnProjectivityLaw.lean#L68) also produces a successful evaluation. The hypotheses specify a binary relation Q, a reference e and an origin o, with conditions on their motions. There is no list of candidate families.

Write h for the recovered pairing and 1 for the reading at e. The two comparison tables on the affine chart are

\[
 K_+(x,y)=(1+h(x,y))^3,\qquad
 K_-(x,y)=\operatorname{inv}_0((1-h(x,y))^3).
\]

Here \(\operatorname{inv}_0\) gives the multiplicative inverse away from zero and gives zero at zero. This convention makes the second table total. Agreement in Lean is an equivalence for every pair of inputs and every possible output label. The unit of the resulting compact table is unique. The earlier theorem `dr_calibration` in the [preceding package](ReturnDirection.zip) compares any two returning tables with the same incidence. Agreement of both tables and both partners is equivalent to agreement of their uniform unit readings.

Even if the two degrees are varied independently, [one interior comparison](ReturnProjectivityDegree.lean#L41) determines both. Take the supplied nonzero interior point x and its opposite a, and put \(t=1+h(x,x)\), \(d=K_+(x,x)\), \(z=K_-(a,x)\). For all natural m and n,

\[
 (t^m=d \;\land\; t^n z=1)
 \quad\Longleftrightarrow\quad (m=3 \;\land\; n=3).
\]

The full formula theorem handles arbitrary successful replies. The degree test rules out alternative natural exponents on the recovered base. Both results concern the evaluation defined in this development, which follows a comparison and a reference together up to the prescribed return. The proofs do not derive the choice of that evaluation procedure from preservation and growth alone.

## Simultaneous restrictions

The [input inventory](projectivity-inputs.md) gives the Lean definitions. A [paired motion](ReturnProjectivityBase.lean#L40) consists of two total, onto relations on point names. The first acts on the first input and the second acts on the second input. They preserve every incidence test made by dilating the second input. The dilations are defined by radial alignment and preservation of agreement on each line of probes. They require no scalar operations. [On a returning table](ReturnProjectivityEquiv.lean#L69) these motions are exactly those preserving every labelled comparison in both orders. [Both signs](ReturnProjectivityPolar.lean#L90) give the same motions.

| Input | Mathematical role |
| --- | --- |
| [Geometric base](ReturnProjectivityReconstruct.lean#L41) | Symmetric incidence with the stated row separation and origin, a parallel displacement, enough turns to reach the reference axis and a decision between contact and no contact on that axis. [The two motion conditions](ReturnProjectivityFrame.lean#L41) give access to each live axial point with a unique name and supply one motion fixing the reference direction and each direction missed by its probes while moving a direction among its neighbours. |
| [Upper bound](ReturnProjectivityBound.lean#L40) | Once two distinct live directions are fixed, each further fixed point lies on one of them or all directions are fixed. The disjunction is constructive. This and the base suffice for both kernel formulas. |
| [Lower bound](ReturnProjectivityBase.lean#L55) | Every paired motion has a live invariant direction in its first leg. Together with the other two clauses this gives [extension of each nonempty finite batch](ReturnProjectivityLaw.lean#L89) with the required extra witnesses. |

The upper bound does two jobs.

1. [Pulling back two neighbours](ReturnProjectivityQuiet.lean#L40) gives a live point f missed by the entire reference axis. The base supplies a motion fixing the directions of e and f while moving another direction. The upper bound [confines all missed points](ReturnProjectivityFrame.lean#L73) to the direction of f. This [recovers the two-axis chart](ReturnProjectivityReconstruct.lean#L46).
2. On that chart right multiplication by any nonzero a [has a partner](ReturnProjectivityRight.lean#L57) and fixes the directions \((1,0),(0,1),(1,1)\). It must fix \((1,b)\) as well. The right action gives \((a,ba)\) and the matching left dilation gives \((a,ab)\). Hence [multiplication commutes](ReturnProjectivityRightFrame.lean#L72). Conversely, the [span argument](ReturnProjectivitySpan.lean#L69) and [third fixed direction](ReturnProjectivityThree.lean#L84) prove the [upper bound from commutativity](ReturnProjectivityBound.lean#L61) on the chart.

Thus [base and upper bound together](ReturnProjectivityReconstruct.lean#L60) are equivalent to existence of a transverse mark satisfying the earlier `Start`. The earlier [angular and commutation tests](ReturnProjectivityReconstruct.lean#L75) follow. There is also an [alternative test on a trial](ReturnProjectivityTrial.lean#L63) in which the three-direction condition replaces a finite bound on possible outputs at one cell.

## What remains open

The three clauses [together](ReturnProjectivityLaw.lean#L41) give a necessary and sufficient condition for [the earlier return law on a thin presentation](ReturnProjectivityLaw.lean#L54). The [unmarked version](ReturnProjectivityFixed.lean#L41) allows a presentation by rows and either polarity. For each admissible unit the [selection theorem](ReturnProjectivityFixed.lean#L59) characterizes exactly the accepted pair. [Reading back](ReturnProjectivityFixed.lean#L64) from either output recovers the same pair and the same unit, with agreeing quadrance and spread. These are equivalences with established conditions. The base and bounds are substantive hypotheses when starting from an arbitrary relation.

* [A closed example](ReturnProjectivityExamples.lean#L54) satisfies the full test in a model with a growing history that eventually contains every finite batch.
* [The real example](ReturnProjectivityExamples.lean#L73) satisfies the geometric base and upper bound, expansion, a unique unit and all 3/2 responses. A quarter-turn has no live invariant direction. Those properties together therefore do not imply the lower bound.
* [A second example](ReturnProjectivityExamples.lean#L85) has both kernels, expansion, a unique unit, ordered products and the decay threshold. It lacks a 3/2 response at the unit and fails the lower bound on both signs.

The [readback theorem](ReturnProjectivityExamples.lean#L41) and the preceding package identify the lower bound on a returning table with the full finite growth criterion and with square roots for all recovered scalars. This does not prove analytic completeness. It remains to derive the geometric tests and evaluation from the intended primitive requirement, or delimit which parts are independent. Uniqueness of the underlying geometry across different incidences and selection of the complete complex spaces CH² and CP² remain open.

## Verification

The [inventory](projectivity-inventory.md) lists 74 theorems and 11 definitions in 19 modules. Each has an empty axiom list. The [replay log](projectivity-replay.log) records 8,612 submitted declarations including 6,539 proofs and 93 additional generated recursors, for 8,705 checked declarations in an initially empty environment at trust level zero. A corrupted proof was rejected. The [audit](projectivity-audit.json) excludes Mathlib, opaque declarations, quotient primitives, placeholders, `Classical.choice`, `propext` and `Quot.sound` from the checked closure. The general results use 6,613 declarations without the three closed model examples.

The marked input `pj_law` has a dependency list of 42 declarations, with 24 project definitions, two structures with their constructors and 14 logical declarations. The unmarked version adds a relation for intrinsic sums in changing polarity. Neither input uses the trial, powers, tables or growth procedure. The proofs use earlier constructions, including trial machinery in the two-axis proof. Recording the [recovery rules](ReturnProjectivityFixed.lean#L73) at arbitrary finite depths still requires proofs of the recorded propositions. The replay relies on Lean's underlying proof rules.

The [historical ledger](projectivity-history.json) accounts for 4,908 of 7,343 earlier entries. The 2,435 remaining entries are unchanged. These new equivalences receive no automatic credit against that backlog.

Run the offline checks, including the archived predecessors, with

~~~sh
python3 -B check_projectivity.py
~~~

For fresh elaboration using the local Lean toolchain and compiled predecessors in [lean_path.txt](lean_path.txt), followed by an independent replay, run

~~~sh
ulimit -s 65520
python3 -B replay_projectivity.py
~~~
