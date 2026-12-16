# The compact diagonal and its hyperbolic realization

[Binary criterion](RadialGrowthEntry.lean#L71) · [Main theorem](RadialGrowthEntry.lean#L36) · [Recording the recovery rules](RadialGrowthEntry.lean#L53) · [Example without hypotheses](RadialGrowthEntry.lean#L92) · [All statements](growth-inventory.md)

## What is unique?

Fix a comparison table \(K\) satisfying the previous relational return criterion, called `ir_table` in Lean. The result is about subsets of this one table. Here a subset is a predicate on the original names. Equality of subsets means agreement on each name.

**The whole state is the unique radially downward closed subset that reproduces the datum on its own restricted table.** [The proof](RadialGrowthClosed.lean#L60) requires no separate assumption that the subset is a fixed point. Even if another solution uses different names, a map preserving its comparisons whose image is downward closed must [cover every point](RadialGrowthClosed.lean#L44). Neither injectivity nor reflection of comparisons is assumed.

The ambient relation still has to pass the [binary tests](growth-basis.md). These include symmetry, the isolated origin, the specified parallel displacement, turns, contact resolution on the axis and a common return of directions and motions. [rg_outcome](RadialGrowthEntry.lean#L36) starts with those tests at marks e and o. The comparison table, the dual reading and the fixed-state conclusions follow. No premise requests a field, a natural bound, a second chart, a list of geometric families or an adjoint operator.

## How the two tables meet

For a compact chart point \(x\), write \(n=\langle x,x\rangle\). The compact comparison with itself is \(K(x,x)=(1+n)^3\). Compact quadrance \(q\) and spread \(t\) from the origin satisfy

\[
q=\frac{n}{1+n},\qquad t=\frac{1}{1+n},\qquad q+t=1.
\]

[Choose a point](RadialGrowthImage.lean#L64) \(y\) perpendicular to \(x\) with \(\langle y,y\rangle=q\). It lies strictly inside the unit ball. Its hyperbolic diagonal is

\[
K_-(y,y)=\frac{1}{(1-q)^3}=\frac{1}{t^3}=K(x,x).
\]

Lean expresses this with relations for the recovered operations. The equation \(t^3 K(x,x)=1\) comes from the earlier spread identity. The [inverse construction](RadialGrowthInverse.lean#L35) starts at any interior point, takes the inverse of its positive gap \(1-q\), constructs the square value \(n=q/(1-q)\) and realizes it in a perpendicular direction. [rg_cross](RadialGrowthBall.lean#L56) transports both constructions to the original names. [rg_labels](RadialGrowthJoint.lean#L37) proves equality of the two sets of diagonal labels. This does not identify the points or equate the mixed entries of the two forms.

The open ball and the reference unit have intrinsic tests. The order \(x\preceq y\) is read from five compact comparisons. A constant row supplies the unit \(e\), and the [open ball](RadialGrowthBall.lean#L35) consists exactly of points below \(e\) for which the reverse comparison fails. [rg_other](RadialGrowthBall.lean#L52) uses that test and the recovered negative form. There is no independently supplied hyperbolic table.

## Growth and completion

Write \(H(S)\) for the radial downward closure, and \(C(S)\) for adjoining all compact outputs of pairs already in \(S\), retaining all of \(S\). The new [combined update](RadialGrowthJoint.lean#L68) is the following derived operation on a given table.

\[
T=H(C(S)),\qquad
U(S)=H\bigl(T\cup\{K_-(y,y)\mid y\in T,\ y\prec e\}\bigr).
\]

Any initial point gives a compact diagonal at least as large as the unit. Thus \(T\) contains the whole open ball. Its interior hyperbolic diagonals include the compact diagonal of every target point. Each such diagonal lies strictly above its input. Consequently [rg_reach](RadialGrowthJoint.lean#L72) proves, for every \(x\),

\[
x\in U(S)\quad\Longleftrightarrow\quad \exists z,\ z\in S.
\]

This update uses radial closure over the ambient table. It is a mathematical operation on predicates. A single update can admit infinitely many points. It is not a finite enumeration algorithm or a physical time step.

[rg_equiv](RadialGrowthClosed.lean#L80) identifies the inhabited fixed states of \(U\) exactly with the inhabited fixed states of \(H\circ C\) that also reproduce the law internally. [rg_solutions](RadialGrowthJoint.lean#L89) characterizes arbitrary fixed states of \(U\) constructively. Their membership proposition is equivalent at all points. No decision about inhabitation is needed.

The earlier finite compact history still expands strictly. At **each** stage it retains all old comparisons and gains a diagonal reading outside the previous radial closure. [rg_steps](RadialGrowthSteps.lean#L46) realizes that same fresh value on the hyperbolic side inside the first radial hull. [rg_unfinished](RadialGrowthSteps.lean#L58) proves that every positive finite stage lacks at least one such output, even after radial closure.

## The compact growth question

Let \(G\) be the points belonging to the radial hull of **some finite** compact stage. It is the least inhabited fixed state of the compact update. [rg_joint](RadialGrowthSteps.lean#L76) combines several exact tests for the remaining question of whether \(G\) is full.

* The restricted table on \(G\) reproduces the entire datum. Its incidence and motions are recalculated internally.
* Every point in \(G\) with a neighbor in the ambient incidence graph has at least one neighbor in \(G\). The [geometric argument](RadialGrowthPolar.lean#L36) proves that the opposite of the reciprocal polar point realizes the minimum radius of any neighbor. The same test [works on any compact fixed state](RadialGrowthContact.lean#L55).
* \(G\) retains the hyperbolic diagonal of each of its interior points.
* A single [reference cooling test](RadialGrowthHeatUnit.lean#L121) succeeds at every point. For each \(x\) some natural power of the reference diagonal has inverse \(w\) with \(K(x,x)w\leq 1\). The exponent may be zero. The test is expressible in the arithmetic of the table.

The thermal result sharpens the earlier test over natural marks. For a positive integer \(b\) and a natural \(a\), [rg_decays](RadialGrowthHeatScale.lean#L38) tests the shell inequality \((mg)^b<d^a\) eventually at each represented nonnegative scale \(m\). For a point on the advancing front let \(h=1+\langle x,x\rangle\). Then \(d=h^3\) and \(g=d-h^2\). The onset may depend on the scale. For \(a>0\), use the model convention \(T=b/(2a)\). The [sharp criterion](RadialGrowthSteps.lean#L64) is internal reproduction on \(G\) **and** \(b<a\). Testing this stronger decay at \(T=1/4\) alone is equivalent to internal reproduction on \(G\). Bounding the temperature alone has not established decay over every represented scale.

## Can a written proposition rule out the null state?

A [positive-depth record](RadialGrowthRecord.lean#L38) contains a point in the state. Depth zero just states the proposition. At a fixed state of the combined update, a record at any positive depth of \(P\) is [equivalent](RadialGrowthRecord.lean#L46) to the state containing every point and \(P\) being true. Thus **one actual record** suffices to exclude the empty fixed state. The ability to write a formula in the external language supplies no such witness.

[rg_fold_back](RadialGrowthRecord.lean#L85) records the internal table law, the fixed-state equation and both recording rules. [rg_solution](RadialGrowthEntry.lean#L53) includes the characterization itself. Writing a record of a proposition uses a proof of that proposition. In particular, [every compact fixed state can store proofs](RadialGrowthRecord.lean#L63) supplied from outside. Recording the datum for its **own restricted table** at a compact fixed state forces fullness in [rg_internal](RadialGrowthRecord.lean#L81).

[rg_binary](RadialGrowthEntry.lean#L71) returns to the starting binary statement. At each positive recording depth, the unmarked condition is equivalent to the existence of two marks whose computed compact table records the original tests, the recovery and uniqueness results, the live-record test and the recording rule. The reverse implication uses just the two original test records. It never reads a record of the desired conclusion to prove that conclusion.

## Scope and audit

The [closed witness](RadialGrowthEntry.lean#L92) uses the previous countable complex example with a duplicated transverse name. It realizes strict growth, internal reproduction and uniqueness without a field or existence premise. General uniqueness for compact growth without requiring internal reproduction remains open. These theorems do not establish uniqueness across different ambient geometries, completeness of the usual complex field, or a physical unit of length.

[Replay log](growth-replay.log) · [Kernel input](growth-input.txt) · [Dependency signatures](growth-audit.json) · [Historical ledger](growth-history.json)

The main proof introduces 66 theorems and five definitions across 15 modules. All 71 axiom lists are empty. The five definitions describe the restricted table, the other diagonal, the combined update and the two thermal tests. None occurs in the input criterion, which still uses 18 definitions, the parallel displacement structure and constructor, and 13 core logical declarations.

* Lean 4.29.1 replayed 14,640 submitted declarations with 10,825 proofs and 249 additional generated recursors. The kernel checked 14,889 declarations starting with zero imports at trust level zero. It rejected a corrupted proof. A clean copy of the Lean sources produced identical input, log and audit files. All three proof-recording checks cover the 10,825 proofs with their hypotheses preserved.
* Setting aside the example leaves 4,966 declarations, including 3,768 proofs. This general dependency closure is independent of the constructed field model. The main closure contains no Mathlib, Drk, primitive quotient, opaque constant, axiom declaration or [excluded module](forbidden.txt). Elaboration reads the compiled workspace before the independent kernel check.
* The [historical supplement](recovery/README.md) checks 21 original theorem names at their original types with quotient soundness as the sole remaining axiom. It replays conditional versions without axioms, then checks that restoring the argument gives back all 84 affected types and values. This separate audit uses historical definitions from Mathlib and Drk and primitive quotients. It does not supply quotient soundness.
* The strict count remains 4,908 of 7,343 historical statements, including conditional results and generated helpers. The remaining 2,435 consist of 2,271 statements in the unresolved type group, 162 literal equalities of propositions and two search statements. [The new survey](recovery/recovery-audit.json) finds eight of the 2,271 now have types free of axiom dependencies while their proofs remain open.

A zero-axiom replay is a check within Lean's type theory. It retains the kernel rules. The proof-recording theorems do not derive those rules from scratch.

## Rechecking

The portable checker needs Python's standard library. It reconstructs the proof input, verifies the saved evidence and inventories and invokes the separate historical checker.

```sh
python3 -B check_growth.py
```

Fresh Lean replay additionally uses the compiled workspace and toolchain named in [lean.sh](lean.sh) and [lean_path.txt](lean_path.txt). The archive includes the pinned preceding development and evidence. Compiled libraries and the toolchain are external.

```sh
ulimit -s 65520
python3 -B replay_growth.py
python3 -B recovery/replay_recovery.py
```
