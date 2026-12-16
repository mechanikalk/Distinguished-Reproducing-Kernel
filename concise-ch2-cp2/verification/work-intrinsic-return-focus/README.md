# A first-order incidence sentence for compact-dual return

[Standalone Lean](ReturnFocusPlain.lean#L8) · [Structured sentence](ReturnFocusBasis.lean#L39) · [Kernel equality](ReturnFocusLiteral.lean#L37) · [Recovery](ReturnFocusSolution.lean#L42) · [Existence](ReturnFocusLiteral.lean#L65) · [Proof recording](ReturnFocusLiteral.lean#L47)

## Result

Take a type of points \(X\) and one binary relation \(Q\). The standalone file has no explicit imports. Its sentence \(F(Q)\) is a first-order formula with equality. All bound variables range over points. Even the unit and the origin are bound. There are no field, temperature, family, symmetry-group, motion, function or set parameters beyond \(Q\). Lean's default initialization still applies when compiling the file.

Lean proves both directions of

\[
 F(Q)\quad\longleftrightarrow\quad \mathrm{ir\_datum}(Q)
 \quad\longleftrightarrow\quad
 \exists e,\ Q\equiv\mathrm{Links}(\mathrm{dc\_rebuild}(Q,e))\ \land\
 \mathrm{ir\_table}(\mathrm{dc\_rebuild}(Q,e)).
\]

The equivalence concerns the precise return datum already formalized here. The [marked version](ReturnFocusBasis.lean#L48) keeps the **same** two points in both directions. It recovers symmetry, an isolated origin, distinct marks, the return schedule and the unrestricted comparisons of paired motions. The [closed witness](ReturnFocusSolution.lean#L73) also exhibits strict growth preserving earlier comparisons, including a model with redundant point names.

The theorem does not identify every model with the analytic complex plane or establish a unique model. It gives a finite incidence test for the earlier formal criterion. Proving that the informal requirement of exact reproduction alone forces this test, and justifying completeness of the recovered scalar system, remain open.

## What the sentence asks

The [structured version](focus-inputs.md) uses definitions to display its six simultaneous clauses. A point is radial to another if they coincide or have no common neighbor. Points with the same outgoing incidence row represent the same observations.

1. Read backwards every incident pair starting in the marked direction. The turns then [force full symmetry](ReturnFocusGeometry.lean#L40).
2. There is a [shift](ReturnFocusShift.lean#L39) along the reference direction. A local grid construction defines the candidate output of the shift. Its totality, coverage and comparison rules use point tests only.
3. A [double quiet comparison](ReturnFocusQuiet.lean#L45) returns to the reference, and any such output lies in the direction of each radial target. A quiet comparison means absence of contact with the tested radial direction. The shift and this return [force the two marks to differ](ReturnFocusGeometry.lean#L48).
4. Each point can be [turned to the reference direction](ReturnFocusDirections.lean#L36). For each nonexceptional radial target there is a choice of two point parameters whose associated paired arrows reach it and preserve one incidence in the crossed order.
5. Each pair of nonexceptional radial targets admits [one-step meetings](ReturnFocusPoints.lean#L42). For target \(a\) a meeting has the shape \(e\to z\leftarrow b\to a\), with the first two arrows paired and the last a common action. The witnesses for the two targets may depend on one another. Only if **both** final steps start at \(e\) must a single edge survive the two orders.
6. [Once anywhere](ReturnFocusPoints.lean#L47), two steps of the same common action end incident to their starting point. The observation includes no chosen phase or radius.

## Eliminating motion variables

For an arrow \(e\to a\), the [trace](ReturnFocusTrace.lean#L43) checks whether \(x\to y\) respects directions and transports each common neighbor. It makes the comparison again through an intermediate point when the initial points have no common neighbor. [Uniqueness up to rows](ReturnFocusTrace.lean#L72) uses a direction outside the axis. [Two point parameters](ReturnFocusAction.lean#L58) now specify the two legs of a paired motion, with all original arrows included. This accommodates models with several names for one row.

[Two axes separate all rows](ReturnFocusAxes.lean#L64). The [two columns](ReturnFocusRead.lean#L37) tested against the paired traces therefore reconstruct an incidence-preserving turn from the two axis images. The shift has a separate [transport proof](ReturnFocusSlide.lean) for the grid, addition and comparisons. None of these constructions chooses a global system of representatives.

## Why both the thermal and phase tests matter

On any returning chart, the following two statements are proved separately, before conjoining them in [the balance theorem](ReturnFocusSolution.lean#L35).

| Point comparison | Equivalent condition |
|---|---|
| [Meetings at pairs of targets](ReturnFocusChart.lean#L80) | Every point has the specified \(3,2\) temperature response |
| [One two-step incidence](ReturnFocusChart.lean#L93) | Two live operator correspondences pass the joint product test |

The [constructed real example](ReturnFocusModels.lean#L36) passes the first test and fails the second. The [other example](ReturnFocusModels.lean#L44) passes the second with expansion and a continuing history but fails the first. These examples concern the displayed chart with the given marks.

For the forward recovery from a raw relation, [one two-step incidence forces a phase](ReturnFocusEdge.lean#L53) **before** scalar multiplication has been proved commutative. Its starting point has unit norm. The recovered phase satisfies \(i^\dagger=-i\) and \(i^2=-1\). One-step meetings supply a polar factorization \(a=db\) with \(d\) unitary and \(b\) a norm square. [A unitary target forces \(b=1\)](ReturnFocusLock.lean#L56), activating precisely the edge test above. [The Cayley argument](ReturnFocusAlgebra.lean#L93) then forces full scalar commutation. This order of proof avoids assuming a full family of unitary square roots.

In the operator notation of the [parent package](ReturnResidual.zip), the resulting hyperbolic product \(B_v^2\) is self-adjoint and the compact product \(C_{iv}C_v\) is skew-adjoint under both recovered forms. They commute and their squares are opposite. Individual generator signs depend on which form is used.

## How the sentence was checked

[All new statements](focus-inventory.md) · [Definition inventory](focus-inputs.md) · [Formula tree](point-sentence.json) · [Audit](focus-audit.json) · [Combined source](focus-input.txt) · [Log](focus-replay.log)

* [PointCheck.inc](PointCheck.inc) unfolds the structured statement, rejecting other predicates, point terms other than variables, quantification over anything except points and implications whose consequents depend on the proof. The [resulting tree](point-sentence.json) uses index 0 for the innermost bound variable. It has 32,602 nodes and quantifier rank 26. This is the fully expanded size, without sharing.
* [point_formula.py](point_formula.py) checks variable scope and arity, then shares 16 recurring subformulas as local predicates. [The standalone file](ReturnFocusPlain.lean) is 44 lines long and its entire dependency graph consists of the definition and 13 core logical declarations. The structured version reaches 28 project definitions, including itself, plus the same 13 core declarations. The extra names organize the proof. They are absent from the literal formula.
* The decisive check is [literal equality](ReturnFocusLiteral.lean#L37) by reflexivity. Even if the renderer were faulty, it would need to produce a definitionally equal formula for that proof to succeed. The [full equivalence and recording rule](ReturnFocusLiteral.lean#L39) apply to the literal sentence itself. Every finite stage records it, its rebuilt instance, the recovery equivalence for every incidence structure in the given universe, and the recording rule itself. This uses proofs of those propositions. Recording does not justify the kernel rules used to prove them.
* The 25 intrinsic modules contain 93 theorems and 19 definitions. All 112 have empty axiom lists. The general closure contains 5,648 declarations including 4,315 theorems, without a field model. The phase and commutation arguments reach 602 declarations without a returning-chart or thermal-response premise. The paired-operator equivalence reaches 4,003 declarations without a temperature response.
* Two runs, one from a clean copy of the sources using the same parent installation, produced byte-identical formula trees, combined sources, logs and reports. The replay submitted 15,483 declarations including 11,513 proofs and regenerated 250 recursors, checking 15,733 declarations in an empty Lean kernel environment at trust level zero. It rejected a corrupted proof and verified recording rules for all 11,513 proofs. The intrinsic closure includes no Mathlib, Drk, opaque declarations, quotient primitives, placeholders, `propext`, `Classical.choice` or `Quot.sound`. Lean's underlying type theory remains in use.

## Outstanding historical work

The [historical ledger](focus-history.json) still retains 4,908 of the original 7,343 statements. The 2,435 outstanding statements include 2,271 with dependencies in their types, 153 filtered helpers, nine open repairs and two search statements. The following supplements concern overlapping parts of that ledger. They do not add unconditional credit.

* The [logical supplement](legacy/README.md) derives two of five literal Boolean equations from other tests. It also narrows the remaining list cases. Its 163-statement equivalence still has seven original helpers and residual conditions, including double negation elimination.
* The [search supplement](types/README.md) shows that under the separate script reproduction law, a sparse selection whose total failure is impossible has a unique radial position. Recognition of the mark at that position remains open. For the five historical signatures this is exactly agreement of radial fixed states at the specified positions under that law. Ordinary return additionally leaves existence of those positions open. The historical comparisons involve selected Mathlib and Drk declarations. The broader comparison retains `propext` and `Quot.sound`.

## Verification

The [parent archive](ReturnResidual.zip) is pinned by SHA-256. The offline check uses Python's standard library. The standalone formula can be checked on its own with Lean 4.29.1.

```sh
python3 -B check_focus.py
lean ReturnFocusPlain.lean
```

For a fresh combined replay on the original installation, the [path list](lean_path.txt) points to the previous compiled modules used for elaboration. The checker replays the proof closure in an empty environment.

```sh
ulimit -s 65520
python3 -B replay_focus.py
```

The two supplements give their own replay instructions.
