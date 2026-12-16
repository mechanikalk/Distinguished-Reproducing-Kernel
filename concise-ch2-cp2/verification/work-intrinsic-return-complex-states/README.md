# One return structure, two readings

[Main theorem](ReturnComplexDatum.lean#L59) · [Premise audit](complex-premises.md) · [Counterexample](ReturnComplexDatum.lean#L86) · [Inventory](complex-inventory.md) · [Definitions](complex-inputs.md)

## What comes from the datum

The only hypothesis of [cs_datum](ReturnComplexDatum.lean#L59) is that the relation \(Q\) satisfies `pj_datum Q`. The proof produces an admissible unit, a full table, its opposite face, a compact frame and an axial phase. Every point in this frame has coordinates in the plane of comparison states. It also proves two equivalences specifying the cost of extending the point geometry.

There is substantial mathematical content in `pj_datum`. It requires an axis with distinguishable labels and a correspondence to a geometry of either polarity. In a separated presentation it imposes incidence symmetry, an origin, a parallel shift, turns, a contact test, motion along the reference axis, a motion with prescribed support and restrictions on the fixed directions of paired motions. These conditions act together. The [premise audit](complex-premises.md) expands them, including the bridge structures. It does not assume a scalar field, either cubic, a completion or a list of candidate families. A proof of this input from the informal requirement that a growing state exactly reproduce its previous relationships is still missing.

## One object

For a valid full table \(K\), [turning the face](ReturnComplexFaceBase.lean#L57) finds the unit by a constant row, finds the opposite of one argument using the table's own incidence and takes the extended reciprocal of the resulting entry. Write this operation as \(T\). [Either face alone](ReturnComplexFaceTable.lean#L74) recovers the other, \(T(T(K))\) agrees entry by entry with \(K\), and the [same label correspondences](ReturnComplexFaceTransport.lean#L79) preserve both tables.

The [object](ReturnComplexObject.lean#L49) consists of the presentations agreeing with \(K\) or \(T(K)\). The [readback theorem](ReturnComplexObject.lean#L67) proves that this description is independent of which face was supplied. A pole determines which presentation is reciprocal. Both presentations recover the same unit. This uses entrywise agreement throughout.

In coordinates the [pairing](ReturnComplexPlane.lean#L48) and [action](ReturnComplexStep.lean#L53) are
\[
 z=h(x,y)=x_1\overline{y_1}+x_2\overline{y_2},\qquad
 S(z,a,b)\ \Longleftrightarrow\ (1+z)^3a=b.
\]
The [original observations](ReturnComplexRead.lean#L109) become \(S(z,1,b)\) for the compact reading and \(S(-z,a,1)\) for the hyperbolic reading on the open ball. Thus the reciprocal relates **opposite** arguments. For example, if \(z=1/2\), the compact reading is \(27/8\) while the reciprocal reading is \(8\), the inverse of \(1/8\) at the reversed argument. The [unit section](ReturnComplexStep.lean#L91) determines the entire action on valid scalar states.

The full algebraic tables assign zero at a pole. The backward equation there [has no solution](ReturnComplexOrient.lean#L48). On the [open ball](ReturnComplexFaceBall.lean#L50) that branch is impossible. Recovering a full algebraic table from the restriction to the open ball alone is a separate question.

## What needs more

| Claim | Exact status |
|---|---|
| Chart for the original frame and recovery of the other face | [Derived from the formal datum](ReturnComplexDatum.lean#L59). |
| Additive inverses for every pair of comparison states | [Equivalent](ReturnComplexDatum.lean#L50) to the unit marks having no common upper bound. Equivalently no signed state satisfies \(U+1=U\). This condition concerns all bounded comparison states. Growth of the original table alone has not supplied it. |
| Arithmetic and geometry on this larger domain | Under that scale condition the construction gives [anisotropy](ReturnComplexNorm.lean#L86), the [Hermitian identity](ReturnComplexPlane.lean#L75), the [Gram identity](ReturnComplexGram.lean#L49), the [equality criterion](ReturnComplexGram.lean#L86) for Cauchy's inequality, and [unique readings](ReturnComplexOrient.lean#L73) on the ball. A [two-sided inverse](ReturnComplexInverse.lean#L63) exists exactly when the norm contains a strictly positive witness. |
| Every completed point is an original point | [Equivalent](ReturnComplexFrame.lean#L65) to bounded comparison closure in the solution. In the recovered frame it requires both a common point for every nested unit halving family and a representing point for every nonnegative idempotent comparison state. |
| The datum already ensures that closure | [Refuted](ReturnComplexDatum.lean#L86). A concrete admissible geometry passes the unit scale test and fails the joint closure test. The [examples](ReturnComplexExample.lean#L51) also differ over availability of the scalar two on the open reciprocal face. |

The construction uses pairs of signed comparison states. Calling these complex coordinates refers to their conjugation and multiplication formulas. The results do not establish selection of the complete analytic spaces CH² and CP², or unique selection across different incidences.

## Verification

The [kernel replay](complex-replay.log) covers 173 theorems and 23 definitions in 33 local modules. Each has an empty axiom list. The full reached set has 9,974 submitted declarations, including 7,645 proofs, and 102 additional generated recursors. The fresh checker accepted 10,076 declarations with zero imports at trust level zero. It rejected a corrupted proof. Two builds, including one in a fresh temporary folder with no local object files, gave byte-identical input, log and audit files.

The [audit](complex-audit.json) separates the 52 declarations reached by expanding the formal input, the 7,290 declarations reached by the main theorem, and the 7,631 reached by all abstract results. Concrete examples are checked separately from those scopes within the same replay. The algebraic development on the original tables does not require the unboundedness or closure tests. The full proofs use Lean's logic and some use natural numbers, for example in finite recording. No Mathlib, quotient primitives, opaque declarations, proof placeholders, classical choice or propositional extensionality occur in this replay. The replay checks the dependency closure in a new environment after elaboration against the predecessor modules.

[Recording](ReturnComplexRecord.lean#L50) includes the finite recording rule on both presentations. It carries proved statements with their conditions. It does not discharge those conditions or derive Lean's inference rules. This work does not claim an independent foundation for the proof checker.

The [historical ledger](complex-history.json) retains 4,908 of the 7,343 original entries. There are 2,435 outstanding. The historical comparison supplement inside the pinned predecessor is separate from this dependency closure and uses the earlier environment to compare old expressions. This package does not replace or certify the entire historical repository.

For an offline inventory check, including nested packages, run

```sh
python3 -B check_complex.py
```

For a fresh kernel replay on the separate workspace, with its pinned Lean 4.29.1 and predecessor object files, run

```sh
ulimit -s 65520
python3 -B replay_complex.py
```
