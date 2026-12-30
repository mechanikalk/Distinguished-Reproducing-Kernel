# The arithmetic of two signed faces

**Verification scope.** The [row inventory](row-inventory.tsv) lists 160 declarations, including 108 theorems. The [search inventory](inventory.tsv) adds 185 declarations from SearchCore and 9 from Contact. A guarded run checked [SearchCore.lean](SearchCore.lean) alone with `Init` and returned 185 empty axiom lists. The original 304 core declarations passed the [combined standalone replay](../paths/search-coverage.tsv), including the 119 outside the direct Init check. Verification through the full project imports remains pending.

The [expanded standalone replay](../paths/expanded-totals.tsv) checked all 354 core declarations and 51 probes. The [50 additions](../paths/extensions.tsv) include 40 theorems. [Positive](Positive.lean) and [SearchExtremes](SearchExtremes.lean) also passed a [separate Init check](positive-check.txt). The other four modules are [RowRatio](RowRatio.lean), [RowPositive](RowPositive.lean), [RowMotion](RowMotion.lean) and [RowRecovery](RowRecovery.lean). None enters the [return and scale proofs](../paths/sentence.tsv).

## What can be read from each face?

Consider a solution with contact relation Q, unit e, zero o and two tables K and L. The formal input is [edgeReturn](../../work-intrinsic-return-row-coordinates/CoordInput.lean). Its motion and return trials have mathematical content. Their necessity under bare reproduction is a separate question.

1. In the existing [pair theorem](../../work-intrinsic-return-row-arithmetic/ReturnArithmeticTables.lean#L62), one table gives Q and the other gives a reversal of its columns, in an order determined by a test at e. [RowProduct](RowProduct.lean) uses the reversal laws to compare **row equality and addition**. The two faces give opposite answers to self-contact at e.
2. On each face, start from (0,0) and close under (i,a) ↦ (i+1,a+x). Reaching (y,z) expresses multiplication of x by y. This definition uses no host multiplication. The theorem `sr_geometric` identifies it with the geometric product on the generated counting rows. The [earlier numeral comparison](../../work-intrinsic-return-row-order/ReturnOrderNumerals.lean) supplies distinctness, totality and the correspondence of sums and products.
3. [RowMeaning](RowMeaning.lean) interprets literal, register, sum and product terms. Two terms are equal when they have a common output. An existential ranges over the generated rows. Assigning a register uses every name of a row, so repeated labels require no choice operation. `sr_meaning` compares the interpretation to arithmetic semantics for every formula in the syntax, with matching free registers. For closed formulas the initial register contents are arbitrary.
4. [RowCircuit](RowCircuit.lean) computes a bit for a finite equation by comparing its term outputs. It joins the bits for a conjunction by row multiplication. The output exists even for a false equation. [RowCertificates](RowCertificates.lean) connects a unit result on either face to a specified accepted proof tree, the formula interpreted on both faces and the existing recording operation. [RowExample](RowExample.lean) gives a closed instance using the prior constructed solution. The report includes the rule used to generate proofs, and can be recorded repeatedly on either face.

The bit recording operation alone does not encode a proof tree injectively. The tree and formula are specified parameters of the proposition being recorded. The new content is the independent evaluation on the rows and the explicit translation and construction of accepted trees.

## The actual cubic calculation

[ExactChecker](ExactChecker.lean) and [CubicData](CubicData.lean) reuse the literal arithmetic checker and the original distributed product. There are 27 summands in (1+x+y)³. The finite formula checks the coefficients at all sixteen points of the bounding square. The separate support argument covers every exponent outside the square.

[Certificate](Certificate.lean) translates the fragment into the arithmetic checker, including failed inferences. For every formula made from literal sums, equality and conjunction, `certificateFor` constructs a particular tree. Its acceptance is equivalent to the formula's truth. Every translated proof has witness weight zero. The original cubic certificate ends with a reflexivity proof of 0 = 0. The generated one ends with a calculation of 0 = 0. They are different trees with the same minimum weight. Changing the target of the mixed coefficient from 6 to 5 gives a zero output. These calculations certify an expansion with exponent three. They leave the joint selection of that exponent to the geometric argument.

## A search relation on the rows

[RowSearch](RowSearch.lean) uses an earlier construction of a finite formula with one free register. Substituting B bounds all positive existential witnesses by B, including witnesses inside bounded rows. Evaluate that formula on a counting row x, then apply this rule.

* On failure, advance from x by the unit.
* On success, return the least successful counting row. Compare rows by asking whether one is obtained from the other by adding a count.

[RowFixed](RowFixed.lean) proves that the same finite formula on the two faces gives identical transitions on names. At any generated input the output exists and is unique up to row agreement. Any fixed row is the least witness bound of an accepted proof. A common fixed row exists exactly when there is an accepted proof. The formula determines the test and we chose the update rule for searching it. Deriving that rule from bare symmetry preservation remains open.

For [`scOne_derivation` and `scOne_complete`](SearchCore.lean#L1798), truth still gives only the double negation of existence of the fixed row. These names define propositions. Proving them requires obtaining an actual successful row under their original hypotheses. The concrete cubic fragment has a direct proof producer. Recording the equivalences leaves the [general extraction rule](README.md#the-remaining-logical-implication) open.

[RowRecovery](RowRecovery.lean#L140) starts with the named datum and realizes the search as motion on its two tables. For a closed supported formula, the positive interpretation on either face is equivalent to existence of an accepted proof. For the original truth interpretation, the proof applies to the restricted class `scFin_Wide`. The [closed model](RowRecovery.lean#L155) uses the earlier existence theorem.

## Checks and dependencies

[replay_inputs.py](replay_inputs.py) supplies the original 304 core declarations and 51 probe declarations to the [standalone verifier](../signed/verify_bridge.py). It moves the locally defined arithmetic syntax from `Drk.Logicality.NativeArithmetic` to `Concise.ReplayArithmetic` in the assembled source and audit names. The verifier combines these inputs with the signed proofs and archived dependencies, without building the imported project modules.

From this directory, the first command checks the original [combined receipt](../signed/standalone/bridge-receipt.json) and [premise table](../signed/standalone/bridge-premises.tsv). The second compares those results with the [expanded receipt](../signed/standalone/sentence-receipt.json) and audits the additional dependencies. Both run without launching Lean.

~~~sh
python3 -B ../signed/verify_bridge.py
python3 -B ../paths/sentence.py
~~~

Only a matching receipt supports a combined replay result. The `--source` option only assembles inputs. The guarded `--run --search` diagnostic uses a smaller set of signed proofs and leaves the combined receipt unchanged. The `pending` labels in the two source inventories are generated independently of these checks.

The source-only [import table](imports.tsv) gives a digest for each entry point over sorted module names, source paths and SHA-256 values. It follows local source imports to toolchain boundaries using the recorded project search path. It does not inspect compiled objects. The small certificate translation reaches only local files and Init. The closed row example reaches 5,138 project modules, including the entry point. Earlier field-building files import Lean. No Mathlib import was found along these source paths. Import reachability differs from the dependencies of proof terms.

These separate Python checks compare the source inventories and run finite tests.

~~~sh
python3 -B check.py
python3 -B check_rows.py
~~~

The finite checks use two names for each of 65 represented natural values. Signed contact profiles are evaluated using exact fractions and separating probes. The simulation uses affine coordinate addition. It tests the transfer of addition, multiplication and formula evaluation and does not derive addition from contact. Guards are evaluated as formulas, including their auxiliary quantifiers. A guard requiring a larger search interval than the simulated one triggers an error.

| Test | Observed result |
|---|---|
| Addition and multiplication | 1,296 cases passed |
| Closed formulas over 9 bounds, 2 signs and 2 names | 17,640 evaluations agreed, including 12,512 positive results |
| Original cubic and sixteen one-coefficient changes | Both original and generated proofs accepted for the cubic, every change rejected |
| Direct row truth versus circuit output | All 68 calculations agreed |
| Single-register specialization | 4,410 syntax comparisons and 17,640 row tests passed |
| Proposed row transition | 176,400 candidate comparisons agreed, including 1,616 fixed inputs counting both signs and names |

The last test includes inputs 0 through 8 and candidate outputs 0 through 9. A successful current input bounds the minimum from above. A failure only needs the next row. These finite cases do not prove that an unbounded search terminates.
