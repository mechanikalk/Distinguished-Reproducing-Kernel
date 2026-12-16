# Selection of the kernel equation

**The intrinsic observation rule selects a unique ordered pair of readings for a fixed admissible unit.** Once the recovered scalar axes are written in coordinates, the two readings are

$$
K(x,y)=(1+h(x,y))^3,\qquad
L(x,y)=\operatorname{inv}_0\!\big((1-h(x,y))^3\big).
$$

Here $h$ is the recovered Hermitian pairing. The [reciprocal convention](../../work-intrinsic-return-row-arithmetic/ReturnArithmeticCubic.lean#L47) sends zero to the blank row. Multiplicative cancellation is used only away from zero. These equations determine the comparisons intrinsically. No identification with an external complete field or classification into families is required for this result.

## Where uniqueness enters

1. The [named datum](../prior/ReturnSingleInput.lean#L8) implies the row condition by [op_prior](../../work-intrinsic-return-one-phase/ReturnOneLiteral.lean#L86) and [rw_joint](../../work-intrinsic-return-row-datum/ReturnRowJoint.lean#L69). This implication keeps the same relation Q.
2. [rax_raw](../../work-intrinsic-return-row-area/RowAreaResults.lean#L42) produces a mark and an ordered pair. For **any** pair of candidate tables satisfying the [observation rule](../../work-intrinsic-return-row-area/RowObservation.lean#L8) at that mark, every input and output triple belongs to one table exactly when it belongs to its corresponding selected table. The [uniqueness proof](../../work-intrinsic-return-row-area/RowAreaRigidity.lean#L82) compares the permitted changes directly. The 530-declaration dependency graph omits both cubic definitions, the general power comparison, and the calculation of the exponent.
3. [rax_readings](../../work-intrinsic-return-row-area/RowAreaResults.lean#L64) proves an equivalence for arbitrary candidates. Passing the rule is necessary and sufficient for agreement with both equations. Every cell has a reading unique up to row equality. The theorem also recovers the pair by applying the rule to the decoded contact relation equivalent to Q.
4. [rax_selection](../../work-intrinsic-return-row-area/RowAreaChoice.lean#L71) allows independent exponents. Together with [rd_terminal_iff](../../work-intrinsic-return-row-area/RowDepth.lean#L209) it makes the two tests exactly equality of each exponent with the row of $(e+e)+e$. The three is internal. No list of possible geometries or common power is assumed.

For the compact face, put $q=1+h(x,y)$. The [cycle test](../../work-intrinsic-return-row-area/RowAreaRule.lean#L77) fixes the coefficient of the displacement $A(v)=v+h(v,y)x$. Reading the displacement at its own output gives $qA$. In the [second reading](../../work-intrinsic-return-row-area/RowAreaRead.lean#L94), the two columns supply two factors of $q$ and the area multiplier of $A$ supplies one. The partner uses the opposite and the reciprocal. The [definitions of the resulting formulas](../../work-intrinsic-return-row-arithmetic/ReturnArithmeticCubic.lean#L43) use intrinsic addition, multiplication and the same pairing.

## How to count assumptions

| Result | Outer mathematical hypotheses | Axioms in the archived dependency graph |
|---|---|---|
| Existence of a relation satisfying the named datum, [sgl_exists](../../work-intrinsic-return-one-contact/ReturnSingleLiteral.lean#L62) | 0 | 0 |
| Existence of a solution for some relation, [rax_model](../../work-intrinsic-return-row-area/RowAreaModels.lean#L42) | 0 | 0 |
| Existence and uniqueness for a given Q, rax_raw | 1, rows Q | 0 |
| Actual formula and re-reading, rax_readings | 1, rows Q | 0 |
| Exponent test, rax_selection | 1, rows Q | 0 |
| Simultaneous quarter turn and contact depth, an_from_rows and rd_from_rows | 1 each, the same rows Q | 0 |

The [binder and dependency report](selection.tsv) counts each outer proposition argument, with type and relation arguments shown separately by subtracting that count from the total. The input is a bundled condition. For example, [the final lines of the datum](../prior/ReturnSingleInput.lean#L8) require a frame and a return test for every simultaneous paired movement. The frame includes symmetry, a shift, its required image, axial access, and a perpendicular turn with compatibility conditions. Counting these clauses as independent postulates would require a separate independence argument.

## Boundary of the result

The observation rule defines what counts as reading the geometry. The proof constructs admissible readings. It assumes no input kernel, candidate exponent, field, or chosen square root. The rule itself has content. [rax_counter](../../work-intrinsic-return-row-area/RowAreaJoint.lean#L66) exhibits a linear choice which retains the links and reproduces its own entries when the exponent is supplied. It fails the observation rule. Consequently bare agreement of the before and after tables does not perform the selection by itself.

Uniqueness here is pointwise at a fixed admissible unit. The same equation at different units does not require identical numerical labels. The result also leaves open uniqueness of a carrier up to isomorphism. The theory still uses Lean's logic and kernel.

## From row equality to point equality

The [new draft](../signed/SignedExactSelection.lean#L23) uses the axis condition supplied by the named datum. If a point on the marked axis and a second point have identical contact rows, they are equal. The argument applies to three kinds of output.

- A [constant row on either face](../signed/SignedExactSelection.lean#L118) recovers the exact unit. For a fixed pair of tables, [every admissible presentation](../signed/SignedExactSelection.lean#L140) has this same unit and one of the two decoded relations up to pointwise equivalence.
- Both [power tests](../signed/SignedExactSelection.lean#L157) pick the point obtained by adding the unit three times in total. The two successive sums stay on the marked axis.
- [Each table entry](../signed/SignedExactSelection.lean#L200) has exactly one output point. The reciprocal face treats zero separately.

The [existence statement](../signed/SignedExactSelection.lean#L218) combines these conclusions for some carrier. They do not imply that a bare relation has only one possible choice of mark before the tables are fixed.

The draft has passed source checks only. The [verification script](../signed/verify_bridge.py) prepares 143 declarations for standalone checking. Its intended tests include replay from an empty kernel environment and recording every theorem in the dependency closure under the solution rule. Recording a conditional theorem preserves its hypotheses. No completed replay of the new draft is claimed.

## Rechecking the evidence

From the parent directory, run `python3 -B paths/selection.py`. This verifies the hashes and source contents of both archived checks, compares every dependency edge to the saved cumulative graph, checks the declared premise counts and verifies that the first proof omits the formula calculations. The [uniqueness archive](../../work-intrinsic-return-row-area/Rigidity.zip) and [recovery archive](../../work-intrinsic-return-row-area/Recovery.zip) overlap. Their earlier independent kernel replays started at trust level zero. The Python audit reads those records without starting another Lean process.
