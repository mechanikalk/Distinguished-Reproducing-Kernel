# A finite question for the binary relation

Choose 12 row labels and 13 column labels from the same state. A ● requires an incidence and a × forbids one. A blank imposes no condition. The labels may coincide. All 65 specified entries must hold simultaneously.

| Row | x | y | z | d | g | m | l1 | l2 | l3 | l4 | l5 | l6 | l7 |
|---|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|
| X | × | ● | ● |   |   |   | × | ● | ● | × | ● | × | ● |
| Y | ● | × | ● | × | × | × | ● | × | × | ● | × | ● | × |
| O | ● | ● | × | ● |   | ● |   |   |   |   |   |   |   |
| U |   | × | × | ● |   |   | ● | ● |   |   |   |   |   |
| E | ● |   | × |   | ● |   |   | ● |   |   |   |   |   |
| B |   |   | × |   | ● |   | ● |   |   |   |   |   | ● |
| T | × |   | ● | ● | ● |   |   |   |   |   |   |   |   |
| R |   |   | × |   |   | ● | ● |   | ● |   |   |   |   |
| A |   |   | × | ● |   |   |   |   | ● | ● |   |   |   |
| S |   |   | × |   |   | ● |   |   |   | ● | ● |   |   |
| C |   |   | × | ● |   |   |   |   |   |   | ● | ● |   |
| W |   |   | × |   |   | ● |   |   |   |   |   | ● | ● |

The 42 positive and 23 negative entries expand the [Lean predicate](ReturnGridPattern.lean#L21). The seven auxiliary columns expand the parallel clauses. Repeated contacts in a clause occupy one cell. The test uses no equality, unit, field operations, kernel, sign or quantification over transformations.

## What it detects

In the [coordinate witness](ReturnGridComplete.lean#L16), the diagonal and its translate locate the doubled height. Three points \(R=(1,r)\), \(S=(r,r^2)\) and \(W=(r^2,2)\) lie on the multiplier line through the origin. Its slope forces \(r^3=2\). The actual labels use a projective change of coordinates to fit in the given chart. The [converse](ReturnGridSound.lean#L27) allows every assignment of labels that meets the entries, including coincident labels. Non-incidences supply the nonzero quantities needed to cancel.

The [equivalence to the compact output test](ReturnGridImage.lean#L40) holds for the indicated complexifications. The [two concrete histories](ReturnGridHistory.lean#L38) disagree. The [transfer result](ReturnGridSides.lean#L29) applies to every formal solution, even with a change of polarity. An assignment in a history covering every finite set persists [from some finite stage onward](ReturnInducedEvent.lean).

The [strict example](ReturnInducedStrict.lean#L91) exhibits this diagram already in a finite part of a solution and excludes it from a proper induced solution. The [obstruction](ReturnGridSides.lean#L43) even allows a different relation on the rows and columns. Both must be defined on every source label and preserve and reflect contacts. No requirement of surjectivity is needed.
