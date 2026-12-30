# Where the premises enter

The [public theorem](HPReturn.lean#L19) quantifies over all units recovered by [selection](../polarization/RHPolarSelection.lean#L46). At each unit, `rax_solution_iff` and `au_criterion` supply the marked plane, an origin, the common compact table and the partner. All six files use this same plane. The argument never asks for separation of point names. It uses equality of rows.

## Quantifiers that matter

- The two faces, pairing and turns exist before we specify a graph. The result works for **each** recovered turn. A sign convention is relative to a fixed turn.
- The arbitrary test consists of an index set with its finite summation rule and a relation on two tables of points. Both modes must be members of this relation and must pass the tests against **all** its members. Being null against oneself only gives the diagonal argument.
- The displacements and their squares are linked by the recovered multiplication. The general statements quantify over every such product. For any aligned displacement, `am_total` supplies a square. The conclusion makes no assertion that all displacements occur in one fixed relation.
- The example constructs the finite sum, relation, two witnesses and the square of the chosen turn. It covers both zero and nonzero displacement. The second witness passes at two opposite displacements. All these choices serve to show the cases occur.
- Orienting a column uses the proposed coefficient. The graph alone has no way to pick one of the opposite coefficients when both have the same square. A rule that takes one as input would leave the selection question unanswered.

## Proof trace

| Declaration | Premises and how they are discharged |
| --- | --- |
| [HPMode and hp_mode_iff](HPMixed.lean#L24) | Expose the two witnesses of the original graph test by definitional equality. The change of quantifiers adds no hypothesis about either adjoint law or orthogonality. |
| [hp_skew](HPAdjoint.lean#L24) | Membership supplies the diagonal test. A live entry excludes zero total mass by the exact vanishing criterion. The old diagonal and real-factor lemmas give reality of the square, and the skewness lemma gives the sign of the adjoint. |
| [hp_same_square](HPAdjoint.lean#L39) | The two-face point comparison rewrites each tested term using the same square. Transport along the original index sum preserves the witness and all its tests. |
| [hp_undo_turn](HPAdjoint.lean#L55) | Existence and invertibility of the adjoint turn follow from the turn law. The two skew signs cancel. Invertibility forces uniqueness of the output row. |
| [hp_adjoint](HPAdjoint.lean#L76) | Apply the turn result twice, using the same orientation. Adjoint reversal gives the same square. Recovered multiplication gives the two whole-plane pairing laws. Uniqueness of halving handles the case of coincident signs. |
| [hp_action_iff and hp_signed](HPSigned.lean#L25) | Take a live entry from the mode test. Pair it with itself to get a cancellable factor. The whole-column theorem turns each candidate into a uniquely determined output row. |
| [hp_mixed and hp_reverse](HPMixed.lean#L35) | Induct over the supplied summation rule. Split the mixed reading by the pointwise graph comparison. Reversing the points in every summand conjugates the total. No division by an overlap occurs. |
| [hp_orthogonal](HPCompare.lean#L27) | Apply the two universal tests to each other's witnesses. The reverse square is self-adjoint by the diagonal argument. If the input pairing were live, cancellation would make the two squares agree. The forward equation then forces the output pairing to vanish as well. |
| [hp_example](HPExample.lean#L18) | Construct two distinct indices by their opposite responses to the second projection. Insert each once, check both members directly and exclude coincidence of the two squares using the live unit. |
| [hp_return](HPReturn.lean#L19) | Prove the conjunction for every unit and then apply the recording rule to that proof. The general argument uses neither the model nor a finite trace recurrence. |
| [hp_model](HPReturn.lean#L77) | Recover the exact input from the closed solution, invoke the public theorem and specialize to its two witnesses. A shared output for the two signed columns would identify two rows proved distinct. |

## What is still inherited

The source header audit restricts the new mathematical imports to the local proof tree. The original [direction definitions](../Directions.lean#L1) retain their earlier footing in Lean. The [dependency inventory](../verification/hilbert-polya/summary.json) lists each inherited host declaration and project primitive, an example direct consumer where available, and its downstream group. The [full dependency edges](../verification/hilbert-polya/kernel.json.gz) permit tracing the remaining uses.

The logic of quantification, row predicates, equality transport, witness elimination and induction encoded by the existing finite summation predicate remains subject to the project’s foundational audit. Each replacement must provide its own internal introduction and elimination laws. The old supplier must then be removed and the affected consumers replayed. No replacement or supplier-disabled replay is claimed here. The separate closed model uses the earlier natural-number construction. The checker verifies that its use enters only through `polar_closed`.
