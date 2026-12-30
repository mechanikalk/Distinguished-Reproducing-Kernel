# How the premises are discharged

[ht_return](HTReturn.lean#L31) has the input of [polar_select](../polarization/RHPolarSelection.lean#L46) at `4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69`. There is a type of names, a binary relation, a positive entry and both returns. For every recovered unit the proof obtains an origin, one marked plane and the same two faces by `rax_solution_iff` and `au_criterion`. The proof of the result precedes its recording by `hs_member_rule`.

## Scope of the conclusions

- A finite sum and a graph are universally quantified inside the conclusion. This shows what happens for every such test. [ht_example](HTSigns.lean#L52) separately supplies an actual sum and graph for every turn. Neither argument chooses a global graph.
- Validity only checks that the multipliers of the two tables lie on the scalar axis. A table may be blank. The eigenstate test requires a live self-pairing and checks the equation against every valid input, including those outside the domain. It imposes no reality, orthogonality or location of the value.
- The weights are parameters in a comparison of the two original directions, which are kept fixed. The balance conclusion is about these relative weights. It does not assert the uniqueness of every pairing or its overall normalization.
- To recover the old graph test, use a live input of an actual member, a specified output with that member's response, and the square relation $h^2=-d^2$. For a graph mode the previous [adjoint theorem](../hilbert-polya/HPAdjoint.lean#L76) produces the required squares and signs. [ht_recover](HTRecover.lean#L35) works with every proposed second input slot.
- Equality of readings is `SameRow`. Equality between the relation and its adjoint is a pointwise equivalence of predicates. No quotient or extensional equality of functions is needed.

## Proof trace

| Claims | Supply and use |
| --- | --- |
| [Readings](HTRead.lean#L27) | The existing point pairing and index sum give existence, agreement and reversal of unscaled readings. Recovered scalar multiplication and adjunction give scaling, conjugation and the effect of a blank multiplier. |
| [Forward and reverse pairs](HTAction.lean#L26) | Test against every member of the previous relation, then against every reverse pair. Conjugation admits every original pair in the forward direction. The slot sum exists by the recovered addition and reverses by the sum law. |
| [Adjoint equality](HTSelf.lean#L26) | Symmetry follows by adding the two crossed equalities. A pair of zero columns passes each comparison. With that padding the converse tests a single slot at a time. |
| [Freedom of the output](HTDomain.lean#L27) | Two outputs for the same input have the same readings on the domain by symmetry. Conversely any valid replacement with those readings passes the full adjoint test. |
| [Reality and orthogonality](HTEigen.lean#L26) | A live self-pairing permits cancellation in the diagonal equation. In a mixed equation a live overlap would identify the two real values. The original graph mode and line results are absent from these proofs. |
| [Positivity](HTPositive.lean#L27) | Induct on the finite summation rule. Positivity of the point pairing and properness of the recovered cone give the exact blank criterion. A live first slot prevents a blank total even if the second vanishes. |
| [Construction of the states](HTLift.lean#L28) | For live $h$, division gives $k h=1$. For blank $h$, test the graph member against itself and apply the blank criterion. In both cases $k h^2=h$. The old mixed equation supplies the reverse pair and the original member supplies the forward pair. |
| [Relative weights](HTBalance.lean#L35) | The original reverse and forward comparisons agree by conjugation. Cancellation at a live crossing forces equal weights. Every blank crossing passes all weights. A nonzero graph mode and its reverse pair supply a live crossing by positivity. The proof never uses the paired sum or action. |
| [Recovery](HTRecover.lean#L26) | A response-only test extracts the second-slot equation. The reverse pair supplies the other factor of $h$. Apply the recorded mixed decomposition to an existing total and transport its blank row to the chosen origin. |
| [Signs and existence](HTSigns.lean#L27) | The two original signed readings are additive inverses. Distributivity gives equal squares. Lift each on the same graph. The old two-place example supplies distinct zero and turn displacements, including the live case of the weight result. |
| [Undetected directions](HTMiss.lean#L28) | Use one live table pairing to zero with every input and another with every response. The latter gives the zero state. The former gives a second output that a valid test separates from the first. |
| [Repeated edge](HTEdge.lean#L56) | Choose the two projections as indices. The live unit separates them. Column reproduction and the additive inverse supply a response for every join. At displacement zero the blank response criterion forces a blank input. Adjoint reversal proves the two cancellations for the missed directions on this same graph. |
| [Closed model](HTReturn.lean#L111) | Use [polar_closed](../polarization/RHPolarSelection.lean#L111), recover the original input by [polar_recover](../polarization/RHPolarSelection.lean#L34), then specialize the public proof to the example. |

## Dependency boundary

The only import from outside this package is [HPReturn](../hilbert-polya/HPReturn.lean) in [HTRead](HTRead.lean#L1). This exposes the previous local theorems. The [replay](check_transport.py) pins the 101-source predecessor and its direct-cycle patch, checks the source headers and traces the elaborated dependencies of every local theorem and definition. It checks the general argument separately from the model. The [ledger](../verification/hp-transport/kernel.json.gz) includes full statements and dependency edges. The [summary](../verification/hp-transport/summary.json) lists inherited rules, direct consumers and downstream groups. The checker and Python examples supply no proof term.

The locked development still uses the [original Lean prelude](../Directions.lean#L1), quantification over types and predicates, connectives, equality transport, witness elimination, products and kernel reduction. The general proof uses the existing induction principle encoded in the finite sum. Native natural numbers enter the separate example through the closed model. Replacing an inherited rule requires deriving its capability and replaying consumers without the earlier supplier. No such elimination is claimed in this package.
