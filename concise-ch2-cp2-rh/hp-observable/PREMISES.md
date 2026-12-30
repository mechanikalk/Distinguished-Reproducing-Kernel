# Premise and dependency audit

[ho_return](HOReturn.lean#L27) starts at the three binders of [polar_select](../polarization/RHPolarSelection.lean#L46) at `4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69`. Neither an index sum nor a scalar field, join, eigenvalue or solution of a spectral equation is supplied. At every recovered unit, selection, `rax_solution_iff` and `au_criterion` give the same marked plane, origin and two tables. The result is proved before the recording rule is applied.

## What was chosen

Use the earlier repeated edge with blank outer rows. Read the input and response separately against all directions missed by that family. This double application of the orthogonality test is a proposed way to retain what the original families can see. The proof identifies its result both with the two coordinate families on this edge and with the input and output sets of the old forward relation. It leaves the choice of a global family of observations open.

The multiplier $p$ ranges over all points on the recovered scalar axis, including zero. For each, multiplication, adjunction and addition supply $p^*$, $pp^*$ and $q=1+pp^*$. The result is relative to the same unit. The two-place calculation also allows points off the axis in the slots. The prime-string comparison on longer words must check its own trial domains.

The signed reading uses a chosen recovered turn $i$. The frame and turn exist and the comparison holds for every choice. All equality of points in the conclusions uses `SameRow`. No unique name for a point is required. A table may differ away from the two tested places.

## How the premises are discharged

| Claim | Internal supply and scope |
| --- | --- |
| [Visibility](HOVisible.lean#L26) | The previous pairing and scalar action transfer a missed reading through scaling by conjugation. The restriction on both ends of the relation consequently retains any previously lifted original member. In the general retention clause a finite sum, membership and an old lift are hypotheses within the conclusion. |
| [Two places](HOPlaces.lean#L39) | The two projections give tested indices. The live unit separates them, so two insertions give the original finite sum. The two coordinates of a scaled table exist by recovered multiplication. Pairing and its two scalar laws decode any choice of names. |
| [Original members](HOColumns.lean#L46) | The whole-column theorem converts each response into its coordinate discrepancy. Conversely the returned multiplier and the additive inverse construct the response for every join. The two slots may use different joins. |
| [Observable families](HOSpace.lean#L36) | A candidate outside a family supplies its own detecting test. A blank squared length forces a blank discrepancy. Agreement with a genuine member supplies the converse, including arbitrary scalar presentations. |
| [Forward pairs](HOForth.lean#L28) | On any relation with a finite sum, insert a blank opposite column to prove that each end passes its own test. On this edge, realize each join separately and use the original forward comparison to prove the converse. Neither direction uses the restricted action. |
| [Response metric](HOMetric.lean#L50) | Adjoint scalar transport gives $pp^*$ in the second response entry, and changing both signs preserves a pairing. The first entry gives the unit. Properness of the cone prevents the sum from vanishing. |
| [Action](HOConstruct.lean#L28) | The original forward pair and every reverse test supply the calculated output. Every observed input has one such output. Neither a square law nor a sign is assumed. |
| [Separation and adjoint](HOAdjoint.lean#L25) | Test each coordinate independently against the two points of an existing frame. Every such test has an actual output, so comparison against the graph is sufficient. Any adjoint candidate then has the same two output rows. This proves necessity, equality with the adjoint and the square law. |
| [Scaling](HOScale.lean#L43) | The two coordinate equations scale every ambient reading. Conversely observable tests force the coordinate equations by separation. This supplies the comparison between the old and new eigen-equations on surviving states. |
| [Eigenstates](HOEigen.lean#L60) | Positivity tests when a state is live. Cancellation at a live point uses its nonzero pairing with itself, even off the axis. The output coordinates give $hy=x$ and $h^2=q$. Conversely each solution occurs by using the unit as the second coordinate. |
| [Two signed roots](HOExact.lean#L40) | The recovered positive cone supplies one self-adjoint square root. Its inverse under addition gives the other. Uniqueness of halving separates them. The existing square-splitting theorem excludes a third row. |
| [Shifted action](HOShift.lean#L64) | Use the actual output relation in the test. The two coordinate sums eliminate one variable before any division. The only inverted scalar is proved live. At a root, the target with first coordinate the unit and second coordinate blank has no preimage. This proof does not use the eigenvalue classification. |
| [Graph correspondence](HOExact.lean#L72) | A live graph null mode supplies a lift, which survives by visibility. Conversely take a live square root, use it as the input join and take a unit join for the independent response coordinate. The ambient equation and the original response give all previous graph tests by `ht_recover`. |
| [Independent diagonal](HOCompare.lean#L32) | The two old prime-probe evaluations are forced by the same faces in any recovered unit frame. Only after those readings have been calculated is the turn used to compare $d^2$ with $-h^2$. |
| [Obstruction and examples](HOBoundary.lean#L34) | Exhibit the missed directions for the same concrete edge. Use the prior ambient obstruction and original graph exclusion. The observed square law excludes zero on this edge. The [older zero witness](HOExample.lean#L24) on a separate graph survives. A common live example for the three tests exists for every multiplier, turn and frame. |
| [Closed witness](HOReturn.lean#L127) | `polar_closed` supplies a solution, [polar_recover](../polarization/RHPolarSelection.lean#L34) supplies the original input and the general theorem supplies the instances. The model is excluded from the general proof. |

## Inherited rules

The [increment test](test_observable.py) compares the declarations used by [ht_return](../hp-transport/HTReturn.lean#L31) and [ho_return](HOReturn.lean#L27). Every shared declaration matches. After setting aside the new local derivations, the description by forward pairs, the action, its adjoint, its square and its shifted inverse all use a subset of the previous theorem’s dependencies.

* [Scaling a response](HOScale.lean#L38) also uses [packet_commute](../RHPrimeOrder.lean#L25). It exchanges two scalar actions on an arbitrary point and assumes no primality.
* The independent diagonal proof adds the definition [NormAt](../RHNorm.lean#L18) and three existing declarations from the [probe calculation](../prime-selection/RHPrimeProbe.lean#L25), `PrimeProbe`, `probe_dot` and `prime_probe_value`.

The only proof import across the package boundary is [HTReturn](../hp-transport/HTReturn.lean) in [HOVisible](HOVisible.lean#L1). The checker pins 114 predecessor sources, 24 existing project modules supplied by the prepared build and the direct-cycle patch. A fresh pass recompiles the 114 and the 16 new files. It checks the prepared modules against their sources and saved object digests. The independent kernel replay checks the declarations reached through them. Importing a local module exposes its declarations. The [ledger](../verification/hp-observable/kernel.json.gz) records which declarations the elaborated terms use. The [summary](../verification/hp-observable/summary.json) lists inherited declarations, direct users and downstream groups. The guard rejects new host rules and new project primitives in the general proof. The controls reject an additional import path and a dependency of the original tests on the computed coordinates or on the spectral classification.

The [original prelude](../Directions.lean#L1) still supplies type and predicate quantification, connectives, equality transport, products and witness elimination. Lean supplies binding, reduction and kernel checking. The separate realization also uses native natural numbers through `polar_closed`. Eliminating an inherited rule requires its internal derivation and replay with the supplier disabled. No such elimination is claimed.
