# Connecting the covering inputs to existing proofs

The review now links these results back to Step 01: proper carriage means
that K exists inside Σ as a proper substructure. The same K determines the
geometry whose symmetries are calculated here. Exact kernel and metric
preservation, together with section transport, allow changing whole-state
content; they do not require Σ′ = Σ. See the
[carriage and symmetry note](../../docs/kernel-state-notation.md#proper-carriage-and-kernel-symmetry).

The new checked module is
[`KernelGeometryBridge.lean`](../../Drk/Papers/NoFreeParameters/KernelGeometryBridge.lean).
It connects the existing scalar return and canonical kernel calculations,
and also connects a verified whole-state action formula to the datum's
predecessor clause. It does not add fields to the datum.

## The proof chain now connected

The standalone `ConjunctiveReturn.scalar_consequences_of_joint_return`
derives the scalar conclusions from the same kernel flow, nontrivial exact
return, and balanced nonzero response. Its proof does not consume a
geometric covering, local chart, or `MetricFromKernel` premise.

The bridge uses those scalar conclusions as follows:

1. `ReturnInvariant.gram_of_quadratic` gives the full Gram identity
   `T†T = I` for `T = aI + bQ`.
2. `GeometricReturn.adjoint_twoTerm` and `reverse_products` give the
   two-sided inverse `aI - bQ`.
3. `linearReturn` constructs a complex linear isometry equivalence from
   these results, with that explicit inverse. No finite dimension or RKHS
   identification is needed for this step.
4. `ballReturn` restricts the same map and its inverse to the unit ball.
   Norm preservation proves that both maps stay in the ball.
5. The constructed inverse and isometry yield local charts and a covering.
   The ball's completeness is not needed for this self-map argument.
6. `KernelBoundaryResponse.kernel_isometry` supplies exact canonical kernel
   preservation. The bridge proves derivative preservation and preservation
   of every fixed readout of the four kernel values. The CH2 specialization
   preserves the existing `CH2Distance` formula without a separate metric
   compatibility assumption.
7. `ballReturn_kernelSection` computes section transport: the section
   centered at the returned point is the original section composed with
   the inverse point map. This is proved as an equality of functions.
8. `ballEvolution` composes successive returns, allowing a different
   verified operator at each step. Its covering and exact kernel return
   hold at every stage.

The CH2 endpoint is `CH2Return_covering`, with `CH2Return_kernel`,
`CH2Return_distance`, and `CH2_recursive_covering` supplying the coupled
kernel and recursive statements.

## Connection to the actual admitted whole-state action

`actual_local_geometry_of_scalar_action` discharges the differentiability
and local norm-preservation inputs of `joint_recursive_consequences` from
the verified local two-term output formula. The standalone scalar theorem
above can supply the scalar conclusions before this connection, so the
bridge need not use the recursive theorem's own conclusion as its premise.

`admitted_covering_of_scalar_action` uses the existing `P`, admitted domain
`D`, and reproductive branch `B`. Given the verified output formula
`P.action s = some (P.kernel, (aI + bQ) s)` on admitted states, it proves
that the existing `admittedReturn P D B` is an isometry and a surjective
covering with local charts.

The output formula computes `ClosureProposal.successor`; the
scalar conclusions give the isometry; `D.prior` gives surjectivity.
`admitted_recursive_covering_of_scalar_action` applies to the iterates of
that same existing action. No openness of the admitted set, independent
metric readout, point-section identification, or separate surjectivity
assumption is used.

`admitted_covering_of_stable_presentations` connects C4's existing
`Analytic.Realizes` interface: a proved stable presentation of the displayed
pair supplies the output formula. This consumes the evaluated presentation;
it does not assume that every stable presentation has that formula.

## Input audit

| Earlier input | Existing support and new bridge | Scope |
| --- | --- | --- |
| Exact kernel comparison under the return | `kernel_isometry` + constructed `linearReturn` → `ballReturn_kernel` | The actual canonical ball map |
| Metric compatibility | `ballReturn_readout` → `CH2Return_distance` | Invariance of the fixed formula; not a proof of its metric axioms or completeness |
| Local charts of the return | Explicit inverse → `ballReturn_localHomeomorph` | Ball self-map; also the actual admitted action when its output formula is verified |
| Surjectivity of the admitted action | `admittedReturn_surjective`, from `D.prior` | The same admitted-state domain, without assuming it is open |
| Point/section covariance | `ballReturn_kernelSection` | Proved function identity for the canonical kernel; not an assertion that an arbitrary RKHS operator is this pullback |
| Recursive closure | `ballEvolution_kernel` and `admitted_recursive_covering_of_scalar_action` | Canonical point evolution and actual admitted-state iterates, respectively |
| Global chart from an arbitrary spatial realization to CH2 | Older `NormalizedBallModel.normalizedBallHomeomorph` stores this as a field | No independent derivation found; not used to claim the gap closed |
| Completeness of the kernel-generated spatial metric | Older `CompleteGlobalModel.completeSpace` stores this as a field | No construction from the v2 datum found; RKHS completeness is not substituted for it |

## What this resolves, and what it leaves

The canonical return no longer asks for a point map, its local charts, its
kernel compatibility, or its distance preservation independently. Those are
constructed or proved together from the existing scalar results. A verified
linear whole-state action is now connected to the admitted-domain covering
without the earlier metric/section realization inputs.

The older `CH2_surjective_covering` theorem concerns an embedding into an
arbitrary connected target `N`. Its geometric inputs are **not all
instantiated by this bridge**. Identifying the geometry inside an arbitrary
admitted state with the canonical ball, or extending a local spatial chart
to such a global identification, remains unproved. The new canonical
self-cover and the admitted-state covering do not assert that identification.

The algebraic symmetry-to-ball step works in other complex dimensions as
well. Its CH2 specialization establishes compatibility of the candidate,
not uniqueness or a new exclusion of higher dimensions.

The searches included v2, the parent FPL geometry interfaces and algebraic
formalization, and the sibling v2-claude model and dimension calculations.
The older global topology results project stored completeness and ball-chart
fields; importing their names would not derive those facts from the datum.

## Verification

`lake build Drk.Papers.NoFreeParameters` builds the bridge through the main
paper import. `lake env lean -DwarningAsError=true
checks/KernelGeometryBridgeChecks.lean` checks the bridge and a concrete
nonidentity return `z ↦ i z`, including its inverse, fixed kernel, fixed
distance formula, section transport, and admitted-action connection.

The concrete test proves its scalar conclusions, including the quadratic
and Euler identities. They are not premises of that example. Twenty-six proof
dependency reports are checked against the project's existing allowed Lean
axioms. The verification record is
[`kernel-carriage-verification.json`](../../checks/kernel-carriage-verification.json),
which includes the new internal-kernel checks and the full registered audit.

## Internal-kernel connection (September 30)

The new `KernelCarriage` realization reads the maintained kernel from the
whole state. `carried_isometry_of_kernel_symmetry` uses its proved symmetry
inheritance and the existing metric readout theorem. `carried_CH2_symmetry`
and `carried_CH2_recursive_symmetry` connect the already calculated canonical
return to the internal kernel at every actual successor iterate.

The check now constructs `Σ = (K,(v,m))`, with nonzero v, and computes its
actual update `(K,(i v,m+1))`. The state's kernel projection is its first field;
its agreement with proper carriage is proved. The check proves predecessors,
renewed admission and that the whole state changes at every step, while its
internal kernel and distance readout keep the calculated CH² symmetry.
No symmetry conclusion is a field of this state or its carriage realization.
This connects the component-level proof to whole-state data; it does not claim
that every state field is fixed or that this example realizes all DRK clauses.
The bridge check now audits 26 declarations, including the concrete branch
and its non-fixed-state theorem.

## Metric-to-measure continuation (September 30)

[KernelGeometryMeasure](kernel-metric-measure.md) consumes the exact kernel
comparison and existing whole-state metric readout to preserve the same fixed
kernel-weighted Hausdorff measure through the actual admitted-state iterates.
The predecessor clause supplies onto-ness. The main recursive theorem also
retains internal carriage and exact pair output. Measure preservation is a
conclusion; identifying this prescription with the intended DRK measure is
still required.
