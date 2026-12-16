# Existing proof suppliers for the shorter selection route

Updated October 2, 2026. This audit connects the shorter route to the existing
joint return theorem and the balanced CH² commutator branch. Repeated return
inputs are discharged. The CH² branch now supplies its tangent matrix,
horizontal covariance and determinant-one flow by calculation. Connecting an
arbitrary DRK realization to its candidate representation remains explicit;
these are construction connections, not additional DRK postulates.

The original forward proofs and both existing review PDFs are unchanged.
The balanced branch is included in the active Lean build.

## October 3: full-matrix trace connection

[TraceReturn.lean](../../Drk/Papers/NoFreeParameters/TraceReturn.lean) now computes
Jacobi's identity at the identity matrix and connects it to stationarity of the
actual returned kernel along admitted curves. This connection uses no horizontal
covariance, common horizontal rate, diagonalization or C7. The whole successor
may change; the kernel component supplies the zero derivative.

The existing `trace_zero_of_represented_flow` supplier now uses the general
determinant derivative. Its horizontal sign-flip and swap inputs have been
removed. The dimension-selection caller retains those conditions for its
separate multiplicity argument; trace balance no longer depends on them.

For `U(0)=I` and `U'(0)=Q`, the calculated identities are

\[
\left.\frac{d}{dt}\det U(t)\right|_0=\operatorname{tr}Q,
\qquad
\operatorname{tr}\begin{pmatrix}A&B\\C&D\end{pmatrix}
=\operatorname{tr}A+\operatorname{tr}D.
\]

`trace_zero_of_actual_determinant_return` proves complex trace zero from exact
reproduction and a verified formula identifying that actual returned kernel
with `det(U t) • K`. `coupled_trace_balance_of_actual_return` applies this to the
full block matrix with unrestricted off-diagonal coupling.
`kernel_drift_of_trace_ne_zero` proves that a nonzero trace produces actual
kernel drift arbitrarily close to the return under the same formula. It does
not claim that trace zero alone suffices for exact reproduction.

The identification formula remains explicit. It is not inferred from the mere
presence of off-diagonal entries or from `properlyCarries`. The existing source
in `working-sources/2026-09-23/kernel-local-response.tex` refers to the signed
Hermitian determinant representation; the transformation law is displayed in
the parent `papers/no-free-parameters/tex/compact-dual-kernel.tex`, equation
`eq:det-covariance`. It pairs a determinant at one endpoint with a conjugated
determinant at the other. For a common factor, the first variation is
`trace Q + conj(trace Q)`, so the checked Hermitian bridge gives real trace
zero. The reciprocal factor on the negative branch reverses this derivative's
sign and leaves its zero condition unchanged. A common imaginary trace is not
detected by that first-order pairing.

Thus the complex trace identity is connected for a verified phase-sensitive
return. It has not been proved that every DRK realization supplies that return
formula. The earlier conditional selection route remains intact.

## Connections established in the new Lean

| Previously requested item | Existing supplier and new connection |
| --- | --- |
| Skew generator and nonzero horizontal response | `scalar_consequences_of_joint_return` derives both from the exact flow and the balance with a nonzero phase contribution. The new `dimension_two_of_joint_return` calls it directly. |
| Exact return at the established coefficients | `no_kernel_defect_of_scalar_conclusions` supplies it through `exact_return_of_scalar_conclusions`. |
| Evaluated Gram formula for an actual returned kernel | `returned_gram_of_scalar_conclusions` combines that exactness with `KernelRealization.returned_value`. No equality of input and successor states is imposed. |
| A separate mixed return and its nonzero coefficient | `quarter_return_of_scalar_conclusions` derives the exact return `Q / ω`, with `ω > 0`, from the existing quadratic. The downstream selection theorem does not request another mixed event. |
| Agreement between the exponential in the generated algebra and the existing operator exponential | `generated_flow_eq` proves equality after inclusion. There is one generator and one exponential. |
| A separately specified normalized matrix Euler flow | `trace_zero_of_represented_flow` uses the existing exponential formula and a change of time variable. Determinant preservation of that same represented exponential gives trace zero. |
| The balanced CH² matrix and its selection-test conditions | `CH2BalancedReturn.balanced_tangent_action` identifies the matrix of the existing commutator difference. `balanced_conditions_from_commutators` supplies its covariance, quadratic, zero trace and determinant-one Euler flow without those conditions as inputs. |

The source module is
[ReturnSupplierBridge.lean](../../Drk/Papers/NoFreeParameters/ReturnSupplierBridge.lean).
The matrix connections are in
[ReturnSupplierMatrixBridge.lean.inc](../../checks/ReturnSupplierMatrixBridge.lean.inc),
compiled together with the unchanged original companion by
[the supplier check](../../scripts/check_return_suppliers.py).

The Gram-formula simplification applies **after** the scalar conclusions have
been proved. It is not a way to prove those conclusions by feeding their own
consequences back into their premises. The end-to-end wrapper keeps the
original joint-return theorem's flow, derivative, mixed-return, phase and
balance inputs visible.

The exponential connection concerns the generated algebra and the ambient
operator algebra. It does not identify an arbitrary differentiable flow with
its generator's exponential merely from its derivative at zero.

## The resulting implication

Here `d` is the candidate's complex matrix dimension, at least two. The matrix
represents the algebra generated by the same `Q`. Horizontal covariance means
commuting with the horizontal sign changes and being unchanged by horizontal
coordinate permutations.

```text
∀ Q, ρ, d,
  EstablishedScalarConclusions(Q)
  ∧ CandidateRepresentation(ρ, Q, d)
  ∧ HorizontalCovariance(ρ(Q))
  ∧ (∀ t, det(ρ(exp(tQ))) = 1)
  → d = 2.
```

English: the existing scalar conclusions, together with the candidate's
covariant determinant-preserving representation, exclude every higher
complex dimension. The proof uses the earlier existential kernel-defect
contradiction. It does not call the old forward dimension theorem or use C7,
boundary exhaustion, a covering theorem, or a bound on the whole state.

`CandidateRepresentation` is an explanatory label for the actual algebra-map
argument and its intended coordinate interpretation. It is not a new Lean
predicate asserted to follow from the datum.

## What the current suppliers do not yet establish

The carried-kernel theorem proves that the internal kernel has the same
comparison symmetries as the maintained kernel. Its section theorem proves
how sections transform. Neither theorem currently derives that the return
generator commutes with every horizontal symmetry. The missing equation is
about the same generator, `ρ(Q)S = Sρ(Q)`, rather than another copy of K.

`det_returnMatrix` calculates the determinant of the **real two-dimensional
cyclic return**. The selection theorem uses the determinant of the candidate's
**complex d-dimensional matrix**. The former is already one on the return
ellipse. No theorem found in this audit transfers that result to the latter.
Preservation of the metric and fixed measure is already available in the
geometry bridge, but that file does not provide this complex determinant
identity either.

The earlier audit singled out the central sum and omitted the balanced
difference. Both come from the same existing commutators:

```text
Z_tangent_action:  [Z, X(u)] = X(iu).

Z = (H1 + H2)/3                 → tangent matrix diag(i, i)
H1 − H2 = −([X1,Y1] − [X2,Y2])/2 → tangent matrix diag(i, −i)

Both squares: −I
Both Euler half-returns: exp(πJ) = −I
Determinants at t = π/2:    −1 and 1, respectively.
Balanced determinant at every t: 1
```

The central calculation remains in
[CH2LieCommutators.lean](../../Drk/Papers/NoFreeParameters/CH2LieCommutators.lean).
The balanced difference, its tangent action and its exponential are now
proved in [CH2BalancedReturn.lean](../../Drk/Papers/NoFreeParameters/CH2BalancedReturn.lean).
The shorter route's checked companion consumes these results in
`balanced_conditions_from_commutators`. Thus the balanced generator's
availability and its determinant-one flow are established for the CH²
candidate. The earlier implication that the commutator calculation offered
only the common-phase generator was incomplete.

The current algebra-map argument supplies a representation of Q's generated
algebra. Establishing that it is the intended candidate's coordinate action
remains necessary for interpreting its matrix size as geometric dimension.
Choosing a two-dimensional representation would not establish that fact.

## Verification

The separate supplier check compiles the added theorems and examples, checks
their axioms and compiled dependencies, and compares the earlier route's
source hashes. Its results are recorded in
[supplier-verification.json](../../output/pdf/contrapositive-selection/supplier-verification.json).
The full repository regression is run separately with `make check`.
