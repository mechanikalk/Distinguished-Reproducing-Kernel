# Attempt to obtain the C4–C6 construction data from DRK

September 18, 2026. Follow-up to [the first derivation](c4-c6-derivation.md).

**Current direction (September 20):** the author clarifies that C5–C7 are each
necessary for the datum and must hold together in one realization. Derive them
as a coupled response problem; the proposed horizontal–phase balance remains
to be established. See [the joint response target](joint-response-requirements.md).

**Outcome:** the positive-kernel branch now constructs an integrable,
basis-independent representation without a separately supplied measure density
or L² isometry. The datum-to-boundary-response step is still unproved. The
present DRK definitions and the inspected FPL arguments do not supply that
step, and the historical Lean interfaces take the relevant data as inputs.

The nonzero scalar defect and response Hilbert metric in the previous attempt
describe one sufficient route to an absorber. They have **not** been shown to
be necessary features of every DRK realization. They must not become hidden
requirements just because the Riesz argument works once they are supplied.

## Author clarification: the metric and measure reproduce too

The maintained metric and measure must remain the same across reproduction,
under the identifications supplied by the construction. This is a constraint
on the **joint** realization, not permission to select a fresh measure or
section norm whenever an integral needs normalization. On a common geometric
carrier the requirement is

\[
K'=K,\qquad g'=g,\qquad \mu'=\mu.
\]

When the output is expressed on another carrier, compare after the prescribed
transport. For a geometric identification F, tensor preservation reads
F* g' = g, and measure preservation reads F_* μ = μ'. Equal intrinsic objects
can have different coordinate coefficients and Jacobian densities.

In the positive holomorphic representation, the metric recipe is

\[
g_K=\partial\bar\partial\log K(z,z).
\]

Thus exact return of K preserves that metric wherever the same recipe and
identifications apply. If the closure measure is the metric volume, its
preservation follows as well. If it is a weighted or section-valued realized
measure, its density and pairing must also be reproduced. The thermodynamics
paper explicitly distinguishes its realized measure from raw metric volume;
that identification cannot be silently substituted here.

There is a useful normalization consequence. For positive constant c,

\[
g_{cK}=\partial\bar\partial(\log c+\log K(z,z))=g_K.
\]

Metric preservation alone cannot detect this kernel rescaling. But, for the
scalar integral kernel component with the measure and pairing held fixed,

\[
\mathcal R_\mu(K)(z,w)=\int K(z,x)K(x,w)\,d\mu(x),
\qquad \mathcal R_\mu(cK)=c^2\mathcal R_\mu(K).
\]

If K and cK both reproduce with this **same** measure, K is nonzero and c≠0,
then c²K=cK, hence c=1. The previous freedom to compensate K→cK by
μ→μ/c is unavailable when the measure is maintained. Lean checks this
fixed-measure scale rigidity, including integrability in its reproduction
predicate. This theorem assumes the stated integral form; it is not a formula
for an unspecified pair-valued DRK action.

The analytic target is therefore a simultaneous consistency problem for K,
its metric, its measure and its whole-state action. The Hilbert-basis integral
constructed below is only an auxiliary representation until it is identified
with that maintained metric/measure system. It cannot replace the required
measure merely because it returns K.

This gives a stronger, precise restriction relevant to C4 and prohibits a
normalization change from being counted as reproduction. It does not yet
construct the initial measure, prove well-posedness of the whole-state action,
or establish a nonzero single-channel boundary response for C5–C6. No C7 is
used. The source of this clarification is the author's current instruction.

See [FixedMeasure.lean](../../Drk/Papers/DistinguishedReproducingKernel/FixedMeasure.lean)
for the two checked integral/scale statements. The metric calculation above
is a written consequence of the manuscript's metric formula; its complex
Hessian is not yet formalized in v2.

## A construction actually obtained from positive K

Let K be a positive kernel on X. Construct H_K from its kernel sections,
their K-defined Gram form, the null-space quotient and completion. In Lean,
this is `RKHS.OfKernel K`.

A Hilbert basis b of H_K exists. Its coefficient map

\[
J_b f=(\langle b_i,f\rangle)_i
\]

is an isometry into ℓ² of the basis index set. Give that set counting measure.
For the evaluation sections k_z and k_w, Parseval gives

\[
\int \langle k_z,b_i\rangle\langle b_i,k_w\rangle\,d\#(i)
=\sum_i\langle k_z,b_i\rangle\langle b_i,k_w\rangle
=\langle k_z,k_w\rangle=K(z,w).
\]

The integrand is absolutely summable and therefore integrable. Every Hilbert
basis gives the same value. No preferred basis, scalar fitting factor or
independently assigned Hilbert norm is required. The theorem works for
arbitrary basis cardinality, not just separable Hilbert spaces.

`generated_counting_representation` constructs the existence witness from K;
`basis_independent` checks independence of the presentation. The underlying
basis and Parseval theorems are in the pinned mathlib library; see its
[official Hilbert-basis documentation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/InnerProductSpace/l2Space.html).

This resolves the existence of **an integral presentation of the positive
kernel pairing**. It does not identify the basis indices with the whole
admitted state, construct Σ′, or prove closure-produced admission. The DRK
paper §6 still treats the positive analytic representation as a candidate;
the construction does not prove that every solution has that representation.

## Why an integral over the original points needs another argument

An integral representation on basis indices is different from

\[
\int_X K(z,x)K(x,w)\,d\mu(x)=K(z,w).
\]

The latter does not follow merely from positivity and kernel-generated Hilbert
norms. A finite calculation makes the distinction exact. Take

\[
K=\begin{pmatrix}2&1\\1&2\end{pmatrix}.
\]

It is positive definite: it is the identity plus the positive semidefinite
outer product of (1,1) with itself. A scalar measure on the two points with
finite weights a,b would have to satisfy

\[
K\begin{pmatrix}a&0\\0&b\end{pmatrix}K=K.
\]

The two diagonal equations give 4a+b=2 and a+4b=2, hence a+b=4/5.
The off-diagonal equation gives 2a+2b=1, hence a+b=1/2. No such weights exist,
even if signed weights are allowed. Infinite positive weights cannot give
finite diagonal integrals because all displayed integrands are positive.

Lean proves positive definiteness and the impossibility of the matrix
equation. This tests **one proposed inference about reproducing kernels**.
It is not a claimed DRK branch, not a counterexample to joint generation, and
does not refute a more general integral over whole states. Its point is that
the datum must justify which integral representation realizes the closure;
that identification cannot be supplied by the RKHS theorem alone.

## Where the boundary construction stops

The latest DRK makes proper carriage realization-dependent (§3), requires the
operator and admitted domain to be supported by the same K-generated
construction (§2), and requires a common analytic value when an analytic
realization is proposed (§5). These are joint requirements on a solution.

The missing inference is:

\[
\text{proper produced-state content and intrinsic exact closure}
\quad\Longrightarrow\quad
\text{nonzero, real, first-order boundary response with an intrinsic metric}.
\]

The left side does not yet specify a boundary construction, a variation
parameter, a differentiable response map, or its rank. Published FPL's Boundary
Response and Primitive Absorber Line arguments assert this passage: they
identify non-kernel state content with boundary content, then infer one channel
from one produced state. A mathematical construction linking these notions is
still needed. Repeating “generated by K” does not supply that construction.

For the proposed scalar-defect route, three distinctions must survive:

- Exact return excludes **every** changed kernel component. It does not state
  that possible intermediate deviations are all real multiples of K.
- Proper carriage asserts content beyond K. It does not identify that content
  with a nonzero first derivative of an intermediate expression.
- H_K has its K-derived inner product. A boundary response space still needs
  a specified map into that Hilbert geometry before it inherits a metric.

Moreover, along a smooth admitted family the final kernel component is
identically K, so its derivative is zero. A nonzero defect must be computed
from a distinguished intermediate operation whose meaning is itself supplied
by the construction. The current datum does not specify such an intermediate
operation. Inventing a correction and cancellation would not meet C3.

This is a proof-status finding, not a theorem that no stronger joint-generation
argument can work. The incomplete structural Lean interface is not being used
as a replacement for the full datum or as a source of counterexamples.

## What the historical FPL code actually provides

The parent project was inspected read-only for an existing construction. No
historical module or companion-paper assumption was imported into v2.

| Location in parent `Drk/Papers/` | Relevant supplied input |
| --- | --- |
| `ScalarObstructionRigidity/SphericalAverage.lean`, `BoundaryLayerScalarAsymptoticData` | `boundaryCoefficient_ne_zero` and the asymptotic decomposition are fields |
| `NoFreeParameters/ScalarObstruction.lean`, `scalarObstructionIntegralDataOfSingularPowerCutoff` | Construction takes a chosen nonzero coefficient C and a nonzero exponent d; the parameter P is not used to derive them |
| `NoFreeParameters/IntrinsicRadial.lean`, `IntrinsicRadialDivergence` | `residualClosure_eq` identifying closure with `(1 + residue) K` is a field |
| `BoundaryScalarObstruction/Factorization.lean`, `toBoundaryContactVolumeNormalization` | `standardContactVolume` is an explicit argument |
| `NoFreeParameters/Channels.lean`, `ExactClosureAbsorberData` | Factorization through the residue line, rank one, and response exhaustion are supplied fields |

Those interfaces are useful conditional bookkeeping. Their stored witnesses
cannot discharge the construction obligations from the datum.

## Current status and next proof obligation

| Object | Obtained here? |
| --- | --- |
| H_K and its norm | Yes, from a positive K; positive representation remains conditional in DRK |
| An integrable representation of the kernel pairing | Yes; counting measure on a Hilbert basis, with basis-independent return |
| Integral representation of the whole admitted-state action | No |
| A boundary/response space generated by that action | No |
| Its nonzero real scalar first variation and induced metric | No; this remains an optional construction route, not an established DRK necessity |
| Actual absorption into Σ′ with renewed admission | No |

The next prerequisite is an explicit mathematical account of **intrinsic
generation** that produces the whole-state action and its response from K,
and is justified by the intended datum. The new analytic construction can be
used within it, but it does not select that account. C4–C6 remain open as full
datum consequences. C7 remains explicitly assumed in the conditional selection
theorem and is unused in the calculations above. Its derivation is now part of
the same active C5–C7 necessity problem.

Lean sources:
[KernelRepresentation.lean](../../Drk/Papers/DistinguishedReproducingKernel/KernelRepresentation.lean),
[PointMeasureObstruction.lean](../../Drk/Papers/DistinguishedReproducingKernel/PointMeasureObstruction.lean).
Seven theorem dependency reports and concrete matrix checks are in
[KernelRepresentationChecks.lean](../../checks/KernelRepresentationChecks.lean).
