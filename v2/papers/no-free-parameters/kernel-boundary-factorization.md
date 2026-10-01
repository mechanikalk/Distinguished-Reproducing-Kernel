# Calculating the boundary response from the kernel

September 23, 2026. Implementation:
[KernelBoundaryResponse.lean](../../Drk/Papers/NoFreeParameters/KernelBoundaryResponse.lean).

**Result:** the negative kernel formula now supplies a checked endpoint
derivative, its real and phase responses, and explicit return coefficients
for the source's centered two-dimensional geometric chart. No C7 or
response-containment hypothesis is used in that calculation. This is a
component of the requested construction, not a proof that the complete DRK
datum selects that chart.

## What is calculated

Use the inner product linear in its second entry, as Lean does. For positive
integer weight p, define

```text
K(z,w) = (1 − ⟨w,z⟩)^(−p)
d₁K(z,w)[v] = p (1 − ⟨w,z⟩)^(−p−1) ⟨w,v⟩
R(z;v) = d₁K(z,z)[v] / K(z,z)
       = p ⟨z,v⟩ / (1 − ⟨z,z⟩).
```

In `d₁K(z,z)`, differentiate the first endpoint with the second held fixed,
then evaluate at the diagonal. This is not differentiation of the function
`z ↦ K(z,z)` along both endpoints, and it is not differentiation of the
whole-state closure action.

The complex field is part of this candidate's definition. This calculation
does not independently derive the field from DRK; the existing quadratic/Euler
theorems address that separate implication under their stated hypotheses.

`kernel_hasDerivAt` differentiates the kernel along any differentiable real
curve away from its denominator's zero set. `diagonal_jet_ratio` proves the
displayed ratio. The Lean parameter is `m`, with p = m+1; the source uses p=3.

The simultaneous null space of the real and imaginary parts is calculated:

```text
H_z = { v : ⟨z,v⟩ = 0 }
v ∈ H_z  ⇔  Re R(z;v) = 0 and Im R(z;v) = 0.
```

This identifies the geometric horizontal subspace. It does not require the
full response's angular part to vanish. At z=(1/2,0) and p=3, the checked
responses are R(z;z)=1 and R(z;iz)=i: both radial and phase responses remain
present. Extra state content has not been discarded.

## The computed factorization

In the centered C² chart take z=(ρ,0), u=(0,1), for any nonzero real radius
ρ. The negative geometric branch uses 0 < ρ < 1; the factorization itself
needs only ρ nonzero. Then

```text
v ∈ H_z  ⇒  v=(0,v₁)=v₁u.
```

The working source's geometric return is scalar transport by
c=exp(iκt), with generator Q=κi and κ nonzero. Lean proves its derivative
at zero is Q and proves K(cz,cw)=K(z,w). For any complex scalar c, it also
calculates

```text
T(v) = cv = αu + βQu,
α = Re(cv₁),    β = Im(cv₁)/κ.
```

The kernel identity here is preservation under common phase of both
coordinates. It does not compute a whole-state closure integral or its
normalization with the maintained metric and measure. In particular, it
does not settle whether that evaluation returns K or a different multiple
of K on a higher-dimensional candidate.

`centered_two_return_real_factorization` gives these coefficients explicitly
at every nonzero radius. The `two_return_*` lemmas additionally specialize
to radius 1/2, with `two_return_exists_real_coefficients` stating the
quantified factorization at that test point.
`centered_two_return_containment` discharges the existing return theorem's
containment premise by this coefficient calculation. `centered_two_response_c7` uses the
existing `c7_of_return_identity` with T(v)=iv and −T²(v)=v to prove
H_z = span_C{u} for this computed response.
The two-dimensional chart is the scope of this theorem, not its conclusion.
No rank-one, SingleChannel, finite-channel, or C7 premise was added.
The kernel and horizontal subspace also have checked covariance under
complex linear isometries. An arbitrary-point geometric reduction to this
centered chart has not been formalized here.

## What happens to a remainder

For any nonzero seed u the calculation retains the decomposition

```text
v = (⟨u,v⟩/⟨u,u⟩)u + r_u(v),    ⟨u,r_u(v)⟩=0.
r_u(cv)=c r_u(v).
```

For nonzero c, the returned remainder vanishes exactly when the original
remainder vanishes. This is a diagnostic identity, not a replacement of
the action by a projection.

The dimension checks make the scope explicit:

- C¹: the calculated H_z is zero.
- C²: its response has the explicit factorization above.
- C³: at z=(1/2,0,0), u=(0,1,0), the vector (0,0,1) lies in H_z and its
  nonzero remainder survives the geometric return. The raw kernel is still
  preserved under that same common phase.

The C³ result is not a full DRK realization or counterexample. It does not
say that the retained direction is a defect in K. It shows why this
geometric flow alone does not establish the required containment in a
single seed's generated orbit across dimensions.

## The outstanding connection

The source explicitly distinguishes its geometric generator from the
scalar generator of whole-state closure. Its section action fixes admitted
sections, and its derivative on that admitted content is the identity;
that fact does not select a unique continuous flow between returns.

The remaining construction must identify, from the same DRK action and
admission rule, which boundary response is relevant and how its evaluation
acts. Only then can a factorization for that response feed the existing C7
contradiction. Supplying the identification, assuming the two-dimensional
chart universally, or naming the evaluated image the primitive absorber
would not prove this missing step. No such substitution is made here.

Consequently, this calculation proves the factorization for the explicit
geometric candidate but does not discharge the universal DRK-to-C7 bridge.
Full CH² existence and classification coverage also remain separate.

## Source record

These are working supplements, separate from the published source intake.
Their unchanged September 23 snapshots are frozen under `working-sources/`
and included in the standard source-hash verification. Parent originals and
previously frozen manuscripts were left unchanged. The exact inputs are:

| Working source | Relevant locator | SHA-256 |
| --- | --- | --- |
| [kernel-local-response.tex](working-sources/2026-09-23/kernel-local-response.tex) | `eq:resp-energy`, `eq:resp-connection` | `498790e7c2eef27e586d55051427e21303a2362fa72ea2eda52c2f2a149acf93` |
| [paired-section-response.tex](working-sources/2026-09-23/paired-section-response.tex) | `eq:pair-horizontal-flow`, `eq:pair-geometric-generator`, and the immediately following scope statement | `716ea6f7a742ee3f72b82afbbf1e73470511c4a6fd1a988a135c315000216fd4` |
| [section-state-candidate.tex](working-sources/2026-09-23/section-state-candidate.tex) | Section-state projection and coherent response | `e5dbc32547fde5f3364e3b446bf50c042dfb9ecfde98f6a2c69bb748c3714a66` |
| [generated-operators.tex](working-sources/2026-09-23/generated-operators.tex) | Kernel-generated section projection | `376ad7087bdf07fadf7ace97fda98da4e7b470d47036a3dcd7a0f34d9e09e5ef` |

The [check file](../../checks/KernelBoundaryResponseChecks.lean) tests an
actual kernel derivative, the nonzero real and phase responses, the explicit
factorization, and retained higher-dimensional geometric response. Twenty-six
theorem dependency reports are included in the standard check runner.
