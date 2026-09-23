# Joint C1–C6 test: first concrete pass

**Scope update:** this records the earlier C1–C6 investigation. The author
has restored C7 to the [active selection assumptions](c7-selection.md).
That change does not repair Trial B's independent-generation failure or
alter the auxiliary analytic calculations below.

September 18, 2026. **Trial B fails DRK as constructed:** its domain and
normalized pairing were supplied independently, violating the joint-generation
requirement recorded as C3. This is a construction audit, not a new Lean
theorem. The auxiliary kernel and boundary calculations remain valid within
their stated mathematical scope. Selection of CH² is still open.

**Method clarification:** this report records auxiliary tests, not the proof's
starting point. The active argument starts with the DRK datum, derives the
requirements recorded as C1–C6, and combines them to identify its realizations.
The [derivation ledger](../../docs/c1-c6-selection.md) governs that work.
An exclusion by incompatible derived requirements need not first construct
an explicit closure operator on each excluded candidate. The concrete-action
program below is one possible investigative route, not an extra requirement
on the selection argument.

**The CH³ calculation establishes ordinary Bergman reproduction only, not
non-projective DRK reproduction.** Its scalar identity, kernel-derived metric,
canonical one-real-dimensional boundary center, and quadratic complex phase
action do not certify C2 for a realized whole-state action. Such an action has
not been supplied, even for CH². These are auxiliary calculations for a chosen
trial family, not established necessary structure of every DRK realization.

The author's clarification is that CH³ cannot reproduce non-projectively.
The active exclusion target is therefore to derive that failure from C1–C6
on the complete closure construction, without adding C7 as a premise. The
ordinary Bergman calculation gives no counterexample to that claim.

## 1. One construction must supply all six clauses

For a trial, fix one tuple `(K, state space, admitted domain, action,
representations, norm/measure, response)` before testing any clause. A change
of norm, state content, or normalization is a new trial; it cannot repair one
clause while retaining an earlier trial's verdict on the others.
Fixing this tuple is bookkeeping for an audit, not permission to supply its
entries independently. The DRK datum requires their joint generation.

| Clause | Concrete evidence required on that same tuple |
| --- | --- |
| C1 | Specify whole states and proper carriage, construct the pair-valued action, prove the published strict state-extension relation and output admission. If importing current DRK admission, also prove its predecessor condition. |
| C2 | Compute the first output component and show it equals the maintained K under the predeclared identifications and normalizations. A late scalar correction does not count. |
| C3 | Exhibit the construction of the operator, admitted states, norm and response from the maintained datum. Establish independence of equivalent presentations defined before evaluating the output. Merely attaching K as a parameter or proving symmetry invariance is insufficient. |
| C4 | For the specified integrand, domain and norm, prove convergence and presentation independence of the complete pair-valued action. A scalar kernel-composition identity checks only one component. |
| C5 | Identify a nonzero line inside the actual first-order response produced by that action. An available geometric line still needs identification with that response. |
| C6 | Prove that this same line and its use are intrinsic under all permitted identifications, with no independently supplied projection, channel selection or counterterm. Do not identify the entire horizontal response with the line unless derived. |

This is an operational proof checklist, not a completed formal definition of
intrinsic generation. In particular, it does not replace C3 by equivariance,
or C4 by an arbitrary stored `Integrable` proposition. The missing object is
the whole-state construction connecting the kernel integral to the response.

### Ordinary reproduction versus the non-projective test

The distinction is explicit in the FPL companion's appendix, **Weak
Reproduction Versus Exact Non-Projective Closure**, and current DRK §4,
**Exact kernel return and state nondegeneracy**. The two calculations are:

\[
 \int K_n(z,w)K_n(w,u)\,d\mu_n(w)=K_n(z,u)
 \quad\text{versus}\quad
 T_{K_n}(\Sigma)=(K_n,\Sigma'),\qquad \Sigma'\in\mathcal D_{K_n}.
\]

The left identity does not construct the right action, its produced state,
or its boundary residue. In the right action, C2 requires the actual first
component to equal the fixed maintained representative. C1 additionally
requires the strict state extension and continuing admission; C3–C6 constrain
how the same action and its absorption are generated and realized.

If that action returns `(cK, Σ′)` with `c ≠ 1`, C2 fails. Dividing by a factor
chosen after observing failure does not repair the original action. A
normalization belonging to the kernel-generated construction is permitted.
Supplying it independently violates joint generation even if it is fixed
before the calculation. Trial B made that independent choice.
Conversely, `(K, Σ′)` still fails reproduction if `Σ′` is not admitted.

No CH³ residue or scalar factor has been computed by the present tests.
Consequently they establish neither a non-projective pass nor a forced
projective return. The proposed CH³ exclusion remains a proof target.

## 2. Fixed trial family and normalization ledger

For every integer n ≥ 1, use the unit ball Bⁿ and

\[
 K_n(z,w)=(1-z\cdot\overline w)^{-(n+1)},\qquad
 \Phi_n(z)=\log K_n(z,z)=-(n+1)\log(1-\lVert z\rVert^2).
\]

These are trial analytic representations, not a derivation of their domain
from C3. The exponent n+1 specifies the Bergman subfamily being tested; no
claim is made that C1–C6 force that subfamily or exponent.

Put q=1−‖z‖² and p=n+1. Direct differentiation and the rank-one determinant
identity give

\[
 g_{i\bar j}=p\left(\frac{\delta_{ij}}q+
              \frac{\bar z_i z_j}{q^2}\right),\qquad
 \det g=p^n q^{-(n+1)}.
\]

This derives the metric from the very kernel used in the integral test.
The determinant calculation is independently checked by exact Gaussian-rational
matrix elimination at nonzero complex sample points for n=1,…,5. The general
identity above is a written algebraic calculation, not yet a Lean Hessian theorem.

### Trial A: scalar functions with raw metric volume

Fix the volume convention dV_g=det(g)dV and attempt scalar kernel composition
using this measure. Since K_n(0,w)=1, the proposed value at (0,0) includes
the total metric volume. Its positive radial factor is

\[
 \int_0^a\frac{t^{n-1}}{(1-t)^{n+1}}dt
 =\frac{a^n}{n(1-a)^n}.
\]

At a=R/(1+R), this is Rⁿ/n and tends to infinity. Thus this particular raw
scalar integral fails C4 for **every n ≥ 1**, including n=2. There is no
dimension-two exception in this calculation. No subtraction, regularization
or renormalization has been applied.

The radial integral and its divergent cutoff limit are proved in
`BallNormalization.lean` for every positive dimension (represented there as
`n+1`). The reduction of ball volume to radial coordinates is stated here,
not formalized in that file.

### Trial B: normalized canonical-form coefficient norm

Use holomorphic top-form sections, represented in the fixed chart by
f dz₁∧…∧dzₙ. Their metric fiber norm contributes `(det g)⁻¹`; multiplying by
metric volume leaves the ordinary coefficient norm ∫|f|²dV. Fix its constant
normalization **before constructing the reproduction operator**:

\[
 d\mu_n=\frac{n!}{\pi^n}dV,\qquad \|1\|_{\mu_n}=1.
\]

This normalization was supplied independently with a chosen Hilbert space to
obtain unit return. **That construction violates C3 as supplied.** The issue
is an external choice, not simply an unavailable proof about an otherwise
admitted construction. Declaring the choice in advance does not repair it.
The top-form norm serves the Hilbert pairing; it is not being substituted for
the first-order absorber line in C5.

This choice already fixes the constant-mode return to one. To expose the
normalization, write `K = a_n (1-z·w̄)^(-(n+1))` and `dμ = b_n dV`, with
`a_n ≠ 0`. If scalar composition returns `c_n K`, evaluating at `(0,0)` gives
`c_n = a_n b_n π^n/n!`. Trial B sets `a_n = 1` and `b_n = n!/π^n`, hence
`c_n = 1` by the chosen pairing. This is an ordinary scalar-composition
diagnostic, not a formula for an as-yet unconstructed DRK action. The author's
CH³ obstruction concerns the factor forced by the datum's own closure
construction. Trial B's independent normalization violates that requirement
and cannot be used to evade the proposed obstruction.

For a multi-index α of total degree k, angular orthogonality and integration
over the radial simplex give

\[
 \int_{B^n}|w^\alpha|^2d\mu_n
 =\frac{n!\,\alpha!}{(n+k)!}.
\]

The coefficient of z^α w̄^α in K_n is the reciprocal. Summing the orthonormal
monomial expansion gives the exact reproducing kernel K_n. Interior kernel
sections have finite norm, so the reproducing pairing converges by
Cauchy–Schwarz. The complete Hilbert-space result is standard; the all-n
kernel formula is supported by Zhao–Zhu, §11, Theorem 41, with weight α=0.
[Primary reference](https://arxiv.org/pdf/math/0611093).

Our exact-arithmetic check integrates each polynomial moment independently
using stick-breaking coordinates and binomial expansion. All **461 moments**
of total degree ≤5 in dimensions 1,…,5 agree with the kernel coefficients.
These finite checks do not themselves prove completeness or infinite-series
convergence. Lean separately proves the normalized radial mass equals one.

Therefore Trial B passes the **ordinary scalar** reproduction calculation
in every tested dimension, with an all-dimension analytic argument. It does
not yet specify a produced whole state, strict state growth, or an intrinsically
generated continuing closure action, and already fails joint generation as
constructed. Its scalar equality cannot count as a C2 pass for a DRK operator.

## 3. The line and the horizontal response are different objects

Use the boundary model E×ℝ with E=ℂⁿ⁻¹ and bracket convention

\[
 [(v,t),(w,s)]=(0,\omega(v,w)),\qquad
 \omega(v,w)=2\operatorname{Im}\langle v,w\rangle.
\]

The sign and nonzero scale depend on coordinate conventions and do not affect
the center or dimension test. The usual Heisenberg model and U(n−1) action are
given in Cao–Gongopadhyay, §2.2.
[Primary reference](https://arxiv.org/pdf/1002.2479).

Lean proves, for any complex inner product space E:

- The center is **exactly** `{0}×ℝ`: if v≠0, its bracket with iv has vertical
  component 2‖v‖²≠0.
- Unitary changes of horizontal coordinates preserve the bracket and fix the
  vertical axis pointwise. More generally, any bracket-preserving additive
  equivalence preserves the center.
- Jv=iv satisfies J²=−I independently of dim_C(E).
- A real-linear map E→ℝ invariant under v↦−v is zero. Consequently a proposed
  invariant linear projection from the full horizontal response to the fixed
  real center cannot provide nonzero absorption, even for CH². This does not
  prohibit bilinear brackets, state-dependent maps, or nonlinear whole-state
  response.

For CH³, dim_C(E)=2 while its center is still one real line; the concrete
dimension/center instance is checked in Lean. For CH¹, E=0 and the bracket
is zero even though the vertical axis exists. Deciding whether an actual
absorber must arise from a nonzero bracket is a separate bridge obligation.

Thus identifying “one canonical vertical channel” with “one complex horizontal
degree of freedom” is not automatic. In the published dimension proof, L_R
first occurs as a **real vertical line**, then is counted as a **complex
horizontal line**. An explicit construction connecting these roles is needed;
their different types cannot simply be equated.

## 4. Current verdicts on the shared Trial B family

| Requirement | CH² trial | CH³ trial | Scope |
| --- | --- | --- | --- |
| Metric computed from K | Same construction verified algebraically | Same construction verified algebraically | Written all-n formula; finite exact checks |
| Ordinary normalized Bergman pairing | Holds | Holds | Scalar identity only; no non-projective DRK verdict |
| Canonical one-real-dimensional center | Holds | Holds | All-dimension Lean theorem |
| Quadratic phase action | Holds | Holds | All-dimension Lean theorem |
| Whole-state C1 | Unresolved | Unresolved | No constructed state/action pair |
| C2 for the actual pair-valued closure action | Not tested | Not tested | No realized first output or boundary-residue calculation |
| Intrinsic generation C3 | Fails as constructed | Fails as constructed | Domain and normalized pairing supplied independently; construction audit |
| Complete pair-valued C4 | Unresolved | Unresolved | Only the kernel component has an integral realization |
| Identification of center with the actual absorber (C5–C6) | Unresolved | Unresolved | Must arise from the same action |
| Full C1–C6 conjunction for Trial B | **Fails as constructed** | **Fails as constructed** | Failure of joint generation is sufficient; no further clause needs to fail |

This verdict concerns the supplied construction in every dimension. It does
not reject CH² geometry or by itself exclude every CH³ realization. A different
construction must earn its standing from the datum; agreement of its eventual
formula with an ordinary Bergman pairing would not justify the independent
choices made in this trial.

## 5. What the next construction must resolve

The next target is **exclusion of non-projective reproductive closure in
CH³ from C1–C6**, then extension to n≥3. Compute the complete closure value
and boundary response with one kernel-generated normalization prescription.
Determine whether a nontrivial kernel factor, failure of output admission,
or a required external absorption rule is forced. A single vertical center
and an ordinary Bergman identity do not settle any of those alternatives.
The corresponding CH² construction must meet the same requirements.

The next object to construct is a whole state carrying the actual kernel
sections and their response, together with a pair-valued operator computed
from those same data. Its admitted response must be tracked in full while
testing n=2 and n=3 under the same construction rules. Replacing that work
with an assumed injective map E→L, a cyclic-exhaustion field, or dim_C(E)=1
would introduce the missing dimension restriction rather than derive it.
Failure of one chosen CH³ proposal is not yet exclusion of CH³: the proof
must cover the realizations allowed by the intrinsic-generation criterion.

Checked outputs: [Lean map](lean.md),
[exact results](verification/ball-family-results.json),
[verification record](verification/README.md). No imported manuscript was edited.
