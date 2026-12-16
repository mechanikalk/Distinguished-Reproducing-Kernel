# C4–C6 from the joint DRK datum: derivation attempt

September 18, 2026. This develops consequences of **one kernel-generated
closure construction**. It introduces no new selection axioms and does not use
C7. The imported manuscripts remain unchanged.

**Current direction (September 20):** derive C5–C7 as necessary, simultaneous
consequences of the same datum. The author's proposed horizontal–phase balance
is provisional; the scalar-defect construction below is not the required route.
See [the joint response target](joint-response-requirements.md).

**Follow-up:** [the construction audit](datum-construction-audit.md) now obtains
a basis-independent counting-measure representation from positive K without
a supplied L² isometry. It also records why that is not yet the whole-state
integral and why the scalar-defect route below is a sufficient mechanism, not
an established requirement of every DRK realization.

**Result:** the analytic well-posedness requirement follows for a realized
analytic DRK action. A reproducing integral is proved conditionally on an
isometric integral representation of the kernel-generated Hilbert space.
A nonzero scalar first-order defect, together with an intrinsic response inner
product, constructs a canonical real absorber line. The full bridge from the
datum to those analytic response data is still open; C4–C6 are not yet derived
in their entirety.

## 1. What the datum already supplies

The current DRK §§2–5 require the same construction to support K, the whole
states, the action and its admissible domain. On a reproductive event,

\[
T_K(\Sigma)=(K,\Sigma'),\qquad
\Sigma,\Sigma'\in D_K\subseteq W_K.
\]

In an analytic realization, W_K is the domain where all required normalized,
transported presentations have one common limit. Consequently an admitted
input cannot have a missing required limit or two unequal presentation limits.
This is a necessary consequence of admission under the **same action**, not
an extra filter applied to a separately selected kernel.

C6's prohibition on an independently supplied projection or counterterm is
already C3 applied to response handling. The stronger assertion that this
handling has a single primitive channel needs the response derivation below.

`Analytic.lean` formalizes that implication. Its `Realizes` hypothesis explicitly
links the given partial action to the given presentation family. The family,
normalizations and presentation identifications must still come from the
construction; neither their existence nor their convergence is assumed to
follow from an arbitrary map named T_K.

## 2. C4: from K to a reproducing integral

For a positive kernel on a specified index set, its kernel sections generate
the Hilbert space H_K: the kernel fixes their Gram form, one quotients null
vectors and completes. This step supplies the norm from K. It does not choose
an independent Bergman normalization.

Let k_z be the evaluation section. If the same realization supplies a measure
space (Ω, μ) and a linear isometry J: H_K → L²(μ), then

\[
\int_\Omega \overline{(Jk_z)(x)}(Jk_w)(x)\,d\mu(x)
=\langle Jk_z,Jk_w\rangle_{L^2}
=\langle k_z,k_w\rangle_{H_K}=K(z,w).
\]

The integrand is integrable by the L² inner-product theorem. The return is K
exactly. No scalar is fitted after the calculation. Here the displayed inner
product is conjugate-linear in its first argument, matching Lean; the DRK
manuscript uses the opposite convention and reverses the section order.

Lean checks both integrability and this equality. `generated_kernel_integral`
uses mathlib's `RKHS.OfKernel K`, so the Hilbert space in that theorem is
actually constructed from K. Mathlib represents a scalar kernel through
operators on ℂ; evaluation at 1 recovers the scalar formula.

**Remaining C4 obligation:** obtain the integral presentation, measure and
whole-state action from the joint construction, and prove the required limits
and output admission. The theorem does not select the index set or geometry.
An abstract reproducing pairing alone does not identify an integral over the
admitted whole state. The newest DRK explicitly leaves the analytic form to a
realization, whereas published FPL's Integral Well-Posedness argument asserts
this integral step without constructing it.

## 3. C5–C6: construct the absorber from the defect

A concrete target is to extract, from that same closure calculation:

1. A real Hilbert space V of primitive boundary responses, with inner product
   induced by K and the construction.
2. A nonzero continuous real-linear functional r: V → ℝ giving the first-order
   scalar defect before its intrinsic absorption into produced-state content.

These are **open construction obligations**, not new premises added to the
active DRK selection predicate. In particular, scalarity, nonvanishing and
boundary localization have not been derived from proper carriage alone. The
datum also does not explicitly specify a noncompact manifold or a boundary.

Given these data, Riesz representation supplies a unique n ∈ V with

\[
r(v)=\langle n,v\rangle_K.
\]

Since r ≠ 0, n ≠ 0. Therefore

\[
L_{\mathbb R}=\mathbb R n=(\ker r)^\perp,
\qquad \dim_{\mathbb R}L_{\mathbb R}=1.
\]

This is a line in the primitive response space itself, rather than its top
exterior power. Its rank is **proved**, not supplied as a field in an absorber
structure. It is first-order if r is the actual first variation of the
closure-generated defect. Every linear isometry preserving r fixes n and
preserves the line. Thus the line is canonical relative to the supplied
metric and defect, with no basis or independently chosen channel.

For scalar defect a, define

\[
A(a)=\frac{a}{\langle n,n\rangle_K}\,n.
\]

Then A(a) ∈ L_R and r(A(a)) = a. It is the unique vector **in that line**
with that response. These statements, the orthogonal-complement identity and
the symmetry statement are checked in `ScalarResponse.lean`.

This proves the mathematical line-construction step of C5 and the canonicity
and single-channel correction step of C6 **once their source data are
obtained**. It does not yet prove that the DRK action uses A, stores its
contribution as whole-state content, or reproduces that state's admission.
Adding this correction after a failed output would not establish DRK closure.

## 4. The remaining first-variation calculation

The next concrete target is a kernel-generated intermediate defect B_K on
boundary variations for which

\[
D B_K(0)[v]=r(v)K,\qquad r\ne0.
\]

The construction must justify the response space, differentiation, real
scalarity and the K-induced metric on that space. An RKHS inner product on
kernel sections does not by itself supply a metric on arbitrary boundary
variations. A general kernel-valued defect need not lie in ℝK; even a complex
scalar defect could have two real components. These points need proof in the
actual calculation.

The intermediate defect must also be distinguished from the final exact
kernel component: differentiating the already closed identity π_K T_K = K
along admitted variations gives zero. It cannot furnish the required nonzero
r. The nonzero effect must occur in the intrinsic calculation and be retained
through its produced-state absorption.

The current sources do not supply this complete calculation. Their proof
passages move from proper state content to boundary content, and from one
produced state to one response direction. Those are the specific inferences
this construction would replace. This is an identified proof gap, not a
counterexample to the full co-determined datum or a proof of nonderivability.

## 5. Why this does not insert C7

Every v has the decomposition

\[
v=A(r(v))+u,\qquad u\in\ker r.
\]

The scalar defect detects the first term. It does not prohibit the second.
Lean checks this remainder identity. Accordingly, a canonical line and an
exact single-channel scalar correction do not establish that all admitted
first-order responses lie in the line. That exhaustion remains C7, currently
an explicit active assumption. No directions are discarded by this argument.

This also leaves the real-vertical-to-complex-horizontal bridge in the
dimension-selection theorem untouched.

## Verification and source correspondence

- DRK §§2–3: joint generation, technical domain and admission.
- DRK §5: stable analytic value, presentation obstruction and necessary
  analytic conditions.
- DRK §6: positive kernel representation is conditional.
- Published FPL companion §3: Integral Well-Posedness, Boundary Response,
  Primitive Absorber Line, No External Multiplicity; §4: C4–C7.
- [Analytic.lean](../../Drk/Papers/DistinguishedReproducingKernel/Analytic.lean):
  nine analytic and integral theorems.
- [ScalarResponse.lean](../../Drk/Papers/NoFreeParameters/ScalarResponse.lean):
  twelve response theorems.
- [DerivationChecks.lean](../../checks/DerivationChecks.lean): unequal convergent
  presentations, the scalar-line correction, zero-defect degeneracy, and a
  nonzero direction invisible to a scalar response; 21 axiom reports.

The response examples are checks of the conditional mathematics, not claimed
DRK realizations. Run `make check` for the build, theorem-dependency audit,
source hashes and existing exact candidate calculations.
