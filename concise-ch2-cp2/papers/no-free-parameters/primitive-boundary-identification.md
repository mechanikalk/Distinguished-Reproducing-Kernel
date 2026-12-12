# Primitive boundary response and full-input isotropy

October 9, 2026. This follows the original-paper boundary-line audit. It adds
a geometric identification for the implemented reproductive construction and
a real transport interface, without modifying `ClosureProposal`, admission,
the maintained kernel, or the published manuscript.

## The field-neutral object

For a geometric horizontal distribution \(\mathcal H\) on a boundary, the
Levi bracket at \(q\) is the real alternating map

\[
\beta_q:\Lambda^2\mathcal H_q\longrightarrow
T_q\partial/\mathcal H_q,\qquad
\beta_q(x,y)=[X,Y]_q\bmod\mathcal H_q.
\]

The primitive second layer to test is
\(V_q^{\rm prim}=\operatorname{span}_{\mathbb R}\operatorname{im}\beta_q\).
It is not automatically the entire tangent space, the space of all state
variations, or the full Lie-algebra center. An abelian bracket has zero
generated second layer even when its center is nonzero.

`Drk.DRK.PrimitiveBoundaryLayer` formalizes this real span and its transport.
For calculated real linear equivalences \(U\) and \(\rho\), the identity
\(\beta_{g\Sigma}(Ux,Uy)=\rho\beta_\Sigma(x,y)\) transports the span. If
\(g\Sigma=\Sigma\), restriction of \(\rho\) supplies a linear equivalence
of the same primitive layer. The bracket and its transport remain geometric
suppliers; the definition does not assume a line, select a field, or assert
that every DRK realization already supplies such a boundary.

Separately, `Drk.DRK.ResponseIsotropy` starts from the same actual successor
and all admitted real curves through the complete input. For a specified
output readout \(b\), its response set consists of
\[
\left.\frac{d}{dt}\right|_0 b\bigl(P.\mathrm{successor}(\gamma(t))\bigr).
\]
Calculated admission transport and readout covariance transport this entire
set and its real span. No spatial derivative is interchanged with a
presentation limit. A full-input stabilizer preserves the response span;
it need not fix every response vector. This theorem is over real normed
charts. It does not silently give the opaque whole-state type a normed-space
structure or identify the full response span with the primitive layer.

## Identification in the same implemented successor

Let \(\Sigma\) be any admitted state of `gluedProposal`, with entering unit
anchor \(u\), carried determinant phase \(\delta\), and the existing
companion \(\mu_\delta(u)\). The actual produced anchor and actual derivative
along the admitted input-phase curve are
\[
q=-\mu_\delta(u),\qquad
r=-i\mu_\delta(u)=iq.
\]
The parameter here is an input variation, not an identification with time or
a step along the discrete orbit.

The maintained pairing uses the convention
\(\operatorname{overlap}(v,q)=\sum_j v_j\overline{q_j}\).
Its real contact coordinate is
\(\alpha_q(v)=\operatorname{Im}\operatorname{overlap}(v,q)\).
Lean checks
\[
\alpha_q(r)=1,\qquad
\operatorname{Re}\operatorname{overlap}(r,q)=0.
\]
Thus the response is horizontal relative to the entering anchor, but
vertical relative to the produced anchor. On the real sphere tangent,
\(v-\alpha_q(v)iq\) is complex-horizontal. This identifies the contact
quotient with the vertical real line in this complex sphere model.

The coordinate is detected by the same signed degree-three kernels. With
the interior probe \(p=r/2\), Lean checks
\[
\sum_j|p_j|^2=\tfrac14,\qquad
\operatorname{Im}\left.\frac{d}{dt}\right|_0 K_\pm(p,tq)=\tfrac32.
\]
Both arguments are interior for sufficiently small \(t\). No singular
boundary-diagonal evaluation or changed kernel normalization is used.

## The bracket is calculated, not stipulated

`BoundaryLeviLayer` defines the ambient horizontal extensions
\(X_x(z)=x-\operatorname{overlap}(x,z)z\). They are horizontal on the unit
sphere. It differentiates these fields along their actual values and defines
the bracket with convention
\([X_x,X_y]=D X_y[X_x]-D X_x[X_y]\). For horizontal \(x,y\), the result is
\[
[X_x,X_y](q)=-2\operatorname{Im}\operatorname{overlap}(y,x)\,iq.
\]
This is a coordinate calculation using actual directional derivatives;
independence of extensions in a general manifold quotient is not separately
formalized here.

The entering anchor is a unit horizontal vector at the produced point.
It therefore supplies the witness without a new nondegeneracy premise:
\[
[X_u,X_{iu}](q)=-2iq=-2r.
\]
Every horizontal bracket lies in \(\mathbb R iq\), and this particular
bracket spans it. `ProducedBoundaryResponse.actual_line_eq_levi_layer`
therefore proves
\[
\boxed{\operatorname{span}_{\mathbb R}\{r\}
       =\operatorname{span}_{\mathbb R}\{[X_x,X_y](q):x,y\perp_{\mathbb C}q\}.}
\]
The same theorem is connected to every admitted event in the recursive
history. The zero-horizontal edge case is kept separate: in complex
dimension one the calculated bracket layer can vanish although the vertical
coordinate line is nonzero.

For the noncompact branch, the unit sphere is the ball's boundary. For the
compact branch it is the sphere of unit tangent directions in the carried
coordinates; it is not an ideal boundary of \(\mathbb{CP}^2\). The calculation
does not identify a global compact/noncompact boundary gluing.

## The actual full-input action

The existing transport uses one unitary \(U\) on every field:

\[
K_\Sigma(z,w)\mapsto K_\Sigma(U^\dagger z,U^\dagger w),\quad
\delta\mapsto\det(U)\delta,\quad u\mapsto Uu,\quad
f_j\mapsto f_j\circ U^\dagger.
\]

The new primitive-layer identification inherits this calculated covariance.
`ActualInputIsotropy.transportState_fixed_iff` additionally proves, for the
implemented two-dimensional unitary action and any valid carried frame,
\[
U\Sigma=\Sigma\quad\Longleftrightarrow\quad U=I.
\]
The anchor and nonzero determinant phase already determine the whole frame,
so this result holds with arbitrary retained indexed content and throughout
the admitted history. Its induced action on the primitive layer is the
identity. This classifies the implemented unitary action, not all possible
antiunitary or abstract automorphisms.

## What this does and does not supply

The concrete phase-response line is now identified with its calculated
Levi-generated layer. Its full-input transport and unitary stabilizer come
from the same reproductive action, with no covariance axiom added.

The later supplier audit connects this actual geometric carrier directly to
the literal marker jet. `ActualPrimitiveCarrierIdentification` defines it by
boundary tangency and metric orthogonality to the jet nullspace, then proves
that it equals the calculated primitive line and Levi layer. Its presentation
readout and recursive-history identification are also derived.
`ActualHorizontalResponse` separately identifies the horizontal nullspace
with the entering complex line and calculates its C7 return using the actual
relative phase comparison.

The quaternionic and octonionic constructions also have their own geometric
suppliers. `QuaternionicRelativeConstruction.actual_horizontal_at_seed`
identifies the actual horizontal carrier, and `actual_primitive_zero` computes
the actual relative primitive contraction on its full real basis.
`OctonionicRelativePrimitive` computes its own derivative-defined primitive,
while `OctonionicLeftReturnConstruction` derives bracket preservation directly
from the literal kernel return and excludes its specified action. These
identifications do not require treating H/O as limits of the complex model.

In particular, the large rotation groups of reference three- and
seven-dimensional vertical models cannot be substituted for the trivial
full-input stabilizer calculated above. To activate the original field test,
one must derive the field-neutral primitive readout and its relevant symmetry
action, or prove that the readout descends to less structured boundary data
with the required isotropy. The concrete equality of response lines for
states sharing the produced anchor is a checked complex-model descent, not
that field-neutral theorem. The actual complex horizontal C7 connection is
proved by the later modules above. Coverage of additional candidate families
and the stronger field-neutral descent needed for the original isotropy route
remain separate from these already calculated carrier identifications.

## Full-rule necessity attempt: the scalar first variation

The next calculation starts with the full specification rather than an
independently chosen return matrix. Let R(s,y) specify its output and let
sigma(z) be a chart of complete inputs. Calculated presentation transport and
limit uniqueness identify the same actual outputs F(z) through

\[
F(\rho_g z)=gF(z).
\]

This is not inferred from determinism alone. At z=0, an equivariant linear
chart also implies that g fixes the complete input sigma(0). That consequence
is explicit; such a chart cannot be assigned to an input with a smaller
stabilizer merely by changing its notation.

For a scalar readout phi of those outputs, a calculated affine transport law
phi(gy)=a_g phi(y)+b_g gives, after differentiating the identified output
function rather than its approximating sequence,

\[
r\rho_g=a_g r,\qquad r=D(\phi\circ F)_0.
\]

Suppose the same actual curve has a calculated nonzero scalar derivative c.
The chain rule gives r(v)=c, so r is nonzero. In a real Hilbert response chart
with metric-preserving input actions rho_g, its Riesz normal n is nonzero and

\[
\rho_g n=a_g^{-1}n.
\]

Consequently R n is an invariant real line of rank one, even when the scalar
transport reverses orientation. The line and rank are derived; neither is an
input. `ScalarReadoutNaturality` implements this calculation, and
`PrimitiveLineFromPresentations` connects it to the same `Analytic.Realizes`
output and the allowed-presentation transport. The affine law, primitive
chart identification, and nonzero actual scalar witness are still
construction calculations, not new clauses of the datum.

The distinction between an input normal and a produced response is also
essential. If G is the actual decoded output with derivative T, and phi is
the linear output probe ell, then r=ell composed with T. The candidate
produced vector is T n, not n. It cannot vanish when r is nonzero, because
ell(T n)=inner(n,n). Its line inherits symmetry only from the calculated
intertwining of that same output derivative. A line in an arbitrary parameter
space cannot silently be substituted for a line in the produced primitive
carrier.

`output_line_of_reproductive_scalar_curve` connects this produced-line
construction to an admitted chart of the same reproductive branch. Its
output is derived as `(P.kernel, P.successor(chart z))`, using the branch's
exact return and renewed admission rather than a freely chosen function F.
The result applies at any event admitting the specified chart. It concerns
the derivative of the decoded outputs; no unprovided differentiable structure
on the opaque whole-state type is inferred. A separate identification is
needed to call its input curve an `AdmittedVariation` in a particular normed
whole-state model.

### What the full rule currently supplies, and the remaining calculation

The existing recursive theorems calculate the following at every admitted
event, not just at an isolated return:

1. Every fixed readout of the returned K is locally constant along an
   admitted family (`RecursiveReadout`). Its derivative is zero.
2. The actual pair-response is (0,w), with w retained in the produced state
   and admitted as a next-input variation (`ProducedResponse`). This does not
   assign a rank to its primitive boundary component.
3. The complex implementation provides a specific nonzero scalar contact
   response, calculated above. Its conversion q to iq already uses that
   implementation's complex geometry.

The source argument at FPL's Primitive Absorber Line passes from one produced
state and no external bookkeeping to a first-order line. The latest DRK
source explicitly permits response, residue and other content in that state
(DRK Section 2). Neither passage calculates a field-neutral nonzero scalar
first variation on the primitive second layer. A regular boundary defining
function does give a nonzero conormal, but that covector vanishes on boundary
tangents; it is not the desired primitive tangential covector. Similarly, a
chosen probe detecting some nonzero vector response need not be invariant
under the input symmetries.

`BoundaryScalarObstruction` now tests the scalar route on the actual H/O
reference symmetry representations. For either family, if a differentiable
scalar f on its vertical coordinates satisfies f(rho_g z)=f(z), then

\[
Df(0)=0.
\]

Derivative invariance is calculated by the chain rule, and finite coordinate
pairings identify the coefficient vector without placing a Euclidean
inner-product instance on a sup-normed function space. No rank or nonzero
line is assumed. Invariant norm-square examples confirm that zero first
variation does not mean that the scalar function, much less the whole state,
is constant.

The outstanding necessity target is therefore a concrete one: calculate a
boundary-intrinsic scalar readout of the same reproductive event whose
primitive first variation is nonzero, with the required transport. The
derivative of the final returned kernel, a boundary conormal, or an external
directional probe cannot replace that calculation. The present work does not
prove that the full datum cannot imply it, and supplies no full-datum
counterexample. It does not yet derive the invariant primitive line
unconditionally.

## Earlier identification verification

`DRK_LEAN_CHECK_JOBS=4 make check` passed. The five new modules contribute 48
theorems, 14 definitions, 18 examples, and 52 axiom-dependency reports. The full
audit revalidated 1,603 reports across 141 check files using only `propext`,
`Classical.choice`, and `Quot.sound`. Seven affected checks compiled and 134
were reused incrementally; all cached reports were audited again. Existing
diagnostics, 76 imported-source checks, and all three publication checksums
also passed. See the [verification record](../../checks/primitive-boundary-identification-verification.json)
and [complete log](../../checks/primitive-boundary-identification-make-check.log).

## Scalar-variation derivation verification

The subsequent `DRK_LEAN_CHECK_JOBS=4 make check` passed with 148 check files
and 1,681 dependency reports, using only `propext`, `Classical.choice`, and
`Quot.sound`. The three scalar-variation modules add 27 theorems, four
definitions, 11 examples, and 27 dependency reports. Five affected checks
compiled and 143 were reused; every report was audited. The check phase took
107.0 seconds. All 312 snapshotted source/check/configuration files remained
unchanged throughout verification. Imported-source checks, publication
checksums, and existing diagnostic scripts also passed.

See the [verification record](../../checks/primitive-line-derivation-verification.json)
and [full log](../../checks/primitive-line-derivation-make-check.log). This
validates the conditional scalar-to-produced-line derivation and the H/O
first-variation obstruction, not the outstanding full-rule necessity claim.

## Actual produced-section scalar calculation

The next attempt calculates the scalar on the implemented successor itself,
rather than passing a nonzero scalar derivative to a general theorem. For an
admitted state s, write q_s for its actual produced unit anchor and s_t for its
admitted determinant-phase variation. The constructed action gives

\[
q_{s_t}=e^{it}q_s.
\]

Use the canonical input marker k_(u/2), where u is the entering anchor. The
same shared return that transports every other content component produces
k_(q_s/2). This is not an independently chosen transport. Its scalar readout is

\[
\Phi_s(t)=\operatorname{Im}k_{q_{s_t}/2}(q_s/2)
          =\operatorname{Im}K_\varepsilon(q_s/2,q_{s_t}/2).
\]

The probe stays fixed at the base event while the actual produced section
varies. Both evaluation labels have squared norm 1/4, so the noncompact
calculation stays inside the ball. With the repository's first-slot-linear
overlap, its value before taking imaginary part is exactly

\[
K_+(q_s/2,q_{s_t}/2)=(1+e^{-it}/4)^3,\qquad
K_-(q_s/2,q_{s_t}/2)=(1-e^{-it}/4)^{-3}.
\]

Consequently

\[
\Phi_s'(0)=
\begin{cases}
-75/64 & \text{compact},\\
-64/27 & \text{noncompact}.
\end{cases}
\]

No nonzero-response hypothesis occurs in this candidate calculation: admission
supplies the unit frame, the actual phase curve supplies the successor, and
the section formula supplies the derivative. The positive base kernel values
are 125/64 and 64/27, respectively. Dividing the scalar observable by that base
value gives derivatives -3/5 and -1. This operation does not rescale K, its
sections, or its measure.

More generally, for any differentiable curve x(t) through the same unit q
with velocity v, the kernel calculation gives

\[
\left.\frac{d}{dt}\operatorname{Im}K_\varepsilon(q/2,x(t)/2)\right|_0
   =c_\varepsilon\,\operatorname{contact}_q(v),
\qquad
c_+=-75/64,\quad c_-=-64/27.
\]

Thus the scalar first variation is a calculated nonzero multiple of the
existing contact covector. The actual successor velocity has contact value
one; its real line is the same calculated Levi layer already identified by
`ProducedBoundaryResponse`. This identifies the covector on arbitrary curve
velocities, not merely its value on a single chosen test direction.

The radius 1/2 is an interior witness probe, not a parameter in the reproductive
operator. The same chain-rule calculation at radius 0<r<1 gives multipliers
\(-3r^2(1+r^2)^2\) and \(-3r^2/(1-r^2)^4\). Both are nonzero and hence select
the same contact line. The new Lean module verifies the half-radius version;
the radius-general formula here records the elementary analytic calculation.

`ActualBoundaryMarker` makes the marker literal indexed content even when
the original index type was empty. It changes Index to Option Index, keeps
all old content under `some`, and stores the canonical marker under `none`.
Kernel, phase and direction are unchanged. Enrichment commutes with the same
successor, all its iterates, the admitted phase curve and complete-state
spatial transport. It is a canonically enriched test state, not a claim that
every original state already stored the marker.

Full unitary transport acts on every input field and on both evaluation
labels. The exact kernel identity then gives

\[
\Phi_{Us}(t)=\Phi_s(t).
\]

Thus the scalar transport factor is calculated to be one for this construction.
Renewed admission supplies the same nonzero calculation at every recursive
event. These are actual section-value derivatives along admitted input
variations, unlike the earlier radial kernel-jet probe.

If the probe instead co-moves with the varied marker, the diagonal evaluation
stays positive real and its imaginary part is identically zero. The nonzero
calculation concerns the actual produced section at the fixed base-event
probe; it does not claim drift of the exactly maintained kernel.

### What this supplies, and why H/O exclusion does not yet follow

The calculation supplies the readout, its nonzero first variation, and its
complete-state transport **for the implemented complex candidate**. Its
imaginary-part functional and the phase curve already use the complex
structure of that candidate. Importing them into an arbitrary H/O boundary
would select an imaginary direction before proving that the datum selects it.

The geometric line of this response descends to the produced complex boundary
point as R(iq), as already proved in `ProducedBoundaryResponse`. The new scalar
calculation does not turn that complex-specific descent into a field-neutral
theorem. Covariance while the carried state and probe move is also not
fixed-input invariance under all bare boundary rotations.

The source search found a genuine integral-derived contact calculation in
`working-sources/2026-09-23/section-state-candidate.tex`, equations for
the differentiated coherent metric and the pointed phase. It gives
\(\langle de_z,e_z\rangle=-iA\) and \(A^{(o)}=-dE_o\circ J\), within its
explicitly complex candidate. Neither that calculation nor the original
Primitive Absorber Line argument supplies a field-neutral boundary flux with
the nonzero scalar variation required here. A real-part, trace or norm
readout can annihilate imaginary first variations; a probe built from carried
pair data can detect them but moves with those data.

The remaining universal obligation is therefore geometric identification and
descent: show that the full datum's actual primitive response admits this
scalar structure independently of a prior complex-field choice or a carried
mark that reduces isotropy. This attempt does not establish that the full
datum cannot imply it, and provides no full-datum counterexample. It does not
yet activate unconditional quaternionic or octonionic exclusion.

Validation: full `DRK_LEAN_CHECK_JOBS=4 make check` passed with 150 registered
check files and 1,714 standard-axiom dependency reports (4 compiled, 146
cached). These two modules add 33 theorems, 11 examples, and 33 reports. Source
hashes for all 316 audited source/check files remained unchanged during the
run; publication checksums and all existing diagnostics passed. An independent
read-only review checked the derivative signs, general contact differential,
indexed-content enrichment and full-input covariance scope. See the
[verification record](../../checks/actual-boundary-scalar-verification.json)
and [full audit log](../../checks/actual-boundary-scalar-make-check.log).

## Real metric reconstruction before scalar-field selection

The next calculation removes `Complex.im` from the construction of a scalar
readout. It does **not** yet derive an invariant primitive scalar from the
full datum. The distinction is now expressed by an exact equivalence rather
than an independently supplied scalar-invariance condition.

On a real inner-product response space, an actual curve velocity v defines
the continuous linear functional

\[
\ell_v(w)=g(v,w),\qquad
\left.\frac{d}{dt}\ell_v(f(t)-f(0))\right|_0
=g(v,v)=\|v\|^2,
\quad f'(0)=v.
\]

`RealGeneratedScalarReadout` constructs this functional, differentiates the
actual curve, and identifies its Riesz normal with v. No complex structure,
Euler quadratic, scalar response, or rank-one premise occurs in this basic
calculation. For an isometry U, it proves

\[
\ell_{Uv}(Uw)=\ell_v(w),\qquad
\bigl(\ell_v\circ U=\ell_v\bigr)\iff Uv=v.
\]

The generator specialization v=Qu also works over the reals. A nonzero scalar
square Q²=κI and a nonzero u imply Qu≠0; the real exponential orbit supplies
its derivative. This is conditional on the displayed generator identity,
not a derivation of that identity or of its primitive interpretation from
the full reproductive rule.

### Connection to the same nonlinear successor and recursive history

`RealReproductiveScalar` reads T_s directly as the derivative of the actual
produced-state map \(S_K=\texttt{P.successor}\) and defines

\[
\ell_{s,v}(w)=g(T_sv,w),\qquad
\Phi_{s,v}(t)=\ell_{s,v}\bigl(S_K(\gamma(t))-S_K(s)\bigr).
\]

For an admitted input curve γ with γ(0)=s and γ'(0)=v, differentiability and
the maintained **actual chart** distance identity give

\[
\Phi'_{s,v}(0)=\|T_sv\|^2=\|v\|^2>0\quad(v\ne0).
\]

Thus a nonzero produced response and a nonzero scalar response are derived
from the same metric update; neither is an extra premise. The nonzero admitted
input variation and the displayed metric/differentiability hypotheses remain
explicit. Kernel-metric preservation is not silently promoted to distance
preservation of every possible whole-state chart. The recursive theorem uses
the actual derivative composition along the same history and proves the same
coefficient \(\|v\|^2\) at every renewed event.

Calculated successor covariance gives
\(\Phi_{Us,Uv}(U\gamma)=\Phi_{s,v}(\gamma)\). At a fixed input s, the
new theorem `readout_invariant_iff_variation_fixed` proves the sharper fact

\[
\ell_{s,v}\circ U=\ell_{s,v}\quad\Longleftrightarrow\quad Uv=v.
\]

Consequently this produces a covariant family of scalar readouts indexed by
admitted variations. It does not select one variation fixed by all bare
boundary rotations. For a primitive-layer interpretation, its restriction
must additionally be nonzero on that layer; for a quotient interpretation,
it must annihilate the already defined horizontal distribution.
An unoriented line needs preservation of the span of v, rather than fixedness
of v itself. The existing affine scalar transport lemmas allow this weaker
condition, including reversal of orientation; that invariant span still has
to be derived for the same primitive response.

### Checking the proposed Euler-generator substitution on the actual model

`ActualGeneratorSector` checks this identification against the existing
successor, not an independently chosen operator. Write u for the input anchor,
Q for its actual shared return and q=Qu for its produced anchor. Then

\[
Qq=-u,\qquad u\text{ is horizontal at }q,
\qquad v_{\rm phase}=iq.
\]

The real readout paired with Qu=q is radial and vanishes on every sphere
tangent at q. The readout paired with Qq=-u is horizontal and also vanishes
on the actual nonzero phase response iq. Both zero identities are proved.
Thus nonzero Euler action cannot replace the phase-response calculation merely
by changing `Complex.im` to a real inner product: it detects a different sector
of this same construction.

The scalar-field-independent metric construction is now available. The
remaining full-rule obligation is to calculate an intrinsically selected
admitted response in the actual primitive layer and prove its fixedness, or
prove that its readout descends to the preserved boundary data. The real
metric argument alone does not supply either identification. The original
Primitive Absorber Line argument supplies no scalar boundary integrand or
derivative formula to discharge them, and the complex contact calculation
cannot be used before its complex structure has been derived. Quaternionic
and octonionic exclusion remains conditional; no impossibility theorem about
the full datum is claimed.

Validation: full `DRK_LEAN_CHECK_JOBS=4 make check` passed with 153 registered
check files and 1,747 standard-axiom dependency reports (4 compiled, 149
cached). The three modules add 33 theorems, 12 examples, and 33 reports; all
322 audited source/check files remained unchanged during the run. Independent
review checked the real metric construction, its exact invariance condition,
and the same-construction generator distinction. See the
[verification record](../../checks/real-scalar-structure-verification.json)
and [full audit log](../../checks/real-scalar-structure-make-check.log).

## Primitive contraction and boundary descent

The next calculation distinguishes the actual relative phase generator from
the one-step quarter return. For an admitted state with entering anchor u and
produced anchor q, compare the matrices regenerated by its actual successors:

\[
C_s(t)=Q_{S_K(s_t)}Q_{S_K(s)}^*,\qquad
s_t=\operatorname{phaseCurve}(s,t).
\]

`ActualRelativePhaseGenerator` uses the existing regeneration identity for
both factors. Its action is calculated, with arbitrary indexed content retained:

\[
C_s(t)u=e^{-it}u,\qquad C_s(t)q=e^{it}q.
\]

Thus its actual directional derivative G satisfies Gu=-iu and Gq=iq. This
does not replace the quarter return Q, identify the variation parameter with
discrete time, or change the maintained kernel. At q the entering directions
u and iu form the real horizontal frame. Contract the actual relative
velocity with the already calculated Levi bracket:

\[
z_s=\beta_q(u,Gu)+\beta_q(iu,G(iu))=4iq\ne0.
\]

`ActualPrimitiveContraction` identifies this with four times the actual
produced-anchor response. Its real span is the bracket-generated primitive
layer. In particular, the response is primitive, not merely a nonzero vector
somewhere in the whole-state tangent. Its real metric readout satisfies

\[
g(z_s,v)=4\alpha_q(v),\qquad
\alpha_q(v)=\operatorname{Im}\langle v,q\rangle.
\]

Here the sphere is the noncompact ball's boundary for CH2 and the unit
tangent-direction sphere for CP2; no ideal boundary of CP2 is asserted.

On sphere tangents this readout vanishes exactly on the horizontal
distribution, and it evaluates to four on the actual phase variation iq.
For a differentiable label curve through q, the literal half-anchor section
probe has scalar derivative

\[
\left.\frac{d}{dt}\operatorname{Im}
 K_\pm(q/2,q(t)/2)\right|_{0}
 =\frac{c_\pm}{4}\,g(z_s,q'(0)),\qquad
c_-=-\frac{64}{27},\quad c_+=-\frac{75}{64}.
\]

The vector and covector depend only on q within this complex geometry.
States with different incoming frames or extra content but the same q have
the same readout. Every complex unitary fixing q therefore fixes z_s and
preserves its real line, even when that unitary moves the complete input.
This is an explicit boundary-descent calculation, stronger than the previous
complete-input fixedness endpoint. It is still a calculation in the existing
complex candidate; its phase curve uses the carried complex determinant.

### A real algebraic test before choosing the field

`PrimitiveGeneratorContraction` provides a separate field-neutral construction.
For a real horizontal bracket beta and a represented real generator G, set

\[
z_G=\sum_j\beta(e_j,Ge_j).
\]

The vector belongs to the established primitive bracket span. It is
independent of the orthonormal coordinate basis. Orthogonal horizontal
transport A, vertical transport B, bracket covariance and actual generator
intertwining give \(z_{AGA^{-1}}=Bz_G\). Thus a generator fixed by the full
input symmetries gives a fixed primitive vector. Nonvanishing is a separate
calculation. With \(C_\ell(i,j)=\ell(\beta(e_i,e_j))\), the exact test is

\[
\ell(z_G)=\operatorname{tr}(C_\ell G).
\]

For the bracket's own metric operator \(J_\ell=C_\ell^T\), this is
\(\sum_{i,j}C_\ell(i,j)^2\), strictly positive when that operator is nonzero.
No claim identifies an arbitrary reproductive generator with \(J_\ell\),
and the covector ell is not silently selected by this algebraic construction.

`QuaternionicGeneratorContraction` calculates the test in the existing real
quaternionic boundary bracket \(\beta(x,y)=\operatorname{Im}(\bar x y)\).
On the real orthonormal basis 1,i,j,k, left multiplication by any quaternion
has zero contraction, while right multiplication by b has contraction
\(4\operatorname{Im}b\). For unit imaginary i, both actions preserve the
same metric and square to minus the identity. This diagnoses why a nonzero
quadratic alone cannot supply the primitive nonzero witness. These actions
are reduced algebraic tests, not full DRK realizations or counterexamples.

The remaining field-selection obligation is narrower but still open:
identify the field-neutral generator produced by the full reproductive rule,
calculate its nonzero bracket contraction, and establish its fixedness or
boundary descent under the required full-input transports. The actual
complex calculation above cannot supply these H/O obligations by itself.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 157 registered
check files and 1,810 standard-axiom dependency reports (5 compiled, 152
cached). The four modules add 63 theorems, 21 examples and 63 reports. All
330 audited source/check files remained unchanged during validation;
publication checksums and existing diagnostics passed. See the
[verification record](../../checks/primitive-contraction-verification.json)
and [audit log](../../checks/primitive-contraction-make-check.log).

## Quaternionic phase extension and scalar centralizer

Two exact algebraic routes are now checked without modifying the abstract
reproductive interface. Their suppliers remain distinct from their
obstructions.

### A phase character must extend a nontrivial weight

`QuaternionicPhaseCharacter` uses the unit quaternion group. For any
multiplicative character chi into a commutative target, conjugation acts
trivially on its value. Since j i j^{-1}=i^{-1}, this gives

\[
\chi(i)=\chi(i^{-1}),\qquad \chi(i)^2=1.
\]

Consequently no such complex-valued character can have chi(i)=I. A local
version avoids fixing that normalization: if an identity-based curve c(t)
is conjugated to its inverse and chi(c(t)) is differentiable, its derivative
at zero is zero. A supplied nonzero first variation of the same character
therefore contradicts this quaternionic extension.

Existence of a line character alone gives no exclusion: chi=1 is explicitly
proved to exist. The remaining reproductive obligation is to construct a
single complex-linear line action of the required full transport group
whose restriction agrees with the actual generated nontrivial phase, or
to supply that same character's nonzero first variation. Smoothness alone
does not identify a complex-linear character; a real plane action may also
reverse the chosen complex structure. The already constructed complex
determinant character does not supply a field-neutral extension.

### Scalar commutation and operator commutation have different domains

`QuaternionicScalarCentralizer` calculates, for a quaternion a,

\[
ai=ia\iff a_J=a_K=0\iff a\in\mathbb R[i].
\]

Thus C_H(i)=R[i] holds exactly. It is an equality of subalgebras inside H,
not an equality between H and that subalgebra. The distinction is visible
on the real carrier H itself. Write L_a(x)=ax and R_i(x)=xi. Then

\[
L_aR_i=R_iL_a\quad(a\in\mathbb H),\qquad
R_i^2=-I,\qquad |R_i x|^2=|x|^2.
\]

The same R_i has the earlier nonzero primitive contraction, but it is not
L_a for any scalar a. Its real generated orbit R[R_i]1 also misses j.
These checked reduced tests locate the missing same-algebra and exhaustion
identifications; they are not a proposed solution or counterexample to the
complete reproductive datum.

The existing `GeneratedScalarDivision.ambientComplexEquiv` gives the more
direct positive route. If Q is an element of the candidate associative
division algebra D, its nonzero negative scalar quadratic and exhaustion
E=R[Q]u with u nonzero imply D=R[Q], hence D is isomorphic to C. A separate
scalar-commutation hypothesis is unnecessary there. The current
E=span_C{u,v} result supplies neither Q in D nor this single-orbit real
exhaustion. `GeneratedScalarFlow` can alternatively derive commutation,
but only after actual same-input presentation transport is calculated;
covariance between distinct full inputs is not that identity.

No new H/O exclusion is claimed. The phase extension route is a precise
quaternionic obstruction; the division-algebra route is conditional on
the same construction's scalar and response identifications and does not
apply directly to the nonassociative octonions.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 159 registered
check files and 1,828 standard-axiom dependency reports (4 compiled, 155
cached). These two modules add 18 theorems, 7 examples and 18 reports.
All 334 audited source/check files were unchanged during validation.
Independent review found no substantive mathematical or scope issue;
publication checksums and existing diagnostics passed. See the
[verification record](../../checks/quaternionic-scalar-routes-verification.json)
and [audit log](../../checks/quaternionic-scalar-routes-make-check.log).

## Actual phase extension from produced content

The actual carried determinant phase now has a global extension over the
implemented complex unitary input transports. The extension is calculated
from consecutive-event content, rather than inferred from existence of an
abstract line character.

For any admitted state s, enrich its indexed content with the canonical
half-anchor marker, retaining every original section. Enrichment commutes
with the same successor, all iterates and complete input transport. Define

\[
d(s)=\operatorname{phaseFromProduced}\left(u_s,\tfrac12,
  (S_K(\operatorname{enrich}s)).\operatorname{content}(\mathrm{none})\right).
\]

`ProducedPhaseCharacter.decodedPhase_eq` applies the established spatial
decoder to this literal produced section and obtains d(s)=delta(s), with
d(s) nonzero. It is a cross-event readout, not extraction from one output
section without its entering anchor. For every unitary U, the calculated
transport of the complete state gives

\[
d(U\cdot s)=\det(U)d(s),\qquad
\chi_s(U):=\frac{d(U\cdot s)}{d(s)}=\det U.
\]

Thus the readout ratio is independent of s, multiplicative in U, and uniquely
determined by the produced content. `ActualPhaseCharacter.character` packages
this map as a monoid homomorphism from U(2) to C. Its values are nonzero since
the source is a group. The same decoded transport law persists at every
event. `realized_decoded_phase_transport` connects it to any proposal realizing
the same generated section presentations, without imposing a new axiom or
identifying arbitrary presentation families.

The embedded input circle A(zeta)=diag(1,zeta) fixes the coordinate anchor
and every indexed axial section. For those complete axial packets,
A(exp(it)) acts exactly as the already admitted phaseCurve, and

\[
\chi(A(e^{it}))=e^{it},\qquad
\frac{d}{dt}\chi(A(e^{it}))\bigg|_0=i\ne0.
\]

For arbitrary carried content the existing phaseCurve retains that content,
while a full unitary input transport generally rotates it; the two complete
state curves are not identified there. Nevertheless the decoded phase is
calculated on either curve, and along the existing phaseCurve it satisfies
d(s_t)=exp(it)d(s), with nonzero derivative i d(s).

### The extension domain matters

The regenerated relative comparison C_s(t) is a different matrix. In its
entering/produced frame (u,q), its calculated action is

\[
C_s(t)u=e^{-it}u,\qquad C_s(t)q=e^{it}q,\qquad \det C_s(t)=1.
\]

Its output eigenline has the same scalar weight as the input character
evaluated on A(exp(it)), but the two group elements are not identified.
In particular,

\[
\det\operatorname{diag}(1,\zeta)=\zeta,\qquad
\det\operatorname{diag}(\bar\zeta,\zeta)=1.
\]

The second circle is the standard determinant-one circle occurring in the
complex matrix representation of the unit quaternions. Restriction of det
to that determinant-one group is trivial. The earlier quaternionic
character obstruction does not apply to the first circle by silently
replacing it with the second. Likewise, extending the relative-return
eigenline weight to all transports would require them to preserve the same
line; the implemented group moves that line. A failure of such extension
already occurs inside the complex candidate and is not a quaternionic
exclusion.

This completes extension of the actual carried phase to the implemented
complex input group and its produced-content/presentation identification.
Field selection still requires deriving which transports must preserve the
same intrinsically generated scalar structure before a scalar field has
been selected. The broader projective section multiplier is instead a
base-dependent cocycle (`ProjectiveKernelTransport.denominator_mul`); a
global character is not substituted for that cocycle.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 161 registered
check files and 1,855 standard-axiom dependency reports (4 compiled, 157
cached). The two modules add 27 theorems, 9 examples and 27 reports. All
338 audited source/check files remained unchanged during validation.
Independent review found no substantive mathematical or scope issues;
publication checksums and existing diagnostics passed. See the
[verification record](../../checks/actual-phase-extension-verification.json)
and [audit log](../../checks/actual-phase-extension-make-check.log).

## Quaternionic restriction of the same produced weight

Status: `proved-conditional` for extension of the same decoder; `open` for
necessity of that decoder and its scalar-line transport in a quaternionic
realization of the full reproductive rule.

The actual input circle does have a quaternionic geometric embedding. The
earlier distinction between diag(1,zeta) and diag(conj(zeta),zeta) must not be
read as denying this embedding. `QuaternionicPhaseEmbedding` calculates

\[
A_q(x_0,x_1)=(x_0,qx_1),\qquad q\in\operatorname{Sp}(1).
\]

This action fixes (1,0), has the group composition and inverse laws, and
preserves the full quaternion-valued Hermitian pairing, without taking its
real part. For q in the chosen complex unit circle it restricts exactly to
the implemented complex input transport diag(1,zeta). The same quaternionic
j conjugates its quarter phase i to its inverse. It also moves (0,1) outside
the chosen complex slice. These statements concern the carrier action;
they do not identify kernels, measures, full packets or produced sections
between the complex and quaternionic constructions.

### Why an extension cannot choose a different weight

Let d_C(s) be the existing nonzero produced-content decoder. Its calculated
circle law is d_C(A_zeta s)=zeta d_C(s). Suppose a proposed extension has
full-input embedding iota, scalar decoder d_H, and compatible transport on
one admitted packet's circle orbit:

\[
A^H_\zeta\iota(s)=\iota(A^C_\zeta s),\qquad
d_H(\iota(t))=d_C(t).
\]

The readout agreement is required for the relevant admitted source packets;
it is not inferred from an embedding of their underlying coordinate vectors.
The calculation then gives

\[
\frac{d_H(A^H_\zeta\iota(s))}{d_H(\iota(s))}
 =\frac{d_C(A^C_\zeta s)}{d_C(s)}=\zeta.
\]

`QuaternionicProducedPhaseConnection.ratio_on_actual_circle` proves this
identity using the literal existing produced-section reconstruction and its
nonvanishing. `character_extends_actual_weight` concludes that any character
describing this same scalar transport has chi(i)=i. The weight is therefore
a conclusion of readout and action compatibility, not an independently
postulated character value. `no_character_for_same_decoder` combines it with
quaternionic conjugation to obtain a contradiction. Continuity and a
derivative are not needed for this finite quarter-phase obstruction.

### The character obligation is separate

`ProducedScalarCocycle` calculates the transport ratio before assuming a
character:

\[
c(g,s)=d(g s)/d(s),\qquad
c(gh,s)=c(g,h s)c(h,s).
\]

It becomes a character when this ratio is independent of the complete
input. The same-weight restriction follows from intertwining full inputs
and agreeing on their readouts. The module also connects a nonzero
derivative to the inversion-conjugacy obstruction, but only after state
independence is supplied. The actual complex construction calculates that
independence via c(U,s)=det U. This calculation has not been extended to
quaternionic transports. The new endpoint
`same_decoder_forces_state_dependent_ratio` states the exact alternative:
a nonvanishing scalar decoder with the specified circle agreement cannot
have state-independent ratios on the full unit-quaternion action.

### Audit against the full reproductive rule

The original DRK manuscript's Joint closure proposal definition
(`papers/distinguished-reproducing-kernel/tex/main.tex:158–164`) places
representation identifications in the candidate data. Its presentation
independence rule (`:320–339`) requires equivalence of presentations of the
same complete event to be established independently of limit agreement.
It does not identify different scalar-family kernels or their decoders.

The frozen FPL Primitive Absorber Line discussion
(`papers/no-free-parameters/tex/no-free-parameters-hybrid.tex:284–310`)
expressly distinguishes a primitive first-order response from a top exterior
volume line. The actual `phaseFromProduced` decoder uses a complex
two-column determinant (`ProducedPhaseReconstruction.lean:38–46`). Existing
boundary descent retains the complex geometry. Consequently neither that
descent nor the manuscript's primitive-line argument proves that this same
determinant decoder is a field-neutral primitive readout preserved by j.

The remaining construction calculation is to identify that scalar readout
on quaternionically transported produced content and establish its action
on one common scalar line. A scalar-valued function, a state-dependent
cocycle, and a representation on a fixed complex line are different objects.
No `ClosureProposal` field, new axiom, universal H/O exclusion, or
counterexample to the complete datum is asserted by these lemmas.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 164 registered
check files and 1,884 standard-axiom dependency reports (5 compiled, 159
cached). These three modules add 29 theorems, 11 examples and 29 reports.
All 344 audited source/check files remained unchanged during validation.
Independent review found no mathematical or scope issue; publication
checksums and existing diagnostics passed. See the
[verification record](../../checks/quaternionic-weight-connection-verification.json)
and [audit log](../../checks/quaternionic-weight-connection-make-check.log).

## Transport of the same produced scalar line

Status: `proved-conditional` for the actual-decoder transport calculation and
line obstruction; `open` for deriving a preserved scalar plane from the full
field-neutral reproductive construction. The calculation now tests the
literal produced marker, rather than only comparing abstract characters.

### Actual decoder and quaternionic transport

At entering anchor e_0=(1,0), the signed determinant decoder of a produced
section f has the expression

\[
d_{\mathbb C}(f)=-\det[e_0,L_r(f)]=-(L_r(f))_1,
\]

where L_r is `directionFromSection`, with the retained marker coefficient
undone after taking the actual spatial first jets. Define its quaternion-valued
continuation by d_H(v)=-v_1. `axisReadout_phaseFromProduced` proves exact
agreement on every section decoded in the existing complex carrier.
`actual_marker_readout` applies it to the literal enriched successor marker,
retaining all original indexed content, and obtains iota(decodedPhase(s)).
Admission proves this value nonzero.

For the same quaternionic anchor action A_q=diag(1,q), the exact readout law is

\[
d_H(A_qv)=q d_H(v).
\]

This continues the actual weight-one circle without introducing a scalar
projection. However, for any nonzero complex z,

\[
q\iota(z)\in\iota(\mathbb C)
\quad\Longleftrightarrow\quad q\in\iota(\mathbb C).
\]

Thus the quaternionic j moves the **same nonzero actual decoded marker** out
of its original complex scalar line. It does not annihilate the quaternionic
readout. The projection a+b i+c j+d k -> a+b i gives zero on j iota(z), so
forcing that projection would discard the transported phase. These are exact
calculations in `QuaternionicProducedLineTransport`, not a quaternionic
kernel, integral, presentation family or successful full DRK candidate.

Conjugation must also be distinguished from left multiplication:
j iota(z) j^{-1}=iota(conjugate(z)). The conjugation action preserves this
complex slice setwise but reverses its phase; it is not the actual input's
left-multiplication action. Its central -1 acts trivially, unlike the
weight-one input circle.

### Conjugate-linear transport cannot rescue the same phase plane

`QuaternionicSemilinearObstruction` strengthens the earlier commutative
character obstruction. Suppose the same decoded real two-plane carries a
real-linear representation rho of the unit quaternions whose embedded circle
has the actual weight. Quaternionic relations require

\[
J(iz)=-iJ(z),\qquad J^2z=-z,\qquad J=\rho(j).
\]

Real linearity and the first equation force J(z)=a conjugate(z), with a=J(1).
Consequently J^2z=|a|^2z, contradicting the second equation. No continuity,
metric, complex linearity of J, or multiplicative complex character is used.

The weight is not independently asserted on every scalar. At one nonzero
actual decoded value d, the quarter and half phases give
rho(i)d=id and rho(i^2)d=-d. The representation law and the real basis {d,id}
determine rho(i)z=iz for every z. The theorem
`no_real_transport_for_actual_decoder` obtains these values from the existing
produced-section calculation, given full-input circle intertwining, agreement
of the decoded content, and a real-linear transport representation on the same
scalar plane. These remaining compatibility premises are explicit.

### What would positively supply preservation

`InvariantPhaseLineCharacter` now proves that an actually preserved complex
line under a complex-linear representation supplies its unique character;
state-independent scalar ratios need not be assumed separately. Its
`character_of_specification` endpoint obtains line invariance from the same
specification's transport, uniqueness, full-input fixedness and a covariant
produced-line readout. The readout and the full-input action still must be
calculated. A fixed representative is stronger than a fixed line and forces
a trivial character. The known phase circle changes the actual packet's phase,
so it is not already a full-input stabilizer.

The current construction therefore supplies transport of the decoded response,
but its natural quaternion-valued continuation does not preserve the original
scalar plane. To turn this into full field exclusion, the reproductive rule
must be shown to require closure of that **same** generated phase plane under
all required input transports. Uniqueness of different transported events,
kernel Gram preservation and the existence of a scalar-valued function do not
establish this closure. A moving family of lines is not a preserved single
line, and the constructed determinant decoder is not yet identified with the
paper's field-neutral primitive first-order response.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 167 registered
check files and 1,914 standard-axiom dependency reports (5 compiled, 162
cached). The three modules add 30 theorems, 10 examples and 30 reports.
All 350 audited source/check files remained unchanged during validation.
Independent review found no mathematical or scope issue; publication
checksums and existing diagnostics passed. See the
[verification record](../../checks/quaternionic-line-preservation-verification.json)
and [audit log](../../checks/quaternionic-line-preservation-make-check.log).

## Recursive preservation versus symmetry closure

Status: `proved-conditional` for the actual complex construction's recursive
return algebra and the specified quaternionic readout transport;
`open` for necessity of one invariant scalar phase plane under the full
field-neutral reproductive rule. No new interface premise is introduced.

### What the complete constructed history preserves

`RecursiveScalarPlane.returnAlgebra_orbit` and `returnPlane_orbit` use the
actual whole-state successor, renewed admission and retained indexed content:

\[
Q_{S^r s}=Q_s,\qquad
\mathbb R[Q_{S^r s}]=\mathbb R[Q_s],\qquad
\operatorname{span}_{\mathbb R}\{I,Q_{S^r s}\}
=\operatorname{span}_{\mathbb R}\{I,Q_s\}.
\]

This is exact preservation along one history. For a transported complete
input the calculated identity is instead

\[
Q_{S^r(U\cdot s)}=UQ_sU^\dagger.
\]

The difference is realized inside the same constructed proposal, without
discarding its other constraints. The admitted phase seeds with phase 1
and i are related by the full input transport U=diag(1,i). Their matrices are

\[
Q_1=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad
Q_i=\begin{pmatrix}0&-i\\-i&0\end{pmatrix}.
\]

They do not commute, so Q_i is outside the real algebra generated by Q_1.
`history_algebras_different` proves this difference persists at every pair
of recursive events. These are embedded **discrete return matrix algebras**,
not the determinant decoder's complex scalar target or the primitive or
relative phase response. Their movement does not refute preservation of that
scalar target. It shows why same-history renewal alone cannot establish
equality of embedded algebras across different transported inputs.

### Minimality depends on which transports generate the carrier

`QuaternionicGeneratedCarrier` continues the preceding actual-marker
calculation. For its same nonzero decoded value d embedded in H, let

\[
L(d)=\operatorname{span}_{\mathbb R}\{q d:q\in\operatorname{Sp}(1)\}.
\]

The module proves membership, transport invariance and minimality of L(d),
and calculates L(d)=H. More strongly, a real submodule containing d and
stable under just left multiplication by i and j is already all H: it
contains d,id,jd,kd, which form a real basis because d is invertible.
`actual_marker_orbitSpan_eq_top` applies this to the literal produced marker
after its spatial decoder, retaining all original indexed sections.

Thus, **if these quaternionic transports act on the readout**, the larger
carrier is generated by their orbit; it is not an independently appended
silent sector. This supplies no quaternionic kernel, presentation family or
admitted successor, and does not establish that the full datum admits such
a realization. Conversely it gives no derivation that the actual response
must remain in the original plane span_R{d,id}. Minimal closure under a
single phase generator and minimal closure under the full transport group
are different calculations.

### Why existing recursive exhaustion does not supply the missing equality

`ConjunctiveReturn.recursive_evaluated_response_with_c7` constructs the
absorber as the image of an admitted boundary subspace under its exact
return. Its C7 conclusion identifies that image with the admitted response;
it does not identify either space with one scalar orbit R[Q]d. The following
`recursive_primitive_absorber_identification` retains `hsingle` on the entire
evaluated boundary image. Recursing it does not discharge `hsingle`.

`C7Euler.c7_iff_generated_exhaustion` concerns a different, specifically
defined response whose absorber is the complex line generated by one vector
under the complex structure derived from Q. Substituting the evaluated
response's C7 into this theorem requires equality of those response objects.
`ActualGeneratedCarrier` supplies a two-vector span over the already complex
carrier; it does not supply that field-neutral real scalar-orbit equality.

The remaining target is therefore a calculation of the actual primitive
scalar structure showing that its phase readout closes in the same real
two-plane, or a readout descent to preserved boundary data that yields that
plane's invariance. A primitive real boundary line and a real two-dimensional
scalar phase plane are different objects; their connection must itself be
calculated. Neither is the whole state or all its extra content.
`BoundaryReadoutDescent.invariant_of_base_descent` and
`InvariantPhaseLineCharacter.character_of_specification` provide the
downstream implications once that identification is calculated. Presentation
uniqueness for the same complete event does not itself identify readouts of
different transported events. The full field-selection conclusion remains
open; these results neither exclude H/O nor furnish a full H/O counterexample.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 169 registered
check files and 1,936 standard-axiom dependency reports (4 compiled, 165
cached). The two modules add 22 theorems and 6 examples; all 354 audited
source/check/config files remained unchanged during validation. Independent
review, publication checksums and existing diagnostics passed. See the
[verification record](../../checks/recursive-scalar-carrier-verification.json)
and [audit log](../../checks/recursive-scalar-carrier-make-check.log).

## Phase-plane descent from the actual boundary jet

Status: `proved-conditional` for the implemented complex CH2/CP2 construction
and for the explicitly stated real metric/kernel transports; `open` for the
field-neutral rank-two necessity and identification of every required
candidate transport. The new result supplies actual descent, rather than
assuming a phase-plane readout invariant under boundary symmetries.

### Boundary data recovered from literal produced content

Let q be the actual produced unit anchor and f its canonical half-anchor
marker. The marker is an indexed entry of the enriched successor, with every
previous section retained. `ActualBoundaryJetDescent.actualJet` is the raw
spatial derivative

\[
J_\Sigma(v)=\left.\frac{d}{dt}
  f\!\left(\frac{q+tv}{2}\right)\right|_{t=0}.
\]

This derivative is taken after the actual section has been identified. No
derivative is interchanged with an unspecified presentation limit. The exact
calculation gives

\[
J_\Sigma(v)=C_\pm\langle v,q\rangle,
\qquad C_-=64/27,\quad C_+=75/64.
\]

The pairing is linear in its first argument. Neither kernel nor section is
rescaled. Both coefficients are nonzero, so the zero directions of the actual
jet recover precisely the horizontal distribution:

\[
\ker_{\mathbb R} J_\Sigma=H_q
=\{v:\langle v,q\rangle=0\}.
\]

`ActualBoundaryPhasePlane` defines the actual radial/phase plane using the
produced anchor and the already calculated successor phase derivative:

\[
\Pi_\Sigma=\operatorname{span}_{\mathbb R}\{q,\operatorname{responseVector}(\Sigma)\}
=\operatorname{span}_{\mathbb R}\{q,iq\}
=H_q^{\perp_{\mathbb R}}.
\]

The final equality uses the maintained real coordinate pairing. Thus equal
jet nullspaces give equal actual planes, even when the entering anchors,
phase registers and extra section content differ.
`actualPlane_descends_jet_nullspace` proves that implication;
`recursive_plane_reconstruction` proves the identification at every renewed
event of the same admitted history. The ordinary sphere normal Rq alone is
not this carrier: its second real direction is the actual phase response.

### Same plane and same scalar decoder

The exact companion formula also proves

\[
\Pi_\Sigma=\mathbb C\,\operatorname{companion}(1,u),
\]

where u is the entering anchor. Consequently any two admitted inputs with
the same u have the same plane, regardless of determinant phase and retained
content. The plane remains fixed throughout the admitted phase curve.

The new geometric readout is explicitly linked to the previous signed
determinant decoder, not merely another scalar functional. Write
delta=decodedPhase(Sigma) and D_Sigma(v)=-det[u,v]. Then on v=cq,

\[
D_\Sigma(cq)=c\,\delta,\qquad J_\Sigma(cq)=C_\pm c,
\qquad \delta J_\Sigma(v)=C_\pm D_\Sigma(v).
\]

`determinant_readout_on_plane` and
`actualJet_matches_determinant_readout` prove these identities. Both delta
and C are nonzero, and `actualJet_bijective_on_plane` proves that the spatial
readout identifies the entire actual plane with the scalar target. This
does not identify the geometric plane with the discrete matrix algebra
R[Q_Sigma], or identify a real two-plane with the primitive real Hopf line.

### Which transport obligations are now discharged

For a real metric equivalence U, transporting H_q to H_p transports its
metric normal to H_p's normal. In the actual construction this proves
phase-plane transport without assuming complex linearity or plane covariance.
Exact preservation of the bare kernel supplies the required horizontal
transport by equality of its spatial jets. Thus a real metric/kernel symmetry
fixing the produced boundary point preserves the same plane
(`actualPlane_preserved_of_kernel_boundary`).

There is also a direct whole-state theorem for the implemented unitary input
action: if U fixes the entering anchor, it preserves Pi_Sigma, even when it
changes the determinant phase and other indexed content. This follows from
calculated plane covariance and its descent to the entering anchor
(`actualPlane_invariant_of_input_anchor_fixed`). Full-input pointwise
fixedness is no longer required for this result.

These statements cover the implemented unitary transports and the explicitly
specified real-linear bare-kernel symmetries. They do not silently include
general weighted projective section transport with position-dependent
multipliers. That case needs its corresponding covariant differential and
metric calculation.

### Field-neutral consequence and remaining rank obligation

Metric preservation and preservation of a horizontal distribution naturally
preserve its whole normal carrier. This observation does not select its rank.
In the complex calculation above the carrier is radial plus one primitive
real direction. In the standard quaternionic and octonionic boundary models
it includes all three or seven vertical directions. In the quaternionic
model, identification of all three with the bracket-generated primitive
layer requires positive horizontal quaternionic dimension.

`BoundaryPhasePlaneObstruction` proves that for the radial-fixing action
id_R plus rho, preservation of R plus span_R{v} is equivalent to preservation
of span_R{v}. The previously calculated H/O primitive isotropies therefore
prohibit a selected nonzero radial-plus-single-primitive plane, while still
preserving the full normal carrier. Its descent endpoint tests a supplied
covariant readout of preserved boundary data; it does not derive that readout
from the field-neutral full reproductive rule.

The complex construction now supplies the requested boundary descent and
actual anchor-stabilizer invariance. Universal field exclusion still requires
the joint reproductive construction to supply the same two-dimensional
scalar carrier before selecting the complex model, and to identify its
required transports. No new datum field, exhaustion premise, or universal
H/O exclusion is introduced.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 172 registered
check files and 1,974 standard-axiom dependency reports (5 compiled, 167
cached). The three modules add 38 theorems and 13 examples. All 360 audited
source/check/config files remained unchanged during validation. Independent
reviews, publication checksums and existing diagnostics passed. See the
[verification record](../../checks/boundary-phase-descent-verification.json)
and [audit log](../../checks/boundary-phase-descent-make-check.log).

## Derived scalar transport and the exclusion boundary

Status: `proved-conditional` extension obstruction for the same actual complex
construction. The scalar representation is now derived from ambient transport;
universal field and dimension identification remain `open`.

The literal spatial jet is real-linear. Its bijective restriction to the
calculated plane is packaged as
`ActualBoundaryPlaneExtension.actualJetEquiv`, with its original coefficient
C retained. If an ambient real representation rho preserves that plane Pi,
its scalar action is forced to be

\[
\widehat\rho(g)=J_\Sigma|_{\Pi}\circ\rho(g)|_{\Pi}
                  \circ(J_\Sigma|_{\Pi})^{-1}.
\]

`QuaternionicInvariantPlaneObstruction` constructs this representation,
calculates its decoder intertwining, and proves its uniqueness. No scalar
character or separate choice of scalar transport is used. An actual nonzero
weight-one circle orbit then activates the semilinear quaternionic obstruction.
The hypothetical internal j action would satisfy both conjugate linearity and
J_j^2=-I, whereas a conjugate-linear map on one complex line has square
|J_j(1)|^2 I.

`no_quaternionic_extension_preserving_actual_boundary` connects this to the
literal produced-marker jet. It assumes an ambient real-linear unit-quaternion
action preserving the maintained metric and the same jet nullspace, and
agreeing with the actual phase rotation on q. Nullspace and metric preservation
derive invariance of Pi; the calculated jet supplies its linear equivalence
with C; and J(q)=C is nonzero. Thus neither plane invariance nor a scalar
representation is an extra premise of this endpoint. Its remaining hypotheses
are precisely the ambient action, nullspace preservation, and agreement with
the same phase circle. They have not been derived for arbitrary quaternionic
DRK realizations.

There is a stronger result for the previously established exact bare-kernel
transport: if U also fixes q, it fixes Pi pointwise. Indeed, kernel covariance
gives J(Uv)=J(v), and injectivity of the jet on Pi gives Uv=v. This fixed-anchor
result is separate from the circle-extension test, where q is allowed to rotate.

The proposed master exclusion chain has three remaining type-level boundaries:

- `NoncomplexBoundarySelection` consumes a primitive rank-one readout in the
  H/O vertical carriers R^3/R^7. The actual real normal two-plane in C^2 is not
  that readout. The octonionic two-automorphism result remains an obstruction
  to a supplied invariant line, not a supplier of the line.
- `actual_raw_consecutive_frame_gram` constructs a 2-by-2 frame. In contrast,
  `dimension_le_two_of_consecutive_sections` needs n selected labels and an
  n-by-n nonzero determinant, together with their allowed-presentation transport.
  Applying the former to the latter fixes n=2 in advance. The independent,
  arbitrary-m shared-Q-event bound and carrier exhaustion are already proved
  in `ActualGeneratedCarrier`; their Q-event constructor scope is explicit.
- `ConstructedUniqueness` identifies outputs and histories satisfying the
  concrete `ReproductiveSpecificationSymmetry.Specification`. That relation
  includes the companion determinant and tangent-generator section action.
  Field/dimension classification alone does not provide those defining equations
  for an arbitrary `ClosureProposal`.

No universal exclusions or new datum axioms are added by these connections.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 174 registered
checks and 1,981 standard-axiom dependency reports (4 compiled, 170 cached).
The additions comprise 7 theorems, 4 definitions, and 6 examples. All 364
audited source/check/config files were unchanged during validation, and
independent review found no mathematical defect. See the
[verification record](../../checks/phase-plane-extension-verification.json)
and [audit log](../../checks/phase-plane-extension-make-check.log).

## Evaluated presentation and primitive transport identification

Status: `proved-conditional` on admission and realization of the same explicit
presentation family. Its finite readout identity is calculated, not assumed.
Universal identification with unspecified DRK presentations and H/O primitive
isotropy remains `open`.

### Literal produced content supplies the primitive readout

Enrichment retains every old indexed section and adds the marker k_(u/2).
The actual finite presentation sends this marker to k_(q/2), where q is the
produced anchor. Define the readout by applying the existing spatial label
decoder to that literal output section:

\[
 q(y)=2 L_3(y.\mathrm{content}(\mathrm{none})),
 \qquad r(y)=4i q(y).
\]

The factor two reverses the marker's half-radius in its decoded label only;
neither the section nor the kernel is rescaled. The factor four is the already
calculated unhalved primitive Levi contraction. For every allowed finite
expansion p, `primitiveReadout_value` proves r(value(s,p)) = primitiveVector(s).
The primitive vector is nonzero and spans the actual generated boundary layer.

`primitiveReadout_of_limit` first identifies the whole common limit with the
actual output and only then decodes the equal sections. It requires no
continuity of L_3 and never differentiates a presentation limit. The same
identity holds for every proposal realizing this fixed presentation family
and at every recursive event (`recursive_primitiveReadout`). This gives a
literal-content supplier for the actual primitive readout, while keeping the
family-identification premise explicit.

### Calculated transport and boundary descent

The finite evaluated readout intertwines the implemented unitary input
transport for every pair of allowed expansions. Limit uniqueness transfers
this calculation to the actual outputs. Equal produced boundary points give
equal primitive readouts, even when the other state fields differ.

`ActualPrimitiveRealTransport` strengthens the transport calculation. Let U
be a real-linear equivalence preserving the maintained real metric and the
same bare complex kernel, with Uq_s=q_t. Kernel preservation transports the
literal marker jet and its nullspace; metric preservation transports the
normal plane. Injectivity of the jet on that plane identifies the transported
response and yields

\[
 U r_s=r_t,\qquad
 \ell_t(Uv)=\ell_s(v).
\]

Complex linearity and full-input fixedness are not premises. If U fixes q,
it fixes the primitive vector and preserves its real line. These are
identities for the actual complex kernel; general weighted projective
transport and field-neutral H/O identifications still need their own
construction calculations.

### Exact arbitrary-dimensional fixed-pair criterion

For an axial packet, reindexing finite expansions by a determinant-one
unitary U fixing the anchor preserves allowedness and all packet fields.
Write Q = tangentGenerator(u,v). For a retained marker k_(ru) with r nonzero,
the new calculation proves

\[
 \operatorname{evaluate}_Q(p)
   =T_U\operatorname{evaluate}_Q(p_U)
 \quad\Longleftrightarrow\quad U(Qu)=Qu.
\]

This equivalence holds for every allowed expansion; it does not depend on
which coefficients represent the same section. The recomputed pair has the
same evaluated marker exactly under the same condition. If Qu is noncollinear
with u in dimension above two, the stabilizer supplies a U violating it and
also moving v. A concrete three-dimensional example checks the obstruction
without assuming an impossible admitted higher-dimensional branch.

Thus the remaining fixed-input identification cannot be supplied by
reindexing alone. The additional displacement defining Q must itself be
transported as part of the full reproductive event, or reconstructed with a
proved covariance law from the packet. The actual CH2/CP2 presentation does
calculate that law; the arbitrary-dimensional packet by itself does not.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 177 registered
check files and 2,006 standard-axiom dependency reports (5 compiled,
172 cached). The three modules add 25 theorems, 3 definitions, and
10 examples. All 370 audited source/check/config hashes remained unchanged
during validation. Independent reviews, publication checksums, and existing
diagnostics passed. See the
[verification record](../../checks/primitive-presentation-identification-verification.json)
and [audit log](../../checks/primitive-presentation-identification-make-check.log).

## Same-specification identification and the H/O carrier map

Status: `proved-conditional` presentation identification and transport;
universal H/O carrier identification remains `open`.

`ConstructedUniqueness.rule_eq_actual` compares rules satisfying the same
`ReproductiveSpecificationSymmetry.Specification`. This specification contains
the complex companion, a two-column determinant, and the common tangent-generator
section action. Its equality with the admitted graph of `gluedProposal` does
not show that every abstract DRK proposal satisfies those defining equations.

The new `SpecifiedPresentationPrimitive` bridge makes the valid implication
explicit. From `Specification (enrich s) y`, the literal output marker equals
k_(q/2). The decoded center 2 L_3(y.content none) equals q. Taking the spatial
derivative of this now-identified function gives precisely `actualJet s`;
the primitive readout equals the already computed unhalved contraction 4iq.
Both the function and probe center are read from output content. No continuity
of the decoder is needed, and no derivative passes through a limit.

For arbitrary allowed presentations A, a common limit y is identified if
one allowed sequence eventually satisfies the full exact specification.
Uniqueness makes that sequence eventually constant at the actual output;
Hausdorff limit uniqueness identifies y. The filter is required to be nontrivial.
This hypothesis is not a claim about approximate residual convergence and is
not inferred from `Analytic.Realizes`; the latter only connects the common
limit to P.action. Direct output satisfaction of the specification also
suffices, with no presentation or topological assumption.

The same output then has a nonzero primitive line, and its jet reconstructs
the actual radial/phase normal plane. These remain different subspaces.
The primitive vector and jet transport under real-linear equivalences preserving
the maintained metric and the same complex-valued bare kernel, with the produced
boundary points matched. Preserving the jet nullspace and metric preserves
the normal plane. The new `PrimitiveLineFromBoundaryJet` calculation additionally
uses radial fixedness to recover the primitive line as

\[
 \mathbb R r_s=\operatorname{actualPlane}(s)\cap q_s^{\perp_{\mathbb R}}.
\]

It follows that real metric preservation, preservation of the same jet
nullspace, and fixedness of q_s preserve the unoriented primitive line.
The vector may reverse sign; exact complex-kernel preservation is unnecessary.
`line_preserved_of_specified_jet` states this entirely in terms of the literal
output jet and its decoded radial point. The rank-two normal-plane calculation
still belongs to the actual complex construction.

### Minimal identification needed at the H/O endpoint

The existing exclusion endpoints use actual vertical carriers V_H = R^3 and
V_O = R^7. A line in the implemented C^2 tangent carrier is not directly an
input of those types. `ProducedPrimitiveIsotropyObstruction` isolates a minimal
comparison, allowing a real-linear map J into V with only

\[
 J r \ne 0,\qquad
 \rho_g(Jr)=J(U_g r)
\]

required on the actual produced primitive r. No injection of the entire
real-four-dimensional carrier into V and no full-carrier intertwining are
needed. If each U_g preserves the maintained metric and same bare kernel and
fixes the produced boundary point, the calculated actual transport gives
U_g r=r. Therefore Jr spans an invariant nonzero real line, contradicting the
quaternionic or octonionic no-line theorem. This is proved both for the literal
actual presentation limit and for any output identified by the full specification.

The weaker nullspace endpoints need no complex-kernel equality. They use
preservation of the real metric, actual jet nullspace, and decoded radial
point to obtain U_g r in the real span of r. Real linearity of J then puts
rho_g(Jr) in the real span of Jr, again contradicting the no-line theorem.
`no_boundary_identification_of_specified_jet` connects this argument to the
same-specification output, and its integration check specializes to the
quaternionic vertical representation.

Neither conditional obstruction supplies J, identifies the candidate's
primitive quotient, or proves that its required isotropy preserves this same
produced jet nullspace and radial datum. The proposed final H/O substitution
is now an explicit carrier-map and boundary-transport obligation rather than
a silent identification of different geometries. The weaker version removes
the extra phase-orientation restriction without assuming field-neutral rank.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 180 registered
check files and 2,027 standard-axiom dependency reports (5 compiled,
175 cached). These three modules add 21 theorems, 1 definition, and
12 examples. All 376 audited source/check/config hashes remained unchanged
during validation. Independent review, publication checksums, and existing
diagnostics passed. See the
[verification record](../../checks/specified-primitive-identification-verification.json)
and [audit log](../../checks/specified-primitive-identification-make-check.log).

## Bracket identification, energy, and the same scalar nullspace

Status: `proved-conditional` real-linear identification and target nonvanishing;
`proved-conditional` field-neutral contraction covariance; same-boundary
identification for a hypothetical H/O reproductive construction remains `open`.

### The constructed map and its nonzero image

Write r for the actual unhalved primitive vector and h for its phase response.
The calculated identities r = 4h and scalarReadout(h) = 4 give
scalarReadout(r) = 16. `PrimitiveBracketIdentification` bundles the real-linear
functional f(v) = scalarReadout(v)/16 and defines

\[
 J_C(v)=f(v)C,\qquad J_C(r)=C.
\]

This is a metric-coordinate construction; no kernel, section, or maintained
metric is rescaled. Its source is still the actually produced complex
CH2/CP2 primitive. For the actual presentation family, identify the literal
produced marker first; its primitive readout equals r, hence J_C applied to
that readout equals C without any exchange of derivative and limit.

For a candidate real bilinear bracket beta and scalar covector ell, take
Q_ell = bracketOperator(beta,ell) and C_ell = contraction(beta,Q_ell).
The existing energy identity proves C_ell is nonzero if Q_ell is nonzero.
Thus the proposed map now has a proved nonzero image under precisely this
candidate response hypothesis. Nonvanishing of the source readout alone
would not prove it for an arbitrary map J.

### The evaluated transport equation

For orthogonal horizontal A and vertical B satisfying
beta(Ax,Ay) = B beta(x,y), `BracketCovectorTransport` derives

\[
 \ell'\circ B=\ell
 \quad\Longrightarrow\quad
 Q_{\ell'} A=AQ_\ell,
 \qquad C_{\ell'}=BC_\ell.
\]

This derives generator intertwining from scalarized bracket transport, not
from a supplied commutation premise. It also records exactly which scalar
covector has been transported. Taking ell' = ell requires the additional
equation ell composed with B = ell. For the relaxed unoriented-line route,
the relevant covariance may permit a sign, but must still preserve the same
line of scalar covectors.

For the constructed map J_C, if the source real transport obeys U r = a r,
then `intertwines_iff` proves

\[
 B J_C(r)=J_C(Ur)\quad\Longleftrightarrow\quad BC=aC.
\]

In particular, a candidate symmetry moving C outside its real span cannot
intertwine this map with any source transport preserving the actual
primitive line. This remains true when orientation reversal is permitted.
An integration check obtains source line preservation from the actual
metric, actual jet nullspace, and fixed radial point, then uses the explicit
quaternionic rotation to rule out that intertwining equation.

### Reference H/O calculations

For the quaternionic boundary beta(x,y) = Im(conj(x)y), let
ell_z(v) = dot(z,v). `QuaternionicPrimitiveEnergyTransport` identifies its
metric operator as right multiplication by pure(z), and calculates

\[
 C_z=4z,\qquad \ell_z(C_z)=4\sum_i z_i^2>0\quad(z\ne0).
\]

Unit-quaternion boundary transport satisfies
ell_(Bz)(Bv) = ell_z(v). Conjugation by (1+j)/sqrt(2) fixes radial point 1,
preserves the real metric and vector bracket, and sends the nonzero
4i contraction to -4k. The scalarized radial bracket
j_i(x) = ell_i(beta(1,x)) has j_i(k)=0 but
j_i(Ad_((1+j)/sqrt(2))(k))=1. Therefore those geometric preservation
properties do not imply preservation of this chosen scalar nullspace.

For the octonionic reference boundary, `OctonionicScalarJetTransport`
computes beta(1,x)=Im(x) and j_z(x)=dot(z,Im(x)). The two already verified
Fano automorphisms satisfy j_(Bz)(Ax)=j_z(x). The full vector-valued
nullspace beta(1,x)=0 is preserved; every nonzero chosen bracket line is
moved by one of these automorphisms, and an explicit cycle changes the
fixed scalar nullspace. These are genuine multiplication-preserving
automorphisms, not an assumed group of unit octonions.

Here "scalar jet" in the reference H/O calculations denotes a scalarized
radial bracket. It is not claimed to be the derivative of a newly constructed
H/O reproducing kernel. These tests audit the proposed local bracket supplier;
they do not claim to satisfy the complete recursive reproductive rule.

### What the exclusion still needs

The map and its target energy are now explicit. The remaining obligation is
to derive from the SAME reproductive construction that the selected scalar
covector or its unoriented line descends to data preserved by all required
boundary transports. Preserving the full vector-valued bracket nullspace
does not identify it with the actual complex marker's nullspace. Supplying
that identification and intertwining would activate the existing H/O
obstructions; the reference bracket calculations alone do not supply them.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 184 registered
check files and 2,058 standard-axiom dependency reports (6 compiled,
178 cached). The four modules add 31 theorems, 5 definitions, and 16
examples. All 384 audited source/check/config hashes remained unchanged.
Independent review, publication checksums, and existing diagnostics passed.
See the [verification record](../../checks/primitive-bracket-transport-verification.json)
and [audit log](../../checks/primitive-bracket-transport-make-check.log).

## Kernel-phase pinning and the candidate scalar bracket

Status: `proved-conditional` pinning under exact transport of the actual
bare kernel; `proved-conditional` candidate contraction fixedness from
evaluated scalar bracket invariance. The identification between these two
readouts remains `open` for hypothetical H/O reproductive constructions.

### The actual covector is an evaluated kernel-phase differential

`ActualKernelPhaseCovector` reads the phase directly from the literal
produced marker. For its spatial jet J_s(v) and positive base value b,

\[
 \alpha_s(v)=\operatorname{Im}(J_s(v)/b)
 =-\frac{\mathrm{scalarVelocity}}{4b}\,\mathrm{scalarReadout}_s(v).
\]

The coefficient is nonzero. In the maintained normalization the phase
response is 1 on CH2 and 3/5 on CP2. The scalar nullspace equals that of
scalarReadout; restricted to boundary tangents, it is the horizontal space.

This is a regular off-diagonal section calculation: the kernel is evaluated
at q/2 and the nearby label or probe is also at half radius. The local
complex logarithm is defined near a positive nonzero value. For every
differentiable label curve c(0)=q with c'(0)=v,

\[
 \left.\frac{d}{dt}\operatorname{Im}\log K(q/2,c(t)/2)\right|_0
 =\frac{\mathrm{scalarVelocity}}{4b}\,\mathrm{scalarReadout}_s(v).
\]

The label slot is conjugate-linear, hence the sign opposite to the probe
covector. Along the actual admitted phase curve these values are -1 and
-3/5 respectively. `phaseCurve_from_character` ties this curve to the
already calculated weight-one input character; the determinant-one relative
return remains a different operator with a different determinant.

The diagonal K(z,z) is real, so its phase is not this contact observable.
The real normal gradient of log K(z,z) is likewise not itself the contact
covector: in the complex geometry that identification uses its complex
structure. The CH diagonal also diverges at the ideal boundary. None of
those boundary-log assertions are needed by the regular marker proof.

### What exact versus weighted transport preserves

For a real-linear U preserving the same scalar kernel exactly,
K(Uz,Uw)=K(z,w), the marker phase covector transports exactly. If Uq=q,
then alpha_s(Uv)=alpha_s(v), and the displayed nonzero coefficient gives
scalarReadout_s(Uv)=scalarReadout_s(v). This theorem needs no additional
metric assumption. It is proved from equality of evaluated functions before
spatial differentiation, not by differentiating a topological presentation
limit.

`KernelPhaseGauge` calculates the change for a local nonzero multiplier m:

\[
 \operatorname{Im}\frac{(mf)'}{mf}
 =\operatorname{Im}\frac{m'}m+\operatorname{Im}\frac{f'}f.
\]

A real multiplier has no added phase differential. A unit phase e^(it)
has constant modulus and nonzero phase differential. Consequently a
statement about diagonal kernel norms or conformal weights alone does not
provide the full off-diagonal phase transport identity. This is a local
evaluation-gauge calculation, not a construction of another DRK solution.

### Deriving candidate contraction fixedness without assuming J-intertwining

For a field-neutral real bracket beta and selected real covector ell,
`ScalarBracketPinning` consumes the evaluated identity

\[
 \ell(\beta(Ax,Ay))=\ell(\beta(x,y)),
\]

with the same orthogonal horizontal A and vertical transport B for which
beta(Ax,Ay)=B beta(x,y). Equality of these scalar bilinear forms derives
Q_ell A=A Q_ell. The existing contraction transport then yields
B C_ell=C_ell. This does not assume intertwining of the proposed map J,
does not need a complex chart, and does not need bracket surjectivity.
If bracket values do cover the vertical space, a separate theorem also
derives ell composed with B = ell on that whole space.

The candidate energy identity supplies C_ell nonzero when Q_ell is nonzero.
For an isotropy family with no invariant primitive line, this gives a
contradiction. The scalarized bracket identity is the exact remaining
evaluated supplier: it must be obtained for the same candidate, rather than
transferred from the implemented complex branch without identification.

Source covector pinning alone does not prove B J(r)=J(Ur). That equation
would already imply the desired target-line preservation. A complex RKHS
fiber character and an H/O primitive tangent representation are different
objects; the presence of the former does not identify the latter. These
new calculations make the required comparison observable and eliminate an
assumed operator intertwining equation, but do not yet derive the comparison
from the full reproductive specification in the H/O candidates.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 187 registered
check files and 2,079 standard-axiom dependency reports (5 compiled,
182 cached). The three modules add 21 theorems, 3 definitions, and 9
examples. All 390 audited source/check/config hashes remained unchanged.
Independent review, publication checksums, and existing diagnostics passed.
See the [verification record](../../checks/kernel-phase-pinning-verification.json)
and [audit log](../../checks/kernel-phase-pinning-make-check.log).

## Contact pullback, horizontal coverage, and symmetry lifting

Status: `proved-conditional` transfer and exclusion for a covered contact
pullback with every required symmetry lifted. The claim that every H/O
realization of the full datum must admit such a model remains `open`.

### The same source Levi energy is now calculated

`ActualLeviPhaseEnergy` evaluates the actual covector on the actual bracket.
For X,Y horizontal at the same produced unit anchor q,

\[
 \mathrm{scalarReadout}_s(\mathrm{Levi}_q(X,Y))
 =-8\,\operatorname{Im}(\mathrm{overlap}(Y,X)).
\]

At the entering pair X=u, Y=iu the value is -8. The repository bracket
convention is DY[X]-DX[Y]; its sign is retained. Applying the actual marker
phase covector to this bracket gives -2 on CH2 and -6/5 on CP2. These values
include the maintained degree-three kernel's original coefficient.

The ambient Levi expression is not assumed bilinear off the horizontal
space. Instead, source coordinates X(z)=z*u are proved horizontal using
the SAME actual input and produced anchor, and their energy is identified
with the bundled real bilinear form

\[
 \omega(z,w)=-8\operatorname{Im}(\bar z w).
\]

Unitary transport of the whole state, produced anchor, and both horizontal
vectors preserves this energy. This is covariance between source events;
fixed-source invariance for a symmetry lift must use the appropriate
source-preserving action.

### Exactly what the contact-pullback argument proves

For an arbitrary real horizontal source H, a real bilinear form omega, and
a linear Phi from H to the candidate horizontal carrier, assume

\[
 \ell(\beta(\Phi X,\Phi Y))=\omega(X,Y),\qquad
 A\Phi=\Phi U,\qquad
 \omega(UX,UY)=\omega(X,Y).
\]

`ContactScalarPullback.scalar_preserved_on_image` derives preservation of
the scalarized candidate bracket on pairs in range(Phi). This argument does
not by itself cover arbitrary candidate vectors x,y. If Phi is surjective,
`scalar_preserved_of_surjective` supplies the all-pairs scalar identity
required by `ScalarBracketPinning`. The same orthogonal A and vector bracket
transport B then give B C=C, with no assumed vertical J-intertwining law.

One nonzero source value of omega already implies that the candidate's
selected bracket operator and contraction are nonzero. That step does not
need coverage. `no_nonzero_contact_model` combines these results with a
no-invariant-line isotropy representation. Its hypotheses explicitly require
a source lift for EVERY candidate symmetry used by that obstruction.

### A computed quaternionic pullback with the exact source scale

The standard real-linear inclusion Phi(z)=Re(z)+i Im(z) into the quaternionic
horizontal carrier has

\[
 \beta(\Phi z,\Phi w)
 =\big(\operatorname{Im}(\bar z w),0,0\big).
\]

It preserves the real horizontal metric. `QuaternionicContactPullback`
also matches the source's exact calculated scale:

\[
 -8\ell_i(\beta(\Phi z,\Phi w))
 =\mathrm{leviEnergy}_s(z u,w u).
\]

This equality evaluates the fixed source form; it does not rescale any kernel,
section, or maintained metric. Its value on (1,i) is nonzero. Thus the
proposed scalar-energy agreement can genuinely hold on a quaternionic slice.

The same module proves Phi is not surjective and that conjugation by
(1+j)/sqrt(2) sends Phi(i) to -k outside its range. Therefore no source
function U, even without linearity constraints, can satisfy A Phi=Phi U
for that required quaternionic boundary symmetry. The symmetry fixes radial
point 1 and preserves the vector bracket and real metric, while the fixed
selected scalar energy on (1,i) changes from 1 to 0.

This diagnoses the proposed local implication. It does not construct a
quaternionic reproductive solution or refute the full datum. Matching the
contact energy on a slice and preserving a contact ideal do not automatically
supply full horizontal coverage or lifting of every candidate isotropy.

### Relation to the intended direct exclusion

The target remains H/O satisfying the full reproductive datum implies a
contradiction. A covered, fully equivariant contact model of the pinned source
readout would suffice, and its obstruction is now formalized. But such a
model is stronger than the statement that a candidate has some boundary
limit or some scalar contact pullback. The present generic proposal and
presentation interfaces do not supply its contact map, coverage, or lifts;
absence of those suppliers is not a proof that the full datum cannot imply
them. To use this route for universal field exclusion, derive the modeling
requirements from the datum rather than impose the already selected complex
boundary on all alternatives.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 190 registered
check files and 2,101 standard-axiom dependency reports (5 compiled,
185 cached). The three modules add 22 theorems, 3 definitions, and 11
examples. All 396 audited source/check/config hashes remained unchanged.
Independent review, publication checksums, and existing diagnostics passed.
See the [verification record](../../checks/contact-pullback-verification.json)
and [audit log](../../checks/contact-pullback-make-check.log).


## Evaluated presentations, coverage, and the directional jet

Status: the presentation transfer and finite coverage certificates below are
**proved-conditional**. The zero-horizontal-jet calculation is proved for the
actual constructed successor. The full-datum necessity of a covered contact
model with every required symmetry lifted remains **open**.

### The actual jet does not supply horizontal coverage

The proposed map must distinguish two existing operations. `actualJet s v`
is the scalar directional derivative of the literal produced marker at its
half-radius probe. Its exact formula is

\[
 J_s(v)=-\operatorname{scalarVelocity}(\mathrm{compact})\,
          \operatorname{overlap}(v,q_s).
\]

Consequently, J_s vanishes on the complex horizontal distribution at q_s.
`ActualJetHorizontalAudit.actualJet_entering_line` specializes this to every
z times the entering anchor. More strongly,
`postcomposition_horizontal_not_surjective` proves that for ANY real-linear
L from C into a nontrivial real carrier V, v mapped to L(J_s(v)) cannot
surject from the actual horizontal distribution onto V. This is an exact
zero-map calculation and needs no dimension-counting premise.

By contrast, `labelFromSection` uses the full coordinate derivatives of a
section at the origin to recover its label. The same actual produced marker
has the nonzero label q_s/2. That nonzero label is consistent with the zero
horizontal restriction of J_s. Neither result supplies an H/O horizontal
identification. The existing jet's bijection on the radial-plus-phase plane
is a NORMAL-plane readout, not horizontal coverage.

### Evaluated transport does give an exact limit bridge

`PresentationContactTransport.intertwining_of_realized_readout` proves the
field-neutral implication

\[
 A\,r(D_{x,p,j})=r(D_{Ux,q,j})\quad\hbox{eventually}
 \quad\Longrightarrow\quad A\Phi x=\Phi Ux,
\]

where the same realized outputs have continuous readout r equal to Phi.
The theorem transfers limits of readout values. It does not differentiate a
pointwise presentation limit or infer continuity of a spatial jet decoder.
If identification with a jet is intended, it must be established separately,
for example by first identifying the entire produced section as in the
existing section-limit results.

For actual invertible source and target transports, the derived equation
also preserves range(Phi) in both directions and descends through ker(Phi).
It does not prove range(Phi) is the entire target. In particular, the
bijection of allowed finite-expansion indices under a supplied complex U
is not a construction of a lift for an independently required H/O symmetry A.
`SectionPresentationTransport.evaluate_covariant` still takes G U = U F;
`SectionActionIdentification.intertwining_of_section_limits` recovers that
relation only from an already calculated stage identity on the coordinate
section probes.

### Coverage reduced to evaluated finite probes

`PresentationContactCoverage.surjective_of_realized_probes` replaces the
surjectivity premise by a test at finitely many source vectors x_j. If the
actual allowed readouts at those probes are eventually the candidate
coordinate vectors e_j, limit uniqueness gives Phi(x_j)=e_j. Real linearity
then supplies an explicit preimage for every target vector:

\[
 y=\Phi\Bigl(\sum_j y_jx_j\Bigr).
\]

These basis targets are substantive evaluated values; neither StableAt nor
bijectivity of presentation indices implies them.

`no_contact_model_of_realized_stages` combines those probe calculations and
the evaluated transport identities for EVERY required candidate symmetry
with `ContactScalarPullback.no_nonzero_contact_model`. All uses refer to one
proposal, one presentation family, one filter, one readout and one Phi.
Coverage and horizontal intertwining are derived inside the theorem. The
scalar contact pullback, preservation of source energy, a nonzero source
witness, and the required candidate bracket/metric actions are still checked
for that same construction. This is a usable sufficient criterion for the
no-line contradiction, not an added field-selection axiom.

The direct exclusion goal remains H/O satisfying the full reproductive datum
implies a contradiction. Its partial abstract interfaces do not by themselves
supply these calculations; that does not prove that the full datum cannot
supply them. The proposed single directional-jet map specifically cannot do
so because of its calculated horizontal nullspace. A covering identification
would instead need additional, jointly specified readouts and a proof that
their evaluated transports realize every symmetry used in the obstruction.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 193 registered
check files and 2,115 standard-axiom dependency reports (5 compiled,
188 cached). The three modules add 14 theorems and 9 examples. All 402
frozen source/check/config hashes remained unchanged. Independent review,
publication checksums, and existing diagnostics passed. See the
[verification record](../../checks/presentation-contact-verification.json)
and [audit log](../../checks/presentation-contact-make-check.log).


## Full spatial decoding and scalar-fiber descent

Status: the full-decoder range and supplied-evaluation transport calculations
are proved. The scalar representation is **proved-conditional** on preserving
fibers of the same scalar readout. Its necessity under the full reproductive
datum remains **open**; no scalar invariance clause is added to that datum.

### The corrected decoder has the expected spatial range

For the full coordinate decoder L_p, the actual finite expansion and its
pointwise section limit give

\[
 L_p(f_w)=Fw,\qquad \operatorname{range}(w\mapsto L_p(f_w))
 =\operatorname{range}(F).
\]

`DecodedPresentationTransport.decoded_limit_range` proves this exactly.
Unitary F gives surjectivity onto the same complex chart if the evaluated
family is supplied for every chart label. This formal all-label statement
is not an assertion that every label is globally admitted in the noncompact
RKHS. The finite-probe alternative retains the marker radius: the decoded
labels for r e_j span the whole complex chart for any r nonzero. These n
vectors span over C, not over R; real-basis coverage needs the corresponding
imaginary probes or the all-label surjectivity theorem. The examples verify
these results in dimension three at half radius for both signed kernels.

The same decoder applied only to axial sections yields exactly C(Fu).
Changing the decoder therefore does not make a selected axial packet cover
the entire chart, or identify the chart with a candidate H/O horizontal
carrier. `realized_decoder_surjective` uses a continuous section readout to
identify the limit FUNCTION before decoding its coordinate derivatives.

### The scalar quaternionic obstruction has a different domain

`ratio_on_actual_circle` concerns a map to C identified with decodedPhase.
It does not concern the vector-valued L_p itself. Likewise,
`no_real_transport_for_actual_decoder` requires a representation of the full
unit quaternion group on the SAME real two-dimensional scalar carrier.
A real-linear lift on a larger vector carrier is not that representation.

The existing phase-one companion supplies the explicit diagnostic

\[
 J(z_0,z_1)=(-\bar z_1,\bar z_0),\qquad J(iz)=-iJz,\qquad J^2z=-z.
\]

`QuaternionicDecodedCarrier` calculates the full decoded label Jw, the real
metric preservation, and the exact signed-kernel law

\[
 K(Jz,Jw)=\overline{K(z,w)}.
\]

For the actual degree-three kernels this differs from K(z,w) on half-radius
interior probes on both branches. The example establishes only that the
negative-square argument for ONE complex line cannot be applied unchanged
to C2. It is not a valid exact-scalar-kernel reproductive transport. Moreover,
uniform iI here is different from the actual anchor-fixing input circle
axisEmbedding(zeta)=diag(1,zeta); this J moves the coordinate anchor and is
not a lift of that anchor stabilizer.

### Derive the scalar representation by preserving decoder fibers

Let R be a real-linear representation of full candidate transport on E,
and let D:E to C be the SAME real-linear scalar readout. The needed descent
condition is

\[
 Dx=Dy\quad\Longrightarrow\quad D(R_gx)=D(R_gy).
\]

`fibers_preserved_iff_kernel` identifies this with invariance of ker D.
`exists_scalar_representation` then constructs a representation rho on C
satisfying rho_g(Dx)=D(R_gx), rather than assuming such a representation or
an abelian character. Its laws follow from the full R laws and coverage of
D. `scalar_representation_unique` proves independence of the auxiliary
linear right inverse used in the construction.

Coverage also has a supplier: if one x has nonzero decoded value d and its
quarter-phase image has value i d, those two values form a real basis of C.
`surjective_of_quarter_phase` proves D is onto. Therefore
`no_quaternionic_decoder_descent` needs neither a supplied scalar
representation nor a scalar-rank premise. The nonzero circle orbit and
invariance of decoder fibers suffice to activate the existing quaternionic
negative-square contradiction. The actual-source wrapper derives this
orbit's weight from decodedPhase and its existing same-input-circle formula;
its identification and fiber preservation remain explicit.

This requirement is substantive. In the quaternionic scalar-projection
check, D(0)=D(j)=0, but D(j*0)=0 whereas D(j*j)=-1. Full vector transport can
thus distinguish inputs that this scalar decoder identifies. This is a
local carrier diagnostic, not an H/O solution of the full datum.

### The finite-presentation entry point

`fibers_preserved_of_realized_stages` derives the fiber condition when the
same realization calculates equal transported scalar readouts eventually
for every pair with equal ORIGINAL D-values. It compares allowed
presentations of source(R_g x) and source(R_g y), then identifies their
scalar limits with D(R_g x) and D(R_g y). No spatial derivative passes
through a limit. `no_quaternionic_descent_of_realized_stages` wires that
calculation directly into the exclusion.

Thus an impossible required lift is sufficient for exclusion, as proposed.
The still-needed necessity calculation is that the full reproductive rule
requires descent through THIS scalar decoder, rather than transport on the
full decoded vector carrier or a moving scalar readout. Unique limits
transfer evaluated identities; they do not identify distinct inputs merely
because one scalar readout agrees. Absence of a supplier in the partial
ClosureProposal interface is not a proof that the full datum cannot supply
one. Octonionic exclusion still uses its genuine boundary automorphisms and
requires the corresponding same-readout descent; no group of unit octonions
is introduced.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 196 registered
check files and 2,136 standard-axiom dependency reports (5 compiled,
191 cached). These three modules add 21 theorems, 1 definition and 11
examples. All 408 frozen source/check/config hashes remained unchanged.
Independent review, publication checksums, and existing diagnostics passed.
See the [verification record](../../checks/scalar-decoder-descent-verification.json)
and [audit log](../../checks/scalar-decoder-descent-make-check.log).


## Actual phase fibers and the quaternionic extension obstruction

The proposed scalar calculation is valid for the same actual complex
construction. Write D(s) = decodedPhase(s). The existing produced-content
calculation, rather than an extra fiber premise, gives

\[
 D(U\cdot s)=\det(U)D(s).
\]

Since U is unitary, det(U) is nonzero. Consequently

\[
 D(U\cdot s)=D(U\cdot t)\quad\Longleftrightarrow\quad D(s)=D(t)
\]

for any two admitted states, including states with different retained
content. `ProducedPhaseFiberTransport.decodedPhase_fiber_transport_iff`
proves both directions. This corrects the earlier open supplier on the
SOURCE side: its scalar phase fibers really are preserved by all its
complex-unitary input transports.

### Exact finite stages, recursive histories, and realized outputs

`finitePhase` applies the actual consecutive-event phase decoder to a finite
expansion of the enriched marker state. The evaluated expansion identity
`GeneratedSectionPresentations.value_eq_actual_output` yields
finitePhase(s,p) = D(s) for EVERY allowed expansion p. Therefore the same
multiplication and fiber laws hold at finite stages, even if independently
chosen presentations are used for the two transported inputs.

`decodedPhase_fiber_transported_iterates_iff` supplies the same equivalence
at arbitrary, possibly unequal event depths. `realized_fiber_transport_iff`
then proves it for successor readouts of any proposal realizing this SAME
generated presentation family on the actual state type. Whole limit outputs
are identified before decoding; no derivative-limit exchange is used.
This theorem does not quantify over arbitrary presentation families or
candidate H/O actions.

### Only two transport images suffice for the extension contradiction

Let Ui,Uj belong to the actual complex unitary input group and suppose they
satisfy the quaternionic inversion relation

\[
 U_jU_iU_j^{-1}=U_i^{-1}.
\]

The determinant character then gives det(Ui) = det(Ui)^{-1}, hence

\[
 (\det U_i)^2=1.
\]

If the same Ui has the actual quarter-phase readout on even one admitted
state s, then

\[
 D(U_i\cdot s)=iD(s),\qquad D(s)\ne0.
\]

The calculated transport law cancels D(s), giving det(Ui)=i. Its square is
-1, contradicting the conjugacy consequence. This is
`QuaternionicDeterminantExtension.no_decoded_quarter_for_inverting_pair`.
No full quaternionic group representation, scalar surjectivity, new
linearity premise, or primitive-line identification is needed for this
finite obstruction.

As consequences, no group homomorphism from unit quaternions into the actual
complex input group can agree with the actual input circle diag(1,zeta),
or even with one admitted state's quarter-phase decoded orbit. The input
circle still differs from the determinant-one relative return; this
argument concerns the former.

### What remains to connect to a hypothetical H/O datum

The source fiber law now has its construction supplier. What remains is
showing that a hypothetical candidate must supply the same transport images
and the same decoded weight (or a suitable more general scalar descent).
A theorem for complex-unitary U does not by itself turn every quaternionic
or octonionic boundary symmetry into such a U. The octonionic endpoint uses
genuine boundary automorphisms, not a group structure on unit octonions.

There is also a domain distinction: decodedPhase is a scalar function on
states, whose admitted image consists of unit phases. It is not a given
real-linear map from a vector carrier onto C. A circle orbit alone does not
make this state readout surjective onto all of C. The quarter-orbit spanning
argument in ScalarDecoderDescent applies after a real-linear carrier and
its compatible decoder have been supplied. The determinant proof above
bypasses that additional structure. Finally, equality of scalar phases does
not entail equality of the produced anchors or their primitive covectors.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 198 registered
check files and 2,151 standard-axiom dependency reports (4 compiled,
194 cached). These two modules add 15 theorems, 1 definition and 8
examples. All 412 frozen source/check/config hashes remained unchanged.
Independent review, publication checksums, and existing diagnostics passed.
See the [verification record](../../checks/phase-fiber-transport-verification.json)
and [audit log](../../checks/phase-fiber-transport-make-check.log).


## Constructed phase factorization and kernel-derived real lifts

### Scalar observation derived from consecutive produced content

Let r=1/2 and write the two literal section functions as

\[
 \Phi_{\rm sections}(s)=(k_{ru},\,T_s k_{ru}).
\]

`ProducedPhaseFactorization` constructs this observation from the enriched
input and actual successor, then defines

\[
 d(f,g)=-\det[\,r^{-1}L(f),\ r^{-1}L(g)\,].
\]

The theorem `phase_factors_through_events` calculates
D(s)=d(Phi_sections(s)). Both vectors come from the spatial section decoder;
the function d never accesses a state phase field. The finite and realized
versions identify the exact section functions before differentiating them.
The same full input transport acts by section pullback on BOTH components,
and the scalar multiplier is its determinant.

A useful negative calculation concerns observation choice: in the actual
admitted constructor, reflecting the entering coordinate by diag(-1,1)
changes the phase from 1 to -1 while leaving the produced anchor (0,-1)
and its marker section fixed. Thus there is no single function of only the
produced marker recovering every admitted phase. This is not a proposed
alternative datum or a counterexample based on dropping reproductive clauses;
it is a calculation inside the actual construction.

### Derive the complex-unitary category from the same scalar kernel

`RealKernelTransportLift` begins with a real-linear equivalence U on C^n,
without assuming U commutes with i. For nonzero degree p, near-origin return
of the same scalar K gives, by the already calculated real-ray derivatives,

\[
 \langle Uz,Uw\rangle=\langle z,w\rangle.
\]

Since U is onto, testing against all Uw forces U(cz)=cU(z) for every complex
c. The constructed matrix has columns U(e_j). The full pairing identity then
gives M* M=I. Its action on the coordinate probes makes it unique. No
surjectivity of an unspecified analytic limit or derivative-limit exchange
is used. Tests apply in dimension three for both kernel signs and show that
real-linear complex conjugation fails the required local scalar return.

For a candidate real carrier E, a real chart equivalence phi:C^n to E and
an identification

\[
 K_E(\phi z,\phi w)=K(z,w)
\]

construct the lift of a real-linear candidate symmetry A explicitly as
U=phi^{-1} A phi. Preservation of K_E supplies its scalar-kernel return, so
the result above derives a unique complex-unitary M with phi(Mz)=A(phi z).
This is `exists_unique_unitary_lift`. Real metric preservation alone, kernel
conjugation, and weighted projective covariance are different hypotheses and
do not invoke this theorem unchanged.

### Tie both constructions to the same candidate identification

`CandidateEventPhase` uses the SAME real chart for the two decoded event
labels. Its observation and scalar decoder are

\[
 \Phi_{\rm event}(s)=(\phi u,\phi u'),\qquad
 d_\phi(x,y)=-\det[\phi^{-1}x,\phi^{-1}y].
\]

The labels u and u' are first calculated from the actual retained and
produced section functions. The module proves D(s)=d_phi(Phi_event(s)) and
nonvanishing on admitted states. Its endpoint constructs the unique M above
and calculates

\[
 \Phi_{\rm event}(M\cdot s)
   =(A\phi u,A\phi u'),\qquad
 d_\phi(A\phi u,A\phi u')=\det(M)D(s).
\]

Thus neither the scalar factorization nor the event intertwining equation
is a new premise of this endpoint. The chart equivalence and identification
of the SAME scalar kernel remain explicit prerequisites. In this actual
event application the chart is from C2; the candidate carrier has not been
shown independently to possess that chart.

### Relation pullback only at the scalar level

`ScalarRelationPullback` proves that two existing intertwining equivalences
and a target inversion relation imply

\[
 \Phi(U_jU_iU_j^{-1}x)=\Phi(U_i^{-1}x).
\]

If D=d composed with Phi, equality passes to D without Phi being injective
or onto. Global scalar multiplier laws a,b and one D(x) nonzero give a^2=1,
contradicting a=i. An optional separate theorem cancels Phi when it IS
injective. The concrete Fin3-to-point check records a target relation holding
with a nonzero constant scalar readout while the source inversion relation
fails. Actual phase transport laws should be applied on the transport-closed
admitted source; they are not asserted on arbitrary pairs of section functions.

### Remaining necessity and original-source audit

These constructions do not yet supply a kernel-preserving real chart of an
arbitrary H/O realization. For an identification only onto a slice, all
required candidate transports must also preserve that slice before their
pullbacks exist. The previously checked quaternionic complex slice fails
that property under a genuine candidate symmetry.

This is consistent with the imported DRK working draft. Its analytic section
requires the candidate to specify transports, normalization and output-space
identifications, with equivalence of presentations established independently
of limit agreement ([source, lines 312--341](../distinguished-reproducing-kernel/tex/main.tex#L312)).
Its positive holomorphic representation is explicitly a candidate form
requiring identification with the maintained sections ([source, lines
393--420](../distinguished-reproducing-kernel/tex/main.tex#L393)). These passages
are not a proved construction of arbitrary H/O chart equivalences. The
current ClosureProposal interface is partial and is not substituted for the
full reproductive datum in making this boundary claim.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 202 registered
check files and 2,177 standard-axiom dependency reports (6 compiled,
196 cached). These four modules add 26 theorems, 7 definitions,
1 abbreviation and 18 examples. All 420 frozen source/check/config hashes
remained unchanged. Independent review, publication checksums, and existing
diagnostics passed. See the [verification record](../../checks/candidate-lift-factorization-verification.json)
and [audit log](../../checks/candidate-lift-factorization-make-check.log).


## RKHS automorphism lifts and candidate scalar limits

Status: `proved-conditional` for exact scalar-kernel automorphisms and calculated
scalar stage comparisons; `open` for their necessity and same phase-carrier
identification in arbitrary H/O realizations.

`KernelAutomorphismLift` implements the label-action construction without a
finite-dimensional chart. For a bijection e of the maintained RKHS labels,
exact preservation of its complex scalar kernel constructs a unique complex
unitary U_e with U_e k_x = k_(e x). Finite section expansions retain every
coefficient. Dense-section uniqueness supplies composition and inverse laws,
and transfers e f e^{-1} = f^{-1} to U_e U_f U_e^{-1} = U_f^{-1} on the entire
RKHS. This part does not need `Analytic.Realizes`, a spatial decoder bijection,
or a preassigned operator.

The constructed operator acts on the RKHS. An ordinary finite matrix
determinant is not thereby defined on it, nor is its action on the actual
carried-frame phase identified. In particular, a complex RKHS representation
does not mean that the underlying label geometry has been classified as a
complex space form.

`PresentationScalarIdentification` compares scalar readouts of two different
presentation output types. Continuity at their limits and an eventual equality
of the evaluated scalar stages imply equality of the scalar limits. Its
actual-construction specialization uses the already calculated identity
finitePhase(s,p) = decodedPhase(s). Therefore only the candidate scalar
readout needs continuity; spatial differentiation of arbitrary pointwise
limits is never invoked. The endpoint gives

    decodedPhase(s) = d_candidate(y)
                   = decode(eventData(s)).

The target scalar stage comparison remains explicit. Convergence and
continuity do not create it. Taking y = Phi(s) gives the proposed factorization,
without injectivity or surjectivity of Phi.

For the already constructed finite real chart in `CandidateEventPhase`,
`decode_continuous` now proves continuity of its signed determinant readout on
the pair of decoded labels. Finite dimension is derived from the chart
equivalence; no separate dimension hypothesis is added. A check supplies this
decoder and every scalar comparison from the actual marker-pair calculation,
so the candidate scalar is reconstructed rather than copied as a field.
This result concerns continuity AFTER the labels have been observed, not
continuity of the section-to-spatial-jet decoder.

`QuaternionicKernelLiftAudit` calculates a necessary distinction using

    Ui = diag(i,-i),    Uj = [[0,1],[-1,0]].

Both are complex unitary, obey Uj Ui Uj^{-1} = Ui^{-1}, and exactly preserve
both signed canonical scalar kernels. Both determinants are one. Applying
them to the actual reproductive states leaves the produced phase unchanged;
this differs from the actual anchor-fixing input diag(1,i), whose decoded
phase multiplier is i. A three-coordinate check adjoins a fixed anchor and
verifies the same kernel and conjugacy identities. A separate eight-label
RKHS check verifies the genuine quaternionic permutation relation on arbitrary
completed vectors. These are checks of the proposed implication, not H/O
solutions or counterexamples to the full reproductive datum.

Thus kernel-derived complex unitarity is now constructive, and scalar
factorization has a precise limit-transfer theorem. The remaining candidate
calculation must connect these SAME lifts with the actual phase readout and
its multiplier under the full required transports. A lift on a larger carrier
cannot silently be identified with the finite carried-frame transport. The
existing scalar-factorization obstruction then applies without a spatial
bijection. No unconditional H/O exclusion is asserted here.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 205 registered
check files and 2,201 standard-axiom dependency reports (6 compiled,
199 cached). The additions comprise 24 theorems, 3 definitions and 14
examples, including one continuity theorem in the existing candidate module.
All 426 frozen source/check/config files remained unchanged through the full
audit. Publication checksums and existing diagnostics passed. See the
[verification record](../../checks/kernel-lift-phase-identification-verification.json)
and [audit log](../../checks/kernel-lift-phase-identification-make-check.log).


## Phase-connection identification and a finite conjugator test

Status: `proved-conditional` for cross-family phase identification; proved for
proposals realizing the actual generated family. The H/O transport
identification remains `open`.

`PhaseConnectionIdentification.realized_quarter_phase` proves the actual
quarter response and its nonvanishing for any proposal realizing the SAME
`GeneratedSectionPresentations` family. It adds no scalar comparison or
spatial-decoder-continuity hypothesis. The actual evaluated finite sections
already supply the required identification.

For a different candidate presentation family, the new
`quarter_weight_of_candidate_limits` and `quarter_weight_of_candidate_realizes`
compare its original and phase-advanced outputs with the two actual finite
phase sequences. Continuity of the SAME candidate decoder at the two output
limits then proves d(y1) = i d(y0) and d(y0) != 0. The
`quarter_weight_of_identified_transport` specialization binds y1 = Ui(y0)
through the candidate's actual output equation. It does not substitute an
unidentified RKHS lift for that output transport. A concrete check derives
both scalar comparisons from the actual event-pair observation and its
continuous determinant decoder.

The transferred scalar weight alone is not a determinant identification.
`ScalarQuarterWeightAudit` uses the same kernel-preserving balanced matrices
Ui = diag(i,-i) and Uj = [[0,1],[-1,0]], but the scalar D(z)=z0. This is a
surjective complex-linear readout with D(Ui z)=iD(z) on every vector, although
det(Ui)=1. The conjugator reads the other coordinate, so no function f can
satisfy D(Uj z)=f(D(z)). On all eight quaternionic translates of x=(1,1),
|D|=1; nevertheless the j-multiplier is +1 at x and -1 at Ui x. This is a
diagnostic of the proposed implication, not a candidate for the full datum.

`FinitePhaseOrbitObstruction` removes the need to construct a global
character. Set

    a = D(x), b = D(Ui x), c = D(Uj x), d = D(Uj Ui x).

The two local quarter identities b=i a and c=i d, nonvanishing of a and c,
and the single comparison d a = c b are already contradictory. Quaternionic
inversion conjugacy supplies Ui Uj Ui x = Uj x, so c=i d follows from the
quarter law at Uj Ui x. The cross-product identity compares the conjugator's
scalar multiplier at only x and Ui x. No division, determinant of an RKHS
operator, spatial bijection, or all-input character is used.

The actual source construction supplies this local comparison:
`actual_readout_ratio` derives it from its produced-section transport, and
`finite_readout_ratio` proves it for four independently chosen allowed finite
expansions. `ratio_of_scalar_limits` transfers any calculated eventual
comparison to the four limits; `no_quarter_square_of_scalar_limits` applies
the contradiction directly there.

For an H/O candidate, the remaining calculation is to identify its j-action
on the two observed marker pairs with these SAME scalar stages. Its kernel
lift and an identified i-phase response do not alone establish that local
j-comparison. The generic `Realizes` interface supplies candidate-family
limits, not cross-family evaluated identities. The lack of such a supplier
in that partial interface is not a proof about all full-datum realizations.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 208
registered check files and 2,219 standard-axiom dependency reports
(5 compiled, 203 cached). The additions contain 18 theorems,
1 definition and 12 examples. All 432 frozen source/check/config files
remained unchanged; independent reviews, publication checksums and existing
diagnostics passed. See the
[verification record](../../checks/phase-connection-identification-verification.json)
and [audit log](../../checks/phase-connection-identification-make-check.log).

## Transported presentation limits and the four-marker comparison

Status: `proved-conditional` for candidate marker identification; proved
without a new transport-identity premise for finite expansions reindexed
by the SAME kernel automorphism. Universal H/O exclusion remains `open`.

The distinction between a finite section transport and its RKHS extension
can be removed by calculation. For one fixed exact kernel automorphism e,
let U_e be `KernelAutomorphismLift.lift e` and let

    x_k = sum_w c_k(w) k_w.

Its transported finite expansion is exactly

    sum_w c_k(w) k_(e w) = U_e x_k.

Consequently, x_k -> x in RKHS norm implies that these transported
expansions converge to U_e x. This is continuity of a fixed calculated
operator; no convergence of a separate family of operators is asserted.
`KernelAutomorphismPresentationLimits` also handles composed transports
and marker pairs. In particular, canonical transport by the same e on the
same scalar kernel does not require an additional identification axiom.

`PresentationMultiplierIdentification` supplies the requested limit wiring.
Four `StableAt` statements, or four actual outputs identified by `Realizes`,
and continuity of the same scalar decoder yield all four scalar limits.
An eventual finite product equation then gives

    D(d) D(a) = D(c) D(b).

Its actual-construction specialization calculates the finite product from
`FinitePhaseOrbitObstruction.finite_readout_ratio`, using four scalar
comparisons at s, t, V s, V t for the SAME actual full-state transport V.
Substituting a=x, b=Ui x, c=Uj x, d=Uj(Ui x) gives precisely the local
multiplier comparison needed by the existing finite-orbit obstruction.
No independent product hypothesis, global scalar character, determinant
of an RKHS operator, or scalar-surjectivity premise is added to that
specialization.

For varying finite transports V_k, the new `transported_scalar_limit`
uses only eventual agreement

    D(V_k x_k) = D(U x_k)

with one fixed continuous candidate transport U on the same sequence.
Together with x_k -> x and continuity of D at Ux, this gives
D(V_k x_k) -> D(Ux). Limit uniqueness alone cannot provide that agreement.

The two calculations have distinct domains. `finite_readout_ratio` uses
the actual produced-phase decoder and the constructed U(2) full-state
transport. A general kernel automorphism supplies an RKHS lift, but that
fact does not calculate its effect on the produced-phase decoder. What
remains is to calculate the same scalar readout on its reindexed retained
and produced event sections, or identify those four scalar values with
the actual finite construction. This is a local evaluated-content target,
not a requirement to identify every operator on the entire state space.

The topology is also explicit: `CandidateEventPhase.decode_continuous`
concerns pairs of already decoded labels in the finite real chart. It
does not prove continuity of the section-to-spatial-jet map for arbitrary
pointwise section limits. The actual finite phase is already exactly
calculated, so the actual-marker comparison theorem needs continuity only
of the candidate scalar readout at its four output limits.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 210
registered check files and 2,229 standard-axiom dependency reports
(1 compiled, 209 cached in the final frozen run). The additions contain
10 theorems and 10 examples. All 436 frozen source/check/config files
remained unchanged; independent review, publication checksums and existing
diagnostics passed. See the
[verification record](../../checks/presentation-multiplier-identification-verification.json)
and [audit log](../../checks/presentation-multiplier-identification-make-check.log).

## Actual phase input rigidity

Status: proved for the existing finite U(2) full-input action;
`proved-conditional` for the candidate extension obstruction. Universal H/O
identification remains `open`.

`ActualPhaseInputRigidity.transportState_injective` strengthens the existing
trivial-stabilizer calculation to injectivity of the whole-state orbit map:
for any valid carried frame s, transportState U s = transportState V s
implies U=V. The proof reads the anchor and phase fields of that same equality
and invokes the already calculated uniqueness of carried frame transport.
It has no extra condition on indexed sections or the internal kernel.

`eq_axisEmbedding_of_anchor_phase` proves the exact rigidity step:

    U e0 = e0,    det(U) delta = zeta delta,    |delta|=1
    imply U = diag(1,zeta), for U in the actual U(2) transport group.

`axis_transport_eq_iff` identifies the corresponding whole-state condition:
the complete axial packet (including all indexed content) is carried from
phase delta to phase zeta*delta if and only if U=axisEmbedding zeta.
Thus the forward implication does not merely infer determinant equality;
it identifies the same finite matrix. The reverse implication uses the
actual full-packet transport calculation.

`no_inverting_pair_of_phase_packet_transport` applies that result with
zeta=i. If Ui,Uj belong to the actual finite transport group, their
quaternionic inversion relation is incompatible with Ui taking the input
packet to its specified i-advanced phase packet. The latter destination
forces Ui=diag(1,i), while inversion conjugacy forces its determinant square
to be one. No separate quarter-output weight or scalar-stage hypothesis is
needed once this whole-input equality is established.

The remaining candidate obligation is that whole-input identification (or
the weaker already sufficient decoded quarter-orbit agreement), with both
transports represented in the same actual group. The concrete
GlobalReturnSuccessor.State has a phase field, and its transportState
calculates how that field transforms. The generic ClosureProposal takes
State as a type parameter; specializing that parameter does not add a
candidate group action or an intertwining equation to Analytic.Realizes.
Realizes identifies the output of the presentation family at each given
input; it does not identify a candidate input symmetry with phaseCurve.
This observation locates a missing formal connection rather than asserting
that no such connection can follow from the complete reproductive datum.

Uniqueness inside U(2) is also distinct from uniqueness of a unitary on the
whole RKHS. The determinant used here belongs to the finite represented
transport. Taking determinants of a quaternionic conjugacy relation on the
full RKHS requires first proving that relation restricts to this same
finite carrier. Equality on two marker sections alone does not supply that
invariant-carrier identification.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 211
registered check files and 2,233 standard-axiom dependency reports
(3 compiled, 208 cached). The additions contain 4 theorems and 4 examples.
All 438 frozen source/check/config files remained unchanged; independent
review, publication checksums and existing diagnostics passed. See the
[verification record](../../checks/actual-phase-input-rigidity-verification.json)
and [audit log](../../checks/actual-phase-input-rigidity-make-check.log).

## Phase input limits and the section carrier

Status: the actual whole-input continuity and the finite section-independence
calculation are proved. Identification of a candidate phase action and an
invariant finite carrier for its other symmetries remain `open`.

`ActualPhaseInputContinuity.continuous_phaseCurve` proves joint continuity
in the whole state and the real phase parameter, using `ActualStateTopology`.
Consequently, if s_j -> s and t_j -> t, then

    phaseCurve(s_j,t_j) -> phaseCurve(s,t).

`phaseCurve_limit_unique` identifies any second limit of this SAME sequence
with that calculated whole-state destination. The topology retains the
kernel, anchor, phase, and all indexed content. This supplies the actual
continuity calculation; identifying a candidate's phase input with these
stages is still required. Neither continuity nor `Realizes` identifies two
independently specified input actions.

The proposed restriction of an RKHS lift to a two-dimensional section span
is false for the actual kernels. `KernelSectionCarrierAudit` calculates
the degree-three kernel matrix on the three labels 0, e0/2, e1/2:

    G = [[1,1,1], [1,d,1], [1,1,d]],
    d = 125/64 (compact), 64/27 (noncompact).

Its determinant is respectively 3721/4096 and 1369/729, both strictly
positive. The module proves that the three section functions are linearly
independent, including after restricting their evaluation domain to the
interior unit ball. Thus this diagnostic uses the literal kernels on valid
interior points; it does not posit a different operator or a full-datum
counterexample. The closed span of all evaluation sections is the full
RKHS, as used in `KernelSectionExtension`'s density proof, not the label
space. A separate check shows that the nonzero origin section has zero
decoded spatial label.

A possible finite carrier is the first-jet image `range (jetMap 3)`.
`KernelJetCarrier.jetMap_injective` and
`KernelSectionTransport.pullback_jet` already identify and transport it
for the actual finite matrix pullbacks. These are pointwise function
identities. To obtain a restriction of an arbitrary candidate RKHS lift,
one must prove that it preserves this sector, or construct a bounded jet
decoder and prove preservation of its kernel so the lift descends to a
finite quotient. The boundary tangent covector's horizontal nullspace is
a different nullspace and cannot supply this step. No RKHS-norm
differentiability of sections is inferred here.

There is also an alternative to choosing the first-jet sector, now formalized
in `CompactCubicSections` and `CompactCubicTransport` below.
Expanding the literal compact cubic kernel gives the ten
monomials z0^a z1^b with a+b <= 3. The actual unweighted quarter-input
pullback is f(z0,z1) -> f(z0,-i*z1). Its eigenvalues (-i)^b have multiplicities
4,3,2,1, so its trace is 2-2i and its inverse has trace 2+2i. They cannot be
conjugate as complex-linear operators on that full compact section space.
This provides a potential obstruction without a two-dimensional restriction.
It still requires identifying the candidate quarter action with this
actual input action. If the compact space is only a sector of a larger
representation, its preservation must also be proved. The calculation
concerns the input phase lift, not the shared successor return.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 213 registered
check files and 2,242 standard-axiom dependency reports (4 compiled, 209
cached). The additions contain 9 theorems and 7 examples. All 442 frozen
source/check/config files remained unchanged; independent review,
publication checksums and existing diagnostics passed. See the
[verification record](../../checks/phase-input-carrier-verification.json)
and [audit log](../../checks/phase-input-carrier-make-check.log).

## Full compact cubic section obstruction

Status: proved for the actual unweighted compact quarter-phase input on
the entire existing compact section carrier. Identification of this action
with a proposed H/O quarter symmetry remains a separate construction task.

`CompactCubicSections.kernelSection_eq_synthesis` expands the literal
compact kernel (1 + z0*conj(w0) + z1*conj(w1))^3 in the ten monomials
z0^a z1^b, a+b <= 3. Their ordered coefficients have the calculated
multinomial weights 1,3,3,1,3,6,3,3,3,1. An explicit rational interpolation
inverse at the ten points (a/8,b/8) proves coefficient injectivity.
All ten points lie in the unit ball; the largest squared radius is 9/64.

`probe_sections_span_eq`, `kernel_sections_span_eq`, and
`interior_sections_span_eq` prove that these ten actual kernel sections,
all compact kernel sections, and the compact sections with interior labels
generate exactly the same space. `sectionSpace_finrank` derives its complex
dimension ten; `sectionSpace_closed` proves closedness in the pointwise
function topology. Thus the finite carrier is a conclusion of the literal
kernel calculation, not a supplied subspace or a first-jet truncation.

`CompactCubicTransport.quarterInput_eq_sectionTransport` and its inverse
counterpart identify both operators with the existing constructor's
`sectionTransport true` on `GlobalReturnSuccessor.sectionSpan true`.
For the actual input matrix diag(1,i), pullback is

    T f(z0,z1) = f(z0,-i*z1).

Its action on z0^a z1^b is multiplication by (-i)^b, with multiplicities
4,3,2,1. The intrinsic linear-map traces on the full section carrier are

    trace(T) = 2-2i,       trace(T^-1) = 2+2i.

The coefficient determinant is -1, not the label determinant i. It cannot
distinguish the inverse, whereas the trace does.
`no_inverting_conjugator` rules out every invertible complex-linear J on
this whole space satisfying J T J^-1 = T^-1. The direct endpoint
`no_actual_sectionTransport_inverter` accepts J on the existing
`GlobalReturnSuccessor.sectionSpan true` and the pointwise relation

    J (sectionTransport true Ui f) =
      sectionTransport true Ui.conjTranspose (J f),
    Ui = axisEmbedding iCircle.

No two-dimensional section carrier, scalar decoder, or first-jet invariance
is assumed. The tests include a polynomial with all ten coefficients,
opposite phases on z1 and z1^3, and inverse restoration of arbitrary
sections. They also calculate trace zero for the balanced order-four label
action diag(i,-i), which is distinct from this phase input and does not
trigger the trace mismatch.

This is an algebraic statement about the entire actual compact section
span, with its pointwise topology; it does not assert a new Hilbert-space
construction. Application to a candidate requires its proposed inversion
relation to use this same compact input action. If the compact carrier is
only a sector of a larger representation, that sector's preservation must
be established. The result concerns complex-linear maps and the unweighted
input phase lift, not the shared successor return or an unspecified
anti-linear or weighted transport.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 215 registered
check files and 2,266 standard-axiom dependency reports (4 compiled, 211
cached). The additions contain 24 theorems and 13 examples. All 446 frozen
source/check/config files remained unchanged; independent review,
publication checksums and existing diagnostics passed. See the
[verification record](../../checks/compact-cubic-verification.json)
and [audit log](../../checks/compact-cubic-make-check.log).

## Identifying the compact phase action from presentations

The next calculation separates three issues that previously appeared in one
candidate identification premise: constructing a carrier action, identifying
the actual phase action from produced content, and testing a required
noncomplex symmetry against the same scalar kernel.

`CompactCubicKernelLift` constructs inverse pullback on the entire compact
cubic section space from a bijection of labels preserving the literal scalar
kernel. Its section law and finite-expansion action are calculated. In
particular complex linearity and invariance of this full carrier are derived;
they are not additional properties demanded of an independently supplied
RKHS operator. Label inversion relations pass to these constructed lifts.
The ten interior probe sections determine every linear operator on this
space. Agreement of a candidate quarter action with the actual quarter action
on those ten labels therefore suffices for the trace obstruction.

This reduces operator identification to concrete finite comparisons. It does
not make them consequences of convergence for an unrelated presentation
family. The DRK source explicitly requires candidate presentation
identifications to be established independently of agreement of limits
(`papers/distinguished-reproducing-kernel/tex/main.tex`, lines 314–339).
The local source companion to the published FPL paper introduces the complex phase operator after
field selection, not as a field-neutral input (lines 558–562 of
`papers/no-free-parameters/tex/no-free-parameters-hybrid.tex`). Neither source
identifies every candidate compact dual with this CP2 cubic section space.

`CompactCubicPhaseIdentification.packet` retains those ten interior sections
in one literal admitted whole state. Its input content and its actual
produced content both span the entire compact carrier. The latter conclusion
is derived from the same state-generated unitary return; it does not assume
a full-rank decoded frame. For any proposal realizing the existing generated
presentation family, `realized_quarter_content` identifies all ten section
outputs under the actual quarter input. A complex-linear operator agreeing
with these ten pairs is uniquely the actual full-carrier quarter transport.
For a representation of the genuine unit-quaternion group, its inversion
relation follows from the group law and contradicts this identification.

The ten candidate action comparisons remain explicit. Also, the probe packet
contains nonaxial sections: `quarterPacket` transports the complete input,
including these sections. It must not be confused with varying only the phase
field of a fixed-content axial packet, or used as an anchor-stabilizer-fixed
input in a separate symmetry argument.

## Direct compact-kernel extension tests for H and O

Status: proved impossibility of specified exact scalar-kernel extensions;
universal H/O classification remains open.

`QuaternionicCompactPhaseAudit` uses simultaneous inner conjugation by the
unit quaternion j. This is an involutive real-linear isometry and an
automorphism of the full vector-valued boundary bracket. It preserves the
explicit complex two-coordinate slice, acting there as complex conjugation.
It inverts the quarter action that restricts to the actual `axisEmbedding
iCircle`. This conjugation action is different from left multiplication by j
on the second quaternionic coordinate, which moves the chosen slice.

`OctonionicCompactPhaseAudit` constructs a quarter rotation and an inverter
as genuine automorphisms of the existing Fano product. It proves preservation
of the real metric, the cross product, and the ordered boundary bracket,
together with the fourth-power, involution, and inversion identities. The
real four-plane

    slice(z0,z1) = Re(z0) + Im(z0)e0 + Re(z1)e1 + Im(z1)e3

is injectively embedded, without being assumed to cover all octonions. The
quarter restricts exactly to diag(1,i); the inverter restricts to complex
conjugation. No group law on the unit octonion sphere is used.

For both reference symmetries, the same two interior labels z=(i/2,0) and
w=(1/2,0) give

    K+(z,w) = 13/16 + 47i/64,
    K+(conj(z),conj(w)) = 13/16 - 47i/64.

The nonzero defect is exactly 47i/32. Thus a complex scalar kernel on either
larger real carrier cannot simultaneously restrict to this literal compact
cubic kernel and be exactly invariant under the calculated inverter.
`QuaternionicCompactPhaseAudit.no_invariant_kernel_extension` and
`OctonionicCompactPhaseAudit.no_invariant_compact_extension` express this
contradiction directly. They require neither an onto slice chart nor an
assumed complex-linear symmetry lift nor a scalar phase decoder.

These tests establish more than a failure to find an intertwiner: the
specified scalar-kernel extension itself is impossible. The remaining
classification obligation is to derive that same compact restriction and
exact scalar-value symmetry requirement for every H/O candidate from the
full reproductive datum. Real metric preservation and conjugated-value
kernel transport do not supply exact scalar invariance. This does not treat
the existing complex constructor as a field-neutral definition of all
candidates.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 219 registered
checks and 2,312 standard-axiom dependency reports (1 compiled and 218 cached
in the final audit). The additions contain 46 public theorems and 25 examples.
All 442 prior frozen files outside the umbrella import and check-registration
edits remained unchanged; publication checksums, independent review, and
existing diagnostics passed. See the
[verification record](../../checks/compact-phase-identification-verification.json)
and [audit log](../../checks/compact-phase-identification-make-check.log).

## Deriving scalar transport from the full datum: normalization and conjugation

Status: a multiplier-removal theorem and whole-construction transport are
proved. A universal compact cubic restriction and a universal complex-linear
transport category remain open.

The original DRK manuscript tests exactness after the prescribed
normalizations and representation identifications (main.tex, lines 264–269).
Its analytic specification requires those identifications independently of
agreement of limits (lines 314–350). Its complex positive holomorphic
representation is a conditional candidate form (lines 395–418), not a
derivation of a universal cubic kernel. The local source companion to the
published FPL paper introduces complex phase after field selection
(no-free-parameters-hybrid.tex, lines 558–562). Thus this boundary is present
in the mathematical source, not just the opaque Lean `ClosureProposal` API.
None of these observations proves that a future derivation from the full
joint datum is impossible.

`CompactKernelTransportNormalization` eliminates one actual transport
obligation. Suppose the same kernel satisfies K(x,o)=1, f(o)=o, and its
prescribed complex-line transport is

    K(f(x),f(y)) = a(x) conjugate(a(y)) K(x,y).

Setting y=o forces a(x) conjugate(a(o))=1. Consequently a(x)=a(o),
a(o) conjugate(a(o))=1, and every pair multiplier is one. Exact scalar
invariance follows, without assuming nonzero weights, positivity,
continuity, or bijectivity. The remaining constant unit phase need not be
one. The reverse and inverse multiplier conventions give the same result.
For the normalized compact cubic, no such multiplier can compensate
coordinate conjugation. This strengthens the previous bare-kernel test
within the specified complex-linear line convention.

The scalar-conjugating alternative must be calculated separately:

    K(conjugate(z),conjugate(w)) = conjugate(K(z,w)),
    J f(z) = conjugate(f(conjugate(z))).

`CompactCubicSemilinearTransport` constructs J on the entire derived
ten-dimensional compact section space and identifies it with the existing
function involution. It is real-linear, conjugate-linear over complex
scalars, and satisfies J quarterInput J = inverse(quarterInput). It is
provably not complex-linear. This does not contradict the earlier
complex-linear trace obstruction and does not construct a quaternionic
group representation.

`ActualReproductiveConjugation` checks this on the whole actual reproductive
construction, for both compact and noncompact signs. Its transformation C
conjugates the internal kernel in both labels and values, the carried
phase, the anchor, and all section content. It derives

    companion(conjugate(delta),conjugate(u)) = conjugate(companion(delta,u)),
    Q(C(s)) = conjugate(Q(s)),
    successor(C(s)) = C(successor(s)).

The same statement holds for the pair-valued action and every recursive
history. Admission is preserved. The phase reconstructed from literal
consecutive sections satisfies decode(eventData(C(s))) =
conjugate(decode(eventData(s))). Every allowed finite expansion has the
calculated output covariance, and any realization of that same presentation
family inherits it. No derivative is moved through a presentation limit.

This is a representation calculation on the existing constructed branch,
not a hypothetical model of only the reduced closure interface and not an
H/O realization. It demonstrates why preservation after identifications
does not by itself mean bare scalar invariance in every coordinate
description. To apply the H/O extension tests universally, the proof still
has to derive the specific compact restriction (or a sufficient local
nonreal scalar witness) and which required candidate symmetries act
complex-linearly on that same scalar carrier. Ordinary complex multipliers
at the fixed normalized base are now discharged; scalar conjugation is not.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 222 registered
checks and 2,343 standard-axiom dependency reports (5 compiled, 217 cached).
The additions contain 31 public theorems and 21 examples; no new axioms or
`sorry` were introduced. Publication checksums and all existing diagnostics
passed, as did independent review of the claims and transport categories.
See the [verification record](../../checks/full-datum-kernel-transport-verification.json)
and [audit log](../../checks/full-datum-kernel-transport-make-check.log).

## Full-group square obstruction and the actual three-section phase

The conjugating inverter in the preceding audit does not extend automatically
to the full candidate symmetry group. `QuaternionicInverterSquare` and
`OctonionicInverterSquare` calculate genuine product-preserving roots of the
respective inverters. On the displayed complex slice, the square of each
root is coordinate conjugation. The quaternionic construction uses a slice
inside one quaternion, so it also applies with one quaternionic horizontal
coordinate.

`KernelTriplePhase` removes endpoint multipliers using the normalized
three-section observable

    T_K(x,y,z) = K(x,y) K(y,z) K(z,x) / (K(x,x) K(y,y) K(z,z)).

A weighted complex-linear scalar transport fixes this observable; a
weighted conjugating transport conjugates it. In either case the square of
the same transport fixes it. `KernelTriplePhaseVariation` proves that a
root whose square reverses a marker curve makes its imaginary response even,
and hence gives zero first derivative at the fixed parameter.

`ActualKernelTriplePhase` calculates the observable from the kernel in the
actual renewed state and its half-radius phase markers. Its imaginary first
derivatives are -192/625 on the compact branch and -27/64 on the noncompact
branch. These are nonzero; the logarithmic phase derivatives are -3/5 and
-1, respectively. The calculation identifies the renewed kernel first and
does not differentiate an unspecified presentation limit.

`PrimitivePhaseExtensionObstruction` combines these calculations. H/O
exclusion now needs only identification of this one imaginary scalar curve,
rather than equality of the entire compact kernel. The same scalar carrier,
weighted scalar transport under the required root, and this candidate-to-
actual observable identification remain explicit hypotheses.

`GeneratedScalarTransportSquare` also proves the intrinsic algebraic
statement: any real-algebra endomorphism of the same Euler-generated scalar
algebra squares to the identity. It uses the established negative quadratic
and `C7Euler.generatedComplexEquiv`, without assuming a complex ambient
manifold or response exhaustion. It does not prove that candidate transport
preserves that same generated scalar algebra rather than moving it.

Separately, `CompactCubicQuaternionicObstruction` calculates the unique +i
eigenline of the actual unweighted quarter input on all ten compact cubic
sections. Quaternionic inverse conjugacy and the square relation cannot both
hold with a complex-linear or conjugate-linear j action. This theorem is
specific to that unweighted input action; a different line-bundle lift must
be calculated separately.

Validation before the document-driven additions: `DRK_LEAN_CHECK_JOBS=4 make
check` passed with 230 registered checks and 2,412 standard-axiom dependency
reports (10 compiled, 220 cached). These eight modules add 69 public theorem
reports and 50 examples. No new axioms or `sorry` were introduced. See
[the verification record](../../checks/primitive-phase-square-verification.json)
and [the audit log](../../checks/primitive-phase-square-make-check.log).

## Review of the compact-dual frame-metric document

Source reviewed: the 18-page PDF supplied as `document (2).pdf`, titled
*What the compact dual produces: a frame metric, curvature, and a kinetic
operator*, dated October 10, 2026. SHA-256:
`2cff8cf101097cc040cbb138076462ad5f2675f4d9dbebbd615c9654c2d67a65`.
Its CH2/CP2 geometry is the starting candidate, not a field-neutral
classification conclusion. Mathematical pages 6, 8, 9, 10 and 11 were also
visually inspected. The existing exact rational checks
`check_carried_frame_metric.py` and `check_compact_dual_faces.py` passed;
these executable checks are distinct from Lean proofs.

### The ten-dimensional object and its actual action

Pages 8–10 identify the full compact carrier as
`H^0(CP2,O(3)) = Sym^3((C^3)^*)`, of complex dimension ten. Under U(2) it
decomposes as `1_6 + 2_3 + 3_0 + 4_-3`. Its irreducible SU(3) action has only
scalar complex-linear commutants. This excludes an additional nontrivial
commuting SU(2) on that same carrier; it does not exclude arbitrary H/O
geometry or a different, larger carrier.

Two actions must not be conflated. The paper's fixed return Q is in SU(2);
its cubic action has eigenvalue multiplicities `(1:2, -1:2, i:3, -i:3)` and
already admits quaternion-group actions through SU(2). Our quarter-phase
input is `V=diag(1,i)`. Its unweighted pullback has multiplicities
`(1:4, -i:3, -1:2, i:1)` and is the input used by
`CompactCubicQuaternionicObstruction`.

Page 9, equations (47)–(49), includes the kernel-line character in the full
U(2) action. For the same affine V, its canonical compact lift is
`i * quarterInput`, and its noncompact lift is `-i * quarterInput`.
The compact lift therefore has multiplicities `(i:4, 1:3, -i:2, -1:1)`;
the odd imaginary-eigenspace argument for the unweighted action cannot be
transferred unchanged. The normalized three-section observable avoids this
ambiguity because all endpoint line weights cancel.

Pages 10–11 also identify the ten-dimensional space as the kernel of the
O(3)-twisted canonical spin-c Dirac operator. Its determinant line is O(9)
and its index is ten. This is a second realization of the same carrier, not
a second independent ten-dimensional restriction. To use an index
obstruction on another compact base one would have to preserve the twisting
data and chirality/index, not merely the number of zero modes.

### A new global obstruction: the kernel line on the compact base

Equations (16) and (26), pages 4–6, give the actual kernel line metric,
connection and curvature:

    h_K = K(z,z)^(-1),   A_K = -partial log K(z,z),
    i F_K = (3/2) omega_X,   L_K = O(3) on CP2.

With the paper's holomorphic sectional curvature +1 normalization, a
projective line has area 4 pi. Thus

    (1/(2 pi)) integral_CP1 i F_K = 3.

Both quaternionic projective space HP^m and the Cayley plane OP2 have zero
second cohomology with integer or mod-two coefficients. Their cell
dimensions are respectively 0,4,...,4m and 0,8,16. Consequently no complex
line bundle on either base can restrict to O(3) on a projective line.
There is an obstruction even without a chosen complex orientation: for
any real rank-two bundle E on either base and any map j:CP1 -> X,

    j^* w2(E) = 0,
    w2(O(3)_real) = c1(O(3)) mod 2 != 0.

Thus `j^* E = O(3)_real` is impossible. Allowing conjugate-linear fiber
identifications does not remove this obstruction.

The exact remaining construction supplier is that the **same real
rank-two kernel bundle descends over the candidate's compact base**, with
this odd-degree restriction. A pointwise phase plane or a bundle only over
a frame/twistor space does not establish base descent. A larger bundle can
also absorb additional summands, so its rank cannot be silently changed.
Nonzero local curvature alone is insufficient: a trivial line bundle may
have nonzero exact curvature. These characteristic-class statements have
been checked in the literature; they are not yet formalized in this Lean
repository.

Sources: [Hatcher, Algebraic Topology, p. 222](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
[Lackmann, section 3.3](https://arxiv.org/pdf/1909.07047), and
[Hatcher, Vector Bundles and K-Theory, Proposition 3.8](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf).

### A local bridge from the paper to the existing phase witness

The unitary-gauge connection has angular readout

    Im A_K(z)[v] = -3 Im(z^dagger v) / (1 + epsilon |z|^2).

For a unit produced anchor q, setting z=q/2 and v=iq/2 gives
`-3/(4+epsilon)`: precisely -3/5 and -1, the logarithmic phase derivatives
already calculated in `ActualKernelTriplePhase`. This identifies a useful
local quantity to derive from candidate evaluation stages. It does not by
itself prove that every candidate has this same scalar curvature or a
global degree-three kernel line.

The two local calculations suggested by the document are now formalized:

- `CompactKernelChartTransition` homogenizes all ten coefficients of the
  already proved compact carrier and recovers every actual affine section.
  On the overlap it proves `f0(x)=x^3 f1(1/x)` and the corresponding
  two-endpoint kernel transformation. The inverse cocycle and the exact
  circle value `exp(3it)` follow. This is an algebraic transition calculation,
  not yet a formal winding-number or Chern-class theorem.
- `ActualKernelChernJet` evaluates the explicit unitary-frame coefficient
  from the Hermitian pairing and the unit produced anchor, then identifies
  it with the derivative of the actual normalized triple. Its coefficient
  is a local formula; this module does not formally construct a connection
  by differentiating a bundle metric.

Eight chart-transition theorems and six connection-jet theorems compile,
with twelve examples and only standard axioms. Independent review checked
the chart conventions, both kernel signs, the logarithmic derivative
orientation, and the distinction between these local results and global
compact-base descent.

Full validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 232 registered
checks and 2,426 standard-axiom dependency reports (4 compiled, 228 cached).
Publication checksums and all existing diagnostics passed. See
[the verification record](../../checks/compact-kernel-bundle-review-verification.json)
and [the audit log](../../checks/compact-kernel-bundle-review-make-check.log).

### Kernel-derived connection and the actual relative scalar action

`KernelPhaseConnection.coefficient` now derives the local coefficient from
real directional derivatives of the same two-point kernel:

    A_K(x)[v] = (D_2 K(x,x)[v] - D_1 K(x,x)[v]) / (2 K(x,x)).

The generic base is a real normed space; no complex structure on that base
is needed. A single complex scalar value line remains explicit. Hermitian
symmetry supplies one slot derivative from the other.
`actual_coefficient_eq` proves equality with the previously calculated
Hermitian-pairing formula on every regular actual chart.
`actual_marker_coefficient` and `actual_triple_derivative` identify it with
the actual logarithmic triple-phase derivative: -3/5 on the compact face
and -1 on the noncompact face. This is a local directional coefficient,
not yet a global bundle connection or curvature theorem. Checks include a
positive real feature kernel with zero coefficient and a pure endpoint-phase
kernel with nonzero coefficient but trivial normalized triple.

`KernelTripleTransportReconstruction` reconstructs scalar transport from
the complete anchored normalized triple observable. In the actual origin
gauge, `K(x,0)=K(0,x)=1`,

    T_K(x,0,0) = 1/K(x,x),
    T_K(x,y,0) = K(x,y)/(K(x,x)K(y,y)).

Preservation of the first expression recovers the diagonal, and preservation
of the second recovers every scalar kernel value when diagonals are nonzero.
The module also proves the conjugating version and shows either uniform
category has an ordinary square. No endpoint multiplier or Hilbert operator
is supplied. However, preservation of the complete anchored observable is
equivalent to scalar kernel preservation in this gauge, not an independently
weaker necessity theorem for H/O. Preserving absolute values is insufficient.

`ActualRelativeScalarReadout` identifies the correct actual phase matrix.
If `C_s(t)` compares the two actual successor generators along the carried
phase curve, then on the entire actual radial/phase plane

    C_s(t) v = exp(it) v,
    actualJet_s(C_s(t) v) = exp(it) actualJet_s(v).

The jet is that of the literal produced marker, with its original scale.
Its already proved bijection conjugates the relative quarter to scalar i,
and two relative quarters give -I. The marker and its probe are held fixed
in this rotating-argument formula; it is not simultaneous transport of both
slots of an invariant kernel.

Three objects remain distinct: the coherent kernel line over the compact
spatial base, the radial/phase plane over the anchor direction, and the real
algebra generated by a one-step return. The relative comparison acts as i on
the second object. The one-step return sends the produced anchor horizontally
to the negative entering anchor; its algebra is not the kernel scalar line.
Furthermore, a continuous globally scalar kernel canonically trivializes
its nonzero coherent lines through its sections. The nontrivial cubic chart
law instead concerns local representatives of the kernel bundle.

These calculations discharge the local derivative-formula and relative
scalar-readout identifications within the actual construction. They do not
yet prove that the same real rank-two bundle descends over an H/O compact
base, or that every required H/O transport preserves the anchored complex
triple family. These remain upstream obligations.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 235 registered
checks and 2,447 standard-axiom dependency reports (5 compiled, 230 cached).
The three modules add 21 public theorem reports and 20 examples. Independent
review checked derivative signs, both branches, the actual relative matrix,
raw jet scales and transport categories. See
[the verification record](../../checks/kernel-connection-descent-verification.json)
and [the audit log](../../checks/kernel-connection-descent-make-check.log).

### Elementary compact-overlap obstruction from one actual section

The document's cubic bundle restriction now has a Lean obstruction that
does not require a characteristic-class library. `QuaternionicCircleContraction`
constructs the explicit closed-loop contraction

    H(s,t) = cos(pi s/2) exp(it) + sin(pi s/2) j.

Its quaternion norm is one, its initial loop is the existing complex unit
circle, and its final loop is constant j. The common loop base point is
allowed to move. `CubicTransitionNoExtension` proves that a continuous
nowhere-zero scalar function on these quaternionic units cannot restrict
to `exp(i*n*t)` for any nonzero integer n. The proof normalizes the moving
base value and applies the exponential covering's homotopy lifting theorem:
the putative contraction would identify logarithmic endpoints separated
by `2 pi n i`. No group-character or supplied winding obstruction is used.

`OctonionicCircleContraction` embeds that exact quaternion slice into the
existing real Fano carrier, with i,j,k on axes 0,1,3. It proves continuity,
injectivity, nonvanishing and equality with the already audited compact
slice. Composing with this embedding gives the same obstruction on the
punctured octonion overlap. No group structure on unit octonions is invoked.
The complex circle here is a circle of chart POINTS, not an identification
with the earlier full-state quarter-phase ACTION.

`CompactCubicOverlapObstruction` then calculates the actual section needed
for the contradiction. The origin kernel section `K_3(z,0)=1` belongs to the
full ten-dimensional compact carrier. Its homogeneous representative is
`Z0^3`, so its two chart coefficients are `1` and `y^3`. Any continuous
invertible REAL two-dimensional transition tau transporting those same
coefficients must satisfy, on the complex equator,

    tau(zeta)(zeta^(-3)) = 1,
    g(zeta) := tau(zeta)^(-1)(1) = zeta^(-3).

Invertibility makes g nonzero; continuity of the inverse transition makes
g continuous. Its nonzero weight -3 contradicts the calculated contraction.
The final endpoints are `no_real_transition_for_origin_section` and
`no_octonionic_real_transition_for_origin_section`.

This is stronger than the earlier scalar-character test: the transition
need not be a homomorphism, unitary, or complex-linear. A single actual
section suffices, without preserving the entire ten-dimensional action.
Changing coefficient/frame orientation changes degree 3 to -3 and does not
avoid the obstruction. General nonzero degrees are covered by the scalar
topology theorem, not only odd degrees.

To apply this to an H/O candidate, the remaining construction obligation is
to derive its same continuous rank-two transition on the COMPACT BASE and
identify this actual section's two coefficients. A frame-space transition,
a larger-rank bundle, or a distinct kernel restriction does not supply that
object. Quaternionic projective spaces contain the coordinate HP1 with
two quaternionic affine charts; the Cayley plane contains the coordinate
OP1 with octonionic inverse-coordinate charts. The complex slices recover
the two CP1 charts (for the octonionic atlas, see
[Lackmann, sections 3.1–3.2](https://arxiv.org/pdf/1909.07047)). Those base
atlases and the full-datum descent have not themselves been formalized here.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 239 registered
checks and 2,472 standard-axiom dependency reports (1 compiled, 238 cached
in the final audit). The four overlap modules add 25 public theorem reports
and 23 examples. Checks include zero weight, a filling that crosses zero,
moving loop base points, both degree orientations, and the actual origin
section. The initial audit caught check-file style lints; these were fixed
before the full successful rerun. No axioms or `sorry` were added. All source
checksums and existing diagnostics passed. See
[the verification record](../../checks/compact-cubic-overlap-verification.json)
and [the final audit log](../../checks/compact-cubic-overlap-make-check.log).

### Evaluation quotients and adjoint compatibility

`CompactCubicEvaluationFiber` derives the actual value fiber from the full
ten-dimensional compact section carrier S, regarded over the reals:

    F_x = S / ker(evaluation_x).

Actual constant sections make evaluation onto in the first affine chart;
the actual Z1^3 section does so in the second chart, including its origin.
The first isomorphism theorem calculates real dimension two for both
quotients. This does not choose an invariant plane inside the section space.
The calculated cubic coefficient identity holds for every section, so the
chart evaluations have the same nullspace on their overlap. Their quotient
equivalences construct a unique invertible real-linear transition, whose
calculated value is a -> x^3 a. Complex linearity of a proposed transition
is not required: identifying all actual evaluations forces this law.
The actual inverse pullback also transports these nullspaces to the moved
evaluation points.

These are actual local fibers and their actual overlap. Identifying a
different candidate's compact-chart evaluations with the same quotients
remains an obligation. Preserving the full carrier's Hilbert Gram form
does not itself identify the nullspace of evaluation at a specified point.

`ReproductiveAdjointCovariance` examines a complementary bridge over real
Hilbert spaces with arbitrary real value spaces. For evaluation E, its
local energy G=E*E is self-adjoint and ker G=ker E. Covariance U* G_y U=G_x
identifies evaluation norms and constructs a quotient transport. Calculated
evaluation naturality with an isometric value transport supplies this
identity without imposing a scalar field or value-fiber rank. For a
differentiable flow starting at I and preserving a fixed G, differentiation
gives Q*G+GQ=0. With Q*=-Q this becomes GQ=QG, so the generator preserves
the evaluation nullspace. A moving evaluation point requires its prescribed
identification first; its derivative is not discarded.

The user clarified that the proposed self-adjoint object was the associated
Hamiltonian H, rather than G. For U(t)=exp(tQ)=exp(-itH), H=iQ makes H*=H
equivalent to Q*=-Q. Complex-linear covariance also transfers between them.
The real-start identification remains substantive: the negative quadratic
constructs J=Q/omega and R[Q] isomorphic to C, but does not identify J with
ambient multiplication by i or exhaust the response by one complex orbit.
The local energy bridge is useful separately; it does not turn the two
adjoint formulations of the same generator into independent restrictions.

Determinant return and exact, nonprojective kernel reproduction remain part
of the SAME joint calculation. For the calculated return R=aI+bQ with real
coefficients, Q*=-Q gives R*R=a^2 I-b^2 Q^2: the adjoint cross terms cancel.
Exact kernel return gives R*R=I, and b nonzero forces the scalar square.
A determinant-one differentiable flow supplies trace Q=0. These existing
bridges must use the same actual generator, retained finite-return formula,
kernel and normalization; neither an arbitrary exponential nor weighted
projective reproduction supplies that formula. The adjoint-only calculation
is not a counterexample to this full conjunction and does not close H/O
exclusion by itself.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 241 registered
checks and 2,492 standard-axiom dependency reports (3 compiled, 238 cached,
26.0 seconds for the final Lean audit). These two modules add 20 reports
and 14 examples. Independent review passed, with no new axioms or `sorry`.
Two check-example elaboration issues were repaired before the successful
full rerun. See [the verification record](../../checks/evaluation-adjoint-verification.json)
and [the full check log](../../checks/evaluation-adjoint-make-check.log).

### Scalar rigidity from the same evaluation-adjoint family

The latest calculation retains exact, nonprojective reproduction, adjoint
cancellation and determinant return on the same constructed action. It does
not replace that conjunction with global norm preservation. The new local
object is the family G_z = E_z* E_z, where E_z is actual section evaluation.
Covariance transports G_z to the moved evaluation point; it does not require
each G_z to commute with a return that moves z. The associated Hamiltonian
H=iQ remains distinct from these positive local energy operators.

`CompactCubicQuotientMetric` derives the full cubic coefficient metric from
the literal kernel. All ten monomials remain, with energy
sum |c_i|^2 / w_i for the already calculated multinomial weights w_i.
Its evaluation quotient has attained minimum energy |a|^2/K_3(z,z).
The second homogeneous chart is computed through the actual coefficient
permutation, including its origin. The x^3 transition is an isometry for
these quotient metrics; normalization leaves (x/|x|)^3 and hence exp(3it)
on the equator. It does not erase the cubic winding obstruction.

`CompactCubicEvaluationAdjoint` identifies the operator f -> f(z) k_z
with E_z* E_z in this same metric, both over C and after restriction to R.
The real value target is the full two-dimensional real C plane, not a
selected real contact component. Its positivity and its precise evaluation
nullspace are calculated. No independent metric or measure repairs the
return.

`CompactCubicEvaluationCommutant` calculates the real common commutant of
all these operators. At the normalized origin, k_0=1. Commutation makes a
real operator induce the SAME real map A:C->C on every C k_z. The actual
nonreal kernel value K_3((i/2,0),(1/2,0))=13/16+47i/64 then forces
A(c)=A(1)c. All actual sections span the complete ten-dimensional carrier,
so the original operator is one complex scalar on that entire carrier.
No invariant phase line or complex-linearity hypothesis is supplied.

`KernelEvaluationCommutant` removes the finite-carrier restriction. In any
complete scalar complex RKHS with a normalized origin and a nonreal kernel
value, the same commutation calculation yields (Tf)(z)=A(f(z)) at EVERY
point. RKHS function injectivity gives T=aI on the whole space. This needs
neither finite dimension nor continuity of T nor an invariant finite slice.
The scalar RKHS and the kernel normalization remain explicit inputs; this
does not derive that value space for an arbitrary geometric candidate.
Nor does it identify the recovered scalar structure with R[Q] for an
unspecified return generator; that same-construction identification remains
distinct from the commutant calculation.

`RealEvaluationNormalizer` conjugates multiplication by i through a merely
real transport normalizing the complete local family. The calculated
commutant forces the conjugated complex structure to be cI; its square -I
forces c=+i or -i. Thus the transport is uniformly complex-linear or
conjugate-linear. Nonzero real weights are allowed, with onto label
transport. `ConnectedScalarTransport` proves that pointwise continuity on
a connected parameter space cannot switch these two categories.
`ConnectedKernelEvaluationTransport` applies this to the entire RKHS.
Continuity is explicit, never inferred from separate `Realizes` limits.

`ActualEvaluationEnergyTransport` calculates this local covariance for the
already constructed shared return itself: T G_x = G_(F x) T, with scalar
weight exactly one. The inverse transports the family in reverse. Its joint
certificate puts Q*=-Q, Q*Q=I, Q^2=-I, det Q=1, literal signed kernel return,
and this covariance on the SAME finite Q and its full RKHS representation T.
It does not give the full section representation the tangent quadratic.
On the actual ball, the label bijection and its inverse are constructed from
Q; only the analytic realization of the maintained kernel is supplied.
General-domain coordinates and the canonical-kernel realization remain
explicit. This discharges energy covariance for the constructed return,
without identifying an additional H/O symmetry with that return.

The finite compact application also retains determinant normalization.
`CompactCubicWeightedQuarter` calculates the inverse chart action of a
determinant-one homogeneous lift of the actual input quarter: its scalar
multiplier is i. More strongly, no nonzero CONSTANT twist cS of the full
cubic input S admits a complex-linear inverse conjugator. The calculated
traces are tr S=2-2i, tr S^-1=2+2i and tr S^2=tr S^-2=2. Inverse conjugacy
would force c^2=i from the first trace and c^4=1 from the second, a
contradiction. This input representation is not identified with the tangent
generator Q or its two-term quadratic. Point-dependent weights require
their own normalization/transport calculation.

`CompactCubicConnectedTransport` combines this obstruction with the
calculated quaternionic path from identity to j. A continuous real
representation normalizing the SAME complete cubic evaluation family and
whose i action is cS cannot exist. Complex linearity of j is now a
conclusion rather than a premise. Its full-carrier and input-action
identifications remain explicit. The onto affine label hypothesis does
not automatically cover a projective transport through chart infinity.

`OctonionicInverterPath` calculates a path of actual Fano-product and real
metric automorphisms from identity to the previously tested inverter.
It preserves the reference real four-plane throughout, rotating its two
imaginary coordinates and fixing both real coordinates. The intermediate
action generally changes the complex structure. Preserving that real
slice alone does not prove preservation of its holomorphic cubic section
carrier. The path supplies actual connected geometry without invoking a
group structure on unit octonions or assuming a generic G2 connectedness
theorem.

These results strengthen the transport supplier; universal H/O exclusion
is still open. To apply the global RKHS route, the candidate must be shown
to supply the same scalar kernel/evaluation structure, a nonreal kernel value
and the calculated local covariance throughout its required symmetries.
Global determinant one and Hilbert Gram preservation do not identify the
individual evaluation insertions. Conversely, the actual section action
already supplies their covariance once its kernel/readout identification
is made. The finite compact route additionally needs preservation of its
whole carrier along the symmetry path. Neither requirement is inserted as
a new DRK clause or silently inferred from unique abstract limits.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 252 registered
checks and 2,563 standard-axiom dependency reports (3 compiled, 249 cached,
29.5 seconds for the final Lean audit). The eleven new modules contain
71 public theorem reports and 63 examples. All use only standard axioms;
independent review, source checksums and the existing diagnostics passed.
The first integrated audit passed before the additional same-return energy
supplier was wired, and the complete audit was rerun afterward. See
[the verification record](../../checks/evaluation-scalar-transport-verification.json)
and [the final check log](../../checks/evaluation-scalar-transport-make-check.log).


## Exact kernel transport from evaluation fibers

The same-return adjoint, determinant and quadratic certificate above is retained.
For a real two-term return R=aI+bQ with Q*=-Q, the cross terms cancel in
R*R=a^2 I-b^2 Q^2. When b is nonzero, exact return controls Q^2, including
its off-diagonal entries. Determinant-one transport controls the carried
volume; a determinant-one differentiable flow additionally yields trace Q=0.
Neither condition is silently replaced by projective kernel preservation.
The associated self-adjoint H=iQ is still the same skew-adjoint generator in
Hamiltonian notation, not the positive evaluation operator G_x=E_x*E_x.

Five further modules reduce the separate evaluation-transport obligation.
`EvaluationNullspaceTransport` starts over real Hilbert spaces. If evaluation
maps obey E E*=dI and F F*=eI with nonzero real d,e, then a real isometry U
carrying their zero fibers derives U E*E=(d/e) F*F U. The normalized Gram is
an orthogonal projection determined by its nullspace. For the complete scalar
RKHS, the value-side identity is calculated as E_x E_x*=||k_x||^2 I on the
full real scalar plane. No complex-linearity or local-energy weight is supplied.

`KernelFiberExactTransport` calculates an isometry's coherent factors from
its image of the normalized origin section. Once its complex category is
known, preservation of evaluation zero fibers gives

    K(e x,e y)=a(x) conjugate(a(y)) K(x,y),
    a(x)=(U k_o)(e x).

If K(x,o)=1 and e(o)=o, those calculated factors cancel, yielding literal
K(e x,e y)=K(x,y). This does not require U k_o=k_o: a global unit phase on
all sections is allowed. No preselected multiplier or coherent-section law
is used. The metric, kernel, and normalization remain the original ones.

`ConnectedEvaluationFiberTransport` first supplies the previous whole-RKHS
normalizer theorem from zero-fiber transport. With an actual nonreal kernel
value, continuous identity-based real isometries are complex linear even
when the labels move the origin. Fixing the normalized origin then gives
literal kernel equality. Continuity of the actual isometries is explicit;
it is not inferred from separate presentation limits.

`NormalizedEvaluationFiberTransport` gives a stronger fixed-origin route.
The origin radical pins the constant plane C k_o, so the calculated map
A(c)=(U(c k_o))(o) obeys

    U(c k_o)=A(c) k_o,
    (Uf)(e x)=A(f(x)).

The SAME real map A acts at every evaluation point. Since ||k_o||=1 and U
is an isometry, A is a real-plane isometry. The O(2) classification gives
A(c)=a c or A(c)=a conjugate(c), with |a|=1. Onto label transport and RKHS
function injectivity then derive the corresponding category on the entire
section space. No nonreal-kernel premise is needed here: a concrete K=1
RKHS is tested. Connected identity transport selects the complex category,
but the finite obstruction below does not need connectedness.

`EvaluationFiberInverterObstruction` applies ONE isometry twice. Either
derived scalar category makes U^2 complex linear. Two applications of the
zero-fiber law transport evaluations by e^2, without assuming a group
representation or identifying any separately specified square operator.
Fixed-origin normalization gives exact kernel preservation under e^2.
The existing genuine quaternionic and octonionic automorphism roots have
squares that conjugate the compact reference labels. This contradicts the
literal compact cubic kernel restriction, whose interior probe has a
nonzero imaginary part. The quaternionic endpoint covers one coordinate,
including m=1. The octonionic endpoint uses a product automorphism rather
than a group structure on unit octonions.

This excludes H/O extensions satisfying the specified scalar RKHS and
its evaluation fibers under the tested root. It removes a presumed scalar
transport category, phase multiplier, quarter-weight identification,
continuous lift, group law for lifts, and invariant ten-dimensional section
subspace. It does NOT derive the common scalar RKHS or its literal compact
restriction for every candidate, nor establish that every required H/O
symmetry transports its complete evaluation fibers. Those same-construction
identifications remain the universal exclusion obligation. Real norm
preservation alone is not substituted for evaluation-fiber transport.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 257 registered
check files and 2,588 standard-axiom dependency reports (7 compiled,
250 cached, 63.204 seconds for the Lean audit). The five new modules contain
25 public theorem reports and 19 examples. Independent review passed;
all source checksums and existing diagnostics passed. See
[the verification record](../../checks/evaluation-fiber-transport-verification.json)
and [the full check log](../../checks/evaluation-fiber-transport-make-check.log).

## Finite cancellation and off-diagonal evaluation metrics

The additional adjoint, determinant-one and non-projective return conditions
must apply to the same reproductive return. The existing
`ActualEvaluationEnergyTransport.joint_return_energy_certificate` retains
skew adjointness, unitarity, the tangent quadratic, determinant one, exact
signed kernel return, and covariance of the full section evaluation-energy
family together. Its self-adjoint Hamiltonian is not the positive local
evaluation energy. Nor is the tangent quadratic imposed on the full section
representation. On the existing complex carrier, H=iQ is self-adjoint
exactly when Q is skew-adjoint; this is not an independent field-selection
condition. For a real two-term return, skew adjointness cancels the
cross terms in R*R=a²I−b²Q²; finite determinant one is a separate volume
condition and does not itself eliminate point-dependent kernel weights.

`EvaluationFiberFiniteContent` now derives evaluation-fiber transport from
finite cancellations. With K(x,o)=1, set

    c_{x,w}=k_w−K(x,w)k_o.

These are actual two-section combinations, with c_{x,w}(x)=0. If a continuous
real transport T has (T c_{x,w})(y)=0 and (T(i c_{x,w}))(y)=0 for every label
w, real density identifies the complete evaluation readout:

    (Tf)(y)=A(f(x)),    A(c)=(T(c k_o))(y).

For the same real isometry equivalence U, this derived real scalar map A is
onto, hence injective in real dimension two. Thus f(x)=0 iff (Uf)(y)=0.
There is no inverse finite-test premise, transported-origin requirement,
label-coverage premise or assumed complex-linearity. “Finite” describes
each two-section combination; the test ranges over all labels, not a
globally determining set of two sections. The actual shared return passes
these tests on the ball for both kernel signs.

`TwoEvaluationFiberMetric` removes the full-family requirement from a
different, purely metric obstruction. Let P_x be the real orthogonal
projection onto C k_x, calculated as E_x*E_x/||k_x||². Then

    P_x P_y P_x = c(x,y) P_x,
    c(x,y)=|K(x,y)|² / (K(x,x)K(y,y)).

A real Hilbert isometry carrying just the two evaluation nullspaces carries
these projections and must preserve c(x,y). No complex-linearity of the transport,
normalized origin, continuous family or invariant finite section carrier
is needed. Arbitrary nonzero scalar reweighting of either section also
leaves this ratio unchanged.

`CanonicalKernelPairMetric` calculates a contrary reading using the strictly
interior probes z=(i/2,0), w=(1/2,0). The genuine H/O inverter roots send z to
z'=(0,−i/2) and fix w. For every positive degree p:

| Kernel | c(z,w) | c(z',w) |
| --- | --- | --- |
| Compact | (17/25)^p | (16/25)^p |
| Noncompact | (9/17)^p | (9/16)^p |

Both differences are nonzero. The quaternionic calculation uses one
quaternionic coordinate, including m=1; the octonionic calculation uses
the previously verified real Fano product automorphism. The local C²
coordinates specify the probes, not the candidate's ambient dimension.
This is an absolute-value defect, so even a conjugating scalar transport
cannot repair it. It needs only identification of the two normalized
candidate-kernel readings, not an entire compact cubic restriction.

`EvaluationFiberPhaseVariation` separately weakens the previous square-root
obstruction to one first variation. If e² fixes x and reverses a label curve,
the same-fiber transport makes the actual kernel's imaginary readout even,
so its derivative at zero vanishes. The canonical calculation is

    d/dt Im K_±,p(r v, t i v)|_{t=0}=−p r

for either sign, every finite complex coordinate type and any unit vector
v. The exclusion requires only local equality of that one imaginary
readout, not a full kernel restriction or degree three. No derivative is
passed through a presentation limit. Degree zero and zero radius correctly
produce zero and do not trigger the contradiction.

The remaining same-construction identification is essential. These modules
use a scalar complex RKHS on otherwise unrestricted label spaces. They do
not derive that value space, either local kernel reading, or the required
H/O finite cancellations from a field-neutral candidate. Real metric
agreement on the quaternionic four-plane does not by itself identify its
kernel with the canonical complex kernel. Universal H/O exclusion remains
open.

The source audit gives a positive local identification, but not a global
substitute: `ActualRelativeScalarReadout.actualJetEquiv_quarter` identifies
the phase-relative quarter with i on the actual produced phase plane.
Writing r(v)=Re(actualJet(v)) gives actualJet(v)=r(v)−i r(Jv) there. The
one-step tangent Q and the full section pullback are different: the latter
fixes the constant section and has differing monomial weights. Therefore
R[Q] cannot simply be renamed as the maintained scalar evaluation plane.
The DRK representation passage in `distinguished-reproducing-kernel/tex/main.tex`
requires this representation identification, while the published FPL
discussion introduces J only after its primitive-line field-selection
argument. Neither source presently supplies the missing global pairing
identity by the Hamiltonian's adjointness alone.

The fresh comprehensive review adds a coefficient diagnostic in
`CanonicalKernelPairMetricChecks`: on the actual quaternionic slice the
two full products are 1+i/4 and 1-k/4, each with squared norm 17/16.
The complex chart pairing at the second pair is zero before adding one.
Thus the real metric embedding is not a calculation of the complex
kernel restriction. This is a local comparison, not a full DRK model or
counterexample. The next supplier calculation must retain these coefficients
in the candidate's own finite evaluation and adjoint. If the joint rule
forces the canonical complex readings, the two-fiber obstruction applies;
otherwise the preserved real two-dimensional evaluation quotient must be
derived, rather than imposed.

Validation: the final `DRK_LEAN_CHECK_JOBS=4 make check` passed with 263
registered check files and 2,614 standard-axiom dependency reports. The
four new modules have 16 public reports and 23 examples. Independent review
passed, including the quaternionic diagnostic. All 272 active local Drk
modules are covered by the root build or the registered checks. The review
added two previously standalone alternative-route checks to that registry.
Imported source checksums and existing diagnostics passed. See the
[verification record](../../checks/finite-evaluation-metric-verification.json)
and [comprehensive baseline review](../../checks/ho-comprehensive-review-2026-10-11.json).

## Full-coefficient cubic positivity test

The next calculation retains all quaternionic coefficients. On the genuine
real Hilbert carrier H², `QuaternionicEvaluationPair` defines E_q(a,b)=a+qb
and calculates its real adjoint, with the original sum inner product:

    E_q* v = (v, conjugate(q)v),
    E_q E_r* v = (1+q conjugate(r))v,
    E_q E_q* = (1+|q|²)I.

The finite Gram contraction is a squared norm for arbitrary quaternionic
value vectors. Evaluation is surjective onto H, so its quotient has real
dimension four. The genuine inverter root acts on both coefficients and
values by the same real isometry; evaluation and its entire zero fiber
transport naturally. This gives the actual finite evaluation/adjoint
calculation for this degree-one coefficient model. It is not a full DRK
realization or an independently installed replacement for the maintained
kernel.

Now test the literal full-coefficient extension of the compact cubic:

    K_H(q,r) = (1+q conjugate(r))³.

`QuaternionicCubicPositivity` uses seven labels
0, i/2, -i/2, j/2, -j/2, k/2, -k/2 and the real coefficients
(-6,1,1,1,1,1,1). All labels are strictly inside the unit ball. The exact
Gram sum is

    Σ_ab c_a c_b Re K_H(q_a,q_b) = -9/4.

A Hilbert-space section family would make this sum the squared norm of its
weighted sum, which cannot be negative. The module therefore proves that
no such real Gram realization exists. This also rules out a quaternionic
operator-valued positive kernel with these literal coefficients: evaluating
its Gram form on the real multiples c_a·1 gives the same negative sum.
The linear kernel has energy zero on this relation; positivity is lost upon
the pointwise power. No norm or measure is adjusted between these tests.

The checks calculate two further controls. The pointwise square has energy
-3/4. The literal noncompact inverse-cubic trial
(1-q conjugate(r))^(-3) has energy -13533172/5527125 on the same interior
labels, and likewise admits no Hilbert Gram realization there. Conversely,
the existing `KernelJetCarrier.kernel true 3`, evaluated on the same real
labels through their complex two-coordinate identification, has energy
+3/4. Its coefficient pairing is different; real metric agreement does
not authorize substituting the full quaternionic product into the cubic.

`OctonionicCubicPositivity` proves that the existing Fano quaternion slice
preserves multiplication, conjugation and norm. Explicitly parenthesized
octonionic powers therefore restrict to the quaternionic powers. The same
seven interior labels give -9/4 and exclude the literal octonionic compact
cubic. The contradiction occurs within an associative subalgebra; it does
not appeal to nonassociativity as a general objection to octonionic geometry.

The formula provenance is `KernelJetCarrier.kernel` together with
`GlobalReturnSuccessor.sectionSpan`, which fixes degree three for actual
content. The working signed-kernel source and `generated-operators.tex`
derive its section projection and reproducing norm after choosing the
complex representation. The full DRK paper still makes that representation
identification conditional. Accordingly these are exclusions of literal
full-coefficient extensions, not a completed classification of all H/O
realizations. Deriving the requisite nonlinear coefficient from the same
joint reproductive rule remains the next construction obligation; no new
rank premise, phase character, or invariant line has been inserted.

Independent review checked the negative rational energies, the positive
complex control, and the genuine Fano subalgebra. Build evidence and exact
source hashes are recorded in
[the verification record](../../checks/ho-cubic-positivity-verification.json).
The full `DRK_LEAN_CHECK_JOBS=4 make check` passed with 266 registered check
files and 2,637 standard-axiom dependency reports. These three modules add
23 public reports and 18 examples; the imported source checksums and all
existing required diagnostics passed.

## Local coefficient, compact-line comparison, and full transport

The next calculation weakens the pointwise-power identification to a local
condition. `QuaternionicKernelJetPositivity` uses the same seven labels at
radius t. Suppose their actual real Gram entries have the expansion

    a0 + a1 Re(q conjugate(r)) + a2 Re((q conjugate(r))²) + o(t⁴).

The coefficients (-6,1,1,1,1,1,1) cancel the constant and linear terms. Lean
calculates their energy as -12 a2 t⁴ + o(t⁴). The norm square of the same
weighted section sum is nonnegative, so a2 ≤ 0. This needs only 49 local
scalar readouts and their remainders, not a complete cubic formula or a
chosen complex evaluation quotient. Spatial derivatives are not commuted
with presentation limits. The compact cubic coefficient a2=3 and the
inverse-cubic coefficient a2=6 would both fail this test if the maintained
candidate readouts supplied precisely these full-quaternionic jets.

The positivity supplier also works directly with evaluated presentation
limits. `energy_nonneg_of_section_limits` passes the finitely many real Gram
entries through a nontrivial limit filter; `coefficient_nonpos_of_evaluated_limits`
then applies the local obstruction to their limiting scalar values. The
section vectors themselves need not converge. An alternating-sign check
exercises exactly that distinction. Thus a topological presentation limit
cannot remove the Gram obstruction once these scalar readouts are identified.

There is also a positive alternative worth testing against the other
requirements. `QuaternionicOrderedCubic` uses the genuine real Hilbert
carrier H⁴ and the evaluation features

    (1, sqrt(3) q, sqrt(3) q², q³).

Its calculated evaluation/adjoint contraction is the ordered kernel

    Kord(q,r) = 1 + 3q conjugate(r) + 3q² conjugate(r)²
                + q³ conjugate(r)³.

It has a positive quaternionic Gram form and agrees with the compact cubic
on commuting slices. Nevertheless, the existing quaternionic right-unit
action q ↦ q conjugate(i) takes the pair (1/2,j/2) to (-i/2,k/2), changing
the normalized evaluation-projection coefficient from 4913/15625 to
8177/15625. All four diagonal contractions remain 125/64. The obstruction
is stronger than failure of a scalar phase law: no single real Hilbert
isometry of this coefficient carrier can carry both complete evaluation
nullspaces to their required destinations, even with unrelated real
value-side isometries. The proof uses the same adjoint and metric throughout,
via `EvaluationNullspaceTransport.energy_transport_of_nullspace` and the
calculated identity

    (E_q*E_q)(E_r*E_r)(E_q*E_q) = |Kord(q,r)|² (E_q*E_q).

This excludes the ordered extension with that required transport. It does
not identify an arbitrary candidate's maintained kernel with this model.

The source audit isolates a narrower supplier than a complete complex
two-coordinate restriction: the actual compact comparison on each generated
commuting line. `QuaternionicLineRestriction` calculates finite right-unit
transports that make the first member of each probe pair real. Both members
then commute, their norms remain inside the chart, and q conjugate(r) is
unchanged. Consequently compact cubic agreement only on commuting interior
pairs, together with right-unit invariance of the same real pairing,
already forces all 49 forbidden cubic Gram entries. This is an exclusion
of those joint requirements, not merely another failed kernel trial.

The same finite transports give a local version:
`coefficient_nonpos_of_line_jets` needs only the common quadratic coefficient
in the commuting-line pairing and its o(t⁴) remainder. Right-unit invariance
transfers those line jets to the seven-probe family. The real Hilbert Gram
then forces a2 ≤ 0. This removes the need for a global compact power formula
from that endpoint while retaining the exact required local identification.

`QuaternionicCubicMetricAudit` tests why the diagonal alone is insufficient.
In one standard real feature metric, its feature vector

    (1, sqrt(3)q, sqrt(3)|q|², |q|²q)

gives a positive real comparison with diagonal (1+|q|²)³, the same real first
variation at the origin, and full unit-quaternion right-action covariance.
Its real value on the commuting pair (1/2,i/2) nevertheless differs from
the compact cubic by 3/8. The old seven-probe energy is +27/4 for this
different comparison. This is a diagnostic of a subset of conditions, not
a full reproductive candidate: diagonal and real first-variation agreement
are not identification of the geometric metric, phase, measure, return, or
maintained off-diagonal kernel. It explains why the compact-line supplier
must be calculated from the rest of the same joint construction.

The compact-line comparison remains a construction obligation. The explicit
signed-kernel source fixes it after selecting the complex determinant
representation; `KernelMixedResponse` differentiates that specified formula.
Its radial diagonal contrast does not determine the mixed fourth-order
coefficient. Positivity, the diagonal normalization, and real transport must not be
substituted for that missing cross-evaluation identity. Likewise, a
quaternionic subalgebra in the octonions transfers calculated scalar
pairings, but does not by itself supply an extension of every quaternionic
boundary transport to the candidate's complete input. Universal H/O
exclusion remains open.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 270 registered
check files and 2,671 standard-axiom dependency reports; the incremental
audit compiled six files and reused 264. The four modules add 34 public
reports and 29 examples. Independent review, imported-source checksums,
and all existing required diagnostics passed. See the
[verification record](../../checks/ho-line-jet-transport-verification.json).

## Compact transport and maintained-measure test of the positive alternative

The real comparison kernel from `QuaternionicCubicMetricAudit` is

    K(q,r) = 1 + 3 Re(q conjugate(r)) + 3 N(q)N(r)
               + N(q)N(r) Re(q conjugate(r)),

where N is the quaternionic squared norm. It has a positive finite feature
realization and cubic diagonal, but these facts do not supply its full compact
geometry or its maintained reproducing measure.

`QuaternionicCompactTransportAudit` now calculates a genuine compact
projective test. The homogeneous matrix [[2,−1],[1,2]]/sqrt(5) preserves the
full quaternionic Hermitian pairing and commutes with right quaternionic
scalar multiplication. It therefore acts on right projective lines, with
affine action g(q)=(1+2q)/(2−q). The labels 0 and i/2 move to 1/2 and
(6+10i)/17; all four are interior and their chart denominators are nonzero.
For the SAME comparison kernel and feature metric, the normalized squared
overlap changes from 64/125 to 30976/53125, a defect of 3776/53125.

The operator proof uses the normalized evaluation projector
P_q=K(q,q)⁻¹ E_q*E_q and its calculated triple product. Transporting both
evaluation nullspaces by one real Hilbert isometry would preserve this
overlap, which is impossible. The argument permits arbitrary nonzero real
value gauges. Thus the failure is not caused by demanding a particular
scalar trivialization.

`QuaternionicCubicMeasureObstruction` gives an independent same-kernel
integral obstruction. It assumes only integrability and exact reproduction
at three labels 0, a, −a with a=1/2, for an arbitrary positive measure and
an arbitrary map from its sampling space to quaternionic labels. Since
K(0,x)=1 and K(x,a)+K(x,−a)=2+(3/2)N(x), reproduction forces

    integral 1 = 1,     integral N(x) = 0.

Nonnegativity puts the measure on the zero label. The reproduced marker
diagonal would then equal 1, whereas its calculated value is 125/64.
There is no such point-evaluation reproducing measure. Integrability of
N is derived from the integrable section products. The downstream
`not_fixed_measure_reproduces` theorem applies the existing DRK
`FixedMeasure.ReproducesWith` interface to the complex coercion of this
same real kernel. It makes no assertion that the real part of a general
quaternion-valued kernel inherits scalar reproduction. A Hilbert-basis
counting representation is also distinct from this point-evaluation integral.

`QuaternionicValuedMeasureObstruction` supplies the separate full-valued
calculation, retaining q conjugate(r) in place of its real part. Its assumed
integrals use the actual quaternionic products in their stated order.
Only the normalized origin row is subsequently mapped through the continuous
real-part functional, deriving the same zero radial integral. The proof then
returns to the quaternionic diagonal identity. This proves failure of that
particular quaternion-valued alternative under any positive point-evaluation
measure without assuming that its real part reproduces by scalar convolution.
The checks explicitly distinguish Re(ab) from Re(a)Re(b) on this kernel.

The broader `QuaternionicHarmonicMomentObstruction` retains radial mixing
in a proposed real scalar harmonic decomposition. For h=q·r, t=N(q), s=N(r),
its expression is

    1 + a h + b(t+s)h + c ts h
      + d(h²−ts/4) + e(h³−tsh/2).

The finite theorem explicitly takes scalar moments J0,J1,J2,J3=1,1/2,1/2,1
through M=[[1/8,1/8],[1/8,1/4]], and the reproduction equations
B M B=B, d²=24d, e²=32e, for B=[[a,b],[b,c]]. Together with B≥0 and the
cubic diagonal they force d=e=0 and B=[[3,3/2],[3/2,1]], whose return defect
has (0,0) entry −3/16. This is a proved finite certificate. Derivation of
the harmonic decomposition and these scalar moments from a candidate is
not included, and quaternion-valued reproduction is not silently replaced
by real scalar convolution.

The exclusions here concern specified alternatives. The full H/O supplier
still has to identify the same maintained section law, normalization and
transport before these finite tests apply. The DRK source explicitly treats
the positive holomorphic representation as a candidate (`main.tex`, section
on kernel states) and derives phase/contrast through its Cauchy–Riemann
identity. The generated Euler algebra alone does not yet identify that
analytic law for all actual evaluations.

A separate analytical control narrows the next calculation. For D(q)=1+N(q),
the radial-gauge kernel K_g(q,r)=D(q)D(r)(1+q conjugate(r)) has diagonal D³.
With Lebesgue measure on H its quaternionic reproduction follows from the
zeroth and quadratic radial moments of (12/pi²)D⁻⁵ dx, both equal to one:
the required sampling measure for K_g is (12/pi²)D⁻⁷ dx. Nevertheless its
origin mixed jet is u conjugate(v), whereas the maintained compact cubic
has 3u conjugate(v). Its normalized quaternionic overlap is exactly that
of the degree-one tautological kernel; on a commuting complex slice the
actual cubic overlap is the cube of this value. A positive radial factor
changes the diagonal without changing the normalized section geometry.
This control is an analytical calculation, not a new Lean theorem or a full
DRK realization. Its normalization, phase weight and generated evaluation
metric must not be silently identified with those of the maintained kernel.
It motivates deriving the same evaluator's metric/phase compatibility,
instead of attempting selection from the cubic diagonal alone.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 274 registered
check files and 2,691 standard-axiom dependency reports. The final rerun
compiled one check and revalidated 273 cached checks in 19.5 seconds;
the root build completed 3,801 jobs. Four modules add 20 public theorem
reports and 24 examples, with independent review. One test required an
explicit rational normalization; no source theorem changed for that repair.
See the [verification record](../../checks/ho-compact-measure-verification.json).
Universal H/O exclusion remains open; the goal continues with the same
evaluation metric, phase and maintained-measure identification.

## Mixed kernel phase, endpoint gauges, and the two complex structures

`ActualGeneratorComplexStructureAudit` tests the proposed identification of
the Euler generator Q with spatial multiplication by i on the actual admitted
construction. If u is the entering anchor and q=Qu is the produced anchor,
then Qq=-u lies in the produced marker's jet nullspace. Consequently

    actualJet(Qq) = 0,     actualJet(q) = -scalarVelocity != 0.

More strongly, actualJet(u)=0 but actualJet(Qu) is nonzero, so Q does not
descend to any real-linear scalar action on this particular jet quotient.
This holds for the same actual return satisfying Q²=-I, with the original
marker normalization on both compact and noncompact faces. The relative
phase comparison is a different operator and does act by scalar i at its
quarter phase on the produced plane. The checks retain this positive control.
Thus the generated algebra R[Q] must not replace the spatial complex structure
inside a Cauchy--Riemann identity for the evaluator.

`KernelMixedJetGauge` instead differentiates the literal maintained kernel.
Its mixed logarithmic jet at the origin is

    C_K(u,v) = K12/K - K1 K2/K² = p overlap(u,v).

The formula holds for both signed chart kernels. Multiplication by arbitrary
endpoint factors a(z) conjugate(a(w)) leaves C_K unchanged. Only nonvanishing
at the base and the two relevant first directional gauge derivatives are
needed for the actual weighted-kernel calculation; no second derivative of
the gauge or differentiability of a presentation limit is assumed. Scalar
conjugation conjugates C_K and reverses its phase. The real-base pullback
calculation is independent of a complex module structure on that base.
For the actual canonical chart, a real-linear equivalence preserving this
complete mixed jet necessarily preserves its Hermitian pairing and hence
commutes with spatial multiplication by i. This conclusion uses the complete
complex scalar jet, not just its real metric part.

`QuaternionicRadialGaugeAudit` now formalizes the algebraic and derivative
parts of the radial-gauge control above. The SAME quaternion-valued kernel
D(q)D(r)(1+q conjugate(r)) has cubic diagonal but degree-one normalized
overlap. Its actual iterated real directional derivative at the origin is
u conjugate(v); the literal pointwise cubic gives 3u conjugate(v). On the
explicit complex slice the latter is the maintained compact cubic. At the
interior labels i/2 and 1/2, the two normalized overlaps are 17/25 and
(17/25)³. These differences survive real endpoint gauges. The measure-integral
calculation in the preceding section remains analytical, not a Lean theorem.
No positive full quaternionic cubic RKHS is asserted by the comparison.

`MixedPhaseIsotropyObstruction` narrows the geometric contradiction to a
single mixed pair. The existing quaternionic inner-conjugation root and
octonionic Fano-product root have squares fixing the real test direction
and negating the selected imaginary one. A complex scalar readout transported
ordinarily or uniformly by scalar conjugation has an ordinarily transported
square. If its value changes sign when the second direction is negated,
that value must therefore be zero. The sign law can be supplied by a real
bilinear mixed differential; the H/O endpoints themselves require only that
one calculated sign law and a nonzero imaginary value. They require no
global cubic formula, complex label carrier, or invariant primitive line.

The remaining supplier is substantive: the same full reproductive evaluation
must provide this scalar mixed phase and its transport under the required
H/O symmetries. Metric preservation alone supplies only the real part, and
the actual complex phase curve cannot be silently imported as a field-neutral
construction. These results remove a false Q-identification and give a local,
gauge-insensitive target; they do not yet prove universal H/O exclusion.

Validation: `DRK_LEAN_CHECK_JOBS=4 make check` passed with 278 registered
check files and 2,723 standard-axiom dependency reports. Six checks compiled
and 272 were revalidated from cache in 36.5 seconds; the root build completed
3,805 jobs. Four independently reviewed modules add 32 theorem reports and
25 examples. See the [verification record](../../checks/ho-mixed-phase-verification.json).

## Evaluation-adjoint loops and the weighted cubic reproduction test

The first five-turn review rechecked the full relevant supplier chain and
the source provenance. The original source introduces the holomorphic
complex scalar kernel as a candidate; its primitive-line bookkeeping
argument does not yet derive a field-neutral line-selection theorem.
The actual generated presentations and uniqueness theorems identify the
implemented complex construction. Their limits do not manufacture an
unrelated candidate's transport. No proof defect was found in these
inspected chains, and their existing conditional scope is preserved.

`RealEvaluationLoopAlgebra` begins with arbitrary real Hilbert spaces H,V
and actual evaluations E_x : H -> V. Put G_x = E_x* E_x. Under the explicit
normalization E_x E_o* = I for all x, the same adjoints give

    E_o G_x G_y E_o* = E_x E_y*.

Thus the local energy family recovers the full operator-valued two-point
kernel. An operator T commuting with every G_x induces the single value
action A=E_o T E_o*, with T E_x*=E_x* A, E_x T=A E_x, and A commuting
with every recovered kernel operator. Joint faithfulness is used only for
the stated uniqueness result. No claim identifies the return Q with this
common commutant.

For the actual quaternionic degree-one evaluations E_q(a,b)=a+qb, the
interior loops have coefficients 1+i/4 and 1+j/4. Their commutator sends
1 to k/8. This is an exact full-value calculation: real adjoints and
evaluation energies alone do not discard the noncommuting phase directions.

`QuaternionicWeightedCubicAudit` tests a different, stronger alternative:

    tau(q,r) = 1 + q conjugate(r),
    K(q,r) = |tau(q,r)|² tau(q,r).

Its diagonal is (1+|q|²)³ and its normalized overlap magnitude agrees
exactly with the literal cubic tau³. It also obeys the calculated algebraic
left/right factor law, including the positive norm factors. This law is
not itself a theorem identifying the whole candidate's geometric transport.
Its actual mixed real derivative is p+2 Re(p), where p=u conjugate(v):
the real coefficient three agrees with the cubic, while the imaginary
coefficient one differs from the cubic coefficient three.

Nevertheless, exact reproduction by any positive point-evaluation measure
fails. With a=1/2 the actual sections satisfy

    Re K(q,a) + Re K(q,-a) = 2 + |q|²/2 + (Re q)².

Origin normalization and exact reproduction at 0 and ±a make the integral
of the nonnegative excess zero. Hence the sampled label equals zero almost
everywhere. Reproduction at (a,a) would then give 1, whereas the kernel's
actual diagonal is 125/64. All necessary integrability follows from the
stated reproducing products. The proof uses the full quaternion-valued
integral and never replaces it by a convolution of scalar real parts.

These calculations strengthen the joint test: agreement of the diagonal,
mixed real metric, and normalized overlap magnitude still leaves a phase
choice that exact reproduction can reject. The next construction obligation
is candidate coverage: derive the admissible kernel/section class from the
full transport and reproduction rule before claiming that these tests
exhaust H/O possibilities. Universal H/O exclusion remains open.

Validation: the root build and full `DRK_LEAN_CHECK_JOBS=4 make check` pass;
all 289 local modules are covered by the root build or registered checks.
The 280 registered checks revalidate 2,743 standard-axiom reports. These
two independently reviewed modules add 20 reports and 16 examples. The
checker itself passes 19 unit tests and eight incremental integration tests.
See the [comprehensive review](../../checks/ho-comprehensive-review-2026-10-11-cycle1.json).

## Compact recentring, full-valued positivity, and the enlarged dual test

The compact transport calculation now determines a kernel from a specified
value action, rather than starting by guessing its polynomial formula.
`QuaternionicCompactRecentring` uses left projective rows (1,q) acted on
the right by a quaternionic-unitary matrix. For an anchor a, put

    D_a = 1+|a|²,     d_a(q) = 1+q conjugate(a),
    f_a(q) = d_a(q)⁻¹(q-a),     rho3(d) = |d|² d.

The normalized homogeneous action preserves the full quaternionic Gram
pairing. Its actual affine denominator law is

    d_a(q) [1+f_a(q) conjugate(f_a(r))] conjugate(d_a(r))
      = D_a [1+q conjugate(r)].

Applying the multiplicative quaternionic representation rho3 gives the
weighted compact transport of the norm-weighted cubic. Conversely, for an
initially unspecified quaternion-valued K, that same transport and
K(0,r)=1 force K(q,r)=|1+q conjugate(r)|²(1+q conjugate(r)). Continuity in
the second label fills only the orthogonal pairs where a recentering
denominator vanishes. The prior positive-measure obstruction then excludes
any such K from exact point-evaluation reproduction.

The hypotheses retain two substantive construction obligations. The whole
origin row K(0,r)=1 is stronger than the published normalization K(0,0)=1.
The multiplier rho3 has radial weight three but unit-quaternion weight one;
the cubic diagonal does not select it uniquely. The source
`compact-dual-kernel.tex` derives its degree-three exponent and determinant
line on an already complex two-dimensional candidate (lines 58–144), and
explicitly separates that compatibility from C1–C7 (lines 189–194). A gauge
change enforcing the whole origin row also changes the diagonal and
cocycle; these cannot all be retained without calculation. The integral
endpoint samples arbitrary affine labels. An application to a full
projective measure also needs coverage of that chart almost everywhere.

`QuaternionicWeightedCubicEvaluation` shows why a Gram-positivity argument
cannot replace the measure calculation for this alternative. The six real
features

    Phi(q) = (1, sqrt(2) Re q, sqrt(2) Im_i q,
                 sqrt(2) Im_j q, sqrt(2) Im_k q, |q|²)

have inner product |1+q conjugate(r)|². Tensoring them with (1,q) gives
12 quaternionic coefficient slots. The constructed real evaluation E_q
and its actual real adjoint satisfy

    E_q E_r* v = K(q,r) v,       E_q E_q* = (1+|q|²)³ I.

The finite Gram energy is a norm square, and E_q is onto H. Consequently
the evaluation quotient has real dimension four. Positivity, the cubic
diagonal and compact covariance all hold, yet exact reproduction with a
positive point-evaluation measure fails. No minimality of the 12-slot
feature carrier is asserted.

`OctonionicWeightedCubicMeasure` extends the same reproduction test to

    K(q,r) = |1+q conjugate(r)|² (1+q conjugate(r))

using the existing Fano multiplication and conjugation. Sampling is over
the entire eight-dimensional value space, not a quaternionic slice.
For a=1/2 the unaltered origin and even sections give

    Re K(q,a)+Re K(q,-a)=2+|q|²/2+(Re q)².

Exact reproduction forces the nonnegative excess to integrate to zero,
hence q=0 almost everywhere, contradicting K(a,a)=125/64. The integral
retains the full binary octonionic product. Taking its real coordinate
after simplifying the origin row does not replace it by scalar convolution;
no associativity or global group of unit octonions is used.

An enlarged value representation is a genuine compact alternative and
must also be tested. Let M(q) be the standard two-by-two complex matrix
of a quaternion, E_q=[I₂ M(q)], and F_q=Sym³(E_q). The section space has
complex dimension 20 and the value space dimension four. Its compact
operator kernel is

    K_+(q,r) = F_q F_r* = Sym³(I₂+M(q)M(r)*).

It has K_+(q,q)=(1+|q|²)³ I₄ and K_+(0,r)=I₄. With

    dmu(q)=(30/pi²)(1+|q|²)^(-7) d⁴q,

the actual integrated feature Gram matrix is I₂₀. Angular integration and
two beta integrals give the balanced moments

    integral z^a w^b conjugate(z)^a conjugate(w)^b dmu
      = a! b! (4-a-b)! / 24,       a+b <= 3.

Unbalanced moments vanish. The standalone exact-rational calculation
checks all 400 integrated Gram entries, 16 kernel entries, 16 diagonal
entries and six normalization checks: 438 checks in total. These finite
arithmetic checks and the analytic moment derivation are not Lean proofs
of the integral. They establish a concrete compact route that cannot be
discarded merely because its value fiber is larger than a complex line.
See [the script](../../scripts/check_quaternionic_symmetric_cube.py) and
[its certificate](../../checks/quaternionic-symmetric-cube-diagnostics.json).

The same representation nevertheless fails for the proposed noncompact
partner

    K_-(q,r) = Sym³(M((1-q conjugate(r))⁻¹)).

`QuaternionicSymmetricCubeDualAudit` derives its highest-coordinate
coefficient from actual homogeneous cubic substitution. On the compact
side that coefficient is the maintained complex cubic under H=C².
On the noncompact side the full quaternionic inverse gives a different
coefficient from the canonical complex inverse. For example the labels
1/2 and j/2 give 4096/4913 rather than 1.

At the nine strictly interior labels 0, ±1/2, ±i/2, ±j/2, ±k/2, with real
coefficients (-8,1,1,1,1,1,1,1,1), Lean proves the exact energies

    compact:       0,
    noncompact:    -56778688/16581375.

Every inverse denominator is nonzero. A whole operator-valued RKHS kernel
must have nonnegative Gram energy when evaluated on any fixed value
vector, so this negative coefficient test excludes the proposed partner.
It does not require the highest-coordinate line to be invariant. The
checks express the contradiction directly using arbitrary real Hilbert
evaluations and their adjoints. The formal module proves the necessary
polynomial coefficient and Gram test, not a complete symmetric-power
bundle implementation.

This is progress toward a joint compact/noncompact selection argument,
not universal H/O exclusion. The next useful calculation is to extend the
inverse-kernel test to other symmetric powers and then determine which
representations and radial weights the SAME full reproductive rule allows.
Neither a list of failed candidates nor a conditional transport theorem
substitutes for that final construction identification.

Validation: full `DRK_LEAN_CHECK_JOBS=4 make check` passed. The root build
completed 3,811 jobs; 284 registered checks revalidated 2,775 standard-axiom
reports, with six compilations and 278 cached checks in 43.1 seconds.
All 293 local modules are covered; no check files are unregistered. The
four independently reviewed modules add 32 reports and 27 examples. The
new 438-check exact diagnostic also runs under `make check`. See the
[verification record](../../checks/ho-compact-dual-kernel-verification.json).
This is completed goal turn one since the comprehensive review, not a new
five-turn review.

The next family calculation has been checked analytically by two reviewers,
but is not yet a Lean theorem. For symmetric degree m and a=r², the same
nine-probe highest-coordinate energy is

    E_m(a) = 8[(1-a)^(-m)+(1+a)^(-m)]
             +16 Re((1+i a)^(-m))+32(1+a²)^(-m)-64.

Its leading coefficient is -32m a². Multiplication by the pairwise radial
factor |1-q conjugate(r)|^(2s) changes that coefficient to
32(s+1)(s-m). Keeping the cubic diagonal fixes s=(m-3)/2, giving
-8(m-1)(m+3), which is negative for every m>1. The radius must be chosen
small depending on m; the half-radius numerical witness is not uniform
over all degrees. Degree one is the norm-weighted case already rejected
by its compact reproducing-measure test.

The remaining degree-zero compact scalar kernel |1+q conjugate(r)|³ also
has an explicit analytical positivity obstruction. On six real projective
directions theta_j=pi/12+j pi/6, its normalized Gram row is
(1,3 sqrt(3)/8,1/8,0,1/8,3 sqrt(3)/8). Alternating coefficients yield
energy (15-9 sqrt(3))/2 < 0. All affine labels are finite:
2-sqrt(3), 1, 2+sqrt(3), -(2+sqrt(3)), -1, -(2-sqrt(3)). For the raw
kernel, divide each coefficient by (1+q_j²)^(3/2). This uses a necessary
real Gram test without assuming a phase line. Formalizing these two
calculations would exclude this entire specified radial symmetric-power
family, while leaving the full-datum representation-classification
obligation explicit.

A shorter exact-rational witness is available for that degree-zero step:
labels (1/4,1,4,-4,-1,-1/4) and coefficients (64,-25,1,-1,25,-64)
give energy -1400 for the literal compact kernel |1+q r|³. Two independent
exact rational evaluations agree. This avoids trigonometry and is the
preferred next Lean certificate; it is not included in the current formal
theorem count.

## Radial symmetric-power family and mixed isotropy coverage

The preceding analytical family tests are now formalized separately from
the still-open representation classification. The previous turn was
revalidated as progress: its four source modules, registered checks and
verification record are present and its complete check exited successfully.
This is goal turn two after the first five-turn review.

`CompactRadialCubicObstruction` defines the literal kernel by the actual
quaternion norm, K(q,r)=norm(1+q conjugate(r))³. The six real labels
(1/4,1,4,-4,-1,-1/4) and coefficients (64,-25,1,-1,25,-64) have energy
-1400. These are full compact-chart probes, not a unit-ball test. The
same packet gives +6700 for the signed cubic and +200 for the squared
norm, providing independent positive controls. The obstruction transfers
to the genuine Fano octonionic Euclidean norm kernel by its calculated
quaternionic subalgebra. Nonzero real endpoint gauges are removed by
rescaling the actual section vectors. No scalar phase is presumed.

For the noncompact family put tau=1-q conjugate(r) and let M be the
standard faithful complex matrix of a quaternion. The tested coefficient
is obtained from the highest monomial in the actual homogeneous degree-m
substitution:

    K_(m,s)(q,r) = |tau|^(2s) Sym^m(M(tau^(-1))),
    highest coefficient = |tau|^(2s) [M(tau^(-1))_(0,0)]^m.

Using one fixed value vector is a necessary positivity test for the full
operator kernel; the vector's line need not be invariant. The same nine
quaternionic probes with variable radius r have actual energy E_(m,s)(a),
where a=r² and

    E_(m,s)(a) = 8[(1-a)^(2s-m)+(1+a)^(2s-m)]
      +16(1+a²)^s Re((1+i a)^(-m))
      +32(1+a²)^(s-m)-64.

`QuaternionicSymmetricPowerDual` proves this by computing all quaternion
pair classes, including the full inverse denominators. The companion
`RadialSymmetricPowerEnergy` proves E(0)=E'(0)=0, computes E''(0), and
uses L'Hopital to establish

    lim_(a->0,a!=0) E_(m,s)(a)/a² = 32(s+1)(s-m).

This is a derived limit, not an assumed Taylor coefficient and not a
spatial derivative interchanged with an abstract presentation limit.
When the coefficient is negative, the proof chooses 0<a<1 and then
r=sqrt(a). Every resulting probe lies strictly in the same noncompact
unit ball. The energy is of order r⁴ in the original label radius.

The diagonal is calculated from the same inverse and radial factor:

    K_(m,s)(q,q) = (1-|q|²)^(2s-m) I.

Thus preserving the cubic diagonal sets s=(m-3)/2, and the limit becomes
-8(m-1)(m+3). Every m>1 is excluded by Gram positivity. Without any
radial correction, the coefficient is -32m, excluding every positive
symmetric degree. The tests explicitly retain the degree-zero positive
and degree-one zero second-order coefficients in the cubic-normalized
noncompact test; those cases are handled by compact obstructions instead.
The earlier full-valued norm-weighted reproduction theorem applies to the
degree-one compact action, and the new norm-cubic theorem to degree zero.
These component results concern this specified radial symmetric-power
family. They do not classify the full datum's possible fiber actions.

The fresh source audit sharpens the outstanding supplier. Quaternionic
compact isotropy has two factors, while the tested denominator
representations use one. General mixed sectors cannot be discarded by
calling the construction parameter-free. In the compact cubic carrier,
the mixed monomial sqrt(3) z0 z1² transforms under the actual normalized
two-mode recentering into the coefficient column

    (1+t²)^(-3/2)
      [sqrt(3)t², t³-2t, 1-2t², sqrt(3)t].

`CompactMixedIsotropyAudit` proves the polynomial substitution, unitarity
of the same base matrix and norm one of this full column. The pure highest
coefficient of the same action becomes 1 after the cubic gauge; the mixed
self coefficient becomes 1-2t². Consequently origin normalization and
that gauge do not by themselves prove the whole origin row is constant.
The formal result is this local two-mode calculation, not the construction
or reproduction of a full twenty-dimensional mixed-fiber kernel.

An actionable next calculation is to derive the isotropy representation
on the actual real evaluation quotient from E_o U E_o*, preserving its
normalization and zero-fiber transport. For quaternionic horizontal blocks
X(x)=[[0,-conjugate(x)],[x,0]], the two calculated commutators

    [X(1),X(i)] = diag(-2i,2i),
    [X(j),X(k)] = diag(2i,2i)

isolate the two factors by their sum and difference. Their actions must be
calculated on the SAME finite reproductive evaluations before eliminating
one factor or importing a one-factor classification. This audit statement
is analytical; these block commutators are not new Lean theorems in this
turn. Radial degree, whole-origin-row normalization and agreement of the
compact/noncompact fiber action also remain construction suppliers.

A possible stronger reproduction calculation within the tested family is
recorded analytically, not yet in Lean. The eight exact diagonal products
at q=±t,±ti,±tj,±tk sum to

    8+48t²|x|²+48t⁴|x|⁴+8t⁶|x|⁶.

Their reproduction supplies integrability of |x|⁶ and moments
E|x|²=1/2, E|x|⁴=1/2, E|x|⁶=1. Finite central differences of the
degree-three homogeneous highest coefficient admit an integrable bound
C_m(|x|²+|x|³). Each difference integral is zero by the whole origin-row
return, so dominated convergence would yield
(3-m)(m+5)E|x|²=0 and select m=3. The required bound and moment-to-limit
transfer must be proved before this is used as a formal supplier. Neither
this analytical route nor the compiled finite obstructions establish
universal H/O exclusion.

Validation for this turn: `DRK_LEAN_CHECK_JOBS=4 make check` passed. The
four new modules add 39 standard-axiom reports and 31 examples. The full
audit revalidated 2,814 reports across 288 registered checks, compiling
six checks and reusing 282; all 297 local modules are covered. A fresh
comment/string-aware scan found no proof holes or custom axiom/opaque
declarations in the 585 active source and registered-check files.
The [verification record](../../checks/ho-symmetric-power-family-verification.json)
records the source identities, independent review and remaining suppliers.
The five-turn review counter advances to two, without closing the goal.

## Evaluation quotient isotropy and the fixed-measure mixed-sector test

This is the third goal turn after the comprehensive five-turn review. The
previous turn was revalidated as progress from its source files, verification
record and successful full check. The current calculation targets the actual
value action and the nonprojective reproduction identity, rather than
postulating a preserved scalar line.

`EvaluationQuotientIsotropy` starts with the same real Hilbert evaluation
E_o and its adjoint, normalized by E_o E_o*=I. An actual carrier isometry U
preserving ker(E_o) determines the value operator A=E_o U E_o*. Orthogonality
and the normalized insertion show

    U E_o* = E_o* A.

From this identity, A is an onto real isometry; products, adjoints and inverses
are compatible with compression. A carrier representation preserving the
origin zero fiber therefore induces a genuine orthogonal representation on
the evaluation quotient. The proof does not require finite value dimension
or a complex scalar structure. Nor does it construct candidate carrier
symmetries from limit uniqueness. The carrier action and zero-fiber transport
remain explicit construction suppliers. Checks recover the actual full
quaternionic value action and demonstrate why arbitrary orthogonal compression
without zero-fiber preservation need not respect multiplication.

`QuaternionicCompactIsotropy` supplies an actual finite calculation. Its
horizontal matrices X(x)=[[0,-conjugate(x)],[x,0]] satisfy

    [X(1),X(i)] = diag(-2i,2i),
    [X(j),X(k)] = diag(2i,2i).

Sum and difference isolate both diagonal factors. On the existing real
coefficient carrier, E_q(c0,c1)=c0+q c1, and unit quaternions a,b give

    E_(a q conjugate(b))(diag(a,b)c) = a E_q(c),
    E_0 diag(a,b) E_0*(v) = a v.

The value action is derived, not supplied independently. The second factor
acts trivially on the origin quotient but nontrivially on coefficient c1.
The label convention here is the dual evaluation label a q b^(-1), not the
homogeneous-point coordinate b q a^(-1). The module keeps these distinct.

The complete compact cubic feature calculation is now tested in all four
isotropy sectors. Set

    R(q) = [[I_2,M(q)],[-M(q)*,I_2]],
    F_a(q) = P_a Sym^3(R(q)),
    dmu = (30/pi^2)(1+|q|^2)^(-7) d^4 q.

The source carrier is the SAME normalized Sym^3(C^4), of dimension twenty;
P_a is the actual projection onto monomials of degree a in the first block
and 3-a in the second. All products use the same tensor metric and measure.
The exact certificate `check_quaternionic_mixed_sectors.py` finds

| Degrees | Value dimension | Integrated feature Gram |
| --- | ---: | --- |
| (0,3) | 4 | I_20 |
| (1,2) | 6 | (3/2) I_20 |
| (2,1) | 6 | (3/2) I_20 |
| (3,0) | 4 | I_20 |

All four have F_a(q) F_a(q)*=(1+|q|^2)^3 I_(d_a), and the same measure has
integral(1+|q|^2)^3=5. The certificate verifies 1,600 integrated feature-Gram
entries, 104 diagonal-kernel entries, 400 origin projection entries, both
isotropy circle actions, determinant-one quarter actions and the nonconstant
mixed origin-row coefficient. The 2,846 exact checks use integer polynomials
and rational arithmetic. The beta-integral moment formula remains an
explicit analytic input, not a Lean theorem or a consequence of that finite
arithmetic certificate.

The mechanism of the defect is separately proved in Lean. For any finite
evaluation matrix E(x), `CompactEvaluationTraceBalance` computes the
diagonal entries of E*E and EE* from the same squared entry norms. Finite
summation and integration give

    exact adjoint reproduction => N = d integral(D).

In this carrier and measure, 20=5d forces d=4. A mixed rank-six sector
therefore cannot reproduce exactly: if its integrated Gram is c I_20, then
20c=30 forces c=3/2. Conversely, exact mixed reproduction would require
diagonal integral 10/3. The statement is unchanged upon realifying both
spaces to dimensions forty and twelve. Only the required column
integrability is assumed; no infinite trace or differentiation under a
presentation limit is used.

This eliminates the mixed sectors in the SAME fixed-measure compact model,
but not in every jointly constructed kernel/measure pair. Multiplying the
measure by 2/3 makes a mixed sector reproduce exactly. The DRK source allows
construction-specified identifications and normalizations; its demand for
exact return rejects a residual cK after those identifications, but does not
identify every candidate's measure with the one above. Thus neither this
trace calculation nor the quotient action closes universal H/O exclusion.
The remaining identification must constrain the actual evaluator, its
maintained measure and the same compatible noncompact action, rather than
insert a scalar-line, one-factor or fixed-normalization premise.

Validation for this step: full `make check` passed with 291 registered
checks and 2,846 standard-axiom reports, covering all 300 local modules.
The three new modules contribute 32 reports and 22 examples. The separate
2,846-check rational certificate is not part of that Lean report count.
Independent review checked the actual quotient construction, both compact
isotropy factors, the trace identity and the certificate. The next
calculation is the horizontal evaluation-jet metric of these same sectors
and its relation to the maintained measure; no metric identification is
silently assumed. See `checks/ho-evaluation-isotropy-verification.json`.

## Horizontal evaluation jets and constant sections

For a normalized real evaluation E:H->V with E E*=I, let J be its spatial
first derivative. `EvaluationHorizontalJet` constructs

    H_J = J(I-E*E),
    G_J = H_J H_J* = JJ* - (JE*)(JE*)*.

The identity is proved using the SAME Hilbert adjoint and normalization.
For an actual differentiable normalized curve E(t), differentiation gives
JE*+EJ*=0 and (E*E)'=J*E+E*J. Consequently

    ||(E*E)' E*c||² = <c,G_J c>.

This identifies the metric with the actual projector response rather than
assuming a scalar Gram law. A moving orthogonal value frame has derivative
B J + C E. Its horizontal jet is B H_J, so its metric is B G_J B*.
The arbitrary vertical term C E cancels. Six Lean checks include an actual
cos(t)/sin(t) quaternionic evaluation curve on the existing real carrier,
all four value coordinates, a nontrivial orthogonal value frame, and the
zero horizontal response when E=I.

The new exact certificate `check_quaternionic_evaluation_jets.py` takes
spatial derivatives of the frozen F_a(q)=P_a Sym³(R(q)) polynomials in all
four real quaternion directions. It retains the symmetric-tensor metric
through exact diagonal similarities and independently checks the tensor
Lie-algebra derivative. At the origin, J_d F_a(0)*=0. For a unit coordinate
direction the full value Gram is 3I_4 in either pure sector; in either
mixed sector its eigenvalues are 1,1,7,7,7,7. Its normalized trace is five,
but the operator is not 5I_6.

The normalized trace convention g_de=Re Tr(H_d H_e*)/d agrees with
Tr(P'_d P'_e)/(2d). Calculating at every real base label q=t gives

    pure:  g(t)=3/(1+t²)² I_4,
    mixed: g(t)=5/(1+t²)² I_4.

The normalized projector overlap with the origin is respectively
1/(1+t²)³ and (1-2t²+3t⁴)/(1+t²)³. The resulting four-real-dimensional
metric-volume ratio is 25/9. All 4,448 certificate checks are exact Gaussian
rational/polynomial calculations, with no analytic moment input. The
finite certificate is not a Lean theorem or a classification of all
possible value representations.

The same sections also permit a direct constant-section calculation.
Write their normalized coefficients as

    F[beta,alpha]=sqrt(mult(beta)/mult(alpha))*P[beta,alpha].

The fixed invertible coordinate change x_alpha=v_alpha/sqrt(mult(alpha))
reduces constancy to vanishing of the nonconstant coefficients of
sum_alpha P[beta,alpha](q)x_alpha. It changes neither the metric nor the
space of actual sections. The formal coordinates z,w,conjugate(z),
conjugate(w) are an invertible complex-linear change of the four real
coordinates, so polynomial constancy is tested completely.

`check_quaternionic_constant_sections.py` finds constant-section dimensions
4,0,0,4 in the four sectors. In each mixed sector the first coefficients
have rank 10 and the first-plus-second coefficients have rank 20. A sparse
certificate uses twenty equations with twenty-six nonzero integer entries;
both inverse orders and the full polynomial nullspaces are checked.
This is 3,926 exact arithmetic checks, independent of any integration.

`CompactMixedCoefficientJets` verifies the mixed (1,2) sector's selected
coefficient calculation in Lean. It starts with the literal six cubic
products from R(q), proves a general twenty-seven-term product-coefficient
identity, and calculates the selected coefficients. The resulting twenty-by-twenty map is injective over complex
source coefficients, proved by the explicit sparse elimination equations.
No matrix-rank premise is imported from Python. Six checks include X1^3:
all selected first-order coefficients vanish, but the selected second-order
z^2 coefficient equals one. The Lean theorem is about formal coefficient
jets. The invertible real-coordinate substitution and raw function-constancy
bridge used by the separate arithmetic certificate have not yet been added
to this module.

The source audit prevents two unjustified selection conclusions. The DRK
working source main.tex 480–558 defines the Hessian/contrast metric for a
scalar positive holomorphic kernel, without a prescription for tracing an
operator-valued evaluation jet. The compact-dual source 201–232 forms the
section measure from the fiber metric and metric volume, then explicitly
normalizes the constant coefficient section to norm one (214–225). This
normalization belongs to the chosen holomorphic determinant realization;
its derivation from C1–C7 is expressly left open at 189–194.

Thus the mixed sectors' nonscalar value Gram is not itself a violation of
a sourced scalar-metric requirement. Their absence of nonzero constant
sections prevents transferring the existing constant-section normalization
without a new identification. Nor does the metric-volume factor 25/9
alone prohibit the 2/3 reproduction correction: normalizing metric volume
to probability cancels a global metric scale. No unconditional H/O
exclusion follows yet. The next construction calculation must supply the
actual required retained section or compatible noncompact transport from
the same reproductive rule.

### Noncompact comparison queued for the next comprehensive review

A primary-source check found an actual quaternionic section model to
compare, rather than another guessed inverse kernel.
[Seppänen, *Quaternionic discrete series for Sp(1,1)*](https://arxiv.org/pdf/math/0703797)
uses a Schmid-operator nullspace in a homogeneous-bundle L² space. Printed
pp12–15, equations (53), (61)–(64), specify a degree-k one-factor isotropy
representation, its bundle cocycle, and coefficient density
(1-|q|²)^k(1-|q|²)^(-4) dq. The displayed K-type ladder on p20, equation
(80), formally matches our pure sectors at (k,j)=(3,0) and mixed sectors
at (1,1), up to exchanging factors. This is a representation-theoretic
comparison, not identification of the actual evaluation quotient.

There is an unresolved threshold discrepancy: Seppänen's preprint prints
k>=1; [Amir-Khosravi's treatment](https://arxiv.org/pdf/1912.04178), printed
p9 and Theorem 3.2.5 on p20, specifies minimal degree n>=2. These statements
were checked against rendered pages. The mixed k=1 match must therefore
remain formal until the range and representation type are resolved.

The next review should match the actual two-factor isotropy action,
bundle trivialization, retained coefficient and reproducing measure.
Neither a six-dimensional K-type nor the displayed density alone supplies
that identification. In particular, no constant-section integrability or
full DRK compatibility conclusion is being inferred from this literature.


Validation for the horizontal-jet and coefficient step: full `make check`
passed with 293 registered checks, 2,859 standard-axiom reports and all 302
local modules covered. The two new modules contribute 13 reports and 12
examples. The coefficient proof calculates all 400 entries in Lean; its
finite algorithm reduced the source build to 39 seconds in Lake. One new
check initially needed explicit integer-to-complex cast normalization;
the corrected full run passed. Independent source/check and arithmetic
certificate reviews passed. See `checks/ho-evaluation-jets-verification.json`.
This completes goal turn four since the last comprehensive review; the
next turn is the scheduled fifth-turn review.

## Second five-turn review and the actual noncompact multiplier

The October 11 cycle-two review freshly reconstructed all active Drk
imports and registered checks, reread the source datum and the exclusion
interfaces, and independently audited the same-return, adjoint, Hamiltonian,
volume, evaluation-quotient and section-jet chains. It found no proof or
coverage defect in those chains. Full root checks and incremental-checker
regression tests passed. This review concerns the active Drk goal graph;
it does not certify the separate Selberg or algebraic subprojects.
The durable record is `checks/ho-comprehensive-review-2026-10-11-cycle2.json`.

The important remaining distinction is between an actual constructed
kernel/action/measure and identification of every competing candidate
with it. `Realizes` identifies limits in its supplied presentation family;
it does not construct another candidate's transport lifts. The primitive
and cubic exclusion endpoints retain their readout, fiber or action
comparison premises. Neither a Hamiltonian for the same skew-adjoint
generator nor determinant-one return independently supplies those premises.

### Literal noncompact action and its diagonal

A primary-source comparison now uses the displayed action in
[Gimperlein--Goffeng, section 7.2](https://arxiv.org/pdf/2512.10018v2),
PDF pages 36--37. It has positive-real homogeneity tau_l(r)=r^l,
section multiplier |J|^-2 tau_l(J^-1), and coefficient measure
(1-|q|²)^(l-2d) dq in quaternionic dimension d, with stated interior
range l>=2d. These formulas are kept in their displayed trivialization.
The boundary-to-interior Szego formula is not assumed to be an interior
reproducing formula at an excluded endpoint.

Put D=1-t² and g_t=D^(-1/2)[[1,t],[t,1]]. The literal calculation is

    g_t inverse = g_(-t),     g_t.0 = t,
    J(g_t inverse,t) = sqrt(D),
    b_l(t) = |sqrt(D)|^-2 (sqrt(D)^-1)^l,
    b_l(t)² = D^(-(l+2)).

`QuaternionicDiscreteSeriesDiagonal` verifies these identities. Its
adjoint theorem uses E_t U=b_l E_0, the same unitary U, and normalized
origin evaluation E_0 E_0*=I to derive E_t E_t*=D^(-(l+2)) I.
There is no guessed off-diagonal kernel in this proof. At t²=1/2,
the diagonal is 2^(l+2); equality with the cubic value 8 forces l=1.
For this action, l=3 instead gives exponent five. A changed coefficient
gauge can change diagonal growth, but it also changes the cocycle and
the sampling norm; it is not equality of the same maintained kernel.

In dimension d=1, the endpoint density would be D^-1 dq. With
x=1-r², four-real-dimensional radial integration gives, up to a positive
constant, (1-x)/x dx. `QuaternionicEndpointMeasure` proves that this
one-dimensional density is not integrable on (0,1), and that nonzero
constant scaling cannot repair it. The next degree has density 1-x and
is integrable. The check suite connects cubic diagonal matching to the
nonintegrability theorem. Full polar-coordinate measure transport and
membership of a retained constant coefficient have not been inferred.

The source range discrepancy remains visible: Seppänen's published paper
still states k>=1, with k the same symmetric-power degree; the later
sources state degree at least two in dimension one. Their written norm
conventions also differ. This review neither silently reindexes the
parameters nor chooses an unverified correction. The new calculation
uses the explicitly displayed action and measure above. In particular,
matching a mixed compact K-type with l=1,m=1 does not identify that
higher K-type as the noncompact evaluation fiber or classify all possible
noncompact mixed bundles.

### Stronger endpoint test selected for continuation

The displayed Szego expression suggests testing the literal degree-one
kernel on two interior arguments,

    K(p,q) = conjugate(1-conjugate(q)*p)
             / normSq(1-conjugate(q)*p)².

This interior extension is an explicit model to test, not a sourced
assertion that the endpoint already has an interior reproducing measure.
It has K(0,q)=1, Hermitian symmetry, and cubic diagonal. All quaternionic
products in the reproduction identity must retain their actual order.

For e_a=1,i,j,k, take the actual two-section finite expansion
g_(a,t)(q)=(K(q,t e_a)-1)/t. If the same kernel reproduces against a
positive measure, origin reproduction gives mass one and the finite
expansion gives

    integral normSq(g_(a,t)) = ((1-t²)^(-3)-1)/t² -> 3.

The pointwise limit is F_a(q)=4 q_a-conjugate(q)e_a, with
normSq(F_a)=normSq(q)+8q_a² and sum_a normSq(F_a)=12 normSq(q).
An exact polynomial certificate checks the rational numerator and the
uniform bound normSq(g_(a,t))<=1444 for |t|<=1/2 on the closed ball.
Dominated convergence would therefore give integral normSq(q)=1.
Together with mass one and normSq(q)<=1, this forces boundary support,
excluding a measure supported in the open ball. Boundary measures are
not excluded by this argument.

The finite algebra has been independently checked; the complete
same-kernel integral expansion, uniform bound and dominated-convergence
bridge are the next Lean target. This is a stronger and better defined
test than assuming scalar phase descent or an exhaustive inverse-kernel
ansatz. The exact report and source limitations are preserved in
`checks/ho-comprehensive-review-cycle2-independent-reviews.json`.
Universal H/O exclusion remains open.

## Exact endpoint reproduction and boundary concentration

The first goal turn after the cycle-two review completes the analytic
bridge selected there. `QuaternionicHardyEndpoint` defines the literal
degree-one endpoint expression with its noncommutative order retained:

    K(p,q) = conjugate(1-conjugate(q)*p)
             / normSq(1-conjugate(q)*p)².

The boundary-to-interior expression in the cited source motivated this
model. Extending it to two interior arguments remains an explicit model
definition, not a claim that the source has already proved interior
reproduction at this endpoint. The module calculates Hermitian symmetry,
the origin row, and cubic diagonal directly from that definition.

For the four real unit axes e_a, it defines the actual finite sections

    g_(a,t)(q) = (K(q,t e_a)-1)/t,
    F_a(q) = 4 q_a - conjugate(q)e_a.

The cancelled finite-difference formula proves pointwise convergence to
F_a as nonzero t tends to zero. It also gives a uniform squared-norm bound
43264 whenever normSq(q)<=1 and |t|<=1/2. This loose bound replaces the
earlier scratch bound 1444; both suffice for dominated convergence, and
43264 is the one now proved in Lean. The limit norms are calculated as

    normSq(F_a(q)) = normSq(q)+8q_a²,
    sum_a normSq(F_a(q)) = 12 normSq(q).

`QuaternionicHardyEndpointReproduction` then works with the same positive
measure and full quaternion-valued kernel products. Origin reproduction
derives integrability of the constant function and integral1=1. Expanding
the two-section norm uses only the origin, origin/marker and marker/marker
products. It derives both integrability and

    integral normSq(g_(a,t))
      = (3-3t²+t⁴)/(1-t²)³ -> 3.

Taking real parts occurs only after the actual quaternionic product and
its integral have been identified. No scalar convolution of real parts
is substituted for the full reproduction identity.

`QuaternionicHardyEndpointMeasure` chooses t_n=1/(n+2) and applies
dominated convergence to these measured finite sections. Their
measurability comes from the required product integrability; their limit
is derived pointwise. Consequently it does not require a measurable label
map as an extra premise, a continuous spatial decoder on a presentation
topology, or a derivative-under-the-integral theorem.

The four limit moments equal three. Summing them gives
integral normSq(q)=1. On the closed ball the nonnegative integrable
function 1-normSq(q) therefore has zero integral, so normSq(q)=1 almost
everywhere. The formal endpoint accepts almost-everywhere closed-ball
support and arbitrary positive sampling measures. Its strict-interior
corollary yields a contradiction with the derived mass one. There is no
assumed invariant radial density, probability normalization or candidate
field identification.

The check suite includes noncommuting kernel labels, the finite value
196 versus limiting value9 on a boundary axis, the origin, zero parameter,
positive sequence parameters, an origin-supported measure obstruction,
and the obstruction for any smaller closed ball. A uniform eight-axis
boundary control satisfies the limiting mass and squared-norm moments.
This control is expressly not a proof of full kernel reproduction.

### What the source allows, and what remains

A fresh source audit found no requirement that the sampling measure live
on the interior geometric chart. DRK main.tex108--146 leaves the concrete
analytic realization to the construction; 314--339 requires its stated
normalization and common presentation. The reproduction integral over
the admitted state in the FPL source does not identify that sampling state
with the interior chart. The Lean analytic interface also distinguishes
evaluation labels X from the sampling space Omega. A boundary Hardy
realization therefore remains to be tested against the full recursive
datum; it is not a legal after-the-fact change to an already-fixed interior
construction.

There is a sharper compatibility obligation for the particular compact
family already calculated. Compact/noncompact homogeneous bundle duality
uses the same isotropy module, hence the same actual origin value fiber.
The frozen Sym3(C4) compact sections have fiber ranks 4,6,6,4 over C.
The cubic quaternionic Hardy endpoint has degree-one fiber rank2. These
cannot be identified as the same value bundle. A rank-six higher K-type
inside a Hardy representation is not its evaluation fiber. However, the
full datum has not made the frozen compact family exhaustive: even
`QuaternionicRadialGaugeAudit` shows why cubic diagonal growth alone does
not determine that family or fiber rank.

The next concrete calculation is the octonionic version of this same
literal inverse kernel. Independent composition-algebra arithmetic gives
sum_a normSq(F_a)=(d+8)normSq(q) in real dimension d, while exact cubic
reproduction gives d limiting norms of three. Thus d=8 would require
integral normSq(q)=24/16=3/2, violating even closed-ball support and mass
one. No associativity is needed for this calculation. The complete
octonionic kernel/integral proof is not yet in Lean, and identifying the
required kernel class from the full datum remains separate.

Validation and independent source reviews are recorded in
`checks/ho-hardy-endpoint-verification.json` and
`checks/ho-hardy-endpoint-independent-reviews.json`. This is progress
toward the original exclusion goal; universal H/O exclusion remains open.


## Octonionic cubic endpoint: closed-ball reproduction is impossible

The quaternionic endpoint test has now been extended to the full eight-real-
dimensional Fano carrier. Write `N` for its Euclidean squared norm and retain
all coordinates in the literal kernel

\[
K(p,q)=N(1-\bar q p)^{-2}\,\overline{1-\bar q p}.
\]

This is a test of this particular proposed coefficient kernel. It is not a
classification of octonionic kernels and does not identify the full datum
with this formula. Octonion products keep their binary parentheses; the
calculation does not use associativity or an octonionic multiplication group.

For each of the eight real unit axes `e_a`, the actual two-section difference
is `(K(q,t e_a)-1)/t`. Its pointwise limit is

\[
F_a(q)=4q_a-\bar q e_a,\qquad
N(F_a(q))=N(q)+8q_a^2,\qquad
\sum_{a=0}^{7}N(F_a(q))=16N(q).
\]

`OctonionicCubicEndpoint` proves these identities using the signed coordinate
permutations given by unit-axis multiplication. It also proves a uniform
bound of 43264 for the squared norms of the actual finite differences when
`N(q) <= 1` and `0 < |t| <= 1/2`. The bound is deliberately loose.

`OctonionicCubicEndpointReproduction` derives mass one and the actual
finite-difference norm integral from the SAME full-valued reproducing
products at the origin and an interior axis marker:

\[
\int N\!\left(\frac{K(q,t e_a)-1}{t}\right)\,d\mu(q)
=\frac{3-3t^2+t^4}{(1-t^2)^3}.
\]

The real coordinate is taken after the full octonion products and their
Bochner integrals. No scalar-only convolution or independent jet norm is
substituted. The origin equation supplies both the integrability of one and
its integral one, so no probability premise is added.

`OctonionicCubicEndpointMeasure` takes `t_n=1/(n+2)` and uses dominated
convergence on those finite sections. Their norms each have integral three.
Summing gives

\[
16\int N(q)\,d\mu(q)=8\cdot3=24,
\qquad\int N(q)\,d\mu(q)=\frac32.
\]

This contradicts `N(q) <= 1` almost everywhere and mass one. Thus no positive
measure with sample labels in the CLOSED octonionic unit ball reproduces
this kernel by its own pointwise pairing. Sampling may use an arbitrary
measurable space and the complete octonion carrier; no restriction to a
quaternionic slice, invariant density, a priori label measurability, or
interchange of differentiation and integration is assumed. The boundary
escape left open by the quaternionic endpoint is closed for this expression.
An eight-axis probability control has mean squared radius one, but each
first-section norm mean is two, not the required three. It is a moment test,
not a reproducing model.

### What remains to identify from the full datum

The independent source audit found a useful separate compact diagnostic.
Let `D(q)=1+N(q)` and use the actual quaternionic evaluator
`Etilde_q(a,b)=D(q)(a+qb)` with the standard real metric on `H^2`.
Its same-adjoint kernel is `D(p)D(q)(1+p conjugate(q))`, with cubic diagonal
`D(q)^3` and complex value-fiber rank two. A direct radial integral calculates
`integral Etilde_q^* Etilde_q dmu=I` for the specified positive measure
`dmu=(12/pi^2) D(q)^(-7) d^4q`: the two diagonal moments are each `pi^2/12`
before normalization, and the odd cross moments vanish. This new measure
integral has NOT yet been formalized in Lean. It defines a separate component
diagnostic and cannot be substituted into a previously fixed failed proposal.
No full recursive closure or common compact/noncompact transport has been
provided for it.

That calculation prevents identifying every compact cubic-diagonal kernel
with the frozen symmetric-cube fibers merely from adjointness, positive
reproduction and value rank. Its normalized evaluation overlap with the
origin is `(1+N(q))^(-1)`, while the literal cubic Hardy endpoint gives
`(1-N(q))^3`. These have different horizontal metric coefficients, despite
the shared cubic raw-diagonal exponent. Their metric and phase jets must
be compared using the SAME evaluation maps and the identifications actually
required by the full reproductive construction. The source's holomorphic
complex Hessian theorem is conditional on that representation and cannot
be silently applied to this quaternionic evaluator.

Universal H/O exclusion therefore remains open. The next calculation is the
joint normalized evaluation metric and phase response, together with a source
trace of why the construction must identify those responses. The full source
does not itself restrict sampling to an open geometric ball or make the
frozen compact representation exhaustive.


## Compact/noncompact jets and the same-measure projection target

The third completed goal turn after the second comprehensive review tests
both metric and phase from the actual evaluation maps. Write
`C(u,v)=conj(u)v`, `N(q)=|q|^2`, and `phase(q)=q-Re(q)`.
The gauged compact tautological kernel, after explicitly conjugating its
labels, has mixed derivative `C`. The literal noncompact cubic Hardy
endpoint has

```
M(u,v) = 4 Re(conj(v)u) - conj(u)v
       = 3 Re(C(u,v)) - phase(C(u,v)).
```

`QuaternionicHardyMixedJet` calculates this by two ordinary directional
derivatives of the rational kernel, with no integration or unspecified
limit differentiated. `QuaternionicEndpointOverlap` derives the exact
normalized overlaps `(1+N(q))^(-1)` and `(1-N(q))^3`, respectively. A radial
real gauge does not change either normalized overlap. The corresponding
second radial derivatives at the origin are `-2 N(u)` and `-6 N(u)`.

`QuaternionicDualJetObstruction.scale_zero_of_metric_phase_match` allows
any map `A:H->H` and common real normalization `c`. The conditions

```
Re(M(Au,Av)) = c Re(C(u,v))
N(phase(M(Au,Av))) = c^2 N(phase(C(u,v)))
```

force `c=0`. The metric readings at `1`, `i`, and their cross pair imply
`N(A1)=N(Ai)=c/3` and `Re(conj(A1)Ai)=0`. The phase norm then gives
`c^2/9=c^2`. This tests a specified pair of actual kernels. It does not
assert that every compact-dual realization uses the gauged tautological
kernel or satisfies this particular comparison.

A new positive control makes the scope essential. On the real Hilbert
space of nine quaternion slots, define insertion `T_u(w)` as two copies
of the four real coordinate multiples of `w`, followed by `u*w`. Let
`E_u=T_u*` with the SAME ordinary real Hilbert metric. The complete
calculation is

```
E_u E_v* (w) = [2 Re(conj(u)v) + conj(u)v] w
            = conj(M(u,v)) w.
```

`QuaternionicDualJetPositiveControl` proves this adjoint identity and the
full finite Gram sum as a norm square for arbitrary quaternionic
coefficients. Its real metric equals the Hardy metric and its imaginary
part has the reversed sign. The carrier is auxiliary and not claimed
minimal. No global compact homogeneous bundle, cubic diagonal, sampling
measure, or recursive reproductive closure is supplied by this local
control. It nevertheless disproves the proposed inference from local
adjointness plus metric/phase matching to a general H exclusion.

The fresh source audit confirms why a stronger global test is needed.
Cartan duality keeps the isotropy algebra and reverses the tangent bracket;
it does not identify the positive compact and noncompact section
representations. The construction sources use canonical versus
anticanonical determinant fibers and explicitly distinguish the two
Hilbert spaces. A common normalized evaluation naturality identity would
transport metric and phase together, but that identity must be calculated
for the actual candidate. It is not supplied by the abstract duality name.

The next candidate-specific calculation uses the compact half-spin bundle
on `S^4`. [Camporesi and Higuchi, section 5.2, equations (5.34), (5.37), and
(5.44)-(5.52)](https://arxiv.org/pdf/gr-qc/9505009) give the complex
multiplicity-one sectors with dimensions `d_k=4 choose(k+3,3)` and canonical
rough-Laplacian energies `e_k=1+k(k+4)` at unit sectional curvature.
These are primary-source representation results, not representation theory
already formalized in the repository. `QuaternionicCompactSpectralGap`
proves only their finite arithmetic consequence: no nonempty finite set
of DISTINCT sectors has dimension-weighted mean three. The ground deficit
`d_0(e_0-3)` is `-8`; each positive-index deficit is at least `48`.
The first examples have means one, six, and five for `{0}`, `{1}`, and
`{0,1}`. Arbitrary weights `3/5,2/5` on the first two energies, or six copies
of the ground sector plus one next sector, instead give three. Those
controls expose exactly why arbitrary positivity or unproved multiplicity
cannot replace the projection calculation.

The required global suppliers remain explicit:

1. Identify the actual compact value-isotropy bundle and its full group
   action from the same evaluation quotient; do not impose the half-spin
   bundle merely because its value rank matches.
2. Realize the kernel with the SAME invariant local section measure and
   value metric. Exact selfadjoint reproduction should make its integral
   an orthogonal projection in that section-L2 space.
3. Prove the actual irreducible decomposition and multiplicity. In the real
   category, the quaternionic division commutant has only zero/one
   idempotents; this is an available route, not a proved supplier here.
   The cited complex multiplicity theorem cannot silently select the field.
4. Derive finite rank and dimension weights. Homogeneity and the trace of
   each spectral projector should give relative weights `d_k/sum d_k`;
   a freely weighted positive kernel is insufficient.
5. Identify the evaluation connection and calibrated horizontal metric.
   The central isotropy `(-1,1)` reverses tangent directions but acts by a
   scalar sign on the value fiber; equivariance would force any vertical
   first derivative to vanish. On unit `S^4`, stereographic coordinates
   have metric `4|dq|^2` at zero, so the trace over four unit tangent
   directions equals the coordinate evaluation coefficient. This scale
   and connection identification still need to be derived in the same
   construction.

This global projection route is the best next calculation. It applies
first to the specified compact quotient paired with the literal Hardy
endpoint; it is not yet an exhaustive H/O classification. The octonionic
closed-ball reproduction obstruction remains valid for its specified
literal kernel. Universal H/O exclusion remains open.


## Same-measure projection and complete compact frame reproduction

The fourth goal turn after the second comprehensive review strengthens two
analytic connections and closes the compact-chart omission for one actual
kernel. It does not identify every H/O realization with this kernel.

### No positive measure on the complete compact norm-cubic model

`QuaternionicCompactNormCubic` keeps the full quaternionic products and uses
homogeneous frames `(1,q)` for finite labels and `(0,1)` for infinity. Define

```
pair(u,v) = sum_i u_i conjugate(v_i)
K(u,v) = normSq(pair(u,v)) * pair(u,v).
```

Its affine restriction is exactly the previously calculated positive
`QuaternionicWeightedCubicEvaluation` kernel. The same twelve quaternionic
features extend to the infinity frame and calculate this full kernel.
No new Hilbert pairing or scalar phase projection is introduced.

Four labels suffice: `0`, `1/2`, `-1/2`, and infinity. For a finite sample
`q`, the real part of the even-section excess equals
`normSq(q)/2 + Re(q)^2`; it vanishes at infinity. Reproduction of the origin
row forces the integral of this nonnegative excess, multiplied by any
nonnegative sampling weight, to be zero. At almost every contributing
finite sample, the label is therefore zero. The remaining half-marker
pairing is then the origin diagonal pairing plus `1/64` times the infinity
diagonal pairing. Reproduction requires its integral to equal `65/64`;
the actual half-marker diagonal is `125/64`. This is a contradiction even
when the measure charges infinity.

`no_weighted_reproduction` proves that result for an arbitrary measurable
sampling type and arbitrary label map; only the required product
integrability is assumed. `no_gauged_reproduction` handles any real frame
gauge nonzero at the four probes. Its square becomes the sampling weight
in the SAME integral. Finally, `unitFrame_norm`, `normalized_eq_gauge`, and
`normalized_diagonal` calculate the actual unit homogeneous frames and
identity diagonal, and `no_normalized_reproduction` applies the obstruction
to that normalized compact kernel. This is not an argument that a failed
candidate may change its measure and become admitted: it excludes every
positive sampling measure for this specified kernel and its gauges.

### Coefficients derived from the reproducing integral

`SameMeasureProjectionCoefficients` treats kernels as full matrices over
`R`; a four-dimensional real value fiber therefore includes all quaternionic
coordinates without selecting a complex line. Let `P_k` be finitely many
nonzero sectors with literal orthogonal convolution under one measure:

```
P_k *mu P_l = (if k=l then P_k else 0).
```

The finite integral calculation gives
`(sum a_k P_k) *mu (sum b_k P_k) = sum a_k b_k P_k`.
Convolution with a single sector isolates its coefficient. This derives the
required independence operationally from the same reproduction identities.
Consequently exact reproduction of `K=sum a_k P_k` forces `a_k^2=a_k`, hence
`a_k=0` or `1`. A nonzero kernel selects a nonempty unweighted subset.
The last theorem feeds these derived coefficients into the existing
compact spectral arithmetic, ruling out the displayed dimension-weighted
mean three.

The sector kernels, their complete finite decomposition, and their
orthogonality under that same measure still must be constructed for the
actual compact candidate. This theorem does not assume or prove that every
abstract realization already comes with the cited half-spin spectrum.
The tests include a full real four-coordinate model and demonstrate that
free positive weights fail exact reproduction; a different measure changes
the convolution, so a normalization cannot be silently moved between tests.

### Evaluation covariance supplies a horizontal derivative

`EvaluationIsotropyParity` uses a real Hilbert carrier, its complete value
space, and the actual evaluation `E` and derivative `J`. Suppose one carrier
transport `U` satisfies `U U*=I` and the same scalar sign `sigma` satisfies

```
E U = sigma E,     J U = -sigma J,     sigma^2=1.
```

Then `(J U)(E U)*=J E*=-J E*`, so `J E*=0`. The derivative parity is itself
derived from the explicit curve identity
`F(-t) U = sigma F(t)` and its ordinary derivative at zero. No derivative
passes through an unspecified presentation limit. Therefore the existing
horizontal jet `J(I-E*E)` equals `J`, and its metric equals `J J*` in this
specified equivariant frame. A moving value frame can still add a vertical
term; the existing horizontal projection removes it, as the new tests check.

For the actual quaternionic evaluator `E_q(a,b)=a+q b`, the isotropy element
`(-1,1)` takes `q` to `-q` and acts by minus identity on ALL quaternionic
values. The new checks instantiate the reflected curve and conclude its
vertical contraction is zero. Applying the general result to the full
compact homogeneous bundle still requires that bundle and its evaluation
transport to be supplied by the construction.

### Why the remaining global identification matters

The fresh source audit found a concrete higher-mode control in the same
half-spin bundle. Using the normalized sector kernels in
[Camporesi--Higuchi](https://arxiv.org/pdf/gr-qc/9505009), the norm-cubic kernel
has weights `3/5,2/5` on modes zero and one. A different positive combination
with weights `5/6,1/6` on modes zero and two has the same quadratic metric
coefficient three and the same local phase, but differs at fourth order.
After the common cubic coordinate gauge their origin rows are respectively
`1` and `1+7R^2/(6(1+R))`, while both diagonals are `(1+R)^3`. These are
primary-source-based analytical calculations in the review record, not new
Lean representation or existence theorems.

The existing `QuaternionicCompactRecentring.kernel_eq_of_recentring` can
identify the literal norm-cubic kernel from its specified cocycle AND its
constant whole origin row. Neither condition may be replaced by the single
normalization `K(0,0)=1`. Alternatively, exact projection in the same section
measure can constrain all modes without a constant-row assumption. A
continuous compact kernel with finite invariant measure gives a compact
integral operator; idempotence would yield finite rank and hence finite
spectral support. These analytic suppliers, the actual real value bundle,
and the maintained metric identification remain to be established.

There is also a carrier distinction: the earlier irreducible
`Sym^3(C^4)` twenty-dimensional carrier has isotropy quotients of dimensions
four and six, while the two half-spin modes have dimensions four and sixteen
and form a different reducible twenty-dimensional carrier. The same total
dimension does not identify their evaluations, measures, or value fibers.

The best next calculation is therefore the actual origin section and its
value-isotropy action in the construction-prescribed frame, or the complete
same-measure compact section projection if that origin section is not
constant. No invariant primitive line, fixed scalar field, spectral
exhaustion, or new datum clause has been inserted. Universal H/O exclusion
remains open; the next goal turn is the scheduled comprehensive review.
