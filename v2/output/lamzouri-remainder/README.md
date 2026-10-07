# Lamzouri remainder and RKHS bridge

Latest follow-up: [Gram remainder and window covariance](gram-window-progress.md)
adds the stronger coefficient-eight leakage bound, a checked finite Gram
projection proof, interval examples, and an all-mode arithmetic certificate
at support width 2.1.

Exploration dated October 4, 2026 (America/Chicago). This addresses retaining
the losses in the Hilbert-space argument and connecting them to the local DRK
development. No new asymptotic proportion of zeta zeros is claimed.

The follow-up [dual-pair review](dual-pair-review.md) traces the actual Lean
definition of Q and develops the manuscript's concrete Mellin/Fourier and
Casimir connections, including the required radial measure correction. It
also derives the magnitude-based exclusion criterion, an approximate-state
version, and the boundary coefficient an arithmetic construction would need
to cancel.

The subsequent [zero-state path exploration](zero-state-path.md) tests that
proposal against Picard cusp modes, audits the existing native resolvent and
faithful-packet constructions, and derives an explicit nonreal-pair counting
remainder. Its conditional domain/residual estimate is checked in
[SpectralExclusion.lean](SpectralExclusion.lean).

## Findings and recommendation

There is a direct Hilbert-to-RKHS construction using the paper's existing
Fourier features. It preserves their norm, kernel and tensor second moment.
Our best near-term contribution is a reusable, formally checked construction
and a stability refinement of the finite Hilbert inequality. An improved
number-theoretic constant requires an additional quantitative spacing argument.

The discarded Bessel term alone is not an invariant of the configuration:
it depends on the orthonormal basis. A better quantity is the full counting
slack, which controls distance from a canonical operator associated with the
paper's nested subspaces. Exact kernel transport preserves this information;
transport alone cannot force it to be positive.

A public [related research draft](https://github.com/ainta/zeta-simple-zeros)
already uses a spectral stability penalty and short blocks of zero spacings
to claim an improved proportion. I inspected its argument but did not
independently verify its arithmetic estimates or numerical certificate.
Retaining stability is therefore not, by itself, a novelty claim. A direct
application of that spectral penalty to Lamzouri's Fourier features, and its
formal verification, are more specific contribution candidates.

## Sources and current formal status

The source paper is [Lamzouri, arXiv:2609.02882v2](https://arxiv.org/html/2609.02882v2),
September 8, 2026. Proposition 2.1 supplies the finite configuration argument;
Section 3 supplies the arithmetic second-moment estimate. Its baseline
constant is

\[
C_0=\frac32-\frac1{\sqrt2}\cot\frac1{\sqrt2}=0.672500703679\ldots.
\]

The accompanying [AxiomMath development](https://github.com/AxiomMath/ZetaZerosV2/tree/1d7edeb4e67096f9da1b37cd4b763e8b73886655)
was inspected at commit `1d7edeb4e67096f9da1b37cd4b763e8b73886655`. Its October 3
update makes its main theorem unconditional, superseding the more limited
certificate described in the paper's appendix. This review inspected its
source and did not build it. It uses Lean 4.34.0-rc2; this workspace uses
4.29.1, so direct imports need a version decision.

The useful external entry points are `Hilbert/AlphaExpansion/KernelBessel.lean`,
`AdaptedBasis.lean`, and `SecondMoment.lean`. They already supply much of the
finite Hilbert argument; the project should be extended rather than recreated.
[sources.json](sources.json) records revisions and the hash of the reviewed
stability draft.

The exploratory Lean files here are outside the active `Drk` imports. Their
roles are:

| File | Scope |
| --- | --- |
| [FeatureRKHS.lean](FeatureRKHS.lean) | Construct an RKHS from a Hilbert feature family; identify its sections and kernel with the original features and Gram pairing. |
| [KernelRemainder.lean](KernelRemainder.lean) | Projection remainder, equality case, transport by the existing DRK operator, preserved second moment, conditional proportion algebra. |
| [FlagDefect.lean](FlagDefect.lean) | Exact finite-matrix slack identity, conditional lower bound by residual energy, saturation example, and the scalar spectral-penalty inequality. |
| [SpectralExclusion.lean](SpectralExclusion.lean) | Explicit-domain imaginary-parameter residual bound, exact and approximate state exclusion, and a resolvent-pencil residual identity. |

These do not yet instantiate the Fourier features as Lean `L²` elements,
construct Lamzouri's tensor operator, or prove the spectral counting theorem
below in Lean. Those connections are explicit remaining obligations.

## The Hilbert-to-RKHS construction

Let a Hilbert space \(H\) contain features \(\phi_x\), indexed by a set \(X\).
Use the convention that the inner product is linear in its second argument,
as in Lean. Put

\[
H_\phi=\overline{\operatorname{span}}\{\phi_x:x\in X\},\qquad
(Jh)(x)=\langle\phi_x,h\rangle.
\]

The map is injective on \(H_\phi\): a vector invisible to every feature is
orthogonal to its own closed span. Evaluation is bounded by
\(|(Jh)(x)|\leq\|\phi_x\|\|h\|\). Give the image the inherited Hilbert norm.
It is an RKHS with

\[
k(x,y)=\langle\phi_x,\phi_y\rangle,\qquad J\phi_y=k(\cdot,y).
\]

This constructs the evaluation structure; it does not suppose that ordinary
point evaluation on an arbitrary `L²` space is defined. Nor does it add an
injectivity assumption on all of an ambient Hilbert space. Invisible directions
are removed by using the closed feature span. For a finite label set this
produces a finite-dimensional RKHS. Taking all complex labels produces the
entire-function space relevant here.

Our installed mathlib already has `RKHS.OfKernel` and
`RKHS.OfKernel.kernel_ofKernel`, the positive-kernel construction. The feature
construction in this folder takes the complementary route and supplies an
explicit isometric inclusion into the original Hilbert space. For an `L²`
feature family, this inclusion can supply the realization map currently
requested by `DRK.Analytic.integral_returns_kernel`; a separate norm or
measure need not be chosen.

### Specialization to the Fourier features

Use the paper's real, even, compactly supported \(\eta\), normalized by
\(\int\eta^2=1\), and set

\[
f_z(u)=\eta(u)e^{-2\pi iuz},\quad
\phi_z=f_{\bar z},\quad K(t)=\int\eta(u)^2e^{-2\pi iut}\,du.
\]

Then

\[
(Jh)(z)=\int\eta(u)h(u)e^{2\pi iuz}\,du,
\qquad k(z,w)=K(z-\bar w).
\]

The kernel identity uses evenness of \(\eta^2\); the conjugation in the feature
label reconciles the paper's inner-product convention with Lean's. This is a
weighted Paley–Wiener type RKHS of entire functions. At real labels,
\(k(x,x)=1\). At nonreal labels the diagonal is generally not one. If the
support is contained in \([-\lambda,\lambda]\), then
\(k(z,z)\leq e^{4\pi\lambda|\operatorname{Im}z|}\), so evaluation is bounded.
Differentiated evaluation also has bounded Fourier features, since
multiplication by powers of \(u\) is bounded on that support.

The original Fourier integral identity is equation (2.9) of
[Lamzouri's paper](https://arxiv.org/html/2609.02882v2#S2).
The RKHS formulation and the proposed connections here are our deductions
from that identity.

The tensor space likewise becomes an RKHS on \(\mathbb C^2\), with product
kernel \(k(z_1,w_1)k(z_2,w_2)\). Under \(J\otimes J\), each
\(f_z\otimes f_z\) becomes \(k_{\bar z}\otimes k_{\bar z}\). For a conjugation
invariant multiset, reindexing carries the complete tensor to
\(\sum_z m_z k_z\otimes k_z\). Its norm is unchanged.

This is where the original complex squares must be retained. The second
moment is \(\sum_{z,s}m_zm_sK(z-s)^2\), not the sum of absolute squares of
those individual numbers. Conjugation symmetry gives the nonnegative global
tensor norm; replacing individual summands changes the problem.

### Structures this makes available

* Real translations preserve \(k(z,w)\) and act unitarily on the feature space.
  Their section images can feed `KernelSectionExtension` directly.
* The conjugation \(Ch(u)=\overline{h(-u)}\) becomes
  \((C F)(z)=\overline{F(\bar z)}\). A reusable conjugate-linear section
  extension would connect this real structure to the adapted-basis argument.
  The current section-extension API is complex-linear.
* The transported tensor and its projections carry the same remainder.
  To identify Hilbert–Schmidt operators canonically, preserve the real
  structure as well as the kernel.
* Derivative sections and Gram matrices of values and derivatives become
  available for studying collisions and multiplicity. A new counting theorem
  for those derivative features would still be required.

An RKHS representation is not a proof that this kernel realizes the complete
DRK simultaneous recursive datum. In particular, no physical state evolution,
intrinsic metric-volume identification, or whole-space Euler quadratic is
obtained merely from the representation.

## Self-adjoint generators and the zero-spectrum question

If the user's \(Q\) denotes a unitary return, a self-adjoint logarithm exists:
choose a bounded real argument on the unit circle and set
\(H=\operatorname{Arg}(Q)\) by the Borel spectral calculus. Then
\(Q=e^{iH}\). This logarithm is not uniquely determined by a single return:
the phases lose integer multiples of \(2\pi\). In particular, the bounded
principal logarithm cannot itself have all the unbounded zero ordinates as
its eigenvalues.

For a specified strongly continuous unitary group, [Stone's theorem](https://web.math.princeton.edu/~nelson/books/flows.pdf)
instead gives a unique, possibly unbounded, self-adjoint generator:

\[
U(t)=e^{itH}.
\]

Exact kernel preservation first gives an isometry. Surjectivity is required
for unitarity; the existing `unitaryOfWeightedSections` theorem derives it
from an onto label action with nonzero weights. A continuous group and its
parameterization still have to be supplied by, or derived from, the actual
action. In local Lean, `Q` often denotes the skew-adjoint generator itself:
in that notation \(H=-iQ\) and \(U(t)=e^{tQ}=e^{itH}\).

For the Fourier features, this generator can be calculated without an abstract
existence theorem:

\[
(U(t)h)(u)=e^{-2\pi iut}h(u),\qquad
(H_{\rm freq}h)(u)=-2\pi u\,h(u).
\]

On the effective `L²` space supported where \(\eta\ne0\), it is bounded and
self-adjoint. Its spectrum is the essential range of \(-2\pi u\), contained
in \([-2\pi\lambda,2\pi\lambda]\). With Lebesgue measure it has no nonzero
eigenvectors: a level set \(u=c\) has measure zero. The full Fourier feature
span identifies with this effective space by uniqueness of the Fourier
transform; this analytic identification is not yet formalized here.

Consequently the RKHS already has a self-adjoint generator, but its spectrum
describes Fourier frequencies. The zero labels on the features are not its
eigenvalues. Likewise, the finite symmetric operator \(A\) used below has a
real spectrum even for configurations with nonreal labels; it does not make
those labels real.

For a Hilbert–Pólya argument, the needed additional theorem has the form

\[
\xi(\rho)=0\quad\Longrightarrow\quad
\frac{\rho-1/2}{i}\in\sigma(H),
\]

for every nontrivial zero, with self-adjointness proved independently of the
conclusion. For \(\rho=\beta+i\gamma\), this spectral parameter is
\(\gamma-i(\beta-1/2)\). Its reality would force \(\beta=1/2\).
A full spectral realization would also establish the converse and match
multiplicities, for example through a rigorously regularized determinant or
an adequate trace formula. Encoding only \(\gamma\) discards the horizontal
information and cannot establish this implication. Self-adjointness permits
repeated eigenvalues, so zero simplicity requires an additional argument.

There are two concrete extensions worth distinguishing:

* **Construct a discrete-spectrum operator from a resolvent.** The local
  `selberg-zeta/SelbergZeta/UnboundedResolvent.lean` already proves actual
  self-adjointness, including equality of adjoint domains, for
  \(H=R^{-1}-aI\) from an injective symmetric bounded resolvent \(R\).
  Compactness supplies an eigenbasis; `ResolventSpectrum.lean` supplies finite
  multiplicities. The open problem is an arithmetic construction and a
  spectral identity with \(\xi\), not the abstract resolvent theorem.
* **Investigate a de Branges realization.** These RKHSs have symmetric
  multiplication operators with self-adjoint extensions whose spectra are
  controlled by associated entire functions; see
  [Silva–Toloza](https://arxiv.org/abs/1706.09400).
  This is a relevant framework, not an established property of our weighted
  Fourier RKHS. Check the de Branges axioms and the actual spectral entire
  function before identifying any spectrum with zeta zeros.

Improving the paper's proportion does not require completing this full
Hilbert–Pólya program. The remainder route below is a smaller contribution
with explicit arithmetic inputs.

## Retain the full counting slack

Work in the real form of the finite feature space determined by \(C\).
The conjugation invariant tensor corresponds to a real symmetric operator

\[
A=\sum_{x\text{ real}}m_x f_xf_x^*
 +2\sum_{z\text{ pair representative}}m_z(g_zg_z^*-h_zh_z^*).
\]

Write \(M=\operatorname{tr}A\) for total multiplicity, \(n\) for the number
of simple real labels, and \(S=\|A\|_{\rm HS}^2\). Let \(U\subseteq V\subseteq W\)
be the paper's three nested spans. Put

\[
u=\dim U,\quad b=\dim(V\cap U^\perp),\quad
a_U=\operatorname{tr}(P_UA),\quad
a_L=\operatorname{tr}((I-P_V)A).
\]

The adapted-space estimates give \(a_U\geq2u\), \(a_L\leq0\), and \(b\leq n\).
Define \(B=P_U+P_V\), which acts as 2, 1, and 0 on the three successive
orthogonal blocks. Expanding a squared norm gives the exact identity

\[
\boxed{
S-2M+n=\|A-B\|_{\rm HS}^2
       +2(a_U-2u)-2a_L+(n-b).
}
\]

Every term on the right is nonnegative. In particular,

\[
n\geq 2M-S+\|A-(P_U+P_V)\|_{\rm HS}^2.
\]

This derivation identifies both equality and near equality. If the full
slack \(\Delta=S-2M+n\) is small, then \(\|A-B\|_{\rm HS}\leq\sqrt\Delta\),
\(a_U-2u\leq\Delta/2\), \(-a_L\leq\Delta/2\), and \(n-b\leq\Delta\).
The quantity is independent of coordinates once the flag is fixed. Under
simultaneous unitary transport of the operator and subspaces it is unchanged.
The finite coordinate identity and its conditional inequality are the
statements in `FlagDefect.lean`; connecting its hypotheses to the external
adapted-space theorems remains to be formalized.

### Why the Bessel term alone is insufficient

For two unit real features with overlap \(c\), the operator eigenvalues are
\(1\pm c\), so \(\Delta=2c^2\). In its eigenbasis the discarded Bessel term
is zero. In the basis starting with the first feature it is
\(2c^2(1-c^2)\). The remaining diagonal loss is \(2c^4\).
Thus a Bessel remainder can approach zero while the full slack approaches two.
Both bases are compatible with the flag when \(U=0\) and \(V=W\).

This also explains why retaining a nonnegative term is only a first step:
we need a lower bound on that term from the actual configuration, not merely
its existence.

## A spectral route that exposes the arithmetic input

The [existing stability draft](https://github.com/ainta/zeta-simple-zeros/blob/040c5e899e658aed7b56a2a87f501798fe10761d/paper/riemann.tex)
uses the convex penalty

\[
\Psi(t)=\begin{cases}(t-1)^2,&0\leq t\leq2,\\2t-3,&t\geq2.\end{cases}
\]

Its finite-matrix lemma states that, for \(P=VV^*\) with \(n\) columns of
norm at most one and Hermitian \(Q\) having at most \(b_+\) positive
eigenvalues,

\[
\|P+Q\|_{\rm HS}^2\geq4\operatorname{tr}(P+Q)-3n-4b_+
 +\operatorname{tr}\Psi(V^*V).
\]

Here is a direct application to the finite Fourier model. Let \(P\) be
the sum of the simple-real rank-one operators and \(Q=A-P\). If there are
\(r\) distinct multiple-real labels and \(k\) nonreal pairs, the positive
index of \(Q\) is at most \(r+k\): its positive summands span at most that
many directions, and subtracting a positive operator cannot increase that
index. Also \(M\geq n+2(r+k)\). Therefore, with the exact simple-feature
Gram matrix \(G_{ij}=K(x_i-x_j)\),

\[
\boxed{n\geq2M-S+\operatorname{tr}\Psi(G).}
\]

This is a mathematical derivation using the stated stability lemma, not
yet a Lean theorem in this folder. It suggests replacing the draft's sampled
finite matrix and tail comparison by the paper's exact Fourier feature space.
We still need to compare hypotheses carefully and establish novelty before
presenting it as a new result.

A short proof route for the stability lemma is also available. Split
\(Q=Q_+-Q_-\), use positivity to discard \(2\operatorname{tr}(PQ_+)\), and
apply \(q^2\geq4q-4\) to the positive eigenvalues of \(Q\). In an eigenbasis
of \(P\), write \(t_i=(Q_-)_{ii}\geq0\); discard the nonnegative off-diagonal
energy and use

\[
(p-t)^2+4t\geq2p-1+\Psi(p).
\]

This avoids a separate von Neumann trace inequality. Zero eigenvalues account
for the dimension difference between \(VV^*\) and \(V^*V\), since
\(\Psi(0)=1\). The scalar inequality is checked in `FlagDefect.lean`.
The spectral decomposition, index bound and Gram-spectrum bookkeeping are
remaining Lean work.

### What would yield a larger proportion

Let \(D=\operatorname{tr}\Psi(G)\). If, for one fixed admissible kernel,

\[
S\leq C N+o(N),\qquad D\geq a n-bN-o(N),\qquad a<1,
\]

then

\[
\liminf\frac nN\geq\frac{2-C-b}{1-a}.
\]

The algebra with an explicit error is checked in `proportion_gain`.
An improvement over \(2-C\) requires \(a(2-C)>b\); a merely positive but
sublinear defect is insufficient.

For a positive Gram block, the elementary spectral estimate
\(\operatorname{tr}\Psi(G_B)\geq\min\{1,2\sum_{i<j}|(G_B)_{ij}|^2\}\)
connects the defect to overlaps. If every eigenvalue is at most 2, use
\(\operatorname{tr}(G_B-I)^2\); otherwise one eigenvalue already contributes
more than 1. Convex trace pinching allows disjoint blocks to be combined.

The remaining arithmetic task is to prove an effective local overlap bound
and accumulate enough blocks using spacing/span control. Keep the test
function fixed while taking the height limit; justify smoothing and any later
kernel limit uniformly. The related draft already explores block spacing
certificates. Reproducing its claimed constant without verifying these inputs
would not establish an improvement.

## What the existing DRK development supplies

| Existing component | Application and remaining connection |
| --- | --- |
| `KernelSectionExtension.lean` | Derives a unique full isometry from section Gram return. Apply to the Fourier RKHS after calculating the section action. Extend to maps between different presentations, and to conjugate-linear maps preserving the real structure. |
| `KernelTransport.lean` | Preserves inner products and norms under exact return. Already used by the new moment and projection-gap lemmas. |
| `Analytic.lean` and `KernelRepresentation.lean` | Integral/Parseval reproduction. The feature-space inclusion can supply an actual `L²` representation, while the maintained measure must remain explicit. |
| `KernelJetTransport.lean` | Carries derivatives of section families. Useful for derivative evaluation and near-collision Gram estimates after establishing the concrete Fourier differentiability statements. |
| `KernelBoundaryResponse.lean` | Orthogonal decomposition and zero-remainder criteria. Conceptually useful, but its response line must not replace the paper's whole feature span. |
| `ReturnInvariant.lean` | Exact Gram return and defect calculations. Supplies representation control, not a positive arithmetic remainder by itself. |
| `selberg-zeta/.../HilbertSchmidt.lean` and `L2Kernel.lean` | Separate package with basis-independent energy and integral-kernel norms. Candidate support for the tensor/operator bridge; not currently part of the active DRK import closure. |

## Limits established by explicit examples

Orthogonal real features with multiplicity one or two saturate the finite
counting inequality. This rules out a universal strictly positive gain based
only on normalization, conjugation symmetry and exact kernel transport.

There is also a Fourier example. Take \(\eta=1\) on \([-1/2,1/2]\) and zero
elsewhere, allowed in Proposition 2.1 with a larger containing support interval.
Features at distinct integer labels are orthonormal, so \(\Delta=0\).
Yet the translation generator \(Q=-2\pi i u\) has no common scalar quadratic
on the whole feature space. Even its best scalar quadratic residual on a
unit real-label feature is positive:

\[
\min_{\omega^2\in\mathbb R}\|(Q^2+\omega^2)f_x\|^2
 =16\pi^4\operatorname{Var}(u^2)=\frac{4\pi^4}{45}>0.
\]

Thus a positive whole-space jet quadratic residual does not by itself lower
bound the counting slack. This is a diagnostic about an attempted bridge;
it is not a counterexample to the full DRK datum. The existing tangent-carrier
dimension-selection results cannot be applied to this infinite-dimensional
Fourier space without identifying their actual hypotheses and carrier.

## Proposed order of work

1. **Finish the exact RKHS realization.** Instantiate the checked feature
   construction with the paper's `L²` functions; prove the kernel formula,
   real structure, translation action and tensor identification. Reuse the
   external project's Fourier identities. This is a bounded, useful formal
   contribution even without a stronger arithmetic constant.
2. **Connect the full slack theorem.** Port the matrix identity to finite
   Hilbert operators and feed it the existing adapted-basis estimates. Add
   equality and near-equality statements, plus simultaneous transport of the
   flag. This identifies precisely what a prospective arithmetic estimate
   must force away from zero.
3. **Prove the direct spectral refinement.** Formalize the PSD decomposition,
   positive-index bound, scalar penalty and Gram spectrum relation. Prove
   \(n\geq2M-S+\operatorname{tr}\Psi(G)\) for the actual finite Fourier model.
4. **Only then pursue an improved constant.** Audit the existing spacing
   certificate or derive a new one; prove pinching and aggregation; combine
   with the fixed-kernel second-moment theorem. Stop a proposed route if its
   quantitative defect is only \(o(N)\), or if it relies on changing the
   maintained kernel without a justified comparison.

Derivative-feature and confluent-Gram extensions are a later research option.
They may help express multiplicity geometrically, but do not yet have the
required counting inequality or asymptotic estimate.

## Verification and reproducibility

All four exploratory Lean files passed individual checks with warnings
treated as errors. Their reported theorem dependencies contain only
`propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` or new axioms
occur. Run them with `lake env lean -j 1 -DwarningAsError=true` followed by
the file path. Their `#print axioms` reports are saved in the corresponding
`*-check.log` files. Run `python3 output/lamzouri-remainder/experiments.py`
(with NumPy installed) for the deterministic
synthetic diagnostics in [results.json](results.json). These numerical checks
are not certified interval bounds or evidence about the distribution of zeta
zeros. They test the formulas, basis dependence, transport and saturation.

The random finite-model slack identities agreed to about \(1.3\times10^{-13}\);
the Fourier quadrature kernel/Gram identities agreed to about
\(6.7\times10^{-16}\). The two-feature and integer-spacing examples exhibit
the limitations described above. Repository validation is recorded separately
in [project-check.log](project-check.log).

The initial exploratory full `make check` run passed source verification and
the 3,129-job build, then was stopped when a duplicate validation was found
on the same workspace. Its partial log is not a suite pass. That shared
validation subsequently passed all 67 check files and 837 dependency reports;
its result is recorded in
[the verification record](/Users/socrates/projects/physics/fpl/v2/checks/global-return-quadratic-wiring-verification.json).
The new path exploration's own full `make check` also passed; its commands,
67 check files and 837 reports are recorded in
[path-verification.json](path-verification.json). All four isolated exploration
files have their own Lean checks and are outside the main import graph.
