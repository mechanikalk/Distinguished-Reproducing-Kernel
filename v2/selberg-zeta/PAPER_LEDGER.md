# Paper-to-Lean ledger

Target: **all results in Selberg (1956), pp. 47–87**, including general group and
representation settings, noncompact cases, and applications. This is a first
coverage inventory, not a claim that every hypothesis has already been formalized.
Some assertions are sketches or announcements with omitted analytic conditions;
their precise hypotheses must be recorded before a Lean statement is accepted.

**No section is fully formalized.** A supporting lemma does not close a paper result.
Conjectures and explicitly unproved possibilities must remain labeled as such;
they are not theorems merely because they appear in the paper.

## Section 1: invariant analysis (pp. 47–59)

| Source | Obligation | Status |
|---|---|---|
| p. 47 | Homogeneous analytic Riemannian space, transitive locally compact isometry group, invariant volume; operator class | Open |
| (1.1), p. 48 | Equivalence of invariant integral operators and invariant point-pair kernels, with measure/regularity qualifications | Proved for continuous integrable kernel rows and an invariant measure positive on nonempty opens: `integralOperator_invariant_iff`; almost-everywhere version also proved. Other analytic domains remain open |
| (1.2), p. 48 | Stabilizer averaging by normalized Haar measure and its properties | Averaging identities and idempotence proved in `IntegralKernel.lean` for a supplied normalized bi-invariant group measure; geometric stabilizers and Haar-measure instantiation remain open |
| p. 48 | Recover invariant kernels from stabilizer-invariant functions, independently of transporter | Proved algebraically: `invariantKernelEquiv`, `transport_independent` |
| p. 49 | Invariant operators determined by their action at one point | Proved: `invariantOperator_ext_at_base` |
| p. 49 | Construct an invariant operator from a stabilizer-compatible evaluation functional; averaging an arbitrary functional | Reconstruction bijection proved: `invariantOperatorEquiv`; compatibility after averaging proved: `averagedFunctional_compatible`. Analytic function-space domains remain separate |
| p. 49 | Operators preserve rotational invariance | Proved: `invariantOperator_preserves_stabilizer` |
| p. 49 | Operators applied in one argument preserve point-pair invariance | Proved: `invariantOperator_preserves_pointPair` |
| pp. 49–51, (1.3) | Invariant principal symbols; reconstruction and order lowering; finite generation using invariant polynomials | Open |
| pp. 51–52 | Weak symmetry, transpose operation, shifting operators between arguments, commutativity | Kernel symmetry identity proved: `invariantKernel_weak_symmetry`. Kernel composition and integral-operator commutativity are proved in `WeakSymmetry.lean` with measure-preservation and Fubini hypotheses. The invariant differential-operator theorem, transpose and shifting arguments remain open |
| p. 53, (1.4) | Formal adjoints; self-adjoint generators; polynomial generation | Open |
| pp. 53–55, (1.5)–(1.8) | Analyticity of joint eigenfunctions; unique normalized spherical functions; scalar action of invariant operators | Open |
| pp. 55–56 | Eigenfunction construction from characters of a simply transitive subgroup | Algebraic eigenfunction argument proved: `character_eigenfunction`; geometric existence and analytic domains remain open |
| p. 56 | Analytic dependence on spectral parameters when the stated parameter variety is exhausted | Open; precise hypotheses needed |
| pp. 56–59, (1.9)–(1.11) | Positive definite matrix space: metric, invariant kernels/operators, triangular coordinates, characters, eigenvalues and transforms | Open |
| p. 59 | Explicit gamma-integral evaluation for the displayed special kernel | Open |

## Section 2: the trace formula (pp. 59–71)

| Source | Obligation | Status |
|---|---|---|
| (2.1)–(2.3), pp. 59–60 | Automorphic vector-valued functions; periodized kernel; unfolding; quotient Hilbert space; adjoint and normality | Scalar periodization and unfolding are proved in `Unfolding.lean` over a supplied measure-theoretic fundamental domain, with absolute integral control derived from integrability upstairs. `TwistedPeriodization.lean` proves the general finite-dimensional unitary kernel's covariance, absolute convergence from scalar bounds, and character descent to conjugacy classes. `AutomorphicL2.lean` constructs the scalar quotient L² space, proves its measure independent of a supplied fundamental domain and constructs isometric pullback. `QuotientKernel.lean` constructs the compact descended kernel operator under explicit L² row hypotheses and identifies its pullback with the domain integral. Vector-valued unfolding, geometric row estimates, adjoint and normality remain open |
| conditions (a), (b), (b′), pp. 60–61 | Absolute and locally uniform convergence from the regular-growth majorant | Open |
| p. 61, (2.4) | Compact-quotient Hilbert–Schmidt theory; complete joint eigenbasis; discreteness | `L2Kernel.lean` constructs a bounded kernel operator and computes its Hilbert–Schmidt energy. `L2KernelCompact.lean` proves compactness by simple-function approximation, not as an assumption. `CompactSpectrum.lean` constructs a Hilbert eigenbasis for a compact self-adjoint operator. The scalar automorphic L² realization and conditional kernel construction are now proved. Majorant estimates, joint eigenbasis and geometric discreteness assertions remain open |
| p. 62 | Reality/sign of eigenvalues and spherical-function bounds | Reality is proved for the constructed compact self-adjoint eigenbasis. Signs, spherical bounds and application to the automorphic operators remain open |
| (2.5), p. 62 | Kernel spectral expansion with sufficient convergence hypotheses | Open; source calls the expansion formal at this point |
| (2.6)–(2.10), pp. 62–66 | Spectral and geometric traces; conjugacy regrouping; centralizer fundamental domains; orbital-integral decomposition | `GeometricTrace.lean` proves the character-weighted geometric diagonal sum under absolute integral bounds. `SubgroupDomain.lean` constructs a fundamental domain for each subgroup of the acting countable group, and `CentralizerOrbit.lean` proves the centralizer-coset/conjugacy-class equivalence and orbital unfolding. `CentralizerTrace.lean` proves orbital integrability and absolute convergence from the diagonal bound, and identifies the positive scalar spectral sum with the centralizer integrals. The ambient Lie-group centralizer-volume factorization, general representation spectral identity and orbital evaluation remain open |
| (2.11), (2.11′), pp. 66–67 | Trace formula for convolution kernels; polarization | The scalar positive-convolution trace is proved in `positive_convolution_centralizer_trace`: the eigenvalues of the actual quotient operator's `A* A` sum to an absolutely convergent series of centralizer integrals of `k*k†`. Periodization/convolution interchange is proved, not assumed. The input countable basis is derived in `QuotientBasis.lean`, and `ConvolutionEnergy.lean` derives global row energy from the absolute overlap bound. Individual L² rows, their strong measurability, and absolute overlap integrability/summability remain explicit analytic hypotheses. Laplace/spherical spectral identification, geometric verification of these hypotheses, general representation weights and polarization remain open |
| (2.12), pp. 67–68 | Approximate identity, regularized trace formula, and absolutely convergent specializations | Open |
| p. 68 | Sufficient differentiability conditions for trace convergence | Open |
| (2.13), (2.14), pp. 68–70 | Hecke-type correspondences: well-definedness, self-adjointness, commuting action, generalized trace formula | `HeckeCorrespondence.lean` constructs finite correspondences from actual right cosets inside a double coset, proves representative independence, automorphy, and commutation with invariant linear operators. Finiteness is supplied. Arithmetic instantiation, analytic domains, self-adjointness and the generalized trace formula remain open |
| p. 70 | Integrable spherical-function specialization and finite multiplicity calculation in proved cases | Open |
| p. 70 | Vanishing of the orbital term outside elements of compact subgroups in the asserted generality | **Explicit conjecture in the source**, not a completed theorem |
| (2.15), pp. 70–71 | Finite-volume noncompact cases; discrete versus continuous spectra and modified kernels | Open; case-specific hypotheses needed |

## Section 3: zeta and Eisenstein functions (pp. 71–81)

| Source | Obligation | Status |
|---|---|---|
| p. 72 | Hyperbolic-plane metric, group action, Laplacian, radial invariants, `y^s` eigenfunctions | The point-pair variable, invariance of radial kernels, invariant integration for actual hyperbolic area, and the coordinate `y^s` eigenfunction equation are proved. Metric/action foundations use mathlib; radial classification, quotient and operator-domain theory remain open |
| (3.1), pp. 72–73 | Abel/Fourier transforms and inversion; analytic-strip estimates imply admissible kernels | The equality `Q(v) = ∫ Φ(v+x²) dx` is proved from the singular Abel integral in `AbelTransform.lean`, including the square-map Jacobian. The definition and evenness of `g(t)=Q(exp(t)+exp(-t)-2)` are proved. `SphericalTransform.lean` now derives the Fourier-Abel formula for the actual radial operator at `i`; `RadialEigenfunction.lean` transports it to every point and proves `K_Φ y^(1/2+ir)=h(r)y^(1/2+ir)` under explicit integrability hypotheses. Inversion, analytic-strip estimates and quotient spherical/Laplace spectral identification remain open |
| pp. 73–74 | Conjugacy classification, primitive classes, centralizers, norms and finiteness statements | `DilationDomain.lean` constructs the height-strip fundamental domain of an actual cyclic positive-real dilation subgroup. General hyperbolic conjugacy/centralizer classification, primitive indexing, norms and geometric counting remain open |
| (3.2), p. 74 | Explicit compact trace formula, including representation traces and elliptic terms | `HyperbolicTerm.lean` evaluates the actual dilation orbital integral as `L g(t)/(exp(t/2)-exp(-t/2))`; `CyclicOrbital.lean` proves this on any fundamental domain of the cyclic dilation group. Both integrability hypotheses concern explicit coordinate/Abel integrands. Identification of all discrete-group centralizers with this normal form, the identity/elliptic terms, representation weights and Laplace spectral identity remain open |
| p. 74 | Spectral parameter location | Elementary equation algebra proved in `SpectralParameter.lean`; geometric spectral assertion open |
| p. 74 | Spectral/primitive-norm distribution assertions | Open; distinguish suggestions for applications from stated asymptotic results |
| (3.3), p. 75 | Primitive-length counting and a positive minimum length from geometry | Open |
| (3.3), p. 75 | Convergence and holomorphy of scalar product | Analytic lemma proved conditionally on explicit length/counting hypotheses; geometric theorem open |
| Analytic step toward (3.2)–(3.3) | Logarithmic derivative and primitive-power expansion in the convergence domain | Proved in `LogDerivative.lean` and `GeometricExpansion.lean`, including weighted estimates, absolute convergence and exchanges of sums. `HyperbolicZetaSeries.lean` matches the explicit orbital denominator and exponential transform with this series. Construction of the admissible resolvent kernel, spectral identification, and continuation remain open |
| (3.3), p. 75 | Full unitary-representation determinant product | Analytic convergence, nonvanishing, locally uniform convergence, holomorphy and the iterated-product identity are proved for arbitrary finite-dimensional unitary matrices under explicit length hypotheses in `DeterminantProduct.lean`; conjugacy invariance is proved in `MatrixFactors.lean`. Actual quotient/primitive-class indexing, geometric estimates and the representation-weighted logarithmic derivative remain open |
| (A), p. 75 | Continuation and order two, including genus-zero exception | Open. `CanonicalProduct.lean` constructs a separate entire genus-one product from square-summable coefficients. `KernelDeterminant.lean` derives such coefficients from a self-adjoint L² kernel. Identification with the geometric zeta product, growth order, normalization and genus-zero exception remain open |
| (B), p. 75 | Trivial-zero divisor, elliptic/representation corrections, exceptional multiplicities | Open; check special-value multiplicities and representation dependence carefully |
| (C), (3.4), p. 75 | Functional equation, including elliptic terms and analytic meaning of the exponential integral | Open. Reflection of the separately constructed product pulled back through `s(1-s)` is proved in `SpectralProduct.lean`; this does not prove (3.4), its trivial-zero factor or its normalization |
| (D), p. 76 | Identification of nontrivial zeros with spectrum, multiplicities and finite real exceptions | Open. `CanonicalDivisor.lean` proves the exact divisor of the entire canonical product. `SpectralProduct.lean` proves its pulled-back divisor, doubled multiplicities at `1/2`, and zero locations for supplied positive real spectral values. `KernelDeterminant.lean` derives a product and divisor from a self-adjoint L² kernel. The automorphic Laplace spectrum, its zero eigenvalue, zeta identification and finite real exceptions remain open |
| (3.5), p. 76 | Noncompact nonsingular representation and parabolic correction | Open |
| (3.6), p. 77 | Eisenstein series: absolute convergence, automorphy, eigenfunction equation | `ModularEisenstein.lean` constructs the nonholomorphic modular series over primitive integer rows, proves absolute convergence for `Re(s)>1`, and proves automorphy by reindexing under the actual `SL(2,Z)` action. Identification with the source's parabolic-coset convention, the eigenfunction equation for the infinite sum, and general groups/cusps remain open |
| pp. 77–78, (3.7)–(3.9) | Meromorphic continuation, poles, order bounds, scattering function, functional equations | Open. `ModularScattering.lean` proves meromorphy and reflection of the explicit modular quotient `Λ(2s−1)/Λ(2s)`, using only general Riemann-zeta foundations, and proves regularity/nonvanishing on `Re(s)>1`. `TotientSeries.lean` proves the arithmetic evaluation `Σ φ(n)/n^(2s)=ζ(2s−1)/ζ(2s)` there. `EisensteinConstantTerm.lean` now derives this quotient as the actual modular Fourier constant-term coefficient on `Re(s)>1`. `EisensteinHolomorphy.lean` proves holomorphy of the series there. `ModularScatteringPole.lean` proves the coefficient's simple pole at `s=1` and residue `3/pi`. Eisenstein continuation and its poles, spectral scattering and general cusp matrices remain open |
| (3.10)–(3.12), p. 78 | Continuous-spectrum subtraction and noncompact trace formula | Open |
| pp. 78–79 | Modified zeta divisor and functional equation; scattering determinant for multiple cusps | Open |
| p. 79 | Higher-dimensional hyperbolic/product-space results | Open; extract precise announced statements before formalization |
| pp. 79–80 | General higher-rank continuous spectrum | The source explicitly reports limitations; do not turn them into theorems |
| p. 80 | Arithmetic rank-two Dirichlet series: convergence, two-variable continuation, gamma completion, six functional symmetries | Open |
| pp. 80–81 | Other continuous spectra; descending-form series in general dimension | Open/definitions and prospective work, as distinguished in the source |

## Section 4: automorphic forms and arithmetic applications (pp. 81–87)

| Source | Obligation | Status |
|---|---|---|
| pp. 81–82 | Lifted `(z, φ)` space: action, metric, invariant differential forms/operators, point-pair invariants | Open |
| pp. 82–83, (4.1), (4.2) | Lifted discrete groups and representations; automorphy laws | Open |
| (4.3), (4.4), pp. 83–84 | Special spherical kernel, admissibility, projection onto holomorphic cusp forms and eigenvalue | Open |
| p. 84 | Finite dimension formula and limiting weight-two argument | Open |
| (4.5), pp. 84–85 | Hecke trace formula with class numbers and endpoint weights | Open. The abstract finite double-coset correspondence, its automorphy and commutation are proved in `HeckeCorrespondence.lean`; arithmetic matrices, finiteness, trace evaluation, class numbers and endpoint weights are not yet formalized |
| p. 85 | Kronecker and further class-number relations; weight-12 Ramanujan specialization | Open |
| p. 86 | Higher-dimensional and symplectic analogues, kernel integrability threshold | Open |
| (4.6), pp. 86–87 | Eventual polynomial/root-of-unity multiplicity formula with degree and torsion constraints | Open |

## Next dependency chain

### Quotient Laplacian: exact remaining construction

The abstract unbounded spectral construction is now explicit.
`UnboundedResolvent.lean` constructs `R⁻¹-a` on the range of an injective
bounded symmetric resolvent and proves equality of adjoint domains, dense
domain, closedness and an eigenbasis when `R` is compact.
`EnergyResolvent.lean` constructs `R=j j*` from a Hilbert energy inclusion,
proves its weak equation, and derives a nonnegative self-adjoint operator and
eigenbasis from a dense, contractive, compact inclusion.
`ResolventSpectrum.lean` and `CompactEigenvalueBounds.lean` prove finite
multiplicity and finiteness below each spectral bound.

`HyperbolicGreen.lean` proves the local Green identity for the actual expression
`y²(∂x²+∂y²)` and hyperbolic area. `EnergyQuotientTrace.lean` proves the scalar
centralizer trace in any Hilbert basis, including a variational eigenbasis on
the existing quotient L² space. Its terms remain `‖K b_j‖²`.

`CoordinateSobolev.lean` constructs the closed weak H¹ graph on an open
coordinate domain and proves uniqueness of weak derivatives and an injective,
contractive L² inclusion. `CoordinateSobolevCore.lean` proves smooth membership
by integration by parts and density of the inclusion in L². This local space
has no boundary conditions; it does not identify polygon sides.

`QuotientSobolev.lean` constructs the energy completion from actual smooth
functions on the orbit quotient, using their `y ∂x` and `y ∂y` derivatives and
hyperbolic area. It proves completeness, the energy norm identity, contractive
value/gradient maps, and approximation by finite linear combinations of smooth
automorphic jets. `HyperbolicSobolevTest.lean`, `HyperbolicWeakDerivative.lean`,
and `QuotientSobolevInjective.lean` now extend the actual weak derivative
identities to this completion and prove that its value map is injective on
open domains of finite hyperbolic area.

`SmoothAutomorphicPeriodization.lean` derives local finiteness from proper
discontinuity and constructs smooth automorphic extensions of compact tests.
`QuotientSobolevDense.lean` uses them to prove density on open finite-area
domains with disjoint translates. `HyperbolicSmoothAction.lean` verifies the
smoothness hypothesis for the actual SL₂(ℝ) action. This does not construct a
fundamental domain or cover ineffective actions containing a nontrivial kernel.

`QuotientWeakLaplacian.lean` uses the proved density theorem to construct the
self-adjoint nonnegative variational operator. It proves unique shifted weak
solutions and characterizes the operator graph by the unshifted Dirichlet
equation. Compactness and smooth eigenfunctions are not assumed in this construction.

`LocalEllipticEstimate.lean` proves the exact smooth compact-support identity
`∫ |Δf|² = ∫ (|f_xx|² + 2 |f_xy|² + |f_yy|²)` in its equivalent complex
pairing form. No regularity assertion for weak solutions follows without a
further approximation/localization argument.
`CoordinateEllipticL2.lean` converts this identity into an explicit a priori
estimate for the full inhomogeneous H² norm, bounded by `3/2` times the squared
Laplacian graph norm, on that smooth compact-support core.

`WeakLaplacianFourier.lean` and `WeakEllipticRegularity.lean` prove actual
whole-space H² regularity: an L² distributional solution with L² Laplacian has
L² representatives of every first and second weak directional derivative.
`TemperedLocalization.lean` proves the cutoff commutator formula.
`LocalWeakEllipticRegularity.lean` then derives interior H² regularity for
weak H¹ solutions using only compactly supported local test equations.
The localized L² source is constructed from the original source, first weak
derivatives, and derivatives of the cutoff.

`RellichWeakH1.lean` proves the local weak H¹ compact embedding from Fourier
truncations. `QuotientChartBounds.lean` derives a finite-overlap measure bound
from proper discontinuity and relative compactness of the fundamental domain.
`HyperbolicEnergyInvariant.lean` proves invariance of the scaled differential
norm, and `QuotientChartEnergy.lean` derives the corresponding chart estimate.
`QuotientChartSobolev.lean` extends actual smooth restriction to the completed
energy space; `QuotientChartOverlap.lean` proves agreement of weak gradients.
The two-sided local measure comparison and L² coordinate transport are proved
in `HyperbolicChartMeasure.lean` and `HyperbolicChartL2.lean`.
`QuotientRellich.lean` proves compactness of the actual quotient inclusion,
using a compactly supported half-plane cutoff equal to one on the domain and
a bounded recovery map. Compactness is not assumed.

The scope is a countable properly discontinuous subgroup of SL₂(ℝ) with a
supplied relatively compact measure-theoretic fundamental domain.
`QuotientCompactSpectrum.lean` derives compactness of the variational resolvent
and a nonnegative Hilbert eigenbasis with finitely many eigenvectors below
each finite bound, with the earlier open-domain/disjoint-translates/finite-area
density hypotheses. This is a discrete spectrum of the variational operator.

`QuotientChartRegularity.lean` proves that localized values are independent of
the compact covering chart and transfers local Laplace equations and weak H²
regularity between these representations. The first weak derivatives are
constructed from the quotient energy completion. A local distributional
Laplace equation remains an explicit hypothesis of the H² theorem.
`TemperedChartLocality.lean` proves that local distributional equality is
preserved by derivatives and the Laplacian. Using a cutoff equal to one on
the region, `quotientChartWeakLaplacian_secondDerivative_L2` starts with a PDE
for the original chart value and concludes H² regularity for that value in
the second chart, without a prior second-derivative hypothesis.

`QuotientLocalPDE.lean` now removes the local-PDE premise for actual variational
solutions: periodized compact tests, differential covariance and energy/source
unfolding prove `Δu = -y⁻²f` in every covering chart, including across identified
sides. `QuotientOperatorRegularity.lean` derives local H² for every vector in
the actual operator domain with L² forcing.

`QuotientEigenfunctionRegularity.lean` derives all finite local Sobolev orders
for actual weak eigenvectors. `WeakSobolevFourier.lean` and
`WeakSobolevSmoothRepresentative.lean` prove Fourier L¹ moments and construct
smooth representatives by classical inverse Fourier integration.
`SmoothRepresentativeGluing.lean` proves pointwise overlap compatibility and
global a.e. equality using a countable subcover.
`quotientWeakEigenfunction_smooth_representative` returns a smooth function
on the orbit quotient in exactly the original L² class, with automorphy
derived from invariance and continuity. `quotientWeakLaplacian_smooth_eigenbasis`
combines these representatives with the complete variational eigenbasis,
nonnegative eigenvalues and finite spectral sublevels. No local PDE or
smooth-eigenfunction hypothesis is used in these two final results. Their
scope is the existing relatively compact open finite-area domain with
disjoint translates and a countable properly discontinuous hyperbolic action.

**This does not complete quotient Laplace spectral theory.** The coordinate
PDE is currently stated distributionally. A full converse characterization
of the geometric operator domain and the joint spherical spectrum remain
outside these results.
Compact embedding of the full H¹ space is
not a target for noncompact quotients with cusps. The spherical multiplier on those eigenfunctions,
geometric kernel admissibility, all conjugacy-class orbital evaluations,
representation weights and noncompact regularization are still needed for the
complete trace formula. Supplying a compact inclusion or the desired multiplier
as a hypothesis does not discharge these geometric obligations.

### Normalization of the explicit trace

Printed p. 72 defines the point-pair variable as `|z-w|²/(im z im w)`, without
a factor `1/4`. The formalized Abel and orbital calculations use this choice.
Printed p. 74 explicitly counts both spectral parameters `r` and `-r`, with
`r=0` counted twice. Consequently the displayed (3.2) is twice the operator
trace: its hyperbolic term is `2 Σ_P Σ_m log N(P) g(m log N(P)) /
(N(P)^(m/2)-N(P)^(-m/2))`, including the representation trace when present.
The proved individual orbital integral has no leading factor `2`; applying
the source's doubled spectral convention supplies that factor. These points
were checked directly against scan pages 88–90 (printed pp. 72–74).

### Source qualifications for the zeta divisor

The scan of printed p. 75, statement (B), gives the torsion-free trivial-zero
contribution as `(2k + 1)(2p - 2)` while its surrounding setup permits a
representation of dimension `ν`. No restriction to `ν = 1` is visible in that
sentence. This requires a statement audit before it becomes a Lean target:
for the `ν`-dimensional identity representation, every determinant factor in
(3.3) is the `ν`th power of the scalar factor, so the resulting divisor must
scale by `ν`. Record the scalar specialization separately and resolve the
dimension factor in the general statement. This is a detected source
qualification, not a proved general divisor theorem.

The phrase “trivial zeros” in (B) must also be distinguished from the **total**
order of vanishing at `s = 0`, where a contribution from (D) can coincide with
the listed integer. The genus-zero pole qualification and the irreducibility
footnote in (A) need separate statements. Equation (3.4) visibly retains the
factor `ν A(D)` and requires a precise domain and continuation interpretation
for its exponential integral. The scan, rather than OCR, was used for these
checks (PDF pages 91–92).

### Construction order

For the Hecke step, `HeckeCorrespondence.lean` currently uses scalar functions
and right cosets `H g` with evaluation `f(g x)`. The scan of (2.13), printed
p. 69 (PDF p. 85), uses left representatives with inverse evaluation and matrix
weights. Inversion relates the scalar coset conventions; the general weights,
inverse-stability and analytic self-adjointness have not been formalized.

1. Formalize the actual hyperbolic quotient and primitive conjugacy classes, including
   their indexing conventions and the effective projective action. A fundamental
   domain for a faithful cyclic dilation action does not establish a fundamental
   domain for an `SL(2)` action containing the trivially acting element `-I`.
   Prove lower length and exponential counting estimates.
2. Develop the representation-weighted logarithmic derivative and its primitive-power
   expansion. Convergence and holomorphy of the determinant product are proved;
   the scalar logarithmic derivative and its primitive-power expansion, with justified
   exchanges of sums and derivatives, are also proved.
3. Instantiate the constructed scalar quotient Hilbert space geometrically and
   prove the geometric periodization, row measurability/integrability and absolute
   overlap bounds. The scalar positive-convolution spectral/geometric trace is now
   proved under these analytic hypotheses, with a derived countable input basis
   and global L² bound. Conjugacy classes are unfolded over constructed centralizer
   fundamental domains. Prove adjoint/normality, joint spherical spectral theory,
   representation-weighted extensions, the ambient centralizer-volume factorization
   and explicit orbital transforms.
4. Derive continuation, divisor and functional equation from the proved trace formula.
   The canonical entire product and exact divisor are available, including their
   construction from a square-integrable self-adjoint kernel. The geometric
   resolvent, trivial-zero factors, growth bounds and zeta identification remain.
5. Continue the constructed modular Eisenstein series meromorphically, prove its
   Laplacian equation, and construct general scattering matrices and continuous
   spectrum. Its Fourier constant term is now calculated on `Re(s)>1`. Instantiate finite Hecke correspondences arithmetically, establish
   their analytic domains and adjoints, and evaluate their traces.

The arithmetic modular specialization also now includes absolute convergence of
the nonholomorphic primitive-row series, its `SL(2,Z)` invariance, and the
totient Dirichlet-series evaluation. `modularScattering_eq_gamma_totient` proves
that multiplying that arithmetic series by `Γ_R(2s-1)/Γ_R(2s)` gives the defined
completed-zeta quotient for `Re(s)>1`. `modularEisenstein_constantTerm` now
proves the actual Fourier constant-term formula for the constructed series.
The proof includes primitive-row reindexing, the residue-class bijection, the
proved totient count, unit-interval unfolding, a beta-integral calculation and
absolute integral bounds for every sum/integral exchange. Holomorphy in the
convergence half-plane is proved. The meromorphic scattering coefficient has
proved order `-1` and residue `3/pi` at `s=1`. This does not prove continuation
of the Eisenstein series, the continuous spectral decomposition or any Section 4
trace evaluation.

The supplemental normalization for the modular quotient is checked against
Petridis–Raulf–Risager, *Quantum Limits of Eisenstein Series and Scattering States*,
Canad. Math. Bull. 56(4) (2013), equations (2.1)–(2.2), pp. 817–818
([primary publication](https://doi.org/10.4153/CMB-2011-200-2)). This source identifies
the intended expression; the identification on `Re(s)>1` is now proved in Lean.

**Modular scattering poles and classical RH (November 2026).** For every
complex `ρ` in the open critical strip, the order of the explicit modular
coefficient at `ρ/2` equals the negative of the order of the ordinary Riemann
zeta function at `ρ`. The reflected numerator is regular and nonzero there.
This multiplicity identity uses mathlib and the local quotient formula.
Consequently classical RH is equivalent to all poles of the coefficient in
`0 < Re(s) < 1/2` lying on `Re(s)=1/4`. Under RH the coefficient is
holomorphic and nonzero for `1/4 < Re(s) < 1/2`. The Lean statements keep
RH explicit. Alpöge's published declaration supplies it as an external
mathematical input. The relevant modules are `ModularScatteringPoleOrder`,
`ModularScatteringRH`, and `ModularScatteringResonances`.

No trace formula, spectral correspondence or analytic continuation may be added as
an axiom or bundled into a structure field and then counted as proved. Auxiliary
conditional theorems are allowed only when their mathematical premises remain
visible and their status is stated accurately.
