# Selberg 1956: independent Lean formalization

**Status: incomplete. A scalar positive-convolution trace formula and the explicit
cyclic hyperbolic orbital integral are proved under explicit analytic hypotheses.
The full paper, the full Selberg trace formula, and analytic continuation of the
Selberg zeta function remain unproved.**

The target is every mathematical result in Atle Selberg, *Harmonic analysis and
discontinuous groups in weakly symmetric Riemannian spaces with applications to
Dirichlet series*, J. Indian Math. Soc. (N.S.) **20** (1956), 47–87.

- [Original scan at TIFR, beginning at PDF page 63](https://mathweb.tifr.res.in/Documents/Publications/Studies/Zeta_Functions.pdf#page=63)
- [Journal record](https://www.i-scholar.in/index.php/JIMSIMS/article/view/146884)
- Local source: `sources/Zeta_Functions.pdf`, printed pp. 47–87, PDF pages 63–103
  inclusive (one-based). The downloaded file is the complete proceedings volume.
- [Paper coverage and outstanding work](PAPER_LEDGER.md)

## Independence and trust

This is a separate Lake package. Its only direct external dependency is mathlib
v4.29.1, pinned by `lake-manifest.json`; Lean is pinned by `lean-toolchain`.
It imports no `Drk` modules, no neighboring project, and no existing Selberg
formalization. Every theorem specific to this project is proved in its own sources.
General mathlib theorems about infinite products, complex analysis, and group actions
are used as foundations, as authorized.

The local `.lake/packages` symlink reuses an existing mathlib download and build
cache. It is ignored by Git and is not a source dependency: a fresh checkout uses
the pinned Git packages. The project does not vendor all of mathlib or Lean.

Proofs are checked by Lean. The audit permits only the usual foundational axioms
`propext`, `Classical.choice`, and `Quot.sound`. There are no project axioms,
admitted proofs, or declarations of the main results as assumptions.

## Implemented mathematics

| File | What it proves | What it does not prove |
|---|---|---|
| `SelbergZeta/InvariantKernel.lean` | Invariant kernels correspond bijectively to stabilizer-invariant functions under a transitive action; transport is independent of its choice; invariant operators are determined at one point and preserve stabilizer invariance | Integral-operator/kernel equivalence, invariant measures, regularity, commutativity |
| `SelbergZeta/InvariantOperator.lean` | Reconstruction from stabilizer-compatible evaluation functionals; the reconstruction is a bijection; operators preserve point-pair invariance; weak symmetry gives the kernel symmetry identity | Analytic operator domains and commutativity |
| `SelbergZeta/IntegralKernel.lean` | An invariant kernel gives an invariant integral operator; group averaging preserves invariant functions, is idempotent, and makes evaluation functionals compatible | Construction of stabilizers and their normalized Haar measures from the geometry |
| `SelbergZeta/KernelCharacterization.lean` | Converse kernel/operator equivalence for integrable continuous rows and a measure positive on nonempty open sets, via an almost-everywhere intermediate result | The statement for arbitrary singular kernels or restricted operator domains |
| `SelbergZeta/WeakSymmetry.lean` | Composition preserves kernel invariance; weak symmetry and measure preservation imply commutativity of kernel composition; Fubini gives operator commutativity under explicit integrability hypotheses | The invariant differential-operator theorem or construction of the underlying Riemannian geometry |
| `SelbergZeta/Unfolding.lean` | Scalar periodization and invariance; unfolding over a measure-theoretic fundamental domain, with absolute integral estimates derived from integrability on the covering space | Construction of a geometric fundamental domain or the automorphic Hilbert space |
| `SelbergZeta/TwistedPeriodization.lean` | The finite-dimensional unitary kernel, its covariance in both variables, absolute convergence from scalar bounds, and a well-defined character on conjugacy classes | Geometric estimates giving those scalar bounds or vector-valued unfolding |
| `SelbergZeta/GeometricTrace.lean` | The geometric diagonal integral equals an absolutely convergent character-weighted group sum and its regrouping by conjugacy classes; almost-everywhere pointwise convergence is derived from the integral bound | Equality with the spectral trace or unfolding each conjugacy class over a centralizer domain |
| `SelbergZeta/HilbertSchmidt.lean` | Parseval, basis independence of Hilbert–Schmidt energy, equality with adjoint energy, and the positive diagonal trace of `T* T` | The geometric identification of a Selberg operator |
| `SelbergZeta/CompactSpectrum.lean` | Construction of a real Hilbert eigenbasis for a compact self-adjoint operator from mathlib's general spectral theorem; its spectral square sum computes the positive trace | Joint diagonalization of the invariant operator algebra or a self-adjoint automorphic Laplacian |
| `SelbergZeta/UnboundedResolvent.lean` | Construction of `R⁻¹-a` on `range R`; dense domain, equality with its adjoint, closedness and a Hilbert eigenbasis, from an injective symmetric compact resolvent | Construction of the hyperbolic quotient resolvent |
| `SelbergZeta/EnergyResolvent.lean` | Riesz construction `R=j j*` from an energy inclusion; exact weak characterization of the operator domain, self-adjointness, positivity and an eigenbasis when the inclusion is compact | Construction, density and compactness of the quotient Sobolev inclusion, or elliptic regularity |
| `SelbergZeta/ResolventSpectrum.lean` | Eigenspaces include the unbounded domain condition; their identification with resolvent eigenspaces proves finite multiplicity | Identification of these eigenvectors with smooth automorphic Laplace eigenfunctions |
| `SelbergZeta/CompactEigenvalueBounds.lean` | Only finitely many orthonormal energy eigenvectors lie below any finite spectral bound, derived from compactness | Geometric compactness or Weyl asymptotics |
| `SelbergZeta/HyperbolicGreen.lean` | Green's identity for the actual coordinate Laplacian and hyperbolic area on compactly supported smooth test functions; the density cancellation is proved | Descent and closure on the quotient, a smooth core, or Rellich compactness |
| `SelbergZeta/CoordinateSobolev.lean` | The local weak H¹ graph on an open coordinate domain is a closed Hilbert subspace; distributional derivatives are unique and its L² inclusion is injective and contractive | Boundary identifications or compact embedding |
| `SelbergZeta/CoordinateSobolevCore.lean` | Smooth functions with square-integrable first derivatives belong to the weak graph, by integration by parts; its L² inclusion has dense range | Density of smooth functions in the H¹ norm or quotient descent |
| `SelbergZeta/QuotientSobolev.lean` | Completion of actual smooth orbit-quotient values and their hyperbolic frame derivatives; completeness, the exact energy norm, contractive value and gradient maps, and smooth-core approximation | Injectivity or density of the quotient value map, independence of the fundamental domain, Rellich compactness, or elliptic regularity |
| `SelbergZeta/LocalEllipticEstimate.lean` | The exact Hessian/Laplacian squared-energy identity for compactly supported smooth coordinate functions, proved by mixed-derivative symmetry and integration by parts | Extension to weak solutions, localization on quotient charts, or a regularity bootstrap |
| `SelbergZeta/CoordinateEllipticL2.lean` | The first-derivative bound by value/Laplacian norms, the Hessian norm identity, and `H²(f)² ≤ (3/2)(‖f‖₂² + ‖Δf‖₂²)` for compactly supported smooth coordinate functions | Elliptic regularity for arbitrary weak solutions |
| `SelbergZeta/HyperbolicSobolevTest.lean` | Weighted compactly supported tests separate L² functions on open domains of finite hyperbolic area | Compact embedding |
| `SelbergZeta/HyperbolicWeakDerivative.lean` | Local integration by parts, including the cancellation of hyperbolic area against the frame weights | Global quotient regularity |
| `SelbergZeta/QuotientSobolevInjective.lean` | Weak derivative identities extend to the quotient energy completion; its L² value map is injective on open finite-area domains | Compactness or independence of the energy norm from the fundamental domain |
| `SelbergZeta/SmoothAutomorphicPeriodization.lean` | Smooth periodization of compactly supported tests, with local finiteness derived from proper discontinuity; equality of values and derivatives on a domain with disjoint translates | Existence of a geometric fundamental domain |
| `SelbergZeta/HyperbolicSmoothAction.lean` | Coordinate smoothness of the actual SL₂(ℝ) action and its subgroup actions | Proper discontinuity of a specific subgroup |
| `SelbergZeta/QuotientSobolevDense.lean` | Dense range of the quotient inclusion for open finite-area domains with disjoint translates under a properly discontinuous smooth action, specialized to the actual hyperbolic action | Rellich compactness; treatment of ineffective actions |
| `SelbergZeta/QuotientWeakLaplacian.lean` | Construction of the self-adjoint nonnegative variational quotient operator using the proved density theorem; unique shifted weak solutions and exact Dirichlet graph characterization | Compact resolvent, smooth eigenfunctions, or geometric operator-domain identification |
| `SelbergZeta/WeakLaplacianFourier.lean` | The distributional Laplace equation controls the quadratic L² Fourier weight, without assuming differentiability of the solution | Localization to quotient charts |
| `SelbergZeta/WeakEllipticRegularity.lean` | If `u, Δu ∈ L²` on a finite-dimensional Euclidean space, all first and second weak directional derivatives have constructed L² representatives | Full quotient regularity or a smoothness bootstrap |
| `SelbergZeta/TemperedLocalization.lean` | The distributional cutoff product rule, its Laplacian commutator, and localization of equalities known only on compactly supported local tests | Quotient chart transition estimates |
| `SelbergZeta/LocalWeakEllipticRegularity.lean` | Interior H² regularity in cutoff form for weak H¹ solutions of the Euclidean Laplace equation, with the localized L² Laplacian constructed explicitly | Transfer across identified quotient sides or compact embedding |
| `SelbergZeta/LocalizedFourierCompact.lean`, `RellichFourier.lean`, `RellichWeakH1.lean`, `RellichCutoff.lean` | Euclidean Rellich compactness for localized weak H¹ maps, by compact Fourier truncations and a proved Fourier moment bound | Compactness without spatial localization |
| `SelbergZeta/QuotientChartBounds.lean`, `QuotientChartL2.lean`, `L2MeasureBound.lean` | Finite overlap and L² control of actual automorphic lifts on every compact covering chart | Construction of a fundamental domain |
| `SelbergZeta/HyperbolicEnergyInvariant.lean`, `QuotientChartEnergy.lean`, `QuotientSmoothCore.lean`, `QuotientSmoothCoreCoordinates.lean`, `QuotientChartSobolev.lean`, `QuotientChartOverlap.lean` | Hyperbolic differential covariance bounds; bounded chart restriction on the completed quotient energy space; actual weak first derivatives and their agreement on chart overlaps | Identification of the global variational Laplacian with local distributional equations |
| `SelbergZeta/HyperbolicChartMeasure.lean`, `HyperbolicChartL2.lean`, `UpperHalfPlaneCutoff.lean`, `QuotientCompactCutoff.lean` | Two-sided local measure comparison, Euclidean/hyperbolic L² transport, and compact smooth cutoffs inside the half-plane | Estimates uniform up to the real-axis boundary |
| `SelbergZeta/QuotientLocalizedRellich.lean`, `QuotientRellich.lean` | Compact embedding of the actual quotient Sobolev completion into L², for a countable properly discontinuous subgroup action with a relatively compact fundamental domain | Full H¹ compact embedding on cusp quotients |
| `SelbergZeta/TemperedChartLocality.lean`, `QuotientChartRegularity.lean` | Independence of localized functions from the compact covering chart; interior weak H² regularity and transfer between these representations from a local distributional Laplace equation | Derivation of that local PDE from the global variational equation; smoothness bootstrap |
| `SelbergZeta/QuotientCompactSpectrum.lean` | Compact variational resolvent and a nonnegative Hilbert eigenbasis, with finitely many eigenvectors below each finite bound, using the proved quotient compactness | Smooth eigenfunctions, joint spherical spectrum or the full trace formula |
| `SelbergZeta/QuotientVariationalPDE.lean` | Global variational testing gives the coordinate weak PDE for tests supported inside the fundamental domain | Tests crossing identified sides; these are handled by the modules below |
| `SelbergZeta/HyperbolicEnergyPairing.lean`, `PeriodizedTestDifferential.lean`, `PeriodizedTestCore.lean`, `PeriodizedEnergyUnfolding.lean`, `HyperbolicCompactTestGreen.lean`, `QuotientCoreConjugate.lean` | Differential covariance, locally finite differentiation of periodized tests, energy unfolding and Green's identity for arbitrary compact tests on the covering half-plane | Noncompactly supported test functions without decay assumptions |
| `SelbergZeta/QuotientChartTestPairing.lean`, `QuotientGlobalGreen.lean`, `QuotientSourceUnfolding.lean`, `QuotientLocalPDE.lean` | The actual global variational graph implies the local distributional equation `Δu = -y⁻²f`, including charts crossing identified sides; both energy and source terms are proved by unfolding and density | Noncompact quotient geometry or a converse characterization of the whole operator domain |
| `SelbergZeta/WeakSobolevBootstrap.lean`, `QuotientOperatorRegularity.lean` | Higher-order elliptic gain; local H² regularity for every actual quotient variational solution with L² forcing | Global Sobolev estimates on cusp ends |
| `SelbergZeta/LocalEigenfunctionBootstrap.lean`, `QuotientEigenfunctionRegularity.lean` | The actual quotient eigenvector equation implies every finite local Sobolev order | Analytic, rather than smooth, regularity |
| `SelbergZeta/WeakSobolevFourier.lean`, `WeakSobolevSmoothRepresentative.lean` | All weak Sobolev orders give all integrable Fourier moments; classical inverse Fourier integration constructs a smooth representative and proves a.e. equality | Quantitative eigenfunction bounds |
| `SelbergZeta/QuotientSmoothEigenfunctions.lean`, `SmoothRepresentativeGluing.lean`, `QuotientEigenfunctionRepresentative.lean`, `QuotientSmoothSpectrum.lean` | Local representatives glue uniquely, remain pointwise automorphic and represent the original quotient L² eigenvectors; a complete Hilbert eigenbasis has smooth representatives and finite spectral sublevels | The spherical multiplier on that basis, pointwise kernel expansions, or the full Selberg trace formula |
| `SelbergZeta/EnergyQuotientTrace.lean` | The scalar positive-convolution centralizer trace in any Hilbert basis, including the constructed energy eigenbasis on the actual quotient L² space | Construction of the quotient energy inclusion, identification of the summands with `h(r_j)`, all orbital evaluations, or the noncompact trace formula |
| `SelbergZeta/L2Kernel.lean` | Construction of the bounded operator from L² kernel rows, its norm bound, Hilbert–Schmidt energy and positive trace integral identity for a countable Hilbert basis | Square integrability and measurability of Selberg's periodized kernels |
| `SelbergZeta/L2KernelCompact.lean` | Compactness of every L² row-kernel operator, proved by simple-function approximation through finite-dimensional row spaces | Compactness of a specific automorphic operator before its rows meet the L² hypotheses |
| `SelbergZeta/KernelTrace.lean` | The positive square of any L² row-kernel operator has a derived eigenbasis, nonnegative eigenvalues and trace equal to its squared L² norm; a self-adjoint kernel also has an absolutely convergent eigenvalue square sum with that value | The full Selberg trace formula, its orbital transforms, or regularization for general admissible kernels |
| `SelbergZeta/AutomorphicL2.lean` | The scalar orbit-quotient L² space, independence of its measure from a supplied fundamental domain, isometric pullback, and descent of the periodized kernel | A geometric fundamental domain, vector-valued automorphy, or a self-adjoint Laplacian |
| `SelbergZeta/QuotientKernel.lean` | Construction and compactness of the descended kernel operator under explicit L² row hypotheses; its pullback equals the periodized integral over the domain | Geometric estimates proving convergence of the periodization or the L² hypotheses, and identification of spectral and geometric traces |
| `SelbergZeta/ConvolutionPeriodization.lean` | Periodization respects adjoints and convolution under absolute integral bounds; the positive convolution diagonal equals the integral of the squared periodized row | Geometric verification of the absolute bounds |
| `SelbergZeta/QuotientTrace.lean` | The positive spectral trace of the actual quotient kernel equals its double integral over the domain | Evaluation of the orbital integrals |
| `SelbergZeta/ConvolutionTrace.lean` | The derived positive spectral sum equals the conjugacy-class sum of the covering-space convolution, with exchanges justified by an absolute overlap bound | Laplace spectral parameters, general representation weights or arbitrary admissible kernels |
| `SelbergZeta/SubgroupDomain.lean` | Construction of a fundamental domain for every subgroup of the acting countable group by a coset union, with almost-everywhere disjointness and an integration formula | Construction of the original geometric fundamental domain |
| `SelbergZeta/CentralizerOrbit.lean` | A proved equivalence between centralizer cosets and a conjugacy class; unfolding each class sum over its constructed centralizer domain | Splitting out the ambient Lie-group centralizer volume or evaluating hyperbolic orbital transforms |
| `SelbergZeta/QuotientBasis.lean` | A countable Hilbert basis of the quotient L² space, derived from a countably generated covering measurable space and an s-finite measure | Joint eigenfunctions or an automorphic Laplacian |
| `SelbergZeta/ConvolutionEnergy.lean` | The absolute overlap bound implies integrable periodized row energy and, for measurable L²-valued rows, their global L² bound | Measurability and individual row integrability for a specific geometric kernel |
| `SelbergZeta/CentralizerTrace.lean` | The scalar positive spectral trace equals an absolutely convergent sum of integrals over constructed centralizer domains; the spectral basis and global L² energy bound are derived | The full hyperbolic trace formula, its representation weights, orbital evaluations, Laplace spectrum and noncompact regularization |
| `SelbergZeta/CharacterEigenfunction.lean` | The character-eigenfunction argument for invariant linear operators | Geometric existence and analytic domains of the operators |
| `SelbergZeta/HyperbolicPlane.lean` | Invariance of the actual upper-half-plane point-pair variable and radial kernels; the coordinate identity `Δ(y^s) = -s(1-s)y^s` | Quotient geometry, a self-adjoint Laplacian, or its spectrum |
| `SelbergZeta/HyperbolicIntegral.lean` | Radial integral operators are invariant for the actual hyperbolic area measure `dx dy / y²` | Periodization and quotient spectral theory |
| `SelbergZeta/HyperbolicOrbital.lean` | The point-pair formula for an actual dilation and its weighted coordinate strip integral | General conjugacy and centralizer classification |
| `SelbergZeta/AbelTransform.lean` | Selberg's singular Abel transform equals the nonsingular integral on the real line, with the square substitution and Jacobian proved | Abel inversion, Fourier inversion and analytic-strip estimates |
| `SelbergZeta/HyperbolicCoordinates.lean` | Hyperbolic volume integrals on a height strip equal the density-weighted iterated Lebesgue integral | Geometric kernel admissibility estimates |
| `SelbergZeta/HyperbolicTerm.lean` | The actual dilation orbital integral equals `L g(t)/(exp(t/2)-exp(-t/2))` under explicit integrability hypotheses | The identity and elliptic orbital terms or a Laplace spectral trace |
| `SelbergZeta/SphericalTransform.lean` | Actual hyperbolic coordinate integration and the multiplier at `i`; the Fourier-Abel formula follows from a proved exponential substitution | Abel/Fourier inversion, admissibility estimates and quotient spectral theory |
| `SelbergZeta/RadialEigenfunction.lean` | Height powers `y^(1/2+ir)` are eigenfunctions of the actual radial integral operator with eigenvalue `h(r)` at every point; transport uses an explicit affine matrix preserving hyperbolic area | Identification of quotient Laplace eigenfunctions and the full spectral trace |
| `SelbergZeta/DilationDomain.lean` | The strip `1 < im(z) ≤ exp(L)` is a fundamental domain for the actual cyclic dilation subgroup when `L > 0` | That a given discrete-group centralizer is this subgroup |
| `SelbergZeta/CyclicOrbital.lean` | Invariance of hyperbolic area under dilations and the same explicit orbital value on every fundamental domain of the cyclic dilation group | Conjugating all hyperbolic classes in a geometric quotient into this normal form |
| `SelbergZeta/HyperbolicZetaSeries.lean` | The exponentially weighted hyperbolic series converges absolutely and equals the Euler product's logarithmic derivative under the proved length hypotheses | A geometric realization of the lengths, the spectral resolvent or continuation |
| `SelbergZeta/EulerProduct.lean` | Absolute summability of factor deviations, product convergence and nonvanishing, equality with the iterated product, local uniform convergence, and holomorphy under explicit length hypotheses | Construction of a surface or its primitive classes; determinant factors for general representations; continuation beyond convergence |
| `SelbergZeta/LogDerivative.lean` | Differentiation of the convergent scalar product, absolute summability of the resulting logarithmic-derivative series, with length weights derived from a strict convergence margin | A trace-formula or continuation argument |
| `SelbergZeta/GeometricExpansion.lean` | Absolutely convergent power expansion; summation over shifts; exchange of sums; the primitive-power formula for the logarithmic derivative | Identification of the indices with actual primitive conjugacy classes |
| `SelbergZeta/MatrixFactors.lean` | A uniform dimension-dependent bound on unitary determinant factors; their nonvanishing in the unit disk; invariance under conjugation | Geometric construction of conjugacy classes |
| `SelbergZeta/DeterminantProduct.lean` | Convergence, nonvanishing, locally uniform convergence and holomorphy of the determinant product for any family of unitary matrices; equality with the iterated product and recovery of the scalar product in dimension one | Construction of a quotient and primitive classes; the representation-weighted logarithmic derivative or continuation |
| `SelbergZeta/Counting.lean` | Exponential shell-count bounds imply primitive summability, nonvanishing, and holomorphy | The geometric shell-count bound itself |
| `SelbergZeta/SpectralParameter.lean` | Location of solutions of `s(1-s) = eigenvalue` for nonnegative real eigenvalue, including the threshold `1/4` | That such parameters are zeta zeros, their multiplicities, or finiteness of exceptional eigenvalues |
| `SelbergZeta/CanonicalProduct.lean` | A global quadratic factor bound, locally uniform convergence on every disk, and an entire genus-one product from square-summable complex coefficients | Identification with the Selberg Euler product or the order-two growth estimate |
| `SelbergZeta/CanonicalDivisor.lean` | Nonvanishing off the prescribed factors, finiteness of every zero fiber, and exact analytic zero multiplicity of the constructed entire product | Selberg's trivial or nontrivial zero divisor |
| `SelbergZeta/SpectralProduct.lean` | Entire pullback through `s(1-s)`, reflection, exact multiplicities including doubling at `1/2`, and zero locations for supplied positive real spectral values | Construction of the Laplace spectrum, its zero eigenvalue contribution, or the functional equation of Selberg zeta |
| `SelbergZeta/KernelDeterminant.lean` | Construction of an entire product with a proved spectral divisor from a self-adjoint L² kernel; the eigenbasis and square summability are derived | Independence from the eigenbasis, a geometric resolvent, or identification with Selberg zeta |
| `SelbergZeta/ModularScattering.lean` | Meromorphy and reflection of the explicit completed-Riemann-zeta quotient, and holomorphy/nonvanishing on `Re(s)>1` | Eisenstein continuation, spectral scattering, or general cusp scattering matrices; constant-term identification is now proved separately |
| `SelbergZeta/ModularEisenstein.lean` | Construction of the nonholomorphic series over primitive integer rows, absolute convergence on `Re(s)>1`, and invariance under the actual modular-group action | The eigenfunction equation for the infinite sum, continuation and spectral scattering; constant-term identification is now proved separately |
| `SelbergZeta/TotientSeries.lean` | Absolute convergence and evaluation of the totient Dirichlet series as `ζ(s-1)/ζ(s)` for `Re(s)>2`; its gamma-weighted value is the explicit modular scattering quotient | The paper's Hecke/class-number trace evaluations |
| `SelbergZeta/EisensteinRows.lean` | Actual primitive-row reindexing, the vertical contribution and removal of duplicate signs | Parabolic-coset normalization for general groups |
| `SelbergZeta/CoprimeResidues.lean` | The bijection of coprime integers with residue classes and integer translates; the residue count equals the totient | Arithmetic trace evaluations |
| `SelbergZeta/IntegerPeriodization.lean` | Unit-interval unfolding and absolute norm-integral bounds for integer periodization | Pointwise convergence without extra hypotheses |
| `SelbergZeta/EisensteinIntegral.lean` | The real-line kernel integral equals `Γ_R(2s-1)/Γ_R(2s)` for `Re(s)>1/2`, by an explicit beta substitution | Eisenstein continuation |
| `SelbergZeta/EisensteinCuspKernel.lean` | The actual summand in cusp coordinates and the scaling factor `y^(1-s)` in its real-line integral | Continuous spectral theory |
| `SelbergZeta/EisensteinResidues.lean` | Each positive row is an actual finite sum of periodizations; its integral has the totient coefficient, with an absolute bound | Eisenstein continuation |
| `SelbergZeta/EisensteinConstantTerm.lean` | The Fourier constant term of the constructed modular Eisenstein series is `y^s + modularScattering(s)y^(1-s)` on `Re(s)>1`; all exchanges are justified | Eisenstein continuation, general cusp scattering and the noncompact trace formula |
| `SelbergZeta/EisensteinHolomorphy.lean` | Holomorphy of the actual Eisenstein series in `s` on `Re(s)>1`, from uniform summable bounds | Meromorphic continuation beyond that half-plane |
| `SelbergZeta/ModularScatteringPole.lean` | The coefficient's residue at `s=1` is `3/pi` and its meromorphic order there is `-1` | The residue or poles of the Eisenstein series itself |
| `SelbergZeta/ModularScatteringResonances.lean` and its imports | For `0 < Re(ρ) < 1`, the scattering order at `ρ/2` is the negative of the zeta order at `ρ`. Classical RH is equivalent to every scattering pole in `0 < Re(s) < 1/2` lying on `Re(s)=1/4` | Continuation of the full Eisenstein series and scattering matrices for other groups |
| `SelbergZeta/HeckeCorrespondence.lean` | Representative-independent scalar finite sums over actual right cosets in a double coset; automorphy and commutation with invariant linear operators | General matrix weights, arithmetic finiteness, self-adjointness, the Hecke trace formula, class-number identities and dimension formulas |
| `SelbergZeta/Examples.lean` | A concrete infinite length family satisfies the product hypotheses; a factor vanishes at the boundary `s = 0` | A realization of those example lengths by a surface |

The scalar product is

\[
\prod_{(p,k)\in P\times\mathbb N}
\left(1-\exp(-(s+k)\ell(p))\right).
\]

For convergence the proofs use a positive lower bound on lengths and summability
of `exp(-σ * length p)` at the stated real parameter. The latter is derived in
`Counting.lean` from finite length shells with cardinality at most `C exp(b n)`.
Taking `b = 1` gives the expected analytic region **once that geometric estimate
has been proved**. No assertion currently connects these abstract lengths to a
discrete group acting on the hyperbolic plane.

The original equation (3.3) is a determinant product for a unitary representation.
`DeterminantProduct.lean` implements its analytic form for a family of arbitrary
finite-dimensional unitary matrices `U(p)`:

\[
\prod_{(p,k)\in P\times\mathbb N}
\det\left(I-\exp(-(s+k)\ell(p))U(p)\right).
\]

Its convergence and nonvanishing use the same length hypotheses with `Re(s) > 0`.
Holomorphy is proved on convergence half-planes with nonnegative left endpoint.
The proof uses a uniform determinant estimate and proves that individual factors
are nonzero; these facts are not assumptions. Conjugacy invariance and recovery
of the scalar product for the trivial one-dimensional representation are checked.
The geometric instantiation, weighted logarithmic derivative and continuation
remain open.

For positive lengths bounded below, and primitive exponential summability at a
real `τ < Re(s)` with `Re(s) > 0`, the project also proves

\[
\frac{Z'(s)}{Z(s)}=
\sum_p\sum_{m=1}^{\infty}
\frac{\ell(p)e^{-s m\ell(p)}}{1-e^{-m\ell(p)}}.
\]

Here `Z` means the implemented scalar Euler product on its convergence domain.
The series is proved absolutely convergent. There is no assumed trace formula
in this identity, and it does not extend the product outside that domain.

`eulerProduct` uses Lean's total `tprod` operation. Values outside the proved
convergence domain are not an analytic continuation; in particular the default
value of a nonconvergent `tprod` must not be used to make claims about zeta.

The operator construction takes an actual `K : Lp E 2 μ` and defines
`A_K f(x) = ⟨K(x), f⟩` as an element of `Lp ℂ 2 μ`. It proves
`‖A_K‖ ≤ ‖K‖`, compactness, and, for a countable Hilbert basis `b`,

\[
\sum_i\|A_K b_i\|^2=\int_X\|K(x)\|^2\,d\mu(x).
\]

For `E = Lp ℂ 2 μ` and self-adjoint `A_K`, the eigenbasis is constructed and
the same integral equals the sum of its real eigenvalues squared. In the scalar
kernel convention the integrand of the action is `conj(K(x)(y)) f(y)`.
For every `K`, self-adjoint or otherwise, `kernel_gram_spectral_trace` constructs
an eigenbasis for `A_K* A_K`, proves its eigenvalues nonnegative and proves that
they sum to `‖K‖²`; no compactness, symmetry or eigenbasis assumption is needed
for that positive operator. A countable Hilbert basis of the input space is
supplied for the Parseval–Tonelli argument.
The energy and positive trace use extended nonnegative values, so divergent
sums are represented by infinity; finiteness is proved for these L² kernels.
This is the operator-theoretic part needed for the square-kernel trace argument
around (2.11). `AutomorphicL2.lean` now constructs the scalar quotient space as
`Lp ℂ 2 ((μ.restrict D).map quotientProjection)`. The measure is independent of
the supplied fundamental domain. `QuotientKernel.lean` constructs the descended
operator from conjugate L² rows and proves that its pullback is the integral
of the periodized kernel over `D`. Its compactness is derived.

`positive_convolution_centralizer_trace` now connects that operator to an
absolutely convergent geometric orbital sum. For the periodized operator `A`
of an invariant scalar kernel `k`, it constructs an eigenbasis of `A* A` with
nonnegative eigenvalues `λᵢ` and proves

\[
\sum_i\lambda_i=
\sum_{[\gamma]}\int_{D_{C_\Gamma(\gamma)}}
 (k*k^\dagger)(x,\gamma x)\,d\mu(x),
\qquad k^\dagger(x,y)=\overline{k(y,x)}.
\]

Here `Γ` is the countable acting group. Each centralizer domain is constructed
from right cosets and proved to be a fundamental domain. The countable input
Hilbert basis is derived from a countably generated covering measurable space
and an s-finite measure. The analytic hypotheses are integrability of each
overlap and the absolute bound

\[
\sum_{\gamma\in\Gamma}\int_D\int_X
 |k(x,y)\overline{k(\gamma x,y)}|\,d\mu(y)\,d\mu(x)<\infty,
\]

together with integrability of each quotient row in L² and strong measurability
of the L²-valued row family. The global L² energy bound, both trace sums and
the exchanges of sums and integrals are proved. This is the scalar positive
convolution step toward (2.11). It does not identify these eigenvalues with
Laplace spectral transforms or evaluate the orbital integrals. The ambient
centralizer-volume factorization in (2.10), general representation weights,
polarization and geometric admissibility estimates remain open. L² hypotheses
on a totalized `tsum` alone are not used to claim convergence of periodization.

The new energy construction takes a continuous inclusion `j : V → H` from a
Hilbert energy space and constructs `R = j j*`. Dense range of `j` makes `R`
injective. On `range R`, the operator `L = R⁻¹-1` is proved self-adjoint, including
equality of its domain with the adjoint domain. If `j` is contractive and compact,
`L` has a nonnegative Hilbert eigenbasis with finite multiplicities and finitely
many eigenvectors below any finite bound. The weak characterization is

\[
Lf=g \quad\Longleftrightarrow\quad
\exists u\in V:\ ju=f,\qquad
\langle u,v\rangle_V=\langle g+f,jv\rangle_H\quad(\forall v\in V).
\]

`energy_quotient_centralizer_trace` uses this constructed basis on the actual
quotient L² space and proves the orbital trace with spectral terms `‖A b_i‖²`.
Its index set is proved countable. That general trace theorem has an explicit
compact-inclusion premise; `QuotientRellich.lean` now proves this premise for
the constructed quotient Sobolev inclusion in the relatively compact case. `hyperbolicLaplacian_green` establishes the local Dirichlet
identity for the actual hyperbolic differential expression and area measure.
The quotient inclusion is now proved injective on open finite-area domains and
dense under the explicit properly discontinuous action and disjoint-translates
hypotheses. This constructs a self-adjoint nonnegative weak quotient Laplacian
without assuming a dense inclusion. Whole-space and interior Euclidean H²
regularity for weak solutions are also proved. Bounded restriction of the completed quotient energy to compact covering
charts, agreement of weak gradients on overlaps, and compact embedding are
now proved. The compactness proof uses finite overlap, invariance of the
hyperbolic differential norm, two-sided local measure comparison, Fourier
truncations, and recovery from a cutoff equal to one on the fundamental domain.
The action is a countable properly discontinuous subgroup of SL₂(ℝ), and a
relatively compact measure-theoretic fundamental domain is supplied.
`QuotientCompactSpectrum.lean` derives a discrete variational spectrum under
the existing open-domain, disjoint-translates and finite-area hypotheses.

`quotientVariational_chart_PDE` now derives the local distributional equation
`Δu = -y⁻²f` from the global Dirichlet equation. It periodizes arbitrary compact
covering tests, unfolds their values and derivatives, and extends the resulting
Green identity to the completed energy space. The tests can cross identified
sides. `quotientWeakLaplacian_chart_weakH2` gives local H² regularity for actual
operator-domain vectors with L² forcing. The earlier chart-overlap theorems
then transfer this regularity between covering representations.

For an eigenvector, the equation is `Δu = -ev · y⁻²u`. A localized commutator
and the proved Fourier elliptic gain give every finite local Sobolev order.
Integrable Fourier moments then construct smooth representatives by the
classical inverse Fourier integral. These representatives agree pointwise on
open overlaps, glue over the half-plane, remain automorphic, and belong to
the original quotient L² class. `quotientWeakLaplacian_smooth_eigenbasis`
combines this result with compact resolvent to give a complete smooth
representative eigenbasis with nonnegative eigenvalues and finite spectral
sublevels. The coordinate PDE is proved distributionally. The geometric
hypotheses are the same relatively compact, open, finite-area fundamental
domain and countable properly discontinuous action with disjoint translates.

The spherical multiplier on this basis, admissible kernel estimates and the
remaining trace-formula evaluations are still outstanding. These theorems do
not complete the paper or its noncompact spectral theory.

The hyperbolic orbital calculation is now proved separately for the actual
upper-half-plane area measure. With Selberg's normalization

\[
Q(v)=\int_v^\infty\frac{\Phi(w)}{\sqrt{w-v}}\,dw,
\qquad g(t)=Q(e^t+e^{-t}-2),
\]

the proof gives, for `t,L > 0`,

\[
\int_D\Phi(u(z,e^t z))\,d\mu(z)
=\frac{L}{e^{t/2}-e^{-t/2}}g(t).
\]

Here `D` can be any measure-theoretic fundamental domain of the group generated
by `z ↦ exp(L) z`. The standard height strip is constructed and proved to be
such a domain. Integrability of the displayed coordinate integrand and the
nonsingular Abel integrand is explicit. The proof includes the actual square
substitution identifying `Q(v)` with `∫ Φ(v+x²) dx`.

For `g_s(t)=exp(-(s-1/2)t)` and `t=mℓ`, the weight is proved equal to
`ℓ exp(-s mℓ)/(1-exp(-mℓ))`. Its absolutely convergent primitive-power sum is
therefore `Z'/Z` on the Euler product's convergence domain. Construction of an
admissible kernel with this transform, the necessary resolvent subtraction,
the geometric length estimates, and spectral identification remain open.
Selberg's printed (3.2) counts both spectral parameters `r` and `-r` (with
`r=0` counted twice), so its displayed trace and hyperbolic term are twice
the operator-trace normalization used in this orbital calculation.

The entire product is a separate analytic construction:

\[
C_a(z)=\prod_i (1-a_i z)e^{a_i z},\qquad \sum_i|a_i|^2<\infty.
\]

The proof establishes convergence on every bounded disk and exact multiplicities
`ord_z C_a = #{i : a_i z = 1}`. For `C_a(s(1-s))`, reflection is proved and the
multiplicity doubles at `s=1/2`. For coefficients that are reciprocals of
positive real values, its zeros lie on the critical line or the real segment
`[0,1]`. The zero eigenvalue is not covered by that positive-value specialization.
`KernelDeterminant.lean` obtains square-summable coefficients from the constructed
eigenbasis of a self-adjoint L² kernel, without assuming spectral summability.
None of these products has yet been identified with the Selberg Euler product;
they are not an analytic continuation of it. The order-two growth statement,
trivial-zero factors and normalization also remain open.

`SphericalTransform.lean` and `RadialEigenfunction.lean` prove the actual
radial-operator identity

\[
\int_{\mathbb H}\Phi(u(z,w))(\operatorname{Im}w)^{1/2+ir}\,d\mu(w)
=h(r)(\operatorname{Im}z)^{1/2+ir},\qquad
h(r)=\int_{\mathbb R}e^{irt}g(t)\,dt.
\]

The hypotheses explicitly require absolute integrability of the original
coordinate integrand at `i` and the Abel rows. The proof uses the hyperbolic
area density, a square-root scaling, the exponential substitution and an
explicit affine matrix taking `i` to `z`. It does not assume the multiplier
identity. The quotient Laplacian and its spectral identification remain open.

The explicit quotient in `ModularScattering.lean` is
`Λ(2s-1)/Λ(2s)`, using mathlib's completed Riemann zeta. Its meromorphy and
reflection are proved from Riemann-zeta foundations. The equivalent formula
`Λ(2-2s)/Λ(2s)` is checked. For source context, this normalization occurs in
Petridis–Raulf–Risager, *Quantum Limits of Eisenstein Series and Scattering States*,
equations (2.1)–(2.2), pp. 817–818
([primary publication](https://doi.org/10.4153/CMB-2011-200-2)). The formalization
now derives that quotient as the actual Eisenstein constant-term coefficient on
`Re(s)>1` in `EisensteinConstantTerm.lean`. Its pointwise
multiplicative reflection equation requires nonzero numerator and denominator;
these conditions are proved on `Re(s)>1`. Values at zeros or poles use Lean's
totalized division and must not be mistaken for regular meromorphic values.

`ModularEisenstein.lean` constructs the actual nonholomorphic modular series
`(1/2) Σ_(c,d)=1 (y/|cz+d|²)^s`. Convergence on `Re(s)>1` follows from a
proved lattice bound; automorphy follows by a proved bijection of primitive
integer rows under `SL(2,Z)`. The factor `1/2` removes duplicate signs.
`TotientSeries.lean` evaluates the arithmetic series
`Σ φ(n)/n^(2s) = ζ(2s-1)/ζ(2s)` there by absolute Dirichlet convolution.
Multiplication by `Γ_R(2s-1)/Γ_R(2s)` is proved to give the defined modular
scattering quotient.
`EisensteinConstantTerm.lean` proves

\[
\int_0^1 E(x+iy,s)\,dx=y^s+\frac{\Lambda(2s-1)}{\Lambda(2s)}y^{1-s}
\qquad(y>0,\;\Re(s)>1).
\]

The proof isolates the two vertical primitive rows, removes duplicate signs,
partitions the positive rows into coprime residue classes, unfolds their integer
translates, and evaluates the real-line kernel by a proved beta substitution.
Absolute norm-integral bounds justify the infinite sum/integral exchanges.
`EisensteinHolomorphy.lean` proves holomorphy of the actual series in this half-plane.
`ModularScatteringPole.lean` proves that the meromorphic coefficient has a simple
pole at `s=1` with residue `3/pi`. Eisenstein continuation, its infinite-sum
Laplacian equation, general cusp matrices and continuous spectral theory remain
open.

The finite Hecke correspondence uses the actual cosets `H a h`, `h∈H`, inside
`H a H`. The quotient makes evaluation independent of representatives, and
right multiplication by `H` is proved to permute this fiber. Consequently the
finite sum preserves automorphy and commutes with every invariant linear
operator. Finiteness of the fiber is supplied; its arithmetic verification,
operator domains, adjoints and trace evaluations remain separate.
Our scalar convention is `sum_{H g in H a H} f(g x)`. Selberg's (2.13), printed
p. 69, uses left representatives `M H` and `f(M⁻¹ x)`; inversion relates the
coset conventions, with the double-coset parameter inverted. The paper also
allows matrix weights and assumes an inverse-stable correspondence for its
self-adjointness claim. Those additional structures are not covered here.

All six requested major targets remain open: the full trace formula, analytic
continuation, zero divisor, functional equation, scattering theory, and arithmetic
applications. The present extension adds supporting results across those targets.
It does not supply the missing main results as hypotheses and then count them as proofs.

## Reproduce verification

With elan installed, in this directory:

```sh
lake update
lake exe cache get
python3 scripts/verify.py
```

For the already initialized package, run just the final command. It builds the
default library with warnings treated as errors, checks all local imports, and
audits the axioms of every project definition and theorem using Lean's own
transitive dependency collector. A shared visited set avoids repeatedly scanning
the same mathlib proof dependencies. The script checks every root exists, checks
the union of all dependencies against the permitted axioms, and rejects source
changes during verification. It also generates `checks/Axioms.lean` for optional
individual `#print axioms` inspection. It writes the
results to `verification/`. Passing verifies **the implemented subset only**.
It does not certify paper coverage.

`PAPER_LEDGER.md` is the authoritative list of unfinished work.

## Source handling

`sources/origin.json` records the source, page mapping, and SHA-256. The original
is an image-only scan. `scripts/ocr-source.swift` is an optional macOS Vision
reading aid; OCR is unreliable for the mathematical formulas and is not the
authority for theorem statements. Check formulas against the scanned pages.
