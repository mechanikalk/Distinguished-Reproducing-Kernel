# Existing paths reviewed before adding proofs

Review date: 26 October 2026. Scope: the current v2 DRK sources, the reduced
selection baseline and Hilbert--Polya research, the parent Drk and algebraic
formalization, and a filename/content search across physics Lean sources
excluding dependency caches and generated archives. The targeted search is
retained in existing-path-search.txt. This is a theorem-path review, not a
fresh comprehensive audit of every exploratory declaration in those projects.

| Needed ingredient | Existing declaration/path | Reuse decision |
| --- | --- | --- |
| Joint implemented four-family selection | `Drk.FPL.ConstructedCandidateExclusion.compact_four_family_certificate` | Import the reduced checked baseline unchanged. The theorem concerns specified kernel/action families. |
| Dimension two from the same constructor | `ConstructedSelection.unit_trace_admission_iff_dimension_two` | Reuse; retain the unit-anchor and trace-balanced constructor hypotheses. |
| Correct compact/noncompact kernel | `KernelJetCarrier.kernel`, `kernel_first_derivative` | Reuse polynomial compact face and inverse noncompact face. |
| Ten actual cubic sections | `CompactCubicSections.sectionSpace_finrank`, `kernel_sections_span_eq` | Reuse actual section space and coordinates. |
| Same feature metric | `CompactCubicQuotientMetric.feature_kernel_gram`, `feature_reproducing` | Reuse; no new pairing or normalization. |
| Coherent operator symbols | `HilbertPolya.CompactCubicCoherentSymbols.twoPoint_injective`, `symbol_covariant` | Reuse, retaining their covariance scope. |
| Actual radial observables | `NativeRadialSymbol.projection_twoPoint`, `projection_symbol`, `radialCasimir_matrix` | Reuse the constructed degree projections and their differential image. |
| Casimir spectrum and positive metric | `radial_eigen_intertwining`, `radial_eigen_weighted_gram`, `radial_eigenvectors_det_ne_zero` | Reuse C, V and W, with eigenvalues 0,3,8,15. |
| Trace zero on the excited radial sector | `radial_eigen_weighted_gram` and the constant first column of V | The first Gram row gives `radialTrace (V a) = 10 * a 0`. Reuse this to derive trace zero for the three nonconstant modes and their whole span; no extra trace premise. |
| Native 1/2 route | `compactRate_square`, `compactRate_intertwining`, `compactRate_weighted_adjoint`, `compact_band_half_shift` | Main route. A has rates 1/2,1,3/2,2 and satisfies 4A^2-I=C. |
| Connection to existing degree energy | `centralCoefficients_native_energy`, `centralEnergy_projection` | Reuse M; its projection eigenvalues are (k+2)/2. A is linked through V, not raw equality of the two coordinate operators. |
| Actual repeated return | `fullPacket_specification`, `quarterLabel_actual`, `projection_symbol_history` | Reuse; the same packet and its radial symbols persist throughout the actual return. |
| Existing event Hamiltonian | `Drk.FPL.HamiltonianReturn.hamiltonian_isHermitian`, `actual_exponential_return`, `actual_hamiltonian_regenerated` | Already constructed: H_Q=(pi/2)iQ, one event per time unit. Reuse; do not assert that DRK lacks a Hamiltonian. |
| Existing Hamiltonian on all ten sections | `CompactReturnSpectrum.weight_list`, `hamiltonian_characteristic`, `sectionQuarter_actual_pullback` | Already constructed signed weights a-b, with zero modes and both signs. This operator is distinct from the positive radial rate A. |
| Casimir quadratic form | `NativeCasimirQuadratic.quadratic_eq_differenceEnergy`, `rankNorm_pos`, `weak_match_of_eigenvector` | Reuse; extend positivity to a sharp bound on the trace-zero radial subspace. |
| Critical-line energy mechanism | `CriticalLineEnergyNecessity.positive_energy_iff_critical_line` | Reuse for comparison only; its noncompact response Hamiltonian has a different domain and spectrum. |
| Unconditional finite endpoint result | `CompletedReadoutBridge.spectral_certificate_of_projectorResponse_zero` | Existing finite endpoint zeros have a derived positive metric and critical-line location. No new matching premise is needed for those finite endpoints. |
| Preventing compact/noncompact conflation | `NativeCasimirQuadratic.no_critical_line_weak_match`; `NativeRadialSymbol.same_carrier_vacuum_mismatch` | Preserve these existing obstructions. Equal-looking eigenvalue expressions do not identify operators. |

The historical `fpl/papers/yang-mills-mass-gap` directory contains the manuscript and a claims
ledger but no Lean module proving its Hessian-to-SU(3)-Casimir identification.
Searches did not find a completed Yang--Mills Hamiltonian identification or
continuum mass-gap construction. Modules named RadialSymmetricPowerEnergy and
QuaternionicCompactSpectralGap concern candidate-exclusion calculations and
are not substitutes for this missing path. RadialCasimirScattering proves
algebraic identities for specified gamma expressions; its header explicitly
leaves the analytic spectral resolution outside its formalized scope.

## New work after the reuse audit

`NativeRadialGap` adds an exact remainder identity, trace-zero gap 3, kernel
identification and attainment on the existing operator. Its coordinate-matrix
theorem connects the weighted trace to the actual sum of degree projections.

`NativeRateGap` adds exact quadratic-form remainders for the existing A,
proves its sharp 1/2 floor and the sharp 1/2 gap of A-(1/2)I, and proves
C=4(H^2+H) for this shifted operator H. It introduces no new kernel, carrier,
metric, return or arithmetic zero assumption.

## Import choice

The v2 Hilbert--Polya research project contains 54 reduced Drk source files.
These originate in the v2 development. Their bytes differ from the expanded
main v2 files, so the two baselines are not mixed.
The new project snapshots the reduced baseline together with the Hilbert--Polya
modules that already import it. The upstream selection certificate, radial
identities and relevant finite endpoint theorem are checked in this isolated
build. Original status JSON files are historical evidence; the new local
verification/result.json records this project's own executed checks.

## Location and v2 provenance

As of 27 October 2026 the complete project is under
`v2/research/yang-mills`. Its source supplier is `v2/research/hilbert-polya`,
including that project's reviewed DRK baseline, rather than the pre-v2 Lean
tree. A byte comparison confirmed that all imported Lean sources still matched
that v2 supplier at relocation. The project has its own dependency and build
directories, so compilation does not write into the supplier or main v2 build.

The main `v2/Drk` tree has compatible mathematical declarations but is not a
drop-in replacement for the reduced package: the reduced package supplies
`GlobalReturnSuccessor.state_ext`, exposes `sectionTransport_inverse`, and
has consolidated helpers such as `KernelSectionTransport.unitary_normSq`.
Hilbert--Polya imports rely on those interfaces. The verified v2 baseline is
retained intact; replacing it with the main tree requires an explicit adapter
and a separately audited rebuild.

