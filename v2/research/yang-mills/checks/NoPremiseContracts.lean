import YangMills

/-!
Typed contracts for the existing finite radial results. Every right-hand side
is an existing theorem; the complete expected type is stated independently so
that an additional theorem hypothesis cannot be silently accepted here.

The carrier, matrices and rank metric are the concrete imported definitions.
No generic metric, positive-spectrum certificate, admission condition or
matching equation is supplied. Trace zero restricts to the complement of the
constant radial mode; nonzero excludes the zero vector when asserting strict
norm positivity. These are domain restrictions, not physical identifications.
The contracts do not identify the native rate with a Yang--Mills Hamiltonian.
-/

open Matrix HilbertPolya.NativeRadialSymbol HilbertPolya.NativeCasimirQuadratic
open YangMills.NativeRadialGap YangMills.NativeRateGap

example : ∀ v : Fin 4 → ℂ, (1 / 2 : ℝ) * rankNorm v ≤ rateEnergy v :=
  half_floor

example : ∀ v : Fin 4 → ℂ, radialTrace v = 0 →
    (1 / 2 : ℝ) * rankNorm v ≤ excitationEnergy v :=
  half_excitation_gap

example : ∀ v : Fin 4 → ℂ, radialTrace v = 0 →
    3 * rankNorm v ≤ differenceEnergy v :=
  trace_zero_gap

example : ∀ v : Fin 4 → ℂ, v ≠ 0 → 0 < rankNorm v :=
  rankNorm_pos

example :
    let v : Fin 4 → ℂ := fun i => radialEigenvectors i 0
    rankNorm v = 10 ∧ rateEnergy v = 5 ∧ excitationRate.mulVec v = 0 :=
  half_floor_attained

example :
    let v : Fin 4 → ℂ := fun i => radialEigenvectors i 1
    radialTrace v = 0 ∧ rankNorm v = 5 / 2 ∧ excitationEnergy v = 5 / 4 ∧
      excitationRate.mulVec v = (1 / 2 : ℂ) • v :=
  half_excitation_gap_attained

example :
    let v : Fin 4 → ℂ := fun i => radialEigenvectors i 1
    radialTrace v = 0 ∧ rankNorm v = 5 / 2 ∧ differenceEnergy v = 15 / 2 ∧
      radialMatrix.mulVec v = (3 : ℂ) • v :=
  gap_attained

example : radialMatrix * radialEigenvectors =
    radialEigenvectors * Matrix.diagonal ![0, 3, 8, 15] :=
  radial_eigen_intertwining

example : radialEigenvectors.conjTranspose * Matrix.diagonal ![1, 2, 3, 4] *
    radialEigenvectors = Matrix.diagonal ![10, 5/2, 70/27, 35/4] :=
  radial_eigen_weighted_gram

example : radialEigenvectors.det ≠ 0 :=
  radial_eigenvectors_det_ne_zero

example : (4 : ℂ) • (compactRate * compactRate) - 1 = radialMatrix :=
  compactRate_square

example : compactRate * radialEigenvectors =
    radialEigenvectors * Matrix.diagonal ![1/2, 1, 3/2, 2] :=
  compactRate_intertwining

example : compactRate.conjTranspose * Matrix.diagonal ![1, 2, 3, 4] =
    Matrix.diagonal ![1, 2, 3, 4] * compactRate :=
  compactRate_weighted_adjoint

example : radialMatrix =
    (4 : ℂ) • (excitationRate * excitationRate + excitationRate) :=
  casimir_of_excitationRate

example : ∀ v : Fin 4 → ℂ, quadratic v = (differenceEnergy v : ℂ) :=
  quadratic_eq_differenceEnergy

example : ∀ v : Fin 4 → ℂ,
    (∑ i : Fin 4, star (v i) * (rankGram.mulVec (excitationRate.mulVec v)) i).re =
      excitationEnergy v :=
  excitation_quadratic

open YangMills.UpstreamTraceZero

-- The upstream Gram identity supplies trace balance on the entire sector.
example : ∀ a : Fin 4 → ℂ, radialTrace (radialEigenvectors.mulVec a) = 10 * a 0 :=
  radialTrace_eigenbasis

example : ∀ c : Fin 3 → ℂ, radialTrace (excitedRadial c) = 0 :=
  excitedRadial_trace_zero

example : ∀ v : Fin 4 → ℂ,
    (∃ c : Fin 3 → ℂ, excitedRadial c = v) ↔ radialTrace v = 0 :=
  exists_excitedRadial_iff

example : ∀ c : Fin 3 → ℂ,
    (1 / 2 : ℝ) * rankNorm (excitedRadial c) ≤ excitationEnergy (excitedRadial c) :=
  excitedRadial_half_gap

example : ∀ c : Fin 3 → ℂ,
    3 * rankNorm (excitedRadial c) ≤ differenceEnergy (excitedRadial c) :=
  excitedRadial_casimir_gap
