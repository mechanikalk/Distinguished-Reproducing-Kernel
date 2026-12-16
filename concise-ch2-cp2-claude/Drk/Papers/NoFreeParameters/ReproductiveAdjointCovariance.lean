import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
Local evaluation energy and its transport on real Hilbert spaces. The positive
Gram operator of an evaluation E is E*E. Covariance of THIS local operator
transports its evaluation nullspace and induces a quotient equivalence; no
scalar rank, complex field, value-space transport, or dimension is assumed.
An isometric value transport can instead supply the same Gram identity.

This local identity is stronger than preserving the ambient Hilbert norm.
Likewise, skew-adjointness of a generator alone does not preserve an evaluation
nullspace: local evaluation-energy stationarity supplies the extra commutator
identity. These are construction bridges, not an H/O exclusion or a claim that
the tangent generator acts identically on the full RKHS section carrier.
The self-adjoint Gram operator here is not a Hamiltonian; the relation
between a Hamiltonian and its skew-adjoint generator is a separate issue.
-/

noncomputable section
namespace Drk.FPL.ReproductiveAdjointCovariance

open scoped InnerProductSpace
open Filter Topology

variable {H H' V W : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Local evaluation energy, not the identity operator on the whole carrier. -/
-- Review role: SUPPORT | ReproductiveAdjointCovariance.gram
def gram (E : H →L[ℝ] V) : H →L[ℝ] H := E.adjoint.comp E

-- Review role: BRIDGE | ReproductiveAdjointCovariance.gram_adjoint
theorem gram_adjoint (E : H →L[ℝ] V) : (gram E).adjoint = gram E := by
  simp [gram]

/-- Evaluation and its positive Gram operator have precisely the same zeros. -/
-- Review role: MAIN | ReproductiveAdjointCovariance.gram_ker
theorem gram_ker (E : H →L[ℝ] V) : (gram E).ker = E.ker :=
  E.ker_adjoint_comp_self

-- Review role: BRIDGE | ReproductiveAdjointCovariance.gram_comp
theorem gram_comp (F : H' →L[ℝ] W) (U : H →L[ℝ] H') :
    gram (F.comp U) = U.adjoint.comp ((gram F).comp U) := by
  simp [gram, ContinuousLinearMap.comp_assoc]

/-- Local Gram covariance identifies the actual evaluation norms. Even U
need not preserve the global Hilbert norm for this conclusion. -/
-- Review role: MAIN | ReproductiveAdjointCovariance.norm_of_gram_covariance
theorem norm_of_gram_covariance (E : H →L[ℝ] V) (F : H' →L[ℝ] W)
    (U : H →L[ℝ] H')
    (hcov : U.adjoint.comp ((gram F).comp U) = gram E) (x : H) :
    ‖F (U x)‖ = ‖E x‖ := by
  have hg : gram (F.comp U) = gram E := (gram_comp F U).trans hcov
  have hsq : ‖F (U x)‖ ^ 2 = ‖E x‖ ^ 2 := by
    calc
      _ = inner ℝ (gram (F.comp U) x) x := by
        simpa [gram] using (F.comp U).apply_norm_sq_eq_inner_adjoint_left x
      _ = inner ℝ (gram E x) x := by rw [hg]
      _ = ‖E x‖ ^ 2 := by
        simpa [gram] using (E.apply_norm_sq_eq_inner_adjoint_left x).symm
  nlinarith [norm_nonneg (F (U x)), norm_nonneg (E x)]

/-- Transported evaluation vanishes exactly on the source evaluation radical. -/
-- Review role: MAIN | ReproductiveAdjointCovariance.nullspace_transport_iff
theorem nullspace_transport_iff (E : H →L[ℝ] V) (F : H' →L[ℝ] W)
    (U : H →L[ℝ] H')
    (hcov : U.adjoint.comp ((gram F).comp U) = gram E) (x : H) :
    F (U x) = 0 ↔ E x = 0 := by
  rw [← norm_eq_zero, norm_of_gram_covariance E F U hcov, norm_eq_zero]

/-- A bijective carrier transport carries the entire evaluation nullspace
onto the target nullspace, not merely into it. -/
-- Review role: MAIN | ReproductiveAdjointCovariance.nullspace_map
theorem nullspace_map (E : H →L[ℝ] V) (F : H' →L[ℝ] W)
    (U : H ≃ₗᵢ[ℝ] H')
    (hcov : U.toContinuousLinearEquiv.toContinuousLinearMap.adjoint.comp
      ((gram F).comp U.toContinuousLinearEquiv.toContinuousLinearMap) = gram E) :
    E.ker.map U.toLinearEquiv.toLinearMap = F.ker := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (nullspace_transport_iff E F U.toContinuousLinearEquiv.toContinuousLinearMap
      hcov x).mpr hx
  · intro hy
    refine ⟨U.symm y, ?_, U.apply_symm_apply y⟩
    apply (nullspace_transport_iff E F U.toContinuousLinearEquiv.toContinuousLinearMap
      hcov (U.symm y)).mp
    simpa using hy

/-- The evaluation quotient transport is constructed from local Gram covariance.
Its real dimension is neither specified nor constrained by this construction. -/
-- Review role: MAIN | ReproductiveAdjointCovariance.quotientEquiv
def quotientEquiv (E : H →L[ℝ] V) (F : H' →L[ℝ] W)
    (U : H ≃ₗᵢ[ℝ] H')
    (hcov : U.toContinuousLinearEquiv.toContinuousLinearMap.adjoint.comp
      ((gram F).comp U.toContinuousLinearEquiv.toContinuousLinearMap) = gram E) :
    (H ⧸ E.ker) ≃ₗ[ℝ] (H' ⧸ F.ker) :=
  Submodule.Quotient.equiv E.ker F.ker U.toLinearEquiv (nullspace_map E F U hcov)

-- Review role: BRIDGE | ReproductiveAdjointCovariance.quotientEquiv_mk
theorem quotientEquiv_mk (E : H →L[ℝ] V) (F : H' →L[ℝ] W)
    (U : H ≃ₗᵢ[ℝ] H')
    (hcov : U.toContinuousLinearEquiv.toContinuousLinearMap.adjoint.comp
      ((gram F).comp U.toContinuousLinearEquiv.toContinuousLinearMap) = gram E)
    (x : H) :
    quotientEquiv E F U hcov (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (U x) := rfl

/-- Calculated evaluation naturality supplies local Gram covariance. The
value map B need only be an isometric embedding, so larger target value
spaces are allowed without fixing a scalar rank. -/
-- Review role: MAIN | ReproductiveAdjointCovariance.gram_covariance_of_naturality
theorem gram_covariance_of_naturality (E : H →L[ℝ] V) (F : H' →L[ℝ] W)
    (U : H →L[ℝ] H') (B : V →ₗᵢ[ℝ] W)
    (hnat : F.comp U = B.toContinuousLinearMap.comp E) :
    U.adjoint.comp ((gram F).comp U) = gram E := by
  rw [← gram_comp, hnat, gram_comp]
  have hB : gram B.toContinuousLinearMap = 1 := B.adjoint_comp_self
  rw [hB]
  simp [gram, ContinuousLinearMap.one_def]

/-- Differentiate covariance of a FIXED evaluation-energy operator. The
flow is differentiable in operator norm and starts at the identity. If a
base point also moves, its evaluation must first be identified with this
fixed E; no derivative of a moving evaluation is silently discarded. -/
-- Review role: MAIN | ReproductiveAdjointCovariance.stationary_of_gram_flow
theorem stationary_of_gram_flow (E : H →L[ℝ] V)
    (U : ℝ → H →L[ℝ] H) (Q : H →L[ℝ] H)
    (hzero : U 0 = 1) (hderiv : HasDerivAt U Q 0)
    (hcov : ∀ᶠ t in 𝓝 (0 : ℝ),
      (U t).adjoint.comp ((gram E).comp (U t)) = gram E) :
    Q.adjoint.comp (gram E) + (gram E).comp Q = 0 := by
  have hd (x : H) : HasDerivAt (fun t => E (U t x)) (E (Q x)) 0 := by
    have hx := hderiv.clm_apply (hasDerivAt_const (0 : ℝ) x)
    simpa using E.hasFDerivAt.comp_hasDerivAt 0 hx
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  have hc : HasDerivAt (fun t => inner ℝ (E (U t x)) (E (U t y))) 0 0 := by
    apply (hasDerivAt_const (0 : ℝ) (inner ℝ (E x) (E y))).congr_of_eventuallyEq
    filter_upwards [hcov] with t ht
    have h := congrArg (fun T : H →L[ℝ] H => inner ℝ (T x) y) ht
    simpa [gram, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left] using h
  have heq := ((hd x).inner ℝ (hd y)).unique hc
  simp only [hzero, ContinuousLinearMap.one_apply] at heq
  simpa [gram, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    inner_add_left, add_comm] using heq

/-- Skew-adjointness plus stationarity of THIS evaluation energy forces the
generator to commute with its Gram operator. Ambient norm preservation
alone supplies only skew-adjointness, not this local stationarity identity. -/
-- Review role: MAIN | ReproductiveAdjointCovariance.gram_commutes_of_skew_stationary
theorem gram_commutes_of_skew_stationary (E : H →L[ℝ] V) (Q : H →L[ℝ] H)
    (hskew : Q.adjoint = -Q)
    (hstationary : Q.adjoint.comp (gram E) + (gram E).comp Q = 0) :
    (gram E).comp Q = Q.comp (gram E) := by
  have h := congrArg (fun T : H →L[ℝ] H => T + Q.comp (gram E)) hstationary
  simpa [hskew, add_assoc, add_comm, add_left_comm] using h

/-- The same generator therefore preserves the evaluation nullspace. No
scalar square, nonzero response, or low-dimensional carrier is inferred. -/
-- Review role: MAIN | ReproductiveAdjointCovariance.generator_preserves_nullspace
theorem generator_preserves_nullspace (E : H →L[ℝ] V) (Q : H →L[ℝ] H)
    (hskew : Q.adjoint = -Q)
    (hstationary : Q.adjoint.comp (gram E) + (gram E).comp Q = 0)
    {x : H} (hx : E x = 0) : E (Q x) = 0 := by
  have hGx : gram E x = 0 := by simp [gram, hx]
  have hGQx : gram E (Q x) = 0 := by
    have h := congrArg (fun T : H →L[ℝ] H => T x)
      (gram_commutes_of_skew_stationary E Q hskew hstationary)
    simpa [hGx] using h
  change Q x ∈ E.ker
  rw [← gram_ker E]
  exact hGQx

end Drk.FPL.ReproductiveAdjointCovariance
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
