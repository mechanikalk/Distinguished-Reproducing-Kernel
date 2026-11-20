import Drk.Papers.NoFreeParameters.CompactCubicSemilinearTransport
import Drk.Papers.NoFreeParameters.QuaternionicSemilinearObstruction

/-!
The actual quarter input on the full ten-dimensional compact cubic carrier
cannot extend to the quaternionic i,j relations by either complex-linear or
conjugate-linear j transport. The complex-linear case is the existing trace
obstruction. In the conjugate-linear case, the uniquely occurring +i eigenline
is preserved by inverse conjugacy. The quaternionic square relation requires
j^2=-I on that line, whereas a conjugate-linear scalar map squares to |c|^2.

No invariant eigenline is supplied: it is calculated from all ten monomials.
The conditional scope is explicit: the candidate must use this full compact
carrier, its i action must be this same actual quarter input, and j must have
one of the two stated scalar-transport laws. This is not an exclusion of an
arbitrary real-linear action, of a larger carrier, or of all H/O realizations.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CompactCubicQuaternionicObstruction

open CompactCubicSections CompactCubicTransport
open QuaternionicPhaseCharacter QuaternionicSemilinearObstruction

/-- The z1^3 coefficient vector: the unique monomial with quarter eigenvalue +i. -/
-- Review role: SUPPORT | CompactCubicQuaternionicObstruction.cubicAxis
def cubicAxis : Fin 10 → ℂ := Pi.single 9 1

/-- The actual quarter coefficient action has eigenvalue +i on z1^3. -/
-- Review role: BRIDGE | CompactCubicQuaternionicObstruction.cubicAxis_quarter
theorem cubicAxis_quarter : coefficientQuarter cubicAxis = Complex.I • cubicAxis := by
  ext i
  fin_cases i <;> norm_num [coefficientQuarter, cubicAxis, Pi.single_apply,
    secondDegree, pow_succ, Fin.ext_iff]

private theorem other_eigenvalues (i : Fin 10) (hi : i ≠ 9) :
    (-Complex.I) ^ secondDegree i ≠ Complex.I := by
  fin_cases i <;> norm_num [secondDegree, pow_succ, Complex.ext_iff, Fin.ext_iff] at *

/-- The +i eigenspace is calculated to be exactly one complex line. -/
-- Review role: MAIN | CompactCubicQuaternionicObstruction.positive_i_eigenline
theorem positive_i_eigenline (c : Fin 10 → ℂ)
    (hc : coefficientQuarter c = Complex.I • c) : c = c 9 • cubicAxis := by
  ext i
  by_cases hi : i = 9
  · subst i
    simp [cubicAxis]
  · have he := congrFun hc i
    change (-Complex.I) ^ secondDegree i * c i = Complex.I * c i at he
    have hzero : c i = 0 := ((mul_eq_mul_right_iff).mp he).resolve_left (other_eigenvalues i hi)
    simp [cubicAxis, hi, hzero]

/-- No conjugate-linear coefficient action can obey BOTH quaternionic
relations. Invertibility is not needed for this contradiction. -/
-- Review role: MAIN | CompactCubicQuaternionicObstruction.no_antilinear_coefficient_quaternion
theorem no_antilinear_coefficient_quaternion
    (J : (Fin 10 → ℂ) →ₗ[ℝ] (Fin 10 → ℂ))
    (hanti : ∀ a : ℂ, ∀ c, J (a • c) = star a • J c)
    (hinvert : ∀ c, J (coefficientQuarter c) = coefficientQuarter.symm (J c))
    (hsquare : ∀ c, J (J c) = coefficientQuarter (coefficientQuarter c)) : False := by
  have heigen : coefficientQuarter (J cubicAxis) = Complex.I • J cubicAxis := by
    have h := congrArg coefficientQuarter (hinvert cubicAxis)
    rw [cubicAxis_quarter, hanti, map_smul, LinearEquiv.apply_symm_apply] at h
    have hmul := congrArg (fun c : Fin 10 → ℂ => Complex.I • c) h
    simpa [smul_smul] using hmul
  have hline := positive_i_eigenline (J cubicAxis) heigen
  have hleft : J (J cubicAxis) =
      (star ((J cubicAxis) 9) * (J cubicAxis) 9) • cubicAxis := by
    calc
      J (J cubicAxis) = J ((J cubicAxis) 9 • cubicAxis) := congrArg J hline
      _ = star ((J cubicAxis) 9) • J cubicAxis := hanti _ _
      _ = star ((J cubicAxis) 9) • ((J cubicAxis) 9 • cubicAxis) :=
        congrArg (fun c => star ((J cubicAxis) 9) • c) hline
      _ = (star ((J cubicAxis) 9) * (J cubicAxis) 9) • cubicAxis := by rw [smul_smul]
  have hright : coefficientQuarter (coefficientQuarter cubicAxis) = -cubicAxis := by
    rw [cubicAxis_quarter, map_smul, cubicAxis_quarter, smul_smul]
    simp
  have h := hsquare cubicAxis
  rw [hleft, hright] at h
  have h9 := congrFun h 9
  simp only [Pi.smul_apply, smul_eq_mul, cubicAxis, Pi.single_eq_same, mul_one,
    Pi.neg_apply] at h9
  have hr := congrArg Complex.re h9
  simp [Complex.mul_re] at hr
  nlinarith [sq_nonneg ((J cubicAxis) 9).re, sq_nonneg ((J cubicAxis) 9).im]

/-- Transfer the calculated coefficient obstruction to the full actual
compact section space via its proved coordinate equivalence. -/
-- Review role: MAIN | CompactCubicQuaternionicObstruction.no_antilinear_quaternion
theorem no_antilinear_quaternion (J : sectionSpace →ₗ[ℝ] sectionSpace)
    (hanti : ∀ a : ℂ, ∀ f, J (a • f) = star a • J f)
    (hinvert : ∀ f, J (quarterInput f) = quarterInput.symm (J f))
    (hsquare : ∀ f, J (J f) = quarterInput (quarterInput f)) : False := by
  let C : (Fin 10 → ℂ) →ₗ[ℝ] (Fin 10 → ℂ) :=
    (coordinateEquiv.symm.toLinearMap.restrictScalars ℝ).comp
      (J.comp (coordinateEquiv.toLinearMap.restrictScalars ℝ))
  have hc (c : Fin 10 → ℂ) : C c = coordinateEquiv.symm (J (coordinateEquiv c)) := rfl
  have hq (c : Fin 10 → ℂ) :
      quarterInput (coordinateEquiv c) = coordinateEquiv (coefficientQuarter c) := by
    simp [quarterInput]
  have hqi (f : sectionSpace) :
      coordinateEquiv.symm (quarterInput.symm f) = coefficientQuarter.symm (coordinateEquiv.symm f) := by
    simp [quarterInput]
  apply no_antilinear_coefficient_quaternion C
  · intro a c
    simp only [hc, map_smul, hanti]
  · intro c
    rw [hc, ← hq, hinvert, hqi, hc]
  · intro c
    rw [hc, hc, LinearEquiv.apply_symm_apply, hsquare, hq, hq,
      LinearEquiv.symm_apply_apply]

/-- Neither scalar-transport category can support both quaternionic
relations on this full compact carrier. The real-linear inverter alone is
possible, but its required negative square on the +i eigenline is not. -/
-- Review role: MAIN | CompactCubicQuaternionicObstruction.no_semilinear_quaternion
theorem no_semilinear_quaternion (J : sectionSpace ≃ₗ[ℝ] sectionSpace)
    (hscalar : (∀ a : ℂ, ∀ f, J (a • f) = a • J f) ∨
      (∀ a : ℂ, ∀ f, J (a • f) = star a • J f))
    (hinvert : ∀ f, J (quarterInput f) = quarterInput.symm (J f))
    (hsquare : ∀ f, J (J f) = quarterInput (quarterInput f)) : False := by
  rcases hscalar with hlinear | hanti
  · let L : sectionSpace ≃ₗ[ℂ] sectionSpace := {
      toFun := J
      invFun := J.symm
      left_inv := J.left_inv
      right_inv := J.right_inv
      map_add' := J.map_add
      map_smul' := hlinear }
    apply no_inverting_conjugator L
    apply LinearMap.ext
    intro f
    have h := hinvert (L.symm f)
    change L (quarterInput (L.symm f)) = quarterInput.symm (L (L.symm f)) at h
    simpa only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] using h
  · exact no_antilinear_quaternion J.toLinearMap hanti hinvert hsquare

/-- A genuine unit-quaternion representation supplies both relations. Only
identification of its i action and the stated scalar law for j remain inputs. -/
-- Review role: MAIN | CompactCubicQuaternionicObstruction.no_semilinear_phase_representation
theorem no_semilinear_phase_representation
    (ρ : PhaseGroup →* (sectionSpace ≃ₗ[ℝ] sectionSpace))
    (hi : ∀ f, ρ iPhase f = quarterInput f)
    (hj : (∀ a : ℂ, ∀ f, ρ jPhase (a • f) = a • ρ jPhase f) ∨
      (∀ a : ℂ, ∀ f, ρ jPhase (a • f) = star a • ρ jPhase f)) : False := by
  have hi' : ρ iPhase = quarterInput.restrictScalars ℝ := by
    apply LinearEquiv.ext
    intro f
    exact hi f
  apply no_semilinear_quaternion (ρ jPhase) hj
  · intro f
    have h := congrArg ρ j_mul_i
    simp only [map_mul, map_inv, hi'] at h
    have hf := congrArg (fun L : sectionSpace ≃ₗ[ℝ] sectionSpace => L f) h
    exact hf
  · intro f
    have h := congrArg ρ j_square_eq_i_square
    simp only [map_mul, hi'] at h
    have hf := congrArg (fun L : sectionSpace ≃ₗ[ℝ] sectionSpace => L f) h
    exact hf

end Drk.FPL.CompactCubicQuaternionicObstruction
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
