import Drk.Papers.NoFreeParameters.QuadraticCommutatorSelection
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
A nonzero central phase generator is not one calculated tangent commutator
in complex dimension at least two. This distinguishes two actual geometric
generator formulas; it does not assert that the DRK datum supplies either one.

The two-dimensional proof uses a vector orthogonal to the first member of the
pair. The existing nonzero-quadratic dimension bound then supplies the result
in every higher dimension, without a trace-balance or covariance premise.
-/

noncomputable section
namespace Drk.FPL.CentralBracketObstruction

open Matrix
open scoped ComplexOrder

/-- A single two-dimensional pair block cannot be a nonzero scalar matrix.
The assertion includes arbitrary complex scalars, not just imaginary ones. -/
-- Review role: SUPPORT | CentralBracketObstruction.pairBlock_scalar_zero_two
theorem pairBlock_scalar_zero_two (u v : Fin 2 → ℂ) (c : ℂ)
    (h : CommutatorSelection.pairBlock u v = c • 1) : c = 0 := by
  by_cases hu : u = 0
  · have he := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) h
    simpa [CommutatorSelection.pairBlock, hu] using he.symm
  let x : Fin 2 → ℂ := ![-star (u 1), star (u 0)]
  have hx : x ≠ 0 := by
    intro hz
    apply hu
    ext i
    fin_cases i
    · have he := congrFun hz 1
      simpa [x] using congrArg star he
    · have he := congrFun hz 0
      simpa [x] using congrArg star he
  have hform : star x ⬝ᵥ ((CommutatorSelection.pairBlock u v).mulVec x) = 0 := by
    simp [x, CommutatorSelection.pairBlock, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ]
    ring
  rw [h, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hform
  exact (mul_eq_zero.mp hform).resolve_right (by
    intro hz
    exact hx (dotProduct_star_self_eq_zero.mp hz))

/-- The scalar correction in the tangent action cannot turn one pair block
into a nonzero central generator in dimension two. -/
-- Review role: SUPPORT | CentralBracketObstruction.tangentGenerator_scalar_zero_two
theorem tangentGenerator_scalar_zero_two (u v : Fin 2 → ℂ) (c : ℂ)
    (h : CommutatorSelection.tangentGenerator u v = c • 1) : c = 0 := by
  let A := CommutatorSelection.pairBlock u v
  have hA : A = (c - A.trace) • 1 := by
    calc
      A = (A + A.trace • 1) - A.trace • 1 := by abel
      _ = c • 1 - A.trace • 1 := by rw [show A + A.trace • 1 = c • 1 from h]
      _ = (c - A.trace) • 1 := (sub_smul _ _ _).symm
  have hc := pairBlock_scalar_zero_two u v (c - A.trace) hA
  have hAz : A = 0 := by simpa [hc] using hA
  have he := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℂ => B 0 0) h
  change (A + A.trace • 1) 0 0 = (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 at he
  simpa [hAz] using he.symm

/-- In every complex dimension at least two, a nonzero scalar generator
cannot be the full tangent action of a single displacement commutator. -/
-- Review role: SUPPORT | CentralBracketObstruction.tangentGenerator_ne_nonzero_scalar
theorem tangentGenerator_ne_nonzero_scalar {m : ℕ} (u v : Fin (m + 2) → ℂ)
    (c : ℂ) (hc : c ≠ 0) :
    CommutatorSelection.tangentGenerator u v ≠ c • 1 := by
  intro h
  have hquad : CommutatorSelection.tangentGenerator u v *
      CommutatorSelection.tangentGenerator u v = (c * c) • 1 := by
    rw [h]
    simp [smul_smul]
  have hdim := QuadraticCommutatorSelection.dimension_two u v (c * c)
    (mul_ne_zero hc hc) hquad
  have hm : m = 0 := by omega
  subst m
  exact hc (tangentGenerator_scalar_zero_two u v c h)

/-- A nonzero real-frequency central phase is therefore a different
generator from every single tangent commutator in dimension at least two. -/
-- Review role: SUPPORT | CentralBracketObstruction.central_phase_ne_tangentGenerator
theorem central_phase_ne_tangentGenerator {m : ℕ} (u v : Fin (m + 2) → ℂ)
    (κ : ℝ) (hκ : κ ≠ 0) :
    (((κ : ℂ) * Complex.I) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)) ≠
      CommutatorSelection.tangentGenerator u v := by
  apply Ne.symm
  apply tangentGenerator_ne_nonzero_scalar u v
  exact mul_ne_zero (by exact_mod_cast hκ) Complex.I_ne_zero

/-- In particular, the central CH² generator i I₂ is not a single tangent
commutator, even though it has a nonzero scalar quadratic. -/
-- Review role: SUPPORT | CentralBracketObstruction.central_CH2_ne_tangentGenerator
theorem central_CH2_ne_tangentGenerator (u v : Fin 2 → ℂ) :
    Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠
      CommutatorSelection.tangentGenerator u v := by
  simpa using central_phase_ne_tangentGenerator (m := 0) u v 1 one_ne_zero

end Drk.FPL.CentralBracketObstruction
