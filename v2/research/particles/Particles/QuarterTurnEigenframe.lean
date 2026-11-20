import Particles.ModePhaseGeometry

/-! The calculated unitary eigenframe of the existing quarter turn, shared by
positive observable constructions and section-quotient calculations. This
module imports no phase-obstruction or constant-quotient module. -/
noncomputable section
set_option autoImplicit false
namespace Particles.QuarterTurnEigenframe
open Particles.UnitaryTools

def Q : U FrameIndex := ⟨!![Complex.I,0; 0,-Complex.I], by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]⟩


private def a : ℂ := (1 + Complex.I) / 2

def eigenFrame : U FrameIndex := ⟨!![a,a; Complex.I*a,-Complex.I*a], by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [a, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      map_ofNat, Complex.ext_iff, Complex.mul_re, Complex.mul_im]⟩

theorem eigenFrame_intertwines : ModePhaseGeometry.J * eigenFrame = eigenFrame * Q := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ModePhaseGeometry.J, eigenFrame, Q, a, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.ext_iff, Complex.mul_re, Complex.mul_im]


end Particles.QuarterTurnEigenframe
