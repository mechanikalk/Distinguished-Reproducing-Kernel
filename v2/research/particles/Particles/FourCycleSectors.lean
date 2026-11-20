import Particles.MatterClassification

/-! The actual compact section four-cycle, separately from homogeneous degree
and color. The three nontrivial phases are derived, not assumed generations. -/
noncomputable section
set_option autoImplicit false
namespace Particles.FourCycleSectors
open Drk.FPL.CompactCubicSections HilbertPolya.CompactReturnSpectrum
open Particles.MatterRepresentation

/-- The phase labels are certified against the previously calculated monomial return. -/
def phaseIndex : Fin 10 → Fin 4 := ![0, 3, 2, 1, 1, 0, 3, 2, 1, 3]
def phase : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]

theorem phase_calculation (j : Fin 10) : quarterPhase j = phase (phaseIndex j) := by
  fin_cases j <;>
    norm_num [quarterPhase, firstDegree, secondDegree, phase, phaseIndex,
      Complex.I_sq, Complex.I_pow_three, neg_pow] <;> rfl

def BlockIndex (k : Fin 4) := {j : Fin 10 // phaseIndex j = k}
abbrev Block (k : Fin 4) := BlockIndex k → ℂ
instance (k : Fin 4) : Fintype (BlockIndex k) := inferInstanceAs (Fintype {j // phaseIndex j = k})

/-- An exact direct sum of all ten existing coefficient coordinates. -/
def decomposition : Matter ≃ₗ[ℂ] ((k : Fin 4) → Block k) :=
  coordinates.symm.trans {
    toFun := fun c _ j => c j.val
    invFun := fun b j => b (phaseIndex j) ⟨j, rfl⟩
    left_inv := fun _ => rfl
    right_inv := fun b => by
      funext k j
      rcases j with ⟨j, h⟩
      subst k
      rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- The return already calculated on the kernel-derived section coordinates. -/
def sectionReturn : Matter →ₗ[ℂ] Matter :=
  coordinates.toLinearMap.comp (coefficientQuarter.comp coordinates.symm.toLinearMap)

theorem decomposition_return (f : Matter) (k : Fin 4) :
    decomposition (sectionReturn f) k = phase k • decomposition f k := by
  funext j
  change coordinates.symm (coordinates (coefficientQuarter (coordinates.symm f))) j.val = _
  rw [coordinates.symm_apply_apply]
  change quarterPhase j.val * coordinates.symm f j.val = phase k * coordinates.symm f j.val
  rw [phase_calculation, j.property]

/-- These multiplicities are on the full retained section carrier, not only four markers. -/
theorem dimensions : (fun k : Fin 4 => Module.finrank ℂ (Block k)) = ![2, 3, 2, 3] := by
  funext k
  simp only [Block, Module.finrank_pi]
  fin_cases k <;> decide

theorem nontrivial_phase_count : Fintype.card {k : Fin 4 // k ≠ 0} = 3 := by decide

theorem fixed_dimension : Module.finrank ℂ (Block 0) = 2 := congrFun dimensions 0

theorem nontrivial_dimensions :
    (Module.finrank ℂ (Block 1), Module.finrank ℂ (Block 2), Module.finrank ℂ (Block 3)) =
      (3, 2, 3) := by
  rw [congrFun dimensions 1, congrFun dimensions 2, congrFun dimensions 3]
  rfl

/-- The three nontrivial phase spaces are not three equivalent linear carriers. -/
theorem nontrivial_not_uniform : IsEmpty (Block 1 ≃ₗ[ℂ] Block 2) := by
  refine ⟨fun e => ?_⟩
  have h := e.finrank_eq
  rw [congrFun dimensions 1, congrFun dimensions 2] at h
  change 3 = 2 at h
  omega

end Particles.FourCycleSectors
