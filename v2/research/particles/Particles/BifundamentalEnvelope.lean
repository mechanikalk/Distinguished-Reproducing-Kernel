import Particles.RectangularCoefficients

/-! The complete linear envelope of scalar coefficients of H Y F-adjoint.
All six rectangular seed directions are retained.  This exhausts this bilinear
coefficient construction, not the full space of functions on actual modes. -/
noncomputable section
set_option autoImplicit false
namespace Particles.BifundamentalEnvelope
open Particles.UnitaryTools Particles.FullFrameBifundamental
open Particles.RectangularCoefficients

abbrev Family := SeedIndex → Module.Dual ℂ Rect
abbrev CoefficientPhase (k : Fin 4) := BlockIndex k → Module.Dual ℂ Rect

variable (Index : Type*)

/-- The range of all six independently detected coefficient copies. -/
def Envelope : Submodule ℂ (ModeMatrixCoefficients.Functions Index) :=
  LinearMap.range (combineCoefficients Index)

def coefficientEquiv : Family ≃ₗ[ℂ] Envelope Index :=
  LinearEquiv.ofInjective (combineCoefficients Index) (combineCoefficients_injective Index)

theorem coefficientEquiv_val (L : Family) :
    (coefficientEquiv Index L).val = combineCoefficients Index L := rfl

theorem dual_dimension : Module.finrank ℂ (Module.Dual ℂ Rect) = 6 := by
  rw [Subspace.dual_finrank_eq]
  simp [Rect, Module.finrank_matrix]

theorem dimension : Module.finrank ℂ (Envelope Index) = 36 := by
  rw [← (coefficientEquiv Index).finrank_eq]
  rw [Module.finrank_pi_fintype]
  simp only [dual_dimension, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  norm_num [SeedIndex]

/-- Expansion in the six calculated eigenframe matrix units. -/
theorem seed_expansion (Y : Rect) :
    Y = ∑ ij : SeedIndex,
      (diagonalization.symm Y ij.1 ij.2) • basisSeed ij.1 ij.2 := by
  obtain ⟨C, rfl⟩ := diagonalization.surjective Y
  simp only [LinearEquiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  have hC : C = ∑ i, ∑ j, C i j • Matrix.single i j (1 : ℂ) := by
    simpa using Matrix.matrix_eq_sum_single C
  conv_lhs => rw [hC]
  simp only [map_sum, map_smul, basisSeed]

/-- Linearity in the existing rectangular seed, with the readout held fixed. -/
def seedCoefficients (L : Module.Dual ℂ Rect) :
    Rect →ₗ[ℂ] ModeMatrixCoefficients.Functions Index where
  toFun Y := coefficients Index Y L
  map_add' Y Z := by
    funext m
    change L (observable Index (Y+Z) m) = L (observable Index Y m) + L (observable Index Z m)
    simp only [observable, Matrix.mul_add, Matrix.add_mul, map_add]
  map_smul' z Y := by
    funext m
    change L (observable Index (z • Y) m) = z • L (observable Index Y m)
    simp only [observable, Matrix.mul_smul, Matrix.smul_mul, map_smul]

theorem coefficients_as_combination (Y : Rect) (L : Module.Dual ℂ Rect) :
    coefficients Index Y L = combineCoefficients Index
      (fun ij => diagonalization.symm Y ij.1 ij.2 • L) := by
  change seedCoefficients Index L Y = _
  conv_lhs => rw [seed_expansion Y]
  simp only [map_sum, map_smul, seedCoefficients, LinearMap.coe_mk, AddHom.coe_mk]
  change (∑ ij : SeedIndex, diagonalization.symm Y ij.1 ij.2 •
    coefficients Index (basisSeed ij.1 ij.2) L) = _
  simp only [combineCoefficients, LinearMap.coe_mk, AddHom.coe_mk, map_smul]

theorem coefficients_mem (Y : Rect) (L : Module.Dual ℂ Rect) :
    coefficients Index Y L ∈ Envelope Index := by
  exact ⟨_, (coefficients_as_combination Index Y L).symm⟩

/-- Exactly the span of all scalar readouts of all rectangular seeds. -/
theorem envelope_eq_span : Envelope Index = Submodule.span ℂ
    (Set.range (fun p : Rect × Module.Dual ℂ Rect => coefficients Index p.1 p.2)) := by
  apply le_antisymm
  · rintro f ⟨L, rfl⟩
    change (∑ ij : SeedIndex, coefficients Index (basisSeed ij.1 ij.2) (L ij)) ∈ _
    apply Submodule.sum_mem
    intro ij _
    exact Submodule.subset_span ⟨(basisSeed ij.1 ij.2,L ij),rfl⟩
  · apply Submodule.span_le.mpr
    rintro f ⟨⟨Y,L⟩,rfl⟩
    exact coefficients_mem Index Y L

/-- Group the six copies by the computed phase of their seed. -/
def familySplit : Family ≃ₗ[ℂ] ((k : Fin 4) → CoefficientPhase k) where
  toFun L _ ij := L ij.val
  invFun b ij := b (phaseIndex ij) ⟨ij,rfl⟩
  left_inv _ := rfl
  right_inv b := by
    funext k ij
    rcases ij with ⟨ij,hij⟩
    subst k
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def decomposition : Envelope Index ≃ₗ[ℂ] ((k : Fin 4) → CoefficientPhase k) :=
  (coefficientEquiv Index).symm.trans familySplit

/-- Phase order 1,i,-1,-i: all repeated seed channels remain present. -/
theorem phase_dimensions :
    (fun k : Fin 4 => Module.finrank ℂ (CoefficientPhase k)) = ![12,6,12,6] := by
  funext k
  simp only [CoefficientPhase, Module.finrank_pi_fintype, dual_dimension,
    Finset.sum_const, Finset.card_univ, smul_eq_mul]
  fin_cases k <;> decide

/-- Pullback by the actual, state-dependent successor. -/
def successorPullback : ModeMatrixCoefficients.Functions Index →ₗ[ℂ]
    ModeMatrixCoefficients.Functions Index where
  toFun f m := f (ModeOrbit.successor Index m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem basis_successor (ij : SeedIndex) (L : Module.Dual ℂ Rect) :
    successorPullback Index (coefficients Index (basisSeed ij.1 ij.2) L) =
      FourCycleSectors.phase (phaseIndex ij) • coefficients Index (basisSeed ij.1 ij.2) L := by
  funext m
  change L (observable Index (basisSeed ij.1 ij.2) (ModeOrbit.successor Index m)) =
    FourCycleSectors.phase (phaseIndex ij) • L (observable Index (basisSeed ij.1 ij.2) m)
  rw [observable_successor, basisSeed_phase]
  simp only [observable, Matrix.mul_smul, Matrix.smul_mul, map_smul]

def familyReturn : Family →ₗ[ℂ] Family where
  toFun L ij := FourCycleSectors.phase (phaseIndex ij) • L ij
  map_add' L K := by funext ij; exact smul_add _ _ _
  map_smul' z L := by
    funext ij
    change FourCycleSectors.phase (phaseIndex ij) • (z • L ij) =
      z • (FourCycleSectors.phase (phaseIndex ij) • L ij)
    exact smul_comm (FourCycleSectors.phase (phaseIndex ij)) z (L ij)

theorem successor_combine (L : Family) :
    successorPullback Index (combineCoefficients Index L) =
      combineCoefficients Index (familyReturn L) := by
  change successorPullback Index (∑ ij, coefficients Index (basisSeed ij.1 ij.2) (L ij)) = _
  rw [map_sum]
  simp only [basis_successor, combineCoefficients, LinearMap.coe_mk, AddHom.coe_mk,
    familyReturn, map_smul]

/-- The actual successor preserves the complete rectangular coefficient envelope. -/
def envelopeReturn : Envelope Index →ₗ[ℂ] Envelope Index :=
  (coefficientEquiv Index).toLinearMap.comp
    (familyReturn.comp (coefficientEquiv Index).symm.toLinearMap)

theorem envelopeReturn_actual (f : Envelope Index) (m : ModeOrbit.Orbit Index) :
    (envelopeReturn Index f).val m = f.val (ModeOrbit.successor Index m) := by
  obtain ⟨L, rfl⟩ := (coefficientEquiv Index).surjective f
  change (coefficientEquiv Index (familyReturn
    ((coefficientEquiv Index).symm (coefficientEquiv Index L)))).val m = _
  rw [LinearEquiv.symm_apply_apply, coefficientEquiv_val, ← successor_combine]
  rfl

theorem decomposition_return (f : Envelope Index) (k : Fin 4) :
    decomposition Index (envelopeReturn Index f) k =
      FourCycleSectors.phase k • decomposition Index f k := by
  obtain ⟨L, rfl⟩ := (coefficientEquiv Index).surjective f
  change familySplit ((coefficientEquiv Index).symm
      (coefficientEquiv Index (familyReturn
        ((coefficientEquiv Index).symm (coefficientEquiv Index L))))) k =
    FourCycleSectors.phase k • familySplit
      ((coefficientEquiv Index).symm (coefficientEquiv Index L)) k
  simp only [LinearEquiv.symm_apply_apply]
  funext ij
  change FourCycleSectors.phase (phaseIndex ij.val) • L ij.val =
    FourCycleSectors.phase k • L ij.val
  rw [ij.property]

end Particles.BifundamentalEnvelope
