import PolarHomSwap

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.PolarHom
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
open CycleForms PhaseGrowth
variable {F : Type} [Fld F] {a b c d k t z : F}

/-- The projective condition is equivalent to fixed normalization
    of all represented norms, including the unshifted ones. -/
theorem polar_hom_all (F : Type) [Fld F] :
    (∀ z : F, polar_hom_exchange z) ↔
      ∀ z : F, ∃ c : F, c†=c ∧ c*c=z*z† := by
  exact ⟨fun h => (fixed_norm_iff_one F).mpr
    (fun z => (polar_hom_exchange_iff z).mp (h z)),
    fun h z => (polar_hom_exchange_iff z).mpr ((fixed_norm_iff_one F).mp h z)⟩

theorem polar_hom_stable (F : Type) [Fld F] :
    (∀ z : F, polar_hom_exchange z) ↔ StableReturn (compactPoint (F:=F)) negPoint := by
  exact (polar_hom_all F).trans (stable_iff F).symm

theorem polar_hom_boosts (F : Type) [Fld F] :
    (∀ z : F, polar_hom_exchange z) ↔ Boosts F := by
  exact (polar_hom_stable F).trans (boosts_iff F).symm

theorem polar_hom_selection (F : Type) [Fld F] :
    ComplexOverFixed F ↔ (∀ z : F, polar_hom_exchange z) ∧ Reproducing F := by
  exact (complex_iff F).trans (and_congr (polar_hom_stable F).symm Iff.rfl)

theorem polar_hom_asymmetry (F : Type) [Fld F] :
    ComplexOverFixed F ↔ (∀ z : F, polar_hom_exchange z) ∧
      ∃ x y : Pt F, compactPoint x y ≠ compactPoint y x := by
  exact (asymmetric_iff F).trans (and_congr (polar_hom_stable F).symm Iff.rfl)

theorem polar_hom_unit (all : ∀ z : F, polar_hom_exchange z) (rep : Reproducing F) :
    ∃ i : F, i† = -i ∧ i*i= -𝟙 := by
  obtain ⟨i,sq⟩ := (four_phase F).mp (four_of_return ((polar_hom_stable F).mp all) rep)
  exact ⟨i,forced_skew sq,sq⟩

#print axioms polar_hom_all
#print axioms polar_hom_stable
#print axioms polar_hom_boosts
#print axioms polar_hom_selection
#print axioms polar_hom_asymmetry
#print axioms polar_hom_unit
end Concise.FieldModel.PolarHom
