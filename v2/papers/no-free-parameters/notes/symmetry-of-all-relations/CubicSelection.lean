import CubicRay
import CubicChart

/-!
Additional structure that does distinguish the affine cubic points.
The product tests compare factorizations of section functions. They
do not compare two ways of composing operators.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CubicSelection
open CompactCubicSections CompactCubicKernelLift CompactCubicEvaluationAdjoint
open CompactCubicCoherentSymbols CompactCubicSections.CubicChart CubicRay KernelJetCarrier
open scoped InnerProductSpace

def reading (v : sectionSpace) : Reading :=
  (innerSL ℂ (carrierFeature v)).toLinearMap.comp carrierFeature.toLinearMap

def Selected (P : Operators) : Prop :=
  Atom P ∧ ∃ v : sectionSpace, P v = v ∧ reading v (term 0) ≠ 0 ∧ Seven (reading v)

def site (z : Vec) : Operators := proj (kernelVector z)

theorem evaluation_eq (z : Vec) (f : sectionSpace) :
    reading (kernelVector z) f = f.val z := by
  change inner ℂ (carrierFeature (kernelVector z)) (carrierFeature f) = _
  rw [carrier_kernel]
  exact evaluation_section z f

theorem unit_reading (z : Vec) : reading (kernelVector z) (term 0) = 1 := by
  rw [evaluation_eq,one_apply]

theorem reading_ne {v : sectionSpace} (nz : reading v (term 0) ≠ 0) : v ≠ 0 := by
  rintro rfl
  apply nz
  change inner ℂ (carrierFeature 0) _ = 0
  rw [map_zero,inner_zero_left]

theorem kernel_ne (z : Vec) : kernelVector z ≠ 0 :=
  reading_ne (by rw [unit_reading]; exact one_ne_zero)

/-- The metric identifies the scaled evaluation functional's ray. -/
theorem represents {v : sectionSpace} {z : Vec} (h : ReadsAt (reading v) z) :
    v = (starRingEnd ℂ) (reading v (term 0)) • kernelVector z := by
  apply carrierFeature.injective
  apply ext_inner_right ℂ
  intro t
  obtain ⟨f,rfl⟩ := carrierFeature.surjective t
  rw [map_smul,inner_smul_left,starRingEnd_self_apply]
  change reading v f = _ * reading (kernelVector z) f
  rw [evaluation_eq]
  exact h f

theorem site_selected (z : Vec) : Selected (site z) := by
  refine ⟨atom (kernel_ne z),kernelVector z,fixes (kernel_ne z),?_,?_⟩
  · rw [unit_reading]
    exact one_ne_zero
  · apply seven_of_products
    apply products_of_reading (z := z)
    intro f
    rw [evaluation_eq,unit_reading,one_mul]

theorem selected_iff {P : Operators} : Selected P ↔ ∃ z : Vec, P = site z := by
  constructor
  · rintro ⟨a,v,hv,nz,seven⟩
    let z := point (reading v)
    have repr : v = (starRingEnd ℂ) (reading v (term 0)) • kernelVector z :=
      represents (reading_of_seven nz seven)
    have fixed : site z v = v := by
      rw [repr,map_smul]
      exact congrArg _ (fixes (kernel_ne z))
    exact ⟨z,(a.fixed (reading_ne nz) hv).symm.trans
      ((site_selected z).1.fixed (reading_ne nz) fixed)⟩
  · rintro ⟨z,rfl⟩
    exact site_selected z

theorem site_injective : Function.Injective site := by
  intro x y eq
  have fixed : site y (kernelVector x) = kernelVector x := by
    rw [← eq]
    exact fixes (kernel_ne x)
  obtain ⟨c,ec⟩ : ∃ c : ℂ, kernelVector x = c • kernelVector y :=
    ⟨_,fixed.symm.trans (apply_proj _ _)⟩
  have scale (f : sectionSpace) : f.val x = (starRingEnd ℂ) c * f.val y := by
    rw [← evaluation_eq,← evaluation_eq y]
    change inner ℂ (carrierFeature (kernelVector x)) _ = _ * inner ℂ (carrierFeature (kernelVector y)) _
    rw [ec,map_smul,inner_smul_left]
  have one := scale (term 0)
  rw [one_apply,one_apply,mul_one] at one
  funext i
  fin_cases i
  · simpa only [first_apply,← one,one_mul] using scale (term 1)
  · simpa only [second_apply,← one,one_mul] using scale (term 4)

theorem selected_exactly_once {P : Operators} :
    Selected P ↔ ∃! z : Vec, P = site z := by
  rw [selected_iff]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z,rfl,fun _ e => site_injective e.symm⟩
  · exact fun e => e.exists

theorem incidence (x y : Vec) : (site x).comp (site y) = 0 ↔ overlap x y = -1 := by
  unfold site
  rw [orthogonal (kernel_ne x) (kernel_ne y)]
  change reading (kernelVector x) (kernelVector y) = 0 ↔ _
  rw [evaluation_eq]
  change (1 + overlap x y) ^ 3 = 0 ↔ _
  rw [pow_eq_zero_iff (by decide : (3 : ℕ) ≠ 0),add_eq_zero_iff_neg_eq,eq_comm]

#print axioms evaluation_eq
#print axioms unit_reading
#print axioms reading_ne
#print axioms kernel_ne
#print axioms represents
#print axioms site_selected
#print axioms selected_iff
#print axioms site_injective
#print axioms selected_exactly_once
#print axioms incidence
end Drk.FPL.CubicSelection
