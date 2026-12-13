import CubicSelection
import CubicMirror

/-!
Conjugation by the reflection in the constant section preserves the
generated operator algebra, the feature pairing and the marked origin.
It does not preserve the family selected by the seven product identities.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CubicSymmetry
open CompactCubicSections CompactCubicKernelLift CompactCubicEvaluationAdjoint
open CompactCubicCoherentSymbols CubicRay CubicSelection KernelJetCarrier
open scoped InnerProductSpace

def U : Operators := (2 : ℂ) • site 0 - LinearMap.id

theorem origin_value (z : Vec) : (kernelVector z).val 0 = 1 := by
  change (1 + overlap 0 z)^3 = 1
  simp [overlap]

theorem action (v : sectionSpace) : U v = (2 * v.val 0) • kernelVector 0 - v := by
  have g : gram (kernelVector 0) = 1 :=
    (evaluation_eq 0 (kernelVector 0)).trans (origin_value 0)
  change (2 : ℂ) • proj (kernelVector 0) v - v = _
  rw [apply_proj,g,inv_one,one_mul,mul_smul]
  exact congrArg (fun a : ℂ => (2 : ℂ) • a • kernelVector 0 - v) (evaluation_eq 0 v)

theorem origin_fixed : U (kernelVector 0) = kernelVector 0 := by
  rw [action,origin_value,mul_one,two_smul,add_sub_cancel_right]

theorem twice (v : sectionSpace) : U (U v) = v := by
  rw [action v,map_sub,map_smul,origin_fixed,action,sub_sub_cancel]

theorem unitary (v w : sectionSpace) :
    inner ℂ (carrierFeature (U v)) (carrierFeature (U w)) =
      inner ℂ (carrierFeature v) (carrierFeature w) := by
  have h (f : sectionSpace) :
      inner ℂ (carrierFeature (kernelVector 0)) (carrierFeature f) = f.val 0 :=
    evaluation_eq 0 f
  have k : inner ℂ (carrierFeature v) (carrierFeature (kernelVector 0)) =
      (starRingEnd ℂ) (v.val 0) := by rw [← inner_conj_symm,h]
  rw [action,action,map_sub,map_sub,map_smul,map_smul,inner_sub_left,
      inner_sub_right,inner_sub_right,inner_smul_left,inner_smul_right,inner_smul_left,
      inner_smul_right,h,h,k,origin_value,map_mul,map_ofNat]
  ring

def conjugate (A : Operators) : Operators := U.comp (A.comp U)

theorem conjugate_apply (A : Operators) (v : sectionSpace) :
    conjugate A v = U (A (U v)) := rfl

theorem involution (A : Operators) : conjugate (conjugate A) = A := by
  ext1 v
  rw [conjugate_apply,conjugate_apply,twice,twice]

theorem multiplicative (A B : Operators) :
    conjugate (A.comp B) = (conjugate A).comp (conjugate B) := by
  ext1 v
  simp only [conjugate_apply,LinearMap.comp_apply,twice]

theorem linear (a : ℂ) (A B : Operators) :
    conjugate (a • A + B) = a • conjugate A + conjugate B := by
  ext1 v
  simp only [conjugate_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]

theorem unital : conjugate LinearMap.id = LinearMap.id := LinearMap.ext twice

theorem transports (v : sectionSpace) : conjugate (proj v) = proj (U v) := by
  ext1 w
  have h : inner ℂ (carrierFeature v) (carrierFeature (U w)) =
      inner ℂ (carrierFeature (U v)) (carrierFeature w) := by
    rw [← unitary v (U w),twice]
  rw [conjugate_apply,apply_proj,map_smul,apply_proj,h]
  unfold gram
  rw [unitary]

theorem marked : conjugate (site 0) = site 0 := by
  unfold site
  rw [transports,origin_fixed]

theorem escapes : ¬ Selected (conjugate (site ![1,0])) := by
  intro h
  obtain ⟨y,eq⟩ := selected_iff.mp h
  let v := U (kernelVector ![1,0])
  have nz : v ≠ 0 := by
    intro e
    apply kernel_ne ![1,0]
    exact (twice _).symm.trans ((congrArg U e).trans (map_zero U))
  unfold site at eq
  rw [transports] at eq
  have fixed : proj (kernelVector y) v = v := by rw [← eq]; exact fixes nz
  have hv : v = (2 : ℂ) • kernelVector 0 - kernelVector ![1,0] := by
    unfold v
    rw [action,origin_value,mul_one]
  exact CubicMirror.not_section y _ (hv.symm.trans (fixed.symm.trans (apply_proj _ _)))

theorem not_invariant : ¬ (∀ A : Operators, Selected A → Selected (conjugate A)) :=
  fun inv => escapes (inv _ (site_selected _))

#print axioms action
#print axioms origin_fixed
#print axioms twice
#print axioms unitary
#print axioms involution
#print axioms multiplicative
#print axioms linear
#print axioms unital
#print axioms transports
#print axioms marked
#print axioms escapes
#print axioms not_invariant
end Drk.FPL.CubicSymmetry
