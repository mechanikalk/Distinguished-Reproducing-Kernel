import CubicRay

/-!
A primitive orthogonal projector missing from the compact cubic point family.
The ambient operator space and pairing here are those already constructed
from the literal compact kernel. The excluded family includes every ray of
the form c(a+b z₀+d z₁)³, including a=0 (the directions at infinity).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CubicPoint

open CompactCubicSections CompactCubicKernelLift CompactCubicEvaluationAdjoint
open CompactCubicCoherentSymbols KernelJetCarrier
open scoped InnerProductSpace

/-- The polynomial 1+z₀ already lies in the generated cubic carrier. -/
def v : sectionSpace := coordinateEquiv ![1,1,0,0,0,0,0,0,0,0]

theorem value (z : Vec) : (v : Vec → ℂ) z = 1 + z 0 := by
  norm_num [v,coordinateEquiv_apply,synthesis_apply,Fin.sum_univ_succ,
    monomial,firstDegree,secondDegree]

theorem overlap_origin : inner ℂ (carrierFeature (kernelVector 0)) (carrierFeature v) = 1 := by
  rw [carrier_kernel]
  exact (evaluation_section 0 v).trans (by simp [value])

theorem v_ne : v ≠ 0 := by
  intro eq
  have h := overlap_origin
  rw [eq,map_zero,inner_zero_right] at h
  exact zero_ne_one h

def Pure (f : sectionSpace) : Prop :=
  ∃ c a b d : ℂ, ∀ z : Vec, (f : Vec → ℂ) z = c * (a + b * z 0 + d * z 1)^3

/-- On the first axis the values at 0, −1 and 1 are 1, 0 and 2.
For a pure cube the first two force the third to be 8. -/
theorem not_pure : ¬ Pure v := by
  rintro ⟨c,a,b,d,h⟩
  have p := h ![0,0]
  have q := h ![-1,0]
  have r := h ![1,0]
  norm_num [value] at p q r
  have hc : c ≠ 0 := by
    intro eq
    rw [eq,zero_mul] at p
    exact one_ne_zero p
  have e : a + -b = 0 := q.resolve_left hc
  have ab : a = b := sub_eq_zero.mp e
  rw [← ab] at r
  have t : (2 : ℂ) = 8 := by
    calc
      2 = c * (a + a)^3 := r
      _ = 8 * (c * a^3) := by ring
      _ = 8 := by rw [← p,mul_one]
  norm_num at t

theorem not_kernel (x : Vec) (c : ℂ) : v ≠ c • kernelVector x := by
  intro eq
  apply not_pure
  refine ⟨c,1,star (x 0),star (x 1),?_⟩
  intro z
  rw [eq]
  change c * kernel true 3 z x = _
  simp only [kernel,if_true,overlap,Fin.sum_univ_two]
  ring

def P : Operators := CubicRay.proj v

theorem origin_survives : P (kernelVector 0) ≠ 0 := by
  have h : inner ℂ (carrierFeature v) (carrierFeature (kernelVector 0)) = 1 := by
    rw [← inner_conj_symm,overlap_origin,map_one]
  rw [P,ne_eq,CubicRay.vanishes v_ne,h]
  exact one_ne_zero

/-- Every nonzero vector on the range ray fails the pure cube test. -/
theorem range_not_pure (u : sectionSpace) (ne : u ≠ 0) (fixed : P u = u) : ¬ Pure u := by
  let m := (CubicRay.gram v)⁻¹ * inner ℂ (carrierFeature v) (carrierFeature u)
  have eq : u = m • v := fixed.symm.trans (CubicRay.apply_proj v u)
  have nz : m ≠ 0 := by
    intro zero
    exact ne (eq.trans (by rw [zero,zero_smul]))
  rintro ⟨c,a,b,d,h⟩
  apply not_pure
  refine ⟨m⁻¹ * c,a,b,d,?_⟩
  intro z
  have hz := h z
  rw [eq] at hz
  change m * (v : Vec → ℂ) z = _ at hz
  rw [mul_assoc,← hz,← mul_assoc,inv_mul_cancel₀ nz,one_mul]

theorem obstruction :
    CubicRay.Atom P ∧ P (kernelVector 0) ≠ 0 ∧
    ∀ u : sectionSpace, u ≠ 0 → P u = u → ¬ Pure u :=
  ⟨CubicRay.atom v_ne,origin_survives,range_not_pure⟩

#print axioms value
#print axioms overlap_origin
#print axioms v_ne
#print axioms not_pure
#print axioms not_kernel
#print axioms origin_survives
#print axioms range_not_pure
#print axioms obstruction
end Drk.FPL.CubicPoint
