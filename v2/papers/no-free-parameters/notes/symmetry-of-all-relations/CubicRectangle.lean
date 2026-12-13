import Drk.Papers.NoFreeParameters.CompactCubicCoherentSymbols

/-!
A rectangle in the chart of all rays meeting the origin ray.
The four sections belong to the actual ten-dimensional complex cubic
carrier. In its orthonormal coordinates they have real entries.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CubicRectangle

open CompactCubicSections CompactCubicKernelLift CompactCubicEvaluationAdjoint
open CompactCubicQuotientMetric
open scoped InnerProductSpace

def dot (f g : sectionSpace) : ℂ := inner ℂ (carrierFeature f) (carrierFeature g)

def axis (i : Fin 10) : EuclideanSpace ℂ (Fin 10) := EuclideanSpace.single i 1

theorem origin_feature : carrierFeature (kernelVector 0) = axis 0 := by
  rw [carrier_kernel]
  ext i
  change kernelCoefficients (0 : Vec) i / (Real.sqrt (weights i).re : ℂ) =
    (EuclideanSpace.single (0 : Fin 10) (1 : ℂ)) i
  fin_cases i <;>
    norm_num [kernelCoefficients,monomial,firstDegree,secondDegree,weights,PiLp.single_apply]

private theorem ortho (i j : Fin 10) :
    inner ℂ (axis i) (axis j) = if i = j then 1 else 0 := by
  simp [axis,EuclideanSpace.inner_single_left]

def x : sectionSpace := carrierFeature.symm (axis 0 + axis 1)
def y : sectionSpace := carrierFeature.symm (axis 0 + axis 1 + axis 2)
def z : sectionSpace := carrierFeature.symm (axis 0 - axis 1)
def w : sectionSpace := carrierFeature.symm (axis 0 - axis 1 + axis 3)

theorem at_origin :
    dot (kernelVector 0) x = 1 ∧ dot (kernelVector 0) y = 1 ∧
    dot (kernelVector 0) z = 1 ∧ dot (kernelVector 0) w = 1 := by
  simp only [LinearEquiv.apply_symm_apply,dot,origin_feature,x,y,z,w,inner_add_right,inner_sub_right,ortho]
  simp +decide

theorem rows_distinct (c : ℂ) : y ≠ c • x := by
  intro eq
  have h := congrArg (fun t : sectionSpace => inner ℂ (axis 2) (carrierFeature t)) eq
  simp only [LinearEquiv.apply_symm_apply,map_smul,x,y,inner_add_right,inner_smul_right,ortho] at h
  simp +decide at h

theorem columns_distinct (c : ℂ) : w ≠ c • z := by
  intro eq
  have h := congrArg (fun t : sectionSpace => inner ℂ (axis 3) (carrierFeature t)) eq
  simp only [LinearEquiv.apply_symm_apply,map_smul,z,w,inner_add_right,inner_sub_right,inner_smul_right,ortho] at h
  simp +decide at h

theorem cross :
    dot x z = 0 ∧ dot x w = 0 ∧ dot y z = 0 ∧ dot y w = 0 := by
  simp only [LinearEquiv.apply_symm_apply,dot,x,y,z,w,inner_add_left,inner_add_right,inner_sub_right,ortho]
  simp +decide

theorem rectangle :
    ∃ x y z w : sectionSpace,
    dot (kernelVector 0) x = 1 ∧ dot (kernelVector 0) y = 1 ∧
    dot (kernelVector 0) z = 1 ∧ dot (kernelVector 0) w = 1 ∧
    (∀ c : ℂ, y ≠ c • x) ∧ (∀ c : ℂ, w ≠ c • z) ∧
    dot x z = 0 ∧ dot x w = 0 ∧ dot y z = 0 ∧ dot y w = 0 :=
  ⟨x,y,z,w,at_origin.1,at_origin.2.1,at_origin.2.2.1,at_origin.2.2.2,
   rows_distinct,columns_distinct,cross⟩

#print axioms origin_feature
#print axioms at_origin
#print axioms rows_distinct
#print axioms columns_distinct
#print axioms cross
#print axioms rectangle
end Drk.FPL.CubicRectangle
