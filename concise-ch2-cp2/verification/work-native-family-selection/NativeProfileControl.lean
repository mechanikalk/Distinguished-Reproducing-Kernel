import NativeReturnLoop

/-! In dimension one an alternative compact profile can be invariant,
normalized at the origin and correct on both return samples. Matching
the returned kernel to the specified profile excludes this example. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1500000
namespace Concise.NativeReturnObservations
open NativeSelection NativeCompletedScalarAlgebra
open NativeJointDimension (e twist e_unit twist_action)
open NativeCauchyScalars (imag)
open NativeCompletedPhaseCoverage (imag_square imag_skew)

def alternative : ChartKernel true 1 := fun x y =>
  let z := overlap x.val y.val
  1+(z+z^3)*(2 : Scalar)⁻¹

theorem alternative_fixed : pull e twist alternative=alternative := by
  funext x y
  have h : overlap (generator e twist x.val) (generator e twist y.val)=overlap x.val y.val := by
    rw [twist_action,twist_action,overlap_scale,show star imag= -imag from imag_skew]
    have hi := imag_square
    grind only
  simp only [pull,alternative,probe,h]

theorem alternative_samples : samples e twist alternative := by
  have hi := imag_square
  have hh := NativeCauchyScalars.half_doubles
  simp only [samples,alternative,probe,twist_action,overlap_smul_left,e_unit]
  constructor <;> grind only

theorem alternative_center (x : ChartPoint true 1) : alternative (probe (zeroVec 1)) x=1 := by
  simp only [alternative,probe,overlap_zero]
  grind only

theorem alternative_nonzero : alternative≠(fun _ _ => 0) := by
  intro h
  exact zero_ne_one ((congrFun (congrFun h (probe (zeroVec 1))) (probe e)).symm.trans
    (alternative_center (probe e)))

theorem profile_control :
    ∃ (u v : Vec 1) (k : ChartKernel true 1), pull u v k=k ∧ samples u v k ∧
      (∀ x, k (probe (zeroVec 1)) x=1) ∧ k≠canonical true 1 := by
  refine ⟨e,twist,alternative,alternative_fixed,alternative_samples,alternative_center,?_⟩
  intro hk
  have h : Loop e twist alternative := by
    unfold Loop
    rw [alternative_fixed]
    exact ⟨hk,alternative_fixed,alternative_samples⟩
  have he := (dimension_iff 1).mp ⟨e,twist,alternative,h⟩
  contradiction

end Concise.NativeReturnObservations
