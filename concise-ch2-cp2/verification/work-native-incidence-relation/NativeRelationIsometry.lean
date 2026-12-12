import NativeIncidenceSolution

/-! A nonzero overlap is determined by the unique scalar rescaling
at which the compact translate vanishes. Testing both directions also
detects zero overlaps. -/
noncomputable section
set_option genInjectivity false
namespace Concise.NativeRelationSelection
open NativeSelection NativeCompletedScalarAlgebra

theorem affine_zeros_determine (a b : Scalar)
    (h : ∀ t : Scalar, 1+t*a=0 ↔ 1+t*b=0) : a=b := by
  have recover (p q : Scalar) (hp : p≠0)
      (hz : ∀ t : Scalar, 1+t*p=0 → 1+t*q=0) : p=q := by
    have hi : p⁻¹*p=1 := NativeCauchyScalarInverse.inverse_mul_cancel _ hp
    have he := hz (-p⁻¹) (by grind only)
    grind only
  by_cases ha : a=0
  · by_cases hb : b=0
    · exact ha.trans hb.symm
    · exact (recover b a hb (fun t => (h t).mpr)).symm
  · exact recover a b ha (fun t => (h t).mp)

theorem isometry_of_zeros {m : Nat} (u v : Vec m)
    (h : ∀ x y, 1+overlap (generator u v x) (generator u v y)=0 ↔ 1+overlap x y=0)
    (x y : Vec m) :
    overlap (generator u v x) (generator u v y)=overlap x y := by
  apply affine_zeros_determine
  intro t
  have he := h (smul t x) y
  rw [generator_smul,overlap_smul_left,overlap_smul_left] at he
  exact he

end Concise.NativeRelationSelection
