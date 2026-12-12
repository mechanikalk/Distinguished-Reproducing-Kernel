import NativeConstructiveBridge

/-! Exact incidence matching and repetition in the two low dimensions.
The line misses the prescribed incidence at slope one in each example. -/
set_option genInjectivity false
set_option maxHeartbeats 1500000
namespace Concise.NativeDimensionOmissions
open NativeSelection (Vec zeroVec generator overlap overlap_scale overlap_smul_left)
open NativeCompletedScalarAlgebra (Scalar star zero_ne_one)
open NativeRelationSelection (Relation returned orthogonal)
open NativeIncidence (line line_overlap)
open NativeJointDimension (e twist e_unit twist_action)
open NativeCauchyScalars (imag)
open NativeCompletedPhaseCoverage (imag_square imag_skew)

theorem one :
    ∃ (u v : Vec 1) (P : Relation 1),
      (∀ x y, returned u v P x y ↔ orthogonal x y) ∧
      (∀ x y, returned u v (returned u v P) x y ↔ returned u v P x y) ∧
      ¬ orthogonal (line u v 1) u := by
  have hs := imag_square
  have hi (x y : Vec 1) : overlap (generator e twist x) (generator e twist y)=overlap x y := by
    rw [twist_action,twist_action,overlap_scale,show star imag= -imag from imag_skew]
    grind only
  have hm (x y : Vec 1) : returned e twist orthogonal x y ↔ orthogonal x y := by
    unfold returned orthogonal
    rw [hi]
  refine ⟨e,twist,orthogonal,hm,fun x y => hm (generator e twist x) (generator e twist y),?_⟩
  unfold orthogonal
  rw [line_overlap,hi,twist_action,overlap_smul_left,e_unit]
  intro h
  exact zero_ne_one (by grind only)

theorem zero :
    ∃ (u v : Vec 0) (P : Relation 0),
      (∀ x y, returned u v P x y ↔ orthogonal x y) ∧
      (∀ x y, returned u v (returned u v P) x y ↔ returned u v P x y) ∧
      ¬ orthogonal (line u v 1) u := by
  refine ⟨zeroVec 0,zeroVec 0,orthogonal,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,?_⟩
  change ¬ (1+(0 : Scalar)=0)
  intro h
  exact zero_ne_one (by grind only)

end Concise.NativeDimensionOmissions
