import NativeRelationDimension

/-! Independence tests for relation selection. Matching and repetition alone
permit the empty incidence relation in dimension zero. A varying relation in
dimension one passes the marked test and repeats. The first two tests alone
force dimension two while leaving the anchor length undetermined. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeRelationSelection
open NativeSelection NativeCompletedScalarAlgebra
open NativeIncidence (line)
open NativeJointDimension (e twist e_unit twist_action)
open NativeCauchyScalars (imag)
open NativeCompletedPhaseCoverage (imag_square imag_skew)
open NativeReturnObservations (probe pull power_zero repeat_control)

theorem without_mark :
    ∃ (u v : Vec 0) (P : Relation 0),
      (∀ x y, returned u v P x y ↔ orthogonal x y) ∧
      (∀ x y, returned u v (returned u v P) x y ↔ returned u v P x y) ∧
      ¬ returned u v P (line u v 1) u := by
  refine ⟨zeroVec 0,zeroVec 0,orthogonal,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,?_⟩
  change ¬ (1+(0 : Scalar)=0)
  intro h
  exact zero_ne_one (by grind only)

theorem without_matching :
    ∃ (u v : Vec 1) (P : Relation 1),
      returned u v P (line u v 1) u ∧ ¬ returned u v P (zeroVec 1) u ∧
      (∀ x y, returned u v (returned u v P) x y ↔ returned u v P x y) ∧
      ¬ (∀ x y, returned u v P x y ↔ orthogonal x y) := by
  let P : Relation 1 := fun x y => overlap x y≠0
  have hi (x y : Vec 1) : overlap (generator e twist x) (generator e twist y)=overlap x y := by
    rw [twist_action,twist_action,overlap_scale,show star imag= -imag from imag_skew]
    have hs := imag_square
    grind only
  have hp (x y : Vec 1) : returned e twist P x y ↔ overlap x y≠0 := by
    change overlap (generator e twist x) (generator e twist y)≠0 ↔ _
    rw [hi]
  have hm : returned e twist P (line e twist 1) e := by
    apply (hp _ _).mpr
    rw [NativeIncidence.line_overlap,hi,twist_action,overlap_smul_left,e_unit]
    have hs := imag_square
    have hn := NativeCauchyScalars.two_ne_zero
    intro h
    grind only
  refine ⟨e,twist,P,hm,fun h => (hp _ _).mp h (overlap_zero e),?_,?_⟩
  · intro x y
    exact hp (generator e twist x) (generator e twist y)
  · intro h
    have he : 1=2 := dimension (u:=e) (v:=twist) (P:=P) ⟨h,hm⟩
    contradiction

theorem without_repetition :
    ∃ (u v : Vec 2) (P : Relation 2), First u v P ∧ overlap u u≠1 := by
  obtain ⟨u,v,k,hk,hs,hn,_⟩ := repeat_control
  let P : Relation 2 := fun x y => k (probe x) (probe y)=0
  have h (x y : Vec 2) : returned u v P x y ↔ orthogonal x y := by
    change pull u v k (probe x) (probe y)=0 ↔ _
    rw [hk]
    exact power_zero (1+overlap x y) 2
  rw [hk] at hs
  exact ⟨u,v,P,⟨h,(h _ _).mpr ((orthogonal_line _ _).mpr hs)⟩,hn⟩

end Concise.NativeRelationSelection
