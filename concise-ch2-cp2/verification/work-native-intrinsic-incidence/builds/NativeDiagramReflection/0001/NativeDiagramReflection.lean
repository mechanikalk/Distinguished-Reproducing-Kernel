import NativeDiagramParallel

/-! An auxiliary transversal completes a parallelogram. The parallel
through its second vertex meets the original radial at the opposite
point, so the incidence test there identifies unit norm. -/
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeIncidenceDiagram
open NativeSelection NativeCompletedScalarAlgebra
open NativeIncidencePlane (Radial radial_iff)
open NativeRelationSelection (orthogonal)
open NativeReturnObservations (overlap_star)

private theorem independent_axis (x : Vec 2) (hx : x≠zeroVec 2) :
    ∃ z : Vec 2, x 0*z 1≠x 1*z 0 := by
  by_cases h : x 0=0
  · refine ⟨vec 1 0,?_⟩
    change x 0*0≠x 1*1
    exact fun he => hx (vec_ext _ _ h (show x 1=0 by grind only))
  · refine ⟨vec 0 1,?_⟩
    change x 0*1≠x 1*0
    grind only

private theorem independent_nonzero (x z : Vec 2) (h : x 0*z 1≠x 1*z 0) :
    x≠zeroVec 2 ∧ z≠zeroVec 2 := by
  constructor
  · rintro rfl
    unfold zeroVec at h
    grind only
  · rintro rfl
    unfold zeroVec at h
    grind only

private theorem determine (x z p q : Vec 2) (h : x 0*z 1≠x 1*z 0)
    (hx : p 0*x 1-p 1*x 0=q 0*x 1-q 1*x 0)
    (hz : p 0*z 1-p 1*z 0=q 0*z 1-q 1*z 0) : p=q := by
  have hn : x 0*z 1-x 1*z 0≠0 := by grind only
  have he (i : Fin 2) (hi : i=0 ∨ i=1) : p i=q i := by
    have hh : (x 0*z 1-x 1*z 0)*(p i-q i)=0 := by
      rcases hi with rfl|rfl <;> grind only
    have hs := ((mul_eq_zero_iff _ _).mp hh).resolve_left hn
    grind only
  exact vec_ext p q (he 0 (.inl rfl)) (he 1 (.inr rfl))

theorem reflect_iff (x y : Vec 2) :
    Reflect orthogonal x y ↔ x≠zeroVec 2 ∧ y=smul (-1) x := by
  constructor
  · rintro ⟨hr,z,w,hn,hz,hx,hw⟩
    rw [radial_iff] at hn hr
    obtain ⟨h₁,h₂⟩ := independent_nonzero x z hn
    rw [parallel_iff _ _ _ h₂] at hz
    rw [parallel_iff _ _ _ h₁] at hx
    have he : x 0*w 1≠x 1*w 0 := by grind only
    rw [parallel_iff _ _ _ (independent_nonzero _ _ he).2] at hw
    refine ⟨h₁,determine x w _ _ he ?_ ?_⟩ <;> unfold smul <;> grind only
  · rintro ⟨hx,rfl⟩
    obtain ⟨z,hn⟩ := independent_axis x hx
    let w : Vec 2 := fun i => x i+z i
    have hw : x 0*w 1≠x 1*w 0 := by unfold w; grind only
    refine ⟨(radial_iff _ _).mpr ?_,z,w,fun h => hn ((radial_iff _ _).mp h),
      (parallel_iff _ _ _ (independent_nonzero _ _ hn).2).mpr ?_,
      (parallel_iff _ _ _ hx).mpr ?_,
      (parallel_iff _ _ _ (independent_nonzero _ _ hw).2).mpr ?_⟩
    all_goals simp only [w,smul] <;> grind only

private theorem unit_nonzero (x : Vec 2) (h : overlap x x=1) : x≠zeroVec 2 := by
  rintro rfl
  exact zero_ne_one ((overlap_zero _).symm.trans h)

theorem unit_iff (x : Vec 2) : UnitPoint orthogonal x ↔ overlap x x=1 := by
  have hp : orthogonal x (smul (-1) x) ↔ overlap x x=1 := by
    unfold orthogonal
    rw [← overlap_star,overlap_smul_left,star_mul,star_neg,star_one,overlap_star]
    grind only
  constructor
  · rintro ⟨y,hr,ho⟩
    rw [((reflect_iff _ _).mp hr).2] at ho
    exact hp.mp ho
  · intro h
    exact ⟨_,(reflect_iff _ _).mpr ⟨unit_nonzero x h,rfl⟩,hp.mpr h⟩

theorem frame_iff (e f : Vec 2) : Frame orthogonal e f ↔
    overlap e e=1 ∧ overlap f f=1 ∧ overlap e f=0 := by
  rw [Frame,unit_iff,unit_iff]
  exact ⟨fun h => ⟨h.1,h.2.1,(normal_iff _ _ (unit_nonzero e h.1)).mp h.2.2⟩,
    fun h => ⟨h.1,h.2.1,(normal_iff _ _ (unit_nonzero e h.1)).mpr h.2.2⟩⟩

#print axioms reflect_iff
#print axioms unit_iff
#print axioms frame_iff
end Concise.NativeIncidenceDiagram
