import NativeRelationSolution

/-! Recognize the lines through the origin and the origin itself from incidence. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeIncidencePlane
open NativeSelection NativeCompletedScalarAlgebra NativeRelationSelection
variable {X : Type}

def Radial (P : X → X → Prop) (x y : X) : Prop :=
  x=y ∨ ¬ ∃ z, P x z ∧ P y z

def Origin (P : X → X → Prop) (x : X) : Prop := ∀ y, ¬ P x y

theorem common_of_det (x y : Vec 2) (h : x 0*y 1≠x 1*y 0) :
    ∃ z, orthogonal x z ∧ orthogonal y z := by
  let d := x 0*y 1-x 1*y 0
  have hd : d≠0 := by unfold d; grind only
  have hc : d*d⁻¹=1 := NativeCauchyScalarInverse.mul_inverse_cancel _ hd
  let a := (x 1-y 1)*d⁻¹
  let b := (y 0-x 0)*d⁻¹
  refine ⟨vec (star a) (star b),?_⟩
  unfold orthogonal
  rw [overlap_two,overlap_two]
  change 1+(x 0*star (star a)+x 1*star (star b))=0 ∧
      1+(y 0*star (star a)+y 1*star (star b))=0
  rw [star_involutive,star_involutive]
  unfold a b
  unfold d at hc ⊢
  constructor <;> grind only

theorem radial_iff (x y : Vec 2) : Radial orthogonal x y ↔ x 0*y 1=x 1*y 0 := by
  constructor
  · rintro (rfl|h)
    · grind only
    · apply Classical.byContradiction
      exact fun hne => h (common_of_det x y hne)
  · intro he
    by_cases hxy : x=y
    · exact Or.inl hxy
    · right
      rintro ⟨z,hx,hy⟩
      apply hxy
      unfold orthogonal at hx hy
      rw [overlap_two] at hx hy
      apply vec_ext <;> grind only

theorem origin_iff (x : Vec 2) : Origin orthogonal x ↔ x=vec 0 0 := by
  constructor
  · intro h
    have hd (y : Vec 2) := (radial_iff x y).mp (.inr (fun ⟨z,hz,_⟩ => h z hz))
    have h₀ : x 0*1=x 1*0 := hd (vec 0 1)
    have h₁ : x 0*0=x 1*1 := hd (vec 1 0)
    exact vec_ext _ _ (show x 0=0 by grind only) (show x 1=0 by grind only)
  · rintro rfl y h
    unfold orthogonal at h
    rw [overlap_two] at h
    change 1+(0*star (y 0)+0*star (y 1))=0 at h
    exact zero_ne_one (by grind only)

end Concise.NativeIncidencePlane
