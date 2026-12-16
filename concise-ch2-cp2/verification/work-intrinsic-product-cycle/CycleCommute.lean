import CycleForms

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.ClaudeModel.CycleForms
open Fld
variable {F : Type} [Fld F]

/-- Composing the two axial boosts isolates the first homogeneous
    coordinate. The first boost can carry an arbitrary scalar. -/
theorem boost_projection (t : F) (x : P3 F) :
    boost (𝟘,𝟙) (boost (𝟘,𝟙) (boost (𝟙,𝟘) (boost (t,𝟘) x))) = (x.1*t,𝟘,𝟘) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [boost,off] <;> fring

/-- Commutation forces a scalar action without any linearity assumption.
    The image of the first basis point determines all three coordinates. -/
theorem scalar_of_commute (J : P3 F → P3 F) (comm : ∀ v x, J (boost v x) = boost v (J x)) :
    ∃ c : F, ∀ x, J x = (c*x.1,c*x.2.1,c*x.2.2) := by
  have proj (t : F) (x : P3 F) : J (x.1*t,𝟘,𝟘) = ((J x).1*t,𝟘,𝟘) := by
    rw [← boost_projection,comm,comm,comm,comm,boost_projection]
  let c := (J (𝟙,𝟘,𝟘)).1
  have axis (t : F) : J (t,𝟘,𝟘) = (c*t,𝟘,𝟘) := by
    have h := proj t (𝟙,𝟘,𝟘)
    change J (𝟙*t,𝟘,𝟘) = (c*t,𝟘,𝟘) at h
    rw [one_mul] at h
    exact h
  have first (x : P3 F) : (J x).1 = c*x.1 := by
    have h := proj 𝟙 x
    have unity (a : F) : a*𝟙 = a := by fring
    rw [unity,unity] at h
    exact congrArg Prod.fst (h.symm.trans (axis x.1))
  have left (x : P3 F) : (boost (𝟙,𝟘) x).1 = x.2.1 := by
    dsimp only [boost,off]
    fring
  have right (x : P3 F) : (boost (𝟘,𝟙) x).1 = x.2.2 := by
    dsimp only [boost,off]
    fring
  refine ⟨c,?_⟩
  intro x
  have l := first (boost (𝟙,𝟘) x)
  have r := first (boost (𝟘,𝟙) x)
  rw [comm,left,left] at l
  rw [comm,right,right] at r
  exact Prod.ext (first x) (Prod.ext l r)

theorem commute_iff_scalar (J : P3 F → P3 F) :
    (∀ v x, J (boost v x) = boost v (J x)) ↔
      ∃ c : F, ∀ x, J x = (c*x.1,c*x.2.1,c*x.2.2) := by
  refine ⟨scalar_of_commute J,?_⟩
  rintro ⟨c,h⟩ v x
  rw [h,h]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [boost,off] <;> fring

#print axioms boost_projection
#print axioms scalar_of_commute
#print axioms commute_iff_scalar
end Concise.ClaudeModel.CycleForms
