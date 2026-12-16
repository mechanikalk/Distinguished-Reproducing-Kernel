import CycleModel

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.ClaudeModel.SixPhase
open Fld RingFast
open Concise.FieldModel

/-- In the twisted extension both coefficients remain explicit, while
    the whole field still lacks a square root of minus one. -/
theorem parameters :
    ∃ (D : Type) (_ : Fld D) (t j : D), (∀ c : D, c*c ≠ -𝟙) ∧
      t*t = two ∧ t† = t ∧ j† = -j ∧ j*j = -t := by
  obtain ⟨t,ht⟩ := Fld.pyth 𝟙 (𝟙 : Ground)
  change t*t = 𝟙*𝟙 + 𝟙*𝟙 at ht
  rw [mul1] at ht
  have ns : ∀ y : Ground, y*y ≠ -t := by
    intro y sq
    apply no_fourth y
    rw [sq,neg_mul,mul_neg,neg_neg]
    exact ht
  have gap : ∀ y : Ground, y*y ≠ t := by
    intro y sq
    apply no_fourth y
    rw [sq]
    exact ht
  letI := Twist.field fixed t ns
  refine ⟨Cplx Ground,Twist.field fixed t ns,Cplx.ofReal t,Cplx.i Ground,
    Twist.no_root fixed gap,?_,?_,?_,?_⟩
  · change Twist.times t (Cplx.ofReal t) (Cplx.ofReal t) =
      Cplx.plus (Cplx.ofReal 𝟙) (Cplx.ofReal 𝟙)
    apply Cplx.ext
    · refine Eq.trans ?_ ht
      dsimp only [Twist.times,Cplx.ofReal]
      fring
    dsimp only [Twist.times,Cplx.ofReal,Cplx.plus]
    fring
  · exact Cplx.ext rfl neg_zero
  · exact Cplx.ext neg_zero.symm rfl
  change Twist.times t (Cplx.i Ground) (Cplx.i Ground) = Cplx.opposite (Cplx.ofReal t)
  apply Cplx.ext <;> dsimp only [Twist.times,Cplx.i,Cplx.opposite,Cplx.ofReal] <;> fring

#print axioms parameters
end Concise.ClaudeModel.SixPhase
