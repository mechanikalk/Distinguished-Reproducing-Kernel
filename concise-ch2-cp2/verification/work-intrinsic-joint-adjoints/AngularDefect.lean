import AngularSpread

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {S : F → Prop} {L : (F → F) → F} {x : F}

/-- One exact diagonal forces the mean squared difference of fourth
    powers to vanish. The reference need not itself be sampled. -/
theorem projection_defect (p : Sampled S L) (u : ∀ z, S z → z*z† = 𝟙)
    (ux : x*x† = 𝟙)
    (diag : L (fun z => projectionSquare x z * projectionSquare z x) =
      projectionSquare x x * L (fun z => projectionSquare x z)) :
    L (fun z => ((z*z)*(z*z) + -((x*x)*(x*x))) *
      ((z*z)*(z*z) + -((x*x)*(x*x)))†) = 𝟘 := by
  let f := fun t : F => (t*t)*(t*t)
  have norm (z : F) (uz : z*z† = 𝟙) : f z*(f z)† = 𝟙 := by
    calc
      _ = ((z*z†)*(z*z†))*((z*z†)*(z*z†)) := by dsimp only [f]; xring
      _ = _ := by rw [uz,mul1,mul1]
  have step (z : F) (sz : S z) :
      projectionSquare x z * projectionSquare z x +
        (f z + -(f x))*(f z + -(f x))† = projectionSquare x x * projectionSquare x z := by
    have e : (f z + -(f x))*(f z + -(f x))† =
        two + -((f x)† * f z + f x * (f z)†) := by
      calc
        _ = f z*(f z)† + f x*(f x)† + -((f x)† * f z + f x * (f z)†) := by xring
        _ = _ := by rw [norm z (u z sz),norm x ux]; rfl
    rw [e,←addA,projection_error ux (u z sz),projection_diag ux]
    rw [addA,addN,add0]
  have eq := agree p (fun z => projectionSquare x z * projectionSquare z x +
      (f z + -(f x))*(f z + -(f x))†)
    (fun z => projectionSquare x x * projectionSquare x z) step
  rw [plus p,scale p,diag] at eq
  exact add_cancel (eq.trans (add0 _).symm)

#print axioms projection_defect
end Concise.FieldModel.AngularRead
