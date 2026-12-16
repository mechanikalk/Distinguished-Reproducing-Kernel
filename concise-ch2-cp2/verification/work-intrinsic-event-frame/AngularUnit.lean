import AngularReadCases

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 14000000
set_option maxRecDepth 24000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {S : F → Prop} {L : (F → F) → F}

/-- Extract the linear coefficient of the first cubic. The second
    factor is arbitrary throughout the finite difference. -/
theorem linear_mixed (p : Sampled S L) (h : Angular L) (B v : F) :
    L (fun z => z†*cu (B+z*v)) = four*(three*(B*B*v)) := by
  apply mul_cancel six_ne
  calc
    _ = L (fun z => six*(z†*cu (B+z*v))) := (scale p six _).symm
    _ = L (fun z => cu (𝟙+z†*𝟙)*cu (B+z*v) +
        (-𝟙)*(cu (𝟙+z†*(-𝟙))*cu (B+z*v)) +
        (-two)*(cu (𝟘+z†*𝟙)*cu (B+z*v))) := by
      apply agree p
      intro z _
      have eq (t : F) : six*(z†*t) =
          cu (𝟙+z†*𝟙)*t + (-𝟙)*(cu (𝟙+z†*(-𝟙))*t) + (-two)*(cu (𝟘+z†*𝟙)*t) := by
        xring [cu,six,three,two]
      exact eq _
    _ = _ := by
      rw [plus p,plus p,scale p,scale p,h,h,h]
      xring [cu,six,nine,three,two]

/-- The even difference extracts the quadratic coefficient. -/
theorem quadratic_mixed (p : Sampled S L) (h : Angular L) (B v : F) :
    L (fun z => (z†*z†)*cu (B+z*v)) = four*(three*(B*(v*v))) := by
  apply mul_cancel six_ne
  calc
    _ = L (fun z => six*((z†*z†)*cu (B+z*v))) := (scale p six _).symm
    _ = L (fun z => cu (𝟙+z†*𝟙)*cu (B+z*v) +
        cu (𝟙+z†*(-𝟙))*cu (B+z*v) +
        (-two)*(cu (𝟙+z†*𝟘)*cu (B+z*v))) := by
      apply agree p
      intro z _
      have eq (t : F) : six*((z†*z†)*t) =
          cu (𝟙+z†*𝟙)*t + cu (𝟙+z†*(-𝟙))*t + (-two)*(cu (𝟙+z†*𝟘)*t) := by
        xring [cu,six,three,two]
      exact eq _
    _ = _ := by
      rw [plus p,plus p,scale p,h,h,h]
      xring [cu,six,nine,three,two]

theorem norm_moment (p : Sampled S L) (h : Angular L) :
    L (fun z => z†*z) = four := by
  apply mul_cancel six_ne
  calc
    _ = L (fun z => six*(z†*z)) := (scale p six _).symm
    _ = L (fun z => z†*cu (𝟙+z*𝟙) + (-𝟙)*(z†*cu (𝟙+z*(-𝟙))) +
        (-two)*(z†*cu (𝟘+z*𝟙))) := by
      apply agree p
      intro z _
      xring [cu,six,three,two]
    _ = _ := by
      rw [plus p,plus p,scale p,scale p,linear_mixed p h,linear_mixed p h,linear_mixed p h]
      xring [six,two]

theorem norm_square_moment (p : Sampled S L) (h : Angular L) :
    L (fun z => (z†*z†)*(z*z)) = four := by
  apply mul_cancel six_ne
  calc
    _ = L (fun z => six*((z†*z†)*(z*z))) := (scale p six _).symm
    _ = L (fun z => (z†*z†)*cu (𝟙+z*𝟙) + (z†*z†)*cu (𝟙+z*(-𝟙)) +
        (-two)*((z†*z†)*cu (𝟙+z*𝟘))) := by
      apply agree p
      intro z _
      xring [cu,six,three,two]
    _ = _ := by
      rw [plus p,plus p,scale p,quadratic_mixed p h,quadratic_mixed p h,quadratic_mixed p h]
      xring [six,two]

/-- The square of the deviation from unit norm averages to zero.
    No sample is assumed to have unit norm. Inferring pointwise zero
    from this equality requires an additional property of the average. -/
theorem unit_error (p : Sampled S L) (h : Angular L) :
    L (fun z => (z*z† + -𝟙) * (z*z† + -𝟙)†) = 𝟘 := by
  calc
    _ = L (fun z => (z†*z†)*(z*z) + (-two)*(z†*z) + 𝟙) := by
      apply agree p
      intro z _
      xring [two]
    _ = _ := by
      have con := (moments p h).1
      rw [plus p,plus p,scale p,norm_moment p h,norm_square_moment p h,con]
      xring [two]

#print axioms linear_mixed
#print axioms quadratic_mixed
#print axioms norm_moment
#print axioms norm_square_moment
#print axioms unit_error
end Concise.FieldModel.AngularRead
