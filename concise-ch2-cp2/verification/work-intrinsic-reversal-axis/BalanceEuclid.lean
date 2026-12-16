import RayModels

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionPower
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast

/-- In the countable complex model the inverse diagonal has a square
    root which is itself a represented norm. The ordered line supplies
    the sign of the root, including the diagonal at the origin. -/
theorem euclid_normal (x : Pt Euclid.Complex) :
    ∃ p y : Euclid.Complex, y*y† = p ∧ cu (𝟙+h x x)*(p*p)=𝟙 := by
  obtain ⟨z,hz⟩ := PhaseGrowth.norm_witness x
  obtain ⟨w,hw⟩ := Fld.pyth (𝟙 : Euclid.Complex) z
  change w*w† = (𝟙 : Euclid.Complex)*𝟙† + z*z† at hw
  rw [cj1,mul1,hz] at hw
  have nw : w ≠ 𝟘 := by
    intro zero
    exact PhaseGrowth.read_diag_positive x (by rw [←hw,zero,zero_mul])
  let u := cu (Fld.inv w)
  have hu : cu (𝟙+h x x)*(u*u†) = 𝟙 := by
    calc
      _ = cu ((w*Fld.inv w)*(w*Fld.inv w)†) := by
        rw [←hw]
        unfold u
        xring [cu]
      _ = 𝟙 := by rw [mulI nw,cj1,mul1,cu,mul1,mul1]
  obtain ⟨t,ht⟩ := Cplx.norm_as_square Euclid.stable u
  have fourth : ∃ y : Euclid.Line, (y*y)*(y*y) = Cplx.norm u := by
    rcases Euclid.total t with ⟨y,p⟩|⟨y,p⟩
    · exact ⟨y,by rw [p,ht]⟩
    exact ⟨y,by rw [p,neg_mul,mul_neg,neg_neg,ht]⟩
  obtain ⟨y,hfour⟩ := fourth
  refine ⟨Cplx.ofReal (y*y),Cplx.ofReal y,?_,?_⟩
  · change Cplx.times (Cplx.ofReal y) (Cplx.bar (Cplx.ofReal y)) = _
    rw [Cplx.norm_eq]
    apply congrArg Cplx.ofReal
    dsimp only [Cplx.norm,Cplx.ofReal]
    rw [mul_zero,add0]
  have sq : Cplx.times (Cplx.ofReal (y*y)) (Cplx.ofReal (y*y)) =
      Cplx.times u (Cplx.bar u) := by
    rw [Cplx.norm_eq,←hfour]
    apply Cplx.ext <;> dsimp only [Cplx.times,Cplx.ofReal] <;> xring
  exact (congrArg (fun b : Euclid.Complex => cu (𝟙+h x x)*b) sq).trans hu

#print axioms euclid_normal
end Concise.FieldModel.SectionPower
