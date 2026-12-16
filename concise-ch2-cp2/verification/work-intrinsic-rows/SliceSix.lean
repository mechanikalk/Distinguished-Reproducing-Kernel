import SliceNodes

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F]

/-- Extract the six-direction angular functional from the very same
    chart sum. The cancellation condition for cubic reproduction is not
    needed to identify its weights. -/
theorem slice_six {z r s : F} (unit : z*z† = 𝟙)
    (mass : r*r† + (s*s† + s*s†) = two) (f : F → F) :
    slice (SixPhase.average z r s) f = avg z r s f := by
  let g := fun v : P3 F =>
    v.1*v.1*v.2.1 * (v.1*v.1*v.2.1)† * f (Fld.inv v.1 * v.2.1)
  refine Eq.trans (b:=two*six * sixLr z r s (Fld.inv two) (Fld.inv six) g) ?_ ?_
  · unfold slice SixPhase.average Design.transport
    exact congrArg (fun t => two*six*t) (SixPhase.nodes unit _ _ _ g (slice_pull f))
  obtain ⟨e,zero02,zero12,read⟩ := slice_strata f
  have p : sixS01 z r s g = avg z r s f :=
    support unit (fun x => fpt (𝟙,x,𝟘)) g (fun v => f v.2.1) (fun x hx => read x 𝟘 hx)
  have q : sixS02 z r s g = 𝟘 := by
    refine Eq.trans (b:=avg z r s (fun _ => 𝟘)) ?_ ?_
    · exact avg_eq z r s (f:=fun y => g (𝟙,𝟘,y)) zero02
    rw [avg_const mass,mul_zero]
  have t : sixS12 z r s g = 𝟘 := by
    refine Eq.trans (b:=avg z r s (fun _ => 𝟘)) ?_ ?_
    · exact avg_eq z r s (f:=fun y => g (𝟘,𝟙,y)) zero12
    rw [avg_const mass,mul_zero]
  have u : sixS012 z r s g = four*avg z r s f := by
    refine Eq.trans (b:=sixS012 z r s (fun v => f v.2.1)) ?_ ?_
    · unfold sixS012
      apply support unit
      intro x hx
      apply support unit
      exact fun y _ => read x y hx
    change avg z r s (fun x => avg z r s (fun _ => f x)) = _
    refine Eq.trans (b:=avg z r s (fun x => four*f x)) ?_ (avg_left z r s four f)
    exact avg_eq z r s (fun x => avg_const mass z (f x))
  apply slice_factor
  unfold sixM6 fad fsc
  dsimp only
  change E1 g = 𝟘 at e
  rw [e,p,q,t,u,add0,add0,add0,zero_add]

#print axioms slice_six
end Concise.FieldModel.AngularRead
