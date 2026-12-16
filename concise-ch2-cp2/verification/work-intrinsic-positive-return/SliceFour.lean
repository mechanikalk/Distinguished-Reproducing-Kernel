import SliceNodes

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F]

/-- Reading the identical ratio with the identical weight on the
    quarter-turn design gives a unit coefficient at each of its four
    phases. This holds for every function on the scalar line. -/
theorem slice_four {i : F} (hi : i*i = -𝟙) (hc : i† = -i) (f : F → F) :
    slice (Design.average i) f = f 𝟙 + f (-𝟙) + f i + f (-i) := by
  let g := fun v : P3 F =>
    v.1*v.1*v.2.1 * (v.1*v.1*v.2.1)† * f (Fld.inv v.1 * v.2.1)
  refine Eq.trans (b:=two*six * Lr i (Fld.inv two) (Fld.inv six) g) ?_ ?_
  · unfold slice Design.average Design.transport
    exact congrArg (fun t => two*six*t) (Design.nodes hi hc _ _ _ g (slice_pull f))
  obtain ⟨e,zero02,zero12,read⟩ := slice_strata f
  have p : S01 i g = f 𝟙 + f (-𝟙) + f i + f (-i) := by
    refine Eq.trans (b:=S01 i (fun v => f v.2.1)) ?_ ?_
    · exact Design.phase_congr hi hc (fun x => fpt (𝟙,x,𝟘)) g (fun v => f v.2.1)
        (fun x hx => read x 𝟘 hx)
    unfold S01 ph4 fad fpt
    dsimp only
    xring
  have q : S02 i g = 𝟘 := by
    unfold S02 ph4 fad fpt
    dsimp only
    change ∀ y : F, g (𝟙,𝟘,y) = 𝟘 at zero02
    rw [zero02]
    xring
  have t : S12 i g = 𝟘 := by
    unfold S12 ph4 fad fpt
    dsimp only
    change ∀ y : F, g (𝟘,𝟙,y) = 𝟘 at zero12
    rw [zero12]
    xring
  have u : S012 i g = four*(f 𝟙 + f (-𝟙) + f i + f (-i)) := by
    refine Eq.trans (b:=S012 i (fun v => f v.2.1)) ?_ ?_
    · unfold S012
      apply Design.phase_congr hi hc
      intro x hx
      apply Design.phase_congr hi hc
      exact fun y _ => read x y hx
    unfold S012 ph4 fad fpt
    dsimp only
    xring [four,two]
  apply slice_factor
  unfold M6 fad fsc
  dsimp only
  change E1 g = 𝟘 at e
  rw [e,p,q,t,u,add0,add0,add0,zero_add]

#print axioms slice_four
end Concise.FieldModel.AngularRead
