import AngularReadTest

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d x y z : F}

/-- The geometric sum vanishes at every other direction of the same
    fourth power. The scale at the chosen direction is the mass. -/
theorem diagonal (uy : y*y† = 𝟙) (eq : (z*z)*(z*z) = (y*y)*(y*y)) {v w : F} (matchAt : y = z → v = w) :
    v * (𝟙 + z*y† + (z*z)*(y†*y†) + cu z*cu y†) =
    w * (𝟙 + z*y† + (z*z)*(y†*y†) + cu z*cu y†) := by
  rcases Fld.dec z y with e|ne
  · rw [matchAt e.symm]
  have diff : z*y† + -𝟙 ≠ 𝟘 := by
    intro q
    have ee := neg_inj (neg_unique q).symm
    apply ne
    exact mul_cancel (show y† ≠ 𝟘 from fun e => one_ne_zero (by rw [←uy,e,mul_zero]))
      (by rw [mulC,ee,mulC,uy])
  have zero : 𝟙 + z*y† + (z*z)*(y†*y†) + cu z*cu y† = 𝟘 := by
    apply mul_cancel diff
    calc
      _ = ((z*z)*(z*z))*((y†*y†)*(y†*y†)) + -𝟙 := by xring [cu]
      _ = ((y*y†)*(y*y†))*((y*y†)*(y*y†)) + -𝟙 := by rw [eq]; xring
      _ = _ := by rw [uy]; xring
  rw [zero,mul_zero,mul_zero]

theorem mass (p : Sampled S L) (h : Angular L) (z : F) :
    L (fun y => 𝟙 + z*y† + (z*z)*(y†*y†) + cu z*cu y†) = four := by
  obtain ⟨con,m,n,o⟩ := moments p h
  have r := star p (fun y => y)
  rw [m,cj0] at r
  have s : L (fun y => y†*y†) = 𝟘 := by
    refine (agree p _ _ ?_).trans ((star p (fun y => y*y)).trans ?_)
    · intro y _
      rw [cjM]
    rw [n,cj0]
  have t : L (fun y => cu y†) = 𝟘 := by
    refine (agree p _ _ ?_).trans ((star p cu).trans ?_)
    · intro y _
      unfold cu
      rw [cjM,cjM]
    rw [o,cj0]
  rw [plus p,plus p,plus p,scale p,scale p,scale p,con,r,s,t]
  xring

/-- No missing or surplus directions. We do not assume a support size. -/
theorem full (p : Sampled S L) (h : Angular L) (u : ∀ z, S z → z*z† = 𝟙)
    (common : ∀ y, S y → (y*y)*(y*y) = (x*x)*(x*x)) (z : F) :
    S z ↔ (z*z)*(z*z) = (x*x)*(x*x) := by
  refine ⟨common z,fun eq => ?_⟩
  have ne : L (fun y => 𝟙 + z*y† + (z*z)*(y†*y†) + cu z*cu y†) ≠ L (fun _ => 𝟘) := by
    rw [mass p h,(moments p h).1,zero_mul]
    exact mul_ne two_ne two_ne
  obtain ⟨y,sy,nz⟩ := separate p _ _ ne
  have e := diagonal (u y sy) (eq.trans (common y sy).symm) (fun e => e)
  have yz := mul_cancel nz ((mulC _ _).trans (e.trans (mulC _ _)))
  rw [←yz]
  exact sy

/-- Explicit interpolation by four moments of f on the sampled domain.
    Off-domain values of f are arbitrary. -/
theorem interpolate (p : Sampled S L) (h : Angular L) (u : ∀ z, S z → z*z† = 𝟙)
    (common : ∀ y, S y → (y*y)*(y*y) = (x*x)*(x*x)) (f : F → F) :
    ∃ a b c d : F, ∀ z, S z → f z = a + b*z + c*(z*z) + d*cu z := by
  let k := inv (four : F)
  refine ⟨k*L f,k*L (fun y => f y*y†),k*L (fun y => f y*(y†*y†)),
    k*L (fun y => f y*cu y†),?_⟩
  intro z sz
  have ik : four*k = 𝟙 := mulI (mul_ne two_ne two_ne)
  calc
    _ = k*(f z*four) := by
      refine Eq.trans (b:=(four*k)*f z) ?_ ?_
      · rw [ik,one_mul]
      xring
    _ = k*L (fun y => f z * (𝟙 + z*y† + (z*z)*(y†*y†) + cu z*cu y†)) := by
      rw [scale p,mass p h]
    _ = k*L (fun y => f y + z*(f y*y†) + (z*z)*(f y*(y†*y†)) + cu z*(f y*cu y†)) := by
      apply congrArg (fun t : F => k*t)
      apply agree p
      intro y sy
      rw [←diagonal (u y sy) ((common z sz).trans (common y sy).symm) (congrArg f)]
      xring
    _ = _ := by
      rw [plus p,plus p,plus p,scale p,scale p,scale p]
      xring

#print axioms diagonal
#print axioms mass
#print axioms full
#print axioms interpolate
end Concise.FieldModel.AngularRead
