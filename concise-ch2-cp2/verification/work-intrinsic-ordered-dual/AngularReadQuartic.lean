import AngularReadMoments

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d x y z : F}

/-- A vanishing quartic has no middle coefficients. The leading
    coefficient may vanish, so this also treats degree at most three. -/
theorem middle (p : Sampled S L) (h : Angular L) (u : ∀ z, S z → z*z† = 𝟙)
    {k : F} (q : ∀ z, S z → k*((z*z)*(z*z)) + a*cu z + b*(z*z) + c*z + d = 𝟘) :
    c = 𝟘 ∧ b = 𝟘 ∧ a = 𝟘 := by
  obtain ⟨con,m,n,o⟩ := moments p h
  have r := star p (fun z => z)
  have s := star p (fun z => z*z)
  have t := star p cu
  rw [m,cj0] at r
  rw [n,cj0] at s
  rw [o,cj0] at t
  have s' : L (fun z => z†*z†) = 𝟘 := by
    refine (agree p _ _ ?_).trans s
    intro z _
    rw [cjM]
  have t' : L (fun z => cu z†) = 𝟘 := by
    refine (agree p _ _ ?_).trans t
    intro z _
    unfold cu
    rw [cjM,cjM]
  have cancel (v : F) (e : v*four = 𝟘) : v = 𝟘 := by
    apply mul_cancel (show (four : F) ≠ 𝟘 from mul_ne two_ne two_ne)
    rw [mulC,e,mul_zero]
  have one (z : F) (hz : S z) : k*cu z + a*(z*z) + b*z + c + d*z† = 𝟘 := by
    have eq : (k*cu z + a*(z*z) + b*z + c)*(z*z†) + d*z† = 𝟘 := by
      refine Eq.trans (b:=(k*((z*z)*(z*z)) + a*cu z + b*(z*z) + c*z + d)*z†) ?_ ?_
      · xring [cu]
      rw [q z hz,zero_mul]
    rw [u z hz,mul1] at eq
    exact eq
  have cc : c = 𝟘 := by
    have e := agree p (fun z => k*cu z + a*(z*z) + b*z + c + d*z†) (fun _ => 𝟘) one
    rw [plus p,plus p,plus p,plus p,scale p,scale p,scale p,scale p,
      o,n,m,con,con,r,mul_zero,mul_zero,mul_zero,mul_zero,zero_mul,zero_add,
      zero_add,zero_add,add0] at e
    exact cancel _ e
  have two' (z : F) (hz : S z) : k*(z*z) + a*z + b + d*(z†*z†) = 𝟘 := by
    have e := one z hz
    rw [cc,add0] at e
    have eq : (k*(z*z) + a*z + b)*(z*z†) + d*(z†*z†) = 𝟘 := by
      refine Eq.trans (b:=(k*cu z + a*(z*z) + b*z + d*z†)*z†) ?_ ?_
      · xring [cu]
      rw [e,zero_mul]
    rw [u z hz,mul1] at eq
    exact eq
  have bb : b = 𝟘 := by
    have e := agree p (fun z => k*(z*z) + a*z + b + d*(z†*z†)) (fun _ => 𝟘) two'
    rw [plus p,plus p,plus p,scale p,scale p,scale p,n,m,con,con,s',
      mul_zero,mul_zero,mul_zero,zero_mul,zero_add,zero_add,add0] at e
    exact cancel _ e
  refine ⟨cc,bb,?_⟩
  have three' (z : F) (hz : S z) : k*z + a + d*cu z† = 𝟘 := by
    have e := two' z hz
    rw [bb,add0] at e
    have eq : (k*z + a)*(z*z†) + d*cu z† = 𝟘 := by
      refine Eq.trans (b:=(k*(z*z) + a*z + d*(z†*z†))*z†) ?_ ?_
      · xring [cu]
      rw [e,zero_mul]
    rw [u z hz,mul1] at eq
    exact eq
  have e := agree p (fun z => k*z + a + d*cu z†) (fun _ => 𝟘) three'
  rw [plus p,plus p,scale p,scale p,m,con,con,t',mul_zero,mul_zero,zero_mul,
    zero_add,add0] at e
  exact cancel _ e

#print axioms middle
end Concise.FieldModel.AngularRead
