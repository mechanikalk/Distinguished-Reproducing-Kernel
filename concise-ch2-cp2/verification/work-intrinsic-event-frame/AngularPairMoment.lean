import AngularReadCases

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d x y z : F}

/-- Exact cubic reproduction gives the coefficient pairing. -/
theorem pair_moment (p : Sampled S L) (h : Angular L) (u : ∀ z, S z → z*z† = 𝟙)
    (a b c d r s t v : F) :
    L (fun z => (a + b*z + c*(z*z) + d*cu z) *
      (r + s*z† + t*(z†*z†) + v*cu z†)) = (a*r + b*s + c*t + d*v)*four := by
  obtain ⟨con,m,n,o⟩ := moments p h
  have m' := star p (fun z => z)
  rw [m,cj0] at m'
  have n' : L (fun z => z†*z†) = 𝟘 := by
    refine (agree p _ _ ?_).trans ((star p (fun z => z*z)).trans ?_)
    · intro z _
      rw [cjM]
    rw [n,cj0]
  have o' : L (fun z => cu z†) = 𝟘 := by
    refine (agree p _ _ ?_).trans ((star p cu).trans ?_)
    · intro z _
      unfold cu
      rw [cjM,cjM]
    rw [o,cj0]
  refine (agree p _ (fun z => (a*r + b*s + c*t + d*v) +
    (b*r + c*s + d*t)*z + (c*r + d*s)*(z*z) + (d*r)*cu z +
    (a*s + b*t + c*v)*z† + (a*t + b*v)*(z†*z†) + (a*v)*cu z†) ?_).trans ?_
  · intro z sz
    refine Eq.trans (b:=(a*r + b*s*(z*z†) + c*t*(z*z†)*(z*z†) + d*v*cu (z*z†)) +
      (b*r + c*s*(z*z†) + d*t*(z*z†)*(z*z†))*z +
      (c*r + d*s*(z*z†))*(z*z) + (d*r)*cu z +
      (a*s + b*t*(z*z†) + c*v*(z*z†)*(z*z†))*z† +
      (a*t + b*v*(z*z†))*(z†*z†) + (a*v)*cu z†) ?_ ?_
    · xring [cu]
    rw [u z sz]
    xring [cu]
  rw [plus p,plus p,plus p,plus p,plus p,plus p,
    scale p,scale p,scale p,scale p,scale p,scale p,con,m,n,o,m',n',o']
  xring

/-- The mean and third coefficient of a Boolean reading come from the
    diagonal and anti-diagonal coefficient pairings, respectively. -/
theorem pair_coefficients (p : Sampled S L) (h : Angular L) (u : ∀ z, S z → z*z† = 𝟙)
    (bit : ∀ z, S z → a + b*z + c*(z*z) + d*cu z = 𝟘 ∨
                       a + b*z + c*(z*z) + d*cu z = 𝟙) :
    a*a† + b*b† + c*c† + d*d† = a ∧ a*d + b*c + c*b + d*a = d := by
  have cancel (w v : F) (e : w*four = v*four) : w = v :=
    mul_cancel (show (four : F) ≠ 𝟘 from mul_ne two_ne two_ne)
      ((mulC _ _).trans (e.trans (mulC _ _)))
  constructor
  · apply cancel
    refine Eq.trans ?_ ((pair_moment p h u a b c d 𝟙 𝟘 𝟘 𝟘).trans ?_)
    · refine (pair_moment p h u a b c d a† b† c† d†).symm.trans ?_
      apply agree p
      intro z sz
      have cj : a† + b†*z† + c†*(z†*z†) + d†*cu z† =
          (a + b*z + c*(z*z) + d*cu z)† := by xring [cu]
      rw [cj]
      rcases bit z sz with e|e
      · rw [e,zero_mul,zero_mul]
      rw [e,cj1]
      xring
    xring
  apply cancel
  refine Eq.trans ?_ ((pair_moment p h u a b c d 𝟘 𝟘 𝟘 𝟙).trans ?_)
  · refine (pair_moment p h u a b c d d c b a).symm.trans ?_
    apply agree p
    intro z sz
    have rev : d + c*z† + b*(z†*z†) + a*cu z† =
        (a + b*z + c*(z*z) + d*cu z)*cu z† := by
      refine Eq.trans (b:=d*cu (z*z†) + c*(z*z†)*(z*z†)*z† +
        b*(z*z†)*(z†*z†) + a*cu z†) ?_ ?_
      · rw [u z sz]
        xring [cu]
      xring [cu]
    rw [rev]
    rcases bit z sz with e|e
    · rw [e,zero_mul,zero_mul]
    rw [e]
    xring
  xring

#print axioms pair_moment
#print axioms pair_coefficients
end Concise.FieldModel.AngularRead
