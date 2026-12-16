import AngularOrder

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d x y z : F}

/-- On the unit locus the first three moments and the mass suffice.
    Pairing positive powers against conjugate powers leaves only equal
    exponents. This calculation assumes no angular reproduction law. -/
theorem angular_moments (p : Sampled S L) (u : ∀ z, S z → z*z† = 𝟙)
    (mass : L (fun _ => 𝟙) = four) (m1 : L (fun z => z) = 𝟘)
    (m2 : L (fun z => z*z) = 𝟘) (m3 : L cu = 𝟘) : Angular L := by
  have con (w : F) : L (fun _ => w) = w*four := by
    refine (agree p _ _ (fun _ _ => (mul1 w).symm)).trans ?_
    exact (scale p w (fun _ => 𝟙)).trans (congrArg (fun t => w*t) mass)
  have test (a b c d r s t v : F) :
      L (fun z => (a + b*z + c*(z*z) + d*cu z) *
        (r + s*z† + t*(z†*z†) + v*cu z†)) = (a*r + b*s + c*t + d*v)*four := by
    have m' := star p (fun z => z)
    rw [m1,cj0] at m'
    have n' : L (fun z => z†*z†) = 𝟘 := by
      refine (agree p _ _ ?_).trans ((star p (fun z => z*z)).trans ?_)
      · intro z _
        rw [cjM]
      rw [m2,cj0]
    have o' : L (fun z => cu z†) = 𝟘 := by
      refine (agree p _ _ ?_).trans ((star p cu).trans ?_)
      · intro z _
        unfold cu
        rw [cjM,cjM]
      rw [m3,cj0]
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
      scale p,scale p,scale p,scale p,scale p,scale p,con,m1,m2,m3,m',n',o']
    xring
  intro A B x y
  refine (agree p _ _ ?_).trans ((test (cu B) (three*B*B*y) (three*B*y*y) (cu y)
    (cu A) (three*A*A*x) (three*A*x*x) (cu x)).trans ?_)
  · intro z _
    xring [cu,three]
  xring [nine]

/-- When the fourth power is one, the first two moments suffice. The
    involution must send each direction to its third power. -/
theorem fourth_angular (p : Sampled S L) (pow : ∀ z, S z → (z*z)*(z*z) = 𝟙)
    (mass : L (fun _ => 𝟙) = four) (m1 : L (fun z => z) = 𝟘)
    (m2 : L (fun z => z*z) = 𝟘) : Angular L ∧ ∀ z, S z → z*z† = 𝟙 := by
  have cube (z : F) (sz : S z) : cu z = z† := by
    rcases square_cases ((pow z sz).trans (mul1 _).symm) with e|e
    · rcases square_cases (e.trans (mul1 _).symm) with rfl|rfl <;> xring [cu]
    unfold cu
    rw [e,neg_mul,one_mul,CycleForms.forced_skew e]
  have unit (z : F) (sz : S z) : z*z† = 𝟙 := by
    rw [←cube z sz]
    refine Eq.trans ?_ (pow z sz)
    xring [cu]
  refine ⟨angular_moments p unit mass m1 m2 ?_,unit⟩
  refine (agree p cu (fun z => z†) cube).trans ((star p (fun z => z)).trans ?_)
  rw [m1,cj0]

#print axioms angular_moments
#print axioms fourth_angular
end Concise.FieldModel.AngularRead
