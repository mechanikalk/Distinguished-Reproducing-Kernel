import AngularPairMoment

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d x y z : F}

/-- Equality in the two unit factors of the cubic. Only field operations
    and the involution are needed. -/
theorem pair_unit_peak (ux : x*x† = 𝟙) (uy : y*y† = 𝟙)
    (eq : (𝟙 + x)*(𝟙 + y) = four) : y = 𝟙 := by
  have eq' : (𝟙+x)†*(𝟙+y)† = four := by
    rw [←cjM,eq]
    xring [four,two]
  have xy : x*y = 𝟙 := by
    apply mul_cancel (show (four : F) ≠ 𝟘 from mul_ne two_ne two_ne)
    calc
      _ = (x + x*x†)*(y + y*y†) := by rw [←eq']; xring
      _ = (𝟙 + x)*(𝟙 + y) := by rw [ux,uy,addC x,addC y]
      _ = _ := by rw [eq,mul1]
  rcases Fld.dec y 𝟙 with e|n
  · exact e
  have ne : y + -𝟙 ≠ 𝟘 := fun t => n (neg_inj (neg_unique t).symm)
  apply mul_cancel ne
  calc
    _ = (𝟙+x)*(𝟙+y)*y + -(x*y*y) + -(x*y) + -(two*y) := by xring [two]
    _ = _ := by rw [eq,xy]; xring [four,two]

theorem pair_zero_coeff (ux : x*x† = 𝟙)
    (pos : a + b*x + c*(x*x) + d*cu x = 𝟘)
    (neg : a + b*(-x) + c*((-x)*(-x)) + d*cu (-x) = 𝟘) :
    c*(x*x) = -a ∧ b = -(d*(x*x)) := by
  have nx : x ≠ 𝟘 := fun zero => one_ne_zero (by rw [←ux,zero,zero_mul])
  constructor
  · apply neg_unique
    apply mul_cancel two_ne
    calc
      _ = (a + b*x + c*(x*x) + d*cu x) +
          (a + b*(-x) + c*((-x)*(-x)) + d*cu (-x)) := by xring [two,cu]
      _ = _ := by rw [pos,neg]; xring
  apply neg_unique
  apply mul_cancel (mul_ne two_ne nx)
  calc
    _ = (a + b*x + c*(x*x) + d*cu x) +
        -(a + b*(-x) + c*((-x)*(-x)) + d*cu (-x)) := by xring [two,cu]
    _ = _ := by rw [pos,neg]; xring

/-- The two vanishing values align both the even and odd coefficients.
    In genuine degree three the two resulting factors have unit norm. -/
theorem pair_peak_scale (ux : x*x† = 𝟙)
    (cx : c*(x*x) = -a) (bx : b = -(d*(x*x))) (nd : d ≠ 𝟘)
    (energy : a*a† + b*b† + c*c† + d*d† = a)
    (top : a*d + b*c + c*b + d*a = d) :
    four*a = 𝟙 ∧ (four*b)*(four*b)† = 𝟙 ∧ (four*c)*(four*c)† = 𝟙 ∧ b*c = a*d := by
  have bc : b*c = a*d := by
    rw [bx]
    refine Eq.trans (b:=-(c*(x*x))*d) ?_ ?_
    · xring
    rw [cx,neg_neg]
  have fa : four*a = 𝟙 := by
    apply mul_cancel nd
    calc
      _ = a*d + b*c + c*b + d*a := by rw [mulC c b,bc]; xring [four,two]
      _ = _ := by rw [top,mul1]
  have ac : c*c† = a*a† := by
    calc
      _ = (c*(x*x))*(c*(x*x))† := by
        refine Eq.trans (b:=c*c†*(x*x†)*(x*x†)) ?_ ?_
        · rw [ux,mul1,mul1]
        xring
      _ = _ := by rw [cx]; xring
  have bd : b*b† = d*d† := by
    rw [bx]
    refine Eq.trans (b:=d*d†*(x*x†)*(x*x†)) ?_ ?_
    · xring
    rw [ux,mul1,mul1]
  have uc : (four*c)*(four*c)† = 𝟙 := by
    calc
      _ = four*four*(c*c†) := by xring [four,two]
      _ = (four*a)*(four*a)† := by rw [ac]; xring [four,two]
      _ = 𝟙 := by rw [fa,cj1,mul1]
  refine ⟨fa,?_,uc,bc⟩
  rw [←bd,ac] at energy
  apply mul_cancel two_ne
  calc
    _ = four*four*(a*a† + b*b† + a*a† + b*b†) +
        -(two*((four*a)*(four*a)†)) := by xring [four,two]
    _ = four*(four*a) + -(two*((four*a)*(four*a)†)) := by rw [energy,mulA]
    _ = _ := by rw [fa]; xring [four,two]

/-- A nonconstant bit vanishing on an opposite pair. In degree at most
    two use idempotence directly. In degree three the bit must isolate
    a single direction. -/
theorem pair_bit_zero (p : Sampled S L) (h : Angular L) (u : ∀ z, S z → z*z† = 𝟙)
    (bit : ∀ z, S z → a + b*z + c*(z*z) + d*cu z = 𝟘 ∨
                       a + b*z + c*(z*z) + d*cu z = 𝟙)
    (sx : S x) (sy : S y) (pos : a + b*x + c*(x*x) + d*cu x = 𝟘)
    (neg : a + b*(-x) + c*((-x)*(-x)) + d*cu (-x) = 𝟘)
    (hit : a + b*y + c*(y*y) + d*cu y = 𝟙) :
    ∀ z, S z → (z*z)*(z*z) = (x*x)*(x*x) := by
  obtain ⟨cx,bx⟩ := pair_zero_coeff (u x sx) pos neg
  rcases Fld.dec d 𝟘 with eq|nd
  · have bz : b = 𝟘 := by rw [bx,eq,zero_mul,neg_zero]
    have nc : c ≠ 𝟘 := by
      intro cz
      rw [cz,zero_mul] at cx
      have az := (neg_inj (cx.symm.trans neg_zero.symm))
      apply (show (𝟙 : F) ≠ 𝟘 from one_ne_zero)
      rw [←hit,az,bz,cz,eq]
      xring
    have q (z : F) (sz : S z) :
        (c*c)*((z*z)*(z*z)) + 𝟘*cu z + (two*a*c + -c)*(z*z) +
        𝟘*z + (a*a + -a) = 𝟘 := by
      let w := a + b*z + c*(z*z) + d*cu z
      refine Eq.trans (b:=w*w + -w) ?_ ?_
      · unfold w
        rw [bz,eq]
        xring [two]
      unfold w
      rcases bit z sz with e|e <;> rw [e] <;> xring
    have mid := (middle p h u q).2.1
    have common (z : F) (sz : S z) : (c*c)*((z*z)*(z*z)) = -(a*a + -a) := by
      have t := q z sz
      rw [mid,zero_mul,zero_mul,zero_mul,add0,add0,add0] at t
      exact neg_unique ((addC _ _).trans t)
    exact fun z sz => mul_cancel (mul_ne nc nc) ((common z sz).trans (common x sx).symm)
  obtain ⟨energy,top⟩ := pair_coefficients p h u bit
  obtain ⟨fa,ub,uc,bc⟩ := pair_peak_scale (u x sx) cx bx nd energy top
  have pin (z : F) (sz : S z) (one : a + b*z + c*(z*z) + d*cu z = 𝟙) :
      four*b*z = 𝟙 := by
    have normB : (four*b*z)*(four*b*z)† = 𝟙 := by
      refine Eq.trans (b:=(four*b)*(four*b)†*(z*z†)) ?_ ?_
      · xring
      rw [ub,u z sz,mul1]
    have normC : (four*c*(z*z))*(four*c*(z*z))† = 𝟙 := by
      refine Eq.trans (b:=(four*c)*(four*c)†*(z*z†)*(z*z†)) ?_ ?_
      · xring
      rw [uc,u z sz,mul1,mul1]
    apply pair_unit_peak normC normB
    calc
      _ = 𝟙 + four*(b*z + c*(z*z)) + four*(four*(b*c))*cu z := by xring [cu]
      _ = four*(a + b*z + c*(z*z) + d*cu z) := by
        rw [bc,←mulA four a,fa,one_mul]
        refine Eq.trans (b:=four*a + four*(b*z + c*(z*z)) + four*d*cu z) ?_ ?_
        · rw [fa]
        xring
      _ = _ := by rw [one,mul1]
  have nz : four*b ≠ 𝟘 := fun e => one_ne_zero (by rw [←ub,e,zero_mul])
  have off (z : F) (sz : S z) (ne : z ≠ y) : a + b*z + c*(z*z) + d*cu z = 𝟘 := by
    rcases bit z sz with e|e
    · exact e
    exact (ne (mul_cancel nz ((pin z sz e).trans (pin y sy hit).symm))).elim
  have common := isolated p h u sy (fun e => one_ne_zero (hit.symm.trans e)) off
  exact fun z sz => (common z sz).trans (common x sx).symm

/-- One Boolean reading agreeing on a single pair of opposite lifts and
    distinguishing a second sample suffices. No closure of the sample
    set under negation and no degree bound below three are used. -/
theorem pair_bit (p : Sampled S L) (h : Angular L) (u : ∀ z, S z → z*z† = 𝟙)
    (bit : ∀ z, S z → a + b*z + c*(z*z) + d*cu z = 𝟘 ∨
                       a + b*z + c*(z*z) + d*cu z = 𝟙)
    (sx : S x) (sy : S y)
    (same : a + b*(-x) + c*((-x)*(-x)) + d*cu (-x) = a + b*x + c*(x*x) + d*cu x)
    (diff : a + b*y + c*(y*y) + d*cu y ≠ a + b*x + c*(x*x) + d*cu x) :
    ∀ z, S z → (z*z)*(z*z) = (x*x)*(x*x) := by
  rcases bit x sx with ex|ex
  · rcases bit y sy with ey|ey
    · exact (diff (ey.trans ex.symm)).elim
    exact pair_bit_zero p h u bit sx sy ex (same.trans ex) ey
  rcases bit y sy with ey|ey
  · have comp (z : F) :
        (𝟙 + -a) + (-b)*z + (-c)*(z*z) + (-d)*cu z =
          𝟙 + -(a + b*z + c*(z*z) + d*cu z) := by xring
    refine pair_bit_zero (a:=𝟙 + -a) (b:=-b) (c:=-c) (d:=-d) p h u ?_ sx sy ?_ ?_ ?_
    · intro z sz
      rw [comp]
      rcases bit z sz with e|e
      · right
        rw [e,neg_zero,add0]
      left
      rw [e,addN]
    · rw [comp,ex,addN]
    · rw [comp,same,ex,addN]
    rw [comp,ey,neg_zero,add0]
  exact (diff (ey.trans ex.symm)).elim

#print axioms pair_unit_peak
#print axioms pair_zero_coeff
#print axioms pair_peak_scale
#print axioms pair_bit_zero
#print axioms pair_bit
end Concise.FieldModel.AngularRead
