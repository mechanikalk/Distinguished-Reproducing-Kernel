import AngularReadCases

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {S : F → Prop} {L : (F → F) → F}
variable {a b c d x y z : F}

/-- The axial compact comparison in the reverse argument order. -/
theorem reversed_axis (x z : F) :
    compactPoint (x,𝟘) (z,𝟘) = (cu (𝟙+x*z†),𝟘) := by
  have eval : h (x,𝟘) (z,𝟘) = x*z† := by
    change x*z† + 𝟘*𝟘† = _
    rw [zero_mul,add0]
  unfold compactPoint
  rw [eval]
  rfl

/-- Angular exactness gives a zero constant coefficient in every
    cubic expression for a multiple of the reversed square. -/
theorem square_constant (p : Sampled S L) (h : Angular L) {k : F}
    (read : ∀ z, S z → k*(z†*z†) = a + b*z + c*(z*z) + d*cu z) : a = 𝟘 := by
  obtain ⟨con,m,n,o⟩ := moments p h
  have s := star p (fun z => z*z)
  rw [n,cj0] at s
  have zero : L (fun z => z†*z†) = 𝟘 := by
    refine (agree p _ _ ?_).trans s
    intro z _
    rw [cjM]
  have avg := agree p (fun z => k*(z†*z†)) (fun z => a + b*z + c*(z*z) + d*cu z) read
  rw [scale p,zero,mul_zero,plus p,plus p,plus p,con,scale p,scale p,scale p,m,n,o,
    mul_zero,mul_zero,mul_zero,add0,add0,add0] at avg
  apply mul_cancel (show (four : F) ≠ 𝟘 from mul_ne two_ne two_ne)
  rw [mulC,←avg,mul_zero]

/-- On unit directions, removing that constant makes division by
    the coordinate exact inside the same cubic space. -/
theorem reverse_cube (p : Sampled S L) (h : Angular L) (u : ∀ z, S z → z*z† = 𝟙)
    (read : ∀ z, S z → six*(x*x)*(z†*z†) = a + b*z + c*(z*z) + d*cu z) :
    ∀ z, S z → six*cu (x*z†) = x*(b + c*z + d*(z*z)) := by
  have az := square_constant p h read
  intro z sz
  calc
    _ = x*(six*(x*x)*(z†*z†))*z† := by xring [cu]
    _ = x*(b+c*z+d*(z*z))*(z*z†) := by
      rw [read z sz,az]
      xring [cu]
    _ = _ := by rw [u z sz,mul1]

/-- Two opposite rows recover the adjoint coordinate wherever the
    sampled angular identity holds. Neither probe has to lie in S. -/
theorem opposite_probes (p : Sampled S L) (h : Angular L) (u : ∀ z, S z → z*z† = 𝟙)
    (nx : x ≠ 𝟘)
    (pos : ∃ a b c d, ∀ z, S z → cu (𝟙+x*z†) = a+b*z+c*(z*z)+d*cu z)
    (neg : ∃ a b c d, ∀ z, S z → cu (𝟙+(-x)*z†) = a+b*z+c*(z*z)+d*cu z) :
    ∃ a b c d, ∀ z, S z → z† = a+b*z+c*(z*z)+d*cu z := by
  obtain ⟨a,b,c,d,hp⟩ := pos
  obtain ⟨e,f,g,j,hn⟩ := neg
  have read (z : F) (sz : S z) :
      six*(x*x)*(z†*z†) = (a+e+ -two)+(b+f)*z+(c+g)*(z*z)+(d+j)*cu z := by
    calc
      _ = cu (𝟙+x*z†)+cu (𝟙+(-x)*z†)+ -two := by xring [six,three,two,cu]
      _ = _ := by rw [hp z sz,hn z sz]; xring
  have rev := reverse_cube p h u read
  let k : F := three*six*x
  have live : k ≠ 𝟘 := mul_ne (mul_ne three_ne six_ne) nx
  let A := three*(a+ -e) + -(x*(b+f))
  let B := three*(b+ -f) + -(x*(c+g))
  let C := three*(c+ -g) + -(x*(d+j))
  let D := three*(d+ -j)
  refine ⟨Fld.inv k*A,Fld.inv k*B,Fld.inv k*C,Fld.inv k*D,?_⟩
  intro z sz
  calc
    _ = Fld.inv k * (k*z†) := by rw [←mulA,mulC (Fld.inv k),mulI live,one_mul]
    _ = Fld.inv k * (A+B*z+C*(z*z)+D*cu z) := by
      apply congrArg (fun t => Fld.inv k*t)
      calc
        _ = three*(cu (𝟙+x*z†) + -cu (𝟙+(-x)*z†)) + -(six*cu (x*z†)) := by
          unfold k
          xring [cu,six,three,two]
        _ = _ := by rw [hp z sz,hn z sz,rev z sz]; unfold A B C D; xring
    _ = _ := by xring

theorem probe_read (x : F) :
    (∃ a b c d, ∀ z, S z → compactPoint (x,𝟘) (z,𝟘) = (a+b*z+c*(z*z)+d*cu z,𝟘)) ↔
      ∃ a b c d, ∀ z, S z → cu (𝟙+x*z†) = a+b*z+c*(z*z)+d*cu z := by
  constructor
  · rintro ⟨a,b,c,d,test⟩
    refine ⟨a,b,c,d,fun z hz => ?_⟩
    exact congrArg Prod.fst ((reversed_axis x z).symm.trans (test z hz))
  rintro ⟨a,b,c,d,test⟩
  refine ⟨a,b,c,d,fun z hz => ?_⟩
  rw [reversed_axis,test z hz]

/-- The two full compact labels at opposite axial probes are representable
    in the original cubic coordinate exactly when conjugation is. -/
theorem probes_iff (p : Sampled S L) (h : Angular L) (u : ∀ z, S z → z*z† = 𝟙)
    (nx : x ≠ 𝟘) :
    (∀ v, v = x ∨ v = -x → ∃ a b c d, ∀ z, S z →
       compactPoint (v,𝟘) (z,𝟘) = (a+b*z+c*(z*z)+d*cu z,𝟘)) ↔
      ∃ a b c d, ∀ z, S z → z† = a+b*z+c*(z*z)+d*cu z := by
  constructor
  · intro read
    exact opposite_probes p h u nx ((probe_read x).mp (read x (.inl rfl)))
      ((probe_read (-x)).mp (read (-x) (.inr rfl)))
  intro read v _
  exact (probe_read v).mpr ((adjoint_iff_all p h u).mp read (fun z => cu (𝟙+v*z†)))

/-- An antipodal set needs only one reverse row. Its values at opposite
    sample directions give the other probe. -/
theorem probe_iff (p : Sampled S L) (h : Angular L) (u : ∀ z, S z → z*z† = 𝟙)
    (nx : x ≠ 𝟘) (anti : ∀ z, S z → S (-z)) :
    (∃ a b c d, ∀ z, S z → compactPoint (x,𝟘) (z,𝟘) = (a+b*z+c*(z*z)+d*cu z,𝟘)) ↔
      ∃ a b c d, ∀ z, S z → z† = a+b*z+c*(z*z)+d*cu z := by
  constructor
  · intro read
    have pos := (probe_read x).mp read
    refine opposite_probes p h u nx pos ?_
    obtain ⟨a,b,c,d,test⟩ := pos
    refine ⟨a,-b,c,-d,?_⟩
    intro z sz
    have t := test (-z) (anti z sz)
    rw [cjN,mul_neg] at t
    rw [neg_mul,t]
    xring [cu]
  exact fun adj => (probes_iff p h u nx).mpr adj x (.inl rfl)

#print axioms reversed_axis
#print axioms square_constant
#print axioms reverse_cube
#print axioms opposite_probes
#print axioms probe_read
#print axioms probes_iff
#print axioms probe_iff
end Concise.FieldModel.AngularRead
