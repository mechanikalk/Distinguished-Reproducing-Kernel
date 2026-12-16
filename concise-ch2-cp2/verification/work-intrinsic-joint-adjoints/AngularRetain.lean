import AngularRowReturn
import AngularPairBit

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d x y z : F}

/-- A leading quartic term on an exact angular sample determines the
    fourth power at every sample. -/
theorem fourth_relation (p : Sampled S L) (h : Angular L) (u : ∀ z, S z → z*z† = 𝟙)
    {k : F} (nk : k ≠ 𝟘)
    (rel : ∀ z, S z → k*((z*z)*(z*z)) + a*cu z + b*(z*z) + c*z + d = 𝟘) :
    ∀ x, S x → ∀ z, S z → (z*z)*(z*z) = (x*x)*(x*x) := by
  obtain ⟨ec,eb,ea⟩ := middle p h u rel
  have same (z : F) (sz : S z) : k*((z*z)*(z*z)) = -d := by
    have e := rel z sz
    rw [ea,eb,ec,zero_mul,zero_mul,zero_mul,add0,add0,add0] at e
    exact neg_unique ((addC _ _).trans e)
  exact fun x sx z sz => mul_cancel nk ((same z sz).trans (same x sx).symm)

/-- A single nonconstant self-adjoint reading may select the old
    coordinate. It need not be Boolean, nor separate any singleton. -/
theorem retained_coordinate (p : Sampled S L) (h : Angular L)
    (u : ∀ z, S z → z*z† = 𝟙) {f : F → F}
    (read : ∀ z, S z → f z = a + b*z + c*(z*z) + d*cu z)
    (fixed : ∀ z, S z → (f z)† = f z)
    (vary : ∃ x y, S x ∧ S y ∧ f x ≠ f y)
    (retain : ∃ r s t v, ∀ z, S z → z*f z = r + s*z + t*(z*z) + v*cu z) :
    ∀ x, S x → ∀ z, S z → (z*z)*(z*z) = (x*x)*(x*x) := by
  rcases Fld.dec d 𝟘 with e|nd
  · have expr (z : F) (sz : S z) : f z = a + b*z + c*(z*z) := by
      rw [read z sz,e,zero_mul,add0]
    have rel (z : F) (sz : S z) :
        c*((z*z)*(z*z)) + b*cu z + (a + -a†)*(z*z) + (-b†)*z + -c† = 𝟘 := by
      have part : (a + b*z + c*(z*z))†*(z*z) = a†*(z*z)+b†*z+c† := by
        refine Eq.trans (b:=a†*(z*z)+b†*z*(z*z†)+c†*((z*z†)*(z*z†))) ?_ ?_
        · xring
        rw [u z sz,mul1,mul1,mul1]
      rw [←expr z sz,fixed z sz] at part
      refine Eq.trans (b:=f z*(z*z) + -(a†*(z*z)+b†*z+c†)) ?_ ?_
      · rw [expr z sz]
        xring [cu]
      rw [part,addN]
    have nc : c ≠ 𝟘 := by
      intro eq
      have eb := (middle p h u rel).2.2
      obtain ⟨x,y,sx,sy,ne⟩ := vary
      exact ne (by rw [expr x sx,expr y sy,eb,eq,zero_mul,zero_mul,zero_mul,zero_mul])
    exact fourth_relation p h u nc rel
  obtain ⟨r,s,t,v,gate⟩ := retain
  apply fourth_relation (a:=c + -v) (b:=b + -t) (c:=a + -s) (d:=-r) p h u nd
  intro z sz
  refine Eq.trans (b:=z*f z + -(r + s*z + t*(z*z) + v*cu z)) ?_ ?_
  · rw [read z sz]
    xring [cu]
  rw [gate z sz,addN]

/-- Choose any locally decidable distinction with both outcomes present.
    On the old part the two readings are (1,z), on the other part (0,0).
    The forward direction does not assume closure under arbitrary products. -/
theorem split_iff_adjoint (p : Sampled S L) (h : Angular L) (u : ∀ z, S z → z*z† = 𝟙)
    (P : F → Prop) (decideHere : ∀ z, S z → P z ∨ ¬ P z)
    (old : ∃ x, S x ∧ P x) (fresh : ∃ y, S y ∧ ¬ P y) :
    (∃ a b c d r s t v : F, ∀ z, S z →
      (P z → a + b*z + c*(z*z) + d*cu z = 𝟙 ∧ r + s*z + t*(z*z) + v*cu z = z) ∧
      (¬ P z → a + b*z + c*(z*z) + d*cu z = 𝟘 ∧ r + s*z + t*(z*z) + v*cu z = 𝟘)) ↔
    (∃ a b c d : F, ∀ z, S z → z† = a + b*z + c*(z*z) + d*cu z) := by
  obtain ⟨x,sx,px⟩ := old
  obtain ⟨y,sy,ny⟩ := fresh
  constructor
  · rintro ⟨a,b,c,d,r,s,t,v,both⟩
    let f := fun z => a + b*z + c*(z*z) + d*cu z
    apply (all_fourth_iff p h u).mp
    refine retained_coordinate (f:=f) (a:=a) (b:=b) (c:=c) (d:=d) p h u (fun _ _ => rfl) ?_
      ⟨x,y,sx,sy,?_⟩ ⟨r,s,t,v,?_⟩
    · intro z sz
      unfold f
      rcases decideHere z sz with yes|no
      · rw [((both z sz).1 yes).1,cj1]
      rw [((both z sz).2 no).1,cj0]
    · unfold f
      rw [((both x sx).1 px).1,((both y sy).2 ny).1]
      exact one_ne_zero
    intro z sz
    unfold f
    rcases decideHere z sz with yes|no
    · obtain ⟨q,w⟩ := (both z sz).1 yes
      rw [q,w,mul1]
    obtain ⟨q,w⟩ := (both z sz).2 no
    rw [q,w,mul_zero]
  intro read
  obtain ⟨a,b,c,d,bit⟩ := (adjoint_iff_logic p h u).mp read P decideHere
  obtain ⟨r,s,t,v,gate⟩ := (adjoint_iff_all p h u).mp read
    (fun z => z*(a + b*z + c*(z*z) + d*cu z))
  refine ⟨a,b,c,d,r,s,t,v,?_⟩
  intro z sz
  have g := gate z sz
  exact ⟨fun yes => ⟨(bit z sz).1 yes,by rw [←g,(bit z sz).1 yes,mul1]⟩,
    fun no => ⟨(bit z sz).2 no,by rw [←g,(bit z sz).2 no,mul_zero]⟩⟩

/-- The coordinate reading can be dispensed with when a bit respects
    even one opposite pair. The second lift need not itself be sampled. -/
theorem opposite_bit_iff (p : Sampled S L) (h : Angular L) (u : ∀ z, S z → z*z† = 𝟙) :
    (∃ a b c d : F,
      (∀ z, S z → a + b*z + c*(z*z) + d*cu z = 𝟘 ∨ a + b*z + c*(z*z) + d*cu z = 𝟙) ∧
      ∃ x y, S x ∧ S y ∧
        a + b*(-x) + c*((-x)*(-x)) + d*cu (-x) = a + b*x + c*(x*x) + d*cu x ∧
        a + b*y + c*(y*y) + d*cu y ≠ a + b*x + c*(x*x) + d*cu x) ↔
    (∃ a b c d, ∀ z, S z → z† = a + b*z + c*(z*z) + d*cu z) := by
  constructor
  · rintro ⟨a,b,c,d,bit,x,y,sx,sy,same,diff⟩
    exact interpolate p h u (pair_bit p h u bit sx sy same diff) (fun z => z†)
  intro adj
  obtain ⟨x,sx⟩ := inhabited p h
  have common := (all_fourth_iff p h u).mpr adj x sx
  have opp : S (-x) := (full p h u common _).mpr (by xring)
  obtain ⟨con,_,m,_⟩ := moments p h
  have nx : x ≠ 𝟘 := fun eq => one_ne_zero (by rw [←u x sx,eq,zero_mul])
  have ne : L (fun z => z*z) ≠ L (fun _ => x*x) := by
    rw [m,con]
    exact fun e => mul_ne (mul_ne nx nx) (mul_ne two_ne two_ne) e.symm
  obtain ⟨y,sy,ny⟩ := separate p _ _ ne
  obtain ⟨a,b,c,d,t⟩ := predicates p h u common (fun z => z*z = x*x)
    (fun z _ => Fld.dec _ _)
  refine ⟨a,b,c,d,?_,x,y,sx,sy,?_,?_⟩
  · intro z sz
    rcases Fld.dec (z*z) (x*x) with eq|d
    · exact .inr ((t z sz).1 eq)
    exact .inl ((t z sz).2 d)
  · rw [(t (-x) opp).1 (by xring),(t x sx).1 rfl]
  rw [(t y sy).2 ny,(t x sx).1 rfl]
  exact fun e => one_ne_zero e.symm

#print axioms fourth_relation
#print axioms retained_coordinate
#print axioms split_iff_adjoint
#print axioms opposite_bit_iff
end Concise.FieldModel.AngularRead
