import AngularReadLogic

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d x y z : F}

/-- The adjoint linear coordinate must be read in the same cubic space.
    Its occurrence in the dual factor of Angular alone does not do this. -/
theorem adjoint_common (p : Sampled S L) (h : Angular L) (u : ∀ z, S z → z*z† = 𝟙)
    (rep : ∀ z, S z → z† = a + b*z + c*(z*z) + d*cu z) :
    ∀ x, S x → ∀ z, S z → (z*z)*(z*z) = (x*x)*(x*x) := by
  have q (z : F) (hz : S z) :
      d*((z*z)*(z*z)) + c*cu z + b*(z*z) + a*z + -𝟙 = 𝟘 := by
    refine Eq.trans (b:=z*(a + b*z + c*(z*z) + d*cu z) + -𝟙) ?_ ?_
    · xring [cu]
    rw [←rep z hz,u z hz,addN]
  obtain ⟨ea,eb,ec⟩ := middle p h u q
  have fixed (z : F) (sz : S z) : d*((z*z)*(z*z)) = 𝟙 := by
    refine Eq.trans (b:=z*(a + b*z + c*(z*z) + d*cu z)) ?_ ?_
    · rw [ea,eb,ec]
      xring [cu]
    rw [←rep z sz,u z sz]
  intro x sx z sz
  have nd : d ≠ 𝟘 := fun eq => one_ne_zero (by rw [←fixed x sx,eq,zero_mul])
  exact mul_cancel nd ((fixed z sz).trans (fixed x sx).symm)

theorem adjoint_iff_product (p : Sampled S L) (h : Angular L) (u : ∀ z, S z → z*z† = 𝟙) :
    (∃ a b c d : F, ∀ z, S z → z† = a + b*z + c*(z*z) + d*cu z) ↔
    (∃ a b c d : F, ∀ z, S z → z*cu z = a + b*z + c*(z*z) + d*cu z) := by
  obtain ⟨x,sx⟩ := inhabited p h
  constructor
  · rintro ⟨a,b,c,d,e⟩
    exact interpolate p h u (adjoint_common p h u e x sx) (fun z => z*cu z)
  rintro ⟨a,b,c,d,e⟩
  exact interpolate p h u (product p h u e x sx) (fun z => z†)

theorem adjoint_iff_single (p : Sampled S L) (h : Angular L) (u : ∀ z, S z → z*z† = 𝟙) :
    (∃ a b c d : F, ∀ z, S z → z† = a + b*z + c*(z*z) + d*cu z) ↔
    (∃ x, S x ∧ ∃ a b c d : F, a + b*x + c*(x*x) + d*cu x = 𝟙 ∧
      ∀ z, S z → z ≠ x → a + b*z + c*(z*z) + d*cu z = 𝟘) := by
  constructor
  · rintro ⟨a,b,c,d,e⟩
    obtain ⟨x,sx⟩ := inhabited p h
    obtain ⟨i,j,k,l,t⟩ := predicates p h u (adjoint_common p h u e x sx)
      (fun z => z = x) (fun z _ => Fld.dec z x)
    exact ⟨x,sx,i,j,k,l,(t x sx).1 rfl,fun z sz => (t z sz).2⟩
  rintro ⟨x,sx,a,b,c,d,v,w⟩
  exact interpolate p h u (isolated p h u sx (fun eq => one_ne_zero (v.symm.trans eq)) w)
    (fun z => z†)

theorem adjoint_iff_all (p : Sampled S L) (h : Angular L) (u : ∀ z, S z → z*z† = 𝟙) :
    (∃ a b c d : F, ∀ z, S z → z† = a + b*z + c*(z*z) + d*cu z) ↔
    (∀ f : F → F, ∃ a b c d : F, ∀ z, S z → f z = a + b*z + c*(z*z) + d*cu z) := by
  obtain ⟨x,sx⟩ := inhabited p h
  exact ⟨fun ⟨_,_,_,_,e⟩ => interpolate p h u (adjoint_common p h u e x sx),
    fun all => all (fun z => z†)⟩

theorem adjoint_iff_logic (p : Sampled S L) (h : Angular L) (u : ∀ z, S z → z*z† = 𝟙) :
    (∃ a b c d : F, ∀ z, S z → z† = a + b*z + c*(z*z) + d*cu z) ↔
    (∀ P : F → Prop, (∀ z, S z → P z ∨ ¬ P z) →
      ∃ a b c d : F, ∀ z, S z →
        (P z → a + b*z + c*(z*z) + d*cu z = 𝟙) ∧
        (¬ P z → a + b*z + c*(z*z) + d*cu z = 𝟘)) := by
  obtain ⟨x,sx⟩ := inhabited p h
  constructor
  · rintro ⟨_,_,_,_,e⟩
    exact predicates p h u (adjoint_common p h u e x sx)
  intro all
  obtain ⟨a,b,c,d,t⟩ := all (fun z => z = x) (fun z _ => Fld.dec z x)
  exact (adjoint_iff_single p h u).mpr ⟨x,sx,a,b,c,d,(t x sx).1 rfl,fun z sz => (t z sz).2⟩

#print axioms adjoint_common
#print axioms adjoint_iff_product
#print axioms adjoint_iff_single
#print axioms adjoint_iff_all
#print axioms adjoint_iff_logic
end Concise.FieldModel.AngularRead
