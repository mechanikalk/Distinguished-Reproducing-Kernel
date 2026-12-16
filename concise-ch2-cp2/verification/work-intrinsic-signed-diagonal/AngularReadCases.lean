import AngularReadPair

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d x y z : F}

/-- This is a concrete existence result using the earlier countable
    complex construction, with no field argument. -/
theorem constructed_reading :
    ∃ (S : Euclid.Complex → Prop) (L : (Euclid.Complex → Euclid.Complex) → Euclid.Complex),
      Sampled S L ∧ Angular L ∧ (∀ z, S z → z*z† = 𝟙) ∧
      ∀ P : Euclid.Complex → Prop, (∀ z, S z → P z ∨ ¬ P z) →
        ∃ a b c d : Euclid.Complex, ∀ z, S z →
          (P z → a + b*z + c*(z*z) + d*cu z = 𝟙) ∧
          (¬ P z → a + b*z + c*(z*z) + d*cu z = 𝟘) := by
  obtain ⟨S,L,p,h,u,r⟩ := (writable_iff _).mpr ⟨_,Euclid.complex_map⟩
  exact ⟨S,L,p,h,u,(adjoint_iff_logic p h u).mp ((adjoint_iff_single p h u).mpr r)⟩

/-- A field with trivial involution cannot even support the sampled
    angular law. This does not require any internal test of equality. -/
theorem real_excluded (fix : ∀ z : F, z† = z) (p : Sampled S L)
    (u : ∀ z, S z → z*z† = 𝟙) : ¬ Angular L := by
  intro h
  obtain ⟨z,_,ne,_⟩ := skew_sample p h u
  exact ne (by rw [fix,addN])

/-- The angular formula and a nonzero skew factor do not by themselves
    place conjugation in the cubic readings or even isolate one node. -/
theorem six_obstruction :
    ∃ (D : Type) (_ : Fld D) (S : D → Prop) (L : (D → D) → D),
      Separation D ∧ Sampled S L ∧ Angular L ∧ (∀ t, S t → t*t† = 𝟙) ∧
      (∃ z, S z ∧ z + -z† ≠ 𝟘 ∧ (z + -z†)† = -(z + -z†)) ∧
      (¬ ∃ a b c d : D, ∀ z, S z → z† = a + b*z + c*(z*z) + d*cu z) ∧
      (¬ ∃ x, S x ∧ ∃ a b c d : D, a + b*x + c*(x*x) + d*cu x = 𝟙 ∧
        ∀ z, S z → z ≠ x → a + b*z + c*(z*z) + d*cu z = 𝟘) := by
  obtain ⟨D,inst,z,r,s,sep,uz,h,no,_⟩ := PhaseGrowth.bounded_six
  let S : D → Prop := fun t => t*t† = 𝟙 ∧
    (t = 𝟙 ∨ t = -𝟙 ∨ t = z ∨ t = -z ∨ t = z† ∨ t = -z†)
  have u : ∀ t, S t → t*t† = 𝟙 := fun _ st => st.1
  have p : Sampled S (avg z r s) := by
    intro P pt add scale'
    have real (t : D) : (t*t†)† = t*t† := by rw [cjM,cjJ,mulC]
    have minus (t : D) (ut : t*t† = 𝟙) : -t*(-t)† = 𝟙 := by
      rw [cjN,neg_mul,mul_neg,neg_neg,ut]
    have v : z†*z†† = 𝟙 := by rw [cjJ,mulC,uz]
    refine add _ _ (scale' _ (real r) _ (add _ _ (pt 𝟙 ?_) (pt (-𝟙) ?_)))
      (scale' _ (real s) _ (add _ _ (add _ _ (pt z ?_) (pt (-z) ?_))
        (add _ _ (pt z† ?_) (pt (-z†) ?_))))
    · exact ⟨by xring,.inl rfl⟩
    · exact ⟨by xring,.inr (.inl rfl)⟩
    · exact ⟨uz,.inr (.inr (.inl rfl))⟩
    · exact ⟨minus z uz,.inr (.inr (.inr (.inl rfl)))⟩
    · exact ⟨v,.inr (.inr (.inr (.inr (.inl rfl))))⟩
    exact ⟨minus z† v,.inr (.inr (.inr (.inr (.inr rfl))))⟩
  obtain ⟨t,st,ne,sk,_⟩ := skew_sample p h u
  refine ⟨D,inst,S,avg z r s,sep,p,h,u,⟨t,st,ne,sk⟩,?_⟩
  have reject : ¬ ∃ a b c d : D, ∀ t, S t → t† = a + b*t + c*(t*t) + d*cu t := by
    rintro ⟨_,_,_,_,rd⟩
    obtain ⟨_,_,sq,_⟩ := relative p h u st (adjoint_common p h u rd t st)
    exact no (four_of_phase sq)
  exact ⟨reject,fun eq => reject ((adjoint_iff_single p h u).mpr eq)⟩

#print axioms constructed_reading
#print axioms real_excluded
#print axioms six_obstruction
end Concise.FieldModel.AngularRead
