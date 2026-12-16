import AngularReadAdjoint

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d x y z : F}

open CycleForms

/-- Even without internal adjoint closure, the angular law supplies
    a nonzero rotation factor intertwining the two generators. -/
theorem skew_sample (p : Sampled S L) (h : Angular L) (u : ∀ z, S z → z*z† = 𝟙) :
    ∃ z, S z ∧ z + -z† ≠ 𝟘 ∧ (z + -z†)† = -(z + -z†) ∧
      (∀ v t, compact (sm (z + -z†) v) t = act (z + -z†) (boost v t)) ∧
      ∀ v w t, compact (sm (z + -z†) v) (boost w t) = boost v (compact (sm (z + -z†) w) t) := by
  obtain ⟨con,_,m,_⟩ := moments p h
  have ne : L (fun _ => 𝟙) ≠ L (fun z => z*z) := by
    rw [con,one_mul,m]
    exact mul_ne two_ne two_ne
  obtain ⟨z,sz,diff⟩ := separate p _ _ ne
  have sk : (z + -z†)† = -(z + -z†) := by
    rw [cjA,cjN,cjJ,neg_add_distrib,neg_neg,addC]
  refine ⟨z,sz,?_,sk,dual_rotation sk,shift sk⟩
  intro eq
  have f := neg_inj (neg_unique eq)
  exact diff ((u z sz).symm.trans (congrArg (fun y => z*y) f))

/-- Extract the unit from a pair of directions. The compact and signed
    charts are both preserved. The four-cycle is a conclusion. -/
theorem paired (p : Sampled S L) (h : Angular L) (u : ∀ z, S z → z*z† = 𝟙)
    (rep : ∃ a b c d : F, ∀ z, S z → z† = a + b*z + c*(z*z) + d*cu z)
    (sx : S x) :
    ∃ y, S y ∧
      let i := y*x†
      i*i = -𝟙 ∧ i† = -i ∧ i*x = y ∧ i*y = -x ∧ i*(-x) = -y ∧ i*(-y) = x ∧
      (∀ z, S z ↔ z=x ∨ z=y ∨ z = -x ∨ z = -y) ∧
      (∀ v t w, hh (boost v t) w = hh t (boost v w) ∧
        hh (compact (sm i v) t) w = -(hh t (compact (sm i v) w)) ∧
        hhMinus (boost v t) w = -(hhMinus t (boost v w)) ∧
        hhMinus (compact (sm i v) t) w = hhMinus t (compact (sm i v) w)) ∧
      (∀ v t, compact (sm i v) t = act i (boost v t)) ∧
      (∀ v w t, compact (sm i v) (compact (sm i w) t) = act (-𝟙) (boost v (boost w t))) ∧
      Compatible (sm i) ∧
      ∀ v w, compactPoint (sm i v) (sm i w) = compactPoint v w ∧
        chartInv (kkMinus (up (sm i v)) (up (sm i w))) = chartInv (kkMinus (up v) (up w)) := by
  obtain ⟨_,_,_,_,read⟩ := rep
  have common := adjoint_common p h u read x sx
  obtain ⟨y,sy,sq,sk⟩ := relative p h u sx common
  have step : y*x†*x = y := by rw [mulA,mulC x†,u x sx,mul1]
  obtain ⟨s,t,w⟩ := cyclic_step sq x
  rw [step] at s t w
  have good := (exact_iff (sm (y*x†))).mpr ⟨_,sq,sk,fun _ => rfl⟩
  refine ⟨y,sy,sq,sk,step,s,t,w,?_,fun v r l =>
    ⟨boost_self v r l,compact_skew _ r l,boost_skew_minus v r l,compact_self_minus _ r l⟩,
    dual_rotation sk,sign sq sk,good,both_tables good⟩
  intro z
  have all := (full p h u common z).trans (fourth_cases sq x z)
  rw [step] at all
  exact all

/-- Across all sample sets the one writable equality is equivalent
    to existence of a compatible direction map. No candidate family,
    direction count or phase occurs in the left side. -/
theorem writable_iff (F : Type) [Fld F] :
    (∃ (S : F → Prop) (L : (F → F) → F), Sampled S L ∧ Angular L ∧
      (∀ z, S z → z*z† = 𝟙) ∧ ∃ x, S x ∧ ∃ a b c d : F,
        a + b*x + c*(x*x) + d*cu x = 𝟙 ∧
        ∀ z, S z → z ≠ x → a + b*z + c*(z*z) + d*cu z = 𝟘) ↔
    ∃ d : Pt F → Pt F, Compatible d := by
  constructor
  · rintro ⟨S,L,p,h,u,x,sx,a,b,c,d,e,g⟩
    have common := isolated p h u sx (fun eq => one_ne_zero (e.symm.trans eq)) g
    obtain ⟨y,_,sq,sk⟩ := relative p h u sx common
    exact ⟨sm (y*x†),(exact_iff _).mpr ⟨_,sq,sk,fun _ => rfl⟩⟩
  rintro ⟨d,good⟩
  obtain ⟨i,sq,sk,_⟩ := (exact_iff d).mp good
  let S : F → Prop := fun t => t = 𝟙 ∨ t = -𝟙 ∨ t = i ∨ t = -i
  let L := rule 𝟙 (-𝟙) i (-i) 𝟙 𝟙 𝟙 𝟙
  have p : Sampled S L := by
    intro P pt add scale'
    exact add _ _ (add _ _ (add _ _ (scale' 𝟙 cj1 _ (pt 𝟙 (.inl rfl)))
      (scale' 𝟙 cj1 _ (pt (-𝟙) (.inr (.inl rfl)))))
      (scale' 𝟙 cj1 _ (pt i (.inr (.inr (.inl rfl))))))
      (scale' 𝟙 cj1 _ (pt (-i) (.inr (.inr (.inr rfl)))))
  have h : Angular L := by
    intro A B v w
    unfold L rule
    dsimp only
    rw [one_mul (cu _ * cu _),one_mul (cu _ * cu _),one_mul (cu _ * cu _),
      one_mul (cu _ * cu _),cj1,cneg,cjN,addA,addA]
    exact ClaudeModel.ph3 sq sk A B v w
  have u : ∀ z, S z → z*z† = 𝟙 := by
    rintro z (rfl|rfl|rfl|rfl)
    · xring
    · xring
    · rw [sk,mul_neg,sq,neg_neg]
    rw [cjN,neg_mul,mul_neg,neg_neg,sk,mul_neg,sq,neg_neg]
  refine ⟨S,L,p,h,u,(adjoint_iff_single p h u).mp ⟨𝟘,𝟘,𝟘,𝟙,?_⟩⟩
  rintro z (rfl|rfl|rfl|rfl)
  · xring [cu]
  · xring [cu]
  · unfold cu
    rw [sk,sq]
    xring
  unfold cu
  rw [cjN,sk,show -i*(-i) = i*i by xring,sq]
  xring

#print axioms skew_sample
#print axioms paired
#print axioms writable_iff
end Concise.FieldModel.AngularRead
