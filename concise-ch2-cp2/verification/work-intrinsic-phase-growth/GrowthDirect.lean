import GrowthLift

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.PhaseGrowth
open ClaudeModel ClaudeModel.Fld ClaudeModel.CycleForms
variable {F X : Type} [Fld F]
open ClaudeModel.RingFast

/-- A cubic reading at four fixed multiples determines the mixed
    entry, including its non-fixed part. -/
theorem cubic_four {u v : F}
    (p : ∀ t : F, t†=t → cu (𝟙+t*u)=cu (𝟙+t*v)) : u=v := by
  have f : (two : F)†=two := by rw [two,cjA,cj1]
  have read (a : F) :
      six*six*a = cu two * (cu (𝟙+𝟙*a) + -cu (𝟙+(-𝟙)*a)) +
        -(cu (𝟙+two*a) + -cu (𝟙+(-two)*a)) := by
    xring [six,two,three,cu]
  apply mul_cancel (mul_ne six_ne six_ne)
  rw [read,read v,p 𝟙 cj1,p (-𝟙) (by rw [cjN,cj1]),p two f,p (-two) (by rw [cjN,f])]

/-- Order-preserving symmetries of the cubic table preserve the
    uncubed Hermitian form on every ordered pair. -/
theorem direct_gram (g : Pt F → Pt F) (onto : ∀ z, ∃ w, g w=z)
    (keep : ∀ a b, compactPoint (g a) (g b) = compactPoint a b) (x y : Pt F) :
    h (g x) (g y) = h x y := by
  have gram (u v : Pt F) (fixed : (h u v)†=h u v) : h (g u) (g v) = h u v :=
    fixed_read fixed (keep u v) (congrArg Prod.fst (transport_negative g onto keep u v))
  have scale (t : F) (ft : t†=t) : g (sm t x) = sm t (g x) := by
    have q : h (g x) (g x) = h x x := gram x x (read_diag_fixed x)
    apply equality_of_gram
    · rw [gram _ _ (read_diag_fixed _), h_sm_left,h_sm_left,h_sm_right,h_sm_right,q]
    have d := gram (sm t x) x (by rw [h_sm_left,cjM,ft,read_diag_fixed])
    rw [h_sm_right,h_sm_right,d,h_sm_left,h_sm_left,q]
  apply cubic_four
  intro t ft
  have hit : cu (𝟙+h (g (sm t x)) (g y)) = cu (𝟙+h (sm t x) y) :=
    congrArg Prod.fst (keep (sm t x) y)
  rw [scale t ft,h_sm_left,h_sm_left] at hit
  exact hit

theorem direct_scale (g : Pt F → Pt F) (onto : ∀ z, ∃ w, g w=z)
    (keep : ∀ a b, compactPoint (g a) (g b) = compactPoint a b) (a : F) (x : Pt F) :
    g (sm a x) = sm a (g x) := by
  have eq := direct_gram g onto keep
  apply equality_of_gram
  · rw [eq,h_sm_left,h_sm_left,h_sm_right,h_sm_right,eq]
  rw [h_sm_right,h_sm_right,eq,h_sm_left,h_sm_left,eq]

def DirectLift (K : X → X → X) :=
  ∀ x, ∃ y, K y y = K x x ∧
    ∀ g : X → X, (∀ z, ∃ w, g w=z) → (∀ a b, K (g a) (g b) = K a b) →
      g (K x x) = K x x → g y=y

/-- Omitting reversal makes the test automatic in every model. -/
theorem direct_lift (F : Type) [Fld F] : DirectLift (compactPoint (F:=F)) := by
  intro x
  obtain ⟨z,hz⟩ := norm_witness x
  obtain ⟨a,_,na,d⟩ := diagonal_value x
  have value : z*Fld.inv a*a=z := by rw [mulA,mulC (Fld.inv a),mulI na,mul1]
  have shape : sm (z*Fld.inv a) (compactPoint x x) = (z,𝟘) := by
    rw [d]
    exact pair_eq value (mul_zero _)
  refine ⟨(z,𝟘),(diag_iff _ _).mpr ?_,?_⟩
  · exact Eq.trans (by fring [h] : h (z,𝟘) (z,𝟘) = z*z†) hz
  intro g onto keep base
  rw [← shape,direct_scale g onto keep,base]

#print axioms cubic_four
#print axioms direct_gram
#print axioms direct_scale
#print axioms DirectLift
#print axioms direct_lift
end Concise.FieldModel.PhaseGrowth
