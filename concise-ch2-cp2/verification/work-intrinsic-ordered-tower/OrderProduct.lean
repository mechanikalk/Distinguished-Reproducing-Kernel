import OrderBase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Concise.FieldModel.Ordered
open Base
open Quadratic (norm)
variable {F : Type} [Base F]

/- If u is nonnegative and its square dominates that of v, then
   the sum is nonnegative even when v has the other sign. -/
theorem prod_dominates (s : Total F) {u v : F} (hu : pos u)
    (gap : pos (u*u + -(v*v))) : pos (u+v) := by
  rcases s.total (u+v) with h | h
  · exact h
  have sub : pos (u + -v) := by
    rw [show u + -v = (u+u) + -(u+v) by bring_nf]
    exact pos_add _ _ (pos_add _ _ hu hu) h
  have z : u*u + -(v*v) = 𝟘 :=
    pos_cancel _ _ gap (s.mul sub h)
      (show (u*u + -(v*v)) + (u + -v) * -(u+v) = 𝟘 by bring_nf)
  rcases Quadratic.same_square (Quadratic.sub_zero z) with same | opp
  · rw [← same]
    exact pos_add _ _ hu hu
  rw [opp,neg_add]
  exact (zero_mul (𝟘 : F)) ▸ pos_square (𝟘 : F)

theorem prod_cross (s : Total F) (D : Rad F) {a b c d : F}
    (pa : pos a) (na : pos (norm D.d a b)) (pd : pos d) (nd : pos (-norm D.d c d)) :
    pos (a*d+b*c) := by
  apply prod_dominates s (s.mul pa pd)
  rw [show a*d*(a*d) + -(b*c*(b*c)) =
    norm D.d a b * (d*d) + (b*b) * -norm D.d c d by bring_nf [norm]]
  exact pos_add _ _ (s.mul na (pos_square d)) (s.mul (pos_square b) nd)

/- Norms multiply. Equal signs make the constant coordinate
   decisive, opposite signs make the root coefficient decisive. -/
theorem cone_mul (s : Total F) (D : Rad F) {a b c d : F} :
    Cone D a b → Cone D c d → Cone D (a*c + D.d*(b*d)) (a*d+b*c) := by
  have factor : norm D.d (a*c + D.d*(b*d)) (a*d+b*c) =
      norm D.d a b * norm D.d c d := by bring_nf [norm]
  unfold Cone
  rw [factor]
  rintro (⟨pa,na⟩|⟨pb,nb⟩) (⟨pc,nc⟩|⟨pd,nd⟩)
  · refine .inl ⟨prod_dominates s (s.mul pa pc) ?_,s.mul na nc⟩
    rw [show a*c*(a*c) + -(D.d*(b*d)*(D.d*(b*d))) =
      norm D.d a b * (c*c) + D.d*(b*b) * norm D.d c d by bring_nf [norm]]
    exact pos_add _ _ (s.mul na (pos_square c)) (s.mul (s.mul D.nd (pos_square b)) nc)
  · refine .inr ⟨prod_cross s D pa na pd nd,?_⟩
    rw [← mul_neg]
    exact s.mul na nd
  · refine .inr ⟨?_,?_⟩
    · rw [show a*d + b*c = c*b + d*a by bring_nf]
      exact prod_cross s D pc nc pb nb
    rw [← neg_mul]
    exact s.mul nb nc
  · refine .inl ⟨?_,?_⟩
    · rw [addC]
      apply prod_dominates s (s.mul D.nd (s.mul pb pd))
      rw [show D.d*(b*d)*(D.d*(b*d)) + -(a*c*(a*c)) =
        -norm D.d a b * (c*c) + D.d*(b*b) * -norm D.d c d by bring_nf [norm]]
      exact pos_add _ _ (s.mul nb (pos_square c)) (s.mul (s.mul D.nd (pos_square b)) nd)
    have hp := s.mul nb nd
    rw [neg_mul,mul_neg,neg_neg] at hp
    exact hp

#print axioms prod_dominates
#print axioms prod_cross
#print axioms cone_mul
end Concise.FieldModel.Ordered

