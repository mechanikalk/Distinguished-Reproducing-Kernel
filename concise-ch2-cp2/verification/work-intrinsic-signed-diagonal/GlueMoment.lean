import GlueAverage
import GlueCubic

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionGlue
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
open SectionBalance
variable {F : Type} [Fld F] {A : (Pt F → F) → F} {a b : F}

theorem cross_reverse (cross : a†*b=𝟙) : b†*a=𝟙 := by
  have rev := congrArg Fld.conj cross
  rw [cjM,cjJ,cj1,mulC] at rev
  exact rev

theorem crossed_norms (cross : a†*b=𝟙) :
    Cone (a†*a) ∧ Cone (b†*b) ∧ (a†*a)*(b†*b)=𝟙 := by
  refine ⟨⟨a,mulC _ _⟩,⟨b,mulC _ _⟩,?_⟩
  calc
    _ = (a†*b)*(b†*a) := by fring
    _ = _ := by rw [cross,cross_reverse cross,mul1]

theorem crossed_unit (cross : a†*b=𝟙) : a†*a=𝟙 ↔ a=b := by
  have live : a†≠𝟘 := fun z => Fld.one_ne_zero (cross.symm.trans (by rw [z,zero_mul]))
  exact ⟨fun eq => mul_cancel live (eq.trans cross.symm),fun eq => by rw [←eq] at cross; exact cross⟩

/-- A crossed return also reproduces in the reverse direction. -/
theorem route_reverse (pos : Design.Positive A) (law : Design.AverageLaw compactPoint A)
    (keep : ∀ x y, route A (sm a) (sm b) x y = (compactPoint x y).1) :
    ∀ x y, route A (sm b) (sm a) x y = (compactPoint x y).1 :=
  (route_reproduces pos law b a).mpr (cross_reverse ((route_reproduces pos law a b).mp keep))

/-- For a reproducing pair, the sum of the two diagonal readings at the
    mark exceeds or equals the original doubled reading in the norm cone. -/
theorem route_excess (pos : Design.Positive A) (law : Design.AverageLaw compactPoint A)
    (cross : a†*b=𝟙) :
    Cone (route A (sm a) (sm a) pe pe + route A (sm b) (sm b) pe pe + -(cu two + cu two)) := by
  obtain ⟨ha,hb,rs⟩ := crossed_norms cross
  rw [route_formula pos law,route_formula pos law,h_pe,show (pe : Pt F).1=𝟙 from rfl,mul1,mul1]
  exact twin_excess ha hb rs

theorem route_mass (pos : Design.Positive A) (law : Design.AverageLaw compactPoint A)
    (cross : a†*b=𝟙) :
    route A (sm a) (sm a) pe pe + route A (sm b) (sm b) pe pe = cu two + cu two ↔ a=b := by
  obtain ⟨ha,hb,rs⟩ := crossed_norms cross
  rw [route_formula pos law,route_formula pos law,h_pe,show (pe : Pt F).1=𝟙 from rfl,mul1,mul1]
  exact (twin_mass ha hb rs).trans (crossed_unit cross)

/-- At the opposite mark only the sum is tested. Cancellation to zero
    already forces the two maps to coincide. -/
theorem route_zero (pos : Design.Positive A) (law : Design.AverageLaw compactPoint A)
    (cross : a†*b=𝟙) :
    route A (sm a) (sm a) pe (sm (-𝟙) pe) +
      route A (sm b) (sm b) pe (sm (-𝟙) pe) = 𝟘 ↔ a=b := by
  obtain ⟨ha,hb,rs⟩ := crossed_norms cross
  have probe : h (pe : Pt F) (sm (-𝟙) pe) = -𝟙 := by
    rw [h_sm_right,h_pe,cjN,cj1]
    exact mul1 _
  rw [route_formula pos law,route_formula pos law,probe,mul_neg,mul_neg,mul1,mul1]
  exact (twin_zero ha hb rs).trans (crossed_unit cross)

#print axioms cross_reverse
#print axioms crossed_norms
#print axioms crossed_unit
#print axioms route_reverse
#print axioms route_excess
#print axioms route_mass
#print axioms route_zero
end Concise.FieldModel.SectionGlue
