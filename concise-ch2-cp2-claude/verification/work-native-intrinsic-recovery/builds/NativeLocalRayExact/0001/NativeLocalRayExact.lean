import NativeLocalRay

/-! A vertical target compares the two heights directly. The
horizontal positions of these heights are already settled by ray
normalization. The origin does not admit an incoming incidence. -/
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeIncidenceDiagram.LeanPencils
open NativeIncidencePlane (Grid)
open NativeCompletedScalarAlgebra
variable {X : Type} {Q : X → X → Prop} {e f : X} {s : Scalar → X}
  {a b c d : Scalar} {x y : X}
variable (p : LeanPencils Q e f) (sct : Projection Q e f) (h : AxisData Q e f s)
include p sct h

theorem exact_grid (hx : Grid Q e f (s a) (s b) x) (hy : Grid Q e f (s c) (s d) y) :
    Q x y ↔ 1+(a*star c+b*star d)=0 := by
  refine ⟨fun he => ?_,p.lower h hx hy⟩
  by_cases hc : c=0
  · subst c
    obtain ⟨z,hz⟩ := h.make b a
    have edge := (p.vertical_probe hx hz h.zero (p.axis h d) hy).mpr he
    have hd : d≠0 := by
      rintro rfl
      exact h.zero _ (p.reverse _ _ (h.radial _) edge)
    have horiz := p.upper sct h (p.axis h b) (p.axis h d) hd edge
    rw [star_zero]
    grind only
  · exact p.upper sct h hx hy hc he

#print axioms exact_grid
end Concise.NativeIncidenceDiagram.LeanPencils
