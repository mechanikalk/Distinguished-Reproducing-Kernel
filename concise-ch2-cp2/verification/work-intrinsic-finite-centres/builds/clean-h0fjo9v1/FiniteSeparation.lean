import AxisEntry

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.FieldModel
open ClaudeModel ClaudeModel.Fld
open NativeIncidencePlane (Origin Radial Plus Times Inverse Opposite)
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.Continuity
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Fibres
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
namespace Escape

variable {P : Pt Extension → Pt Extension → Prop}

open Probes (Entries)
open Flow

/- Test two balls at a single common mark. We use Intersects only
   for the one-entry relation, so no simultaneous choice is needed. -/
theorem point_exclusion (eq : Equivalent Q P) (v : Nat → Ground)
    (n m : Nat) (late : n+1 ≤ m) (big : 4*(den (n+1)*den (n+1)) < m+1)
    (z : Pt Extension) (listed : z.1.re = v n)
    {a : Pt Extension} (ra : Radius P pe (realPt (num m)) a) :
    ¬ ∃ w, Ball P pe (realPt (sample (chooseDigit v) m)) w a ∧ Ball P pe z w a := by
  rintro ⟨w,hx,hz⟩
  have d := model_tests Extension
  have mob := twin_mobile (move_tests d eq) (gap_twin d eq (model_twin Extension))
  let U := fun j x => j = realPt (num m) ∧ x = realPt (sample (chooseDigit v) m)
  have hit : Intersects P pe U z := by
    rintro j mj x ⟨rfl,rfl⟩
    exact ⟨a,w,ra,hx,ball_reverse mob (radius_positive mob mj ra) hz⟩
  obtain ⟨b,h⟩ := meeting_square eq hit m _ ⟨rfl,rfl⟩
  rw [addA,listed] at h
  exact diagonal_step v n late big (sq_add sq_prod sq_prod) h

/- Every listed coordinate is excluded at all marks past a computable
   threshold. The proposed point need not be axial. -/
theorem eventually_disjoint (eq : Equivalent Q P) (v : Nat → Ground)
    (n : Nat) (z : Pt Extension) (listed : z.1.re = v n) :
    ∃ N : Nat, ∀ m : Nat, N ≤ m →
      ∃ a, Radius P pe (realPt (num m)) a ∧
        ¬ ∃ w, Ball P pe (realPt (sample (chooseDigit v) m)) w a ∧ Ball P pe z w a := by
  let d := den (n+1)
  refine ⟨4*(d*d)+(n+1),?_⟩
  intro m bound
  have late : n+1 ≤ m := Nat.le_trans (Nat.le_add_left _ _) bound
  have big : 4*(d*d) < m+1 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) bound)
  have tests := model_tests Extension
  have mob := twin_mobile (move_tests tests eq) (gap_twin tests eq (model_twin Extension))
  obtain ⟨a,ra,_⟩ := radius_exists mob (mark_num eq m)
  exact ⟨a,ra,point_exclusion eq v n m late big z listed ra⟩

#print axioms point_exclusion
#print axioms eventually_disjoint
end Escape
end Concise.FieldModel
