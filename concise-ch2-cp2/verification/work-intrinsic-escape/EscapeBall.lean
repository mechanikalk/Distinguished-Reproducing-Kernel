import EscapeBallCore
import EscapeBallScale
import EscapeSquares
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

/- At every supplied sample the two balls admit a common endpoint.
   Their slack and the two coordinates of the parallelogram difference
   account for all four squares in the estimate. -/
theorem meeting_bound (eq : Equivalent Q P) {U : Pt Extension → Pt Extension → Prop}
    {x : Pt Extension} (hit : Intersects P pe U x) (n : Nat) (u : Ground)
    (sample : U (realPt (num n)) (realPt u)) :
    ∃ a b c d : Ground, (x.1.re + -u)*(x.1.re + -u) + (x.1.im*x.1.im) +
      (a*a + b*b + c*c + d*d) = (𝟙+𝟙+𝟙+𝟙) * Fld.inv (num (n+1)) := by
  obtain ⟨a,v,rad,h,k⟩ := hit _ (mark_num eq n) _ sample
  obtain rfl := radius_num eq n rad
  have sq := sq_inv (sq_num (n+1)) (num_succ_ne n)
  obtain ⟨c,hc⟩ := ball_gap eq sq h
  obtain ⟨d,hd⟩ := ball_gap eq sq k
  have t := two_step u 𝟘 v.1.re v.1.im x.1.re x.1.im c d _ hc hd
  rw [neg_zero,add0] at t
  exact ⟨_,_,_,_,t⟩

theorem meeting_square (eq : Equivalent Q P) {U : Pt Extension → Pt Extension → Prop}
    {x : Pt Extension} (hit : Intersects P pe U x) (n : Nat) (u : Ground)
    (sample : U (realPt (num n)) (realPt u)) :
    ∃ a : Ground, (x.1.re + -u)*(x.1.re + -u) + (x.1.im*x.1.im) +
      a*a = (𝟙+𝟙+𝟙+𝟙) * Fld.inv (num (n+1)) := by
  obtain ⟨a,b,c,d,h⟩ := meeting_bound eq hit n u sample
  have s : IsSquare (a*a + b*b + c*c + d*d) :=
    sq_add (sq_add (sq_add sq_prod sq_prod) sq_prod) sq_prod
  obtain ⟨t,v⟩ := s
  exact ⟨t,by rw [v,h]⟩

#print axioms meeting_bound
#print axioms meeting_square
end Escape
end Concise.FieldModel
