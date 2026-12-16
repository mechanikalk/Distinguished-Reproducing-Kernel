import EscapeBall
import EscapeNarrow
import EscapeCone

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

theorem meeting_tight (eq : Equivalent Q P)
    {U : Pt Extension → Pt Extension → Prop} {x : Pt Extension}
    (hit : Intersects P pe U x) {u : Ground} {m k : Nat}
    (atM : U (realPt (num m)) (realPt u)) (p : 4*k < m+1) :
    IsSquare (𝟙 + -(num k * ((x.1.re + -u)*(x.1.re + -u) + x.1.im*x.1.im))) := by
  obtain ⟨t,g⟩ := meeting_square eq hit m u atM
  exact (narrow p sq_prod g).1

/- The constructed table already has a unique stationary unit even
   though it fails the separate existence and coverage tests. -/
theorem arch_unit (C : Ground → Prop) (liftSq : ∀ {x}, IsSquare x → C x)
    (arch : ∀ x, C x → (∀ n, C (𝟙 + -(num n * x))) → x = 𝟘) (eq : Equivalent Q P) (x : Pt Extension)
    (hit : Intersects P pe (Basis.Still P pe pe) x) : x=pe := by
  have norm := sq_add (sq_prod (x:=x.1.re + -𝟙)) (sq_prod (x:=x.1.im))
  have zero := arch _ (liftSq norm) (fun n => liftSq
    (meeting_tight eq hit (m:=4*n) (u:=𝟙) ⟨mark_num eq _,rfl⟩ (Nat.lt_succ_self _)))
  obtain ⟨r,i⟩ := Fld.aniso (x.1.re + -𝟙) x.1.im zero
  exact meeting_unit eq hit (add_right_cancel (r.trans (addN _).symm)) i

theorem stationary_unit (eq : Equivalent Q P) (x : Pt Extension)
    (hit : Intersects P pe (Basis.Still P pe pe) x) : x=pe :=
  arch_unit cone square_cone cone_arch eq x hit

#print axioms arch_unit
#print axioms meeting_tight
#print axioms stationary_unit
end Escape
end Concise.FieldModel
