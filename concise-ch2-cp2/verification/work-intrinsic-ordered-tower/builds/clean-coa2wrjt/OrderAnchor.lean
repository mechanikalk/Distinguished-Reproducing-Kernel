import OrderSqueeze
import OrderMeet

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
open Probes (Entries)
open MotionTest RankTest SymmetryTest ReflectionTest OrbitTest ExtensionTest
namespace Mesh
variable {F : Type} [Fld F]

/- Natural bounds rule out every nonzero infinitesimal by bounding
   the reciprocal, then testing the very next natural mark. -/
theorem no_small (fix : ∀ x : F, x†=x)
    (bound : ∀ x : F, ∃ n, Square (count F n + -x)) (x : F) (p : Square x)
    (small : ∀ n, Square (𝟙 + -(count F n * x))) : x=𝟘 := by
  rcases Fld.dec x 𝟘 with z|nz
  · exact z
  obtain ⟨n,above⟩ := bound (Fld.inv x)
  have high := sq_mul p above
  have h := sq_add fix high (small (n+1))
  apply sq_cancel fix p h
  change x+(x*(count F n + -Fld.inv x)+(𝟙 + -((count F n+𝟙)*x)))=𝟘
  calc
    _ = 𝟙 + -(x*Fld.inv x) := by fring
    _ = 𝟘 := by rw [mulI nz,addN]

theorem single_unit (fix : ∀ x : F, x†=x)
    (bound : ∀ x : F, ∃ n, Square (count F n + -x)) :
    letI := Cplx.field fix
    ∀ {P : Pt (Cplx F) → Pt (Cplx F) → Prop}, Equivalent Q P →
      ∀ x, Intersects P pe (Basis.Still P pe pe) x → x=pe := by
  letI := Cplx.field fix
  intro P eq x hit
  have small : ∀ n, Square (𝟙 + -(count F n *
      ((x.1.re + -𝟙)*(x.1.re + -𝟙) + x.1.im*x.1.im))) := by
    intro n
    obtain ⟨a,h⟩ := meeting_square fix eq hit (4*n) 𝟙 ⟨mark_count fix eq _,rfl⟩
    exact (narrow fix (Nat.lt_succ_self _) sq_prod h).1
  have z := no_small fix bound _ (sq_add fix sq_prod sq_prod) small
  have eqn : (x.1.re + -𝟙)*(x.1.re + -𝟙)† + x.1.im*x.1.im†=𝟘 := by
    rw [fix,fix]
    exact z
  obtain ⟨re,im⟩ := Fld.aniso _ _ eqn
  exact meeting_unit fix eq hit (add_right_cancel (re.trans (addN _).symm)) im

#print axioms single_unit
#print axioms no_small
end Mesh
end Concise.FieldModel
