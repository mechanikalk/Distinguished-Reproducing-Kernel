import EscapeRunBase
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

theorem radius_num (eq : Equivalent Q P) (n : Nat) {a : Pt Extension}
    (r : Radius P pe (realPt (num n)) a) : a = realPt (Fld.inv (num (n+1))) := by
  obtain ⟨k,add,mul⟩ := r
  have p := real_spine eq
  have plus := p.incidence.projective_plus p.moves
  have sum : k = realPt (num (n+1)) := (Seed.moves p.incidence p.moves).single p.origin
    ((plus _ _ _).mp add) (real_plus eq (num n) 𝟙)
  have nz : ¬ Origin P k := fun bad => Polar.no_return p
    (move_tests (model_tests Extension) eq).1.geometry.anchor (mark_num eq n) add bad
  have prod := real_times eq (num (n+1)) (Fld.inv (num (n+1)))
  rw [mulI (num_succ_ne n),← sum] at prod
  exact NativeIncidenceDiagram.PencilMoves.cancel_factor p.incidence.rays nz
    ((p.incidence.projective_times p.moves _ _ _).mp mul) prod

/- Each ball leaves one square. The parallelogram identity supplies
   the other two coordinates of the two-step error. -/
theorem two_step {F : Type} [Fld F] (u w a b x y c d r : F)
    (h : (u + -a)*(u + -a) + (w + -b)*(w + -b) + c*c = r)
    (k : (a + -x)*(a + -x) + (b + -y)*(b + -y) + d*d = r) :
    (x + -u)*(x + -u) + (y + -w)*(y + -w) +
      ((u + x + -(a+a))*(u + x + -(a+a)) + (w + y + -(b+b))*(w + y + -(b+b)) +
        (c+d)*(c+d) + (c + -d)*(c + -d)) = (𝟙+𝟙+𝟙+𝟙) * r := by
  calc
    _ = (𝟙+𝟙)*(((u + -a)*(u + -a) + (w + -b)*(w + -b) + c*c) +
        ((a + -x)*(a + -x) + (b + -y)*(b + -y) + d*d)) := by fring
    _ = _ := by rw [h,k]; fring

#print axioms radius_num
#print axioms two_step
end Escape
end Concise.FieldModel
