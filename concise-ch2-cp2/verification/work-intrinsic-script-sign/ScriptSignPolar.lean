import ScriptSignAlgebra

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power)
open Positive

/-- The diagonal test alone factors every axial label into a unit
    and a represented radius. At zero we may take the unit itself. -/
theorem script_sign_polar (r : ReturnsAt K e f o) (ladder : positive_ladder K e)
    (x : X) (rx : Radial (Links K) e x) :
    ∃ u d, UnitFactor (Links K) e f u ∧ SquareValue (Links K) e f d ∧
      Times (Links K) e f u d x := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  rcases p.split rx with zero|nx
  · have eq := p.pin zero
    subst x
    exact ⟨e,o,⟨e,adjoint_unit p,p.unit_left (.inl rfl)⟩,
      ⟨o,o,adjoint_zero p,p.times_zero_left rx⟩,p.unit_left rx⟩
  obtain ⟨y,xy⟩ := adjoint_exists p rx
  obtain ⟨a,prod⟩ := p.product rx xy.1
  have heat := (positive_ladder_iff r).mp ladder
  obtain ⟨d,sd,dd⟩ := ordered_heat_roots r (fun z _ => heat z) a ⟨x,y,xy,prod⟩
  have fd := norm_square_fixed p sd
  have na := p.product_nonzero nx (xy.live p nx) prod
  have nd : ¬ Origin (Links K) d := by
    intro zero
    obtain rfl := p.pin zero
    exact na ((p.incidence.rays.single dd (p.times_zero_left fd.1)).symm ▸ p.origin)
  obtain ⟨u,ru,ud,_⟩ := p.divide_right fd.1 nd rx
  obtain ⟨v,uv⟩ := adjoint_exists p ru
  obtain ⟨_,vd⟩ := p.product uv.1 fd.1
  obtain rfl := adjoint_unique p (uv.product p fd ud (ab vd)) xy
  obtain ⟨_,mul⟩ := p.product ru uv.1
  have one := p.cancel_right na (product_rectangle p ab mul dd ud vd prod)
    (p.unit_left (product_axis prod))
  exact ⟨u,d,⟨v,uv,one ▸ mul⟩,sd,ud⟩

/-- Halve the unit motion and take a fixed square root of the
    represented radius. Their product squares to the original label. -/
theorem script_sign_all_squares (r : ReturnsAt K e f o) (joint : positive_joint K)
    (x : X) (rx : Radial (Links K) e x) : ∃ y, Times (Links K) e f y y x := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  obtain ⟨u,d,unit,sd,ud⟩ := script_sign_polar r ((positive_joint_iff r).mp joint).2 x rx
  have growth := (ordered_expansion r).mp ((positive_selection r).mp joint).1
  obtain ⟨b,fb,bb⟩ := growth.1 d sd
  obtain ⟨v,un,vv⟩ := (ordered_central_steps r).mp ((ordered_central_iff r).mpr growth) u unit
  obtain ⟨y,vb⟩ := p.product un.radial fb.1
  exact ⟨y,product_rectangle p ab vb vb vv bb ud⟩

#print axioms script_sign_polar
#print axioms script_sign_all_squares
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
