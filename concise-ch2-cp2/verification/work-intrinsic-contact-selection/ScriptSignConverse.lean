import ScriptSignCover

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


open Positive ReversalAxis
variable {D M N U V : X → X → Prop}

/-- Squaring a scalar also squares its norm. All products and
    adjoints here are graphs on the original point type. -/
theorem script_sign_norm_product (p : Spine Q e f o) (comm : Abelian Q e f)
    (xx : Times Q e f x x a) (adj : Adjoint Q e f a b) (prod : Times Q e f a b d) :
    ∃ c t, Adjoint Q e f x c ∧ Times Q e f x c t ∧ Times Q e f t t d := by
  obtain ⟨c,xc⟩ := adjoint_exists p (product_axes xx).1
  obtain ⟨u,cc⟩ := p.product xc.1 xc.1
  obtain rfl := adjoint_unique p adj (xc.product p xc xx cc)
  obtain ⟨t,xt⟩ := p.product xc.radial xc.1
  exact ⟨c,t,xc,xt,product_rectangle p comm xt xt xx cc prod⟩

theorem script_sign_unit_root (p : Spine Q e f o) (comm : Abelian Q e f)
    (xx : Times Q e f x x a) (unit : UnitFactor Q e f a) : UnitFactor Q e f x := by
  obtain ⟨b,ab,norm⟩ := unit
  obtain ⟨c,t,xc,xt,tt⟩ := script_sign_norm_product p comm xx ab norm
  have eq := ordered_heat_root_unique p comm ⟨_,_,xc,xt⟩ (unit_square p) tt (p.unit_left (.inl rfl))
  exact ⟨c,xc,eq ▸ xt⟩

theorem script_sign_fixed_root (p : Spine Q e f o) (comm : Abelian Q e f)
    (xx : Times Q e f x x a) (fa : Adjoint Q e f a a) :
    SquareValue Q e f a ∨ ∃ b, Plus Q e f a b o ∧ SquareValue Q e f b := by
  obtain ⟨u,aa⟩ := p.product fa.1 fa.1
  obtain ⟨c,t,xc,xt,tt⟩ := script_sign_norm_product p comm xx fa aa
  have st : SquareValue Q e f t := ⟨_,_,xc,xt⟩
  rcases (ordered_heat_square_sign p comm aa tt).mp rfl with eq|opp
  · exact .inl (eq.symm ▸ st)
  exact .inr ⟨t,opp,st⟩

/-- A single square-root test on all scalars forces both the
    direction condition and the sign condition. -/
theorem script_sign_from_squares (r : ReturnsAt K e f o)
    (roots : ∀ x, Radial (Links K) e x → ∃ y, Times (Links K) e f y y x) :
    positive_joint K := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  apply (positive_selection r).mpr
  constructor
  · apply (ordered_expansion r).mpr
    apply (ordered_central_iff r).mp
    apply (ordered_central_steps r).mpr
    intro c unit
    obtain ⟨y,yy⟩ := roots c unit.radial
    exact ⟨y,script_sign_unit_root p ab yy unit,yy⟩
  intro c fixed
  obtain ⟨y,yy⟩ := roots c fixed.1
  exact script_sign_fixed_root p ab yy fixed

#print axioms script_sign_norm_product
#print axioms script_sign_unit_root
#print axioms script_sign_fixed_root
#print axioms script_sign_from_squares
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
