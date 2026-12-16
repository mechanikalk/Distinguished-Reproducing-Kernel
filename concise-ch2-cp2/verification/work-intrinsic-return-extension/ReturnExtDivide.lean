import ReturnExtPositive


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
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
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

/-- The squared size of a live scalar determines a unitary
    quotient as soon as a positive root has been exhibited. -/
theorem ex_divide (r : ReturnsAt K e f o)
    (na : ¬ Origin (Links K) a) (ax : Adjoint (Links K) e f a x)
    (ay : Times (Links K) e f a x y)
    (sb : SquareValue (Links K) e f b) (bb : Times (Links K) e f b b y) :
    ¬ Origin (Links K) b ∧ ∃ d, UnitFactor (Links K) e f d ∧ Times (Links K) e f d b a := by
  obtain ⟨p,_,comm,_⟩ := geometry r
  have fix := norm_square_fixed p sb
  have ny := (diagonal_live p (line_pair p ax.radial ax ay)).mp na
  have nb := (diagonal_live p (line_pair p fix.radial fix bb)).mpr ny
  obtain ⟨d,rd,db,_⟩ := p.divide_right fix.radial nb ax.radial
  obtain ⟨u,du⟩ := adjoint_exists p rd
  obtain ⟨v,bu⟩ := p.product fix.1 du.1
  have eq := adjoint_unique p (du.product p fix db bu) ax
  subst v
  obtain ⟨w,dw⟩ := p.product rd du.1
  have wy := product_rectangle p comm dw bb db (comm bu) ay
  have we := p.cancel_right ny wy (p.unit_left (product_axis bb))
  exact ⟨nb,d,⟨u,du,we ▸ dw⟩,db⟩

theorem ex_polar (r : ReturnsAt K e f o) (ra : Radial (Links K) e a)
    (na : ¬ Origin (Links K) a) (heat : ∀ x, ∃ w, Temperature.Response K e f x 3 2 w) :
    ∃ b d, SquareValue (Links K) e f b ∧ ¬ Origin (Links K) b ∧
      UnitFactor (Links K) e f d ∧ Times (Links K) e f d b a := by
  obtain ⟨x,ax⟩ := adjoint_exists r.spine ra
  obtain ⟨y,ay⟩ := r.spine.product ra ax.1
  obtain ⟨b,sb,bb⟩ := ordered_heat_roots r (fun z _ => heat z) y ⟨a,x,ax,ay⟩
  obtain ⟨nb,d,ud,db⟩ := ex_divide r na ax ay sb bb
  exact ⟨b,d,sb,nb,ud,db⟩

#print axioms ex_divide
#print axioms ex_polar
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
