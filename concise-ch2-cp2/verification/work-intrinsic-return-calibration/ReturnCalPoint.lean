import ReturnCalFamily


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

/-- Existence of the bisector witness is exactly the pointwise thermal response. -/
theorem ca_point (r : ReturnsAt K e f o) (x : X) :
    (∃ y t, ca_leg K o x y t) ↔ ∃ w, Temperature.Response K e f x 3 2 w := by
  refine ⟨fun ⟨_,_,leg⟩ => ca_heat r leg,?_⟩
  intro heat
  obtain ⟨u,D,g,xu,dir⟩ := r.rawOrient x
  have m := (r.coupled_iff D).mp g
  have p := r.spine
  have ru := (p.aligned_axis u).mp dir
  rcases p.split ru with hz|nu
  · have xo := p.pin (((Transport.links m).origin xu).mpr hz)
    subst x
    have h := ((dg_read r).1 o e).mpr rfl
    exact ⟨o,e,r.1.1 o,r.1.1 o,e,h,h⟩
  obtain ⟨j,_,xx,_⟩ := rises r x
  have uu := (m.2.2 xu xu j).mp xx
  have hu := (ordered_heat_cell r uu).mpr ((ordered_heat_cell r xx).mp heat)
  obtain ⟨a,_,t,ra,⟨c,d,cd,k⟩,_,all⟩ := ca_family r ru nu hu
  obtain ⟨v,gv⟩ := p.incidence.make p.moves ra cd.radial
  obtain ⟨y,yv⟩ := m.2.1 v
  exact ⟨y,t,(ca_carry r m xu yv).mpr (all v c d gv cd k)⟩

/-- Every point can be oriented onto the same axis. -/
theorem ca_axial_iff (r : ReturnsAt K e f o) :
    (∀ x, Radial (Links K) e x → ∃ y t, ca_leg K o x y t) ↔
      ∀ x, ∃ y t, ca_leg K o x y t := by
  constructor
  · intro h x
    exact (ca_point r x).mpr ((ordered_heat_axis r).mp
      (fun u ru => (ca_point r u).mp (h u ru)) x)
  exact fun h x _ => h x

#print axioms ca_point
#print axioms ca_axial_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
