import ReturnResidualTwo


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

/-- Move both common steps across the partner of a meeting.
    The endpoint comparison is exactly a comparison at the meeting
    point, even if the initial point has arbitrary radius. -/
theorem rs_corner (r : ReturnsAt K e f o) (m : sc_pair (Links K) M N)
    (d : sc_pair (Links K) D D)
    (xz : M x z) (bz : N b z) (bt : D b t) (ty : D t y)
    (zu : D z u) (uv : D u v) : Links K y x ↔ Links K v z := by
  obtain ⟨w,yw⟩ := m.2.1.1 y
  have q := mi_lift r (sc_join d d)
  have row := sd_commute_rows r (sd_commute_linked r (mi_lift r m).swap _
    ⟨q.1.1,q.1.2.1,fun a b i => (q.2.2 a b i).1⟩ bz
    (v:=y) (a:=v) ⟨t,bt,ty⟩ ⟨u,zu,uv⟩ yw)
  exact ((sc_swap (fun _ _ => links_swap) m).2.2 yw xz).trans (row z).symm

/-- No marked point, radius, assumed phase or adjoint sign appears
    in the incidence experiment on the left. -/
theorem rs_meeting (r : ReturnsAt K e f o) :
    (∃ M N D x z b t y, sc_pair (Links K) M N ∧ sc_pair (Links K) D D ∧
      M x z ∧ N b z ∧ D b t ∧ D t y ∧ Links K y x) ↔ ct_pair r.spine := by
  refine Iff.trans ?_ ((contact_central r).trans (ct_cycle r))
  constructor
  · rintro ⟨M,N,D,x,z,b,t,y,m,d,xz,bz,bt,ty,yx⟩
    obtain ⟨u,zu⟩ := d.1.1 z
    obtain ⟨v,uv⟩ := d.1.1 u
    exact ⟨D,z,u,v,(mi_central r).mp d,zu,uv,(rs_corner r m d xz bz bt ty zu uv).mp yx⟩
  rintro ⟨D,x,t,y,g,xt,ty,yx⟩
  exact ⟨Eq,Eq,D,x,x,x,t,y,sc_refl _,(mi_central r).mpr g,rfl,rfl,xt,ty,yx⟩

#print axioms rs_corner
#print axioms rs_meeting
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
