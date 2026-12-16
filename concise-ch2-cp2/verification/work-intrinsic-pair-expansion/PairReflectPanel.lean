import PairReflectScale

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


theorem px_class (r : ReturnsAt K e f o)
    (ab : Times (Links K) e f a b x) (cd : Times (Links K) e f c d y) :
    JointPanel K e f o a b c d ↔ x=y := by
  obtain ⟨p,_,comm,_⟩ := geometry r
  exact (joint_panel p r.1 a b c d).trans
    ((pencil_panel p a b c d).trans (panel_class p comm ab cd))

/-- Multiplication by d occurs on both sides of the observed
    equality. The cancellation argument needs only a nonzero d. -/
theorem px_cancel (r : ReturnsAt K e f o) (gi : Grid (Links K) e f o d i)
    (ni : ¬ Origin (Links K) i) (nd : ¬ Origin (Links K) d)
    (ra : Radial (Links K) e a) (rb : Radial (Links K) e b) (rc : Radial (Links K) e c) :
    JointPanel K e i o a b c e ↔ JointPanel K e f o a b c e := by
  have p := r.spine
  obtain ⟨j,bd⟩ := p.product rb gi.2.1
  obtain ⟨x,ab⟩ := p.product ra rb
  obtain ⟨y,cd⟩ := p.product rc gi.2.1
  obtain ⟨w,aj⟩ := p.product ra (product_axis bd)
  have xd := p.associate ab bd aj
  refine (px_panel_scale p gi ni bd a c).trans ((px_class r aj cd).trans
    (Iff.trans ?_ (px_class r ab (p.unit_right rc)).symm))
  exact ⟨fun wy => p.cancel_right nd (wy ▸ xd) cd,
    fun xc => p.incidence.rays.single (xc ▸ xd) cd⟩

theorem px_panel (r : ReturnsAt K e f o) (gi : Grid (Links K) e f o d i)
    (ni : ¬ Origin (Links K) i) (nd : ¬ Origin (Links K) d) (a b c : X) :
    JointPanel K e i o a b c e ↔ JointPanel K e f o a b c e := by
  constructor
  · intro h
    obtain ⟨_,_,_,_,gx,gy,gu,_⟩ := id h
    exact (px_cancel r gi ni nd gx.1 gy.2.1 gu.1).mp h
  intro h
  obtain ⟨_,_,_,_,gx,gy,gu,_⟩ := id h
  exact (px_cancel r gi ni nd gx.1 gy.2.1 gu.1).mpr h

theorem px_track (r : ReturnsAt K e f o) (gi : Grid (Links K) e f o d i)
    (ni : ¬ Origin (Links K) i) (nd : ¬ Origin (Links K) d) (a b z t : X) :
    JointTrack K e i o a b z t ↔ JointTrack K e f o a b z t := by
  have p := px_panel r gi ni nd
  exact ⟨fun h P init step => h P init (fun _ _ _ _ k l m =>
    step _ _ _ _ k ((p _ _ _).mp l) ((p _ _ _).mp m)),
    fun h P init step => h P init (fun _ _ _ _ k l m =>
      step _ _ _ _ k ((p _ _ _).mpr l) ((p _ _ _).mpr m))⟩

#print axioms px_class
#print axioms px_cancel
#print axioms px_panel
#print axioms px_track
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
