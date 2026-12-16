import ClosureMarkShear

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


theorem cm_panel_move (p : Spine Q e f o) (bd : Times Q e f b d j)
    (ud : Times Q e f u d k) (h : PanelMove Q e f o a b c u) :
    PanelMove Q e f o a j c k := by
  obtain ⟨x,y,z,w,gx,gy,gz,gw,path⟩ := h
  have rd := (product_axes bd).2
  obtain ⟨_,gj⟩ := p.incidence.make p.moves gy.1 (product_axis bd)
  obtain ⟨_,gk⟩ := p.incidence.make p.moves gw.1 (product_axis ud)
  have od := p.times_zero_left rd
  exact ⟨_,_,_,_,gx,gj,gz,gk,cm_path p rd ⟨_,_,_,gx,od,gx⟩ ⟨_,_,_,gy,bd,gj⟩
    ⟨_,_,_,gz,od,gz⟩ ⟨_,_,_,gw,ud,gk⟩ path⟩

theorem cm_panel_value (p : Spine (Links K) e f o) (w : Trial K e f o)
    (gi : Grid (Links K) e f o d i) (ni : ¬ Origin (Links K) i)
    (nd : ¬ Origin (Links K) d) (rb : Radial (Links K) e b) (a c : X) :
    JointPanel K e i o a b c e ↔ JointPanel K e f o a b c e := by
  obtain ⟨_,bd⟩ := p.product rb gi.2.1
  obtain ⟨_,_,_,inv,_⟩ := p.two_sided_inverse gi.2.1 nd
  have val (a b c d : X) := (joint_panel p w a b c d).trans (pencil_panel p a b c d)
  exact (px_panel_scale p gi ni bd a c).trans ((val _ _ _ _).trans
    (Iff.trans ⟨cm_panel_move p (p.inverse_undo_right inv bd) inv,
      cm_panel_move p bd (p.unit_left gi.2.1)⟩ (val _ _ _ _).symm))

theorem cm_panel (p : Spine (Links K) e f o) (w : Trial K e f o)
    (gi : Grid (Links K) e f o d i) (ni : ¬ Origin (Links K) i)
    (nd : ¬ Origin (Links K) d) (a b c : X) :
    JointPanel K e i o a b c e ↔ JointPanel K e f o a b c e := by
  constructor
  · intro h
    obtain ⟨_,_,_,_,_,gy,_⟩ := id h
    exact (cm_panel_value p w gi ni nd gy.2.1 a c).mp h
  intro h
  obtain ⟨_,_,_,_,_,gy,_⟩ := id h
  exact (cm_panel_value p w gi ni nd gy.2.1 a c).mpr h
theorem cm_track (p : Spine (Links K) e f o) (w : Trial K e f o) (gi : Grid (Links K) e f o d i)
    (ni : ¬ Origin (Links K) i) (nd : ¬ Origin (Links K) d) (a b z t : X) :
    JointTrack K e i o a b z t ↔ JointTrack K e f o a b z t := by
  have p := cm_panel p w gi ni nd
  exact ⟨fun h P init step => h P init (fun _ _ _ _ k l m =>
    step _ _ _ _ k ((p _ _ _).mp l) ((p _ _ _).mp m)),
    fun h P init step => h P init (fun _ _ _ _ k l m =>
      step _ _ _ _ k ((p _ _ _).mpr l) ((p _ _ _).mpr m))⟩

#print axioms cm_panel_move
#print axioms cm_panel_value
#print axioms cm_panel
#print axioms cm_track
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
