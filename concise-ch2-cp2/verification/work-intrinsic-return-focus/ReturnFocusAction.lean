import ReturnFocusTrace
import ReturnFocusGeometry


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

theorem fc_exact (g : ir_base Q e o) (c : sc_cycle Q e o)
    (m : sc_pair Q M N) (ea : M e a) (xz : M x z) (h : fc_trace Q e a x y) :
    SameRow Q y z := by
  obtain ⟨zero,ne,loc,step,_⟩ := fc_prepare (fc_local_of g c)
  obtain ⟨f,nf,ef⟩ := sx_live ne loc.1
  exact fc_trace_unique g.1 zero ne (sx_reverse g.1 zero step ef nf).2
    (fun _ => ct_partner loc) m ea xz h

theorem fc_aligned (r : SameRow Q x y) : Aligned Q a x ↔ Aligned Q a y :=
  ⟨fun ⟨z,rz,h⟩ => ⟨z,rz,fun t => (h t).trans (r t)⟩,
    fun ⟨z,rz,h⟩ => ⟨z,rz,fun t => (h t).trans (r t).symm⟩⟩

theorem fc_line (g : ir_base Q e o) (c : sc_cycle Q e o)
    (m : sc_pair Q M N) (ea : M e a) : LineMotion Q (fc_trace Q e a) := by
  refine ⟨fun x => (m.1.1 x).imp fun _ h => fc_trace_of m ea h,
    fun y => (m.1.2.1 y).imp fun _ h => fc_trace_of m ea h,?_⟩
  intro x y xy k
  obtain ⟨z,xz⟩ := m.1.1 x
  exact (m.1.2.2 xz k).trans (fc_aligned (fc_exact g c m ea xz xy)).symm

/-- Every paired motion admits representatives specified entirely
    by the images of one point. The new relations include all the
    original arrows and preserve the comparisons for all names. -/
theorem fc_pair (g : ir_base Q e o) (c : sc_cycle Q e o)
    (m : sc_pair Q M N) (ea : M e a) (eb : N e b) :
    sc_pair Q (fc_trace Q e a) (fc_trace Q e b) := by
  have n := sc_swap g.1 m
  refine ⟨fc_line g c m ea,fc_line g c n eb,?_⟩
  intro x y u v xu yv
  obtain ⟨i,xi⟩ := m.1.1 x
  obtain ⟨j,yj⟩ := n.1.1 y
  have ui := fc_exact g c m ea xi xu
  have vj := fc_exact g c n eb yj yv
  exact (m.2.2 xi yj).trans ⟨fun ij => (ui v).mpr
    (g.1 _ _ ((vj i).mpr (g.1 _ _ ij))),fun uv =>
    g.1 _ _ ((vj i).mp (g.1 _ _ ((ui v).mp uv)))⟩

theorem fc_enlarge {P T : X → X → Prop}
    (f : ∀ {x y}, M x y → P x y) (g : ∀ {x y}, N x y → T x y)
    {C : X → X → Prop} (d : ∀ {x y}, D x y → C x y)
    (h : rs_edge Q M N D) : rs_edge Q P T C := by
  obtain ⟨x,y,z,w,xy,⟨i,xi,iz⟩,⟨j,yj,jw⟩,zw⟩ := h
  exact ⟨x,y,z,w,xy,⟨i,f xi,d iz⟩,⟨j,d yj,g jw⟩,zw⟩

#print axioms fc_exact
#print axioms fc_aligned
#print axioms fc_line
#print axioms fc_pair
#print axioms fc_enlarge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
