import ReturnResidualSolution
import ReturnResidualModels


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

open NativeIncidencePlane (AddPoint Corner)
variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop}
variable {E F O A B C U V W : Y}

/-- Moving a grid between row presentations requires choosing the
    radial witness relative to the image of its own corner. -/
theorem fc_grid (g : Bridge Q R G) (de : G e E) (df : G f F)
    (da : Axial Q e R E G a A) (db : Axial Q e R E G b B) (dx : G x U)
    (grid : Grid Q e f a b x) : Grid R E F A B U := by
  obtain ⟨_,_,ax,k,w,ck,rw,bw,xw⟩ := grid
  obtain ⟨_,dk⟩ := g.left k
  obtain ⟨_,dw,_,rw'⟩ := g.ray dk rw
  exact ⟨da.2.2,db.2.2,g.same de da.1 dx ax,_,_,
    ⟨g.same de de dk ck.1,g.same df df dk ck.2⟩,
    rw',g.same de db.1 dw bw,g.same df dx dw xw⟩

theorem fc_plus (g : Bridge Q R G) (de : G e E) (df : G f F)
    (da : Axial Q e R E G a A) (db : Axial Q e R E G b B) (dc : Axial Q e R E G c C)
    (add : Plus Q e f a b c) : Plus R E F A B C := by
  obtain ⟨_,x,k,grid,ck,s⟩ := add
  obtain ⟨_,dx⟩ := g.left x
  obtain ⟨_,dk⟩ := g.left k
  exact ⟨dc.2.2,_,_,fc_grid g de df da db dx grid,
    ⟨g.same de de dk ck.1,g.same df df dk ck.2⟩,g.same dk dx dc.1 s⟩

/-- All six coordinates are bound inside the comparison. No choice
    of global representatives or uniqueness of point names is needed. -/
theorem fc_add (g : Bridge Q R G) (de : G e E) (df : G f F)
    (dx : G x U) (dy : G y V) (dz : G z W)
    (add : AddPoint Q e f x y z) : AddPoint R E F U V W := by
  obtain ⟨a,b,c,d,u,v,hx,hy,ac,bd,hz⟩ := add
  obtain ⟨_,da⟩ := g.ray de hx.1
  obtain ⟨_,db⟩ := g.ray de hx.2.1
  obtain ⟨_,dc⟩ := g.ray de hy.1
  obtain ⟨_,dd⟩ := g.ray de hy.2.1
  obtain ⟨_,du⟩ := g.ray de hz.1
  obtain ⟨_,dv⟩ := g.ray de hz.2.1
  exact ⟨_,_,_,_,_,_,fc_grid g de df da db dx hx,fc_grid g de df dc dd dy hy,
    fc_plus g de df da dc du ac,fc_plus g de df db dd dv bd,fc_grid g de df du dv dz hz⟩

theorem fc_slide (g : Bridge Q R G) (de : G e E) (df : G f F)
    (p : Spine R E F O) (dx : G x U) (dy : G y V) :
    AddPoint Q e f e x y ↔ IntrinsicSum R E U V :=
  Iff.trans ⟨fc_add g de df de dx dy,fc_add g.flip de df de dx dy⟩
    (p.incidence.intrinsic_sum p.moves _ _ _)

theorem fc_parallel (g : Bridge Q R G) (de : G e E) (df : G f F)
    (p : Spine R E F O) : Generation.Parallel Q (AddPoint Q e f e) := by
  have m := sc_translate p E
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨U,dx⟩ := g.left x
    obtain ⟨V,uv⟩ := m.total U
    obtain ⟨y,dy⟩ := g.right V
    exact ⟨y,(fc_slide g de df p dx dy).mpr uv⟩
  · intro y
    obtain ⟨V,dy⟩ := g.left y
    obtain ⟨U,uv⟩ := m.onto V
    obtain ⟨x,dx⟩ := g.right U
    exact ⟨x,(fc_slide g de df p dx dy).mpr uv⟩
  intro k x y u v nk xu yv
  obtain ⟨_,dk⟩ := g.left k
  obtain ⟨_,dx⟩ := g.left x
  obtain ⟨_,dy⟩ := g.left y
  obtain ⟨_,du⟩ := g.left u
  obtain ⟨_,dv⟩ := g.left v
  exact (ir_same g dk dx dy).trans ((m.compare (fun h => nk ((g.origin dk).mpr h))
    ((fc_slide g de df p dx du).mp xu) ((fc_slide g de df p dy dv).mp yv)).trans
      (ir_same g dk du dv).symm)

#print axioms fc_grid
#print axioms fc_plus
#print axioms fc_add
#print axioms fc_slide
#print axioms fc_parallel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
