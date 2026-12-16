import ReturnPolarityRead
import ReturnPolarityNeg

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


variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop} {O : Y}

/-- A change of presentation carrying the origin carries the entire
    other incidence relation, without any separation condition. -/
theorem po_carry (b : Bridge Q R G) (z : G o O) :
    Bridge (po_flip Q o) (po_flip R O) G :=
  ⟨b.left,b.right,fun dx dy => ir_carry_exists b fun dw =>
    and_congr (ir_carry_sum b dy dw z) (b.edge dx dw)⟩

theorem po_probe (g : gr_base Q e o M) {T : X → X → X → Prop} :
    ProbeSum (po_flip Q o) T ↔ ProbeSum Q T := by
  have p := po_opposite g
  constructor
  · intro s
    refine ⟨s.total,fun z => s.zero ((po_org g p).mpr z),?_⟩
    intro k _ _ _ _ _ _ nk dx dy h r
    exact (po_same g p).mp (s.compatible (fun z => nk ((po_org g p).mp z))
      ((po_same g p).mpr dx) ((po_same g p).mpr dy) h r)
  intro s
  refine ⟨s.total,fun z => s.zero ((po_org g p).mp z),?_⟩
  intro k _ _ _ _ _ _ nk dx dy h r
  exact (po_same g p).mpr (s.compatible (fun z => nk ((po_org g p).mpr z))
    ((po_same g p).mp dx) ((po_same g p).mp dy) h r)

theorem po_sum (g : gr_base Q e o M) :
    IntrinsicSum (po_flip Q o) x y z ↔ IntrinsicSum Q x y z :=
  exists_congr fun _ => and_congr (po_probe g) Iff.rfl

/-- Recompute the opposite from the modified geometry itself. The
    second column reversal restores every entry on the original names. -/
theorem po_twice (g : gr_base Q e o M) : Equivalent (po_flip (po_flip Q o) o) Q := by
  have p := po_opposite g
  intro x y
  constructor
  · rintro ⟨z,yz,xz⟩
    exact (po_read g p (p.2 ((po_sum g).mp yz))).mp xz
  intro xy
  obtain ⟨z,yz⟩ := p.1.1.1 y
  exact ⟨z,(po_sum g).mpr yz,y,p.2 yz,xy⟩

#print axioms po_carry
#print axioms po_probe
#print axioms po_sum
#print axioms po_twice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
