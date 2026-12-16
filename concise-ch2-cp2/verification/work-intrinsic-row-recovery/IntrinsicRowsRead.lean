import IntrinsicRowsSolve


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

variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop}
variable {E F O A B C J L P U V W : Y}

variable {L' : Y → Y → Y → Prop}

theorem ir_edges_map (d : Bridge Q R G) (k : ir_carry G K L') (dx : G x A) (dy : G y B) :
    KernelEdges K x y ↔ KernelEdges L' A B :=
  ir_carry_exists d fun dz => ir_carry_exists d fun dw =>
    and_congr (k dx dy dz) (ir_carry_all d fun dt => k dz dt dw)

theorem ir_links_map (d : Bridge Q R G) (k : ir_carry G K L') (dx : G x A) (dy : G y B) :
    Links K x y ↔ Links L' A B :=
  or_congr (ir_edges_map d k dx dy) (ir_edges_map d k dy dx)

/-- Comparison values have literal equality even on unreduced names. -/
theorem ir_read (g : ir_base Q e o) (c : sc_cycle Q e o) :
    let A := Dual Q e true
    Equivalent Q (Links A) ∧ ∀ x y, AxisValue Q e (A x y) := by
  obtain ⟨p,Y,R,G,E,F,O,d,sep,de,_,st,_⟩ := ir_iff.mp ⟨g,c⟩
  have s : DistinctAxis R E := fun _ h => sep _ _ h
  have k : ir_carry G (Dual Q e true) (Dual R E true) := ir_carry_dual p s d de true
  obtain ⟨r,a,_⟩ := sx_dual st
  constructor
  · intro x y
    obtain ⟨u,dx⟩ := d.left x
    obtain ⟨v,dy⟩ := d.left y
    exact (d.edge dx dy).trans ((a u v).trans (ir_links_map d k dx dy).symm)
  intro x y
  obtain ⟨u,dx⟩ := d.left x
  obtain ⟨v,dy⟩ := d.left y
  obtain ⟨w,rw,val,one⟩ := ActionFrame.value r u v
  obtain ⟨z,dz⟩ := d.right w
  have rz := (ir_carry_radial p s d de dz).mpr ((a.radial E w).mpr rw)
  refine ⟨z,rz,(k dx dy dz).mpr val,?_⟩
  intro t ht
  obtain ⟨l,dt⟩ := d.left t
  have eq := one l ((k dx dy dt).mp ht)
  subst l
  exact p rz (d.flip.same_row dt dz)

#print axioms ir_edges_map
#print axioms ir_links_map
#print axioms ir_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
