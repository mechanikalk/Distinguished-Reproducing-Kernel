import ReturnCoTest

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- Cancel the outer actions of the two repeated products by taking
a preimage of the comparison column. This works with many names per row. -/
theorem co_cancel (d : Bridge Q Q D) (m : sc_pair Q H J) (h : co_overlap Q D H) :
    rs_edge Q H J D := by
  obtain ⟨x,y,z,k,⟨c,⟨b,xb,bc⟩,r,cr,ry⟩,⟨a,⟨u,xu,ua⟩,v,av,vz⟩,yk,zk⟩ := h
  obtain ⟨j,jk⟩ := m.2.1.2.1 k
  obtain ⟨i,ij⟩ := m.2.1.2.1 j
  obtain ⟨l,li⟩ := d.right i
  have ul := (d.edge ua li).mpr ((m.2.2 av ij).mpr ((m.2.2 vz jk).mpr zk))
  exact ⟨b,l,r,j,(d.same_row xu xb l).mp ul,⟨c,bc,cr⟩,⟨i,li,ij⟩,(m.2.2 ry jk).mpr yk⟩

/-- Conversely a single crossed edge always gives a common incidence
of the two composites. No unit, axis, symmetry or displacement is used. -/
theorem co_expand (d : Bridge Q Q D) (m : sc_pair Q H J) (h : rs_edge Q H J D) :
    co_overlap Q D H := by
  obtain ⟨b,l,r,j,bl,⟨c,bc,cr⟩,⟨i,li,ij⟩,rj⟩ := h
  obtain ⟨x,xb⟩ := d.right b
  obtain ⟨a,ba⟩ := d.left b
  obtain ⟨v,av⟩ := m.1.1 a
  obtain ⟨z,vz⟩ := m.1.1 v
  obtain ⟨y,ry⟩ := m.1.1 r
  obtain ⟨k,jk⟩ := m.2.1.1 j
  exact ⟨x,y,z,k,⟨c,⟨b,xb,bc⟩,r,cr,ry⟩,⟨a,⟨b,xb,ba⟩,v,av,vz⟩,
    (m.2.2 ry jk).mp rj,(m.2.2 vz jk).mp ((m.2.2 av ij).mp ((d.edge ba li).mp bl))⟩

theorem co_product_iff (d : Bridge Q Q D) (m : sc_pair Q H J) :
    co_overlap Q D H ↔ rs_edge Q H J D := ⟨co_cancel d m,co_expand d m⟩

theorem co_of_natural (d : Bridge Q Q D) (m : sc_pair Q H J)
    (r : rs_natural Q D H) (ek : Q e k) : co_overlap Q D H := by
  obtain ⟨x,ex⟩ := d.left e
  obtain ⟨y,ey⟩ := m.1.1 e
  obtain ⟨z,yz⟩ := d.left y
  obtain ⟨w,xw⟩ := m.1.1 x
  obtain ⟨i,ki⟩ := d.left k
  obtain ⟨j,ij⟩ := m.2.1.1 i
  exact co_expand d m ⟨e,k,z,j,ek,⟨y,ey,yz⟩,⟨i,ki,ij⟩,
    (r ex ey yz xw j).mpr ((m.2.2 xw ij).mp ((d.edge ex ki).mp ek))⟩

theorem co_iterate {W : (X → X → Prop) → X → X → Prop}
    (d : Bridge Q Q D) (m : sc_pair Q H J) (r : rs_natural Q D H)
    (run : sc_run Q e S W) : rs_natural Q D (W H) :=
  run (fun _ L => rs_natural Q D (L H)) r fun _ _ ih => rs_compose d m ih r

#print axioms co_cancel
#print axioms co_expand
#print axioms co_product_iff
#print axioms co_of_natural
#print axioms co_iterate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
