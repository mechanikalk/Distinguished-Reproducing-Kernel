import IntrinsicRowsRead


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

theorem ir_mark (g : ir_base Q e o) (c : sc_cycle Q e o) :
    let A := Dual Q e true
    Equivalent Q (KernelEdges A) ∧ ConstantRow A o e ∧
      (∀ x z, ConstantRow A x z → z=e) ∧ ¬ Pole A ∧ Equivalent (TableEdges A) Q := by
  obtain ⟨p,Y,R,G,E,F,O,d,sep,de,do',st,_⟩ := ir_iff.mp ⟨g,c⟩
  have s : DistinctAxis R E := fun _ h => sep _ _ h
  have k : ir_carry G (Dual Q e true) (Dual R E true) := ir_carry_dual p s d de true
  have t := sx_table st
  have edge : Equivalent Q (KernelEdges (Dual Q e true)) := by
    intro x y
    obtain ⟨u,dx⟩ := d.left x
    obtain ⟨v,dy⟩ := d.left y
    exact (d.edge dx dy).trans ((t.2 u v).trans (ir_edges_map d k dx dy).symm)
  have no : ¬ Pole (Dual Q e true) := by
    rintro ⟨_,x,_,h⟩
    obtain ⟨u,dx⟩ := d.left x
    exact Polar.clean t.spine t.anchor u ((d.edge dx dx).mp ((edge x x).mpr h))
  refine ⟨edge,?_,?_,no,fun x y => Iff.trans ?_ (edge x y).symm⟩
  · intro y
    obtain ⟨v,dy⟩ := d.left y
    exact (k do' dy de).mpr ((compact_row t.spine t.anchor O E).mpr ⟨rfl,rfl⟩ v)
  · intro x z row
    obtain ⟨u,dx⟩ := d.left x
    obtain ⟨v,dz⟩ := d.left z
    have r : ConstantRow (Dual R E true) u v := by
      intro l
      obtain ⟨y,dy⟩ := d.right l
      exact (k dx dy dz).mp (row y)
    have eq := ((compact_row t.spine t.anchor u v).mp r).2
    subst v
    exact p (.inl rfl) (d.flip.same_row dz de)
  exact ⟨fun h => h.elim (fun w => (no w.1).elim) And.right,fun h => .inr ⟨no,h⟩⟩

theorem ir_at_unit (g : ir_base Q e o) (c : sc_cycle Q e o) (U : X → Prop) :
    (∃ v j, ConstantRow (Dual Q e true) v j ∧ U j) ↔ U e := by
  obtain ⟨_,row,unit,_⟩ := ir_mark g c
  exact ⟨fun ⟨v,j,r,h⟩ => unit v j r ▸ h,fun h => ⟨o,e,row,h⟩⟩

#print axioms ir_mark
#print axioms ir_at_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
