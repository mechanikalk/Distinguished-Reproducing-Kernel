import ReturnPolarityPoleRead
import ReturnPolaritySum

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



variable {L : X → X → X → Prop}

/-- Contact and zero are the same pointwise test, including direction.
    The reciprocal table has a loop at its unit. -/
theorem po_pole_contact (g : gr_return Q e o M) :
    let L := Dual Q e false
    Equivalent (po_flip Q o) (KernelEdges L) ∧
    Equivalent (po_flip Q o) (Links L) ∧
    (∀ x y, po_flip Q o x y ↔ L x y o) ∧ Pole L := by
  have p := po_opposite g.1
  obtain ⟨row,read⟩ := po_pole_descend g
  refine ⟨?_,?_,?_,o,e,(row o e).mpr ⟨rfl,rfl⟩,?_⟩
  · rintro x y
    obtain ⟨b,yb⟩ := p.1.1.1 y
    exact (po_read g.1 p yb).trans (read x y b yb).1.symm
  · rintro x y
    obtain ⟨b,yb⟩ := p.1.1.1 y
    exact (po_read g.1 p yb).trans (read x y b yb).2.1.symm
  · rintro x y
    obtain ⟨b,yb⟩ := p.1.1.1 y
    exact (po_read g.1 p yb).trans (read x y b yb).2.2.1.symm
  have h := gr_exact.mp g
  obtain ⟨a,ao,ae⟩ := (ex_projections h).2.2.2.2.2
  have ea := (ex_add h a o).mpr ⟨o,ao,fun _ => Iff.rfl⟩
  exact (read e e a ea).1.mpr (g.1.1 _ _ ae)

theorem po_pole (g : gr_return Q e o M) :
    Equivalent (po_flip Q o) (Links (Dual Q e false)) :=
  (po_pole_contact g).2.1

/-- Every productive reply has this same contact test and the same
    unique constant row. This statement uses the original point names. -/
theorem po_pole_reply (g : gr_return Q e o M) (r : uf_reply Q e o K L) :
    Equivalent (po_flip Q o) (KernelEdges L) ∧
    Equivalent (po_flip Q o) (Links L) ∧
    (∀ x y, po_flip Q o x y ↔ L x y o) ∧
    (∀ x z, ConstantRow L x z ↔ x=o ∧ z=e) ∧ Pole L ∧
    ∀ x y b, po_neg Q o y b → (L x y e ↔ K x b e) := by
  obtain ⟨k,l⟩ := (uf_test g).mp r
  obtain ⟨ed,lk,z,pole⟩ := po_pole_contact g
  obtain ⟨row,read⟩ := po_pole_descend g
  exact ⟨fun x y => (ed x y).trans (l.edges x y).symm,
    fun x y => (lk x y).trans (or_congr (l.edges x y) (l.edges y x)).symm,
    fun x y => (z x y).trans (l x y o).symm,fun x w => (l.row x w).trans (row x w),
    l.pole.mpr pole,fun x y b yb =>
      (l x y e).trans ((read x y b yb).2.2.2.trans (k x b e).symm)⟩

#print axioms po_pole_contact
#print axioms po_pole
#print axioms po_pole_reply
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
