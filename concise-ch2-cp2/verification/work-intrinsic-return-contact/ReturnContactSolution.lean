import ReturnContactBalance
import ReturnContactOrientation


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

/-- The local tests produce a separated chart, both tables, and the
    two generators with no input choice of form signs or orientation. -/
theorem ct_solution (h : ct_input Q e o) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y) (st : Start R E F O),
      let K := Dual R E true
      let L := Dual R E false
      let p := (sx_dual st).1.spine
      Bridge Q R G ∧ G e E ∧ G o O ∧ (∀ p q, SameRow R p q → p=q) ∧
      (∀ sign, ir_carry G (Dual Q e sign) (Dual R E sign)) ∧
      Partners K L E F O ∧ IntrinsicChart K E F O ∧ PointLogic K ∧ cl_datum K ∧
      (∀ x, ∃ w, Temperature.Response K E F x 3 2 w) ∧
      (∃ x, mi_grow R x) ∧ mi_two R ∧ ct_pair p ∧
      ∃ I, ordered_phase p I ∧ ¬ polar_code_eq (polar_code_star p I) I ∧
        mi_quarter p (I,polar_code_zero p) ∧ ordered_products p (ordered_scale p I) := by
  obtain ⟨g,_,_,syn⟩ := ct_global h
  obtain ⟨Y,R,G,E,F,O,st,d,de,dz,sep,carry,part,chart,logic,full,heat,grow,two,I,ph,rest⟩ :=
    ex_solution g syn
  have r := (sx_dual st).1
  have cycle := ((ordered_cycle_iff r).trans (ordered_phase_iff r)).mpr ⟨I,ph⟩
  exact ⟨Y,R,G,E,F,O,st,d,de,dz,sep,carry,part,chart,logic,full,heat,grow,two,
    (ct_cycle r).mp cycle,I,ph,rest⟩

#print axioms ct_solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
