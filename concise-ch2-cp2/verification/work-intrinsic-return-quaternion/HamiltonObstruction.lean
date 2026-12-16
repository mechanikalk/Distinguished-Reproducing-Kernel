import HamiltonDivision
import ReturnTransverseLabObstruction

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

/-- There is a concrete table satisfying the entire pre-cycle input.
No field or numerical hypotheses are left in this statement. -/
theorem hqm_obstruction :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (M : X → X → Prop),
      cpx_base Q e o M ∧ rg_recur Q M ∧ ¬ cpx_datum Q :=
  Concise.TransverseLab.separation Concise.Hamilton.order_matters

open Concise.TransverseLab
open Concise.Hamilton Concise.FieldModel.Euclid

/-- The displacement used here has no fixed label anywhere. -/
theorem hqm_motion (x : Pt (Hamilton.H Line)) : ¬ act shift x x := by
  intro xx
  have eq : x.1+𝟭=x.1 := congrArg Prod.fst (show shift x=x from xx)
  exact Skew.one_ne_zero (TransverseLab.add_cancel (eq.trans (TransverseLab.add0 _).symm))

theorem hqm_unital : uc_base (TransverseLab.Q (F:=Hamilton.H Line)) pe po (act shift) :=
  ⟨sym,translated,fun x _ => hqm_motion x,(rdr_geometry (cpx_read contact_base)).2.1⟩

/-- All marks are excluded simultaneously. -/
theorem hqm_no_solution (e : Pt (Hamilton.H Line)) (K L : Pt (Hamilton.H Line) → Pt (Hamilton.H Line) → Pt (Hamilton.H Line) → Prop) :
    ¬ rf_solution TransverseLab.Q e K L := by
  intro s
  exact (obstruction order_matters).2.2 ((cpx_equation.mp s).1.1)

#print axioms hqm_obstruction
#print axioms hqm_motion
#print axioms hqm_unital
#print axioms hqm_no_solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
