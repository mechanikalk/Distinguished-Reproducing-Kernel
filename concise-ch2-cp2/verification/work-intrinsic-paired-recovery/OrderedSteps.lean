import OrderedCentre
import AxisSelect

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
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
open Release RayCycle RowsTurn PolarCode
open NativeIncidencePlane (Power)

local notation "Sc" => polar_code_carrier Q e
local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq

variable {D M N : X → X → Prop}

/-- Test the centre at a single mark, with exact endpoints. -/
theorem ordered_central_local (r : ReturnsAt K e f o)
    (mid : ∀ D, CentralMotion K D → ∀ y, D e y →
      ∃ M x, CentralMotion K M ∧ M e x ∧ M x y) :
    ∀ y, UnitFactor (Links K) e f y →
      ∃ x, UnitFactor (Links K) e f x ∧ Times (Links K) e f x x y := by
  intro y hy
  obtain ⟨_,x,t,ex,xy⟩ := mid _ (ordered_central_scale r hy) y
    (ordered_central_mark r.spine hy.radial)
  obtain ⟨ux,sc⟩ := ordered_central_read r t ex
  exact ⟨x,ux,scaled_value r.spine ux.radial (sc _ _ xy)⟩

/-- The same central symmetry repeats everywhere with the literal
    endpoint of each old transition. No marked point is in the rule. -/
theorem ordered_central_steps (r : ReturnsAt K e f o) :
    (∀ D, CentralMotion K D →
      ∃ M, CentralMotion K M ∧ ∀ x y, D x y → ∃ z, M x z ∧ M z y) ↔
    (∀ y, UnitFactor (Links K) e f y →
      ∃ x, UnitFactor (Links K) e f x ∧ Times (Links K) e f x x y) := by
  constructor
  · intro roots
    apply ordered_central_local r
    intro D d y ey
    obtain ⟨M,m,all⟩ := roots D d
    obtain ⟨x,ex,xy⟩ := all _ _ ey
    exact ⟨M,x,m,ex,xy⟩
  intro roots D d
  obtain ⟨y,ey⟩ := d.1.1 e
  obtain ⟨uy,sc⟩ := ordered_central_read r d ey
  obtain ⟨_,ux,xx⟩ := roots y uy
  exact ⟨_,ordered_central_scale r ux,fun a b ab =>
    (ordered_scale_square r.spine xx).mp (sc a b ab)⟩

/-- All the central transports, in place of only the involutions,
    recover the fixed norm roots as well as the two phase choices. -/
theorem ordered_central_iff (r : ReturnsAt K e f o) :
    (∀ D, CentralMotion K D →
      ∃ M, CentralMotion K M ∧ ∀ x y, D x y → ∃ z, M x z ∧ M z y) ↔
    FixedRoots (Links K) e f ∧ CentreRoots K :=
  (ordered_central_steps r).trans ((ReversalAxis.steps_iff r).symm.trans
    ((ReversalAxis.steps_selection r).trans (and_congr Iff.rfl (Cycle.roots r))))

#print axioms ordered_central_local
#print axioms ordered_central_steps
#print axioms ordered_central_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
