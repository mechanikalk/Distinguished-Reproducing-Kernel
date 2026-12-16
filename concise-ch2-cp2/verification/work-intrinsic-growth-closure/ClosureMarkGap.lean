import ClosureMarkReturn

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


/-- The equation, one incident edge on a nontrivial table, and the
    two local tests already give the first and second images in
    the correct orbits. The common neighbor is left open. -/
theorem cm_orbits (g : OrbitEquation K e f o) (ax : AxisCover K e o)
    (near : lg_near K e) (many : ∃ a b : X, a≠b) (ex : Links K e x) :
    ∃ D i j, Coupled K D ∧ D e i ∧ D i j ∧ Partner K f i ∧ Partner K e j ∧
      ∀ a, Partner K e a → ¬ Links K i a := by
  obtain ⟨_,_,_,i,c,ei,pi,quiet⟩ := cm_axis g ax near many ex
  obtain ⟨_,ij⟩ := c.1 i
  exact ⟨_,_,_,c,ei,ij,pi,(cm_twice g ax near many ex c ei ij quiet).2,quiet⟩

theorem cm_line_iff (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (near : lg_near K e) :
    cm_contact K e ↔ ∃ i, Partner K f i ∧ ReturnsAt K e i o := by
  refine ⟨cm_return g ax near,?_⟩
  rintro ⟨_,_,r⟩
  exact cm_contact_of r

/-- Doubling the old transverse mark violates the previous motion
    test and keeps the new one. A suitable representative is recovered
    on that very line, with all comparison entries unchanged. -/
theorem cm_strict :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      OrbitEquation K e f o ∧ pp_axis K e o ∧ lg_near K e ∧ pp_grows K e o ∧
      cm_contact K e ∧ ¬ px_cross K e f ∧ ¬ ReturnsAt K e f o ∧
      ∃ i, i≠f ∧ Partner K f i ∧ pp_input K e i o := by
  obtain ⟨X,K,e,f,o,i,_,base,_,_,g,ax,near,_,grow,_,no,bad⟩ := pp_scale_gap
  have contact := cm_contact_of (pp_exact.mp base).1
  obtain ⟨a,pa,r⟩ := cm_return g ax near contact
  exact ⟨X,K,e,i,o,g,ax,near,grow,contact,no,bad,a,
    fun eq => bad (eq ▸ r),pa,pp_growth.mpr ⟨r,grow⟩⟩

#print axioms cm_orbits
#print axioms cm_line_iff
#print axioms cm_strict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
