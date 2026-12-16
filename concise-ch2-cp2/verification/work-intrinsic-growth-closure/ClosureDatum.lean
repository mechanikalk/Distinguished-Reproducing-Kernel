import ClosureTime
import ClosureMarkGap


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

/-- Whole comparison and a local closure test at one incident point.
    Neither the coordinate marks nor a geometry or scalar type is supplied. -/
def cl_datum (K : X → X → X → Prop) :=
  WholeComparison K ∧ ∃ h x, Links K h x ∧ cl_star K h

theorem cl_exact : cl_datum K ↔ WholeComparison K ∧ cl_full K := by
  constructor
  · rintro ⟨w,h,x,hx,test⟩
    obtain ⟨_,_,_,r⟩ := comparison_one.mp w
    exact ⟨w,(cl_star_iff r (fun z => z x hx)).mp test⟩
  rintro ⟨w,full⟩
  obtain ⟨e,_,_,r⟩ := comparison_one.mp w
  obtain ⟨x,ex,_⟩ := px_contact r
  exact ⟨w,e,x,ex,(cl_star_iff r r.active).mpr full⟩

theorem cl_return (r : ReturnsAt K e f o) : cl_datum K ↔ pp_input K e f o := by
  refine cl_exact.trans (Iff.trans ?_ pp_exact.symm)
  exact ⟨fun h => ⟨r,(cl_iff r).mp h.2⟩,fun h => ⟨datum_full r.datum,(cl_iff r).mpr h.2⟩⟩

theorem cl_select (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (near : lg_near K e) (test : cm_contact K e) (star : cl_star K e) :
    ∃ i, Partner K f i ∧ pp_input K e i o ∧ cl_datum K := by
  obtain ⟨i,fi,r⟩ := cm_return g ax near test
  have d := cl_exact.mpr ⟨datum_full r.datum,(cl_star_iff r r.active).mp star⟩
  exact ⟨i,fi,(cl_return r).mp d,d⟩

/-- The local version permits any transverse representative that
    works in the orbit equation. The contact recovers a normalized one. -/
theorem cl_local : cl_datum K ↔
    ∃ e o, (∃ f, OrbitEquation K e f o) ∧ pp_axis K e o ∧ lg_near K e ∧
      cm_contact K e ∧ cl_star K e := by
  constructor
  · intro d
    obtain ⟨e,f,o,r⟩ := comparison_one.mp d.1
    exact ⟨e,o,⟨f,r.2⟩,pp_axis_of r,fun x _ => r.rawOrient x,cm_contact_of r,
      (cl_star_iff r r.active).mpr (cl_exact.mp d).2⟩
  rintro ⟨_,_,⟨_,g⟩,ax,near,test,star⟩
  obtain ⟨_,_,_,d⟩ := cl_select g ax near test star
  exact d

theorem cl_unmarked : cl_datum K ↔ ∃ e f o, pp_input K e f o := by
  constructor
  · intro d
    obtain ⟨e,f,o,r⟩ := comparison_one.mp d.1
    exact ⟨e,f,o,(cl_return r).mp d⟩
  rintro ⟨_,_,_,h⟩
  exact (cl_return (pp_exact.mp h).1).mpr h

theorem cl_state : cl_datum K ↔ WholeComparison K ∧
    ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger K S T := by
  refine cl_exact.trans ?_
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨_,_,_,r⟩ := comparison_one.mp w
    exact ⟨w,(cl_finite_iff r).mp h⟩
  rintro ⟨w,g⟩
  obtain ⟨_,_,_,r⟩ := comparison_one.mp w
  exact ⟨w,(cl_finite_iff r).mpr g⟩

theorem cl_small : cl_datum K ↔ WholeComparison K ∧
    ∃ h x, Links K h x ∧ ∀ a, ∃ T, cl_larger K (fun z => z=h ∨ z=a) T := by
  refine cl_state.trans ?_
  constructor
  · rintro ⟨w,g⟩
    obtain ⟨e,_,_,r⟩ := comparison_one.mp w
    obtain ⟨x,ex,_⟩ := px_contact r
    exact ⟨w,e,x,ex,(cl_two_iff r r.active).mpr g⟩
  rintro ⟨w,h,x,hx,g⟩
  obtain ⟨_,_,_,r⟩ := comparison_one.mp w
  exact ⟨w,(cl_two_iff r (h:=h) (fun z => z x hx)).mp g⟩

#print axioms cl_datum
#print axioms cl_exact
#print axioms cl_return
#print axioms cl_select
#print axioms cl_local
#print axioms cl_unmarked
#print axioms cl_state
#print axioms cl_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
