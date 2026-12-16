import PairAxis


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

/-- Test only comparisons that have the same output in both orders.
    Reproduce their reading at e by comparing a new pair's two outputs.
    Coincident old inputs require coincident new inputs. -/
def pp_symmetric (K : X → X → X → Prop) (e : X) :=
  ∀ x y d, K x y d → K y x d → ∃ a b s t u,
    K a b s ∧ K b a t ∧ K s t u ∧ K d e u ∧ (x=y → a=b)

theorem pp_sufficient (r : ReturnsAt K e f o) : pp_symmetric K e ↔ pp_cells K e := by
  refine ⟨?_,fun c x y d xy _ => c x y d xy⟩
  intro c
  obtain ⟨x,d,xe,ex,de,_⟩ := pp_pole r
  obtain ⟨a,b,s,t,u,ab,ba,st,du,_⟩ := c x e d xe ex
  have edge : Cycle.OrthogonalOutputs K s t :=
    ⟨⟨a,b,ab,ba⟩,(compact_link r).mp ((datum_functional r.datum _ _ _ _ du de) ▸ st)⟩
  apply (pp_iff r).mpr
  refine (script_sign_history_iff r).mpr
    ⟨⟨a,b,s,t,ab,ba,(Cycle.orientations r edge).1⟩,o,e,r.1.1,?_⟩
  intro y k yy
  obtain ⟨v,w,j,l,h,vw,wv,jl,kh,eq⟩ := c y y k yy yy
  obtain rfl := eq rfl
  obtain rfl := datum_functional r.datum _ _ _ _ vw wv
  exact ⟨v,j,h,vw,jl,kh⟩

/-- No assignment to old labels alone can implement reversal
    consistently, even just on symmetric pairs. -/
theorem pp_obstruction (r : ReturnsAt K e f o) (F : X → X) :
    ¬ ∀ x y d l, K x y d → K y x l → d=l →
      ∃ u, K (F d) (F l) u ∧ K d e u := by
  intro h
  obtain ⟨x,d,xe,ex,de,_⟩ := pp_pole r
  obtain ⟨u,ff,du⟩ := h x e d d xe ex rfl
  obtain rfl := datum_functional r.datum _ _ _ _ de du
  exact (Temperature.diagonal r ff).2.2 r.spine.origin

def pp_input (K : X → X → X → Prop) (e f o : X) :=
  OrbitEquation K e f o ∧ pp_axis K e o ∧ lg_near K e ∧ px_cross K e f ∧ pp_symmetric K e

theorem pp_exact : pp_input K e f o ↔ ReturnsAt K e f o ∧ script_sign_history K := by
  constructor
  · rintro ⟨g,ax,n,c,h⟩
    have r := pp_base.mp ⟨g,ax,n,c⟩
    exact ⟨r,(pp_iff r).mp ((pp_sufficient r).mp h)⟩
  rintro ⟨r,h⟩
  obtain ⟨g,ax,n,c⟩ := pp_base.mpr r
  exact ⟨g,ax,n,c,(pp_sufficient r).mpr ((pp_iff r).mpr h)⟩

theorem pp_local : pp_input K e f o ↔ lg_input K e f o :=
  pp_exact.trans lg_exact.symm

theorem pp_unmarked : (∃ e f o, pp_input K e f o) ↔ WholeComparison K ∧ script_sign_history K :=
  (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => pp_local).trans lg_unmarked

theorem pp_growth : pp_input K e f o ↔ ReturnsAt K e f o ∧ pp_grows K e o :=
  pp_exact.trans ⟨fun ⟨r,h⟩ => ⟨r,pp_escape r h⟩,fun ⟨r,h⟩ => ⟨r,pp_singleton r h⟩⟩

#print axioms pp_symmetric
#print axioms pp_sufficient
#print axioms pp_obstruction
#print axioms pp_input
#print axioms pp_exact
#print axioms pp_local
#print axioms pp_unmarked
#print axioms pp_growth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
