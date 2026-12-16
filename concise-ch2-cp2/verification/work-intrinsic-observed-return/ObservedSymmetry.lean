import ObservedFour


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

local notation "L" => Links K

/-- A return which has to break complete stationarity must have
    consumed a step. Extract the silent point from the scan itself.
    No witness to a moving action is used in this direction. -/
theorem ob_consumed (g : OrbitEquation K e f o) (pop : Seed.Populated K)
    (change : ¬ ∀ D, Transport K D → ∀ x y, D x y → ¬ x≠y) :
    ∃ z, Origin L z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,⟨_,F,_,scan,fin,_⟩,_⟩ := g.productive.mp pop
  have cases := scan (fun G _ _ => G=Transport K ∨ ∃ z, Origin L z)
    (.inl rfl) (by
      rintro _ _ _ _ _ _ _ ⟨_,_,_,_,_,turn,_⟩ _
      obtain ⟨z,zero,_⟩ := turn.2.1
      exact .inr ⟨z,zero⟩)
  rcases cases with eq|found
  · subst F
    exact (change (fun D m x y xy => (fin D m x y xy).2)).elim
  exact found

theorem ob_exchange (r : ReturnsAt K e f o) :
    e≠f ∧ ∃ D, Transport K D ∧ D e f ∧ D f e := by
  obtain ⟨D,c,ef,fe⟩ := r.rawSwap
  refine ⟨?_,D,(r.coupled_iff D).mp c,ef,fe⟩
  have g : OrbitEquation K e f o := r.2
  have s := g.productive.mp (ob_active (ob_all r e))
  have oe : o≠e := fun eq => r.active (eq ▸ r.spine.origin)
  intro eq
  subst f
  exact g.apart s oe (pair_self K e)

/-- Even a double negation of a moved pair supplies actual marks
    and an exact transport exchanging them. -/
theorem ob_changed (test : ob_local K e f o) (part : ∀ x, ob_occurs K x)
    (change : ¬ ∀ D, Transport K D → ∀ x y, D x y → ¬ x≠y) :
    ∃ i, Partner K f i ∧ pp_input K e i o ∧ e≠i ∧
      ∃ D, Transport K D ∧ D e i ∧ D i e := by
  obtain ⟨g,rep,vt,probe⟩ := test
  have ne : ¬ Origin L e := fun h =>
    change (fun _ _ x y _ n => se_active g (se_axis g rep) ⟨x,y,n⟩ h)
  obtain ⟨z,hz⟩ := ob_consumed g (ob_active (part e)) change
  have zo := (lg_cover rep z ⟨z,zero_axis hz,fun _ => Iff.rfl⟩).resolve_right
    (fun p => p.live ne hz)
  have ho : Origin L o := zo ▸ hz
  have near := on_single_near g ho (lg_cover rep) vt probe
  obtain ⟨i,p,d⟩ := ob_select g rep near ⟨o,e,fun eq => ne (eq ▸ ho)⟩ part
  exact ⟨i,p,d,ob_exchange (pp_exact.mp d).1⟩

/-- On the observed carrier, failure of complete stationarity,
    a positive moved pair and the absence of a common output
    become interchangeable under the four tests. -/
theorem ob_symmetry (h : ob_local K e f o) (part : ∀ x, ob_occurs K x) :
    ((¬ ∃ a, ob_flat K a) ↔ ∃ D x y, Transport K D ∧ D x y ∧ x≠y) ∧
    ((¬ ∀ D, Transport K D → ∀ x y, D x y → ¬ x≠y) ↔ ¬ ∃ a, ob_flat K a) := by
  have step : (¬ ∃ a, ob_flat K a) → ∃ D x y, Transport K D ∧ D x y ∧ x≠y := by
    intro sep
    obtain ⟨_,_,_,i,_,d⟩ := ob_local_return h part ((ob_one h part).1.mp sep)
    obtain ⟨ne,D,m,ei,_⟩ := ob_exchange (pp_exact.mp d).1
    exact ⟨D,e,i,m,ei,ne⟩
  have go : (∃ D x y, Transport K D ∧ D x y ∧ x≠y) →
      ¬ ∀ D, Transport K D → ∀ x y, D x y → ¬ x≠y := by
    rintro ⟨D,x,y,m,hx,n⟩ still
    exact still D m x y hx n
  have back : (¬ ∀ D, Transport K D → ∀ x y, D x y → ¬ x≠y) → ¬ ∃ a, ob_flat K a := by
    intro change
    obtain ⟨_,_,d,_⟩ := ob_changed h part change
    exact ob_contrast (pp_exact.mp d).1
  exact ⟨⟨step,fun move => back (go move)⟩,⟨back,fun sep => go (step sep)⟩⟩

theorem ob_moving (K : X → X → X → Prop) :
    let A := ob_table K
    cl_datum A ↔ (∃ D x y, Transport A D ∧ D x y ∧ x≠y) ∧
      ∃ e f o, ob_local A e f o := by
  intro A
  apply (ob_only K).trans
  constructor
  · rintro ⟨sep,e,f,o,h⟩
    exact ⟨(ob_symmetry h (ob_support K)).1.mp sep,e,f,o,h⟩
  rintro ⟨change,e,f,o,h⟩
  exact ⟨(ob_symmetry h (ob_support K)).1.mpr change,e,f,o,h⟩

#print axioms ob_consumed
#print axioms ob_exchange
#print axioms ob_changed
#print axioms ob_symmetry
#print axioms ob_moving
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
