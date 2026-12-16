import ObservedContrast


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

/-- Four relational tests on a proposed frame. The last two
    involve a single pencil and a single neighborhood respectively. -/
def ob_local (K : X → X → X → Prop) (e f o : X) :=
  OrbitEquation K e f o ∧ lg_repeat K e o ∧ on_vertical K e f o ∧
    ∀ x, Links K e x → ∃ a b, Aligned (Links K) a x ∧ on_single K e f a b

/-- Unmarked form. This is evaluated on the carrier of observations. -/
def ob_rule (K : X → X → X → Prop) :=
  (¬ ∃ z, ob_flat K z) ∧ ∃ e f o, ob_local K e f o

theorem ob_local_return (h : ob_local K e f o) (occ : ∀ x, ob_occurs K x)
    (sep : ¬ ob_flat K e) :
    Origin L o ∧ e≠o ∧ lg_near K e ∧ ∃ i, Partner K f i ∧ pp_input K e i o := by
  obtain ⟨g,rep,vt,probe⟩ := h
  obtain ⟨ho,_,ne⟩ := ob_unfreeze g (se_axis g rep) (ob_active (occ e)) sep
  have near := on_single_near g ho (lg_cover rep) vt probe
  exact ⟨ho,ne,near,ob_select g rep near ⟨e,o,ne⟩ occ⟩

/-- On a participating carrier, the negative global test, rejecting
    just the unit as a universal answer, and the single missing
    diagonal cell all agree. Every frame passing the test works. -/
theorem ob_one (h : ob_local K e f o) (occ : ∀ x, ob_occurs K x) :
    ((¬ ∃ a, ob_flat K a) ↔ ¬ ob_flat K e) ∧
    ((¬ ob_flat K e) ↔ ¬ K e e e) ∧
    ((¬ K e e e) ↔ ∃ i, Partner K f i ∧ pp_input K e i o) := by
  have back (sep : ¬ ob_flat K e) : ∃ i, Partner K f i ∧ pp_input K e i o :=
    (ob_local_return h occ sep).2.2.2
  refine ⟨⟨fun no flat => no ⟨e,flat⟩,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro sep
    obtain ⟨_,_,d⟩ := back sep
    exact ob_contrast (pp_exact.mp d).1
  · intro sep
    obtain ⟨_,_,d⟩ := back sep
    exact ob_missed (pp_exact.mp d).1
  · intro miss flat
    obtain ⟨_,ee⟩ := ob_diagonal h.1 (ob_active (occ e))
    exact miss (flat _ _ _ ee)
  · intro miss
    exact (ob_recover ⟨h.1,h.2.1,miss,h.2.2⟩ occ).2.2
  rintro ⟨_,_,d⟩
  exact ob_missed (pp_exact.mp d).1

theorem ob_full : cl_datum K ↔ (∀ x, ob_occurs K x) ∧ ob_rule K := by
  constructor
  · intro d
    obtain ⟨e,f,o,h⟩ := cl_unmarked.mp d
    have r := (pp_exact.mp h).1
    obtain ⟨g,rep,_,tests⟩ := ob_check h
    exact ⟨ob_all r,ob_contrast r,e,f,o,g,rep,tests⟩
  rintro ⟨occ,sep,e,f,o,h⟩
  obtain ⟨_,_,_,i,_,input⟩ := ob_local_return h occ (fun bad => sep ⟨e,bad⟩)
  exact cl_unmarked.mpr ⟨e,i,o,input⟩

theorem ob_only (K : X → X → X → Prop) :
    cl_datum (ob_table K) ↔ ob_rule (ob_table K) :=
  ob_full.trans ⟨fun d => d.2,fun h => ⟨ob_support K,h⟩⟩

/-- A table of observations can be tested by partially specified
    local comparisons and the absence of a constant answer alone. -/
theorem ob_solution (h : ob_rule (ob_table K)) :
    let A := ob_table K
    (∀ x y, ∃ z, A x y z ∧ ∀ v, A x y v → v=z) ∧
    (∀ x, ∃ y, A x x y ∧ y≠x) ∧
    (∀ S, Batch S → (∃ a, S a) → ∃ T, cl_larger A S T) ∧
    (∀ S : Subtype (ob_occurs K) → Prop,
      (∀ x, st_step A S x ↔ S x) ↔ (∀ x, S x → ∀ y, S y)) := by
  intro A
  have d := (ob_only K).mpr h
  obtain ⟨_,_,_,r⟩ := comparison_one.mp d.1
  refine ⟨?_,?_,(cl_state.mp d).2,fun _ => st_fixed d.1⟩
  · intro x y
    obtain ⟨z,k⟩ := Escape.table_value r x y
    exact ⟨z,k,fun v t => datum_functional r.datum _ _ _ _ t k⟩
  intro x
  obtain ⟨y,xx⟩ := Escape.table_value r x x
  have q := ob_start r.2 (pp_axis_of r) (fun u _ => r.rawOrient u) (px_many (px_cross_of_return r))
  exact ⟨y,xx,fun eq => ob_strict q x (eq ▸ xx)⟩

#print axioms ob_local
#print axioms ob_rule
#print axioms ob_local_return
#print axioms ob_one
#print axioms ob_full
#print axioms ob_only
#print axioms ob_solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
