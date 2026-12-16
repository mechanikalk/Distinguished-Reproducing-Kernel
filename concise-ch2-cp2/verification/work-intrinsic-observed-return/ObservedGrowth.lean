import ObservedPole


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

/-- On an inhabited ambient table, addresses, participation, a
    total column and a returned frame become equivalent. -/
theorem ob_iff (q : ob_frame K e f o) (pop : Seed.Populated K) :
    ((∀ x, Address K e x) ↔ (∀ x, ob_occurs K x)) ∧
    ((∀ x, ob_occurs K x) ↔ (∀ x, ∃ z, K x e z)) ∧
    ((∀ x, ob_occurs K x) ↔ (∃ i, Partner K f i ∧ ReturnsAt K e i o)) ∧
    ((∀ x, ob_occurs K x) ↔ (∃ a b, Links K a b)) := by
  have total (addr : ∀ x, Address K e x) (x : X) : ob_occurs K x :=
    ⟨o,e,.inr (.inl (lg_constant q.1 pop q.2.2.1 addr x))⟩
  refine ⟨⟨total,fun part _ => ob_address q.1 (part _)⟩,⟨?_,?_⟩,⟨ob_supported q,?_⟩,⟨?_,?_⟩⟩
  · intro part x
    obtain ⟨_,_,r⟩ := ob_supported q part
    exact Escape.table_value r x e
  · intro col x
    obtain ⟨z,h⟩ := col x
    exact ⟨_,_,.inl h⟩
  · rintro ⟨_,_,r⟩
    exact total r.address
  · intro part
    obtain ⟨_,_,r⟩ := ob_supported q part
    obtain ⟨x,h,_⟩ := px_contact r
    exact ⟨e,x,h⟩
  rintro ⟨a,b,h⟩
  obtain ⟨_,_,r⟩ := q.2.2.2.2 _ _ h
  exact total r.address

theorem ob_select (g : OrbitEquation K e f o) (rep : lg_repeat K e o)
    (near : lg_near K e) (many : ∃ a b : X, a≠b) (occ : ∀ x, ob_occurs K x) :
    ∃ i, Partner K f i ∧ pp_input K e i o := by
  obtain ⟨i,p,r⟩ := ob_supported (ob_start g (se_axis g rep) near many) occ
  exact ⟨i,p,pp_exact.mpr ⟨r,(lg_history r).mp rep⟩⟩

theorem ob_all (r : ReturnsAt K e f o) (x : X) : ob_occurs K x :=
  ⟨o,e,.inr (.inl (r.1.1 x))⟩

/-- The positivity condition now uses only the raw table. -/
theorem ob_exact :
    cl_datum K ↔ (∀ x, ob_occurs K x) ∧ (∃ a b : X, a≠b) ∧
      ∃ e f o, OrbitEquation K e f o ∧ lg_repeat K e o ∧ lg_near K e := by
  constructor
  · intro d
    obtain ⟨e,f,o,h⟩ := cl_unmarked.mp d
    obtain ⟨r,w⟩ := pp_exact.mp h
    exact ⟨ob_all r,px_many (px_cross_of_return r),e,f,o,r.2,
      (lg_history r).mpr w,fun z _ => r.rawOrient z⟩
  rintro ⟨occ,many,e,f,o,g,rep,near⟩
  obtain ⟨i,_,h⟩ := ob_select g rep near many occ
  exact cl_unmarked.mpr ⟨e,i,o,h⟩

/-- No incidence, column, row coverage or enumeration of successors
    has to be posited when the old one-point states must grow. -/
theorem ob_growth :
    cl_datum K ↔ ∃ e f o, OrbitEquation K e f o ∧ lg_repeat K e o ∧ lg_near K e ∧
      ∀ x, ∃ y, Growth.Step K (fun z => z=x) y ∧ y≠x := by
  constructor
  · intro d
    obtain ⟨e,f,o,h⟩ := cl_unmarked.mp d
    obtain ⟨r,w⟩ := pp_exact.mp h
    refine ⟨e,f,o,r.2,(lg_history r).mpr w,fun z _ => r.rawOrient z,?_⟩
    intro x
    obtain ⟨y,xx⟩ := Escape.table_value r x x
    exact ⟨y,.inr ⟨x,x,rfl,rfl,xx⟩,fun eq => ob_strict
      (ob_start r.2 (pp_axis_of r) (fun z _ => r.rawOrient z) (px_many (px_cross_of_return r)))
      x (eq ▸ xx)⟩
  rintro ⟨e,f,o,g,rep,near,step⟩
  obtain ⟨t,_,ne⟩ := step e
  refine ob_exact.mpr ⟨?_,⟨t,e,ne⟩,e,f,o,g,rep,near⟩
  intro x
  obtain ⟨y,h,ny⟩ := step x
  obtain ⟨a,b,ax,_,k⟩ := h.resolve_left ny
  change a=x at ax
  subst a
  exact ⟨b,y,.inl k⟩

#print axioms ob_iff
#print axioms ob_select
#print axioms ob_all
#print axioms ob_exact
#print axioms ob_growth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
