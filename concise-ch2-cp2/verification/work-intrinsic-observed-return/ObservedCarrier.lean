import ObservedMotion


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

/-- A returned frame satisfies the probe tests on the original
    neighborhood, using the two source columns of an actual motion. -/
theorem ob_check (h : pp_input K e f o) : ob_tests K e f o := by
  obtain ⟨r,hist⟩ := pp_exact.mp h
  refine ⟨r.2,(lg_history r).mpr hist,ob_missed r,on_vertical_of r,?_⟩
  intro x _
  obtain ⟨y,D,c,xy,ay⟩ := r.rawOrient x
  obtain ⟨a,ae⟩ := c.2.1 e
  obtain ⟨b,bf⟩ := c.2.1 f
  refine ⟨a,b,four_aligned c.bridge.flip ae xy ay,?_⟩
  intro u _
  obtain ⟨z,zu⟩ := c.2.1 u
  refine ⟨⟨z,c.2.2 zu ae,c.2.2 zu bf⟩,?_⟩
  intro v
  obtain ⟨w,uw⟩ := c.1 u
  obtain ⟨l,vl⟩ := c.1 v
  exact ⟨w,l,⟨c.2.2 uw ae,c.2.2 uw bf⟩,⟨c.2.2 vl ae,c.2.2 vl bf⟩,c.bridge.edge uw vl⟩

def ob_datum (K : X → X → X → Prop) :=
  (∀ x, ob_occurs K x) ∧ ∃ e f o, ob_tests K e f o

theorem ob_equivalent : ob_datum K ↔ cl_datum K := by
  constructor
  · rintro ⟨occ,e,f,o,test⟩
    obtain ⟨_,_,i,_,h⟩ := ob_recover test occ
    exact cl_unmarked.mpr ⟨e,i,o,h⟩
  intro d
  obtain ⟨e,f,o,h⟩ := cl_unmarked.mp d
  exact ⟨ob_all (pp_exact.mp h).1,e,f,o,ob_check h⟩

/-- The names of the comparisons themselves, with proof-irrelevant
    evidence of occurrence. The relation keeps all three slots. -/
def ob_table (K : X → X → X → Prop) (a b c : Subtype (ob_occurs K)) :=
  K a.val b.val c.val

theorem ob_lift (h : K a b c) :
    ∃ x y z, ob_table K x y z ∧ x.val=a ∧ y.val=b ∧ z.val=c :=
  ⟨⟨a,b,c,.inl h⟩,⟨b,a,c,.inr (.inl h)⟩,⟨c,a,b,.inr (.inr h)⟩,h,rfl,rfl,rfl⟩

theorem ob_support (K : X → X → X → Prop) (x : Subtype (ob_occurs K)) :
    ob_occurs (ob_table K) x := by
  obtain ⟨a,b,h|h|h⟩ := x.property
  · exact ⟨⟨a,_,_,.inr (.inl h)⟩,⟨b,_,_,.inr (.inr h)⟩,.inl h⟩
  · exact ⟨⟨a,_,_,.inl h⟩,⟨b,_,_,.inr (.inr h)⟩,.inr (.inl h)⟩
  exact ⟨⟨a,_,_,.inl h⟩,⟨b,_,_,.inr (.inl h)⟩,.inr (.inr h)⟩

/-- No support premise on the carrier formed by actual comparisons.
    The tests are evaluated there, including the orbit equation. -/
theorem ob_intrinsic :
    cl_datum (ob_table K) ↔ ∃ e f o, ob_tests (ob_table K) e f o := by
  refine ob_equivalent.symm.trans ?_
  exact ⟨fun d => d.2,fun h => ⟨ob_support K,h⟩⟩

/-- More generally the names can be presented by any exact enumeration
    of the occurrences. The presentation need not choose representatives. -/
theorem ob_present {Y : Type} (j : Y → X)
    (names : ∀ x, ob_occurs K x ↔ ∃ a, j a=x) :
    let T := fun a b c => K (j a) (j b) (j c)
    cl_datum T ↔ ∃ e f o, ob_tests T e f o := by
  intro T
  have occ (a : Y) : ob_occurs T a := by
    obtain ⟨x,y,h⟩ := (names (j a)).mpr ⟨a,rfl⟩
    have hx : ob_occurs K x := by
      rcases h with h|h|h
      · exact ⟨_,_,.inr (.inl h)⟩
      · exact ⟨_,_,.inl h⟩
      exact ⟨_,_,.inl h⟩
    have hy : ob_occurs K y := by
      rcases h with h|h|h
      · exact ⟨_,_,.inr (.inr h)⟩
      · exact ⟨_,_,.inr (.inr h)⟩
      exact ⟨_,_,.inr (.inl h)⟩
    obtain ⟨u,rfl⟩ := (names _).mp hx
    obtain ⟨v,rfl⟩ := (names _).mp hy
    exact ⟨u,v,h⟩
  exact ob_equivalent.symm.trans ⟨fun d => d.2,fun t => ⟨occ,t⟩⟩

#print axioms ob_check
#print axioms ob_datum
#print axioms ob_equivalent
#print axioms ob_table
#print axioms ob_lift
#print axioms ob_support
#print axioms ob_intrinsic
#print axioms ob_present
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
