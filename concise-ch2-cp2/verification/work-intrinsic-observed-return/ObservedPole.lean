import ObservedZero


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

/-- Any populated table already contains a cell with output o
    at the unit column. No incident edge, fixed row, finite set
    of successors or occupancy of that column is supplied. -/
theorem ob_pole (q : ob_frame K e f o) (pop : Seed.Populated K) :
    ∃ x, Partner K e x ∧ K x e o := by
  have s := q.1.productive.mp pop
  obtain ⟨M,sl,oe⟩ := s.slides
  obtain ⟨x,xo⟩ := sl.onto o
  have px := ob_minus q sl oe xo
  have rad : Radial L e x := by
    right
    rintro ⟨a,ea,xa⟩
    obtain ⟨_,fi,r⟩ := q.2.2.2.2 _ _ ea
    have u := ob_slide fi sl
    rcases (r.spine.predecessor u oe xo).1 with eq|n
    · subst x
      exact (lg_miss r u oe xo).2 (lg_predecessor r u oe xo)
    exact n ⟨a,ea,xa⟩
  obtain ⟨_,_,_,_,_,h,t,_,tick,stop,_,path⟩ := id s
  have zero := ob_track q s tick stop path
  have ae := aligned_address (K:=K) (e:=e) (y:=e) ⟨e,.inl rfl,fun _ => Iff.rfl⟩
  have ax := aligned_address px.aligned
  have xe : SymmetryPairing K e x e x := by
    refine ⟨rad,?_⟩
    intro P N i j m ei ej
    obtain ⟨v,vx⟩ := m.2.1.2.1 x
    exact ⟨fun l => links_swap ((m.link ei vx).mp ((m.link ej vx).mpr (links_swap l))),
      fun l => links_swap ((m.link ej vx).mp ((m.link ei vx).mpr (links_swap l)))⟩
  have hit := (q.1.read x e o).mpr ⟨ax,ae,h,t,o,tick,stop,⟨x,M,xe,sl,oe,xo⟩,zero⟩
  exact ⟨x,px,hit⟩

/-- Incidence at the first mark is now exactly the existence of
    all addresses together with one occupied cell. -/
theorem ob_observe (q : ob_frame K e f o) (pop : Seed.Populated K)
    (addr : ∀ x, Address K e x) : ∃ i, Partner K f i ∧ ReturnsAt K e i o := by
  obtain ⟨x,_,h⟩ := ob_pole q pop
  exact q.2.2.2.2 x e (.inl ⟨o,e,h,lg_constant q.1 pop q.2.2.1 addr⟩)

/-- A point occurs as either input or output of any actual comparison. -/
def ob_occurs (K : X → X → X → Prop) (x : X) :=
  ∃ y z, K x y z ∨ K y x z ∨ K y z x

theorem ob_address (g : OrbitEquation K e f o) (seen : ob_occurs K x) : Address K e x := by
  obtain ⟨u,v,h|h|h⟩ := seen
  · exact ((g.read _ _ _).mp h).1
  · exact ((g.read _ _ _).mp h).2.1
  exact aligned_address ⟨x,lg_radial g h,fun _ => Iff.rfl⟩

theorem ob_active (seen : ob_occurs K x) : Seed.Populated K := by
  obtain ⟨u,v,h|h|h⟩ := seen
  · exact ⟨_,_,_,h⟩
  · exact ⟨_,_,_,h⟩
  exact ⟨_,_,_,h⟩

theorem ob_supported (q : ob_frame K e f o) (occ : ∀ x, ob_occurs K x) :
    ∃ i, Partner K f i ∧ ReturnsAt K e i o :=
  ob_observe q (ob_active (occ e)) (fun _ => ob_address q.1 (occ _))

#print axioms ob_pole
#print axioms ob_observe
#print axioms ob_occurs
#print axioms ob_address
#print axioms ob_active
#print axioms ob_supported
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
