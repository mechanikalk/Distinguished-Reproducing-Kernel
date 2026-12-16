import ObservedNearBasis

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


variable {S T : X → Prop}

local notation "L" => Links K
variable {U V : X → X → Prop}


/-- The two marked columns distinguish incidence rows. -/
def on_pin (K : X → X → X → Prop) (e f : X) :=
  ∀ u v, on_match K e f e f u v → SameRow (Links K) u v

/-- Every requested pair of readings occurs. For a pair of points
    inspected together, its comparison can be reproduced with those
    readings. Witnesses may depend on both points. -/
def on_pair (K : X → X → X → Prop) (e f a b : X) :=
  (∀ u, ∃ x, on_match K e f a b x u) ∧
  ∀ x y, ∃ u v, on_match K e f a b x u ∧ on_match K e f a b y v ∧
    (Links K x y ↔ Links K u v)

theorem on_total (q : on_pair K e f a b) (x : X) :
    ∃ u, on_match K e f a b x u := by
  obtain ⟨u,_,p,_⟩ := q.2 x x
  exact ⟨u,p⟩

/-- No global correspondence is selected. Every possible match
    works, even if the endpoints were obtained in different pairs. -/
theorem on_join (pin : on_pin K e f) (q : on_pair K e f a b)
    (xu : on_match K e f a b x u) (yv : on_match K e f a b y v) :
    Links K x y ↔ Links K u v := by
  obtain ⟨p,t,xp,yt,test⟩ := q.2 x y
  have pu := pin p u (on_equal _ xp xu)
  have tv := pin t v (on_equal _ yt yv)
  exact test.trans ((pu t).trans
    ⟨fun h => links_swap ((tv u).mp (links_swap h)),fun h => links_swap ((tv u).mpr (links_swap h))⟩)

theorem on_coupled (pin : on_pin K e f) (q : on_pair K e f a b) :
    Coupled K (on_match K e f a b) := by
  refine ⟨on_total q,q.1,?_⟩
  intro x y u v xu yv M N m
  obtain ⟨z,yz⟩ := m.1.1 y
  obtain ⟨w,vw⟩ := m.1.1 v
  exact (m.probe_row yz (fun _ => Iff.rfl)).trans
    ((on_join pin q xu (on_follow m yz vw yv)).trans
      (m.probe_row vw (fun _ => Iff.rfl)).symm)

/-- The first tested column is taken to the marked point's row.
    This normalization follows from the other observations. -/
theorem on_center (pin : on_pin K e f) (q : on_pair K e f a b)
    (av : on_match K e f a b a v) : SameRow L e v := by
  intro z
  obtain ⟨t,tz⟩ := q.1 z
  have h := (on_eval tz.1).symm.trans (on_join pin q tz av)
  exact ⟨fun l => links_swap (h.mp (links_swap l)),fun l => links_swap (h.mpr (links_swap l))⟩

theorem on_reaches (pin : on_pin K e f) (q : on_pair K e f a b) (a' : Aligned L a x) :
    lr_reaches K e x := by
  obtain ⟨v,av⟩ := on_total q a
  obtain ⟨u,xu⟩ := on_total q x
  have c := on_coupled pin q
  have root := on_center pin q av
  obtain ⟨z,rz,zu⟩ := four_aligned c.bridge av xu a'
  refine ⟨u,_,c,xu,?_⟩
  rcases rz with eq|no
  · subst z
    exact ⟨e,.inl rfl,fun k => (root k).trans (zu k)⟩
  exact ⟨z,.inr (fun ⟨t,et,zt⟩ => no ⟨t,(root t).mp et,zt⟩),zu⟩

#print axioms on_pin
#print axioms on_pair
#print axioms on_total
#print axioms on_join
#print axioms on_coupled
#print axioms on_center
#print axioms on_reaches
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
