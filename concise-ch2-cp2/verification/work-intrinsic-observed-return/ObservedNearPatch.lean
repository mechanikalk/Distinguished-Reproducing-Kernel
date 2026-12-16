import ObservedNearSight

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


/-- Only the two marked neighborhoods are inspected. A point there
    must realize its two readings somewhere in the source columns.
    Its comparisons can be copied one at a time, using independently
    chosen witnesses for the other endpoint. -/
def on_patch (K : X → X → X → Prop) (e f a b : X) :=
  ∀ x, Links K e x ∨ Links K f x →
    (∃ y, on_match K e f a b y x) ∧
    ∀ z, ∃ u v, on_match K e f a b x u ∧ on_match K e f a b z v ∧
      (Links K x z ↔ Links K u v)

theorem on_silent (hx : Origin L x) (hu : Origin L u) :
    on_match K e f a b x u := by
  have miss (k l : X) : on_read K x k u l := by
    intro M N m
    exact ⟨fun ⟨_,_,hit⟩ => (hx _ hit).elim,fun ⟨_,_,hit⟩ => (hu _ hit).elim⟩
  exact ⟨miss a e,miss b f⟩

theorem on_localize (h : on_sight K e f) (z : X) : Origin L z ∨
    ∃ U V u, LinkedPair K U V ∧ U u z ∧ (Links K e u ∨ Links K f u) := by
  rcases h z with hz|⟨w,(⟨M,N,m,ew⟩|⟨M,N,m,fw⟩),zw⟩
  · exact .inl hz
  · obtain ⟨u,uz⟩ := m.2.1.2.1 z
    exact .inr ⟨_,_,u,m.swap,uz,.inl ((m.link ew uz).mpr (links_swap zw))⟩
  obtain ⟨u,uz⟩ := m.2.1.2.1 z
  exact .inr ⟨_,_,u,m.swap,uz,.inr ((m.link fw uz).mpr (links_swap zw))⟩

theorem on_expand (h : on_sight K e f) (ex : Links K e t) (q : on_patch K e f a b) :
    on_pair K e f a b := by
  constructor
  · intro w
    rcases on_localize h w with hw|⟨U,V,u,m,uw,near⟩
    · exact ⟨w,on_silent hw hw⟩
    obtain ⟨z,zu⟩ := (q u near).1
    obtain ⟨x,zx⟩ := m.1.1 z
    exact ⟨x,on_follow m zx uw zu⟩
  intro x y
  rcases on_localize h x with hx|⟨U,V,u,m,ux,near⟩
  · obtain ⟨_,v,_,yv,_⟩ := (q t (.inl ex)).2 y
    exact ⟨x,v,on_silent hx hx,yv,fun h => (hx y h).elim,fun h => (hx v h).elim⟩
  obtain ⟨z,zy⟩ := m.2.1.2.1 y
  obtain ⟨p,r,up,zr,eq⟩ := (q u near).2 z
  obtain ⟨w,pw⟩ := m.1.1 p
  obtain ⟨v,rv⟩ := m.2.1.1 r
  exact ⟨w,v,on_follow m ux pw up,on_follow m.swap zy rv zr,
    (m.link ux zy).symm.trans (eq.trans (m.link pw rv))⟩

#print axioms on_patch
#print axioms on_silent
#print axioms on_localize
#print axioms on_expand
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
