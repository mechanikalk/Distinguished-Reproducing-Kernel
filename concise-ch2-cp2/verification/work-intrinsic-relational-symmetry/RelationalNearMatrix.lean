import RelationalNearBasis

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


/-- The inspected matrix uses the same small set on both sides.
    A probe may vary over all linked changes. Neither endpoint
    ranges over the rest of the carrier. -/
def rn_matrix (K : X → X → X → Prop) (e f a b : X) :=
  ∀ x, Links K e x ∨ x=f →
    (∃ z, on_match K e f a b z x) ∧
    ∀ y, Links K e y ∨ y=f →
      ∃ u v, on_match K e f a b x u ∧ on_match K e f a b y v ∧ on_read K x y u v

theorem rn_copy (c : Coupled K D) (ae : D a e) (bf : D b f) :
    rn_matrix K e f a b := by
  have read {x u : X} (xu : D x u) : on_match K e f a b x u :=
    ⟨c.2.2 xu ae,c.2.2 xu bf⟩
  intro x _
  obtain ⟨z,zx⟩ := c.2.1 x
  refine ⟨⟨z,read zx⟩,?_⟩
  intro y _
  obtain ⟨u,xu⟩ := c.1 x
  obtain ⟨v,yv⟩ := c.1 y
  exact ⟨u,v,read xu,read yv,c.2.2 xu yv⟩

/-- Sliding the second point along a linked leg is one of the
    available probes. Thus only representatives need to be matched. -/
theorem rn_lift (g : OrbitEquation K e f o) (ho : Origin L o)
    (cov : AxisCover K e o) (ex : Links K e t) (vt : on_vertical K e f o)
    (q : rn_matrix K e f a b) : on_single K e f a b := by
  intro x hx
  refine ⟨(q x hx).1,?_⟩
  intro z
  rcases on_reduce g ho cov vt ex z with rfl|⟨M,N,y,m,yz,hy⟩
  · obtain ⟨u,_,xu,_⟩ := (q x hx).2 x hx
    exact ⟨u,_,xu,on_silent ho ho,fun h => (ho _ (links_swap h)).elim,
      fun h => (ho _ (links_swap h)).elim⟩
  obtain ⟨u,v,xu,yv,read⟩ := (q x hx).2 y hy
  obtain ⟨w,vw⟩ := m.1.1 v
  exact ⟨u,w,xu,on_follow m yz vw yv,(m.probe_row yz (fun _ => Iff.rfl)).symm.trans
    ((read M N m).trans (m.probe_row vw (fun _ => Iff.rfl)))⟩

theorem rn_matrix_iff (g : OrbitEquation K e f o) (ho : Origin L o)
    (cov : AxisCover K e o) (ex : Links K e t) (vt : on_vertical K e f o) :
    rn_matrix K e f a b ↔ on_single K e f a b := by
  refine ⟨rn_lift g ho cov ex vt,?_⟩
  intro q
  have pop : Seed.Populated K :=
    ex.elim (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩) (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩)
  have pin := on_vpin g (g.productive.mp pop) ho cov vt
  have full := on_spread g ho cov vt ex q
  have c := on_coupled pin full
  intro x hx
  refine ⟨(q x hx).1,?_⟩
  intro y _
  obtain ⟨u,xu⟩ := c.1 x
  obtain ⟨v,yv⟩ := c.1 y
  exact ⟨u,v,xu,yv,c.2.2 xu yv⟩

#print axioms rn_matrix
#print axioms rn_copy
#print axioms rn_lift
#print axioms rn_matrix_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
