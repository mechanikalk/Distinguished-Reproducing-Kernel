import BinaryReturnNearView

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
variable {U V : X → X → Prop}

theorem bn_reduce (g : br_base K e f o)
    (ho : Origin L o)
    (cov : AxisCover K e o) (vt : on_vertical K e f o) (ex : Links K e t) (x : X) :
    x=o ∨ ∃ M N y, LinkedPair K M N ∧ M y x ∧ (Links K e y ∨ y=f) := by
  obtain ⟨_,pa,ea⟩ := bn_probe g ho cov ex
  rcases lr_touch ho cov ea pa (g.1 x) with ⟨_,⟨_,_,m,eu⟩,xu⟩|xo
  · obtain ⟨y,yx⟩ := m.2.1.2.1 x
    exact .inr ⟨_,_,y,m.swap,yx,.inl ((m.link eu yx).mpr (links_swap xu))⟩
  rcases vt x (flip xo) with eq|⟨_,_,m,fx⟩
  · exact .inl eq
  exact .inr ⟨_,_,f,m,fx,.inr rfl⟩

theorem bn_lift (g : br_base K e f o)
    (ho : Origin L o)
    (cov : AxisCover K e o) (ex : Links K e t) (vt : on_vertical K e f o)
    (q : rn_matrix K e f a b) : on_single K e f a b := by
  intro x hx
  refine ⟨(q x hx).1,?_⟩
  intro z
  rcases bn_reduce g ho cov vt ex z with rfl|⟨M,N,y,m,yz,hy⟩
  · obtain ⟨u,_,xu,_⟩ := (q x hx).2 x hx
    exact ⟨u,_,xu,on_silent ho ho,fun h => (ho _ (links_swap h)).elim,
      fun h => (ho _ (links_swap h)).elim⟩
  obtain ⟨u,v,xu,yv,read⟩ := (q x hx).2 y hy
  obtain ⟨w,vw⟩ := m.1.1 v
  exact ⟨u,w,xu,on_follow m yz vw yv,(m.probe_row yz (fun _ => Iff.rfl)).symm.trans
    ((read M N m).trans (m.probe_row vw (fun _ => Iff.rfl)))⟩

theorem bn_spread (g : br_base K e f o)
    (ho : Origin L o)
    (cov : AxisCover K e o) (vt : on_vertical K e f o) (ex : Links K e t)
    (q : on_single K e f a b) : on_pair K e f a b := by
  constructor
  · intro w
    rcases bn_reduce g ho cov vt ex w with rfl|⟨U,V,u,m,uw,near⟩
    · exact ⟨_,on_silent ho ho⟩
    obtain ⟨z,zu⟩ := (q u near).1
    obtain ⟨x,zx⟩ := m.1.1 z
    exact ⟨x,on_follow m zx uw zu⟩
  intro x y
  rcases bn_reduce g ho cov vt ex x with rfl|⟨U,V,u,m,ux,near⟩
  · obtain ⟨_,v,_,yv,_⟩ := (q t (.inl ex)).2 y
    exact ⟨_,v,on_silent ho ho,yv,fun h => (ho _ h).elim,fun h => (ho _ h).elim⟩
  obtain ⟨z,zy⟩ := m.2.1.2.1 y
  obtain ⟨p,r,up,zr,eq⟩ := (q u near).2 z
  obtain ⟨w,pw⟩ := m.1.1 p
  obtain ⟨v,rv⟩ := m.2.1.1 r
  exact ⟨w,v,on_follow m ux pw up,on_follow m.swap zy rv zr,
    (m.link ux zy).symm.trans (eq.trans (m.link pw rv))⟩

theorem bn_near (g : br_base K e f o)
    (det : rl_detect L e f) (ho : Origin L o)
    (cov : AxisCover K e o) (test : rn_pivot K e f) (vt : on_vertical K e f o) : lg_near K e := by
  intro x ex
  have pin := bn_vpin det g ho cov vt
  obtain ⟨a,b,p⟩ := test x ex
  obtain ⟨u,_,xu,_,_,au⟩ := (p x (.inl ex)).2 f (.inr rfl)
  have c := on_coupled pin (bn_spread g ho cov vt ex (bn_lift g ho cov ex vt (rn_strip p)))
  exact ⟨u,_,c,xu,au rfl⟩

#print axioms bn_reduce
#print axioms bn_lift
#print axioms bn_spread
#print axioms bn_near
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

