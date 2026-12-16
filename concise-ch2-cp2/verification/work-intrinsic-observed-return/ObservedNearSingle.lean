import ObservedNearVertical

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


/-- Inspect a single neighborhood and one extra row at f. -/
def on_single (K : X → X → X → Prop) (e f a b : X) :=
  ∀ x, Links K e x ∨ x=f →
    (∃ y, on_match K e f a b y x) ∧
    ∀ z, ∃ u v, on_match K e f a b x u ∧ on_match K e f a b z v ∧
      (Links K x z ↔ Links K u v)

theorem on_spread (g : OrbitEquation K e f o) (ho : Origin L o)
    (cov : AxisCover K e o) (vt : on_vertical K e f o) (ex : Links K e t)
    (q : on_single K e f a b) : on_pair K e f a b := by
  constructor
  · intro w
    rcases on_reduce g ho cov vt ex w with rfl|⟨U,V,u,m,uw,near⟩
    · exact ⟨_,on_silent ho ho⟩
    obtain ⟨z,zu⟩ := (q u near).1
    obtain ⟨x,zx⟩ := m.1.1 z
    exact ⟨x,on_follow m zx uw zu⟩
  intro x y
  rcases on_reduce g ho cov vt ex x with rfl|⟨U,V,u,m,ux,near⟩
  · obtain ⟨_,v,_,yv,_⟩ := (q t (.inl ex)).2 y
    exact ⟨_,v,on_silent ho ho,yv,fun h => (ho _ h).elim,fun h => (ho _ h).elim⟩
  obtain ⟨z,zy⟩ := m.2.1.2.1 y
  obtain ⟨p,r,up,zr,eq⟩ := (q u near).2 z
  obtain ⟨w,pw⟩ := m.1.1 p
  obtain ⟨v,rv⟩ := m.2.1.1 r
  exact ⟨w,v,on_follow m ux pw up,on_follow m.swap zy rv zr,
    (m.link ux zy).symm.trans (eq.trans (m.link pw rv))⟩

theorem on_single_near (g : OrbitEquation K e f o) (ho : Origin L o)
    (cov : AxisCover K e o) (vt : on_vertical K e f o)
    (test : ∀ x, Links K e x → ∃ a b, Aligned L a x ∧ on_single K e f a b) :
    lg_near K e := by
  intro x ex
  have pop : Seed.Populated K :=
    ex.elim (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩) (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩)
  obtain ⟨a,b,ax,q⟩ := test x ex
  exact on_reaches (on_vpin g (g.productive.mp pop) ho cov vt)
    (on_spread g ho cov vt ex q) ax

theorem on_one_iff : cl_datum K ↔
    ∃ e f o t, OrbitEquation K e f o ∧ lg_repeat K e o ∧ Origin L o ∧ Links K e t ∧
      on_vertical K e f o ∧
      ∀ x, Links K e x → ∃ a b, Aligned L a x ∧ on_single K e f a b := by
  constructor
  · intro d
    obtain ⟨e,f,o,h⟩ := cl_unmarked.mp d
    obtain ⟨r,history⟩ := pp_exact.mp h
    obtain ⟨t,et,_⟩ := px_contact r
    refine ⟨e,f,o,t,r.2,(lg_history r).mpr history,r.spine.origin,et,on_vertical_of r,?_⟩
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
  rintro ⟨e,f,o,t,g,rep,ho,et,vt,test⟩
  exact se_datum.mpr ⟨⟨e,o,fun eq => ho t (eq ▸ et)⟩,e,o,⟨f,g⟩,rep,
    on_single_near g ho (lg_cover rep) vt test,t,et⟩

#print axioms on_single
#print axioms on_spread
#print axioms on_single_near
#print axioms on_one_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
