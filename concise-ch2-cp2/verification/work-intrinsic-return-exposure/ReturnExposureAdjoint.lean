import ReturnExposureDeflect
import ReturnExposurePull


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


variable {L : X → X → X → Prop}
variable {s n g : X}

theorem ev_scale_right (p : Spine Q e f o) (sy : ProjectiveScale Q e a y u)
    (adj : Adjoint Q e f a b) (xy : Projective.pairing Q e x y c)
    (cb : Times Q e f c b d) : Projective.pairing Q e x u d := by
  obtain ⟨_,rv,yx,_⟩ := pair_value p y x
  obtain ⟨_,av⟩ := p.product sy.1 rv
  obtain ⟨_,_,xu,_⟩ := pair_value p x u
  have g := pair_hermitian p (scale_pairing_left p sy yx av) xu
  exact adjoint_unique p g (Adjoint.product p adj (pair_hermitian p yx xy) av cb) ▸ xu

/-- Swapping inputs gives the adjoint action on all probes. -/
theorem ev_adjoint (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (r : ev_relay Q x y w u) (s : ev_relay Q y x t v) :
    SameProbes Q w v u t := by
  obtain ⟨_,wy,_,sx,_,aw,_,h,su⟩ := (relay_iff p).mp ((ev_relay_iff p anc).mp r)
  obtain ⟨_,tx,_,sy,_,at',_,k,sv⟩ := (relay_iff p).mp ((ev_relay_iff p anc).mp s)
  obtain ⟨_,ra,wt,_⟩ := pair_value p w t
  obtain ⟨_,rb,xt,_⟩ := pair_value p x t
  obtain ⟨_,prod⟩ := p.product wy.1 rb
  obtain ⟨_,add⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin ra (product_axis prod)
  have left := add_first p aw wt (scale_pairing_left p sx xt prod) add
  have right := add_second p at' wt (ev_scale_right p sy (pair_hermitian p tx xt) wy prod) add
  obtain ⟨_,last⟩ := p.product su.1 left.1
  exact (probe_equal p (ev_scale_right p sv (form_hermitian p k h) right (ab last))
    (scale_pairing_left p su left last)).mpr rfl

theorem ev_exists (p : Spine Q e f o) (anc : Anchor Q e) (x y w : X) :
    ∃ u, ev_relay Q x y w u := by
  obtain ⟨u,k⟩ := relay_total p x y w
  exact ⟨u,(ev_relay_iff p anc).mpr k⟩

theorem ev_relay_pull (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (x y : X) : ev_pull Q (ev_relay Q x y) := by
  refine ⟨ev_exists p anc x y,?_⟩
  intro k
  obtain ⟨j,m⟩ := ev_exists p anc y x k
  exact ⟨j,fun r => ev_adjoint p anc ab r m⟩

#print axioms ev_scale_right
#print axioms ev_adjoint
#print axioms ev_exists
#print axioms ev_relay_pull
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
