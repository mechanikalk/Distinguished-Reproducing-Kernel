import ReturnExposureBase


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

/-- Reverse the first input of an incident pair about the empty row.
    Neither the reference point nor its axis enters this test. -/
def ev_ref (Q : X → X → Prop) (a b : X) :=
  ∃ j r, Q j b ∧ Origin Q r ∧ IntrinsicSum Q j a r

/-- Apply one motion, allowing any name for its output row. -/
def ev_apply (Q D : X → X → Prop) (x u : X) :=
  ∃ v, D x v ∧ SameRow Q v u

/-- Use the same dilation to transfer the observation of (w,y) to
    every reversed incidence, and displace w by its action on x. -/
def ev_deflect (Q : X → X → Prop) (x y w u : X) :=
  ∃ D v, Dilation Q D ∧
    (∀ a b c, ev_ref Q a b → D a c → SameProbes Q w y c b) ∧
    ev_apply Q D x v ∧ IntrinsicSum Q w v u

/-- Require the displacement on every indistinguishable pair to
    agree with the dilation acting on the intermediate output. -/
def ev_relay (Q : X → X → Prop) (x y w z : X) :=
  ∃ u D, ev_deflect Q x y w u ∧ Dilation Q D ∧
    (∀ a b, SameProbes Q x y a b →
      ∃ c, ev_deflect Q a b a c ∧ ev_apply Q D a c) ∧ ev_apply Q D u z

theorem ev_reference (anc : Anchor Q e) : ev_ref Q e e := by
  obtain ⟨_,_,zero,_,sum,hit⟩ := anc
  exact ⟨_,_,hit,zero,sum⟩

theorem ev_ref_unit (p : Spine Q e f o) (anc : Anchor Q e) (r : ev_ref Q x y) :
    Projective.pairing Q e x y e := by
  obtain ⟨j,_,hit,zero,add⟩ := r
  obtain rfl := p.pin zero
  obtain ⟨a,ra,ja,_⟩ := pair_value p j y
  obtain ⟨b,rb,xb,_⟩ := pair_value p x y
  have op := Seed.moves p.incidence p.moves
  obtain ⟨c,ab⟩ := op.sum_exists p.origin ra rb
  obtain rfl := pair_unique p (add_first p add ja xb ab) (origin_pair p y)
  obtain ⟨_,hz,ea⟩ := (anchor_edge p.incidence p.moves anc ra).mp ((pair_hit p ja).mp hit)
  obtain rfl := p.pin hz
  exact op.cancel p.origin ab (op.commute p.origin ea) ▸ xb

theorem ev_scale_iff (p : Spine Q e f o) (d : Dilation Q D) (de : D e a) :
    ev_apply Q D x u ↔ ProjectiveScale Q e a x u := by
  constructor
  · rintro ⟨_,dv,row⟩
    exact ⟨d.ray de,_,_,d,de,dv,row⟩
  intro h
  obtain ⟨v,dv⟩ := d.total x
  exact ⟨v,dv,pj_same p ⟨d.ray de,_,_,d,de,dv,fun _ => Iff.rfl⟩ h⟩

theorem ev_deflect_iff (p : Spine Q e f o) (anc : Anchor Q e) :
    ev_deflect Q x y w u ↔ Deflect Q e x y w u := by
  constructor
  · rintro ⟨_,_,d,test,image,add⟩
    obtain ⟨a,de⟩ := d.total e
    exact ⟨a,_,test e e a (ev_reference anc) de,(ev_scale_iff p d de).mp image,add⟩
  rintro ⟨a,v,test,image,add⟩
  obtain ⟨D,d,de⟩ := p.moves.dilations a image.1
  refine ⟨D,v,d,?_,(ev_scale_iff p d de).mpr image,add⟩
  intro i j c r dc
  have sc := (ev_scale_iff p d de).mp (show ev_apply Q D i c from ⟨c,dc,fun _ => Iff.rfl⟩)
  have wy := (probe_pair p test a).mpr (p.unit_pair image.1)
  exact (probe_equal p wy (scale_pairing_left p sc (ev_ref_unit p anc r)
    (p.unit_right image.1))).mpr rfl

theorem ev_relay_iff (p : Spine Q e f o) (anc : Anchor Q e) :
    ev_relay Q x y w z ↔ Relay Q e x y w z := by
  constructor
  · rintro ⟨u,_,first,d,follow,last⟩
    obtain ⟨h,de⟩ := d.total e
    refine ⟨u,h,(ev_deflect_iff p anc).mp first,?_,(ev_scale_iff p d de).mp last⟩
    intro i j same
    obtain ⟨c,a,b⟩ := follow i j same
    exact ⟨c,(ev_deflect_iff p anc).mp a,(ev_scale_iff p d de).mp b⟩
  rintro ⟨u,h,first,follow,last⟩
  obtain ⟨D,d,de⟩ := p.moves.dilations h last.1
  refine ⟨u,D,(ev_deflect_iff p anc).mpr first,d,?_,(ev_scale_iff p d de).mpr last⟩
  intro i j same
  obtain ⟨c,a,b⟩ := follow i j same
  exact ⟨c,(ev_deflect_iff p anc).mpr a,(ev_scale_iff p d de).mpr b⟩

#print axioms ev_ref
#print axioms ev_apply
#print axioms ev_deflect
#print axioms ev_relay
#print axioms ev_reference
#print axioms ev_ref_unit
#print axioms ev_scale_iff
#print axioms ev_deflect_iff
#print axioms ev_relay_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
