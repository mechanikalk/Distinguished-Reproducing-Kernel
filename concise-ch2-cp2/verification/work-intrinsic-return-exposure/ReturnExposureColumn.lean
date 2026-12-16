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

/-- Testing a point for the origin reduces to an axial test. -/
theorem ev_origin (p : Spine Q e f o) (x : X) : Origin Q x ∨ ¬ Origin Q x := by
  obtain ⟨_,_,m,xa,ra⟩ := p.orbits.transitive x
  exact (p.split ra).imp (m.origin xa).mpr (fun n z => n ((m.origin xa).mp z))

/-- A displacement invisible to the probes missing y vanishes
    at every point of the annihilator, including the origin. -/
theorem ev_offset (p : Spine Q e f o) (s : ev_step Q x y u) (d : IntrinsicSum Q x v u)
    (yw : Projective.pairing Q e y w o) : Projective.pairing Q e v w o := by
  rcases ev_origin p w with hw|nw
  · obtain rfl := p.pin hw
    exact pair_origin p v
  have same := s w ((silent_iff p nw).mpr yw)
  obtain ⟨a,ra,xa,_⟩ := pair_value p x w
  have ua : Projective.pairing Q e u w a := by
    refine ⟨ra,?_⟩
    intro t z tz
    obtain ⟨i,wi,iz⟩ := pj_direction tz
    have transfer (j : X) : Q j i ↔ Q j z :=
      ⟨fun hit => p.symmetric ((iz j).mp (p.symmetric hit)),
        fun hit => p.symmetric ((iz j).mpr (p.symmetric hit))⟩
    exact (xa.2 t z tz).trans ((transfer x).symm.trans ((same i wi).trans (transfer u)))
  obtain ⟨_,rb,vb,_⟩ := pair_value p v w
  have op := Seed.moves p.incidence p.moves
  obtain ⟨_,ab⟩ := op.sum_exists p.origin ra rb
  obtain rfl := pair_unique p (add_first p d xa vb ab) ua
  exact op.cancel p.origin ab (op.plus_zero ra p.origin) ▸ vb

/-- The annihilator detects exactly the direction of y.
    When y is zero all probes must agree. -/
theorem ev_along (p : Spine Q e f o) (s : ev_step Q x y u) : AlongColumn Q e x y u := by
  rcases ev_origin p y with hy|ny
  · have yz := p.pin hy
    subst y
    have row : SameRow Q x u := fun k => s k (fun t _ => p.origin t) k (.inl rfl)
    obtain ⟨_,_,_,_,_,_,gx,go,a,b,xx⟩ :=
      (p.incidence.intrinsic_sum p.moves _ _ _).mpr ((sum_laws p).reversible.zero p.origin x).2
    exact ⟨e,o,⟨.inl rfl,Eq,o,identity_dilation Q,rfl,rfl,fun _ => Iff.rfl⟩,
      (p.incidence.intrinsic_sum p.moves _ _ _).mp
        ⟨_,_,_,_,_,_,gx,go,a,b,pj_grid p xx row⟩⟩
  obtain ⟨_,d⟩ := gap_displace p u x
  obtain ⟨_,yw,ker⟩ := pj_annihilator p ny
  obtain ⟨_,a⟩ := along_scale p ny (ker _ (ev_offset p s d yw))
  exact ⟨_,_,a,d⟩

theorem ev_observe (p : Spine Q e f o) (s : AlongColumn Q e x y u) : ev_step Q x y u := by
  obtain ⟨_,v,c,d⟩ := s
  intro k q t rt
  rcases ev_origin p k with hk|nk
  · have hy : Origin Q y := fun i => q i (swap_radial (zero_axis hk))
    have yz := p.pin hy
    subst y
    have hv := p.pin (show Origin Q v from fun i h =>
      p.origin e (p.symmetric ((pair_hit p
        (scale_pairing_left p c (origin_pair p i) (p.times_zero_right c.1))).mp h)))
    subst v
    exact (sum_laws p).single ((sum_laws p).reversible.zero p.origin x).2 d t
  have zero := scale_pairing_left p c (silent_pair p q) (p.times_zero_right c.1)
  obtain ⟨_,ra,xa,_⟩ := pair_value p x k
  have ua := add_first p d xa zero ((Seed.moves p.incidence p.moves).plus_zero ra p.origin)
  obtain ⟨i,sc⟩ := radial_scale p nk rt
  exact (xa.2 i t sc).symm.trans (ua.2 i t sc)

theorem ev_column (p : Spine Q e f o) : ev_step Q x y u ↔ AlongColumn Q e x y u :=
  ⟨ev_along p,ev_observe p⟩

theorem ev_path (p : Spine Q e f o) : ev_link Q x y u v ↔ ShearPath Q e x y u v := by
  constructor
  · intro r A h
    exact r A ⟨fun _ _ _ c => h.left (ev_along p c),
      fun _ _ _ c => h.right (ev_along p c),fun _ _ => h.flat⟩
  intro r A h
  exact r A ⟨fun c => h.1 _ _ _ (ev_observe p c),
    fun c => h.2.1 _ _ _ (ev_observe p c),h.2.2 _ _⟩

#print axioms ev_origin
#print axioms ev_offset
#print axioms ev_along
#print axioms ev_observe
#print axioms ev_column
#print axioms ev_path
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
