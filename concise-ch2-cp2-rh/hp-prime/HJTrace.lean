import HJWalk

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

/-- Read all four entries together, allowing a new name for each output. -/
theorem hj_read (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (fr : PlaneFrame Q e o e e b) (dd : am_mul Q e o d d z)
    (pn : NormAt Q e o p n) (zn : IntrinsicSum Q z n t) :
    (PrimeProbe Q e o K L b d p e o u ∧ PrimeProbe Q e o K L b d o e o h ∧
     PrimeProbe Q e o K L b d p o e v ∧ PrimeProbe Q e o K L b d o o e g) ↔
    SameRow Q u t ∧ SameRow Q h z ∧ SameRow Q v e ∧ SameRow Q g e := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have blank : NormAt Q e o o o := ⟨o,am_star_zero,am_zero_left⟩
  have left := prime_probe_value (v:=u) w k' l' fr dd pn zn am_one_left (am_null w) (zero t).2
  have low := prime_probe_value (v:=h) w k' l' fr dd blank (zero z).2 am_one_left (am_null w) (zero z).2
  have right := prime_probe_value (v:=v) w k' l' fr dd pn zn am_zero_left am_unit (zero e).1
  have high := prime_probe_value (v:=g) w k' l' fr dd blank (zero z).2 am_zero_left am_unit (zero e).1
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨left.mp a,low.mp b,right.mp c,high.mp d⟩
  rintro ⟨a,b,c,d⟩
  exact ⟨left.mpr a,low.mpr b,right.mpr c,high.mpr d⟩

/-- Conversely every choice of four representatives passing those row
    equalities is realized by the original walk. -/
theorem hj_columns (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (dd : am_mul Q e o d d z) (zn : IntrinsicSum Q z n t) :
    ProbeWalk Q e o K L i d p u h v g ↔
    SameRow Q u t ∧ SameRow Q h z ∧ SameRow Q v e ∧ SameRow Q g e := by
  constructor
  · intro walk
    obtain ⟨a,b,ap,fr,read⟩ := hj_single w hi hp walk
    obtain ⟨r,pr,norm⟩ := pn
    have an : NormAt Q e o a n :=
      ⟨r,am_star_move w pr (am_rev ap) am_refl,am_move w norm (am_rev ap) am_refl am_refl⟩
    exact (hj_read w k' l' fr dd an zn).mp read
  intro rows
  obtain ⟨b,fr,_⟩ := frame_complete w (ap_scalar w am_unit) (am_one_live w)
  obtain ⟨xp,xo,yp,yo⟩ := (hj_read w k' l' fr dd pn zn).mpr rows
  exact probe_walk_step (fun _ seed _ => seed) hp (am_one_right w (gaussian_axis w hp.1))
    fr ⟨xp,xo⟩ ⟨yp,yo⟩

/-- The entire trace graph at a prime endpoint, calculated before
    introducing the paired action or a condition on the trace value. -/
theorem hj_trace (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (dd : am_mul Q e o d d z) (en : IntrinsicSum Q e n q) :
    ProbeTrace Q e o K L i d p t ↔ IntrinsicSum Q q z t := by
  obtain ⟨a,zn⟩ := (an_group w).reversible.toProbeSum.total z n
  constructor
  · rintro ⟨u,h,v,g,walk,ug⟩
    obtain ⟨ua,_,_,ge⟩ := (hj_columns w k' l' hi hp pn dd zn).mp walk
    exact defect_assoc w en (an_swap w zn) (an_swap w ((ag_rows w ua ge am_refl).mp ug))
  intro qz
  exact ⟨a,z,e,e,(hj_columns w k' l' hi hp pn dd zn).mpr ⟨am_refl,am_refl,am_refl,am_refl⟩,
    an_swap w (az_rotate w en (an_swap w zn) qz)⟩

#print axioms hj_read
#print axioms hj_columns
#print axioms hj_trace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
