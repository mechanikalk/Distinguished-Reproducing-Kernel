import BWReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f p h x y c u : X}

def BTSpin (Q : X → X → Prop) (e o p h : X) : Prop :=
  rc_count Q e o h ∧ ¬ CongruentCount Q e o p h e ∧
    ∃ k, hs_cube Q e o h k ∧ CongruentCount Q e o p k e

def BTNext (Q : X → X → Prop) (e o p h x y : X) : Prop :=
  ∃ b, am_mul Q e o h x b ∧ CongruentCount Q e o p b y

/-- The third multiplication returns the starting row. Working
    backwards from that row excludes zero and every fixed step. -/
theorem bt_cube (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (spin : BTSpin Q e o p h)
    (hx : rc_count Q e o x) (xp : Smaller Q e o x p) (nx : ¬ SameRow Q x o) :
    ∃ y z, rc_count Q e o y ∧ rc_count Q e o z ∧ Smaller Q e o y p ∧ Smaller Q e o z p ∧
      ¬ SameRow Q y o ∧ ¬ SameRow Q z o ∧ ¬ SameRow Q x y ∧ ¬ SameRow Q x z ∧
      ¬ SameRow Q y z ∧ BTNext Q e o p h x y ∧ BTNext Q e o p h y z ∧ BTNext Q e o p h z x := by
  obtain ⟨hh,ne,k,⟨j,h2,h3⟩,ke⟩ := spin
  obtain ⟨a,ha,hX⟩ := cd_mul w hh hx
  obtain ⟨_,y,hi,hy,yp,_,pi',iy⟩ := residue_exists w ha hp.1 hp.2.1
  have ay := residue_symm (residue_add_multiple w hy hp.1 hp.2.1 hi pi' (an_swap w iy))
  obtain ⟨b,hb,hY⟩ := cd_mul w hh hy
  obtain ⟨_,z,hl,hz,zp,_,pl,lz⟩ := residue_exists w hb hp.1 hp.2.1
  have bz := residue_symm (residue_add_multiple w hz hp.1 hp.2.1 hl pl (an_swap w lz))
  obtain ⟨v,_,hZ⟩ := cd_mul w hh hz
  obtain ⟨s,hs,hA⟩ := cd_mul w hh ha
  obtain ⟨t,_,hS⟩ := cd_mul w hh hs
  have kx := am_compose w h3 (am_compose w h2 hX hA) hS
  have tx := residue_mul_right w hp.1 hp.2.1 ke hx kx am_one_left
  have same := residue_refl w hh hp.1 hp.2.1
  have sz := residue_trans w hp.1 (residue_mul w hp.1 hp.2.1 same ay hA hY) bz
  have vx := residue_trans w hp.1 (residue_symm (residue_mul w hp.1 hp.2.1 same sz hS hZ)) tx
  have px : ¬ CountDvd Q e o p x := by
    rintro ⟨m,hm,pm⟩
    have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
    exact nx (residue_small_eq w hp.1 hx (rc_null am_refl) xp ⟨p,hp.1,hp.2.1,(zero p).1⟩
      (residue_symm (residue_add_multiple w (rc_null am_refl) hp.1 hp.2.1 hm pm (zero x).1)))
  have back {r l g : X} (hr : rc_count Q e o r) (mul : am_mul Q e o h r l)
      (next : CongruentCount Q e o p l g) (pg : ¬ CountDvd Q e o p g) :
      ¬ CountDvd Q e o p r ∧ ¬ SameRow Q r o ∧ ¬ SameRow Q r g := by
    have rh := aq_comm w mul (cd_axis w hr)
    have pr : ¬ CountDvd Q e o p r := fun div =>
      pg (residue_dvd_transport w hp.1 next (cd_trans w div ⟨h,hh,rh⟩))
    refine ⟨pr,fun ro => pr (cd_zero w hp.1 ro),?_⟩
    intro eq
    have lr := residue_trans w hp.1 next (residue_symm (residue_of_row w hp.1 hp.2.1 hr eq))
    exact ne ((bw_cancel w hp hr pr hh (count_one w) rh (am_one_right w (cd_axis w hr))).mp lr)
  obtain ⟨pz,nz,zx⟩ := back hz hZ vx px
  obtain ⟨py,ny,yz⟩ := back hy hY bz pz
  exact ⟨y,z,hy,hz,yp,zp,ny,nz,(back hx hX ay py).2.2,fun eq => zx (am_rev eq),yz,
    ⟨a,hX,ay⟩,⟨b,hY,bz⟩,⟨v,hZ,vx⟩⟩

/-- The new abscissa has the same cube modulo the prime, so the
    ordinate in the original cell works without any change. -/
theorem bt_preserve (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (spin : BTSpin Q e o p h)
    (hc : rc_count Q e o c) (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (step : BTNext Q e o p h x y) (hit : BQPoint Q e o p c x u) : BQPoint Q e o p c y u := by
  obtain ⟨hh,_,k,⟨j,h2,h3⟩,ke⟩ := spin
  obtain ⟨b,hX,by'⟩ := step
  obtain ⟨a,l,t,⟨r,xx,xr⟩,ac,uu,lt⟩ := hit
  have hr := count_mul w hx hx xx
  obtain ⟨s,_,jr⟩ := cd_mul w (count_mul w hh hh h2) hr
  obtain ⟨v,_,ka⟩ := cd_mul w (residue_counts w hp.1 ke).1 (count_mul w hx hr xr)
  obtain ⟨i,hi,yy⟩ := cd_mul w hy hy
  obtain ⟨g,_,yi⟩ := cd_mul w hy hi
  have si := residue_mul w hp.1 hp.2.1 by' by' (aq_quad w h2 xx hX hX jr) yy
  have vg := residue_mul w hp.1 hp.2.1 by' si (aq_quad w h3 xr hX jr ka) yi
  have va := residue_mul_right w hp.1 hp.2.1 ke (count_mul w hx hr xr) ka am_one_left
  have ga := residue_trans w hp.1 (residue_symm vg) va
  obtain ⟨m,gc⟩ := (an_group w).reversible.toProbeSum.total g c
  exact ⟨g,m,t,⟨i,yy,yi⟩,gc,uu,residue_trans w hp.1 (residue_add_right w hp.1 hp.2.1 ga hc gc ac) lt⟩

#print axioms BTSpin
#print axioms BTNext
#print axioms bt_cube
#print axioms bt_preserve
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
