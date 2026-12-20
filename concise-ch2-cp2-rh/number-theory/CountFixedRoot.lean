import CountRoot

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b d h p u v x y z : X}

/-- If x and y have the same remainder, their counting gap is
    a multiple of the modulus. Cancel the remainder first. -/
theorem residue_gap_dvd (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (hz : rc_count Q e o z)
    (xz : IntrinsicSum Q x z y) (xy : CongruentCount Q e o d x y) :
    CountDvd Q e o d z := by
  obtain ⟨q,t,r,⟨hq,_,_,a,dq,ar⟩,ht,_,_,b,dt,br⟩ := xy
  have g := an_group w
  obtain ⟨s,az⟩ := g.reversible.toProbeSum.total a z
  have sb := g.cancel (az_rotate w (an_swap w ar) az xz) (an_swap w br) am_refl
  exact cd_diff w hd hz ⟨q,hq,dq⟩ ⟨t,ht,dt⟩ ((ag_rows w am_refl am_refl sb).mp az)

/-- A positive count strictly below the modulus is its own nonzero remainder. -/
theorem fixed_small_nonmultiple (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (xd : Smaller Q e o x d) :
    ¬ CountDvd Q e o d x := by
  rintro ⟨k,hk,dk⟩
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have ox := residue_add_multiple w (rc_null am_refl) hd nd hk dk (zero x).1
  exact nx (residue_small_eq w hd hx (rc_null am_refl) xd ⟨d,hd,nd,(zero d).1⟩ (residue_symm ox))

/-- With u+1=x and x+1=v, the identity uv+1=x² factors the
    unit congruence into divisibility of one of the two neighbors. -/
theorem fixed_unit_factors (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hu : rc_count Q e o u)
    (ue : IntrinsicSum Q u e x) (xe : IntrinsicSum Q x e v)
    (xx : am_mul Q e o x x a) (ae : CongruentCount Q e o p a e) :
    CountDvd Q e o p u ∨ CountDvd Q e o p v := by
  have hx := rc_succ hu ue
  have hv := rc_succ hx xe
  obtain ⟨t,ht,uv⟩ := cd_mul w hu hv
  obtain ⟨r,_,ux⟩ := cd_mul w hu hx
  have ru := ag_distrib w xe ux (am_one_right w (cd_axis w hu)) uv
  have rx := ad_right w (an_group w) ue ux am_one_left xx
  have te := (rc_add_step w ue ru).mp rx
  exact count_euclid w hp hu hv uv (residue_gap_dvd w hp.1 ht (an_swap w te) (residue_symm ae))

/-- In the lower half of the nonzero rows, excluding the unit, both
    neighbors lie strictly between zero and p. Neither is divisible by p. -/
theorem fixed_root_exclusion (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hh : rc_count Q e o h)
    (double : IntrinsicSum Q h h d) (pred : IntrinsicSum Q d e p)
    (hx : rc_count Q e o x) (ex : Smaller Q e o e x)
    (xh : Within Q e o x h) (xx : am_mul Q e o x x a) :
    ¬ CongruentCount Q e o p a e := by
  intro ae
  obtain ⟨u,hu,nu,eu⟩ := ex
  have ue := an_swap w eu
  obtain ⟨r,hr,xr⟩ := xh
  have nh : ¬ SameRow Q h o := fun ho =>
    roc_live w hu ue (ro_proper w (roc_nonnegative w hx) (roc_nonnegative w hr)
      ((ag_rows w am_refl am_refl ho).mp xr)).1
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨v,xe⟩ := plus x e
  obtain ⟨s,rs⟩ := plus r h
  have hs := count_add w hr hh rs
  have ns : ¬ SameRow Q s o := fun so =>
    nh (ro_proper w (roc_nonnegative w hr) (roc_nonnegative w hh)
      ((ag_rows w am_refl am_refl so).mp rs)).2
  have xs := az_rotate w xr rs double
  rcases fixed_unit_factors w hp hu ue xe xx ae with pu|pv
  · obtain ⟨m,hm,um⟩ := within_trans w
      (show Within Q e o u x from ⟨e,count_one w,ue⟩) (show Within Q e o x d from ⟨s,hs,xs⟩)
    obtain ⟨n,me⟩ := plus m e
    exact fixed_small_nonmultiple w hp.1 hp.2.1 hu nu
      ⟨n,rc_succ hm me,roc_live w hm me,az_rotate w um me pred⟩ pu
  exact fixed_small_nonmultiple w hp.1 hp.2.1 (rc_succ hx xe) (roc_live w hx xe)
    ⟨s,hs,ns,an_swap w (az_rotate w (an_swap w xs) xe pred)⟩ pv

#print axioms residue_gap_dvd
#print axioms fixed_small_nonmultiple
#print axioms fixed_unit_factors
#print axioms fixed_root_exclusion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
