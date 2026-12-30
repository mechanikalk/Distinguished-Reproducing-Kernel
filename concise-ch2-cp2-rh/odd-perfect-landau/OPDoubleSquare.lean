import OPFourth

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- If twice x is a square, its root z is even. For x above two
    the root lies strictly below x, so both factors x+1-z and x+1+z
    of the norm exceed the unit. -/
theorem op_double_square (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hx : rc_count Q e o x) (big : Smaller Q e o d x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b) (prime : CountPrime Q e o b)
    (xd : IntrinsicSum Q x x h) (hz : rc_count Q e o z) (zz : am_mul Q e o z z h) :
    False := by
  have law := an_group w
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  have hd := rc_succ (count_one w) two
  have pd : CountPrime Q e o d :=
    ⟨hd,roc_live w (count_one w) two,fun de => am_one_live w (rc_injective w two (zero e).1 de),
      fun _ _ hr hs => factor_two w hr hs two⟩
  obtain ⟨i,_,di⟩ := cd_mul w hd hx
  have ih := law.single (ad_right w law two am_one_left am_one_left di) xd
  have dx := am_move w di am_refl am_refl ih
  obtain ⟨k,hk,nk,dk⟩ := big
  have nx : ¬ SameRow Q x o := fun xo => nk (ro_proper w (roc_nonnegative w hd)
    (roc_nonnegative w hk) ((ag_rows w am_refl am_refl xo).mp dk)).2
  have zx : Smaller Q e o z x := by
    apply (op_bound w hx hz).resolve_left
    intro xz
    obtain ⟨u,hu,kx⟩ := cd_mul w hk hx
    have ha : Smaller Q e o h a := ⟨u,hu,aq_live w kx nk nx,ad_right w law dk dx kx xx⟩
    obtain ⟨v,_,xv⟩ := cd_mul w hx hz
    exact read_no_back w ha (within_trans w (op_within_mul w hx xz xx xv)
      (op_within_mul w hz xz (aq_comm w xv (cd_axis w hz)) zz))
  have dz : CountDvd Q e o d z :=
    (count_euclid w pd hz hz zz ⟨x,hx,dx⟩).elim (fun hit => hit) (fun hit => hit)
  obtain ⟨t,ht,dt⟩ := dz
  have tv := ad_right w law two am_one_left am_one_left dt
  obtain ⟨u,_,tu⟩ := cd_mul w ht hz
  have ux := (am_cancel w pd.2.1 (op_reassociate w dt tu zz) dx).mpr am_refl
  obtain ⟨l,_,tt⟩ := cd_mul w ht ht
  have ll := ag_distrib w tv tt tt (am_move w tu am_refl am_refl ux)
  obtain ⟨m,hm,nm,zm⟩ := zx
  have plus := law.reversible.toProbeSum.total
  obtain ⟨r,me⟩ := plus m e
  obtain ⟨j,xe⟩ := plus x e
  obtain ⟨g,jz⟩ := plus j z
  have rz := an_swap w (az_rotate w zm me xe)
  have hr := rc_succ hm me
  have rg := op_fold w ht tt ll tv xx ae xe rz jz hr
  rcases prime.2.2.2 r g hr (count_add w (rc_succ hx xe) hz jz) rg with re|ge
  · exact nm (rc_injective w me (zero e).1 re)
  exact read_no_back w ⟨x,hx,nx,an_swap w xe⟩
    ⟨z,hz,(ag_rows w am_refl am_refl ge).mp jz⟩

#print axioms op_double_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
