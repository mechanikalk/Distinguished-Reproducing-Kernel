import OPGapCommon

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Test the three positions together. The center p need
    not be prime or even a divisor of the original return. -/
theorem op_shared_image (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : rc_count Q e o x) (even : CountEven Q e o x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n)
    (hp : rc_count Q e o p) (lt : Smaller Q e o x p) (hg : rc_count Q e o g) :
    OPSharedImage Q e o i x p g ↔ CountDvd Q e o g n ∧ CountDvd Q e o g p := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,two⟩ := plus e e
  obtain ⟨j,hj,jj⟩ := even
  have dx : CountDvd Q e o d x := ⟨j,hj,(ri_double w two).mpr jj⟩
  have ret := op_column_return w hi hx xx ae
  constructor
  · rintro ⟨A,B,h,y,k,z,m,s,t,pair,eg,hh,xh,py,xp,kz,rm,rs,rt,im,is',it⟩
    have action := count_image_action w pair eg
    have gn := cd_move w ((action m).mp im) am_refl (am_rev ((ret m).mp rm))
    have hy := count_add w hp hh py
    have hk := count_add w hx hp xp
    have hz := count_add w hk hp kz
    obtain ⟨c,_,yy⟩ := cd_mul w hy hy
    obtain ⟨u,ce⟩ := plus c e
    obtain ⟨b,_,zz⟩ := cd_mul w hz hz
    obtain ⟨v,be⟩ := plus b e
    have gu := cd_move w ((action s).mp is') am_refl (am_rev ((op_column_return w hi hy yy ce s).mp rs))
    have gv := cd_move w ((action t).mp it) am_refl (am_rev ((op_column_return w hi hz zz be t).mp rt))
    obtain ⟨l,_,ph⟩ := cd_mul w hp hh
    obtain ⟨r,_,pk⟩ := cd_mul w hp hk
    exact ⟨gn,op_gap_common w two hx dx xx ae hp xh xp ph pk hg gn
      ((op_gap_product w two hx dx xx ae hh xh py (aq_comm w ph (cd_axis w hh)) yy ce hg gn).mp gu)
      ((op_gap_product w two hx dx xx ae hp xp kz pk zz be hg gn).mp gv)⟩
  rintro ⟨gn,gp⟩
  have ng : ¬ SameRow Q g o := by
    obtain ⟨r,_,gr⟩ := id gn
    exact fun go => roc_live w (count_mul w hx hx xx) ae ((am_zero w gr).mpr (.inl go))
  obtain ⟨A,B,pair,eg⟩ := (ra_axis w (cd_axis w hg)).resolve_left ng
  have action := count_image_action w (pmv_of pair) eg
  obtain ⟨h,hh,_,xh⟩ := lt
  obtain ⟨y,py⟩ := plus p h
  obtain ⟨k,xp⟩ := plus x p
  obtain ⟨z,kz⟩ := plus k p
  have hy := count_add w hp hh py
  have hk := count_add w hx hp xp
  have hz := count_add w hk hp kz
  obtain ⟨c,_,yy⟩ := cd_mul w hy hy
  obtain ⟨s,ce⟩ := plus c e
  obtain ⟨b,_,zz⟩ := cd_mul w hz hz
  obtain ⟨t,be⟩ := plus b e
  obtain ⟨l,_,ph⟩ := cd_mul w hp hh
  obtain ⟨r,_,pk⟩ := cd_mul w hp hk
  exact ⟨A,B,h,y,k,z,n,s,t,pmv_of pair,eg,hh,xh,py,xp,kz,(ret n).mpr am_refl,
    (op_column_return w hi hy yy ce s).mpr am_refl,(op_column_return w hi hz zz be t).mpr am_refl,
    (action n).mpr gn,(action s).mpr
      ((op_gap_product w two hx dx xx ae hh xh py (aq_comm w ph (cd_axis w hh)) yy ce hg gn).mpr
        (cd_trans w gp ⟨h,hh,ph⟩)),
    (action t).mpr ((op_gap_product w two hx dx xx ae hp xp kz pk zz be hg gn).mpr
      (cd_trans w gp ⟨k,hk,pk⟩))⟩

#print axioms op_shared_image
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
