import AbcParcelRead
import AbcParcelFive
import AbcParcelNine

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

variable {H F : X}

/-- For 1+8=9 the width is larger than six, hence the first
    omitted label is one. Label five also occurs at exponent four. -/
theorem abc_parcel_example (w : rw_marked Q e o f M D P)
    (base : AbcParcelBase Q e o d t r g u F)
    (hF : rc_count Q e o F) (nF : ¬ SameRow Q F o) :
    ∃ h j b c n, am_mul Q e o d d h ∧ IntrinsicSum Q h e j ∧ am_mul Q e o d h b ∧
      am_mul Q e o t t c ∧ AbcPoint Q e o e b c n r ∧
      AbcSmoothEntry Q e o r h j e b j ∧ AbcParcelLast Q e o r e b h ∧
      AbcParcelFront Q e o F r e b h := by
  obtain ⟨two,three,tt,eg,gt,du⟩ := base
  have he := count_one w
  have hd := rc_succ he two
  have nd := roc_live w he two
  have ht := rc_succ hd three
  have hr := count_add w ht ht tt
  have six := (ri_double w two).mpr tt
  obtain ⟨h,hh,four⟩ := cd_mul w hd hd
  have nh := aq_live w four nd nd
  obtain ⟨j,five⟩ := (an_group w).reversible.toProbeSum.total h e
  have hj := rc_succ hh five
  have nj := roc_live w hh five
  obtain ⟨b,_,eight⟩ := cd_mul w hd hh
  obtain ⟨c,hc,nine⟩ := cd_mul w ht ht
  obtain ⟨n,point,len,_⟩ := abc_smooth_nine w two three four eight nine six
  obtain ⟨_,nc,_,_,_,nr,_⟩ := abc_positive w point
  obtain ⟨x,ck,_⟩ := abc_power w hc nc hh
  obtain ⟨y,rk,hy,_⟩ := abc_power w hr nr hh
  obtain ⟨z,_,jy⟩ := cd_mul w hj hy
  obtain ⟨v,_,ry⟩ := cd_mul w hr hy
  obtain ⟨a,jj,_⟩ := abc_power w hj nj hj
  obtain ⟨zx,xv⟩ := abc_parcel_nine w two three four five eight nine six ck rk jy ry
  have ya := abc_parcel_five w two three four five eight nine six rk jj
  obtain ⟨se,sb,sc⟩ := (abc_smooth_support w point hr).mp (cd_self w hr)
  have hit : AbcSmoothEntry Q e o r h j e b j :=
    ⟨se,sb,point.2.2.2.2.1,hj,nj,c,x,y,v,z,point.2.2.2.2.2.1,sc,ck,rk,rpow_succ rk five ry,jy,zx,xv⟩
  refine ⟨h,j,b,c,n,four,five,eight,nine,point,hit,⟨hh,nh,j,j,y,a,five,hit,rk,jj,ya⟩,?_⟩
  have rad := point.2.2.2.2.2.2.2
  have rr : AbcRadical Q e o r r := by
    refine ⟨hr,fun q hq => ⟨fun rq _ _ _ _ pr => cd_trans w pr rq,?_⟩⟩
    intro all
    exact (rad.2 q hq).mpr (fun p hp np cover pn => all p hp np cover
      ((rad.2 r hr).mp (cd_self w hr) p hp np cover pn))
  have hg := count_add w he hr eg
  have ng := roc_live w hr (an_swap w eg)
  have tu := divisor_within w ht (aq_live w gt ng (roc_live w hd three))
    ⟨g,hg,aq_comm w gt (cd_axis w ht)⟩
  have db := rpow_succ (rpow_succ (rpow_one w (cd_axis w hd)) two four) three eight
  have bF := abc_index_power w hd nd tu db du
  obtain ⟨H,Fd,hH,_⟩ := abc_power w hF nF hd
  have FH := abc_index_power w hF nF ⟨e,he,two⟩ (rpow_one w (cd_axis w hF)) Fd
  have th := (rc_add_step w two three).mp ((ri_double w two).mp four)
  have rb := (abc_dilate w ht hh hd nd six eight).mp ⟨e,he,am_one_live w,th⟩
  have rH := (abc_order w hH hr).resolve_left fun Hr =>
    read_no_back w rb (within_trans w bF (within_trans w FH Hr))
  have div : CountDivision Q e o H r o r :=
    ⟨rc_null am_refl,hr,rH,o,am_zero_right w (cd_axis w hH),an_swap w
      ((rc_add_zero w am_refl).mpr am_refl)⟩
  exact abc_parcel_front w hr hh nh five rr len Fd div hit
    ⟨j,hj,nj,an_swap w ((rc_add_zero w am_refl).mpr am_refl)⟩

#print axioms abc_parcel_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
