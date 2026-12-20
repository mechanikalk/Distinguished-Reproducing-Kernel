import AbcSlopeSlot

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

variable {W H U V : X}

/-- Compare both summands separately. -/
theorem abc_slope_add (w : rw_marked Q e o f M D P)
    (ax : Within Q e o a x) (by' : Within Q e o b y)
    (ab : IntrinsicSum Q a b c) (xy : IntrinsicSum Q x y z) :
    Within Q e o c z := by
  obtain ⟨g,hg,ag⟩ := ax
  obtain ⟨h,hh,bh⟩ := by'
  obtain ⟨t,xb⟩ := (an_group w).reversible.toProbeSum.total x b
  exact within_trans w (show Within Q e o c t from
    ⟨g,hg,bezout_translate w ag (an_swap w ab) (an_swap w xb)⟩)
    ⟨h,hh,bezout_translate w bh xb xy⟩

/-- Read the lower end of the first interval and the strict upper
    end of the second in the same scale. For ak + d = ic the two
    readings together give Wd < ck. -/
theorem abc_slope_narrow (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hi : rc_count Q e o i)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o) (hk : rc_count Q e o k)
    (hW : rc_count Q e o W) (hl : rc_count Q e o l)
    (first : AbcSlopeSlot Q e o W a c l) (second : AbcSlopeSlot Q e o W i k l)
    (ak : am_mul Q e o a k u) (ic : am_mul Q e o i c v)
    (hd : rc_count Q e o d) (gap : IntrinsicSum Q u d v)
    (Wd : am_mul Q e o W d H) (ck : am_mul Q e o c k t) :
    Smaller Q e o H t := by
  obtain ⟨A,B,_,Wa,lc,_,BA,_⟩ := first
  obtain ⟨I,J,L,Wi,lk,Jk,_,IL⟩ := second
  have ht := count_mul w hc hk ck
  have kc := aq_comm w ck (cd_axis w hk)
  obtain ⟨U,_,Wu⟩ := cd_mul w hW (count_mul w ha hk ak)
  obtain ⟨V,_,Wv⟩ := cd_mul w hW (count_mul w hi hc ic)
  obtain ⟨G,_,lt'⟩ := cd_mul w hl ht
  have GU := abc_mul_mono w (count_mul w hl hc lc) hk BA (abc_within_self w k)
    (am_compose w lc ck lt') (am_compose w Wa ak Wu)
  have hL := count_add w (count_mul w hl hk lk) hk Jk
  obtain ⟨T,_,Lc⟩ := cd_mul w hL hc
  have Gt := ad_right w (an_group w) Jk (am_compose w lk kc lt') kc Lc
  have VT := (abc_dilate w (count_mul w hW hi Wi) hL hc nc
    (aq_comm w (am_compose w Wi ic Wv) (cd_axis w hc))
    (aq_comm w Lc (cd_axis w hc))).mp IL
  exact (abc_order w ht (count_mul w hW hd Wd)).resolve_left fun tH =>
    read_no_back w VT (abc_slope_add w GU tH Gt (ag_distrib w gap Wu Wd Wv))

#print axioms abc_slope_add
#print axioms abc_slope_narrow
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
