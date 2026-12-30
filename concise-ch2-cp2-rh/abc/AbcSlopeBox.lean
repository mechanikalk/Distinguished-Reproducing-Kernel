import AbcSlopeNarrow
import AbcSlopeEqual
import AbcSlopeDivisor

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

variable {W Y H L : X}

/-- A class of positive coprime sums specified solely by a height
    cutoff and three simultaneous image memberships. -/
def AbcSlopeBox (Q : X → X → Prop) (e o Y x y z a b c : X) : Prop :=
  ∃ n r, AbcPoint Q e o a b c n r ∧ Within Q e o c Y ∧
    CountDvd Q e o x a ∧ CountDvd Q e o y b ∧ CountDvd Q e o z c

/-- Any common reading by two sums puts the scaled gap strictly
    below the product of their heights. The three images put every
    positive gap at least at their joint product. -/
theorem abc_slope_zero (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y) (hz : rc_count Q e o z)
    (xy : am_mul Q e o x y p) (pz : am_mul Q e o p z q)
    (hY : rc_count Q e o Y) (hW : rc_count Q e o W)
    (YY : am_mul Q e o Y Y L) (Wq : am_mul Q e o W q H) (LH : Within Q e o L H)
    (left : AbcSlopeBox Q e o Y x y z a b c) (right : AbcSlopeBox Q e o Y x y z i j k)
    (hl : rc_count Q e o l)
    (first : AbcSlopeSlot Q e o W a c l) (second : AbcSlopeSlot Q e o W i k l)
    (ak : am_mul Q e o a k u) (ic : am_mul Q e o i c v)
    (hd : rc_count Q e o d) (gap : IntrinsicSum Q u d v) : SameRow Q d o := by
  obtain ⟨n,r,point,cY,xa,yb,zc⟩ := left
  obtain ⟨m,s,other,kY,xi,yj,zk⟩ := right
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  have hk := (abc_positive w other).1
  obtain ⟨t,_,ck⟩ := cd_mul w hc hk
  obtain ⟨h,_,Wd⟩ := cd_mul w hW hd
  have ht := abc_slope_narrow w point.1 other.1 hc nc hk hW hl first second ak ic hd gap Wd ck
  have qd := abc_slope_divisor w point other hx hy hz xa yb zc xi yj zk xy pz ak ic hd gap
  have hq := count_mul w (count_mul w hx hy xy) hz pz
  refine (hs_row_cases w d o).resolve_right ?_
  intro nd
  have tH := within_trans w (abc_mul_mono w hc hY cY kY ck YY) LH
  exact read_no_back w ht (within_trans w tH (abc_mul_mono w hW hd
    (abc_within_self w W) (divisor_within w hq nd qd) Wq Wd))

theorem abc_slope_decode (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y) (hz : rc_count Q e o z)
    (xy : am_mul Q e o x y p) (pz : am_mul Q e o p z q)
    (hY : rc_count Q e o Y) (hW : rc_count Q e o W)
    (YY : am_mul Q e o Y Y L) (Wq : am_mul Q e o W q H) (LH : Within Q e o L H)
    (left : AbcSlopeBox Q e o Y x y z a b c) (right : AbcSlopeBox Q e o Y x y z i j k)
    (hl : rc_count Q e o l)
    (first : AbcSlopeSlot Q e o W a c l) (second : AbcSlopeSlot Q e o W i k l) :
    SameRow Q a i ∧ SameRow Q b j ∧ SameRow Q c k := by
  have lbox := left
  have rbox := right
  obtain ⟨_,_,point,_⟩ := lbox
  obtain ⟨_,_,other,_⟩ := rbox
  obtain ⟨u,hu,ak⟩ := cd_mul w point.1 (abc_positive w other).1
  obtain ⟨v,hv,ic⟩ := cd_mul w other.1 (abc_positive w point).1
  refine abc_slope_equal w point other ak ic ?_
  rcases rc_distance w hu hv with ⟨d,hd,gap|gap⟩
  · exact (rc_add_zero w (abc_slope_zero w hx hy hz xy pz hY hW YY Wq LH left right
      hl first second ak ic hd gap)).mp gap
  exact am_rev ((rc_add_zero w (abc_slope_zero w hx hy hz xy pz hY hW YY Wq LH right left
    hl second first ic ak hd gap)).mp gap)

#print axioms AbcSlopeBox
#print axioms abc_slope_zero
#print axioms abc_slope_decode
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
