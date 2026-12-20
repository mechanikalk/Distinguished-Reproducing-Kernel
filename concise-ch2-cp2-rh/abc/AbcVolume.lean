import AbcPatternLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c l n r s t z H R T Y : X}

/-- The grouped product satisfies s^l ∣ r^l abc. Bounding all three
    entries by H = Y^l gives s^l ≤ (R Y³)^l, hence s ≤ R Y³. -/
theorem abc_volume (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (cost : AbcCost Q e o l n r s)
    (hY : rc_count Q e o Y) (nY : ¬ SameRow Q Y o) (yH : rpow_at Q e o Y l H)
    (hR : rc_count Q e o R) (nR : ¬ SameRow Q R o)
    (cH : Within Q e o c H) (rR : Within Q e o r R)
    (yy : am_mul Q e o Y Y z) (yz : am_mul Q e o z Y t)
    (Rt : am_mul Q e o R t T) (nl : ¬ SameRow Q l o) : Within Q e o s T := by
  obtain ⟨_,_,_,nn,hr,nr,_⟩ := abc_positive w point
  obtain ⟨ha,hb,_,_,_,sum,⟨p,ab,pc⟩,_⟩ := point
  obtain ⟨hs,ns,u,x,v,su,rx,xn,_,uv⟩ := cost
  have hu := abc_power_count w hs su
  have hx := abc_power_count w hr rx
  have small := divisor_within w hu (aq_live w xn (abc_power_live w hr nr rx) nn) uv
  have hH := abc_power_count w hY yH
  obtain ⟨Z,hZ,HH⟩ := cd_mul w hH hH
  obtain ⟨U,hU,ZH⟩ := cd_mul w hZ hH
  have aH := within_trans w (show Within Q e o a c from ⟨b,hb,sum⟩) cH
  have bH := within_trans w (show Within Q e o b c from ⟨a,ha,an_swap w sum⟩) cH
  have pZ := abc_mul_mono w ha hH aH bH ab HH
  have nU := abc_mul_mono w (count_mul w ha hb ab) hH pZ cH pc ZH
  obtain ⟨q,Rq,hq,_⟩ := abc_power w hR nR (rpow_count yH)
  obtain ⟨B,_,qU⟩ := cd_mul w hq hU
  have vB := abc_mul_mono w hx hU (abc_power_mono w hr hR rR rx Rq) nU xn qU
  have zZ := (rpow_product w yy yH yH).mpr HH
  have tU := (rpow_product w yz zZ yH).mpr ZH
  have TB := (rpow_product w Rt Rq tU).mpr qU
  have hT := count_mul w hR (count_mul w (count_mul w hY hY yy) hY yz) Rt
  have nT := aq_live w Rt nR (aq_live w yz (aq_live w yy nY nY) nY)
  exact (abc_order w hs hT).resolve_right fun Ts =>
    read_no_back w (abc_power_strict w hT nT hs ns Ts nl TB su) (within_trans w small vB)

#print axioms abc_volume
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
