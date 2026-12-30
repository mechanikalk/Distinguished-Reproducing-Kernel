import AbcOutputEntry

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c n r z k l d m M' u v j x t y g : X}

/-- Squaring r^(k+1) < c^k permits a multiplier with j^(2k+2) ≤ z.
    Since z divides c, the extra factor on the right costs one power of c. -/
theorem abc_output_lift (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (cz : AbcRepeatLeg Q e o c z)
    (kl : IntrinsicSum Q k e l) (kk : IntrinsicSum Q k k d)
    (dm : IntrinsicSum Q d e m) (mM : IntrinsicSum Q m e M')
    (rl : rpow_at Q e o r l u) (ck : rpow_at Q e o c k v)
    (ex : Smaller Q e o u v) (hj : rc_count Q e o j)
    (jM : rpow_at Q e o j M' x) (xz : Within Q e o x z)
    (jr : am_mul Q e o j r t) (tM : rpow_at Q e o t M' y)
    (cm : rpow_at Q e o c m g) : Smaller Q e o y g := by
  obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w point
  have hu := abc_power_count w hr rl
  have hv := abc_power_count w hc ck
  obtain ⟨U,hU,uu⟩ := cd_mul w hu hu
  obtain ⟨V,hV,vv⟩ := cd_mul w hv hv
  obtain ⟨s,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have UV := abc_power_strict w hu (abc_power_live w hr nr rl) hv (abc_power_live w hc nc ck)
    ex (roc_live w (count_one w) two)
    (rpow_succ (rpow_one w (cd_axis w hu)) two uu)
    (rpow_succ (rpow_one w (cd_axis w hv)) two vv)
  have lk := an_swap w ((rc_add_step w kl kk).mpr dm)
  have ll := (rc_add_step w kl lk).mpr mM
  have xU := (rpow_product w jr jM (rpow_add w rl rl ll uu)).mp tM
  have cV := (rpow_step w (rpow_add w ck ck kk vv) dm).mp cm
  obtain ⟨p,_,cU⟩ := cd_mul w hc hU
  have pg := (abc_dilate w hU hV hc nc cU cV).mp UV
  have xc := within_trans w xz (divisor_within w cz.1 nc (abc_repeat_leg_dvd w cz))
  have yp := abc_mul_mono w (abc_power_count w hj jM) hU xc (abc_within_self w U) xU cU
  exact (abc_order w (abc_power_count w hc cm) (abc_power_count w (count_mul w hj hr jr) tM)).resolve_left
    (fun gy => read_no_back w pg (within_trans w gy yp))

#print axioms abc_output_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
