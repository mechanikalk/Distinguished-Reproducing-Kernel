import AbcSlopeLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f c d g k l m n v x y z D' E H R V W Z : X}

/-- Since E² divides the positive power E^D', the comparison
    R^l E < z^k gives R^(lD') c² ≤ (R^l E)^D' z² ≤ z^(kD'+2). -/
theorem abc_output_budget (w : rw_marked Q e o f M D P)
    (hR : rc_count Q e o R) (hE : rc_count Q e o E) (nE : ¬ SameRow Q E o)
    (hz : rc_count Q e o z) (Ez : am_mul Q e o E z c)
    (Rl : rpow_at Q e o R l x) (zk : rpow_at Q e o z k y)
    (xE : am_mul Q e o x E g) (gy : Smaller Q e o g y)
    (two : IntrinsicSum Q e e d) (hD : rc_count Q e o D') (dD : Within Q e o d D')
    (lD : am_mul Q e o l D' m) (kD : am_mul Q e o k D' n) (nd : IntrinsicSum Q n d v)
    (cc : am_mul Q e o c c H) (Rm : rpow_at Q e o R m V)
    (VH : am_mul Q e o V H W) (zv : rpow_at Q e o z v Z) : Within Q e o W Z := by
  obtain ⟨b,hb,EE⟩ := cd_mul w hE hE
  have Ed := rpow_succ (rpow_one w (cd_axis w hE)) two EE
  obtain ⟨p,Ep,hp,np,_⟩ := abc_power w hE nE hD
  obtain ⟨j,hj,dj⟩ := dD
  obtain ⟨q,Ej,hq,_⟩ := abc_power w hE nE hj
  have bp := divisor_within w hb np
    (show CountDvd Q e o b p from ⟨q,hq,(rpow_add_iff w Ed Ej dj).mp Ep⟩)
  have hx := abc_power_count w hR Rl
  have hy := abc_power_count w hz zk
  obtain ⟨X',_,xp,_⟩ := rpow_total w (cd_axis w hx) hD
  have xV := rpow_move w xp am_refl am_refl
    (rpow_unique w (abc_power_iterate w Rl xp lD) Rm)
  have hV := abc_power_count w hR Rm
  obtain ⟨L,hL,Vb⟩ := cd_mul w hV hb
  obtain ⟨G,_,Vp⟩ := cd_mul w hV hp
  have LG := abc_mul_mono w hV hp (abc_within_self w V) bp Vb Vp
  obtain ⟨Y,_,yD,_⟩ := rpow_total w (cd_axis w hy) hD
  obtain ⟨s,hs,_,gs⟩ := gy
  have GY := abc_power_mono w (count_mul w hx hE xE) hy ⟨s,hs,gs⟩
    ((rpow_product w xE xV Ep).mpr Vp) yD
  obtain ⟨t,ht,zz⟩ := cd_mul w hz hz
  have zd := rpow_succ (rpow_one w (cd_axis w hz)) two zz
  have Yt := (rpow_add_iff w (abc_power_iterate w zk yD kD) zd nd).mp zv
  have Lt := am_compose w Vb (aq_quad w Ez Ez EE zz cc) VH
  exact abc_mul_mono w hL ht (within_trans w LG GY) (abc_within_self w t) Lt Yt

#print axioms abc_output_budget
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
