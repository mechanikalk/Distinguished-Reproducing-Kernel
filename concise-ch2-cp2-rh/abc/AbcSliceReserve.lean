import AbcOutputLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a c d f' g k l m p v x y z A D' E H N R V W Z : X}

/-- At D' = 4N + 2, the hypothesis z ≤ E^N gives z⁴ ≤ E^(4N).
    Thus W z² = R^m E² z⁴ ≤ (R^l E)^D' ≤ z^(kD') = Z z².
    The common factor z² is positive. -/
theorem abc_slice_reserve (w : rw_marked Q e o f M D P)
    (hR : rc_count Q e o R) (hE : rc_count Q e o E) (nE : ¬ SameRow Q E o)
    (hz : rc_count Q e o z) (nz : ¬ SameRow Q z o) (Ez : am_mul Q e o E z c)
    (Rl : rpow_at Q e o R l x) (zk : rpow_at Q e o z k y)
    (xE : am_mul Q e o x E g) (gy : Smaller Q e o g y)
    (two : IntrinsicSum Q e e d) (four : IntrinsicSum Q d d f')
    (EN : rpow_at Q e o E N A) (zA : Within Q e o z A)
    (Nf : am_mul Q e o N f' a) (ad : IntrinsicSum Q a d D')
    (lD : am_mul Q e o l D' m) (kD : am_mul Q e o k D' p)
    (vd : IntrinsicSum Q v d p) (cc : am_mul Q e o c c H)
    (Rm : rpow_at Q e o R m V) (VH : am_mul Q e o V H W)
    (zv : rpow_at Q e o z v Z) : Within Q e o W Z := by
  have hd := rc_succ (count_one w) two
  have hf := count_add w hd hd four
  have hD := count_add w (count_mul w (rpow_count EN) hf Nf) hd ad
  have hA := abc_power_count w hE EN
  obtain ⟨B,Af,hB,_⟩ := abc_power w hA (abc_power_live w hE nE EN) hf
  obtain ⟨t,ht,zz⟩ := cd_mul w hz hz
  obtain ⟨s,hs,tt⟩ := cd_mul w ht ht
  have zd := rpow_succ (rpow_one w (cd_axis w hz)) two zz
  have sB := abc_power_mono w hz hA zA (rpow_add w zd zd four tt) Af
  obtain ⟨b,hb,EE⟩ := cd_mul w hE hE
  have Ed := rpow_succ (rpow_one w (cd_axis w hE)) two EE
  obtain ⟨U,_,bB⟩ := cd_mul w hb hB
  have EU := rpow_add w Ed (abc_power_iterate w EN Af Nf) (an_swap w ad) bB
  have hV := abc_power_count w hR Rm
  obtain ⟨L,hL,Vb⟩ := cd_mul w hV hb
  obtain ⟨K,_,Ls⟩ := cd_mul w hL hs
  have Lt := am_compose w Vb (aq_quad w Ez Ez EE zz cc) VH
  have Wt := am_compose w Lt tt Ls
  obtain ⟨G,_,VU⟩ := cd_mul w hV (abc_power_count w hE EU)
  have KG := abc_mul_mono w hL hB (abc_within_self w L) sB Ls (am_compose w Vb bB VU)
  have hx := abc_power_count w hR Rl
  have hy := abc_power_count w hz zk
  obtain ⟨X',_,xD,_⟩ := rpow_total w (cd_axis w hx) hD
  have xV := rpow_move w xD am_refl am_refl
    (rpow_unique w (abc_power_iterate w Rl xD lD) Rm)
  obtain ⟨Y,_,yD,_⟩ := rpow_total w (cd_axis w hy) hD
  obtain ⟨j,hj,_,gj⟩ := gy
  have GY := abc_power_mono w (count_mul w hx hE xE) hy ⟨j,hj,gj⟩
    ((rpow_product w xE xV EU).mpr VU) yD
  have tZ := (rpow_add_iff w zd zv (an_swap w vd)).mp (abc_power_iterate w zk yD kD)
  have hW := count_mul w hL ht Lt
  have hZ := abc_power_count w hz zv
  exact (abc_order w hW hZ).resolve_right fun ZW =>
    read_no_back w ((abc_dilate w hZ hW ht (aq_live w zz nz nz) tZ
      (aq_comm w Wt (cd_axis w ht))).mp ZW) (within_trans w KG GY)

#print axioms abc_slice_reserve
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
