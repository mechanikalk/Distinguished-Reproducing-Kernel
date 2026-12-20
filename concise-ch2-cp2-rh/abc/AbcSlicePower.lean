import AbcOutputLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f j T F G p z l i h R x E g y b c t q r a Y J H Z : X}

/-- Regroup g as (j^l G)c. Since h = 2l + 1, multiplying g² by j
    gives exactly (j^h G²)c². Use p^h ≤ c² and cancel the
    positive G² from the resulting comparison. -/
theorem abc_slice_power (w : rw_marked Q e o f M D P)
    (hj : rc_count Q e o j) (hT : rc_count Q e o T) (hF : rc_count Q e o F)
    (hG : rc_count Q e o G) (nG : ¬ SameRow Q G o)
    (hp : rc_count Q e o p) (hz : rc_count Q e o z)
    (ll : IntrinsicSum Q l l i) (ih : IntrinsicSum Q i e h)
    (jT : am_mul Q e o j T R) (Rl : rpow_at Q e o R l x)
    (GF : am_mul Q e o G F E) (xE : am_mul Q e o x E g)
    (gy : Smaller Q e o g y) (hy : rc_count Q e o y)
    (Tl : rpow_at Q e o T l b) (bF : am_mul Q e o b F c)
    (cc : am_mul Q e o c c t) (ph : rpow_at Q e o p h q)
    (qt : Within Q e o q t) (jp : am_mul Q e o j p r)
    (rh : rpow_at Q e o r h a) (yy : am_mul Q e o y y Y)
    (jY : am_mul Q e o j Y J) (GG : am_mul Q e o G G H)
    (HZ : am_mul Q e o H z Z) (JZ : Within Q e o J Z) : Within Q e o a z := by
  obtain ⟨L,_,jl,_⟩ := rpow_total w (cd_axis w hj) (rpow_count Tl)
  have hL := abc_power_count w hj jl
  obtain ⟨d,hd,LG⟩ := cd_mul w hL hG
  have dc := aq_quad w ((rpow_product w jT jl Tl).mp Rl) GF LG bF xE
  have hc := count_mul w (abc_power_count w hT Tl) hF bF
  have hg := count_mul w hd hc dc
  obtain ⟨U,hU,LL⟩ := cd_mul w hL hL
  obtain ⟨V,hV,jU⟩ := cd_mul w hj hU
  have jh := rpow_succ (rpow_add w jl jl ll LL) ih jU
  have Vq := (rpow_product w jp jh ph).mp rh
  have ha := count_mul w hV (abc_power_count w hp ph) Vq
  obtain ⟨D',hD,dd⟩ := cd_mul w hd hd
  obtain ⟨W,hW,gg⟩ := cd_mul w hg hg
  obtain ⟨K,hK,jD⟩ := cd_mul w hj hD
  obtain ⟨B,_,jW⟩ := cd_mul w hj hW
  have VH := am_compose w jU (aq_quad w LG LG LL GG dd) jD
  have Kt := am_compose w jD (aq_quad w dc dc dd cc gg) jW
  have hH := count_mul w hG hG GG
  obtain ⟨A,_,Ha⟩ := cd_mul w hH ha
  have Kq := am_compose w (aq_comm w VH (cd_axis w hH)) Vq Ha
  have AB := abc_mul_mono w hK (count_mul w hc hc cc) (abc_within_self w K) qt Kq Kt
  obtain ⟨s,hs,_,gs⟩ := gy
  have le : Within Q e o g y := ⟨s,hs,gs⟩
  have WY := abc_mul_mono w hg hy le le gg yy
  have BJ := abc_mul_mono w hj (count_mul w hy hy yy) (abc_within_self w j) WY jW jY
  exact (abc_order w ha hz).resolve_right fun za =>
    read_no_back w ((abc_dilate w hz ha hH (aq_live w GG nG nG) HZ Ha).mp za)
      (within_trans w AB (within_trans w BJ JZ))

#print axioms abc_slice_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
