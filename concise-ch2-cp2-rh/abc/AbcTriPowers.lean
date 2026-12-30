import AbcQuietPowers

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a d g h k l m n s B E F H V : X}

/-- With g = mk and h = 3ml, the support cutoff s = B^g and the
    ceiling H = B^h satisfy (s³)^l = H^k. -/
theorem abc_tri_powers (w : rw_marked Q e o f M D P)
    (hB : rc_count Q e o B) (nB : ¬ SameRow Q B o)
    (hm : rc_count Q e o m) (hk : rc_count Q e o k) (hl : rc_count Q e o l)
    (mk : am_mul Q e o m k g) (ml : am_mul Q e o m l n)
    (nn : IntrinsicSum Q n n d) (dn : IntrinsicSum Q d n h)
    (Bg : rpow_at Q e o B g s) (Bh : rpow_at Q e o B h H) :
    ∃ z u v, am_mul Q e o s s z ∧ am_mul Q e o z s u ∧
      rpow_at Q e o u l v ∧ rpow_at Q e o H k v := by
  obtain ⟨R,Bm,hR,nR,_⟩ := abc_power w hB nB hm
  obtain ⟨x,Rx,_⟩ := abc_power w hR nR hk
  have Rk := rpow_move w Rx am_refl am_refl (rpow_unique w (abc_power_iterate w Bm Rx mk) Bg)
  obtain ⟨y,Rl,hy,_⟩ := abc_power w hR nR hl
  have Bn := abc_power_iterate w Bm Rl ml
  obtain ⟨Y,_,yy⟩ := cd_mul w hy hy
  have Bd := rpow_add w Bn Bn nn yy
  have Yy := (rpow_add_iff w Bd Bn dn).mp Bh
  have hs := abc_power_count w hB Bg
  obtain ⟨z,hz,ss⟩ := cd_mul w hs hs
  obtain ⟨u,hu,zs⟩ := cd_mul w hz hs
  obtain ⟨A,hA,RR⟩ := cd_mul w hR hR
  obtain ⟨L,_,AR⟩ := cd_mul w hA hR
  have Ak := (rpow_product w RR Rk Rk).mpr ss
  have Al := (rpow_product w RR Rl Rl).mpr yy
  have Lk := (rpow_product w AR Ak Rk).mpr zs
  have Ll := (rpow_product w AR Al Rl).mpr Yy
  have ns := abc_power_live w hB nB Bg
  have nu := aq_live w zs (aq_live w ss ns ns) ns
  obtain ⟨v,ul,_⟩ := abc_power w hu nu hl
  obtain ⟨p,Hk,_⟩ := abc_power w (abc_power_count w hB Bh) (abc_power_live w hB nB Bh) hk
  exact ⟨z,u,v,ss,zs,ul,rpow_move w Hk am_refl am_refl (abc_swap_indices w hl hk Ll Lk Hk ul)⟩

/-- The three readings use 3B² codes. A further factor B and the
    support cutoff s = B^g still fit within B^(g+4) when B exceeds four. -/
theorem abc_tri_cost (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e E) (four : IntrinsicSum Q E E F)
    (hB : rc_count Q e o B) (FB : Smaller Q e o F B)
    (Bg : rpow_at Q e o B g s) (gF : IntrinsicSum Q g F a) (Ba : rpow_at Q e o B a V) :
    ∃ C D' W P' U, am_mul Q e o B B C ∧ IntrinsicSum Q C C D' ∧
      IntrinsicSum Q D' C W ∧ am_mul Q e o W B P' ∧ am_mul Q e o P' s U ∧
      rc_count Q e o U ∧ (¬ SameRow Q U o) ∧ Within Q e o U V := by
  have hE := rc_succ (count_one w) two
  have nE := roc_live w (count_one w) two
  have hF := count_add w hE hE four
  obtain ⟨i,hi,_,Fi⟩ := FB
  have nB := abc_add_live w hF hi (abc_add_live w hE hE nE four) Fi
  have hs := abc_power_count w hB Bg
  obtain ⟨C,hC,BB⟩ := cd_mul w hB hB
  obtain ⟨D',hD,EC⟩ := cd_mul w hE hC
  have CC := (ri_double w two).mp EC
  obtain ⟨W,DC⟩ := (an_group w).reversible.toProbeSum.total D' C
  have hW := count_add w hD hC DC
  have nW := abc_add_live w hD hC (aq_live w EC nE (aq_live w BB nB nB)) DC
  obtain ⟨P',hP,WB⟩ := cd_mul w hW hB
  obtain ⟨U,hU,Ps⟩ := cd_mul w hP hs
  obtain ⟨L,_,FC⟩ := cd_mul w hF hC
  have DD := ad_right w (an_group w) four EC EC FC
  have CW := az_rotate w CC (an_swap w DC) DD
  obtain ⟨T,_,BC⟩ := cd_mul w hB hC
  have LT := abc_mul_mono w hF hC ⟨i,hi,Fi⟩ (abc_within_self w C) FC BC
  have WT := within_trans w (show Within Q e o W L from ⟨C,hC,an_swap w CW⟩) LT
  obtain ⟨J,_,square⟩ := cd_mul w hC hC
  have TB := am_compose w (aq_comm w BC (cd_axis w hC)) BB square
  have PJ := abc_mul_mono w hW hB WT (abc_within_self w B) WB TB
  have BE := rpow_succ (rpow_one w (cd_axis w hB)) two BB
  have BF := rpow_add w BE BE four square
  have Js := (rpow_add_iff w BF Bg (an_swap w gF)).mp Ba
  exact ⟨C,D',W,P',U,BB,CC,DC,WB,Ps,hU,
    aq_live w Ps (aq_live w WB nW nB) (abc_power_live w hB nB Bg),
    abc_mul_mono w hP hs PJ (abc_within_self w s) Ps Js⟩

#print axioms abc_tri_powers
#print axioms abc_tri_cost
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
