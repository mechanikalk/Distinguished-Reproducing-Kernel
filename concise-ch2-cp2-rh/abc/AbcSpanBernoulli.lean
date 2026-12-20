import AbcSliceLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a d l m p q t u v x y : X}

/-- For q = p + a and d = l + 1, compare q^d with p^d + d q^l a.
    Multiplication by q takes the earlier error term to k q^k a.
    The new term p^k a is at most q^k a. -/
theorem abc_span_bernoulli (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hp : rc_count Q e o p) (pa : IntrinsicSum Q p a q)
    (hl : rc_count Q e o l) (ld : IntrinsicSum Q l e d)
    (px : rpow_at Q e o p d x) (qy : rpow_at Q e o q d y) (qv : rpow_at Q e o q l v)
    (dv : am_mul Q e o d v m) (ma : am_mul Q e o m a u) (xu : IntrinsicSum Q x u t) :
    Within Q e o y t := by
  have hq := count_add w hp ha pa
  have group := an_group w
  have plus := group.reversible.toProbeSum.total
  refine rc_induct hl (fun j => ∀ g X' Y V N U T, IntrinsicSum Q j e g →
    rpow_at Q e o p g X' → rpow_at Q e o q g Y → rpow_at Q e o q j V →
    am_mul Q e o g V N → am_mul Q e o N a U → IntrinsicSum Q X' U T → Within Q e o Y T)
    ?_ ?_ d x y v m u t ld px qy qv dv ma xu
  · intro j jo g X' Y V N U T jg pX qY qV gV Na XU
    have eg := (rc_add_zero w jo).mp (an_swap w jg)
    have Xp := rpow_congr w pX (rpow_one w (cd_axis w hp)) am_refl (am_rev eg)
    have Yq := rpow_congr w qY (rpow_one w (cd_axis w hq)) am_refl (am_rev eg)
    have Ve := (rpow_zero_iff w (cd_axis w hq) jo).mp qV
    have Ne := am_congr w gV am_one_left (am_rev eg) Ve
    have Ua := am_congr w Na am_one_left Ne am_refl
    have Tq := group.single ((ag_rows w Xp Ua am_refl).mp XU) pa
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans Yq (am_rev Tq))⟩
  intro j k hj prev jk g X' Y V N U T kg pX qY qV gV Na XU
  have hk := rc_succ hj jk
  obtain ⟨b,_,pb,_⟩ := rpow_total w (cd_axis w hp) hk
  obtain ⟨r,_,qr,_⟩ := rpow_total w (cd_axis w hq) hj
  have hb := abc_power_count w hp pb
  have hV := abc_power_count w hq qV
  obtain ⟨s,hs,kr⟩ := cd_mul w hk (abc_power_count w hq qr)
  obtain ⟨h,hh,sa⟩ := cd_mul w hs ha
  obtain ⟨F,bh⟩ := plus b h
  have VF := prev k b V r s h F jk pb qV qr kr sa bh
  obtain ⟨L,_,qF⟩ := cd_mul w hq (count_add w hb hh bh)
  have YL := abc_mul_mono w hq (count_add w hb hh bh) (abc_within_self w q) VF
    ((rpow_step w qV kg).mp qY) qF
  obtain ⟨A,_,ba⟩ := cd_mul w hb ha
  obtain ⟨C,_,Va⟩ := cd_mul w hV ha
  have bV := abc_power_mono w hp hq ⟨a,ha,pa⟩ pb qV
  have AC := abc_mul_mono w hb ha bV (abc_within_self w a) ba Va
  obtain ⟨B,_,qb⟩ := cd_mul w hq hb
  have XA := ad_right w group pa ((rpow_step w pb kg).mp pX) (aq_comm w ba (cd_axis w ha)) qb
  obtain ⟨i,_,kq⟩ := cd_mul w hk hq
  obtain ⟨n,_,kV⟩ := cd_mul w hk hV
  have qs := az_exchange w kq (aq_comm w kq (cd_axis w hq)) ((rpow_step w qr jk).mp qV) kr kV
  obtain ⟨H,_,qh⟩ := cd_mul w hq hh
  have nV := ad_right w group kg kV am_one_left gV
  have HC := ad_right w group nV (am_compose w qs sa qh) Va Na
  obtain ⟨I,AH⟩ := plus A H
  have IU := abc_slope_add w AC (abc_within_self w H) AH (an_swap w HC)
  have XI := az_rotate w XA AH (ag_distrib w bh qb qh qF)
  exact within_trans w YL (abc_slope_add w (abc_within_self w X') IU XI XU)

#print axioms abc_span_bernoulli
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
