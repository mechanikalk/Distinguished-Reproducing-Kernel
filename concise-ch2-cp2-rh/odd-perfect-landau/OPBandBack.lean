import OPBandAll

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- A positive power of the common multiple returns to the unit.
    Any divisor of the norm inside the band must therefore divide
    the unit. Every split of the norm puts a factor in the band. -/
theorem op_band_back (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xx : am_mul Q e o x x b) (be : IntrinsicSum Q b e p)
    (hm : rc_count Q e o m) (xm : Within Q e o x m) (ha : rc_count Q e o a)
    (all : ∀ d, rc_count Q e o d → (¬ SameRow Q d o) → Within Q e o d m → CountDvd Q e o d a)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (pow : rpow_at Q e o a l v) (hit : CongruentCount Q e o p v e) :
    Smaller Q e o m p ∧ CountCover Q e o p := by
  have hb := count_mul w hx hx xx
  have hp := rc_succ hb be
  have np := roc_live w hb be
  have ne : ¬ SameRow Q p e := fun pe => aq_live w xx nx nx
    (rc_injective w be ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 pe)
  obtain ⟨k,hk,ke⟩ := (rc_cases hl).resolve_left nl
  obtain ⟨u,_,ak,_⟩ := rpow_total w (cd_axis w ha) hk
  have av : CountDvd Q e o a v := ⟨u,op_period_power_count w ha ak,(rpow_step w ak ke).mp pow⟩
  obtain ⟨q,t,r,⟨hq,hr,_,g,pq,gr⟩,ht,_,_,h,pt,sum⟩ := hit
  have small : ∀ d, rc_count Q e o d → Within Q e o d m → CountDvd Q e o d p →
      SameRow Q d e := by
    intro d hd dm dp
    have nd : ¬ SameRow Q d o := by
      obtain ⟨_,_,prod⟩ := dp
      exact fun do' => np ((am_zero w prod).mpr (.inl do'))
    have dv := cd_trans w (all d hd nd dm) av
    have dr := cd_diff w hd hr (cd_trans w dp ⟨q,hq,pq⟩) dv gr
    obtain ⟨j,hj,dj⟩ := cd_add w (cd_trans w dp ⟨t,ht,pt⟩) dr sum
    exact (factor_one w hd hj dj).1
  refine ⟨(op_bound w hp hm).resolve_left (fun pm => ne (small p hp pm (cd_self w hp))),
    count_image_inside w hp,fun top => ne ((count_image_top w hp).mp top),?_⟩
  intro d hd sub
  obtain ⟨s,hs,ds⟩ := (count_image_order w hp).mpr sub
  rcases op_small w hx nx xx be hd hs ds with dx|sx
  · exact .inr ((count_image_top w hd).mpr (small d hd (within_trans w dx xm) ⟨s,hs,ds⟩))
  have se := small s hs (within_trans w sx xm) ⟨d,hd,aq_comm w ds (cd_axis w hs)⟩
  have dp := am_congr w (am_one_right w (cd_axis w hd)) ds am_refl (am_rev se)
  exact .inl (fun {_} div => cd_move w div dp am_refl)

#print axioms op_band_back
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
