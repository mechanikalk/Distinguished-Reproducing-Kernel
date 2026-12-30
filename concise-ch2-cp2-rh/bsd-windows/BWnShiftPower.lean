import BWnShiftBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {F G R : X → X → Prop} {A B h g : X}

/-- Keep the sharper bound in the second part of BGrMiddle through
    every pass. Only the final coefficient of the bound must fit in p. -/
theorem bwn_shift_middle (w : rw_marked Q e o f M D P)
    (law : BULaw Q e o (BULocal Q e o A B h))
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (fp : BUCoeff Q e o A B h p a)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hb : rc_count Q e o b) (br : IntrinsicSum Q b e r)
    (ri : IntrinsicSum Q r i c) (bound : Box Q e o a b)
    (cp : Within Q e o c p) : BGrMiddle Q e o p c G := by
  have run : BOData Q e o G ∧ G e e ∧ ∃ u, rc_count Q e o u ∧
      IntrinsicSum Q r i u ∧ (Within Q e o u p → BGrMiddle Q e o p u G) := by
    refine path (fun j H => BOData Q e o H ∧ H e e ∧ ∃ u, rc_count Q e o u ∧
      IntrinsicSum Q r j u ∧ (Within Q e o u p → BGrMiddle Q e o p u H)) ?_ ?_
    · intro j jo
      exact ⟨bu_data w law,bu_start am_refl am_refl,r,rc_succ hb br,
        (rc_add_zero w jo).mpr am_refl,
        fun rp => bgr_middle_start w law hp keep fp hb br rp bound⟩
    rintro j l H ⟨data,unit,u,hu,rj,ih⟩ jl
    obtain ⟨v,uv⟩ := (an_group w).reversible.toProbeSum.total u e
    exact ⟨bo_repeat_data w data,bo_initial w (cd_self w (count_one w)) unit,
      v,rc_succ hu uv,az_rotate w rj jl uv,fun vp => bgr_middle_pass w data unit hp hu uv vp
        (ih (within_trans w ⟨e,count_one w,uv⟩ vp))⟩
  obtain ⟨_,_,u,_,ru,last⟩ := run
  have uc := (an_group w).single ru ri
  have up := within_trans w (show Within Q e o u c from
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr uc⟩) cp
  intro k q pow
  refine ⟨(last up k q pow).1,?_⟩
  intro m y t pq hit cq
  exact (last up k q pow).2 m y t pq hit (am_move w cq (am_rev uc) am_refl am_refl)

/-- For any positive power, the common predecessor cancels from
    the comparison of c times that predecessor with the power. -/
theorem bwn_shift_power (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hc : rc_count Q e o c)
    (hs : rc_count Q e o s) (sc : am_mul Q e o s c u) (dp : am_mul Q e o d p v)
    (cost : Within Q e o u v) (mid : BGrMiddle Q e o p c G)
    (pow : rpow_at Q e o p i m) (ni : ¬ SameRow Q i o) (hit : G m x)
    (sx : am_mul Q e o s x y) (dm : am_mul Q e o d m z) : Box Q e o y z := by
  rcases rpow_cases pow with ⟨io,_⟩|⟨j,q,prev,_,pq⟩
  · exact (ni io).elim
  have hq := (tally_input w ((multiplicity_power w hp prev p).1 am_refl)).1
  obtain ⟨b,hb,cq⟩ := cd_mul w hc hq
  obtain ⟨r,_,sb⟩ := cd_mul w hs hb
  have uq := am_compose w sc cq sb
  have vq := am_compose w dp pq dm
  exact be_extent w (be_mono w hq cost (aq_comm w uq (cd_axis w hq))
    (aq_comm w vq (cd_axis w hq)))
    (bq_box_mul w (be_self w hs) ((mid j q prev).2 m x b pq hit cq) sx sb)

#print axioms bwn_shift_middle
#print axioms bwn_shift_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
