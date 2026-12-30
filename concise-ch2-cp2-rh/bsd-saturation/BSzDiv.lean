import BSzDivCount

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G : X → X → Prop}
variable {e o f d i j k m n p x y z : X}

/-- At p times a power d of p the full sum adds just the last entry
    to the full sum at d. Each pass raises the factor bound by one. -/
theorem bsz_div_power (w : rw_marked Q e o f M D P)
    (path : BORepeat Q e o (BAOnes Q e) i G) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k d) (pd : am_mul Q e o p d n)
    (dx : G d x) (ny : G n y) (ij : IntrinsicSum Q i e j)
    (jx : am_mul Q e o j x z) : Within Q e o y z := by
  obtain ⟨hd,nd⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  have hn := count_mul w hp.1 hd pd
  have nn := aq_live w pd hp.2.1 nd
  refine (path (fun l H => BORepeat Q e o (BAOnes Q e) l H ∧
    ∀ a b c r, H d a → H n b → IntrinsicSum Q l e r → am_mul Q e o r a c →
      Within Q e o b c) ?_ ?_).2 x y z j dx ny ij jx
  · intro l lo
    refine ⟨bo_begin lo,?_⟩
    intro a b c r ae be lr ra
    have er := (rc_add_zero w lo).mp (an_swap w lr)
    have ac := am_congr w am_one_left ra er am_refl
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans be (am_trans (am_rev ae) ac))⟩
  rintro l s H ⟨prev,ih⟩ ls
  refine ⟨bo_more prev ls,?_⟩
  intro a b c r da nb sr ra
  obtain ⟨hl,data⟩ := bo_layer w (ba_ones w) prev
  have hs := rc_succ hl ls
  obtain ⟨u,du⟩ := data.1 d hd nd
  obtain ⟨v,nv⟩ := data.1 n hn nn
  obtain ⟨t,su,_⟩ := am_total w (cd_axis w hs) u
  obtain ⟨g,sa,_⟩ := am_total w (cd_axis w hs) a
  have tg := be_mono w hs (bsz_div_le w prev hd nd du da) su sa
  have vg := within_trans w (ih u v t s du nv ls su) tg
  exact bds_harmonic_add w (bo_inside w) vg (bv_power w data hp pow pd da nv nb)
    (an_swap w (ad_right w (an_group w) sr sa am_one_left ra))

/-- Separate the p-power of m, including exponent zero. The same
    count on the remaining factor multiplies both sides of the bound. -/
theorem bsz_div_step (w : rw_marked Q e o f M D P)
    (path : BORepeat Q e o (BAOnes Q e) i G) (hp : CountPrime Q e o p)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (pn : am_mul Q e o p m n)
    (mx : G m x) (ny : G n y) (ij : IntrinsicSum Q i e j)
    (jx : am_mul Q e o j x z) : Within Q e o y z := by
  obtain ⟨k,d,a,pow,ha,pa,da⟩ : ∃ k d a, rpow_at Q e o p k d ∧
      rc_count Q e o a ∧ ¬ CountDvd Q e o p a ∧ am_mul Q e o d a m := by
    rcases cd_decide w hp.1 hm with hit|miss
    · obtain ⟨k,d,a,_,_,pow,ha,pa,da⟩ := bx_block_exists w hm nm hp hit
      exact ⟨k,d,a,pow,ha,pa,da⟩
    exact ⟨o,e,m,rpow_zero (cd_axis w hp.1),hm,miss,am_one_left⟩
  have na := fun ao => pa (cd_zero w hp.1 ao)
  obtain ⟨hd,nd⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  obtain ⟨b,hb,pd⟩ := cd_mul w hp.1 hd
  obtain ⟨l,kl⟩ := (an_group w).reversible.toProbeSum.total k e
  have obs := (bo_layer w (ba_ones w) path).2
  have fac := bsz_div_factor w path
  obtain ⟨u,du⟩ := obs.1 d hd nd
  obtain ⟨v,bv⟩ := obs.1 b hb (aq_live w pd hp.2.1 nd)
  obtain ⟨r,ar⟩ := obs.1 a ha na
  have hr := bsz_div_count w path ha na ar
  have ur := fac p k d a m u r x hp pow ha pa da du ar mx
  have vr := fac p l b a n v r y hp (rpow_succ pow kl pd) ha pa (am_compose w pd da pn) bv ar ny
  obtain ⟨s,ju,_⟩ := am_total w (ad_axis w jx) u
  have vs := bsz_div_power w path hp pow pd du bv ij ju
  exact be_mono w hr vs (aq_comm w vr (cd_axis w hr))
    (aq_comm w (am_compose w ju ur jx) (cd_axis w hr))

#print axioms bsz_div_power
#print axioms bsz_div_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
