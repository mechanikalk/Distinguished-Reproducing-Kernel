import BLfReturn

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- For nonnegative entries the first scan can be recovered at the
    linear scale. Each of the n terms after n in the double total
    through 2n is at least the full first scan through n. -/
theorem bmag_flat (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G)
    (pos : ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → G n x → rc_count Q e o x)
    (thin : BOThin Q e o G) : BSzFlat Q e o G := by
  intro k hk
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  rcases hs_row_cases w k o with ko|nk
  · refine ⟨o,rc_null am_refl,?_⟩
    intro n u v hn _ _ ku
    exact ⟨n,hn,an_swap w ((rc_add_zero w ((am_zero w ku).mpr (.inl ko))).mpr am_refl)⟩
  obtain ⟨p,two⟩ := plus e e
  have hp := rc_succ (count_one w) two
  have np := ri_two_live w two
  obtain ⟨c,hc,four⟩ := cd_mul w hp hp
  have nc := aq_live w four np np
  obtain ⟨g,hg,ck⟩ := cd_mul w hc hk
  obtain ⟨b,hb,late⟩ := thin g hg (aq_live w ck nc nk)
  obtain ⟨j,bj⟩ := plus b e
  refine ⟨j,rc_succ hb bj,?_⟩
  intro n u v hn jn first ku
  have nn : ¬ SameRow Q n o := by
    obtain ⟨i,hi,ji⟩ := jn
    exact fun no => roc_live w hb bj (ro_proper w (roc_nonnegative w (rc_succ hb bj))
      (roc_nonnegative w hi) ((ag_rows w am_refl am_refl no).mp ji)).1
  obtain ⟨N,nN⟩ := plus n n
  have pn := (ri_double w two).mpr nN
  have hN := count_add w hn hn nN
  have bN := within_trans w (within_trans w ⟨e,count_one w,bj⟩ jn) ⟨n,hn,nN⟩
  have sums := bo_sum_data w data
  obtain ⟨t,final⟩ := bo_exists w data (rc_null am_refl) hN
  obtain ⟨x,left⟩ := bo_exists w sums (rc_null am_refl) hn
  obtain ⟨y,right⟩ := bo_exists w sums (rc_null am_refl) hN
  have hu := (bsz_flat_mono w data pos hn hn (bo_inside w) first first).1
  have ht := (bsz_flat_mono w data pos hN hN (bo_inside w) final final).1
  have hx := (biv_seen w left (fun i a hi _ _ scan =>
    (bsz_flat_mono w data pos hi hi (bo_inside w) scan scan).1)).1
  obtain ⟨q,_,nu⟩ := cd_mul w hn hu
  obtain ⟨r,_,nt⟩ := cd_mul w hn ht
  obtain ⟨d,_,xd,qd,_⟩ := bcn_range w sums hn hn nN left right hu ht nu nt
    (fun _ _ hi _ ni lim scan => ⟨(bsz_flat_mono w data pos hn hi ni first scan).2,
      (bsz_flat_mono w data pos hi hN lim scan final).2⟩)
  have qy := within_trans w qd ⟨x,hx,an_swap w xd⟩
  have hv := count_mul w hk hu ku
  obtain ⟨s,hs,sq⟩ := cd_mul w hn hn
  obtain ⟨z,_,cz⟩ := cd_mul w hc hs
  obtain ⟨a,ha,nv⟩ := cd_mul w hn hv
  obtain ⟨h,_,ca⟩ := cd_mul w hc ha
  obtain ⟨l,gy,_⟩ := am_total w (cd_axis w hg) y
  have bound := bk_upper w (late N y l z hN (aq_live w pn np nn) bN right gy
    (rr_square_product w four sq pn cz))
  have gh := am_compose w ck (packet_commute w nu ku nv) ca
  exact be_order w hn nn hv hn nv sq (be_order w hc nc ha hs ca cz
    (within_trans w (be_mono w hg qy gh gy) bound))

#print axioms bmag_flat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
