import BCrBound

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

/-- A bound at 3(r+1) improves to 3r when r ≥ 4. One square
    covers the finite early cost and one covers the later row. -/
theorem bcr_improve {f' : X} (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (small : BCrSmall Q e o (BODiv Q e o G)) (hr : rc_count Q e o r)
    (two : IntrinsicSum Q e e p) (four : IntrinsicSum Q p p f') (big : Within Q e o f' r)
    (rs : IntrinsicSum Q r e s) (old : BCrAfter Q e o G m s) : BCrAfter Q e o G m r := by
  obtain ⟨b,hb,before⟩ := old
  obtain ⟨c,hc,early⟩ := bcr_finite w data hm hb
  obtain ⟨a,ha,late⟩ := small m hm nm
  obtain ⟨d,hd,after⟩ := bb_middle_after w ha hc
  refine ⟨d,hd,?_⟩
  intro n u hn nn dn raw l k rr lr
  obtain ⟨an,cn,_⟩ := after n dn
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨L',ss⟩ := plus s s
  obtain ⟨K',ls⟩ := plus L' s
  obtain ⟨D',Le⟩ := plus L' e
  obtain ⟨H',De⟩ := plus D' e
  have lp := bp_grid w rs rs ss rr two
  have lf := az_rotate w lp four (az_rotate w Le two De)
  have Hk := bds_harmonic_add w (bo_inside w) big lf lr
  obtain ⟨v,obs⟩ := bo_exists w (bo_repeat_data w data) (rc_null am_refl) hn
  obtain ⟨t,mv,_⟩ := am_total w (cd_axis w hm) v
  obtain ⟨z,_,sq⟩ := cd_mul w hn hn
  refine be_more w hn Hk (bcr_bound w data hn nn hm (rc_succ hr rs) ss ls hc
    (count_one w) ?_ Le De raw obs
    ⟨t,z,z,mv,sq,am_one_left,late n v t z hn nn an obs mv sq⟩ ?_)
  · intro y j g cy nj ej
    have jg := am_congr w am_one_left ej am_refl am_refl
    exact be_mono w hn cn (aq_comm w cy (cd_axis w hn)) (am_move w nj am_refl am_refl jg)
  intro q U' hq _ read
  rcases hs_row_cases w q o with qo|nq
  · exact .inr (fun y mu => be_extent w ⟨c,hc,((an_group w).reversible.toProbeSum.zero (ra_origin w) c).1⟩
      (bo_box w (am_rev ((am_zero w mu).mpr (.inr (bk_empty w qo read)))) (be_self w (rc_null am_refl))))
  obtain ⟨i,hi,qb|bq⟩ := rc_distance w hq hb
  · exact .inr (fun y mu => early q U' y hq ⟨i,hi,qb⟩ read mu)
  exact .inl (before q U' hq nq ⟨i,hi,bq⟩ read L' K' ss ls)

/-- The first running sums descend a divisor pass at the full
    square scale and at every sufficiently late index. -/
theorem bcr_down (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (small : BCrSmall Q e o (BODiv Q e o G)) : BCrSmall Q e o G := by
  intro t ht nt
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,two⟩ := plus e e
  obtain ⟨q,four⟩ := plus p p
  obtain ⟨j,qq⟩ := plus q q
  obtain ⟨a,jq⟩ := plus j q
  have hp := rc_succ (count_one w) two
  have hq := count_add w hp hp four
  have nq := aq_live w ((ri_double w two).mpr four) (ri_two_live w two) (ri_two_live w two)
  have ha := count_add w (count_add w hq hq qq) hq jq
  have na := fun ao => nq (ro_proper w (roc_nonnegative w (count_add w hq hq qq))
    (roc_nonnegative w hq) ((ag_rows w am_refl am_refl ao).mp jq)).2
  obtain ⟨m,hm,at'⟩ := cd_mul w ha ht
  have nm := aq_live w at' na nt
  obtain ⟨c,hc,begin'⟩ := bcr_begin w data hm nm small
  have finish : ∀ s, IntrinsicSum Q c q s → BCrAfter Q e o G m s → BCrAfter Q e o G m q := by
    refine rc_induct hc (fun i => ∀ s, IntrinsicSum Q i q s →
      BCrAfter Q e o G m s → BCrAfter Q e o G m q) ?_ ?_
    · rintro i io s iq ⟨b,hb,late⟩
      have qs := (rc_add_zero w io).mp (an_swap w iq)
      exact ⟨b,hb,fun n u hn nn bn obs l k ll lk =>
        late n u hn nn bn obs l k ((ag_rows w qs qs am_refl).mp ll)
          ((ag_rows w am_refl qs am_refl).mp lk)⟩
    intro i l hi ih il s lp old
    obtain ⟨v,ip⟩ := plus i q
    have ve := (rc_add_step w il (an_swap w ip)).mp (an_swap w lp)
    exact ih v ip (bcr_improve w data hm nm small (count_add w hi hq ip) two four
      ⟨i,hi,an_swap w ip⟩ ve old)
  obtain ⟨s,cq⟩ := plus c q
  have ns := fun so => nq (ro_proper w (roc_nonnegative w hc) (roc_nonnegative w hq)
    ((ag_rows w am_refl am_refl so).mp cq)).2
  obtain ⟨b,hb,late⟩ := finish s cq (begin' s (count_add w hc hq cq) ns ⟨q,hq,cq⟩)
  refine ⟨b,hb,?_⟩
  intro n u y z hn nn bn obs tu sq
  exact be_read w (be_reduce w ha na ht (count_one w) hn (bo_signed w data obs)
    at' (am_one_right w (cd_axis w ha)) (late n u hn nn bn obs j a qq jq)) tu sq am_one_left

/-- A passing double total at any depth controls the first totals
    of all preceding rows, with no assumption on intermediate depths. -/
theorem bcr_descend (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (fade : BOFades Q e o G i) : BCrSmall Q e o G := by
  obtain ⟨H,path,thin⟩ := fade
  have both := path (fun _ F => BOData Q e o F ∧ (BCrSmall Q e o F → BCrSmall Q e o G))
    (fun _ _ => ⟨data,fun recur => recur⟩)
    (fun _ _ _ ih _ => ⟨bo_repeat_data w ih.1,fun recur => ih.2 (bcr_down w ih.1 recur)⟩)
  exact both.2 (bcr_start w both.1 thin)

#print axioms bcr_improve
#print axioms bcr_down
#print axioms bcr_descend
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
