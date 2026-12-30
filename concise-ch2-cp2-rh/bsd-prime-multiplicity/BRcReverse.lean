import BRcChange
import BRcLong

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
variable {E₀ : X → Prop}

/-- One precision supplies a bound on the entire original row, by
    descent on its own endpoints. Only a finite prefix is inspected. -/
theorem brc_first (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ds : IntrinsicSum Q d e s)
    (gap : BRcGap Q e o A B h d s t)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (some : BRcSome Q e o A B h i t)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ r, rc_count Q e o r ∧ ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
      Within Q e o r m → ∀ n x, rc_count Q e o n →
      BOTotal Q e o G n x → BEBox Q e o k m n x := by
  have data := (bo_layer w (bu_data w (bu_law w hA hB hh)) path).2
  have ho : rc_count Q e o o := rc_null am_refl
  obtain ⟨j,hj,sk⟩ := cd_mul w (rc_succ hd ds) hk
  obtain ⟨q,hq,late⟩ := some j hj (aq_live w sk (roc_live w hd ds) nk) o ho
  obtain ⟨r,hr,early⟩ := be_prefix w data hk hq
  refine ⟨r,hr,?_⟩
  intro m hm nm rm
  intro n x hn orig
  refine row_count_descent w (fun a => ∀ u, BOTotal Q e o G a u →
    BEBox Q e o k m a u) ?_ hn x orig
  intro a ha ih u read
  rcases hs_row_cases w a o with ao|na
  · exact be_blank w hk hm ao read
  obtain ⟨c,hc,ac|qc⟩ := rc_distance w ha hq
  · exact be_more w ha rm (early a u ha na ⟨c,hc,ac⟩ read)
  have hs := rc_succ hd ds
  obtain ⟨l,_,dm⟩ := cd_mul w hd hm
  obtain ⟨v,_,sm⟩ := cd_mul w hs hm
  obtain ⟨g,le⟩ := (an_group w).reversible.toProbeSum.total l e
  have empty : ∀ v, BRcWindow Q e o o v a := by
    intro v
    refine brc_late w ha ?_
    intro x' y' _ xo
    have yo := (am_zero w xo).mpr (.inr am_refl)
    exact ⟨a,ha,an_swap w ((rc_add_zero w yo).mpr am_refl)⟩
  have change := brc_change w hA hB hh hd nd ds gap path hk hm ho sk dm le ha na
    (fun b y hb lt _ => ih b hb lt y) (fun _ v _ _ _ _ _ _ => .inl (empty v))
    (late a ha na ⟨c,hc,qc⟩) read
  have gv := bds_harmonic_add w (bo_inside w) (be_pos w hm nm) le
    (ad_right w (an_group w) ds dm am_one_left sm)
  exact be_reduce w hs (roc_live w hd ds) hk hm ha
    (bo_signed w (bo_sum_data w data) read) sk sm (be_more w ha gv change)

/-- Moving the lower endpoint past the old prefix reduces a radius
    m+1 to m aSum soon aSum d+1 ≤ m. Indeed d(m+1)+1 ≤ (d+1)m. -/
theorem brc_improve (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ds : IntrinsicSum Q d e s)
    (gap : BRcGap Q e o A B h d s t)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (some : BRcSome Q e o A B h i t)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (bound : ∀ n z, rc_count Q e o n → BOTotal Q e o G n z → BEBox Q e o e p n z)
    (hm : rc_count Q e o m) (sm : Within Q e o s m)
    (me : IntrinsicSum Q m e r) (old : BEAfter Q e o G k r) : BEAfter Q e o G k m := by
  have data := (bo_layer w (bu_data w (bu_law w hA hB hh)) path).2
  have hs := rc_succ hd ds
  have ns := roc_live w hd ds
  have hr := rc_succ hm me
  obtain ⟨l,hl,sk⟩ := cd_mul w hs hk
  obtain ⟨a,_,dr⟩ := cd_mul w hd hr
  obtain ⟨g,_,dm⟩ := cd_mul w hd hm
  obtain ⟨y,_,sy⟩ := cd_mul w hs hm
  obtain ⟨v,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  have ga := ag_distrib w me dm (am_one_right w (cd_axis w hd)) dr
  have vy := bds_harmonic_add w (bo_inside w) sm (az_rotate w ga ds ae)
    (ad_right w (an_group w) ds dm am_one_left sy)
  obtain ⟨b,hb,prev⟩ := old
  obtain ⟨c,hc,back⟩ := brc_start w hb
  obtain ⟨t',ht',long⟩ := brc_long w hA hB hh hd nd ds gap path hp np bound hl
  obtain ⟨u,hu,after⟩ := bb_middle_after w hc ht'
  obtain ⟨q,hq,late⟩ := some l hl (aq_live w sk ns nk) u hu
  refine ⟨q,hq,?_⟩
  intro n x hn nn qn orig
  have handle : ∀ j v H z, BRcProduct Q e o t j v →
      (BRcWindow Q e o u v n ∨ Within Q e o u j) →
      BORepeat Q e o (BFsKeep Q o (CountDvd Q e o v) (BUCoeff Q e o A B h)) i H → BOTotal Q e o H n z →
      BRcWindow Q e o c v n ∨ BEBox Q e o l a n z := by
    intro j v H z prod good part read
    rcases good with window|uj
    · exact .inl (brc_earlier w (brc_data w prod).2.1 hu (after u (bo_inside w)).1 window)
    exact .inr (be_more w hn (be_pos w (count_mul w hd hr dr) (aq_live w dr nd (roc_live w hm me)))
      (long j v H n z prod (after j uj).2.1 part hn read))
  refine be_reduce w hs ns hk hm hn (bo_signed w (bo_sum_data w data) orig) sk sy
    (be_more w hn vy (brc_change w hA hB hh hd nd ds gap path hk hr hc sk dr ae hn nn
      ?_ handle (late n hn nn qn) orig))
  intro p z hp _ good read
  rcases hs_row_cases w p o with po|np
  · exact be_blank w hk hr po read
  exact prev p z hp np (back p hp good) read

/-- A different nonempty intersection can be used at every endpoint.
    Repeated improvement returns to the full signed total. -/
theorem brc_reverse (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ds : IntrinsicSum Q d e s)
    (gap : BRcGap Q e o A B h d s t)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (some : BRcSome Q e o A B h i t) : BOThin Q e o G := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hs := rc_succ hd ds
  have ns := roc_live w hd ds
  refine (be_after w).mpr ?_
  intro m hm nm
  obtain ⟨k,hk,sm⟩ := cd_mul w hs hm
  have nk := aq_live w sm ns nm
  obtain ⟨r,hr,start⟩ := brc_first w hA hB hh hd nd ds gap path some hk nk
  obtain ⟨a,ha,any⟩ := brc_first w hA hB hh hd nd ds gap path some (count_one w) (am_one_live w)
  obtain ⟨p,ap⟩ := plus a e
  have hp := rc_succ ha ap
  have np := roc_live w ha ap
  have bound := any p hp np ⟨e,count_one w,ap⟩
  have finish : ∀ u, IntrinsicSum Q r s u → BEAfter Q e o G k u → BEAfter Q e o G k s := by
    refine rc_induct hr (fun a => ∀ u, IntrinsicSum Q a s u →
      BEAfter Q e o G k u → BEAfter Q e o G k s) ?_ ?_
    · rintro a ao u aSum ⟨b,hb,old⟩
      have us := am_rev ((rc_add_zero w ao).mp (an_swap w aSum))
      exact ⟨b,hb,fun n x hn nn bn obs => be_more w hn
        ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr us⟩ (old n x hn nn bn obs)⟩
    intro a c ha ih ac u cs old
    obtain ⟨v,aSum⟩ := plus a s
    have ve := (rc_add_step w ac (an_swap w aSum)).mp (an_swap w cs)
    exact ih v aSum (brc_improve w hA hB hh hd nd ds gap path some hk nk hp np bound
      (count_add w ha hs aSum) ⟨a,ha,an_swap w aSum⟩ ve old)
  obtain ⟨u,rs⟩ := plus r s
  have nu := fun uo => ns (ro_proper w (roc_nonnegative w hr) (roc_nonnegative w hs)
    ((ag_rows w am_refl am_refl uo).mp rs)).2
  obtain ⟨b,hb,late⟩ := finish u rs
    ⟨o,rc_null am_refl,fun n x hn _ _ => start u (count_add w hr hs rs) nu ⟨s,hs,rs⟩ n x hn⟩
  have data := (bo_layer w (bu_data w (bu_law w hA hB hh)) path).2
  refine ⟨b,hb,?_⟩
  intro n x hn nn bn obs
  exact be_reduce w hs ns hm (count_one w) hn (bo_signed w (bo_sum_data w data) obs)
    sm (am_one_right w (cd_axis w hs)) (late n x hn nn bn obs)

#print axioms brc_first
#print axioms brc_improve
#print axioms brc_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
