import BAReturn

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
variable {G : X → X → Prop}

/-- Omit the unit and the last spacing, and compare the remaining
    scan with the double total of the indices. -/
def BBMiddle (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ k, rc_count Q e o k → ∃ b, rc_count Q e o b ∧
    ∀ n a s z x y r, rc_count Q e o n → ¬ SameRow Q n o → ¬ SameRow Q n e →
      Within Q e o b n → rc_count Q e o a → IntrinsicSum Q a e n →
      BOScan Q e o (BLRest Q e o G (BLWeight Q e o G) n) o a s →
      BOTotal Q e o (BLIndex Q) n z → IntrinsicSum Q s x z →
      am_mul Q e o k x y → am_mul Q e o n n r → Box Q e o y r

/-- The weight at the last spacing fits every fixed magnification
    against the square of the index, eventually. -/
def BBNegligible (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ k, rc_count Q e o k → ∃ b, rc_count Q e o b ∧
    ∀ n x y r, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      BLWeight Q e o G n x → am_mul Q e o k x y → am_mul Q e o n n r → Box Q e o y r

/-- One threshold enforces both bounds beyond the unit. -/
theorem bb_middle_after (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (hd : rc_count Q e o d) :
    ∃ l, rc_count Q e o l ∧ ∀ n, Within Q e o l n →
      Within Q e o b n ∧ Within Q e o d n ∧ ¬ SameRow Q n e := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨i,bd⟩ := plus b d
  obtain ⟨p,two⟩ := plus e e
  obtain ⟨l,ip⟩ := plus i p
  have hi := count_add w hb hd bd
  have hp := rc_succ (count_one w) two
  refine ⟨l,count_add w hi hp ip,?_⟩
  intro n ln
  have ins := within_trans w ⟨p,hp,ip⟩ ln
  refine ⟨within_trans w ⟨d,hd,bd⟩ ins,within_trans w ⟨b,hb,an_swap w bd⟩ ins,?_⟩
  intro ne
  obtain ⟨u,hu,pu⟩ := within_trans w ⟨i,hi,an_swap w ip⟩ ln
  exact read_no_back w ⟨e,count_one w,am_one_live w,two⟩
    ⟨u,hu,(ag_rows w am_refl am_refl ne).mp pu⟩

/-- Cancel a common doubling of the magnification and the radius. -/
theorem bb_middle_half (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e p) (hk : rc_count Q e o k)
    (pk : am_mul Q e o p k j) (hx : Whole Q e o x) (hr : rc_count Q e o r)
    (kx : am_mul Q e o k x y) (jx : am_mul Q e o j x z)
    (test : ∀ t, IntrinsicSum Q r r t → Box Q e o z t) : Box Q e o y r := by
  have hp := rc_succ (count_one w) two
  obtain ⟨t,_,pr⟩ := cd_mul w hp hr
  exact be_drop w hp (ri_two_live w two) hr (whole_mul w (.inl hk) hx kx)
    (bhc_assoc w pk kx jx) pr (test t ((ri_double w two).mp pr))

/-- The missing part of the middle scan is the original double
    total plus the final weight. Add or subtract the latter at
    twice the requested magnification. -/
theorem bb_middle (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (unit : G e e) (small : BBNegligible Q e o G) :
    BOThin Q e o G ↔ BBMiddle Q e o G := by
  have coeff := bl_data w data
  have ret := bl_reproduce w data unit
  have totals := bo_sum_data w (bo_sum_data w data)
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,two⟩ := plus e e
  have hp := rc_succ (count_one w) two
  constructor
  · intro thin k hk
    rcases hs_row_cases w k o with ko|nk
    · refine ⟨o,rc_null am_refl,?_⟩
      intro n a s z x y r hn _ _ _ _ _ _ _ _ kx sq
      exact ⟨o,rc_null am_refl,⟨r,count_mul w hn hn sq,
        ((an_group w).reversible.toProbeSum.zero (ra_origin w) r).1⟩,
        .inl ((am_zero w kx).mpr (.inl ko))⟩
    obtain ⟨j,hj,pk⟩ := cd_mul w hp hk
    obtain ⟨b,hb,early⟩ := thin j hj (aq_live w pk (ri_two_live w two) nk)
    obtain ⟨d,hd,last⟩ := small j hj
    obtain ⟨l,hl,after⟩ := bb_middle_after w hb hd
    refine ⟨l,hl,?_⟩
    intro n a s z x y r hn nn ne ln ha ae mid index sx kx sq
    obtain ⟨bn,dn,_⟩ := after n ln
    obtain ⟨u,total⟩ := totals.1 n hn nn
    obtain ⟨c,gn⟩ := coeff.1 n hn nn
    obtain ⟨t,sc⟩ := plus s c
    have ut := bl_cut w data unit coeff ret hn nn ne ha ae gn total mid index sc
    have uc := az_difference w (an_swap w ut) sx sc
    have hx := whole_add w (totals.2.1 n u hn nn total) (coeff.2.1 n c hn nn gn) uc
    obtain ⟨U,ju,_⟩ := am_total w (cd_axis w hj) u
    obtain ⟨C,jc,_⟩ := am_total w (cd_axis w hj) c
    obtain ⟨v,jx,_⟩ := am_total w (cd_axis w hj) x
    exact bb_middle_half w two hk pk hx (count_mul w hn hn sq) kx jx
      (fun _ rr => be_plus w (early n u U r hn nn bn total ju sq)
        (last n c C r hn nn dn gn jc sq) (ag_distrib w uc ju jc jx) rr)
  intro middle k hk _
  obtain ⟨j,hj,pk⟩ := cd_mul w hp hk
  obtain ⟨b,hb,early⟩ := middle j hj
  obtain ⟨d,hd,last⟩ := small j hj
  obtain ⟨l,hl,after⟩ := bb_middle_after w hb hd
  refine ⟨l,hl,?_⟩
  intro n u y r hn nn ln total ku sq
  obtain ⟨bn,dn,ne⟩ := after n ln
  obtain ⟨a,ha,ae⟩ := (rc_cases hn).resolve_left nn
  obtain ⟨s,mid⟩ := bo_exists w (bl_rest_data w data coeff hn) (rc_null am_refl) ha
  obtain ⟨z,index⟩ := (bo_sum_data w (bo_sum_data w (bl_index w))).1 n hn nn
  obtain ⟨c,gn⟩ := coeff.1 n hn nn
  obtain ⟨t,sc⟩ := plus s c
  obtain ⟨x,uc⟩ := plus u c
  have ut := bl_cut w data unit coeff ret hn nn ne ha ae gn total mid index sc
  have sx := az_rotate w sc (an_swap w uc) (an_swap w ut)
  obtain ⟨U,ju,_⟩ := am_total w (cd_axis w hj) u
  obtain ⟨C,jc,_⟩ := am_total w (cd_axis w hj) c
  obtain ⟨v,jx,_⟩ := am_total w (cd_axis w hj) x
  exact bb_middle_half w two hk pk (totals.2.1 n u hn nn total) (count_mul w hn hn sq) ku ju
    (fun _ rr => bq_box_diff w (early n a s z x v r hn nn ne bn ha ae mid index sx jx sq)
      (last n c C r hn nn dn gn jc sq) (ag_distrib w uc ju jc jx) rr)

#print axioms BBMiddle
#print axioms BBNegligible
#print axioms bb_middle_after
#print axioms bb_middle_half
#print axioms bb_middle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
