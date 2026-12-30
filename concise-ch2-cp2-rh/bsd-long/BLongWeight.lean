import BLongRemainder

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

/-- Starting at dr, the doubled, scaled double scan follows the
    square of the displacement with one error of at most 2d per step. -/
theorem blong_tail_square (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dr : am_mul Q e o d r m) (hz : rc_count Q e o z) (mz : IntrinsicSum Q m z n)
    (read : BKAt Q e o (BLongAfter Q e o r) n d v)
    (zz : am_mul Q e o z z b) (dv : am_mul Q e o d v c) (cc : IntrinsicSum Q c c h)
    (dn : am_mul Q e o d n j) (jj : IntrinsicSum Q j j t) : BCnGap Q e o h b t := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have hm := count_mul w hd hr dr
  have data := blong_after w hr
  have out := bo_sum_data w (bk_stride w data hd nd)
  refine rc_induct hz (fun i => ∀ n v b c h j t, IntrinsicSum Q m i n →
    BKAt Q e o (BLongAfter Q e o r) n d v → am_mul Q e o i i b →
    am_mul Q e o d v c → IntrinsicSum Q c c h → am_mul Q e o d n j →
    IntrinsicSum Q j j t → BCnGap Q e o h b t)
    ?_ ?_ n v b c h j t mz read zz dv cc dn jj
  · intro i io n v b c h j t mi read ii dv cc dn jj
    have mn := (rc_add_zero w io).mp mi
    have vo := blong_empty_at w hr hd nd dr
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev mn)⟩ read
    have co := (am_zero w dv).mpr (.inr vo)
    have bo := (am_zero w ii).mpr (.inl io)
    have hj := count_mul w hd (count_move w hm mn) dn
    exact ⟨o,(rc_add_zero w am_refl).mpr
      (am_trans bo (am_trans (am_rev co) ((rc_add_zero w co).mp cc))),
      o,rc_null am_refl,⟨t,count_add w hj hj jj,(grp.reversible.toProbeSum.zero (ra_origin w) t).1⟩,
      .inl am_refl⟩
  intro x y hx ih xy n v b c h j t my read yy dv cc dn jj
  have hy := rc_succ hx xy
  have hn := count_add w hm hy my
  obtain ⟨p,mx⟩ := plus m x
  have hp := count_add w hm hx mx
  have pn := defect_assoc w mx xy my
  obtain ⟨V,prior⟩ := bo_exists w out (rc_null am_refl) hp
  obtain ⟨B,_,xx⟩ := cd_mul w hx hx
  obtain ⟨C,dV,_⟩ := am_total w (cd_axis w hd) V
  obtain ⟨H,CC⟩ := plus C C
  obtain ⟨J,_,dp⟩ := cd_mul w hd hp
  obtain ⟨T,JJ⟩ := plus J J
  have base := ih p V B C H J T mx prior xx dV CC dp JJ
  obtain ⟨_,q,a,_,_,_,_,_,_,u,_,_,div,_,_,_,_,_,scan,hit,_⟩ :=
    bk_interpolate w data hd nd hn read
  have Vu := bk_next w out hp pn prior hit read
  obtain ⟨z,du,_⟩ := am_total w (cd_axis w hd) u
  obtain ⟨g,hg,gd,zg⟩ := blong_remainder w hr hd hy dr my div scan du
  obtain ⟨k,zk⟩ := plus z z
  obtain ⟨l,xl⟩ := plus x y
  obtain ⟨s,ds⟩ := plus d d
  have move := blong_increment w hd nd hg gd zg xy zk xl ds
  obtain ⟨a,_,xa⟩ := cd_mul w hx hy
  have Ba := ag_distrib w xy xx (am_one_right w (cd_axis w hx)) xa
  have ay := ad_right w grp xy xa am_one_left yy
  have Cz := ag_distrib w Vu dV du dv
  have Jd := ag_distrib w pn dp (am_one_right w (cd_axis w hd)) dn
  exact bcn_gap_add w base move (bp_grid w Cz Cz cc CC zk)
    (az_rotate w Ba xl ay) (bp_grid w Jd Jd jj JJ ds)

/-- At n = r² the displacement beyond dr is r times the distance
    from d to r. Both descriptions use the same spacing and endpoint. -/
theorem blong_weight (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (_nr : ¬ SameRow Q r o) (rr : am_mul Q e o r r n)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hi : rc_count Q e o i) (di : IntrinsicSum Q d i r)
    (read : BKAt Q e o (BLongAfter Q e o r) n d v)
    (ii : am_mul Q e o i i a) (na : am_mul Q e o n a b)
    (dv : am_mul Q e o d v c) (cc : IntrinsicSum Q c c h)
    (dn : am_mul Q e o d n j) (jj : IntrinsicSum Q j j t) : BCnGap Q e o h b t := by
  obtain ⟨m,_,dr⟩ := cd_mul w hd hr
  obtain ⟨z,hz,ri⟩ := cd_mul w hr hi
  have mz := ag_distrib w di (aq_comm w dr (cd_axis w hr)) ri rr
  exact blong_tail_square w hr hd nd dr hz mz read (rr_square_product w rr ii ri na) dv cc dn jj

#print axioms blong_tail_square
#print axioms blong_weight
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
