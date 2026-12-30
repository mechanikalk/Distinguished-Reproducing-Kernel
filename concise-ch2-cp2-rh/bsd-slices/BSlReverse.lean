import BDsReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P F G : X → X → Prop}
variable {e o f b c k n p : X}

/-- A prefix bound c and a square bound on the difference give
    the bound (c + n + n)n on the original signed reading. At each
    earlier endpoint i in the stride, c + i + i is at most c + n. -/
theorem bsl_bound (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G) (hp : CountPrime Q e o p)
    (rel : BSpDiff Q e o p F G) (hk : Whole Q e o k)
    (hb : rc_count Q e o b) (hc : rc_count Q e o c)
    (early : ∀ i u x, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i b →
      BOTotal Q e o F i u → am_mul Q e o k u x → Within Q e o x c)
    (late : ∀ i u x s, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o b i →
      BOTotal Q e o G i u → am_mul Q e o k u x → am_mul Q e o i i s → Within Q e o x s)
    (hn : rc_count Q e o n) :
    ∀ u x h l z, ¬ SameRow Q n o → BOTotal Q e o F n u → am_mul Q e o k u x →
      IntrinsicSum Q c n h → IntrinsicSum Q h n l → am_mul Q e o l n z →
      Within Q e o x z := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨d,two⟩ := plus e e
  have hd := rc_succ (count_one w) two
  have dp := bh_two w two hp.1 hp.2.1 hp.2.2.1
  refine row_count_descent w (fun i => ∀ u x h l z, ¬ SameRow Q i o →
    BOTotal Q e o F i u → am_mul Q e o k u x → IntrinsicSum Q c i h →
    IntrinsicSum Q h i l → am_mul Q e o l i z → Within Q e o x z) ?_ hn
  intro i hi ih u x h l z ni read ku ci hi' li
  have hh := count_add w hc hi ci
  have hl := count_add w hh hi hi'
  obtain ⟨a,ha,ib|bi⟩ := rc_distance w hi hb
  · have cl : Within Q e o c l := within_trans w ⟨i,hi,ci⟩ ⟨i,hi,hi'⟩
    exact within_trans w (within_trans w (early i u x hi ni ⟨a,ha,ib⟩ read ku) cl)
      (be_mono w hl (be_pos w hi ni) (am_one_right w (cd_axis w hl)) li)
  have stride := bk_stride w data hp.1 hp.2.1
  obtain ⟨v,first⟩ := (bo_sum_data w (bo_sum_data w stride)).1 i hi ni
  obtain ⟨t,last⟩ := (bo_sum_data w (bo_sum_data w out)).1 i hi ni
  have ak := am_star_axis w (whole_real w hk)
  obtain ⟨y,kv,_⟩ := am_total w ak v
  obtain ⟨r,kt,_⟩ := am_total w ak t
  obtain ⟨s,_,ii⟩ := cd_mul w hi hi
  obtain ⟨q,_,hi''⟩ := cd_mul w hh hi
  rcases bds_at w data hk hh hd hi hp.1 hp.2.1 dp first kv hi'' with high|yq
  · obtain ⟨j,m,V,X',Y,hj,nj,dj,mi,old,kV,hj',large⟩ := high
    have jj := (ri_double w two).mp dj
    obtain ⟨a',ha',ma⟩ := mi
    obtain ⟨g,ja⟩ := plus j a'
    have small : Smaller Q e o j i := ⟨g,count_add w hj ha' ja,fun go' =>
      nj (ro_proper w (roc_nonnegative w hj) (roc_nonnegative w ha')
        ((ag_rows w am_refl am_refl go').mp ja)).1,az_rotate w jj ja ma⟩
    obtain ⟨L,cj⟩ := plus c j
    obtain ⟨R,Lj⟩ := plus L j
    obtain ⟨Z,Rj,_⟩ := am_total w (cd_axis w (count_add w (count_add w hc hj cj) hj Lj)) j
    have Rh := bds_harmonic_add w (bo_inside w) ⟨a',ha',ma⟩ (az_rotate w cj jj Lj) ci
    exact (read_no_back w large (within_trans w (ih j hj small V X' L R Z nj old kV cj Lj Rj)
      (be_mono w hj Rh (aq_comm w Rj (cd_axis w hj)) (aq_comm w hj' (cd_axis w hj))))).elim
  have tv := bsp_diff_total w data out hp rel read first last
  exact bds_harmonic_add w yq (late i t r s hi ni ⟨a,ha,bi⟩ last kt ii)
    (ag_distrib w (an_swap w tv) kv kt ku) (ad_right w grp hi' hi'' ii li)

/-- Removing a single spaced copy reflects the eventual square test.
    Use both signs at triple magnification and absorb c once n reaches c. -/
theorem bsl_reverse (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G) (hp : CountPrime Q e o p)
    (rel : BSpDiff Q e o p F G) (thin : BOThin Q e o G) : BOThin Q e o F := by
  intro m hm nm
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨d,two⟩ := plus e e
  obtain ⟨a,three⟩ := plus d e
  have hd := rc_succ (count_one w) two
  have ha := rc_succ hd three
  have na := roc_live w hd three
  obtain ⟨k,hk,am⟩ := cd_mul w ha hm
  obtain ⟨b,hb,late⟩ := thin k hk (aq_live w am na nm)
  obtain ⟨l,hl,early⟩ := bds_finite w (bo_sum_data w (bo_sum_data w data)) hb
  obtain ⟨c,hc,kl⟩ := cd_mul w hk hl
  refine ⟨c,hc,?_⟩
  intro n u x s hn nn cn read mu sq
  obtain ⟨h,ch⟩ := plus c n
  obtain ⟨r,hr'⟩ := plus h n
  obtain ⟨z,_,rn⟩ := cd_mul w (count_add w (count_add w hc hn ch) hn hr') hn
  obtain ⟨j,kj⟩ := grp.reversible.onto k o
  have hj : Whole Q e o j := .inr ⟨k,hk,kj⟩
  obtain ⟨y,ku,_⟩ := am_total w (cd_axis w hk) u
  obtain ⟨v,ju,_⟩ := am_total w (am_star_axis w (whole_real w hj)) u
  have hu := bo_signed w (bo_sum_data w data) read
  have yz := bsl_bound w data out hp rel (.inl hk) hb hc
    (fun i t _ hi ni ib old kt => bk_upper w
      (bq_box_mul w (be_self w hk) (early i t hi ni ib old) kt kl))
    (fun i t y s hi ni bi obs kt ii => bk_upper w (late i t y s hi ni bi obs kt ii))
    hn u y h r z nn read ku ch hr' rn
  have vz : Within Q e o v z := by
    refine bsl_bound w data out hp rel hj hb hc ?_ ?_ hn u v h r z nn read ju ch hr' rn
    · intro i t v hi ni ib old jt
      exact bk_upper w (bq_box_mul w (be_neg w kj (be_self w hk))
        (early i t hi ni ib old) jt kl)
    intro i t v s hi ni bi obs jt ii
    obtain ⟨y,kt,_⟩ := am_total w (cd_axis w hk) t
    exact bk_upper w (be_neg w (ad_right w grp kj kt jt am_zero_left)
      (late i t y s hi ni bi obs kt ii))
  have box := bds_box w (whole_mul w (.inl hk) hu ku) (ad_right w grp kj ku ju am_zero_left) yz vz
  have hs := count_mul w hn hn sq
  obtain ⟨g,_,dn⟩ := cd_mul w hd hn
  obtain ⟨q,_,an'⟩ := cd_mul w ha hn
  obtain ⟨t,_,as'⟩ := cd_mul w ha hs
  have hg := bds_harmonic_add w cn (bo_inside w) ch ((ri_double w two).mp dn)
  have rq := bds_harmonic_add w hg (bo_inside w) hr' (ad_right w grp three dn am_one_left an')
  have zt := be_mono w hn rq (aq_comm w rn (cd_axis w hn))
    (aq_comm w (am_compose w an' sq as') (cd_axis w hn))
  exact be_drop w ha na hs (whole_mul w (.inl hm) hu mu) (bhc_assoc w am mu ku) as'
    (be_extent w zt box)

#print axioms bsl_bound
#print axioms bsl_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
