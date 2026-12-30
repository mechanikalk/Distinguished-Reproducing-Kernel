import CountOdd
import CountFixedRoot

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d h k p r s t u v x y z : X}

/-- Pair x and y when their product is congruent to either sign of the unit. -/
def CountPartner (Q : X → X → Prop) (e o p x y : X) : Prop :=
  ∃ a, am_mul Q e o x y a ∧
    (CongruentCount Q e o p a e ∨ ∃ b, IntrinsicSum Q a e b ∧ CountDvd Q e o p b)

/-- A member of the band and its successor are strictly below p. -/
theorem partner_band_bounds (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (double : IntrinsicSum Q h h d) (pred : IntrinsicSum Q d e p)
    (hx : CountBand Q e o h x) :
    (¬ SameRow Q x o) ∧ Smaller Q e o x p ∧
      ∀ z, IntrinsicSum Q x e z → Smaller Q e o z p := by
  obtain ⟨cx,⟨u,hu,_,eu⟩,r,hr,xr⟩ := hx
  have nx := roc_live w hu (an_swap w eu)
  have nh : ¬ SameRow Q h o := fun ho => nx
    (ro_proper w (roc_nonnegative w cx) (roc_nonnegative w hr)
      ((ag_rows w am_refl am_refl ho).mp xr)).1
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨s,rs⟩ := plus r h
  have hs := count_add w hr hh rs
  have ns : ¬ SameRow Q s o := fun so => nh
    (ro_proper w (roc_nonnegative w hr) (roc_nonnegative w hh)
      ((ag_rows w am_refl am_refl so).mp rs)).2
  have xs := az_rotate w xr rs double
  obtain ⟨t,se⟩ := plus s e
  exact ⟨nx,⟨t,rc_succ hs se,roc_live w hs se,az_rotate w xs se pred⟩,
    fun _ xe => ⟨s,hs,ns,an_swap w (az_rotate w (an_swap w xs) xe pred)⟩⟩

/-- A positive count below a prime has no nonunit common divisor with it. -/
theorem partner_coprime (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (xp : Smaller Q e o x p) :
    CountCoprime Q e o x p := by
  rintro c hc cx ⟨k,hk,ck⟩
  rcases hp.2.2.2 c k hc hk ck with ce|ke
  · exact ce
  have cp := am_congr w (am_one_right w (cd_axis w hc)) ck am_refl (am_rev ke)
  exact (fixed_small_nonmultiple w hp.1 hp.2.1 hx nx xp (cd_move w cx cp am_refl)).elim

/-- Of two complementary counts summing to 2h+1, one is at most h.
    If r = h + (k+1), cancelling the step gives b+k = h. -/
theorem partner_fold (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (double : IntrinsicSum Q h h d) (pred : IntrinsicSum Q d e p)
    (hr : rc_count Q e o r) (rb : IntrinsicSum Q r b p) :
    Within Q e o r h ∨ Within Q e o b h := by
  rcases rc_distance w hr hh with ⟨u,hu,ru|hu'⟩
  · exact .inl ⟨u,hu,ru⟩
  rcases rc_cases hu with uo|⟨k,hk,ku⟩
  · exact .inl ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (am_rev ((rc_add_zero w uo).mp hu'))⟩
  have g := an_group w
  have plus := g.reversible.toProbeSum.total
  obtain ⟨s,ub⟩ := plus u b
  obtain ⟨t,he⟩ := plus h e
  have st := g.cancel (az_rotate w hu' ub rb) (az_rotate w double he pred) am_refl
  obtain ⟨v,bk⟩ := plus b k
  have vh := rc_injective w ((rc_add_step w ku bk).mp (an_swap w ub)) he st
  exact .inr ⟨k,hk,(ag_rows w am_refl am_refl vh).mp bk⟩

/-- A partner cannot be zero or one. In the latter case the product
    would force x = 1 or force p to divide the positive count x+1 below p. -/
theorem partner_above (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hh : rc_count Q e o h)
    (double : IntrinsicSum Q h h d) (pred : IntrinsicSum Q d e p)
    (hx : CountBand Q e o h x) (hy : rc_count Q e o y) (pair : CountPartner Q e o p x y) :
    Smaller Q e o e y := by
  obtain ⟨a,xy,test⟩ := pair
  obtain ⟨_,xp,step⟩ := partner_band_bounds w hh double pred hx
  have nd : ¬ SameRow Q d o := fun h =>
    hp.2.2.1 (am_rev ((rc_add_zero w h).mp (an_swap w pred)))
  have ep : Smaller Q e o e p := ⟨d,count_add w hh hh double,nd,an_swap w pred⟩
  rcases rc_cases hy with yo|⟨k,hk,ky⟩
  · have ao := (am_zero w xy).mpr (.inr yo)
    have pe : CountDvd Q e o p e := by
      rcases test with ae|⟨b,ab,pb⟩
      · exact residue_dvd_transport w hp.1 ae (cd_zero w hp.1 ao)
      exact cd_move w pb am_refl (am_rev ((rc_add_zero w ao).mp (an_swap w ab)))
    exact (fixed_small_nonmultiple w hp.1 hp.2.1 (count_one w) (am_one_live w) ep pe).elim
  refine ⟨k,hk,?_,an_swap w ky⟩
  intro ko
  have ey := (rc_add_zero w ko).mp (an_swap w ky)
  have xa := am_congr w (am_one_right w (cd_axis w hx.1)) xy am_refl ey
  rcases test with ae|⟨b,ab,pb⟩
  · have xe := residue_small_eq w hp.1 hx.1 (count_one w) xp ep
      (residue_trans w hp.1 (residue_of_row w hp.1 hp.2.1 hx.1 xa) ae)
    exact odd_no_back w hx.2.1 ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr xe⟩
  have xb := (ag_rows w xa am_refl am_refl).mpr ab
  exact fixed_small_nonmultiple w hp.1 hp.2.1 (rc_succ hx.1 xb) (roc_live w hx.1 xb)
    (step b xb) pb

/-- Reduce an inverse modulo p and keep the lower of the two complementary
    rows. Switching to the complement changes the sign of the product. -/
theorem partner_total (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hh : rc_count Q e o h)
    (double : IntrinsicSum Q h h d) (pred : IntrinsicSum Q d e p)
    (hx : CountBand Q e o h x) :
    ∃ y, CountBand Q e o h y ∧ CountPartner Q e o p x y := by
  obtain ⟨nx,xp,_⟩ := partner_band_bounds w hh double pred hx
  obtain ⟨s,hs,a,xs,ae⟩ := count_inverse w hx.1 hp.1 hp.2.1 (partner_coprime w hp hx.1 nx xp)
  obtain ⟨q,m,r,b,hq,pq,mr,hr,hb,rb,_⟩ := count_remainder w hs hp.1 hp.2.1
  have rs := residue_add_multiple w hr hp.1 hp.2.1 hq pq (an_swap w mr)
  obtain ⟨u,_,xr⟩ := cd_mul w hx.1 hr
  have ua := residue_mul_right w hp.1 hp.2.1 rs hx.1
    (aq_comm w xr (cd_axis w hr)) (aq_comm w xs (cd_axis w hs))
  have ue := residue_trans w hp.1 ua ae
  rcases partner_fold w hh double pred hr rb with rh|bh
  · have pair : CountPartner Q e o p x r := ⟨u,xr,.inl ue⟩
    exact ⟨r,⟨hr,partner_above w hp hh double pred hx hr pair,rh⟩,pair⟩
  obtain ⟨v,hv,xb⟩ := cd_mul w hx.1 hb
  obtain ⟨t,_,xt⟩ := cd_mul w hx.1 hp.1
  have uv := ag_distrib w rb xr xb xt
  obtain ⟨z,ve⟩ := (an_group w).reversible.toProbeSum.total v e
  have tz := residue_add_right w hp.1 hp.2.1 ue hv uv (an_swap w ve)
  have pz := residue_dvd_transport w hp.1 tz ⟨x,hx.1,aq_comm w xt (cd_axis w hp.1)⟩
  have pair : CountPartner Q e o p x b := ⟨v,xb,.inr ⟨z,ve,pz⟩⟩
  exact ⟨b,⟨hb,partner_above w hp hh double pred hx hb pair,bh⟩,pair⟩

#print axioms CountPartner
#print axioms partner_band_bounds
#print axioms partner_coprime
#print axioms partner_fold
#print axioms partner_above
#print axioms partner_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
