import CountPartner

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d h k p u v x x' y z : X}

theorem pairing_below (w : rw_marked Q e o f M D P)
    (pred : IntrinsicSum Q d e p) (xd : Within Q e o x d) : Smaller Q e o x p := by
  obtain ⟨r,hr,xr⟩ := xd
  obtain ⟨s,re⟩ := (an_group w).reversible.toProbeSum.total r e
  exact ⟨s,rc_succ hr re,roc_live w hr re,az_rotate w xr re pred⟩

theorem pairing_live (w : rw_marked Q e o f M D P) (hx : CountBand Q e o h x) :
    ¬ SameRow Q x o := by
  obtain ⟨r,hr,_,er⟩ := hx.2.1
  exact roc_live w hr (an_swap w er)

/-- Two lower-half counts sum to at most the predecessor of p.
    Complete the first count to h, then the second to h. -/
theorem pairing_sum_small (w : rw_marked Q e o f M D P)
    (double : IntrinsicSum Q h h d) (pred : IntrinsicSum Q d e p)
    (yh : Within Q e o y h) (zh : Within Q e o z h) (yz : IntrinsicSum Q y z u) :
    Smaller Q e o u p := by
  obtain ⟨r,hr,yr⟩ := yh
  obtain ⟨s,hs,zs⟩ := zh
  obtain ⟨t,hz⟩ := (an_group w).reversible.toProbeSum.total h z
  have ur := an_swap w (az_rotate w (an_swap w yr) yz hz)
  have ts := an_swap w (az_rotate w (an_swap w zs) (an_swap w hz) double)
  exact pairing_below w pred (within_trans w
    (show Within Q e o u t from ⟨r,hr,ur⟩) ⟨s,hs,ts⟩)

/-- Opposite signs would force p to divide x times the sum of the two
    candidate partners. Neither factor can be a multiple of p. -/
theorem pairing_mixed (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (double : IntrinsicSum Q h h d) (pred : IntrinsicSum Q d e p)
    (hx : rc_count Q e o x) (px : ¬ CountDvd Q e o p x)
    (hy : CountBand Q e o h y) (hz : CountBand Q e o h z)
    (xy : am_mul Q e o x y a) (xz : am_mul Q e o x z b)
    (ae : CongruentCount Q e o p a e) (be : IntrinsicSum Q b e v)
    (pv : CountDvd Q e o p v) : False := by
  obtain ⟨t,yz⟩ := (an_group w).reversible.toProbeSum.total y z
  have ht := count_add w hy.1 hz.1 yz
  have nt : ¬ SameRow Q t o := fun to' =>
    pairing_live w hy (ro_proper w (roc_nonnegative w hy.1) (roc_nonnegative w hz.1)
      ((ag_rows w am_refl am_refl to').mp yz)).1
  obtain ⟨l,_,xt⟩ := cd_mul w hx ht
  have vl := residue_add_right w hp.1 hp.2.1 (residue_symm ae) (count_mul w hx hz.1 xz)
    (an_swap w be) (ag_distrib w yz xy xz xt)
  have pt := (count_euclid w hp hx ht xt (residue_dvd_transport w hp.1 vl pv)).resolve_left px
  exact fixed_small_nonmultiple w hp.1 hp.2.1 ht nt
    (pairing_sum_small w double pred hy.2.2 hz.2.2 yz) pt

/-- For two negative partners with y+c=z, the gap between the
    multiples xy+1 and xz+1 is xc. Primality makes c a multiple. -/
theorem pairing_negative_step (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : rc_count Q e o x) (px : ¬ CountDvd Q e o p x)
    (hy : rc_count Q e o y) (hc : rc_count Q e o c) (yc : IntrinsicSum Q y c z)
    (xy : am_mul Q e o x y a) (xz : am_mul Q e o x z b)
    (ae : IntrinsicSum Q a e u) (be : IntrinsicSum Q b e v)
    (pu : CountDvd Q e o p u) (pv : CountDvd Q e o p v) :
    CongruentCount Q e o p y z := by
  obtain ⟨r,hr,xc⟩ := cd_mul w hx hc
  have ar := ag_distrib w yc xy xc xz
  have ur := an_swap w (az_rotate w (an_swap w ar) ae be)
  obtain ⟨q,hq,pq⟩ := (count_euclid w hp hx hc xc (cd_diff w hp.1 hr pu pv ur)).resolve_left px
  exact residue_add_multiple w hy hp.1 hp.2.1 hq pq yc

theorem pairing_symm (w : rw_marked Q e o f M D P)
    (hy : CountBand Q e o h y) (pair : CountPartner Q e o p x y) :
    CountPartner Q e o p y x := by
  obtain ⟨a,xy,sign⟩ := pair
  exact ⟨a,aq_comm w xy (cd_axis w hy.1),sign⟩

theorem pairing_single (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hh : rc_count Q e o h) (double : IntrinsicSum Q h h d) (pred : IntrinsicSum Q d e p)
    (hx : CountBand Q e o h x) (hy : CountBand Q e o h y) (hz : CountBand Q e o h z)
    (same : SameRow Q x x') (left : CountPartner Q e o p x y)
    (right : CountPartner Q e o p x' z) : SameRow Q y z := by
  obtain ⟨a,xy,sa⟩ := left
  obtain ⟨b,xz',sb⟩ := right
  have xz := am_move w xz' (am_rev same) am_refl am_refl
  have small {t : X} (ht : CountBand Q e o h t) : Smaller Q e o t p :=
    pairing_below w pred (within_trans w ht.2.2 ⟨h,hh,double⟩)
  have px := fixed_small_nonmultiple w hp.1 hp.2.1 hx.1 (pairing_live w hx) (small hx)
  apply residue_small_eq w hp.1 hy.1 hz.1 (small hy) (small hz)
  rcases sa with ae|⟨u,ae,pu⟩
  · rcases sb with be|⟨v,be,pv⟩
    · exact count_inverse_unique w hp.1 hp.2.1
        (show CountInverse Q e o p x y from ⟨hy.1,a,xy,ae⟩) ⟨hz.1,b,xz,be⟩
    exact (pairing_mixed w hp double pred hx.1 px hy hz xy xz ae be pv).elim
  rcases sb with be|⟨v,be,pv⟩
  · exact (pairing_mixed w hp double pred hx.1 px hz hy xz xy be ae pu).elim
  rcases rc_distance w hy.1 hz.1 with ⟨t,ht,yt|zt⟩
  · exact pairing_negative_step w hp hx.1 px hy.1 ht yt xy xz ae be pu pv
  exact residue_symm (pairing_negative_step w hp hx.1 px hz.1 ht zt xz xy be ae pv pu)

/-- When p is one more than twice a doubled count, the lower half
    above the unit has a fixed partner. The positive sign is excluded
    there, so its square plus the unit is a multiple of p. -/
theorem count_root_one_mod_four (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hk : rc_count Q e o k)
    (kk : IntrinsicSum Q k k h) (double : IntrinsicSum Q h h d)
    (pred : IntrinsicSum Q d e p) : TurnRoot Q e o p := by
  have nk : ¬ SameRow Q k o := by
    intro ko
    have ho := am_trans (am_rev ((rc_add_zero w ko).mp kk)) ko
    have do' := am_trans (am_rev ((rc_add_zero w ho).mp double)) ho
    exact hp.2.2.1 (am_rev ((rc_add_zero w do').mp (an_swap w pred)))
  have hh := count_add w hk hk kk
  obtain ⟨x,y,hx,_,⟨a,xy,sign⟩,same⟩ := count_odd_fixed w hk nk kk (CountPartner Q e o p)
    (fun _ h => partner_total w hp hh double pred h)
    (fun _ _ _ hy => pairing_symm w hy)
    (fun _ _ _ _ hx _ hy hz => pairing_single w hp hh double pred hx hy hz)
  have xx := am_move w xy am_refl (am_rev same) am_refl
  obtain ⟨b,ae,pb⟩ := sign.resolve_left (fixed_root_exclusion w hp hh double pred
    hx.1 hx.2.1 hx.2.2 xx)
  exact ⟨x,a,b,hx.1,xx,ae,pb⟩

#print axioms pairing_below
#print axioms pairing_live
#print axioms pairing_sum_small
#print axioms pairing_mixed
#print axioms pairing_negative_step
#print axioms pairing_symm
#print axioms pairing_single
#print axioms count_root_one_mod_four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
