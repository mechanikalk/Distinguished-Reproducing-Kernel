import AbcReturnSquare

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- If c exceeds four radicals, at p = 2r the comparison still
    fails after paying the cost of the Gaussian square. Indeed
    (2r)^(p+1) is at most (4r)^p since p is at most 2^p. -/
theorem abc_return_cost (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (dr : am_mul Q e o d r p) (dp : am_mul Q e o d p t)
    (tc : Smaller Q e o t c) (pl : IntrinsicSum Q p e l)
    (dl : rpow_at Q e o d l g) : ¬ AbcEstimate Q e o c r p g := by
  have pd := abc_leg_two_prime w two
  have hp := count_mul w pd.1 hr dr
  have np := aq_live w dr pd.2.1 nr
  have ht := count_mul w pd.1 hp dp
  have nt := aq_live w dp pd.2.1 np
  obtain ⟨u,du,hu,_⟩ := abc_power w pd.1 pd.2.1 hp
  obtain ⟨v,pv,hv,_⟩ := abc_power w hp np hp
  obtain ⟨x,cx,_,_⟩ := abc_power w hc nc hp
  obtain ⟨y,ry,_,_⟩ := abc_power w hr nr (rc_succ hp pl)
  obtain ⟨z,_,pz⟩ := cd_mul w hp hv
  obtain ⟨b,_,ub⟩ := cd_mul w hu hv
  have small := abc_power_strict w ht nt hc nc tc np ((rpow_product w dp du pv).mpr ub) cx
  have zb := abc_mul_mono w hp hv (abc_prime_power_high w pd hp du) (abc_within_self w v) pz ub
  have gy := (rpow_product w dr dl ry).mp (rpow_succ pv pl pz)
  exact fun bound => read_no_back w small (within_trans w (bound x y z ⟨cx,⟨l,pl,ry⟩,gy⟩) zb)

/-- The restriction to actual returns still leaves selected squares
    with roots above any given row. The index can grow with that row. -/
theorem abc_return_escape (w : rw_marked Q e o f M D P) (hh : rc_count Q e o h) :
    ∃ k z c, rc_count Q e o k ∧ (¬ SameRow Q k o) ∧ rc_count Q e o z ∧
      Smaller Q e o h z ∧ am_mul Q e o z z c ∧ AbcEarlyHeight Q e o k c ∧ TurnRoot Q e o c := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,two⟩ := plus e e
  have pd := abc_leg_two_prime w two
  obtain ⟨f',hf,four⟩ := cd_mul w pd.1 pd.1
  obtain ⟨s,hs'⟩ := plus h f'
  have hs := count_add w hh hf hs'
  obtain ⟨b,a,n,r,t,base,sr,ta⟩ := abc_linear_fails w hs
  obtain ⟨ha,na,_,_,hr,nr,_⟩ := abc_positive w base
  have ht := count_mul w hs hr sr
  have nt := aq_live w sr (abc_add_live w hf hh (aq_live w four pd.2.1 pd.2.1) (an_swap w hs')) nr
  have st := divisor_within w hs nt ⟨r,hr,sr⟩
  have low := abc_smooth_above w hh ha (within_trans w (show Within Q e o h s from ⟨f',hf,hs'⟩) st) ta
  obtain ⟨p,hp,dr⟩ := cd_mul w pd.1 hr
  obtain ⟨q,hq,dp⟩ := cd_mul w pd.1 hp
  have fr := am_compose w four dr dp
  have qt := abc_mul_mono w hf hr (show Within Q e o f' s from ⟨h,hh,an_swap w hs'⟩)
    (abc_within_self w r) fr sr
  obtain ⟨l,pl⟩ := plus p e
  obtain ⟨j,lj⟩ := plus l p
  obtain ⟨u,ju⟩ := plus j e
  obtain ⟨k,uk⟩ := plus u j
  have hl := rc_succ hp pl
  have hj := count_add w hl hp lj
  have hu := rc_succ hj ju
  have hk := count_add w hu hj uk
  obtain ⟨g,dl,_⟩ := abc_power w pd.1 pd.2.1 hl
  have miss := abc_return_cost w two hr nr ha na dr dp (abc_smooth_above w hq ha qt ta) pl dl
  have odd : ¬ CountDvd Q e o d e := by
    rintro ⟨v,hv,dv⟩
    exact pd.2.2.1 (factor_one w pd.1 hv dv).1
  have point := abc_point_swap w base
  obtain ⟨i,l',c,m,R,lift⟩ := abc_right_lift w point two odd
  have fail : ¬ AbcEstimate Q e o c R k e :=
    fun bound => miss (abc_leg_descent w point two odd lift pl lj ju uk
      (count_one w) (am_one_live w) dl am_one_left bound)
  obtain ⟨_,_,_,z,v,_,_,_,_,_,_,_,_,_,_,_,bb,aa,add,legs,out,_⟩ := lift
  have root := abc_norm_root w out legs
  obtain ⟨_,_,hz,_,_,zz⟩ := legs
  have az := within_trans w (count_square_bound w ha aa)
    (show Within Q e o _ z from ⟨v,count_mul w point.1 point.1 bb,an_swap w add⟩)
  have high := (abc_order w hz hh).resolve_left (fun zh => read_no_back w low (within_trans w az zh))
  have pick := abc_first_pick w hk (show AbcFirstPoint Q e o e k i l' c from
    ⟨⟨i,out.1,am_one_left⟩,m,R,out,fail⟩)
  exact ⟨k,z,c,hk,abc_add_live w hu hj (roc_live w hj ju) uk,hz,high,zz,pick,root⟩

#print axioms abc_return_cost
#print axioms abc_return_escape
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
