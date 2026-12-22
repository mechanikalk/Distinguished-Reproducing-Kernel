import AbcTriTest

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d h k s K : X}

/-- One full return at each positive index must meet every selected
    height obtained by the Gaussian lift of an original sum. -/
def AbcTriCommon (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ n, AbcFullReturn Q e o n ∧ ∀ K, AbcTriPick Q e o k K → CountDvd Q e o K n

/-- The output sum retains the same height and the same radical. -/
theorem abc_tri_output (ht : AbcTriHeight Q e o K s) :
    ∃ i j m, AbcPoint Q e o i j K m s := by
  obtain ⟨_,_,_,_,_,_,i,j,m,_,_,_,lift⟩ := ht
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,point,_⟩ := lift
  exact ⟨i,j,m,point⟩

/-- Compare both powers for this lift and this radical. Failure
    even with a positive multiplier supplies the strict unit test. -/
theorem abc_tri_choice (w : rw_marked Q e o f M D P)
    (ht : AbcTriHeight Q e o K s) (hk : rc_count Q e o k)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) :
    AbcEstimate Q e o K s k d ∨ AbcTriPick Q e o k K := by
  obtain ⟨i,j,m,point⟩ := abc_tri_output ht
  obtain ⟨x,y,z,⟨Kk,⟨l,kl,sl⟩,dy⟩,hx,hy,hz,_,_,nz,unique⟩ :=
    abc_reading_exists w point hk hd nd
  rcases abc_order w hx hz with ⟨g,hg,xg⟩|zx
  · refine .inl ?_
    intro u v t read
    obtain ⟨xu,_,zt⟩ := unique u v t read
    exact ⟨g,hg,(ag_rows w xu am_refl zt).mp xg⟩
  have yz := divisor_within w hy nz ⟨d,hd,aq_comm w dy (cd_axis w hy)⟩
  exact .inr ⟨s,l,x,y,ht,kl,Kk,sl,abc_smooth_above w hy hx yz zx⟩

/-- A return n chosen at T = 4p+3 gives the coefficient n^T · 2^(p+1)
    before either summand at p is given. The descent uses only the
    lift of that very sum, with the odd summand placed second. -/
theorem abc_tri_common (w : rw_marked Q e o f M D P) :
    AbcUniform Q e o ↔ AbcTriCommon Q e o := by
  constructor
  · intro uniform k hk nk
    obtain ⟨n,ret,all⟩ := abc_return_selected w uniform k hk nk
    refine ⟨n,ret,?_⟩
    rintro K ⟨s,l,x,y,ht,kl,Kk,sl,yx⟩
    obtain ⟨_,_,_,_,root⟩ := abc_tri_data w ht
    obtain ⟨v,out,Kv⟩ := (abc_return_root w).mp root
    obtain ⟨i,j,m,point⟩ := abc_tri_output ht
    exact all K v ((abc_common_height w).mpr ⟨i,j,m,s,l,x,y,point,kl,Kk,sl,yx⟩) out Kv
  intro test p hp _
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨L,pl⟩ := plus p e
  obtain ⟨J,lp⟩ := plus L p
  obtain ⟨U,ju⟩ := plus J e
  obtain ⟨T,uj⟩ := plus U J
  have hL := rc_succ hp pl
  have hJ := count_add w hL hp lp
  have hU := rc_succ hJ ju
  have hT := count_add w hU hJ uj
  obtain ⟨N,ret,all⟩ := test T hT (abc_add_live w hU hJ (roc_live w hJ ju) uj)
  obtain ⟨hN,nN⟩ := abc_return_positive w ret
  obtain ⟨H,NT,hH,nH,_⟩ := abc_power w hN nN hT
  obtain ⟨d,two⟩ := plus e e
  obtain ⟨A,dl,hA,nA,_⟩ := abc_power w (rc_succ (count_one w) two) (roc_live w (count_one w) two) hL
  obtain ⟨B,hB,HA⟩ := cd_mul w hH hA
  have back : ∀ a b c n r, AbcPoint Q e o a b c n r → (¬ CountDvd Q e o d b) →
      AbcEstimate Q e o c r p B := by
    intro a b c n r point odd
    obtain ⟨i,j,K,m,s,lift⟩ := abc_right_lift w point two odd
    have ht : AbcTriHeight Q e o K s := ⟨a,b,c,n,r,d,i,j,m,point,two,odd,lift⟩
    refine abc_leg_descent w point two odd lift pl lp ju uj hH nH dl HA ?_
    rcases abc_tri_choice w ht hT hH nH with bound|pick
    · exact bound
    obtain ⟨hK,_,hs,ns,_⟩ := abc_tri_data w ht
    have KN := divisor_within w hK nN (all K pick)
    rintro x y z ⟨KT,⟨l,_,sl⟩,Hy⟩
    have nz := aq_live w Hy nH (abc_power_live w hs ns sl)
    exact within_trans w (abc_power_mono w hK hN KN KT NT)
      (divisor_within w hH nz ⟨y,abc_power_count w hs sl,Hy⟩)
  refine ⟨B,hB,aq_live w HA nH nA,?_⟩
  intro a b c n r x y z point read
  rcases abc_one_odd w point two with odd|odd
  · exact back a b c n r point odd x y z read
  exact back b a c n r (abc_point_swap w point) odd x y z read

/-- Allowing the index to vary yields actual selected lifts beyond
    any given height. The original sum has the odd unit second. -/
theorem abc_tri_escape (w : rw_marked Q e o f M D P) (hh : rc_count Q e o h) :
    ∃ k K, rc_count Q e o k ∧ (¬ SameRow Q k o) ∧ Smaller Q e o h K ∧ AbcTriPick Q e o k K := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,two⟩ := plus e e
  have pd := abc_leg_two_prime w two
  obtain ⟨f',hf,four⟩ := cd_mul w pd.1 pd.1
  obtain ⟨s,hs'⟩ := plus h f'
  have hs := count_add w hh hf hs'
  obtain ⟨b,a,n,r,t,base,sr,ta⟩ := abc_linear_fails w hs
  obtain ⟨ha,na,_,_,hr,nr,_⟩ := abc_positive w base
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
  have tri : AbcTriHeight Q e o c R := ⟨b,e,a,n,r,d,i,l',m,point,two,odd,lift⟩
  have fail : ¬ AbcEstimate Q e o c R k e :=
    fun bound => miss (abc_leg_descent w point two odd lift pl lj ju uk
      (count_one w) (am_one_live w) dl am_one_left bound)
  have pick := (abc_tri_choice w tri hk (count_one w) (am_one_live w)).resolve_left fail
  obtain ⟨_,_,_,z,v,_,_,_,_,_,_,_,_,_,_,_,bb,aa,add,legs,_⟩ := lift
  obtain ⟨_,_,hz,_,_,zz⟩ := legs
  have az := within_trans w (count_square_bound w ha aa)
    (show Within Q e o _ z from ⟨v,count_mul w point.1 point.1 bb,an_swap w add⟩)
  have ac := within_trans w az (count_square_bound w hz zz)
  have high := (abc_order w (count_mul w hz hz zz) hh).resolve_left
    (fun ch => read_no_back w low (within_trans w ac ch))
  exact ⟨k,c,hk,abc_add_live w hu hj (roc_live w hj ju) uk,high,pick⟩

#print axioms AbcTriCommon
#print axioms abc_tri_output
#print axioms abc_tri_choice
#print axioms abc_tri_common
#print axioms abc_tri_escape
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
