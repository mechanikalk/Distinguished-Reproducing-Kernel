import AbcSingleStrip
import AbcSmallPrime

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

/-- Keep a divisor t made from the primes no larger than d. It
    divides a common multiple m chosen before the product was given. -/
theorem abc_charge_small (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (hm : rc_count Q e o m)
    (cover : ∀ p, CountPrime Q e o p → Within Q e o p d → CountDvd Q e o p m)
    (len : CountLength Q e o r j) (one : AbcCap Q e o r e) :
    ∃ t x y z, rc_count Q e o t ∧ CountDvd Q e o t r ∧ CountDvd Q e o t m ∧
      rpow_at Q e o t d x ∧ am_mul Q e o r x y ∧ rpow_at Q e o d j z ∧ Within Q e o z y := by
  refine tally_induct w len (fun a i => AbcCap Q e o a e →
    ∃ t x y z, rc_count Q e o t ∧ CountDvd Q e o t a ∧ CountDvd Q e o t m ∧
      rpow_at Q e o t d x ∧ am_mul Q e o a x y ∧ rpow_at Q e o d i z ∧ Within Q e o z y)
      ?_ ?_ one
  · intro a i ae io _
    have ed : rpow_at Q e o e d e :=
      hd (fun l => rpow_at Q e o e l e)
        (fun _ lo => rpow_null am_unit lo am_refl)
        (fun _ _ prev step => rpow_succ prev step am_one_left)
    have ha := count_move w (count_one w) (am_rev ae)
    exact ⟨e,e,e,e,count_one w,⟨a,ha,am_one_left⟩,⟨m,hm,am_one_left⟩,ed,
      am_move w am_one_left (am_rev ae) am_refl am_refl,
      rpow_null (cd_axis w hd) io am_refl,abc_within_self w e⟩
  intro p a b i u l hp ue prev ih pa iu cap
  obtain ⟨ha,na⟩ := tally_input w prev
  obtain ⟨old,fresh⟩ := abc_single_strip w hp ha na pa cap
  obtain ⟨t,x,y,z,ht,ta,tm,tx,ax,dz,zy⟩ := ih old
  have il := (ag_rows w am_refl ue am_refl).mp iu
  have hx := abc_power_count w ht tx
  have hy := count_mul w ha hx ax
  obtain ⟨Z,_,dZ⟩ := cd_mul w hd (abc_power_count w hd dz)
  have dl := rpow_succ dz il dZ
  rcases abc_order w hd hp.1 with dp|pd
  · obtain ⟨Y,_,py⟩ := cd_mul w hp.1 hy
    have ab : CountDvd Q e o a b := ⟨p,hp.1,aq_comm w pa (cd_axis w ha)⟩
    exact ⟨t,x,Y,Z,ht,cd_trans w ta ab,tm,tx,am_compose w pa ax py,dl,
      abc_mul_mono w hd hy dp zy dZ py⟩
  obtain ⟨g,hg,_,pg⟩ := pd
  obtain ⟨T,hT,pt⟩ := cd_mul w hp.1 ht
  have Tm := abc_small_join w hp ht (fun hit => fresh (cd_trans w hit ta))
    tm (cover p hp ⟨g,hg,pg⟩) pt
  obtain ⟨s,hs,ts⟩ := ta
  have Tb : CountDvd Q e o T b := ⟨s,hs,am_compose w pt ts pa⟩
  obtain ⟨v,pv,hv,nv,_⟩ := abc_power w hp.1 hp.2.1 hd
  obtain ⟨A,_,pA⟩ := cd_mul w hp.1 hv
  obtain ⟨X',hX,vx⟩ := cd_mul w hv hx
  obtain ⟨Y,_,bX⟩ := cd_mul w (count_mul w hp.1 ha pa) hX
  have Yeq := aq_quad w pa vx pA ax bX
  have vA := divisor_within w hv (aq_live w pA hp.2.1 nv)
    (show CountDvd Q e o v A from ⟨p,hp.1,aq_comm w pA (cd_axis w hv)⟩)
  have dA := within_trans w (abc_prime_power_high w hp hd pv) vA
  exact ⟨T,X',Y,Z,hT,Tb,Tm,(rpow_product w pt pv tx).mpr vx,bX,dl,
    abc_mul_mono w hd hy dA zy dZ Yeq⟩

/-- One multiplier for all radicals and all lengths. The bound counts
    one factor of d for each distinct prime image of the input. -/
theorem abc_distinct_bound (w : rw_marked Q e o f M D P) (hd : rc_count Q e o d) :
    ∃ M', rc_count Q e o M' ∧ (¬ SameRow Q M' o) ∧
      ∀ n r j z y, rc_count Q e o n → (¬ SameRow Q n o) →
        AbcRadical Q e o n r → CountLength Q e o r j →
        rpow_at Q e o d j z → am_mul Q e o M' r y → Within Q e o z y := by
  obtain ⟨m,hm,nm,all⟩ := count_common_multiple w hd
  obtain ⟨B,mb,hB,nB,_⟩ := abc_power w hm nm hd
  refine ⟨B,hB,nB,?_⟩
  intro n r j z y hn nn rad len dz br
  obtain ⟨t,x,Y,Z,ht,_,tm,tx,rx,dZ,ZY⟩ := abc_charge_small w hd hm
    (fun p hp => all p hp.1 hp.2.1) len (abc_radical_single w hn nn rad)
  have xB := divisor_within w (abc_power_count w ht tx) nB (abc_dvd_power w tm tx mb)
  have Yy := abc_mul_mono w rad.1 hB (abc_within_self w r) xB rx (aq_comm w br (cd_axis w rad.1))
  obtain ⟨g,hg,Zg⟩ := within_trans w ZY Yy
  exact ⟨g,hg,(ag_rows w (rpow_unique w dZ dz) am_refl am_refl).mp Zg⟩

#print axioms abc_charge_small
#print axioms abc_distinct_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
