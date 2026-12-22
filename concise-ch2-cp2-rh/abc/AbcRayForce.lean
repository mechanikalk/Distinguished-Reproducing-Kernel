import AbcRayIndex
import AbcRayInput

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

variable {E V K J : X}

/-- V = 4 · 2^t and the comparison index is at least KV−1. -/
def AbcRayScale (Q : X → X → Prop) (e o d K V j : X) : Prop :=
  ∃ t p q i H, rpow_at Q e o d t p ∧ am_mul Q e o d p q ∧ am_mul Q e o d q V ∧
    IntrinsicSum Q j e i ∧ am_mul Q e o K V H ∧ Within Q e o H i

/-- The degree P = 2^(6E+1) is fixed before the index k.
    Every power of two V from four on works. Even when V varies,
    only primes congruent to one modulo V are needed in the divisor. -/
def AbcRayForce (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ d E, IntrinsicSum Q e e d → rc_count Q e o E →
    ∃ F L I T P', IntrinsicSum Q E E F ∧ IntrinsicSum Q F F L ∧
      IntrinsicSum Q F L I ∧ IntrinsicSum Q I e T ∧ rpow_at Q e o d T P' ∧
      ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
        ∃ l K, IntrinsicSum Q k e l ∧ am_mul Q e o P' l K ∧
          rc_count Q e o K ∧ (¬ SameRow Q K o) ∧
          ∀ V j, rc_count Q e o j → AbcRayScale Q e o d K V j →
            ∀ c, AbcEarlyHeight Q e o k c → AbcRayLarge Q e o E V j c

/-- Before taking the gcd with the least input, keep the whole
    product and its actual index. It can be tested again after
    further inner squarings. -/
theorem abc_ray_product (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hE : rc_count Q e o E) :
    ∃ L I T P', IntrinsicSum Q E E L ∧
      IntrinsicSum Q E L I ∧ IntrinsicSum Q I e T ∧ rpow_at Q e o d T P' ∧
      ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
        ∃ l K, IntrinsicSum Q k e l ∧ am_mul Q e o P' l K ∧
          rc_count Q e o K ∧ (¬ SameRow Q K o) ∧
          ∀ V j, rc_count Q e o j → AbcRayScale Q e o d K V j →
            ∀ c, AbcEarlyHeight Q e o k c → ∃ J u Y H B,
              rc_count Q e o J ∧ (¬ SameRow Q J o) ∧ Within Q e o J j ∧
              rc_count Q e o Y ∧ Within Q e o c Y ∧ rpow_at Q e o Y E H ∧
              rc_count Q e o B ∧ (¬ SameRow Q B o) ∧ Smaller Q e o H B ∧
              (∀ a, rc_count Q e o a → CountDvd Q e o a B → CongruentCount Q e o V a e) ∧
              AbcFirstProduct Q e o d J u Y B := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨P',hP,nP,⟨L,I,T,FF,FL,IT,PT⟩,cube⟩ := abc_first_cube_source w two hE
  refine ⟨L,I,T,P',FF,FL,IT,PT,?_⟩
  intro k hk _
  obtain ⟨l,kl⟩ := plus k e
  have hl := rc_succ hk kl
  obtain ⟨K,hK,pl⟩ := cd_mul w hP hl
  refine ⟨l,K,kl,pl,hK,aq_live w pl nP (roc_live w hk kl),?_⟩
  rintro V j _ ⟨t,p,q,i,H,dt,dp,dq,ji,KV,Hi⟩
  obtain ⟨Q',W,m,n,dp',dQ,hm,nm,mn,Wl,send⟩ := abc_ray_index w two hk kl dt
  have qQ := am_congr w dp dp' am_refl am_refl
  have du := am_move w dq am_refl qQ am_refl
  have WV := am_congr w dQ du am_refl am_refl
  have Vl := am_move w Wl WV am_refl am_refl
  obtain ⟨J,hJ,nJ,degree,out⟩ := cube m hm nm
  obtain ⟨R,JR,pn⟩ := degree n mn
  have KR := am_compose w pl (aq_comm w Vl (cd_axis w hl)) pn
  have Ri := within_trans w (show Within Q e o R H from
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_congr w KR KV am_refl am_refl)⟩) Hi
  have Jj := abc_first_narrow_cancel w (an_swap w JR) (an_swap w ji) Ri
  intro c pick
  obtain ⟨a,b,C,first,cC,axes⟩ := send c pick
  obtain ⟨u,_,Y,M',B,_,_,_,_,YF,hY,CY,hB,nB,MB,source,force⟩ := out a b C first
  obtain ⟨s,ts⟩ := plus t e
  have all := abc_ray_divisors w two (rpow_succ dt ts dp') du axes source nB
  exact ⟨J,u,Y,M',B,hJ,nJ,Jj,hY,within_trans w cC CY,YF,hB,nB,MB,all,force⟩

theorem abc_ray_force (w : rw_marked Q e o f M D P) : AbcRayForce Q e o := by
  intro d E two hE
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨F,EE⟩ := plus E E
  obtain ⟨L,I,T,P',FF,FL,IT,PT,out⟩ := abc_ray_product w two (count_add w hE hE EE)
  refine ⟨F,L,I,T,P',EE,FF,FL,IT,PT,?_⟩
  intro k hk nk
  obtain ⟨l,K,kl,pl,hK,nK,send⟩ := out k hk nk
  refine ⟨l,K,kl,pl,hK,nK,?_⟩
  intro V j hj scale c pick
  obtain ⟨J,u,Y,H,B,hJ,_,Jj,hY,cY,YF,hB,nB,MB,all,force⟩ := send V j hj scale c pick
  exact abc_ray_input w hE EE hj hY cY YF hB nB MB all
    (fun X' hX cover => abc_first_product_band w hJ force X' hX (fun h hh uh hY' sel =>
      cover h hh uh hY' (abc_quiet_lower w hj Jj sel)))

#print axioms AbcRayScale
#print axioms AbcRayForce
#print axioms abc_ray_product
#print axioms abc_ray_force
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
