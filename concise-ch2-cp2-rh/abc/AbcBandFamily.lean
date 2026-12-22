import AbcBandMultiple
import AbcBandRange
import AbcBandRangeBound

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

variable {L : X}

/-- At this height the larger prime alone falls short. The two
    primes detected by the mixed reading suffice for every sum. -/
def AbcBandCase (Q : X → X → Prop) (e o k L d : X) : Prop :=
  ∃ p j y c r m, CountPrime Q e o p ∧ rc_count Q e o m ∧ IntrinsicSum Q m e p ∧
    Within Q e o d m ∧ Smaller Q e o L j ∧ rpow_at Q e o d j y ∧
    am_mul Q e o y p c ∧ am_mul Q e o d p r ∧ CountMultiplicity Q e o d c j ∧
    AbcRadical Q e o c r ∧
    (∃ l x u v, IntrinsicSum Q k e l ∧ rpow_at Q e o c k x ∧ rpow_at Q e o p l u ∧
      rpow_at Q e o r l v ∧ Smaller Q e o u x ∧ Within Q e o x v) ∧
    (∀ B t z, AbcFoldPrefix Q e o m B → AbcWindow Q e o c t → rpow_at Q e o B t z →
      (¬ CountDvd Q e o c z) ∧ (¬ CongruentCount Q e o c z e)) ∧
    (∃ b n s, AbcPoint Q e o e b c n s) ∧
    ∀ a b n s, AbcPoint Q e o a b c n s → AbcEstimate Q e o c s k e

theorem abc_band_family (w : rw_marked Q e o f M D P)
    (hd : CountPrime Q e o d) (hk : rc_count Q e o k)
    (nk : ¬ SameRow Q k o) (hL : rc_count Q e o L) : AbcBandCase Q e o k L d := by
  obtain ⟨p,i,j,x,y,hp,lt,hi,ij,Lj,di,dj,u,v,xk,yk,up,pv⟩ := abc_band_range w hd hk nk hL
  obtain ⟨m,hm,mp⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have dm := abc_radix_previous w mp lt
  have before : Smaller Q e o m p := ⟨e,count_one w,am_one_live w,mp⟩
  have hy := abc_power_count w hd.1 dj
  obtain ⟨c,hc,yp⟩ := cd_mul w hy hp.1
  obtain ⟨r,hr,dp⟩ := cd_mul w hd.1 hp.1
  have nr := aq_live w dp hd.2.1 hp.2.1
  have nc := aq_live w yp (abc_power_live w hd.1 hd.2.1 dj) hp.2.1
  obtain ⟨mult,rad,dc,pc⟩ := abc_band_multiple w hd hp dm before (roc_live w hi ij) dj yp dp
  obtain ⟨est,fail⟩ := abc_band_range_bound w hd hp di dj ij xk yk up pv yp dp
  have ec := (abc_order w hc (count_one w)).resolve_left fun ce =>
    read_no_back w (abc_occurrence_growth w hp (rpow_one w (cd_axis w hp.1)))
      (within_trans w (divisor_within w hp.1 nc pc) ce)
  refine ⟨p,j,y,c,r,m,hp,hm,mp,dm,Lj,dj,yp,dp,mult,rad,?_,?_,abc_band_unit w ec,?_⟩
  · obtain ⟨l,kl⟩ := (an_group w).reversible.toProbeSum.total k e
    obtain ⟨A,ck,_⟩ := abc_power w hc nc hk
    obtain ⟨B,pl,_⟩ := abc_power w hp.1 hp.2.1 (rc_succ hk kl)
    obtain ⟨C,rl,_⟩ := abc_power w hr nr (rc_succ hk kl)
    exact ⟨l,A,B,C,kl,ck,pl,rl,fail l A B kl ck pl,est A C C ⟨ck,⟨l,kl,rl⟩,am_one_left⟩⟩
  · intro B t z pre clock bz
    exact (abc_band_split w hc nc hm pre clock (abc_within_self w c) bz).mpr
      ⟨p,d,hp,hd,pc,dc,dm,before⟩
  intro a b n s point
  obtain ⟨_,_,_,_,hs,ns,_⟩ := abc_positive w point
  obtain ⟨ha,hb,_,_,_,_,⟨t,ab,tc⟩,big⟩ := point
  have cn : CountDvd Q e o c n := ⟨t,count_mul w ha hb ab,aq_comm w tc (cd_axis w hc)⟩
  exact abc_raise_radical w hr hs (count_one w)
    (divisor_within w hr ns (abc_divisor_radical w cn rad big)) est

#print axioms AbcBandCase
#print axioms abc_band_family
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
