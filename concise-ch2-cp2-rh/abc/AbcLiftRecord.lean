import AbcLiftGain
import AbcLiftTally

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

variable {A B R V : X}

/-- All readings at one powered pair. The last two conclusions use
    the size of the original sum and the degree only where needed. -/
def AbcLiftRecord (Q : X → X → Prop) (e o h l c r d s q u g : X) : Prop :=
  (∀ p, CountPrime Q e o p →
    (CountDvd Q e o p u ↔ CountDvd Q e o p q ∧ ¬ CountDvd Q e o p c) ∧
    (CountDvd Q e o p u → CountMultiplicity Q e o p u e) ∧
    (CountPrime Q e o d → CountDvd Q e o p u →
      ∃ j, rc_count Q e o j ∧ IntrinsicSum Q j e p ∧ CountDvd Q e o d j)) ∧
  (∃ E, AbcLiftExcess Q e o g d E ∧ (¬ SameRow Q E o) ∧
    (∀ U, AbcLiftExcess Q e o g d U → SameRow Q E U) ∧
    (∃ G F, CountGCD Q e o g d G ∧ am_mul Q e o G E g ∧ am_mul Q e o G F d ∧
      CountCoprime Q e o E F) ∧
    ∀ p, CountPrime Q e o p →
      ∃ I J K L, CountMultiplicity Q e o p E I ∧ CountMultiplicity Q e o p d J ∧
      CountMultiplicity Q e o p q K ∧ IntrinsicSum Q J e L ∧
      (CountDvd Q e o p c → SameRow Q J K) ∧
      ((SameRow Q I o ∧ Within Q e o K L) ∨
        ((¬ SameRow Q I o) ∧ (¬ CountDvd Q e o p c) ∧ CountDvd Q e o p u ∧
          IntrinsicSum Q L I K))) ∧
  (Smaller Q e o l c → ∃ J K L H, CountLength Q e o d J ∧ rpow_at Q e o h J K ∧
    am_mul Q e o K d L ∧ am_mul Q e o L r H ∧ Within Q e o H s) ∧
  (Smaller Q e o l c → (¬ SameRow Q d e) →
    ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p u ∧ CountDvd Q e o p q ∧ ¬ CountDvd Q e o p c)

theorem abc_lift_record (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e h) (three : IntrinsicSum Q h e l)
    (point : AbcPoint Q e o a b c n r)
    (hi : rc_count Q e o i) (ii : IntrinsicSum Q i i t) (td : IntrinsicSum Q t e d)
    (data : AbcRaisedData Q e o a b c r t d x y z m s q R u g A B v V) :
    AbcLiftRecord Q e o h l c r d s q u g := by
  have keep := data
  obtain ⟨ad,bd,out,hq,nq,cq,_,_,_,hg,ug,_⟩ := keep
  have hd := rpow_count ad
  have nd := roc_live w (count_add w hi hi ii) td
  have odd := (abc_lift_parity w two hd).mpr ⟨i,t,hi,ii,td⟩
  have ng := fun go => nq ((am_zero w ug).mpr (.inr go))
  obtain ⟨hc,_,_,_,hr,_⟩ := abc_positive w point
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨fresh,once⟩ := abc_lift_new w point data hp
    refine ⟨fresh,once,?_⟩
    intro pd pu
    obtain ⟨pq,pc⟩ := fresh.mp pu
    obtain ⟨j,hj,jp⟩ := (rc_cases hp.1).resolve_left hp.2.1
    have pz := cd_trans w pq ⟨c,hc,aq_comm w cq (cd_axis w hq)⟩
    exact ⟨j,hj,jp,abc_lift_order w point hi ii td pd ad bd out.2.2.2.2.2.1 hp pz pc hj jp⟩
  · obtain ⟨E,ex,nE,uniq,G,F,gcd,_,_,GE,GF,cop⟩ := abc_lift_excess w hg ng hd
    exact ⟨E,ex,nE,uniq,⟨G,F,gcd,GE,GF,cop⟩,fun _ => abc_lift_tally w point two hi ii td data ex⟩
  · intro big
    obtain ⟨J,len⟩ := tally_exists w (length_weight w) hd nd
    have prime := abc_leg_two_prime w two
    obtain ⟨K,hK,hK',_⟩ := abc_power w prime.1 prime.2.1 (tally_output w (length_weight w) len)
    obtain ⟨L,hL,Kd⟩ := cd_mul w hK' hd
    obtain ⟨H,_,Lr⟩ := cd_mul w hL hr
    exact ⟨J,K,L,H,len,hK,Kd,Lr,abc_lift_chain w two three
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => abc_lift_double w two three)
      point big hd nd odd ad bd out len hK Kd Lr⟩
  intro big ne
  have ni : ¬ SameRow Q i o := by
    intro io
    have to' := am_trans (am_rev ((rc_add_zero w io).mp ii)) io
    exact ne (am_rev ((rc_add_zero w to').mp (an_swap w td)))
  exact abc_lift_gain w point two three big hi ni ii td data

#print axioms AbcLiftRecord
#print axioms abc_lift_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
