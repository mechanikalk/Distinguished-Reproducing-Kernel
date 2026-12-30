import BDBound
import BDPrimes
import BDNorm
import BDCenter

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


variable {g h A B C' D' E F G H J R S T U V W Y Z : X}

variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- Direct readings at shifts one and two for every prime.
    Above eight the second reading excludes even a single pair
    of conjugates with the measured sum and product. -/
def BDRange (Q : X → X → Prop) (e o i n q k z : X) : Prop :=
  (∀ b, rc_count Q e o b → ∃ p N, PrimeEquation Q e o i p ∧ NormAt Q e o p N ∧
     CountPrime Q e o N ∧ Smaller Q e o b N ∧ Smaller Q e o k N) ∧
  ∀ p N, PrimeEquation Q e o i p → NormAt Q e o p N →
    (∃ C, HVSequence Q e o i p C) ∧
    ∀ C, HVSequence Q e o i p C →
      (∀ s b, Aligned Q e s → (BIShift Q e o C s e b ↔ IntrinsicSum Q s b o)) ∧
      ∃ c b m,
      HVAt Q C z z c e ∧ BIShift Q e o C z e b ∧ BIShift Q e o C z n m ∧
      SameRow Q b q ∧ IntrinsicSum Q N m k ∧
      (Smaller Q e o k N →
        ¬ ro_real_square Q e o m ∧
        ¬ ∃ x y, am_star Q e o x y ∧ IntrinsicSum Q x y c ∧ am_mul Q e o x y N)

theorem bd_above (w : rw_marked Q e o f M D P)
    (count : rc_count Q e o k) (hi : Turn Q e o i) (hb : rc_count Q e o b) :
    ∃ p N, PrimeEquation Q e o i p ∧ NormAt Q e o p N ∧
      CountPrime Q e o N ∧ Smaller Q e o b N ∧ Smaller Q e o k N := by
  have grp := an_group w
  obtain ⟨s,bk⟩ := grp.reversible.toProbeSum.total b k
  obtain ⟨p,N,hp,pn,prime,d,hd,nd,sd⟩ := bd_primes w hi (count_add w hb count bk)
  have step : ∀ x y, rc_count Q e o y → IntrinsicSum Q x y s → Smaller Q e o x N := by
    intro x y hy xy
    obtain ⟨r,yd⟩ := grp.reversible.toProbeSum.total y d
    refine ⟨r,count_add w hy hd yd,?_,az_rotate w xy yd sd⟩
    intro ro
    exact nd (ro_proper w (roc_nonnegative w hy) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl ro).mp yd)).2
  exact ⟨p,N,hp,pn,prime,step b k count bk,step k b hb (an_swap w bk)⟩

theorem bd_range (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (jj : IntrinsicSum Q j j k)
    (qz : IntrinsicSum Q q z o) :
    BDRange Q e o i n q k z := by
  have grp := an_group w
  have hn := rc_succ (count_one w) two
  have hj := count_add w hn hn ((ri_double w two).mp nn)
  refine ⟨fun _ hb => bd_above w (count_add w hj hj jj) hi hb,?_⟩
  intro p N hp pn
  have rn := ad_axis w nn
  have rz := az_diff_axis w (an_sum_axis w am_unit rn en) (am_null w) qz
  obtain ⟨U,eN⟩ := grp.reversible.toProbeSum.total e N
  obtain ⟨c,add⟩ := grp.reversible.toProbeSum.total U z
  have exists' : HVSequence Q e o i p (HVNext Q e o (HVId e o) N) :=
    fun _ start step => step e (HVId e o) p p N start hp
      (am_one_right w (gaussian_axis w hp.1)) pn
  refine ⟨⟨_,exists'⟩,?_⟩
  intro C seq
  refine ⟨fun _ _ rs => bd_center w hi hp pn seq rs,?_⟩
  have val := bsd_prime_trial w hi hp pn eN rz add seq
  obtain ⟨b,read⟩ := bi_shift_total w hi seq rz am_unit
  obtain ⟨m,other⟩ := bi_shift_total w hi seq rz rn
  obtain ⟨bq,Nm⟩ := bd_bound w hi hp pn seq two en nn jj qz read other
  refine ⟨c,b,m,val,read,other,bq,Nm,?_⟩
  rintro ⟨d,hd,nd,kd⟩
  have neg : ¬ ro_real_square Q e o m := by
    intro pos
    have dm := az_difference w Nm ((grp.reversible.toProbeSum.zero (ra_origin w) k).2) kd
    exact nd (ro_proper w (roc_nonnegative w hd) pos (an_swap w dm)).1
  refine ⟨neg,?_⟩
  rintro ⟨x,y,star,sum,prod⟩
  exact neg (bd_norm w hi seq pn val other
    (ap_star_add w am_star_one am_star_one two two) star sum prod)

#print axioms BDRange
#print axioms bd_above
#print axioms bd_range
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
