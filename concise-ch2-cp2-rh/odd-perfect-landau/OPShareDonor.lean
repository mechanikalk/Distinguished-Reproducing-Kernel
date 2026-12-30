import OPShareSplit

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

/-- Choose a prime of the nonunit multiplier and remove the full
    power whose reading supplies it. The remaining reading loses
    at least one step in the power-of-two bound on the multiplier. -/
theorem op_share_donor {A S : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k A)
    (hv : rc_count Q e o v) (pv : ¬ CountDvd Q e o p v) (ne : ¬ SameRow Q v e)
    (base : DivisorRead Q e o m c S) (va : am_mul Q e o v A S)
    (jt : IntrinsicSum Q j e t) (prev : rpow_at Q e o d j y) (full : rpow_at Q e o d t z)
    (low : Within Q e o v z) :
    ∃ q i Y R h W l V g u b a B C, CountPrime Q e o q ∧ CountMultiplicity Q e o q m i ∧
      (¬ SameRow Q i o) ∧ rpow_at Q e o q i Y ∧ am_mul Q e o Y R m ∧
      (¬ CountDvd Q e o q R) ∧ DivisorRead Q e o Y h W ∧ DivisorRead Q e o R l V ∧
      am_mul Q e o W V S ∧ rc_count Q e o g ∧ (¬ SameRow Q g o) ∧ (¬ SameRow Q g e) ∧
      rc_count Q e o u ∧ (¬ CountDvd Q e o p u) ∧ am_mul Q e o g u v ∧
      IntrinsicSum Q a b k ∧ rpow_at Q e o p b B ∧ rpow_at Q e o p a C ∧
      am_mul Q e o g B W ∧ am_mul Q e o u C V ∧ Within Q e o u y := by
  have nv : ¬ SameRow Q v o := fun vo => pv (cd_zero w hp.1 vo)
  obtain ⟨r,hr,rv⟩ := count_prime_factor w hv nv ne
  have rs := cd_trans w rv (show CountDvd Q e o v S from ⟨A,op_period_power_count w hp.1 pow,va⟩)
  obtain ⟨q,i',Y',h',W',hq,qm,_,ti',qi',scan,rW'⟩ := op_donor w base hr rs
  obtain ⟨i,Y,R,h,W,l,V,ti,qi,yr,free,power,rest,_,wv⟩ := op_split_read w hq base
  have ni := (multiplicity_support w hq ti).mp qm
  have same := rpow_congr w qi' qi am_refl (tally_unique w (hit_weight w q) ti' ti)
  have rW := cd_move w rW' am_refl (divisor_read_unique w scan power same).2
  have hW := (count_read_counts w power.2).2.2
  have hV := (count_read_counts w rest.2).2.2
  obtain ⟨g,u,b,a,B,C,hg,hu,gu,ba,pb,pa,gB,uC⟩ := op_share_split w hp pow hv pv hW hV va wv
  obtain ⟨_,ng,ge⟩ := op_share_hit w hp pv hr rv hg gu pb gB rW
  have pu : ¬ CountDvd Q e o p u :=
    fun hit => pv (cd_trans w hit ⟨g,hg,aq_comm w gu (cd_axis w hu)⟩)
  have uy := op_share_half w two hg ng hu gu ge jt prev full low
  exact ⟨q,i,Y,R,h,W,l,V,g,u,b,a,B,C,hq,ti,ni,qi,yr,free,power,rest,wv,hg,ng,ge,
    hu,pu,gu,an_swap w ba,pb,pa,gB,uC,uy⟩

#print axioms op_share_donor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
