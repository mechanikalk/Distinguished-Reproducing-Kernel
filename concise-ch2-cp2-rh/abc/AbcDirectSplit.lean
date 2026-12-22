import AbcFoldLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c n r x y z m s d p q B : X}

/-- With y = bq and q coprime to the old product, a prime divides
    q precisely when it misses the old product and the new endpoints
    have equal remainders at that prime. -/
theorem abc_direct_new (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o a b c n r) (out : AbcPoint Q e o x y z m s)
    (hq : rc_count Q e o q) (bq : am_mul Q e o b q y)
    (cop : CountCoprime Q e o n q) (hp : CountPrime Q e o p) :
    CountDvd Q e o p q ↔ (¬ CountDvd Q e o p n) ∧ CongruentCount Q e o p x z := by
  obtain ⟨ha,hb,_,_,_,sum,⟨_,ab,last⟩,_⟩ := base
  obtain ⟨hx,hy,_,_,_,xy,_⟩ := out
  constructor
  · intro pq
    have py : CountDvd Q e o p y := cd_trans w pq ⟨b,hb,aq_comm w bq (cd_axis w hq)⟩
    obtain ⟨k,hk,pk⟩ := py
    exact ⟨fun pn => hp.2.2.1 (cop p hp.1 pn pq),residue_add_multiple w hx hp.1 hp.2.1 hk pk xy⟩
  rintro ⟨miss,diff⟩
  refine (count_euclid w hp hb hq bq (residue_gap_dvd w hp.1 hy xy diff)).resolve_left ?_
  exact fun pb => miss ((abc_support_product w ha hb (count_add w ha hb sum) ab last hp).mpr
    (.inr (.inl pb)))

/-- Positive endpoint powers keep the old prime divisors. The only
    other primes divide q. Coprimality makes the two radicals disjoint,
    so their product is exactly the radical of the new triple. -/
theorem abc_direct_split (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o a b c n r) (out : AbcPoint Q e o x y z m s)
    (nd : ¬ SameRow Q d o) (ax : rpow_at Q e o a d x) (cz : rpow_at Q e o c d z)
    (hq : rc_count Q e o q) (bq : am_mul Q e o b q y)
    (cop : CountCoprime Q e o n q) (rad : AbcRadical Q e o q B) :
    am_mul Q e o r B s := by
  obtain ⟨hc,_,hn,_⟩ := abc_positive w base
  have hz := (abc_positive w out).1
  obtain ⟨ha,hb,_,_,_,_,⟨_,ab,last⟩,old⟩ := base
  obtain ⟨hx,hy,_,_,_,_,⟨_,xy,prod⟩,lifted⟩ := out
  have nm := abc_dvd_product w (abc_dvd_product w (abc_fold_divides w ha nd ax)
    ⟨q,hq,bq⟩ ab xy) (abc_fold_divides w hc nd cz) last prod
  have qm : CountDvd Q e o q m := cd_trans w ⟨b,hb,aq_comm w bq (cd_axis w hq)⟩
    (cd_trans w ⟨x,hx,aq_comm w xy (cd_axis w hy)⟩ ⟨z,hz,prod⟩)
  have rn := (old.2 n hn).mpr (fun _ _ _ _ pn => pn)
  have Bq := (rad.2 q hq).mpr (fun _ _ _ _ pq => pq)
  have disjoint : CountCoprime Q e o r B := fun j hj jr jB =>
    cop j hj (cd_trans w jr rn) (cd_trans w jB Bq)
  obtain ⟨T,hT,rB⟩ := cd_mul w old.1 rad.1
  have Ts := crt_product_dvd w old.1 rad.1 rB disjoint
    (abc_divisor_radical w nm old lifted) (abc_divisor_radical w qm rad lifted)
  have sT : CountDvd Q e o s T := by
    refine (lifted.2 T hT).mpr ?_
    intro p hp np cover pm
    have prime := (count_image_prime w hp np).mpr cover
    have prior := (abc_support_product w ha hb hc ab last prime).mpr
    have hit := (old.2 T hT).mp ⟨B,rad.1,rB⟩ p hp np cover
    rcases (abc_support_product w hx hy hz xy prod prime).mp pm with px|py|pz
    · exact hit (prior (.inl (abc_prime_of_power w prime ha ax px)))
    · rcases count_euclid w prime hb hq bq py with pb|pq
      · exact hit (prior (.inr (.inl pb)))
      exact (rad.2 T hT).mp ⟨r,old.1,aq_comm w rB (cd_axis w rad.1)⟩ p hp np cover pq
    exact hit (prior (.inr (.inr (abc_prime_of_power w prime hc cz pz))))
  exact am_move w rB am_refl am_refl (cd_antisymm w Ts sT)

#print axioms abc_direct_new
#print axioms abc_direct_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
