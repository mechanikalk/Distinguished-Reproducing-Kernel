import BInFace
import BInThreshold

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- Removing multiples of another prime preserves the first
    contribution at a power of n, even after both running sums. -/
theorem bin_rough_first (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (pow : rpow_at Q e o n i r)
    (hp : CountPrime Q e o p) (ne : ¬ SameRow Q n p)
    (first : BInFirst Q e o G r) :
    BInFirst Q e o (BOTotal Q e o (BSpRough Q e o p G)) r := by
  obtain ⟨hr,nr⟩ := tally_input w ((multiplicity_power w prime pow n).1 am_refl)
  have clean : BSpAvoid Q e o p r := by
    intro q hq qr qp
    have diff : ¬ SameRow Q n q := fun nq => ne (am_trans nq (bhc_prime w hq hp qp))
    exact (multiplicity_support w hq ((multiplicity_power w prime pow q).2 diff)).mp qr am_refl
  refine bin_prefix w hr nr (bin_prefix w hr nr ⟨?_,?_⟩)
  · rintro d u hd nd dr (⟨_,uo⟩|⟨_,du⟩)
    · exact uo
    exact first.1 d u hd nd dr du
  exact fun u hit => first.2 u (hit.resolve_left (fun no => no.1 clean)).2

/-- At the old threshold the prime slice reads p times the new
    depth. The contribution from the original coefficient at p vanishes. -/
theorem bin_visible (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (two : IntrinsicSum Q e e n)
    (prime : CountPrime Q e o n) (pow : rpow_at Q e o n i r)
    (hp : CountPrime Q e o p) (ne : ¬ SameRow Q n p)
    (first : BInFirst Q e o G r)
    (face : BInFace Q e o p (BInPass Q e o G) (BODiv Q e o G) r N x y z)
    (read : ∃ v, BInLinear Q e o a j x y v ∧ am_mul Q e o p v z) :
    SameRow Q x o ∧ SameRow Q y e ∧ am_mul Q e o p j z := by
  obtain ⟨hr,nr⟩ := tally_input w ((multiplicity_power w prime pow n).1 am_refl)
  obtain ⟨t,_,nt⟩ := cd_mul w prime.1 hr
  obtain ⟨l,il⟩ := (an_group w).reversible.toProbeSum.total i e
  have atT := bin_double w data two prime pow nt first
  have atD : BInFirst Q e o (BODiv Q e o G) r :=
    ⟨fun _ _ _ _ small => bin_before w first small,
      fun _ => bin_at w first nr (cd_self w hr)⟩
  have rt : Smaller Q e o r t := ⟨r,hr,nr,(ri_double w two).mp nt⟩
  have xo := (bin_rough_first w prime (rpow_succ pow il nt) hp ne atT).1
    r x hr nr rt face.2.1
  have ye := (bin_rough_first w prime pow hp ne atD).2 y face.2.2.1
  obtain ⟨v,⟨b,c,ax,jy,bc⟩,pv⟩ := read
  have cv := (rc_add_zero w ((am_zero w ax).mpr (.inr xo))).mp (an_swap w bc)
  have cj := am_congr w jy (am_one_right w (ad_axis w jy)) am_refl ye
  exact ⟨xo,ye,am_move w pv am_refl (am_trans (am_rev cv) cj) am_refl⟩

#print axioms bin_rough_first
#print axioms bin_visible
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
