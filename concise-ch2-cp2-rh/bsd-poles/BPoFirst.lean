import BPoSpan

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

theorem bpo_one (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (pole : BPoPoint Q e o A B n) : BUIndependent Q e o A B e := by
  obtain ⟨x,hit⟩ := pole
  have free := bpo_free w two prime hA hB (.inl prime.1)
    ⟨e,.inl (count_one w),am_one_right w (cd_axis w prime.1)⟩ hit
  have step := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  exact ⟨_,bu_more (bu_begin am_refl) step hit.1 free⟩

/-- The first free direction is detected by a single denominator,
    or equivalently by a sufficiently large finite list of positions. -/
theorem bpo_first (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (hn : am_mul Q e o h n r) (rs : IntrinsicSum Q r e s) :
    (BUIndependent Q e o A B e ↔ BPoPoint Q e o A B n) ∧
    (BUIndependent Q e o A B e ↔ ∃ F, BVList Q e o A B s F) := by
  have step := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have many : BUIndependent Q e o A B e → ∃ F, BVList Q e o A B s F := by
    intro ind
    obtain ⟨_,_,_,_,_,supply⟩ := bk_marks w ((bu_advance w (rc_null am_refl) step).mp ind)
    obtain ⟨F,list,_⟩ := supply s (rc_succ (count_mul w ((bu_mask w hA hB).2 h mask).1 prime.1 hn) rs)
    exact ⟨F,list⟩
  have find : (∃ F, BVList Q e o A B s F) → BPoPoint Q e o A B n := by
    rintro ⟨F,list⟩
    rcases bpo_extract w two prime hA hB mask nh hn rs list with
      ⟨x,y,xy,pole⟩|⟨x,y,u,v,z,xy,uv,_,line,pole⟩
    · exact ⟨x,⟨y,bpo_member w list xy⟩,pole⟩
    exact ⟨z,(bu_live_closed w).2.2 x u z ⟨y,bpo_member w list xy⟩
      ⟨v,bpo_member w list uv⟩ line,pole⟩
  exact ⟨⟨fun ind => find (many ind),bpo_one w two prime hA hB⟩,
    many,fun list => bpo_one w two prime hA hB (find list)⟩

/-- Any one pole suffices to read
    the growth test from any nonzero slice at one base. -/
theorem bpo_sample (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (pole : BPoPoint Q e o A B n) :
    BCnSample Q e o (BUCoeff Q e o A B h) G i := by
  have step := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have more := (bu_advance w (rc_null am_refl) step).mp (bpo_one w two prime hA hB pole)
  exact bcn_sample w hA hB mask nh path (.inr ⟨o,more⟩)

#print axioms bpo_one
#print axioms bpo_first
#print axioms bpo_sample
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
