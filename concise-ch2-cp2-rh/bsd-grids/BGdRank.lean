import BGdTest
import BGdPins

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- A fixed ordered selection can be tested on any sufficiently
    late grid. A single successful grid already suffices. -/
theorem bgd_pick (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (layer : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    (BVPick Q e o A B i C F ↔
      BVOutside Q e o (fun p => ¬ CountDvd Q e o p h ∧
        (∃ t s, BGdPins Q e o f K L A B p t s) ∧
        BGdTest Q e o f K L A B p (BOTotal Q e o G) C F)) ∧
    (BVPick Q e o A B i C F ↔ ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧
        BGdTest Q e o f K L A B p (BOTotal Q e o G) C F) := by
  constructor
  · constructor
    · intro pick
      exact bv_map (bv_join w (bgd_pins w kc lc hA hB mask nh)
        (bgd_all w sol ee kc lc hA hB mask nh layer pick))
        (fun _ _ checks => ⟨checks.1.1,checks.1.2,checks.2.2⟩)
    intro many
    obtain ⟨p,_,hp,_,ph,_,test⟩ := bv_witness w many
    exact bgd_one w sol ee kc lc hA hB mask layer hp ph test
  constructor
  · intro pick
    obtain ⟨p,_,hp,_,ph,test⟩ := bv_witness w (bgd_all w sol ee kc lc hA hB mask nh layer pick)
    exact ⟨p,hp,ph,test⟩
  rintro ⟨p,hp,ph,test⟩
  exact bgd_one w sol ee kc lc hA hB mask layer hp ph test

/-- Recover the rank question from the original grid and three
    readings of the supplied table H, without a depth parameter. -/
def BGdRank (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop)
    (A B h : X) (H : X → X → Prop) : Prop :=
  ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧
    ∃ C F, BGdTest Q e o f K L A B p H C F

theorem bgd_rank (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (layer : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BUIndependent Q e o A B i ↔ BGdRank Q e o f K L A B h (BOTotal Q e o G) := by
  constructor
  · rintro ⟨C,chain⟩
    obtain ⟨F,pick⟩ := bv_pick chain
    obtain ⟨p,hp,ph,test⟩ := (bgd_pick w sol ee kc lc hA hB mask nh layer).2.mp pick
    exact ⟨p,hp,ph,C,F,test⟩
  rintro ⟨p,hp,ph,C,F,test⟩
  exact ⟨C,(bv_forget w (bgd_one w sol ee kc lc hA hB mask layer hp ph test)).1⟩

/-- At the first step only the single denominator test remains.
    No line family or comparison of spans occurs on the right. -/
theorem bgd_first (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n) :
    BUIndependent Q e o A B e ↔
      ∃ p m x y, CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧ am_mul Q e o p p m ∧
        BGdCell Q e o f K L A B p m x y ∧ BPoAt Q e o n n x := by
  constructor
  · intro ind
    have hh := ((bu_mask w hA hB).2 h mask).1
    obtain ⟨r,_,hn⟩ := cd_mul w hh prime.1
    obtain ⟨s,rs⟩ := (an_group w).reversible.toProbeSum.total r e
    obtain ⟨x,⟨y,pt⟩,pole⟩ := (bpo_first w two prime hA hB mask nh hn rs).1.mp ind
    obtain ⟨p,_,hp,_,ph,seen⟩ := bv_witness w
      (bv_join w (bv_keep hh nh) (bgd_seen w kc lc hA hB pt))
    obtain ⟨m,_,pp⟩ := cd_mul w hp.1 hp.1
    exact ⟨p,m,x,y,hp,ph,pp,seen m pp,pole⟩
  rintro ⟨p,m,x,y,hp,_,_,cell,pole⟩
  exact bpo_one w two prime hA hB ⟨x,⟨y,bgd_point w kc lc hA hB hp cell⟩,pole⟩

#print axioms bgd_pick
#print axioms BGdRank
#print axioms bgd_rank
#print axioms bgd_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
