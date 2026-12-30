import BPtRoom
import BPtLift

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

/-- Keep the earlier marks fixed for every challenge in this span. -/
def BPtStep (Q : X → X → Prop) (e o A B h j : X) (C : X → Prop)
    (F G : X → X → Prop) (x : X) : Prop :=
  ¬ C x ∧ ∀ u, BUSpan Q e o A B C x u → ¬ C u →
    BPtRoom Q e o A B h j C F G u

theorem bpt_step (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e j) (prime : CountPrime Q e o j)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (pick : BVPick Q e o A B i C F)
    (live : BULive Q e o A B x) :
    BUFree Q e o A B C x ↔ BPtStep Q e o A B h j C F G x := by
  constructor
  · intro free
    have span := bu_span w (bu_closed w (bv_forget w pick).1).2 live
    exact ⟨free.1,fun u xu miss => bpt_room w two prime hA hB mask nh path pick
      (span.1 u xu) (bu_replace free xu miss)⟩
  intro seen
  refine ⟨seen.1,?_⟩
  intro u xu miss
  obtain ⟨b,hb,all⟩ := seen.2 u xu miss
  obtain ⟨v,_,_,uv,mv,vu,_⟩ := all b b hb hb
  exact ⟨v,uv,mv,vu⟩

/-- At the first step no span or earlier point is needed in the test. -/
theorem bpt_first (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e j) (prime : CountPrime Q e o j)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) :
    BUIndependent Q e o A B e ↔
      ∃ x y, BPtSeen Q e o A B h j (fun _ _ => False) (BUCoeff Q e o A B h) x y := by
  constructor
  · intro ind
    obtain ⟨r,_,hn⟩ := cd_mul w ((bu_mask w hA hB).2 h mask).1 prime.1
    obtain ⟨s,rs⟩ := (an_group w).reversible.toProbeSum.total r e
    obtain ⟨x,⟨y,pt⟩,pole⟩ := (bpo_first w two prime hA hB mask nh hn rs).1.mp ind
    exact ⟨x,y,bpt_fixed w two prime hA hB mask nh
      (bo_begin (show SameRow Q o o from am_refl)) (bv_empty am_refl) pt
        (fun _ _ bad => False.elim bad) pole⟩
  rintro ⟨x,y,seen⟩
  obtain ⟨pt,pole⟩ := bpt_recover w two prime hA hB seen
  exact bpo_one w two prime hA hB ⟨x,⟨y,pt⟩,pole⟩

#print axioms BPtStep
#print axioms bpt_step
#print axioms bpt_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
