import BRvRead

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

/-- The threshold t selects both the test on intermediate intersections
    and the slice with unit factor. Keep descent as an explicit obligation. -/
def BRvTest (Q : X → X → Prop) (e o n t A B h : X) : Prop :=
  BOThin Q e o (BUCoeff Q e o A B h) ∧
  ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    (BOThin Q e o (BODiv Q e o (BSlSlice Q e o e t G)) →
      BOThin Q e o (BSlSlice Q e o e t G)) ∧
    ((∃ C x, BUChain Q e o A B i C ∧ BULive Q e o A B x ∧
      BMoMeet Q e o A B n t C (BUSpan Q e o A B C x)) ↔
        BCnAverage Q e o (BSlSlice Q e o e t G) ∧ BRvStable Q e o (BSlSlice Q e o e t G))

theorem brv_test (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (reach : BInReach Q e o A B n t) :
    BUClaim Q e o A B h ↔ BRvTest Q e o n t A B h := by
  have law := bu_reading w hA hB mask
  have read : ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      BRvRead Q e o i (BUCoeff Q e o A B h) (BSlSlice Q e o e t G) := by
    intro i G path
    exact brv_slice w (bsl_active w hA hB mask path (count_one w) (am_one_live w)
      (bk_unit w (bu_start am_refl am_refl) path) (am_one_live w)) ht nt ⟨t,ht,am_one_left⟩
  constructor
  · intro claim
    refine ⟨((bu_step w law).mp claim).1,?_⟩
    intro i G path
    have hi := (bo_layer w law.1 path).1
    obtain ⟨l,il⟩ := (an_group w).reversible.toProbeSum.total i e
    have rank := bmo_rank w reach hi il
    have obs := read i G path
    obtain ⟨next,_,_,both⟩ := obs.2.2.2 l il
    have more := claim l (rc_succ hi il)
    have back : BOFades Q e o (BUCoeff Q e o A B h) l →
        BOFades Q e o (BUCoeff Q e o A B h) i := by
      intro fade
      obtain ⟨C,_,chain,_,_⟩ := (bu_advance w hi il).mp (more.mpr fade)
      exact (claim i hi).mp ⟨C,chain⟩
    refine ⟨fun pass => obs.1.mpr (back (next.mp pass)),?_⟩
    apply rank.symm.trans
    apply more.trans
    exact ⟨fun fade => both.mpr ⟨back fade,fade⟩,fun pair => (both.mp pair).2⟩
  rintro ⟨start,test⟩
  apply (bu_step w law).mpr
  refine ⟨start,?_⟩
  intro i G path
  have hi := (bo_layer w law.1 path).1
  obtain ⟨l,il⟩ := (an_group w).reversible.toProbeSum.total i e
  obtain ⟨down,cmp⟩ := test i G path
  have obs := read i G path
  obtain ⟨next,_,_,both⟩ := obs.2.2.2 l il
  have full := ((brv_layer w law.1 path).2.2.2 l il).1
  apply full.trans
  apply Iff.trans _ ((bu_advance w hi il).symm.trans (bmo_rank w reach hi il)).symm
  apply Iff.trans _ cmp.symm
  exact ⟨fun fade => both.mpr ⟨obs.1.mp (down (next.mpr fade)),fade⟩,
    fun pair => (both.mp pair).2⟩

theorem brv_bridge (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (pow : rpow_at Q e o n s d) (nt : am_mul Q e o n d t) :
    BUBSD Q e o ↔ ∀ A B, Whole Q e o A → Whole Q e o B →
      ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o → BRvTest Q e o n t A B h := by
  have ht := count_mul w prime.1 (bmo_count w prime.1 pow) nt
  have live := aq_live w nt (ri_two_live w two) (bmo_live w (ri_two_live w two) pow)
  have all : ∀ A B, Whole Q e o A → Whole Q e o B →
      ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
        (BUClaim Q e o A B h ↔ BRvTest Q e o n t A B h) :=
    fun _ _ hA hB _ mask nh => brv_test w hA hB mask ht live
      (bmo_reach w two prime hA hB mask nh pow nt)
  exact ⟨fun claim A B hA hB h mask nh => (all A B hA hB h mask nh).mp (claim A B hA hB h mask nh),
    fun test A B hA hB h mask nh => (all A B hA hB h mask nh).mpr (test A B hA hB h mask nh)⟩

#print axioms BRvTest
#print axioms brv_test
#print axioms brv_bridge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
