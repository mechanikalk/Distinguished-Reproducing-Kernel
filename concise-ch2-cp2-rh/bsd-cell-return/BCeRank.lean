import BCeFirst
import BCeFreedom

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

/-- One can fix a successful trial and box before the prime and
    before the depth of the observed total. -/
theorem bce_uniform (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (ind : BUIndependent Q e o A B i) :
    ∃ C F r, BCeTrial Q e o A B i C F ∧ rc_count Q e o r ∧
      Box Q e o A r ∧ Box Q e o B r ∧ (∀ x y, F x y → BCeIn Q e o r x y) ∧
      ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p h → BCeWide Q e o r p →
        ∀ j G, BORepeat Q e o (BUCoeff Q e o A B h) j G →
          BCeFit Q e o A B p j i F (BOTotal Q e o G) := by
  obtain ⟨C,chain⟩ := ind
  obtain ⟨F,pick⟩ := bv_pick chain
  obtain ⟨r,hr,ar,br,inside⟩ := bce_cover w hA hB (bex_list (bv_forget w pick).2.1)
  have trial := bce_trial pick
  exact ⟨C,F,r,trial,hr,ar,br,inside,fun _ hp ph wide _ _ path =>
    (bce_pick w hr ar br mask hp ph wide trial inside path).mp pick⟩

theorem bce_rank (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) j G) :
    BUIndependent Q e o A B i ↔
      ∃ C F r p, BCeTrial Q e o A B i C F ∧ rc_count Q e o r ∧
        Box Q e o A r ∧ Box Q e o B r ∧ (∀ x y, F x y → BCeIn Q e o r x y) ∧
        CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧ BCeWide Q e o r p ∧
        BCeFit Q e o A B p j i F (BOTotal Q e o G) := by
  constructor
  · intro ind
    obtain ⟨C,F,r,trial,hr,ar,br,inside,all⟩ := bce_uniform w hA hB mask ind
    obtain ⟨p,hp,ph,wide⟩ := bce_prime w ((bu_mask w hA hB).2 h mask).1 nh hr
    exact ⟨C,F,r,p,trial,hr,ar,br,inside,hp,ph,wide,all p hp ph wide j G path⟩
  rintro ⟨C,F,r,p,trial,hr,ar,br,inside,hp,ph,wide,fit⟩
  have pick := (bce_pick w hr ar br mask hp ph wide trial inside path).mpr fit
  exact ⟨C,(bv_forget w pick).1⟩

#print axioms bce_uniform
#print axioms bce_rank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
