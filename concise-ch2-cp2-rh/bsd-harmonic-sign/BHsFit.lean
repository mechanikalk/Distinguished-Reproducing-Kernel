import BHsDetect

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

/-- For fixed rational positions the exclusion test supplies a single
    choice of ordinates before any prime or observation depth is chosen. -/
theorem bhs_fit (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (off : ¬ Aligned Q e z)
    (trial : BCeTrial Q e o A B i C F) (rat : ∀ x y, F x y → ZRational Q e o x) :
    ¬ C z ↔ ∃ U r, BCeTrial Q e o A B i C U ∧
      (∀ a, (∃ b, F a b) ↔ ∃ b, U a b) ∧ rc_count Q e o r ∧
      Box Q e o A r ∧ Box Q e o B r ∧ (∀ x y, U x y → BCeIn Q e o r x y) ∧
      ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p h → BCeWide Q e o r p →
        ∀ j G, BORepeat Q e o (BUCoeff Q e o A B h) j G →
          BCeFit Q e o A B p j i U (BOTotal Q e o G) := by
  have detect := (bhs_detect w hA hB off trial rat).2
  constructor
  · intro miss
    obtain ⟨U,pick,same⟩ := detect.mp miss
    obtain ⟨r,hr,ar,br,inside⟩ := bce_cover w hA hB (bex_list (bv_forget w pick).2.1)
    have tried := bce_trial pick
    exact ⟨U,r,tried,same,hr,ar,br,inside,fun _ hp ph wide _ _ path =>
      (bce_pick w hr ar br mask hp ph wide tried inside path).mp pick⟩
  rintro ⟨U,r,tried,same,hr,ar,br,inside,all⟩
  obtain ⟨p,hp,ph,wide⟩ := bce_prime w ((bu_mask w hA hB).2 h mask).1 nh hr
  have base : BORepeat Q e o (BUCoeff Q e o A B h) o (BUCoeff Q e o A B h) :=
    bo_begin am_refl
  exact detect.mpr ⟨U,(bce_pick w hr ar br mask hp ph wide tried inside base).mpr
    (all p hp ph wide o _ base),same⟩

#print axioms bhs_fit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
