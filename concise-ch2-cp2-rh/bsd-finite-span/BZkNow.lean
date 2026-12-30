import BZkBox
import BZkMark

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
variable {E₀ : X → Prop}

/-- One eligible prime. Each point test uses the same second difference
    of the same double total, with just that cell marked. -/
def BZkNow (Q : X → X → Prop) (e o A B h i : X) (G : X → X → Prop)
    (C : X → Prop) (z : X) : Prop :=
  ∃ r p, rc_count Q e o r ∧ Box Q e o A r ∧ Box Q e o B r ∧
    CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧ BCeWide Q e o r p ∧
    BZkRead Q e o r C (fun x y => BCeFit Q e o A B p i e
      (BVInsert Q (fun _ _ => False) x y) (BOTotal Q e o G)) z

/-- Success anywhere forces success for every larger box, every eligible
    prime and even every depth. No change of the equation or seeds. -/
theorem bzk_fixed (w : rw_marked Q e o f M D P)
    (mask : BUMask Q e o A B h) (box : BZkBox Q e o A B C z) :
    ∃ r, rc_count Q e o r ∧ Box Q e o A r ∧ Box Q e o B r ∧
      ∀ s p, rc_count Q e o s → Within Q e o r s →
        CountPrime Q e o p → ¬ CountDvd Q e o p h → BCeWide Q e o s p →
        ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
          BZkRead Q e o s C (fun x y => BCeFit Q e o A B p i e
            (BVInsert Q (fun _ _ => False) x y) (BOTotal Q e o G)) z := by
  obtain ⟨r,hr,ar,br,read⟩ := box
  refine ⟨r,hr,ar,br,?_⟩
  intro s p hs rs hp ph wide i G path
  refine bzk_extend w rs ?_ read
  intro x y xy pt
  exact (bce_fit w hs (be_extent w rs ar) (be_extent w rs br) mask hp ph wide
    (bzk_one w (bce_extend w rs xy)) path).mpr ((bzk_point w).mpr pt)

theorem bzk_now (w : rw_marked Q e o f M D P)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BZkNow Q e o A B h i G C z ↔ BZkBox Q e o A B C z := by
  constructor
  · rintro ⟨r,p,hr,ar,br,hp,ph,wide,read⟩
    refine ⟨r,hr,ar,br,bzk_extend w (bo_inside w) ?_ read⟩
    intro x y xy obs
    exact (bzk_point w).mp ((bce_fit w hr ar br mask hp ph wide (bzk_one w xy) path).mp obs)
  intro box
  obtain ⟨r,hr,ar,br,all⟩ := bzk_fixed w mask box
  have hh := ((bu_mask w (be_integer w ar) (be_integer w br)).2 h mask).1
  obtain ⟨p,hp,ph,wide⟩ := bce_prime w hh nh hr
  exact ⟨r,p,hr,ar,br,hp,ph,wide,all r p hr (bo_inside w) hp ph wide i G path⟩

#print axioms BZkNow
#print axioms bzk_fixed
#print axioms bzk_now
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
