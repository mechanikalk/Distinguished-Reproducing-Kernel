import BSimRun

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

/-- Project any realized run back onto the very same closed family
    and ordinate list. Even one run must use successive free steps. -/
theorem bsim_forget (run : BSimRun Q e o A B h k b l t i C F G s) :
    BVPick Q e o A B i C F := by
  intro R start step
  exact run (fun i C F _ _ => R i C F) start
    (fun i j C F _ _ _ u v _ _ _ prev ij pt free _ _ _ _ _ _ =>
      step i j C F u v prev ij pt free)

/-- The uniform finite observations impose no additional restriction
    on a selection. In reverse it suffices to take one nonempty
    interval at multiplier one. -/
theorem bsim_ordered (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) :
    BVPick Q e o A B i C F ↔
    ∃ G, BORepeat Q e o (BUCoeff Q e o A B h) i G ∧
      ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
      ∃ a, rc_count Q e o a ∧ ∀ b l t, rc_count Q e o b → ¬ SameRow Q b o →
        rc_count Q e o l → rc_count Q e o t → Within Q e o a b → Within Q e o b l →
        ∃ s, rc_count Q e o s ∧ Within Q e o t s ∧ BSimRun Q e o A B h k b l t i C F G s := by
  refine ⟨bsim_run w hA hB mask nh,?_⟩
  rintro ⟨G,_,all⟩
  obtain ⟨a,ha,read⟩ := all e (count_one w) (am_one_live w)
  obtain ⟨b,ab⟩ := (an_group w).reversible.toProbeSum.total a e
  have hb := rc_succ ha ab
  obtain ⟨_,_,_,run⟩ := read b b b hb (roc_live w ha ab) hb hb
    ⟨e,count_one w,ab⟩ (bo_inside w)
  exact bsim_forget run

theorem bsim_independent (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) :
    BUIndependent Q e o A B i ↔ ∃ C F, ∃ G, BORepeat Q e o (BUCoeff Q e o A B h) i G ∧
      ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
      ∃ a, rc_count Q e o a ∧ ∀ b l t, rc_count Q e o b → ¬ SameRow Q b o →
        rc_count Q e o l → rc_count Q e o t → Within Q e o a b → Within Q e o b l →
        ∃ s, rc_count Q e o s ∧ Within Q e o t s ∧ BSimRun Q e o A B h k b l t i C F G s := by
  constructor
  · rintro ⟨C,chain⟩
    obtain ⟨F,pick⟩ := bv_pick chain
    exact ⟨C,F,(bsim_ordered w hA hB mask nh).mp pick⟩
  rintro ⟨C,F,runs⟩
  exact ⟨C,(bv_forget w ((bsim_ordered w hA hB mask nh).mpr runs)).1⟩

#print axioms bsim_forget
#print axioms bsim_ordered
#print axioms bsim_independent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
