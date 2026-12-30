import BMdNegative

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

/-- One fixed selection and layer. Every finite exclusion still
    leaves a negative column on which all its insertions pass.
    The step predicate retains the preceding span, marks and row. -/
def BMdRun (Q : X → X → Prop) (e o A B h i : X) : Prop :=
  ∃ C F G, BORepeat Q e o (BUCoeff Q e o A B h) i G ∧
    ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
      ∃ p k d y, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧
        rpow_at Q e o p k d ∧ ¬ SameRow Q k o ∧ G d y ∧ Smaller Q e o y o ∧
        BPySteps Q e o A B h p i C F G

/-- Recover the chain from one run. This direction needs no growth test. -/
theorem bmd_chain (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (run : BMdRun Q e o A B h i) : BUIndependent Q e o A B i := by
  obtain ⟨C,F,G,_,all⟩ := run
  obtain ⟨p,_,_,_,hp,_,ph,_,_,_,_,steps⟩ := all h ((bu_mask w hA hB).2 h mask).1 nh
  exact (bpy_rank w hA hB mask nh).mpr ⟨p,C,F,G,hp,ph,steps⟩

/-- On a fading layer, testing the run only on negative columns
    suffices. No grid path carrying a freedom premise is used. -/
theorem bmd_rank (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (fades : BOFades Q e o (BUCoeff Q e o A B h) i) :
    BUIndependent Q e o A B i ↔ BMdRun Q e o A B h i := by
  refine ⟨?_,bmd_chain w hA hB mask nh⟩
  rintro ⟨C,chain⟩
  obtain ⟨F,pick⟩ := bv_pick chain
  obtain ⟨G,path,good⟩ := bpy_steps w hA hB mask nh pick
  have data := (bu_reading w hA hB mask).1
  have same : BOAgree Q e o (BUCoeff Q e o A B h) (BUCoeff Q e o A B h) :=
    fun n _ _ hn nn => data.2.2 n n _ _ hn nn am_refl
  have thin := (bo_replace w data data same path am_refl).mp fades
  exact ⟨C,F,G,path,fun _ => bmd_negative w hA hB mask nh path thin good⟩

#print axioms BMdRun
#print axioms bmd_chain
#print axioms bmd_rank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
