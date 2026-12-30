import BPySelect
import BPySteps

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

/-- Keep a prescribed selection. On the very same prime read the equation,
    its final test and every preceding insertion. On either axis force the
    cancellation estimate through two further depths on this prime too. -/
theorem bpy_joint (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) :
    BVPick Q e o A B i C F ↔
    ∃ G, BORepeat Q e o (BUCoeff Q e o A B h) i G ∧
      BVOutside Q e o (fun p => ¬ CountDvd Q e o p h ∧
        (∃ t s, BGdPins Q e o f K L A B p t s) ∧
        BGdTest Q e o f K L A B p (BOTotal Q e o G) C F ∧ BPySteps Q e o A B h p i C F G) ∧
      ((SameRow Q A o ∨ SameRow Q B o) →
        ∃ J r, IntrinsicSum Q e e r ∧ IntrinsicSum Q i r J ∧ rc_count Q e o J ∧
          ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
          ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧
            BUCoeff Q e o A B h p o ∧ (∃ u v, BGdPins Q e o f K L A B p u v) ∧
            BGdTest Q e o f K L A B p (BOTotal Q e o G) C F ∧
            BPySteps Q e o A B h p i C F G ∧ BPyBand Q e o (BUCoeff Q e o A B h) J p) := by
  constructor
  · intro pick
    obtain ⟨G,path,steps⟩ := bpy_steps w hA hB mask nh pick
    have grids := (bgd_pick w sol ee kc lc hA hB mask nh path).1.mp pick
    have both := bv_join w grids steps
    refine ⟨G,path,bv_map both ?_,?_⟩
    · exact fun _ _ hit => ⟨hit.1.1,hit.1.2.1,hit.1.2.2,hit.2⟩
    intro axis
    obtain ⟨_,⟨r,two,hr,_⟩,_⟩ := (bu_mask w hA hB).2 h mask
    obtain ⟨J,ir⟩ := (an_group w).reversible.toProbeSum.total i r
    have hi := (bo_layer w (bu_reading w hA hB mask).1 path).1
    have hJ := count_add w hi hr.1 ir
    refine ⟨J,r,two,ir,hJ,?_⟩
    intro t ht nt
    obtain ⟨p,hp,pt,ph,blank,⟨⟨_,pins,test⟩,run⟩,band⟩ :=
      bpy_select w hA hB mask nh axis two hJ ⟨i,hi,an_swap w ir⟩ both ht nt
    exact ⟨p,hp,pt,ph,blank,pins,test,run,band⟩
  rintro ⟨G,_,outside,_⟩
  obtain ⟨p,_,_,_,_,_,_,run⟩ := bv_witness w outside
  exact (bpy_chain w hA hB mask nh run).1

#print axioms bpy_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
