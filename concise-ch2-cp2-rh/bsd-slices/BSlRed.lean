import BSlMark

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

/-- If a later pass is small, one and the same prime admits a negative
    slice in every earlier layer, outside any prescribed finite exclusion.
    The exponent can depend on the layer. -/
def BSlRed (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (i p : X) : Prop :=
  ∀ l H, BORepeat Q e o F l H → Within Q e o l i →
    ∃ k d y, rpow_at Q e o p k d ∧ ¬ SameRow Q k o ∧ Smaller Q e o y o ∧
      BSlActive Q e o F H l d y

theorem bsl_red (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (nj : ¬ SameRow Q j o) (fade : BOFades Q e o G j)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧
      BSlRed Q e o (BUCoeff Q e o A B h) i p := by
  obtain ⟨p,hp,miss,all⟩ := bsp_witness w hA hB mask path nj fade ht nt
  refine ⟨p,hp,miss,?_⟩
  intro l H old li
  obtain ⟨k,d,y,pow,nk,dy,neg⟩ := all l H old li
  obtain ⟨hd,nd⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  exact ⟨k,d,y,pow,nk,neg,bsl_active w hA hB mask old hd nd dy (bsl_live w neg)⟩

#print axioms BSlRed
#print axioms bsl_red
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
