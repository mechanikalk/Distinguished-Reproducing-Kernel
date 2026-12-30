import BYqPay
import BYqDirect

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Apply the original zero-depth test to the same signed row, also
    after each finite exclusion. No estimate on a different layer is used. -/
def BYqJoint (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    BOFades Q e o (BUCoeff Q e o A B h) o →
      BYqPay Q e o (BUCoeff Q e o A B h) ∧
      ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
        BYqPay Q e o (BSpRough Q e o t (BUCoeff Q e o A B h))

theorem byq_joint (w : rw_marked Q e o f M D P) (core : BYqCore Q e o) :
    BYqJoint Q e o := by
  intro A B h hA hB mask nh fade
  obtain ⟨tail,all,_⟩ := core A B h hA hB mask nh
  have data := (bu_reading w hA hB mask).1
  have atZero : ∀ G, BOData Q e o G → BYqTail Q e o G → BOFades Q e o G o → BYqPay Q e o G := by
    intro G out growth fades
    have same : BOAgree Q e o G G := fun n _ _ hn nn => out.2.2 n n _ _ hn nn am_refl
    exact byq_pay w growth ((bo_replace w out out same (bo_begin (n := o) am_refl) am_refl).mp fades)
  refine ⟨atZero _ data tail fade,?_⟩
  intro t ht nt
  exact atZero _ (bsp_rough_data w data ht nt) (all t ht nt)
    (bsp_layer w hA hB mask (bo_begin (n := o) am_refl) fade ht nt)

#print axioms BYqJoint
#print axioms byq_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
