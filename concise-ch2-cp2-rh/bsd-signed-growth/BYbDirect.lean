import BYbAlternative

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

/-- Every repeated row has the sign comparison. For the original
    coefficient there is an unconditional alternative, followed by
    its consequence under a single eventual square bound. -/
def BYbCore (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    (∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      ∀ m b, rc_count Q e o m → rc_count Q e o b →
        ∃ j z, rc_count Q e o j ∧ ¬ SameRow Q j o ∧ Within Q e o b j ∧
          (SameRow Q z m ∨ IntrinsicSum Q z m o) ∧
          ∀ n x a y, rc_count Q e o n → Within Q e o j n → BOTotal Q e o G n x →
            BOTotal Q e o (BSmSize Q e o G) n a → am_mul Q e o z x y →
            Smaller Q e o a y ∨ BYbSmall Q e o G m b) ∧
    ∀ m k b, rc_count Q e o m → ¬ SameRow Q m o → rc_count Q e o k → rc_count Q e o b →
      (BYbSmall Q e o (BUCoeff Q e o A B h) m b ∨ BXqSpike Q e o (BUCoeff Q e o A B h) k b) ∧
      (BEAfter Q e o (BUCoeff Q e o A B h) e k → BYbSmall Q e o (BUCoeff Q e o A B h) m b)

theorem byb_core (w : rw_marked Q e o f M D P) : BYbCore Q e o := by
  intro A B h hA hB mask nh
  refine ⟨fun _ _ path _ _ => byb_sign w hA hB mask nh path,?_⟩
  intro m k b hm nm hk hb
  have alt := fun a => byb_alternative (b := a) w hA hB mask nh hm nm hk
  exact ⟨alt b hb,fun bound => byb_bound w hb bound alt⟩

/-- The locked input. Record the result only after constructing it. -/
theorem byb_direct (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      (BYbCore Q e o) ∧
      hs_member K L (BYbCore Q e o) ∧
      ∃ f M D P, rw_marked Q e o f M D P ∧
        (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
        (∀ x y z, L x y z ↔ ac_partner Q e o x y z) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := byb_core w
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof,_,_,_,_,w,kc,lc⟩

#print axioms BYbCore
#print axioms byb_core
#print axioms byb_direct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
