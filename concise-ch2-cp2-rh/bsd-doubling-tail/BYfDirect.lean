import BYfPair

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

/-- At the given row choose one orientation before *all* later depths.
    The opposite reading and descent concern adjacent depths only. -/
def BYfCore (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      (∀ m b, rc_count Q e o m → rc_count Q e o b →
        ∃ z, (SameRow Q z m ∨ IntrinsicSum Q z m o) ∧
          ∀ j H, Smaller Q e o i j → BORepeat Q e o (BUCoeff Q e o A B h) j H →
            BYfRise Q e o H z (BYbSmall Q e o G m b)) ∧
      (∀ j H, Within Q e o i j → BORepeat Q e o (BUCoeff Q e o A B h) j H →
        BOFades Q e o (BUCoeff Q e o A B h) j → BYfPair Q e o G H) ∧
      ∀ j, IntrinsicSum Q i e j → BOFades Q e o (BUCoeff Q e o A B h) j →
        BYfFar Q e o G ∧ (BYfSide Q e o G → BOFades Q e o (BUCoeff Q e o A B h) i)

theorem byf_core (w : rw_marked Q e o f M D P) : BYfCore Q e o := by
  intro A B h hA hB mask nh i G path
  refine ⟨fun _ _ => byf_all w hA hB mask nh path,fun _ _ => byf_pair w hA hB mask nh path,?_⟩
  intro j ij fade
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src path).2
  have thin := (bo_replace w src src (fun a _ _ ha na => src.2.2 a a _ _ ha na am_refl)
    (bo_more path ij) am_refl).mp fade
  have far := byf_far w data (byf_swing w data thin)
  exact ⟨far,fun side => ⟨G,path,byf_down w data far side⟩⟩

/-- The locked input. Record the result only after constructing it. -/
theorem byf_direct (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L f, Origin Q o ∧ rax_solution Q e K L ∧
      (BYfCore Q e o) ∧
      hs_member K L (BYfCore Q e o) ∧
      ∃ M D P, rw_marked Q e o f M D P ∧
        (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
        (∀ x y z, L x y z ↔ ac_partner Q e o x y z) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := byf_core w
  exact ⟨o,_,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof,_,_,_,w,kc,lc⟩

#print axioms BYfCore
#print axioms byf_core
#print axioms byf_direct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
