import BYrChain
import BYrCount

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

/-- No old return at any challenger. No zero ordinate in a chain.
    The marks are forced by actual choices and both signs. -/
def BYrCore (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    (∀ C r, BUClosed Q e o A B C → BULive Q e o A B r → BUFree Q e o A B C r →
      ∀ x, BUSpan Q e o A B C r x → ¬ C x →
        (∀ u, BUPoint Q e o A B x u → ¬ SameRow Q u o) ∧
        (∀ z, BULine Q e o A B x x z → ¬ C z ∧ BUFree Q e o A B C z) ∧
        ∃ z, BULine Q e o A B x x z ∧ BUSpan Q e o A B C r z ∧ ¬ C z) ∧
    (∀ s C, BUChain Q e o A B s C →
      ∀ x y, C x → BUPoint Q e o A B x y → ¬ SameRow Q y o) ∧
    ∀ s C F, BVPick Q e o A B s C F →
      ∀ p q, IntrinsicSum Q e e p → IntrinsicSum Q p e q →
        ∃ G i n, BYrMarks Q e o A B s C F G ∧ BCuList Q e o A B i G ∧
          IntrinsicSum Q i e n ∧ rpow_at Q e o q s n ∧
          (∀ a c, F a c → G a c) ∧ (∀ a c t, G a c → IntrinsicSum Q c t o → G a t) ∧
          ∀ a c, G a c → BUPoint Q e o A B a c ∧ ¬ SameRow Q c o ∧
            C a ∧ BCuMember Q e o A B s C a c

theorem byr_core (w : rw_marked Q e o f M D P) : BYrCore Q e o := by
  intro A B h hA hB mask nh
  refine ⟨fun _ _ closed pt free _ => byr_every w hA hB mask nh closed pt free,
    fun _ _ => byr_chain w hA hB mask nh,?_⟩
  intro s C F pick p q two three
  obtain ⟨G,i,n,marks,path,ie,pow⟩ := byr_count w hA hB mask nh two three pick
  obtain ⟨sub,inside,pair,members⟩ := byr_marks w marks
  have live := byr_chain w hA hB mask nh (bv_forget w pick).1
  refine ⟨G,i,n,marks,path,ie,pow,sub,pair,?_⟩
  intro a c hit
  have pt := bcu_points w path a c hit
  exact ⟨pt,live a c (inside a c hit) pt,inside a c hit,members a c hit⟩

theorem byr_direct (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L f, Origin Q o ∧ rax_solution Q e K L ∧
      (BYrCore Q e o) ∧
      hs_member K L (BYrCore Q e o) ∧
      ∃ M D P, rw_marked Q e o f M D P ∧
        (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
        (∀ x y z, L x y z ↔ ac_partner Q e o x y z) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := byr_core w
  exact ⟨o,_,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof,_,_,_,w,kc,lc⟩

#print axioms BYrCore
#print axioms byr_core
#print axioms byr_direct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
