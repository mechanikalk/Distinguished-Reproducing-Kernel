import BYgChain
import BYgFixed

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

/-- One reading supplies all the finite bounds. The actual comparison
    at chain length i is the case n = i of the rank clause. -/
def BYgCore (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    (∀ b, rc_count Q e o b → BVOutside Q e o (fun p => ∃ m r c, Within Q e o b r ∧
      ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → BYgGrid Q e o A B h i G p m r c)) ∧
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      (∀ p m r c, BYgGrid Q e o A B h i G p m r c →
        (∀ j H, BORepeat Q e o (BUCoeff Q e o A B h) j H → BYgGrid Q e o A B h j H p m r c) ∧
        ∀ C J k, BYgGain Q e o r c k (BYePoint Q e o p m (BBHit Q e o f K L A B p)) C J ↔
          ∀ n d, rc_count Q e o n → IntrinsicSum Q n k d →
            BYgPack Q e o r (BUPoint Q e o A B) C n → BYgPack Q e o r (BUPoint Q e o A B) J d) ∧
      (∀ j H, BORepeat Q e o (BUCoeff Q e o A B h) j H → ∀ test,
        BYgOften Q e o f K L A B h i G test ↔ BYgOften Q e o f K L A B h j H test) ∧
      (∀ n, (∃ C, BYgChain Q e o f K L A B h i G n C) ↔ BUIndependent Q e o A B n) ∧
      (∀ n C j H, BORepeat Q e o (BUCoeff Q e o A B h) j H →
        (BYgChain Q e o f K L A B h i G n C ↔ BYgChain Q e o f K L A B h j H n C)) ∧
      (∀ C x, BYgOften Q e o f K L A B h i G (BYgOne Q e o C x) ↔
        BULive Q e o A B x ∧ ¬ BZkBox Q e o A B C x) ∧
      ∀ C y z, BYgStep Q e o f K L A B h i G C y →
        (BYgOften Q e o f K L A B h i G (BYgPair Q e o C y z e e) ↔
         ∀ k l, rc_count Q e o k → IntrinsicSum Q k e l →
           BYgLate Q e o f K L A B h (BYgPair Q e o C y z k l))

theorem byg_core (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) : BYgCore Q e o f K L := by
  intro A B h hA hB mask nh
  refine ⟨fun _ => byg_supply w kc lc hA hB mask nh,?_⟩
  intro i G path
  exact ⟨fun _ _ _ _ grid =>
      ⟨fun _ _ => byg_fixed w kc lc mask path grid,fun _ _ _ => byg_plain w kc lc mask path grid⟩,
    fun _ _ other => byg_transfer w kc lc mask path other,
    fun _ => byg_rank w kc lc hA hB mask nh path,
    fun _ _ _ _ other => (byg_chain w kc lc hA hB mask nh path).trans
      (byg_chain w kc lc hA hB mask nh other).symm,
    fun _ _ => byg_fresh w kc lc hA hB mask nh path,
    fun _ _ _ => byg_scale w kc lc hA hB mask nh path⟩

/-- The locked input. Record the result only after constructing it. -/
theorem byg_direct (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L f, Origin Q o ∧ rax_solution Q e K L ∧
      (BYgCore Q e o f K L) ∧
      hs_member K L (BYgCore Q e o f K L) ∧
      ∃ M D P, rw_marked Q e o f M D P ∧
        (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
        (∀ x y z, L x y z ↔ ac_partner Q e o x y z) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := byg_core w kc lc
  exact ⟨o,_,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof,_,_,_,w,kc,lc⟩

#print axioms BYgCore
#print axioms byg_core
#print axioms byg_direct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
