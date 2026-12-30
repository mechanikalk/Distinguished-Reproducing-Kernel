import BYtPair
import BYtFold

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

/-- The frequency saving and the two scans use the same excluded
    primes. Neither requires a decision on independence or fading. -/
def BYtCore (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    ∃ t, rc_count Q e o t ∧ ¬ SameRow Q t o ∧
      (∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧
      ∀ a x y j u v b, rc_count Q e o a → ¬ SameRow Q a o →
        BODiv Q e o (BPgUnit Q e o t) a x → BSmSize Q e o G a y →
        IntrinsicSum Q x e j → am_mul Q e o j y u → am_mul Q e o j u v →
        am_mul Q e o k a b → Within Q e o v b) ∧
      (∀ d, rc_count Q e o d → ¬ SameRow Q d o → BYtBound Q e o t d G) ∧
      ∀ l F x y z a b c j d, BVList Q e o A B l F →
        BUPoint Q e o A B x y → BVFresh Q F x → ¬ SameRow Q y o → IntrinsicSum Q y z o →
        BUPoint Q e o A B a b → BVFresh Q F a → ¬ SameRow Q b o → IntrinsicSum Q b c o →
        ¬ SameRow Q x a → IntrinsicSum Q e e j → IntrinsicSum Q j j d →
        ∃ r, BYtPair Q e o A B t d r F x y z a b c

theorem byt_core (w : rw_marked Q e o f M D P) : BYtCore Q e o := by
  intro A B h hA hB mask nh i G path
  obtain ⟨t,ht,nt,cost,bound⟩ := byt_fold w hA hB mask nh path
  refine ⟨t,ht,nt,cost,bound,?_⟩
  intro l F x y z a b c j d list pt fresh ny neg other away nb rev ne two four
  exact byt_pair w hA hB list pt fresh ny neg other away nb rev ne ht nt two four

theorem byt_direct (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L f, Origin Q o ∧ rax_solution Q e K L ∧
      (BYtCore Q e o) ∧
      hs_member K L (BYtCore Q e o) ∧
      ∃ M D P, rw_marked Q e o f M D P ∧
        (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
        (∀ x y z, L x y z ↔ ac_partner Q e o x y z) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := byt_core w
  exact ⟨o,_,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof,_,_,_,w,kc,lc⟩

#print axioms BYtCore
#print axioms byt_core
#print axioms byt_direct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
