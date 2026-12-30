import BYmPass
import RHPolarSelection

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

/-- The gain is uniform across rows. A test with one correction controls
    every correction at the same depth and endpoint, with a single loss of two. -/
def BYmCore (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ a, rc_count Q e o a → ¬ SameRow Q a o → ∃ b, rc_count Q e o b ∧ BYmGain Q e o a b) ∧
  (∀ G, BOData Q e o G → ∀ i, rc_count Q e o i →
    (BOThin Q e o G ↔ BYmEvery Q e o G i) ∧
    ∀ m p j b, rc_count Q e o m → IntrinsicSum Q e e p → am_mul Q e o p m j →
      rc_count Q e o b → BYmFit Q e o G i j b →
      ∃ d, rc_count Q e o d ∧ ∀ n x, rc_count Q e o n → ¬ SameRow Q n o →
        Within Q e o d n → BOTotal Q e o G n x →
        BEBox Q e o m e n x ∧
        ∀ v t, BYmError Q e o G i n t → IntrinsicSum Q v t x → BEBox Q e o m e n v) ∧
  ∀ F, BOData Q e o F → F e e → ∀ i G, BORepeat Q e o F i G → BBFactors Q e o G →
    (BOThin Q e o G ↔ BYmPass Q e o F G) ∧
    ∀ n r, rc_count Q e o n → BYlCut Q e o n r →
      (∃ v, BYmRead Q e o F G n r v) ∧ ∀ v, BYmRead Q e o F G n r v →
        ∃ u t, BYlPart Q e o G n r u ∧ am_mul Q e o i u t ∧ BYmError Q e o G i n t ∧
          ∀ x, BOTotal Q e o G n x → IntrinsicSum Q v t x

theorem bym_core (w : rw_marked Q e o f M D P) : BYmCore Q e o := by
  refine ⟨fun _ => bym_gain w,?_,?_⟩
  · intro G data i hi
    exact ⟨bym_every w data hi,fun _ _ _ _ => bym_limit w data hi⟩
  intro F src one i G path fac
  exact ⟨bym_pass w src one path fac,fun _ _ => bym_restore w src one path fac⟩

theorem bym_direct (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L f, Origin Q o ∧ rax_solution Q e K L ∧
      (BYmCore Q e o) ∧
      hs_member K L (BYmCore Q e o) ∧
      ∃ M D P, rw_marked Q e o f M D P ∧
        (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
        (∀ x y z, L x y z ↔ ac_partner Q e o x y z) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bym_core w
  exact ⟨o,_,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof,_,_,_,w,kc,lc⟩

#print axioms BYmCore
#print axioms bym_core
#print axioms bym_direct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
