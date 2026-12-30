import BFrGrid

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
variable {E₀ : X → Prop}

/-- The two bounds use one endpoint on the same layer. A single
    loss also persists through all earlier depths at the original cut. -/
def BFrResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BPfResult Q e o K L ∧
  ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
      ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      ((∃ d x, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ G d x ∧ Smaller Q e o x o) ↔
        ∃ u v, rc_count Q e o u ∧ ¬ SameRow Q u o ∧ rc_count Q e o v ∧
          ¬ SameRow Q v o ∧ BClOften Q e o G u v) ∧
      (∀ m a x c, rc_count Q e o m → ¬ SameRow Q m o →
        BClLoss Q e o G m a x c → ¬ SameRow Q c o →
        ∀ j H, BORepeat Q e o (BUCoeff Q e o A B h) j H → Within Q e o j i →
        (∀ a x c, BClLoss Q e o H m a x c → ¬ SameRow Q c o) ∧
        ∃ u v, rc_count Q e o u ∧ ¬ SameRow Q u o ∧ rc_count Q e o v ∧
          ¬ SameRow Q v o ∧ BClOften Q e o H u v) ∧
      ∀ p N a s b t J E l q, CountPrime Q e o p → ¬ CountDvd Q e o p h →
        BUCount Q e o A B p N → IntrinsicSum Q e p a → IntrinsicSum Q a i s →
        rc_count Q e o b → IntrinsicSum Q N b t → Within Q e o s t →
        am_mul Q e o i i J → am_mul Q e o b b E → IntrinsicSum Q J E l →
        Smaller Q e o l p → am_mul Q e o p p q →
        ∀ j H, BORepeat Q e o (BUCoeff Q e o A B h) j H → Within Q e o j i →
        (∀ a x c, BClLoss Q e o H q a x c → ¬ SameRow Q c o) ∧
        ∃ u v, rc_count Q e o u ∧ ¬ SameRow Q u o ∧ rc_count Q e o v ∧
          ¬ SameRow Q v o ∧ BClOften Q e o H u v

theorem bfr_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BFrResult Q e o K L := by
  refine ⟨bpf_result w sol ee kc lc,?_⟩
  intro A B hA hB h mask nh i G path
  refine ⟨bfr_fraction w hA hB mask nh path,?_,?_⟩
  · intro m a x c hm nm loss nc j H earlier ji
    exact bfr_earlier w hA hB mask nh path hm nm loss nc earlier ji
  intro p N a s b t J E l q hp keep grid ep ai hb Nb st ii bb JE small pp
  exact bfr_grid w hA hB mask nh path hp keep grid ep ai hb Nb st ii bb JE small pp

/-- The locked input. Record the result only after constructing it. -/
theorem bfr_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BFrResult Q e o K L ∧ hs_member K L (BFrResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bfr_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BFrResult
#print axioms bfr_result
#print axioms bfr_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
