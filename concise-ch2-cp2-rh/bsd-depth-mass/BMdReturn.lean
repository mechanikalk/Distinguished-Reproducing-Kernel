import BMdRank
import BMdBand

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

/-- Growth for all layers, its consequences for the same signed
    reading and its intersection with the prescribed span tests. -/
def BMdResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BPyResult Q e o K L ∧
  ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    (∀ b E, rc_count Q e o b → ¬ SameRow Q b o → rc_count Q e o E →
      ∃ k t p, rc_count Q e o k ∧ ¬ SameRow Q k o ∧
        rc_count Q e o t ∧ ¬ SameRow Q t o ∧ IntrinsicSum Q e e p ∧
        ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → Within Q e o i E →
          BMdGrowth Q e o G k ∧ BMdGrowth Q e o (BSpRough Q e o b G) k ∧
          (BOThin Q e o G → BClOften Q e o G t p ∧
            BClOften Q e o (BSpRough Q e o b G) t p)) ∧
    (∀ E p, rc_count Q e o E → CountPrime Q e o p →
      BPyBand Q e o (BUCoeff Q e o A B h) E p →
      ∃ u v, rc_count Q e o u ∧ ¬ SameRow Q u o ∧ rc_count Q e o v ∧ ¬ SameRow Q v o ∧
        ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → Within Q e o i E →
          BClOften Q e o G u v) ∧
    (∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → BOThin Q e o G →
      ∀ U', BVOutside Q e o U' → ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
        ∃ p k d y, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧
          rpow_at Q e o p k d ∧ ¬ SameRow Q k o ∧ G d y ∧ Smaller Q e o y o ∧ U' p) ∧
    ∀ i, (BMdRun Q e o A B h i → BUIndependent Q e o A B i) ∧
      (BOFades Q e o (BUCoeff Q e o A B h) i →
        (BUIndependent Q e o A B i ↔ BMdRun Q e o A B h i))

theorem bmd_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BMdResult Q e o K L := by
  refine ⟨bpy_result w sol ee kc lc,?_⟩
  intro A B hA hB h mask nh
  exact ⟨fun _ _ => bmd_common w hA hB mask nh,
    fun _ _ => bmd_band w hA hB mask nh,
    fun _ _ path thin _ good _ => bmd_negative w hA hB mask nh path thin good,
    fun _ => ⟨bmd_chain w hA hB mask nh,bmd_rank w hA hB mask nh⟩⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bmd_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BMdResult Q e o K L ∧ hs_member K L (BMdResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bmd_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BMdResult
#print axioms bmd_result
#print axioms bmd_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
