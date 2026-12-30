import BWyStep
import BWyTransferCut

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

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Starting from any requested exclusion, enlarge it once for all
    endpoints and clearings of the comparison. -/
def BWyBound (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i G j, BORepeat Q e o (BUCoeff Q e o A B h) i G → IntrinsicSum Q i e j →
    ∀ s, rc_count Q e o s → ¬ SameRow Q s o →
    ∃ t, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ CountDvd Q e o s t ∧
    ∀ n m l x y a b c z, rc_count Q e o n → ¬ SameRow Q n o →
      am_mul Q e o n n m → rc_count Q e o l → ¬ SameRow Q l o → BACovers Q e o m l →
      BOScan Q e o (BACharge Q e o (BNpOnly Q e o (BSpRough Q e o t G)) l) o n x →
      BOScan Q e o (BACharge Q e o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o G))) l) o m y →
      IntrinsicSum Q y y a → IntrinsicSum Q a y b → am_mul Q e o j l c →
      IntrinsicSum Q b c z → Within Q e o x z

theorem bwy_bound (w : rw_marked Q e o f M D P) : BWyBound Q e o := by
  intro A B h hA hB mask nh i G j path ij s hs ns
  have hi := (bo_layer w (bu_reading w hA hB mask).1 path).1
  obtain ⟨r,k,t,two,hr,cut,rj,ht,nt,st,big⟩ :=
    bwy_transfer_cut w hA hB mask nh (rc_succ hi ij) hs ns
  exact ⟨t,ht,nt,st,bwy_step w hA hB mask path ij hr cut ht nt two rj big⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bwy_direct (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BWyBound Q e o ∧ hs_member K L (BWyBound Q e o) ∧
      ∃ f M D P, rw_marked Q e o f M D P ∧
        (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
        (∀ x y z, L x y z ↔ ac_partner Q e o x y z) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof : BWyBound Q e o := bwy_bound w
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof,_,_,_,_,w,kc,lc⟩

#print axioms BWyBound
#print axioms bwy_bound
#print axioms bwy_direct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
