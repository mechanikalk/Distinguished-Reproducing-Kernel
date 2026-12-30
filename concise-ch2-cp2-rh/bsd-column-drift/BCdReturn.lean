import BCdDirect
import BCdForced
import BCdThin
import BCdMixed
import BWyReturn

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

/-- For the same layer and exclusion, record the complementary totals
    on the remaining indices and the decrease forced by two fades. -/
def BCdCore (Q : X → X → Prop) (e o : X) : Prop :=
  BCdDrift Q e o ∧
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    ∃ s, rc_count Q e o s ∧ ¬ SameRow Q s o ∧
    ∀ t, rc_count Q e o t → ¬ SameRow Q t o → CountDvd Q e o s t →
    (∀ d x y, rc_count Q e o d → ¬ SameRow Q d o →
      BFsKeep Q o (fun m => ¬ BNpPower Q e o m) (BSpRough Q e o t G) d x →
      BFsKeep Q o (fun m => ¬ BNpPower Q e o m) (BSpRough Q e o t (BODiv Q e o G)) d y →
      ¬ SameRow Q x y → BSpAvoid Q e o t d ∧
      ∃ p q, CountPrime Q e o p ∧ CountPrime Q e o q ∧ ¬ SameRow Q p q ∧
        CountDvd Q e o p d ∧ CountDvd Q e o q d) ∧
    (∀ n, rc_count Q e o n → (∃ r, BCdRest Q e o t G n r) ∧
      ∃ r, BCdRest Q e o t (BODiv Q e o G) n r) ∧
    (∀ k, rc_count Q e o k → ∃ b, rc_count Q e o b ∧
      ∀ n x y u z p, rc_count Q e o n → Within Q e o b n →
        BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t G))) n x →
        BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o G)))) n y →
        am_mul Q e o n n u → am_mul Q e o k u z → IntrinsicSum Q x z p → Within Q e o p y) ∧
    (BOThin Q e o (BODiv Q e o G) → BOThin Q e o (BODiv Q e o (BODiv Q e o G)) →
    ∀ k, rc_count Q e o k →
    ∃ b, rc_count Q e o b ∧ ∀ n r s u z p, rc_count Q e o n → Within Q e o b n →
      BCdRest Q e o t G n r → BCdRest Q e o t (BODiv Q e o G) n s →
      am_mul Q e o n n u → am_mul Q e o k u z → IntrinsicSum Q s z p →
      Within Q e o p r)

theorem bcd_result (w : rw_marked Q e o f M D P) (drift : BCdDrift Q e o) : BCdCore Q e o := by
  refine ⟨drift,?_⟩
  intro A B h hA hB mask nh i G path
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  obtain ⟨g,s,_,_,hs,ns,rule⟩ := drift A B h hA hB mask nh i G path
  refine ⟨s,hs,ns,?_⟩
  intro t ht nt st
  have growth := (rule t ht nt st).2
  have one : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  obtain ⟨j,ij⟩ := (an_group w).reversible.toProbeSum.total i e
  exact ⟨fun _ _ _ => bcd_mixed w data (bk_unit w one path),
    fun _ hn => ⟨bcd_rest w data ht nt hn,bcd_rest w (bo_repeat_data w data) ht nt hn⟩,
    growth,fun thin next _ => bcd_forced w data (bo_repeat_data w data) ht nt growth
      (bcd_thin w hA hB mask path ht nt thin)
      (bcd_thin w hA hB mask (bo_more path ij) ht nt next)⟩

/-- Keep the earlier results on the same unit, origin and tables. -/
def BCdResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BWyResult Q e o K L ∧ BCdCore Q e o

/-- The locked input. Record the result only after constructing it. -/
theorem bcd_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BCdResult Q e o K L ∧ hs_member K L (BCdResult Q e o K L) := by
  obtain ⟨unit,all⟩ := bcd_direct given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨o,K,L,origin,sol,bound,_,_,_,_,_,w,kc,lc⟩ := all e ee
  have proof : BCdResult Q e o K L :=
    ⟨⟨⟨⟨blo_result w sol ee kc lc,bdr_result w⟩,blj_result w (fun _ _ _ _ => blj_prime w)⟩,
      bwy_result w (bwy_bound w)⟩,bcd_result w bound⟩
  exact ⟨o,K,L,origin,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BCdCore
#print axioms bcd_result
#print axioms BCdResult
#print axioms bcd_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
