import BYfReturn
import BYgDirect
import BYgDemo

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

/-- The inherited results and the new laws use the same tables.
    Membership is recorded after the proofs. -/
def BYgResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BYfResult Q e o K L ∧ ∃ f M D P, rw_marked Q e o f M D P ∧
    (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
    (∀ x y z, L x y z ↔ ac_partner Q e o x y z) ∧ BYgCore Q e o f K L ∧ BYgDemo Q e o f K L

theorem byg_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BYgResult Q e o K L ∧ hs_member K L (BYgResult Q e o K L) := by
  obtain ⟨unit,all⟩ := byg_direct given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨o,K,L,f,origin,sol,core,_,_,_,_,w,kc,lc⟩ := all e ee
  have bound := bkr_across w (bkr_bounds w)
  have identity := bkr_identity w bound
  have previous := bvu_core w
  have example₀ := bxz_example w kc lc
  have proof : BYgResult Q e o K L :=
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨blo_result w sol ee kc lc,bdr_result w⟩,blj_result w (fun _ _ _ _ => blj_prime w)⟩,
      bwy_result w (bwy_bound w)⟩,bcd_result w (bcd_drift w)⟩,identity,bkr_only w identity,bkr_result w bound⟩,
      bdv_core w,bdv_drop w bound⟩,previous,bvu_joint w previous⟩,bxw_core w⟩,bxq_core w,bxq_together w⟩,bxy_core w,bxy_joint w⟩,
      bxz_core w,example₀⟩,bya_core w,bya_example w example₀⟩,byb_core w,byb_joint w⟩,byc_core w,byc_joint w⟩,byd_core w,byd_joint w,
      byd_flat w (bcl_result w sol ee kc lc).2.1⟩,f,_,_,_,w,kc,lc,bye_core w sol ee kc lc⟩,byf_core w⟩,f,_,_,_,w,kc,lc,core,
      byg_demo w kc lc (broot_result w sol ee kc lc)⟩
  exact ⟨o,K,L,origin,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BYgResult
#print axioms byg_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
