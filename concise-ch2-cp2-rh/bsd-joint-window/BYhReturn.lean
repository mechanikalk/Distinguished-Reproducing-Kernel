import BYgReturn
import BYhDirect
import BYhTogether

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

/-- Include the comparison to fading on the same equation and retain
    the preceding grid results on the selected faces. -/
def BYhResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BYgResult Q e o K L ∧ BYhCore Q e o ∧
    ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
      ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
        ∀ j H, Within Q e o i j → BORepeat Q e o (BUCoeff Q e o A B h) j H →
          BOFades Q e o (BUCoeff Q e o A B h) j → BYhWindow Q e o G ∧ BYhTogether Q e o G H

theorem byh_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BYhResult Q e o K L ∧ hs_member K L (BYhResult Q e o K L) := by
  obtain ⟨unit,all⟩ := byh_direct given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨o,K,L,f,origin,sol,core,_,_,_,_,w,kc,lc⟩ := all e ee
  have bound := bkr_across w (bkr_bounds w)
  have identity := bkr_identity w bound
  have previous := bvu_core w
  have example₀ := bxz_example w kc lc
  have inherited : BYgResult Q e o K L :=
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨blo_result w sol ee kc lc,bdr_result w⟩,blj_result w (fun _ _ _ _ => blj_prime w)⟩,
      bwy_result w (bwy_bound w)⟩,bcd_result w (bcd_drift w)⟩,identity,bkr_only w identity,bkr_result w bound⟩,
      bdv_core w,bdv_drop w bound⟩,previous,bvu_joint w previous⟩,bxw_core w⟩,bxq_core w,bxq_together w⟩,bxy_core w,bxy_joint w⟩,
      bxz_core w,example₀⟩,bya_core w,bya_example w example₀⟩,byb_core w,byb_joint w⟩,byc_core w,byc_joint w⟩,byd_core w,byd_joint w,
      byd_flat w (bcl_result w sol ee kc lc).2.1⟩,f,_,_,_,w,kc,lc,bye_core w sol ee kc lc⟩,byf_core w⟩,f,_,_,_,w,kc,lc,byg_core w kc lc,
      byg_demo w kc lc (broot_result w sol ee kc lc)⟩
  have proof : BYhResult Q e o K L := by
    refine ⟨inherited,core,?_⟩
    intro A B h hA hB mask nh i G path j H ij other fade
    exact ⟨byh_down w hA hB mask nh path ij fade,byh_together w hA hB mask nh path ij other fade⟩
  exact ⟨o,K,L,origin,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BYhResult
#print axioms byh_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
