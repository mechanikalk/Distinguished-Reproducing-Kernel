import BYjReturn
import BYkDirect
import BYkJoint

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

/-- The original equation with constant two cubed, starting at the empty pick. -/
def BYkStart (Q : X → X → Prop) (e o : X) : Prop :=
  ∃ n B h x y, IntrinsicSum Q e e n ∧ hs_cube Q e o n B ∧ Whole Q e o B ∧
    BUMask Q e o o B h ∧ ¬ SameRow Q h o ∧ BUPoint Q e o o B x y ∧
    BUFree Q e o o B (fun _ => False) x ∧
    BYkJoint Q e o o B h e (fun _ => False) (fun _ _ => False) (BUCoeff Q e o o B h) x

theorem byk_start (w : rw_marked Q e o f M D P) (start : BYjStart Q e o) :
    BYkStart Q e o := by
  obtain ⟨n,B,h,x,y,a,d,t,two,cube,hB,mask,nh,nn,xn,dt,na,pt,free,_⟩ := start
  have ij : IntrinsicSum Q o e e := an_swap w ((rc_add_zero w am_refl).mpr am_refl)
  have pick : BVPick Q e o o B o (fun _ => False) (fun _ _ => False) :=
    fun _ begin₀ _ => begin₀ o am_refl
  exact ⟨n,B,h,x,y,two,cube,hB,mask,nh,pt,free,
    byk_joint w (.inl (rc_null am_refl)) hB mask nh (bo_begin am_refl) ij pick ⟨y,pt⟩ free⟩

def BYkResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BYjResult Q e o K L ∧ BYkCore Q e o ∧ BYkStart Q e o ∧
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      ∀ j, IntrinsicSum Q i e j →
        ∀ C F x, BVPick Q e o A B i C F → BULive Q e o A B x → BUFree Q e o A B C x →
          BYkJoint Q e o A B h j C F G x

theorem byk_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BYkResult Q e o K L ∧ hs_member K L (BYkResult Q e o K L) := by
  obtain ⟨unit,all⟩ := byk_direct given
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
  have earlier : BYhResult Q e o K L := by
    refine ⟨inherited,byh_core w,?_⟩
    intro A B h hA hB mask nh i G path j H ij other fade
    exact ⟨byh_down w hA hB mask nh path ij fade,byh_together w hA hB mask nh path ij other fade⟩
  have old : BYiResult Q e o K L := by
    refine ⟨earlier,byi_core w,?_⟩
    intro A B h hA hB mask nh
    exact ⟨fun _ _ path _ => byi_layer w hA hB mask path,fun _ _ => byi_joint w hA hB mask nh⟩
  have previous₁ : BYjResult Q e o K L := by
    refine ⟨old,byj_core w,byj_start w (broot_result w sol ee kc lc),?_⟩
    intro A B h hA hB mask nh i G path j ij
    refine ⟨byj_layer w hA hB mask nh path ij,?_⟩
    intro C F x y pick pt free
    exact ⟨byj_picked w hA hB mask nh path ij pick pt free,
      fun ni => byj_pair w hA hB mask nh path ij pick ni pt free⟩
  have proof : BYkResult Q e o K L := by
    refine ⟨previous₁,core,byk_start w previous₁.2.2.1,?_⟩
    intro A B h hA hB mask nh i G path j ij C F x pick live free
    exact byk_joint w hA hB mask nh path ij pick live free
  exact ⟨o,K,L,origin,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BYkStart
#print axioms byk_start
#print axioms BYkResult
#print axioms byk_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
