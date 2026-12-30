import HXLift
import HXSeventh

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}
variable {α : Type} {I : α → Prop} {ι : α}
variable {F : (α → X → Prop) → X → Prop}
variable {A B : X → X → (α → X) → (α → X) → Prop}
variable {J : ((X → X → X) × α × α) → Prop}
variable {H : (((X → X → X) × α × α) → X → Prop) → X → Prop}
variable {N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))}
variable {Φ Ρ : ((X → X → X) × α × α) → X}
variable {C : X → X → X → X → X → X → X → X → X → X → Prop}
variable {U V Y Z S T : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))}
variable {a₁ b₁ a₂ b₂ : X}

/-- The trace coefficient is fixed before asking for a zero. At a
    zero, recover a signed lift and determine both component masses
    and the residual on every realization. -/
theorem hx_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      (∃ i, Turn Q e o i) ∧
      ∀ i, Turn Q e o i →
        (∀ z, Aligned Q e z → ∀ m t,
          HVCoefficient Q e o i z m o t ↔ ∃ v s h d, HWRoot Q e o K L i m z v t s ∧
            am_star Q e o h h ∧ am_mul Q e o i h d ∧ am_mul Q e o d d z ∧
            ProbeTrace Q e o K L i d m o) ∧
        (∀ p n, PrimeEquation Q e o i p → NormAt Q e o p n →
          ∀ a x, rpow_at Q e o p a x → ∀ m, Associate Q e o i x m → ∀ z,
          (Aligned Q e z → ∀ u j v b a₁ b₁ a₂ b₂ t,
            HVWalk Q e o i z m u j v b a₁ b₁ a₂ b₂ → IntrinsicSum Q a₁ b₂ t →
              am_mul Q e o a v t) ∧
          (∀ d, am_mul Q e o d d z → (ProbeTrace Q e o K L i d m o ↔
            ∃ v t s, HWRoot Q e o K L i m z v t s ∧ HXMass Q e o a v t s)) ∧
          ∀ v t s, HWRoot Q e o K L i m z v t s →
            HXMass Q e o a v t s ∧
            (∃ h d, am_star Q e o h h ∧ am_mul Q e o i h d ∧ am_mul Q e o d d z) ∧
            ∀ h d, Aligned Q e h → am_mul Q e o i h d → am_mul Q e o d d z →
              ∃ r y, HXVisible Q e o K L i m z a h v t s r y ∧
                IntrinsicSum Q r r s ∧ IntrinsicSum Q s y e ∧ ro_real_square Q e o y ∧
                (SameRow Q y o ↔ SameRow Q a e)) ∧
        HXSeventh Q e o K L i
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  refine ⟨turn_exists w,?_⟩
  intro i hi
  refine ⟨?_,?_,hx_seven w k' l' hi⟩
  · intro z rz m t
    constructor
    · intro coeff
      obtain ⟨v,s,root⟩ := (hw_found w k' l' hi rz).mp coeff
      obtain ⟨h,d,star,ih,dd⟩ := hx_lift w hi root
      exact ⟨v,s,h,d,root,star,ih,dd,(hv_trace w hi k' l' dd).mpr ⟨t,coeff⟩⟩
    rintro ⟨v,s,_,_,root,_⟩
    exact (hw_found w k' l' hi rz).mpr ⟨v,s,root⟩
  intro p n hp pn a x pow m xm z
  refine ⟨fun rz _ _ _ _ _ _ _ _ _ => hx_power w hi hp pn rz pow xm,
    fun _ dd => hx_trace w k' l' hi hp pn pow xm dd,?_⟩
  intro v t s root
  have mass := hx_mass w hi hp pn pow xm root
  exact ⟨mass,hx_lift w hi root,fun _ _ => hx_visible w root mass⟩

theorem hx_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i : X),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ Turn Q e o i ∧ HXSeventh Q e o K L i := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,pair,⟨⟨i,hi⟩,law⟩,_⟩ := (hx_return (polar_recover sol ee)).2 e ee
  exact ⟨X,Q,e,o,K,L,i,ee,origin,pair,hi,(law i hi).2.2⟩

#print axioms hx_return
#print axioms hx_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
