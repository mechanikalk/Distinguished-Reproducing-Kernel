import HWExample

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

/-- Construct a double for every nonempty order before asking for a
    zero. At a zero the unit test and the arithmetic columns select
    the same total mass for the two distinct signed components. -/
theorem hw_return (given : (∃ x y, Q x y) ∧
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
        (∀ q C, HVSequence Q e o i q C → HVArithmetic Q e o C ∧
          ((q = e ∧ C = HVId e o) ∨
           ∃ (W : X → X → X → (X → X → X → Prop) → Prop)
             (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
             (A B : X → X → (α → X) → (α → X) → Prop),
             HVCopy Q e o K L i q C W I F ι A B) ∧
          ∀ (W : X → X → X → (X → X → X → Prop) → Prop)
            (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
            (A B : X → X → (α → X) → (α → X) → Prop),
            HVCopy Q e o K L i q C W I F ι A B →
              HVLaw Q e o K L i q C W I F ι A ∧
              (∃ J H N, HQTwin Q e o I F ι A J H N) ∧
              ∀ J H N, HQTwin Q e o I F ι A J H N →
                ∀ z, Aligned Q e z → ∀ u a v b a₁ b₁ a₂ b₂ t,
                C z z u a v b a₁ b₁ a₂ b₂ → IntrinsicSum Q u b o → IntrinsicSum Q a₁ b₂ t →
                ∃ s, HWZero Q e o i I F ι A J H N z q v t s) ∧
        (∀ z, Aligned Q e z → ∀ q t,
          HVCoefficient Q e o i z q o t ↔ ∃ v s, HWRoot Q e o K L i q z v t s) ∧
        (∀ d z, am_mul Q e o d d z → ∀ q,
          ProbeTrace Q e o K L i d q o ↔ ∃ t v s, HWRoot Q e o K L i q z v t s) ∧
        HWExample Q e o K L i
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
  refine ⟨?_,fun _ rz _ _ => hw_found w k' l' hi rz,?_,hw_example w k' l' hi⟩
  · intro q C seq
    refine ⟨hv_arithmetic w seq,hv_copy w hi k' l' seq,?_⟩
    intro W α I F ι A B copy
    refine ⟨hv_law w hi k' l' seq copy,hq_twin w copy.1,?_⟩
    intro J H N twin z rz u a v b a₁ b₁ a₂ b₂ t path zero coeff
    exact hw_zero w k' l' hi seq copy twin rz path zero coeff
  intro d z dd q
  have rz := am_closed w dd (ad_axis w dd)
  refine (hv_trace w hi k' l' dd).trans ⟨?_,?_⟩
  · rintro ⟨t,hit⟩
    exact ⟨t,(hw_found w k' l' hi rz).mp hit⟩
  rintro ⟨t,hit⟩
  exact ⟨t,(hw_found w k' l' hi rz).mpr hit⟩

theorem hw_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i : X),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ Turn Q e o i ∧ HWExample Q e o K L i := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,pair,⟨⟨i,hi⟩,law⟩,_⟩ := (hw_return (polar_recover sol ee)).2 e ee
  exact ⟨X,Q,e,o,K,L,i,ee,origin,pair,hi,(law i hi).2.2.2⟩

#print axioms hw_return
#print axioms hw_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
