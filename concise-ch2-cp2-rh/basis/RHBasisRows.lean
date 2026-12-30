import RHBasisSuccessor

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c a' b' c' d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W : X → X → Prop} {I J N : X → Prop}
variable {F G H : (X → X → Prop) → X → Prop}

variable {α β γ δ ρ σ τ ε θ ν μ ξ η φ ψ χ : X}

/-- The four inputs of the coefficient equation exist at every
    count. The shifted coefficient at zero is zero. For any names
    for the four values, the recurrence has a witnessed equality. -/
theorem basis_rows (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hl : rc_count Q e o l) (lm : IntrinsicSum Q l e m) (mn : IntrinsicSum Q m e n)
    (nr : IntrinsicSum Q n e r) (bal : BasisBalance Q e o n α β γ δ)
    (ha : rc_count Q e o α) (hb : rc_count Q e o β)
    (hc : rc_count Q e o γ) (hd : rc_count Q e o δ) :
    ∀ j, rc_count Q e o j →
    (∃ x y z c, BasisScaled Q e o n j x ∧ BasisScaled Q e o m j y ∧ BasisScaled Q e o l j z ∧
      ((j = o ∧ c = o) ∨ ∃ i, rc_count Q e o i ∧ IntrinsicSum Q i e j ∧ BasisScaled Q e o m i c)) ∧
    ∀ x y z c, BasisScaled Q e o n j x → BasisScaled Q e o m j y →
      BasisScaled Q e o l j z →
      ((j = o ∧ c = o) ∨ ∃ i, rc_count Q e o i ∧ IntrinsicSum Q i e j ∧ BasisScaled Q e o m i c) →
      ∃ ρ σ τ ε θ, am_mul Q e o α x ρ ∧ am_mul Q e o β y σ ∧
        am_mul Q e o γ z τ ∧ am_mul Q e o δ c ε ∧
        IntrinsicSum Q ρ τ θ ∧ IntrinsicSum Q θ ε σ := by
  have hm := rc_succ hl lm
  have hn := rc_succ hm mn
  intro j hj
  constructor
  · obtain ⟨x,hx⟩ := basis_scaled_total w pin hn hj
    obtain ⟨y,hy⟩ := basis_scaled_total w pin hm hj
    obtain ⟨z,hz⟩ := basis_scaled_total w pin hl hj
    rcases rc_cases hj with jo|⟨i,hi,ij⟩
    · exact ⟨x,y,z,o,hx,hy,hz,.inl ⟨pin (rw_exact pin (am_null w)) jo,rfl⟩⟩
    obtain ⟨c,hc'⟩ := basis_scaled_total w pin hm hi
    exact ⟨x,y,z,c,hx,hy,hz,.inr ⟨i,hi,ij,hc'⟩⟩
  intro x y z c high mid low prev
  obtain ⟨ρ,ax,_⟩ := am_total w (am_star_axis w (rc_self w ha)) x
  obtain ⟨σ,by',_⟩ := am_total w (am_star_axis w (rc_self w hb)) y
  obtain ⟨τ,cz,_⟩ := am_total w (am_star_axis w (rc_self w hc)) z
  rcases prev with ⟨jz,co⟩|⟨i,hi,ij,prior⟩
  · subst j
    subst c
    have xr := basis_scaled_zero w pin hn nr high
    have yn := basis_scaled_zero w pin hm mn mid
    have zm := basis_scaled_zero w pin hl lm low
    subst x
    subst y
    subst z
    exact ⟨ρ,σ,τ,o,σ,ax,by',cz,am_zero_right w (am_star_axis w (rc_self w hd)),
      basis_constant w bal mn nr ax by' cz,
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) σ).2⟩
  obtain ⟨ε,dc,_⟩ := am_total w (am_star_axis w (rc_self w hd)) c
  obtain ⟨θ,rt⟩ := (an_group w).reversible.toProbeSum.total ρ τ
  exact ⟨ρ,σ,τ,ε,θ,ax,by',cz,dc,rt,
    basis_successor w pin hl lm mn bal hi ij high mid low prior ax by' cz dc rt⟩

#print axioms basis_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
