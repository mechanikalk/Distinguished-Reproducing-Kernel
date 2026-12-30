import BYzSquareBound
import BYzSmall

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

/-- The cutoff is fixed before choosing the prime or its reading. -/
theorem byz_save (w : rw_marked Q e o f M D P) (hB : Whole Q e o B)
    (mask : BUMask Q e o o B h) (hr : rc_count Q e o r) :
    ∃ T, rc_count Q e o T ∧ ∀ p a, CountPrime Q e o p → ¬ CountDvd Q e o p h →
      Within Q e o T p → BUCoeff Q e o o B h p a →
      ∃ c d j, rc_count Q e o c ∧ Box Q e o a c ∧ IntrinsicSum Q c e d ∧
        am_mul Q e o r d j ∧ Within Q e o j p := by
  have ho : Whole Q e o o := .inl (rc_null am_refl)
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨T,hT,law⟩ := byz_small w hr
  refine ⟨T,hT,?_⟩
  intro p a hp keep Tp ab
  have ha := (bu_reading w ho hB mask).1.2.1 p a hp.1 hp.2.1 ab
  obtain ⟨b,aa,_⟩ := am_total w (am_star_axis w (whole_real w ha)) a
  obtain ⟨u,two⟩ := add e e
  obtain ⟨v,three⟩ := add u e
  obtain ⟨k,six⟩ := add v v
  have hu := rc_succ (count_one w) two
  have hv := rc_succ hu three
  obtain ⟨l,hl,ku⟩ := cd_mul w (count_add w hv hv six) hu
  obtain ⟨m,_,lp⟩ := cd_mul w hl hp.1
  exact law p a b u v k l m hp Tp ha aa two three six ku lp
    (byz_square w hp hB mask keep ab aa two three six ku lp)

#print axioms byz_save
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
