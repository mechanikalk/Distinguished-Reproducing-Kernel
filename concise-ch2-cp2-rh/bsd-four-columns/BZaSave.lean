import BZaQuartic
import BZaSmall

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

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

variable {F₅ G₅ : X → X → X → X → X → X → Prop}

variable {C' D' t₁ s₁ i₁ j₁ u₁ v₁ : X}
variable {P₄ R₄ S₄ T₄ U₄ V₄ : X → X → X → X → X → Prop}

/-- Choose the cutoff before the prime, with no restriction on A. -/
theorem bza_save (w : rw_marked Q e o f M D P) (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (hr : rc_count Q e o r) :
    ∃ T, rc_count Q e o T ∧ ∀ p a, CountPrime Q e o p → ¬ CountDvd Q e o p h →
      Within Q e o T p → BUCoeff Q e o A B h p a →
      ∃ c d j, rc_count Q e o c ∧ Box Q e o a c ∧ IntrinsicSum Q c e d ∧
        am_mul Q e o r d j ∧ Within Q e o j p := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨T,hT,law⟩ := bza_small w hr
  refine ⟨T,hT,?_⟩
  intro p a hp keep Tp ab
  have ha := (bu_reading w hA hB mask).1.2.1 p a hp.1 hp.2.1 ab
  obtain ⟨b,aa,_⟩ := am_total w (am_star_axis w (whole_real w ha)) a
  have hb := whole_square w ha aa
  obtain ⟨v,_,bb⟩ := cd_mul w hb hb
  obtain ⟨u,two⟩ := add e e
  obtain ⟨g,three⟩ := add u e
  obtain ⟨k,four⟩ := add u u
  have hu := rc_succ (count_one w) two
  have hk := count_add w hu hu four
  obtain ⟨q,hq,twelve⟩ := cd_mul w hk (rc_succ hu three)
  obtain ⟨z,hz,forty⟩ := cd_mul w hk hq
  obtain ⟨i,hi,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨c,hc,pi⟩ := cd_mul w hp.1 hi
  obtain ⟨m,_,mp⟩ := cd_mul w hz hc
  exact law p a b v u g k q z i c m hp Tp ha aa bb two three four twelve forty pp pi mp
    (bza_quartic w hp hA hB mask keep ab aa bb two three four twelve forty pp pi mp)

#print axioms bza_save
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
