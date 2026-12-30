import BZaExchange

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

theorem bza_transfer (w : rw_marked Q e o f M D P)
    (law : ∀ i a, rc_count Q e o i → F i a → G i a)
    (read : BYzSum Q e o p F a) (ab : SameRow Q a b) : BYzSum Q e o p G b := by
  refine read (fun j u => ∀ v, SameRow Q u v → BYzSum Q e o j G v)
    (fun _ _ jo uo _ uv => byz_start jo (am_trans (am_rev uv) uo)) ?_ b ab
  intro i j u v hi old ij step t vt
  obtain ⟨div,r,⟨x,xj,xr⟩,ur⟩ :=
    step.resolve_right (fun no => no.1 (cd_zero w (rc_succ hi ij) am_refl))
  have hx := count_move w hi (rc_injective w ij xj am_refl)
  exact bo_next hi (old u am_refl) ij
    (.inl ⟨div,r,⟨x,xj,law x r hx xr⟩,(ag_rows w am_refl am_refl vt).mp ur⟩)

/-- Expand one factor of a product of traces and retain the same total. -/
theorem bza_expand (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (law : BZaAcross Q e o p F₅) (data : BZaRows Q e o p G₄)
    (eq : ∀ a b c d s t, Whole Q e o a → Whole Q e o b → Whole Q e o c → Whole Q e o d →
      BYzSum Q e o p (F₅ a b c d) s → G₄ a b c d t → SameRow Q s t)
    (read : BZaSum Q e o p G₄ t) :
    BYzSum Q e o p (fun i => BZaSum Q e o p (fun a b c d => F₅ a b c d i)) t := by
  obtain ⟨s,left⟩ := byz_exist w (bza_out w hp law) hp.1
  exact bza_transfer w (fun _ _ _ h => h) left (bza_exchange w hp law data eq left read)

#print axioms bza_transfer
#print axioms bza_expand
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
