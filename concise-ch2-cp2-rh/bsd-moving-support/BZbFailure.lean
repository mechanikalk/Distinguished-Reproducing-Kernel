import BZbLoss
import BZbUniform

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

/-- The multiplier is least in the recovered count order. Its tally
    exceeds g, and each of its prime factors is necessary. -/
def BZbFailure (Q : X → X → Prop) (e o m n r g : X) (G : X → X → Prop) : Prop :=
  ∃ t j u x k d b, BZbLeast Q e o m n r t G ∧ CountLength Q e o t j ∧ Smaller Q e o g j ∧
    am_mul Q e o r t u ∧ BOTotal Q e o (BFsKeep Q o (BFsInside Q e o u) G) n x ∧
    ¬ BEBox Q e o m e n x ∧ (SameRow Q k m ∨ IntrinsicSum Q m k o) ∧
    am_mul Q e o k x d ∧ am_mul Q e o n n b ∧ Smaller Q e o b d ∧
    BZbLoss Q e o m n r t u x k G

/-- At a sufficiently late failing endpoint, the first failure above
    any fixed support needs arbitrarily many distinct fresh directions.
    The same sign works simultaneously at every deletion. -/
theorem bzb_failure (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hr : rc_count Q e o r) (hg : rc_count Q e o g)
    (uniform : BZbUniform Q e o G r g)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) :
    ∃ B, rc_count Q e o B ∧ ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o B n →
      BOTotal Q e o G n x → ¬ BEBox Q e o m e n x → BZbFailure Q e o m n r g G := by
  obtain ⟨B,hB,all⟩ := uniform m hm nm
  refine ⟨B,hB,?_⟩
  intro n x hn nn Bn read miss
  obtain ⟨t,least⟩ := bzb_least w data hm hr hn nn read miss
  obtain ⟨u,y,rt,obs,bad⟩ := least.2.2.1
  obtain ⟨j,len⟩ := tally_exists w (length_weight w) least.1 least.2.1
  have hj := tally_output w (length_weight w) len
  have gj := (bds_bound w (.inl hj) hg).resolve_right
    (fun jg => bad ((all j hj jg t u len rt n y hn nn obs).2 Bn))
  obtain ⟨k,d,b,sign,ky,sq,high,loss⟩ := bzb_loss w data hm hr hn nn least rt obs bad
  exact ⟨t,j,u,y,k,d,b,least,len,gj,rt,obs,bad,sign,ky,sq,high,loss⟩

#print axioms BZbFailure
#print axioms bzb_failure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
