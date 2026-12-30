import BZdSquare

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

/-- The mark count fixes the signed multiplier at the first power.
    All further contributions come from the actual square multiples. -/
def BZdCells (Q : X → X → Prop) (e o A B n p v u z : X) (F G : X → X → Prop) : Prop :=
  BOTotal Q e o (BFsKeep Q o (CountDvd Q e o p) (BFsKeep Q o (BFsInside Q e o u) G)) n z ∧
    ∃ c d a, BARead Q e o A B p F c d ∧ G p a ∧ IntrinsicSum Q c a p ∧
      BZdSquare Q e o n p v u a z G

theorem bzd_cells (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (one : G e e) (fac : BBFactors Q e o G)
    (marks : BZbMarks Q e o A B h r F G) (hn : rc_count Q e o n)
    (hp : CountPrime Q e o p) (hv : rc_count Q e o v) (fresh : ¬ CountDvd Q e o p v)
    (pv : am_mul Q e o p v u) (skip : ¬ CountDvd Q e o p r)
    (clean : BSpAvoid Q e o r v)
    (lost : BOTotal Q e o (BFsKeep Q o (CountDvd Q e o p) (BFsKeep Q o (BFsInside Q e o u) (BSpRough Q e o r G))) n z) :
    BZdCells Q e o A B n p v u z F G := by
  have clear : BSpAvoid Q e o r u := by
    intro q hq qu
    rcases count_euclid w hq hp.1 hv pv qu with qp|qv
    · have same := bhc_prime w hq hp qp
      exact fun qr => skip (cd_move w qr same am_refl)
    exact clean q hq qv
  have actual : BOTotal Q e o (BFsKeep Q o (CountDvd Q e o p) (BFsKeep Q o (BFsInside Q e o u) G)) n z := by
    refine bsx_scan ?_ lost
    intro _ _ obs
    refine bsx_scan ?_ obs
    rintro _ _ (⟨pd,read⟩|miss)
    · exact .inl ⟨pd,bzc_clean clear read⟩
    exact .inr miss
  obtain ⟨_,c,d,a,read,pa,ca,_⟩ := marks p hp skip
  exact ⟨actual,c,d,a,read,pa,ca,bzd_square w data one fac hn hp hv fresh pv pa actual⟩

#print axioms BZdCells
#print axioms bzd_cells
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
