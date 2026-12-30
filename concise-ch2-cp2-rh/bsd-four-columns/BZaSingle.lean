import BZaFixed
import BZaCancel
import BZaSeparate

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

def BZaFour (Q : X → X → Prop) (e o p x y z i : X) : X → X → X → X → X → Prop :=
  BZaTimes Q e o (BZaTimes Q e o (BZaCol Q e o p x) (BZaCol Q e o p y))
    (BZaTimes Q e o (BZaCol Q e o p z) (BZaCol Q e o p i))

/-- The last column occurs once. Translate the four entries by
    t times (X−x)(X−y)(X−z). The other three columns do not move. -/
theorem bza_singleton (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : rc_count Q e o x) (xp : Smaller Q e o x p)
    (hy : rc_count Q e o y) (yp : Smaller Q e o y p)
    (hz : rc_count Q e o z) (zp : Smaller Q e o z p)
    (hi : rc_count Q e o i) (ip : Smaller Q e o i p)
    (ix : ¬ SameRow Q i x) (iy : ¬ SameRow Q i y) (iz : ¬ SameRow Q i z)
    (read : BZaSum Q e o p (BZaFour Q e o p x y z i) s) : SameRow Q s o := by
  obtain ⟨A,B,C,D,k,hA,hB,hC,hD,_,nk,eval,zero⟩ :=
    bza_separate w hp hx xp hy yp hz zp hi ip ix iy iz
  have fixX := bza_still w hp hA hB hC hD hx (fun _ => zero x _ hx (.inl am_refl))
  have fixY := bza_still w hp hA hB hC hD hy (fun _ => zero y _ hy (.inr (.inl am_refl)))
  have fixZ := bza_still w hp hA hB hC hD hz (fun _ => zero z _ hz (.inr (.inr am_refl)))
  have xy := bza_times w (bza_value w hp hx) (bza_value w hp hy)
  have zi := bza_times w (bza_value w hp hz) (bza_value w hp hi)
  refine bza_cancel w hp hA hB hC hD (bza_times w xy zi) ?_ read
  intro a b c d u ha hb hc hd along
  refine bza_drop w hp hA hB hC hD xy zi (bza_join w fixX fixY) ha hb hc hd ?_ along
  intro v rest
  exact bza_drop w hp hA hB hC hD (bza_value w hp hz) (bza_value w hp hi) fixZ ha hb hc hd
    (fun _ => bza_line w hp ha hb hc hd hA hB hC hD hi eval nk) rest

#print axioms BZaFour
#print axioms bza_singleton
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
