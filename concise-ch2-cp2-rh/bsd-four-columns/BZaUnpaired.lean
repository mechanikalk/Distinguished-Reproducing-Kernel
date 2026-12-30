import BZaUnpairedMove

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

/-- Without a pairing, one of the four labels occurs only once.
    Move that label to the last position and cancel on the same scan. -/
theorem bza_unpaired (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : rc_count Q e o x) (xp : Smaller Q e o x p)
    (hy : rc_count Q e o y) (yp : Smaller Q e o y p)
    (hz : rc_count Q e o z) (zp : Smaller Q e o z p)
    (hi : rc_count Q e o i) (ip : Smaller Q e o i p)
    (miss : ¬ BZaPair Q x y z i)
    (read : BZaSum Q e o p (BZaFour Q e o p x y z i) s) : SameRow Q s o := by
  have turn := bza_unpaired_turn w hp hz hi read
  have first : ¬ SameRow Q x z → ¬ SameRow Q x i → ¬ SameRow Q x y → SameRow Q s o :=
    fun xz xi xy => bza_singleton w hp hz zp hi ip hy yp hx xp xz xi xy
      (bza_unpaired_flip w hp hy turn)
  rcases hs_row_cases w i x with ix|nix
  · rcases hs_row_cases w x y with xy|nxy
    · have nzi : ¬ SameRow Q z i := fun zi => miss (.inl ⟨xy,zi⟩)
      exact bza_singleton w hp hx xp hy yp hi ip hz zp
        (fun zx => nzi (am_trans zx (am_rev ix)))
        (fun zy => nzi (am_trans zy (am_rev (am_trans ix xy)))) nzi
        (bza_unpaired_flip w hp hi read)
    exact bza_singleton w hp hz zp hi ip hx xp hy yp
      (fun yz => miss (.inr (.inr ⟨am_rev ix,yz⟩)))
      (fun yi => nxy (am_rev (am_trans yi ix))) (fun yx => nxy (am_rev yx)) turn
  have nxi : ¬ SameRow Q x i := fun xi => nix (am_rev xi)
  rcases hs_row_cases w i y with iy|niy
  · exact first (fun xz => miss (.inr (.inl ⟨xz,am_rev iy⟩))) nxi
      (fun xy => nix (am_trans iy (am_rev xy)))
  rcases hs_row_cases w i z with iz|niz
  · exact first (fun xz => nix (am_trans iz (am_rev xz))) nxi
      (fun xy => miss (.inl ⟨xy,am_rev iz⟩))
  exact bza_singleton w hp hx xp hy yp hz zp hi ip nix niy niz read

#print axioms bza_unpaired
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
