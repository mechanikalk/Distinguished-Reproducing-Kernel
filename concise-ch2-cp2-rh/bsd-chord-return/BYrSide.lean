import BYrContact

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

/-- A position distinct from r which recovers an old position on a
    single line through r. This is a statement on the original lines. -/
def BYrSide (Q : X → X → Prop) (e o A B : X) (C : X → Prop) (r z : X) : Prop :=
  ¬ SameRow Q r z ∧ ∃ x, C x ∧ BULine Q e o A B r z x

theorem byr_link (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (pt : BUPoint Q e o A B r ρ) (line : BULine Q e o A B x y z)
    (ny : ¬ SameRow Q r y) (nz : ¬ SameRow Q r z)
    (proper : ¬ SameRow Q y z ∨ ¬ SameRow Q x y) :
    ∃ i k, BULine Q e o A B r y i ∧ BULine Q e o A B r z k ∧ BULine Q e o A B x i k := by
  obtain ⟨_,_,_,_,_,chord⟩ := byr_chord w line
  obtain ⟨σ,opp⟩ := (an_group w).reversible.onto ρ o
  obtain ⟨i,_,_,_,left⟩ := bcu_secant w hA hB pt chord.2.1 ny
  obtain ⟨k,_,_,_,right⟩ := bcu_secant w hA hB (bcu_reverse w pt opp) chord.2.2.1 nz
  exact ⟨i,k,(bcu_lines w left).1,(bcu_lines w right).1,
    byr_shift w hA hB chord left right opp nz proper (.inl ny)⟩

theorem byr_side_at (w : rw_marked Q e o f M D P)
    (side : BYrSide Q e o A B C r x) (xy : SameRow Q x y) :
    BYrSide Q e o A B C r y := by
  obtain ⟨ne,u,cu,hit⟩ := side
  exact ⟨fun ry => ne (am_trans ry (am_rev xy)),u,cu,byr_move w hit am_refl xy am_refl⟩

/-- Under a return, one old input and one side input return to a side.
    Two side inputs return to the old family unless the output was
    already present. -/
theorem byr_side_step (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (closed : BUClosed Q e o A B C) (miss : ¬ C r)
    (pt : BUPoint Q e o A B r ρ) (back : BYrBack Q e o A B C r)
    (hx : C x ∨ SameRow Q r x ∨ BYrSide Q e o A B C r x)
    (hy : BYrSide Q e o A B C r y) (line : BULine Q e o A B x y z)
    (nz : ¬ SameRow Q r z) : C z ∨ SameRow Q r z ∨ BYrSide Q e o A B C r z := by
  rcases hs_row_cases w y z with yz|diff
  · exact .inr (.inr (byr_side_at w hy yz))
  have all : ∀ y i, BYrSide Q e o A B C r y → BULine Q e o A B r y i → C i := by
    rintro _ _ ⟨ne,_,cu,hit⟩
    exact byr_both w hA hB closed miss back ne cu hit
  rcases hx with cx|rx|sx
  · obtain ⟨i,k,first,second,last⟩ := byr_link w hA hB pt line hy.1 nz (.inl diff)
    exact .inr (.inr ⟨nz,k,closed.2.2 x i k cx (all y i hy first) last,second⟩)
  · exact .inl (all y z hy (byr_move w line (am_rev rx) am_refl am_refl))
  have rev := byr_swap w (byr_rotate w (byr_swap w line))
  obtain ⟨i,k,first,second,last⟩ := byr_link w hA hB pt rev hy.1 sx.1
    (.inr (fun zy => diff (am_rev zy)))
  exact .inl (closed.2.2 i k z (all y i hy first) (all x k sx second)
    (byr_rotate w (byr_swap w last)))

#print axioms BYrSide
#print axioms byr_link
#print axioms byr_side_at
#print axioms byr_side_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
