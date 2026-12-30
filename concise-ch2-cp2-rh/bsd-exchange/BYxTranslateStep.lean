import BYwModel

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
variable {L : X}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- On a line starting in C, a coincidence of the first two inputs
    closes the output in C. Otherwise the two old inputs can be joined
    to witness the next translation of x. -/
theorem byx_translate_old (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (closed : BUClosed Q e o A B C)
    (xy : BYsNear Q e o A B C x y) (cr : C r) (line : BULine Q e o A B r y z) :
    C z ∨ BYsNear Q e o A B C x z := by
  rcases hs_row_cases w r y with ry|nry
  · exact .inl (closed.2.2 r y z cr (closed.2.1 r y cr ry) line)
  rcases hs_row_cases w x z with xz|nz
  · exact .inr (.inl xz)
  rcases hs_row_cases w x y with eq|ny
  · exact .inr (.inr ⟨r,cr,
      byr_move w (byr_rotate w (byr_swap w line)) (am_rev eq) am_refl am_refl⟩)
  rcases xy with eq|⟨c,cc,hit⟩
  · exact (ny eq).elim
  obtain ⟨t,xt,rt⟩ := bys_pass w hA hB line hit ny nz (.inr nry)
  exact .inr (.inr ⟨t,closed.2.2 r c t cr cc rt,xt⟩)

/-- A line from r either closes back in C, stays near x or r, or
    passes through to a third position on a line from r to x.
    Coincidences are tested on rows, even when C is undecided at x. -/
theorem byx_translate_seed (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (closed : BUClosed Q e o A B C)
    (xy : BYsNear Q e o A B C x y) (line : BULine Q e o A B r y z) :
    C z ∨ BYsNear Q e o A B C x z ∨ BYsNear Q e o A B C r z ∨
      ∃ t, BULine Q e o A B r x t ∧ BYsNear Q e o A B C t z := by
  rcases xy with eq|⟨c,cc,hit⟩
  · exact .inr (.inr (.inr ⟨z,byr_move w line am_refl (am_rev eq) am_refl,.inl am_refl⟩))
  rcases hs_row_cases w c z with cz|nz
  · exact .inl (closed.2.1 c z cc cz)
  rcases hs_row_cases w c y with cy|ny
  · exact .inr (.inr (.inl (.inr ⟨y,closed.2.1 c y cc cy,byr_rotate w line⟩)))
  rcases hs_row_cases w y z with yz|diff
  · exact .inr (.inl (.inr ⟨c,cc,byr_move w hit am_refl yz am_refl⟩))
  have rev := byr_swap w (byr_rotate w (byr_swap w hit))
  obtain ⟨t,ct,rt⟩ := bys_pass w hA hB line rev ny nz (.inl diff)
  exact .inr (.inr (.inr ⟨t,rt,.inr ⟨c,cc,byr_swap w (byr_rotate w (byr_swap w ct))⟩⟩))

#print axioms byx_translate_old
#print axioms byx_translate_seed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
