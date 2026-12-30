import BYsDirect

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

/-- The old list is precisely the intersection of the enlarged signed
    list with the tangent span. Both signs and their translates have
    abscissae in the other part. -/
theorem bys_marks (w : rw_marked Q e o f M D P)
    (marks : BYrMarks Q e o A B s C F G)
    (rule : BYrTriple Q e o A B r y b G H)
    (cut : BYsCut Q e o A B C r t) :
    ∀ a c, G a c ↔ H a c ∧ BUSpan Q e o A B C t a := by
  have inside := (byr_marks w marks).2.1
  have out := cut.2.2.2.2.1
  intro a c
  have side : ∀ v, BCuSide Q e o A B r v G a c → ¬ BUSpan Q e o A B C t a := by
    rintro v ⟨u,l,z,_,_,_,hit,chord,az,_⟩
    have line := byr_rotate w (bcu_lines w chord).1
    exact out a (.inr ⟨u,bu_old (inside u l hit),byr_move w line am_refl (am_rev az) am_refl⟩)
  constructor
  · intro old
    exact ⟨(rule a c).mpr (.inl (.inl (.inl (.inl old)))),bu_old (inside a c old)⟩
  rintro ⟨hit,got⟩
  rcases (rule a c).mp hit with (((old|⟨ar,_⟩)|neg)|⟨ar,_⟩)|pos
  · exact old
  · exact (out a (.inl (am_rev ar)) got).elim
  · exact (side y neg got).elim
  · exact (out a (.inl (am_rev ar)) got).elim
  exact (side b pos got).elim

#print axioms bys_marks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
