import BYxTranslate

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

/-- If the span of r alone avoids C, each new y has a unique
    representative there up to row equality. A line witnessing two
    distinct representatives would put its old output in both spans. -/
theorem byx_coordinate (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (closed : BUClosed Q e o A B C) (live : BULive Q e o A B r)
    (apart : ∀ x, BUSpan Q e o A B (fun _ => False) r x → ¬ C x)
    (hit : BUSpan Q e o A B C r y) (ny : ¬ C y) :
    ∃ x, BUSpan Q e o A B (fun _ => False) r x ∧ BYsNear Q e o A B C x y ∧
      ∀ z, BUSpan Q e o A B (fun _ => False) r z →
        BYsNear Q e o A B C z y → SameRow Q x z := by
  obtain ⟨x,rx,xy⟩ := (byx_translate w hA hB closed live hit).resolve_left ny
  refine ⟨x,rx,xy,?_⟩
  intro z rz zy
  rcases bys_near_trans w hA hB closed (apart x rx) xy (bys_near_rev w zy) with
    xz|⟨c,cc,line⟩
  · exact xz
  have empty : BUClosed Q e o A B (fun _ => False) :=
    ⟨fun _ h => h.elim,fun _ _ h _ => h,fun _ _ _ h _ _ => h⟩
  exact (apart c ((bu_span w empty live).2.2 x z c rx rz line) cc).elim

#print axioms byx_coordinate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
