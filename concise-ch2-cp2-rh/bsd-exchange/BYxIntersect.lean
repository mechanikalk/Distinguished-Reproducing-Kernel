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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

theorem byx_null :
    BUClosed Q e o A B (fun _ => False) :=
  ⟨fun _ h => h.elim,fun _ _ h _ => h,fun _ _ _ h _ _ => h⟩

theorem byx_incl (sub : ∀ t, C t → H' t) (hit : BUSpan Q e o A B C r y) :
    BUSpan Q e o A B H' r y :=
  fun _ closed incl start => hit _ closed (fun t ct => incl t (sub t ct)) start

/-- If r is already in H, adjoining it to C commutes with intersection
    with H. The only possible old endpoint of a line between two
    positions in H belongs to H as well. -/
theorem byx_intersect (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (closed : BUClosed Q e o A B C) (other : BUClosed Q e o A B H')
    (both : BUClosed Q e o A B I') (meet : ∀ t, I' t ↔ C t ∧ H' t)
    (hr : H' r) :
    BUSpan Q e o A B I' r y ↔ BUSpan Q e o A B C r y ∧ H' y := by
  have live := other.1 r hr
  have span := bu_span w both live
  constructor
  · intro hit
    exact ⟨byx_incl (fun t h => ((meet t).mp h).1) hit,
      hit _ other (fun t h => ((meet t).mp h).2) hr⟩
  rintro ⟨got,hy⟩
  rcases byx_translate w hA hB closed live got with cy|⟨x,rx,near⟩
  · exact bu_old ((meet y).mpr ⟨cy,hy⟩)
  have hx := rx _ other (fun _ h => h.elim) hr
  have ix : BUSpan Q e o A B I' r x := byx_incl (fun _ h => h.elim) rx
  rcases near with xy|⟨c,cc,line⟩
  · exact span.2.1 x y ix xy
  have ic := (meet c).mpr ⟨cc,other.2.2 x y c hx hy line⟩
  exact span.2.2 x c y ix (bu_old ic) (byr_rotate w line)

/-- Moving along a line with an old endpoint preserves relative
    recovery in either direction. -/
theorem byx_near (w : rw_marked Q e o f M D P)
    (closed : BUClosed Q e o A B C) (live : BULive Q e o A B r)
    (hx : BUSpan Q e o A B C r x) (xy : BYsNear Q e o A B C x y) :
    BUSpan Q e o A B C r y := by
  have span := bu_span w closed live
  rcases xy with eq|⟨c,cc,line⟩
  · exact span.2.1 x y hx eq
  exact span.2.2 x c y hx (bu_old cc) (byr_rotate w line)

#print axioms byx_null
#print axioms byx_incl
#print axioms byx_intersect
#print axioms byx_near
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
