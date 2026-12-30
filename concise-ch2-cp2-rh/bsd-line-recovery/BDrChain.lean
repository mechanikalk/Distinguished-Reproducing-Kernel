import BDrFree
import BDrRead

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
variable {E₀ : X → Prop}

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Two disjoint sets of witnesses in the last enlargement alone.
    The second application uses the same preceding family as the first. -/
theorem bdr_chain (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (chain : BUChain Q e o A B i C) (ni : ¬ SameRow Q i o) :
    ∃ H T, BUClosed Q e o A B H ∧ BUClosed Q e o A B T ∧
      (∀ z, T z → H z) ∧ (∀ z, H z → C z) ∧
      BDrBetween Q e o A B H C ∧ BDrBetween Q e o A B T H := by
  refine (chain (fun j S => BUChain Q e o A B j S ∧
    (¬ SameRow Q j o → ∃ H T, BUClosed Q e o A B H ∧ BUClosed Q e o A B T ∧
      (∀ z, T z → H z) ∧ (∀ z, H z → S z) ∧
      BDrBetween Q e o A B H S ∧ BDrBetween Q e o A B T H)) ?_ ?_).2 ni
  · exact fun _ jo => ⟨bu_begin jo,fun nonzero => (nonzero jo).elim⟩
  rintro j l S y ⟨prior,_⟩ jl pt free
  have closed := (bu_closed w prior).2
  obtain ⟨k,yk,fk,_,outer⟩ := bdr_free w hA hB closed pt free
  have atK := (bu_span w closed pt).1 k yk
  obtain ⟨a,ka,_,_,inner⟩ := bdr_free w hA hB closed atK fk
  have one := bu_span w closed atK
  exact ⟨bu_more prior jl pt free,fun _ => ⟨_,_,one,bu_span w closed (one.1 a ka),
    fun _ => bu_nested ka,fun _ => bu_nested yk,outer,inner⟩⟩

/-- Even one-way preservation of the lines confined to such a difference
    forces agreement of the readings. The other equation is chosen last. -/
theorem bdr_inside (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (part : BDrBetween Q e o A B C H')
    (keep : ∀ x u a, H' x ∧ ¬ C x → H' u ∧ ¬ C u → H' a ∧ ¬ C a →
      BULine Q e o A B x u a → BULine Q e o E J x u a) :
    Whole Q e o E ∧ Whole Q e o J ∧ (∃ g, BUMask Q e o E J g) ∧
    ∀ g, BUMask Q e o E J g → BDrRead Q e o A B h E J g := by
  obtain ⟨x,u,v,a,b,c,d,lines,hx,hu,hv,ha,hb,hc,hd⟩ := part
  refine bdr_read w hA hB mask lines ?_
  obtain ⟨xu,xv,uv,ab,cd,la,lb,lc,ld⟩ := lines
  exact ⟨xu,xv,uv,ab,cd,keep x u a hx hu ha la,keep x u b hx hu hb lb,
    keep x v c hx hv hc lc,keep x v d hx hv hd ld⟩

#print axioms bdr_chain
#print axioms bdr_inside
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
