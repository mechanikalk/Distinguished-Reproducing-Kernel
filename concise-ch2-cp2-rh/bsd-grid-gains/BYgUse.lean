import BYgPack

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

variable {E₀ : Prop}

/-- Eliminate each seed into a calculation with the other seeds
    or into one common alternative. -/
theorem byg_use
    (base : ∀ u v, H' u → BCeIn Q e o r u v → H u v →
      BZkRead Q e o r C H u ∨ E₀)
    (read : BZkRead Q e o r H' H x) : BZkRead Q e o r C H x ∨ E₀ := by
  refine read (fun a => BZkRead Q e o r C H a ∨ E₀) base ?_ ?_
  · rintro a b (old|done) ab
    · exact .inl (fun S seed move line => move a b (old S seed move line) ab)
    exact .inr done
  intro a b d m j u v left right mj onA onB onD ab sum sq
  rcases left with one|done
  · rcases right with two|done
    · exact .inl (fun S seed move line =>
        line a b d m j u v (one S seed move line) (two S seed move line) mj onA onB onD ab sum sq)
    exact .inr done
  exact .inr done

theorem byg_sub
    (base : ∀ u v, H' u → BCeIn Q e o r u v → H u v → BZkRead Q e o r C H u)
    (read : BZkRead Q e o r H' H x) : BZkRead Q e o r C H x :=
  (byg_use (E₀:=False) (C:=C) (fun a b c d e => .inl (base a b c d e)) read).resolve_right
    (fun bad => bad)

/-- The list is finite, so an exceptional use can be exhibited even
    when membership in the initial family is undecidable. -/
theorem byg_pull
    (base : ∀ u v, H' u → BCeIn Q e o r u v → H u v → BZkRead Q e o r C H u ∨ E₀)
    (pack : BYgPack Q e o r H H' n) : BYgPack Q e o r H C n ∨ E₀ := by
  obtain ⟨F,list,all⟩ := pack
  have check : (∀ a b, F a b → BZkRead Q e o r C H a) ∨ E₀ := by
    refine list (fun _ T => (∀ a b, T a b → H a b ∧ BZkRead Q e o r H' H a) →
      (∀ a b, T a b → BZkRead Q e o r C H a) ∨ E₀)
      (fun _ _ _ => .inl (fun _ _ bad => bad.elim)) ?_ all
    intro i j T x y prev _ _ _ here
    rcases prev (fun a b h => here a b (.inl h)) with old|done
    · rcases byg_use base (here x y (.inr ⟨am_refl,am_refl⟩)).2 with atX|done
      · refine .inl ?_
        rintro a b (hit|⟨ax,_⟩)
        · exact old a b hit
        exact fun S first move line => move x a (atX S first move line) (am_rev ax)
      exact .inr done
    exact .inr done
  rcases check with ok|done
  · exact .inl ⟨F,list,fun a b h => ⟨(all a b h).1,ok a b h⟩⟩
  exact .inr done

#print axioms byg_use
#print axioms byg_sub
#print axioms byg_pull
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
