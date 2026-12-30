import ParticleDiagonalLinear
import ParticleDiagonalBasis

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- A pair returning all comparisons gives the same diagonal,
    without a span hypothesis. -/
theorem particle_diagonal_self (pair : PairResolution Q e o F' G') :
    DiagonalPair Q e o F' G' := by
  intro x a b fa gb
  obtain ⟨i,j,p,q,z,ai,bj,ap,bq,pq,xx⟩ := pair.2.2 x x a b a b fa gb fa gb
  exact ⟨z,⟨p,q,⟨i,ai,ap⟩,⟨j,bj,bq⟩,pq⟩,xx⟩

theorem particle_diagonal_flip (w : rw_marked Q e o f M D₀ P)
    (diag : DiagonalPair Q e o F' G') : DiagonalPair Q e o G' F' := by
  intro x b a gb fa
  obtain ⟨n,⟨p,q,ap,bq,pq⟩,xx⟩ := diag x a b fa gb
  exact ⟨n,⟨q,p,bq,ap,an_swap w pq⟩,xx⟩

/-- Two arbitrary output tables recover the full pairing exactly
    when they belong to the compact column span and agree on the
    diagonal. In the reverse direction there are no fixed labels,
    homogeneity hypotheses, or chosen reversals. -/
theorem particle_diagonal_exact (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    PairResolution Q e o F' G' ↔
      SectionSpan Q e o (fun _ => True) K F' ∧
      SectionSpan Q e o (fun _ => True) K G' ∧ DiagonalPair Q e o F' G' := by
  constructor
  · intro pair
    obtain ⟨u,v,_,first,second⟩ := (particle_resolution_labels w kc lp).mp pair
    exact ⟨((particle_primitive_label w kc two three).mpr ⟨u,first⟩).1,
      ((particle_primitive_label w kc two three).mpr ⟨v,second⟩).1,particle_diagonal_self pair⟩
  rintro ⟨sf,sg,diag⟩
  obtain ⟨_,first⟩ := (particle_primitive_label w kc two three).mp
    (particle_diagonal_linear w kc two three sf sg diag)
  obtain ⟨_,second⟩ := (particle_primitive_label w kc two three).mp
    (particle_diagonal_linear w kc two three sg sf (particle_diagonal_flip w diag))
  exact particle_diagonal_basis w first second diag

#print axioms particle_diagonal_self
#print axioms particle_diagonal_flip
#print axioms particle_diagonal_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
