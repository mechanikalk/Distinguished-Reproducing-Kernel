import BZaPairsCut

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

/-- Fixing three positions leaves at most one possible last label.
    If all three are distinct there is no possible last label. -/
theorem bza_pairs_inner (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p)
    (hc : rc_count Q e o c)
    (law : ∀ i a, rc_count Q e o i → Smaller Q e o i p → F i a →
      Box Q e o a c ∧ (¬ BZaPair Q x y z i → SameRow Q a o))
    (read : BYzSum Q e o p F b) :
    Box Q e o b c ∧ (¬ SameRow Q x y → ¬ SameRow Q x z → ¬ SameRow Q y z → SameRow Q b o) := by
  have one : ∃ j, ∀ i, BZaPair Q x y z i → SameRow Q j i := by
    rcases hs_row_cases w x y with xy|nxy
    · refine ⟨z,?_⟩
      rintro i (⟨_,zi⟩|⟨xz,yi⟩|⟨xi,yz⟩)
      · exact zi
      · exact am_trans (am_rev xz) (am_trans xy yi)
      exact am_trans (am_rev yz) (am_trans (am_rev xy) xi)
    rcases hs_row_cases w x z with xz|nxz
    · refine ⟨y,?_⟩
      rintro i (⟨xy,_⟩|⟨_,yi⟩|⟨_,yz⟩)
      · exact (nxy xy).elim
      · exact yi
      exact (nxy (am_trans xz (am_rev yz))).elim
    refine ⟨x,?_⟩
    rintro i (⟨xy,_⟩|⟨xz,_⟩|⟨xi,_⟩)
    · exact (nxy xy).elim
    · exact (nxz xz).elim
    exact xi
  obtain ⟨j,force⟩ := one
  refine ⟨bza_pairs_one w hp j hc ?_ read,?_⟩
  · intro i a hi ip entry
    have bound := law i a hi ip entry
    exact ⟨bound.1,fun ne => bound.2 (fun pair => ne (force i pair))⟩
  intro nxy nxz nyz
  refine bza_pairs_blank w hp ?_ read
  intro i a hi ip entry
  apply (law i a hi ip entry).2
  rintro (⟨xy,_⟩|⟨xz,_⟩|⟨_,yz⟩)
  · exact nxy xy
  · exact nxz xz
  exact nyz yz

/-- Away from the diagonal only z=x and z=y remain. -/
theorem bza_pairs_off (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p)
    (hc : rc_count Q e o c) (cc : IntrinsicSum Q c c d) (ne : ¬ SameRow Q x y)
    (law : ∀ z a, rc_count Q e o z → Smaller Q e o z p → F z a →
      Box Q e o a c ∧ (¬ SameRow Q x y → ¬ SameRow Q x z → ¬ SameRow Q y z → SameRow Q a o))
    (read : BYzSum Q e o p F b) : Box Q e o b d := by
  obtain ⟨u,v,scan,box,uv⟩ :=
    bza_pairs_cut w x hc (fun z a hz zp _ hit => (law z a hz zp hit).1) read
  refine be_plus w (bza_pairs_one w hp y hc ?_ scan) box uv cc
  rintro z a hz zp (ao|⟨nxz,hit⟩)
  · exact ⟨⟨o,rc_null am_refl,⟨c,hc,((an_group w).reversible.toProbeSum.zero
      (ra_origin w) c).1⟩,.inl ao⟩,fun _ => ao⟩
  have cell := law z a hz zp hit
  exact ⟨cell.1,cell.2 ne nxz⟩

#print axioms bza_pairs_inner
#print axioms bza_pairs_off
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
