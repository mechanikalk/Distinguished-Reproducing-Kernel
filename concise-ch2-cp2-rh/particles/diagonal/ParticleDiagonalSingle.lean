import ParticleDiagonalExact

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

/-- Even for recovery on the diagonal a single compact reading
    cannot suffice. Append the blank section and recover the first
    label. At a perpendicular unit it vanishes. -/
theorem particle_diagonal_single (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    ¬ ∃ F', SectionSpan Q e o (fun _ => True) K F' ∧
      ∀ x a, F' x a → ∃ n, NormAt Q e o a n ∧ ap_value Q e o x x n := by
  rintro ⟨F',sf,test⟩
  let G' := fun x z => ap_value Q e o x o z
  have sg := ((particle_primitive_label w kc two three (F':=G')).mpr ⟨o,fun _ _ => Iff.rfl⟩).1
  have diag : DiagonalPair Q e o F' G' := by
    intro x a b fa gb
    obtain ⟨n,pa,xx⟩ := test x a fa
    have bo := ap_unique w gb (ap_null w (ra_origin w) x)
    have zero : NormAt Q e o b o :=
      ⟨o,am_star_move w am_star_zero (am_rev bo) am_refl,
        am_move w am_zero_left (am_rev bo) am_refl am_refl⟩
    exact ⟨n,⟨n,o,pa,zero,((an_group w).reversible.toProbeSum.zero (ra_origin w) n).2⟩,xx⟩
  obtain ⟨u,first⟩ := (particle_primitive_label w kc two three).mp
    (particle_diagonal_linear w kc two three sf sg diag)
  obtain ⟨x,xx,xu⟩ := particle_diagonal_basis_perp w u
  obtain ⟨n,pa,hit⟩ := test x o ((first x o).mpr xu)
  exact am_one_live w (am_trans (ap_unique w xx hit) ((norm_zero w pa).mpr am_refl))

#print axioms particle_diagonal_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
