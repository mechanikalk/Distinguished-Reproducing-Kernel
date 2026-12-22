import ParticleDiagonalRead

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

/-- The sum of two unit squares supplies a self-adjoint scalar of norm two. -/
theorem particle_diagonal_two (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) : ∃ s, NormAt Q e o s r := by
  obtain ⟨s,star,sq⟩ := ro_add w (ro_unit w).1 (ro_unit w).1 two
  exact ⟨s,s,star,sq⟩

/-- Agreement of c + (b + d) and 2c + (b + 4d) at the same row n
    forces both square coefficients to vanish. The common b is arbitrary. -/
theorem particle_diagonal_radius (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (pc : ro_real_square Q e o c) (pd : ro_real_square Q e o d)
    (one : ∃ h, IntrinsicSum Q b d h ∧ IntrinsicSum Q c h n)
    (next : ∃ u v h t, am_mul Q e o r c u ∧ am_mul Q e o r r t ∧ am_mul Q e o t d v ∧
      IntrinsicSum Q b v h ∧ IntrinsicSum Q u h n) :
    SameRow Q c o ∧ SameRow Q d o := by
  obtain ⟨h,bd,ch⟩ := one
  obtain ⟨u,v,k,t,rc,rr,td,bv,uk⟩ := next
  have law := an_group w
  have add := law.reversible.toProbeSum.total
  obtain ⟨x,dd⟩ := add d d
  obtain ⟨y,dx⟩ := add d x
  have rd := (ri_double w two).mpr dd
  have xx := ad_right w law ((ri_double w two).mp rr) rd rd td
  have dy := az_rotate w dd dx xx
  have yh := az_rotate w (an_swap w dy) (an_swap w bd) (an_swap w bv)
  -- The second reading is n + (c + 3d). Cancel n before using properness.
  obtain ⟨z,cy⟩ := add c y
  have nz := raq_medial w ((ri_double w two).mp rc) (an_swap w yh) ch cy uk
  have zo := law.cancel nz (law.reversible.toProbeSum.zero (ra_origin w) n).2 am_refl
  have px := ro_add w pd pd dd
  obtain ⟨co,yo⟩ := ro_proper w pc (ro_add w pd px dx) ((ag_rows w am_refl am_refl zo).mp cy)
  exact ⟨co,(ro_proper w pd px ((ag_rows w am_refl am_refl yo).mp dx)).1⟩

#print axioms particle_diagonal_two
#print axioms particle_diagonal_radius
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
