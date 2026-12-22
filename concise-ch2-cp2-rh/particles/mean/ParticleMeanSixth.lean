import ParticleRephaseReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' E' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- A first endpoint of squared norm one sixth is carried
    by the critical gap to one of squared norm one half. -/
theorem particle_mean_sixth (w : rw_marked Q e o f M D₀ P)
    (norm : NormAt Q e o Z t) (ri : Aligned Q e i) (zi : am_mul Q e o Z i c) :
    (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e) ↔
    (∃ n, NormAt Q e o c n ∧ am_mul Q e o r n e) := by
  constructor
  · rintro ⟨n,h,ni,tn,rh⟩
    obtain ⟨_,nc⟩ := scalar_norm w (am_closed w zi ri)
    have eq := am_congr w (norm_mul w norm ni zi nc) tn am_refl am_refl
    obtain ⟨u,cu,prod⟩ := nc
    exact ⟨h,⟨u,cu,am_move w prod am_refl am_refl eq⟩,rh⟩
  rintro ⟨h,nc,rh⟩
  obtain ⟨n,ni⟩ := scalar_norm w ri
  exact ⟨n,h,ni,norm_mul w norm ni zi nc,rh⟩

/-- The gap is skew. Its conjugation reverses the sign that
    related the two endpoints in the unit-mean calculation. -/
theorem particle_mean_star (w : rw_marked Q e o f M D₀ P)
    (phases : SixthPair Q e o a b) (gap : IntrinsicSum Q b Z a)
    (norm : NormAt Q e o Z t) (nz : ¬ SameRow Q Z o)
    (ri : Aligned Q e i) (zi : am_mul Q e o Z i c) (zk : am_mul Q e o Z k q) :
    am_star Q e o i k ↔ ∃ u, am_star Q e o c u ∧ IntrinsicSum Q u q o := by
  obtain ⟨v,zv,_⟩ := norm
  obtain ⟨_,sum⟩ := (an_group w).reversible.toProbeSum.total Z v
  have line := (particle_factor_six w phases).2.1
  have zero := (residual_line w (ad_axis w phases.2.2) phases.2.1 gap zv sum).mpr line
  have opp := (ag_rows w am_refl am_refl zero).mp sum
  have rv := am_star_axis w (am_star_rev w zv)
  constructor
  · intro ik
    obtain ⟨u,vk,_⟩ := am_total w rv k
    exact ⟨u,ac_star_product w zv ik zi vk,ad_right w (an_group w) (an_swap w opp) vk zk am_zero_left⟩
  rintro ⟨u,cu,uq⟩
  obtain ⟨j,_,ij,_⟩ := am_star_total w ri
  obtain ⟨_,vj,_⟩ := am_total w rv j
  obtain ⟨_,zj,_⟩ := am_total w (ad_axis w zi) j
  have eu := am_star_congr w (ac_star_product w zv ij zi vj) cu am_refl
  have eq := ad_right w (an_group w) (an_swap w opp)
    (am_move w vj am_refl am_refl eu) zj am_zero_left
  exact am_star_move w ij am_refl ((am_cancel w nz zj zk).mpr (an_unique w eq uq))

#print axioms particle_mean_sixth
#print axioms particle_mean_star
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
