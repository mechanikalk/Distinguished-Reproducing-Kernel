import ParticleClosureReturn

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

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The cyclic mean can be read off the first diagonal entry of
    the area output. No product or isometry is used here. -/
theorem particle_turns_entry (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (ph : PowerSpace Q e o K r H') (unit : CyclicMean Q e o t x y z H' e)
    (rs : Aligned Q e s) (ps : PowerSpace Q e o K r (SectionScale Q e o s H'))
    (eu : AreaOutput Q e o f (SectionScale Q e o s H') e u) :
    ap_value Q e o u e s := by
  obtain ⟨i,j,k,ri,rj,rk,fitted⟩ := (particle_block_complete w kc two three ph.1).2.2.1 ph.2
  have ej := (mixed H' i j k ph ri rj rk fitted e).mp unit
  have fit : PlaneFit Q e o H' (BlockTwo Q e o f) i e k o := by
    intro l A B C D block
    obtain ⟨_,hit,blend⟩ := fitted l A B C D block
    exact ⟨_,hit,particle_blend_move w blend ⟨am_refl,am_rev ej,am_refl,am_refl⟩⟩
  obtain ⟨q,eq,_⟩ := particle_area_total w kc two three ph e
  obtain ⟨a,sq,_⟩ := am_total w rs q
  obtain ⟨_,ii⟩ := (an_group w).reversible.toProbeSum.total i i
  obtain ⟨_,kk⟩ := (an_group w).reversible.toProbeSum.total k k
  have basis := particle_primitive_basis w
  obtain ⟨_,_,_,_,_,qc,_,_,no,ec,_,_⟩ :=
    particle_area_coords w kc two three ph ri rk fit ii kk basis.2.1 basis.2.2.2 eq
  have zero := (am_zero w no).mpr (.inr am_refl)
  have ce := (an_group w).single ((ag_rows w am_refl zero am_refl).mp ec)
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2
  have ae := ap_linear w (ap_compat w qc am_refl am_refl ce) sq (am_one_right w rs)
  exact ap_compat w ae (particle_area_unique w kc two three ps (particle_closure_scale w eq sq) eu)
    am_refl am_refl

#print axioms particle_turns_entry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
