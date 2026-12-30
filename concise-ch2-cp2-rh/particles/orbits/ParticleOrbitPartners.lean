import ParticleOrbitClass
import ParticleOrbitConjugate
import ParticleOrbitReverseZeros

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

/-- At a variable reference label a partner always belongs to
    the same orbit. This allows a different shared motion for
    each comparison. It does not identify their section graphs. -/
theorem particle_orbit_partners (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (hit : ResolvedLine Q e o K L F') :
    ∃ G', ResolvedLine Q e o K L G' ∧ PartnerRead Q e o R' F' G' ∧
      SharedRay Q e o K L F' G' ∧
      (∀ S', SectionSpan Q e o (fun _ => True) K S' → PartnerRead Q e o R' F' S' →
        ∀ y b, G' y b ↔ S' y b) := by
  obtain ⟨j,order,pf,_⟩ := particle_orbit_order w kc lp two three four hit
  obtain ⟨G',sg,fg⟩ := particle_partner_span w kc lp rev pf.1
  have pg := particle_partner_preserve w kc lp two three rev cells order pf sg fg
  obtain ⟨u,unit,line⟩ := hit.2.2.2
  have fixed := particle_orbit_conjugate w kc lp two three rev cells pf.1 sg fg unit line
  have live := particle_partner_live w kc two three rev.1 sg fg hit.2.1
  obtain ⟨i,turn⟩ := turn_exists w
  obtain ⟨h,_,gain⟩ := (particle_phase_grade w kc lp two three four turn order sg).mp pg.2
  have other : ResolvedLine Q e o K L G' := ⟨sg,live,⟨i,h,turn,gain⟩,fixed⟩
  have zeros := particle_orbit_reverse_zeros w kc lp two three rev cells pf.1 sg fg
  have move := (particle_orbit_class w kc lp two three four hit other).mpr ⟨⟨j,pf,pg⟩,zeros⟩
  exact ⟨G',other,fg,move,fun _ ss fs => particle_partner_unique w kc lp two three rev cells pf.1 sg ss fg fs⟩

#print axioms particle_orbit_partners
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
