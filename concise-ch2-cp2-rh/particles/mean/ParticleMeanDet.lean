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

/-- Nonzero area follows already from a compact action at any
    scale. This excludes even a zero scale if it were proposed. -/
theorem particle_mean_det (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (eu : AreaOutput Q e o f H' e u) (fv : AreaOutput Q e o f H' f v)
    (rs : Aligned Q e s)
    (act : TableAction K (AreaOutput Q e o f (SectionScale Q e o s H'))) :
    ¬ wa Q e f o u v o := by
  intro uv
  obtain ⟨_,su,_⟩ := am_total w rs u
  obtain ⟨_,sv,_⟩ := am_total w rs v
  have oo := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  have blank := wa_flip w (wa_scale w (wa_flip w (wa_scale w uv su (am_zero_right w rs)) oo)
    sv (am_zero_right w rs)) oo
  obtain ⟨d,_,norm,_,all⟩ := particle_alternating_area w kc lp act
  obtain ⟨b,db,de⟩ := norm
  have hit := all _ _ _ _ _ _ (particle_closure_scale w eu su)
    (particle_closure_scale w fv sv) (wa_unit w) (am_one_right w (am_star_axis w db))
  exact am_one_live w ((am_zero w de).mpr (.inl (wa_unique w hit blank)))

#print axioms particle_mean_det
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
