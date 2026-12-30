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

/-- In every quadratic, including singular ones, the mixed
    coefficient is the first diagonal entry of the area map. -/
theorem particle_mean_entry (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H')
    (ri : Aligned Q e i) (rj : Aligned Q e j) (rk : Aligned Q e k)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) i j k o)
    (eu : AreaOutput Q e o f H' e u) : wa Q e f o u f j := by
  have basis := particle_primitive_basis w
  have law := an_group w
  obtain ⟨_,ii⟩ := law.reversible.toProbeSum.total i i
  obtain ⟨_,kk⟩ := law.reversible.toProbeSum.total k k
  obtain ⟨_,_,_,_,_,_,hit,ce,_,_,no,ac,_⟩ :=
    particle_area_build w kc ph ri rj rk fit ii kk basis.2.1 basis.2.2.2
      (am_one_right w rj) (am_zero_right w rj)
  have blank := (am_zero w no).mpr (.inr am_refl)
  have cj := law.single ((ag_rows w am_refl blank am_refl).mp ac)
    (law.reversible.toProbeSum.zero (ra_origin w) j).2
  exact wa_first w (ap_compat w ce (particle_area_unique w kc two three ph hit eu) am_refl cj)

/-- Compare the two area probes to recognize multiplication of
    a point, allowing the probe values themselves to vanish. -/
theorem particle_mean_point (w : rw_marked Q e o f M D₀ P)
    (ue : wa Q e f o u e i) (uf : wa Q e f o u f k)
    (ve : wa Q e f o v e p) (vf : wa Q e f o v f q)
    (mi : am_mul Q e o m i p) (mk : am_mul Q e o m k q) :
    am_mul Q e o m u v := by
  obtain ⟨y,mu,_⟩ := am_total w (ad_axis w mi) u
  obtain ⟨_,pi,_⟩ := (an_group w).inverse p
  have yv := frame_separates w (particle_primitive_basis w)
    (wa_read w (wa_scale w uf mu mk)) (wa_read w vf)
    (wa_other w (wa_flip w (wa_scale w ue mu mi) pi)) (wa_other w (wa_flip w ve pi))
  exact am_move w mu am_refl am_refl yv

#print axioms particle_mean_entry
#print axioms particle_mean_point
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
