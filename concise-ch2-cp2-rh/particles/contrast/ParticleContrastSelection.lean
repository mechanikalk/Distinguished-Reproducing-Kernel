import ParticleContrastSteps
import ParticleContrastTrace
import ParticleProjectionTrace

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

/-- Two comparisons on independent measurements of the same map.
    This proof uses neither exchange profiles nor products of sections. -/
theorem particle_contrast_selection (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) (op : SharedOperator Q e o K L 𝓣)
    (third : am_mul Q e o t h e) (rh : Aligned Q e H) (rw : Aligned Q e W)
    (hh : IntrinsicSum Q H H e) (hw : IntrinsicSum Q H W o) :
    (OrderAgreement Q e o K 𝓣 ∧ ProjectionTrace Q e o K r t 𝓣 o) ↔
    ∀ F' G', 𝓣 F' G' ↔ WeightedSections Q e o K e H o W F' G' := by
  constructor
  · rintro ⟨agree,balance⟩
    obtain ⟨J,N,V,d,rj,rn,rv,ej,jn,nv,weights⟩ :=
      particle_order_steps w kc lp two three four op third agree
    have trace := (particle_projection_trace w kc lp two three four am_unit rj rn rv op weights).mp balance
    obtain ⟨test,more⟩ := particle_contrast_trace w two three four am_refl ⟨ej,jn,nv⟩
    have jj := test.mp trace
    obtain ⟨no,jv⟩ := more jj
    have jh := ri_half_unique w jj hh am_refl
    have vw := an_unique w ((ag_rows w jh am_refl am_refl).mp jv) hw
    exact particle_operator_rows w weights
      (𝓤:=WeightedSections Q e o K e H o W) (fun _ _ => Iff.rfl) ⟨am_refl,jh,no,vw⟩
  intro weights
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have ew := particle_regroup w hh hw (zero H).2
  have steps : IntrinsicSum Q e W H ∧ IntrinsicSum Q H W o ∧ IntrinsicSum Q o W W :=
    ⟨ew,hw,(zero W).1⟩
  have test := particle_contrast_trace w two three four am_refl steps
  exact ⟨particle_steps_order w kc lp two three four op weights rw am_refl steps,
    (particle_projection_trace w kc lp two three four am_unit rh (am_null w) rw op weights).mpr
      (test.1.mpr hh)⟩

#print axioms particle_contrast_selection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
