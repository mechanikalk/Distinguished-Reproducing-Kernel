import ParticleContrastSelection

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

/-- Relate the independent thermal selection to measured exchange.
    The half and its opposite were already determined before lifting
    any exchange response. -/
theorem particle_contrast_mode (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) (op : SharedOperator Q e o K L 𝓣)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p) (neg : IntrinsicSum Q e g o)
    (rt : am_mul Q e o r t U) (rh : Aligned Q e H) (rw : Aligned Q e W)
    (hh : IntrinsicSum Q H H e) (hw : IntrinsicSum Q H W o) :
    (OrderAgreement Q e o K 𝓣 ∧ ProjectionTrace Q e o K r t 𝓣 o) ↔ OperatorMode Q e o K L U t k t 𝓣 := by
  have select := particle_contrast_selection w kc lp two three four op third rh rw hh hw
  have same : ∀ 𝓤, OperatorMode Q e o K L U t k t 𝓤 →
      ∀ F' G', 𝓤 F' G' ↔ WeightedSections Q e o K e H o W F' G' := by
    rintro 𝓤 ⟨op',I,J,N,V,unit,mode,read⟩
    have weights := (particle_operator_lift w kc lp two three four unit mode).2 𝓤 op' read
    obtain ⟨jj,no,jv⟩ := particle_half_mode w kc lp two three four third twice neg rt unit mode am_refl
    have jh := ri_half_unique w jj hh am_refl
    have vw := an_unique w ((ag_rows w jh am_refl am_refl).mp jv) hw
    exact particle_operator_rows w weights
      (𝓤:=WeightedSections Q e o K e H o W) (fun _ _ => Iff.rfl) ⟨unit,jh,no,vw⟩
  constructor
  · intro chosen
    obtain ⟨𝓤,mode,_⟩ := (particle_operator_labels w kc lp two three four third twice neg rt).2
    have left := select.mp chosen
    have right := same 𝓤 mode
    obtain ⟨op',I,J,N,V,unit,exchange,read⟩ := mode
    have weights := (particle_operator_lift w kc lp two three four unit exchange).2 𝓤 op' read
    have graph : ∀ F' G', 𝓣 F' G' ↔ WeightedSections Q e o K I J N V F' G' :=
      fun _ _ => ((left _ _).trans (right _ _).symm).trans (weights _ _)
    exact ⟨op,I,J,N,V,unit,exchange,fun _ _ _ _ _ _ _ _ row =>
      (particle_operator_read w kc lp two three op graph row).2⟩
  exact fun mode => select.mpr (same 𝓣 mode)

#print axioms particle_contrast_mode
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
