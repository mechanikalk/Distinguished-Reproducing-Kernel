import ParticleTripodProbe
import ParticleTripodPartner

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

/-- On the normalized exchange-symmetric family, existence of a
    complementary motion is exactly the negative partner test.
    The sign is detected at the quarter-turn probe. -/
theorem particle_tripod_split (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o)
    (rev : ReverseReading K L Z') (cells : ∀ x y, Z' x y → K x y e ∧ L x y e) (pin : Z' e f)
    (ph : PowerSpace Q e o K r H') (rc : Aligned Q e c)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) c e c o) :
    (∃ V', SplitMotion Q K H' V') ↔ PartnerRead Q e o Z' H' (SectionScale Q e o g H') := by
  obtain ⟨ho,u,v,i,uv,hu,hv,ni,forced⟩ := particle_tripod_probe w kc lp neg rev cells pin ph rc fit
  have live : ∃ x a, H' x a ∧ ¬ SameRow Q a o := ⟨u,i,hu,ni⟩
  have agree := (particle_factor_agreement w kc lp two three four ph.1 ho live).1
  have scaled := (particle_power_space w kc lp r).2.1.1 g H' (an_axis w neg).1 ph
  constructor
  · intro split
    obtain ⟨J',sj,partner⟩ := particle_partner_span w kc lp rev ph.1
    obtain ⟨a,ratio⟩ := (particle_pair_keep w kc lp two three ph live rev cells sj partner).mpr
      (agree.mp split)
    obtain ⟨j,jv⟩ := (particle_span w kc two three sj v).1
    have ai := ratio v i j hv jv
    have gi := forced j (partner u v i j uv hu jv)
    have ri := am_star_axis w (partner u v i j uv hu jv)
    have ag := (am_cancel w ni (aq_comm w ai ri) (aq_comm w gi ri)).mpr am_refl
    rintro x y b d xy hx ⟨z,hy,gz⟩
    obtain ⟨l,jy⟩ := (particle_span w kc two three sj y).1
    exact am_star_move w (partner x y b l xy hx jy) am_refl
      (am_congr w (ratio y z l hy jy) gz ag am_refl)
  intro partner
  apply agree.mpr
  apply (particle_pair_keep w kc lp two three ph live rev cells scaled.1 partner).mp
  refine ⟨g,?_⟩
  rintro x a b ha ⟨d,hd,gd⟩
  exact am_move w gd am_refl (particle_section_single w kc two three ph.1 hd ha) am_refl

#print axioms particle_tripod_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
