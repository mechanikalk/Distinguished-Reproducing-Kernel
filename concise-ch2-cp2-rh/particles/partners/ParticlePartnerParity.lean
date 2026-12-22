import ParticlePartnerEven
import ParticlePartnerPhase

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

/-- Which attained orders admit a nonblank section fixed by
    reversal? At the remaining orders even equality up to a scalar
    is impossible. Both assertions hold for every admissible reversal. -/
theorem particle_partner_parity (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (neg : IntrinsicSum Q e g o) (order : SectionOrder Q e o K j) :
    (rpow_at Q e o g j e ↔ ∃ F', PowerSpace Q e o K j F' ∧ (∃ x z, F' x z ∧ ¬ SameRow Q z o) ∧
      PartnerRead Q e o R' F' F') ∧
    (rpow_at Q e o g j g ↔ ∀ F' G', PowerSpace Q e o K j F' → SectionSpan Q e o (fun _ => True) K G' →
      PartnerRead Q e o R' F' G' → (∃ x z, F' x z ∧ ¬ SameRow Q z o) →
      ¬ ∃ a, SectionRatio Q e o F' G' a) := by
  let fixed := ∃ F', PowerSpace Q e o K j F' ∧ (∃ x z, F' x z ∧ ¬ SameRow Q z o) ∧
      PartnerRead Q e o R' F' F'
  let split := ∀ F' G', PowerSpace Q e o K j F' → SectionSpan Q e o (fun _ => True) K G' →
      PartnerRead Q e o R' F' G' → (∃ x z, F' x z ∧ ¬ SameRow Q z o) →
      ¬ ∃ a, SectionRatio Q e o F' G' a
  have apart : fixed → split → False := by
    rintro ⟨F',sf,live,ff⟩ sep
    apply sep F' F' sf sf.1 ff live
    exact ⟨e,fun _ _ _ fa fb => am_move w am_one_left am_refl am_refl
      (particle_section_single w kc two three sf.1 fa fb)⟩
  have even : rpow_at Q e o g j e → fixed := by
    intro pos
    obtain ⟨i,turn⟩ := turn_exists w
    have useOrder := order
    obtain ⟨F',span,live,power⟩ := useOrder
    have sf : PowerSpace Q e o K j F' := ⟨span,power⟩
    obtain ⟨G',sg,fg⟩ := particle_partner_span w kc lp rev span
    have pg := particle_partner_preserve w kc lp two three rev cells order sf sg fg
    have gf := particle_partner_back w kc lp two three rev cells neg pos sf sg fg
    exact particle_partner_even w kc lp two three turn sf pg fg gf live
  have odd : rpow_at Q e o g j g → split :=
    fun inv _ _ sf sg fg live =>
      particle_partner_odd w kc lp two three rev cells neg inv sf sg fg live
  have cases := particle_partner_alternative w kc two three neg order
  exact ⟨⟨even,fun h => cases.resolve_right (fun inv => apart h (odd inv))⟩,
    ⟨odd,fun h => cases.resolve_left (fun pos => apart (even pos) h)⟩⟩

theorem particle_partner_twice (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (neg : IntrinsicSum Q e g o) (order : SectionOrder Q e o K j)
    (sf : PowerSpace Q e o K j F') :
    ∃ G', PowerSpace Q e o K j G' ∧ PartnerRead Q e o R' F' G' ∧
      ((∃ x z, F' x z ∧ ¬ SameRow Q z o) → ∃ y b, G' y b ∧ ¬ SameRow Q b o) ∧
      (∀ U', SectionSpan Q e o (fun _ => True) K U' → PartnerRead Q e o R' F' U' →
        ∀ y b, G' y b ↔ U' y b) ∧
      ∃ H' l, PowerSpace Q e o K j H' ∧ PartnerRead Q e o R' G' H' ∧
        rpow_at Q e o g j l ∧ SectionRatio Q e o F' H' l := by
  obtain ⟨G',sg,fg⟩ := particle_partner_span w kc lp rev sf.1
  have pg := particle_partner_preserve w kc lp two three rev cells order sf sg fg
  refine ⟨G',pg,fg,particle_partner_live w kc two three rev.1 sg fg,
    fun _ su fu => particle_partner_unique w kc lp two three rev cells sf.1 sg su fg fu,?_⟩
  obtain ⟨H',sh,gh⟩ := particle_partner_span w kc lp rev sg
  have ph := particle_partner_preserve w kc lp two three rev cells order pg sh gh
  obtain ⟨k,four⟩ := (an_group w).reversible.toProbeSum.total t e
  have count := ((particle_order_range w kc two three four).mp order).1
  obtain ⟨l,_,pow,_⟩ := rpow_total w (an_axis w neg).1 count
  exact ⟨H',l,ph,gh,pow,particle_partner_double w kc lp two three rev cells neg pow sf sg fg sh gh⟩

#print axioms particle_partner_parity
#print axioms particle_partner_twice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
