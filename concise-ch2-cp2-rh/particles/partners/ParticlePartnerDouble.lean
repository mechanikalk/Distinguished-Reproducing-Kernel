import ParticlePartnerTransport
import ParticlePartnerLine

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

/-- Following the value back through two reversals recovers its
    scalar multiple at the opposite input. The only power evaluated
    here is already supplied by the order of the original section. -/
theorem particle_partner_double (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (neg : IntrinsicSum Q e g o) (pow : rpow_at Q e o g j l)
    (sf : PowerSpace Q e o K j F') (sg : SectionSpan Q e o (fun _ => True) K G')
    (fg : PartnerRead Q e o R' F' G')
    (sh : SectionSpan Q e o (fun _ => True) K H') (gh : PartnerRead Q e o R' G' H') :
    SectionRatio Q e o F' H' l := by
  intro x a c fx hx
  obtain ⟨s,gx,_⟩ := am_total w (an_axis w neg).1 x
  have xs := ad_right w (an_group w) neg am_one_left gx am_zero_left
  obtain ⟨y,sy⟩ := rev.1 s
  obtain ⟨p,yp⟩ := rev.1 y
  have px := an_unique w ((particle_reverse_square w kc lp rev).mp cells s y p sy yp)
    (an_swap w xs)
  obtain ⟨b,la,fs⟩ := particle_power_gain w sf.2 pow x s a gx fx
  obtain ⟨d,gy⟩ := (particle_span w kc two three sg y).1
  have hp := particle_partner_input w kc sh hx (am_rev px)
  have bc := am_star_congr w (am_star_rev w (fg s y b d sy fs gy)) (gh y p d c yp gy hp) am_refl
  exact am_move w la am_refl am_refl bc

theorem particle_partner_back (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (neg : IntrinsicSum Q e g o) (pow : rpow_at Q e o g j e)
    (sf : PowerSpace Q e o K j F') (sg : SectionSpan Q e o (fun _ => True) K G')
    (fg : PartnerRead Q e o R' F' G') : PartnerRead Q e o R' G' F' := by
  obtain ⟨H',sh,gh⟩ := particle_partner_span w kc lp rev sg
  have back := particle_partner_double w kc lp two three rev cells neg pow sf sg fg sh gh
  intro x y a b xy gx fy
  obtain ⟨c,hy⟩ := (particle_span w kc two three sh y).1
  have cb := am_congr w (back y b c fy hy) am_one_left am_refl am_refl
  exact gh x y a b xy gx (particle_section_rows w kc sh hy cb)

theorem particle_partner_odd (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (neg : IntrinsicSum Q e g o) (pow : rpow_at Q e o g j g)
    (sf : PowerSpace Q e o K j F') (sg : SectionSpan Q e o (fun _ => True) K G')
    (fg : PartnerRead Q e o R' F' G')
    (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o) : ¬ ∃ a, SectionRatio Q e o F' G' a := by
  rintro ⟨a,ratio⟩
  obtain ⟨H',sh,gh⟩ := particle_partner_span w kc lp rev sg
  have square := particle_partner_double w kc lp two three rev cells neg pow sf sg fg sh gh
  exact particle_partner_no_minus w neg
    (particle_partner_ratio w kc two three rev.1 sf.1 sg sh fg gh live ratio square)

theorem particle_partner_live (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (all : ∀ x, ∃ y, R' x y) (sg : SectionSpan Q e o (fun _ => True) K G')
    (fg : PartnerRead Q e o R' F' G') (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o) :
    ∃ y b, G' y b ∧ ¬ SameRow Q b o := by
  obtain ⟨x,z,fx,nz⟩ := live
  obtain ⟨y,xy⟩ := all x
  obtain ⟨b,gy⟩ := (particle_span w kc two three sg y).1
  exact ⟨y,b,gy,fun bo => nz ((aq_star_zero w (fg x y z b xy fx gy)).mp bo)⟩

#print axioms particle_partner_double
#print axioms particle_partner_back
#print axioms particle_partner_odd
#print axioms particle_partner_live
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
