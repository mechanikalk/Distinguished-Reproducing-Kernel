import ParticleProductThermal
import ParticleProductRecover
import ParticleProductReverse
import ParticleProductZero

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

/-- All three observations apply to the same arbitrary live section
    of the zero-gain space. The unit zero needed in the
    intermediate reversal test follows from the quadratic itself. -/
theorem particle_product_selection (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (ph : PowerSpace Q e o K r H') (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o) :
    (∃ u, ap_value Q e o u u e ∧ H' u o) ∧
      (FrameZeros Q e o H' ↔ ∃ F' G' T' a, PairResolution Q e o F' G' ∧ PowerSpace Q e o K r T' ∧
        SectionProduct Q e o F' G' T' ∧ ¬ SameRow Q a o ∧ SectionRatio Q e o T' H' a) ∧
      (FrameZeros Q e o H' ↔ ∃ n S', rc_count Q e o n ∧ ShellProjection Q e o r n ∧ IntrinsicSum Q n n r ∧
        PowerSpace Q e o K r S' ∧ (∃ x z, S' x z ∧ ¬ SameRow Q z o) ∧
        AxisWeight Q e o K L n S' ∧ SharedRay Q e o K L S' H') ∧
      (FrameZeros Q e o H' → ResolvedLine Q e o K L H') ∧
      (∀ R', ReverseReading K L R' → (∀ x y, R' x y → K x y e ∧ L x y e) →
        ∃ S', PowerSpace Q e o K r S' ∧ PartnerRead Q e o R' H' S' ∧
          (∀ T', SectionSpan Q e o (fun _ => True) K T' → PartnerRead Q e o R' H' T' →
            ∀ x a, S' x a ↔ T' x a) ∧
          (FrameZeros Q e o H' ↔
            ∃ a, SectionRatio Q e o H' S' a) ∧
          (∀ a, SectionRatio Q e o H' S' a → NormAt Q e o a e ∧
            ∀ b, SectionRatio Q e o H' S' b → SameRow Q b a)) := by
  have thermal := particle_product_thermal w kc lp two three four ph live
  have root := particle_product_zero w kc two three ph
  refine ⟨root,particle_product_recover w kc lp two three four ph live,thermal,?_,?_⟩
  · intro frame
    obtain ⟨n,S',_,_,_,ps,ls,ws,move⟩ := thermal.mp frame
    exact particle_orbit_preserve w kc lp two three four (particle_orbit_marked w kc lp ps ls ws) ph.1 move
  intro R' rev cells
  obtain ⟨S',ss,partner⟩ := particle_partner_span w kc lp rev ph.1
  have order : SectionOrder Q e o K r := ⟨H',ph.1,live,ph.2⟩
  have ps := particle_partner_preserve w kc lp two three rev cells order ph ss partner
  obtain ⟨fix,scale⟩ := particle_product_reverse w kc lp two three four ph live rev cells ss partner
  exact ⟨S',ps,partner,
    fun _ st ht => particle_partner_unique w kc lp two three rev cells ph.1 ss st partner ht,
    fix.trans ⟨fun z => z.2,fun ratio => ⟨root,ratio⟩⟩,scale⟩

theorem particle_product_gain (w : rw_marked Q e o f M D₀ P)
    (read : ∀ F', OperatorGain Q e o 𝓣 b F' ↔ PowerSpace Q e o K r F')
    (unique : ∀ c, (∃ v, IntrinsicSum Q c c v ∧ IntrinsicSum Q v r r) → SameRow Q c b) :
    ∀ F', OperatorGain Q e o 𝓣 o F' ↔ PowerSpace Q e o K r F' := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have ob := unique o ⟨o,(zero o).1,(zero r).1⟩
  intro F'
  constructor
  · rintro ⟨G',op,go⟩
    exact (read F').mp ⟨G',op,fun x y z fy gz => am_move w (go x y z fy gz) ob am_refl am_refl⟩
  intro pf
  obtain ⟨G',op,gb⟩ := (read F').mpr pf
  exact ⟨G',op,fun x y z fy gz => am_move w (gb x y z fy gz) (am_rev ob) am_refl am_refl⟩

#print axioms particle_product_selection
#print axioms particle_product_gain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
