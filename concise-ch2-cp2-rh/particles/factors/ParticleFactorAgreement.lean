import ParticleFactorCentered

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

/-- On a centered, live section the existence of a displacement
    symmetry, stability under every partner reversal and the central
    thermal projection describe the same class of readings. -/
theorem particle_factor_agreement (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (center : H' o o) (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o) :
    ((∃ R', SplitMotion Q K H' R') ↔ KeepsPartnerLine Q e o K L H') ∧
    ((∃ R', SplitMotion Q K H' R') ↔ PowerSpace Q e o K r H' ∧ FrameZeros Q e o H') ∧
    ((∃ R', SplitMotion Q K H' R') ↔ ∃ n S', rc_count Q e o n ∧ ShellProjection Q e o r n ∧ IntrinsicSum Q n n r ∧
        PowerSpace Q e o K r S' ∧ (∃ x z, S' x z ∧ ¬ SameRow Q z o) ∧
        AxisWeight Q e o K L n S' ∧ SharedRay Q e o K L S' H') := by
  have geometry : (∃ R', SplitMotion Q K H' R') ↔ PowerSpace Q e o K r H' ∧ FrameZeros Q e o H' := by
    constructor
    · rintro ⟨R',test⟩
      have ph := particle_factor_centered w kc lp two three sh center test
      obtain ⟨F',G',T',a,pair,pt,prod,nz,ratio⟩ :=
        (particle_factor_recover w kc lp two three sh center live).mp ⟨R',test⟩
      have frames := (particle_product_line w kc lp two three four ⟨_,pair⟩
        ⟨_,particle_factor_flip w kc lp pair⟩ pt prod).2.2.1.mpr pair
      obtain ⟨u,v,frame,tu,tv⟩ := frames
      have blank : ∀ x, T' x o → H' x o := by
        intro x tx
        obtain ⟨z,hz⟩ := (particle_span w kc two three sh x).1
        rcases (am_zero w (ratio x z o hz tx)).mp am_refl with ao|zo
        · exact False.elim (nz ao)
        exact particle_section_rows w kc sh hz zo
      exact ⟨ph,u,v,frame,blank u tu,blank v tv⟩
    rintro ⟨ph,zeros⟩
    obtain ⟨F',G',T',a,pair,pt,prod,nz,ratio⟩ :=
      (particle_product_recover w kc lp two three four ph live).mp zeros
    obtain ⟨u,v,six⟩ := sixth_pair w
    obtain ⟨R',_,test,_⟩ := particle_factor_complete w kc lp two three pair pt.1 prod six
    exact ⟨R',(particle_factor_multiple w kc two three pt.1 sh nz ratio R').mp test⟩
  refine ⟨geometry.trans ?_,geometry,geometry.trans ?_⟩
  · constructor
    · rintro ⟨ph,zeros⟩
      obtain ⟨R',rev,cells⟩ := particle_reverse_exists w kc lp
      obtain ⟨S',ss,partner⟩ := particle_partner_span w kc lp rev sh
      have test := (particle_product_reverse w kc lp two three four ph live rev cells ss partner).1
      exact (particle_pair_keep w kc lp two three ph live rev cells ss partner).mp (test.mp zeros).2
    intro keep
    rcases particle_product_even w kc lp two three four sh live keep with flat|found
    · obtain ⟨x,z,hx,nz⟩ := live
      obtain ⟨_,_,read⟩ := (particle_block_complete w kc two three sh).1 flat.2
      exact False.elim (nz (am_trans (am_rev (read x z hx)) (read o o center)))
    exact found
  constructor
  · rintro ⟨ph,zeros⟩
    exact (particle_product_thermal w kc lp two three four ph live).mp zeros
  rintro ⟨n,S',count,shell,half,ps,ls,weight,ray⟩
  have ph := particle_orbit_power w kc lp two three ps sh ray
  exact ⟨ph,(particle_product_thermal w kc lp two three four ph live).mpr
    ⟨n,S',count,shell,half,ps,ls,weight,ray⟩⟩

#print axioms particle_factor_agreement
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
