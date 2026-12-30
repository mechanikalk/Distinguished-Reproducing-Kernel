import ParticleTraceReturn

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

/-- On either label the quadratic scales by the square of its phase.
    An invariant nonzero value would identify the two distinct phases.
    The two zeros therefore place every fixed quadratic on the same line. -/
theorem particle_joint_axis (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (ph : SixthPair Q e o a b) (_pair : PairResolution Q e o F' G')
    (first : ∀ x z, F' x z ↔ ap_value Q e o x e z)
    (second : ∀ x z, G' x z ↔ ap_value Q e o x f z)
    (ck : TableAction K R') (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (pb : PowerSpace Q e o K r B') (wb : AxisWeight Q e o K L e B')
    (live : ∃ x z, B' x z ∧ ¬ SameRow Q z o) :
    ∀ J', PowerSpace Q e o K r J' → SectionMove R' J' J' → ∃ p, SectionRatio Q e o B' J' p := by
  intro J' pj fixed
  have blank : ∀ u p q, SixthPair Q e o p q →
      (∀ y, R' u y → am_mul Q e o p u y) → J' u o := by
    intro u p q phases eigen
    obtain ⟨y,uy⟩ := ck.total u
    obtain ⟨z,uz⟩ := (particle_span w kc two three pj.1 u).1
    rcases ro_cases w z with zo|nz
    · exact particle_section_rows w kc pj.1 uz zo
    have axis := ad_axis w phases.2.2
    obtain ⟨c,pp,_⟩ := am_total w axis p
    have gain := particle_power_gain w pj.2 (rpow_succ (rpow_one w axis) two pp)
    obtain ⟨d,cz,yd⟩ := gain u y z (eigen y uy) uz
    have dz := particle_section_single w kc two three pj.1 yd ((fixed uy z).mp uz)
    have ce := particle_action_cancel w nz (am_move w cz am_refl am_refl dz) am_one_left
    have np : ¬ SameRow Q p o := fun h => am_one_live w ((am_zero w phases.2.2).mpr (.inl h))
    exact False.elim ((particle_factor_six w phases).2.2.2.1 ((am_cancel w np pp phases.2.2).mpr ce))
  have star := (particle_factor_six w ph).1
  have je := blank e a b ph (fun _ => particle_factor_eigen w kc lp first ck star ph.2.2 fr)
  have jf := blank f b a (sixth_reverse w ph) (fun _ =>
    particle_factor_eigen w kc lp second ck (am_star_rev w star) (am_reverse w ph.2.2) gr)
  have wj := particle_product_axis w kc lp two three four pj je jf
  have ord : SectionOrder Q e o K r := (particle_spectrum w kc two three).mpr (.inr (.inr (.inl am_refl)))
  have one : SectionOrder Q e o K e := (particle_spectrum w kc two three).mpr (.inr (.inl am_refl))
  obtain ⟨p,ratio,_⟩ := particle_line_ratio w kc lp two three four ord pb pj live one wb wj
  exact ⟨p,ratio⟩

#print axioms particle_joint_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
