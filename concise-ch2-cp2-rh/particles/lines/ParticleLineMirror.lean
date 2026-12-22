import ParticleLineComplement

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

/-- If the two reports agree, the corresponding section and
    partner lie on the same line. The negative square excludes
    both odd orders. The midpoint is unique in each even order. -/
theorem particle_line_fixed (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j)
    (sf : PowerSpace Q e o K j F') (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o)
    (weight : AxisWeight Q e o K L n F') (index : SectionOrder Q e o K n)
    (sum : IntrinsicSum Q n m j) :
    SameRow Q n m ↔ (SameRow Q j o ∧ SameRow Q n o) ∨ (SameRow Q j r ∧ SameRow Q n e) := by
  have oo := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  constructor
  · intro nm
    have nn := (ag_rows w am_refl nm am_refl).mpr sum
    obtain ⟨g,neg,_⟩ := (an_group w).inverse e
    have even : rpow_at Q e o g j e := by
      apply (particle_partner_alternative w kc two three neg order).resolve_right
      intro odd
      obtain ⟨R',rev,cells⟩ := particle_reverse_exists w kc lp
      obtain ⟨G',sg,fg⟩ := particle_partner_span w kc lp rev sf.1
      have pg := particle_partner_preserve w kc lp two three rev cells order sf sg fg
      have cn := ((particle_order_range w kc two three four).mp index).1
      have other := particle_line_complement w kc lp two three sf pg rev cells fg weight index cn nn
      obtain ⟨a,ratio,_⟩ := particle_line_ratio w kc lp two three four order sf pg live index weight other
      exact particle_partner_odd w kc lp two three rev cells neg odd sf sg fg live ⟨a,ratio⟩
    rcases (particle_partner_sign w kc two three neg order).1.mp even with jo|jr
    · exact .inl ⟨jo,ri_half_unique w nn oo jo⟩
    exact .inr ⟨jr,ri_half_unique w nn two jr⟩
  rintro (⟨jo,no⟩|⟨jr,ne⟩)
  · exact (an_group w).cancel ((ag_rows w no no jo).mpr oo) sum am_refl
  exact (an_group w).cancel ((ag_rows w ne ne jr).mpr two) sum am_refl

theorem particle_line_mirror (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j)
    (gain : ∃ v, IntrinsicSum Q b b v ∧ IntrinsicSum Q v j r)
    (cn : rc_count Q e o n) (rep : ShellProjection Q e o j n)
    (sf : PowerSpace Q e o K j F') (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o)
    (weight : AxisWeight Q e o K L n F') :
    ∃ m, rc_count Q e o m ∧ ShellProjection Q e o j m ∧ IntrinsicSum Q n m j ∧
      (∀ l, IntrinsicSum Q n l j → SameRow Q l m) ∧
      (∀ u v, IntrinsicSum Q b n u → IntrinsicSum Q b m v → IntrinsicSum Q u v r) ∧
      (IntrinsicSum Q b n e ↔ SameRow Q n m) ∧
      (SameRow Q n m ↔ (SameRow Q j o ∧ SameRow Q n o) ∨ (SameRow Q j r ∧ SameRow Q n e)) ∧
      ∀ R', ReverseReading K L R' → (∀ x y, R' x y → K x y e ∧ L x y e) →
        ∃ G', PowerSpace Q e o K j G' ∧ PartnerRead Q e o R' F' G' ∧
          (∃ x z, G' x z ∧ ¬ SameRow Q z o) ∧ AxisWeight Q e o K L m G' ∧
          ((∃ a, SectionRatio Q e o F' G' a) ↔ SameRow Q n m) := by
  obtain ⟨m,cm,rep',sum,unique⟩ := particle_line_gap w kc two three four order cn rep
  have index := ((particle_line_reports w kc lp two three four order n).mp ⟨cn,rep⟩).1
  have other := ((particle_line_reports w kc lp two three four order m).mp ⟨cm,rep'⟩).1
  obtain ⟨bal,mid⟩ := particle_line_balance w two gain sum
  refine ⟨m,cm,rep',sum,unique,bal,mid,
    particle_line_fixed w kc lp two three four order sf live weight index sum,?_⟩
  intro R' rev cells
  obtain ⟨G',sg,fg⟩ := particle_partner_span w kc lp rev sf.1
  have pg := particle_partner_preserve w kc lp two three rev cells order sf sg fg
  have gl := particle_partner_live w kc two three rev.1 sg fg live
  have wg := particle_line_complement w kc lp two three sf pg rev cells fg weight index cm sum
  refine ⟨G',pg,fg,gl,wg,⟨?_,?_⟩⟩
  · rintro ⟨a,ratio⟩
    have wn := particle_line_scale w kc two three sf.1 ratio weight
    exact particle_line_unique w kc lp two three four order pg gl index other wn wg
  intro nm
  have nn := (ag_rows w am_refl nm am_refl).mpr sum
  have wn := particle_line_complement w kc lp two three sf pg rev cells fg weight index cn nn
  obtain ⟨a,ratio,_⟩ := particle_line_ratio w kc lp two three four order sf pg live index weight wn
  exact ⟨a,ratio⟩

#print axioms particle_line_fixed
#print axioms particle_line_mirror
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
