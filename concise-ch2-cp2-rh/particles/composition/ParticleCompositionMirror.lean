import ParticleCompositionSum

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

/-- Actual reversals carry the reported position to its complement.
    The two additive readings then sum to one third of their common
    order. Their sum need not be zero. -/
theorem particle_composition_mirror (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (rn : Aligned Q e n) (gap : IntrinsicSum Q e n p) (np : IntrinsicSum Q n p d)
    (values : ∀ j i, Position Q e o K j i → ∀ z, Φ j i z ↔ ∃ y, am_mul Q e o n j y ∧ IntrinsicSum Q y i z) :
    ∀ j i F', Position Q e o K j i → PowerSpace Q e o K j F' →
      AxisWeight Q e o K L i F' → (∃ x z, F' x z ∧ ¬ SameRow Q z o) →
      ∃ m, Position Q e o K j m ∧ IntrinsicSum Q i m j ∧
        (∀ a b, Φ j i a → Φ j m b → ∀ c, IntrinsicSum Q a b c ↔ am_mul Q e o d j c) ∧
        ∀ T', ReverseReading K L T' → (∀ x y, T' x y → K x y e ∧ L x y e) →
          ∃ G', PowerSpace Q e o K j G' ∧ PartnerRead Q e o T' F' G' ∧
            (∃ x z, G' x z ∧ ¬ SameRow Q z o) ∧ AxisWeight Q e o K L m G' := by
  intro j i F' pos pf wf live
  obtain ⟨m,cm,report,im,_⟩ := particle_line_gap w kc two three four pos.1 pos.2.1 pos.2.2
  have other : Position Q e o K j m := ⟨pos.1,cm,report⟩
  refine ⟨m,other,im,?_,?_⟩
  · intro a b fa fb c
    obtain ⟨x,nx,xi⟩ := (values j i pos a).mp fa
    obtain ⟨y,ny,ym⟩ := (values j m other b).mp fb
    have law := an_group w
    obtain ⟨u,uu⟩ := law.reversible.toProbeSum.total x y
    obtain ⟨v,pj,_⟩ := am_total w (an_sum_axis w am_unit rn gap) j
    have jx := ad_right w law gap am_one_left nx pj
    have yv := fun {z} (dz : am_mul Q e o d j z) => ad_right w law np ny pj dz
    have compare : ∀ {z}, am_mul Q e o d j z → IntrinsicSum Q a b z := by
      intro z dz
      have ju := az_rotate w jx uu (an_swap w (yv dz))
      exact raq_medial w uu im xi ym (an_swap w ju)
    constructor
    · intro ab
      obtain ⟨z,dz,_⟩ := am_total w (an_sum_axis w rn (ad_axis w pj) np) j
      exact am_move w dz am_refl am_refl (law.single (compare dz) ab)
    exact compare
  intro T' rev cells
  have idx := ((particle_line_reports w kc lp two three four pos.1 i).mp ⟨pos.2.1,pos.2.2⟩).1
  obtain ⟨G',sg,fg⟩ := particle_partner_span w kc lp rev pf.1
  have pg := particle_partner_preserve w kc lp two three rev cells pos.1 pf sg fg
  have gl := particle_partner_live w kc two three rev.1 sg fg live
  exact ⟨G',pg,fg,gl,particle_line_complement w kc lp two three pf pg rev cells fg wf idx cm im⟩

#print axioms particle_composition_mirror
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
