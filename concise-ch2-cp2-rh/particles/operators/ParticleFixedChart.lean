import ParticleOperator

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

/-- Joint motions fixing the unit act through every phase on
    the second coordinate. Four of the resulting readings suffice
    to identify a fixed section with a multiple of the flat one,
    including when the fixed section vanishes. -/
theorem particle_fixed_chart (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j) (base : PowerSpace Q e o K j F')
    (flat : ∀ s x, FramePoint Q e o f x e s → F' x h) (nh : ¬ SameRow Q h o)
    (target : PowerSpace Q e o K j G')
    (fixed : ∀ R', TableAction K R' → TableAction L R' → R' e e → SectionMove R' G' G') :
    ∃ a, Aligned Q e a ∧ Equivalent G' (SectionScale Q e o a F') := by
  obtain ⟨a,b,c,d,_,_,_,_,chart,_,test⟩ :=
    particle_chart_complete w kc two three four order target.1 target.2
  obtain ⟨x,point⟩ := particle_frame_make w am_unit am_unit
  obtain ⟨v,hit⟩ := (particle_span w kc two three target.1 x).1
  have sample : ∀ s, NormAt Q e o s e →
      ∃ z, RayValue Q e o s a b c d z ∧ RayValue Q e o s v o o o z := by
    intro s unit
    obtain ⟨R',kr,lr,ee,act⟩ := particle_transverse w kc lp unit
    obtain ⟨y,xy⟩ := kr.total x
    obtain ⟨_,_,prod⟩ := unit
    have rs := ad_axis w prod
    obtain ⟨z,gz,ray⟩ := chart s y (act x y e e s xy point (am_one_right w rs))
    have gy := (fixed R' kr lr ee xy v).mp hit
    have vz := particle_section_single w kc two three target.1 gy gz
    obtain ⟨_,ss,_⟩ := am_total w rs s
    have po := am_zero_right w (am_closed w ss rs)
    have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
    exact ⟨z,ray,_,o,o,v,o,o,ss,po,po,(zero v).2,(zero o).1,am_zero_right w rs,
      (rc_add_zero w am_refl).mpr vz⟩
  obtain ⟨i,hi⟩ := turn_exists w
  obtain ⟨p,_,star,_⟩ := am_star_total w (turn_axis w hi)
  obtain ⟨ip,unit⟩ := turn_star w hi star
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨_,nn,_⟩ := am_total w (am_star_axis w (an_self w en)) n
  have nz := ad_right w (an_group w) en am_one_left nn am_zero_left
  have un : NormAt Q e o n e :=
    ⟨n,an_self w en,am_move w nn am_refl am_refl (an_unique w nz (an_swap w en))⟩
  have rows := particle_interpolate w hi en ip
    (sample e ⟨e,am_star_one,am_one_left⟩) (sample n un)
    (sample i ⟨p,star,unit⟩) (sample p ⟨i,am_star_rev w star,am_reverse w unit⟩)
  have rh := particle_section_aligned w kc base.1 (flat o e (particle_unit_slice w))
  have rv := particle_section_aligned w kc target.1 hit
  obtain ⟨u,_,_,_,_,uh,_⟩ := am_inverse w rh nh
  obtain ⟨l,vu,_⟩ := am_total w rv u
  have lh := am_compose w vu uh (am_one_right w rv)
  have rl := ad_axis w lh
  have scaled := (particle_power_space w kc lp j).2.1.1 l F' rl base
  have slice : ∀ s y, FramePoint Q e o f y e s → SectionScale Q e o l F' y v :=
    fun s y pt => ⟨h,flat s y pt,lh⟩
  exact ⟨l,rl,(test _ scaled.1 scaled.2 v o o o (particle_flat_chart w slice)).mpr rows⟩

#print axioms particle_fixed_chart
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
