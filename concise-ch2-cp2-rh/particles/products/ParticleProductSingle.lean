import ParticleProductEven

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

/-- Every single reversal admits a false positive. Add the constant
    unit to one live quadratic exactly fixed by this reversal. The two
    orders survive in the sum, which cannot pass every reversal. -/
theorem particle_product_single (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e) :
    ∃ H', SectionSpan Q e o (fun _ => True) K H' ∧ (∃ x z, H' x z ∧ ¬ SameRow Q z o) ∧
      PartnerRead Q e o R' H' H' ∧ ¬ KeepsPartnerLine Q e o K L H' := by
  have order : SectionOrder Q e o K r := (particle_spectrum w kc two three).mpr (.inr (.inr (.inl am_refl)))
  obtain ⟨g,neg,_⟩ := (an_group w).inverse e
  have even := (particle_partner_sign w kc two three neg order).1.mpr (.inr am_refl)
  obtain ⟨A',pa,⟨x,z,ax,nz⟩,self⟩ :=
    (particle_partner_parity w kc lp two three rev cells neg order).1.mp even
  obtain ⟨C',pc,_,one⟩ := particle_line_constant w kc lp two three
  let H' := SectionAdd Q C' A'
  have sh : SectionSpan Q e o (fun _ => True) K H' := by
    intro S col scale add same
    exact add C' A' (pc.1 S col scale add same) (pa.1 S col scale add same)
  obtain ⟨u,_,au⟩ := particle_product_zero w kc two three pa
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have hu : H' u e := ⟨e,o,one u,au,(zero e).2⟩
  have live : ∃ y b, H' y b ∧ ¬ SameRow Q b o := ⟨u,e,hu,am_one_live w⟩
  refine ⟨H',sh,live,?_,?_⟩
  · rintro i j a b ij ⟨c,d,ci,di,cd⟩ ⟨m,n,mj,nj,mn⟩
    have ec := particle_section_single w kc two three pc.1 (one i) ci
    have em := particle_section_single w kc two three pc.1 (one j) mj
    exact ap_star_add w (am_star_move w am_star_one ec em) (self i j d n ij di nj) cd mn
  intro keep
  rcases particle_product_even w kc lp two three four sh live keep with ph|⟨ph,_⟩
  · obtain ⟨_,_,flat⟩ := (particle_block_complete w kc two three ph.1).1 ph.2
    obtain ⟨d,ez⟩ := (an_group w).reversible.toProbeSum.total e z
    have hx : H' x d := ⟨e,z,one x,ax,ez⟩
    exact nz ((an_group w).cancel ez (zero e).2 (am_trans (am_rev (flat x d hx)) (flat u e hu)))
  obtain ⟨_,_,_,scale,ao⟩ := pa.2 o u o o am_zero_left au
  have ho : H' o e :=
    ⟨e,o,one o,particle_section_rows w kc pa.1 ao ((am_zero w scale).mpr (.inr am_refl)),(zero e).2⟩
  obtain ⟨v,_,hv⟩ := particle_product_zero w kc two three ph
  obtain ⟨_,_,_,blank,hz⟩ := ph.2 o v o o am_zero_left hv
  exact am_one_live w (am_trans (particle_section_single w kc two three sh ho hz)
    ((am_zero w blank).mpr (.inr am_refl)))

#print axioms particle_product_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
