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

/-- A common motion carries the original scalar displacements, so
    it transports the entire ray law with the same coefficients. -/
theorem particle_law_forward (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (kr : TableAction K R') (mv : SectionMove R' F' G') (xy : R' x y)
    (law : RayLaw Q e o F' x a b c d) : RayLaw Q e o G' y a b c d := by
  intro s u z sy gz
  obtain ⟨v,vu⟩ := kr.onto u
  have sx := (hs_action_linear w kc lp (hs_action_reverse kr)).2.2.2 xy vu sy
  exact law s v z sx ((mv vu z).mpr gz)

/-- Obtain a single output graph on the entire carrier using four
    sections from the decomposition of the input. -/
theorem particle_weighted_build (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ri : Aligned Q e I) (rj : Aligned Q e J) (rn : Aligned Q e N) (rw : Aligned Q e W)
    (sec : SectionSpan Q e o (fun _ => True) K F') :
    ∃ G', WeightedSections Q e o K I J N W F' G' := by
  obtain ⟨A',B',C',D',aa,bb,cc,dd,_,_,_,_,parts,_⟩ := (particle_direct_sum w kc two three).1 F' sec
  let G' := SectionAdd Q
    (SectionAdd Q (SectionScale Q e o I A') (SectionScale Q e o N C'))
    (SectionAdd Q (SectionScale Q e o J B') (SectionScale Q e o W D'))
  refine ⟨G',sec,?_,?_⟩
  · intro S col scale add eq
    exact add _ _
      (add _ _ (scale I A' ri (aa S col scale add eq)) (scale N C' rn (cc S col scale add eq)))
      (add _ _ (scale J B' rj (bb S col scale add eq)) (scale W D' rw (dd S col scale add eq)))
  rintro x z ⟨g,h,⟨p,u,⟨A,fa,ia⟩,⟨C,fc,nc⟩,pu⟩,⟨q,v,⟨B,fb,jb⟩,⟨D,fd,wd⟩,qv⟩,gh⟩
  obtain ⟨a,b,c,d,law⟩ := (particle_span w kc two three sec x).2
  obtain ⟨ax,bx,cx,dx⟩ := parts x a b c d law
  exact ⟨a,b,c,d,law,particle_blend_move w ⟨p,q,u,v,g,h,ia,jb,nc,wd,pu,qv,gh⟩
    ⟨particle_section_single w kc two three aa fa ax,particle_section_single w kc two three bb fb bx,
     particle_section_single w kc two three cc fc cx,particle_section_single w kc two three dd fd dx⟩⟩

/-- Agreement on the same ray implies agreement of every output row. -/
theorem particle_weighted_unique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (left : WeightedSections Q e o K I J N W F' G')
    (right : WeightedSections Q e o K I J N W F' H') : Equivalent G' H' := by
  intro x z
  obtain ⟨_,_,_,_,law⟩ := (particle_span w kc two three left.1 x).2
  have same : ∀ {a b}, G' x a → H' x b → SameRow Q a b := fun {_ _} ga hb =>
    particle_blend_same w (particle_weighted_read w kc two three left law ga)
      (particle_weighted_read w kc two three right law hb)
  obtain ⟨_,gy⟩ := (particle_span w kc two three left.2.1 x).1
  obtain ⟨_,hv⟩ := (particle_span w kc two three right.2.1 x).1
  exact ⟨fun gz => particle_section_rows w kc right.2.1 hv (am_rev (same gz hv)),
    fun hz => particle_section_rows w kc left.2.1 gy (same gy hz)⟩

#print axioms particle_law_forward
#print axioms particle_weighted_build
#print axioms particle_weighted_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
