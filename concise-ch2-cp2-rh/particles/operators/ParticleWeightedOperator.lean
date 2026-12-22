import ParticleWeightedBuild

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

/-- Every tuple of four recovered scalar rows gives a total,
    linear action commuting with all simultaneous kernel motions.
    Zero and repeated multipliers are allowed. -/
theorem particle_weighted_operator (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ri : Aligned Q e I) (rj : Aligned Q e J) (rn : Aligned Q e N) (rw : Aligned Q e W) :
    SharedOperator Q e o K L (WeightedSections Q e o K I J N W) := by
  refine ⟨fun _ => particle_weighted_build w kc two three ri rj rn rw,
    fun _ _ h => ⟨h.1,h.2.1⟩,fun _ _ _ => particle_weighted_unique w kc two three,?_,?_,?_,?_⟩
  · rintro F' G' H' J' ⟨ff,gg,read⟩ fh gj
    refine ⟨fun _ col mul add eq => eq _ _ (ff _ col mul add eq) fh,
      fun _ col mul add eq => eq _ _ (gg _ col mul add eq) gj,?_⟩
    intro x z jz
    obtain ⟨a,b,c,d,law,blend⟩ := read x z ((gj x z).mpr jz)
    exact ⟨a,b,c,d,fun s y v sx hv => law s y v sx ((fh y v).mpr hv),blend⟩
  · rintro l F' G' rl ⟨ff,gg,read⟩
    refine ⟨fun _ col mul add eq => mul l _ rl (ff _ col mul add eq),
      fun _ col mul add eq => mul l _ rl (gg _ col mul add eq),?_⟩
    rintro x z ⟨u,gu,lu⟩
    obtain ⟨a,b,c,d,law,blend⟩ := read x u gu
    obtain ⟨A,la,_⟩ := am_total w rl a
    obtain ⟨B,lb,_⟩ := am_total w rl b
    obtain ⟨C,lc,_⟩ := am_total w rl c
    obtain ⟨D,ld,_⟩ := am_total w rl d
    refine ⟨A,B,C,D,?_,particle_blend_scale w blend la lb lc ld lu⟩
    rintro s y _ sx ⟨v,fv,lv⟩
    exact particle_ray_scale w (law s y v sx fv) la lb lc ld lv
  · rintro F' G' H' J' ⟨ff,gg,read⟩ ⟨hh,jj,read'⟩
    refine ⟨fun _ col mul add eq => add _ _ (ff _ col mul add eq) (hh _ col mul add eq),
      fun _ col mul add eq => add _ _ (gg _ col mul add eq) (jj _ col mul add eq),?_⟩
    rintro x z ⟨u,v,gu,jv,uv⟩
    obtain ⟨a,b,c,d,law,blend⟩ := read x u gu
    obtain ⟨A,B,C,D,law',blend'⟩ := read' x v jv
    have add := (an_group w).reversible.toProbeSum.total
    obtain ⟨a₁,aa⟩ := add a A
    obtain ⟨b₁,bb⟩ := add b B
    obtain ⟨c₁,cc⟩ := add c C
    obtain ⟨d₁,dd⟩ := add d D
    refine ⟨a₁,b₁,c₁,d₁,?_,particle_blend_add w blend blend' aa bb cc dd uv⟩
    rintro s y _ sx ⟨i,j,fi,hj,ij⟩
    exact particle_ray_add w (law s y i sx fi) (law' s y j sx hj) aa bb cc dd ij
  rintro R' F' G' H' J' kr _ ⟨ff,gg,read⟩ fh gj
  have moved : ∀ {A' B' : X → X → Prop}, SectionSpan Q e o (fun _ => True) K A' →
      SectionMove R' A' B' → SectionSpan Q e o (fun _ => True) K B' := by
    intro A' B' sec mv
    have pull := section_pull (B:=fun _ => True) kr (fun _ => Iff.rfl) sec
    exact fun _ col mul add eq => eq _ _ (pull.1 _ col mul add eq)
      (fun x z => (section_graph kr mv x z).symm)
  refine ⟨moved ff fh,moved gg gj,?_⟩
  intro y z jz
  obtain ⟨x,xy⟩ := kr.onto y
  obtain ⟨a,b,c,d,law,blend⟩ := read x z ((gj xy z).mpr jz)
  exact ⟨a,b,c,d,particle_law_forward w kc lp kr fh xy law,blend⟩

#print axioms particle_weighted_operator
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
