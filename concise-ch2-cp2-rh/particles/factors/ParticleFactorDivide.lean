import ParticleDiagonalReturn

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

/-- Vanishing at the second frame point removes the pure second
    square from the quadratic. The other coefficients give one label
    for the remaining linear factor. No division by an input coordinate
    is needed, including on the entire vanishing axis. -/
theorem particle_factor_divide (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (zero : H' f o) :
    ∃ v, SectionProduct Q e o (fun x a => ap_value Q e o x e a)
      (fun x a => ap_value Q e o x v a) H' := by
  obtain ⟨a,b,c,ra,rb,_,fit⟩ := (particle_block_complete w kc two three ph.1).2.2.1 ph.2
  have null := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have north : BlockTwo Q e o f f o o e o :=
    ⟨o,e,o,o,o,e,⟨am_null w,am_unit,f,am_one_left,(null f).1⟩,
      ⟨am_zero_left,am_zero_left,am_one_left,am_zero_left,am_one_left,am_zero_left,am_one_left⟩,am_refl⟩
  obtain ⟨y,hy,cy⟩ := fit f o o e o north
  have sc : Blend Q e o o o e o a b c o c :=
    ⟨o,o,c,o,c,o,am_zero_left,am_zero_left,am_one_left,am_zero_left,(null c).1,(null o).1,(null c).2⟩
  have co := am_trans (particle_blend_same w sc cy) (particle_section_single w kc two three ph.1 hy zero)
  obtain ⟨v,pair⟩ := particle_frame_dual w ra rb
  refine ⟨v,?_⟩
  intro x l k h xe xv xh
  obtain ⟨p,q,point⟩ := particle_frame_at w x
  obtain ⟨A,B,C,D,E,F,G,terms⟩ := particle_plane_terms w point.1 point.2.1
  obtain ⟨rA,rB,rC,_⟩ := particle_plane_aligned w terms
  obtain ⟨g,xg,read⟩ := fit x A B C o ⟨p,q,D,E,F,G,point,terms,am_refl⟩
  obtain ⟨i,pa,_⟩ := am_total w point.1 a
  obtain ⟨j,qb,_⟩ := am_total w point.2.1 b
  obtain ⟨s,ij⟩ := (an_group w).reversible.toProbeSum.total i j
  have xs := pair x p q i j s point pa qb ij
  obtain ⟨m,Aa,_⟩ := am_total w rA a
  obtain ⟨n,Bb,_⟩ := am_total w rB b
  obtain ⟨d,ps,_⟩ := am_total w point.1 s
  have mn := ag_distrib w ij (particle_reassociate w terms.1 pa Aa)
    (particle_reassociate w terms.2.1 qb Bb) ps
  have same : Blend Q e o A B C o a b c o d :=
    ⟨m,n,o,o,m,n,Aa,Bb,am_move w (am_zero_right w rC) am_refl (am_rev co) am_refl,
      am_zero_left,(null m).2,(null n).2,mn⟩
  have dh := am_trans (particle_blend_same w same read) (particle_section_single w kc two three ph.1 xg xh)
  obtain ⟨rp,_,_,qf,sum⟩ := point
  exact am_move w ps (ap_unique w (ap_coordinates w sum qf rp).1 xe) (ap_unique w xs xv) dh

#print axioms particle_factor_divide
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
