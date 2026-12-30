import ParticleCouplingThree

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

/-- The two coordinate products of a quadratic reading give
    consecutive triples in the same four cubic positions. The change
    of position interchanges the two partial sums of the reading. -/
theorem particle_coupling_shift_read (w : rw_marked Q e o f M D₀ P)
    (terms : PlaneTerms Q e o a b A B C D E F G)
    (ri : Aligned Q e i) (rj : Aligned Q e j) (rk : Aligned Q e k)
    (read : Blend Q e o A B C o i j k o z)
    (az : am_mul Q e o a z u) (bz : am_mul Q e o b z v) :
    Blend Q e o D E F G i j k o u ∧ Blend Q e o D E F G o i j k v := by
  obtain ⟨_,_,_,rd,re,rf,rg⟩ := particle_plane_aligned w terms
  obtain ⟨aa,ab,bb,aA,bA,aC,bC⟩ := terms
  have ra := ad_axis w aa
  have rb := ad_axis w bb
  have aB := raq_cross w (aq_comm w ab rb) aa bA
  have bB := raq_cross w ab bb aC
  have coeff := particle_blend_swap w ri rj rk (am_null w) read
  have left := particle_blend_scale w coeff aA aB aC (am_zero_right w ra) az
  have right := particle_blend_scale w coeff bA bB bC (am_zero_right w rb) bz
  constructor
  · obtain ⟨_,_,_,_,_,_,di,ej,fk,oo,ik,jo,sum⟩ :=
      particle_blend_swap w rd re rf (am_null w) left
    exact ⟨_,_,_,_,_,_,di,ej,fk,particle_blend_blank w rg oo,ik,jo,sum⟩
  obtain ⟨_,_,_,_,_,_,ei,fj,gk,oo,ik,jo,sum⟩ :=
    particle_blend_swap w re rf rg (am_null w) right
  exact ⟨_,_,_,_,_,_,particle_blend_blank w rd oo,ei,fj,gk,an_swap w jo,ik,an_swap w sum⟩

/-- Both cubic graphs occur inside the compact span. Their readings
    at every point agree with multiplication by the corresponding
    primitive coordinate, including where either coordinate vanishes. -/
theorem particle_coupling_shift (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (ph : PowerSpace Q e o K r H')
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) i j k o)
    (ri : Aligned Q e i) (rj : Aligned Q e j) (rk : Aligned Q e k) :
    ∃ U' V', PowerSpace Q e o K t U' ∧ PowerSpace Q e o K t V' ∧
      SectionProduct Q e o F' H' U' ∧ SectionProduct Q e o G' H' V' ∧
      PlaneFit Q e o U' (BlockThree Q e o f) i j k o ∧
      PlaneFit Q e o V' (BlockThree Q e o f) o i j k := by
  have make := (particle_block_realize w kc two three).2.2
  obtain ⟨U',su,pu,left⟩ := make i j k o ri rj rk (am_null w)
  obtain ⟨V',sv,pv,right⟩ := make o i j k (am_null w) ri rj rk
  have products : ∀ x, ∃ a b z u v, ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      H' x z ∧ U' x u ∧ V' x v ∧ am_mul Q e o a z u ∧ am_mul Q e o b z v := by
    intro x
    obtain ⟨a,b,point⟩ := particle_frame_at w x
    obtain ⟨A,B,C,D,E,F,G,terms⟩ := particle_plane_terms w point.1 point.2.1
    obtain ⟨z,hz,read⟩ := fit x A B C o ⟨a,b,D,E,F,G,point,terms,am_refl⟩
    obtain ⟨u,az,_⟩ := am_total w point.1 z
    obtain ⟨v,bz,_⟩ := am_total w point.2.1 z
    obtain ⟨lu,rv⟩ := particle_coupling_shift_read w terms ri rj rk read az bz
    have block : BlockThree Q e o f x D E F G := ⟨a,b,A,B,C,point,terms⟩
    obtain ⟨_,bf,ax⟩ := point.2.2
    obtain ⟨xa,xb⟩ := ap_coordinates w ax bf point.1
    exact ⟨a,b,z,u,v,xa,xb,hz,particle_coupling_read w kc su left block lu,
      particle_coupling_read w kc sv right block rv,az,bz⟩
  refine ⟨U',V',⟨su,pu⟩,⟨sv,pv⟩,?_,?_,left,right⟩
  · intro x a z u fa hz uu
    obtain ⟨_,_,_,_,_,xa,_,hx,ux,_,az,_⟩ := products x
    exact am_move w az (ap_unique w xa ((first x a).mp fa))
      (particle_section_single w kc two three ph.1 hx hz) (particle_section_single w kc two three su ux uu)
  intro x b z v gb hz vv
  obtain ⟨_,_,_,_,_,_,xb,hx,_,vx,_,bz⟩ := products x
  exact am_move w bz (ap_unique w xb ((second x b).mp gb))
    (particle_section_single w kc two three ph.1 hx hz) (particle_section_single w kc two three sv vx vv)

#print axioms particle_coupling_shift_read
#print axioms particle_coupling_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
